# Stage-2 Certified Dossier #38 — Cumulative Syracuse Spectra and the Fate of a Flipped Bit (Continents 141–142)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA` (Stage-1 Wave 119A + Cross-Model Hostile Referee Certification Wave 134, errata `E1–E5` absorbed; see the Referee Certification Record).** Paper mathematics with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Stage-1 record: [Wave 119A autopsy](../autopsies/wave119a-c141-cumulative-syracuse-and-c142-damage-spreading.md).
>
> **External dependency map (`[R]`):**
> - **(Tao)** T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, [arXiv:1909.03562](https://arxiv.org/abs/1909.03562), §7, Proposition 7.1, (7.3), via Proposition 7.3. Locators were checked on arXiv v7 (equivalently Proposition 1.17, (1.28)–(1.29)). Used for the superpolynomial ternary decay \(M_n(3)\ll_A n^{-A}\) that separates this operator from the independent-offset floor. No lower bound proved here depends on it.
> - **(Davis) — flagged.** Cinna Davis, [*A near-quadratic bound for binary digit changes*](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/), opening uniform rectangle estimate. This is an AI-assisted written partial theorem. Its [audit page](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/audit/) records author checks only, with no independent mathematical review and no Lean formalization. It rests on the Schlickewei \(S\)-adic Subspace Theorem and is ineffective. The statement used was checked on source (\(M=\lceil512H/\log_2a\rceil\), threshold \(1/(8a)\)).
> - **Repository inputs** (all unflagged and unconditional where used):
>   - [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md), Theorems 15.5, 15.6, 15.8 and 15.12(c): the output-power-tilt entropy argument and the clock and counting estimates.
>   - [Dossier #35](./syracuse-operator-and-bijective-collatz.md), C137 §§1–4, §6 and §8: the independent-offset comparison operator.
>   - [Dossier #32](./coalescence-and-entire-dynamics.md), C131 §§1–3.2: the fixed-shift chain, contraction and positive-level clock. Its conditional §5 is not used.
>   - [Wave 31B](../wave31/31b-divergent-summability-and-affine-defects.md), Pillar 3, Lean-checked `divergent_shortcut_reciprocal_tail_bound`.
>   - Audit vocabulary only: [`docs/STATUS.md`](../../docs/STATUS.md) Tests 59, 62–64, 76, 93, 133 and 153; the [Theorem M autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2; the F-REC/F-LOC rows of [Dossier #21](./rotating-local-limit-and-fusion-graphs.md), whose external-review recommendation is not used; the [Wave 68](../autopsies/wave68-syracuse-rho-star-and-effective-tao.md) and [Wave 69](../autopsies/wave69-coupling-ladder-kill-and-boundary-identity.md) autopsies; and [Dossier #32](./coalescence-and-entire-dynamics.md) §12.
>
> **Conditionality (`E1`):** Only two statements are conditional on the flagged (Davis) input. They are the growth bounds \(\mathbb E H_t\gg_\epsilon t^{1/2-\epsilon}\) with \(\limsup\log\mathbb E H_t/\log t=1\) after Theorem 142.2, and the polynomial departure bounds (H5). Theorems 141.1, 141.2, A–C, 142.1, 142.2 and 142.3, the linear healing scale, (H1)–(H2) and the uniform far-tail equivalent are unconditional. The last three use the elementary route given after (H6). **No statement depends on a flagged repository result.**
>
> **Scope boundary:** permanent theory and fast-kill controls. Part I is the spectral theory of the cumulative-gap Syracuse operator on Haar, Sobolev, Hölder and non-Archimedean spaces. Part II is single-bit damage spreading under \(3x\pm1\), \(3x+5\), \(5x+1\) and a carry-free \(\mathbb F_2[[z]]\) control. Every mechanism is tested against these controls and a sparse escaping ray. Both proposed Gate-0 interfaces are killed. Nothing here proves or refutes cycle-freeness or non-divergence of the \(3x+1\) map.

[P] A tag governs the following paragraph, proof, display or marked table until superseded. [P] denotes a mathematical deduction, [C] an exact finite computation, including explicitly identified finite samples, [R: locator] an imported result or source, and [H] an open question, heuristic or unproved premise. A combined tag records a dependence. No Lean verification is asserted. Logarithms are natural unless indicated. A clock with value \(+\infty\) is included in the probability law. Quantiles use the first date at which the cumulative mass reaches the specified fraction.

## Results at a glance

[P] The cumulative-gap operator has **exactly the same norm on the full Haar space and modulo constants at every power**, even though every nonconstant Hilbert row is uniformly smaller than the constant row at fixed time. Coherent sums of frequencies recover the missing norm. The complex quotient spectra are closed disks. In particular the fair ternary Hilbert radius is **one**, with the entire interior in the point spectrum. At the same parameter the analytic local operator has a Jordan block at 1. There is no normalized invariant moment sequence there. We give all rational moments before specialization, and an exact valuation law for their principal and finite parts.

[P][C] A positive Fourier test at a deeper conductor gives an exponential lower bound at three and shows **polynomial order** at five, in the sense \(-\log M_n(5)=\Theta(\log n)\). The exhaustive tables cover \(3^{16}\) and \(5^{11}\) and all preceding depths. [H] The ternary exponential versus subexponential alternative and some subcritical point spectra remain undecided.

[P] The left edge has velocity \((\log_2 a)/2-1\). Its extra carry length has limiting mean \(1/\log 2\). The mean damage mass reduces, to error at most one bit, to a digit statistic of binomially selected powers. We prove sharp bounds for what joint invariance can force. [H] The actual limiting digit density remains open here.

[P] **For \(3x\pm1\) the healing scale under Haar input is linear in the bit position, with infinite mean.** An exact uniform far-tail equivalent retains the expected number of departures from equal odd counts. We give an error-function formula at linear times beyond the contraction threshold and isolate the extra estimate needed for an arcsine law. Carry-free healing also has linear scale and concentrates along a dyadic subsequence. [P][C] For \(3x+5\) healing has probability zero. For \(5x+1\) it has exponentially small positive probability, always below \(3/8\), with linear conditional duration. The two exponential bounds leave the exact rate open. [C] The Haar median at bit 1 for \(3x+1\) is 102 post-impact steps. All 40 carry-free medians are certified.

[P] **An integer obstruction.** On every hypothetical nonrepeating positive tripling orbit, the bit positions admitting even one synchronous merger have gaps tending to infinity. No sufficiently high balanced flip can heal. This is a pointwise necessary condition for escape. It coexists with simultaneous almost sure healing of all flips on the binary integers for the two signs.

[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), definitions step, iter, Conjecture] The target asks whether every positive integer reaches 1 under even halving and the unhalved odd update \(3x+1\). [P] Inserting the omitted even states after odd shortcut steps preserves that hitting property, though it changes synchronous clocks. [H] **The conjecture and its negation remain unproved.** Neither Haar typicality nor a finite integer census supplies the missing universal implication.

[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3 and [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2, the Elimination Filter as of Tests 1–169] The prior filter is the baseline. We use the cumulative affine slope, distinct from C137's independent offsets, and a growing bit-position coupling, distinct from C131's fixed-shift first-hit result. The previously studied ternary rate candidate, parity coding, pressure at three and fixed-shift machinery are identified as inputs or explicitly rederived. The absence of a new integer exclusion is recorded in the final audit.


# I. C141 · The cumulative-gap operator

## A section formula and an exact norm identity

[P] Until the analytic section use complex scalars and Haar probability \(m\) on \(\mathbb Z_q\). Let \(q=3,5\), \(0<p<1,\ h=1-p,\ w_g=ph^{g-1}\), with independent gaps of this law on the positive integers. Define
\[
 \Phi_g(x)=2^{-g}(qx+1),\quad Sf=\sum_{g\ge1} w_g f\circ\Phi_g,\quad
 S_j=\sum_{i=1}^jG_i,\quad A_n=\sum_{j=1}^n q^{j-1}2^{-S_j}.
\]
Reversing the independent list gives
\[
 S^nf(x)=\mathbb E f(A_n+q^n 2^{-S_n}x).
\]
The infinite sum \(A_\infty\) converges locally, has invariant law by removing its first gap, and is unique in law among invariant probabilities since output residues to depth \(n\) forget every initial distribution. Write \(d_n(c)=\Pr([A_n]_{q^n}=c)\) and \(W_n(y)=q^n d_n([y]_{q^n})\), using standard nonnegative representatives. Conditional on a word, the image of a Haar input is normalized Haar on its residue ball. Thus \((S^*)^n m=W_n m\).

[P] For \(\xi=r/q^j\bmod1\) in the dual group \(\mathbb Z[1/q]/\mathbb Z\), use \(\chi_\xi(x)=e(r[x]_{q^j}/q^j)\), \(e(y)=\exp(2\pi i y)\). Substitution gives
\[
 S\chi_\xi=\sum_{g\ge1} w_g\chi_\xi(2^{-g})\chi_{q2^{-g}\xi}.
\]
At primitive depth \(j\ge2\) the possible parents traverse all primitive frequencies one level down. Indeed 2 has order \((q-1)q^{j-1}\) at depth \(j\), as proved below. Grouping by the smaller period sums a geometric sequence with a root of unity modulation of period \(q\) (the next digit advances linearly), so no such coefficient vanishes. At depth one all terms land at the constant. Write \(E_j\) for averaging modulo \(q^j\), \(V_0=\mathbb C\), \(V_j=\operatorname{ran}(E_j-E_{j-1})\) otherwise. Then \(SV_j\subset V_{j-1}\) for \(j\ge1\), and \(E_j S=S E_{j+1}\) by change of variables. Haar centering is not invariant since \(S(1_{q\mathbb Z_q}-1/q)=-1/q\). Use the induced quotient \(T=S/\mathbb C\), with distance to constants unless specified.

[R: [Dossier #35](./syracuse-operator-and-bijective-collatz.md), C137 §§1–4, equations (2)–(8)] For independent offsets the slope is fixed and the output character has a single parent. At fairness the independent ternary radius in \(L^2\) lies in \([1.036971,1.042161)\) (Stage-2 sharpening: \(1.036988\le\rho<1.037502\)). [P] The independent values for \((1,3),(3,2)\) are both \(7/8\), whereas the cumulative values are \(11/16,7/32\), respectively. More generally, the numerator and exact dyadic denominator recover the entire word, as detailed in the pressure proof. [C] At fairness the two masses at residue 2 modulo 9 are respectively \(8/21,16/63\), as checked in the control certificate.

[P] **Theorem 141.1.** For \(1\le a\le\infty,\ 1/a+1/b=1\), all \(n\ge1\),
\[
 \boxed{\quad \|S^n\|_{L^a}=\|T^n\|_{L^a/\mathbb C}
 =N_{n,a}:=\|W_n\|_b=q^{n/a}\|d_n\|_{\ell^b}.\quad}
\]
In particular both squared Hilbert norms are \(B_n=q^n\sum_c d_n(c)^2\). The same norm is approached on individual detail spaces of arbitrarily high level. Yet for fixed \(n\),
\[
 \sup_{\eta\ne0}\|(S^n)^*\chi_\eta\|_2^2 < B_n=\|(S^n)^*1\|_2^2 .
\]

[P] **Proof.** Write \(H=(A_n-c)/q^n\) on the event \([A_n]_{q^n}=c\). It is a dyadic rational. Each section \(f_c(z)=f(c+q^n z)\) is evaluated after the Haar isometry \(z=2^{-S_n}x+H\). Triangle and finite Hölder give
\[
 \|S^nf\|_a\le\sum_c d_n(c)\|f_c\|_a\le N_{n,a}\|f\|_a .
\]
Constant sections with nonnegative extremizing values \(u_c\) attain equality, including both endpoints. Normalize their input norm to one. Since constants are preserved this bounds the quotient too.

[P] For a high detail take \(J\to\infty,\ M=5J\) and put
\[
 P_J(x)=\sum_{j=1}^J\operatorname{Im}\chi_{2^{J+j}/q^M}(x).
\]
It is real and odd, has squared norm \(J/2\) in \(L^2\), and fourth moment \(O(J^2)\). Indeed congruences among four signed summands at this modulus are integer equalities. A nonzero sum of two signed powers has boundedly many representations, since after removing its two-part the odd part must be \(2^i\pm1\) for unequal exponents, with only the equal-exponent case left. Zero has \(O(J)\) representations. Interpolation gives \(\|P_J\|_1\gg\sqrt J\). For fixed dyadic \(H\) and integer \(s\ge1\),
\[
 \|P_J(2^{-s}\,\cdot+H)-P_J\|_\infty\le 2s+o(1).
\]
The frequencies shift by \(s\) positions and the phase error is \(O_H(J2^{2J}/q^M)\) since the numerators clear the denominator of \(H\). Consequently for \(F=P_J/\|P_J\|_a\) the difference tends to zero in \(L^a\), including supremum norm, and is bounded there by 2 uniformly over words. Use \(f_c=u_c F\) and bounded convergence. The output approaches \(N_{n,a} F\) in norm, and both input and comparison output have symmetric value distributions. Their distances to constants equal their norms by convexity and sign symmetry. They are single details in \(V_{M+n},V_M\), respectively.

[P] For the row assertion the adjoint on the section \(y=c+q^n z\) is
\[
 q^n\mathbb E[1_{[A_n]=c}\,\chi_\eta(2^{S_n}(z-H))].
\]
Fix the word of all ones and a second word with the first gap increased by \(D=(q-1)q^{n-1}\). They share \(c\) and have positive weights independent of \(\eta\). Their offsets differ by valuation \(n\) since \(A_n\) is a unit and \(v_q(2^D-1)=n\). At depth \(m>n\) the displayed characters have distinct frequencies and are orthogonal. At \(1\le m\le n\) the frequencies agree, but their phases differ since the two \(H\)'s differ by a unit. There are only finitely many such low frequencies. The strict triangle deficit from this pair is uniform over every nonzero row. At the root, removal of the input constant alone leaves squared row norm \(B_n-1\). The high packet explains why neither row computation by itself determines the quotient norm.


## Rényi pressure for cumulative gaps at both primes

[R: [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md), Theorem 15.6, steps 1–5] The proof at \(q=3\) uses entropy under an output power tilt. Here is the proof including the extension to \(q=5\). It uses neither a Fourier decay rate nor independence after the change of measure.

[P] Let \(S_j=\sum_{i\le j}G_i\), \(A_n=\sum_{j\le n}q^{j-1}2^{-S_j}\), \(d_n=\mathcal L(A_n\bmod q^n)\), \(W_n=q^n d_n\) lifted to Haar space, and \(N_{n,a}=\|W_n\|_b\) with \(1/a+1/b=1\). For every odd prime \(q\),
\[
 \boxed{\ \lim_{n\to\infty}N_{n,a}^{1/n}
  =\max\left\{1,\ q^{1-1/b}\frac p{(1-h^b)^{1/b}}\right\}.\ }
\]
[P] At \(b=\infty\) the second entry means \(qp\). At \(a=2\) it is \(\sqrt{qp/(2-p)}\), so the crossover occurs at \(p=2/(q+1)\).

[P] **Proof.** Take \(1<b<\infty\), use natural logarithms, and put \(P(\nu)=-\log\sum\nu^b\), \(P_j=P(d_j)\), \(\beta=P(w)=\log(1-h^b)-b\log p\). Conditional on any initial \(i\) digits (least significant first), the next \(j\) digits have a mixture of affine unit images of \(d_j\), since \(A_{i+j}=A_i+q^i2^{-S_i}A'_j\) with independent tail. Convexity gives \(P_{i+j}\ge P_i+P_j\). Counting the cells and keeping the separate word powers give
\[
 P=\lim P_n/n=\sup P_n/n\le\min((b-1)\log q,\beta).
\]
[P] Suppose both inequalities strict. If \(Y\) is any discrete output of a reference experiment \(M\), and \(Q\) any absolutely continuous change of law, then
\[
 bD(Q\Vert M)+(b-1)H_Q(Y)\ge P(M_Y).
\]
[P] Indeed, subtract the right side to obtain \(b\) times the mean conditional divergence on the fibers plus the divergence of \(Q_Y\) from the normalized \(b\)-th power of \(M_Y\). Equality holds for \(dQ/dM=e^{P(M_Y)}M_Y(Y)^{b-1}\).

[P] Set \(N=Cn\), \(l=N-n\) with a fixed large integer \(C\). Under the reference law let \(B\) be the initial \(n\) gaps, \(S=S_n\), \(R\) the standard representative of \(A_n\bmod q^n\), and, modulo \(q^l\), put
\[
 U=(A_n-R)/q^n,\quad V=2^{-S} A'_l,\quad Z=U+V,\quad E=(R,S).
\]
[P] Apply the equality change of law to output \((R,Z)\) of the experiment \((B,V)\). All further entropies and mutual informations are under \(Q\). The reference law of \(V\) given \(B\) is denoted \(v_S\). Entropy and divergence chain rules give
\[
 \begin{split}
 P_N &= A+D_0+(b-1)I(Z;B\mid R),\\
 A &= b D(Q_B\Vert w^{\otimes n})+(b-1)H(R)\ge P_n,\\
 D_0 &= b\,\mathbb E D(Q_{V\mid B}\Vert v_S)+(b-1)H(V\mid B)\ge P_l .
 \end{split}
\]
[P] Since \(P_N-P_n-P_l=o(n)\), both excesses and the mutual information are \(o(n)\). Conditioning on \(E\) in place of \(B\) lowers \(D_0\) by exactly \(I(V;B\mid E)\) while keeping the lower bound \(P_l\). Thus this second information is \(o(n)\) too. The variational inequality for output \(B\) gives \((b-1)H(B\mid R)\ge n\beta-A\).

[P] **Decoding with a short clock.** Write \(v_R^*\) for the reference conditional law of \(Z\) given \(R\), a mixture as above. For large \(n\) at every fixed \(C\), Hölder gives
\[
 \frac{dQ_B}{dw^{\otimes n}}
 =e^{P_N}d_n(R)^{b-1}\sum_v v_S(v)v_R^*(U+v)^{b-1}
 \le e^{P_N-P_l}\le e^{((b-1)\log q+1)n}.
\]
[P] The exponential moment of a gap is finite at some \(t>0\). Using \(S1_{S>Kn}\le c_t e^{tS-tKn/2}\) gives \(\mathbb E_Q S1_{S>Kn}=o(1)\) with \(K\) independent of \(C\), and \(H(S)=O(\log n)\) by comparison to a geometric distribution of mean \(O(n)\). Choose \(C\) with \(C\log q>K\log 2+\log(q/2)\). For \(S\le Kn\), the positive integer \(L_n=2^S A_n<2^S(q/2)^n<q^N\) is determined by \((E,U)\). It is odd and \(L_j-q^{j-1}=2^{G_j}L_{j-1}\) for \(j\ge2\). This recovers the last \(n-1\) gaps and \(S\) recovers the first. For \(S>Kn\) there are at most \(2^S\) compositions, so \(H(B\mid E,U)=o(1)\). Consequently
\[
 H(U\mid E,V)\ge \frac{\beta-P}{b-1}\,n-o(n).
\]

[P] **A contradiction in fixed windows.** Put \(\delta=\log q-P/(b-1)>0\). By the entropy chain rule a fixed positive fraction of the \(l\) digits of \(U\) have entropy at least \(\epsilon>0\) conditional on \((E,V)\) and all lower digits of \(U\). For any fixed length \(J\), choose an offset so that at least \(c l/J\) such digits begin full disjoint windows, with \(c>0\) independent of \(J\). This follows by pigeonholing their positions modulo \(J\), discarding the last \(J-1\) digits. Include shorter end windows in the partition. With \(\mathcal D_i=(E,U_{<i},V_{<i})\), the conditional law of \(U_i\bmod q\) on each selected window has entropy at least \(\epsilon/2\) with probability at least \(\epsilon/(2\log q)\), by the mean bound and the entropy ceiling.

[P] Expand \(D_0\) by windows, initially conditioning on \((B,V_{<i})\). The conditional reference law for the next \(J\) digits of \(V\) depends only on \((S,V_{<i})\), and is a mixture of affine unit images of \(d_J\). Replacing the conditioning by \(\mathcal D_i\) reduces the mean cost by \(I(V_i;B\mid\mathcal D_i)\), whose sum is at most \(I(V;B\mid E)=o(n)\) by the chain rule. On every full window, the conditional cost is at least \(P_J\) by the variational inequality. Where the conditional entropy of \(V_i\) exceeds \(J(\log q-\delta/2)\) the cost exceeds \(P_J\) by at least \((b-1)J\delta/2\). Summing and using \(D_0=lP+o(n)\) bounds the sum of the probabilities of these high entropy events by
\[
 \frac{2l}{(b-1)J\delta}\big(P-P_J/J+o(1)\big).
\]
[P] Choose \(J\) sufficiently large. A positive multiple of \(l/J\) in total probability remains where the first-digit entropy bound for \(U_i\) holds and the high entropy event for \(V_i\) fails.

[P] On the compact set of independent pairs with those two entropy bounds on \(\mathbb Z/q^J\), \(H(U_i+V_i)-H(V_i)\) has strictly positive minimum. Equality would force all translates of the second law by the support of the first to coincide. Two translating points differ by a unit, which generates the cyclic group, contradicting the entropy deficit. Continuity therefore bounds \(H(U_i+V_i)-H(V_i\mid U_i)\) below by a positive constant even for sufficiently small mutual information. The sum of the conditional mutual informations is at most \(\sum_i I(V_i;B\mid\mathcal D_i)=o(n)\), so discarding larger values leaves a positive fraction. Since the carry is fixed given \(\mathcal D_i\),
\[
 I(Z;B\mid R)=H(Z\mid R)-H(V\mid B)
 \ge\sum_i\big[H(Z_i\mid\mathcal D_i)-H(V_i\mid U_i,\mathcal D_i)\big].
\]
[P] Every term is nonnegative and the sum is \(\gg_J n\), a contradiction. This proves equality for \(P\), hence the formula by \(\|W_n\|_b^b=q^{n(b-1)}e^{-P_n}\). At \(b=1\) the norm is one. At \(b=\infty\), use \(\|W_n\|_b\le\|W_n\|_\infty\le q^{n/b}\|W_n\|_b\) and let \(b\to\infty\).

### Unbounded powers at the critical parameter

[R: [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md), Theorem 15.8, posterior entropy argument at three] [P] For either prime at \(p=2/(q+1)\), \(B_n-B_{n-1}\ge c_q>0\). Thus \(\|T^n\|_2\ge\sqrt{1+c_q n}\) despite radius one. Indeed let \(C=[A_n]_{q^n}\) and \(\pi_g(C)=\Pr(G_1=g\mid C)\). Given \(G_1\) the remaining residue law is an injective image of \(d_{n-1}\), so
\[
 B_n-q\Big(\sum w_g^2\Big)B_{n-1}
 =q^n\sum_c d_n(c)^2(1-\sum_g\pi_g(c)^2).
\]
The prefactor on \(B_{n-1}\) is one. The gap's Shannon entropy strictly exceeds its order-two entropy \(\log q\) by strict Jensen. Since the residue entropy increases by at most \(\log q\), \(H(G_1\mid C)\) has a fixed positive lower bound. Lumping the tail of the gap distribution into a single symbol loses at most its tail probability times the original entropy by memorylessness and conditioning. Choose a fixed truncation leaving a positive lower bound. On a set of \(C\)-probability bounded below the finite posterior entropy then exceeds a positive constant. Compactness of this finite simplex bounds \(1-\sum\pi_g^2\) below there, since lumping can only decrease this quantity. Cauchy–Schwarz on that set proves the assertion. In particular \(M_n^2\ge c_q/\varphi(q^n)\) at this parameter by level Parseval. The suffix estimate below substantially improves that bound for fair three.


## Exact complex spectra

[P] **Theorem 141.2.** Denote the pressure root just proved by \(\rho_a\). Use the Sobolev norm with squared detail weights \(q^{2sj}\), \(s\in\mathbb R\), taking the completion of finite sums. For \(C^\gamma\), \(\gamma>0\), use the full Hölder space with norm \(\|f\|_\infty+[f]_\gamma\), where the seminorm is the supremum of \(|f(x)-f(y)|/|x-y|_q^\gamma\). Use this seminorm on the quotient. In every row below \(\sigma(T)=\{|z|\le R\}\) and \(\sigma(S)=\sigma(T)\cup\{1\}\).

| [P] space | exact \(\|T^n\|\) | \(R\) |
|---|---|---|
| \(L^a,\ 1\le a\le\infty\) | \(N_{n,a}\) | \(\max(1,q^{1-1/b}p/(1-h^b)^{1/b})\) |
| \(H^s\) | \(q^{-sn}\sqrt{B_n}\) | \(q^{-s}\max(1,\sqrt{qp/(2-p)})\) |
| \(C^\gamma\) | \(q^{-\gamma n}\) | \(q^{-\gamma}\) |

[P] At \(b=\infty\) use the limit. Thus \(L^2\) has a flat phase up to \(p=2/(q+1)\), including the endpoint. The fair radii are \(1,\sqrt{5/3}\) in prime order. The full operator has an isolated simple invariant mode precisely when \(R<1\). No isolated quotient resonances arise.

[P] **Proof.** Distinct nonconstant output levels come from orthogonal input levels. This proves the exact Sobolev norm by Theorem 141.1. For completeness the full squared norm is
\[
 \max\left(q^{-2sn}B_n,\ 1+\sum_{j=1}^n q^{-2sj}(B_j-B_{j-1})\right),\quad B_0=1.
\]
The root row is the functional \(W_n\) and \(E_jW_n=W_j\) for \(j\le n\). The equivalent convention with weights \(w_j=(1+q^j)^s\) for \(j>0,\ w_0=1\) has the same spectrum. Its exact squared norms use \(w_j^{-2}\) in the root sum and replace the other term by \(\sup_{m\ge1}(w_m/w_{m+n})^2\|S^n:V_{m+n}\to V_m\|_2^2\), an explicit supremum of finite matrix norms. For \(s\le0\) this still equals \(q^{-2sn}B_n\) for the nonconstant part. These formulas also give bounded extension to negative indices.

[P] Synchronous coupling gives the Hölder upper bound, and the full norm is one by constants. For the quotient use the preceding packet with \(a=\infty\) and all \(u_c=1\). Each \(V_M\) function satisfies
\[
 q^{(M-1)\gamma}\|F\|_\infty\le[F]_\gamma\le2q^{(M-1)\gamma}\|F\|_\infty
\]
by cancellation on the parent balls. Hence the output error is negligible relative to \([F]_\gamma\). Inside each section the input seminorm is \(q^{n\gamma}[F]_\gamma\), and across sections the cost is at most \(2q^{(n-1)\gamma}\), giving equality in the limit.

[P] Outside the proposed disk use the operator geometric series. Inside, a hypothetical inverse at \(\lambda\ne0\) acts on a level \(m+n\) vector by the terminating geometric series since \(T^{m+n}=0\) there. Projection to level \(m\) extracts exactly \(\lambda^{-n-1}T^n\). Detail projections have norm at most two by translation averaging on \(L^a,C^\gamma\), and at most one on \(H^s\). The single-level norm tests above contradict boundedness as \(n\to\infty\). Zero has a kernel and the spectrum is closed. Splitting off constants gives the asserted full spectrum by triangular inversion away from 1 and the constant eigenvector at 1.

### Eigenvalues versus spectral inclusion

[P] For finite \(b>1\) with \(q^{b-1}\sum w_g^b\ge1\), **every interior point** of the \(L^a\) quotient disk is an eigenvalue. This holds on \(H^s\) when \(qp/(2-p)\ge1\), in particular at both fair primes. It holds on the Hölder and \(L^\infty\) quotients when the gap entropy \(H(w)\le\log q\), including the fair quinary case. Strict entropy inequality gives even the whole Hölder boundary. For \(a=1\) the same interior conclusion holds when \(qp>1\).

[P] First suppose \(\rho_a>1\). Pick \(\max(1,|\lambda|)<u<\rho_a\) and record indices \(n\) for \(N_{n,a}/u^n\). Take a nonnegative unit extremizer for the constant output at depth \(n\) and subtract its \(E_{n-1}\)-average. The resulting detail norm is at most 2 and its output is at least \(N_{n,a}-N_{n-1,a}\ge (1-1/u)N_{n,a}\). Normalize the output to 1. Propagate this terminal vector down to \(V_j\) by \(S^{n-j}\). Its norm there is at most \(2u^{-j}/(1-1/u)\). Finite-dimensional diagonal extraction gives a chain \(Sv_1=1,\ Sv_{j+1}=v_j\). Sum \(\sum_{j\ge1}\lambda^{j-1}v_j\) in the quotient. On \(H^s\) replace the test on \(|\lambda|\) by \(q^s|\lambda|\). Where \(\lambda\ne1\) a constant correction also lifts any quotient eigenvector to the full space.

[P] At equality for \(1<b<\infty\), take \(b'>b\) arbitrarily close, with conjugate \(a'\). Strict convexity of \(\log\sum w_g^b\) makes the new radius greater than one. The cost of transferring a level-\(j\) chain to \(L^a\) is at most \(q^{j(1/a'-1/a)}\), which proves the open-disk assertion. The same argument at \(b=1\) uses the right derivative \(\log q-H(w)\) of the pressure before taking its positive part. For Hölder use \(q^\gamma|\lambda|\) and the detail bound. At strict entropy deficit there is a direct bounded chain. The entropy of the depth-\(n\) law grows in one step by at most \(H(w)\) by conditioning on the first gap. Hence the next digit given the lower digits has a fixed average entropy deficit from uniform. By continuity on the finite simplex, \(\|W_n-W_{n-1}\|_1\) is bounded below. Use its sign minus its parent average in the record argument, with supremum norms bounded uniformly at all levels. A chain bounded in supremum norm sums to a Hölder eigenfunction even at the boundary since levels through \(j\) cancel at distances \(\le q^{-j}\) and the remaining tail is geometric.

[P] For a general explicit subdisk put \(d=q-1,\ \theta=h^d,\ F(x)=2^{-d}x+(2^{-d}-1)/q\). With \(D_F f=f\circ F,\ Af=\sum_{g=1}^d w_g f\circ\Phi_g\) one has \(S=(I-\theta D_F)^{-1}A\). This follows by grouping the gaps modulo \(d\). The \(d\) branch images are disjoint, so setting \(Jv(\Phi_g x)=c_g v(x)\), zero elsewhere, gives \(AJ=I\) if \(\sum w_g c_g=1\). Choose minimal \(\ell^a\)-norm coefficients, of norm \(1/\|(w_g)_{1:d}\|_b\). Then \(J(I-\theta D_F)\) is a right inverse raising positive detail levels, of norm at most \(1/r_a\) on \(L^a\), where
\[
 r_a=\frac{q^{1/a}\|(w_g)_{1:d}\|_b}{1+\theta}.
\]
Iterating on \(V_1\) gives eigenvectors for \(|\lambda|<r_a\), with weights \(q^{-s}\) or \(q^{-\gamma}\) for the two smooth scales using \(a=2,\infty\) respectively.


[P] **Exact test for the open point-spectrum radius.** In the remaining regimes one can separate the eigenvalue problem from the resolvent by finite optimizations. Use detail norms \(d_j(v)=\|v\|_a,\ q^{sj}\|v\|_2,\ q^{\gamma j}\|v\|_\infty\), respectively (local notation). For \(m\ge1,\ n\ge m,\ u>0\) form the maximum
\[
 C_{m,n}(u)=\max_{v\in V_n}\left\{d_m(S^{n-m}v):
        u^{j-m}d_j(S^{n-j}v)\le1\quad(m\le j\le n)\right\}.
\]
All entries for \(S\) here are given by finite geometric sums. These quantities decrease in \(n\). The supremal radius of a disk of quotient eigenvalues is exactly
\[
 R_{\rm pt}=\sup\{u:\exists m,\ \inf_{n\ge m} C_{m,n}(u)>0\}.
\]
Indeed the details of any eigenvector of modulus \(u\) are uniformly bounded in the indicated norms and obey \(Sv_{j+1}=\lambda v_j\) for \(j\ge1\), giving necessity after rescaling. Conversely, compact diagonal extraction gives a backward chain beginning nontrivially at \(m\), with \(d_j\ll u^{m-j}\). Extend to lower levels by applying \(S\) and sum with weights \(\lambda^{j-1}\) for \(|\lambda|<u\). At equality the same test suffices on the full Hölder space by the tail argument above. This is a limit characterization, with no claimed finite stopping rule.

[H] In particular we have not proved \(R_{\rm pt}=R\) for every subcritical exponent or for the fair ternary Hölder space. There the explicit right inverse gives at least \(3q^{-\gamma}/5\). A spectral disk alone would not justify the stronger assertion.

## Primitive Fourier coefficients at fairness

[R: T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, [§7, Proposition 7.1, (7.3), via Proposition 7.3](https://arxiv.org/pdf/1909.03562#page=33)] At \(q=3\), \(M_n\ll_A n^{-A}\) for every \(A>0\). [R: [Dossier #35](./syracuse-operator-and-bijective-collatz.md) §6] The independent-offset floor \(c_q n^{-5\log_q 2}\) therefore cannot apply here. [R: [`docs/STATUS.md`](../../docs/STATUS.md) Tests 62–63; [Wave 68 autopsy](../autopsies/wave68-syracuse-rho-star-and-effective-tao.md) and [Wave 69 autopsy](../autopsies/wave69-coupling-ladder-kill-and-boundary-identity.md)] Earlier scans and the proposed Cramér rate at three motivate the following concentration argument. Its new feature is a positive kernel after appending a suffix. No limit of the extremal frequencies or of their phases is assumed.


### A short suffix converts real concentration into primitive Fourier mass

[P] Write \(X_N=\sum_{j=1}^N q^{j-1}2^{-S_j}\), with \(S_j=G_1+\cdots+G_j\), and \(F_N(r)=\mathbb E e(r[X_N]_{q^N}/q^N)\), \(e(x)=\exp(2\pi i x)\), using brackets for reduction modulo the subscript. Here all gaps are fair and \(F_0=1\). Put \(M_N=\max_{q\nmid r}|F_N(r)|\). Conditioning on the first gap proves \(M_N\le M_{N-1}\), and separating the first term of the geometric series gives
\[
 2F_N(2r)=e(r/q^N) F_{N-1}(r)+F_N(r).
\]
The exact value at any indicated winning residue can thus be expressed in the cyclotomic field by iterating the finite formula
\[
 F_N(r)=\frac1{2^{b_N}-1}\sum_{j=1}^{b_N}2^{b_N-j}e(r2^{-j}/q^N)F_{N-1}(r2^{-j}),\qquad b_N=(q-1)q^{N-1},
\]
with inverses interpreted modulo the denominator.

[P] Set \(c=\log_2 3\), \(h_2(x)=-x\log_2 x-(1-x)\log_2(1-x)\), \(\rho_*=2^{c(h_2(1/c)-1)}\), and \(\alpha_q=\log q/\log(q/2)\). Then for all \(n\ge1\)
\[
 \boxed{\quad M_n(3)\gg n^{1-5\alpha_3/2}\rho_*^{\alpha_3 n},
 \qquad M_n(5)\gg n^{-\alpha_5/2}.\quad}
\]
In particular even superpolynomial decay is impossible at five. At three this gives a certified exponential floor with base \(\rho_*^{\alpha_3}\), without assuming that a single chosen frequency captures all the real concentration.

[P] **Projection lemma.** Reverse the first \(n\) gaps, writing \(H_i=G_{n+1-i}\), \(R_j=\sum_{i=1}^jH_i\) and
\[
 U_n=\sum_{j=1}^n 2^{R_{j-1}}q^{-j}=2^{S_n}X_n/q^n
\]
as ordinary positive real numbers. Suppose \(\Pr(S_n=L,\ U_n\le B_0)\ge u>0\), where \(B_0\ge1\). Then
\[
 M_n\gg_q B_0^{1-\alpha_q}u^{\alpha_q}.
\]
Indeed, take an independent suffix of \(l\) gaps, writing \(X_{n+l}=X_n+q^n 2^{-S_n}X'_l\). Prescribe all suffix gaps equal to 1 at cost \(2^{-l}\), so \(a_l=[X'_l]_{q^l}\) is fixed. On the resulting event the angle
\[
 Y=2^L[X_{n+l}]_{q^{n+l}}/q^{n+l}\pmod 1
   =(U_n+a_l)/q^l\pmod 1
\]
lies within \(\delta=B_0/q^l\) of \(a_l/q^l\). This equality uses that \(2^L X_n\) is an ordinary integer on the event. Choose
\[
 l=\left\lceil\frac{\log(32 B_0/u)}{\log(q/2)}\right\rceil,\qquad
 D=\lfloor 1/(2\delta)\rfloor,\qquad
 g(y)=\left|D^{-1}\sum_{j=0}^{D-1} e(j(y-a_l/q^l))\right|^2.
\]
Then \(g\) is at least \(4/\pi^2\) on that interval by the sine quotient. Its Fourier coefficients have absolute sum one and its mean is \(1/D\). Every nonconstant frequency \(r\) satisfies \(0<|r|<q^l\), so \(|F_{n+l}(2^Lr)|\le M_{n+l-v_q(r)}\le M_n\). Positivity off the event gives
\[
 M_n\ge \frac{4}{\pi^2}2^{-l}u-1/D\gg 2^{-l}u,
\]
since \(1/D\le4B_0/q^l\le 2^{-l}u/8\). This proves the lemma. In particular one never discards a potentially cancelling phase for free.

[P] **Three.** Take \(L=\lfloor cn\rfloor\). The exact mass \(2^{-L}\binom{L-1}{n-1}\) is \(\asymp n^{-1/2}\rho_*^n\) by Stirling, since rounding \(cn\) changes the entropy exponent by \(O(1)\). Conditionally the reversed gap vector is uniform over compositions of \(L\). At least a fraction \(1/n\) satisfy \(R_j\le jL/n\) throughout. Indeed, rotate after a maximum of the partial sums of \(H_i-L/n\), then use rotation invariance, allowing repetitions. On that event \(U_n\le n/3\). The lemma with \(B_0=n\) and \(u\gg n^{-3/2}\rho_*^n\) proves the first inequality.

[P] **Five.** Take \(L=2n\). There are absolute \(B_0,c_0>0\) such that
\[
 \Pr(R_n=2n,\ U_n\le B_0)\ge c_0 n^{-1/2}.
\]
Indeed \(\Pr(R_n=2n)=2^{-2n}\binom{2n-1}{n-1}\asymp n^{-1/2}\) by Stirling. For \(v\ge1\), \(\sup_s\Pr(R_v=s)\ll v^{-1/2}\) by the same formula \(2^{-s}\binom{s-1}{v-1}\) and the ratio of consecutive terms. Choose \(0<\theta<1\) small enough that \(b=\mathbb E(2^{H_1}/5)^\theta<1\), possible by the negative log mean \(\log(4/5)\). Subadditivity, conditioning on the first \(j-1\) gaps and summing give
\[
 \mathbb E[U_n^\theta;R_n=2n]\ll
 \sum_{j=1}^n b^{j-1}(n-j+1)^{-1/2}\ll n^{-1/2}.
\]
This proves the assertion by Markov's inequality and hence the second bound by the lemma.

### Exhaustive primitive census

[C] In each column pair the only winners are \(\pm r\) modulo \(q^n\) and \(D=\lfloor10^9 M_n\rfloor\). The exact maximum is the modulus of the finite expression above at \(r\). The scan compares integer enclosures for every conjugate pair.

| \(n\) | \(r\), 3 | \(D\), 3 | \(r\), 5 | \(D\), 5 |
|---:|---:|---:|---:|---:|
|1|1|577350269|1|609338510|
|2|4|377923631|12|418178852|
|3|8|252236837|48|302858934|
|4|16|176998876|96|244814060|
|5|32|129273571|384|190556956|
|6|64|96106391|768|163772424|
|7|256|75870038|1536|134729564|
|8|512|60890739|6144|117936613|
|9|1024|48026153|24576|105493803|
|10|4096|38278317|98304|94125347|
|11|8192|31944189|196608|85075768|
|12|16384|26458169|||
|13|65536|22052426|||
|14|131072|19127990|||
|15|262144|16284484|||
|16|1048576|14409493|||

[C] At three the depth ratios \(M_{n}/M_{n-1}\) are between \(0.65\) and \(0.66\) at \(n=2\) and between \(0.88\) and \(0.89\) at \(n=16\). At five the corresponding intervals are \((0.68,0.69)\) at 2 and \((0.90,0.91)\) at 11. [H] The ratios alone do not decide the asymptotic law at three or the optimal power at five.

[P] **Certificate for `fourier.c`.** The order of 2 modulo \(q^n\) is \(b_n\). It has order \(q-1\) modulo \(q\) by inspection and \(v_q(2^{q-1}-1)=1\), increasing by exactly one with each \(q\)-th powering by binomial expansion. Hence one traverses all units by doubling, with the second half the negatives of the first. Store the first half in order, retrieving the parent by exponent reduction and conjugation. At each level start 64 inverse doublings before residue 1 with value zero and use the recurrence for \(F_n(2r)\). The initial error costs at most \(2^{-64}\) on reaching residue 1.

[P] Let \(B=2^{60}\). All coordinates carry denominator \(B\), with divisions truncated toward zero. Machin's identity \(\pi/2=8\arctan(1/5)-2\arctan(1/239)\) follows by tangent addition and the quadrant. Alternating sums of 16 and 6 terms give error below \(150/B\) including truncation, as each omitted first term is below \(1/B\). Nearest-quadrant reduction therefore costs at most \(76/B\) in the reduced angle and gives absolute argument below \(0.786\). The sine and cosine series through degrees 21 and 20 have remainders below \(1/B\). At the represented argument, each term error in units \(1/B\) propagates with factor at most \(1/2\) and gains at most three from rounding the square and the two divisions, since exact terms have modulus at most one. Six units per term suffice. Thus the complex error of each tabulated root is below \(256/B\). Multiplying a stride-4096 root by a remainder root gives error below \(520/B\), using \(\sqrt2/B\) for rounding a complex product.

[P] Inductively the parent error is at most \(1024(n-1)/B\). Multiplication by the phase adds at most \(524/B\) to it. Averaging with the preceding iterate halves the old error and adds half this product error plus at most \(2/B\). Geometric summation including warmup gives error below \(1024n/B\). Thus the reported integer squared scores differ from \(B|F_n|^2\) by less than \(4096n\). Signed 128-bit intermediates suffice, since represented complex coordinates are bounded by \(2B\), the largest arctangent denominator is below \(2^{105}\), and the final square comparisons use at most \(B(10^9+1)^2\). Residue operations fit signed 32 bits and coordinate sums signed 64 bits. [C] The best lower endpoint exceeds every competing upper endpoint where a second pair exists, and both winning endpoints have the same integer billionths after square root. The final levels checked 14,348,907 and 19,531,250 pairs respectively. Raw top scores and runners-up are in `fourier.txt`, with \(-1\) marking no competitor.

### A polynomial upper bound at five

[P] In the other direction,
\[
 M_n(5)\ll n^{-\log_5(3)/4}.
\]
Here are details of the clock and counting estimates, adapting [R: [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md), Theorems 15.5 and 15.12(c)] to five.

[P] Let \(d_j\) be the residue law at depth \(j\). For a fixed residue \(x\) let \(l_s\) count words with that residue and total \(s\), so \(d_j(x)=\sum_s2^{-s}l_s\). For small fixed \(\eta>0\), put \(A=\sum_s4^{-s}l_s^{2+\eta}\). Then \(d_j(x)^2\ll_\eta A\). For \(0<A<\infty\), every occupied \(s\) is at least \(\log_4(1/A)\), and inserting \(l_s\le(A4^s)^{1/(2+\eta)}\) gives a geometric series. The endpoint cases are automatic.

[P] Within each such fiber the real values \(U_j\) are separated by at least one. Indeed the integer \(2^s X_j\) is fixed modulo \(5^j\), and together with \(s\) determines the word. Subtract \(5^{j-1}\) and read the final gap from the dyadic valuation, then divide out that power of two and recurse until the first gap is determined by the total. Thus \(l_s^{2+\eta}\ll\sum_{\rm fiber}(1+U_j)^{1+\eta}\). Summing the preceding bound over residues gives
\[
 \sum_x d_j(x)^2\ll 3^{-j}\mathbb E_* (1+U_j)^{1+\eta}\ll 3^{-j},
\]
where the independent tilted gaps have masses \(3\cdot4^{-g}\). The moment is bounded by Minkowski applied to the reversed series because \(\mathbb E_* (2^G/5)=3/5<1\), still strictly below one with exponent \(1+\eta\) by continuity.

[P] Take \(j=\lfloor\tfrac12\log_5 n\rfloor\) for large \(n\), and split off the final \(j\) gaps. Then
\[
 |F_n(r)|\le \mathbb E|F_j(r2^{-S_{n-j}})|.
\]
The unimodal total \(S_{n-j}\) has maximum atom \(O(n^{-1/2})\) by the negative binomial estimate above. Its mass on any progression of stride \(b_j\) is at most \(1/b_j+O(n^{-1/2})\), by grouping into consecutive blocks of length \(b_j\) and bounding the sum of within-block oscillations by twice the maximum atom. For primitive \(r\) the powers traverse the full unit group. Cauchy–Schwarz and finite Parseval therefore give \(|F_n(r)|^2\ll5^{-j}\sum_{v\bmod5^j}|F_j(v)|^2=\sum_x d_j(x)^2\ll3^{-j}\) up to the same absolute factor. Combined with the lower bound this proves \(-\log M_n(5)=\Theta(\log n)\).

### A stronger lower bound using many centers

[P] In the projection lemma fix \(1\le s<\log_2 q\), and put
\[
 D(s)=s\log2,\qquad H(s)=s\log s-(s-1)\log(s-1),\qquad
 \alpha_q(s)=1+\frac{D(s)-H(s)/2}{\log q-D(s)}
\]
with \(0\log0=0\). Replacing the projection exponent by \(\alpha_q(s)\) costs a factor \(B_0^{-1/2}(1+\log(B_0/u))^{-3/4}\) on its right. In particular
\[
 \liminf M_n(3)^{1/n}\ge\rho_*^{\inf_s\alpha_3(s)},\qquad
 \limsup\frac{-\log M_n(5)}{\log n}\le\tfrac12\inf_s\alpha_5(s).
\]
These improve both single-center exponents since \(H'(1+)=+\infty\).

[P] Choose \(l=\lceil\log(32B_0/u)/(\log q-D(s))\rceil\). Among suffixes with total \(\lfloor ls\rfloor\), keep the rotations with reversed partial sums below their chord. Their number is \(\gg_s l^{-3/2}\exp(lH(s))\) by the composition and rotation count above. Their real \(U_l\) are bounded by a constant depending only on \(s,q\), by a geometric series. At this fixed total, distinct words in the same residue have \(U_l\)'s separated by at least one by numerator decoding. Thus we may retain \(K\gg_s l^{-3/2}\exp(lH(s))\) distinct centers \(a/q^l\), one word per center. Sum the translated kernels \(g\) over those centers. The event contribution is at least \((4/\pi^2)K e^{-lD(s)}u\), and the constant term is at most \(4KB_0/q^l\le K e^{-lD(s)}u/8\).

[P] The Fourier absolute sum of the test is \(O(\sqrt{K B_0})\) by Cauchy–Schwarz with the triangular weights and orthogonality on \(q^l\). The dependence on \(B_0\) is harmless for the two rate assertions. More precisely the argument gives
\[
 M_n\gg_s B_0^{1/2-\alpha_q(s)}u^{\alpha_q(s)}
 (1+\log(B_0/u))^{-3/4}.
\]
Indeed the weights sum to one, are at most \(1/D\), and the squared exponential sums of the centers over one period sum to \(q^l K\). This proves the displayed rate conclusions with \(B_0=n\) at three and \(B_0=O(1)\) at five.

[H] At three, exponential and strictly subexponential superpolynomial decay both remain consistent with the proof. In particular no \(\exp(-o(n))\) floor is asserted. The finite-depth ratios are evidence about the tested range only.


## C141. Analytic scalars, a defective eigenvalue and the fate of the moments

### Which local operator exists?

[P] Use the complete field \(\mathbb C_q\), \(v_q(q)=1\), \(|q|_q=q^{-1}\). A real parameter is not automatically a local scalar. We use either a specified \(p=1-h\) with \(|h|_q<1\), or the **coefficientwise rational specialization** at \(p=1/2\). The literal series for nonzero \(p\) requires \(|h|_q<1\) even on the constant 1. At fairness every summand there is a unit. Define
\[
 A_r=\left\{ f=\sum_{k\ge0}c_kx^k:\ |c_k|_q r^k\longrightarrow0\right\},
 \qquad \|f\|_r=\sup_k|c_k|_q r^k,
 \qquad b_k=\frac{p}{2^k-1+p}.
\]
[P] The geometric sum on a single monomial gives
\[
 Sx^k=b_k(1+qx)^k,\qquad
 s_{ik}=[x^i]Sx^k=\binom ki q^i b_k,\qquad
 \lambda_k=s_{kk}=q^k b_k.
\]
For the fair specialization these polynomial identities **define** \(S\), with \(b_k=1/(2^{k+1}-1)\). This prescription makes no assertion of analytic dependence on the parameter near fairness. In fact the coefficient poles \(p=1-2^k\) accumulate there along \(k=(q-1)q^j-1\).

[P] **Theorem A.** The precise radii of boundedness and complete continuity coincide. They are \(r\ge1\) for the literal law and \(r>1\) for the fair specialization. On those spaces,
\[
 \begin{split}
 \|S\|_r&=\sup_{k\ge0}|b_k|_q\max(r^{-1},q^{-1})^k,\\
 \sigma(S)&=\{0\}\cup\{\lambda_k:k\ge0\},\\
 \det(1-zS)&=\prod_{k\ge0}\left(1-\frac{p q^k z}{2^k-1+p}\right).
 \end{split}
\]
Every nonzero spectral value is algebraically simple except at \((q,p)=(3,1/2)\), where 1 has a single Jordan block of size two. Zero is in continuous spectrum, with injectivity and dense proper range.

[P] **Proof.** For the literal law \(|b_k|_q=1\). All branch substitutions have norm one for \(r\ge1\) and the series converges in operator norm. At fairness put
\[
 \delta_q(k)=
 \begin{cases}1+v_q(k+1)&q-1\mid k+1,\\0&\text{otherwise}.\end{cases}
\]
Here 2 has order \(q-1\) modulo \(q\), and \(v_q(2^{q-1}-1)=1\) for both primes. Raising an element of \(1+q\mathbb Z_q\) other than 1 to the \(q\)-th power increases its distance valuation from 1 by one, while exponents prime to \(q\) preserve that valuation, by the binomial formula. Thus
\[
 v_q(2^{k+1}-1)=\delta_q(k),\qquad
 v_q(\lambda_k)=k-\delta_q(k),\qquad
 |b_k|_q\le q(k+1).
\]
The exact norm follows from the images of the monomials, since the two extreme coefficients attain the binomial norm bound. Their constant terms prohibit \(r<1\), and \(\delta_q((q-1)q^j-1)=1+j\) prohibits \(r=1\) at fairness. This also rules out a bounded fair continuation on the continuous functions, whose monomials have supremum norm one.

[P] Output row \(i\), including its factor \(x^i\), has norm at most
\[
 q^{-i}\sup_{k\ge i}|b_k|_q r^{i-k}\le C_r(i+1)q^{-i}.
\]
The sum of these real rank-one norm bounds converges. Truncation to output degrees below \(N\) gives finite rank approximants with error tending to zero. The polynomial subspace of degrees below \(N\) is invariant and the quotient norm of the induced operator tends to zero. Hence for any fixed nonzero spectral parameter, a large enough quotient block is invertible after subtracting the parameter, by a Neumann series. All eigenvectors and generalized eigenvectors there must come from the polynomial block. The finite rank determinants are its triangular products, converging uniformly on bounded \(z\)-disks since \(\lambda_k\to0\). Equivalently, in the Serre determinant expansion the principal minors are precisely the products of the corresponding diagonals. This proves the asserted Fredholm formula. Complete continuity here means norm approximation by finite rank operators.

[P] For the zero parameter write \(Sf(x)=g(1+qx)\) with \(g(x)=\sum b_k c_kx^k\in A_1\). Translation by 1 is invertible on \(A_1\) and substitution by \(qx\) injective, so \(S\) is injective. Its range contains all polynomials. The row bound excludes a series with \(q^{-1-i/2}<|c_i|_q r^i\le q^{-i/2}\) for every \(i\), obtainable by choosing powers of \(q\). For the literal law, the diagonal valuations are distinct. At fairness compare the rational numbers using their ordinary real order. Consecutive ratios are \(q(2^{k+1}-1)/(2^{k+2}-1)\), strictly greater than one except when \(q=3,k=0\). There
\[
 S1=1,\qquad Sx=x+1/3,\qquad \lambda_2=9/7.
\]
This proves the multiplicities and the Jordan assertion.

### Eigenpolynomials and the continuous space

[P] For every simple diagonal, the unique monic eigenpolynomial \(P_n=\sum_{i=0}^n c_{in}x^i\) is given by
\[
 c_{nn}=1,\qquad
 c_{in}=\sum_{i=i_0<i_1<\cdots<i_l=n}
     \prod_{a=0}^{l-1}\frac{s_{i_a i_{a+1}}}{\lambda_n-\lambda_{i_a}}
 \quad(i<n).
\]
Indeed the triangular equation is \((\lambda_n-\lambda_i)c_{in}=\sum_{j>i}s_{ij}c_{jn}\). In the exceptional block take \(1,3x\) as a Jordan chain. For the literal law the coefficients of each \(P_n\) are integral since both numerator entries and denominator in each factor are divisible by \(q^{i_a}\), with denominator valuation exactly \(i_a\). The monic triangular change of basis and its inverse preserve the weighted norm on polynomials for \(r\ge1\), hence extend as isometries to the completion. This gives an eigenbasis there.

[P] For \(p\ne0,1\) these polynomials cannot be an ordinary Appell system. A degree-one eigenpolynomial \(x+c\) needs \(c(\lambda_1-1)=b_1\). A monic quadratic with derivative \(2(x+c)\) would need \(q b_2=c(\lambda_2-\lambda_1)\). Eliminating \(c\) forces \(b_2=b_1^2\), contradicted by
\[
 b_2-b_1^2=\frac{p(1-p)}{(3+p)(1+p)^2}.
\]
In the defective case even the degree-one eigenpolynomial fails to exist.

[P] **Theorem B.** On \(C(\mathbb Z_q,\mathbb C_q)\) with \(|h|_q<1\),
\[
 \sigma(S)=\{1\}\cup\{\lambda:|\lambda|_q<1\}.
\]
Every spectral point is an eigenvalue. For the proof, \(S\) has norm one and \(S^n f\) is constant when \(f\) factors through residues modulo \(q^n\), since each branch has slope of valuation one. Uniform approximation gives \(S^n f\to L(f)1\) for a unique normalized bounded invariant functional \(L\). On its kernel \(\sum_{j\ge0}\lambda^{-j-1}S^j f\) converges with norm at most \(\|f\|\) for \(|\lambda|_q=1\), giving the inverse of \(\lambda I-S\) there. Split off constants and use the norm series outside the unit ball. For the interior, set \((Jf)((1+qx)/2)=f(x)\), zero off this clopen image. Then \(SJ=pI+E\) with \(\|E\|\le |h|_q<1\), so \(B=J(SJ)^{-1}\) is a norm-one right inverse. Any nonzero \(v\) supported on \(q\mathbb Z_q\) satisfies \(Sv=0\). The convergent series \(\sum_{j\ge0}\lambda^j B^jv\) is a nonzero eigenvector by dominance of its first term. The right inverse also excludes complete continuity, since the identity on this infinite dimensional space cannot be approximated within norm less than one by a finite rank operator.

### Closed moments and the resonance at fairness

[P] Write \(m_k=L(x^k)\) where the normalized invariant functional exists, and otherwise start with formal rational functions of \(p\). In particular these are local or formal moments, with no interpretation as integrals of \(\mathbb C_q\)-valued polynomials against an ordinary real probability. Set \(D_j=2^j-1-p(q^j-1)\). Stationarity on the monomials gives
\[
 m_0=1,\qquad D_k m_k=p\sum_{j<k}\binom kj q^j m_j.
\]
[P] The following closed forms cover both primes and in fact all orders. For a permutation \(\pi\) of \(1,\ldots,k\), let \(B(\pi)=\{i<k:\pi_i>\pi_{i+1}\}\) with indices beginning at 1, and \(\operatorname{maj}(\pi)=\sum_{i\in B(\pi)}i\). Then
\[
 \boxed{\displaystyle
 m_k=\frac{pN_k(p)}{\prod_{j=1}^k D_j},\qquad
 N_k(p)=\sum_{\pi\in\mathfrak S_k}q^{\operatorname{maj}(\pi)}
 p^{|B(\pi)|}\!
 \prod_{i\in\{1,\ldots,k-1\}\setminus B(\pi)}(2^i-1+p).}
\]
Indeed expanding the recurrence along an increasing chain of internal indices \(A\subseteq\{1,\ldots,k-1\}\) supplies a product of binomials. This is the multinomial coefficient of its successive spacings including the two endpoints 0 and \(k\), counting permutations increasing within each block, exactly those with \(B(\pi)\subseteq A\). On clearing denominators and removing the initial \(p\), a selected index contributes \(p q^i\), an unselected index \(D_i\). Summing over optional indices replaces each by \(D_i+p q^i=2^i-1+p\).

[C] Explicitly, the eight numerators \(N_k\) for \(q=3\) have these coefficients in increasing powers of \(p\). The certificate verifies both primes by independent permutation and polynomial computations.

| \(k\) | \([p^0]N_k,\ldots,[p^{k-1}]N_k\) |
|---:|---|
|1|1|
|2|1, 4|
|3|3, 40, 52|
|4|21, 778, 3296, 2080|
|5|315, 30510, 330460, 689960, 251680|
|6|9765, 2408580, 60381820, 317047680, 394985760, 91611520|
|7|615195, 381751020, 20954868480, 246181196800, 775415832240, 640944857280, 100131391360|
|8|78129765, 121291977870, 14067998377020, 346131272083240, 2418262637781760, 5133011292407040, 3008160746106880, 328430963660800|

[P] For literal averaging the \(D_k\) are units and all \(m_k\) are units by induction. At \(q=5,p=1/2\), \(v_5(m_k)=-\delta_5(k)\) for all \(k\ge1\). In fact \(\delta_5(k)<k\), so the denominator \(2^{k+1}-1-5^k\) has valuation \(\delta_5(k)\), and in the numerator only \(j=0\) is a unit, by induction. The moments have at most linear growth in local norm, defining the unique normalized invariant functional on \(A_r\), \(r>1\), by polynomial density.

[P] At \(q=3,p=1/2\), **there is no normalized invariant functional even on polynomials**. Applying it to \((S-I)x=1/3\) gives a contradiction. Already \(m_1=p/(1-2p)\) has a pole, and every \(m_k\) with \(k\ge1\) has a simple pole because \(D_1=1-2p\), the other factors are nonzero and \(N_k(1/2)>0\). Consequently \(v_3(m_k(1/2))\) is undefined. [R: [Dossier #35](./syracuse-operator-and-bijective-collatz.md), §8, (16), independent-offset operator] The regularized (formal) independent-offset moments, obtained there by the same triangular recursion although the literal fair series diverges, instead have finite valuations \(-1-v_3(k+1)\) at odd orders and \(-1\) at positive even orders.

### A replacement valuation theorem

[P] **Theorem C.** With \(q=3\), use the Laurent coordinate \(u=1-2p\) and write
\[
 m_k=R_k/u+F_k+O(u),\qquad R_0=0,\quad F_0=1.
\]
For every \(k\ge1\),
\[
 v_3(R_k)=1+v_3(k)-\delta_3(k),\qquad
 v_3(F_k)=
 \begin{cases}
 0 & k\text{ even},\\
 -1 & k\equiv3\pmod 6,\\
 -1-2v_3(k+1) & k\equiv5\pmod 6,\\
 v_3(t-\tau) & k=1+6t.
 \end{cases}
\]
Here \(\tau\) is a single, effectively specified element of \(1+3\mathbb Z_3\) given below. Thus even after subtracting the pole, a single congruence class contains arbitrarily high positive valuations. The residues \(R_k\) define an invariant functional of mass zero by taking the polar coefficient in stationarity. The finite parts depend on the stated coordinate and do not furnish normalized stationarity.

[P] **Proof.** Put \(A_k=2^{k+1}-1-3^k\). We have \(R_1=1/2,F_1=-1/2\), and for \(k\ge2\) coefficient comparison gives
\[
 A_kR_k=\sum_{1\le j<k}\binom kj3^jR_j,\qquad
 A_kF_k=\sum_{0\le j<k}\binom kj3^jF_j-(2^{k+1}-2)R_k.
\]
In the second equation the subtracted coefficient is \(A_k+3^k-1\), since \(2D_k=A_k+(3^k-1)u\). For \(k\ge2\), \(\delta_3(k)<k\), so \(v_3(A_k)=\delta_3(k)\). In the first sum the term \(j=1\) has valuation \(1+v_3(k)\). Every later term has valuation at least \(1+v_3(k)+j-\delta_3(j)\), using induction and \(j\binom kj=k\binom{k-1}{j-1}\). This proves the residue law.

[P] In the second sum the constant term is 1 and all other terms are divisible by 3 provided \(j+v_3(F_j)\ge1\) for earlier positive indices. This inequality will propagate. For even \(k\), the correction has positive valuation, giving a unit. For \(k\equiv3\pmod6\), the correction again has positive valuation and the denominator has valuation one. For \(k\equiv5\pmod6\), the correction has valuation \(-v_3(k+1)<0\) and dominates, giving the stated value. For \(k\equiv1\pmod6\), \(k>1\), the residue formula before taking valuations gives \(R_k\equiv(k/2)/(A_k/3)\equiv1/2\pmod3\), since \(2^{k+1}=4\cdot64^{(k-1)/6}\equiv4\pmod9\). Thus the correction is \(1\pmod3\), proving integrality of \(F_k\) on this class. These bounds indeed imply \(j+v_3(F_j)\ge1\). For the potentially smallest case \(j\equiv5\pmod6\) use \(2v_3(j+1)\le j-2\), directly at 5 and by \(3^{(j-2)/2}>j+1\) for \(j\ge11\).

[P] To resolve the cancellation on the last class set \(x=1+6t\) for \(t\in\mathbb Z_3\), and define restricted power series in \(t\) by
\[
 V=\frac{4\cdot64^t-1}{3},\qquad
 L=\sum_{j\ge1}\binom{x}{j}3^{j-1}R_j,\qquad
 W=1+\sum_{j\ge1}\binom{x}{j}3^jF_j.
\]
For integer \(t\ge0\) put the diagonal terms back in the recurrences to obtain \(VR_x=L\) and
\[
 F_x=\frac{V W-(3V-1)L}{3V^2}.
\]
These identities also hold at \(x=1\) directly. We check the series and the cancellation coefficientwise. In the binomial polynomial the numerator contains at least \(\lfloor j/3\rfloor\) factors divisible by 3 coefficientwise. The loss from the factorial is therefore at most \(\sum_{i\ge2}\lfloor j/3^i\rfloor\le j/6\). For \(j=2,\ldots,8\) there is no loss and both summands have valuation at least two. For \(j\ge9\), \(v_3(j+1)\le j/4\), since \(3^{j/4}>j+1\) there. The bounds already proved give a coefficient valuation at least \(j/3-1\) for both summands. This proves convergence in the unit Tate algebra and gives \(L\equiv x/2, W\equiv1-3x/2\pmod9\). Expanding \(64^t=(1+63)^t\) gives \(V\equiv1+3t\pmod9\), as all terms from degree two in the binomial expansion have valuation at least three after division by 3.

[P] Hence the integral restricted series
\[
 J(t)=\big[V W-(3V-1)L\big]/3
       \equiv -1/2+2t\pmod3
\]
has a unique zero \(\tau\in1+3\mathbb Z_3\). Indeed \(J(t)-J(s)\) is \((t-s)\) times a unit congruent to 2, by the coefficient congruence. There is exactly one lift of the root at every successive power of 3 by varying the next digit. Completeness gives existence, and \(v_3(J(t))=v_3(t-\tau)\). Since \(V\) is a unit this proves the formula. None of the finite parts vanishes at an integer order. For \(k\ge2\), logarithmic differentiation in \(u\) of \(u m_k\) at zero gives
\[
 \frac{F_k}{R_k}
 =-1-\frac{N'_k(1/2)}{2N_k(1/2)}
 +\sum_{j=2}^k\frac{3^j-1}{3^j-2^{j+1}+1}>0
\]
in real order. The derivative ratio is at most \(k-1\) by nonnegative coefficients. The first summand of the sum is 4 and every later one exceeds 1. This also shows \(\tau\) cannot be a nonnegative integer.

[C] The certificate `tate.py` checks all three parameter choices \(1/2,1/(q+1),2/(q+2)\) at each prime for the triangular equations through degree 16, checks the Laurent values below by a second method using polynomial derivatives, and tests the valuations through order 64. It lifts the unique root to
\[
 \tau\equiv46132375050658\pmod{3^{30}}.
\]
[P] For this computation at nonnegative integer trial arguments the binomials are integral. Omitted terms with \(j\ge65\) have valuation at least \(j/2-1\) before division by 3, by the same bounds without the factorial loss. Thus truncating after 64 suffices modulo \(3^{30}\) for \(J\).

| \(k\) | [C] \(R_k\) at 3 | [C] \(F_k\) at 3 | [C] \(v_3(F_k)\) | [C] \(m_k(1/2)\) at 5 |
|---:|---:|---:|---:|---:|
|1|1/2|−1/2|0|−1/2|
|2|−3/2|−7/2|0|2/9|
|3|3|35/3|−1|−61/660|
|4|−249/50|−6077/250|0|361/9801|
|5|556/75|56069/1350|−3|−427601/30010662|
|6|−154611/15050|−20497142/323575|0|418017503/77517539946|
|7|2342602/173075|429938094231/4792792900|2|−3461659986901/1724654524455720|
|8|−17987677647/1047103750|−528692802345875021/4385705053056250|0|6201383830696321/8410148439418984401|


# II. C142 · Damage in binary spacetime

## Pre-impact geometry and the law of the overshoot

[P] For odd \(a,d\) in the specified list take the shortcut \(T(x)=x/2\) for even \(x\), \((ax+d)/2\) for odd \(x\). In this part \(a\) denotes a multiplier. On \(\mathbb Z_2\) take Haar input unless indicated, and index bits from zero. On a word of length \(t\) with ones at \(i_1<\dots<i_J\) the exact identity is
\[
 2^t T^t x=a^Jx+dQ,\qquad Q=\sum_{l=1}^J2^{i_l}a^{J-l}.
\]
Induction proves it. Changing the next free input bit toggles the next parity since \(a\) is odd. Thus the words and residues are bijective, each word has probability \(2^{-t}\), and the current arm conditional on its word is Haar. In particular \(J=K_t\sim{\rm Bin}(t,1/2)\).

[P] Orient the pair by clearing bit \(k\) on the first input. Write that input as \(u+2^{k+1}Z\), \(0\le u<2^k\), with \(Z\) Haar independent of \(u\). For \(t\le k\) the two words agree. Put \(s=k-t,\ A=a^J,\ l=\lfloor\log_2 A\rfloor\). In the original orientation
\[
 T^t(x\oplus2^k)-T^t(x)=(-1)^{x_k} A2^s,\qquad R_t=s.
\]
Drop the common low \(s\) bits. The first remaining arm is \(e+2V\), \(e=\operatorname{bit}_s(T^t u)\), with \(V\) Haar given \(u\), since the high tail is multiplied by the odd unit \(A\). The second is \(1-e+2(V+B)\) with \(B=(A-1)/2+e\). This one-bit dependence is essential. Finite laws need not agree across offsets.

[P] **Theorem 142.1.** Almost surely the pre-impact XOR has finite support and \(L_t=s+l+G_t\) with \(G_t\ge0\). In fact
\[
 \Pr(G_t\ge g\mid u)=\frac{B}{2^{l+g-1}}\quad(g\ge1).
\]
Adding a fixed positive integer to a Haar tail creates an infinite carry only on a null set. For finite damage the ordinary absolute difference is bounded by the XOR, proving the lower edge bound. A change in or above bit \(l+g\) after dropping the common bits occurs exactly when \(V+B\) overflows the lower \(l+g-1\) bits of \(V\). Here \(B\le2^l\), so counting proves the formula, including \(B=0\). For arbitrary binary integers an infinite XOR is possible, for instance at impact for the minus map at \(k=1\) with first input \(-1/3\equiv1\pmod4\), impact arms \(-1,2\). The edge claims with finite logarithms are probabilistic.

[P] Put \(\alpha=\log_2 a\). The law of \(\{J\alpha\}\) tends to uniform because each fixed nonzero Fourier coefficient is \(((1+e(r\alpha))/2)^t\to0\) by irrationality. Thus \(B/2^l=2^{\{J\alpha\}-1}+O(a^{-J})\) has limiting mean \(1/(2\log2)\) since the only discontinuity on the circle has measure zero. Uniform geometric domination gives
\[
 \Pr(G_t=0)\to1-\frac1{2\log2},\qquad
 \Pr(G_t=g)\to\frac{2^{-g}}{2\log2}\ (g\ge1),\qquad
 \mathbb E G_t\to\frac1{\log2}.
\]
Along every fixed deterministic choice \(k=k(t)\ge t\) the tail bound gives \(G_t=O(\log t)\) almost surely by summability. Hence \((R_t-k)/t=-1,\ (L_t-k)/t\to\alpha/2-1\) almost surely by the strong law. The sign switches at multiplier 4. These are displacement velocities relative to the initially flipped bit. For fixed integer \(x\) on a cycle of odd frequency \(\alpha_0\) the odd count instead has slope \(\alpha_0\).

### Damage mass as a digit observable

[P] For \(b\ge0\) integral define
\[
 f(y)=2\operatorname{dist}(y,\mathbb Z),\qquad
 \Psi(b)=\sum_{i\ge1}f(b/2^i).
\]
The exact conditional mean is \(1+\Psi(B)\), since the probability of changing bit \(i-1\) is the relative symmetric difference of the two translated half circles modulo \(2^i\). The contribution beyond the bit length is a geometric tail. The identity \(1+\Psi(A/2)=\Psi(A)\) for odd \(A\) uses the same convergent series at a half-integer. Thus
\[
 \left|\mathbb E H_t-\mathbb E\Psi(a^J)\right|\le1
\]
by the Lipschitz bound on each summand. This controls the error for every \(k\ge t\).

[P] There is also conditional concentration. For the addition of \(B\), write the outgoing carry as the upper bit of the sum of the current digit of \(B\), a fair input digit and the incoming carry. Under the same future bits, two different incoming carries remain different one step later with probability \(1/2\). A flip indicator depends only on the incoming carry and fixed digit. Thus conditioning through a digit changes the expected indicator \(j\) digits ahead by at most \(2^{1-j}\). Summing covariances through the bit length and bounding the remaining geometric tail in second moment gives \(\operatorname{Var}(H_t\mid u)=O(1+l)\). In particular \(H_t/t-\Psi(a^J)/t\to0\) in mean square.

[P] **Theorem 142.2 (a sharp barrier for invariant digit statistics).** Put
\[
 \nu_t=\frac{1}{\mathbb E(l+1)}
 \mathbb E\sum_{i=1}^{l+1}\delta_{\{a^J/2^i\}}
\]
on the circle. Every subsequential limit is invariant under both multiplication by 2 and multiplication by \(a\). Along that subsequence
\[
 \frac{\mathbb E H_t}{t}\to\frac{\alpha}{2}\int f\,d\nu,\qquad
 0\le\int f\,d\nu\le
 \begin{cases}3/5&a=3,\\2/3&a=5.\end{cases}
\]
The same integral is the subsequential mean density per \(J\alpha\) conditional on \(J>0\), by binomial concentration and the uniform conditional mean bound \(O(1+J)\).

[P] Multiplication by 2 telescopes up to two endpoints. Multiplication by \(a\) replaces \(J\) by \(J+1\) up to boundedly many endpoints. The shifted binomial has total variation \(O(t^{-1/2})\) from the original by unimodality and the maximal atom, which suffices even for sums of length \(O(t)\). The missing geometric tail in \(\Psi\) is bounded. For 3 take five points \(0,x,2x,3x,4x\) and for 5 take three points \(0,x,2x\). Every positive pair difference multiplier preserves \(\nu\). For a uniformly rotated half circle the probability of separating a given pair is \(f\) of their difference. Each cut separates at most 6 of 10 pairs or 2 of 3 respectively. Integration proves the bounds. They are attained among invariant laws by uniform measure on the nonzero fifths or nonzero thirds, respectively. The origin attains zero and mixtures fill each interval. Consequently joint invariance alone cannot select \(1/2\).

[R: Cinna Davis, [*A near-quadratic bound for binary digit changes*, opening uniform rectangle estimate](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/), proof status in the [accompanying audit](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/audit/)] [H] **Flagged external input (Stage 2, `E1`).** The source is an AI-assisted written partial theorem. Its own audit page records author checks only, with no independent mathematical review and no Lean formalization. Its constant is ineffective because the proof uses the Schlickewei \(S\)-adic Subspace Theorem. We use the following statement from it. For odd \(b>0\), \(a=3,5\), \(M=\lceil512H/\log_2 a\rceil\), at least \(\gg_{a,\epsilon}H^{2-\epsilon}\) pairs \(1\le i\le H,0\le j<M\) have \(\|ba^j/2^i\|_{\mathbb R/\mathbb Z}\ge1/(8a)\), uniformly in \(b\). **Only** the two growth statements in the next paragraph and the polynomial bounds (H5) are conditional on this input. They can be removed without changing the exact identities, Theorem 142.2, the linear healing scale or (H1)–(H2); see the elementary version below.

[P][R: Davis, conditional] Taking \(H=\lfloor c\sqrt t\rfloor\) with \(c\) sufficiently small and \(b=a^{\lfloor t/2\rfloor}\) gives \(\mathbb E H_t\gg_\epsilon t^{1/2-\epsilon}\), since every exponent used has mass \(\gg t^{-1/2}\). Moreover \(\limsup\log\mathbb E H_t/\log t=1\). To see this take \(H=\lfloor cT\rfloor,\ b=a^T\) with \(M\le T/4\). Summing the binomial masses of each used exponent over \(T\le t\le3T\) gives at least a constant from the \(O(\sqrt T)\) central dates. Thus the sum of means is \(\gg_\epsilon T^{2-\epsilon}\), proving the assertion with the trivial linear upper bound.

[H] An exact limit of \(1/2\) per active bit would require \(\int f\,d\nu=1/2\) for every **actual** limit above. This remains unsettled. [P] Even a positive lower limit would imply a positive proportion of exponents with linearly many binary ones in every sufficiently large central window of radius \(C\sqrt t\) for a sufficiently large constant \(C\). Indeed on each run of equal digits the values of \(f\) at successively extended low prefixes decrease geometrically after the first digit of the run. Thus \(\Psi(A)\le 2\,\#\mathrm{runs}(A)+2\le4\,\mathrm{popcount}(A)+4\). Discard the outer binomial tail using the linear bound, then use the maximal atom bound on the central window. Independent fair interior XOR bits would bypass this arithmetic constraint without justification.


[P] A fast exact check of the reduced observable uses the identity
\[
 \Psi(A)=\sum_{r\ge1}2^{-r}\operatorname{popcount}(A\oplus (2^r A)).
\]
For each bit \(i\) of \(A\), the probability of incoming carry in uniform addition equals the binary fraction of its lower bits. The flip probability is this fraction for digit zero and its complement for digit one. Expand the fraction into digits, padding below zero by zeros, then sum. Terms beyond \(r=40\) contribute at most \(2^{-39}\operatorname{popcount}(A)\).

[C] The integer binomial sums in `controls.py` give \(\lfloor10^8\mathbb E\Psi(a^J)/t\rfloor\), with identical floors at the two truncation endpoints. These are values of the reduced statistic, within \(1/t\) of the actual mean rate before rounding.

| [C] \(a\) | 200 | 1000 | 3000 |
|---:|---:|---:|---:|
|3|40870689|39915508|39754438|
|5|59416550|58547993|58040855|


## The physical clock at multiplier three

[P] At impact condition on the low prefix \(u\) as above. The pair is \(X,X+3^J\), where \(J=K_k\) is marginally binomial and \(X\) is uniform on one parity class. For fixed words after impact, a meeting with unequal odd counts fixes at most one input by the affine identity. Countably many such points are null. With equal counts \(r\), a meeting requires \(3^{r+J}=d(Q_X-Q_Y)\). This proves **zero** Haar healing for \(d=5\), even though the real log drift is negative. For \(d=-1\), negate and exchange to reduce to \(d=1\), toggling the prescribed first parity. We work with either prescribed parity, uniformly. Only the initial choice is forced.

[P] **Theorem 142.3.** For both signs let \(\Delta\) be the first synchronous post-impact meeting, \(m_s\) the absolute difference of the two post-impact odd counts, and
\[
 \tau_*=\frac{\log 3}{\log(4/3)},\qquad
 A_k=\mathbb E\#\{s:m_s=0,\ m_{s+1}=1\}.
\]
Use the appropriate sign's law for \(A_k\). Every bit position heals simultaneously for almost every input. The clock satisfies
\[
 \begin{split}
 &\Pr(\Delta\le(\tau_*-\epsilon)k)\ll_\epsilon e^{-c_\epsilon k},\\
 &\Pr(\Delta>n)\ll \min(1,\sqrt{(k+1)/n}),\quad
   \Delta=\Theta_{\Pr}(k),\quad \mathbb E\Delta=\infty,\\
 &1\le A_k\ll\sqrt{k+1},\qquad
 \Pr(\Delta>n)\sim \frac{2A_k}{\sqrt{\pi n}}\qquad(n/(k+1)\to\infty).
 \end{split}                                                     \tag{H1}
\]
Here and below integer dates are rounded down. For fixed \(C>\tau_*\) and **any** \(\tau_*<c<C\), put \(u_k=\lfloor ck\rfloor\). Then
\[
 \Pr(\Delta>Ck)
 =\mathbb E\operatorname{erf}\left(\frac{m_{u_k}}{\sqrt{(C-c)k}}\right)+o(1),
 \qquad
 \Pr(\Delta>Ck^2)\sim\frac{2A_k}{\sqrt{\pi C}\,k}.                \tag{H2}
\]
The quadratic formula holds for every fixed \(C>0\). Here \(\operatorname{erf}(y)=2\pi^{-1/2}\int_0^y e^{-x^2}\,dx\). For exact finite survival at **any** \(k,n\), the following finite sum, or equivalently the chain below, needs no limit law. For \(n\ge1\) and low prefix \(u\) let \(j=K_k(u), e=T^k(u)\bmod2\) in the original map. Then
\[
 \Pr(\Delta>n)=1-2^{1-k-n}\sum_{u<2^k}
 \sum_{\substack{0\le v<2^n\\v\bmod2=e}}
 1_{K_n(v)=K_n(v+3^j)}1_{T^n(v)=T^n(v+3^j)}.                    \tag{H3}
\]
Both sums start at zero. Equal slopes cancel all higher digits, and a balanced meeting persists. The same identity works for the expanding map with 5 replacing 3 in the shift. In particular a first-time quantile is the first integer where this survival falls below or equals one minus the requested fraction, or infinity if none.

### Excursions, drift and a uniform return estimate

[R: [Dossier #32](./coalescence-and-entire-dynamics.md), C131 §§1–3.2, equations (2), (4)–(10)] The fixed-shift chain, contraction, and positive-level clock method are prior results. We give the details needed for growing initial displacements and the uniform tail calculation.

[P] Orient the larger count arm as \(Y=3^m X+b\), preserving the signed intercept or exchanging at a tie. The other arm is Haar conditional on both past words after the first prescribed parity, since these words are determined by the same length input cylinder. For even \(b\) the two successors have the same level and intercept \(b/2,(3b+1-3^m)/2\). For odd \(b\) the successors are
\[
 (m+1,(3b+1)/2),\qquad
 \begin{cases}
 (m-1,(b-3^{m-1})/2),&m>0,\\
 (1,(1-3b)/2),&m=0 .
 \end{cases}
\]
These follow by substitution. Each choice has probability half after impact's first step. The signed difference in fixed arm labels is then a martingale with jumps of size one at mismatches, and holds otherwise. At \(m>0\) a wait of at least \(v_2(1-3^m)+l\) common steps has probability at most \(2^{-l}\), since the arms must agree modulo the corresponding power of 2 by parity coding. The valuation is at most \(2+v_2(m)\) by squaring. The embedded walk is simple symmetric until first zero.

[P] Let \(D\) denote time to first zero from \(m\ge1\). Uniformly in the intercept,
\[
 \Pr(D>n)\ll \min(1,m/\sqrt n).
\]
Indeed the killed walk mass at \(y>0\) after \(j\) jumps is the difference of the binomial kernels from \(m,-m\) by reflection. For \(j\ge m^2\) it is \(\ll m y(j+1)^{-3/2}e^{-c y^2/(j+1)}\) by telescoping neighboring binomial ratios (for \(y<m\) use symmetry in \(m,y\)). For \(j<m^2\) sum the expected visit costs \(O(1+v_2(y))\) over levels \(y\le 2m\) using at most \(O(m)\) expected visits per level by time \(m^2\), from the free kernel bound. For \(y>2m\) Gaussian decay adds \(e^{-c y^2/m^2}\). This costs \(O(m^2)\) since \(\sum_{y\le u}(1+v_2(y))\le2u\). The later costs through \(n\) jumps total \(O(m\sqrt n)\) by the killed estimate, grouping in blocks of width \(\lceil\sqrt{j+1}\rceil\). This bounds \(\mathbb E(D\wedge n)\) when \(m\le\sqrt n\), proving the assertion.

[P] In fact, uniformly along arbitrary sequences of intercepts,
\[
 \begin{array}{ll}
 \Pr(D>n)=\operatorname{erf}(m/\sqrt n)+o(1)&(m=O(\sqrt n)),\\
 \Pr(D>n)\sim 2m/\sqrt{\pi n}&(1\le m=o(\sqrt n)).
 \end{array}                                                       \tag{H4}
\]
Here are the clock details. Put \(Z=|b|/3^m\). Pathwise \(|Z'-LZ|\le1\) with \(L=1/2,3/2\) according to the lower arm's parity, replacing both by \(1/2\) at a zero-level mismatch. Thus
\[
 \mathbb E[(Z')^\theta\mid m,b]\le r_\theta Z^\theta+1,\qquad
 r_\theta=(2^{-\theta}+(3/2)^\theta)/2<1,\quad0<\theta<1 .
\]
For fixed positive integer shift \(b\) this implies almost sure meeting and survival \(O_\theta((1+b^\theta)/\sqrt n)\) for arbitrarily small \(\theta>0\), as follows.

[P] From zero level take one step and wait until level zero again. This epoch length \(T_0\) has tail \(O(n^{-1/2})\) by the return bound. Iteration gives \(Z_{T_0}\le Z_0\prod L_i+R_{T_0}\), where \(R_{i+1}=L_i R_i+1,\ R_0=0\). The expected stopped product to power \(\theta\) is at most \(r_\theta\) by the supermartingale inequality after step one and Fatou. At deterministic times \(\sup_i\mathbb E R_i^{1/2}<\infty\). On \(2^l\le T_0<2^{l+1}\), Hölder bounds the expected remainder to power \(\theta\) on this event by \(O(2^{2\theta l}2^{-l(1-2\theta)/2})\), summable for \(\theta<1/6\). At epoch dates \(V=Z^\theta\) therefore has drift at most \(-1\) outside a fixed finite set. The expected time in epochs to that set is at most \(V\) by summing stopped drift. For a positive tie \(b>1\) halve if even, or choose \((1,(1-3b)/2)\), halve while even, then go down, reaching absolute intercept at most \((3b+1)/4<b\). From 1 follow \((1,2),(1,1),(0,0)\). Thus a bounded number of epochs from the finite set gives a fixed positive probability of absorption. On failure the unconditional cost of return weighted by failure is bounded by the iterated drift bound. A geometric sum yields expected epochs \(O_\theta(1+|b|^\theta)\). Summing expected durations truncated at \(n\) over epoch starts proves the survival estimate. This argument also gives infinite-horizon almost sure healing for each flip, hence for all by countable intersection.

[P] To prove (H4), stop at zero and count mismatches \(J_n\) through \(n\wedge D\). For starting \(m\le C\sqrt n\), expected visits to any positive level \(y\) through this horizon are at most \(1+\sqrt n\) in jump time. Indeed the expected increment of the absolute distance to \(y\) equals the departure indicator in expectation, and the stopped second moment of displacement is at most \(n\). Physical occupation is at most \(C'(1+v_2(y))(1+\sqrt n)\) in expectation. For locally constant \(0\le P\le1\) on \(\mathbb Z_2\),
\[
 \limsup \frac1n\mathbb E\sum_{i<n\wedge D}P(3^{m_i})
 \le M^{-2}+C''(C+M)\|P\|_2.
\]
Above \((C+M)\sqrt n\) use the maximal inequality. Below it apply Cauchy–Schwarz, the bounded mean square of \(1+v_2(y)\) by counting multiples, and the period \(2^{l-2}\) of 3 modulo \(2^l,\ l\ge3\), from squaring. The latter bounds the limiting average of \(P^2\) over powers by four times Haar average.

[P] With \(f_l(x)=(-1)^{T^l(x)\bmod2}\), the prediction of the parity sign product \(l\) dates ahead is \(\int f_l(x)f_l(3^{m_i}x+b_i)\,dm(x)\) at a live date, continuing both arms. Translate \(x\) by each \(j=0,\ldots,H-1\). Replacing \(f_l(x+j)\) by \(f_l(x)\) costs \(o_l(1)\) for fixed \(H\) by fixed-shift healing. The absolute remaining prediction is bounded by \(P(3^{m_i})\), where
\[
 P(a)=\left\|H^{-1}\sum_{j<H}f_l(\cdot+aj)\right\|_2,\qquad
 \int P(a)^2\,dm(a)=1/H\quad(2^l\ge H).
\]
Indeed a nonzero difference \(a(j-j')\) for random \(a\) is uniform on a subgroup of depth at most \(l\), on each coset of which \(f_l\) has mean zero. Centered prediction errors multiplied by the live indicator have variance of their sum \(O(n(l+1))\) by orthogonality beyond lag \(l\). Shifting the cut by \(l\) costs \(O(l)\). Choose \(M,H,l\) successively large. This proves \(J_n=(n\wedge D)/2+o_{\Pr}(n)\).

[P] When \(m=o(\sqrt n)\), the probability of a fixed tolerance error \(>\epsilon n\) is even \(o(m/\sqrt n)\). Ignore the first \(\lfloor\epsilon n/4\rfloor\) dates. Survival that long has probability \(O_\epsilon(m/\sqrt n)\), and reaching \(M\sqrt n\) costs at most \(m/(M\sqrt n)\) by optional stopping. Apply the uniform clock to the remaining interval and send \(M\to\infty\). Pad the jump signs independently after killing. Physical survival is squeezed, outside the clock error, between walk survival through \(n/2\pm\epsilon n\) jumps. By reflection the latter is the free walk mass in an interval of width \(2m\) about zero with exactly \(m\) points of the correct parity. Stirling's formula and then \(\epsilon\downarrow0\) prove both assertions of (H4).


### A growing displacement and a deterministic checkpoint

[P] Write \(\beta=\tfrac12\log3,\ d_*=\log2-\beta>0\), so \(\tau_*=\beta/d_*\). At a balanced hit at time \(s\), the affine formula requires \(3^J=U_s(X)-U_s(Y)\), with \(U_s(X)=\sum_{i_l<s}2^{i_l}/3^l\) for the original positive-rule ordering. For \(s\le(\tau_*-\epsilon)k\), with probability \(1-O_\epsilon(e^{-c_\epsilon k})\) we have \(J=k/2+O(\delta k)\) and all post-impact counts through that horizon within \(\delta k+1\) of half the time, for arbitrarily small fixed \(\delta>0\), by binomial tails and a union bound. Then \(U_s(X)\ll (k+1)\exp(d_*s+\delta k\log3)\), too small. This proves the lower cutoff. For every fixed \(0<C<\tau_*\) the small early-healing probability is also \(\ge e^{-O(k)}\) for large \(k\). Prescribe \(u=0\), giving \(J=0\), and one of the bounded successful paths from the two possible first children at shift 1.

[P] At \(u_k=\lfloor ck\rfloor\), \(c>\tau_*\), one has
\[
 \sup_k \mathbb E Z_{u_k}^{\theta_0}<\infty
\]
for some \(\theta_0>0\). Indeed iteration of the deterministic-time drift gives a bounded remainder and initial contribution at most a constant times
\(r_{\theta_0}^{u_k}((1+3^{\theta_0})/2)^k\), allowing a constant for the first step. The derivative at zero of the log rate is \(-cd_*+\beta<0\). This is the step where physical time enters. Charging only a constant amount of contraction per return would lose the correct scale.

[P] Stop next at the first balance at or after \(u_k\), with additional time \(D=0\) if already balanced. For arbitrarily small fixed \(\delta>0\) one can choose \(\theta>0\) so the expected number of subsequent live epochs is \(O_c((1+k)^\delta)\). To see this, \(E m_{u_k}^2\le u_k\) by the martingale second moment, including the first jump of squared size one. Thus \(\Pr(D>n)\ll\min(1,\sqrt{(k+1)/n})\). The \(\theta_0\) moment of \(Z\) stays bounded at all deterministic dates beyond the checkpoint. On \(2^l\le D<2^{l+1}\), Hölder bounds the contribution to \(\mathbb E Z_{u_k+D}^{\theta}\) by
\[
 O_c\left(2^{l r}\min(1,\sqrt{(k+1)/2^l})^{1-r}\right),\qquad r=\theta/\theta_0.
\]
The sum is \(O_{c,r}((k+1)^r)\) for \(0<r<1/3\). Use the epoch drift estimate at return, taking \(r<\delta\) and \(\theta<1/6\). Consequently the chance of needing more than \(v\) steps **after** that balance is \(O_{c,\delta}((k+1)^\delta/\sqrt v)\). Also
\[
 A_k=\mathbb E m_{u_k}+O_{c,\delta}((k+1)^\delta)
\]
because the drift of absolute level is precisely the departure indicator, including the first step. This proves the global upper bound in (H1), using the trivial bound before twice the checkpoint. For (H2) at linear time squeeze between \(D\) exceeding the remaining time and \(D\) exceeding that time minus \(\epsilon k\), allowing the last error. Apply (H4), truncating \(m_{u_k}/\sqrt k\) by its second moment. The error function changes uniformly by \(O_{C,c}(\epsilon)\) under this time change. Send \(\epsilon\) to zero.

### How many departures must occur?

[P][R: Davis, conditional] Here is a lower estimate that avoids assuming a simple walk clock **at** balance. Conditional on the flagged uniform rectangle estimate stated under Theorem 142.2,
\[
 A_k\gg_\epsilon k^{1/4-\epsilon},\qquad
 \limsup_{k\to\infty}\frac{\log A_k}{\log k}=\frac12.                 \tag{H5}
\]
In particular the logarithmic upper envelope of the quadratic survival probability has exponent exactly \(-1/2\).

[P] First ignore the initial parity restriction and let \(p_i(h)\) be the chance of mismatching parities at date \(i\) from a Haar pair \(X,X+h\). Put \(P_i(k)=\mathbb E_{J\sim{\rm Bin}(k,1/2)}p_i(3^J)\). The actual probability differs by \(O((1+i)^{-1/2})\) uniformly. Indeed couple the two possible initial parities by adding 1 to both arms. On either arm the probability of failing to coalesce with its translate by date \(i\) is at most twice the unconditioned shift-one survival, by restriction to a parity class. Thus even an arbitrary choice of parity conditional on \(J\) has the stated error.

[P] For \(0\le j\le t\le k\), the common first \(j\) steps give exactly
\[
 P_{t-j}(k)=
 \mathbb E_{r\sim{\rm Bin}(k-j,1/2)} p_t(2^j3^r).
\]
The parity sign at date \(t\) changes sign under translation by \(2^t\), so its squared Fourier coefficients form a probability law \(\pi_t\) on odd numerators modulo \(2^{t+1}\). The autocorrelation identity gives
\[
 p_t(h)=\sum_{b\ {\rm odd}}\pi_t(b)\sin^2(\pi b h/2^{t+1}).
\]
Take \(H=t+1\) with \(t=\lfloor c_0\sqrt k\rfloor\), \(c_0>0\) sufficiently small. For every \(j\le t\) the \(M\) consecutive exponents starting at \(r_0=\lfloor k/2\rfloor\) have individual mass \(\gg k^{-1/2}\) by Stirling. The rectangle input with odd multiplier \(b3^{r_0}\), applied **before** averaging \(\pi_t\), bounds the sum over \(j\) and those exponents below by \(\gg_\epsilon H^{2-\epsilon}\), since \(i=t+1-j\) sweeps the denominator depths. The parity error sums to \(O(\sqrt H)\). Thus \(\mathbb E m_H^2\gg_\epsilon H^{1-\epsilon}\) by orthogonality of signed increments. The same increments give \(\mathbb E m_H^4\ll H^2\) by expanding the fourth power at each step. Interpolating gives \(\mathbb E m_H\ge(\mathbb E m_H^2)^{3/2}/(\mathbb E m_H^4)^{1/2}\), proving the first bound.

[P] For the envelope, average \(k\) uniformly over integers in \([K,2K]\), take \(t=\lfloor c_0 K\rfloor\), and the \(M\) exponents beginning at \(\lfloor 2K/3\rfloor\). For sufficiently small fixed \(c_0\) each exponent has averaged mass \(\gg1/K\) for each \(j\), by summing over the \(\asymp\sqrt K\) central \(k\)'s near \(2r+j\). The same proof on this joint probability space gives average \(A_k\gg_\epsilon K^{1/2-\epsilon}\), as claimed.

[P] **Completion of the tail equivalent.** For \(k\to\infty,\ n/k\to\infty\), (H5) makes the expected post-return epoch count \(o(A_k)\). In averaging (H4) one may discard \(m_{u_k}>\eta\sqrt n\) in first-moment weight since \(\mathbb E m_{u_k}^3\ll (k+1) A_k\), since at positive levels the conditional increment of the cube is at most \(3m\), and at zero it is at most one. Thus the discarded first moment is \(O((k+1)A_k/(\eta^2n))\). Take \(\eta\downarrow0\) slowly and use the return upper bound there. Squeezing at \(n-u_k\) and \(n-u_k-\epsilon n\), then sending \(\epsilon\downarrow0\), proves (H1). For bounded \(k\), each departure initiates a duration with tail \(2/\sqrt{\pi n}\) uniformly by (H4). Its expected truncated duration is asymptotic to \(4\sqrt{n/\pi}\). Sum over departure dates up to \(n\), using dominated convergence after division by \(\sqrt n\) since total expected departures are finite. Live zero-level holds have finite expected total by the fixed-shift epoch estimate. This yields \(\mathbb E(\Delta\wedge n)\sim4 A_k\sqrt{n/\pi}\). Monotonicity of survival and difference quotients at \(n,(1\pm\epsilon)n\) give the tail equivalent. Already the very first excursion forces infinite mean.

[P] **A precise remaining clock test.** If the expected number of dates at \(m=0\) through \(\lfloor\tau_* k\rfloor\) is \(o(k)\), then
\[
 A_k\sim\sqrt{\tau_* k/\pi},\qquad
 \Pr(\Delta>Ck)\longrightarrow
 \begin{cases}
 1 & 0<C\le\tau_*,\\
 (2/\pi)\arcsin\sqrt{\tau_*/C} & C>\tau_* .
 \end{cases}                                                     \tag{H6}
\]
Indeed apply the positive-level prediction proof through \(\tau_*k\) without killing. The same occupation bound follows by using the signed gap at levels \(y,-y\) separately and summing, and omitted level-zero dates cost \(o(k)\) by the premise. Thus the number of jumps is \(\tau_* k/2+o_{\Pr}(k)\). The signed jump signs after the first are independent fair coins. Replacing their random count by this deterministic count costs \(o_{\Pr}(\sqrt k)\) by the maximal inequality on either side. The central limit theorem now gives an absolute normal level with variance parameter \(\tau_*/2\) on the \(\sqrt k\) scale. Moving the checkpoint to \(c>\tau_*\) changes this scaled level in mean by at most \(\sqrt{c-\tau_*}+o(1)\) by the second moment. Apply (H2) and the departure estimate, then let \(c\downarrow\tau_*\). The Gaussian error-function integral is the probability that \(\sqrt{\tau_*}|N_1|>\sqrt{C-\tau_*}|N_2|\) for independent standard normals, giving the angle formula. Use monotonicity at the endpoint.

[H] The premise of (H6) has not been established. At balance the waiting time is exactly \(v_2(b)\) when the intercept is nonzero. The positive-level estimate using \(1-3^m\) degenerates here. Neither independent epochs nor a universal Lévy limit is justified. The linear order, (H2) and the uniform far-tail equivalent hold without this premise. The individual power of \(k\) in \(A_k\) between the two bounds remains open.


[P] **Elementary version of the tail proof.** The external rectangle result is only needed for the polynomial strength in (H5). In the preceding formulas for \(P_i(k)\), \(3^J\) modulo \(2^{i+1}\) approaches uniform on its cyclic subgroup, uniformly for \(3\le i\le\lfloor(\log_2 k)/4\rfloor\). Indeed its exponent period is \(2^{i-1}\), and every nontrivial binomial Fourier mode is bounded by \(\exp(-c k/4^i)\) by the cosine formula. The subgroup is the two residue classes 1 and 3 modulo 8, by size and reduction. Hence for odd \(b\) the uniform average of \(\sin^2(\pi b3^J/2^{i+1})\) is \(1/2\) at these depths. Summing, including the parity error, gives \(\mathbb E m_t^2\gg t\) for \(t=\lfloor(\log_2 k)/4\rfloor\), hence \(\mathbb E m_{u_k}\gg\sqrt{\log k}\) by fourth moments and drift. In the checkpoint estimate use
\[
 \Pr(D>n)\ll\min(1,\mathbb E m_{u_k}/\sqrt n)
\]
instead of the second-moment bound. The same dyadic sum split at \((1+\mathbb E m_{u_k})^2\) gives \(O_{c,r}((1+\mathbb E m_{u_k})^{2r})\) subsequent expected epochs. This is \(o(\mathbb E m_{u_k})\). Thus (H1)–(H2) do not depend on (H5).


## The expanding control has a light tail on its rare successful paths

[P] Let \(P_k\) denote the Haar probability of ever healing the bit flip for \(5x+1\). Put
\[
 \psi(s)=\frac{2^s+(2/5)^s}{2},\qquad
 \psi(\kappa)=1,\quad \kappa>0,\qquad
 r_- = \frac{1+5^{-3/4}}2,\qquad r_+=2^{-\kappa}.
\]
Strict convexity and the derivative at zero give uniqueness. We have \(1/3<\kappa<1/2\), by bounding the cube roots above by \(1.26,0.737\) and square roots below by \(1.41,0.63\).

**[P][C] Theorem.** For some absolute \(c,c_0,c_1,c_2,C>0\),
\[
 0<c r_-^k\le P_k\le 2\cdot17^\kappa r_+^k\le 60\cdot5^{-k/8},
 \qquad P_k<1,
\]
\[
 \Pr\{c_0 k\le\Delta_{\rm heal}\le c_1 k\mid \Delta_{\rm heal}<\infty\}
 \ge 1-Ce^{-c_2 k}.
\]
[P] In particular almost every Haar start heals at only finitely many positions, by summability. The unconditional post-impact clock has an atom at infinity tending exponentially to one. [H] The two bounds leave open equality of the upper and lower logarithmic rates and the value of any common rate.

### What one arm can certify

[P] Orient the pair with bit \(k\) initially zero on the first arm. Given the low \(k\) bits, its impact state \(X\) is uniform on one parity class and the other is \(Y=X+h\) with \(h=5^j\), \(j=K_k\). Indeed the free tail enters \(X\) with coefficient \(2\cdot 5^j\). Consequently dropping the parity condition costs at most a factor two in upper bounds. The unconditional law of \(j\) is binomial \((k,1/2)\). For an unconditioned Haar arm with zero-based odd dates \(i_1,i_2,\ldots\) let
\[
 U=\sum_{l\ge1}\frac{2^{i_l}}{5^l},\qquad U_t=\sum_{i_l<t}\frac{2^{i_l}}{5^l}.
\]
For every \(0<\theta<\kappa\), subadditivity gives \(E U^\theta\le 5^{-\theta}/(2(1-\psi(\theta)))\) by summing the expected contributions at each date. Except on a Haar null set, a merger requires equal counts at its time \(t\), whence \(U_t(X)=h+U_t(Y)\) by the affine formula. Thus \(U(X)\ge h\).

[P] The function \(F(u)=\Pr(U\ge u)\) is bounded above by \(f(u)=(17/(u+1))^\kappa\) for \(u\ge0\). Prove the same bound first for finite truncations, with the bound automatic up to 16. At \(u>16\), the one-step recursion uses the two arguments \(u/2,(5u-1)/2\). Their average value of \(f\) is at most \(f(u)\), since
\[
 (u+1)^{-\kappa}-(u+2)^{-\kappa}
 \ge 5^{-\kappa}\big((u+1/5)^{-\kappa}-(u+1)^{-\kappa}\big).
\]
Indeed \(((u+1/5)/(u+2))^{1+\kappa}\ge(9/10)^2>4/5\), so integrating the derivative gives the inequality. Use monotone convergence for strict tails and approach the threshold from below. Averaging \(2 f(5^j)\) gives the stated upper bound by \(\psi(\kappa)=1\) and \(2^8>5^3\). For either prescribed first parity, a sufficiently long string of subsequent odd steps makes \(U<1\) with positive probability. The prefix is at most \(2/3\) and the coefficient of the independent finite tail tends to zero. This proves strict nonhealing mass.

[P] **Sharpness of this relaxation.** For \(R_t=2^t/5^{K_t}\), \(R_t^\kappa\) is a martingale and \(R_t\to0\) almost surely by the strong law. Stop at the first \(R_t\ge5u\) for \(u\ge1\). The stopped martingale is bounded by \((10u)^\kappa\), so the hitting probability is at least \((10u)^{-\kappa}\). With conditional probability one half the next parity is odd and contributes \(R_t/5\ge u\) to \(U\). Thus \(F(u)\asymp u^{-\kappa}\) and conditioning on either initial parity preserves this order by the first-step recursion. The single requirement \(U(X)\ge h\) has exact exponential base \(r_+\) after binomial averaging. Any improvement must use extra information.

### A uniform lower barrier from a finite inequality

[P] Work in the chain \(Y=5^m X+b\), with the larger count on \(Y\). Keep the signed intercept at ties. For even \(b\) the children have the same level and intercepts \(b/2,(5b+1-5^m)/2\). For odd \(b\) they are
\[
 (m+1,(5b+1)/2),\quad
 \begin{cases}(m-1,(b-5^{m-1})/2)&m>0,\\
 (1,(1-5b)/2)&m=0.
 \end{cases}
\]
Each child has probability one half after the first prescribed parity has been used. The absorbing state is \((0,0)\). Write \(B\) for its hitting time from the state under discussion. Every finite state has a positive probability of absorption. At positive level force a mismatch by halving an even nonzero intercept until odd. At zero intercept the common odd choice first makes it nonzero. At a mismatch force the down step. At a tie take \(h=|b|\) by exchange. Even \(h\) halves. For odd \(h>1\) take the even child among \((1\pm 5h)/2\), halve until odd, then go down. The resulting absolute intercept is at most \((5h+1)/8+1/2<h\). [C] The terminal case \(h=1\) has the cylinder through 909, since 909 and 910 give 278 after eleven steps with four odds each.

[P] Set \(W=|b|5^{-m/2}\), \(\eta=3/4\). In the strip \(0\le m\le32\), each branch has \(W'\le rW+C_*\) for a common finite constant. The two common-parity multipliers are \(r=1/2,5/2\), and both mismatch multipliers are \(\sqrt5/2\). Their respective half-weights \(r^{-\eta}/2\) strictly exceed \(840896,251486,459863\) in millionths.

[C] The file `five.c` verifies the following finite inequality, with \(M=1024\). A positive integer vector \(V(m,b\bmod M)\) on the strip, extended by zero off it, satisfies for **both** lifts of each residue modulo \(2M\)
\[
 \sum_{i=1}^2 w_i V(m'_i,b'_i\bmod M)
 \ \ge\ 1.000005\, V(m,b\bmod M),
\]
where \(w_i\) are the corresponding rational millionth weights. Start the 33,792 entries at \(10^9\). Form the floored minimum of the two weighted sums over lifts. Multiply the resulting vector by \(10^9\), divide by its maximum and floor entrywise. After 325 such updates the minimum entry is 21,051,357. At the next unnormalized comparison the minimum ratio rounded down in millionths is 1,000,005. The code checks each weight by integer powers, rounding \((2\cdot459863/10^6)^2\) up to \(845896/10^6\) before taking its fourth power. Products in the iteration are bounded by \(2\cdot10^{18}\) in signed 64-bit arithmetic. Weight checks use signed 128-bit arithmetic.

[P] Define \(g=V(1+W)^{-\eta}\). Uniformly as \(W\to\infty\) within the strip, the lower estimate for \(((1+W')/(1+W))^{-\eta}/2\) from the multiplier bound tends to \(r^{-\eta}/2\). Thus outside a finite subset of the strip we have \(E[g'\mid m,b]\ge1.000005\,g\). Stop on entering that subset, enlarged to include the absorbing state, or leaving the strip. The stopped process with discount \(1.000005^{-1}\) per step up to stopping is a bounded submartingale. Its limit is zero on never stopping and on strip exit. Hence entrance probability before exit is at least \(g/\max V\). Taking the positive minimum absorption probability over the finite subset proves \(\Pr(B<\infty)\gg(1+W)^{-3/4}\) throughout the strip. Both possible first impact steps give \(m=1\) and \(W\ll h\). Binomial averaging gives the lower bound.

### Exponential tail for finite hits

[P] For each \(0<\theta<\kappa\) there are \(\delta,C>0\) such that for **all** chain states
\[
 E_{m,b}[e^{\delta B}\mathbf1_{B<\infty}]\le C (1+|b|5^{-m})^{-\theta}.
\]
Here and below the random variable inside the expectation is defined to vanish on infinite hits. Put \(z=b5^{-m}\), \(F_0(m,b)=(1+|z|)^{-\theta}\). We prove \(E F_0(m_L,b_L)\le \tfrac12 F_0(m,b)\) outside a finite set for one fixed block length \(L\). Write \(A_X=5^{K_L(X)}2^{-L}\), similarly \(A_Y\). Each marginal arm is Haar. The affine identity gives
\[
 |z_L|=\min(A_X,5^m A_Y)\,|z-U_L(X)+5^{-m}U_L(Y)|.
\]
Indeed when the order of the counts reverses the intercept changes orientation. Dividing its absolute value by the final power of 5 gives exactly the displayed minimum.

[P] First let \(m\ge L\). The minimum equals \(A_X\) and the final correction within absolute values is bounded by \((2/5)^L\). The real law of \(U\) is atomless. A largest atom, which would exist if there were any, would force an equally large atom at half its position by the recursion. Iteration contradicts finite mass since \(U>0\) almost surely. Consequently \(\sup_x\Pr(|U_L-x|\le\epsilon_L)\to0\) for any \(\epsilon_L\downarrow0\), by convergence in probability and uniform continuity of the limiting distribution function. On \(|z|\le R\) for fixed \(R\), \(|z_L|\to\infty\) in probability uniformly, since \(A_X\) grows exponentially in probability by the strong law. The expected ratio \(F_0(m_L,b_L)/F_0(m,b)\) therefore tends to zero there. For \(|z|>R\ge4\), on \(U_L(X)\le |z|/2\) its expectation restricted to this event is at most \(8^\theta\psi(\theta)^L\). The remaining contribution is \(O(R^{\theta-\beta})\) by the \(\beta\)-moment of \(U\), for \(\theta<\beta<\kappa\). Choose \(R\) and then \(L\) large enough.

[P] With this \(L\), for \(m<L\) and sufficiently large \(|z|\), the absolute difference inside the formula is at least \(|z|/2\) deterministically, since both finite sums are bounded by \(2^L\). The expected ratio is at most \(2\cdot 4^\theta\psi(\theta)^L\), using the sum of the two negative marginal moments to dominate the negative moment of the minimum. Choose \(L\) to make this less than one half too. Remaining states form a finite set \(D\), including absorption.

[P] For the chain sampled every \(L\) steps, let \(\tau\) be first entrance into \(D\) in block units. Stopping \(2^n F_0(m_{nL},b_{nL})\) at \(\tau\) gives \(E[2^\tau\mathbf1_{\tau<\infty}]\le F_0(m,b)/\min_D F_0\) by the drift and Fatou's lemma. From each state of \(D\), run a fixed number \(J\) of blocks long enough for a common positive probability of absorption by then, using the finite paths above. On failure, wait for the next visit to \(D\), including the current endpoint. For this failed trial including the wait, the defective exponential moment at base 2 is uniformly finite by the entrance bound. Its mass at base 1 is uniformly less than one. By continuity and finiteness of \(D\), at some base \(1<s<2\) its moment is still uniformly less than one. A geometric sum over failed trials, followed by a final trial of cost at most \(s^J\), proves the assertion with \(\delta=(\log s)/L\). Infinite waits cannot lead to finite absorption.

[P][C] At impact the first prescribed choice changes the exponential bound by at most a constant. Thus \(\Pr(t<\Delta_{\rm heal}<\infty)\ll e^{-\delta t}\), giving the upper conditional tail for large enough \(c_1\) by the exponential lower certificate. For the other direction, healing by time \(t\) requires \(5^j\le U_t(X)<2^t\) outside a null set. Choose \(\epsilon>0\) so small that \(2^{H_2(\epsilon)-1}<r_-\), where \(H_2\) is binary entropy, and set \(c_0=\epsilon\log_2 5\). The binomial lower tail \(\Pr(j\le\epsilon k)\le2^{(H_2(\epsilon)-1)k}\), obtained by exponential tilting, proves the lower conditional tail. All assertions here concern Haar starts. They provide no particular escaping positive integer.


### Exact infinite quantiles for the expanding control

[P][C] In fact \(P_k<3/8\) for **every** \(k\), so the unconditional Haar median, upper quartile and 90th percentile are all \(+\infty\), including at small positions. Here is the upper certificate, independent of sampling.

[P] First improve the tail majorant in the one-arm argument to \(F(u)\le(4/(u+1))^\kappa\). The induction is automatic through 3, and above 3 the derivative comparison used there still works since \(((u+1/5)/(u+2))^{1+\kappa}\ge(16/25)^{3/2}=64/125>(4/5)5^{-1/3}\). For any state \((m,b)\) a balanced meeting implies \(U_s(X)=b5^{-m}+5^{-m}U_s(Y)\) at some date, so positive \(b\) costs the upper bound \(F(b5^{-m})\) and negative \(b\) costs \(F(-b)\). Whenever \(b>128\cdot5^m\) or \(b<-128\), the eventual hit probability is therefore at most \((4/129)^{1/3}\).

[C] In the remaining strip \(0\le m\le6,\ -128\le b\le128\cdot5^m\), start every entry at one. Give out-of-strip states the upper bound \(314165/10^6\) if the preceding size cutoff holds and one otherwise. The first bound rounds the cube root up by integer comparison. Replace each internal entry 96 times by the mean of its two successor bounds rounded up in millionths, retaining absorption at one. Each iterate majorizes eventual hitting by the Markov property. The program `quinary.c` gives the following upper numerators after the prescribed first step for the two parities.

| [C] \(5^j\) | even | odd |
|---:|---:|---:|
|1|329874|333261|
|5|359145|330721|
|25|373873|322620|
|125|352149|314165|

[P] All higher powers put both successors beyond the size cutoff directly. Thus the bound holds even before averaging the prefix and even if the first parity is chosen adversely.


## The carry-free control has a linear healing scale and a dyadic effect

### Exact cone and oscillating mass

[P] Use Haar measure on \(\mathbb F_2[[z]]\), \(A=1+z\), and the branches \(X/z,(AX+1)/z\) according to the constant bit. A flip adds \(z^k\). At \(0\le t\le k\) the damage polynomial is \(z^{k-t}A^{K_t}\), by iterating the common branch multipliers. Therefore
\[
 R_t=k-t,\quad L_t=k-t+K_t,\quad G_t=0,\qquad H_t=2^{s_2(K_t)}
\]
where \(s_2\) counts binary ones. Indeed \(A^r=\prod_{i:\,r_i=1}(1+z^{2^i})\) has distinct subset sums. The parity word is uniform because each new start bit toggles the corresponding parity, so \(K_t\sim{\rm Bin}(t,1/2)\). The velocities are \(-1,-1/2\) respectively, almost surely as \(t\to\infty,\ k\ge t\), by the strong law.

[P] The mass density tends to zero in mean, both per time and per bit of the cone. In fact for every fixed \(u>0\), putting \(\beta=\log_2(1+2^u)-1\),
\[
 \liminf_{t\to\infty}\frac{\log E H_t^u}{\log t}=\frac{\beta}{2},
 \qquad \limsup_{t\to\infty}\frac{\log E H_t^u}{\log t}=\frac{\beta+u}{2}.
\]
Take \(B=2^{\lfloor\log_2\sqrt t\rfloor}\). Each residue of \(K_t\bmod B\) has mass \(\asymp B^{-1}\). The lower bound uses one central representative, and the upper bound sums \(O(t^{-1/2}\exp(-c(j-t/2)^2/t))\) on its progression, by the central binomial estimate and ratios of successive probabilities. The low bits contribute a moment \(\asymp (1+2^u)^{\log_2 B}/B=B^\beta\), the upper ones a pointwise factor between \(1\) and \(O(t^{u/2})\). At \(t=2^{d+1}\), the block \(2^d-B\le K_t<2^d\) has all its upper bits set and realizes the upper order. At \(t=2(2^d+2^{\lceil d/2\rceil+\lceil\log_2 d\rceil})\) the upper bits have \(O(\log d)\) ones outside a tail of probability \(O(e^{-c d^2})\), by the same binomial bound. This realizes the lower exponent. Use \(u=1\) and \(K_t\ge t/4\) except on an exponentially small event for the density claim.

### The exact healing criterion

[P] Write \(j=K_k\), with post-impact arms \(X,Y=X+A^j\). Conditional on the first \(k\) parities, \(X\) is Haar by the affine bijection on that cylinder. For post-impact time \(s\) let \(r_X,r_Y\) count odd steps, \(Z_s=s-r_X\), and \(m_s=|r_X-r_Y|\). Then almost surely
\[
 \boxed{\displaystyle\Delta_{\rm cf}=\inf\{s\ge0:m_s=0,\ Z_s>j\}.} \tag{CF1}
\]
Indeed \(z^s T^s X=A^{r_X}X+Q_X\), where \(Q_X=\sum_{l=1}^{r_X}z^{i_l}A^{r_X-l}\) for the zero-based odd positions \(i_l\). Every term has degree \(<s\). An unbalanced equality forces one specified series per pair of words since the slopes differ, a null exception over all finite times. In balance \(r_X=r_Y=r\), the difference polynomial at time \(s\) is exactly \(A^{j+r}\) with its first \(s\) coefficients dropped and the others shifted down by \(s\). This proves (CF1). In particular a departure from balance occurs at time \(s\) exactly when in balance and
\[
 b=j-Z_s\ge0,\qquad s\mathbin{\&} b=0,                                    \tag{CF2}
\]
with \(\&\) bitwise AND. This is the condition \([z^s]A^{s+b}=1\) by the subset formula. These statements distinguish the series experiment from exceptional polynomial inputs.

[P] The signed count difference is a martingale with increments \(0,\pm1\). Conditional on history, either current arm is Haar, and their relation in increasing count order is \(Y'=A^m X'+B'\). Their parity mismatch is determined by the intercept before the fresh fair bit is drawn. At a mismatch the sign of the increment is fair. At positive level \(m\), write \(h=2^{v_2(m)}\), so \(v_z(1+A^m)=h\). The chance of \(h+l\) further common steps is at most \(2^{-l}\) because the common steps require the current states to agree modulo \(z^{h+l}\) by parity coding. Hence the embedded motion during a positive excursion is simple symmetric random walk until first zero, reached almost surely. Since \(Z_s\to\infty\), (CF1) gives almost sure healing. The waiting bound by itself costs a logarithm on average over levels. The following argument removes it.

### Uniform physical-time excursion law

[P] For a departure at level zero let \(D\) count physical steps to the next balance, including the departure step. Uniformly in the incoming history,
\[
 E(D\wedge n)\ll\sqrt n,\qquad \Pr(D>n)\sim\frac{2}{\sqrt{\pi n}}.            \tag{CF3}
\]
The proof includes the clock argument because powers of \(A\) do not fill a positive-measure subgroup of the series units.

[P] **Window bound.** If at date \(i\ge h\) a positive gap \(m\) has \(2^{v_2(m)}=h\), the joint event of this condition and at least \(L\le h\) common steps starting at \(i\) has conditional probability at most \(2(h+1)^2 2^{-L}\) given the history through date \(i-h\) (before reading that parity). For either possible final orientation write \(Y_0=A^a X_0+B_0\) at the window start, allowing signed \(a\). The new intercept satisfies
\[
 z^h B_i=A^{r_Y} B_0+Q_Y+A^m Q_X,
\]
where these counts and offsets refer just to the window. Since \(A^m\equiv 1+z^h\bmod z^{2h}\), vanishing of \(B_i\bmod z^L\) specifies \(Q_X\bmod z^L\) for fixed \(r_Y\). For fixed \(r_X\) this specifies \(X_0\bmod z^L\) since \(A^{r_X}X_0+Q_X\equiv0\bmod z^h\). Sum over the counts and orientations. No claim of independence given the two counts is needed.

[P] **Truncation.** A visit to a positive level ends with its next jump. Charge its first \(L_h=b_0+6\log_2 h\) common steps and its jump directly, where \(b_0\) is a large positive integer. For a visit starting at \(i\) with \(i\ge h\), the expected excess common steps for this \(h\), including the probability of starting the visit, are at most
\[
 c_h\,\Pr(D>i-h),\qquad c_h=C(h+1)^2\,2^{-L_h}.
\]
For \(L_h<h\) sum the window bound through length \(h\). Beyond \(h\), condition at date \(i\) and apply the geometric excess bound on the event \(z^h\mid B_i\), itself covered by the window estimate. For \(L_h\ge h\) this gives the extra factor \(2^{h-L_h}\). The pre-window survival factor is measurable at the conditioning date. Starting from a departure, \(h\le m_i\le i\) always. The embedded walk visits level \(m\ge1\) after \(l\) jumps from 1 before killing with probability at most \(C m(l+1)^{-3/2}e^{-c m^2/(l+1)}\), by reflecting at zero and subtracting the two binomial masses. Since \(\sum_{m\le U}(1+v_2(m))\le2U\), summing the direct charge over at most \(n\) jumps gives \(O_{b_0}(\sqrt n)\) by grouping levels in intervals of length \(\lceil\sqrt{l+1}\rceil\). The excess is at most \((\sum_h c_h) E(D\wedge n)\), summing only over powers of two. Absorb it by enlarging \(b_0\).

[P] A useful consequence for an arbitrary polynomial displacement of degree \(d\ge0\) on Haar input is a nonmeeting probability by time \(n\) of \(O(\sqrt{(d+1)/n})\). The same leading-degree proof gives healing at any balance after more than \(d\) zeros. The expected number of departures up to \(N\) is \(E m_N\le\sqrt N\), since only departures give drift of the absolute gap and the signed martingale has variance at most \(N\). If \(n\ge 8(d+1)\), outside an exponentially small binomial tail the paths have healed by \(n\) unless an excursion begun by \(\lfloor n/2\rfloor\) lasts at least \(n/2\). Sum the preceding upper bound over these departures. For smaller \(n\) use the trivial bound.

[P] **Occupation estimate.** Start instead with \(1\le m_0\le C_0\sqrt n\) and arbitrary intercept, stopping at the first zero \(\tau\). For any fixed periodic exceptional set \(E\) of levels with density \(\eta\), the expected fraction of dates before \(n\wedge\tau\) spent in \(E\) is bounded in the limit superior by
\[
 M^{-2}+\sum_h c_h+C_{b_0}(C_0+M)\sqrt\eta.                            \tag{CF4}
\]
Indeed levels above \((C_0+M)\sqrt n\) cost at most \(M^{-2}\) by the martingale maximal inequality. The expected number of jumps from each specified positive level is \(\le\sqrt n\), by taking the drift of the absolute distance to that level and using the second moment. The number of visits costs at most one more. For direct charges use Cauchy–Schwarz and \(\sum_{m\le U}(1+v_2(m))^2=O(U)\), by counting multiples of \(2^r\). The excess for starts \(i\ge h\) costs at most \(n\sum_h c_h\). Starts \(i<h\) are harmless. With probability \(1-o(1)\) the maximum level is at most \(n^{3/4}\) and no common run exceeds \(h+\lceil 3\log_2 n\rceil\) at its start, by the same maximal inequality and a union bound. Such visits then lie within the first \(3n^{3/4}\) dates.

[P] **Dyadic decorrelation.** Write \(f_l(U)=(-1)^{[z^0]T^l U}\). For dyadic \(l\) and \(m\bmod 2l=l+r,\ 0\le r<\delta l\), \(0<\delta<1\),
\[
 \left|\int f_l(U)f_l(A^m U+B)\,dU\right|\ll\sqrt{\delta+1/l}.
\]
Translate \(U\) by 1. The first sign changes with probability \(O(l^{-1/2})\). The second input changes by \(A^m\equiv A^r+z^l\bmod z^{l+1}\). The polynomial part \(A^r\) leaves the sign unchanged except with probability \(O(\sqrt{(r+1)/l})\) by the preceding nonmeeting estimate. Adding \(z^l\) then always toggles it. Haar invariance proves the bound.

[P] Consequently the number of jumps through \(n\wedge\tau\) is \((n\wedge\tau)/2+o_{\Pr}(n)\) uniformly for the stated starts. Here are details of the variable prediction lags. Take \(\delta=2^{-b}\) small and finitely many large dyadic lags \(l\) with the binary digit blocks \([\log_2 l-b,\log_2 l]\) disjoint. Label a level by the **largest** lag satisfying the preceding residue condition. Unlabelled levels have density \((1-\delta/2)^{\#\text{lags}}\). Also discard levels within \(\epsilon l+1\) of either residue boundary at any selected scale, a set of density \(O(\sum_l(\epsilon+1/l))\). Both costs are small by (CF4), choosing \(M,b_0\), then the number of lags, then \(\epsilon\), then the smallest lag. At a live date \(t\) predict the parity sign product from each \(t-l\) whose level is live and labelled \(l\), omitting negative dates. Except on discarded levels and the first \(\max l\) dates, exactly one prediction is used if
\[
 |m_t-m_{t-l}|\le\epsilon l\quad\text{for each selected }l
\]
for the stopped walk. In fact testing label \(l\) uses only boundaries at scales \(\ge l\). The expected missed fraction from displacement is \(\le\sum_l1/(\epsilon^2 l)\). More explicitly, for each candidate \(l\) a wrong inclusion or exclusion requires displacement \(>\epsilon l\) or proximity at \(t\) to a boundary of some scale \(\ge l\). Thus even counting multiplicities costs at most the number of lags times the **boundary** occupation plus the displacement sum. No such multiplier is needed for the missing prediction on unlabelled levels. Predictions extending across killing cost at most \(\sum_l l\) terms if signs are continued along the actual arms. For fixed lags the centered errors with their past-measurable selection indicators sum to \(o_{\Pr}(n)\), since for each lag the variance is \(O(n(l+1))\) by orthogonality beyond distance \(l\). Conditional predictions are small by dyadic decorrelation. To make boundary occupation arbitrarily small after fixing the number of lags apply (CF4) again with independently enlarged \(M,b_0\) before choosing \(\epsilon\). The sign product equals one minus twice the mismatch indicator, proving the clock claim.

[P] **Rare survival.** For an excursion from departure the clock error at fixed tolerance \(\epsilon n\) has probability \(o(n^{-1/2})\). Ignore the first \(\lfloor\epsilon n/4\rfloor\) steps. Unless the excursion survives that long the bound is automatic. Survival has probability \(O_\epsilon(n^{-1/2})\) by truncation, and surviving above \(M\sqrt n\) costs at most \(1/(M\sqrt n)\) by the stopped nonnegative walk started at 1. Apply the uniform clock to the remaining time on the compact range and then let \(M\to\infty\). Thus survival to \(n\) is squeezed between embedded survival to \(n/2\pm\epsilon n+O(1)\) jumps, up to \(o(n^{-1/2})\), extending jump signs independently after killing. The walk from 1 survives \(j'\) jumps with probability \(2^{-j'}\binom{j'}{\lfloor j'/2\rfloor}\sim\sqrt{2/(\pi j')}\) by reflection. This proves (CF3).

### Consequences for bit flips

[P] Let \(a_k\) be the expected total number of departures. Then
\[
 1\le a_k\ll\sqrt{k+1},\qquad
 \Delta_{\rm cf}=\Theta_{\Pr}(k),\qquad
 \Pr(\Delta_{\rm cf}>n)\sim\frac{2a_k}{\sqrt{\pi n}}
 \quad\text{if }n/(k+1)\to\infty.                                   \tag{CF5}
\]
The first departure is immediate. The upper bound follows from \(E m_N\le\sqrt N\) through \(N=4(k+1)\), then summing \(\Pr(Z_s\le j)\), exponentially small for \(s>N\). No healing is possible by \((1-\epsilon)k\) except with exponentially small probability by (CF1) and the two binomial laws. The polynomial-displacement bound gives tightness on scale \(k\). For the tail, the event \(m_n>0\) is the disjoint union over departures at \(s<n\) whose duration exceeds \(n-s\). Dates \(s>\sqrt{n(k+1)}\) and an unhealed balance at \(n\) cost exponentially little in \(\sqrt{n(k+1)}\). Apply (CF3) uniformly on the rest. In particular the expectation of the healing time is infinite even for fixed \(k\).

[P] At \(k=2^d\) one has the stronger bounds
\[
 a_k\ll k^{1/4}\log^{9/4}(2k),\qquad
 \Delta_{\rm cf}/k\longrightarrow1\quad\text{in probability}.
\]
Outside an event of probability \(O(k^{-4})\), all departures through \(4(k+1)\) satisfy \(|s+2b-k|\le w=C\sqrt{k\log(2k)}\) by binomial concentration of \(j,Z_s\) and (CF2). Such \(s\) with \(s\mathbin{\&} b=0\) lie in \(O(\log^2(2k))\) deterministic intervals of length \(O(w)\). To see this, remove consecutive high ones of \(s<k\) starting at bit \(d-1\), subtracting the same prefix from \(k\). The remainder is a pair \(s',2H\) with \(s'<H\) and \(s'\mathbin{\&}b=0\), or \(s=k-1\). Values \(s\ge k\) are already within \(w\) of \(k\). If \(s'>w\), take the highest power \(J\le s'\) of two. Then \(b<H\) and \(b\ge H-(s'+w)/2\). If \(s'\le2J-w\) then \(H-J\le b<H\), forcing bit \(J\) of \(b\), impossible. Hence \(s'\) lies within \(w\) of \(0\) or \(2J\), giving the claimed cover. Over any deterministic interval of length \(u\), expected departures are bounded by \(\sqrt u\) by the same martingale argument. Sum over the cover and the negligible tails. Finally, by \((1+\epsilon/2)k\) the zero count exceeds \(j\) except with exponentially small probability. Survival to \((1+\epsilon)k\) then requires an excursion lasting at least \(\epsilon k/2-O(1)\), of probability \(O_\epsilon(a_k/\sqrt k)\) after summing over all departures.

[C] The file `cf.py` enumerates all post-impact prefixes of length 12 for each possible \(j\), with binomial multiplicities. For \(k=1,4,8\) the exact masses of first healing at step 12 are respectively \(94/8192,\ 1790/65536,\ 44266/1048576\). The test compares direct polynomial iteration to the balanced numerator and departure test, and checks the window identities through \(h=8\).

[H] The behavior of \(a_k\) along arbitrary nondyadic subsequences, beyond (CF5), is left open.

[P] A universal Brownian limit of positive variance for the signed count difference through the entire first \(k\) dates is impossible. Indeed \(E m_k\le a_k=o(\sqrt{k})\) on the dyadic subsequence.

## Spacetime census under Haar input

### Exact prefix enumeration and avalanche histogram

[P] The whole infinite carry histogram can be specified by one rational per row. Use the last pre-impact date \(t=k-1\), and let \(J=K_t\), \(e\) be bit \(k-t\) of \(T^t(u)\) for the low prefix \(0\le u<2^k\). Put \(b=a^J\), \(l=\lfloor\log_2 b\rfloor\), \(B=(b-1)/2+e\). Above the first differing bit the pair has the law of \((Z,Z+B)\) with \(Z\) Haar, by conditioning on the prefix and orienting bit \(k\) to zero. Thus for \(g\ge1\)
\[
 \Pr(G=0)=1-c,\qquad \Pr(G=g)=c\,2^{-g},\qquad
 c=\mathbb E[B/2^l].
\]
Indeed, a change at or above absolute bit \(k-t+l+g\) is precisely overflow from adding \(B\) modulo \(2^{l+g-1}\). The mean Hamming mass in the cell is
\[
 1+\sum_{i=0}^{n-1}2^{-i}\min(s_i,2^{i+1}-s_i)+2^{1-n}B,
 \qquad s_i=B\bmod 2^{i+1},\quad n=\operatorname{bitlength}(B),
\]
using \(n=0\) for zero. Each term measures the symmetric difference of two translated half intervals on the residue circle. The last term sums the remaining geometric tail. In the polynomial control (CF), \(c=0\) and \(H=2^{\operatorname{popcount}(J)}\) by the binary factorization of \((1+z)^J\).

[P] **Exact counting algorithm.** The same computation of \((J,e)\) serves both \(t=k-1\) and \(t=k\). Write \(r=k-t\), choose \(s=\lceil k/2\rceil\) (zero for \(k=1\)), put \(N=2^{k-s}\), and split the prefix as \(u=u_0+2^s w\), \(0\le u_0<2^s,\ 0\le w<N\). After \(s\) steps its value is \(y+A w\), with \(y=T^s(u_0)\), \(A=a^{K_s(u_0)}\). For fixed \(u_0\), the residue \(v=(y+A w)\bmod N\) runs bijectively over the suffix alphabet. Compute
\[
 p=A^{-1}y\bmod 2N,\qquad q_v=A^{-1}v\bmod 2N .
\]
The quotient \((y+A w-v)/N\) is odd exactly when \((q_v-p)\bmod 2N\ge N\), since \(q_v-p\equiv w\pmod N\) and \(A\) is odd. The remaining \(t-s\) steps preserve the parity word of \(v\), and the quotient contributes its parity to bit \(r\). Thus the total count is \(K_s(u_0)+K_{t-s}(v)\) and the bit is bit \(r\) of \(T^{t-s}(v)\) toggled by that circular half-window test.

[P] Grouping by \(K_s\), sweep \(p\) around the circle. A unit increment toggles exactly the entry \(v=A p\bmod N\), since exactly one of \(p,p+N\) occurs among the \(q_v\). The second half of the sweep complements the first. Keeping one count per suffix odd count, one gets all weights in \(O(k2^{\lceil k/2\rceil})\) operations and \(O(2^{\lceil k/2\rceil})\) memory. The weights for \(e=0\) follow by subtracting from \(2^r\binom{t}{J}\). This avoids any sampling of prefixes.

[C] In the table \(D=\mathbb E[H/(J\alpha)\mid J>0]\) and \(R=\mathbb E[H]/(\alpha\mathbb E[J])\), with \(\alpha=\log_2 a\) or \(1\) for CF. All entries round down at six places. The file `damage.txt` gives exact rationals for \(c,\mathbb E[H],\alpha D,\alpha R\) on its `pre` rows. The split computation in `damage_pre.c` agrees with direct enumeration for all requested slices with \(k\le16\), including the auxiliary smaller slices tested by the program. For \(\log a\), `damage.py` sums \(2\sum_{i=1,3,\ldots,127} y^i/i\) at \(y=(a-1)/(a+1)\) and adds at most \(2y^{129}/(129(1-y^2))\) by the geometric series. Both endpoints of each density enclosure give the same floor.

| [C] rule | \(k\) | \(c\) | \(\mathbb E H\) | \(D\) | \(R\) |
|---|---:|---:|---:|---:|---:|
| 3x+1 | 10 | 0.747240 | 5.886146 | 0.873663 | 0.825276 |
| 3x+1 | 20 | 0.701664 | 9.807497 | 0.665997 | 0.651351 |
| 3x+1 | 30 | 0.712423 | 13.717756 | 0.598145 | 0.596892 |
| 3x+1 | 40 | 0.721460 | 17.874417 | 0.581109 | 0.578333 |
| 3x-1 | 10 | 0.746273 | 5.882524 | 0.872526 | 0.824768 |
| 3x-1 | 20 | 0.701660 | 9.807363 | 0.665978 | 0.651342 |
| 3x-1 | 30 | 0.712423 | 13.717769 | 0.598145 | 0.596893 |
| 3x-1 | 40 | 0.721460 | 17.874417 | 0.581109 | 0.578333 |
| 3x+5 | 10 | 0.748419 | 5.918379 | 0.879244 | 0.829795 |
| 3x+5 | 20 | 0.701669 | 9.808017 | 0.666038 | 0.651386 |
| 3x+5 | 30 | 0.712423 | 13.717754 | 0.598145 | 0.596892 |
| 3x+5 | 40 | 0.721460 | 17.874417 | 0.581109 | 0.578333 |
| 5x+1 | 10 | 0.777182 | 7.356842 | 0.733732 | 0.704093 |
| 5x+1 | 20 | 0.749544 | 13.488179 | 0.615372 | 0.611478 |
| 5x+1 | 30 | 0.720552 | 19.501216 | 0.582367 | 0.579221 |
| 5x+1 | 40 | 0.692736 | 25.642413 | 0.567761 | 0.566337 |
| CF | 10 | 0.000000 | 3.572265 | 0.840777 | 0.793836 |
| CF | 20 | 0.000000 | 5.037977 | 0.543072 | 0.530313 |
| CF | 30 | 0.000000 | 7.021236 | 0.499935 | 0.484223 |
| CF | 40 | 0.000000 | 7.030095 | 0.363993 | 0.360517 |

### Exact sign correction and a finite Haar check

[P] For any measurable set \(E\) of healing durations, let \(F_\pm(E;k)\) be its masses for the two signs of the ternary rule. Write \(L_e\) for the duration law of the \(+1\) pair \((X,X+1)\) with \(X\) Haar conditioned on parity \(e\). Then
\[
 F_+(E;k)-F_-(E;k)=2^{-k}\big(L_0(E)-L_1(E)\big).
\]
For \(1\le u<2^k\) negate and exchange the pair \((u+2^{k+1}Z,u+2^k+2^{k+1}Z)\). This gives the same form with prefix \(2^k-u\) and upper tail \(-1-Z\), still Haar. Negation interchanges the signs. For \(u=0\) the pair at impact is \((2Z,2Z+1)\). Negation with exchange sends the lower coordinate to an odd Haar value instead of an even one. This proves the identity, in particular a total variation bound of \(2^{-k}\).

[P] For each \((j,e)\) cell at impact, write the pair as \((X,X+a^j)\) with \(X\) Haar of parity \(e\). In the negative rule use the positive rule with parity \(1-e\) after negation and exchange. In CF one can always orient to an even \(X\) by exchange, with difference \((1+z)^j\). The event of equal output and equal odd counts after twelve steps is exactly the event of a balanced meeting by that date. It depends only on \(X\bmod 2^{12}\) because equality of slopes cancels the higher bits. The affine exceptional points have Haar measure zero. Thus enumerating the \(2^{11}\) representatives in each cell computes the true CDF there.

[C] The following numerators of \(\Pr(\Delta_{\rm heal}\le12)\) have denominator \(2^{k+11}\). All forty rows are in `damage.txt` under `hit12`. For \(3x+5\) every numerator is zero by divisibility. For the two ternary signs the difference is exactly \(658/2^{k+11}\) for every \(k\) by the sign identity and the first row.

| [C] \(k\) | \(3x+1\) | \(3x-1\) | CF | \(5x+1\) |
|---:|---:|---:|---:|---:|
|1|1300|642|3031|0|
|10|11548|10890|502045|201|
|20|66911|66253|23918331|450|
|30|229033|228375|348746997|751|
|40|584029|583371|2628796393|1100|

### Longer horizons by stratified simulation

[C] The remaining table gives **exact quantiles of a finite weighted sample**. Exact Haar quantiles at these long horizons are not certified by the sample. For each \(j=0,\ldots,40\) and each orientation for the two positive multipliers, and a single orientation for CF, `damage_hit.c` runs 1,024 continuations. After the prescribed initial bit, SplitMix64 supplies low bits first with seed \((5j+i)2^{48}\), for types \(i=0,1\) (ternary even, odd), \(2,3\) (quinary even, odd), \(4\) (CF). Partial words are discarded on refill as specified in the source. Across \(k\) and signs, the same conditional histograms are reweighted by **exhaustive** prefix multiplicities. Consecutive rows therefore share data. Each empirical CDF has denominator \(1024\cdot 2^k\). No independence or confidence claim for the deterministic samples is used.

[P] The simulation tracks \(Y=a^m X+b\) with the higher odd count on \(Y\), using signed intercepts even at level zero. Above or at \(m=12\) for the ternary map, a block of twelve cannot reach the balanced level before its last step. Draw \(x=X\bmod 2^{12}\), set \(y=(3^m x+b)\bmod 2^{12}\), and tabulate \(j_u=K_{12}(u)\), \(Q_u=2^{12}T^{12}u-3^{j_u}u\). Substitution gives
\[
 m'=m+j_y-j_x,\qquad b'=(3^{j_y}b+Q_y-3^{m'}Q_x)/2^{12}.
\]
Conditional on these low bits, the next lower arm is again Haar by its odd slope after clearing the denominator. Otherwise use single steps, swapping when a mismatch would make the level negative. The same substitution with polynomial arithmetic works for CF. A level exceeding the remaining time cannot return in budget. The code uses base \(2^{64}\) limbs with signed extension, exact divisibility and capacity assertions, and XOR in the polynomial case.

[C] Columns \(Q\) give the first dates at which empirical mass reaches 50%, 75%, 90%. Columns \(S\) give survival **per thousand**, rounded down, at \(10k,k^2,h\), with \(h=98304\) for either ternary sign and \(8192\) for CF. The quinary column gives empirical **healed mass by 256**, rounded down at six places. Its three sample quantiles all exceed 256. A displayed zero at this precision need not be an exact zero. The \(3x+5\) law has all three quantiles infinite and survival one at every finite date. Exact sample fractions including quinary survival at \(k,4k,256\) are the three integer numerators followed by their common denominator on each `post` row of `damage.txt`.

| [C] \(k\) | \(Q_+\) | \(S_+\) | \(Q_-\) | \(S_-\) | \(Q_{\rm CF}\) | \(S_{\rm CF}\) | \(F_{5}(256)\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 98/1301/12818 | 706/1000/32 | 335/2770/21425 | 880/1000/46 | 5/14/116 | 292/1000/15 | 0.006835 |
| 2 | 204/1977/15511 | 737/908/39 | 336/2788/20136 | 816/1000/46 | 6/17/120 | 229/662/13 | 0.012939 |
| 3 | 285/2492/17499 | 752/899/42 | 366/2898/20221 | 789/942/45 | 8/22/136 | 210/429/13 | 0.011352 |
| 4 | 393/3127/22391 | 780/879/47 | 437/3347/23431 | 798/899/49 | 10/27/169 | 203/325/15 | 0.007507 |
| 5 | 478/3503/24420 | 791/865/49 | 507/3615/24915 | 800/874/50 | 11/33/223 | 203/287/16 | 0.004486 |
| 6 | 560/3892/28104 | 799/859/53 | 571/3972/28516 | 803/863/53 | 13/40/283 | 204/263/18 | 0.003326 |
| 7 | 629/4191/31293 | 804/847/55 | 637/4213/31584 | 806/850/55 | 15/48/327 | 203/245/20 | 0.002159 |
| 8 | 683/4450/33336 | 807/835/57 | 687/4491/33424 | 808/836/57 | 16/53/367 | 204/226/22 | 0.001358 |
| 9 | 725/4795/35049 | 809/822/59 | 725/4826/35056 | 809/823/59 | 18/59/402 | 205/214/23 | 0.000825 |
| 10 | 762/5042/36739 | 809/809/60 | 763/5045/36739 | 809/809/60 | 20/65/429 | 205/205/24 | 0.000526 |
| 11 | 800/5263/38286 | 808/794/62 | 800/5264/38286 | 808/794/62 | 21/71/464 | 202/192/25 | 0.000327 |
| 12 | 832/5449/39318 | 806/778/63 | 833/5449/39318 | 806/779/63 | 23/77/498 | 200/182/26 | 0.000194 |
| 13 | 866/5632/40511 | 804/762/64 | 866/5632/40511 | 804/762/64 | 24/83/544 | 199/171/27 | 0.000114 |
| 14 | 900/5785/41179 | 804/747/66 | 900/5785/41179 | 804/747/66 | 26/89/578 | 198/165/27 | 0.000068 |
| 15 | 936/5897/41943 | 801/734/67 | 936/5897/41943 | 801/734/67 | 28/95/626 | 194/159/28 | 0.000041 |
| 16 | 967/6066/42944 | 801/719/68 | 967/6066/42944 | 801/719/68 | 29/100/653 | 191/154/29 | 0.000023 |
| 17 | 995/6195/43775 | 797/709/69 | 995/6195/43775 | 797/709/69 | 31/105/687 | 192/150/30 | 0.000013 |
| 18 | 1030/6311/45161 | 795/696/70 | 1030/6311/45161 | 795/696/70 | 33/111/712 | 194/146/30 | 0.000008 |
| 19 | 1071/6442/46819 | 795/683/71 | 1071/6442/46819 | 795/683/71 | 34/117/751 | 194/143/31 | 0.000004 |
| 20 | 1108/6560/47627 | 793/671/71 | 1108/6560/47627 | 793/671/71 | 36/124/776 | 194/140/31 | 0.000002 |
| 21 | 1139/6671/48227 | 791/660/71 | 1139/6671/48227 | 791/660/71 | 38/130/807 | 193/135/32 | 0.000001 |
| 22 | 1176/6794/48645 | 789/648/71 | 1176/6794/48645 | 789/648/71 | 39/136/819 | 192/131/32 | 0.000000 |
| 23 | 1198/6877/48965 | 787/637/72 | 1198/6877/48965 | 787/637/72 | 41/142/833 | 192/128/32 | 0.000000 |
| 24 | 1225/6969/49093 | 786/629/72 | 1225/6969/49093 | 786/629/72 | 43/145/850 | 190/122/33 | 0.000000 |
| 25 | 1245/7064/49264 | 786/621/72 | 1245/7064/49264 | 786/621/72 | 44/148/865 | 189/119/33 | 0.000000 |
| 26 | 1270/7158/49484 | 784/610/72 | 1270/7158/49484 | 784/610/72 | 45/151/878 | 187/115/33 | 0.000000 |
| 27 | 1291/7218/49772 | 783/601/72 | 1291/7218/49772 | 783/601/72 | 47/154/900 | 185/112/33 | 0.000000 |
| 28 | 1311/7298/50382 | 782/592/73 | 1311/7298/50382 | 782/592/73 | 48/156/926 | 183/109/34 | 0.000000 |
| 29 | 1329/7359/50468 | 782/583/73 | 1329/7359/50468 | 782/583/73 | 50/159/961 | 182/106/34 | 0.000000 |
| 30 | 1346/7435/50540 | 780/574/73 | 1346/7435/50540 | 780/574/73 | 51/163/984 | 182/103/35 | 0.000000 |
| 31 | 1361/7522/50817 | 778/564/73 | 1361/7522/50817 | 778/564/73 | 52/167/1004 | 181/103/35 | 0.000000 |
| 32 | 1378/7570/50927 | 777/555/74 | 1378/7570/50927 | 777/555/74 | 54/171/1048 | 181/101/36 | 0.000000 |
| 33 | 1395/7649/51269 | 775/546/74 | 1395/7649/51269 | 775/546/74 | 55/177/1075 | 181/99/37 | 0.000000 |
| 34 | 1408/7723/51637 | 774/538/74 | 1408/7723/51637 | 774/538/74 | 57/182/1120 | 181/98/38 | 0.000000 |
| 35 | 1431/7767/51839 | 773/529/74 | 1431/7767/51839 | 773/529/74 | 59/190/1170 | 183/98/38 | 0.000000 |
| 36 | 1449/7791/52310 | 772/520/74 | 1449/7791/52310 | 772/520/74 | 61/197/1237 | 183/97/39 | 0.000000 |
| 37 | 1470/7824/52563 | 771/512/74 | 1470/7824/52563 | 771/512/74 | 63/205/1300 | 185/97/40 | 0.000000 |
| 38 | 1489/7851/52659 | 770/505/75 | 1489/7851/52659 | 770/505/75 | 65/214/1355 | 187/97/41 | 0.000000 |
| 39 | 1511/7895/52772 | 769/498/75 | 1511/7895/52772 | 769/498/75 | 67/221/1434 | 188/96/42 | 0.000000 |
| 40 | 1526/7944/53060 | 767/491/75 | 1526/7944/53060 | 767/491/75 | 69/231/1482 | 190/96/43 | 0.000000 |

### Exact extensions and resolved quantiles

[P] The finite counting formula (H3) can be evaluated by keeping a dictionary of \((m,b)\) with multiplicities. Start at \((0,a^j)\), or \((0,(1+z)^j)\) for CF. Prescribe the first parity, then branch twice at each date, doubling the already absorbed count before adding new absorptions. Combine identical states. After step \(t\) discard a live state of level \(m>L-t\), since a step can lower the level by at most one. This preserves **all** CDF values through the chosen horizon \(L\). In the integer maps a balanced hit requires \(a^j\le U_L<2^L/a\), since each denominator is at least \(a\). Thus \(j>19\) for \(a=3,L=32\) and \(j>8\) for \(a=5,L=20\) can be omitted. At most \(2^{t-1}\) paths are counted per stratum, fitting 64 bits. The ternary and quinary levels used to make a transition are at most \(L/2+1\). Intercepts passed to the table are checked to fit 57 signed bits. The next affine numerator fits 64 bits before division. The polynomial operations use the same encoding with XOR. At most \(2^{17}-1\) states enter each expansion, so the table has space for every child. Stop a row after the first completed layer reaching the capacity threshold. No truncated layer enters the counts.

[C] The files `quantiles.c` and `exact.py` compute these counts and check agreement at step 12 with the independent direct test for all 160 rows. In `exact.txt` each row gives \(a,d,k,L_{\rm done},Q_{50},Q_{75},Q_{90}\), then all CDF numerators in order with denominator \(2^{k+t-1}\) at date \(t\). Here \(a=0\) encodes CF and zero in a quantile field means beyond the completed horizon. The exact ranges are 32 steps for the ternary signs, 20 for the quinary map and 30–48 for CF. For example the two ternary CDFs at \(k=1,t=32\) have numerators \(1744762433,1136702348\) over \(2^{32}\). Neither median has been crossed.

[C] **Exact CF medians** at \(k=1,\ldots,23\), in order, are
\[
 4,6,8,10,11,13,15,17,18,20,21,23,24,26,28,29,31,33,34,36,38,39,41 .
\]
The exact CF upper quartiles at \(k=1,\ldots,6\) are \(14,19,24,30,36,42\). For example the first median is 4 while the finite sample gives 5. [P][C] For \(3x+5\) and \(5x+1\) all three unconditional Haar quantiles are infinite at every tested position by the respective infinite-horizon proofs. [P] For later crossings we can often avoid computing the exact CDF by enclosing it on both sides.


### Certifying later crossings by probability enclosures

[P] For the ternary rule let \(f_s(m,b)\) be the probability of balanced absorption by \(s\) further free steps. Start at the indicator of \((0,0)\) and update by the mean of the two children, also at absorption. Lower bounds round down and upper bounds round up in units of \(10^{-9}\).

[P] First majorize \(f_s(m,b)\) on each residue \(b\bmod 1024\), for \(0\le m\le36\). Start with one on the cell of \((0,0)\) and zero elsewhere, using one above the level cutoff at every date. Take the maximum over the two lifts modulo 2048 of the updated mean. This preserves the bound by induction, since the lift determines both child residues and levels. In a second table keep both endpoints for the individual signed intercepts \(|b|\le B_m,\ 0\le m\le12\), where
\[
 (B_m)=(8192,8192,16384,24576,32768,49152,81920,131072,200000,300000,400000,500000,600000).
\]
Here use the actual two children. Outside this table use zero and the preceding residue bound. Average over the prescribed first children using the exact prefix weights. Full \(3^m\) through 12 and residues modulo 2048 thereafter suffice since only the residue table needs larger exponents. All signed updates fit 32 bits, and two endpoint numerators plus one are at most \(2\,000\,000\,001\).

[C] For \(3x+1,\ k=1\) the initial impact has even lower coordinate in both cells. After the forced step the states are \((1,2),(1,5)\), equally likely. The enclosure gives
\[
 \Pr(\Delta\le101)\le\frac{999873963}{2000000000}
 <\frac12<
 \frac{1000488674}{2000000000}\le\Pr(\Delta\le102).
\]
Thus the **exact Haar median is 102**. For the other 79 combinations of ternary sign and position in the census the median exceeds 102. For both signs and all 40 positions the 75th and 90th percentiles exceed 102.

[P] **Carry-free compression.** At post-impact date \(s\) put \(r=\min(r_X,r_Y)\) and retain the state
\[
 m,\qquad j'=\max(-1,j+r-s),\qquad B\bmod z^m,
\]
where the oriented relation is \(Y'=A^m X'+B\). The word formulas give
\[
 z^s B=A^{j+r+m}+Q_Y+A^m Q_X .
\]
Both offsets have degree below \(s\), so the bits of \(B\) at indices \(m,m+1\) equal those of \(A^{s+m+j'}\) at \(s+m,s+m+1\) when \(j'\ge0\), and both vanish otherwise. Thus the state determines both transitions. For equal parities 0 or 1 the new intercept is \(B/z\) or \((AB+1+A^m)/z\). At a mismatch, the upward branch gives \((AB+1)/z\), the downward branch \((B+A^{m-1})/z\). At a tie both mismatch branches go up with the same intercept by exchange. The coordinate \(j'\) decreases by one, clipped at \(-1\), unless the minimum count increases. If nonnegative it satisfies \(j'+m\le k\). Balance with \(j'=-1\) is precisely absorption. Use the unconditioned Haar first arm before orienting its flipped bit as in (CF1).

[P] The forward calculation assigns mass \(2^{60}\) according to the exact binomial law of \(j\). At each split take the floor of half the mass twice and charge the discarded unit, if any, as possible future success. Discard upward exits past level \(D\), keeping their masses by exit date \(i\). For success by \(t\) the embedded fair walk from \(D+1\) must reach zero in at most \(t-i\) jumps. The walk bound starts at \(1_{m=0}\), retains one at zero and averages the two neighbors elsewhere, rounding up on the same grid. The exit charge is the mass times this bound, rounded up. Thus absorbed mass is a lower endpoint and adding the two charges gives an upper endpoint. Products use unsigned 128 bits. The parameters \((D,t_{\max})\) are \((19,150),(17,128),(13,72)\) on \(k=1,2\), \(3\le k\le20\), \(21\le k\le40\), respectively.

[C] **Exact carry-free Haar quantiles.** Each row lists consecutive positions. For each entry the upper endpoint at the preceding date is strictly below the target and the lower endpoint at the crossing reaches it.

| [C] percentile | positions | exact post-impact dates |
|---|---|---|
|50|1–10|4, 6, 8, 10, 11, 13, 15, 17, 18, 20|
|50|11–20|21, 23, 24, 26, 28, 29, 31, 33, 34, 36|
|50|21–30|38, 39, 41, 42, 43, 45, 46, 48, 49, 51|
|50|31–40|52, 54, 56, 57, 59, 61, 63, 65, 67, 68|
|75|1–10|14, 19, 24, 30, 36, 42, 49, 55, 61, 66|
|75|11–20|72, 77, 83, 88, 94, 100, 107, 113, 119, 124|
|90|1–2|111, 145|

[C] The files `bounds.txt` and `cfbound.txt` give integer endpoints by cell or position. The verifier in `bracket.py` checks every overlap with the exact CDFs and reports first upper and lower crossings in `bracket.txt`. Zero in a crossing column means beyond the computed horizon. [H] The other ternary and carry-free crossings remain unresolved here.


## Positive starts, exceptional meetings and a rigidity dichotomy

[P] Call a synchronous meeting *balanced* when the two cumulative odd counts agree then. Their difference stays fixed after meeting. For the integer maps, on any fixed finite pair of parity words and fixed direction of the flip, the two affine expressions agree identically if a balanced meeting occurs. An unbalanced equality picks out at most one rational start. Thus even a large finite census can involve many meetings invisible to Haar probability.

### A pointwise obstruction for every nonrepeating multiplier-3 orbit [P]

[P] Fix a positive integer \(x\). For all sufficiently large \(k\) the flipped partner is \(y=x+2^k\). For the three integer maps with \(a=3\), if \(x\) never repeats, then the set of positions whose flips **ever** heal, including unbalanced meetings, has successive gaps tending to infinity if infinite. In particular it has zero upper Banach density. Balanced healing is impossible for all sufficiently large \(k\).

[P] Write
\[
  E_s(v)=\sum_{0\le j<s,\ T^j v\text{ odd}} \log\left(1+\frac d{aT^j v}\right).
\]
Then \(\log T^s v=\log v+K_s(v)\log a-s\log 2+E_s(v)\). All summands have the same sign. For distinct states before time \(s\), the absolute sum is at most \((|d|/(2a))\log(s+1)+O(1)\). Indeed, the \(i\)-th smallest odd state is at least \(2i-1\), and the Taylor remainder after the linear term is bounded by a constant times the reciprocal square of the state, including at 1.

[R: [Wave 31B](../wave31/31b-divergent-summability-and-affine-defects.md), §Pillar 3, Lean-checked `divergent_shortcut_reciprocal_tail_bound`] The shell method for divergent \(3x+1\) orbits gives summability. [P] Here is the extension to the three offsets and finite distinct prefixes needed below. For \(a=3\), on any distinct prefix count visits to \([2^{b-1},2^b)\) for \(b\ge1\). Set aside its last \(b\) dates. Among earlier visits with exactly \(j\) odd steps over the next \(b\) dates there are at most \(\binom bj\), by parity bijection on \([0,2^b)\). Their \(b\)-step images are distinct, positive and bounded by \((1+|d|/2)3^j\), since the normalized affine offset is bounded by \(|d|\sum_{i=1}^j 2^b3^{-i}\) before division by \(2^b\). Split at \(j=\lfloor 3b/5\rfloor\). The small counts together have at most \(C'_d 3^{3b/5}\) images by geometric summation. The larger counts number at most \((1+3/2)^b(3/2)^{-3b/5}\), by binomial weighting. Both bases are strictly smaller than 2 by taking fifth powers. Consequently \(E_s\) is uniformly bounded and the contribution from states \(\ge M\) is \(O_d(M^{-\epsilon})\) for some \(\epsilon>0\), uniformly over all finite or infinite distinct paths, by summation of the reciprocal shell bounds.

[P] If \(y\) meets the nonrepeating \(x\), its own orbit cannot repeat. Moreover its minimum tends to infinity as \(y\to\infty\) through such partners. Indeed, a fixed state \(z\) on any such orbit can occur only at one common date \(s\) across all these orbits. From \(z\), advancing a common sufficiently large number \(l\) of steps gives \(T^{s+l}x\), and injectivity along \(x\) forces the same \(s\) for any two occurrences. Then \(y\le2^s z\) since \(T(v)\ge v/2\). This excludes each finite set eventually, so \(E_\infty(y)\to0\). At meeting time \(t\) the future logarithmic corrections cancel, giving
\[
 K_t(x)-K_t(y)=\log_3(y/x)+\frac{E_\infty(y)-E_\infty(x)}{\log 3}
   = k\log_3 2-\log_3 x-\frac{E_\infty(x)}{\log 3}+o(1).
\]
The left side is integral and eventually positive. Any bounded gap occurring infinitely often has a positive constant subsequence \(g\), which would force \(g\log_3 2\) integral. This is impossible by unique factorization. Arbitrarily large minimum spacing on tails implies the asserted uniform density bound over long intervals.

[P] For \(5x+1\), a nonrepeating \(x\) and any finite balanced meeting, the general logarithmic bound still gives \(t\gg_x 2^{10k}\). Indeed \(\log(1+2^k/x)=E_t(x)-E_t(y)\) and the common sign permits the single absolute bound above. The shell argument used for 3 fails at 5.

### The conditional time window for periodic starts [P]

[P] Suppose \(x\) is eventually periodic for any of the four integer maps, with cycle odd frequency \(\alpha\) and largest cycle point \(C\). For the negative offset there are no balanced meetings at sufficiently high \(k\). For a positive offset, every finite **balanced** meeting at sufficiently high \(k\) must satisfy
\[
  \Delta=\frac{\alpha\log a}{\log 2-\alpha\log a}\,k+
  \begin{cases}
     O_x(1)&a=3,\\
     O_x(\log(k+1))&a=5.
  \end{cases}
\]
For the ordinary cycle \(1,2\) the coefficient is \(\log 3/\log(4/3)\). For \(3x+5\) the balanced hypothesis is already impossible by divisibility. The window makes no existence assertion.

[P] Applying the logarithmic identity around the cycle shows \(\log 2-\alpha\log a\) has the sign of \(d\), since the cycle has odd steps. At impact the pair is \(c=T^k x\) on the cycle and \(v=c+a^{K_k(x)}>C\), with \(K_k(x)=\alpha k+O_x(1)\). The second arm must enter that cycle at its first meeting, since different phases can never merge. Its states before entry are distinct. Even **without** balance, \(T(u)\ge u/2\) gives \(\Delta\ge K_k(x)\log_2 a-\log_2 C\) for finite healing. Under balance \(K_\Delta(v)=\alpha\Delta+O_x(1)\). Hence
\[
    (\log 2-\alpha\log a)\Delta
       =\alpha k\log a+E_\Delta(v)+O_x(1).
\]
For \(a=3\) the correction is bounded, proving both claims for that multiplier. For \(a=5\), absorb the logarithmic bound first to get \(\Delta=O_x(k)\), then substitute.

### Exact dyadic plateaus on polynomials [P]

[P] In the carry-free control with offset 1, encode a finite bit string by its polynomial \(f\), and put \(u=1+z\). Every nonzero polynomial reaches 1. At an odd state other than 1 the identity \(T(f)+1=u(f+1)/z\) decreases \(v_z(f+1)\) by one while preserving degree. Each even step decreases the degree by one. Thus for \(D=\deg f\) and \(s\) at or after the first hit \(\tau(f)\) of 1, \(K_s(f)=s-D\). A flip to zero never heals. Every other pair heals and is balanced exactly when the original degrees agree, equivalently when the positive integer encoding \(x\ge 2^{k+1}\).

[P] More sharply, for each fixed nonzero \(f\), whenever \(k\ge\tau(f)\) and \(k>D\),
\[
   \boxed{\quad \Delta_{\rm cf}(f,k)=2^{\lceil\log_2(k-D)\rceil}.\quad}
\]
At impact the pair is \(1,Y_n\) with \(Y_n=1+u^n\), \(n=k-D\). The first hit of 1 from \(Y_1=z\) takes one step. Induct on \(n>1\), taking \(2B\) the least power of two at least \(n\), and writing \(n=B+r\), \(1\le r\le B\). Since \(Y_n=Y_r+z^B u^r\), the first \(B\) parities agree. Induction puts \(Y_r\) at 1 by that date with \(B-r\) odd steps. Hence \(T^B Y_n=1+u^B=z^B\), which needs exactly \(B\) further steps. This proves the formula and gives liminf 1 and limsup 2 for \(\Delta_{\rm cf}/k\) at each fixed polynomial. This statement does not exchange finite polynomials with Haar series.

### Exhaustive census [C]

[C] For each \(k\), take exactly the million starts \(1\le x\le10^6\) and use XOR, counting ordered starts. For \(k\le19\) the one zero partner is retained as fixed zero and never heals. Deleting it leaves the same successful counts with denominator \(999999\) for strictly positive pairs. Entries \(A/B\) give counts of all meetings and of balanced meetings, respectively. The \(3x+5\) column gives all meetings, with zero balanced throughout. The \(5x+1\) counts stop at **absolute time 64**. All other columns classify eventual behavior. The quantiles are nearest-rank \(50,75,90\) percentiles of \(\Delta\) among the successful \(3x+1\) starts. The files \(\texttt{integer}\{1,-1,5,51,0\}\texttt{.txt}\) give quantiles and maxima for each map, using \(-1\) for empty samples. The carry-free polynomial counts, not tabulated, follow exactly from the preceding theorem, with \(10^6-\mathbf1_{k\le19}\) successes and \(\max(0,10^6-2^{k+1}+1)\) balanced, also checked exhaustively.

| \(k\) | \(3x+1\) | \(Q_{50},Q_{75},Q_{90}\) | \(3x-1\) | \(3x+5\) | \(5x+1\) by 64 |
|---:|---:|---:|---:|---:|---:|
|1|721503/451314|19, 93, 127|409728/343914|46404|6302/6302|
|2|674641/357582|47, 102, 132|384692/317378|46456|10558/10558|
|3|646879/302310|63, 106, 134|366270/297774|45940|9432/9432|
|4|621421/249999|74, 109, 135|335856/264582|45386|6164/6162|
|5|603015/213385|79, 110, 136|311125/237121|45004|3868/3866|
|6|584924/181179|82, 112, 135|286504/209278|44422|2870/2868|
|7|569080/155834|84, 112, 135|266035/185576|43872|1909/1907|
|8|552228/134340|84, 111, 134|246027/163823|43830|1140/1134|
|9|541248/117771|84, 111, 134|228655/141043|43652|766/760|
|10|530966/102692|85, 110, 133|211051/117378|42645|490/484|
|11|519721/91078|86, 111, 133|189930/93087|40338|366/358|
|12|505550/76125|87, 111, 134|170015/65516|36999|194/178|
|13|494151/60808|88, 112, 134|155978/44071|35251|102/82|
|14|505980/46906|87, 111, 133|157343/39866|34604|68/48|
|15|499610/34080|88, 110, 132|161802/37574|36614|54/28|
|16|494680/33064|88, 110, 131|157448/27905|41960|68/24|
|17|494913/35074|87, 109, 130|151323/20879|42109|58/0|
|18|498543/42856|85, 108, 129|153560/15453|47530|62/0|
|19|497660/40819|85, 106, 128|158883/9021|54951|80/0|
|20|497902/38691|89, 111, 133|157469/8964|55435|57/0|
|21|494755/40032|90, 112, 136|155983/5883|59277|72/0|
|22|493764/37761|92, 115, 139|153886/4306|58925|37/0|
|23|501307/37003|96, 115, 142|151161/3472|58915|17/0|
|24|502549/34154|96, 115, 147|152712/1389|51724|9/0|
|25|512698/34245|96, 126, 153|157004/1273|49030|11/0|
|26|511311/36194|96, 126, 153|149980/709|49581|0/0|
|27|512753/35665|96, 134, 153|138789/628|48427|0/0|
|28|505084/31106|100, 134, 164|134938/589|55914|0/0|
|29|502232/32184|126, 153, 172|133759/136|59744|0/0|
|30|504818/30953|107, 153, 172|135449/148|70086|0/0|
|31|507222/34373|123, 153, 172|131295/257|73627|0/0|
|32|503904/34337|126, 148, 164|147333/322|70983|0/0|
|33|504420/40713|126, 153, 164|139685/48|59676|0/0|
|34|508251/44504|126, 153, 164|134853/24|55470|0/0|
|35|495884/39094|126, 153, 172|127485/6|62801|0/0|
|36|508640/42540|126, 153, 172|135691/15|63350|0/0|
|37|498990/37944|134, 164, 172|118489/2|65606|0/0|
|38|510976/38552|134, 172, 218|108208/1|74689|0/0|
|39|514010/34794|153, 172, 218|104686/6|70550|0/0|
|40|504374/26400|134, 172, 218|81445/3|67922|0/0|

[C] At \(k=40\) the \(3x+1\) census has \(477974\) unbalanced first meetings. The minus map has just three balanced meetings. For \(3x+5\) all \(67922\) successes are exceptional. These are finite counts on a fixed initial interval. A miss through step 64 on \(5x+1\) gives no classification at infinite time.

[P] **Certificate method.** Record depth to first cycle entry and label each state by the cycle point obtained by going backwards around that cycle by its depth from its entry point. Two states meet synchronously exactly when the labels agree. For equal labels and unequal depths the first meeting is at the larger depth, since an earlier common off-cycle state would have equal remaining depth on both arms. For equal depths the code advances until first equality. Subtract from each pre-entry odd count the number of odd steps on the label's cycle over that same depth. This difference remains constant after entry, so its equality on the two arms tests balance. The polynomial map uses the same procedure.

[C] The verifier \(\texttt{integer.c}\) traverses cycles from anchors \(0,1\), adding \(5,17\) on the minus map and \(5,19,23,187,667\) for \(3x+5\). The maximum cycle state is at most 5098. All queried starts for those maps reach the labelled table. A missing entry, oversized depth, or failed arithmetic guard aborts. On all five maps a separate direct iteration cross-checks starts \(x\equiv1\pmod{8191}\) up to the certified horizon, and the finite polynomial identities are checked wherever applicable.

[P] For an integer jump of length \(b\) use \(T^b(2^b h+r)=a^{K_b(r)}h+T^b(r)\), \(0\le r<2^b\). From at least \(2^{22}\), no cycle in the three multiplier-3 tables can be encountered before the end of a ten-step jump, since the state through step nine is at least \(8192\). These jumps use unsigned 128-bit intermediates with guarded input below \(2^{120}\) and multiplier after shifting at most \(3^{10}/2^{10}<64\). For \(5x+1\) compare the 64th images using four sixteen-step jumps, then scan successful pairs for the first hit. The bound \(T^s(v)+1\le (5/2)^s(v+1)\) gives a state below \(2^{126}\) for \(s\le64\), \(v\le 2^{40}+10^6\), leaving room for the pre-division numerator. All tests use integer arithmetic.

# III. Gate 0, controls and referee audit

## Two proposed interfaces

[P] **Spectral route.** A putative positive cycle with ordered odd gaps \(g_1,\ldots,g_j\), total \(s\), produces a fixed point of the corresponding composition. In reversed order its value is \(x=2^s A_j/(2^s-q^j)\) in the constant \(+1\) system. Repetitions prescribe compatible residues to arbitrary depth. The numerator must be integral after division and the denominator positive. For a single word the fair probability is \(2^{-s}\). An exclusion by mass alone would need an upper bound smaller than that contribution for a necessary event, with the word and lift retained. The ambient law actually includes the word, and at every depth unit scaling transports the same norm bounds to cycling maps. In particular the spectral radius one gives no exponentially decreasing bound on the quotient operator norms at fairness. [H] A probe that additionally forces a contradiction from simultaneous divisibility and positivity has not been found.

[P] **Damage route.** A divergent positive orbit is injective. The pointwise dichotomy in Part II forces eventual absence of balanced healing and vanishing upper Banach density of all healed positions. A domain-blind estimate giving two arbitrarily high healed positions at bounded separation for **each** positive input would contradict that necessary condition. For an eventually periodic start, infinitely many balanced healings at the ordinary-cycle slope with sublinear error force odd frequency \(1/2\) by strict monotonicity of the displayed timing coefficient. Even this would leave a cycle test. For the ordinary positive rule, a cycle with frequency \(1/2\) has odd gaps of mean 2. Multiplying the odd-to-odd identities gives \(4^j=\prod_{i=1}^j(3+1/x_i)\) at the odd points. Each factor is at most 4 so all \(x_i=1\). Thus sufficiently many **balanced** healings with that timing would settle both parts. No such property is known for the positive starts, including the starts on the ordinary cycle. This implication is an interface, with no claim of necessity.

[H] **Ranked gap ledger.** (1) Supply a pointwise source of balanced high-bit mergers on positive integers, or even bounded gaps of arbitrary mergers to exclude divergence alone. (2) Force the ordinary timing coefficient at those integer mergers using the positive lift and the global unit offset. (3) For a pressure-based alternative, retain the ordered numerator and its divisibility at the cost of a single word. None of these steps follows from the two Haar theorems. [P] The current margin against one exceptional integer is zero, also at \(2^{71}\). Neither route passes as a proof engine.

## Five controls, with a sparse counterexample

[P] For offset \(d\) prime to \(q\), multiplication by \(d\) conjugates \((qx+1)/2^g\) to \((qx+d)/2^g\) on \(\mathbb Z_q\). It preserves Haar, conductors, Hölder and Sobolev norms and is isometric on the indicated Tate algebras. It permutes primitive residues in the Fourier maximum. On the binary integers unit multiplication also conjugates the dynamics, but does not in general preserve a specified XOR experiment.

[P] **Sparse test.** Start at \(x_0=7\). Choose \(d_i=1\) if \(3x_i+1\equiv2\bmod4\) and 7 otherwise, and set \(x_{i+1}=(3x_i+d_i)/2\). All \(x_i\) are odd and grow strictly faster than factor \(3/2\). Use these offsets only at these inputs and use 1 elsewhere. This is a single map, with \(O(\log X)\) edits through \(X\) and a divergent orbit. Altering the binary map on just these points leaves every fixed flip law, and even the whole countable family of almost sure laws, unchanged. Indeed the original preimages of this countable set at all finite dates, and their bit-flipped translates, are countable. For a fixed integer horizon the changed starts through \(X\) are \(O_h(\log X)\) by bounded branching and the fixed-time size bound. Similarly editing the gap substitutions only on the ray leaves their Haar equivalence classes unchanged, since each branch is nonsingular. The modified rules need not preserve continuity, analytic substitution or the iid law **along the planted orbit**. No such stronger invariance is used.

| control | [P] broken implication or distinction | [C] exact witness |
|---|---|---|
| \(3x-1\) | Unit conjugacy and almost sure healing persist. The finite flip laws have the sign correction above. Healing does not force a unique positive basin. | Cycles through 5 and 17 have shortcut periods 3 and 11. |
| \(3x+5\) | Same local spectra and negative drift, but \(5\nmid3^{J+r}\), so balanced healing is impossible. This refutes sufficiency of drift for healing. With zero Haar healing it cannot itself refute an implication **from** healing. | The cycle through 187 has period 27. At \(k=40\), 67,922 integer mergers are all unbalanced. |
| \(5x+1\) | Positive real drift, polynomial Fourier order, rare healing and a linear conditional clock are compatible with positive cycles. No specific escaping integer follows. | 13 and 17 each have period 7. The finite inequality and the independent upper certificate bound the healing mass. |
| \(\mathbb F_2[z]\) | Exact parity coding survives. The carry tail vanishes, mass density tends to zero, and the degree test permits healing on a linear scale. Other offsets need separate analysis. | At offsets 13, 31, 35 in binary encoding the cycles through 1 have periods 3, 4, 5. Each offset itself is fixed. |
| sparse \(O(\log X)\) | Even simultaneous almost sure healing and all unchanged fixed-window statistics permit a positive escape. The global constant-offset identity fails on the ray. | The first 512 steps contain 245 altered offsets and reach a 303-bit integer. |

## Theorem M

[R: [Theorem M autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, Tests 59, 64, 76, 93, 133 and 153 in [`docs/STATUS.md`](../../docs/STATUS.md), and [Dossier #32](./coalescence-and-entire-dynamics.md) §12 and the F-REC/F-LOC rows of [Dossier #21](./rotating-local-limit-and-fusion-graphs.md) for the record and locality rows] The test concerns implications uniform over the stated premises. A countermodel to one such implication need not preserve every other premise.

| class | [P] outcome for C141 and C142 |
|---|---|
| F0 | Periodically affine coding permits the minus cycles. A proof relying only on the two affine branches and parity bijection cannot exclude them. |
| F1 | Positive integers are dense locally. Closed local constraints extend to the negative representatives, and multiplication by a unit preserves the selected spectral data. Ordered positivity fails to transfer. |
| F2 | The countable ray leaves all binary Haar experiments unchanged while introducing escape. Even the two-point edit \(d(5)=d(11)=7\) creates the odd cycle \(5,11\). |
| F3 | Offsets 1 and 7 meet the bounded positive \(1\bmod6\) restriction. The fixed \(d\) in the affine numerator is exactly the line lost under steering. |
| F4 | A Haar null set can contain all positive integers. Neither a far-tail law nor a density-one statement excludes one specified infinite history. |
| F5a | Every word gives a rational fixed point when the denominator is nonzero. Integrality and the orientation of \(2^s-q^j\) are separate requirements. |
| F5b | No argument here bounds complexity by a fixed number of circuits. The growing-displacement proof is uniform in initial shifts at a specified scale, with no claimed bound on all cycle words. |
| F6 | Synchronizing all positive starts or assuming eventual membership in one basin would supply the missing global conclusion. The sparse-gap implication actually proved is one-way. |
| F7 | A Fourier row is strictly below the operator norm, and even a sharp primitive maximum does not control the phase sum at an individual lift. The positive Fourier test proves a lower bound. |
| F8 | At five the fair gap entropy \(2\log2<\log5\) forbids uniform coding by typical words. The suffix proof keeps the probability of the extra digits and the constant Fourier mode. |
| F9 | A local unit rescaling can change the integral lift. The powers of 3 in the displacement expose the factor 5 in the balanced numerator even when the local spectra coincide. |
| F10 | Predecessor counts alone do not specify which partner meets at which date. Cycle phase labels are needed even in the finite census. |
| F11-NF | Local valuations and the triangular determinant work without a preferred real embedding. They cannot establish positive rational integrality across number fields. The integer shell argument uses a specifically ordered discrete set. |
| F12-GGT | Metric contractions, affine displacements and count differences omit the full numerator test. The two signs preserve the local metric geometry while changing positive cycles. |
| F-REC | Gap prefixes share their totals. The tilted entropy proof accounts for conditional information explicitly. Both damage arms use the same free bits. Product estimates apply only to genuinely independent blocks. |
| F-LOC | Finite details terminate, yet the infinite spectrum is a disk. Pointwise integer meetings may be singleton intersections. The order of the cutoffs, long-time limits and conditioning therefore matters. |

## Adversarial checks and reproducibility

[P] The two most consequential degeneracies are the collision of the first two analytic diagonal entries and the wait at a balanced but nonzero intercept. Passing through either by a formal division or an assumed fair clock would create a spurious conclusion. The root-row calculation retains every residue section. The frequency computation warms up its cyclic recurrence before scoring, includes the conjugate pair only once and separates the runner-up. The integer counts retain zero partners explicitly. For the sparse test the escaping history is exceptional in the very same probability space.

[C] Run `replay.sh` from the Stage-1 certificate bundle, from any working directory, on a Linux host with GCC and Python 3. It sets the virtual-memory limit to 240000 KiB, bounds the full run and each compiled or interpreted test by 12 seconds, compiles all nine C programs from source with GCC, and uses standard-library Python 3. It checks the source manifest, the archived tables and every regenerated output in a fresh directory. The programs use signed and unsigned 128-bit integers where indicated, two's-complement signed extension and GCC arithmetic right shifts. The numerical manifests are `sources.sha256` and `outputs.sha256`. If the adjacent manuscript is present, the replay also checks `manuscript.sha256` and compares the displayed tables to regenerated data. The certificate set covers all 19 output files. The SHA-256 of `outputs.sha256` is `3184f442248e1adc82642ac7e9b0a287f537854d84027c1d1316e6cb6e1575a6`. One discarded exploratory parameter sweep for the expanding-map lower bound reached the 12-second timeout. The final fixed certificate and the complete replay finished within the limit.

| [C] certificate | coverage |
|---|---|
| `controls.py` | offsets, periods, sparse ray, finite pressure and projection checks, digit means |
| `fourier.c` | exhaustive primitive pairs, integer score margins, nine-place floors |
| `tate.py` | closed numerators, triangular equations, Laurent values and root lifting |
| `five.c`, `quinary.c` | lower subsolution and all-position upper bound for the expanding control |
| `cf.py` | direct polynomial and clock witnesses |
| `damage_pre.c`, `damage_hit.c`, `damage.py` | exhaustive prefixes, direct 12-step counts, sampled long continuations and density bounds |
| `quantiles.c`, `exact.py` | merged exact CDFs, comparison to direct counts and certified quantile crossings |
| `bounds.c`, `cfbound.c`, `bracket.py` | rigorous interval bounds and quantile crossings past the exact counts |
| `tables.py` | manuscript comparisons and display checks |
| `integer.c` | 40 million ordered pairs per rule, phase, balance and first meeting, finite horizon for 5 |

[H] **Unresolved questions.** The exact mean digit density, the fair ternary Fourier rate, full point-spectrum classification in the subcritical cases, a closed unconditional limit for the linear-time survival profile and an exact quinary joint exponential rate are not claimed. The long-horizon sample does not settle unresolved Haar quantiles. No proof or disproof of the integer conjecture is claimed.

## Referee Certification Record (Stage 2, Wave 134)

**Verdict:** `CERTIFIED WITH ERRATA`. There are 0 fatal errors, 5 absorbed errata (`E1–E5`) and 10 minor notes. The audit ran 20 independent check families covering 139,050 atomic comparisons with 0 unexplained mismatches. Every job ran under `ulimit -v 240000` and a 12-second timeout.

**Replay and integrity.**
- All 17 source digests, all 19 output digests, the manuscript digest and the frozen `Statement.lean` hash verify. The published SHA-256 of `outputs.sha256` matches.
- The Stage-1 replay passes in four configurations: in place, relocated without the manuscript, relocated with it, and from a foreign working directory. Each took 7.8–8.3 s.

**Independent recomputation.** The referee wrote all of this from scratch and reused no Stage-1 code.
- **Fourier census.** All 27 rows (\(3^1\)–\(3^{16}\), \(5^1\)–\(5^{11}\)) reproduce winner and nine-place floor, along with the four depth ratios.
- **Theorem 141.1.** Finite-depth matrices in 14 configurations give full norm \(\sqrt{B_n}\), quotient and detail norms increasing to it, and nonconstant rows strictly below the constant row.
- **Tate algebra.** 383 exact rational checks cover the Appell identity, the \(N_k\) closed form, the moment and Laurent tables, and the Theorem C valuations for \(k\le80\).
- **3-adic arithmetic.** 3602 valuation checks of Theorem C hold for \(k\le1801\). The Hensel root \(\tau\equiv46132375050658\bmod3^{30}\) is reproduced.
- **Prefix laws.** Meet-in-the-middle equals brute force for 28 cases, and all 160 laws run for \(t\le40\).
- **Damage rows.** 20/20 exact pre-impact rows match. 200/200 hit-12 rows match.
- **Exact chain.** It equals brute force for \(n\le24\), reproduces the \(k=1\) CDF through \(t=32\), and extends it to \(t=40\).
- **Median.** The median 102 is certified at \(3x+1,\ k=1\), with \(\Pr(\Delta\le101)\le0.499649<\tfrac12\le\Pr(\Delta\le102)\). The other 79 cells and all 160 upper quantiles are confirmed beyond 102.
- **\(5x+1\) control.** The subsolution was found independently: 67,584 lift inequalities, minimum ratio \(1.000974\). The quinary all-position bound has maximum \(0.373868<3/8\).
- **Carry-free control.** All 40 medians, 18 upper-quartile dates and one 90th-percentile date are certified.
- **Integer census and controls.** The census matches 200/200 rows (\(2\times10^8\) ordered pairs). 66,105 control checks pass. The \(\Psi\) table matches 6/6. 300 direct manuscript-table cells match.

**Proof audit.** Every proof was re-derived line by line:
- the section formula, coherent-packet attainment and row inequality of Theorem 141.1;
- the pressure formula and closed-disk spectra of Theorem 141.2;
- the suffix projection lemma, the three- and five-adic Fourier bounds and the many-centers bound;
- Theorems A–C, including the right inverse, \(S=(I-\theta D_F)^{-1}A\), \(F/R>0\) and the Jordan block;
- the carry-overshoot limit of Theorem 142.1;
- the \(\Psi\) identity, the Lipschitz error and the pair-separation barriers of Theorem 142.2, with \(3/5\) and \(2/3\) attained;
- the checkpoint, Hölder and elementary tail arguments behind (H1)–(H2);
- the \(5x+1\) lower and upper bounds;
- the carry-free healing criterion and dyadic plateaus;
- the pointwise integer obstruction and the periodic window.

No step failed.

**Absorbed errata.**
- `E1`: the uniform rectangle estimate was presented without its status. The page is AI-assisted, author-checked only and not independently reviewed, and the result is ineffective through the Subspace Theorem. It is now a flagged input, and the two growth statements and (H5) that use it are tagged conditional. The elementary route keeps (H1)–(H2) unconditional.
- `E2`: the C137 radius bracket was printed closed. It now carries the strict upper end of Dossier #35 and the Stage-2 sharpening \(1.036988\le\rho<1.037502\).
- `E3`: bare locators "Wave 118A", "Wave 116A", "Dossier 15" and the autopsy labels are now repository-relative dossier and autopsy links. The section numbers resolve there.
- `E4`: "the independent law has finite valuations" referred to the literal fair moments, whose series diverges. It now says regularized (formal) independent-offset moments.
- `E5`: public hygiene. An internal author byline, an internal tool name in the Davis attribution and an absolute temporary replay path were removed.

**Minor notes.**
- `M1`: the baseline cited the Elimination Filter as Tests 1–167. It is restated against the current filter, and this wave is Tests 170–171.
- `M2`: the Tao arXiv version was unpinned. The locators were checked on v7.
- `M3`: the census text described a polynomial column absent from the table. It now refers to untabulated counts. The closed form was independently confirmed on 40/40 rows.
- `M4`: at the carry-free \(k=1\) cell, \(\Pr(\Delta\le4)=\tfrac12\) exactly. The median 4 holds under the stated first-reaching convention and is convention-sensitive.
- `M5`: the Stage-1 replay writes its scratch directory inside the bundle. An earlier killed run left two stale scratch directories, since the cleanup trap does not fire on `SIGKILL`. They are harmless to the digests.
- `M6`: the full replay takes about 8 s wall-clock against a 12 s cap, but about 32 s of CPU spread over parallel jobs. A host with fewer cores will exceed the cap.
- `M7`: the stratified long-horizon simulation table is sample-based and was replay-checked only. It settles no quantile.
- `M8`: three carry-free quantile dates (\(Q_{75}\) at \(k=19,20\); \(Q_{90}\) at \(k=2\)) were replay-checked but not independently re-certified.
- `M9`: the one-arm finite inequality behind the \(5x+1\) lower barrier is asymptotically tight (worst slack about \(10^{-20}\)). It was verified in exact arithmetic.
- `M10`: thin margins in the Fourier census, such as a winner gap of \(7.1\cdot10^{-6}\) at \(5^5\), are resolved by the integer enclosures. Floating-point reproduction alone would not suffice.

No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **[H] `Collatz.Conjecture` remains open; neither direction is established here.**
