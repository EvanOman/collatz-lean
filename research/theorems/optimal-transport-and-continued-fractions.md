# Stage-2 Certified Dossier #36 — Optimal Transport of Collatz Walks and Continued Fractions of Cycle Points (Continents 139–140)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA` (Stage-1 Wave 118B + Cross-Model Hostile Referee Certification Wave 132, errata `E1–E3` absorbed; see the Referee Certification Record).** Paper mathematics with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
>
> **External dependency map (`[R]`):**
> - **(SW)** D. Simmons and B. Weiss, *Random walks on homogeneous spaces and Diophantine approximation on fractals*, [Definition 8.5 and Theorem 8.9](https://arxiv.org/pdf/1611.05899) (p. 28). Gauss-map equidistribution for general algebraic self-similar measures. Definition 8.5 allows compact irreducible IFS that are only *contracting on average*, and in dimension one every similarity is algebraic. Checked on source.
> - **(BHZ)** T. Bénard, W. He and H. Zhang, *Khintchine dichotomy and Schmidt estimates for self-similar measures on \(\mathbb R^d\)*, [v2, Theorem 1.1](https://arxiv.org/pdf/2508.09076v2) (pp. 2–3). Stationary measures of irreducible randomized similarity IFS with finite exponential moment; such a measure exists exactly when the IFS is contractive on average. The theorem gives the monotone dichotomy and the all-pairs counting asymptotic. Checked on source.
> - **(KM)** D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, [Theorem 1 and Corollary 3](https://arxiv.org/pdf/1907.04593). Checked on source. Used for the fair-bias reduced criterion and for ambient dimensions.
> - **(BV)** V. Beresnevich and S. Velani, [mass transference principle, Theorem 2](https://arxiv.org/pdf/math/0412141). Used for ambient Hausdorff-measure statements only; not reopened at Stage 2.
> - **(BW)** Baker–Wüstholz, as stated in [Beukers' notes, Theorem 5.2.3](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf). Used only for the critical extension of (16); not reopened.
> - **(MV)** H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), in the form used by [Dossier #18](./extremal-records-and-modular-cutoff.md) §7.
> - **Contrast inputs (§10.4):**
>   - Pollington–Velani–Zafeiropoulos–Zorin ([arXiv:1906.01151](https://arxiv.org/pdf/1906.01151)), not reopened.
>   - Baker–Banaji ([arXiv:2602.05593](https://arxiv.org/pdf/2602.05593)) Theorems 1.5 and 1.7. Checked on source; their Theorem 1.5 restates their reference [35], Theorem 3.
>   - Polasek–Rela ([arXiv:2408.04148](https://arxiv.org/pdf/2408.04148)) Theorem 1.4(i), (6). Checked on source; (6) is stated as a limsup.
>   - Queffélec–Ramaré, Théorème 1.4, not reopened.
> - **Repository inputs.**
>   - [Dossier #18](./extremal-records-and-modular-cutoff.md): Theorem F items 3, 5 and 6, Theorem G (13)–(15), and “Typical primes”. No external-review flag.
>   - [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) (Stage-1 Wave 117A): Theorems 9.1, 9.2, 10.1, (10.1)–(10.2), and the self-contained endpoint-singularity argument of §8. **Dossier #33 inherits an external-review recommendation (D19)**, but only for the lower halves of its Theorem 5.1. Everything imported here lies in its D19-free Part II or in that self-contained [P] argument, and none of it uses its (KK) dimension statements (Stage 2, `E3`).
>   - [Dossier #30](./canonical-wraps-and-rational-denominators.md) (Stage-1 Wave 115A): Theorem 127.2 with formula (2), and Theorem 128.2. **Dossier #30 contains a conditional block resting on Dossier #7 Theorem B, which carries an External-Review Flag.** The imported results are explicitly unconditional there (`E3`).
>   - Theorem M ([autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md)), [Dossier #29](./ramsey-posets-and-affine-ggt.md) Theorem 13 (`F12-GGT`) and the Theorem M table of [Dossier #32](./coalescence-and-entire-dynamics.md). Audit vocabulary only.
>
> **Conditionality:** none beyond published inputs. Several statements rest on those inputs:
> - the singular-chamber pathwise statements of Theorem 140.2 use (SW) and (BHZ);
> - the fair-bias Duffin–Schaeffer clause uses (KM);
> - the critical extension of (16) uses (BW).
>
> No statement depends on a flagged repository result.
>
> **Scope boundary:** permanent theory with fast-kill controls. The transport results concern random affine kernels and modular walks. The continued-fraction results concern stationary laws and uniformly sampled rational cycle words. Every mechanism is tested against \(3x-1\), \(3x+5\), \(5x+1\), a carry-free \(\mathbb F_2[z]\) control and sparse edits. Nothing here proves or refutes cycle-freeness or non-divergence. Stage-1 record: [`wave118b-c139-optimal-transport-and-c140-continued-fractions.md`](../autopsies/wave118b-c139-optimal-transport-and-c140-continued-fractions.md).
>
> **Notation note:** \(D\) denotes a relative entropy in §§2, 5 and 6, and a cycle denominator \(2^S-3^K\) in §§11–14. \(m\) is a modulus in Part I and a Euclidean length in Part II. \(T_i\) are stopping times in §12. Each meaning is fixed within its section.

## Abstract

[P] For the additive geometric Syracuse kernel, every distinct pair of probability laws contracts **strictly more** than the advertised factor \(1/3\) in every finite Wasserstein order. Yet \(1/3\) is sharp, and at order infinity equality holds for every pair. The endpoint proof uses the leading term of a geometric Fourier polynomial at a ramified cyclotomic prime. For the real walk, crossing can improve on synchronous transport. The moment root controls the *infimum* of the curvature.

[P] Modular transport depends on the metric and its normalization. In the scaled cycle metric we classify all subsequential worst-start profiles by a 2-adic limit of the modulus and a resonance depth. In the graph metric a coupling to a dyadic grid locates the transition to sublinear distance. Neither diameter-scaled distance has a universal step cutoff at the entropy time. The continuous modified log-Sobolev constant has order \((\log m)^{-3}\), while the one-step relative-entropy contraction coefficient equals one and stationary entropy production is infinite.

[P] In both open real drift chambers we obtain simultaneous normality in every integer base with the order of the iterated logarithm for discrepancy. Affine stationarity also gives a direct irrationality-exponent proof. Using the metric results specified in §10, we obtain Gauss block frequencies, Khinchin and Lévy limits even for singular laws. On fixed-weight rational slices we prove exponential rarity of sublinear Euclidean depth below criticality, a positive-length initial segment with limit statistics near any fixed subcritical bias, and the **full** length and digit laws when \(K/S\to1/2\). No integer convergence or nontrivial-cycle exclusion follows from these distributional results.

[C] The tables cover 30,299,716 words in 177 slices, both mechanical phases at 25 approximants, and both distances for every pair at every odd modulus from 3 through 257.

### Conventions, provenance and targets

[P] A tag governs its paragraph, displayed formulas, theorem and proof, or explicitly headed table until replaced. [P] denotes deduction, including deductions from stated inputs, [C] a finite exact computation, [R: precise source] an imported result or attribution, and [H] a conjecture or unresolved issue. No formal verification is asserted. We use elementary probability, Fourier analysis, linear algebra, measure theory and calculus in their usual forms. Logs are natural unless marked. All probability-one statements for a parameter are for each fixed parameter, with simultaneous conclusions only over the countable families indicated.

[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), definitions `step`, `iter`, `Conjecture`] The target is eventual hitting of 1 for **every positive integer** under halving on evens and \(3x+1\) on odds. [P] The shortcut halves immediately after an odd step. This preserves hitting of 1 since the omitted value is even and greater than 1. The deterministic shortcut, its randomly chosen affine branches, and its odd-to-odd acceleration are different maps.

[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3, [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2, Test 44 and Tests 131, 154, 163, [Dossier #18](./extremal-records-and-modular-cutoff.md) §§6–7, [Dossier #30](./canonical-wraps-and-rational-denominators.md) Theorem 127.2, [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) §§7–10] Test 44 already discusses the synchronous 3-adic bound and its TV cost. We use the modular spectral estimates as comparisons and to bound the late tail of the raw distances. The new issues are optimality, signed edge flow, metric-dependent profiles, normality and Euclidean depth. We do not study transfer spectra on function spaces or bijective integer permutations. Section and theorem numbers of Dossiers #18, #30 and #33 are those of the linked files. We include the needed real-law and sieve arguments so that their use here is self-contained.

# I · Continent 139

## 1. The ternary tree distinguishes finite and infinite order

[P] Put \(d(x,y)=3^{-v_3(x-y)}\) on \(\mathbb Z_3\), with zero on the diagonal. Write \(W_r\) for the infimum over couplings of the \(L^r\) norm of distance, including essential supremum. For a kernel \(K\), \(\kappa(x,y)=1-W_1(K_x,K_y)/d(x,y)\) for distinct points. Let \(G\) have \(\Pr(G=g)=p(1-p)^{g-1}\), \(g\ge1\), \(0<p<1\). Set \(\eta=\mathcal L(2^{-G})\) and \(K_x=\mathcal L(3x+2^{-G})\). Subscript \(j\) on a measure denotes reduction modulo \(3^j\), and \(\Delta_j(\mu,\nu)=\|\mu_j-\nu_j\|_{\rm TV}\), one half the absolute sum.

**[P] Theorem 139.1.** For \(1\le r<\infty\),
\[
 W_r^r(\mu,\nu)=(1-3^{-r})\sum_{j\ge1}3^{-r(j-1)}\Delta_j(\mu,\nu),\qquad
 W_r(\mu K,\nu K)< W_r(\mu,\nu)/3\quad(\mu\ne\nu).
\]
The supremum ratio is \(1/3\), even restricted to point masses. For every pair,
\[
 W_\infty(\mu K,\nu K)=W_\infty(\mu,\nu)/3.
\]
For \(h=v_3(x-y)\), an exact curvature formula is
\[
 \kappa(x,y)=1-\tfrac{2}{9}\sum_{l\ge0}3^{-l}
 \|\eta_{h+2+l}-\tau_{3(y-x)}\eta_{h+2+l}\|_{\rm TV},                 \tag{1}
\]
where \(\tau\) translates. Thus \(\kappa>2/3\) everywhere and its infimum is \(2/3\).

[P] **Tree proof.** The cost is the displayed sum with indicators of unequal residues. On a finite tree match common leaf mass first, then match as much as possible inside each parent, continuing upwards. Each vertex passes a surplus of only one sign, so every level attains its TV lower bound. Lift to the given conditionals and take a weak limit on the compact product. Cylinder events are clopen. The same coupling realizes the infinite-order cost, which is \(3^{-(j-1)}\) at the first differing level \(j\).

[P] At output level 1 both laws agree. At level \(j+1\) the difference is the input difference at \(j\) inserted at multiples of 3 and convolved with \(\eta_{j+1}\). Every translate involved has exactly the same support, all units, with positive mass on each. Indeed 2 has order \(2\cdot3^j\) by successive cubing of \(4=1+3\). The finite masses at \(2^{-g}\), \(1\le g\le 2\cdot3^j\), are \(p(1-p)^{g-1}/(1-(1-p)^{2\cdot3^j})\). Consequently TV decreases strictly at every nonzero input level. This proves the strict bound and (1). As \(h\to\infty\), any fixed finite list of atoms has distinct residues already at \(h+1\). Translation by \(3(y-x)\) moves each one at level \(h+2\) without meeting another listed atom. Taking arbitrarily large finite lists proves all the sharp suprema by the series formula. For \(n\) steps the same argument with the countable noise sum gives supremum \(3^{-n}\).

[C] For \(p=1/2,x=0,y=1\), the level-2 TV is \(5/7\). [P] Even bounding every later term by one gives \(W_1\le17/63<1/3\). This already falsifies the proposed all-orders identity.

### 1.1. No loss of the first differing level

[P] It suffices that the output at \(j+1\) determines the input at \(j\). Restrict to the unit coset of the even gaps \(G=2,4,\ldots\), divide out its positive mass and subtract \(4^{-1}\) before dividing by 3. The resulting channel is convolution on \(\mathbb Z/3^j\) with a geometric mixture at
\[
 u_i=4^{-1}(4^{-i}-1)/3,\qquad i\ge0,
 \qquad z=(1-p)^2 .
\]
For a primitive character of conductor \(3^n,\ 1\le n\le j\), write \(\zeta\) for its primitive root. We need \(\sum_{i<3^n}\zeta^{u_i}z^i\ne0\). The map \(i\mapsto u_i\) is compatible on all ternary quotients and
\[
 u_{i+3^l}-u_i\equiv-3^l\pmod{3^{l+1}}
\]
by the binomial expansion, including \(l=0\). Put \(L=3^{n-1}\). The sum factors as \(F(z)(1+\zeta^{-L}z^L+\zeta^{-2L}z^{2L})\) with \(F(z)=\sum_{i<L}\zeta^{u_i}z^i\). The last factor is nonzero for \(0<z<1\). For \(L=1\) we are done.

[P] **Cyclotomic calculation.** Put \(\varpi=\zeta-1\). In \(\mathbb Z[\zeta]\) reduction modulo \(\varpi\) gives \(\mathbb F_3\) by \(\Phi_{3^n}(1)=3\), and \(3\) is divisible by \(\varpi^{2L}\) by multiplying \(1-\zeta^a\) over units. We claim
\[
 \varpi^{1-L}F(1+\varpi T)\equiv(T-1)^{L-1}\pmod{\varpi},              \tag{2}
\]
with integral coefficients after division. Compute in characteristic 3 to precision \(\varpi^L\), using \(u_i\bmod L\) since \((1+\varpi)^L\equiv1\). In a sum of length \(3^{l+1}\) group \(i=i_0+d3^l,\ 0\le d<3\). To precision \(\varpi^{3^{l+1}}\) the three terms are in geometric progression with ratio
\[
 R=((1+\varpi)^{-1}(1+\varpi T))^{3^l}.
\]
Their multiplier \(1+R+R^2=(R-1)^2\) equals
\(\varpi^{2\cdot3^l}(T-1)^{2\cdot3^l}\) modulo \(\varpi^{3^{l+1}}\). The remaining sum now needs only precision \(\varpi^{3^l}\). Induct down to length one, proving (2). For the complex-conjugate coefficients with the **same** variable substitution one gets \((T+1)^{L-1}\). These monic reductions are coprime, so the resultant of the two divided polynomials is nonzero (reduce its Sylvester determinant). A real root of \(F\) would annul both. This proves invertibility at every finite level and completes the \(W_\infty\) proof. \(\square\)

## 2. Transport entropy, concentration and the integer discontinuity

[P] The unique stationary law here is \(M=\mathcal L(\sum_{i\ge0}3^i2^{-G_i})\) for independent gaps. Convergence and uniqueness follow by the ultrametric and contraction. The often-used Syracuse sum \(X_3=\sum_{j\ge1}3^{j-1}2^{-(G_1+\cdots+G_j)}\) has instead branches \((3x+1)/2^G\). Its common-noise bound also holds, but (1)–(2) concern the kernel **as posed**. The following bounds apply to both stationary laws.

[P] For either law \(\lambda\), with \(D\) denoting relative entropy, we have
\[
 W_1(\nu,\lambda)^2\le D(\nu\|\lambda)/2,\quad
 W_r(\nu,\lambda)^{2r}\le D(\nu\|\lambda)/2,\quad
 \Pr_\lambda(|f-Ef|>t)\le 2e^{-2t^2}
\]
for real 1-Lipschitz \(f\) and finite \(r\ge1\). Indeed a maximal common-mass match costs at most TV in \(r\)th power. Grouping by a Hahn positive set via Jensen reduces the entropy bound to binary KL, whose second derivative in its first argument is at least 4. The centered log moment generating function of \(f\) has second derivative equal to tilted variance, at most \(1/4\) by range one. Integrate twice and optimize Chernoff. For both laws the first digit has probabilities \(1/(2-p),(1-p)/(2-p)\). Its indicator shows that \(1/2\) in the first bound is sharp **uniformly in \(p\)** by an infinitesimal tilt as \(p\downarrow0\). Tilting that digit by probability \(\epsilon\) costs \(O_p(\epsilon^2)\) in entropy and forces \(W_r^r\ge|\epsilon|\). Thus a quadratic \(T_r\) for \(r>1\), including \(T_2\), is impossible.

[P] **Exact fixed-law version.** The best constant \(B\) in \(W_1^2\le B D\) is the following convergent finite-tree prescription. At depth \(j\), anchor one leaf value at 0 and take the vertices \(v\) of the polytope \(|v_i-v_k|\le d(i,k)\) on distinct leaves. Set
\[
 B_j=\max_v\sup_{s\ne0}4s^{-2}\log\sum_i\lambda_j(i)
 e^{s(v_i-\lambda_j v)},\qquad
 \sqrt{B_j}\le\sqrt B\le\sqrt{B_j}+\sqrt{2}\,3^{-j}.                  \tag{3}
\]
The exact optimal subgaussian proxy gives \(2e^{-t^2/B}\). Indeed the tree formula at \(r=1\) also proves Lipschitz duality here. Assign to each level \(i\) cylinder the sign of its mass difference times \((1-1/3)3^{1-i}/2\), and sum along branches. The resulting function is 1-Lipschitz and realizes the series. For any bounded \(g\), \(\log\lambda e^g=\sup_\nu(\nu g-D(\nu\|\lambda))\) by subtracting KL against the tilt. Optimization in \(s\) gives (3)'s variational expression in both directions. Convexity gives the finite vertex maximum. A representative per leaf approximates \(f\) within \(3^{-j}\). The error has range at most \(2\cdot3^{-j}\), so its centered exponential bound corresponds to \(B_{\rm err}=2\cdot3^{-2j}\). Hölder with exponents chosen in proportion to the two square roots adds their square roots. This proves the enclosure. Finite masses are obtained by truncating the sums and reducing each geometric gap modulo \(2\cdot3^{j-1}\).

[P] The deterministic odd Syracuse function is discontinuous at **every odd integer** for the 3-adic topology. Fix \(x\), choose \(g\ge1\) of opposite parity to \(v_2(3x+1)\), and solve \(y\equiv x\bmod3^n,\ 3y+1\equiv2^g\bmod2^{g+1}\) by CRT. The two outputs differ already modulo 3. Each fixed branch contracts. Deterministic selection of the branch loses continuity. [P] At 1 the sequence \(1+2\cdot3^n\) works for **every** \(n\), since its image is \(2+3^{n+1}\equiv2\bmod3\) while the image of 1 is 1 (Stage 2, `M5`). [C] Checked directly through \(n=59\).

## 3. Real and wrapped walks

**[P] Theorem 139.2.** Write \(A(x)=x/2,\ B(x)=(ax+1)/2\), \(a=3,5\), with probabilities \(1-p,p\). For \(x<y\) and any distance \(d\), put
\[
 S=(1-p)d(Ax,Ay)+p\,d(Bx,By),\quad
 E=d(Ax,By)+d(Bx,Ay)-d(Ax,Ay)-d(Bx,By).
\]
The exact cost is \(S+\min(p,1-p)\min(E,0)\). This holds even with coincident sites, by splitting labels. Indeed the two off-diagonal entries are equal and range from 0 to \(\min(p,1-p)\).

[P] In \(d_\alpha=|x-y|^\alpha,\ 0<\alpha\le1\), the exact global \(W_1\) Lipschitz coefficient is
\[
 \rho(\alpha)=(1-p)2^{-\alpha}+p(a/2)^\alpha .
\]
The common-branch coupling gives the bound also for laws with finite \(\alpha\)-moment, and close pairs have \(E>0\). In fact the coefficient at time \(t\) is \(\rho(\alpha)^t\). Choose a positive \(x\) away from the finitely many intersections of distinct affine word maps. For \(y\) sufficiently close each label's own image is nearest, with duplicate maps merged. Sum the powers of slopes. The same proof gives \(W_r(d_\alpha)\) coefficient \((E A_{\rm slope}^{\alpha r})^{t/r}\) and at infinity \((a/2)^{\alpha t}\) by the nearest-site bound for the largest slope.

[P] At \(\alpha=1\) matching in order is optimal by the triangle inequality on the line in its ordered form. At \(0<\alpha<1\), \(y=ax+1\) gives \(Ay=Bx\), so strict subadditivity makes \(E<0\). For the fair walk the ratio there is \(\frac12((a+1)/2)^\alpha\). For \(a=5,\ \alpha=1/2\) this is \(\sqrt3/2<1\), despite negative worst curvature. Thus a universal negative *pairwise* sign would be false.

[P] The infimal curvature is \(1-\rho\). Strict convexity, \(\rho(0)=1\), \(\rho'(0)=p\log a-\log2\) and divergence at infinity give exactly one positive root of \(\rho=1\) when the drift is negative, with positive curvature below it and negative above it. Only roots in the metric range are transitions there. For nonnegative drift the infimum is negative at every positive metric exponent. At fair bias the root is 1 for 3 and there is no positive root for 5. Powers above 1 are not distances here.

[P] In \(d_{\log}\) on \(x,y>0\) matching in order after logs gives
\[
 \kappa(x,y)=p\left(1-\frac{\log((ay+1)/(ax+1))}{\log(y/x)}\right)\in(0,p).
\]
Its infimum is zero by sending \(x\to\infty\) at fixed \(y/x>1\). For the deterministic shortcut on a fixed branch simply omit the mixing. No assertion here uses a finite mean of a fair perpetuity.

### 3.1. The cut at zero matters

[R: [Dossier #30](./canonical-wraps-and-rational-denominators.md) §127.2, Theorem 127.2 and formula (2), unconditional there] The limiting canonical wrap uses equal probabilities on \(A(u)=u/2,\ B(u)=\{au/2\}\) with \(0\le u<1\). [P] This is a representative convention. Neither half-integer slope descends as a linear map of the quotient. There is no finite \(d_{\log}\) on this circle from the stated formula. In particular 0 is a state and \(2/a\) can map to it.

[P] With the ordinary circle metric \(d(u,v)=\|u-v\|_{\mathbb R/\mathbb Z}\), the exact answer at every pair is
\[
 1-\frac{\min\{d(Au,Av)+d(Bu,Bv),\ d(Au,Bv)+d(Bu,Av)\}}{2d(u,v)}.
\]
On the open representative interval the local cost ratio is \((1+a)/4\), including collisions by direct evaluation. At the seam take \(u=0,v\uparrow1\). Both images of \(v\) tend to \(1/2\), so the infimum curvature is \(-\infty\) for both multipliers. At \(u=0,v=2/a\) the ratio is \((1/a)/(2\min(2/a,1-2/a))\), giving positive curvature for both.

[P] On positive representatives excluding outputs zero, sort the two outputs at each input as \(l(u)\le h(u)\). The chart log cost is exactly \(\frac12(|\log(l(u)/l(v))|+|\log(h(u)/h(v))|)\). Local curvature is
\[
 1-\tfrac12(1+au/(au-2j)),\qquad j=\lfloor au/2\rfloor
\]
away from the cuts (also at an interior label crossing in the one-point limit). It vanishes on the first strip and tends to \(-\infty\) at each subsequent left endpoint. There is one such interior cut for 3, two for 5. At a cut the requested finite log curvature is undefined. For the finite deterministic wrap \(T_N\) (the wrap map of [Dossier #30](./canonical-wraps-and-rational-denominators.md) §127.1; Stage 2, `M3`) the cost is simply the distance of the two deterministic images. Its normalized circle ratio at adjacent inputs 0 and 1 is \((a+1)/2\) for large \(N\), unlike the interior random local ratio.

## 4. Exact one-step modular geometry

[P] Let \(m>1,\ (m,6)=1\). Use \(A(x)=x/2,\ B(x)=(3x+1)/2\) now in \(\mathbb Z/m\), equal weights, \(\pi\) uniform, \(P=P_m\). The graph has undirected generator edges including their inverse traversals. The two compositions \(BA,AB\) differ by \(1/4\), hence translation by \(1/4\) has length at most four. Conjugation gives translation by 1, and doubling with binary expansion gives translation by \(j\) in \(O(1+\log(1+|j|))\) letters. Multiplication by 3 is also bounded length since \(A^{-1}B=3x+1\). Connectivity follows, directed reachability follows by finite orders, and the loop at 0 implies aperiodicity. The graph diameter is \(O(\log m)\) and \(\Omega(\log m)\) by degree at most four.

**[P] Theorem 139.3.** For either metric \(d\),
\[
 2d(x,y)(1-\kappa)=\min\{d(Ax,Ay)+d(Bx,By),d(Ax,By)+d(Bx,Ay)\}.        \tag{4}
\]
The minimum cycle curvature is \(1-(m-2)/2\). The minimum graph curvature is \(-1\) for \(m\ge13\) and \(-1/2\) for \(5,7,11\) (small finite cases below). Both metrics have all three signs on pairs.

[P] Formula (4) is the complete two-by-two transport LP. A largest ratio occurs on an edge by summing along a geodesic. On the cycle edge \(y=x+1\) the synchronous sum is \((m-1)/2+(m-3)/2=m-2\). The crossed sum is \(\|x+2\|_m+\|x\|_m\) where the norm is least absolute residue. This is 2 exactly for \(x=-2,-1,0\) and larger elsewhere, reaching \(m-2\) at \(x=(m-1)/2\). At diameter distance (4) is strictly below twice the diameter since the two synchronous displacements cannot both be diametral for \(m\ge5\).

[P] On a graph edge orient \(x\to y\). One successor of \(x\) is \(y\), at distance at most one from either successor of \(y\). The other is within three via \(x,y\), giving the bound 4. For \(m>31\) take \(x=1,y=1/2\). The other successor is 2, and neither \(1/4\) nor \(5/4\) is in its radius-two ball. Over the rationals the ball is
\[
 \{1/2,1,2,7/2,4,7/4,23/4,7,8,13/2,1/3,7/3\}.
\]
Reduce it modulo \(m\). Every nonzero difference from the two targets has reduced numerator of absolute value at most 31, and neither target equals \(y\) modulo \(m\). Thus both sums equal 4. For zero curvature take the edge \(1\to2\) with successor sets \(\{1/2,2\},\{1,7/2\}\). For \(m\ge7\) there is no collision and the indicated matching attains 2.

[P] For a positive graph-curvature witness take a pair with \(Ax=By\). For \(x=-1,y=-2/3\) we have \(Bx=-1\), \(Ay=-1/3\) and shared successor \(-1/2\). The other distance is at most three via \(x,-1/2,y,Ay\), and \(y\) is not adjacent to \(x\) for every \(m\) prime to 6 (Stage 2, `M6`) since the possible neighbors are \(-1/2,-2,-1\). The finite cases complete the proof.

[C] `geom.txt` settles all small cases above by exhaustive BFS and (4). The table gives unordered sign counts in order negative, zero, positive. The last column counts directed one-way **labels** among \(2m\).

| \(m\) | cycle | graph | graph edges | one-way |
|---:|---:|---:|---:|---:|
|5|2,3,5|2,4,4|2,2,1|3|
|7|4,6,11|4,8,9|3,5,2|10|
|11|8,14,33|10,18,27|9,6,3|18|
|13|16,28,34|19,23,36|12,8,2|22|
|31|88,155,222|123,105,237|47,9,2|58|
|127|1504,2751,3746|2127,1741,4133|239,9,2|250|
|257|6144,11374,15378|8686,7176,17034|499,9,2|510|

[C] All 948,580 pairs over 85 admissible moduli were solved in both metrics. Graph edges can lack positive pairs, for example at 35. The tables include the other odd moduli as auxiliary distance computations only. At multiples of 3 the second branch is not a permutation and subsequent uniform-stationarity conclusions are excluded.

## 5. What a transport cutoff can mean

[P] Write \(D_d(t)=\max_x W_1(P^t_x,\pi;d)\). Each worst-start distance decreases weakly in time by mixing the **starting** rows. This does not require positive curvature. We give exact finite profiles for the two raw metrics, a subsequential classification for \(D_{\rm cyc}/m\), and a sharp threshold for \(D_G=o(\log m)\). A universal step from the initial diameter-scale distance to zero in a sublinear window would be false. Holding a fixed tolerance in raw edge units is a different question.

### 5.1. Exact raw profiles at arbitrary time

[P] Let \(c_0^x(i)=1_{i=x}\), \(c_{t+1}^x(i)=c_t^x(2i)+c_t^x((2i-1)/3)\). Put \(b_i=mc_t^x(i)-2^t\), \(H_i=\sum_{j=0}^i b_j\). For a spanning tree \(T\) of the undirected graph let \(T_e\) be either component after cutting \(e\). Then
\[
 \begin{split}
 m2^tD_{\rm cyc}(t)&=\max_x\sum_i|H_i-\operatorname{median}_j H_j|,\\
 m2^tD_G(t)&=\max_x\min_T\sum_{e\in T}\left|\sum_{i\in T_e} b_i\right|.       \tag{5}
 \end{split}
\]
These finite formulas have no real optimization variables. They also apply to a prescribed row by removing the maximum. For row-to-row distance replace \(b\) by \(m(c_t^x-c_t^y)\).

[P] Ship mass along shortest paths, or conversely decompose any flow into source-to-sink paths after removing circulations. Hence the minimum sum of absolute edge flows with divergence \(b\) is the scaled distance. On the circle flows are partial sums up to a common constant. On a support cycle perturb by a circulation in the non-increasing cost direction until an edge vanishes. Repeat and extend the forest to a spanning tree. Each tree flow is forced by the component balances. This proves (5). For either fixed graph or cycle the exponential rate \(\lim_{t\to\infty}D_d(t)^{1/t}\) is the spectral radius on mean-zero functions, by equivalence with TV within the fixed diameter and the matrix power formula for the spectral radius.

[C] `profiles.txt` gives integer numerators over \(m2^t\). The graph computation certifies primal feasibility and an equal-cost 1-Lipschitz dual potential separately for every start. At \(m=31\) the exact profiles are as follows.

| \(t\) | denominator | cycle | graph | TV |
|---:|---:|---:|---:|---:|
|0|31|240|97|30|
|3|248|779|486|216|
|5|992|1843|815|512|
|7|3968|2820|1532|836|
|10|31744|6877|5776|2374|
|12|126976|20022|8761|4935|

### 5.2. All subsequential profiles in the scaled cycle metric

[P] Encode a chronological word \(w\) of length \(t\) by its weight \(K\) and
\[
 Q(w)=\sum_{j=1}^K2^{i_j}3^{K-j},\quad 0\le i_1<\dots<i_K<t .
\]
The endpoint is \(2^{-t}(3^Kx+Q)\bmod m\). For independent fair bits seen from the most recent backwards let \(S_j\ge1\) denote the distances to ones, and put
\[
 Y=\sum_{j\ge1}3^{j-1}2^{-S_j}\text{ in }\mathbb R,\qquad
 X_3=\sum_{j\ge1}3^{j-1}2^{-S_j}\text{ in }\mathbb Z_3 .
\]
The real sum converges by negative drift. The finite sums are \(Q/2^t\) in both places. They must use the **same** bits. Write \(H\) for circle Haar measure, \(H_d\) for uniform measure on its order-\(d\) subgroup, and \(W^\circ\) for unit-circumference transport.

**[P] Theorem 139.4.** Let \(m,t\to\infty\) and pass to a subsequence where \(m\to M\) in \(\mathbb Z_2^\times\).

* If \(M\notin\mathbb Q\), then \(D_{\rm cyc}(t)/m\to0\).
* If \(M=a/b\) in lowest terms with \(a>0\), put \(s=v_2(bm-a)\), \(a=A3^q,\ 3\nmid A\). Here \(s\to\infty\) and \(s\le\log_2m+O_{a,b}(1)\). If \(t-s\to+\infty\) the limit is zero.
* Otherwise, along each subsequence with \(l=(t-s)_+\) fixed, form \(\Lambda\) by taking the uniform \(A\)-fold lift under multiplication by \(A\) of the circle law of
\[
 b\big((X_3\bmod 3^q)-Y\big)/3^q.
\]
Then
\[
 \frac{D_{\rm cyc}(t)}m\ \longrightarrow\
 W^\circ(\Lambda*H_{2^l},H)\ \in (0,\,2^{-l}/4].                       \tag{6}
\]
The start 0 attains the limit. All sequences admit such refinements. At fixed time the exact finite formula (5) applies.

[P] **Proof.** Write \(e(z)=\exp(2\pi i z)\). With \(h\ne0\) fixed, \(z_x=(2^{-t}x\bmod m)/m\), the scaled endpoint character is
\[
 e\left(h3^K z_x+\frac{v_m Q}{2^t}+\frac{h Q}{m2^t}\right),
 \qquad v_m=-h/m\text{ in }\mathbb Z_2
\]
where a 2-adic numerator above a dyadic denominator is reduced at that denominator. This follows by lifting the inverse of \(2^t\) modulo \(m\). The last term costs \(O_h(t/m)\) in mean since \(E(Q/2^t)=t/4\) by the affine recursion. It suffices throughout the zero-limit proofs to cut \(t\) down to at most \(2\lceil\log_2m\rceil\) by monotonicity. Hence this error vanishes.

[P] **Cancellation off the resonant frequencies.** Pair bits starting from the latest end. The pair weights \(H_i\sim{\rm Bin}(2,1/2)\) are independent, \(S'_i=\sum_{j<i}H_j\). Conditional on weights, mixed orientations are independent fair and change the real sum by \(3^{S'_i}/4^{i+1}\). An unpaired bit can be fixed. The character expectation in absolute value is bounded, up to the above error, by
\[
 E\prod_{0\le i<\lfloor t/2\rfloor,\ H_i=1}
 |\cos(\pi v_m3^{S'_i}/4^{i+1})| .                                      \tag{7}
\]
This bound is uniform in the starting phase. If \(v=\lim v_m\notin\mathbb Z[1/3]\), the centered dyadic representatives \(r_i\in[-1/2,1/2)\) of \(v3^{S'_i}/4^{i+1}\bmod1\) have \(|r_i|\ge1/14\) infinitely often on every path. Otherwise \(4r_{i+1}=3^{H_i}r_i\) eventually, since the congruence is modulo 1 and \(13/14<1\). Iterating from \(I\) gives \(4^{I+1}r_I\equiv3^{S'_I}v\bmod4^{j+1}\) for every \(j\ge I\), by cancelling the odd factor \(3^{S'_j-S'_I}\). Taking the 2-adic limit forces \(3^{S'_I}v=4^{I+1}r_I\in\mathbb Z\). At each predictable opportunity \(H_i=1\) has probability \(1/2\). Conditioning at successive opportunities gives infinitely many losses almost surely. Keep any fixed initial product in (7), pass to the 2-adic limit, then increase its length. This proves vanishing.

[P] **Cancellation past resonance.** Suppose \(v=c/3^q\) with \(c\ne0\), and \(s'=v_2(v_m-v)\to\infty,\ t-s'\to\infty\). In the rational case in the theorem \(s'=s+v_2(h)\) since \(a,m\) are odd. Let \(I=\lfloor s'/2\rfloor,\ e_0=2I+2-s'\). At \(I+j,\ 0\le j<J\), for fixed \(J\) the phase is, up to an error tending to zero in probability,
\[
 u_m3^{S'_{I+j}}/2^{e_0+2j}\pmod1,\qquad u_m=(v_m-v)2^{-s'}\text{ odd}.
\]
Indeed \(S'_I\ge q\) with high probability and \(c3^{S'_{I+j}-q}/4^{I+j+1}\to0\) by negative log drift. Modulo \(2^{e_0+2J}\) the multiplier \(3^{S'_I}\) becomes uniform on its subgroup by finite Fourier inversion on exponents (the law has consecutive values). That subgroup has index at most two among units by squaring \(9=1+8\). Thus the expected nonnegative product is bounded by twice its uniform-unit average plus \(o(1)\). Skip \(j=0\). Given earlier phases and exponents, two new independent binary digits of a uniform unit give a grid of four phases at the next step. The average absolute cosine is at most \(1/\sqrt2\) by mean square. Successive conditioning bounds (7) by \(2((1+1/\sqrt2)/2)^{J-1}+o(1)\). Send \(J\to\infty\). This handles the zero cases, since for a rational limit the only frequencies with \(v\in\mathbb Z[1/3]\) have \(A\mid h\).

[P] **Inside the window.** Write \(h=Ar\). Then \(v_m=-rb/3^q+2^s r u_m\) with \(u_m\) odd. Exactly modulo one,
\[
 \frac{(-rb/3^q)Q}{2^t}
 =\frac{rb}{3^q}\left((2^{-t}Q\bmod3^q)-Q/2^t\right).
\]
This follows by multiplying the right numerator before division by \(2^t\) and reducing modulo \(2^t\). The overflow phase is \(ru_m Q/2^l\) modulo one, interpreted as zero for \(l=0\). With \(w_0\) the first \(l\) chronological bits, it uses
\[
 Q\equiv3^K B_0\bmod2^l,\qquad B_0=3^{-|w_0|_1}Q(w_0)\bmod2^l.
\]
The first differing bit changes \(B_0\) at exactly that place by its odd multiplier, so \(B_0\) is uniform. Approximate the coupled pair in the preceding display by the last \(J\) bits, with arbitrarily small limiting error as \(J\to\infty\), using almost sure convergence of the reversed series. For fixed ends of lengths \(l,J\), their joint law with \(K\) differs by \(o(1)\) in TV from the independent ends and an independent binomial \(K\). Conditional weights are shifts of a common middle binomial, and the TV of one shift equals its largest point mass \(O(t^{-1/2})\) by unimodality. Thus conditional averaging over \(B_0\) inserts \(1_{2^l\mid r}=1_{2^l\mid h}\). Uniformly in \(x\) the row is asymptotic on every fixed frequency to
\(\Lambda*H_{2^l}*\mathcal L(3^K z_x\bmod1)\).

[P] Uniform approximation of continuous functions by trigonometric polynomials, or compactness and Fourier uniqueness on the circle, turns these character estimates into \(o(1)\) transport errors uniformly over starts. The uniform \(m\)-grid itself is within \(1/(4m)\) of Haar. Convolution cannot increase distance to Haar, and \(x=0\) introduces no shift. This proves the formula and grid upper bound.

[P] To see strict positivity, a Haar answer would force \(\phi_Y(2\pi b2^l j)=0\) for every nonzero integer \(j\), by taking frequencies \(a2^l j\). From \(2\phi(t)=\phi(t/2)+e^{it/2}\phi(3t/2)\), vanishing at all nonzero multiples of \(u\) implies \(|\phi(uj/2)|=|\phi(3^k uj/2)|\) for all \(k\). Rajchman decay (§8) forces vanishing at half the spacing. Iteration contradicts continuity at 0. \(\square\)

**[P] Consequences (corrected at Stage 2, `E1`).** For \(m=2^N-1\), \(N\) odd tending to infinity, write \(M=-1=1/(-1)\). Then \(s=N\), \(q=0\), and the profile at \(t=N+j\) is exactly (6) with \(\Lambda=\mathcal L(Y\bmod1)\) and \(l=j_+\). Reflection gives the same distance for \(\mathcal L(-Y\bmod1)\) (`M1`). The same positive plateau holds whenever \(t\to\infty,\ t\le N\). In contrast, choose odd \(m\) tending 2-adically to any irrational unit, avoiding multiples of 3 by CRT. Every diverging time suffices there. Uniformly over all moduli \(t-\log_2m\to+\infty\) suffices. In **raw units** the Mersenne family has no cutoff at \(\log_2m+O(1)\). For each fixed \(l\ge0\), (6) gives \(D_{\rm cyc}(N+l)=(c_l+o(1))\,m\to\infty\), where \(c_l=W^\circ(\Lambda*H_{2^l},H)=2^{-l}W^\circ(\mathcal L(\{2^lY\}),H)>0\). A diagonal choice then gives some \(\omega(N)\to\infty\) with \(D_{\rm cyc}(N+\omega(N))\to\infty\). This rules out importing a raw \(\log_2m\) cutoff. The Stage-1 text asserted more, namely \(D_{\rm cyc}(t)\gg m2^{N-t}\) uniformly for \(N\le t\le(2-\epsilon)N\). That is false as a uniform bound. At frequency \(h=j2^l\) the start-0 phase is \(jQ/2^N=j2^lY_t\) modulo one, not \(jY\). The reason is that \(Q\bmod2^N\) carries the multiplier \(3^{e}\), where \(e\) counts the ones among the last \(l\) chronological bits. So the character test yields only \(D_{\rm cyc}(N+l)\gg m2^{-l}|\phi_Y(2\pi j2^l)|\). Indeed \(2^lc_l=W^\circ(\mathcal L(\{2^lY\}),H)\to0\) as \(l\to\infty\), because the fair law is absolutely continuous (§8). [C] Exact start-0 rows at \(N=19\) give \(2^lD_{\rm cyc}(N+l)/m=0.00913,\,0.00562,\,0.00377,\,0.00265\) for \(l=0,1,2,3\). The raw distance at \(t=2N-2\) is \(0.199,\,0.460,\,2.08,\,1.91\) for \(N=13,15,17,19\). [H] Whether \((2-\epsilon)N\) steps give raw cycle distance \(o(1)\) on this family is not decided here. The finite rows suggest they do not. [P] For comparison, on every modulus, if the support has size \(k\le2^t\), then the raw cycle distance is at least \(m/(4k)-1/2\). Indeed jitter the uniform grid by a uniform real displacement of magnitude at most \(1/2\) on the circumference-\(m\) circle. The resulting uniform point lies on gaps of lengths \(l_i\) between successive support points, and its mean distance to the support is \(\sum l_i^2/(4m)\ge m/(4k)\).

### 5.3. Graph profile and entropy profile

**[P] Theorem 139.5.** Put \(n=\lceil\log_2m\rceil\), \(k=\lfloor t/2\rfloor\) and define \(J_{x,t}\) as the law modulo \(m\) of
\[
 V=\left\lfloor3^k(x+mU)/2^t\right\rfloor,\qquad
 U\text{ uniform in }\{0,\ldots,2^t-1\}.
\]
For \(0\le t\le n\), the row profile differs from \(W_G(J_{x,t},\pi)\) by \(O(\sqrt{t+1})\) uniformly. For all \(t\),
\[
 \frac{(\log m-t\log2)_+}{\log3}-O(1)
 \le W_G(P^t_x,\pi)\le C\big((n-t)_++\sqrt{n}\big).                     \tag{8}
\]
In particular \(D_G(t)/\mathrm{diam}(G)\to0\) **iff** \((n-t)_+=o(n)\). On the macroscopic scale the distance has a linear-order approach to zero. A drop of order the diameter in \(o(n)\) steps is impossible.

[P] **Proof.** Run the deterministic shortcut from \(x+mU\). The first \(t\) parities are uniform since changing lift digit \(i\) changes parity \(i\) and no earlier one, the multiplier being odd. The integer endpoint is \(Z=3^K(x+mU)/2^t+Q/2^t\). If \(K\ge k\), multiply \(V\) by \(3^{K-k}\) then translate by an integer of magnitude at most \(3^{K-k}+Q/2^t\). If \(K<k\), multiply \(Z\) by \(3^{k-K}\) instead, then translate by at most \(1+3^{k-K}Q/2^t\). Either route has graph length \(O(1+|K-k|+\log(1+Q/2^t))\), with expectation \(O(\sqrt{t+1})\) by binomial variance and Jensen. Before flooring, the proxy modulo \(m\) is a rotated equally spaced grid, since \(3^k\) is odd. Add a uniform interval of length \(m/2^t\) before flooring to get \(\pi\) at graph cost \(O(1+(n-t)_+)\). Use monotonicity beyond \(n\). Conversely a radius \(r\) ball contains at most \(2\cdot3^r\) vertices. The mass of \(\pi\) within \(r\) of the support is at most \(2^{t+1}3^r/m\). Sum the complementary tail up to the threshold to obtain (8). Successive row distances change by at most 1 by coupling adjacent steps. \(\square\)

**[P] Entropic profile.** Uniformly in \(x,t,m\),
\[
 D(P^t_x\|\pi)=(\log m-t\log2)_+ + O(\log(n+1)),                         \tag{9}
\]
with nonnegative remainder. The exact value is \(\log(m/2^t)+2^{-t}\sum c_t^x(i)\log c_t^x(i)\), with \(0\log0=0\). For \(t\le n\), knowing the endpoint, \(K\), and \(\lfloor Q/m\rfloor\) recovers \(Q\), then all bits by triangular decoding at fixed weight. The lost entropy is at most \(\log(t+1)+H(\lfloor Q/m\rfloor)\). A nonnegative integer variable of mean \(u\) has entropy at most \(1+\log(1+u)\) by comparison to a geometric law, and \(E Q/m\le t/2\). The lower bound follows from the number of possible words. Beyond \(n\) use entropy monotonicity by double stochasticity. This proves an exact normalized ramp in KL, not a step.

[R: [Dossier #18](./extremal-records-and-modular-cutoff.md), Theorem G, (13)–(15) and “Typical primes”] The operator-norm cutoff at \(n\) is uniform. Worst-start relative \(L^2\) mixing is bounded above at scale \((8+o(1))n\) and TV at \((3+o(1))n\), with sharp \(n\)-scale cutoff for both on almost all primes. [P] Since \(D\le\log(1+\chi^2)\), the latter gives unscaled KL cutoff at \(n\) on those primes. The same large-sieve estimate gives **raw graph** cutoff there. Here are details of the rate needed for the diameter loss.

[R: (MV), the additive large sieve in the separated-points form used in Dossier #18 §7, “Typical primes”] At points on the circle separated by \(\delta\), the sum of squared values of a trigonometric polynomial on \(L\) consecutive frequencies is at most \((L+\delta^{-1})\) times its squared coefficient norm. [P] Take \(Q_0<p\le2Q_0\) prime, \(u=\lceil\log_2Q_0+10\log_2\log_2Q_0\rceil\). The nonzero characters over these primes after reindexing by \(2^{-u}\) have spacing at least \(1/(4Q_0^2)\). At fixed weight the numerator frequencies are distinct in \([0,3^u)\), with \(3^u=o(Q_0^2)\). Sum the squares over all weights and use Cauchy over \(u+1\) weights to remove the starting phases. Parseval gives
\[
 \sum_{Q_0<p\le2Q_0}\max_x\chi^2(P_p^u(x,\cdot),\pi_p)
 \le (u+1)(3^u+4Q_0^2)2^{-u}.
\]
Thus outside a relative \(o(1)\) of primes the maximum is at most \((\log Q_0)^{-4}\) by the prime number theorem. Multiply TV by the graph diameter and use (8) below the transition. The cycle diameter is too large for this step. A coarse uniform bound for raw cycle distance is obtained by iterating any block with worst relative \(L^2\le1/2\). Its operator norm on mean zero is at most \(1/2\) by the row Cauchy inequality. Using the cited \(O(n)\) block gives \(o(1)\) raw distance in \(O(n^2)\) steps.

[H] The exact finite profiles (5), normalized laws (6), (8), (9), and the almost-all-primes statement do not establish a fixed-raw-tolerance all-modulus graph or KL cutoff, or a universal sharp raw cycle mixing time at some different scale. No such assertion is used below.

## 6. Dissipation, time reversal and the normality defect

**[P] Theorem 139.6.** Let \(S=(P+P^*)/2\) on uniform \(L^2\). Define the continuous-time modified log-Sobolev constant, for \(R=P,P^*,S\), by
\[
 \rho_R=\inf_{\pi f=1,\ f>0,\ f\ne1}
 \frac{\langle f,(I-R)\log f\rangle_\pi}{\pi(f\log f)} .
\]
Then \(\rho_R\asymp(\log m)^{-3}\). The additive gap \(1-\lambda_2(S)\asymp(\log m)^{-2}\) where eigenvalues are ordered algebraically. In discrete time the supremum \(D(\nu P\|\pi)/D(\nu\|\pi)\) over \(\nu\ne\pi\) is 1.

[P] **Lower bounds.** With \(\mu=f\pi\), the numerator is a weighted sum of \(D(T_*\mu\|\mu)\) for the generator permutations \(T\) of \(R\). Each dominates the squared \(L^2(\pi)\) difference of the square roots of the densities by \(-\log u\ge1-u\) at the square-root ratio. For \(g=\sqrt f\) this controls both generator differences, also for inverse generators by unitarity. Telescoping the translation words of §4 and averaging over translations gives \(2\operatorname{Var}_\pi g\le C(\log m)^2\langle f,(I-R)\log f\rangle_\pi\). The same word argument for arbitrary \(g\) gives the additive spectral gap lower bound. Since \(0\le g\le\sqrt m\),
\(g^2\log g^2-g^2+1\le C(1+\log m)(g-1)^2\) by Taylor near 1 and comparison elsewhere. Use \(\pi(g-1)^2=2(1-\pi g)\le2\operatorname{Var}g\).

[P] **Matching upper bounds.** For large \(m\) put \(L=\lfloor(\log m)/16\rfloor,\ R_0=\lfloor\sqrt m\rfloor\), and \(w_i\) proportional to \(\sin^4(\pi i/(L+1))\), \(1\le i\le L\). Here \(\pi\) inside the sine denotes the circle constant. Let
\[
 \mu=m^{-1}\pi+(1-m^{-1})\sum_{i,j=1}^L w_iw_j\,
 \mathcal L(2^{-i}3^{-j}U\bmod m),\quad U\text{ uniform on }[1,R_0]\cap\mathbb Z.
\]
The main mass occupies at most \(L^2R_0\) sites. Binary grouping gives \(D(\mu\|\pi)\gg\log m\), and Cauchy on this set and its complement gives \(\pi\sqrt f=o(1)\).

[P] Under \(A,B\) labels move to \((i+1,j),(i+1,j-1)\), respectively, with \(U\) translated by 0 or \(2^i3^{j-1}\). Reverse shifts follow by inversion. For all four maps retain only labels present on both sides and, label by label, the common interval of \(U\)'s. Dropped mass on either side is \(O(L^{-5}+6^L/R_0)\) by the endpoint weights. Retain the uniform floors on both sides. Write \(J(a,b)=(a-b)\log(a/b)\). Restoring omitted masses costs at most \(O(\log m)\) times their sum in the upper bound for total \(J\). Indeed when \(a\ge b\), with retained \(a',b'\ge m^{-2}\), bound \(a-b\le(a'-b')_++a-a'\), and on the positive part use \(\log(a/b)\le\log_+(a'/b')+\log(a/a')\) and \(a'\log(a/a')\le a-a'\). Interchange sides otherwise.

[P] For the retained labels the log-sum inequality bounds total \(J\) by the sum of \(J(w_iw_j,w_{i'}w_{j'})\) over shifted neighbors. Adjacent ratios are bounded in both directions and \(J(u,v)\ll(\sqrt u-\sqrt v)^2\) there. The vector \(\sqrt{w_i}\) has consecutive differences \(O(L^{-3/2})\) by the sine derivative and normalization. Squaring and summing, then telescoping the two coordinates, gives \(O(L^{-2})\). Both KL directions are bounded by total \(J\). This proves the MLSI upper bound and, by the same square-root comparison with \(\operatorname{Var}\sqrt f=1-o(1)\), the additive gap upper bound. \(\square\)

[P] **Discrete contrast.** The two pushforwards coincide for any law invariant under \(A^{-1}B:x\mapsto3x+1\). Its fixed point \(-1/2\) supplies even a point mass, sent to a point mass. This proves the discrete claim by data processing. It also gives \(s_2(P)=1\). Direct multiplication gives \(P^*P=I/2+(V+V^{-1})/4\) with \(V\) pullback by \(3x+1/2\) and \(PP^*\) with \(3x+1\). Their distinct fixed centers give different diagonals. Thus the walk is nonnormal. “Maximally” here only means zero one-step singular gap.

[R: [Dossier #18](./extremal-records-and-modular-cutoff.md), Theorem F items 3 and 5, (11), and Theorem G, (14)] The nonconstant eigenradius \(r_m\) lies in \([1/2,1)\) and satisfies \(\liminf (-\log r_m)n/\log n\ge1/4\). [P] In particular eventually \(1-r_m\gg(\log n)/n\), much larger than the additive gap. For an exact algebraic specification at every \(m\), each word contributes \(g\,1_{g\mid Q}-1\) to the mean-zero trace of \((2P)^t\), \(g=(2^t-3^K,m)\), by counting fixed points. Newton identities up to \(m-1\) determine all roots. For \(4S\) do the same with four letters, counting fixed points of the resulting affine permutation and subtracting 1 per word. Take half the largest modulus in the former and a quarter of the largest real root in the latter. [C] At 5 the latter polynomial is \(z^4-12z^2+4z+20\). [R: Dossier #18, Theorem F item 6] The former is \(z^4-2z^2+z\), giving \(r_5=(1+\sqrt5)/4\).

### 6.1. Currents and the level-2.5 cost

[P] The reverse is \(P^*(x,\cdot)=\frac12(\delta_{2x}+\delta_{(2x-1)/3})\). Put \(N_{xy}=1_{y=Ax}+1_{y=Bx}\). The equilibrium edge law is \(F_{xy}=N_{xy}/(2m)\), current \(J_{xy}=F_{xy}-F_{yx}\), with zero divergence. The number of one-way labels is
\[
 L_m=2m-3-(5,m)+1_{m=5}.
\]
Indeed for a first \(A\), return via \(A,B\) requires \(x=0,2\) respectively. For a first \(B\), return via \(A,B\) requires \(x=1,\ 5(x+1)=0\). The latter two overlap only at \(m=5\). Thus \(L_m>0\) always. Consequently \(D(F\|F^\top)=D(F^\top\|F)=+\infty\), also for the half-sum convention. A directed loop containing a one-way edge exists by irreducibility and has infinite forward log affinity. More explicitly, repeatedly subtracting the smallest positive current on a directed positive-current cycle decomposes the current into finitely many cycle fluxes. Such a cycle through any prescribed positive edge exists by flow balance across its reachable set. The forward law assigns mass \(L_m/(2m)\) to strictly irreversible labels. For \(P_\epsilon=(1-\epsilon)P+\epsilon P^*\), the divergence is \(\frac{L_m}{2m}\log(1/\epsilon)+O_m(1)\) as \(\epsilon\downarrow0\) by splitting the entries.

[P] For a balanced empirical transition probability \(Q_{ij}\) with marginal \(\gamma\), the discrete level-2.5 cost is
\[
 I(\gamma,Q)=\sum Q_{ij}\log\frac{Q_{ij}}{\gamma_iP_{ij}}.
\]
Give forbidden edges infinite cost, and zero terms zero cost. To see the exponential counting rule for a realizable connected balanced type of length \(T\), arrange each vertex's list of \(T\gamma_i\) exits. The product of the row multinomials upper bounds the number of tours at a fixed root. Work on the positive-marginal support with a root in that support. Reserve the last exit of every nonroot along a directed tree toward the root. This loses at most a factor \(T^{m-1}\). Following lists then exhausts the edges, since a premature stop must be at the root and unused exits propagate along reserved edges by balance. Stirling and the path probability give exponent \(-TI+O_m(\log(T+1))\). General supported balanced flows are limits of connected rational types by adding a small positive stationary flow and rational cycle approximation. Open paths have endpoint imbalance at most \(1/T\), with the same multinomial upper bound. On common support \(I(\gamma,Q^\top)-I(\gamma,Q)=\sum Q_{ij}\log(P_{ij}/P_{ji})\). At \(F\), \(I=0\) while its reversal is forbidden. This is an orientation obstruction, not a finite dissipation estimate.

# II · Continent 140

## 7. The real variables and a uniform small-ball estimate

[P] Take independent Bernoulli bits with one-probability \(p\), \(p_0=\log2/\log3\). Use \(Y_p\) defined by the backward sum of §5 for \(p<p_0\). For \(p>p_0\) use
\[
 Z_p=-\sum_{j\ge1}2^{i_j}3^{-j}
\]
with future positions starting at 0. The strong law gives convergence. Removing the outer bit gives \(Y=(3^B Y'+B)/2,\ Z=(2Z'-B)/3^B\) with independent fresh copies. For \(U=-1-Z\) the maps are \(2U'+1,\ 2U'/3\). Both nonnegative recursions have negative mean log slope. For some \(0<\theta<1\), \(E A^\theta<1\) for slope \(A\), by differentiating at zero. Subadditivity on the sum of bounded translations times slope products gives a finite \(\theta\)-moment. These bounds can be uniform on each compact subinterval of a chamber.

[P] **Small balls.** For either law \(\mu\), \(\sup_x\mu([x,x+r])\le C r^\delta\) for some \(\delta>0\), locally uniformly in the bias. Expose the outer \(n\) bits and condition on the tail. At a given weight the translations are distinct integer multiples of \(2^{-n}\) for \(Y\) and \(3^{-k}\) for \(Z\) by the \(Q\) formula (reversing order for \(Y\)) and fixed-weight binary decoding. A length \(3^{-n}\) interval thus costs at most \(2(n+1)\max(p,1-p)^n\) before conditioning on the weight. This proves the claim, in particular atomlessness.

[P] Write \(a_p=|\log2-p\log3|\) and \(H(p)=-p\log p-(1-p)\log(1-p)\). For \(H(p)<a_p\) the laws are singular. Almost surely an \(n\)-prefix has probability \(\exp(-nH(p)+o(n))\), slope \(\exp(-na_p+o(n))\), and remaining value at most \(\exp(o(n))\) in absolute value by the moment bound and Borel–Cantelli. Cover the eventual typical sets at fixed small tolerance by those intervals and decrease the tolerance, giving dimension at most \(H(p)/a_p\). These are the two outer regimes separated from the center by the roots \(p_1,p_2\) of \(H(p)=a_p\). [R: [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) §8, the self-contained [P] singularity argument at the entropy equalities, not its (KK) dimension statement] The endpoints are also singular. [P] None of the proofs below assumes a positive lower bound on the dimension as \(p\) varies. We make no limiting-law assertion at zero drift.

## 8. Quantitative Fourier input and fair absolute continuity

[R: [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md), Theorems 9.1–9.2, in its D19-free Part II] The inputs are \(|\phi(\xi)|\ll_{p,A}(1+\log(2+|\xi|))^{-A}\) for every \(A\) in both chambers and \(Y_{1/2}\) absolutely continuous with density in every finite \(L^q\). Here \(\phi(\xi)=E\exp(i\xi X)\). The following strengthening of the first estimate makes growing moments available.

**[P] Lemma 140.A.** For fixed off-critical bias there are \(c,C>0\) such that
\[
 |\phi(\xi)|\le C\exp[-c(\log(1+\log(2+|\xi|)))^2].                    \tag{10}
\]

[P] **Proof.** Work with \(Y\) or \(U\), which suffices by reflection and translation. Group outer maps into independent pairs. For \(Y\) pair bits, giving slope \(L=b_0^H/\ell^2\) with \((b_0,\ell)=(3,2), H\sim{\rm Bin}(2,p)\). At \(H=h_0=1\) translations differ by \(d=1/4\) with equal weights. For \(U\) pair two runs \(0^{a-1}1,0^{b-1}1\) with independent geometric lengths of parameter \(p\). A run has slope \(2^a/3\) and translation \(2^{a-1}-1\). Thus \((b_0,\ell)=(2,3), H=a+b\), and \(H=h_0=3\) gives translations \(2/3,1\) with \(d=1/3\). In both cases \(E\log L<0\), the slope has positive lower bound, and \(E L^\theta<1\) for some small \(\theta>0\). The exponent has two consecutive atoms.

[P] Write \(F(t)=|\phi(2\pi t/d)|,\ t>0\) for the chosen variable. With \(t_j=tL_1\cdots L_j\), \(W_k=\prod_{i=0}^{k-1} w(t_i,H_{i+1})\), \(w(u,h_0)=|\cos\pi u|\) and \(w(u,h)=1\) otherwise, conditioning gives \(F(t)\le E W_k F(t_k)\). We prove a supersolution for variable block lengths,
\[
 E W_k V(t_k)\le V(t),\qquad V(t)=\exp[-c\log^2(1+\log^+t)] .          \tag{11}
\]
For distance from the integers at least \(\delta_0=1/100\), one step loses a fixed mean factor while \(V(t_1)/V(t)\le1+o(1)\) as \(t\to\infty\). Otherwise let \(N\) be the nearest integer and \(s=1+\lfloor v_\ell(N)/2\rfloor\). For any bounded range of \(s\) take \(k=s+1\). With fixed positive probability all first \(s\) slopes are minimal (less than 1) and the next exponent is distinguished. At step \(s\) the rational argument from \(N\) has reduced denominator \(\ell\) or \(\ell^2\) and the perturbation is at most \(\delta_0\). Again there is a fixed loss.

[P] For growing \(s\) take \(J=\lfloor\log s/(10\log\ell)\rfloor,\ k=s+J\). We claim \(E W_k\ll s^{-\gamma}\) for some \(\gamma>0\). Discard the first \(s\) weights. Replacing \(t\) by \(N\) in the others costs in expectation at most
\(C\sum_{i\ge s}(E L^\theta)^i\), by the bounded Lipschitz cosine and telescoping. At step \(s\) the argument from \(N\) is \(u b_0^{H_1+\cdots+H_s}/\ell^e\) with \(u\) a unit and \(e=1,2\). Modulo \(\ell^{e+2J}\) the order \(M\) of \(b_0\) is \(O(s^{1/5})\). Fourier inversion on \(\mathbb Z/M\) gives TV error at most \(M\exp(-c_1s/M^2)\) from uniform exponents. Indeed two consecutive atoms bound every nontrivial characteristic modulus by \(1-c_2/M^2\) by squaring. The subgroup index is at most two by the order calculations in §§1,5. For a uniform unit at subsequent step \(j\ge1\), conditioning on digits through modulus \(\ell^{e+2(j-1)}\) and previous exponents leaves a grid of \(\ell^2\) possible phases. Mean absolute cosine is at most \(1/\sqrt2\). Thus the remaining product costs at most \(2(1-\Pr(H=h_0)(1-1/\sqrt2))^{J-1}\) plus the two errors. This proves the claim.

[P] Put \(T=\log t\). For \(s\le\sqrt T\), the maximal ratio of the \(V\)'s is \(1+o(1)\) since the log-argument drops by at most \(O(\sqrt T)\). Increase the bounded-\(s\) threshold to absorb the absolute constant. For \(s>\sqrt T\), put \(D_0=2\log\ell,\ \lambda=E H\log b_0\in(0,D_0)\). We have \(s\le T/D_0+O(1)\). Except with probability \(O(e^{-c_3\sqrt T})\) the sum of \(H_i\log b_0\) over \(k\) steps is at least \(3\lambda k/4\) by exponential Markov with a small negative parameter. Hence \(\log t_k\ge \lambda T/(2D_0)\) eventually. On this event the ratio \(V(t_k)/V(t)\) is at most \((1+T)^{C_1 c}\), elsewhere at most \(\exp(c\log^2(1+T))\). Choose \(C_1c<\gamma/2\). This proves (11) for all sufficiently large \(t\).

[P] Iterate the two inequalities until first below threshold at a block end. The stop is almost surely finite by negative drift along the original infinite path. The nonstopped term for \(F\) is bounded by its probability. The stopped contribution for \(V\) is bounded by \(V(t)\) by induction and passage to the limit. Since \(F\le1\le C V\) below threshold this proves (10). \(\square\)

[P] **Fair bias.** For completeness expand at \(2\pi2^n v,\ 1\le v\le2\), by the outer \(n\) bits, grouping by weight \(k\). The summands are \(P_k(v)\phi_Y(2\pi3^k v)\), \(P_k=2^{-n}\sum_{|w|_1=k}e(Q(w)v)\). Fixed-weight orthogonality gives \(\int_1^2|P_k|^2=4^{-n}\binom nk\). Cauchy over \(k\) bounds band energy in \(d\xi\) by \(2\pi(n+1)\) times the binomial average of \(\sup_v|\phi_Y(2\pi3^kv)|^2\). The range \(k<n/4\) has exponentially small weight and the rest beats every power of \(n\) by (10). Plancherel gives an \(L^2\) density with every log-weighted Fourier energy finite. At length \(2^{-n}\) the spacing argument of §7 gives mass \(\le2(n+1)2^{-n}\). Uniform interval averages of the density at that scale therefore have supremum \(O(n+1)\) and \(L^2\) approximation error \(O_A(n^{-A})\) for every \(A\), splitting frequency at \(2^{n/2}\) and using multiplier error \(O(2^{-n/2})\) below it. Interpolate consecutive differences between 2 and infinity to get a summable series in each finite \(q>2\). Probability mass supplies smaller \(q\).

## 9. Simultaneous absolute normality

**[P] Theorem 140.1.** For \(X=Y_p\) below \(p_0\) or \(Z_p\) above, almost surely in **every integer base \(b\ge2\) simultaneously** the orbit \(\{b^n X\}\) is uniformly distributed. For star discrepancy \(D_N^*=\sup_u|N^{-1}\sum_{n=1}^N1_{[0,u)}(\{b^nX\})-u|\),
\[
 0<\limsup_{N\to\infty}\sqrt{N/\log\log N}\,D_N^*<\infty.               \tag{12}
\]
The same order holds for interval discrepancy by the factor-two comparison. No exact limsup constant is asserted.

[P] **Self-contained DEL step.** For bounded \(|Z_j|\le1\), \(S_N=\sum_{j\le N}Z_j\), the condition \(\sum E|S_N|^2/N^3<\infty\) makes this random series finite almost surely. If \(|S_N|\ge\epsilon N\) infinitely often then on infinitely many disjoint intervals \([N,N+\epsilon N/2]\) the modulus stays above \(\epsilon N/2\), each contributing a fixed positive amount. Thus \(S_N/N\to0\). For \(Z_j=e(hb^jX)\), nonzero integer \(h\), the expected square is bounded by
\(N+C_A\sum_{j\le N}j(1+j)^{-A}=O(N)\) for \(A>2\) from the differences \(h(b^j-b^i)\). Intersect over \(h,b\). Trigonometric polynomial approximation gives uniform distribution: convolve continuous periodic functions with the nonnegative unit-integral kernels \(M^{-1}|\sum_{j<M}e(jx)|^2\), whose mass outside any neighborhood of zero tends to zero. Sandwich intervals by continuous functions. Base-\(b\) cylinders are exactly blocks of digits with the corresponding frequencies, apart from null endpoints. This proves normality without a discrepancy theorem.

### 9.1. A moment transfer principle

[P] Consider at most \(N\) times \(n\ge M\) and indicator functions of circle intervals at those times. For any product of at most \(d\) centered indicators, the expectation differs from the uniform-\(X\) expectation by at most
\[
 C d\,\eta+(C\log(2/\eta))^{d+1}\sup_{|u|\ge b^M}|\phi(2\pi u)|,\quad 0<\eta<1/8.        \tag{13}
\]
To prove this, average each interval indicator over translations in \([-\eta,\eta]\). Its Fourier coefficients away from zero are \(O(\min(1/|j|,1/(\eta j^2)))\), hence absolutely summable with norm \(O(\log(2/\eta))\). The pointwise error is dominated by the same smoothing of the two endpoint neighborhoods of radius \(2\eta\). Those have integral \(O(\eta)\). Products telescope since centered factors have modulus at most one. All nonconstant frequencies after substitution are integer multiples of \(b^M\). Apply the characteristic bound to the smoothed products and the endpoint majorants, absorbing \(d\) into the exponential constant. For count moments multiply (13) by at most \(N^d\). This argument does not require independence under the original law.

[P] With \(N\) dyadic, discard the first \(\lceil N^{1/4}\rceil\) times and take \(\eta=N^{-4d-8}\). For fixed \(d\) the original all-powers log decay makes the moment error \(o(1)\). With (10) the same is true uniformly for \(d=O(\log\log N)\) since \(N^d(C\log(2/\eta))^{d+1}=\exp(o(\log^2 N))\). The following details give the gain from the stronger input.

[P] For a time block of length \(L\le N\) and one \(b\)-adic cell of depth \(k\ge1\), \(h=b^{-k}\), the centered count has \(2r\)-norm at most
\[
 C k(\sqrt{r Lh}+r),\qquad r\ge2,
\]
in the indicated range, first under Lebesgue and then by (13). Indeed split positions into classes modulo \(k\), within which the \(k\)-digit blocks are independent for Lebesgue measure by cylinder lengths. For \(m'\) such independent Bernoulli trials the centered exponential moment is at most \(\exp(Cm'h u^2)\) for \(|u|\le1\), using \(1+v\le e^v\). Optimize at \(\min(1,t/(2Cm'h))\) for both signs, then integrate \(2r t^{2r-1}\) times the resulting \(2\exp(-c\min(t^2/(m'h),t))\) bound. The factorial bounds give the stated norm by summing over classes. Missing initial times may be set to zero.

[P] Bracket \([0,u)\) from below and above by grid endpoints at depth \(K=\max(1,\lceil\log_b\sqrt L\rceil)\). Each bracket is a union of at most \(b\) cells at each depth, apart from the full interval which has zero discrepancy. The deterministic gap costs at most \(\sqrt L\). Taking the maximum over \(b^k\) cells costs a factor \(b^{k/(2r)}\) in norm. Summing the geometric first terms and bounding the second terms gives for the block supremum
\[
 C_b(\sqrt{rL}+r\log^2(2L)L^{1/(4r)}).
\]
Every prefix splits into at most one aligned dyadic block per length. Taking maxima over the \(N/L\) choices and summing gives \(O_b(\sqrt{rN})\) since the first terms form a geometric sum and the second are at most \(O_b(r\log^3(2N)N^{1/(2r)})\). The discarded times are negligible. For fixed \(r\) this proves \(D_N^*=O_{X,b,p,\epsilon}(N^{-1/2}(\log N)^\epsilon)\) for every \(\epsilon>0\) using \(2r\epsilon>1\), Markov and Borel–Cantelli on dyadic \(N\). This rate uses only the stated all-powers log decay. It cannot in general be improved to \(O(N^{-1/2})\) under that hypothesis, since even uniform input has unbounded \(\sqrt N D_N^*\) by the independent-block lower argument below. With \(r=\max(2,\lceil\log\log N\rceil)\) the same argument at a sufficiently large constant times \(\sqrt{rN}\) has summable failure probabilities and proves the upper half of (12).

[P] **Lower half.** Let \(K\to\infty\) through powers of two, \(K\le k<2K\), and \(Z_k\) be the centered count of \([0,1/b)\) over \(2^k\le n<2^{k+1}\), divided by \(2^{k/2}\). Put \(r=\lfloor\delta\log K\rfloor\) for small \(\delta>0\). The same transfer with \(M=2^K,\ N=2^{2K},\ d\le4r,\ \eta=\exp(-100(r+1)K)\) has error \(o(K^{-10})\) even for joint moments of two blocks after expansion. Under Lebesgue the variables are independent between blocks. Pairings of distinct indices give \(E Z_k^{2r}\ge(c_b r)^r\): retain \(\binom{2^k}r(2r)!/2^r\) terms of variance to the power \(r\) before normalization. Other terms are nonnegative since each centered Bernoulli odd moment of order at least three is nonnegative for \(1/b\le1/2\). The preceding norm estimate gives \(E Z_k^{4r}\le(C_b r)^{2r}\). Thus the average of \(Z_k^{2r}\) under the actual law has relative variance at most \(C K^{-1}(C_b/c_b)^{2r}+o(K^{-2})\). Take \(\delta\) small for summability along dyadic \(K\). Eventually some \(|Z_k|\gg_b\sqrt{\log K}\) by Chebyshev and Borel–Cantelli. At least one of its two endpoint prefixes must have centered count of order at least \(\sqrt{2^k\log K}\). This proves (12). \(\square\)

## 10. Continued fractions, approximation and the scope of the references

[P] Use the ordinary simple continued fraction \(X=[a_0;a_1,\ldots]\) with \(a_0=\lfloor X\rfloor\) even on the negative chamber. Write \(G(u)=\{1/u\}\), \(u=\{X\}\), \(u_j=G^j u\), \(q_{-1}=0,\ q_0=1,\ q_j=a_jq_{j-1}+q_{j-2}\). Put \(\gamma(du)=du/((1+u)\log2)\) on \((0,1)\). Set
\[
 P_k=\log_2(1+1/(k(k+2))),\qquad
 K_0=\prod_{k\ge1}k^{P_k},\qquad \mathcal L=\frac{\pi^2}{12\log2}.
\]

**[P] Theorem 140.2.** Under the fair law, the distribution of \(u_n\) converges in TV to \(\gamma\), so \(\Pr(a_n=k)\to P_k\). Almost surely the frequency of every finite digit block is its Gauss mass,
\[
 (a_1\cdots a_n)^{1/n}\to K_0,\quad q_n^{1/n}\to e^{\mathcal L},\quad
 \mu_{\rm irr}(X)=2,\quad X\notin{\rm BA}\cup{\rm Liouville}.
\]
The same **pathwise** assertions hold throughout both open chambers with the referenced inputs below. The monotone Khintchine dichotomy holds throughout. At fair bias the unrestricted reduced Duffin–Schaeffer criterion also holds.

### 10.1. Fair Gauss–Kuzmin and the integrals

[P] Invariance follows by summing the inverse branch densities \(1/((k+y)(k+1+y)\log2)\) over \(k\ge1\). Write \(p_n/q_n\) for the convergent of \(X\) and \(p_n^0=p_n-a_0q_n\) for the numerator of the corresponding convergent of its fractional part. A digit prefix of length \(n\) gives the inverse branch \((p_n^0+p_{n-1}^0y)/(q_n+q_{n-1}y)\), by multiplying the usual symmetric digit matrices \(\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)\). The absolute derivative is \((q_n+q_{n-1}y)^{-2}\), of distortion at most 4. Thus conditioned on any cylinder, the law of \(G^n u\) under \(\gamma\) lies between fixed positive multiples of \(\gamma\). The mesh tends uniformly to zero by Fibonacci growth.

[P] Here is the mixing argument. A tail event \(E=G^{-n}E_n\) modulo null sets for every \(n\) has conditional probability at least \(c\gamma(E)\) on each length-\(n\) cylinder by invariance and distortion. Cylinder averages converge in \(L^1\) to the original function by uniform approximation on continuous functions and \(L^1\) density. Thus \(1_E\ge c\gamma(E)\) almost everywhere, proving tail triviality and ergodicity. For a density \(f\) relative to \(\gamma\), the pushed density after \(n\) composed with \(G^n\) is the conditional expectation of \(f\) on \(G^{-n}\mathcal B\) by testing inverse images. For bounded \(f\) these are orthogonal projections onto decreasing closed subspaces. Pythagoras gives convergence to the projection on the intersection, hence to the mean. Truncation extends this to \(L^1\). Invariance removes the composition in the \(L^1\) norm. Section 8 gives such a density after reduction modulo one, which proves TV convergence. Integrating over \((1/(k+1),1/k)\) gives \(P_k\).

[P] Apply the ergodic theorem to cylinder indicators, \(\log a_1\) and \(-\log u\). The latter two are integrable since \(0\le\log a_1\le-\log u\). Their integrals are \(\log K_0\) and
\((\log2)^{-1}\sum_{j\ge1}(-1)^{j-1}/j^2=\mathcal L\) by expansion and the Basel sum. The matrix recurrence gives \(\prod_{i=0}^{n-1}u_i=(q_n+q_{n-1}u_n)^{-1}\). Transfer from \(\gamma\) by absolute continuity. The product defining \(K_0\) is the usual Khinchin constant. For \(b_j=\log(1+1/j)\), summation by parts gives \((\log K_0)\log2=\sum_{j\ge1}b_j b_{j+1}\). The tail after \(N\) is between \(1/(N+2)\) and \(1/(N+1)\) by telescoping the bounds \(1/(j+1)\le b_j\le1/j\). [C] At \(N=10000\), the integer enclosures certify \(2.68545<K_0<2.68546\).

### 10.2. Irrationality exponent without a Diophantine black box

[P] Define the exponent by infinitely many reduced \(|X-a/q|<q^{-\tau}\). Stop the outer affine code at first slope product \(R\le 2^{-2j}\), so \(R\ge c2^{-2j}\) by the minimum one-step slope. The stop is finite by drift, and \(X=B+RX'\) with independent fresh tail. For \(2^j\le q<2^{j+1}\) distinct reduced rationals are separated by at least \(2^{-2j-2}\). Restrict \(|X'|\le2^{\eta j}\), losing probability \(O(2^{-\theta\eta j})\). Given the stopped prefix, \(O(1+2^{\eta j})\) rationals can come within \(2^{-(2+\epsilon)j}\), each confining \(X'\) to length \(O(2^{-\epsilon j})\). Section 7 bounds the probability by \(O(2^{(\eta-\delta\epsilon)j})\) plus the loss. Take \(\eta=\delta\epsilon/2\) and sum. Atomlessness excludes rationals, and the elementary convergent inequality \(|X-p_n/q_n|<1/(q_nq_{n+1})\) gives the other side. Intersecting a sequence of \(\epsilon\)'s proves exponent two and zero Liouville mass even in the singular regime. The same proof gives a direct convergence test for nonincreasing \(\psi\) when \(\sum_j (2^j\psi(2^j))^{\delta\theta/(1+\theta)}<\infty\), balancing the tail cutoff and small-ball costs.

### 10.3. What stationarity adds in the singular regime

[R: Simmons and Weiss, *Random walks on homogeneous spaces and Diophantine approximation on fractals*, [Definition 8.5 and Theorem 8.9](https://arxiv.org/pdf/1611.05899)] A general algebraic self-similar measure on the line gives almost-sure Gauss equidistribution of fractional parts under iteration. The definition permits a compact irreducible similarity family, full-support Bernoulli law and contraction on average. In the scalar case all similarities qualify as algebraic in their sense.

[R: Bénard, He and Zhang, *Khintchine dichotomy and Schmidt estimates for self-similar measures on \(\mathbb R^d\)*, [v2, pp. 2–3, Theorem 1.1](https://arxiv.org/pdf/2508.09076v2)] For a stationary probability for irreducible randomized similarities with \(E(r^\epsilon+r^{-\epsilon}+|b|^\epsilon)<\infty\) (slope modulus \(r\), translation \(b\)), in dimension one, for each fixed nonincreasing \(\psi:\mathbb N\to[0,\infty)\),
\[
 \Pr(|qX-a|<\psi(q)\ {\rm i.o.})=1_{\sum_q\psi(q)=\infty}.
\]
In the divergent case the count of **all** pairs \((a,q)\in\mathbb Z\times[1,N]\) is asymptotic almost surely to \(2\sum_{q\le N}\psi(q)\).

[P] For \(Y\) the two fixed points are 0 and \(-1\), and the inverse maps defining \(Z\) have the same two fixed points. Neither family has a common invariant point, both are finite, the probabilities are positive and the log slopes have strictly negative averages in the respective chambers. This checks both references, including in the dimension-deficient tails. In particular \(\psi(q)=1/(Aq)\) for all integer \(A\ge2\) gives \(\liminf q\|qX\|=0\), excluding badly approximable numbers. No uncountable intersection over \(\psi\) is required.

[P] **From frequencies to unbounded observables.** Equidistribution alone need not justify unbounded digit logs. For each \(a_j\ge A\) take multiples \(t(p_{j-1},q_{j-1})\) for \(1\le t\le\sqrt{a_j/A}\). They satisfy \(|qX-a|<1/(Aq)\) by the convergent inequality, have \(q\le q_j\), and are distinct across primitive slopes. As \(\lfloor u\rfloor\ge u/2\) for \(u\ge1\), the cited all-pairs count at \(N=q_n\) gives
\[
 \sum_{j\le n,\ a_j\ge A}\sqrt{a_j/A}
 \le (4/A+o_A(1))\log q_n .
\]
Consequently the sum of \(\log(1+a_j)\) over those indices is at most \((C\log(2A)/A+o_A(1))\log q_n\), by \(\log(1+x)\ll\log(2A)\sqrt{x/A}\) there. Absorb at one fixed large \(A\) using \(\log q_n\le\sum\log(1+a_j)\) to obtain \(\log q_n=O(n)\). Now send \(A\) to infinity after taking a limsup in \(n\). Bounded truncations have Gauss-null discontinuity sets, and \(-\log u_{j-1}\le\log(1+a_j)\). This proves the Khinchin and Lévy limits throughout. [H] We have not deduced the individual \(n\)th digit distribution limit for singular laws from these pathwise statements.

[R: Koukoulopoulos and Maynard, *On the Duffin–Schaeffer conjecture*, [Theorem 1 and Corollary 3](https://arxiv.org/pdf/1907.04593)] For reduced pairs and measurable radius data on the integers, the Lebesgue divergence criterion for \(|qX-a|<\psi(q)\) is \(\sum\varphi(q)\psi(q)/q=\infty\). For \(0\le\psi\le1/2\) the ambient Hausdorff dimension is \(\min(1,\inf\{\beta>0:\sum\varphi(q)(\psi(q)/q)^\beta<\infty\})\). [P] The convergent case follows by adding interval lengths and Borel–Cantelli. Zero radii may be discarded or replaced by a summable positive perturbation on those indices. Boundary equalities form a countable null set. Fair absolute continuity transfers the probability dichotomy. For \(\psi(q)=q^{1-\tau}\), \(\tau\ge2\), ignoring finitely many radii, the dimension equals \(2/\tau\) by the upper bound \(\varphi(q)\le q\) and the divergent comparison on primes at equality. This Jarník–Besicovitch dimension concerns the ambient limsup set, and is not a dimension formula for intersections with a singular carrier. [H] No unrestricted reduced Duffin–Schaeffer theorem for the singular laws is inferred here.

[R: Beresnevich and Velani, [*A Mass Transference Principle and the Duffin–Schaeffer conjecture for Hausdorff measures*, Theorem 2](https://arxiv.org/pdf/math/0412141)] In dimension one, for intervals with radii \(r_i\to0\) and \(0<s<1\), full Lebesgue limsup measure locally for radii \(r_i^s\) implies full Hausdorff \(s\)-measure locally for the original radii. [P] For reduced pairs put \(r_q=\psi(q)/q\) with \(0\le\psi\le1/2\). For any interval of positive length the limsup has zero or infinite Hausdorff \(s\)-measure according as \(\sum_q\varphi(q)r_q^s\) converges or diverges. The convergence proof covers by the original intervals. In divergence use Duffin–Schaeffer at radii \(r_q^s\), i.e. with function \(q r_q^s\), then mass transference. One may enumerate centers \(a/q\) with \(|a|\le q^2\) to use finitely many intervals per denominator while covering each bounded region eventually, and omit zero radii. For nonincreasing \(\psi\), the same threshold uses \(q\) instead of \(\varphi(q)\), by dyadic grouping and \(\sum_{q\le X}\varphi(q)\sim3X^2/\pi^2\) (sum \(\varphi(q)=q\sum_{d\mid q}\mu(d)/d\) and use the Euler product). This gives the usual unrestricted monotone Jarník test by the unrestricted cover in convergence and the reduced subset in divergence. It is an ambient Hausdorff measure statement, separate from probability under \(Y_p,Z_p\).

### 10.4. Why decay alone cannot do this

[R: Pollington, Velani, Zafeiropoulos and Zorin, *Inhomogeneous Diophantine Approximation on \(M_0\)-Sets with Restricted Denominators*, [Theorems 1–3, Corollary 1, (26)–(31)](https://arxiv.org/pdf/1906.01151)] For a probability on \([0,1]\), a fixed shift and radii \(0<\psi(q_n)\le1/2\), count \(\|q_n X-\gamma_0\|\le\psi(q_n)\) and put \(\Psi=\sum_{n\le N}\psi(q_n)\). For lacunary positive integers and log decay exponent \(A>2\), the almost-sure count is \(2\Psi+O(\Psi^{2/3}\log^{2+\epsilon}(\Psi+2))\). For an increasing sequence with prime factors in a fixed set of \(k\) primes and \(A>2k\), replace \(2/3\) by \(1/2\). Their general convergence result requires summability of the radii and either \(\sum_n\sup_{j\ne0}|\widehat\mu(jq_n)|<\infty\) or \(\sum_n\sum_{j\ne0}|\widehat\mu(jq_n)|/|j|<\infty\). Lacunarity and \(A>1\) suffice for the first.

[P] These apply by smooth localization in each open unit interval, multiplying by a nonnegative smooth compactly supported cutoff, normalizing and translating. Fourier convolution preserves the estimate by splitting at half the frequency and using rapid decay of the cutoff transform. Countably many cutoffs cover the line except integers, of mass zero. For the first summability condition one can prove convergence directly by a triangular bump majorizing each target, of integral \(O(\psi)\) and bounded Fourier absolute sum (a normalized convolution of two intervals, periodized). The probability is \(O(\psi(q_n)+\sup_{j\ne0}|\widehat\mu(jq_n)|)\). For \(q_n=n\) even all fixed inverse-log majorants are nonsummable.

[R: Baker and Banaji, *Self-similar and self-conformal measures with slow Fourier decay*, [Theorems 1.5 and 1.7](https://arxiv.org/pdf/2602.05593)] They state the geometric-sequence counting consequence for nonatomic probabilities with exponent \(>2\) and exhibit a Rajchman example missing divergent shrinking targets in base 10. [P] Use radii at most \(1/2\) for the \(2\Psi\) main term, since larger circle balls saturate. For arbitrary composite base the finite-prime hypothesis above with \(A>2\omega(b)\) is more than sufficient here.

[R: Polasek and Rela, *The exact dimension of Liouville numbers: The Fourier side*, [Theorem 1.4(i), (6)](https://arxiv.org/pdf/2408.04148)] A bounded decreasing or continuous positive decay majorant \(f\) with \(\xi^{-\alpha}/f(\xi)\to0\) for every \(\alpha>0\) can be attained up to constants on a Liouville-supported probability. [P] Take \(f=\exp(-\sqrt{\log(2+\xi)})\). Even (10) alone allows full Liouville mass and failure of convergence for \(\psi(q)=q^{-2}\).

[R: Queffélec and Ramaré, [*Analyse de Fourier des fractions continues à quotients restreints*, Théorème 1.4](https://www.researchgate.net/publication/307927573_Analyse_de_Fourier_des_fractions_continues_a_quotients_restreints)] For a finite positive-digit alphabet \(\mathcal A\) of at least two elements with \(\dim_H F(\mathcal A)>1/2\), choose \(1/2<\delta<\dim_H F(\mathcal A)\). Their Kaufman measure on that set is \(\delta\)-Frostman with exponent \(\delta(1-2\delta)/((2\delta+1)(4-\delta))+8\epsilon\) in the Fourier upper bound. [P] Small \(\epsilon>0\) gives power decay **on badly approximable numbers**. Such alphabets exist even by taking digits \(1,\ldots,M\) with \(\sum_{j\le M}(j+1)^{-2s}>1\) for some \(s>1/2\). Give the inverse branches weights proportional to these terms. Each cylinder then has mass at most its length to power \(s\) by the minimum derivatives. Stop at first length below \(r\). Bounded distortion and the finite alphabet bound child-to-parent length below by a positive constant, so an interval of length \(r\) meets only boundedly many stopped intervals. This gives the dimension bound by summing over covers. Bounded digits imply \(q\|qX\|\ge1/(M+2)\) by best approximation of convergents and the continued-fraction remainder formula. Hence even a divergent monotone law can fail for a power-decaying measure. These examples identify the logical role of stationarity in §10.3.

## 11. From a rational word to its initial digits

[P] Let \(0<K<S,\ D=2^S-3^K>0\), and choose a uniform chronological binary word of that weight. The shortcut word acts by \((3^K x+Q(w))/2^S\), with fixed point \(X_w=Q(w)/D\). Each rotation gives the next point of the same rational orbit. Denominators divide \(D\), hence are odd and prime to 3, and \(2X_{i+1}=3^{w_i}X_i+w_i\) forces parity \(w_i\) in the odd-denominator ring. At fixed weight \(Q\) is injective since \(3^{-K}Q\bmod2^S\) is triangular. Write \(D'=D/(Q,D)\). We use the canonical finite expansion \([a_0;a_1,\ldots,a_m]\) with \(a_m\ge2\) if \(m>0\). Then \(m\) is the number of fractional digits, \(q_m=D'\) and \(A_{\max}=\max_{1\le i\le m}a_i\), zero for empty tail. The sieve means conditioning on \(D'=D\).

**[P] Theorem 140.3.** If \(K/S\to p\in(0,p_0)\), every fixed initial vector through \(a_r\) converges in law, even in TV on the countable vector alphabet, to that of \(Y_p\) with or without the sieve. Pad terminated vectors by a cemetery symbol. If moreover \(K-pS=O(\sqrt S)\), every
\[
 0<c<\frac{\log2-p\log3}{2\mathcal L}
\]
gives a prefix of \(\lfloor cS\rfloor\) fractional digits with probability tending to one, obeying in probability the Gauss block frequencies and Khinchin and Lévy laws as its length grows. In particular \(A_{\max}\to\infty\) in probability even for general \(K/S\to p\), by taking fixed prefixes successively longer.

### 11.1. Checking the sieve and the limit

[R: Dossier #33 Theorem 10.1 and (10.1)–(10.2); [Dossier #30](./canonical-wraps-and-rational-denominators.md) Theorem 128.2, unconditional there] We need the real marginal and the following uniform sieve for free bits. [P] With \(n\) bits at weight fraction in \([\epsilon,1-\epsilon]\), modulus \(M\le e^{Cn}\) prime to 6 and \(u\) a unit,
\[
 \Pr((uQ+v,M)=1)=\varphi(M)/M+O_{\epsilon,C,B}(n^{-B})                 \tag{14}
\]
for every fixed \(B\). Here are details. First sample iid at that fraction, paying at most \(n+1\) to condition on its modal weight. Pair positions \(2i,2i+1\) from high to low after any top singleton. If the weight of pair \(i\) is \(h_i\), the mixed orientation changes \(Q\) by \(c_i=4^i3^{\#\text{ ones above}}\), known before revealing \(h_i\). For a nonzero frequency modulo a divisor \(d>1\) of \(M\), the centered residues \(r_i\) of its product with \(c_i\) are nonzero. The congruence \(4r_{i-1}\equiv3^{h_i}r_i\bmod d\) is equality when both magnitudes are \(<d/14\). A run of \(l\) small terms forces the first divisible by \(4^{l-1}\). Thus each block of \(2+\lceil\log_4 d\rceil\) pairs contains a predictable opportunity for magnitude at least \(d/14\). The mixed choice there has probability bounded below and multiplies the conditional absolute characteristic bound by at most \(\cos(\pi/14)\). Condition on all pair weights first for the orientation product. In bounding its expectation drop the indicator of the required total weight, then iterate the opportunity bound over blocks. Fourier inversion gives point errors \(O((n+1)e^{-c n/\log(2d)})\) from \(1/d\).

[P] For large \(d\) expose all except the lowest \(l=\min(n,\lfloor\log_3 d\rfloor)\) positions. Their required weight is then fixed and their numerator lies in \([0,3^l)\) by comparison to all ones. Its coefficient is a unit, so at most one prefix works. This gives a point bound \((n+1)(1-\epsilon)^l\). For primes through \(n^{B+5}\) dividing \(M\), bracket inclusion-exclusion by adjacent truncations of order \(\lfloor\log^2 n\rfloor\) and one more. There are \(\exp(O_B(\log^3 n))\) terms of at most this modulus, so the first error is negligible. The corresponding independent product error is at most a sum of two terms \((1+(B+5)\log n)^j/j!\) at those orders by the harmonic bound. Up to \(e^{n^{1/3}}\) sum the first estimate individually over the remaining \(O_C(n)\) primes, and above it use the second. These bounds also restore the omitted Euler factors. This proves (14). The product is at least \(1/(1+\omega(M))\) by ordering the primes, so the estimate gives relative control.

[P] With the latest \(t\) bits fixed, the free numerator coefficient is \(3^{K_{\rm latest}}\) and the translate is fixed. Equation (14) applies uniformly if the remaining length is a fixed fraction of \(S\) and its weight ratio stays interior. For \(t\le\eta S\) with \(\eta\) small this holds for every exposure. Under the uniform slice the latest fixed bits tend to independent Bernoulli bits by sampling without replacement. For backwards prefix product \(R_j=3^{H_j}/2^j\) with \(H_j\) the number of ones among the latest \(j\) positions,
\[
 E R_j^\theta\le [2^{-\theta}(1+(K/S)(3^\theta-1))]^j\le r^j,\quad r<1.
\]
Expand the product and bound each specified-one probability by \((K/S)^i\). Choose \(0<\theta<1\) by drift. The real point is \(Q/2^S\) divided by \(1-3^K/2^S\to1\). Its sum after truncation at \(J\) has remainder of \(\theta\)-moment \(O(r^J)\) before sieving, by subadditivity. Under the sieve use (14) through \(\eta S\), and pay \(O(S)\) on the exponentially small rest. This proves weak convergence by truncation. Each fixed digit cylinder has rational boundary and the limit has no atoms. Individual cylinder probabilities converge and their limits sum to one, giving TV by retaining a finite set of arbitrarily high limit mass. The maximum assertion uses §10.3 and the positive Gauss mass of digits above any bound.

### 11.2. A linear prefix via coupling

[P] Fix \(t=\lfloor(1-\epsilon)S\rfloor\), append an independent infinite \(p\)-tail to the latest \(t\) outer maps, and call the resulting real value \(X^*\). The law of these \(t\) bits under the slice is dominated by \(C_\epsilon\) times iid \(p\). Indeed the likelihood ratio is a remaining binomial point probability divided by \(\Pr({\rm Bin}(S,p)=K)\), bounded by Stirling since \(K-pS=O(\sqrt S)\). With sieving the same comparison holds outside an event of exponentially small probability. The remaining weight is exponentially unlikely to be outside a fixed interior interval by the iid binomial estimate divided by the conditioning probability, and (14) applies elsewhere. Thus convergence-in-probability consequences of the iid almost-sure laws apply to \(X^*\). This is domination, not a claim of full-prefix TV convergence.

[P] The actual point satisfies \(X_w=B_t+R_t X_t\) with \(X_t\) the corresponding rotation and \(B_t\) the translation of the outer block. The numerator of each rotation has the same gcd with \(D\) since its multiplier at each step modulo \(D\) is a unit. Thus rotations preserve both sampling schemes and \(X_t\) is tight. Since \(\log R_t=-a_p t+o_{\Pr}(S)\), the replacement error is at most \(\exp(-a_p t+o_{\Pr}(S))\) in the logarithmic upper-bound sense. For an irrational point the distance to either endpoint of its order-\(j\) cylinder is at least \(1/(16q_{j+2}^2)\). The inverse branch derivative is at least \(1/(4q_j^2)\). For \(u_j\le1/2\) we have \(u_j\ge q_j/(2q_{j+1})\). For \(u_j>1/2\), \(a_{j+1}=1\) and \(1-u_j=u_{j+1}/(1+u_{j+1})\ge q_{j+1}/(4q_{j+2})\). Multiplying by the minimum derivative proves the distance bound.

[P] Take \(j=\lfloor cS\rfloor\), \(2c\mathcal L<(1-\epsilon)a_p\). Section 10 gives \(\log q_{j+2}(X^*)=\mathcal L j+o_{\Pr}(S)\). With high probability the rational lies strictly inside that cylinder, hence has those digits. The arbitrary choice of small \(\epsilon\) gives the claimed range. \(\square\)

## 12. Exponential exclusion of shallow expansions

**[P] Theorem 140.4.** Uniformly for \(K/S\) in a compact subinterval of \((0,p_0)\), there are \(c,c'>0\) such that, for all sufficiently large \(S\),
\[
 \#\{w:m(w)\le cS\}\le e^{-c'S}\binom SK .                             \tag{15}
\]
The corresponding probability is exponentially small also after sieving. In particular this applies to every fixed \(M\). The argument does not use typical continued-fraction estimates for arbitrary singular measures.

[P] **Proof.** Sample iid outer bits at \(p_S=K/S\). Conditioning the first \(S\) bits on that weight costs \(O(\sqrt S)\). Use the affine compositions \(B_t+R_t x\), \(R_0=1\). Put \(\lambda=\log2-p_S\log3\). Fix a sufficiently large constant \(L\) and \(N=\lfloor\lambda S/(2L)\rfloor\). Stop at \(T_i=\min\{t:R_t\le e^{-iL}\}\). Then \(e^{-iL}/2\le R_{T_i}\le e^{-iL}\) and \(T_N\le S\) on the slice. The map between successive stops is \(b_i+r_i x\), \(r_i\le2e^{-L}\). Conditional on the past, \(b_i\) is bounded by a fresh infinite perpetuity on the same bits, with uniformly bounded \(\theta\)-moment. All stopping estimates are made under iid sampling before paying for conditioning.

[P] On the slice periodically repeat the \(S\) bits, writing \(X_i\) for the real tail at \(T_i\). Then \(X=X_w=B_{T_i}+R_{T_i}X_i\). A hit at \(0\le i<N\) means there is a reduced \(a/q\) with
\[
 q\le e^{iL/2},\qquad |X-a/q|\le e^{-(i+1)L}.
\]
If \(X_i,X_{i+1}\le e^{\eta L}\), these rationals must be among \(O(e^{\eta L})\) candidates known at \(T_i\) by spacing \(e^{-iL}\) and the interval from \(0\le X_i\le e^{\eta L}\). Each forces \(b_i\) within \(4e^{-(1-\eta)L}\) of \((a/q-B_{T_i})/R_{T_i}\). Let \(E_i\) record this enlarged union at \(T_{i+1}\). Its conditional probability is \(O(e^{(\eta-\delta(1-\eta))L})\). Indeed \(b_i+r_iY'\) has the fresh perpetuity law, and the independent tail after \(T_{i+1}\) is at most a uniform constant with probability at least half. Enlarge each interval by this constant times \(2e^{-L}\) and apply §7. Choose small \(\eta>0\), then large \(L\). With conditional probabilities \(\le u\), \(E\exp(\sum 1_{E_i})\le(1+(e-1)u)^N\), so outside probability \(e^{-\Omega(N)}\) there are at most \(N/10\) such events.

[P] **Tail accounting.** Let \(z_i=\log(1+X_i)\), \(u_i=\log(2(1+b_i))\), \(d=L-\log4\). Then \(z_i\le\max(u_i,z_{i+1}-d)\) by the recursion. Conditional exponential moments of \(u_i\) at \(\theta\) are uniformly bounded, so \(\sum_{i<N} u_i\le C N\) except with exponentially small probability, with \(C\) independent of large \(L\). On the slice \(X_0\le2Y\) using the iid continuation after \(S\), and
\[
 X_N\le Y_{\rm fresh\ at\ }T_N+(R_S/R_{T_N})X_0
 \le Y_{\rm fresh\ at\ }T_N+X_0.
\]
Thus \(z_N\le N\) outside an exponentially small event even after conditioning. Unrolling the maximum, a source \(w\) among the \(u_i,z_N\) can charge at most \(1+w/d\) indices with \(z_i>\eta L\), and only if \(w>\eta L\). Their count is at most \((1/(\eta L)+1/d)(\sum u_i+z_N)\). Increase \(L\) so it is at most \(N/20\). At most twice that many adjacent pairs fail the small-tail condition, and therefore there are at most \(N/5\) hits apart from exponentially small probability.

[P] **Deterministic converse.** Take intervals \([2\log q_j,2\log q_{j+1}]\) for \(0\le j\le m\), with \(q_{m+1}=\infty\), clipped to \([0,NL]\). The left half of each clipped interval consists of scales up to \(\log(q_j q_{j+1})\), or an exact final convergent. Every whole cell \([iL,(i+1)L]\) in those halves is a hit by the convergent inequality. Their count is at least \(N/2-2(m+1)\). Hence \(m\ge3N/20-1\) outside the exceptional event. The conditioning and (14) together cost only a polynomial factor. This proves (15). \(\square\)

### 12.1. Elementary bounds at and near the integer fiber

[P] We have exactly
\[
 m=0\iff D\mid Q,\qquad
 m=1\iff b=D'\ge2,\quad Q\bmod D=D/b.
\]
Equivalently \(bQ\equiv D\bmod bD\) with \(b\ge2\). The proposed \(bQ\equiv\pm b\bmod D\) tests a different condition. A negative unit fractional part generally gives another depth. For \(m=2\), \(b=a_1a_2+1,\ a_2\ge2\), and the residue is \(Da_2/b\). Moving ones to the latest positions maximizes \(Q\) (an adjacent swap increases the corresponding power-of-two summand). Thus \(X\le B((3/2)^K-1)\), \(B=2^S/D\). By injectivity the number with \(m\le2\) is at most
\[
 (1+\lfloor B((3/2)^K-1)\rfloor)\left(1+\sum_{b\mid D,\ b>1}(1+\tau(b-1))\right),
\]
where \(\tau\) counts divisors. The parenthetical divisor factor is \(e^{o(S)}\) by the elementary \(\tau(n)\ll_\epsilon n^\epsilon\) (absorb \(e+1\) into \(p^{\epsilon e}\) except for finitely many primes).

[P] For \(m=0\) all rotations are positive integers with the prescribed parities. Multiplying their one-step ratios gives for their minimum \(x_*\)
\[
 2^S/3^K=\prod_{\rm odd\ steps}(1+1/(3x_i))\le (1+1/(3x_*))^K .
\]
At a fixed limiting subcritical slope this bounds the minimum by a constant. There are only finitely many such integer minima, each prescribing one deterministic orbit and at most its fixed least period in distinct words. Thus the count is \(O_p(1)\), eventually zero for an irrational limiting slope. Conversely \((10)^j,(01)^j\) give two integers at the fair slope, and \((100)^j\) gives \(1/5\), with rotations \(2/5,4/5\) of depth two. There is no positive uniform lower bound for the integer count across slopes. The bounded-minimum argument degenerates at criticality.

[P] A useful additional estimate valid for every positive gap and \(s>0\) is
\[
 \#\{m\le M\}\le
 3(1+\lfloor B((3/2)^K-1)\rfloor)D^{(1+s)/2}
 \sum_{i=0}^M\zeta(1+s)^i .                                             \tag{16}
\]
Follow the fractional convergents through the last \(q_i\le\sqrt D\). The value is exact or within \(1/(q_i\sqrt D)\) of that prefix, catching at most \(3\sqrt D/q_i\) points of the \(D\)-grid. For \(q_i\le\sqrt D\), \(1/q_i\le D^{s/2}q_i^{-1-s}\) and \(q_i\ge\prod a_j\). Sum first over prefixes then integer parts. Thus even at criticality with \(\log B=o(S)\), a sufficiently small linear \(M\) has exponentially small probability, since \(H(p_0)>p_0\log(3/2)+(\log2)/2\). Indeed \(1/2<p_0<2/3\) by \(3<4,\ 8<9\), and the margin decreases there to \(\log(9/8)/6>0\). [R: Baker–Wüstholz, *Logarithmic forms and group varieties*, as stated in [Beukers, Theorem 5.2.3](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf), applied to the two positive rationals 2 and 3] The nonzero form \(S\log2-K\log3\) is bounded below in absolute value by \(S^{-C}\) for \(1\le K<S\) with an absolute \(C\). [P] Hence \(B=(1-\exp(-(S\log2-K\log3)))^{-1}\) is at most polynomial. Only this critical extension uses the external lower bound.

## 13. Full Euclidean length and digit statistics on the fair slice

**[P] Theorem 140.5.** For **every** \(K/S\to1/2\), with or without the sieve, in probability
\[
 \frac{m(w)}{\log D}\longrightarrow\frac1{\mathcal L}
 =\frac{12\log2}{\pi^2},\qquad
 \frac1m\sum_{j=1}^m\log a_j\longrightarrow\log K_0,\qquad
 \frac{\log(1+A_{\max})}{\log D}\longrightarrow0.                       \tag{17}
\]
Every fixed block has limiting frequency its Gauss mass. Exceptions to each fixed positive tolerance have probability \(O(e^{-cS})\) for some tolerance-dependent \(c>0\). The length limit holds also in mean. The convention on \(m=0\) in normalized digit statistics is immaterial. This is a theorem on a whole expansion, including its far end.

### 13.1. A power-saving grid lemma

[P] For Lebesgue input in \((0,1)\) the quantities
\[
 j^{-1}\log q_j,\qquad j^{-1}\sum_{i=1}^j\log a_i,\qquad
 j^{-1}\#\{\text{occurrences of a specified finite block inside the first }j\text{ digits}\}
\]
have exponentially small exceptional probabilities at every fixed positive tolerance from their limits. We give a proof to avoid invoking an unspecified large-deviation theorem.

[P] The §10 ergodic argument gives convergence in probability. Conditional on any previous digits the remaining fractional variable has density bounded by a universal constant \(C\) times Lebesgue by distortion. Consequently any \(k\) successive nonoverlapping complete groups of length \(l\) have joint distribution bounded by \(C^k\) times the product of their individual fresh Lebesgue laws. For one group let \(V_l\) denote any of the three averages and \(v\) its limit. For each fixed \(T>0\),
\[
 E\exp(\pm T(V_l-v))\longrightarrow1.
\]
Indeed both log averages are bounded above by \(l^{-1}\sum\log(1+a_i)\). Conditional one-digit probabilities are \(O(j^{-2})\) at digit \(j\). Hence the conditional moment of \((1+a_i)^u\) is \(\le1+C_0u\) for \(0\le u\le1/2\), using the mean value bound and the summable logarithmic moment with weight \((1+j)^{1/2}\). Iterate at \(u=2T/l\) for uniform integrability. Block indicators are already bounded.

[P] Fix tolerance \(\epsilon>0\). For a concatenation \(uv\) of digit strings the continuant satisfies \(q(u)q(v)\le q(uv)\le2q(u)q(v)\) by matrix multiplication. Block counts lose at most the pattern length per boundary. Choose \(T\) so \(T\epsilon/4>\log(2C)\), then \(l\) large so both exponential moments are at most 2 and boundary errors per digit are below \(\epsilon/8\). Exponential Markov over complete groups gives \(O(e^{-ck})\) for deviations exceeding \(\epsilon/4\) in their average. The final incomplete group of bounded length contributes \(O(l)\) deterministic count error, and its log contribution exceeds \(\epsilon j/4\) only with exponentially small probability by the same conditional moment at \(u=1/2\). This proves the assertion, adjusting the threshold for the finitely many small \(j\).

[P] Now take a fixed reduced denominator \(d\to\infty\) and \(j=\lfloor(1-\eta)\log d/(2\mathcal L)\rfloor,\ 0<\eta<1/4\). Require the block test for both the selected pattern and its reverse, a finite union of exceptional sets. Call a cylinder good if all these statistics are within chosen tolerances, including a sufficiently small tolerance on \(\log q_j/j\) so that
\[
 d^{(1-2\eta)/2}\le q_j\le d^{(1-\eta/2)/2}=:R.
\]
The good cylinders have total length \(1-O(d^{-c})\), and there are \(O(R^2)\) of them since their finite convergents have denominators at most \(R\), with at most two terminal conventions each. Each open cylinder contains at least \(d\) times its length minus two points of the grid \(a/d,\ 0\le a<d\). Thus at most \(O(d^{1-c'})\) grid points are outside the good interiors. This counts early termination as an exception whenever needed and also bounds the number of bad **reduced** numerators, without assuming a uniform spacing of the units.

[P] Read a reduced fraction \([0;a_1,\ldots,a_m]\) from the other end. Transposing the digit matrix gives \([0;a_m,\ldots,a_1]=q_{m-1}/d\) and \(a q_{m-1}\equiv\pm1\bmod d\) for numerator \(a\). At most two numerators have any given reversed value. If the reversed expansion ends in 1 it canonicalizes by merging the last two digits. A reversed grid point inside a good order-\(j\) cylinder has canonical length greater than \(j\), so the first \(j\) reverse digits still agree. Thus the power-saving exception count holds at both ends. Reversed pattern frequencies give the correct forward frequencies since \(\gamma\) assigns a cylinder and its reversal the same mass. To check this, its mass is the absolute log base 2 of the ratio of \(1+x\) at endpoints \(p/q,(p+p')/(q+q')\). The ratio can be taken as \((q+p)(q+q')/[q(q+q'+p+p')]\), invariant under swapping \(p,q'\) by transposition.

[P] For doubly good numerators one must have \(m>2j\). Otherwise the end continuants would have product at least \(d/2\) by cutting at \(j\) and monotonicity under adjoining digits, contrary to \(R^2<d/2\) for large \(d\). The middle continuant is at most \(d^{2\eta}\) by the lower product bound. Its length is \(O(\eta\log d+1)\) by Fibonacci growth, and its log digit sum at most \(2\eta\log d\). These estimates give (17) with \(d\) for \(D\), as well as block frequencies, up to arbitrarily small errors by choosing \(\eta\) and the tolerances small. For the maximum, on either end use the log digit sum **and** the frequencies for the finitely many digits up to \(M\). The remaining log sum per digit is as small as desired by choosing \(M\) large and tolerances small, since \(\sum P_k\log k<\infty\). The middle already has the required bound. This proves a power saving for every fixed test and tolerance.

### 13.2. Transfer to the actual slice

[P] On the \(D\)-grid, points reducing to \(d\mid D,\ d<D^{1-\epsilon}\), number at most \(\tau(D)D^{1-\epsilon}\). Sum the previous bad counts over the larger divisors. Since \(\tau(D)=D^{o(1)}\), the number of exceptional residues is \(O(D^{1-\beta})\) for some \(\beta>0\), with \(\epsilon\) small enough to replace \(\log d\) by \(\log D\). On the slice, \(\log D=S\log2+o(S)\) and \(\binom SK=D^{1-o(1)}\) by Stirling. For \(X_w\le D^{\beta/2}\) a fixed residue costs at most \(1+D^{\beta/2}\) possible integer parts, each giving at most one word. The complement costs exponentially small probability by the uniform fractional moment of §11.1. Thus all exceptions together cost \(e^{-\Omega(S)}\), retained under the sieve by (14). Finally \(q_m\le D\) and Fibonacci growth bound \(m/\log D\) uniformly for large \(D\), giving the convergence in mean. \(\square\)

[H] This does not prove the full length constant at fixed nonfair bias, a limiting distribution of the largest digit, or a growing-alphabet Zaremba law. At fixed nonfair bias the slice can have an exponential deficit relative to the whole grid. The proof needs its power saving to beat that deficit for **every** tolerance.

## 14. Exact census and mechanical words

[C] `slices.txt` records the full length histograms, digit counts, numerator witnesses for maximal fractional digit, maximum including \(a_0\), and reduced-denominator counts for **every** \(2\le S\le24,\ 1\le K<S,\ D>0\). `ratios.txt` reports \(\lfloor10^6\sum m/(N\log D)\rfloor\), blanked by a dash for \(D=1\). The displayed ratios are truncated, not fitted. \(N=\binom SK\), \(B_h=\#\{A_{\max}\le h\}\) includes empty tails. The last admissible weight is used at criticality. The benchmark lies in \([0.8427659132,0.8427659133)\).

| \(S,K\) | \(D\) | \(N\) | \(\sum m\) | mean / \(\log D\) | max tail | \(B_2,B_3,B_5,B_{10}\) |
|---|---:|---:|---:|---:|---:|---|
|22,11|4017157|705432|9307024|0.867637|1004289|2,158,7358,95480|
|22,13|2599981|497420|6422188|0.874076|1299989|1,115,5544,68930|
|23,11|8211461|1352078|18807185|0.873676|912383|0,177,10393,160644|
|23,12|7857167|1352078|18576569|0.865360|1571433|4,218,11364,164623|
|23,14|3605639|817190|10737793|0.870306|3605639|2,192,8299,109165|
|24,12|16245775|2704156|36902820|0.821925|4061443|18,801,27169,345249|
|24,15|2428309|1307504|16594445|0.863221|2428309|16,467,16041,189614|

[C] For ease of checking, the full histograms for the two longest displayed slices follow, starting with \(m=0\). The first has two integers and three unit fractions above integer parts. The second has zero integers and six depth-one points.

```text
24,12   2 3 144 436 1591 5235 13833 31747 63839 112748 175565 246209
        308391 345255 350078 318674 260931 193023 128146 75912 40440
        19254 8394 3009 950 260 58 21 6 2
24,15   0 6 55 161 914 3048 8753 21852 44370 78406 120019 159500
        183897 187058 168454 131724 91709 56018 29628 13756 5548 1878
        571 147 29 3
```

[P] The census updates \(Q\leftarrow 3Q+2^s\) on a one at position \(s\), otherwise leaves it unchanged. In particular \(Q\le3^{24}-2^{24}\) by monotonicity and fits safely in 64 bits. Euclid starts at \((D,Q\bmod D)\), which preserves digits under reduction. At most 47 fractional places suffice by Fibonacci growth for \(D<2^{24}\). The sample-to-sample variation at these sizes is compatible with (17) and has no single-fiber exclusion force.

### 14.1. Christoffel audit

[P] For coprime \(S,K\) use both chronological words
\[
 w_i^L=\lfloor(i+1)K/S\rfloor-\lfloor iK/S\rfloor,\qquad
 w_i^U=\lceil(i+1)K/S\rceil-\lceil iK/S\rceil.
\]
The upper phase starts with a one. The lower and upper phases can have different ordinary CF statistics. We include negative gaps, keeping a signed floor digit and positive fractional digits. For the slope \(S/K\) follow the Stern–Brocot path starting at \(1/1,2/1\), replacing one bracket endpoint by the mediant using the exact comparison \(2^S\lessgtr3^K\). Unimodularity persists. Repeated replacement on one side adds the opposite vector one time at a time. In the two endpoint basis the target ray has positive coordinates, and each such addition subtracts the smaller coordinate from the larger. Thus the run lengths implement Euclid, giving precisely the intermediate convergents and the final member of each run as principal, with \(1/1\) initial. Denominators increase after the initial tie. One extra step certifies the final classification.

[C] `digits.txt` gives exact \(S,K,\text{phase},Q,D,a_0,\ldots,a_m\) for all 50 cases, reconstructed by integer continuants. `christoffel.txt` gives the full comparison, including the signed integer digit and counts at 1 through 5 and above. The first omitted slope is \(8917/5626\). At \(S/K=8/5\) the two points are \(842/13=[64;1,3,3]\) and \(319/13=[24;1,1,6]\). At \(11/7\) the negative examples are \(-10138/139=[-73;15,2,4]\) and \(-3767/139=[-28;1,8,1,13]\). The table shows both ends of the longer range, \(C\) principal and \(I\) intermediate.

| \(S/K\) | type, sign | \(m_L,m_U\) | ratios \(L,U\) | maxima \(L,U\) | counts of 1 \(L,U\) |
|---|---|---|---|---|---|
|1054/665|C −|623,612|0.864631,0.849365|826,1441|257,252|
|1539/971|I +|882,865|0.832213,0.816173|2094,2614|363,347|
|2593/1636|I +|1522,1506|0.850110,0.841173|20877,1950|674,620|
|3647/2301|I +|2125,2098|0.842958,0.832247|75400,1273|914,850|
|4701/2966|I +|2686,2722|0.826102,0.837174|13222,3211|1087,1112|
|5755/3631|I +|3429,3324|0.861138,0.834769|89260,8656|1440,1423|
|6809/4296|I +|3937,3952|0.835445,0.838628|7952,13256|1627,1588|
|7863/4961|I +|4486,4572|0.824181,0.839981|5907,20847|1794,1909|

[C] For these 16 expansions the length ratios lie between 0.816 and 0.865. The digit-one frequencies all lie between \(39/100\) and \(45/100\), bracketing the benchmark \(\log_2(4/3)\). Maxima can change by a factor exceeding 50 between phases at the same slope, as at \(3647/2301\). [H] There is no probabilistic sampling mechanism for this chosen deterministic sequence in (17). These finite comparisons neither establish genericity nor diagnose an asymptotic anomaly. In particular the very large integer part near a small gap is not a large fractional digit.

# III · Adversarial review and reproducibility

## 15. Gate 0 and five controls

[P] **Two proposed implications.** An infinite positive orbit avoiding 1 either repeats or is injective. In the latter case every finite set is eventually left. The transport probe records the distribution of an affine endpoint and a contraction coefficient. A successful impossibility theorem would have to rule out the particular parity-selected escaping path, including a path of zero sampling mass. The cycle probe records the rational word point. A nontrivial integer cycle gives a primitive necklace, positive \(D\) by the ratio identity, and \(m=0\) at every rotation. In a slice of size \(N\) a uniform probability exclusion would have to beat \(1/N\) for even one marked word, or exploit the full rotation multiplicity with an error strictly below that multiplicity divided by \(N\). No bound of this strength was obtained. The two proposed implications fail as uniform arguments at the following specific steps.

[C] The shortcut was iterated to first return. In each row \(Q\) uses unit offset and the indicated multiplier. The last column is the simple expansion of \(Q/D\), **before** multiplication by the offset.

| map | start | \(S,K\) | \(D\) | \(Q\) | expansion |
|---|---:|---|---:|---:|---|
| \(3x+1\) |1|2,1|1|1| \([1]\) |
| \(3x-1\) |5|3,2|−1|5| \([-5]\) |
| \(3x-1\) |17|11,7|−139|2363| \([-17]\) |
| \(3x+5\) |187|27,17|5077565|189900931| \([37;2,2]\) |
| \(5x+1\) |13|7,3|3|39| \([13]\) |
| \(5x+1\) |17|7,3|3|51| \([17]\) |

**[P] Reflection and scaling.** Replace the offset 1 by \(d\). Multiplication by \(d\) intertwines the affine branches. It is a 3-adic isometry for \(d=-1,5\), and preserves all those costs and concentration constants. In the real snowflake it is a similarity on the full line. For \(d=5\) it preserves the positive domain and is a log isometry. For \(d=-1\) it exchanges half-lines, and the negative-offset walk does not even preserve the entire positive half-line. The global slope bound is still identical on the line. The positive sign can distinguish reflection, but not the positive scale 5. The same affine-law arguments for base normality, irrationality exponent and pathwise CF laws survive nonzero rational scaling (use transformed maps and rescaled Fourier arguments). The finite integer test changes to \(D\mid dQ\). At 187, \(Q/D=187/5\), precisely a depth-two exception promoted to depth zero.

[P] On modular quotients where \(d\) is a unit the relabeling preserves graph distance, uniform law, KL and singular spectrum. Reflection also preserves cycle distance. Multiplication by 5 need not be a cycle isometry, and when \(5\mid m\) it is not a permutation at all. Then the multiples of 5 are invariant and a point there cannot mix to the full uniform law. [C] At \(m=7\) the doubled cycle costs for \(0,1\) are 2 and 5 for offsets 1 and 5 respectively. [P] Thus a literal assertion of complete metric blindness for every modulus or a positive one-step modular curvature premise is false. The obstruction applies exactly to the data shared with controls.

**[P] Multiplier 5.** Positive fair log drift invalidates the negative-drift forward perpetuity proof for this multiplier at its first moment choice. Its log-metric local contraction on positive inputs still holds, its Euclidean worst curvature is negative, and it has positive cycles. One cannot infer a pathwise fate from the sign of this average.

**[P] Carry-free control.** Over \(\mathbb F_2[z]\) use \(f/z\) for zero constant term and \(((1+z)f+b)/z\) otherwise, \(b(0)=1\). The unit multiplier gives the same triangular parity decoding modulo \(z^t\), since changing the \(i\)th coefficient toggles the \(i\)th parity. In the \((1+z)\)-adic norm a fixed branch \(f\mapsto(1+z)f+z^{-g}\) contracts by \(1/2\). Hence both a local code and a contracting geometry can coexist with multiple cycles. The ordered real spacing of integer numerators and ordinary Euclid on \(Q/D\) have no carry-free transfer of the required kind. [C] With polynomial coefficients encoded as bits, XOR verifies the cycles \(1,7,2\) for 13, \(1,14,7,11\) for 31, and \(1,16,8,4,2\), \(7,21,14\), \(13,26\) for 35.

**[P] Sparse edits.** At odd \(x_0=27\) and then recursively along the resulting ray, choose \(d=7\) for \(x\equiv1\bmod4\), otherwise \(d=1\). This makes \(x_{i+1}=(3x_i+d)/2\) odd and strictly above \(3x_i/2\). Leave all other inputs ordinary. This defines one rule, with \(O(\log X)\) edits through \(X\), all offsets \(1\bmod6\) and at most 7. For fixed horizon \(t\), any changed prefix must first hit an edited site below \(C_t X\) by ordinary steps. Inverse degree at most two gives \(O_t(\log X)\) affected starts. Their spatial proportion vanishes, and therefore so do changes of the fixed-horizon laws in TV and in transport on any bounded observation space. There is no equality claim for an unbounded-moment observable, an arbitrary growing horizon or a new exact modular quotient of this nonperiodic rule. The exogenous iid surrogate simply has no variable for the chosen exceptional path. [C] The first 512 steps have 257 changed offsets. Changing only 5 and 11 to offset 7 also gives the accelerated cycle \(5,11\). [P] Exact fixed-\(+1\) numerator identities fail at the edited sites. The step from a bulk limit to every deterministic trajectory is the invalid step.

## 16. Theorem M, elimination filter and remaining gaps

[R: [Theorem M autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, [`docs/STATUS.md`](../../docs/STATUS.md) Tests 59, 64, 76, 93, 117, 138, [Dossier #29](./ramsey-posets-and-affine-ggt.md) Theorem 13 (`F12-GGT`) and the Theorem M table of [Dossier #32](./coalescence-and-entire-dynamics.md)] The test is soundness under changing the model. [P] If a common set of premises implied the conclusion uniformly, it would imply it on each control satisfying them. The following audit applies to the specific mechanisms above. It makes no claim about all possible uses of transport or continued fractions.

| row | [P] consequence for the proposed probes |
|---|---|
| F0 | Uniform statements over periodically affine maps face the explicit cycling offset rules. Fixed slopes alone do not select the positive binary rule. |
| F1 | The ternary isometries, reflected cycle distances and unit graph relabelings retain the local information. Signs or a modulus divisible by 5 can break individual symmetries. Neither supplies all-prime cancellation. |
| F2 | The two-point edit and the logarithmic ray preserve bounded fixed-horizon distributional limits. Hitting 1 can change on the edited starts. |
| F3 | Even positive bounded offsets congruent to 1 modulo 6 support the escaping path. The constant-offset word equation cannot be weakened to these inequalities. |
| F4 | Almost-sure normality and exponentially small probabilities of short expansions leave room for the entire marked exceptional set. The fair slice actually contains two integer rotations. |
| F5a | Every word closes over the odd-denominator rationals. At \(187/5\), scaling preserves slope geometry and changes the required denominator from five to one. |
| F5b | Fixed digits see fixed cylinders. The linear-prefix proof requires boundary separation and still leaves a terminal segment. The full fair proof uses entropy of the entire slice and fails at the critical entropy deficit for arbitrary tolerances. |
| F6 | Defining an observable as distance to the basin of 1 would require prior knowledge of the basin. Replacing the desired exclusion by emptiness of the primitive depth-zero fiber supplies no independent engine. |
| F7 | The Fourier estimates control smoothed real laws or fixed scaled frequencies. At modulus \(D\) with \(\log D\asymp S\), the first error in §11.1 has no decay. The second bound does not beat the one-word threshold. |
| F8 | Translation by a random grid and the digit-count laws use actual randomness. The positive-drift control violates the forward tightness input, and a single deterministic trajectory has no proved capacity to realize the iid law. |
| F9 | Parity cylinders allow many integer lifts. The graph walk samples all lifts in §5.3. The fixed original start picks one lift, and bounded-offset steering changes exactly that path. |
| F10 | Mixing or entropy of a finite quotient cannot assign an inverse branch to a specified terminal component. A local edit can redirect a whole tail without altering the limiting local statistics. |
| F11-NF | The real order, integer spacing and rational denominator in §§10–13 use the chosen embedding. A norm or product of local contraction factors in a number field would not impose those inequalities on a distinguished positive integer. |
| F12-GGT | The generator metric and its affine displacements are conjugate for unit offsets. They omit the lattice representative. Short words for translations on a quotient do not enforce exact divisibility in the rational fixed-point equation. |
| F-REC | The two limits in (6) share bits, the two CF ends share a denominator, and rotations are dependent. We use one coupled law or a union bound. Multiplying their exceptional probabilities would be unjustified. |
| F-LOC | The sparse modification survives every fixed observation depth. Even the macroscopic window law (6) tests transport to uniform measure, not whether the particular positive lift hits 1. |

| proposed direction | [P] verdict and quantitative obstruction |
|---|---|
| equality from synchronous coupling | Rejected at finite order by common unit support and in snowflakes by crossing. The sharp endpoint and infimum statements survive. |
| metric-independent modular cutoff | Rejected by the 2-adic profiles, the graph speed bound and the fixed-offset raw Mersenne growth of §5.2 (Stage 2, `E1`). The continuous MLSI controls dissipation, not the label sequence of an integer. |
| log Fourier decay as an unrestricted Diophantine theorem | Rejected by Liouville and bounded-digit measures. The affine-law inputs give the stronger conclusions in §10. |
| typical rational CF behavior excludes integer cycles | Rejected as a uniform proof. The full fair length theorem tolerates finitely many integers, and the control of offset 5 promotes a rational exception. |

**[H] Gap ledger.** (1) For escape, a deterministic estimate must control the branch choices of **each** fixed positive lift through unbounded depth using the actual integer carries and constant offset. It must exclude the behavior of the logarithmic ray with an argument that fails on that ray. (2) For cycles, a separate mechanism must prevent simultaneous cancellation at every prime power of \(D\) for a nontrivial positive primitive word, including the critical regime. Neither gap has a positive scaling margin here. There is no new unconditional starting floor, no exclusion beyond an assumed floor, and no decision of `Collatz.Conjecture` or its negation.

## 17. Verification and certificate index

[C] The Stage-1 certificate bundle consists of the six programs below and a wrapper `replay.sh`. From the directory containing the bundle and the archived Stage-1 manuscript, run the single replay

```sh
(ulimit -v 240000 && timeout 12s ./<bundle>/replay.sh)
```

[C] The script verifies source and manuscript SHA-256 digests, regenerates the numerical files in a fresh working subdirectory of the bundle, and checks the regenerated and retained outputs against `outputs.sha256`. It uses a C11 compiler, standard shell utilities and Python 3 with integer arithmetic. No network, Lean build, numerical solver or stored floating-point result is needed. All displayed computational ratios use integer enclosures.

| program | [C] output and verification |
|---|---|
| `transport.c` | `geom.txt` and `pairs.txt`. BFS on undirected edges, both extremal couplings and a complete joint histogram of distance and doubled cost per modulus and metric. The two metric codes are 0 for cycle and 1 for graph. The worst-edge bound is tested against every pair. |
| `profiles.py` | `profiles.txt`. Rows are propagated by integer path counts. Partial-sum medians and integer shortest augmentations with residual costs \(+1,-1\) give exact flows. The final divergence, Lipschitz and duality checks certify the graph optimum independently of solver convergence. |
| `slice.c` | `slices.txt`. One binary recursion visits all lengths, counting every ordered word once. A witness mask uses the chronological bit as the bit at the same zero-based index. The last variable-length field lists all counts from zero to the last occupied length inclusive. |
| `cf.py` | `ratios.txt`, `christoffel.txt`, `digits.txt` and `cf-checks.txt`. Binomial totals, histograms, digit sums, maximal witnesses and reconstructed signed fractions are checked. The logarithm is reduced to \([1,2]\) and evaluated by 32 terms of \(2\operatorname{atanh}((x-1)/(x+1))\) with 33 units of outward allowance at scale \(10^{20}\) per reduced log, including truncation. Both bounds give the same reported floor. |
| `controls.py` | `controls.txt`. Exact closure, polynomial arithmetic, sparse escape prefixes, triangular decoding, CRT phases, the first-differing-level TV of the pair \((0,3^{j-2})\) at level \(j\le6\) (Stage 2, `M4`), modular relabelings and small spectral checks. The benchmark uses \(16\arctan(1/5)-4\arctan(1/239)\) for \(\pi\), with alternating remainders and integer roundoff bounded on both sides. |
| `audit.py` | `audit.txt`. Cross-checks the printed transport, raw-profile, slice, histogram and Christoffel tables against regenerated integers. |

[P] The finite checks certify the stated enumerations. They do not certify asymptotic proofs by extrapolation. The tagged mathematical proofs and cited inputs are the basis for those claims.

[C] **SHA-256 of the numerical transcripts.**

```text
b825e6f1f45634000e3fddc2eeeceff2df1d0abbee7957783e46f296354d844e  audit.txt
dbe61625a95fda880acee5f8c5ed4e23cc9803ebef9eb6ee659fa1c11f2bce43  cf-checks.txt
238ad65210067c7ab90523189c8cc1056e12e0f183d67c624b9db02fbd087543  christoffel.txt
446ab25c2f8e35ab2a93ab10ad23817833c7f160b39d3ac6cf5751f919108cb0  controls.txt
fe664cff893846ffa5a2825f43a69826f8160c456d1c8983478512b86d9c8e42  digits.txt
75427554b80e39f7f37d1a5ee1d1eed31bd58f23f5e2fd1074d6d69b4ba4a4c1  geom.txt
83330c330f23473fc3ec5254aaaed1a079d12b733fe65681507dcfc7c824db24  pairs.txt
82b45a897edf23326b29a83ec6fbfebd1ed2460072e05a510a693cd9327a4cfb  profiles.txt
2ca22a146fa802df0ad52827da16fef9bd151f95227e47ea5bc7beac80081fcb  ratios.txt
0e3b8facceb06ec75deb8f4f4a20d1862772eb581b9a3508c2d25e69732b1269  slices.txt
```

## Referee Certification Record (Stage 2, Wave 132)

**Verdict: `CERTIFIED WITH ERRATA`.** The audit found **0 fatal errors**, **3 repairable errata** (`E1–E3`, absorbed above) and **10 minor notes** (`M1–M10`). An independent hostile cross-model referee audited every statement and proof line by line. Every numbered statement survives: Theorems 139.1–139.6, Lemma 140.A and Theorems 140.1–140.5, with (1)–(17). The one false assertion was the unnumbered uniform raw Mersenne bound after Theorem 139.4 (`E1`). Its corrected form still excludes a raw \(\log_2m+O(1)\) cycle cutoff, which is all that is used later.

**Replay.** All 8 source and manuscript digests and all 9 retained output digests verify. The wrapper passed under `ulimit -v 240000` and `timeout 12s` in place, and from a relocated copy under a path containing a space. It was invoked both from the parent directory and from inside the bundle, and the regenerated outputs were byte-identical. The frozen `Statement.lean` digest was verified.

**Independent recomputation.** The referee wrote fresh C and Python code from the mathematical definitions and reused no Stage-1 source. Stage-1 outputs were read only for comparison. Every job ran under `ulimit -v 240000` and `timeout 12s`; the slowest took 5.5 s. Nine check families made 1,019 record-level comparisons and found **0 discrepancies** with Stage 1.
- **Modular curvature.** All 948,580 admissible pairs over 85 moduli were solved in both metrics by BFS and the 2×2 transport.
  - The minima \(1-(m-2)/2\) and \(-1\) / \(-1/2\), the coverage of all three signs, and every witness of §4 hold at all 85 moduli.
  - \(L_m=2m-3-(5,m)+1_{m=5}\) holds at all 85 moduli.
  - All 256 rows of `geom.txt` and the §4 table match.
- **Raw profiles.** Graph distances were computed by min-cost flow on the graph. Each of the 1,339 transport problems was certified by a 1-Lipschitz residual potential of equal value. All 91 profile rows match, including the six at \(m=31\).
- **3-adic endpoint.**
  - Exact level TV \(5/7\) and the bound \(17/63\).
  - Order \(2\cdot3^j\) of 2 modulo \(3^{j+1}\).
  - The congruence \(u_{i+3^l}-u_i\equiv-3^l\).
  - **Congruence (2) for both \(F\) and its conjugate, checked coefficientwise in \(\mathbb F_3[\varpi]/(\varpi^L)\) for \(L\le729\).**
- **Controls.** All six Gate-0 rows and the five carry-free cycles match. The edit ray (257 changes, identical endpoint), the \(m=7\) costs and both characteristic polynomials at 5 match. Also verified: the depth-0 and depth-1 criteria and the rotation identity for every word with \(S\le12\), the crossing identity, and the wrap curvatures.
- **Constants.** These use routes different from Stage 1: \(\sum1/(k2^k)\) for \(\log2\), Euler's \(\arctan\tfrac12+\arctan\tfrac13\) for \(\pi\), and the \(\zeta\)-series for \(\log K_0\) followed by \(\exp\). They give \(\lfloor10^{10}\cdot12\log2/\pi^2\rfloor=8427659132\) and \(2.6854517859<K_0<2.6854520011\).
- **Census.** All 30,299,716 words in 177 slices were enumerated. Every field of every slice matches, as do all 176 witnesses, all 177 truncated ratios (minimum distance to a truncation boundary 0.0038 ppm), the table and both histograms.
- **Christoffel.** The Stern–Brocot path was recomputed, with an independent principal/intermediate classification. All 50 expansions match digit for digit, together with the examples, the table and the stated ranges.
- **Theorem 139.4.**
  - Exact rows modulo \(2^N-1\) for \(N\le19\) confirm the plateau.
  - The worst start converges toward start 0 (ratio 1.69 → 1.16 at \(l=0\) as \(N\) goes from 11 to 17; `M2`).
  - The decay of \(2^lc_l\) behind `E1` is visible in the exact rows and in an illustrative Monte Carlo.

**Absorbed errata.**
- `E1`: the uniform raw Mersenne lower bound \(D_{\rm cyc}(t)\gg m2^{N-t}\) on \(N\le t\le(2-\epsilon)N\) was false as stated. Its proof read the test phase as \(jY\) instead of \(j2^lY\). The bound is replaced by the exact fixed-offset growth \((c_l+o(1))m\) with \(2^lc_l\to0\), a diagonal corollary, and an [H] with [C] evidence. One elimination-filter row was reworded to match.
- `E2`: public hygiene. A non-public Stage-1 file name carrying an internal author label, "temporary files" wording and bare wave labels were replaced by repository-relative dossier and autopsy links. The replay instructions are now bundle-relative.
- `E3`: dependency flags. The dependency map now states two scope facts. The imports from [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) lie outside its inherited (D19) external-review recommendation and its (KK) dimension statements. The imports from [Dossier #30](./canonical-wraps-and-rational-denominators.md) lie outside its conditional block, which rests on the flagged Dossier #7 Theorem B.

**Minor notes.**
- `M1`: on the Mersenne family the theorem's recipe gives \(\Lambda=\mathcal L(Y\bmod1)\). The printed \(-Y\) is equivalent for distance to Haar.
- `M2`: at finite \(N\) the worst start is not 0. Convergence to the start-0 limit is slow but monotone in the tested range.
- `M3`: the finite wrap \(T_N\) in §3.1 is that of Dossier #30 §127.1.
- `M4`: the Stage-1 `TV j` control rows are first-differing-level TVs of \((0,3^{j-2})\). For the pair \((0,1)\) the level-3 TV is \(7967/9709\).
- `M5`: the discontinuity witness at 1 holds for all \(n\) by a one-line proof.
- `M6`: the positive graph witness needs only \((m,6)=1\).
- `M7`: `geom.txt` rows at multiples of 3 are auxiliary, with undirected degree up to 6. They match but carry no claim.
- `M8`: Lemma 140.A, the LIL constants in Theorem 140.1, and the asymptotic constants in Theorems 139.5–139.6 and 140.4–140.5 were audited inequality by inequality. They admit no finite certificate.
- `M9`: Beresnevich–Velani, Pollington–Velani–Zafeiropoulos–Zorin, Queffélec–Ramaré and the Baker–Wüstholz notes were not reopened at Stage 2; all are contrast or classical inputs.
- `M10`: the replay needs the sibling Stage-1 manuscript under its archived file name. A stale `build/` directory in the bundle is unused and unhashed.

**Citations checked on source:**
- Simmons–Weiss, Definition 8.5 and Theorem 8.9 (p. 28; contraction on average and algebraicity in dimension one);
- Bénard–He–Zhang v2, Theorem 1.1 (pp. 2–3; randomized IFS contractive on average, irreducible, finite exponential moment; all-pairs count);
- Koukoulopoulos–Maynard, Theorem 1 and Corollary 3;
- Baker–Banaji, Theorems 1.5 and 1.7;
- Polasek–Rela, Theorem 1.4(i).

**Internal anchors checked:**
- Dossier #18, Theorems F and G and “Typical primes”;
- Dossier #30, Theorems 127.2 and 128.2 and its conditionality block;
- Dossier #33, Part II and its conditionality block;
- Dossier #29, Theorem 13;
- the Theorem M table of Dossier #32 and the Theorem M autopsy;
- `docs/STATUS.md` Tests 44, 59, 64, 76, 93, 117, 131, 138, 154 and 163.

No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **[H] `Collatz.Conjecture` remains open; neither direction is established here.**
