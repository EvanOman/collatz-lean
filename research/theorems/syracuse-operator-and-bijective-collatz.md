# Stage-2 Certified Dossier #35 — The Independent-Offset Syracuse Operator and Bijective Collatz Prime Swaps (Continents 137–138)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA` (Stage-1 Wave 118A + Cross-Model Hostile Referee Certification Wave 131, errata `E1–E3` absorbed; see the Referee Certification Record).** These are paper proofs with an exact computational replay. There is no Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
>
> **External dependency map (`[R]`):**
> - **(BMS)** Y. Bugeaud, M. Mignotte and S. Siksek, *Classical and modular approaches to exponential Diophantine equations I*, [Theorem 9.4, real case](https://arxiv.org/pdf/math/0403046#page=16), which is Matveev's lower bound for linear forms in logarithms. It is the only external theorem used in a proof, and only for the explicit constant in Theorem 138.3 (23). Its statement was checked on source.
> - **(Tao)** T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, [equation (1.29) and Proposition 1.17](https://arxiv.org/pdf/1909.03562#page=13). Cited for contrast only (§1). Checked on source.
> - **(Simons)** J. L. Simons, *Cycles and divergent trajectories for a class of permutation sequences*, [§1.1 and Theorem 2](https://arxiv.org/pdf/2205.10582#page=3). Cited for priority (fixed local-minimum finiteness) and for the known cycles of $f$. Checked on source.
> - **(GM)** S. R. Garcia and S. J. Miller, *100 Years of Math Milestones*, AMS (2019), Centennial Problem 1932 (proposed by J. Lagarias). Historical attribution only (`E2`).
> - **Repository inputs.** [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md) Theorems 15.5–15.6 is used for comparison only. [Dossier #7](./haar-table-natural-density-mazur.md) Theorem B is used for contrast only; **it carries an External-Review Flag** (`E1`), and nothing here depends on it. The Theorem M catalogue ([autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md)) and the F-REC/F-LOC rows of [Dossier #21](./rotating-local-limit-and-fusion-graphs.md) supply audit vocabulary only.
>
> **Conditionality:** none. Every theorem below (137.1–137.4 and 138.1–138.4, with all lemmas and corollaries) is unconditional. Only the explicit size of the bound (23) uses (BMS), a published theorem.
>
> **Scope boundary:** this is permanent theory with fast-kill controls. Both objects are auxiliary systems, not the frozen map. The operator (1) uses independent offsets where the Syracuse sum uses cumulative ones, and the permutation $f$ is invertible where the Collatz map merges. Every mechanism is tested against $3x-1$, $3x+5$, $5x+1$, a carry-free $\mathbb F_2[z]$ control and sparse edits. Nothing here proves or refutes cycle-freeness or non-divergence. Stage-1 record: [`wave118a-c137-syracuse-operator-and-c138-bijective-collatz.md`](../autopsies/wave118a-c137-syracuse-operator-and-c138-bijective-collatz.md).
>
> **Notation note:** $q\in\{3,5\}$ is the prime of Part I. In Dossier #15 the same letter is a Rényi order. $P,Q$ are the primes of a swap in Part II. $p$ is the gap parameter and $h=1-p$. $A,B$ are reused as the drift constants of §11 and as the coefficients of an affine piece in §12. $D$ denotes a cycle denominator in §§13 and 16 and a relative entropy $D(\cdot\Vert\cdot)$ in §11. Each meaning is fixed within its section.

[P] denotes a paper proof, [C] a bounded exact computation, [R: locator] a cited statement and [H] a conjecture, question or unresolved inference. A tag applies to its paragraph, display, accompanying proof or explicitly marked table. All logarithms are natural unless the base is indicated.

## Abstract and scope

[P] The independent-offset law (1) and the cumulative-gap Syracuse law separate already modulo 9. For the operator (1), the complex spectrum modulo constants is a closed disk. Its radius on $C^\gamma$ is $q^{-\gamma}$, on $H^s$ it is $q^{-s}\rho$ for **every real** $s$, and on Haar $L^2$ it is $\rho$. Equations (5)–(8) below determine $\rho$ for every $0<p<1$ by finite rational matrices with a relative error tending to zero at an explicit geometric rate. An exact two-letter coincidence forces exponential growth at the fair parameter. Yet the largest individual primitive coefficient tends to zero, with a polynomial lower bound at fairness. The literal fair average over $\mathbb C_3$ diverges even on 1. We give the determinant theorem where the average exists, and separately for an explicit analytic continuation.

[C] At $q=3,\ p=1/2$ we obtain $1.036971\le\rho<1.042161$. The extremal primitive pair at level $3^{16}$ is $\pm64$. The same pair wins at $5^{11}$.

[P] A minimal prime swap on the two local coordinates is a full two-sided shift. All twelve normalized binary-to-ternary swaps contain a translated, scaled copy of the original permutation (Theorem 138.4). Product Haar gives different Bernoulli distributions on the two sides of the origin. The two positive integer drifts are the two directed relative entropies of these distributions, multiplied by time. We classify all invariant probabilities by coding, compute the exact rational periodic-point distribution, give effective circuit finiteness, and exhibit integer escape in a translated family with a precise qualification about signs.

[C] For the specified permutation the four cycles meeting $1,\ldots,10^6$ **of period at most 600** have minima $1,2,4,44$. The run from 8 has no return through 100,000 steps in either direction.

[H] This leaves the fate of 8 beyond those prefixes, completeness without a period cap, and positive two-ended escape for a normalized minimal prime swap unresolved here. No assertion of hardness equivalence is made.

[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), definition of `Conjecture`] The target is hitting 1 from **every** positive integer under the even halving and odd $3n+1$ map. Neither auxiliary system is that map. [P] No conclusion on the target or its negation follows from this study.

[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3, [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2, Tests 1–163] We use the existing exclusions as constraints. The new objects here are the independent-offset weighted tree and the two-sided integer permutation. In particular the first is outside the binary inverse-code Mahler calculation of Continent 114 ([autopsy](../autopsies/wave112a-c113-orbit-heights-and-c114-cycle-zetas.md)), and the second object is studied dynamically, outside the watched-map decision problem of Continent 121 ([autopsy](../autopsies/wave114a-c121-conway-frontier-and-c122-tree-automorphism.md), [Dossier #28](./conway-frontier-and-tree-automorphism.md)). Existing sign, sparsity and local-data exclusions are controls, not new discoveries. Every computation is reproduced by the replay described in §19.

# I. The independent-offset operator

## 1. Identification of the process

[P] Fix $q=3$ or $5$. Write $h=1-p,\ w_g=ph^{g-1},\ a_g=2^{-g}$ in $\mathbb Z_q$, $m$ for normalized Haar measure, and
$$
 Uf(x)=\sum_{g\ge1}w_g f(qx+a_g),\qquad
 Y_n=\sum_{j=0}^{n-1}q^j a_{G_{j+1}},\qquad
 Y=\sum_{j\ge0}q^j a_{G_{j+1}}.                                      \tag{1}
$$
The gaps are independent. The finite sums are also positive dyadic rationals. The infinite sum converges in $\mathbb Z_q$. Reversing a finite iid list gives $U^n f(x)=\mathbb E f(q^n x+Y_n)$. Thus the law $\nu$ of $Y$ is invariant. After $n$ steps any starting distribution gives the same residues modulo $q^n$, proving uniqueness. Put $d_n(b)=\Pr(Y_n\equiv b\bmod q^n)$ and $W_n(x)=q^n d_n(x\bmod q^n)$. Then $(U^*)^nm=W_n m$. In particular, on densities
$$
 U^*v(y)=q\sum_{g:\,y\equiv a_g\ (q)} w_g v((y-a_g)/q).
$$
This is the adjoint for Haar pairing, with conjugation in the complex Hilbert convention.

[R: T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, [equation (1.29) and Proposition 1.17](https://arxiv.org/pdf/1909.03562#page=13), and [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md) §0, Theorems 15.5–15.6, where the letter q denotes a Rényi order rather than a prime] The Syracuse sum has $2^{-(G_1+\cdots+G_{j+1})}$ in place of $a_{G_{j+1}}$. Its recursion uses $(3x+1)/2^G$. Tao's superpolynomial Fourier bound concerns that process. In Dossier 15 the bounded quantity for $p>1/2$ at order two is the integral **divided by** $(3p/(2-p))^n$.

[P] On characters, that recursion averages different children in the unit direction, with frequencies $3\xi/2^g$. In (1) every summand has the **same** parent. This changes exact coincidences, the collision pressure and the extremal decay.

[C] At fairness the probabilities of residue 2 modulo 9 are $8/21$ for (1) and $16/63$ for cumulative gaps. Modulo 25 the corresponding pair is $10112/1048575,\ 70592/1048575$. These entries come from grouping $g$ by its period $T=(q-1)q^{n-1}$ with weights $w_g/(1-h^T)$, $1\le g\le T$. [P] Indeed 2 has order $q-1$ modulo $q$, and $v_q(2^{q-1}-1)=1$ in both cases. Binomial expansion raises this valuation by one under each $q$-th power and leaves it unchanged under powers prime to $q$. This proves the period formula.

## 2. Which restriction has a spectrum?

[P] Let $E_j$ average over balls modulo $q^j$, $D_j=E_j-E_{j-1}$ for $j\ge1$, and $V_j=\operatorname{ran}D_j$. Constants form $V_0$. The dual group is $\mathbb Z[1/q]/\mathbb Z$. For $\xi=r/q^j$ write $\chi_\xi(x)=\exp(2\pi i r(x\bmod q^j)/q^j)$. Thus the argument $2^{-g}$ in a character always means the modular inverse. For nonzero $\xi$, let $\ell(\xi)$ be its exact conductor exponent, and put $|\xi|_q=q^{\ell(\xi)}$, $|0|_q=0$. Direct evaluation gives
$$
 U\chi_\xi=\psi(\xi)\chi_{q\xi},\quad
 \psi(\xi)=\sum_{g\ge1}w_g\chi_\xi(a_g),\quad
 P_n(\xi)=\prod_{j=0}^{n-1}\psi(q^j\xi)=\mathbb E\chi_\xi(Y_n).           \tag{2}
$$
In particular $UE_{j+1}=E_j U$ by Haar change of variables, and $UV_j\subset V_{j-1}$. Although each character reaches the root, the time to do so is unbounded.

[P] The space orthogonal to constants for Haar is **not invariant**. For example $1_{q\mathbb Z_q}-1/q$ is centered and maps to $-1/q$. We use $T$ for the quotient by constants, represented on the Haar-centered space by $(I-E_0)U$, so $T^n=(I-E_0)U^n$ there. Restricting the input alone gives a norm, not powers of an endomorphism. Where $\nu$ is a bounded functional, its kernel is an invariant complement isomorphic to the quotient. It need not be available on every space. The adjoint **does** preserve Haar-centered densities since $U1=1$, and its centered Hilbert norm equals the norm of the compression.

## 3. Exact Haar norms, including the missing row

[P] Define $B_0=1$ and $B_n=\int W_n^2\,dm=q^n\sum_b d_n(b)^2$. Disjoint row supports in the Fourier basis give
$$
 \|U^n f\|_2^2=\sum_{\eta}\left|\sum_{q^n\xi=\eta}P_n(\xi)\widehat f(\xi)\right|^2,\qquad
 R_n(\eta)=\sum_{q^n\xi=\eta}|P_n(\xi)|^2.                             \tag{3}
$$
Each row norm is attained individually by its conjugate weights when nonzero. For a lift $\theta$ of $\eta$, summing over its $q^n$ translates and using orthogonality yields
$$
 R_n(\eta)=q^n\sum_b
 \left|\mathbb E[1_{Y_n\equiv b\ (q^n)}\chi_\theta(Y_n)]\right|^2
 \ \le B_n=R_n(0).
$$
Removing the input constant leaves $B_n-1=\|W_n-1\|_2^2$ in row zero.

[P] The supremum of the **nonzero** rows is $B_n$, even if one discards any fixed finite set of levels. Take $\theta_j=2^j/q^{2j+n}$, $\eta_j=q^n\theta_j$. For each fixed dyadic rational $y$, $\chi_{\theta_j}(y)\to1$ since the numerator eventually clears its denominator and $2^j/q^{2j+n}\to0$ in the real metric. Bounded convergence suffices. Indeed a nonzero row cannot attain equality. Two single digits with exponents differing by $T=(q-1)q^{n-1}$ differ by an element of valuation exactly $n$. Keeping the other digits fixed gives distinct phases within one residue for every lift of a nonzero row. Thus for $n\ge1$
$$
 \boxed{\ \|T^n\|_2^2=\|U^n\|_2^2
 =\|U^n:\ker E_0\to L^2\|^2=B_n.\ }                                  \tag{4}
$$
This establishes both the variance identity and its strict shortfall of one as a norm-square prediction.

[P] More generally, for $1\le a\le\infty$, $b=a/(a-1)$ with the usual endpoint conventions, set
$$
 N_{n,a}=q^{n/a}\|d_n\|_{\ell^b}.
$$
Then $\|U^n\|_{L^a}=\|T^n\|_{L^a/\mathbb C}=N_{n,a}$. In residue $c$, condition on $Y_n=c+q^n H$. Acting on $f_c(x)=f(c+q^n x)$ gives a mixture of translations by $H$. Apply the triangle inequality followed by finite-dimensional Hölder to the norms of the $f_c$. Functions constant on these residues give equality. For the quotient multiply such an extremizer by $\chi_{\theta_j}$ above. The output is $\chi_{\eta_j}$ times a scalar tending to $N_{n,a}$ for unit input. The distance of a nontrivial character from constants is 1 by averaging the possible rotated constants and convexity. These inputs and outputs occupy single, arbitrarily high, detail levels.

## 4. The radius as a computable real, with a uniform truncation theorem

[P] **Theorem 137.1.** For every $0<p<1$ the exact radii on the Haar spaces are
$$
 \rho_a=\inf_{n\ge1}N_{n,a}^{1/n}\ge1,\qquad
 \rho=\rho_2=\inf_{n\ge1} B_n^{1/(2n)}.
                                                                         \tag{5}
$$
Here is a two-sided evaluation independently of infinite operator norms. For integer $L\ge1$ let $A_L$ be the **unnormalized** atomic law $\sum_{g=1}^L w_g\delta_{2^{L-g}}$ on integers. Let $c_{n,L}$ be its $n$-digit convolution with successive dilations $1,q,\ldots,q^{n-1}$, retaining exact sums in $\mathbb Z$. Write $J_{n,L,a}=q^{n/a}\|c_{n,L}\|_{\ell^b}$. Then
$$
 \boxed{\ J_{n,L,a}^{1/n}\ \le\ \rho_a\ \le\
 2^{L/(an)}(1+h^L/p)J_{n,L,a}^{1/n}.\ }                               \tag{6}
$$
One may take $L=\lceil\sqrt n\rceil$. In particular the supremum of the lower endpoints over $n,L$ equals (5), with explicit finite accuracy, including for the two endpoints of the $L^a$ scale.

[P] **Proof.** Submultiplicativity follows from the norm identity. The infimum is the limit by division into blocks and the bound below by 1 follows from total mass. For the lower bound concatenate $k$ independent length $n$ blocks. Before identifying sums, the product law has norm $\|c_{n,L}\|_b^k$. Combining nonnegative masses, reducing modulo $q^{nk}$ and restoring the missing words cannot decrease it. Multiplication by $2^L$ permutes residues. Take $nk$-th roots and let $k\to\infty$.

[P] For the upper bound fix all digit laws but one, and write $v$ for the convolution of the rest on the residue group. The omitted tail contributes at most $h^L\|v\|_b$, while the retained part has norm at least $p\|v\|_b$ from its first atom. Removing tails one at a time costs at most $(1+h^L/p)^n$. The range of the truncated integer sums has width below $2^L q^n$, so at most $2^L$ entries merge in each residue. The norm cost is at most $2^{L/a}$ by Hölder. This proves (6).

[P] **Finite matrix form for $L^2$.** On the integers $|c|\le H=\lfloor(2^{L-1}-1)/(q-1)\rfloor$, put
$$
 K_L(c,c')=q\sum_{\substack{1\le i,j\le L\\c+2^{L-i}-2^{L-j}=qc'}}w_iw_j .
                                                                         \tag{7}
$$
The matrix has rational-function entries. With $r(K)$ the largest eigenvalue modulus,
$$
 \boxed{\ \rho=\sup_L\sqrt{r(K_L)},\qquad
 \max(1,\sqrt{r(K_L)})\le\rho\le(1+h^L/p)\sqrt{r(K_L)}.\ }                \tag{8}
$$
Starting with carry zero and ending at zero tests equality of the integer sums. The interval is invariant under every integral transition by $(H+2^{L-1}-1)/q<H+1$, or directly by the real bound before flooring. The entry $(K_L^n)_{0,0}=J_{n,L,2}^2$. Any other entry counts pairs of sums at a prescribed difference $q^n c'-c$, and is bounded by the zero-difference entry by Cauchy–Schwarz. Conversely this difference ensures the intermediate divisions are integral by successive reduction modulo $q$. Thus the largest row sum lies between $J^2$ and $(2H+1)J^2$. Finite matrix powers have root limit $r(K_L)$ by triangularization, giving (8) from (6).

[P] In particular these formulas specify the radius to arbitrary relative precision for all parameters, without any elementary piecewise formula. For example $\rho=1$ iff every matrix in (7) has radius at most 1. This is also a sharp spectral-gap test for the Sobolev spaces below.

[P] **Endpoints of the parameter range.** Formula (8) converges uniformly for $p$ on any closed subinterval of $(0,1)$ since the relative error tends uniformly to zero and $\rho\le\sqrt q$. Each finite matrix radius is continuous by continuity of polynomial roots, so $\rho$ is continuous. As $p\downarrow0$, at each fixed precision the period formula converges to uniform measure on units. Adding the independent higher terms in (1) preserves that uniform law because translations by multiples of $q$ permute the units. Hence for fixed $n$, $B_n\to q/(q-1)$. Taking (5) first at fixed $n$ and then letting $n\to\infty$ proves $\rho\to1$. As $p\uparrow1$, identical words give $\rho\to\sqrt q$ by the lower bound below.

[P] **The identical-word rate is not the radius.** Identical gap words alone give $\rho^2\ge qp/(2-p)$. For $q=3$, the two distinct words $(1,3),(3,2)$ both give $7/8$. Keeping both orientations of this extra coincidence in the two-digit lower bound gives
$$
 \rho^4\ge 9\left((p/(2-p))^2+2p^4h^5\right).
$$
At fairness this is $265/256>1$. Consequently $\|T^n\|_2\ge(265/256)^{n/4}$ for **every** $n$. Thus the identical-word rate $qp/(2-p)$, which at $q=3$ is the collision rate $r_2$ of Dossier #15, does not give $\rho^2$. At fairness it equals 1 while $\rho^4\ge265/256$, and at $p=49/100$ it is below 1 while the table below gives $\rho\ge1.027733$.

[P] (Stage 2, `M1`.) The coincidence $7/8$ is the first member of the shifted family $(a,a+2)\sim(a+2,a+1)$, $a\ge1$, with common value $7\cdot2^{-a-2}$. [C] Among two-digit words with both gaps at most 60 these are the only coincidences. [P] Summing the whole family gives $\rho^4\ge9\left((p/(2-p))^2+2p^4h^5/(1-h^4)\right)$, which equals $83/80$ at fairness. Either bound suffices for every conclusion here, and both lie far below the carry certificate.

[P] No Haar $L^a$ quotient has a radius below 1. One-step boundedness always holds, with norm at most $q^{1/a}$.

[C] **Rational enclosures from (7).** The entries below bound $10^6\rho$, with the right endpoint strict.

| $q$ | $p$ | lower | upper |
|---:|---:|---:|---:|
|3|1/3|1000000|1038310|
|3|9/20|1000000|1019246|
|3|49/100|1027733|1035158|
|3|1/2|1036971|1042161|
|3|2/3|1230563|1230595|
|5|1/2|1292317|1294842|

[P] The certification uses $L=10,\ v=K_L^{47}e_0$, comparing $K_Lv$ to $v$ componentwise. The support is checked stable, zeros included. The minimum and maximum ratios on the support bracket $r(K_L)$ by iteration and the $(0,0)$ limit above. Symmetry folds $c$ to $|c|$. Integer square roots and (8) complete the enclosure. The certificate is sound as stated: $Kv\le\mu v$ with $v>0$ on a stable support $S$ forces $K$ to map $S$-supported vectors into $S$, and all entries of $K_L^n$ are dominated by the $(0,0)$ entry. [C] (Stage 2.) An independent exact certificate with $L=12$ and $v=K_{12}^{141}e_0$ sharpens the fair $q=3$ entry to $1.036988\le\rho<1.037502$. [C] Independently, at fairness $B_1,B_2,B_3=5/3,15/7,175725/67963$ for $q=3$. [H] The table alone does not decide equality with 1 at $p=1/3$ or $9/20$. No assertion of a single phase boundary is needed in (8).


## 5. The complex disks and their eigenvectors

[P] **Theorem 137.2.** Use the full Hölder space with seminorm $[f]_\gamma=\sup_{x\ne y}|f(x)-f(y)|/|x-y|_q^\gamma$ for any $\gamma>0$, and the Hilbert scale with weights $(1+|\xi|_q)^{2s}$ on squared coefficients, completed from finite Fourier sums. For negative $s$ the operator is extended from those sums. With $\overline{\mathbb D}_r=\{|z|\le r\}$,
$$
\begin{array}{c|c|c}
 X & \sigma(T) & \sigma(U)\\ \hline
 L^a(m),\ 1\le a\le\infty & \overline{\mathbb D}_{\rho_a} & \{1\}\cup\overline{\mathbb D}_{\rho_a}\\
 H^s,\ s\in\mathbb R & \overline{\mathbb D}_{q^{-s}\rho} & \{1\}\cup\overline{\mathbb D}_{q^{-s}\rho}\\
 C^\gamma & \overline{\mathbb D}_{q^{-\gamma}} & \{1\}\cup\overline{\mathbb D}_{q^{-\gamma}}
\end{array}                                                            \tag{9}
$$
In particular the Sobolev quotient has a gap precisely for $s>\log_q\rho$. Fairness gives a **positive** threshold. Positive smoothness by itself is insufficient.

[P] **Proof of the radii.** For $\ell(\eta)=m\ge1$ the squared Sobolev row norm is
$$
 \left(\frac{1+q^m}{1+q^{m+n}}\right)^{2s} R_n(\eta).                    \tag{10}
$$
Taking high rows and using (4) puts the quotient norm between $q^{-sn}\sqrt{B_n}$ and $(1+1/q)^{|s|}q^{-sn}\sqrt{B_n}$. For $s\le0$ the norm equals $q^{-sn}\sqrt{B_n}$ exactly, since $(1+q^m)/(1+q^{m+n})\ge q^{-n}$ for every row (Stage 2, `M4`). The one-step constant row is finite, so the full operator is bounded as well. On the Hölder quotient use $[\,\cdot\,]_\gamma$ as norm. Coupling the same digits gives the upper bound $q^{-n\gamma}$. For a primitive character of conductor exponent $j$, points at distance $q^{-(j-i)}$ give a maximal chord of length $2\cos(\pi/(2q^i))$ among the $q^i$-th roots. Thus its seminorm is
$$
 q^{(j-1)\gamma}\max_{1\le i\le j}2\cos(\pi/(2q^i))q^{-(i-1)\gamma}.
$$
The maximizing factor stabilizes as $j\to\infty$. Apply (2) to the high characters $\theta_j$ of §3. Their weights tend to one for fixed $n$, so the upper bound is exact. The $L^a$ result is §3.

[P] **Why there are no holes.** On a single detail at level $m+n$, iterating the quotient gives a finite descending chain, ending at zero. If $\lambda\ne0$ belongs to the resolvent, its inverse $(\lambda-T)^{-1}$ must act on that vector by the terminating geometric series. Projecting to level $m$ isolates $\lambda^{-n-1}T^n$. The projections have norm at most 2 on the Haar spaces and Hölder seminorm by translation averaging, and at most 1 on the Hilbert scale. The single-level tests just proved attain the radius in the root limit. Thus no nonzero point strictly inside the disk is in the resolvent. Zero has a kernel and the resolvent is open by a geometric series. Outside the disk the inverse series converges by the norm bounds. Splitting off constants gives a triangular block with scalar 1, proving (9).

[P] For clarity, if the input-only norm is used on $H^s$, its square is the larger of the supremum in (10) and
$$
 \sum_{j=1}^n(1+q^j)^{-2s}(B_j-B_{j-1}).
$$
Indeed the root coefficients of primitive level $j$ stop changing once $n\ge j$. The root-limit of the norm is $\max(1,q^{-s}\rho)$, since the first term in this sum is positive and the rest are bounded by the corresponding geometric rates with arbitrarily small slack. There is no invariant Haar restriction whose radius could be read from this last formula.

[P] **Point spectrum in the interior.** Every $|\lambda|<q^{-\gamma}$ is a nonconstant eigenvalue on $C^\gamma$. To see it for $\lambda\ne0$, take $r=2^L$, $\xi_j=r/q^j$, with $1-2h^L>q^\gamma|\lambda|$. For $g\le L$ the argument of the character is the ordinary integer $2^{L-g}$ divided by $q^j$. Hence
$$
 \liminf_{j\to\infty}|\psi(\xi_j)|\ge 1-2h^L.
$$
Start the ray at its last zero weight if there is one, and otherwise at level 1. Set its initial coefficient to 1, and $c_{j+1}=\lambda c_j/\psi(\xi_{j+1})$. The coefficients decay geometrically strictly faster than $q^{-\gamma j}$. This gives convergence in Hölder norm. At a zero weight there is no leak to the parent. For a start at level 1 add the constant $c_1\psi(\xi_1)/(\lambda-1)$ when needed. At zero use a function supported on $q\mathbb Z_q$. In particular finite termination on basis vectors does not imply quasinilpotence.

[P] Every point strictly inside the Sobolev quotient disk is also an eigenvalue there. For $q^s|\lambda|<1$ use the preceding ray with the decay condition $1-2h^L>q^s|\lambda|$, interpreting the series in $H^s$. Otherwise choose $1<t<\rho$ with $t>q^s|\lambda|$. Take arbitrarily large record indices $n$ of $B_n/t^{2n}$. A unit vector $u_n\in V_n$ can be chosen with $U^nu_n=\sqrt{B_n-B_{n-1}}=:b_n$, by the root row. Here $b_n\ge\sqrt{1-t^{-2}}\sqrt{B_n}$. Put $v_j^{(n)}=U^{n-j}u_n/b_n,\ 1\le j\le n$. Their Haar norms are at most $t^{-j}/\sqrt{1-t^{-2}}$ by (4) and the record property. Finite-dimensional diagonal extraction gives $v_j\in V_j,\ Uv_1=1,\ Uv_{j+1}=v_j$. The series $\sum_{j\ge1}\lambda^{j-1}v_j$ is a nonzero quotient eigenvector. For $\lambda\ne1$ a constant correction again lifts it. For $\lambda=1$ when interior, take two chains with independent initial vectors and cancel the scalar leak. In the record construction restrict the root maximizing row separately to the two halves of primitive frequencies distinguished by a pair of opposite residue classes modulo $q$. More explicitly divide the nonzero classes into two complementary sets exchanged by negation, so each half has exactly half the squared norm at every $n$. Propagation to level 1 preserves those disjoint supports. In the ray construction use the opposite rays, whose zeros occur at the same levels. This proves the lift.

[P] The quotient interior point-spectrum result extends to $L^a$. For $|\lambda|<1$ the ray converges even uniformly. Otherwise take $|\lambda|<t<\rho_a$, and records of $N_{n,a}/t^n$. Choose a unit norm extremizer constant modulo $q^n$ for the constant output of $U^n$ as in §3. Subtract its $E_{n-1}$ average. The resulting detail has norm at most 2, and its constant output has magnitude at least $N_{n,a}-N_{n-1,a}\ge(1-1/t)N_{n,a}$. Normalize this output to 1, propagate down and extract a chain as before. Its level norms are at most $2t^{-j}/(1-1/t)$, so the series converges in $L^a$, also at the endpoints of the integrability scale. This assertion concerns quotient eigenvectors.

[P] **An exact endpoint criterion for the full Hölder norm.** To separate the spectrum from boundary point spectrum, put $b_{m,n}=\|U^n:V_{m+n}\to V_m\|_{\infty\to\infty}$ for $m\ge1$. The entire circle $|\lambda|=q^{-\gamma}$ consists of eigenvalues iff
$$
             \exists m\ge1\qquad \inf_{n\ge1} b_{m,n}>0.                \tag{11}
$$
Otherwise none is an eigenvalue. Each test is finite, using the digit law modulo $q^{m+n}$. Indeed $\sup_j q^{\gamma j}\|D_jf\|_\infty<\infty$ characterizes Hölder regularity, by averaging differences in one direction and summing the tail of the uniformly convergent details in the other. An eigenfunction has $U^n D_{m+n}f=\lambda^nD_m f$, proving necessity at any nonzero detail. Conversely take unit maximizers at level $m+n$ and propagate down by $U$. Extract as above to obtain a bounded chain $Uv_{j+1}=v_j$ with $v_m\ne0$, extended to lower levels by iteration. Sum the boundary series using the detail criterion and correct the constant. [H] No general simplification of (11) at fairness is claimed. The full spectrum in (9) is independent of that decision.

## 6. Primitive Fourier maxima

[P] Write $M_n=\max_{q\nmid r}\prod_{k=1}^n|\psi(r/q^k)|$, reducing $r$ modulo $q^n$. This sequence is nonincreasing. For all $0<p<1$,
$$
             M_n\longrightarrow0.
$$
At $p=1/2$ there is a positive constant $c_q$ with
$$
       M_n\ \ge\ c_q\,n^{-5\log_q 2}.                                  \tag{12}
$$
Thus none of superpolynomial decay, stretched exponential decay or exponential decay describes the fair maximum. These conclusions hold for both primes.

[P] **Upper limit.** If the limit were positive, a subsequence of maximizing units would converge in $\mathbb Z_q^\times$ to $\alpha$. Every finite initial product along $\alpha$ would be bounded below by the same positive number. This forces $|\psi(\alpha/q^k)|\to1$. In the identity $1-|\sum w_g z_g|^2=\sum_{g<j}w_gw_j|z_g-z_j|^2$ for unit phases, each fixed pair must then coalesce. For adjacent exponents this says the balanced representatives of $\alpha/2^{g+1}$ modulo $q^k$, divided by $q^k$, tend to zero. Consecutive representatives differ by a multiple of $q^k$ of size $o(q^k)$, hence eventually agree. Therefore $\alpha/2^{g+1}$ is an ordinary integer for every $g$, impossible for a unit. This also rules out a single Fourier ray at the Hölder boundary.

[P] **Lower limit on the decay rate.** At fairness, write $z=\chi_\xi(1/8)=e^{i\theta}$. Project the first three terms onto $z^4$, paying the entire remaining tail. The lower bound is
$$
 \tfrac14(1+\cos 2\theta)+\tfrac18(1+\cos 3\theta)\ \ge 1/32 .
$$
For $|\cos\theta|\ge1/4$ use the first term. Otherwise $|\cos3\theta|\le3|\cos\theta|<3/4$. Now use $r=2^L,\ L=\lceil\log_2(16n)\rceil$. For every $k$,
$$
 |1-\psi(r/q^k)|\le 2\pi\,2^L/q^k+2^{1-L}.
$$
After $k_0=\lceil\log_q(32\pi\,2^L)\rceil$ the sum of these errors up to $n$ is below $1/2$, so that part of the product is at least $1/2$. Pay $32^{-k_0}$ for the rest, proving (12). [H] The optimal power, or whether decay can be slower than every fixed power along a subsequence, is left open.

[C] **Exhaustive maxima.** Each pair $r,D$ records the only maximizers $\pm r$ and $D=\lfloor10^9M_n\rfloor$. An exact algebraic value is the product at that $r$ in (2), replacing each series by the period formula in §1. The integers below are certified outward comparisons, not a floating-point search.

| $n$ | $r$, base 3 | $D$, base 3 | $r$, base 5 | $D$, base 5 |
|---:|---:|---:|---:|---:|
|1|1|577350269|1|609338510|
|2|1|335872218|9|436702344|
|3|8|265121549|16|387529216|
|4|8|215987198|16|353478963|
|5|8|173763417|16|319246706|
|6|8|141466851|16|290173692|
|7|8|114026048|16|260931683|
|8|64|96166484|16|239231347|
|9|64|93720365|64|231546739|
|10|64|91558838|64|226219250|
|11|64|89282256|64|220493159|
|12|64|87358995| | |
|13|64|85159840| | |
|14|64|83201250| | |
|15|64|81210378| | |
|16|64|79541613| | |

[P] **Certificate proof.** On the doubling orbit at modulus $m=q^n$, $\psi(2\xi)=(\chi_\xi(1)+\psi(\xi))/2$. Half the orbit suffices by conjugation and §1. The index modulo the preceding half-period gives the product at the parent. The initial value at frequency 1 is obtained by starting 64 inverse doublings earlier with zero, costing $2^{-64}$. The code uses fixed scale $B=2^{60}$. Machin's identity $\pi/2=8\arctan(1/5)-2\arctan(1/239)$ follows by the tangent addition formula and the quadrant. Alternating partial sums of lengths 22 and 23 certify the integer floor after scaling.

[P] Quadrant reduction gives argument error below $2/B$ and absolute argument below $0.786$. Taylor terms through degrees 20 and 21 have omitted tails each below $1/B$ by the next term. Squaring the reduced fixed-point argument costs below $1/B$ at the represented input. In the term recurrence multiply by minus that square, then divide by $j(j-1)$ (or $j(j+1)$). A term error in units of $1/B$ propagates with factor at most $1/2$ and gains at most 3 units from the square and roundings, since the exact terms have modulus at most 1. Thus 6 units per term suffice. Summing and allowing for argument error costs under 80 units per component. Averaging the roots by the half recursion keeps component errors below 84 units. Squared modulus error is below $400/B$ by expansion. One product step costs less than $4096/B$ including previous-factor roundoff beyond its propagated error, since all exact squared factors are at most 1 and $n\le16$. Induction gives the reported $\pm4096n$ units. Signed products fit 128 bits, component sums fit 64 bits, and $4m+m/2<2^{31}$. The verifier separates the best and runner-up intervals and takes integer square roots. [C] The largest two scans checked $14,348,907$ and $19,531,250$ conjugate pairs respectively.


## 7. Non-Archimedean scalars and the determinant

[P] **Parameter convention.** For this section work over $\mathbb C_q$ with $|q|_q=q^{-1}$. A real parameter alone supplies no canonical scalar there. Use rational $0<p<1$, or a specified scalar with the stated convergence properties. The literal series defining $U$ acts on all continuous functions for $|h|_q<1$. This condition is necessary already on 1 for nonzero $p$, since terms of a convergent series must tend to zero. At $p=1/2$ every term on 1 has norm 1. In particular there is **no literal fair operator or Fredholm determinant** on any of the unital $\mathbb C_3$ spaces considered here (the Tate algebras $A_r$ and continuous functions). A complex-valued probability law cannot in general be integrated against $\mathbb C_q$-valued functions. The moments below are for a specified bounded $q$-adic distribution or its formal continuation.

[P] When $|h|_q<1$, $|p|_q=1$, every finite word has norm at most 1, and averaging has operator norm 1. The iterated digit distributions on residue classes are bounded, compatible and eventually constant at each fixed precision. Integration therefore extends by uniform approximation to a unique normalized invariant bounded functional. This justifies the stationary moments in this regime.

[P] **Theorem 137.3.** For $r\ge1$ put
$$
 A_r=\left\{\sum c_jx^j:\ |c_j|_q r^j\to0\right\},\qquad
 \|f\|_r=\max_j |c_j|_q r^j .
$$
For a literal convergent law on $A_r$, and also for the regularized fair law below on $r>1$, the operator is completely continuous with summable rank-one norm bounds. Its spectrum and Fredholm determinant are
$$
 \sigma(U)=\{0\}\cup\{q^j:j\ge0\},\qquad
 \det(1-zU)=\prod_{j\ge0}(1-q^jz)=(z;q)_\infty .                        \tag{13}
$$
Every nonzero spectral value is simple. The literal result also holds on each fixed-depth space of functions given by independent unit Tate series in the local coordinates $(x-b)/q^d$ of the $q^d$ disks. These are Banach stages of local analyticity. No single Banach spectrum is ascribed to their unspecified union.

[P] **Proof.** Put $b_j=\sum_g w_ga_g^j=p/(2^j-1+p)$, including $b_0=1$. The image of $x^k$ is $\sum_{i=0}^k\binom ki q^ib_{k-i}x^i$. The row extracting output coefficient $i$, followed by multiplication by $x^i$, has norm at most $q^{-i}\sup_l |b_l|_q r^{-l}$. The supremum is at most 1 for the literal law. Output truncation at degree $N-1$ gives a finite rank approximation with geometrically decaying error. On polynomials this truncation has triangular diagonal $1,q,\ldots,q^{N-1}$, where these entries are field elements. On the quotient by those polynomials the remaining block has norm tending to zero. Thus a nonzero $\lambda$ is decided by a sufficiently large triangular block, using a Neumann series on the quotient. Zero is in the spectrum since the identity in infinite dimension cannot be norm approximated by finite rank maps (use a unit vector, or a rescaling, in each kernel). The finite rank determinants converge uniformly on bounded $z$-disks to (13), giving the Fredholm determinant by finite rank approximation. This is complete continuity in the sense appropriate to the Serre determinant. Literal compactness of the unit-ball image in the topological sense would be false even on the constant line over $\mathbb C_q$, whose residue field is infinite.

[P] On the depth-$d$ disks a branch has local slope $q$ and integral translation in the target local coordinate. The same output truncation works with $q^d$ rows per degree. The invariant space of local polynomials of degree below $N$ maps after $d$ steps into global polynomials of that degree. Indeed $q^d x+Y_d$ has a disk label independent of $x$, and its local coordinate is $x$ plus an integral constant. The extra quotient is nilpotent, so contributes only zeros to the spectrum and 1 to the determinant. This proves the claim at every fixed depth.

[P] **Fair analytic regularization.** Prescribe $b_j=1/(2^{j+1}-1)$ by the rational formula, without asserting convergence of the original series. By the order computation in §1, $v_q(2^{j+1}-1)$ is 0 unless $(q-1)\mid(j+1)$, in which case it is $1+v_q((j+1)/(q-1))$. Hence $|b_j|_q\le q(j+1)$ and the row proof applies for $r>1$. On $A_1$ the constant terms $b_{(q-1)q^t-1}$ are unbounded, ruling out a bounded extension with those polynomial values. Grouping the fair weights by residue at level $n$ likewise gives masses $2^{T-g}/(2^T-1)$ on the distinct units, of $q$-adic norm $q^n$. These cannot be a bounded measure on continuous functions.

## 8. Explicit Appell polynomials and moments

[P] Use $M(t)=\sum m_k t^k/k!$, $B(t)=\sum b_k t^k/k!$, $m_0=b_0=1$. All identities below hold formally in $\mathbb Q(p)$, with $q$ fixed. They specialize to the literal invariant moments where defined. Independence, or just the triangular matrix, gives
$$
 M(t)=B(t)M(qt),\qquad
 m_k=\frac{\sum_{j<k}\binom kj q^j m_j b_{k-j}}{1-q^k}\quad(k\ge1).
                                                                         \tag{14}
$$
In the convergent $q$-adic coefficient topology $M(t)=\prod_{j\ge0}B(q^jt)$, including at the formal fair specialization interpreted coefficientwise in $\mathbb C_q$. Define
$$
 \sum_{k\ge0}P_{k,p}(x)\frac{t^k}{k!}=\frac{\exp(xt)}{M(t)},\qquad
 x^k=\sum_{j=0}^k\binom kj m_{k-j}P_{j,p}(x).                            \tag{15}
$$
Applying $U$ to the numerator multiplies by $B(t)$ and replaces $x$ by $qx$. Equation (14) now replaces $t$ by $qt$ throughout the quotient. This proves $UP_{k,p}=q^kP_{k,p}$. These are the unique monic eigenpolynomials by the distinct diagonal. In particular $P_0=1,\ P_1=x-m_1,\ P_2=x^2-2m_1x+2m_1^2-m_2$.

[P] **Eight rational expressions for $q=3$.** To keep the factorizations visible define the following eight rational abbreviations for $1\le j\le8$, containing no moment variables:
$$
 c_j=\frac{1}{1-3^j}
 \sum_{u=1}^j\frac{(-1)^{u-1}}{u}
 \sum_{\substack{e_1+\cdots+e_u=j\\e_i\ge1}}
 \prod_{i=1}^u\frac{p}{e_i!(2^{e_i}-1+p)} .
$$
They are exactly the coefficients of $\log M(t)$, by taking formal logarithms of (14). In particular $m_1=-p/(2(1+p))$. Expanding $\exp(\sum c_j t^j)$ gives the following closed forms, with each row to be multiplied by $k!$.

| $k$ | [P] $m_k/k!$ |
|---:|---|
|1| $c_1$ |
|2| $c_2+c_1^2/2$ |
|3| $c_3+c_2c_1+c_1^3/6$ |
|4| $c_4+c_3c_1+c_2^2/2+c_2c_1^2/2+c_1^4/24$ |
|5| $c_5+c_4c_1+c_3c_2+c_3c_1^2/2+c_2^2c_1/2+c_2c_1^3/6+c_1^5/120$ |
|6| $c_6+c_5c_1+c_4c_2+c_4c_1^2/2+c_3^2/2+c_3c_2c_1+c_3c_1^3/6+c_2^3/6+c_2^2c_1^2/4+c_2c_1^4/24+c_1^6/720$ |
|7| $c_7+c_6c_1+c_5c_2+c_5c_1^2/2+c_4c_3+c_4c_2c_1+c_4c_1^3/6+c_3^2c_1/2+c_3c_2^2/2+c_3c_2c_1^2/2+c_3c_1^4/24+c_2^3c_1/6+c_2^2c_1^3/12+c_2c_1^5/120+c_1^7/5040$ |
|8| $c_8+c_7c_1+c_6c_2+c_6c_1^2/2+c_5c_3+c_5c_2c_1+c_5c_1^3/6+c_4^2/2+c_4c_3c_1+c_4c_2^2/2+c_4c_2c_1^2/2+c_4c_1^4/24+c_3^2c_2/2+c_3^2c_1^2/4+c_3c_2^2c_1/2+c_3c_2c_1^3/6+c_3c_1^5/120+c_2^4/24+c_2^3c_1^2/12+c_2^2c_1^4/48+c_2c_1^6/720+c_1^8/40320$ |

[P] For the literal law $b_j$ is integral and $1-q^k$ is a unit, so all $m_k$ and all coefficients in (15) are integral by induction. Indeed $m_k\equiv b_k\equiv 2^{-k}$ modulo the maximal ideal. At fairness and $q=3$ the regularized moments instead satisfy
$$
 v_3(m_k) =
 \begin{cases}
 -1-v_3(k+1)& k\text{ odd},\\
 -1& k\text{ even},\ k\ge2 .
 \end{cases}                                                          \tag{16}
$$
For the proof $m_1=-1/6$. Inductively the terms in (14) with $2\le j<k$ have valuation at least
$$
 j+v_3(m_j)-1-v_3(j),
$$
because $\binom kj=(k-j+1)\binom{k}{j-1}/j$ and $v_3(b_{k-j})\ge-1-v_3(k-j+1)$. The lower bound is nonnegative for even $j\ge2$, and for odd $j\ge3$ use $v_3(j(j+1))\le j-2$ (direct at 3, and $3^{j-1}>j+1$ thereafter, with only one consecutive factor divisible by 3). For odd $k$, the $j=0$ term alone has negative valuation, as $b_{k-1}$ is a unit and $3m_1$ is a unit. For even $k$, only $j=1$ has negative valuation, exactly $v_3(k)-1-v_3(k)=-1$. The denominator is a unit. This proves (16) and gives at most linear norm growth with unbounded subsequences.

[C] **Formal fair values.** Two coefficient recursions and the polynomial eigenrelations were checked through degree eight at each of four rational parameters and both primes. The independent direct recursion verifies (16) through degree 48.

| $k$ | $m_k(1/2)$ for the regularization | $v_3$ |
|---:|---:|---:|
|1| $-1/6$ |−1|
|2| $1/42$ |−1|
|3| $-1/390$ |−1|
|4| $719/5924100$ |−1|
|5| $15751/860179320$ |−2|
|6| $-50958679/23195882269560$ |−1|
|7| $-306735635159/307859063179067400$ |−1|
|8| $10629344294980949/48767954198196066834000$ |−1|


## 9. Continuous functions over the local coefficient field

[P] **Theorem 137.4.** For the literal law $|h|_q<1$ on $C(\mathbb Z_q,\mathbb C_q)$ with supremum norm,
$$
      \sigma(U)=\{1\}\cup\{\lambda:|\lambda|_q<1\},
$$
and every spectral value is an eigenvalue. The operator is neither completely continuous nor compact. In particular there is no extra continuous spectrum in the injective dense-range sense. The open ball here is also closed in the ultrametric topology.

[P] **Proof.** On the invariant kernel of the stationary functional $U^n f\to0$ uniformly, by the exact loss of dependence for locally constant functions and norm-one approximation. For $|\lambda|_q=1$, the inverse series $\sum_{j\ge0}\lambda^{-j-1}U^j f$ on this kernel converges for each $f$ since terms tend to zero, with norm bound 1. For larger norm use the usual operator series. Split off constants.

[P] The isometry $Jv$ given by $Jv(qx+a_1)=v(x)$ and zero off that ball satisfies $UJ=pI+E,\ \|E\|\le|h|_q<1$. Thus $R=J(UJ)^{-1}$ is a norm-one right inverse. For nonzero $v$ supported on $q\mathbb Z_q$, $Uv=0$, and $\sum_{j\ge0}\lambda^j R^jv$ gives a nonzero eigenfunction for $|\lambda|_q<1$, since its first term dominates. The identity $UR=I$ precludes complete continuity. The proof is basis independent and so applies in Mahler coordinates. The distinction from (13) is the loss of analytic norm control. All these results use matching prime and coefficient field, including $(5,\mathbb C_5)$. If one instead keeps $\mathbb Z_3,\mathbb C_3$ and changes only the slope to 5, the first composition is an invertible isometry on the unit Tate algebra and continuous space. A strictly smaller tail preserves invertibility for the convergent law. There is no compactness argument in that setting.

# II. Bijective Collatz and minimal prime swaps

[P] For reference, throughout Part II the distinguished orientation and its inverse are given on the full integers by
$$
\begin{array}{lll}
 f(2k)=3k,& f(4k+1)=3k+1,& f(4k+3)=3k+2,\\
 f^{-1}(3k)=2k,& f^{-1}(3k+1)=4k+1,& f^{-1}(3k+2)=4k+3 .
\end{array}
$$
These are inverse by direct substitution on the disjoint covering classes. Each sends nonnegative inputs to nonnegative outputs and fixes zero.

## 10. Classification and continuity

[P] Use distinct primes $P,Q$ to avoid confusion with the gap parameter. A minimal swap here has exactly $Q$ source balls $r_i+m_i\mathbb Z,\ m_i=P^{a_i},\ 0\le r_i<m_i$, partitioning the integers. The images are the $Q$ different classes $s_i\bmod Q,\ 0\le s_i<Q$. Every affine bijection on each class is exactly
$$
 F(r_i+m_i t)=s_i+Q(\epsilon_i t+b_i),\qquad
 \epsilon_i=\pm1,\quad b_i\in\mathbb Z.                                \tag{17}
$$
Indeed an affine bijection of the class indices $\mathbb Z$ has integral intercept and slope a unit of $\mathbb Z$. The normalized permutations preserving $\mathbb N_0$ bijectively are exactly $\epsilon_i=1,\ b_i=0$, because each nonnegative index set must map onto itself. Positivity on $\mathbb N_{>0}$ bijectively in that normalization requires $F(0)=0$. Slopes or arbitrary offsets cannot be enumerated by merely permuting a fixed list of small numerators.

[P] The source classes are precisely the leaves of a finite full $P$-ary tree, reading least significant digits first. Disjointness prohibits a prefix of another leaf. Coverage forces every nonleaf to have all children, as a missing cylinder contains an integer. Conversely these conditions give a partition. Each split adds $P-1$ leaves, so $Q\equiv1\bmod(P-1)$ is necessary and sufficient. The tree counts for $(2,3),(2,5),(3,5)$ are $2,14,3$. For binary trees the counts for $j$ leaves start at $C_1=1$ and obey $C_j=\sum_{i=1}^{j-1}C_i C_{j-i}$ by the first split. For ternary five leaves just one of the three children splits.

[P] For $(2,3)$ one parity class is unsplit and the opposite parity splits modulo 4. Thus there are $2\cdot3!=12$ normalized maps, 96 choices before free translations when signs are included, and the whole integer family has the three independent shifts in (17). An odd map must fix 0. If the unsplit class is odd, all its images must be in class 0 modulo 3 by negation, as must the separate leaf containing 0, impossible. Otherwise the even branch is $\epsilon\,3n/2$, and oddness pairs the two odd branches by
$$
 F(4t+1)=3\delta t+c,\qquad F(4t+3)=3\delta(t+1)-c,\quad
 \delta=\pm1,\quad 3\nmid c .
$$
Conversely these conditions suffice. In the normalized family exactly $\epsilon=\delta=1,c\in\{1,2\}$ work. This proves $f(-n)=-f(n)$ for the given map. Swapping the two odd targets gives $c_1=2,c_3=1$ in the index formulas, hence numerators $3n+5,3n-5$, respectively. The naive reversed signs with magnitude 1 do not even give integers there.

[P] The forward map extends continuously to $\mathbb Z_P$, locally affinely on clopen leaves. Each leaf maps bijectively onto $\mathbb Z_P$ because $Q$ is a unit, and the forward map preserves $P$-adic Haar, with degree $Q$. Its inverse extends similarly on $\mathbb Z_Q$, preserving $Q$-adic Haar. The forward map has no continuous extension to $\mathbb Z_\ell$ for any prime $\ell\ne P$. Every source progression is dense there, and the extended affine formulas would all have to agree, which their distinct slopes or intercepts preclude. For the inverse interchange $P,Q$. On
$$
                       Z=\mathbb Z_P\times\mathbb Z_Q
$$
use the $P$-coordinate to choose the forward branch and the $Q$-coordinate to choose the inverse branch. Algebraic inversion on each pair of clopen pieces gives a homeomorphism, also on $\widehat{\mathbb Z}$ by using the same formulas on all remaining unit coordinates. For $f$, $Z=\mathbb Z_6$ by CRT. There is genuine $Q$-adic contraction **along a specified branch** and $P$-adic expansion there. There is no isolated forward function of the $Q$-coordinate.

[R: S. R. Garcia and S. J. Miller, *100 Years of Math Milestones: The Pi Mu Epsilon Centennial Collection*, AMS (2019), chapter 1932, Centennial Problem 1932 proposed by J. Lagarias, p. 103 ([publisher page](https://bookstore.ams.org/mbk-121))] The historical orientation $G(3n)=2n,\ G(3n+1)=4n+1,\ G(3n+2)=4n+3$ is $f^{-1}$ in this paper. [R: J. L. Simons, [*Cycles and divergent trajectories for a class of permutation sequences*, §1.1](https://arxiv.org/pdf/2205.10582#page=1)] Simons lists exactly the cycles $(0),(1),(2,3)$, $(4,\ldots,5)$, $(44,\ldots,59)$ found in §16, and gives computational evidence, without proof, that 8 is the minimum of a divergent trajectory (Stage 2, `E2`). [P] Reversing time preserves periods and exchanges the drift formulas below.

## 11. The full shift, all invariant laws and both drifts

[P] **Theorem 138.1.** The two-coordinate homeomorphism is topologically conjugate to the full bilateral shift on $Q$ symbols. At time zero let $i_j$ be the forward branch of $F^j$, for every $j\in\mathbb Z$. A future word $i_0,\ldots,i_{k-1}$ specifies a unique $P$-ball of modulus $\prod m_{i_j}$ by the successive inverse affine maps on $\mathbb Z_P$. A past word $i_{-k},\ldots,i_{-1}$ independently specifies a unique $Q$-ball of modulus $Q^k$ by successive forward maps on $\mathbb Z_Q$. Both nested diameters shrink to zero. Thus every bilateral word occurs once, and the cylinder description proves continuity in both directions and intertwining. The one-sided future already codes the entire $P$-coordinate. This gives the precise sense in which a one-sided coding loses information.

[P] All invariant probabilities on $Z$ are therefore the images of stationary symbol processes. Explicitly one can choose any nonnegative word probabilities $u(w)$ with $u(\varnothing)=1$ and $\sum_i u(iw)=u(w)=\sum_i u(wi)$. Assign these masses to translated cylinders. Consistency gives a probability, since finite disjoint cylinder decompositions agree by refinement and compactness reduces a clopen countable cover to a finite subcover. The coding transports it to $Z$. This includes periodic atoms, arbitrary stationary Markov laws and Bernoulli products. If the one-symbol marginal is $v$, the mean log absolute slope is $\sum v_i\log(Q/m_i)$ with its negative for inverse time under the **same** invariant law. Every value in the convex hull of the log slopes occurs. This is a cocycle statistic, not a real size on $Z$.

[P] For product Haar the independent future symbols have probabilities $\alpha_i=1/m_i$, and the independent past symbols have probabilities $\beta_i=1/Q$. This follows by taking the measures of the specified balls. The two halves are independent. Under $F^k$ exactly $k$ future symbols move to the past. Forward and backward pushforwards converge on all cylinders to the two invariant Bernoulli laws of parameters $\alpha$ and $\beta$, respectively. These are the unique invariant laws with Haar $P$-marginal and Haar $Q$-marginal respectively, since stationarity determines every interval from a future or past interval. The parameters differ because distinct primes give $m_i\ne Q$. Product Haar is nonsingular but not invariant. Its one-step image gives $Q$-residue **masses** $\alpha_i$ and **densities** $Q\alpha_i$. For $f$ the masses are $1/2,1/4,1/4$, the densities $3/2,3/4,3/4$. These refer to the joint extension, not to a ternary residue of an abstract binary integer.

[P] The product law and every invariant probability are mutually singular. Under product Haar the empirical frequencies in positive and negative time tend to distinct vectors almost surely. For either iid half, the variance of a count of length $j^2$ is at most $j^2$. Chebyshev and summability along squares, then interpolation, prove the assertion. Under any stationary law the event of these specified unequal limits is invariant. If it had positive mass, conditioning on it would give a stationary law with different forward and backward limiting expected frequencies, contradicting bounded convergence. This proves singularity without any ergodicity assumption.

[P] **Integer drift.** For a permutation $F$ of the positive integers, or of $\mathbb N_0$, and $k\in\mathbb Z\setminus\{0\}$, write
$$
 \Delta_k(F)=\lim_{X\to\infty}\frac1X\sum_{n=1}^X\log\frac{F^k(n)}{n},\qquad \Delta_k(F^{-1})=\Delta_{-k}(F),
$$
when the limit exists (Stage 2, `M2`). For any permutation of the positive integers, the $X$ distinct positive images have product at least $X!$. Thus the average log ratio is nonnegative for every $X$ and every signed iterate. The comparison is with $\log(X!)$, not an exact Stirling approximation. For normalized maps fixing 0 one has the stronger exact identities
$$
 \boxed{\ \Delta_k(F)=kD(\alpha\Vert\beta),\qquad
         \Delta_k(F^{-1})=kD(\beta\Vert\alpha),\quad
 D(u\Vert v)=\sum_i u_i\log(u_i/v_i).\ }                               \tag{18}
$$
Indeed a fixed word gives an affine function with slope $\prod Q/m_i$ on its source progression. Its log ratio differs from the log slope by $O_w(1/n)$ for large $n$. Summed over $n\le X$ these errors cost $O_w(\log X/X)$ in the average, finite initial exceptions cost $O_w(1/X)$, and the source densities are the product $\alpha$-law. Inverse progressions have product $\beta$-law and reciprocal slopes. Summing proves (18). Strict positivity follows from $\log t\le t-1$, with equality only if the laws coincide. For maps moving 0 use $\log((1+F^k(n))/(1+n))$ in the normalized nonnegative case, or $1+|\,\cdot\,|$ on signed images. The fixed-word proof still applies. These limits take $X\to\infty$ first.

[P] For $f$, with $A=\log(9/8),\ B=\log(32/27)$, the complete table is below. Under the forward stationary law the mean forward log slope is $A/2$, under the backward stationary law it is $-B/3$. A stationary law with even-branch frequency $2-\log_2 3$ has zero mean.

| $k$ |1|2|3|4|5|6|7|8|9|10|11|12|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\Delta_k(f)/A$ |1/2|1|3/2|2|5/2|3|7/2|4|9/2|5|11/2|6|
| $\Delta_k(f^{-1})/B$ |1/3|2/3|1|4/3|5/3|2|7/3|8/3|3|10/3|11/3|4|

## 12. Exact finite levels and images of intervals

[P] **Theorem 138.2.** For a forward word $w$ of length $k$, compose (17) to write
$$
         F^k(r_w+M_w t)=z_w+\epsilon_w Q^k t,\qquad
 M_w=\prod m_{i_j},\quad 0\le r_w<M_w,\quad z_w=F^k(r_w).               \tag{19}
$$
The source condition follows from §11 or by successive solution of unit congruences. The image is one full $Q^k$-progression. The inverse swaps the two progressions and reverses the word, retaining the sign. To compute (19) without searching, start with $r=0,M=1,z=0,\epsilon=1$. At length $j$ append leaf $i$ by solving $z+\epsilon Q^j u\equiv r_i\bmod m_i$ for $0\le u<m_i$. Replace $r$ by $r+Mu$, $z$ by $F(z+\epsilon Q^j u)$, $M$ by $Mm_i$ and $\epsilon$ by $\epsilon\epsilon_i$.

[P] For either direction write the result as $A+Bt\mapsto C+Dt$, $B>0$, without needing a reduced representative. Given $N=P^a Q^b$, output residue $v$, take
$$
 l=\lceil(1-A)/B\rceil,\quad u=\lfloor(X-A)/B\rfloor,\quad d=\gcd(|D|,N).
$$
If $d\nmid v-C$ contribute zero. Otherwise let $t_0$ solve $(D/d)t_0\equiv(v-C)/d\bmod N/d$. The number of inputs is
$$
 \left\lfloor\frac{u-t_0}{N/d}\right\rfloor-
 \left\lfloor\frac{l-1-t_0}{N/d}\right\rfloor .                         \tag{20}
$$
Sum over words. An additional real interval constraint on the image just intersects $[l,u]$ with its affine inverse. Hence (20) is also a specification of the exact image set with multiplicity one, at finite $X$. Dividing by $X$ gives limiting contributions $d/(BN)$ on compatible rows. The formula covers $a=0$, $b=0$ and modulus 1.

[P] The finite transition matrix is obtained by further requiring $A+Bt\equiv u_0\bmod N$. For each branch solve the two linear congruences. Write $d_1=\gcd(B,N), d_2=\gcd(|D|,N)$. Soluble reduced congruences must agree modulo $\gcd(N/d_1,N/d_2)$. Add
$$
                    \frac{N}{B\,\operatorname{lcm}(N/d_1,N/d_2)}
$$
to row $u_0$, column $v$ exactly in this case. This is the one-step conditional distribution under Haar within the input cell. For the $k$-step matrix use (19). These matrices do compose in the respective time direction. Indeed under product Haar the current $P$ coordinate is Haar independent of all past symbols and the initial $Q$ coordinate. Conditional on that information, previous $P$-cells are functions of the present $P$-cell by the contracting inverse formulas. The unseen higher $P$-digits remain uniform given cell history. Current low $Q$-digits suffice for the next $Q$-cell once the branch is chosen. For inverse time exchange the roles of the coordinates. This proves the Markov property for these sampling laws without claiming deterministic maps of equal-precision quotients.

[P] For forward time after $a+b$ steps every initial row agrees with the stationary row. At most $a$ future symbols exhaust the initial $P$-precision and $b$ new symbols determine the entire observed $Q$-past. In reverse time $b$ steps exhaust the initial $Q$-precision and at most $a$ fresh symbols determine the observed $P$-coordinate. Thus for either direction the finite stationary probability is unique, given by the corresponding Bernoulli law of §11. This finite-time loss of dependence is compatible with the many invariant laws of the deterministic homeomorphism.

[P] **Example, modulus 12.** Forward, the rows $0,2,1,3\bmod4$ are uniform respectively on $\{0,6\},\{3,9\},\{1,4,7,10\},\{2,5,8,11\}$. Backward, a row divisible by 3 is uniform on its inverse image residue $2(u_0/3)\bmod4$ with all three ternary choices. Rows $1,2\bmod3$ are uniform over classes $1,3\bmod4$, respectively. From uniform inputs the forward limits per residue are $1/8$ on multiples of 3 and $1/16$ otherwise at every $k\ge1$. Backward the per-residue probabilities in order of residue modulo 4 are
$$
 k=1:\ (1/18,1/9,1/18,1/9),\qquad
 k\ge2:\ (1/27,1/9,2/27,1/9).
$$
[C] Direct complete-period checks through $k=6$, the two 12-row matrices, and all twelve predicted distributions are in the replay. Formula (20) also matched 72 direct finite-interval counts for $X=997$, two directions, six times and six moduli.

[P] **A height consequence valid for every normalized swap.** There exist $\delta>0,C<\infty$ such that at most $CX^{1-\delta}$ starts in $[1,X]$ belong to cycles wholly contained in $[0,X]$. In fact this bound holds for starts that stay there just for the next $\lfloor c\log X\rfloor$ steps for some $c>0$. To prove it let $\mu=D(\alpha\Vert\beta)>0$. For sufficiently small $t>0$, $u=\sum_i\alpha_i\exp[-t(\log(Q/m_i)-\mu/2)]<1$ by the derivative at zero. The exceptional words of slope below $e^{k\mu/2}$ cover at most $Xu^k+Q^k$ input integers by Markov's inequality and progression rounding. On every other word the image interval constraint has at most $Xe^{-k\mu/2}/M_w+1$ solutions by (19). Sum using $\sum_w1/M_w=1$ and take $0<c<1/\log Q$. All three terms save a power. Inverse time has the same proof. This controls cycles **by maximum**, and does not bound the proportion of small starts returning after a much higher excursion.


## 13. Rational periodic points and the integer test

[P] Write a branch as $F(x)=(\epsilon_i Qx+c_i)/m_i$, $c_i=m_i(s_i+Qb_i)-\epsilon_i Qr_i$. Put $M_0=1,\ A_0=0$ and, reading a word in forward order,
$$
 M_{j+1}=m_{i_j} M_j,\qquad A_{j+1}=\epsilon_{i_j}Q A_j+c_{i_j}M_j.
$$
Then $F^S(x)=(\epsilon_w Q^Sx+A_S)/M_S$. For each word the fixed point is
$$
                 x_w=\frac{A_S}{M_S-\epsilon_w Q^S}.                    \tag{21}
$$
The denominator is nonzero and prime to both $P,Q$. This rational belongs to both local integer rings. The unique bilateral periodic code $w^\infty$ has fixed coordinates solving this very affine equation over each field. Thus (21) really follows the declared branches, and no two based words of the same length collide. Conversely every rational in both local rings fixed by $F^S$ gives such a word. An integer occurs iff the denominator divides $A_S$, with the separate order condition if positivity is required.

[P] There are exactly $Q^S$ rational points fixed by $F^S$, and $\frac1S\sum_{d\mid S}\mu_{\rm ar}(d)Q^{S/d}$ cycles of exact period $S$, by partition into least periods and Möbius inversion. For branch counts $n_i$ summing to $S$, replace the numerator sum by $\sum_{d\mid\gcd(n_i)}\mu_{\rm ar}(d)(S/d)!/\prod_i(n_i/d)!$, since repetition scales all counts together. A uniform fixed point is exactly a uniform word. On any specified window of at most $S$ consecutive symbols its law is the uniform Bernoulli law, hence these uniform periodic measures converge to the backward stationary law. For example at fixed residue precision $P^aQ^b$, agreement is exact once $S\ge a+b$. This gives an arithmetic distribution as well as a cardinality formula, with denominators obtained by dividing the absolute denominator of (21) by its gcd with $A_S$.

[P] For $f$, put $e_j=1$ on the even branch, 2 otherwise, and $d_j=0,+1,-1$ on the even, $1\bmod4$, $3\bmod4$ branches respectively. If $K$ steps are even, then
$$
 A_S=\sum_{j=0}^{S-1}3^{S-1-j}d_j 2^{\sum_{i<j} e_i},\quad
 (2^{2S-K}-3^S)x=A_S,\qquad
 D_{\rm bij}=4^S-2^K3^S.                                                  \tag{22}
$$
The last denominator requires the numerator $2^K A_S$. It is wrong to clear only one side. The exact zero of the real log slope occurs at $K/S=2-\log_2 3$, never attained by a nonempty word by unique factorization. The multiplicity of $K$ among all length-$S$ fixed points is $\binom SK2^{S-K}$. Exact period and count $K$ are obtained by summing $\mu_{\rm ar}(d)\binom{S/d}{K/d}2^{(S-K)/d}$ over $d\mid\gcd(S,K)$, dividing by $S$ for cycles. Oddness pairs the positive and negative rational points, with the all-even word giving zero. A positive rational point need not stay positive on its itinerary. For integer inputs the two signs are invariant.

[C] Through length 8, all $9,840=\sum_{S=1}^8 3^S$ based words were checked by exact substitution including the residue at every step. The integer fixed-point counts by length, including zero and both signs, are $3,7,3,7,13,7,3,7$.

## 14. Effective finiteness for fixed circuit count

[R: J. L. Simons, [*Cycles and divergent trajectories for a class of permutation sequences*, Theorem 2](https://arxiv.org/pdf/2205.10582#page=3)] Fixed numbers of local minima for the original permutation and related covering systems have a finiteness precedent. The following proof supplies explicit, deliberately coarse bounds and separates the simple branch-run extension from the local-minimum assertion.

[R: Y. Bugeaud, M. Mignotte and S. Siksek, [*Classical and modular approaches …*, Theorem 9.4, real case](https://arxiv.org/pdf/math/0403046#page=16)] We use the real two-number multiplicative linear-forms bound. For distinct rational primes $u,v$, positive integers $a,b$, $B\ge\max(a,b)$,
$$
 |u^a v^{-b}-1|>\exp[-C_{u,v}(1+\log B)],\quad
 C_{u,v}=1.4\cdot30^5\cdot2^{4.5}\log u\log v .
$$
The field has degree 1, both heights are the stated logarithms exceeding $0.16$, and unique factorization excludes the vanishing case.

[P] **Theorem 138.3.** There is an effective finite list of all positive integer cycles of $f$ with a given number $m$ of strict local minima. Negative cycles follow by reflection. Remove the fixed points. On a nontrivial positive cycle every even step increases and every odd step decreases. All odd inputs are at least 3, so an odd step multiplies by at most $5/6$ (in fact at most $4/5$, attained at 5). There must be both kinds of steps. Let $z\ge2$ be the global minimum, $S$ the period and $D=2S-K$. Multiplication of the step ratios gives
$$
 \left|D\log2-S\log3\right|
   =\left|\sum_j\log(1+d_j/(3x_j))\right|\le S/z
$$
by $|\log(1+t)|\le |t|/(1-|t|)$. If $z>S$ the left side is below 1, so the absolute multiplicative discrepancy is at most $3S/z$. The cited bound with $B=2S$ gives, in either case,
$$
                 z\le 3S\exp[C_{2,3}(1+\log(2S))].                     \tag{23}
$$

[P] An even ascent from $y$ has exactly $v_2(y)\le\log_2 y$ steps. Its peak is at most $y^{\log_2 3}$. A subsequent odd descent from that peak lasts at most $\log(\mathrm{peak})/\log(6/5)$, since its endpoint is at least 1. Starting at $z$ and iterating these upper bounds around the $m$ circuits yields
$$
 S\le A_m\log z,\qquad
 A_m=\left(\frac1{\log2}+\frac{\log_2 3}{\log(6/5)}\right)
             \sum_{j=0}^{m-1}(\log_2 3)^j .
$$
Combining with (23) gives $S\le a_m+b_m\log S$ with explicit positive constants by expansion. Since $\log S\le\sqrt S$ for $S\ge1$, $S\le(\sqrt{a_m}+b_m)^2$ suffices as an upper bound. Enumerate words to that bound and test (22). This establishes effectiveness, without suggesting practical enumeration at the Baker bound. The cases with no strict minima consist only of fixed points.

[P] **Extension with a specified block statistic.** For any fixed table (17) and fixed number of cyclic runs of identical branch labels, there are effectively finitely many integer cycles. Write $g_i(x)=a x+c$ for a single branch, $a=\epsilon_i Q/m_i$ and $\tau=c/(1-a)$. For $l$ consecutive steps there, $g_i^l(x)-\tau=a^l(x-\tau)$. The denominator of $\tau$ is prime to $P$, and its numerator and denominator are fixed integers in lowest terms. Unless $x=\tau$ is fixed, integrality requires $la_i\le v_P(x-\tau)$ where $a_i$ is the source exponent in (17). Clearing the fixed denominator gives $l\le C\log(2+|x|)$. Affine growth therefore makes $\log(2+|g_i^l(x)|)\le C'\log(2+|x|)$ for effective table constants. Starting at the smallest absolute value $z$ gives $S\le C_m\log(2+z)$. If $z$ is below any fixed offset threshold this alone bounds $S$. Otherwise take $z>2\max_i |c_i|/Q+1$ with $c_i$ from the branch form of §13 (Stage 2, `M3`), and multiply absolute ratios. As above,
$$
 |(\sum a_{i_j})\log P-S\log Q|\le(1+2\max_i|c_i|/Q) S/z .
$$
The same two-prime bound with $B=S\max_i a_i$ makes $z$ polynomially bounded in $S$, giving effective finiteness as before. A fixed number of local extrema need not bound the number of branch runs in a general table. We use the stronger minimum-count conclusion only where proved.

## 15. Escape, crossings and what reversibility loses

[P] For a permutation of $\mathbb N_0$ a nonperiodic bilateral orbit has all vertices distinct. Every bounded interval contains finitely many of them, so the values tend to $+\infty$ as time tends to either end. This gives a global minimum, not monotonicity on the two arms. On $\mathbb Z$ the same argument gives escape in absolute value.

[P] **A sharp split for translated tables.** In (17) with all orientations positive, let $J=\sum b_i$. On each leaf $b_i>0$ transfers precisely $b_i$ negative inputs into the nonnegative half, whereas $b_i<0$ transfers $-b_i$ inputs the other way. Finitely many crossings exist. Every cycle has net zero crossings, and each infinite orbit contributes $0,\pm1$, by telescoping the half-line indicator. Thus at least $|J|$ infinite integer orbits exist if $J\ne0$. For $F(x)=f(x)+1$, exactly one crossing is $-1\mapsto0$, so that orbit goes from $-\infty$ to $+\infty$. This is a genuine minimal swap on $\mathbb Z$. It does **not** establish two positive ends. All normalized permutations have $J=0$.

[P] Every table has infinite order even on integers. Otherwise some $F^k$ would be the identity, impossible by (19) since the absolute slope is never 1. Thus if every orbit is finite, infinitely many distinct cycles with unbounded periods are necessary. Equally, the rational family always has infinitely many cycles by (21). [H] For the normalized integer tables the computations below do not settle which have an infinite orbit or infinitely many integer cycles, and the translated example does not resolve that alternative for them.

[P] **Sharp loss at the inverse tree.** In a permutation, the predecessors of a periodic vertex are just its own cycle. For $f$ the predecessors of 1 consist of 1 alone, even though $3\nmid1$. Inverse levels of any vertex have cardinality 1. The forward branch $4k+1\mapsto3k+1$ agrees with $(3n+1)/4$ there, while $4k+3$ uses the opposite sign and $2k\mapsto3k$ uses a different multiplier from halving. Unlike the shortcut $T(2k)=k,\ T(2k+1)=3k+2$, which for example merges $4$ and $1$ at 2, all powers of $f$ preserve distinctness. Typical two-sided mixing has no route to inverse branching.

[R: [Dossier #7](./haar-table-natural-density-mazur.md) §1, Theorem B and §4. **Dossier #7 carries an External-Review Flag on Theorem B and declares Tao's Proposition 7.3 as an external input** (Stage 2, `E1`).] The positive-density predecessor theorem for the indicated finite Haar shortcut tables uses odd returns with arbitrarily many predecessor gap choices. It is cited only as a contrast. No statement in this dossier depends on it. [P] A unique inverse has no such choices. In addition the $Q$-residue distribution here records the past bijectively. For $f$ the ternary word law is a permutation of the $k$-fold weights $\alpha$; its density has squared Haar norm $(3\sum_i\alpha_i^2)^k=(9/8)^k$. A typical word has limiting frequencies $\alpha$ instead of the uniform $\beta$. Thus total variation from uniform tends to 1 by disjoint typical sets. This identifies the failure of any proposed direct transfer of Syracuse flattening.


### 15.1. A common invariant copy in every normalized binary-to-ternary swap

[P] **Theorem 138.4.** In fact every orientation-preserving minimal $(2,3)$ swap of **index zero** (here index means the crossing number $J$ above) contains an affine copy of the original permutation on $\mathbb Z$. Write the unsplit branch as $F(2k+r)=3k+s$, allowing the full integer offset $s$, and put $t=2s-3r$. In the coordinate $x=n+t$, the conjugate $H(x)=F(x-t)+t$ has branches
$$
 H(2k)=3k,\qquad H(4k+1)=3k+c,\qquad H(4k+3)=3k+e.
$$
Indeed $r+t$ is even and the intercept vanishes by the choice of $t$. The crossing number is unchanged by translating coordinates. Moving the dividing cut by a finite interval changes the sum of indicator differences by zero, since a bijection and the identity have the same total preimage count of a finite interval. The two odd targets use residues 1 and 2 in some order, so $J=(c+e-3)/3$. Thus index zero is equivalent to oddness after centering. Put $d=4c-3$, a nonzero integer congruent to 1 modulo 4 and prime to 3. The odd branches are $(3x+d)/4$ and $(3x-d)/4$. Multiplication by $d$ preserves both odd residue labels. Substitution and oddness give
$$
 H(d n)=d f(n),\qquad
 F^j(|d|n-t)=|d|f^j(n)-t\quad(j\in\mathbb Z).                          \tag{24}
$$
The second formula holds also backwards by bijectivity. More generally every divisor of $|d|$ gives an invariant divisibility condition since 2 and 3 are units there. The signed multiplier $d$ is a complete translation-conjugacy invariant in this index-zero family. Any translation conjugating two centered tables must match the unique slope-$3/2$ branches, hence their affine fixed point 0, so the translation vanishes.

[P] For the normalized tables this leaves exactly three centered forms, $d=1,5,-7$. The entries give $(t,d)$, using the source order in §16.1. They follow by evaluating the unsplit intercept and $F(1-t)+t$.

| targets | unsplit even | unsplit odd |
|---|---|---|
|012| $(0,1)$ | $(-3,1)$ |
|021| $(0,5)$ | $(-3,5)$ |
|102| $(2,1)$ | $(-1,1)$ |
|120| $(2,-7)$ | $(-1,-7)$ |
|201| $(4,1)$ | $(1,1)$ |
|210| $(4,5)$ | $(1,5)$ |

[P] In particular a two-ended positive escape for $f$ would give one for every normalized table, since (24) preserves both limits. Conversely, boundedness of all positive orbits for any one of them would imply boundedness for $f$. This is an actual implication between orbit problems, with no converse for extra residue classes asserted. It does not involve the noninvertible Collatz conjecture. [C] Verification covers all twelve tables, both signs of $n$ through 256 in (24), and the image of 8 in each table. By (24) the certified distinct segment for 8 below transfers to those twelve starting points.

## 16. Integer census

[C] **Coverage.** Each start $1\le n\le10^6$ was checked both forward and backward, up to first return or 600 steps. The table is complete for that period window. The two orientations give the same four cycles and 20 periodic starting vertices. Here $D=2^{2S-K}-3^S$.

| minimum | maximum | $S$ | $K/S$ | $D$ | forward order |
|---:|---:|---:|---:|---:|---|
|1|1|1|0/1|1|1|
|2|3|2|1/2|−1|2, 3|
|4|9|5|2/5|13|4, 6, 9, 7, 5|
|44|111|12|5/12|−7153|44, 66, 99, 74, 111, 83, 62, 93, 70, 105, 79, 59|

[P] **Verification method.** A six-step block is affine on residues modulo $4^6$ forward or $3^6$ backward by (19). Its output at $r+mt$ is the output at $r$ plus $t$ times the difference between the outputs at $r+m,r$. At block endpoint $b$, equality with one of the first six vertices at times $j=0,\ldots,5$ is equivalent by invertibility to a return at $b-j$. Descending $j$ finds the earliest. All arithmetic in the main loop uses unsigned 128-bit values. Before a block require $x<2^{116}$, and the table verifies the multiplier on the quotient $t$ is at most $16m$, offset below $2^{16}$. This keeps even the largest affine operation below $2^{121}$. Individual replays of successful blocks are safe by the same starting bound and the single-step growth bound $(3x+1)/2$. Sampled endpoints are checked below $2^{100}$, so even their million-term sum fits.

[C] The guard stopped 140 forward and 2 backward runs early, at earliest times 552 and 486. Each listed start was recomputed from time zero through 600 with arbitrary-precision integers. Every guard event and absence of return was verified. The Python replay also checks the four cycles directly, including the numerators $1,-2,52,-314732$ in (22).

[C] **Growth on the unresolved sample.** Let $E$ be the remaining $999,980$ starts. At $k=162$, $y_n=f^{\pm k}(n)$. Counts and extrema are exact.

| direction | $y_n>n$ | $y_n<n$ | $y_n>1024n$ | $\max y_n$ | $\sum y_n$ | $L=\sum\lfloor\log_2(y_n/n)\rfloor$ |
|---|---:|---:|---:|---:|---:|---:|
|forward|983613|16367|712909|3007789443415643319|50172710199654121602|13059210|
|backward|987719|12261|721033|154807548316728831|7520731192476838443|13003794|

[P] Thus the empirical per-step geometric growth in bits lies in $[L/(162|E|),(L+|E|)/(162|E|))$. The exact logarithmic floors use bit lengths followed by an integer shift comparison. These are finite-window conditioned observations.

[C] **The orbit of 8.** All $200,001$ vertices at times $-100000,\ldots,100000$ have distinct residues modulo $2^{61}-1$, so are distinct as integers. This rules out any period $\le200000$ for 8. The minimum is 8 on this entire segment. Each direction attains its respective maximum at its last sampled step. Exact terminal and maximum integers are given in hexadecimal in the transcript.

| $t$ | $f^t(8)$, exact through $10^3$ | $f^{-t}(8)$, exact through $10^3$ |
|---:|---:|---:|
|12|32|129|
|100|1428|11908|
|1000|72851835147571227710733|10175400788762760551468983|
|10000|850 bits|708 bits|
|100000|8817 bits|8066 bits|

[C] First hitting times of $[2^b,\infty)$ for $b=64,128,256,1024$ were $845,1727,3240,11625$ forward and $682,1477,3203,14076$ backward. [P] A terminal bit length $l$ gives $(l-4)/t\le t^{-1}\log_2(y_t/8)<(l-3)/t$. [H] No finite bit record decides infinite escape.

### 16.1. Twins

[C] For each normalized binary-to-ternary permutation both directions were checked from starts $1,\ldots,10000$ through 96 steps. Tree 0 has leaves $(m,r)=(2,0),(4,1),(4,3)$, tree 1 has $(2,1),(4,0),(4,2)$. The three-digit code gives the $s_i$ in that order. Each cell shows the number of distinct cycles meeting the interval, the number of periodic starts, and the longest period found. A cycle through 0 is included when it meets the positive interval.

| code | tree 0 | tree 1 |
|---|---|---|
|012|4, 20, 12|7, 23, 12|
|021|8, 71, 34|10, 74, 34|
|102|3, 18, 12|5, 21, 12|
|120|6, 119, 94|8, 122, 94|
|201|2, 16, 12|3, 19, 12|
|210|7, 67, 34|8, 70, 34|

[C] For the five-target twins below the cap was 80 in both directions and $1\le n\le10000$. The source lists are $(3,0),(3,1),(9,2),(9,5),(9,8)$ and $(2,0),(4,1),(8,3),(16,7),(16,15)$. Each tuple gives minimum, period, maximum and number of forward steps of absolute slope above one.

| pair | code | cycles |
|---|---|---|
|3,5|01234| (1,1,1,1), (2,1,2,0), (3,2,5,1), (4,7,26,4), (7,2,11,1), (12,2,20,1), (49,28,2891,15) |
|3,5|01243| (1,1,1,1), (2,1,2,0), (3,16,50,9), (7,2,11,1), (12,2,20,1) |
|2,5|01234| (1,1,1,1), (2,12,31,7) |
|2,5|01243| (1,1,1,1), (2,5,15,3), (69,3,215,2), (74,3,231,2) |

[C] The whole scan covers 2,136 tables. In addition to the 12 normalized $(2,3)$ cases it covers the other 84 sign masks with $b_i=0$ at 512 starts and 96 steps. All 360 normalized $(3,5)$ and 1,680 normalized $(2,5)$ tables were tested at 128 starts and 48 steps or the larger twin caps above. The numbers of tables with zero recorded cycles are respectively 0, 0, 4, 57 in these four groups. Every table has unresolved starts. Signed arithmetic was guarded at $2^{118}$ before each step, well within signed 128 bits for the maximum modulus 16. Each cycle is recorded at its least **positive** vertex, with signed extrema also reported. The target classes, source partition and agreement of two-sided periodic counts are checked. An independent Python pass replayed the 9,222 reported cycles vertex by vertex, checking periods, signed extrema, expanding counts and positive sample coverage. [P] Formula (17) explains why a finite enumeration of all unrestricted translations would be ill-posed.

# III. Control tests, failures of transfer and reproducibility

## 17. Two candidate implications and the five controls

[H] The first candidate implication would encode a positive integer cycle or divergent trajectory as an anomalously persistent mode, then exclude the mode by a spectral gap, determinant or worst-character estimate. The second would use reversibility, typical drift or density transport to rule out a single periodic or escaping input. To win, a cycle test on $N$ equally weighted words would have to reduce the possible count below 1, hence probability below $1/N$, or supply an independent arithmetic amplification. In an interval of $X$ starts a direct count likewise needs an error below $1/X$ in normalized mass to reject one start.

[P] **Unit conjugacy.** Replace $a_g$ by $d a_g$, $d\in\mathbb Z_q^\times$. With $J_df(x)=f(dx)$, $U_d=J_d^{-1}UJ_d$. This is an isometry in every complex space above and at integral unit scalings in the local analytic settings. The spectra, singular norm formulas, Fredholm product and primitive maxima are unchanged, since $\psi_d(\xi)=\psi(d\xi)$. Labeled phases can change. At $d=-1$ they are conjugated and even the pointwise magnitudes agree. The same coordinate scaling works for the cumulative-gap recursion. No theorem using just these invariant data can distinguish the sign pair. The real positive cone and the global integer lattice impose extra requirements absent from the operator.

[P] **Sparse perturbations of both kinds.** Start at $x_0=27$ and put $d(x_j)=7$ if $x_j=1\bmod4$, otherwise 1. Set $x_{j+1}=(3x_j+d(x_j))/2$, using $d=1$ off the ray. The numerator is $2\bmod4$, so all ray vertices are odd and $x_{j+1}>3x_j/2$. Each $d$ is $1\bmod6$, bounded by 7. There are only $O(\log X)$ edits up to $X$. A fixed number of shortcut steps visits only $O_k(X)$ heights and each edited vertex has at most $O_k(1)$ original preimages in that horizon. Thus the fraction of affected words is $O_k(\log X/X)$. This preserves fixed-time limiting residue statistics, without giving a continuous global affine recursion for the edited map.

[P] Inside the larger class of integer **permutations**, let $s_j=2\cdot4^{e(j)}$, $j\in\mathbb Z$, where $e(j)=2j$ for $j\ge0$, $e(j)=-2j-1$ otherwise. The $s_j$ are distinct integers prime to 3 and $f(s_j)=3\cdot4^{e(j)}$ are distinct multiples of 3. Postcompose $f$ with the product of disjoint transpositions $(f(s_j),s_{j+1})$. The resulting permutation has an explicit bilateral orbit with both ends positive and tending to infinity. Using $(f(s_j),s_j)$ instead fixes every $s_j$, producing infinitely many cycles. In both cases only $O(\log X)$ input arrows up to $X$ change in either direction, since the original map and inverse are linearly bounded and so are the modified maps (successive exponents differ by at most two). Hence (18) and every fixed-horizon limiting residue distribution survive. For drift the contribution of exceptional inputs is at most $O_k((\log X)^2/X)$. These countermodels are **outside** finite RCWA. A continuous profinite map agreeing with $f$ off these edits would agree everywhere by density. This is the precise limitation of the counterexample.

[C] **Control ledger.** The integer entries are cycles for odd-to-odd division by the full power of 2. A first vertex and odd period specify the experiment. The carry-free entries list complete shortcut cycles. All divisibility and closing checks use integers.

| control | [C] witness | [P] implication that fails or hypothesis lost |
|---|---|---|
| $3x-1$ | $5\to7\to5$, 17 of period 7 | Reflection preserves all invariant spectral data and local code lengths. Excluding a nontrivial positive cycle requires an order-sensitive step. |
| $3x+5$ | 187 of period 17, $D=5077565,\ Q_0=189900931,\ D/\gcd(D,Q_0)=5$ | $D x=5Q_0$ closes integrally while the unit-dilated $+1$ rational word has denominator 5. Even positive scaling is insufficient. |
| $5x+1$ | $13,33,83$ and $17,43,27$, each closing in 3 odd steps | Prime substitution preserves the determinant mechanism, full complex disk structure and slow maximum obstruction. It changes the slopes and numerical pressure. A general implication from the shared structure fails. |
| carry-free $\mathbb F_2[z]$ | $b=13:(1,7,2)$, $31:(1,14,7,11)$, $35:(13,26)$ | Binary words encode coefficient polynomials. The odd step is $((1+z)x+b)/z$. A parity code survives without integer height, carries or signed order. |
| sparse $O(\log X)$ | 512 odd steps from 27 use 257 edits. The permutation segment $2048,128,8,2,32,512,8192$ is forced by the transpositions. | Fixed-time limiting distributions cannot see the inserted orbit. Local constancy of an exact branch rule is extra data. |

[P] In the polynomial control the odd numerator is precisely $(1+z)x+b$ with addition in characteristic two, computed as $x\mathbin{\mathrm{xor}}(2x)\mathbin{\mathrm{xor}}b$ before a one-bit shift. The even step just shifts. For odd $b$ the two inverse choices for a formal series $y$ are $zy$ and $(zy+b)/(1+z)$. Each consumes one bit of precision, proving the full parity-code property. No identification of this coefficient field with the complex transfer space is used.

## 18. Theorem M audit and Stage-1 self-review

[R: [Theorem M autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, [`docs/STATUS.md`](../../docs/STATUS.md) Tests 59, 64, 76, 93, 133, 153, and the F-REC/F-LOC rows of [Dossier #21](./rotating-local-limit-and-fusion-graphs.md)] The controlling rule is soundness for a specified class of shared premises. An argument valid uniformly on that class cannot yield a conclusion contradicted by a member. [P] It does not rule out an argument using additional, nonshared data. The table applies that rule separately, without supposing that any one control preserves every hypothesis.

| class | [P] finding for the present mechanisms |
|---|---|
| F0 | A periodically affine rule alone permits both the minus cycles and positive translated crossings. Invertibility excludes merging, while the frozen map merges. |
| F1 | Closed local tests extend from positive integers to the profinite closure. Unit conjugacy preserves the designated operator invariants. The real positive sign is not such an invariant. |
| F2 | Fixed-horizon statistics survive both sparse constructions. Even bidirectional logs survive the permutation edits. The full continuous extension does not survive. |
| F3 | Bounded positive offsets congruent to 1 modulo 6 allow the sparse ray, and constant 7 gives the odd cycle $5,11$. Exact constant $+1$ is essential. |
| F4 | Typical histories or a power saving for cycles by height still permit isolated vertices. A true density-one basin theorem coupled to a predecessor lower bound would be stronger. No such basin estimate is supplied. |
| F5a | Every based swap word is rationally periodic. The numerator divisibility in (21) and positivity are indispensable. The shifted 187 witness shows exactly what one bad prime costs. |
| F5b | Fixed minima or branch-run bounds have constants depending on that count. Equation (23) does not give uniform finiteness over all circuit counts. |
| F6 | Asking for a single integer component or no integral numerator outside the known words only restates the missing arithmetic exclusion. |
| F7 | A row norm is the square root of a sum of squares, whereas a single atom depends on coherent phases. At fairness the maximal primitive term has a polynomial floor while aggregate squared mass grows exponentially. No termwise inversion below one word is obtained. |
| F8 | The two Haar halves of a swap have different entropy budgets. A bijective past code carries exponentially nonuniform weights. Replacing them with a uniform proxy incurs total variation tending to 1. |
| F9 | The local law does not identify which positive integer lift is integral after a unit rescaling. Sparse steering changes integer arrows while preserving the stated limiting statistics. |
| F10 | Each exact-depth predecessor count of a permutation is 1 even for the two opposite sparse outcomes. Cardinalities do not determine how the vertices are attached. The predecessor theorem for the actual shortcut requires more. |
| F11-NF | Local norm and determinant arguments only use valuations and contraction. No ordered rational embedding or integer height in a number-field control follows. The fixed-circuit proof explicitly uses the ordinary integer numerator and real size. |
| F12-GGT | Translation lengths and local affine displacements at selected primes cannot replace testing the full reduced denominator. Reflection and the factor 5 already preserve the relevant 3-adic geometry. |
| F-REC | A path shares its prefix with all descendants, and consecutive Fourier rows are linked by multiplication by $q$. The proof multiplies independent digit blocks only before combining equal sums. The two arms of 8 are one orbit. |
| F-LOC | Finite cell matrices become stationary exactly, yet the homeomorphism has every periodic word. The limits in (18) are taken in a specified order and say nothing pointwise at a moving integer. |

[P] **Stage-1 self-checks.** The sign of the cycle denominator changes between periods 5 and 12. The scaled denominator in (22) requires the scaled numerator. The all-even and constant branches, modulus 1, root detail, negative Sobolev index, and the nonconvergent fair series all require separate treatment and are covered above. The decisive replacement for importing a Rényi theorem is the exact carry operator (7). The decisive replacement for equating two stationary drifts is the split product law in §11. The two replacements are structural results. Neither yields a positive integer exclusion at any floor, including $2^{71}$.

| candidate route | verdict | surviving mathematical content |
|---|---|---|
| [H] character termination gives quasinilpotence | [P] refuted | full disks and interior eigenvectors |
| [H] fair Syracuse collision law applies unchanged | [P] refuted | dyadic overlaps and the exact radius (8) |
| [H] the fair literal local average is trace class | [P] undefined | convergent laws and the specified analytic regularization |
| [H] entropy drift forces or precludes a single escape | [P] refuted for the cited shared statistics | exact two-sided drift and the height bound |
| [H] the normalized integer orbit problem is settled | [H] unresolved | exact periodic coding, circuit finiteness and bounded census |

[H] **Remaining gaps in order of relevance to the target.** (1) A faithful encoder must retain cumulative gap dependence, carries, sign and the global $+1$ lift. (2) It must amplify one exceptional integer or beat one-word mass with that same dependence retained. (3) For the auxiliary normalized permutations one needs a uniform integrality or orbit argument beyond fixed circuits. None is assumed as a lemma here. There is no surviving direct proof engine in this wave.


## 19. Reproduction and certificate map

[C] The Stage-1 replay bundle accompanies the Stage-1 record ([autopsy](../autopsies/wave118a-c137-syracuse-operator-and-c138-bijective-collatz.md)). It contains:
- the sources `census.c`, `twins.c`, `cocycle.c`, `families.py`, `pressure.py` and `checks.py`;
- the wrapper `replay.sh`;
- the manifests `sources.sha256` and `outputs.sha256`.

The source manifest also covers the wrapper and the Stage-1 manuscript, which the wrapper expects under its archived file name in the parent directory of the bundle. Running it requires Bash, GCC with 128-bit integers, Python 3.10 or newer with its standard library, GNU `timeout` and SHA-256 utilities. From the bundle directory, run

~~~bash
(ulimit -v 240000 && timeout 12s ./replay.sh)
~~~

The wrapper makes a private build directory inside the bundle and removes it on exit. Every command inherits the virtual-memory cap, and each job has its own 12 s timeout. The wrapper checks the sources and manuscript, rebuilds the three C programs, regenerates the six data files and verifies both the fresh and archived copies against the same digests. Compiler-dependent binaries are rebuilt, not used as evidence.

[C] (Stage 2.) The replay passed in place (about 6 s wall). It also passed from a relocated copy under a path containing a space, invoked from `/`. A relocated copy without the sibling manuscript fails at the first digest check, by design (`M6`).

| [C] file | content and conventions |
|---|---|
| `cocycle.c` → `cocycle.txt` | $q,n$, pair count, least positive winning residue up to sign, lower and upper scaled squares and runner-up upper bound. The sentinel −1 means there was only one pair. |
| `pressure.py` → `pressure.txt` | Truncated carry certificates of §4, with bounds scaled by one million. |
| `census.c` → `census.txt` | Both directions, 0 forward and 1 inverse. Each cut row identifies a seed and completed step count for arbitrary-precision completion. |
| `families.py` → `families.txt` | Tree enumeration, source pairs, target permutation, sign mask, limits. A set bit negates the corresponding index slope. |
| `twins.c` → `twins.txt` | Table ID, maximum start, time cap, tuples of least positive vertex, period, signed minimum, signed maximum and expanding count, followed by cycle and sampled periodic-vertex counts. |
| `checks.py` → `checks.txt` | Arithmetic checks of the Fourier certificate and moments, laws, direct interval tests, censuses, embeddings, full hexadecimal endpoints and controls. |

[C] **SHA-256 of the numerical transcripts.**

```text
3bff8290ebc3743c64ab7aac6ea846ea4cd69fbeb75ab5686c25c22c7115f74c  census.txt
2e02f48ab31f030271816174bf423a6cf110340eb920848903cec4269d255a09  twins.txt
ff26040d79b5ae3b0b203bc4a4b8954a8d39efdea6b294e52feaba8b7daeb40f  cocycle.txt
22800f0e0c6dbb242a43bfa3cf0ef38860c3e5804789b14d62775eaa9c5c3c16  families.txt
9fb01779b027a134af07ace5625a12c0faeb43b6c807b4168e381fbd7b587960  checks.txt
8ada2860348db9476ddc4ab2432c60688c31ef78ab5b75a986c4be3a46f92161  pressure.txt
```

[P] The checks certify finite arithmetic and implementation consistency. The limit arguments and classifications are paper proofs. The spectral distinctions and the exact orbit embeddings leave the frozen conjecture open.

## Referee Certification Record (Stage 2, Wave 131)

**Verdict: `CERTIFIED WITH ERRATA`.** The audit found **0 fatal errors**, **3 repairable errata** (`E1–E3`, absorbed above) and **8 minor notes** (`M1–M8`). An independent hostile cross-model referee audited every statement and proof line by line. Every theorem statement survives unchanged: Theorems 137.1–137.4 and 138.1–138.4, together with the finite-matrix form (8), the disk table (9), the endpoint criterion (11), the polynomial floor (12), the determinant (13), the valuations (16), the drift identities (18), the finite-level formulas (19)–(22), the effective bound (23), the embedding (24) and the height consequence of §12. The changes are confined to dependency flags, citations, public locators, explicit definitions and two non-sharp constants.

**Replay.** All 8 source and manuscript digests and all 6 output digests verify. The wrapper passed under `ulimit -v 240000` and `timeout 12s` in place and from a relocated copy under a path containing a space. The frozen `Statement.lean` digest was verified.

**Independent recomputation.** The referee wrote fresh C and Python code from the mathematical definitions and reused no Stage-1 source. Stage-1 outputs were read only for comparison. Every job ran under `ulimit -v 240000` and `timeout 12s`; the slowest took 7.4 s. Ten check families made about 2,400 comparisons and found **0 discrepancies** with Stage 1.
- **Primitive Fourier maxima.** The scan ran along the doubling orbit using $\psi(2\xi)=(e(\xi)+\psi(\xi))/2$ in extended precision, over all 14,348,907 and 19,531,250 conjugate pairs. All 27 rows of the §6 table were reproduced: unique winners $\pm r$, including $\pm64$ at $3^{16}$ and $5^{11}$, and every value $D$. The smallest distance of $10^9M_n$ from an integer is $0.038$, and the smallest winner–runner-up gap is $1.1\times10^{-3}$.
- **Census of $f$.** All $10^6$ starts were run in both directions through 600 steps with checked 128-bit arithmetic and bigint completion of every guarded run. The census found the four cycles with minima 1, 2, 4, 44 and 20 periodic starts per direction. It reproduced the guard events (140 forward from time 552 and 2 backward from time 486), every entry of the $k=162$ growth table and the numerators $1,-2,52,-314732$.
- **Orbit of 8.** All 200,001 vertices at times $-10^5,\ldots,10^5$ were computed. Their residues are distinct modulo $2^{127}-1$, a different modulus from Stage 1. The minimum is 8, the terminal bit lengths are 8,817 and 8,066, and all table values and first-hitting times match.
- **Operator identities.** 57 exact rational checks passed:
  - the mod-9 and mod-25 separations, the order and valuation of 2 modulo $q^n$, and $B_1,B_2,B_3$;
  - the two-digit coincidence family (`M1`);
  - $b_j$, $m_1,\ldots,m_8$, (16) through $k=48$, the composition formula for $c_j$ and all eight printed $m_k/k!$ rows;
  - $UP_k=q^kP_k$, $P_2$ and the inversion (15), each at four parameters and both primes.
- **Carry matrices.** $K_L$ was rebuilt from (7) with exact integer Collatz–Wielandt certificates. All six enclosure rows were reproduced exactly, with interval closure, full support and stable support verified. A sharper certificate gives $1.036988\le\rho<1.037502$ at $q=3$, $p=1/2$.
- **Swap structure.** 28 exact checks passed. They cover:
  - the tree counts 2, 14, 3 and the oddness classification;
  - the $(t,d)$ table, $J=0$ and (24) for $|n|\le256$, $|j|\le24$ across all 12 tables;
  - (19) and $\sum_w1/M_w=1$, and the modulus-12 matrices and $k$-step laws;
  - (20) against brute force in 800 random cases;
  - all 9,840 rational periodic words, with integer counts $3,7,3,7,13,7,3,7$;
  - the drifts $D(\alpha\Vert\beta)=\tfrac12\log\tfrac98$ and $D(\beta\Vert\alpha)=\tfrac13\log\tfrac{32}{27}$, with empirical $\Delta_k$ for $k\le12$;
  - the $f+1$ crossing and every control witness.
- **Transition entries and stationarity.** The entry $N/(B\operatorname{lcm})$ equals brute force for every $N=2^a3^b$ with $a\le3$, $b\le2$, in both directions. Every row becomes stationary after $a+b$ steps.
- **Table census.** All 2,136 tables were enumerated from first principles and matched to Stage 1 by content. Every cycle tuple and every periodic count is identical, giving 9,222 cycles. The zero-cycle counts are 0, 0, 4, 57. Both twin tables match cell for cell, and no run reached the guard.

**Absorbed errata.**
- `E1`: the contrast citation of [Dossier #7](./haar-table-natural-density-mazur.md) Theorem B (§15) omitted that dossier's External-Review Flag and its declared Tao input. The flag now appears in §15 and in the dependency map. No statement here depends on it.
- `E2`: the Stage-1 historical citation named only the problem proposer and linked a preview anchor that could not be checked on source. The claim that the problem singles out 8 was likewise unverifiable. The citation now gives the book (Garcia–Miller, AMS 2019, Centennial Problem 1932 proposed by J. Lagarias), and the remarks on 8 and on the known cycles are sourced to Simons §1.1, which was checked on source.
- `E3`: public hygiene. Non-public paths, an internal author label, scratch-directory wording and phrases inherited from the commissioning prompt were removed. Internal wave and continent labels now point to repository dossiers and autopsies, and the replay instructions are relocatable.

**Minor notes.**
- `M1`: the coincidence $7/8$ is the first member of an infinite shifted family. The family-summed bound $\rho^4\ge83/80$ at fairness sharpens $265/256$.
- `M2`: $\Delta_k$ is now defined explicitly. The per-start $O(1/n)$ errors cost $O(\log X/X)$ in the average.
- `M3`: §14 referred to "$c_i$ from (21)"; the constants are those of the §13 branch form.
- `M4`: for $s\le0$ the $H^s$ quotient norm equals $q^{-sn}\sqrt{B_n}$ exactly.
- `M5`: the §14 odd-step factor $5/6$ is valid but not sharp; the true maximum is $4/5$.
- `M6`: the replay needs its sibling manuscript under the archived file name.
- `M7`: the fair $q=3$ enclosure is loose at 47 iterations. The sharper certificate above is informational.
- `M8`: the fixed-point error analysis of the §6 certificate was not re-derived line by line. The independent extended-precision scan agrees with every certified integer, with margins many orders above its rounding error.

**Citations checked on source:** Bugeaud–Mignotte–Siksek Theorem 9.4, real case (p. 16, Matveev constant $1.4\cdot30^{n+3}n^{4.5}$); Tao (1.29) and Proposition 1.17 (pp. 12–13); Simons §1.1 and Theorem 2 (p. 3). The AMS preview is behind a bot wall, so the Garcia–Miller entry was confirmed through the publisher's bibliographic record. Internal anchors checked: Dossier #15 Theorems 15.5–15.6 ($r_2=3p/(2-p)$), Dossier #7 Theorem B (flag present), the Theorem M autopsy §2, `docs/STATUS.md` Tests 59, 64, 76, 93, 133, 153 and 163, and the F-REC/F-LOC rows of Dossier #21.

No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **[H] `Collatz.Conjecture` remains open; neither direction is established here.**
