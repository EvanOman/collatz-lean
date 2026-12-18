# Stage-2 Certified Dossier #58 — Galois Groups, Wild Inertia and Denominator Kummer Towers of Collatz Word Polynomials; Terras Staircases, Toric Contact Geometry and Congruence Lattices (Continents 183–184)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`**
> - Stage-1 is Wave 129A. Cross-model hostile referee certification is Wave 154. There are `0` fatal errors; errata `E1–E7` and minor notes `M1–M21` are absorbed (see the Referee Certification Record).
> - These are paper proofs with an exact computational replay. No Lean work (0 lines).
> - `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **open**. Nothing here proves or disproves it, and no numerical floor improves.
> - Both proposed global contradiction engines are **eliminated at Gate 0** (**Tests 210 and 211**).
> - Stage-1 autopsy: [`../autopsies/wave129a-c183-galois-kummer-and-c184-ehrhart-lattices.md`](../autopsies/wave129a-c183-galois-kummer-and-c184-ehrhart-lattices.md). Where it differs in scope or attribution, this dossier governs.
>
> **Prior-art crosswalk (`E2`, `E3`, `M21`). Read this before citing any item below as new.** Continent labels map to dossiers as C148 → #40, C160 → #45, C163 → #48, C165 → #50.
> - **Word polynomials and Newton chains** are [Dossier #40](./formal-languages-and-word-polynomials.md) (C148).
>   - §148.2 already proves that one convex chain of \((j,i_j)\) gives both local Newton polygons, the face-to-root-valuation dictionary, and single-face (including Eisenstein) irreducibility. The slope count in §183.2 below re-derives that dictionary at the prime 2 for \(R=A(2,X)\).
>   - §148.3 already gives a deterministic factorization census through \(S=16\). It also gives a critical-line primitive family with \(D\nmid Q\) and rational cycle minima above any floor, which is the template for the height-floor step of the joint construction below.
>   - **New here:** the discriminant valuation law and its equality criterion, the elementary-divisor algorithm at every prime, the mod-3 bound, the joint area–valuation theorem, and every Galois-group statement.
> - **The seven marked curves.** Their Newton polygons (identical \(p187\) vertex list, interior count 66) are in [Dossier #45](./strategic-games-and-tropical-amoebas.md) (C160).
>   - Torus smoothness, absolute irreducibility, simple face roots, \(g=I\), the genera \(1,15,66,5,5,3,3\) and the example \(v=(u-1)^2\) are [Dossier #48](./diophantine-geometry-and-affine-group.md) §163.4 (C163). The "independent smoothness and genus certificate" of §184.2 is a **re-derivation**.
>   - #48's "main separation" (marked local tests and high genus against integrality) is the pattern of the joint construction.
>   - **New here:** the derivative mixed volumes, the exact resultant exponent ranges, the contact formula \(N(F,G)=M(\Delta,U)-\sum_Ec_E(G)\), the torus intersection matrix, and the polar law in every direction.
> - **First descent** is [Dossier #50](./acsv-terras-and-coarse-geometry.md) §165.1 (C165).
>   - It already has the active lengths and the exact growth \(c_n\asymp R^{-n}n^{-3/2}\) with \(R=a^ab^b\), equivalently \(B^kk^{-3/2}\) below.
>   - The half-slope Catalan formula \(c_{2j+1}=\binom{2j}j/(j+1)\) is a **duplicate**.
>   - **New here:** the three ceilings F, T, H as polytopes, face counts, volumes, the volume gap \(e^{-a}/(1-a)\), the Narayana refutation, and unimodality of \(h^*\).
> - **Gate-0 controls are standard repository controls, not new theory.**
>   - The high swap \(h=(4^r-1)/3,\ b=(4h-1)/3\) is in Dossiers #50 (Gate 0), [#56](./quantum-info-and-optimal-transport.md) and [#57](./itinerary-permutations-and-rational-base.md). It is **not** Test 97, which is Continent 71 (`E3`).
>   - The \(\{1,7\}\) ray is from Dossiers #43 and #44.
>   - CF1 reaching 1 and the shifted CF offsets 13, 31, 35 are in Dossier #57.
> - **New relative to the repository, with no overlap found:**
>   - control and census Galois groups, including \(F_{20}\);
>   - the infinite Christoffel classification;
>   - local and wild ramification of \(R_{p187}\);
>   - the denominator Kummer tower and the odd-multiplicity primitive-divisor rank theorem;
>   - staircase Ehrhart theory and unimodality;
>   - the successive-minima theory of \(\Lambda_{S,K}\) and the corridor theorem;
>   - the joint 7-adic construction.
>
> **External dependency map (`[R]`, `E6`).**
> - **No load-bearing external theorem beyond textbook material.** Every \([R]\) statement below is either standard or re-proved inline.
> - **Local fields, standard:**
>   - J.-P. Serre, *Local Fields*, GTM 67, Chapters III–IV (different, ramification groups, Hasse–Arf);
>   - A. V. Sutherland, MIT 18.785 (Fall 2021), Lecture Notes 10 and 12.
> - **Polytopes and positivity:**
>   - J. Pitman and R. P. Stanley, *A polytope related to empirical distributions, plane trees, parking functions, and the associahedron*, Discrete Comput. Geom. 27 (2002), arXiv:math/9908029 (Kreweras and volume determinants).
>   - W. Thawinrak, *Preorder-filter polytopes: lattice-point enumeration, magic positivity, and beyond*, arXiv:2612.13314 (December 2026). Its Theorem 1 is magic positivity of \(Q_\tau(\mathbf 1,\mathbf v)\) for every preorder \(\tau\) and every \(\mathbf v\ge0\). The positivity lemma of §184.1 is the corresponding staircase case, with increments \(M_j=r_j+v_j\). This is **attribution only**: the lemma is proved inline.
>   - N. Avila, L. Ferroni and A. H. Morales, *Luck and magic for Pitman–Stanley polytopes and parking functions*, arXiv:2603.19194. Their Theorem 1.1 needs **strictly positive** increments, and their Example 3.2 shows it fails with a zero increment. It therefore covers the \(q=5,4\) staircases but **not** \(q=3\), whose caps repeat. Real-rootedness at \(q=3\) stays \([H]\).
> - **Toric curves:**
>   - H. F. Baker (1893), the interior-point genus bound;
>   - A. G. Khovanskii, *Newton polyhedra and the genus of complete intersections*, Funct. Anal. Appl. 12 (1978), equality for nondegenerate curves;
>   - a convenient statement is W. Castryck and F. Vercauteren, *Toric forms of elliptic curves and their arithmetic*, J. Symbolic Comput. 46 (2011).
> - **Classical tools:** Dedekind/Frobenius cycle types, the Minkowski–Hermite discriminant bound, Kappe–Warren quartic resolvents, Kummer theory of multiquadratic fields, the Bernstein–Kushnirenko mixed area, Pick's theorem, the Lenstra–Lenstra–Lovász and Hermite–Korkine–Zolotarev reductions, Fincke–Pohst enumeration, and Weyl equidistribution.
>
> **Corrected numerical summary (`E5`, `E7`).** Where these differ from summaries elsewhere in the repository, they take precedence.
> - **Discriminants.** The elementary-divisor discriminant algorithm is exact at **every** prime; the \(a_0\) term appears only at \(p=2\). The \(S\le12\) discriminant census ranges over all \(2^S-S-1\) binary words of weight \(K\ge2\) (`M8`). The joint area–valuation counts range over odd-initial words with \(S\le9\).
> - **Marks.** The marked values are \(R(3)=P(2)=Q\) for \(q=3\), and the marked torus point of \(F\) is \((u,v)=(2,q)\).
> - **Tower field.** The tower is \(\mathbb Q(\{\sqrt{|2^S-3^K|}\})\), and it is totally real (`M10`).
> - **Two-run family.** \(S_n\) is **proved** for odd \(n\ge3\). Frobenius certificates also exist for even \(n\le25\), but no proof for even \(n\) is claimed (`M20`).
> - **Successive minima.** The signed-digit successive-minima recurrence and multiplicity rule are stated for the **unweighted** lattice, for all \((S,K,q)\). Weighted lattices need the variant in §184.3 (`E5`). The 22 certificate rows are proved by HKZ certification and enumeration.
> - **Euclidean collapse.** The statement is a **refutation of the proposed Euclidean-collapse conjecture** along the critical corridor (density one). It is not a statement about cycles.
> - **Staircase unimodality.** Unimodality of \(h^*\) is proved for all active lengths and all three ceilings at \(q=3,5,4\). Real-rootedness is proved at \(q=5,4\), and at \(q=3\) only for the 90 tabulated cases.
> - **Overcount.** The largest mixed-area overcount among the seven curves is 7, attained by \(q13,q17\), where the mixed area is 17 against an actual count of 10.

**Continents 183 and 184 · Mathematical report and exact certificates**

**Verdict [P][H].** Both proposed global contradiction engines fail Gate 0. The positive-integer Collatz conjecture remains open. These are manuscript proofs and finite computations, refereed in Stage 2. No Lean proof is part of this result.

**Reading key.** [P] gives an argument in the text. [C] marks an exact finite certificate, including every literal numerical output block. [R: source] identifies an input, convention or prior result. [H] marks a proposal or open question. With multiple tags the proof applies to the indicated inputs. No finite table is extrapolated to an infinite family. Literal certificate blocks are reproduced unchanged from the replay; referee clarifications of their semantics appear in the surrounding text.

### Findings at a glance

* **[P][C]** All ten control polynomials have full symmetric groups in their respective degrees. The 187 pair gives \(S_{16}, S_{22}\). On its R splitting field at 2 the wild subgroup has order four. The full small-word census includes a solvable affine quintic. One family with two runs gives \(S_n\) in every odd degree \(n\ge3\), while an infinite Christoffel family gives irreducible imprimitive examples.
* **[P][C]** The denominator tower through 40 has rank 742. Its 20 pair collisions account for only part of the kernel. Explicit primitive primes with odd multiplicity give unbounded rank without a squarefreeness hypothesis.
* **[P][C]** The first-descent ceiling and the two proposed ceilings are distinct. In intrinsic volume all have the same exponential gap from the discrete count, with base \(e^{-a}/(1-a)\) per active-clock step. The half-slope numerator is generally different from the Narayana polynomial. The numerator is unimodal for all three tested slopes at every active length.
* **[P][C]** Two sharp area inequalities link the Newton bounds for both discriminants to the same cycle polygon. Each marked polygon has interior count equal to genus. Mixed area can strictly exceed the actual intersection count. Exact signed-digit recurrences give all successive minima of the unweighted congruence lattice for every length S and weight K; the weighted lattices use a stated variant (`E5`). The proposed Euclidean collapse conjecture fails even along positive critical lengths with relative gap tending to zero.
* **[P]** The final construction combines arbitrary marked 7-adic depth, large minimum height of the rational orbit, full symmetric group and large last lattice minimum, yet fails complete divisibility.

The sections proceed from Gate 0 to the Galois and local calculations, the radical tower, staircases, curves, lattices, the joint construction, the filter audit and replay. Numerical certificates follow their proofs or the definitions that decode them.

## 0. Gate 0 • two proposed contradictions

[R: frozen Statement, definitions step, iter and Conjecture] [P] Use the sampled map on positive integers, dividing by two on even inputs and sending odd inputs to \((qx+d)/2\). At \((3,1)\) this skips only even intermediate states, hence preserves hitting 1. A failure either eventually cycles away from 1 or eventually leaves every finite set, since any repeated state forces periodicity from then on. Count time in sampled steps, positions from zero, ones in chronological order starting with index \(j=1\). Set
\[
 A=\sum u^{i_j}v^{K-j},\quad R=A(2,X),\quad P=A(X,q),\quad Q=A(2,q),\quad D=2^S-q^K,\quad N=|D|,\quad F=dA+x(v^K-u^S).
\]
Appending 0 preserves Q and appending 1 sends it to \(qQ+2^S\). Thus \(2^S x_S=q^Kx+dQ\), and closure requires \(Dx=dQ\). Conversely the odd-denominator rational \(dQ/D\) follows that word for odd q,d. Reduction modulo two forces the first bit and cyclic rotation gives the same argument at the next state.

**183 [H]** Encode a primitive positive cycle by both marked roots modulo \(M=N/\gcd(N,d)\) and the quadratic characters of primes dividing M. A win would force \(M/\gcd(M,Q)\ge L(K)\to\infty\) on every remaining candidate after the other constraints, against exact value 1. Try to obtain this by a fixed-point-free Frobenius among the prime factors, or sufficiently many missed prime powers. For escape the analogous target is an unbounded lower bound on the least positive lift of every nested escaping parity itinerary, against a fixed starting integer.

**184 [H]** Encode closure by a power-of-two vector in a specified lattice slice and the marked torus point of F. Seek a lower bound growing beyond the allowed radius of that slice's ordered power vectors, or zero intersections with the marked condition. For escape seek a count below one of actual surviving starts up to any fixed bound, using staircase volumes. The distance from the nearest lattice point to the allowed set would have to grow against zero, even when there are many ambient points.

**Gap ledger and decision [P]** (1) A splitting field supplies possible cycle types. It does not prescribe Frobenius at the particular primes in M, still less the designated residue and its lifts. A permutation with a fixed letter is compatible with a full symmetric group. (2) A lattice minimum tests all vectors. Neither it nor a mixed area forces avoidance of one marked vector or point. (3) There is no closure modulus on an open prefix. Even coefficient descent need not give actual descent, as the affine correction at the trivial cycle shows. Every finite prefix has a unique start class modulo \(2^S\) for fixed odd q,d, by induction, since changing a lift by \(2^S\) preserves its S bits and changes the endpoint by the odd number \(q^K\). No passage from these counts to the one infinite positive lift is supplied. **Kill both global proposals.** These gaps concern the proposed implications only. A new theorem special to the simultaneous marked congruences and the constant positive offset could change the verdict.

### Adversarial controls [P][C]

```text
label word q d x D Q M gcd(M,Q) F(2,q)
base 10 3 1 1 1 1 1 1 0
m5 110 3 -1 5 -1 5 1 1 0
m17 11110111000 3 -1 17 -139 2363 139 139 0
p187 111111011101101001011110000 3 5 187 5077565 189900931 1015513 1015513 0
q13 1110000 5 1 13 3 39 3 3 0
q17 1100100 5 1 17 3 51 3 3 0
f2 11100 3 1 1 5 19 5 1 14
f4 11001 3 1 1 5 31 5 1 26
CF 1 1
CF 13 1 7 2
CF 31 1 14 7 11
CF 35 7 21 14
swap 6760803201217223474649083762005 9014404268289631299532111682673 10141204801825835211973625643008 13521606402434446949298167524010
ray 256 120 8116347118510932544332729297155054716379756620578850303906342299116068440365
7-adic family r n0 S0 n mod 7
1 1 1 1
2 31 19 3
3 283 103 3
4 577 691 3
5 4693 1720 3
6 4693 37735 3
7 609745 88156 3
8 2021533 441103 3
9 6962791 441103 3
critical samples n S Nmod343 Qmod343
27331 43321 0 0
```

[P] On each integer cycle both evaluations equal Q, and the points satisfy the signed equation and lattice condition simultaneously. The minus cycles kill a sign-blind conclusion. For 187 the factor 5 really drops out, while the remaining modulus is over a million. The two quintupling examples have the same \(S,K,D\) with different supports. At a good prime dividing M, lacking a degree-one factor does exclude that particular word. Requiring a fixed letter is weaker than requiring the marked letter. At a bad prime one must work with actual roots. The dual conditions are two presentations of the same scalar test. The entries f2,f4 are failed markings with positive rational closures. The replay recomputes each integer cycle up to its first repeat and checks parity also on the rational trials.

[P] In the carry-free rows, masks represent polynomials mod 2 with bit j at degree j. Replace 2 by t, 3 by \(1+t\), and addition by XOR. The listed cycles at offsets 13,31,35 test the same formal word composition without integer carries. The last avoids 1. In CF1 each nonconstant odd state has the order at t of \(f+1\) reduced by one at an odd step, since the new value plus 1 equals \((1+t)(f+1)/t\). An even step then lowers degree, proving convergence to 1 for every nonzero start. Thus equality of the parity encoder does not give equality of the dynamics. The integer field and lattice theorems do not assert a characteristic-two analogue.

[P][C] For \(r=52\) set \(h=(4^r-1)/3>2^{71},\ b=(4h-1)/3\). Both are odd. The condition \(r\equiv1\bmod3\) makes b an integer, since \(h\equiv r\bmod3\) (`M1`). Swap the images \(T(h)=4^r/2,\ T(b)=2h\). This preserves indegrees and creates the sampled cycle \(h,2h\), with exactly the trivial word 10, so every word-only test of it is identical. The new odd step at h has offset h. This is an unbounded-offset family as r increases. The old and new images can all be kept outside any fixed inverse neighborhood of 1 by increasing r, since each old inverse step multiplies a label by at most two. This is the standard repository high swap [R: Dossiers #50 Gate 0, #56, #57]. It is not Test 97, which concerns slot surjectivity (`E3`).

[P][C] Separately start an odd ray at h. At its successive labels alone use 7 on residue 1 mod 4 and 1 on residue 3 mod 4. Elsewhere keep 1. The images are odd and exceed \(3x/2\). This defines a consistent function, with \(O(\log X)\) edits through X. The replay checks 256 steps. Its all-ones prefixes have the abelian one-run data and satisfy every coefficient-survival test. The swapped and sparse maps change the affine sum to \(\sum_j d_j q^{K-j}2^{i_j}\). Applying the constant-d formula after the change would be an error. A fixed-depth empirical statistic of bounded parity windows changes on at most \(O_k(\log X)\) starts through X for this ray, by the bounded inverse branching of the original map up to the first edit.

[R: Methodology and Status, Tests 196–207, §2] The recent controls cover real and complex interpolation, coding, graph and stopping observables, Hamiltonian and operator invariants, adelic randomization, groupoids, local dynamics, percolation, channels and transport. The proposed contradictions still lack a pointwise positive lift. C148 (Dossier #40) already studied word polygons, Newton chains and irreducibility, C160 (Dossier #45) amoebas and the seven polygons, C163 (Dossier #48) smoothness and geometric genus, and C165 (Dossier #50) the first-descent series. The crosswalk in the header lists the exact overlaps. The computations below target the arithmetic of the splitting fields, the lattice and the polytope, with independent checks where the results intersect.

## 183.1 · One gap can change the whole group

### One run and its periodic relatives [P]

For \(c\ne0\) put \(H_K(X,c)=(X^K-c^K)/(X-c)\). A contiguous block starting at \(i_1\) gives
\[
 2^{-i_1}R=H_K(X,2),\qquad X^{-i_1}P=H_K(X,q),\qquad
 H_K(X,c)=\prod_{d\mid K,\ d>1} c^{\varphi(d)}\Phi_d(X/c).
\]
Indeed the geometric sum lists the coefficients in each case and the nonidentity K-th roots of unity partition by exact order. Both splitting fields equal \(\mathbb Q(\zeta_K)\), with group \((\mathbb Z/K)^\times\). To recall why the full unit group occurs, let f be the monic minimal polynomial of a primitive root. If raising that root to a prime exponent p with \(p\nmid K\) took it to a different irreducible factor g, then \(f\mid g(X^p)\). Reducing mod p would give a shared factor of f and g, impossible by separability of \(X^K-1\) there. Iterate over the prime divisors of each positive unit representative. Monic integrality follows from integrality of roots and rational coefficients.

[P] Write \(n=K-1\). The signed discriminant of the core is
\[
 \operatorname{disc} H_K(X,c)=(-1)^{n(n-1)/2}K^{K-2}c^{n(n-1)}.
\]
For c=1, at each root \(\xi\) the derivative is \(K\xi^{-1}/(\xi-1)\). Their product is \(K^{K-2}\) by the constant term and the value K at 1. Scale differences for general c. Multiply the R answer by \(2^{(2n-2)i_1}\). For P the discriminant is \(\operatorname{disc}H_K(X,q)\) if \(i_1=0\), that value times \(q^{2n}\) if \(i_1=1\), and zero if \(i_1\ge2\) because of the repeated zero (`M2`). The field is unchanged. One-run irreducibility of the core holds exactly at prime K.

[P] A block u of length s, weight \(k>0\), repeated r times gives
\[
 R_{u^r}=R_u\frac{X^{kr}-2^{sr}}{X^k-2^s},\qquad
 P_{u^r}=P_u\frac{X^{sr}-q^{kr}}{X^s-q^k}.
\]
This is the same geometric sum over blocks. The extra factors have solvable splitting fields, since after adjoining the appropriate roots of unity only radicals of rational numbers remain. Solvability of the whole field still requires solvability for u. At k=1 with \(i_1=0\), the R field is again cyclotomic of order r. Repetition alone is no irreducibility argument.

### Two runs of unbounded degree [P]

Put ones at \(0,2,3,\ldots,n+1\) and follow by at least one zero to keep both runs distinct even cyclically. For **every odd \(n\ge3\)** the group of R is \(S_n\). Both cores are irreducible for **all** \(n\ge2\) when q is prime. In fact
\[
 2^{-n}R(2Y)=f(Y)=Y^n+2\sum_{j=0}^{n-1}Y^j,\qquad
 q^{-n}Y^{n+1}P(q/Y)=Y^{n+1}+q\sum_{j=0}^{n-1}Y^j.
\]
Each is Eisenstein at the indicated prime. A proper monic factorization would reduce to two powers of Y, forcing both constants divisible by that prime and the constant term by its square (`M3`). The first also generates a totally ramified extension at 2 since each root has valuation \(1/n\) (the two least term valuations must tie).

[P] For any odd prime p the derivative of \((Y-1)f=Y^{n+1}+Y^n-2\) is \(Y^{n-1}((n+1)Y+n)\). Zero is never a root of the polynomial. The only possible multiple root is a single double root. When p divides one of the consecutive integers there is none. Thus odd-prime inertia acts trivially or by just one transposition, since it preserves each residue of the roots. Let U be generated by all these inertia groups, a normal subgroup. Its orbits are blocks. If there are b blocks, a root field contains the degree-b field fixed by its block stabilizer. This field is unramified at every odd prime, since U acts trivially on the blocks. At 2 it is totally ramified and, for odd n, tame since \(b\mid n\). Its absolute discriminant would be \(2^{b-1}\). Here and below we use the elementary local-field facts specified in the local section. In particular in a totally ramified degree-b extension a uniformizer has Eisenstein polynomial and integral power basis. For odd b at 2, with valuations normalized by \(v(\varpi)=1\), the leading derivative term has valuation \(b-1\) and all other terms have higher valuation, giving the asserted exponent.

[P] This discriminant is impossible for odd \(b\ge3\). With l complex pairs the embedded integer lattice has covolume \(2^{-l}\sqrt{|\Delta|}\), by passing from conjugate rows in the embedding determinant to real and imaginary parts. The ball \(\sum |x_i|+2\sum|z_j|<t\) has volume \(2^{b-2l}(\pi/2)^l t^b/b!\) by integration in polar coordinates. If its volume exceeds \(2^b\) times covolume, two points in its half-sized copy coincide modulo the lattice by integration over a fundamental domain. Their nonzero difference in the ball has absolute norm less than \((t/b)^b\), impossible for \(t=b\). Thus
\[
 \sqrt{|\Delta|}\ge (\pi/4)^l b^b/b! >2^{(b-1)/2}.
\]
For the strict bound replace \(\pi/4\) by \(3/4\), l by \((b-1)/2\), start at 3 and use \((1+1/b)^b\ge2\) at each increment. Therefore U is transitive. The edges of its generating transpositions form a connected graph, and conjugating along paths produces every transposition.

[P] For a variable gap with two runs at \(0,a+1,a+2,a+3\), \(a>0, 3\nmid a\), scaling gives \(Y^3+A(Y^2+Y+1)\), \(A=2^a\). The single root valuation \(a/3\) forces irreducibility. The discriminant \(-A^2(3A^2-14A+27)\) is negative, giving precisely \(S_3\), solvable. With runs at \(0,1,a+2,a+3\), the core scales to \((Y+1)(Y^2+2^a)\), always quadratic splitting field. Further infinite **irreducible imprimitive** families follow below, and adding \(t(j-1)\) to all positions scales roots by \(2^t\). Thus every non-\(S_n\) case of the census (types \(C_4,V_4,D_4,F_{20}\)) also persists at infinitely many distinct gap vectors (`M4`).

### Galois groups over the rationals

**The control jump [P][C].** All ten control polynomials are irreducible with full symmetric group, including the trivial group in degree one. In the order m5, m17, p187, q13, q17 the degrees of the pairs \((R,P)\) are
\((1,1),(6,7),(16,22),(2,2),(2,4)\).
For example the reductions of \(R_{\rm p187}\) at 7, 37 and 67 have degree patterns \((16),(1,15),(1,2,13)\). The thirteenth power of the last permutation is a transposition. For its dual, use 23, 257 and 61, raising the last permutation of type \((2,3,17)\) to power 51. On this very cycle, \(M=71\cdot14303\). Both primes give the same pattern \((1,2,13)\) on R, with the unique fixed root precisely 3. The discarded prime 5 gives \((5,11)\), illustrating exactly what the offset changes. The two polynomials can therefore exhibit maximal symmetry while simultaneously meeting the marked congruences.

**Certificate lemma [P].** Let f be monic integral of degree n. At any prime p with \(\gcd(f,f')=1\) after reduction, the irreducible factor degrees give a cycle partition in its rational Galois group G. Here is a proof to specify fully the use of Dedekind factorization. Label the roots \(a_i\). The polynomial
\[
 \prod_{\sigma\in G}\left(Y-\sum_i X_i\sigma(a_i)\right)
\]
has integer coefficients by integrality and G-invariance. Reduce at a prime over p. The reduced roots stay distinct. Frobenius on the coefficient field fixes the product and permutes its monic linear factors, so on the tuple from the identity it acts by some element of G. A root of degree r over the prime field has Frobenius orbit length r, since the orbit polynomial is defined over the prime field and all members have the same minimal polynomial. The degree extraction rule follows from \(X^{p^j}-X=\prod_{d\mid j}\prod(\text{monic irreducibles of degree }d)\) over \(\mathbb F_p\) (`M5`). For increasing j compute
\(\deg\gcd(f,X^{p^j}-X)\), subtract the sum of previously found degrees dividing j with multiplicity and divide by j. This gives the number of degree-j factors. Once the remaining degree is positive and less than \(2(j+1)\), only one factor remains.

[P] For \(n\ge2\), the three tests are a single n-cycle, a fixed letter with an \((n-1)\)-cycle, and a single 2-cycle with all other cycles odd. The first forces transitivity and irreducibility. The second gives transitivity of a point stabilizer on the other letters, hence double transitivity. Raising the third to the least common multiple of its odd lengths yields a transposition, whose conjugates then contain every transposition. This proves \(G=S_n\). For \(n=2\) the second test is the identity. The Vandermonde changes by the sign character, so a nonzero square discriminant characterizes containment in \(A_n\), with equality requiring another argument.

#### An infinite Christoffel classification [P]

Use the upper mechanical word with \(i_{j+1}=\lfloor jS/K\rfloor\) for \(0\le j<K\). At coprime parameters this is the Christoffel convention used here. Each such word is also a prefix of an irrational mechanical word, by perturbing \(K/S\) slightly downwards in the increments of the ceiling function. Take \(S=3m+2, K=2m+1, m\ge1\), so the positions are \(0,1,3,4,\ldots,3m\). Then R is irreducible **if and only if**
\[
 m\not\equiv 2\pmod4,\qquad m\not\equiv9\pmod{12}.
\]
All irreducible cases with \(m\ge2\) are imprimitive. In the two exceptional progressions a quadratic or quartic respectively splits off, leaving an irreducible quotient. These assertions concern unbounded degrees.

[P] To prove this, scale to
\[
 G_m(y)=4^{-m}R(2y)
 =\sum_{j=0}^m 2^{m-j}y^{2j}+\sum_{j=0}^{m-1}2^{m-1-j}y^{2j+1},\quad
 (y^2-2)G_m=y^{2m+2}+y^{2m+1}-2^m y-2^{m+1}.
\]
With \(y=\sqrt2 z\), divide by \(2^m\) to obtain \(\sum_{j=0}^m z^{2j}+2^{-1/2}\sum_{j=0}^{m-1}z^{2j+1}\). Neither sign of 1 is a root in z. For \(z=e^{i\theta},0<\theta<\pi\) the zero equation becomes
\(\sqrt2\sin((m+1)\theta)+\sin(m\theta)=0\).
At \(\theta=(j+1/2)\pi/(m+1)\) for \(j=0,\ldots,m\), signs alternate. The m roots so found and their conjugates exhaust the degree. Thus the roots are simple, all of modulus \(\sqrt2\) in y, paired by \(y\mapsto 2/y\). In X the pairing is \(X\mapsto 8/X\), giving the claimed blocks.

[P] Normalize a valuation above 2 by \(v(2)=1\). Exactly one root is a unit, since the reduction is \(y^{2m-1}(y+1)\). None has \(0<v(y)<1/2\), as the term \(y^{2m+1}\) would have strictly least valuation in the four-term identity. Every rational irreducible factor missing that unique unit has all its roots of valuation at least \(1/2\). For each such root, \(z=y/\sqrt2\) is integral. Indeed all conjugates are integral at the chosen valuation and all odd primes, so its monic minimal polynomial has integral coefficients. All conjugates have modulus one. The minimal polynomials of all positive powers have bounded degree and bounded integer coefficients by elementary symmetric functions. Finiteness forces repetition of powers. Conversely a root with z a root of unity cannot belong to the unit factor, since every conjugate of y then has valuation \(1/2\).

[P] For torsion z the four-term identity gives
\[
 \sqrt2 (z^{2m+2}-1)=z(1-z^{2m}).
\]
Neither side vanishes. For a nontrivial root of unity w, \(v(1-w)=0\) when the order has odd part greater than one, because reduction is injective on odd-order roots (the polynomial of that order has simple reduction) and roots of 2-power order reduce to 1 (`M5`). At order \(2^a\) the valuation is \(2^{1-a}\), by evaluating \(T^{2^{a-1}}+1\) at 1 and noting that odd powers give the same valuation by the geometric sum.

[P] If z has nontrivial odd part, this part must divide m, since the right side has positive valuation, so \(z^{2m}\) has trivial odd part and the odd part of z divides 2m. Hence it does not divide \(m+1\) (`M5`). Thus \(v(1-z^{2m})=1/2\), making \(z^{2m}\) a primitive fourth root. Taking complex absolute values forces \(|z^{2m+2}-1|=1\), so \(z^{2m+2}\) is primitive of order six. Their quotient \(z^2\) has order twelve. This gives \(m\equiv3,9\bmod12\) and \(m+1\equiv2,10\bmod12\), whose simultaneous solution is \(m\equiv9\bmod12\). If z has order \(2^r\), the right valuation must exceed \(1/2\), thus equals 1. The left then requires \(v(1-z^{2m+2})=1/2\). Consequently \(r=2+v_2(m)=3+v_2(m+1)\), giving \(m\equiv2\bmod4, r=3\).

[P] Sufficiency and exact factors now use periodicity of the last displayed identity in m at each candidate z. In y the order-eight and order-24 conditions on z give \(y^4+4=0\) and \(y^8-4y^4+16=0\), respectively. The two monic gcds are
\[
 \gcd(G_2,y^4+4)=y^2+2y+2,\qquad
 \gcd(G_9,y^8-4y^4+16)=y^4+2y^3+2y^2+4y+4.
\]
For direct division, the successive nonzero monic remainders in the first computation are y times the answer and the answer. In the second they are
\(y^7+y^6+y^5+2y^4-2y^3-4y^2-4y-8\),
\(y^5-2y^3-4y-8\), then the answer. The quadratic has field \(\mathbb Q(i)\). For the quartic, \(y+2/y=-1\pm\sqrt3\), and the two quadratic discriminants are \(-(1\pm\sqrt3)^2\). Thus it is irreducible with field \(\mathbb Q(\sqrt3,i)\). The argument with the unique unit proves irreducibility of the remainder in every case.

[P][C] In the table, \(B_m=C_2\wr S_m\) in its action on m pairs. At \(m=3,4,5\) the Galois group is exactly \(B_m\). Compute the monic h by \(R=X^m h(X+8/X)\), verified by descending coefficient subtraction. The h rows certify \(S_m\) on pairs. A transposition on the original roots must flip a single pair. Conjugation gives all m independent flips, proving equality. At \((8,5)\), the star instead indicates the reducible \((X^2+4X+8)(X^2-2X+8)\) with independent quadratic fields of square classes \(-1,-7\). Every displayed Christoffel R example extends to infinitely many coprime lengths \(S+tK\), \(t\ge0\), because the new R is \(2^{t(K-1)}R(X/2^t)\). There is no claim here of a universal group for arbitrary Sturmian factors.

#### Complete finite classification [P][C]

[P] Translate each support to start at 0. This divides R by a nonzero rational scalar. For fixed K, enumerate in lexicographic order all \((K-1)\)-subsets of \(\{1,\ldots,11\}\) following the initial zero. A normalized support ending at b contributes \(\max(0,S-b)\) words at length S. Rows labeled \(S=0\) are counts of normalized supports, each counted once.

[P][C] Of 1,012 supports, 157 are reducible, 818 have full symmetric group and **37 irreducibles have smaller group**. These consist of two cyclic quartics, four quartics with Klein four group, thirty dihedral quartics and one affine quintic. No irreducible in the census has exactly the alternating group. The replay checks each irreducible's discriminant by the signed Sylvester determinant, with square exactly in the four Klein cases.

[P] The small irreducibility check is exhaustive. A proper factorization in degrees two through five has a monic integral factor of degree one or two, of degree one alone needing testing below degree four. A linear factor must have root \(-2^a, a\ge0\), dividing the constant. For a possible quadratic \(X^2+bX+c\), enumerate signed divisors c of the constant and signed divisors z of \(f(1)\), and put \(b=z-1-c\). Exact division settles each candidate. A certified n-cycle already rules out factorization.

[P] For \(f=X^4+aX^3+bX^2+cX+d\), the pairings of roots yield the three distinct sums of paired products \(r_1r_2+r_3r_4\) and its two variants. Their differences are products of differences and expansion gives their cubic
\[
 T^3-bT^2+(ac-4d)T+4bd-a^2 d-c^2.
\]
Three rational roots force the transitive group into the pairing kernel, the Klein four, hence equality. A rational root gives containment in a pairing stabilizer of order eight, dihedral \(D_4\). A 4-cycle and transposition then force equality, since the cyclic order-four subgroup has no transposition. In the two arithmetic progressions the roots are scaled nontrivial fifth roots of unity, giving \(C_4\).

**The affine exception [P][C].** At support \((0,2,6,7,8,10)\), \(4^{-5}R(4X)=X^5+X^4+4X^3+2X^2+X+1\). For a pentagon on its five roots define \(V=(\sum_{\rm edges}r_i r_j-\sum_{\rm diagonals}r_i r_j)^2\). There are six unordered pairs of complementary pentagons. To enumerate them, fix the first vertex and make the least of the remaining four the next vertex, uniquely choosing a cycle and its direction. The six values, distinct as complex numbers because they are distinct modulo the listed primes, form a monic integral resolvent by symmetry (`M6`). At each listed split prime all six are distinct modulo p and one equals 52. Each complex root has modulus at most 5 by the geometric sum bound on the lower coefficients, so \(|V|\le62500\). The product of the listed distinct primes exceeds \((62500+52)^6\). Hence the integer resolvent at 52 vanishes and the corresponding complementary pair is unique. Its stabilizer has order \(120/6=20\), realized by \(x\mapsto ax+b\) on the five labels modulo 5, with nonzero a, taking differences \(\pm1\) to \(\pm1\) or \(\pm2\). The 5-cycle and 4-cycle force order divisible by 20. This proves the exact group \(F_{20}=\mathrm{AGL}(1,5)\), even though no transposition exists.

**Certificate key [C].** A prime followed by dotted degrees denotes a squarefree reduction, and “bad” a common factor with the derivative. All displayed Christoffel duals use \(q=3\). In the exhaustive lists each three-letter code gives primes for the three tests in order, with A through Z decoding as shown. Each letter is the least prime realizing its test (`M6`). Frobenius patterns alone cannot prove the four \(V_4\) quartics irreducible, because every reduction has type 1.1.1.1 or 2.2. For them the exhaustive divisor search of the preceding paragraphs is essential. A dash triple identifies a reducible support and a star triple refers to the explicit exception list. Enumerate in the lexicographic order specified above across line breaks, restarting at each K. The final table is the modular pentagon calculation.

```text
control polynomial degree group | test primes | primes in N
m5 R 1 S1 | 2:1 | -
m5 P 1 S1 | 2:1 | -
m17 R 6 S6 | 3:6 5:1.5 29:1.2.3 | 139:1.1.4
m17 P 7 S7 | 2:7 41:1.6 61:2.5 | 139:1.1.1.1.1.2
p187 R 16 S16 | 7:16 37:1.15 67:1.2.13 | 5:5.11 71:1.2.13 14303:1.2.13
p187 P 22 S22 | 23:22 257:1.21 61:2.3.17 | 5:bad 71:1.1.2.18 14303:1.2.2.2.7.8
q13 R 2 S2 | 5:2 7:1.1 | 3:bad
q13 P 2 S2 | 2:2 7:1.1 | 3:bad
q17 R 2 S2 | 7:2 17:1.1 | 3:bad
q17 P 4 S4 | 2:4 3:1.3 7:1.1.2 | 3:1.3
S K polynomial degree group | test primes
5 3 R 2 S2 | 3:2 11:1.1
5 3 P 3 S3 | 2:3 13:1.2
7 4 R 3 S3 | 3:3 5:1.2
7 4 P 5 S5 | 11:5 2:1.4 43:2.3
8 5 R 4 V4* | 5:1.1.2
8 5 P 6 S6 | 2:6 7:1.5 29:1.1.1.1.2
11 7 h 3 S3 | 3:3 11:1.2
11 7 R 6 B3 | 5:6 43:1.1.1.1.2
11 7 P 9 S9 | 2:9 59:1.8 5:2.7
12 7 R 6 S6 | 7:6 13:1.5 3:1.2.3
12 7 P 10 S10 | 2:10 109:1.9 11:1.2.7
14 9 h 4 S4 | 3:4 11:1.3 53:1.1.2
14 9 R 8 B4 | 3:8 11:2.3.3
14 9 P 12 S12 | 5:12 137:1.11 13:1.2.9
16 11 R 10 S10 | 61:10 17:1.9 29:2.3.5
16 11 P 14 S14 | 13:14 71:1.13 103:1.2.11
17 11 h 5 S5 | 7:5 3:1.4 5:2.3
17 11 R 10 B5 | 13:10 151:1.1.2.3.3
17 11 P 15 S15 | 83:15 29:1.14 13:2.13
21 13 R 12 S12 | 3:12 23:1.11 29:1.2.9
21 13 P 19 S19 | 2:19 103:1.18 89:1.2.3.13
27 17 R 16 S16 | 37:16 7:1.15 3:1.2.13
27 17 P 25 S25 | 197:25 13:1.24 41:1.1.2.3.7.11
41 26 R 25 S25 | 37:25 11:1.24 101:1.2.3.19
41 26 P 39 S39 | 113:39 157:1.38 11:2.37
K S total red S_full C4 V4 D4 F20
3 0 55 4 51 0 0 0 0
3 3 1 0 1 0 0 0 0
3 4 4 0 4 0 0 0 0
3 5 10 1 9 0 0 0 0
3 6 20 2 18 0 0 0 0
3 7 35 4 31 0 0 0 0
3 8 56 6 50 0 0 0 0
3 9 84 9 75 0 0 0 0
3 10 120 12 108 0 0 0 0
3 11 165 16 149 0 0 0 0
3 12 220 20 200 0 0 0 0
largest prime in S witnesses 19
4 0 165 31 134 0 0 0 0
4 4 1 1 0 0 0 0 0
4 5 5 3 2 0 0 0 0
4 6 15 7 8 0 0 0 0
4 7 35 15 20 0 0 0 0
4 8 70 26 44 0 0 0 0
4 9 126 40 86 0 0 0 0
4 10 210 62 148 0 0 0 0
4 11 330 88 242 0 0 0 0
4 12 495 119 376 0 0 0 0
largest prime in S witnesses 23
5 0 330 29 265 2 4 30 0
5 5 1 0 0 1 0 0 0
5 6 6 0 4 2 0 0 0
5 7 21 2 14 3 1 1 0
5 8 56 6 40 4 2 4 0
5 9 126 17 85 6 4 14 0
5 10 252 31 179 8 6 28 0
5 11 462 55 335 10 10 52 0
5 12 792 84 600 12 14 82 0
largest prime in S witnesses 71
6 0 462 93 368 0 0 0 1
6 6 1 1 0 0 0 0 0
6 7 7 5 2 0 0 0 0
6 8 28 15 13 0 0 0 0
6 9 84 35 49 0 0 0 0
6 10 210 72 138 0 0 0 0
6 11 462 138 323 0 0 0 1
6 12 924 231 691 0 0 0 2
largest prime in S witnesses 101
A..Z = 2 3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101
K 3
CDC BEB DGD BCB CEC BEB FDF BCB CFC BDB BCB CDC BEB DGD BCB CEC BEB FDF BCB --- BCB CDC BEB DGD
BCB CEC BEB BDB --- BCB CDC BEB DGD BCB CEC BDB --- BCB CDC BEB BCB CEC BDB --- BCB FDF BCB CEC
BDB BFB FDF BCB CHC BFB BCB
K 4
--- BCC CBB BDD DBB BCC CBB BGG EBB --- BCC --- BCC DCC BCC HDD BCC --- BEE CBB BCC --- BDD CBB
--- BEE ECC BDD DCC BDD --- BCC CBB BDD DBB --- BCC HDD BCC --- BEE CBB --- BEE --- BDD --- BEE
ECC BDD ECC BDD ECC BDD --- BCC CBB BDD DBB BCC BCC --- BCC --- BCC DCC BCC --- BEE CBB BCC BDD
--- BEE ECC BDD --- BCC BCC --- BCC CBB BCC --- BEE CBB BCC DBB --- BDD --- BEE ECC BDD CBB BDD
--- BCC CBB DEE BCC --- BCC CBB BCC --- DCC BDD CBB BCC DEE BCC --- BCC HDD BDD CBB BCC --- BEE
BDD --- BDD --- BCC CBB BDD BCC DEE BDD EBB BCC CBB BDD --- ECC BCC DEE BCC --- BDD CBB ECC BDD
EBB BII FCC BDD DCC BEE EBB BCC BCC ECC BCC CBB BCC IBB ECC BII CBB BCC EDD BDD DBB
K 5
*** DBO BDM CBG BEI LBH BGI CBJ BCO *** BDT ECB BCG CDB BDH BCE DBC *** CBH BCG HBC BFJ DCB BDE
*** BEH BDF DBG BDH CBE BCL CHB BFE BCF DBC BDF BDG --- BCD CDF BFE EIC BCR CEK DBO --- DBJ CEF
FBK BCD ECO BDT *** BCK --- CBG FCD CBH BGK DEC BCL CED HBO BCF BCI CBK *** HBE BCH CBE *** DCB
BCD --- BEG BGE EBF BDM DBJ BCO EDB BCI BCG CBE BET BCO DCE BCF *** BCN HDG DBC ECH HBE BDH ***
BEF CJH DBF BCE BDH IBF BED CBN BCE CHB BFG BCD JBC BDJ BDF EDC BCE *** DBG BCI BCF CBG BDF BCH
CBI CEK EBF GDE CBH CFK GBI *** BCO ECO BCI EDJ BCF --- *** DBC FCD KBG CDH *** *** BDE CBK CDH
HBE PED BCG FBH --- BDG DCB BEF GDB BEH CBI *** DBO BDM CBG --- BCO *** BDT CBP BCE DBC --- BFJ
CBG CBI --- CBK ECH CBD *** BDG --- BCD --- CEK DBO CDF BCD CBD ECB BCH --- BCF FBK BCI CBK ---
*** --- CBE CDK DBF IDE BCO --- JDB BGD CBD CBN BEH --- BGE DBF BFE DBL BCE --- BCD EDB BCI ***
--- BCE CBG BCF --- *** BDJ --- BCJ *** *** *** *** *** --- CBI CEK EBF BCE *** BCO DCG --- BEP
*** CBI BCI DBC *** --- BDG BEH CBI BGI *** *** BCH FCH CBI BCR BHF EBD BCM BFE DBH *** --- CJH
DBE FCJ BGI CDF BCO CBF DCG CBP *** BCF HBK --- BCR --- BDH DBJ BEH --- --- BCE CBF FBC FCH FBK
--- *** DBJ *** *** FBC KBE BDF DBE BFL CBK BCH CDB BDH BCD EBC BDG BEI FDC BCH CDN DBH BCG BCE
CBD *** BCF CBG CIE DBO GDI BCF GBL DEB BFD CBK CBF BEH DBH BCO BDI MBI
K 6
--- FCB CED KCB EDL ECB CEK --- BDW CBF BGJ NBF BDE --- ELB FEC GHB HID --- BCG JBC BCK --- HCB
CDL --- BED --- --- CBG ECG MBF DEN CBI BCG BDW BFD BDC BCE FDC CBD --- CBM BNC BFJ BDF FDE CBL
BCL --- KLB --- CJB FEJ CBD BJG DBE BID JCD DFB FEC EBF BGK MED --- EBC HFC CBF BMF BDE BDL EHF
CBD BFG --- DCB CDR GBI BDE EDH --- CBE BCD --- --- --- GBE GEC GBM EJG --- CBG CIE --- DFE ---
DCG DBE CEG --- CBK CNE --- DFE --- BMD --- BKH OED BKF CBH FCB --- EDB BCF --- BFD CBD LHB BDI
IBF --- DBJ CDZ CGD --- CIE DBC --- HDE BEC --- BCE --- DFB BCF EBD --- FDE BDF --- --- --- CHB
EHO --- BJD DBJ BEK --- FCB --- --- BKE --- EFD CBE --- KBD BCI BCD BKH CGD GBD BCD --- GCB ---
DBF BEC HCP EKC FBG BCE GFD --- HDC CBD --- --- CBH ECS --- CED --- BGH DCH BDC EBJ EDB BCG CBE
CHE ECD BCH --- ECB CEF --- BFJ --- IGD CBF BCE GDE --- FIH --- BGD --- FCB CBH JDB FBD ECB CBF
--- BCG --- BQC EDI CKB DBS DFB FBK EKC BCL CDJ GCB CBF EKF CBE --- GBD HCF CBF --- --- --- CBD
DBC --- CBD CDH --- CBD CDB JBD FCB EBN --- BED DCG PEB DBS CDL GBD CDG GBJ --- CBK EBG ECB CBF
--- CBE BCE BMD BEC BJC BCD CBE --- --- EDC BCK BED BJG GBE GFD BCE BCE --- BCD LBC FCB --- FCB
BDI --- --- BCG BDC BJD --- --- BFC BCH IBD CDB BCF EDB CBE GCB PBI CFN BDC --- DGB JBD CDJ DBE
--- CBE --- --- DBG ICB CBE --- CBF BJD *** BCH FBC FDC BKE BCS --- CIB BDF FCB CBD GDH CBE BCF
CDH --- HCP GDB CGL CBL BFC DBC BCL --- PEB JCD GBF BGE CIE FNC DBG CGD FBE BGC BDI BCF --- DBC
BCI DGR DGB --- DBE BCK --- GCF CBI BFC CEF FBC --- DBF CED FCD --- CGD DBE --- CED BEC --- BCI
--- FCB BGC CBD CFN FCD BGD LDC ICB --- CBD BCG DGR --- DBE BEC LDC CBK SEF KCF BMI CGD LCB GBJ
GEB CBE FEC BDS FDI HIB GBC --- EBC CHF CBF ECI CBG LBG EFB EBC CED CBM BCO BIJ BHF --- DCI BEI
BEC FBK FDB BDH GHB EBC CFI CBD BFI GED LCB CDG EBD BDQ GLI GDJ CBG BCD IDE FBH JGD MDJ BFG LDG
ECB CBG EGF CBG BCD CKI
non-S irreducibles | positions after 0 | quartic resolvent roots or quintic tests | tests
C4 | 1,2,3,4 | 8 | 3:4
C4 | 2,4,6,8 | 32 | 3:4
D4 | 1,2,4,6 | 16 | 5:4 3:1.1.2
D4 | 1,2,5,8 | 32 | 3:4 23:1.1.2
D4 | 1,2,6,10 | 64 | 7:4 3:1.1.2
D4 | 1,3,6,10 | 64 | 5:4 7:1.1.2
D4 | 1,4,5,8 | 32 | 3:4 13:1.1.2
D4 | 1,4,6,7 | 8 | 3:4 11:1.1.2
D4 | 1,5,6,10 | 64 | 7:4 31:1.1.2
D4 | 1,5,8,10 | 16 | 7:4 17:1.1.2
D4 | 1,7,9,10 | -48 | 5:4 23:1.1.2
D4 | 2,3,7,9 | -32 | 3:4 13:1.1.2
D4 | 2,4,7,10 | 64 | 5:4 3:1.1.2
D4 | 2,5,7,8 | 16 | 5:4 7:1.1.2
D4 | 2,6,9,11 | 32 | 3:4 11:1.1.2
D4 | 3,4,7,8 | 32 | 3:4 17:1.1.2
D4 | 3,4,8,11 | -64 | 3:4 13:1.1.2
D4 | 3,5,6,10 | 16 | 7:4 17:1.1.2
D4 | 3,5,6,11 | 16 | 3:4 7:1.1.2
D4 | 3,5,6,7 | 16 | 3:4 13:1.1.2
D4 | 3,5,6,8 | 16 | 5:4 7:1.1.2
D4 | 3,5,6,9 | 16 | 3:4 11:1.1.2
D4 | 3,6,7,8 | 32 | 3:4 13:1.1.2
D4 | 3,6,8,9 | 32 | 3:4 13:1.1.2
D4 | 3,7,8,10 | 64 | 5:4 13:1.1.2
D4 | 3,7,8,9 | -32 | 3:4 13:1.1.2
D4 | 4,5,6,8 | 48 | 7:4 19:1.1.2
D4 | 4,5,9,10 | 64 | 7:4 5:1.1.2
D4 | 4,7,9,11 | 64 | 3:4 13:1.1.2
D4 | 4,8,9,10 | 64 | 5:4 3:1.1.2
D4 | 4,8,9,11 | -64 | 3:4 13:1.1.2
D4 | 5,8,10,11 | 128 | 3:4 7:1.1.2
F20 | 2,6,7,8,10 | 3:5 5:1.4
V4 | 2,3,5,6 | -8 0 16
V4 | 2,3,6,8 | -24 0 32
V4 | 2,3,7,10 | -56 0 64
V4 | 3,5,8,10 | -32 0 64
p | six pentagon values
191 | 46 51 52 67 121 149
211 | 43 46 52 82 107 196
419 | 12 34 52 66 173 186
503 | 52 134 143 170 286 325
521 | 16 45 52 71 81 360
757 | 52 81 189 413 435 448
1171 | 52 323 439 799 945 1059
1283 | 52 124 640 878 1021 1238
1327 | 52 187 517 727 1294 1308
1613 | 52 121 759 960 1519 1532
1777 | 39 52 545 773 944 1305
1873 | 52 314 435 675 1087 1287
```

## 183.2 · Discriminant laws and actual ramification

[R: local foundations] We use normalized valuations \(v_p(p)=1\) unless an integral uniformizer order is specified. Standard inputs are finite extensions of complete discretely valued fields with finite residue field, Hensel lifting, the unramified subfield, inertia, and the different in a tower. See [Sutherland, Lecture 10](https://math.mit.edu/classes/18.785/2021fa/LectureNotes10.pdf), [Lecture 12](https://math.mit.edu/classes/18.785/2021fa/LectureNotes12.pdf) and Serre, *Local Fields*, Chapters III–IV. In particular the local degree is ef, inertia has order e in a Galois extension, and its first higher group is the wild p-part. In a totally ramified extension of degree e, powers \(1,\varpi,\ldots,\varpi^{e-1}\) of a uniformizer form an integral basis by their distinct valuations mod e. The derivative of its minimal polynomial measures the different, equivalently take the product of root differences in this basis. In a tower the different exponents add after scaling the lower one by the upper ramification index. This follows also by multiplying trace-dual bases in the tower.

### A sharp Newton bound and an exact formula without roots [P]

Put \(a_j=i_{j+1}\) for \(0\le j\le n=K-1\). Form the **lower convex hull** of \((j,a_j)\). On a maximal segment \([l,r]\) set
\[
 s=(a_r-a_l)/(r-l),\qquad
 H_{lr}(Y)=\sum_{l\le j\le r:\ a_j=a_l+(j-l)s}Y^{r-j}\pmod2 .
\]
Let \(s_1,\ldots,s_n\) be the slopes repeated by length, in increasing weak order. These are chord averages of the gaps. With ordinary ascending X exponents the plotted slopes have the opposite sign in reverse order. Define
\[
 L=2(n-1)a_0+2\sum_{j=1}^n(n-j)s_j
  =2(n-1)a_0+\sum_{[l,r]}(2n-l-r-1)(a_r-a_l).
\]
Then \(v_2(\operatorname{disc}R)\ge L\), **with equality exactly when every \(H_{lr}\) is squarefree**. Use infinity at zero discriminant.

[P] For a slope s substitute \(X=2^sY\), choosing a compatible root in an algebraic closure, and divide out the smallest coefficient valuation. Reduction gives a monomial times \(H_{lr}\). On the product of linear factors one can normalize each factor separately, as products of nonzero reductions are nonzero. A root of valuation below s contributes a constant, one above s contributes Y, and one at s contributes its reduced linear factor. This proves the slope count, and identifies the residues of the normalized roots with multiplicities. Each difference of roots has valuation at least the smaller valuation and strictly greater precisely for matching valuations and residues. Applying the Vandermonde formula with the leading coefficient gives the result.

[P] A slope of reduced denominator e forces a multiple of e in the relevant ramification index. If all residual polynomials are squarefree these denominators are odd, since an even denominator makes every exponent in the face even. Adjoin the required odd roots of 2 and an unramified field splitting the residual polynomials and containing the needed roots of unity. Each nonzero simple residue lifts uniquely, hence the splitting ramification index is exactly the least common multiple of the denominators. In particular strictly increasing gaps give complete splitting already over \(\mathbb Q_2\) and the formula above with \(s_j=\Delta_j\). Distinct gaps alone do not suffice. Positions \(0,2,3\) give \(X^2+4X+8\), with field \(\mathbb Q_2(i)\), ramified since \(i-1\) is Eisenstein. Equal gaps at \(0,1,2\) give the unramified quadratic field by the simple irreducible face \(Y^2+Y+1\). Even a repeated residual factor need not entail wild inertia, as m17 below demonstrates.

[P] **Gap formula at every prime, including all excess (`M7`).** Put \(c_j=2^{\Delta_1+\cdots+\Delta_j}\), \(c_0=1\), \(c_j=0\) past n. Use
\[
 t_0=n,\quad t_h=-h c_h-\sum_{j=1}^{h-1}c_jt_{h-j},\qquad T=(t_{i+j})_{0\le i,j<n}.
\]
For the elementary divisors of T at p write \(p^{b_i}\), allowing \(b_i=\infty\). Then
\[
 v_p(\operatorname{disc}R)=(2n-2)a_0\,{\bf1}_{p=2}+\sum_{h\ge1}\#\{i:b_i\ge h\}.
\]
This is a finite gap algorithm with a singular stop, even when the first Newton inequality is strict. Indeed the logarithmic derivative of \(\prod(1-\alpha_j Z)=\sum c_j Z^j\) gives the power sums, so T is Vandermonde times transpose. Select an entry of smallest valuation, swap it into the first position, clear its column and row using p-integral operations and recurse. All other entries are its local multiples. This diagonalizes over the valuation ring and produces the \(b_i\) in order. In particular the correction to L can be evaluated by this recursion with no algebraic root approximation.

[P] At 3 an alternative sharp initial bound is
\[
 v_3(\operatorname{disc} R)\ \ge\ r=\deg\gcd\left(\sum_{j=0}^n(-1)^{a_j-a_0}X^{n-j},\ \left(\sum_{j=0}^n(-1)^{a_j-a_0}X^{n-j}\right)'\right)
\]
over \(\mathbb F_3\). Equality holds exactly if the first lift map from the mod-3 kernel to the mod-3 cokernel of multiplication by \(f'\) on \(\mathbb Z_3[X]/(f)\), \(f=2^{-a_0}R\), is invertible. Lift a kernel element, multiply, divide by 3 and project. Changing the lift adds an image. The determinant of multiplication is the product of derivative values up to the usual discriminant sign, by triangularizing over the roots, and the cokernel dimension after reduction is r. In a local diagonalization the lift map is a unit on entries of valuation one and zero on higher ones. This proves the claim and gives the exact higher correction by summing the same elementary-divisor counts for this smaller presentation. A simple mod-3 polynomial splits over the unramified extension of degree the least common multiple of the factor degrees.

[P] **General exact wild test.** For any word even with collisions, use the squarefree monic core first when asking about its field. A finite, potentially expensive refinement is to adjoin its ordered roots successively, dividing out the preceding linear factors at each step. The monic construction gives a free order of rank \(m!\) for squarefree degree m, with generic geometric points all orderings. Over \(\mathbb Q_p\) its factors are copies of the local splitting field, since each coordinate tuple generates it. Enlarge this order at p while some nonzero class \(x\bmod p\) has \(x/p\) integral. This is tested by the characteristic polynomial of multiplication (all conjugates integral iff the coefficients are). Adjoin such an element, using its characteristic relation to span the enlarged order. Each proper enlargement lowers the trace discriminant valuation by at least two by change of basis. If still nonmaximal the finite p-primary quotient has an element of order p, so the stopping rule is exact.

[P] In the resulting product order modulo p take a maximal ideal and its local factor. The residue degree is f and the nilpotence index of its maximal ideal is e, by \(p=(\varpi^e)\) locally. Thus wild inertia has order \(p^{v_p(e)}\). For the whole filtration let permutations of the ordered coordinates act on the order. The stabilizer of that prime is the decomposition group, since the orderings form a regular permutation set and each field factor corresponds to one local Galois orbit. Within it, impose \(\sigma x-x\in\mathfrak p^{j+1}\) for each basis element to get lower group \(G_j\) at \(j\ge0\). These are finite lattice tests, terminating at the identity by faithfulness on the selected field and separation of its valuation. This is an all-word decision rule, of factorial cost in the degree (`M7`). The small local certificate below avoids factorial dimension.

### Joint area and valuation theorem [P][C]

For any odd-initial word of weight \(K\ge2\), nonzero markings d,x and odd prime q, let \(A_2\) be twice the area of the convex hull of the exponent vectors of F. The two bounds are
\[
 A_2+v_2(\operatorname{disc}R)\ \ge\ KS-i_K,\qquad
 A_2+v_q(\operatorname{disc}P)\ \ge\ KS-K+1 .
\]
For equality on either side, require \(K i_j\le Sj\) for all j and squarefreeness of the corresponding residual polynomial on every lower segment, as specified below. These conditions are necessary and sufficient.

[P] Put \(a_0=0\) as above and \(L_R=L\). On the q-adic polygon of P the same chain appears as \((a_j,n-j)\). Its slopes are negative reciprocals of the earlier slopes. In order of increasing root valuation the segments now run from right to left. A segment \([l,r]\) contributes \(a_r-a_l\) roots of valuation \((r-l)/(a_r-a_l)\). Applying the pairwise minimum argument gives
\[
 L_P=\sum_{[l,r]}(r-l)(a_l+a_r-1)
     =L_R+i_K-(K-1).
\]
For the second identity telescope
\((r+l)(a_r-a_l)+(r-l)(a_l+a_r)=2(ra_r-la_l)\).
The residual test for P uses \(\sum_{j\text{ on segment}}Y^{a_j-a_l}\bmod q\), by substituting q to the indicated root valuation times Y. For R use \(H_{lr}\bmod2\). Reversing a residual polynomial has no effect on simplicity because the endpoints are nonzero.

[P] At vertical drop \(t=K-y\) from the top of the polygon the left boundary is zero to \(t=1\), then follows exactly the lower convex interpolation of \((j,a_j)\) at \(j=t-1\). Indeed these are the least abscissas in the convex hull at fixed drop, and adjoining the initial horizontal segment in drop coordinates preserves convexity. Twice its integrated abscissa is \(\sum (r-l)(a_l+a_r)=L_R+i_K\). The right boundary dominates the line \(St/K\), whose doubled integral is SK. The excess E is zero precisely when no point lies to the right of that line. Consequently
\[
 A_2=SK-L_R-i_K+E=SK-L_P-(K-1)+E,\qquad E\ge0 .
\]
Both shortfalls from equality are thus sums of nonnegative geometric and arithmetic terms. In particular this explains the coincidence of the Newton bounds with the two resultant orders at zero for the canonical curves later in the report, independently of possible excess in the arithmetic discriminants.

[C] For p187 the common area term is 146, with no geometric excess, while the two arithmetic excesses are 14 and 6. The final block of the local certificate tests both equalities for every odd-initial word through length nine and both primes 3 and 5. Its last two rows count total words, those satisfying the diagonal bound and those attaining each and both equalities.

### Exact discriminants [C]

Each named row gives R's signed discriminant, L, its 2- and 3-valuations, and faces as slope times length followed by the on-face mask in increasing j. Each dual row gives P's discriminant and its 2- and 3-valuations, also when \(q=5\). The q-adic valuations of the dual appear in the joint table (`M8`). In the census block the columns count, per S: all words with \(K\ge2\); finite equality \(v_2=L\); \(\operatorname{disc}R=0\); \(r=0\), i.e. \(v_3=0\); and words with strictly increasing gaps. The two lines after the census are annotations of identity checks and carry no values. We compute the discriminant, with the resultant evaluated as a Sylvester determinant,
\((-1)^{n(n-1)/2}\operatorname{Res}(R,R')/2^{a_0}\)
by fraction-free elimination (successive minors, with row-swap signs). The formula follows from evaluating the derivative at the roots. For all \(2^S-S-1\) binary words of length \(S\le12\) and weight \(K\ge2\), not only odd-initial ones, the replay independently applies the power-sum valuation recursion at both primes, tests the face equality criterion and the mod-3 zero-valuation criterion, and checks the increasing-gap formula. Additional lines check the one-run and two-run identities and the joint theorem.

```text
m5 1 0 0 0 1x1/11
dual 1 0 0
m17 -566231308435456 32 34 0 1x3/1111,4/3x3/1001
dual -101874304398370568615199 0 33
p187 21098296442720042864162376594074768734224586416672946419370027818351957729899299185269520012590146302609352984681775104 291 305 0 1x5/111111,4/3x3/1001,3/2x2/101,5/3x6/1000001
dual 75674726042266197249493797661096981179863961743409184269615880195715927801041692192413333197785775631633797771436950206060590667426433871482437647339638645295537693736602385108049028645918745600 10 303
q13 -12 2 2 1 1x2/111
dual -75 0 1
q17 -60 2 2 1 1x1/11,3x1/11
dual 3983125 0 0
f2 -12 2 2 1 1x2/111
dual -27 0 3
f4 -60 2 2 1 1x1/11,3x1/11
dual 184437 0 6
R unramified at 3 | factor degrees
m5 1
m17 6
p187 4 12
S K>=2 words, v2=L, repeated, v3=0, strictly-increasing
2 1 1 0 1 1
3 4 4 0 3 3
4 11 9 0 9 7
5 26 20 1 19 13
6 57 39 2 43 22
7 120 76 4 86 35
8 247 142 7 182 53
9 502 271 12 363 77
10 1013 510 19 747 109
11 2036 968 31 1490 151
12 4083 1824 46 3020 205
one-run K=2..25, dual q=3,5, prefix 0,1,2
two-run n=2..21, q=3,5
joint | 2Area excess L_R L_P v2(R) vq(P)
m5 5 0 0 0 0 0
m17 38 0 32 33 34 33
p187 146 0 291 297 305 303
q13 17 0 2 2 2 2
q17 15 0 2 4 2 4
f2 11 0 2 2 2 3
f4 9 0 2 4 2 6
q 3 odd-initial S<=9 total below equalityR equalityP both 502 468 254 234 139
q 5 odd-initial S<=9 total below equalityR equalityP both 502 468 254 360 201
```

### Canonical R splitting fields at 2 and 3 [P][C]

In order m5, m17, p187, q13, q17 the pairs \((e,f)\) at 3 are
\((1,1),(1,6),(1,12),(2,1),(2,1)\).
The first three follow from the good reductions above. The last two are quadratic with odd discriminant valuation. At 2 the pairs are
\[
 (1,1),\quad(3,2),\quad(12,2),\quad(1,2),\quad(1,1).
\]
The linear and quadratic cases follow from the face tests. For m17 put \(Y=X/2\) and normalize to monic. The reduction has clusters \(Y^3(Y+1)^3\), with constant 2 and value 10 at 1. Each lifted cubic becomes Eisenstein about its center, since the other factor there is a unit. In each totally ramified cubic extension, for a uniformizer t the unit \(2/t^3\) has a cube root by simple lifting in residue field \(\mathbb F_2\). Thus each field is generated by a cube root of 2. The splitting field is
\(L_0=\mathbb Q_2(\pi,\omega)\), \(\pi^3=2,\ \omega^2+\omega+1=0\), of ramification index 3 and residue degree 2.

**The wild p187 calculation [P][C].** This same \(L_0\) is contained in the p187 splitting field. At slope \(4/3\) the length-three face has three simple leading roots after scaling by \(\pi^4\). Over \(\mathbb Q_2(\pi)\) the residue 1 lifts, and this root generates that cubic by its valuation. Normality supplies the other conjugates. Normalize orders now by \(v(\pi)=1\). For scale h use \(X=\pi^h Y\) and divide all coefficients by their common minimum power of \(\pi\). The remaining roots are accounted for as follows.

* At h=3 the five unit residues have polynomial \(1+Y+\cdots+Y^5\). One is simple, the two primitive cubic residues are double.
* At h=5 the six units have polynomial \(Y^6+1\). Three residues are double.
* At h=4 the reduction has the factor \(Y^8\) besides the three simple units. Remove the six h=5 roots by transforming each lifted quadratic \(Y^2+bY+c\) to \(Y^2+\pi bY+\pi^2 c\) and dividing. The residual zero now has multiplicity exactly two. These last two roots have order \(9/2\) in X.

[P] Every double cluster isolates a unique monic quadratic, even if the scaled leading coefficient is a nonunit. At each step correct b,c by the next digit. Modulo the cluster polynomial, the linear change of remainder is multiplication by the negative complementary factor, a unit there by coprimality. This proves existence and uniqueness at every step. The replay tries all 16 digit pairs and verifies unique lifts and zero division remainders. The six discriminants therefore generate the remaining extension by square roots.

```text
scale residue b c discOrder unit
3 2 0002001003002002000002 3003000002001002000001 15 3000002
3 3 0003002000001000003000 2000002001002001003002 15 2002001
5 1 0101001100010000001111 1100011100100110110101 2 1000000
5 2 0102002100030030032102 3203010203203213213200 2 1000000
5 3 0103000103023003000120 2300312000000010010002 2 1000000
4 0 0000000000010010010010 0100100000100100100000 7 1000001
unit squares 96 classes 4
mask:defect 0:7 1:0 32:0 33:3
```

[C] Digits 0,1,2,3 here mean \(0,1,\omega,1+\omega\), least \(\pi\)-place first. The table gives the residue, b and c through precision 22, order of \(b^2-4c\) and its unit through precision 7. Arithmetic uses the two defining relations above. Odd orders are recorded separately from units. Unit squares mod \(\pi^7\) are enumerated from units mod \(\pi^4\), sufficient by expansion. Congruence of a unit to a square through precision 7 is exact squarehood since \(7>2v(2)\) (Newton correction doubles the excess over 6). Masks use bits 0 through 5 in row order. Equivalent products have equal valuation parity and equal unit coset under these squares. The recorded defect for even order is the largest order of agreement of the stripped unit with a square, capped at 7. Odd order is labeled 0. As a cross-check the excess in the absolute discriminant is \((15+15+2+2+2+7-1)/3=14\), subtracting the already counted order one for the last scaled pair.

[P] There are four classes. Two have odd order and give Eisenstein quadratics after removing square powers, with different exponent \(2v(2)+1=7\). The third nonsquare has defect 3. If its unit is u, choose t with \(v(u-t^2)=3\). Then \((\sqrt u-t)/\pi\) has Eisenstein equation with linear coefficient \(2t/\pi\) of order 2 and constant term of order 1. Its derivative gives different exponent 4. All three subfields are ramified, hence the biquadratic extension is totally ramified (a nontrivial residue extension would contain an unramified quadratic). This proves the indices above, with wild inertia \(C_2^2\).

[P] More precisely, the **lower groups** have orders 12 at 0, 4 at 1 through 3, 2 at 4 through 9 and 1 thereafter. For the three nonidentity wild automorphisms let \(i_\sigma\) be the order of the change of a top uniformizer, in top units of valuation. The relative different exponent T over \(L_0\) is their sum by the uniformizer derivative. In the tower through the fixed field of \(\sigma\), \(T=i_\sigma+2d_\sigma\), with the three lower different exponents \(7,7,4\). Thus \(T=18\) and the changes have orders \(4,4,10\). The integral power basis makes this the required minimum over all integral elements. Positive filtration groups lie in wild inertia, proving the assertion. Here the wild subgroup is \(\operatorname{Gal}(N/L_0)\) because \(L_0/\mathbb Q_2\) is tame, and lower numbering is compatible with passage to subgroups. The upper breaks are 3 and 6, consistent with Hasse–Arf, and the total different exponent of the splitting field over \(\mathbb Q_2\) is \(18+4\cdot2=26\) (`M9`).

## 183.3 · The denominator tower

**[P][C] Finite theorem.** For \(1\le K\le S\le40\) the degree of \(\mathbb Q(\{\sqrt{|2^S-3^K|}\})\) over the rationals is **\(2^{742}\)**, and the group is elementary abelian of rank 742. Of 820 inputs there are 810 distinct square classes, with precisely 20 unordered collisions of distinct indices. The entire repeated-class list is the four rows labeled 1, 5, 7 and 13 in the certificate. Take all unordered pairs within each row. Pair collisions by themselves substantially undercount the 78 independent relations.

[P] For any field of characteristic zero, take a basis of the generated square classes. Inductively the products of the square roots so far are a basis of the extension with independent sign changes. If the next radicand became a square, a square root would be a simultaneous eigenvector for those signs, hence a scalar times a single basis product, contradicting independence. Each new quadratic therefore doubles the degree, and all signs extend. This proves the assertion from the rank and also justifies the local square-class calculation.

**[P] Primitive divisors with odd multiplicity.** A new prime in a difference of powers could have even exponent. For a growing explicit independent family we prove the stronger odd-multiplicity property directly. On the diagonal take \(U_j=3^j-2^j\). For any prime divisor p, \(p>3\) and the order of \(3/2\) modulo p divides j. The following indices each bring an odd-multiplicity prime of order exactly the index.

1. For odd prime j, \(U_j\equiv3\bmod8\), so it is nonsquare. Order 1 is impossible.
2. For \(j=2^a,\ a\ge1\), take \(3^{j/2}+2^{j/2}\). The first two values are 5 and 13, and for \(a\ge3\) this factor is 2 mod 5. Each divisor prime has order j since the half-power is \(-1\), and is absent from the complementary factor.
3. For \(j=2l\) with l an odd prime other than 5, take \((3^l+2^l)/5\). It is 7 mod 8. It is prime to 5 by the first-order expansion of \((-2+5)^l\) mod 25. Thus one of its primes has odd exponent and order \(2l\), since order 2 would require 5. Again the complementary factor is coprime.

[P] Looking at the largest selected index in any relation proves independence. In particular through \(S=T\ge2\) the rank is at least
\[
 \lfloor\log_2 T\rfloor+\#\{l\le T:l\text{ odd prime}\}
 +\#\{l\le T/2:l\text{ odd prime},\,l\ne5\}.
\]
This lower bound is valid but weak: it gives 22 at \(T=40\), against the exact 742. The exclusion \(l\ne5\) is essential, since \(25\mid3^5+2^5\) (`M17`). Even restricting to **positive D** one gets infinitely many independent classes. With signed radicands \(2^S-3^K\) the rank through 40 would be 743, and the field would not be totally real (`M10`). At \((S,K)=(2l,l)\) for odd primes l, \(4^l-3^l\equiv5\bmod8\), and each prime divisor has order l for \(4/3\). These numbers are pairwise coprime. This specialized primitive-divisor proof needs no assumption about squarefreeness or Wieferich primes. The full countable tower consequently has a countable square-class basis, with profinite Galois group the product of countably many copies of \(C_2\) by the compatible finite sign choices.

**[P][C] Ramification of the finite field.** Put \(J=2^{742}\), and let B be the set of 913 primes occurring to odd exponent in at least one radicand. For each \(p\in B\), e and f both equal 2. Indeed one odd-order class gives ramification, and the remaining unit classes are distinguished by their reductions being squares or nonsquares, by simple lifting. The replay fixes an odd-order squarefree representative a and replaces any other odd-order b by \(ab/p^2\). In every case a nonsquare unit occurs. Outside B all odd primes are unramified, including 3, where class 5 gives residue degree 2. At 2 all classes are units, detected exactly modulo 8 by the square test. Classes 5 and 7 generate all four possibilities. The former is unramified quadratic by the reduction of \(X^2-X-1\). The latter is the class of \(-1\), with different exponent 2 by the derivative at i, unchanged over the unramified field. Thus 2 also has \((e,f)=(2,2)\). All real embeddings stay real. In particular the absolute field discriminant is
\[
 2^J\left(\prod_{p\in B}p\right)^{J/2}.
\]
Indeed each odd ramified quadratic over the unramified base has different exponent one, and a local exponent d contributes \(Jd/e\) to the global discriminant by summing the residue degrees over the primes above p.

### Tower certificate [C]

Indices are S.K. Successive ranks use all rows through S. Kernel relations list the dependent input first and multiply to a square. For the full factorizations each line starts with S and gives K in increasing order, repeating each prime according to multiplicity. Retaining primes of odd multiplicity gives the exact squarefree parts.

[P] The factor search uses small divisors and a deterministic quadratic iteration only to find divisors. All products are checked. For primality beyond trial division the replay recursively factors \(n-1\). For each prime \(p\mid n-1\) it finds a unit t with \(t^{n-1}=1\bmod n\) and \(\gcd(t^{(n-1)/p}-1,n)=1\). Modulo every prime divisor of n, the order thus contains the full p-part of \(n-1\). Every such divisor must be at least n. The initial Fermat screens can only reject. Symmetric difference of prime sets implements binary elimination with largest prime as pivot. Each relation involves a distinct latest input, so the output gives a kernel basis as well as the independent rows by complement. The replay separately squares back every relation.

```text
ranks S=1..40 0 1 2 5 8 12 16 20 28 35 44 52 63 75 89 101 116 130 148 165 185 202 225 245 270 292 318 344 373 398 429 458 491 524 559 592 629 665 704 742
classes,primes,rank,nullity,pairs 810 913 742 78 20
repeated classes and square class 1
1 1.1 2.1 3.2 5.4
5 2.2 3.1 5.3 7.1 11.5
7 4.2 8.4
13 4.1 8.5 16.1
odd support prime counts by residue degree
1 0
2 913
kernel basis, in order of dependent rows
1.1
2.1
3.1 2.2
3.2
4.4 4.1 2.2
5.3 2.2
5.4
6.2 4.3 2.2
6.6 4.2 3.3 2.2
7.1 2.2
7.2 6.4 4.2
7.5 5.2 2.2
8.1 5.2 4.3
8.2 4.1 3.3
8.4 4.2
8.5 4.1
9.3 8.8 4.1
10.2 5.1 4.2 2.2
10.5 7.7 5.1 4.3
10.10 5.5 4.3
11.3 8.6 7.4 4.3
11.5 2.2
12.2 9.7 6.1
12.6 6.3 4.2 4.1
12.8 6.4 5.1 2.2
12.12 6.1 4.2 4.1 3.3 2.2
13.1 9.4 3.3
13.3 7.7 5.2 5.1 2.2
14.6 9.6 7.3 4.2 2.2
14.8 7.4 4.3 3.3
15.2 10.4 7.4 6.4 5.2
16.1 4.1
16.2 6.3 5.2 4.3 4.2
16.3 12.9 7.6 4.3 4.1
16.4 14.10 5.2 4.2 4.1 3.3
17.9 13.2 5.2 5.1
17.11 8.8 4.1 3.3 2.2
18.6 8.8 4.3 4.1
18.9 15.1 6.3 2.2
18.12 12.4 9.6 6.4 4.3 2.2
18.18 15.7 14.10 9.9 5.2
19.1 8.8 7.4 5.2 4.1
20.8 10.4 6.4 4.1 2.2
20.14 10.7 3.3
20.16 10.8 10.4 6.3 5.2 2.2
21.9 12.10 9.7 7.3 6.5
22.4 11.2 6.4
22.5 9.8 9.4 6.3 5.2
22.6 12.7 8.6 7.4 5.2 4.3
22.10 20.2 10.1 5.1 4.1 2.2
22.14 11.7 4.2 2.2
24.6 12.3 9.6 3.3
24.12 18.5 10.6 6.3 5.2 4.2 4.1 2.2
24.14 18.2 12.7 9.1 6.1 2.2
24.18 20.2 12.9 10.1 8.6 4.3 4.2 4.1
26.2 24.20 17.7 12.10 12.4 9.4 3.3
26.4 13.2 11.7 10.6 2.2
26.18 21.6 20.2 13.9 10.1 6.4 4.2 4.1 2.2
26.22 13.11 12.7 5.2 5.1 4.3 4.2
27.15 26.10 13.5 9.5 4.2 2.2
28.4 14.2 8.8 4.1 2.2
28.20 26.10 14.10 13.5 12.3 4.2 4.1 2.2
30.8 26.14 15.4 13.7 12.10 8.8 6.5 4.1 2.2
30.12 15.6 10.4 8.6 5.2 4.3 3.3
30.15 7.7 7.6 6.3 6.1 5.1 4.3
30.18 30.4 23.18 15.9 12.4 10.6 10.4 7.4 6.4 4.3 4.2
30.30 26.10 15.15 13.5 9.6 4.3 4.2 2.2
32.12 27.3 16.6 15.7 14.10 9.1 5.2 5.1 4.2
32.22 30.6 16.11 15.3 6.3 2.2
32.26 16.13 15.6 13.6 6.4 5.2 4.2 3.3
34.2 26.14 17.1 13.7 8.8 4.1 2.2
36.6 18.3 9.7 8.6 4.3 4.2 4.1
36.18 19.5 18.16 15.1 9.8 6.3 4.3 4.2 4.1 3.3
36.36 20.10 15.7 14.10 12.4 9.9 7.7 6.3 6.1 5.2 5.1 4.2 4.1 2.2
38.2 8.8 7.4 7.3 6.5 5.2 5.1 4.1
38.22 19.11 11.1 4.2
40.14 26.26 20.7 20.2 13.13 10.1 6.3 4.2 4.1 2.2
40.24 28.8 24.9 20.12 14.4 10.4 8.3 6.3 5.2 2.2
factor rows S, entries K=1..S
1 1
2 1 5
3 5 1 19
4 13 7 11 5*13
5 29 23 5 7*7 211
6 61 5*11 37 17 179 5*7*19
7 5*5*5 7*17 101 47 5*23 601 29*71
8 11*23 13*19 229 5*5*7 13 11*43 1931 5*13*97
9 509 503 5*97 431 269 7*31 5*5*67 23*263 19*1009
10 1021 5*7*29 997 23*41 11*71 5*59 1163 7*7*113 47*397 5*5*11*211
11 5*409 2039 43*47 7*281 5*19*19 1319 139 4513 5*3527 7*17*479 23*23*331
12 4093 61*67 13*313 5*11*73 3853 7*13*37 23*83 5*17*29 11*13*109 179*307 131*1321 5*7*13*19*61
13 19*431 7*7*167 5*23*71 8111 7949 17*439 5*1201 7*233 11491 50857 5*33791 31*16879 53*29927
14 16381 5*5*5*131 11*1487 7*17*137 16141 5*31*101 14197 11*19*47 3299 5*7*23*53 373*431 601*857 11*37*3877 5*29*71*463
15 5*6553 17*41*47 29*1129 32687 5*5*1301 7*23*199 53*577 73*359 5*2617 41*641 144379 7*7*10177 5*312311 137*34673 19*211*3571
16 13*71*71 7*11*23*37 109*601 5*13*19*53 65293 229*283 11*13*443 5*5*7*337 45853 13*499 111611 5*11*43*197 13*23*5113 7*349*1931 433*32987 5*13*17*97*401
17 53*2473 131063 5*26209 7*18713 130829 130343 5*149*173 89*1399 23*29*167 7*10289 5*5*19*97 71*5639 47*163*191 17*273641 5*2843567 7*6130807 129009091
18 11*23831 5*103*509 61*4297 503*521 23*59*193 5*7*7*11*97 47*5531 431*593 37*6553 5*151*269 11*7727 7*17*31*73 61*21839 5*5*67*2699 179*78697 11*23*263*643 563*228913 5*7*19*577*1009
19 5*23*47*97 7*74897 524261 113*4639 5*163*643 31*16889 19*27479 7*73961 5*43*2347 17*27367 347141 23*311 5*214007 7*608383 29*293*1627 1231*34543 5*5*5*797*1291 431*897671 1559*745181
20 1048573 13*79*1021 1048549 5*7*29*1033 11*13*7331 997*1051 1046389 5*13*17*23*41 1028893 7*11*71*181 13*67033 5*59*1753 545747 13*13*19*1163 11*1209121 5*7*7*37*41*113 13*1213*8123 47*397*20707 23*50487517 5*5*11*13*211*4621
21 773*2713 2097143 5*5*5*19*883 23*73*1249 2096909 7*17*79*223 5*418993 103*20297 67*101*307 2038103 5*384001 7*47*4759 502829 2685817 5*23*106537 73*167*3359 6553*19387 7*601*91591 5*1877*123619 151*23077399 19*29*43*71*6217
22 4194301 5*7*293*409 4194277 11*11*17*2039 37*263*431 5*5*43*47*83 673*6229 7*281*2129 11*11*34501 5*19*19*29*79 23*174659 1319*2777 2599981 5*7*11*11*139 157*64679 4513*8609 1031*121189 5*31*701*3527 11*11*11*59*14747 7*17*107*479*571 10456158899 5*23*23*331*35839
23 5*1677721 17*493447 8388581 7*1198361 5*1677673 8387879 23*364627 71*118057 5*5*557*601 7*7*169991 8211461 31*191*1327 5*1358857 79*45641 431*13829 7*89*55631 5*19*1271069 17*17*23*127*449 9433*122323 19087*182239 5*941*2221459 7*12553*357031 47*2002867877
24 16777213 4093*4099 11*13*23*5101 5*61*67*821 16776973 7*13*19*31*313 311*53939 5*11*73*4177 13*13*229*433 3853*4339 16600069 5*5*7*13*37*193 11*827*1669 23*61*83*103 13*186793 5*17*29*10657 47*107*22343 7*11*13*43*79*109 71*1103*14627 5*73*173*179*307 13*541*769*1931 131*1321*181243 11*8556945601 5*7*13*19*61*97*5521
25 479*70051 7*4793489 5*43*239*653 1663*20177 29*241*4801 41*818383 5*6710449 7*4792553 1723*19463 23*1456321 5*47*142031 1097*30103 19*1682111 7*17*41*5897 5*5*768221 9492289 2069*46199 3209*110273 5*97*149*15619 7*7*70474081 23*453339077 41*79*9678143 5*167*389*289733 839*336586391 101*211*39756701
26 37*349*5197 5*11*19*149*431 67108837 7*7*59*139*167 47*1427843 5*23*71*8219 11*347*17581 8111*8273 6037*11113 5*7*241*7949 1667*40151 11*17*439*811 131*500111 5*97*107*1201 6563*8039 7*233*14753 11*23*245183 5*5*5*223*11491 37*1693*17483 19*3539*50857 10393244339 5*7*11*29*83*33791 2663*35327101 31*16879*539633 43223*19601173 5*53*79*4057*29927
27 5*5*173*31033 23*5835553 457*509*577 5783*23209 5*26843497 7*503*38119 11117*12073 239*561553 5*19*97*14563 17*967*8161 29*1531*3019 7*73*431*607 5*23*1153247 129434759 43*43*241*269 257*354751 5*71*14303 7*31*1166833 1028043739 103*32549191 5*5*67*409*15073 47*664826423 53*1773753983 7*23*73*263*271*337 5*169430878343 17*26321*5680393 19*1009*397760329
28 11*13*1877171 7*2341*16381 359*747731 5*5*5*13*13*97*131 251*1069463 11*1487*16411 13*743*27791 5*7*17*37*89*137 23*1657*7043 13*1279*16141 11*59*107*3863 5*31*101*109*157 13*1597*12853 7*7*379*14197 3323*76463 5*11*13*19*47*353 419*332447 3299*36067 13*1381*49787 5*7*23*53*241*313 11*926537977 13*373*431*14887 181*518644991 5*5*17*601*857*1289 13*65155397999 7*11*37*3877*230101 191*39923188741 5*13*29*71*463*369181
29 536870909 311*1726273 5*107374177 7*71*1080223 19*23*1228537 17*31*1018729 5*5*599*35851 21023*25537 317*1693537 7*47*1631647 5*191*561983 113*1777*2671 239*2239651 532087943 5*5381*19421 7*23*3067231 29*53*265277 137*1090879 5*125078111 8369*352481 9923482291 7*17*569*455527 5*19*13421*73417 89*3167333321 241*2357*1490663 2541328957417 5*5*23*43*308394767 7*208489*15674863 68629840493971
30 23*46684427 5*6553*32771 193*1021*5449 17*41*47*73*449 11*61*1600211 5*7*29*937*1129 661*1624417 107*307*32687 997*1076953 5*5*11*1301*3001 167*613*10487 7*19*23*41*43*199 14341*74761 5*53*577*6991 11*37*61*71*601 67*73*359*587 944601661 5*7*59*127*2617 193*458651 11*17*41*491*641 1163*8071033 5*41983*144379 23*383*10565267 7*7*113*4993*10177 11*61*179*7045391 5*103*15797*312311 47*397*8893*45949 41*73*137*1609*34673 661*13331*7788349 5*5*7*11*19*31*211*241*3571
31 5*19*22605091 7*17*18046081 14741*145681 11503*186689 5*429496681 401*5355319 4729*454109 7*7*23*23*82847 5*431*499*1997 41521*51719 53*197*205661 1601*1341007 5*5*263*389*839 7*937*326681 911*2341531 11801*178327 5*677*596261 17*239*433193 19*23*2254513 7*191328679 5*47*461*76733 17903*1632887 29*3172265351 31*9041356543 5*4871*34700929 7*71*5110097273 85513*89149603 22874644971313 5*13725645976247 23*223*25391*1580959 617671248800299
32 9241*464773 13*71*71*65539 277*433*35809 5*7*11*23*37*13109 13*83*107*37201 109*601*65563 181*23729089 5*13*19*53*65617 11*390449783 7*9397*65293 13*16007*20639 5*29*229*283*457 4293372973 11*13*443*67723 23*47*3959869 5*5*7*17*337*4241 13*12479*25679 31*2749*45853 11*431*660769 5*13*499*24917 6165385907 7*37*937*111611 13*6911400887 5*11*43*197*596977 59*14288027833 13*19*23*199*439*5113 7621302517691 5*7*101*349*1931*9601 11*13*359*709*1885439 433*32987*14414443 617669101316651 5*13*17*97*401*3041*14177
33 29*296204641 8589934583 5*379*409*11083 439*1609*12161 53*5861*27653 7*2039*601831 5*1717986481 73*117670247 43*47*4250329 151*6553*8681 5*23*67*1114829 7*31*281*140863 71*120962539 17*17*3049*9743 5*19*19*4751017 8546887871 8460794429 7*7*1319*126913 5*5*5*5*307*38711 73*4057*17231 139*13456249 23*990918479 5*239*5233*13681 7*4513*8668279 577*1453550563 367*6902659111 5*97*3527*4452841 6599*3465404231 29*311*431*17653319 7*17*479*937*3854761 5*149*499*1661483521 47*73*103*5243486993 19*23*23*67*331*24939553
34 5113*3360037 5*5*7*7*53*107*2473 11*47*59*563219 19*6899*131063 49369*347989 5*31*4229*26209 23*10597*70487 7*11*11923*18713 157*109425793 5*26263*130829 37*21191*21911 17*7753*130343 11*83*18815197 5*7*149*173*19037 251*2953*23159 89*1399*137633 17050729021 5*11*23*29*167*2741 16017607717 7*10289*190121 33587*200063 5*5*19*97*308219 11*6996664513 71*5639*662513 830108740259 5*7*47*163*191*49297 467*1439*11321831 11*17*273641*446731 23*37*719*112137071 5*2843567*14479979 1307*472575529009 7*59*731827*6130807 11*505367580607849 5*3673*7039*129009091
35 5*6871947673 41*263*3186473 23*13003*114889 7*34511*142231 5*5*5*5*54975581 431*79720969 29*16633*71233 34359731807 5*6871943737 7*17*41*191*36871 19*8539*211781 34359206927 5*16657*412537 23*30241*49393 101*340053361 7*4902384521 5*97*70578553 41*828593119 33197476901 47*15121*43441 5*43*3221*34511 7*425525537 59783440459 248069798113 5*5*23*1413789341 17*41*3597569713 7591237746619 7*7*7*239*1583*176023 5*19*722063343437 31*601*11049153151 6047*102139744757 89*116047*179410631 5*1111805241363431 7*41*17657*3290962639 29*71*211*6091*18906721
36 242819*283007 11*23831*262147 13*4093*1291501 5*103*509*262153 68719476493 7*13*43*61*67*4297 11*6247224959 5*5*17*503*521*617 13*313*16888537 23*59*193*262387 71*479*2020621 5*7*7*11*13*73*97*277 68717882413 47*5531*264331 13*3853*1371661 5*61*431*593*881 11*30181*206603 7*13*19*37*163*6553 599*112783331 5*151*269*321193 13*23*83*2347549 11*271*1621*7727 347*73267153 5*7*13*17*29*31*73*421 778569132707 61*193*9619*21839 11*13*109*484819273 5*5*67*2699*5045113 1102921*62163707 7*13*179*307*523*78697 21030637*29366903 5*11*23*263*643*1933*4481 13*13*131*1321*190079473 563*228913*129402307 983*50896720630237 5*7*13*19*37*61*73*181*577*1009
37 47189*2912521 7*839*23401831 5*389*70662701 1889*72757519 2447*56166307 17*23*351506273 5*19*97*1873*7963 7*47*337*1239607 137438933789 2887*47606129 5*5*139*39550727 9209*14924359 29*5261*900821 7*23761*826289 5*27484920913 137395906751 23*5969991883 31*127*3119*11161 5*27255338401 7*9127*2096639 457*601*643*719 17*71*383*229423 5*31727*272927 2087*3449*20143 19*44203*845203 7*431*10993*72497 5*5231*286299313 23*988667543543 5107*5309*2526197 395303*520496159 5*5*47*373757*1406161 7*3631*72899348857 43*239*540909129863 16677044260713097 5*2237*4473080702731 186113*806469713873 8891471*50642213021
38 11*12589*1984979 5*23*29*47*97*101*179 173087*1588091 7*17*30841*74897 5099*53908199 5*11*9533*524261 37*47903*155087 113*4639*524369 377353*728437 5*7*163*643*74933 11*3673*6803399 31*16889*525017 23*11951144027 5*5*19*21059*27479 14543*18900059 7*11*48259*73961 59*17099*272341 5*43*2347*543971 25309*10814953 17*27367*583337 11*24037959431 5*7*7*7*409*347141 3623*49885379 23*131*311*8059 37*47*167*1971023 5*11*192601*214007 7350719578043 7*953*5569*608383 83*823560234433 5*29*293*1627*2974639 11*56127138034273 19*257*1231*8923*34543 71*157*498679975657 5*5*5*7*797*1291*3917*4729 23*2175272618308381 11*17*431*897671*2074571 101641*768623*5763733 5*419*1559*555029*745181
39 5*67*1641062131 17*145031*222977 19*43*431*1561243 73*7530901559 5*109951162729 7*7*31*167*2167183 307*1790735543 89*6177031543 5*23*71*547*123091 103*569*2417*3881 32233*17055677 7*601*8111*16111 5*8087*13595999 549751030919 7949*69158569 73*7530311879 5*5*619*35517071 7*17*439*1801*5839 29*47*18413*21859 23*113*210184313 5*19*1201*4726723 1223*16831*25183 67*317*547*39217 7*233*2113*77569 5*3529*16862159 6553*303999697 739*11491*833251 73*305849817001 5*13616124310199 7*151*1153*3313*50857 23*101*265658045833 14639*126543509327 5*33791*32899356697 17*7997113*122666561 353429*141558828911 7*31*127*16879*322666153 5*5*547*32927484909337 239*929*6084065594071 19*53*29927*134473349011
40 13*84577817521 7*163*919*1048573 6311*174221459 5*13*79*1021*209717 11*23*4345895761 157*6679*1048549 13*2399*3469*10163 5*7*29*41*1033*25577 1099511608093 11*13*19*7331*55201 6301*174497929 5*997*1051*209861 13*47*431*719*5807 7*37*4057*1046389 11*131*229*3331921 5*13*17*23*41*1055137 1099382487613 1028893*1068259 13*769*109867897 5*5*5*7*11*71*181*8861 109*263*277*137147 13*67033*1225723 313*3212039773 5*41*59*89*433*1753 11*13*191*251*36791 7*377557*545747 23*283742863357 5*13*13*19*673*1163*1733 67530865737107 11*31*43*11551*1209121 13*3889*12195618503 5*7*7*17*37*41*113*2593841 5557961054927747 13*1213*1993*8123*65323 11*1931*2355371479091 5*29*47*53*397*20707*50549 13*83*417314927135653 7*23*139*1021*1171*50487517 6011*14759*45679901159 5*5*11*13*41*97*211*281*3121*4621
```

## 184.1 · Staircases, exact face counts and the volume gap

**[P] Three ceilings.** Let \(0<a<1\), \(\delta=1/a-1\). For \(q=3,5\) use \(1/a=\log_2 q\). The half-slope comparator is labeled 4 because \(\log_2 4=2\). It is a lattice-path problem, distinct from the polynomial CF1 control. With \(k\ge1\) ones, a first strict descent of the *coefficient* at time \(n\) means \(\#1(t)\ge at\) up to \(t=n-1\) and \(k<an\), as in [R: C165 §165.1]. Necessarily
\[
 n=n_k=\lfloor k/a\rfloor+1,\qquad a(n-1)\le k<an.
\]
Testing just before each one suffices together with the test at \(n-1\), since the height falls between ones. The pre-step time at the j-th one is \(i_j\). This gives three distinct problems after \(y_j=i_j-(j-1)\).

* **F** (first descent) has \(i_j\le\lfloor(j-1)/a\rfloor\), hence \(y_j\le\lfloor(j-1)\delta\rfloor\). Only this identification gives \(E(1)=c_n\) in general.
* **T** (the stipulated ceiling) has \(i_j\le\lfloor j/a\rfloor-1\), hence \(y_j\le\lfloor j\delta\rfloor\).
* **H** (the unshifted real ceiling) has \(i_j\le j/a\), hence \(y_j\le\lfloor j\delta\rfloor+1\).

[P] For any \(n\ge k\), intersect every bound with \(y_j\le n-k\) by taking the minimum. This does nothing at \(n_k\). For \(n<k\) the set is empty. The caps are nondecreasing, so zero caps force a whole initial segment to zero. Discard it, leaving \(0<b_1\le\cdots\le b_d\). The remaining polytope is
\[
 U(b)=\{0\le y_1\le\cdots\le y_d,\ y_i\le b_i\}.
\]
It has dimension d by strict feasibility. Taking consecutive differences is a unimodular map to the Pitman–Stanley polytope with increments \(b_i-b_{i-1}\), \(b_0=0\). Translation back to the original coordinates is integral and scales by m on the m-th dilate. All volumes and Ehrhart degrees below use the affine lattice. Ambient k-volume vanishes whenever \(d<k\), including every F case. Empty coordinate lists represent a point with volume and Ehrhart polynomial 1.

### Faces and determinants [P]

Let \(r_1,\ldots,r_s\) be the lengths of the equal-cap runs. Write \(f_j\) for the number of j-faces, including the full face. Then
\[
 \sum_{j=0}^d f_j z^j=\prod_{u=1}^s\frac{(1+z)^{r_u+1}-1}{z}.
\]
Thus there are \(\prod(r_u+1)\) vertices and, in positive dimension, \(d+s\) facets. Indeed, in a relative interior choose all strict jumps from the preceding coordinate, starting at 0. Each positive constant block has upper bound the cap at its start. It can be pinned at this value only for the last selected start of that cap, because the next block must be higher. Every such choice is feasible by placing the free values just below their respective caps in strictly increasing order. These data recover all active inequalities and hence give distinct faces. Each free block contributes one dimension. In a run of length r, choosing \(t>0\) starts gives \(\binom rt(z^t+z^{t-1})\), with 1 for no starts. This proves the product. All vertices are integral because each vertex coordinate is 0 or a cap, so the inequalities describe exactly the convex hull in the question (`M11`).

[P] Put \(h=j-i+1\) in each matrix entry, taking a negative subscript to mean zero and the entry at \(h=0\) to be 1. The Kreweras and Pitman–Stanley determinants [R: [Pitman and Stanley](https://arxiv.org/abs/math/9908029)] are
\[
 E(m)=\det_{1\le i,j\le d}\binom{mb_i+1}{h},\qquad
 V=\operatorname{Vol}_d U=\det_{1\le i,j\le d}\frac{b_i^h}{h!}.
\]
In the product of integer intervals exclude all strict drops by inclusion–exclusion. A block of h consecutive coordinates forced strictly decreasing has \(\binom{mb_i+1}h\) choices, since the first cap controls it, with sign \((-1)^{h-1}\). In the continuous product the corresponding measure is \(b_i^h/h!\). In each determinant the first row choosing column h forces rows 2 through h to use their subdiagonal. Iteration gives exactly this signed sum over compositions. Multiply V by \(d!\) for normalized volume.

[P] The vector and polynomial determine each other explicitly,
\[
 h^*_j=\sum_{m=0}^j(-1)^{j-m}\binom{d+1}{j-m} E(m),\qquad
 E(m)=\sum_{j=0}^d h^*_j\binom{m+d-j}d,\qquad \sum h^*_j=d!V.
\]
Here h* denotes the numerator over denominator \( (1-z)^{d+1}\). The first two formulas follow by multiplying the generating series by \((1-z)^{d+1}\), the third by leading coefficients. For nonnegativity, cut each unit cube by the order of fractional parts. These cuts respect all bounds and give unimodular simplices since the vertex differences along the chain are distinct coordinate vectors. Choose an interior point on no facet hyperplane of the triangulation. Assign each boundary point of a simplex according to which simplex its infinitesimal motion toward that point of reference enters. Thus a simplex has precisely those opposite facets open whose reference barycentric coefficients are negative. If j facets are open its contribution by integral barycentric coordinates is \(\binom{m+d-j}d\), also valid in aggregate at zero since exactly one simplex contains the reference point. Moving away instead partitions the relative interior for positive m and complements the open facets. The least positive integral dilation with a relative interior lattice point is therefore \(d+1-\deg h^*\). The smallest strictly increasing positive integer list is \(1,2,\ldots,d\), giving
\[
 \deg h^*=d+1-\max\big(\{1\}\cup\{\lceil(i+1)/b_i\rceil:1\le i\le d\}\big).
\]
In particular \(E(-1)=(-1)^d h^*_d\).

### Exact exponential comparison [P]

On the active subsequence \(n=n_k\), for each of F, T and H, define \(B=(1+\delta)^{1+\delta}/\delta^\delta\). Then
\[
 E(1),\ c_n=\Theta_\delta(B^k k^{-3/2}),\quad
 V=\Theta_\delta((e\delta)^k k^{-3/2}),\quad
 \frac{c_n}{V}=\Theta_\delta\!\left(\left[\frac{(1+1/\delta)^{1+\delta}}e\right]^k\right).
\]
For T and H read \(E(1)\) in place of \(c_n\) in the ratio. Passing between k and n changes bases only by bounded factors, since \(n-k/a\in(0,1]\) (`M11`). The first-descent growth \(c_n\) is Dossier #50 §165.1; the volume and the ratio are new. In particular the exact n-th root limit is \(e^{-a}/(1-a)>1\) by \(-\log(1-a)>a\). The normalized-volume comparison is \(d!V/c_n=\Theta_\delta(d![(1-a)e^a]^n)\). There is no all-n positive limit allowing inactive lengths with zero counts.

[P] Here are direct bounds, independent of any saddle-point approximation. Put \(m=\lfloor\delta k\rfloor\) for this paragraph. Among words with k ones and m zeros, at least a fraction \(1/(k+m)\) stay nonnegative for steps \(+m/k,-1\) by rotating at a minimum. Appending zero gives F, hence a lower bound for all three. For the upper bound every counted word with k ones and \(m+1\) zeros stays above or at \(-C\) for steps \(+\delta,-1\), e.g. \(C=\delta+2\), by inspecting just before ones and at the end. Prepend L ones with \(L\delta>C\) and append J zeros with \(J>L\delta+1\). The new slope \((m+1+J)/(k+L)\) is at least \(\delta\). Every nonempty proper prefix now has strictly positive height and the full height is zero. At most one rotation in each class can do this, and it has full period. Thus an upper bound is \(\binom{k+L+m+1+J}{k+L}/(k+L+m+1+J)\). Stirling's estimate gives the same order on both sides.

[P] For caps \(c+(i-1)\delta\) the exact volume is \(c(c+d\delta)^{d-1}/d!\) in positive dimension. Integrating the first coordinate gives derivative in c equal to the dimension-\((d-1)\) formula at \(c+\delta\), and value 0 at \(c=0\). Since \(b_i=\delta i+O_\delta(1)\) after deleting boundedly many zeros, a fixed large c gives the upper bound. For a lower bound constrain a fixed sufficiently long initial segment to the ordered interval \([0,1/2]\). Shift the remaining coordinates by \(1/2\) above a staircase with caps \(\delta i\) indexed afresh. This fits and loses a fixed factor and a fixed dimension shift only. Stirling's estimate yields the stated two-sided bound.

[P] In the half-slope case F, deleting the final zero gives the usual nonnegative balanced paths. Reflecting the portion up to first height \(-1\) in bad paths shows \(c_{2k+1}=\binom{2k}k/(k+1)\). T adds one free coordinate to this staircase, so its count is the next Catalan number. **The proposed Narayana identification fails.** Already F at \(k=4\) or T at \(k=3\) has caps \((1,2,3)\), \(h^*=(1,10,5,0)\), sum 16, whereas Narayana rows sum to Catalan numbers.

### Shape of the numerator in all dimensions

**[P][C]** At active lengths all three staircases have unimodal \(h^*\) for \(q=3,5,4\). At 5 and 4 the roots are all real. At 3 the issue is the repeated caps. The proof below covers unimodality there without assuming real-rootedness. The 90 finite cases have only simple negative roots when nonconstant. [H] Real-rootedness at 3 beyond the certificates is left open.

**[P] Positivity lemma.** Let the distinct positive caps be \(A_1<\cdots<A_s\) with increments \(M_j=A_j-A_{j-1}\) from 0. If \(M_j\ge r_j\) then
\[
 E(m)=\sum_{i=0}^d\mu_i m^i(m+1)^{d-i},\qquad \mu_i\ge0 .
\]
[R: This is the total-preorder case of [Thawinrak, Theorem 1](https://arxiv.org/pdf/2612.13314). For strict caps see also [Avila–Ferroni–Morales](https://arxiv.org/pdf/2603.19194).] For self-containment here is a direct specialization of the binomial-transform argument.

[P] Write \(R_j=\sum_{h\le j}r_h\). Replace the weak list by the strictly increasing list obtained by adding the index. Its block-end bounds become \(mA_j+R_j\). Thus choose d elements from successive intervals of sizes \(mM_j+r_j\) with at least \(R_j\) chosen through interval j. Split each interval into \(r_j\) ordinary bins of size \(m+1\) and \(M_j-r_j\) extra bins of size m. With \(z=m/(1+m)\), multiply by \((1-z)^d\). An ordinary bin of load a now contributes \(\phi_a=(1-z)^a\binom{1/(1-z)}a\), and an extra bin contributes \(\psi_a=(1-z)^a\binom{z/(1-z)}a\). Ordinary loads 0 and 1 both have weight 1.

[P] Fix the set of ordinary bins receiving at least two and remove one element of load from each such bin. Call these bins and all extra bins the sources. The residual loads \(l_x\) on sources x must be positive on the former, nonnegative on the latter. Let \(r'_j\) count remaining ordinary bins in each interval. For fixed residual loads let \(N(l)\) count choices of 0 or 1 in those remaining bins that satisfy the prefix tests with demands \(r'_j\) and total \(\sum r'_j\), temporarily allowing any \(l_x\ge0\). We claim
\[
 N(l)=\sum_{k}\prod_x \kappa(k_x,l_x),\quad
 \kappa(k,l)=\binom{k-1}{l-1}\ (1\le l\le k),\quad\kappa(0,0)=1
\]
with all other values zero. The sum ranges over nonnegative loads k whose sum in every suffix of whole intervals is at most that suffix's total \(r'_j\).

[P] To see this multiply by \(\prod_x\binom{g_x}{l_x}\) and sum over l for arbitrary nonnegative integer bin sizes \(g_x\). The left counts subsets with the same demands and interval sizes \(r'_j+\sum_{x\text{ in }j}g_x\). Subtracting indices again gives weak lists bounded by the successive cumulative source sizes. Their zeros may be left implicit. Positive entries from source x have \(\binom{g_x+k_x-1}{k_x}\) choices for a sorted list of length \(k_x\), and the suffix tests are precisely the cap constraints. This argument allows empty demand intervals by using the end of the preceding nonempty block for the tighter bound. Grouping by the number of distinct positive entries in each bin gives the right side by compositions. Equality of coefficients in the multivariate binomial basis proves the claim.

[P] Consequently for fixed k the weights factor by source, with factors \(S_k=\sum_l\kappa(k,l)\psi_l\) on extra bins and \(T_k=\sum_{l\ge1}\kappa(k,l)\phi_{l+1}\) on the selected ordinary bins. Both have nonnegative coefficients in z. Indeed substitution of \(u/(1-u)\) in the binomial series gives
\[
 S(u)=\sum_{k\ge0}S_k u^k=\left(\frac{1-zu}{1-u}\right)^{z/(1-z)},\qquad
 \sum_{k\ge1}T_k u^k=\frac{(1-zu)S(u)-1}u .
\]
The logarithms of \(S(u)\) and \((1-zu)S(u)\) have coefficients of \(u^k\) respectively \((z+\cdots+z^k)/k\) and \((z+\cdots+z^{k-1})/k\), for \(k\ge1\). Exponentiating proves positivity. Summing and undoing the substitution proves the lemma.

[P] For q equal to 5 or 4 at active lengths the positive caps strictly increase, since \(\delta=\log_2q-1\ge1\) (`M11`). For the basis \(m^i(m+1)^{d-i}\) let \(H_{d,i}\) denote the numerator over \((1-z)^{d+1}\). Starting from \(H_{0,0}=1\), the recurrence is
\[
 H_{d,i}=z\sum_{j<i} H_{d-1,j}+\sum_{j\ge i} H_{d-1,j}.
\]
This follows by telescoping the geometric sums in m and \(m+1\), or by comparing adjacent i and checking \(i=0\). For z of argument \(0<\theta<\pi\), the parent values admit nondecreasing arguments spanning at most \(\theta\) by induction. Passing from i to \(i+1\) replaces the lowest-angle summand by the same summand rotated to the highest angle. The sum stays nonzero and its argument increases weakly, since all the summands involved lie between those two directions. The extreme sums differ by the factor z. Thus the induction holds and any nonzero nonnegative combination has no upper half-plane root. Conjugation gives real-rootedness. Newton's inequalities then give log-concavity directly. Alternatively, factoring into linear factors with nonnegative coefficients gives log-concavity by convolution (the adjacent two-by-two Toeplitz minors are nonnegative, as are all two-by-two minors in the absence of internal zeros, and this property is preserved by matrix multiplication).

[P] For 3 we have \(1/2<\delta<1\) by \(8<9<16\). In F, T and H at active lengths each positive cap repeats at most twice and the first positive cap is 1 whenever d is positive. For positive d apply the lemma to the **double** of the polytope and substitute half the argument. It yields
\[
 E(m)=\sum_{i=0}^d \nu_i m^i(m+2)^{d-i},\quad \nu_i\ge0,\quad
 \sum_{i\text{ even}}\nu_i=\sum_{i\text{ odd}}\nu_i ,
\]
where the balance follows from \(E(-1)=0\). Indeed \(b_1=1\) forces \(\deg h^*\le d-1\), so \(h^*_d=0\). The double satisfies the lemma's hypothesis because \(2M_j\ge2\ge r_j\). The polytope U itself does not in general: the hypothesis fails in 24 of the 27 positive-dimensional tabulated \(q=3\) rows (`M11`). Applying the real-rootedness statement directly to a half-dilate would be unjustified. Instead we use the following transfer result.

### A unimodality transfer from the double [P][C]

For \(d\ge8\), any degree-d polynomial E with the last displayed expansion and balance has a numerator unimodal on indices 0 through \(d-1\). This suffices since all smaller dimensions of the 3-staircases occur in the table. The argument uses exact anchor inequalities and a uniform analytic estimate.

[P] Write \(B_{d,i}(z)=(1-z)^{d+1}\sum_{m\ge0}m^i(m+2)^{d-i}z^m\), with coefficient lists indexed from zero and zero outside. Let \(\Delta b[j]=b[j]-b[j-1]\), \(n=\lfloor d/2\rfloor\), and let b be the combined numerator. It suffices to prove
\[
 \Delta b[j]\ge0\quad(1\le j<n),\qquad
 2b[n]-b[n-1]-b[n+1]\ge0\quad(d\text{ odd}).
\]
Indeed the reversed polynomial \((-1)^dE(-m-2)\) exchanges weights \(\nu_i,\nu_{d-i}\). Its numerator is the reverse through index \(d-1\), by the binomial basis formula and \(E(-1)=0\). This gives the upper tail. Two central entries in even dimension need no extra test, and the odd test forbids a valley.

[C] For \(8\le d\le118\) replay checks each linear inequality by adding its minimum over even i to its minimum over odd i. Balance suffices. The rows start with 1 at dimension zero. Multiplication of a degree-\((d-1)\) input by \(m+c\) sends its numerator coefficients u to
\[
 v[j]=(j+c)u[j]+(d+1-j-c)u[j-1]
\]
by differentiating the series. Use \(c=2\) for \(i<d\), and \(c=0\) on the preceding last row for \(i=d\). Two additional anchors at 118 are stated in the induction below.

[P] **Central estimate.** For odd \(d\ge117\), all i, and \(k=n,n-1\), one has
\[
 2B_{d,i}[k]-B_{d,i}[k-1]-B_{d,i}[k+1]>2^{d+4}.
\]
Write \(m^i(m+2)^{d-i}=\sum_{h=0}^d a_h(m+1)^{d-h}\). Here \(a_0=1\), \(|a_h|\le\binom dh\). For \(r=d-h\ge1\), the numerator of \((m+1)^r\) over denominator \((1-z)^{r+1}\), divided by \(r!\), has coefficient j equal to the density of the sum of \(r+1\) independent uniform unit variables at \(j+1\). Indeed inclusion–exclusion for the volume of a simplex clipped by the cube gives the alternating binomial sum of truncated powers after differentiation. Its Fourier transform after centering is \(\operatorname{sinc}(t/2)^{r+1}\), where \(\operatorname{sinc}x=\sin(x)/x\). Fourier inversion applies by absolute integrability, or by first multiplying by a Gaussian and then letting its variance in physical space tend to zero.

[P] To change to the common denominator take h differences. The Fourier multiplier \((1-e^{-it})^h=(it)^h e^{-iht/2}\operatorname{sinc}(t/2)^h\) makes the center independent of h. The second central difference of the indicated sign contributes \(4\sin^2(t/2)\). With \(N=d+3\), the target quantity divided by \(d!\), up to the omitted constant term bounded by \(2^{d+2}/d!\), is
\[
 \frac1\pi\int_0^\infty t^2\operatorname{sinc}(t/2)^N
 \Re\left[e^{it(k-n)}\sum_{h=0}^{d-1}a_h\frac{(d-h)!}{d!}(it)^h\right]dt.
\]
We use the transform convention \(\hat g(t)=\int g(x)e^{-itx}dx\). Only absolute values enter the bounds (`M11`). The real part is at least \(2-\cosh(2t)\), by bounding each positive even order in absolute value by \((2t)^j/j!\). On \([0,\sqrt{24}]\),
\[
 1-t^2/24\le\operatorname{sinc}(t/2)\le e^{-t^2/24}.
\]
The lower bound follows by integrating \(\cos x\ge1-x^2/2\). For the upper bound put \(x=t/2\). The derivative of \((1-x^2/3)\sin x-x\cos x\) is \(x(\sin x-x\cos x)/3\ge0\) on \([0,\pi]\), giving the log-derivative bound.

[P] Put \(J=\sqrt\pi(24/N)^{3/2}/4\). The integral on this initial segment before division by \(\pi\) is at least
\[
 J\left[(N/(N+2))^{3/2}-\big((1+48/N)e^{24/N}-1\big)\right]>J/6.
\]
For the positive term integrate \(t^2(1-t^2/24)^N\) by the beta integral, using \(\Gamma(N+5/2)\le\sqrt{\Gamma(N+2)\Gamma(N+3)}\) by Cauchy–Schwarz. For the loss extend \(t^2 e^{-Nt^2/24}(\cosh(2t)-1)\) to the positive half-line and complete the square. The last inequality uses \(N\ge120\), \(e^{1/5}<5/4\). On the tail use \(|\operatorname{sinc}(t/2)|\le2/t\) termwise. The absolute integral is at most
\[
 8(2/\sqrt{24})^d\sum_{h<d}\frac{(\sqrt{24})^h}{h!(d-h)}
 < 8\cdot3^5\,2^{-d}.
\]
These bounds imply the estimate. Explicitly \(J/(6\pi)>1/N^2\), while \(8\cdot3^5\,2^{-d}+(2^{d+2}+2^{d+4})/d!<1/N^2\) already at 117 and each term times \(N^2\) decreases thereafter.

[P][C] **Induction.** For \(A_d=B_{d,d}\), the coefficients are symmetric about \((d+1)/2\) by the binomial formula or the uniform density. The derivative recurrence gives
\[
 \Delta v[j]=(j+c)\Delta u[j]+(d+2-j-c)\Delta u[j-1].
\]
For \(c=0\) this implies \(\Delta A_d[j]\ge0\) up to \(\lfloor(d+1)/2\rfloor\), starting at \(A_1=z\) and using symmetry at a tied pair. For \(3\le j\le\lfloor(d+1)/2\rfloor\) the difference is at least \(2^{d+2}\) from dimension 118 onward. Replay checks 118, then use the first summand for \(j=3\) and the second for larger j. Now
\[
 B_{d,0}=z^{-2}A_d-z^{-1}(1-z)^{d+1}.
\]
Thus its differences for \(1\le j<n\) are nonnegative, except possibly for even d at \(j=n-1\), where the difference has magnitude at most \(2^{d+2}\).

[P][C] For \(i\ge1\) all lower differences are nonnegative at 118 by replay. Pass to each next dimension via \(c=2\) on the same i for \(i<d\), with the first coefficient always nonnegative. This works whenever j is in the previous lower range. Only even d at \(j=n-1\) remains. There
\[
 \Delta B_{d,i}[j]-\Delta B_{d,i-1}[j]=-2\Delta^2 B_{d-1,i-1}[j].
\]
The central estimate at \(k=j-1\) makes each increment larger than \(2^{d+4}\). By telescoping, \(\Delta B_{d,i}[n-1]>-2^{d+2}+i\,2^{d+4}>0\) for **every** \(i\ge1\). This per-i statement is the hypothesis used at the next dimension (`E4`). The weighted sum is then nonnegative, because by balance \(\nu_0\le\sum_{i\text{ odd}}\nu_i\), so every odd i more than compensates the possible deficit at zero. In odd dimension the other needed inequality is the central estimate at \(k=n\) itself. This proves the transfer.

### Staircase certificates [C]

For each positive cap list the row contains the full Ehrhart polynomial in the binomial basis, with \(h^*\) indexed 0 to d. Pad by trailing zeros to k if wanted, keeping the denominator exponent \(d+1\). The empty list is a dash. Replay independently counts weak lists by prefix sums, checks F against a word walk with integer comparisons, evaluates both determinant recurrences and reconstructs each polynomial through \(d+1\). It compares the face products to enumeration of jump sets. The sign sequence at zero and \(-2^e\), \(-48\le e\le48\), omitting zeros, has as many changes as the degree in every row. Disjoint intervals therefore certify simple negative roots. The initial line reports the transfer checks, independent of those finite polytope tests. Its count 3413 is one paired difference test for each \((d,j)\) with \(8\le d\le118\) and \(1\le j<\lfloor d/2\rfloor\), plus one central test for each of the 55 odd d. The paired test genuinely fails at \(d=3,4,5,7\). The two base facts at \(d=118\) used in the induction are \(\Delta A_{118}[j]\ge2^{120}\) for \(3\le j\le59\), and \(\Delta B_{118,i}[j]\ge0\) for \(1\le i\le118\), \(1\le j\le58\). Both are checked by the replay and were independently recomputed by the referee, together with all anchors through \(d=330\) and the central estimate for odd \(d\le289\). In the final line, 366 is the total of \(\deg h^*\) over the 90 rows counted with multiplicity, which equals the total number of grid sign changes (`M12`).

```text
paired differences and central tests d=8..118: 3413 anchors OK
q k n case d caps E(1) d!V deg h*(0..d) f(0..d)
3 1 2 F 0 - 1 1 0 1 1
3 1 2 T 0 - 1 1 0 1 1
3 1 2 H 1 1 2 1 0 1,0 2,1
3 2 4 F 0 - 1 1 0 1 1
3 2 4 T 1 1 2 1 0 1,0 2,1
3 2 4 H 2 1,2 5 3 1 1,2,0 4,4,1
3 3 5 F 1 1 2 1 0 1,0 2,1
3 3 5 T 2 1,1 3 1 0 1,0,0 3,3,1
3 3 5 H 3 1,2,2 9 7 2 1,5,1,0 6,9,5,1
3 4 7 F 2 1,1 3 1 0 1,0,0 3,3,1
3 4 7 T 3 1,1,2 7 4 1 1,3,0,0 6,9,5,1
3 4 7 H 4 1,2,2,3 23 43 3 1,18,22,2,0 12,24,19,7,1
3 5 8 F 3 1,1,2 7 4 1 1,3,0,0 6,9,5,1
3 5 8 T 4 1,1,2,2 12 11 2 1,7,3,0,0 9,18,15,6,1
3 5 8 H 5 1,2,2,3,3 43 176 4 1,37,100,37,1,0 18,45,48,27,8,1
3 6 10 F 4 1,1,2,2 12 11 2 1,7,3,0,0 9,18,15,6,1
3 6 10 T 5 1,1,2,2,3 30 81 3 1,24,46,10,0,0 18,45,48,27,8,1
3 6 10 H 6 1,2,2,3,3,4 113 1670 5 1,106,678,741,142,2,0 36,108,141,102,43,10,1
3 7 12 F 5 1,1,2,2,3 30 81 3 1,24,46,10,0,0 18,45,48,27,8,1
3 7 12 T 6 1,1,2,2,3,4 85 864 4 1,78,402,341,42,0,0 36,108,141,102,43,10,1
3 7 12 H 7 1,2,2,3,3,4,5 331 21673 6 1,323,4332,10494,5872,646,5,0 72,252,390,345,188,63,12,1
3 8 13 F 6 1,1,2,2,3,4 85 864 4 1,78,402,341,42,0,0 36,108,141,102,43,10,1
3 8 13 T 7 1,1,2,2,3,4,4 173 5797 5 1,165,1583,2847,1129,72,0,0 54,189,297,270,153,54,11,1
3 8 13 H 8 1,2,2,3,3,4,5,5 698 175797 7 1,689,15604,65430,71821,21013,1235,4,0 108,432,783,837,576,261,76,13,1
3 9 15 F 7 1,1,2,2,3,4,4 173 5797 5 1,165,1583,2847,1129,72,0,0 54,189,297,270,153,54,11,1
3 9 15 T 8 1,1,2,2,3,4,4,5 476 78125 6 1,467,8836,31824,29695,7021,281,0,0 108,432,783,837,576,261,76,13,1
3 9 15 H 9 1,2,2,3,3,4,5,5,6 1966 2744725 8 1,1956,80227,586210,1187600,747777,135911,5034,9,0 216,972,1998,2457,1989,1098,413,102,15,1
3 10 16 F 8 1,1,2,2,3,4,4,5 476 78125 6 1,467,8836,31824,29695,7021,281,0,0 108,432,783,837,576,261,76,13,1
3 10 16 T 9 1,1,2,2,3,4,4,5,5 961 650347 7 1,951,29225,171961,284511,143632,19622,444,0,0 162,729,1512,1890,1566,891,348,90,14,1
3 10 16 H 10 1,2,2,3,3,4,5,5,6,6 4072 26441077 9 1,4061,260509,2897353,9239279,9962684,3667243,401423,8518,6,0 324,1620,3753,5292,5022,3348,1587,528,118,16,1
5 1 3 F 0 - 1 1 0 1 1
5 1 3 T 1 1 2 1 0 1,0 2,1
5 1 3 H 1 2 3 2 1 1,1 2,1
5 2 5 F 1 1 2 1 0 1,0 2,1
5 2 5 T 2 1,2 5 3 1 1,2,0 4,4,1
5 2 5 H 2 2,3 9 8 2 1,6,1 4,4,1
5 3 7 F 2 1,2 5 3 1 1,2,0 4,4,1
5 3 7 T 3 1,2,3 14 16 2 1,10,5,0 8,12,6,1
5 3 7 H 3 2,3,4 28 50 3 1,24,24,1 8,12,6,1
5 4 10 F 3 1,2,3 14 16 2 1,10,5,0 8,12,6,1
5 4 10 T 4 1,2,3,5 56 189 3 1,51,113,24,0 16,32,24,8,1
5 4 10 H 4 2,3,4,6 118 632 4 1,113,380,136,2 16,32,24,8,1
5 5 12 F 4 1,2,3,5 56 189 3 1,51,113,24,0 16,32,24,8,1
5 5 12 T 5 1,2,3,5,6 202 2401 4 1,196,1162,947,95,0 32,80,80,40,10,1
5 5 12 H 5 2,3,4,6,7 443 8462 5 1,437,3543,3879,599,3 32,80,80,40,10,1
5 6 14 F 5 1,2,3,5,6 202 2401 4 1,196,1162,947,95,0 32,80,80,40,10,1
5 6 14 T 6 1,2,3,5,6,7 715 35328 5 1,708,9185,18144,6934,356,0 64,192,240,160,60,12,1
5 6 14 H 6 2,3,4,6,7,8 1618 129788 6 1,1611,27192,66423,32148,2409,4 64,192,240,160,60,12,1
5 7 17 F 6 1,2,3,5,6,7 715 35328 5 1,708,9185,18144,6934,356,0 64,192,240,160,60,12,1
5 7 17 T 7 1,2,3,5,6,7,9 3244 848737 6 1,3236,87232,354880,331520,69847,2021,0 128,448,672,560,280,84,14,1
5 7 17 H 7 2,3,4,6,7,8,10 7487 3193346 7 1,7479,254238,1223963,1346873,346626,14157,9 128,448,672,560,280,84,14,1
5 8 19 F 7 1,2,3,5,6,7,9 3244 848737 6 1,3236,87232,354880,331520,69847,2021,0 128,448,672,560,280,84,14,1
5 8 19 T 8 1,2,3,5,6,7,9,10 12945 19487171 7 1,12936,661734,4868135,8875257,4503681,556245,9182,0 256,1024,1792,1792,1120,448,112,16,1
5 8 19 H 8 2,3,4,6,7,8,10,11 30394 74900304 8 1,30385,1927853,16367414,33895800,19708315,2904324,66197,15 256,1024,1792,1792,1120,448,112,16,1
5 9 21 F 8 1,2,3,5,6,7,9,10 12945 19487171 7 1,12936,661734,4868135,8875257,4503681,556245,9182,0 256,1024,1792,1792,1120,448,112,16,1
5 9 21 T 9 1,2,3,5,6,7,9,10,11 49742 475168768 8 1,49732,4615783,57038813,180089799,176131790,53165298,4038983,38569,0 512,2304,4608,5376,4032,2016,672,144,18,1
5 9 21 H 9 2,3,4,6,7,8,10,11,12 118544 1861026134 9 1,118534,13518892,189778090,666329565,723343896,245735502,21916687,284945,22 512,2304,4608,5376,4032,2016,672,144,18,1
5 10 24 F 9 1,2,3,5,6,7,9,10,11 49742 475168768 8 1,49732,4615783,57038813,180089799,176131790,53165298,4038983,38569,0 512,2304,4608,5376,4032,2016,672,144,18,1
5 10 24 T 10 1,2,3,5,6,7,9,10,11,13 238048 17303913773 9 1,238037,40574869,819471118,4224068487,7138804431,4221968835,818176433,40378362,233200,0 1024,5120,11520,15360,13440,8064,3360,960,180,20,1
5 10 24 H 10 2,3,4,6,7,8,10,11,12,14 573170 68593421988 10 1,573159,119284812,2705786576,15290213250,28140284909,18193411189,3917790872,224329285,1747883,52 1024,5120,11520,15360,13440,8064,3360,960,180,20,1
4 1 3 F 0 - 1 1 0 1 1
4 1 3 T 1 1 2 1 0 1,0 2,1
4 1 3 H 1 2 3 2 1 1,1 2,1
4 2 5 F 1 1 2 1 0 1,0 2,1
4 2 5 T 2 1,2 5 3 1 1,2,0 4,4,1
4 2 5 H 2 2,3 9 8 2 1,6,1 4,4,1
4 3 7 F 2 1,2 5 3 1 1,2,0 4,4,1
4 3 7 T 3 1,2,3 14 16 2 1,10,5,0 8,12,6,1
4 3 7 H 3 2,3,4 28 50 3 1,24,24,1 8,12,6,1
4 4 9 F 3 1,2,3 14 16 2 1,10,5,0 8,12,6,1
4 4 9 T 4 1,2,3,4 42 125 3 1,37,73,14,0 16,32,24,8,1
4 4 9 H 4 2,3,4,5 90 432 4 1,85,260,85,1 16,32,24,8,1
4 5 11 F 4 1,2,3,4 42 125 3 1,37,73,14,0 16,32,24,8,1
4 5 11 T 5 1,2,3,4,5 132 1296 4 1,126,651,476,42,0 32,80,80,40,10,1
4 5 11 H 5 2,3,4,5,6 297 4802 5 1,291,2109,2109,291,1 32,80,80,40,10,1
4 6 13 F 5 1,2,3,4,5 132 1296 4 1,126,651,476,42,0 32,80,80,40,10,1
4 6 13 T 6 1,2,3,4,5,6 429 16807 5 1,422,4770,8530,2952,132,0 64,192,240,160,60,12,1
4 6 13 H 6 2,3,4,5,6,7 1001 65536 6 1,994,14959,33628,14959,994,1 64,192,240,160,60,12,1
4 7 15 F 6 1,2,3,4,5,6 429 16807 5 1,422,4770,8530,2952,132,0 64,192,240,160,60,12,1
4 7 15 T 7 1,2,3,4,5,6,7 1430 262144 6 1,1422,31851,114612,95943,17886,429,0 128,448,672,560,280,84,14,1
4 7 15 H 7 2,3,4,5,6,7,8 3432 1062882 7 1,3424,99072,428944,428944,99072,3424,1 128,448,672,560,280,84,14,1
4 8 17 F 7 1,2,3,4,5,6,7 1430 262144 6 1,1422,31851,114612,95943,17886,429,0 128,448,672,560,280,84,14,1
4 8 17 T 8 1,2,3,4,5,6,7,8 4862 4782969 7 1,4853,202953,1317133,2162033,987261,107305,1430,0 256,1024,1792,1792,1120,448,112,16,1
4 8 17 H 8 2,3,4,5,6,7,8,9 11934 20000000 8 1,11925,632655,4812039,9086760,4812039,632655,11925,1 256,1024,1792,1792,1120,448,112,16,1
4 9 19 F 8 1,2,3,4,5,6,7,8 4862 4782969 7 1,4853,202953,1317133,2162033,987261,107305,1430,0 256,1024,1792,1792,1120,448,112,16,1
4 9 19 T 9 1,2,3,4,5,6,7,8,9 16796 100000000 8 1,16786,1262800,13792438,39471355,35196634,9613054,642070,4862,0 512,2304,4608,5376,4032,2016,672,144,18,1
4 9 19 H 9 2,3,4,5,6,7,8,9,10 41990 428717762 9 1,41980,3962770,49864435,160489695,160489695,49864435,3962770,41980,1 512,2304,4608,5376,4032,2016,672,144,18,1
4 10 21 F 9 1,2,3,4,5,6,7,8,9 16796 100000000 8 1,16786,1262800,13792438,39471355,35196634,9613054,642070,4862,0 512,2304,4608,5376,4032,2016,672,144,18,1
4 10 21 T 10 1,2,3,4,5,6,7,8,9,10 58786 2357947691 9 1,58775,7768049,136240823,630817192,968667706,520191932,90339158,3847259,16796,0 1024,5120,11520,15360,13440,8064,3360,960,180,20,1
4 10 21 H 10 2,3,4,5,6,7,8,9,10,11 149226 10319560704 10 1,149215,24584197,490926788,2518558394,4251123514,2518558394,490926788,24584197,149215,1 1024,5120,11520,15360,13440,8064,3360,960,180,20,1
90 rows, negative-root sign changes with multiplicity of rows: 366
```

## 184.2 · Cycle polygons, exact torus intersections and all logarithmic polars

**[P][C] Result.** For every one of the seven marked curves the geometric genus equals the interior lattice count. Every curve is nondegenerate on its torus and on every proper face. Nevertheless the mixed area can overcount the intersections of two of these curves by as much as seven. The calculation below gives the full correction, including contact orders, and also determines the exceptional directions for every logarithmic polar. All intersections in this section count multiplicity over the complex numbers.

[R: C163 §163.4, Test 190] Use the same marked curves and comparison genera \(1,15,66,5,5,3,3\) in table order. [P] We take \(F=dA+x(v^K-u^S)\) from Gate 0. In particular f2 and f4 have \(x=d=1\), \(S=5\), and positions \((0,1,2)\), \((0,1,4)\). These are trials and neither satisfies \(F(2,3)=0\). The support is exactly
\[
 \{(0,K),(S,0)\}\cup\{(i_j,K-j):1\le j\le K\}.
\]
Here \(\Delta\) denotes its convex hull, \(A_2=2\operatorname{Area}(\Delta)\), \(B\) the boundary lattice count, and \(I\) the interior count.

**[C] Reading the certificate.** Vertices start at the lexicographic minimum and run counterclockwise. The pair \(A_2,B\) specifies the full Ehrhart polynomial \(1+(A_2 m^2+Bm)/2\). The next triple is \(h^*\). Each \(e,\mathrm{top}\) pair gives the lowest and highest powers in the indicated resultant in \(u\). The two derivative mixed volumes use \(F_v,F_u\) in that order. The last entries give polar losses in edge order starting at the first listed vertex. The matrices give pairwise mixed volumes and actual torus intersection counts. The second diagonal is omitted since identical equations have a whole common curve.

```text
name vertices_CCW | B I g | 2Area B | h* | e_v,top_v,e_u,top_u | MV_v MV_u | edge losses
m5 (0, 1) (1, 0) (3, 0) (0, 2) | 5 1 1 | 5 5 | 1 3 1 | 0 3 0 4 | 3 4 | 1 2 3 1
m17 (0, 6) (3, 3) (7, 0) (11, 0) (0, 7) | 10 15 15 | 38 10 | 1 22 15 | 32 66 33 70 | 34 37 | 3 3 4 11 1
p187 (0, 16) (5, 11) (9, 8) (12, 6) (22, 0) (27, 0) (0, 17) | 16 66 66 | 146 16 | 1 79 66 | 291 432 297 442 | 141 145 | 5 1 2 2 5 27 1
q13 (0, 2) (2, 0) (7, 0) (0, 3) | 9 5 5 | 17 9 | 1 11 5 | 2 14 2 18 | 12 16 | 2 5 7 1
q17 (0, 2) (1, 1) (4, 0) (7, 0) (0, 3) | 7 5 5 | 15 7 | 1 9 5 | 2 14 4 18 | 12 14 | 1 2 3 7 1
f2 (0, 2) (2, 0) (5, 0) (0, 3) | 7 3 3 | 11 7 | 1 7 3 | 2 10 2 12 | 8 10 | 2 3 5 1
f4 (0, 2) (1, 1) (4, 0) (5, 0) (0, 3) | 5 3 3 | 9 5 | 1 5 3 | 2 10 4 12 | 8 8 | 1 1 1 3 1
mixed m5 m17 p187 q13 q17 f2 f4
m5 5 16 38 12 12 8 8
m17 16 38 82 37 36 23 22
p187 38 82 146 87 81 53 47
q13 12 37 87 17 17 17 17
q17 12 36 81 17 15 17 15
f2 8 23 53 17 17 11 11
f4 8 22 47 17 15 11 9
torus m5 m17 p187 q13 q17 f2 f4
m5 - 15 37 12 11 8 7
m17 15 - 80 37 35 23 21
p187 37 80 - 85 80 51 46
q13 12 37 85 - 10 15 17
q17 11 35 80 10 - 17 13
f2 8 23 51 15 17 - 5
f4 7 21 46 17 13 5 -
```

### Polygon calculations [P][C]

For each directed edge with difference \((r,s)\) put \(\ell=\gcd(|r|,|s|)\) and \(n=(s,-r)/\ell\). Thus \(n\) is the primitive outward normal. The certificate uses lower and upper hull scans, deleting non-left turns, then the oriented triangle sum \(A_2=\sum\det(p_i,p_{i+1})\) and \(B=\sum\ell\). Triangulate using all lattice points. Every empty lattice triangle has doubled area one, since a larger determinant gives a nonzero lattice point in the half-open fundamental parallelogram by the lattice index formula, which can be reflected into the triangle. Counting triangle sides and applying Euler's formula gives \(A_2=2I+B-2\). Scaling by \(m\) gives the stated Ehrhart polynomial, including the unit count at zero. Multiplying its generating series by \((1-z)^3\) gives coefficients \((1,I+B-3,I)\). Independent half-plane enumeration checks \(m=1,2,3\).

For \(h_U(n)=\max_{z\in U}n\cdot z\) use the BKK normalization, which is twice the classical mixed area, so that \(M(\Delta,\Delta)=A_2\) (`M13`),
\[
 M(\Delta,U)=\operatorname{Area}(\Delta+U)-\operatorname{Area}(\Delta)-\operatorname{Area}(U)
            =\sum_{E\subset\partial\Delta}\ell_E h_U(n_E).
\]
Indeed the vertices of \(\Delta+tU\) on a common refinement of the two normal fans are affine in \(t>0\), giving a quadratic area with leading coefficient \(\operatorname{Area}(U)\). Translating \(U\) to contain the origin, the derivative at zero comes from edge strips of width \(t h_U(n)/\|n\|\) and length \(\ell\|n\|\), with vertex corrections of order \(t^2\). Translation does not affect the sum since \(\sum\ell n=0\). The replay also takes the hull of all pairwise sums. For \(vF_v\), deletion of the horizontal bottom row loses support height one at its normal and zero at every other edge normal. The analogous deletion for \(uF_u\) loses one at the vertical left edge since \(i_2=1\). Multiplication by a monomial just translates a polygon. Thus the two derivative mixed volumes are
\[
 M_v=A_2-(S-i_K),\qquad M_u=A_2-1.
\]

### Independent smoothness and genus certificate [P][C]

For these supports \(K,S\) are coprime and every term other than \(x(v^K-u^S)\) satisfies \(Ki+Sj<KS\). At infinity put \(u=z^{-K}, v=z^{-S}t\). The leading equation is \(x(t^K-1)=0\). The simple roots lift uniquely, and going around infinity permutes all \(K\) branches in one cycle since \(\gcd(S,K)=1\). A factor over \(\mathbb C(u)\) would select an invariant subset. The leading coefficient in \(v\) is constant, so \(F\) is absolutely irreducible.

For every edge, after removing a monomial, the terms on it give a degree-\(\ell\) polynomial in the primitive edge monomial. The replay verifies by rational Euclidean gcd that all its roots are simple and nonzero. For each downward edge with displacement \((a,-h)\), \(h>0\), \(a\ge0\), including the vertical left edge \((0,K)\to(0,K-1)\) with \(a=0\) and slope zero (`M13`), substitute \(u=z^{h/\ell}\), \(v=z^{a/\ell}t\) at zero. Removing the least power of \(z\) gives an edge equation with \(h\) distinct nonzero roots in \(t\), since the primitive monomial here is \(t^{-h/\ell}\). Each simple root lifts by the implicit function theorem. The resulting branches have order \(\sigma=a/h\) in \(u\), and form \(\ell\) cycles of size \(h/\ell\). These account for all \(K\) sheets. Write \(\sigma_1\le\cdots\le\sigma_K\) with each slope repeated \(h\) times.

Set \(R_v=\operatorname{Res}_v(F,F_v)\), \(R_u=\operatorname{Res}_v(F,F_u)\). The product over the \(v\)-roots gives
\[
 e_v=2\sum_{j=1}^K(K-j)\sigma_j,\quad \mathrm{top}_v=S(K-1),\qquad
 e_u=e_v+i_K+1-K,\quad \mathrm{top}_u=K(S-1).
\]
Indeed, the difference of two roots has the smaller order at zero even for equal slopes, by distinct leading coefficients. All differences have growth exponent \(S/K\) at infinity. For \(R_u\) use \(F_u=-v'(u)F_v\) along each sheet. A positive slope contributes \(\sigma_j-1\) to the change of order at zero, and the slope-zero branch contributes 0 (`M13`). The unique slope-zero root starts at \(-d/x\) and has a nonzero linear correction since \(i_2=1\). Also \(\sum\sigma_j=i_K\). At infinity each derivative contributes \(S/K-1\). Equivalently \(A_2=KS-e_v-i_K\), by integrating the horizontal distance between the top diagonal and the descending chain one unit of vertical drop at a time. Thus each resultant's exponent range equals the corresponding mixed volume.

**[C]** Interpolate both resultants over \(\mathbb F_{1009}\) at consecutive integers starting at zero through their respective top degrees. The Euclidean resultant recursion replaces \(f,g\) by \(g,f\bmod g\) with multiplier \((-1)^{\deg f\deg g}\operatorname{lc}(g)^{\deg f-\deg(f\bmod g)}\), from evaluating at the roots of \(g\). All input degrees in \(v\) survive specialization. Forward differences give the coefficients in the binomial basis. Both endpoints match the proved formulas, the two polynomials stripped of their low powers are coprime, and the stripped \(R_v\) is squarefree. The single prime 1009 serves as a consistency check against proved endpoints. Nonvanishing modulo it suffices for the gcd tests (`M14`). [P] Because degrees survive, nonzero modular resultants for these gcd tests imply nonzero integer resultants. In particular no nonzero \(u\) can support a torus singularity. This proves the full face and torus tests independently of the genus comparison.

[P] At a nonzero root of the stripped \(R_v\), there is precisely one double root of \(F\) in \(v\). A greater defect would give a Sylvester matrix with nullity at least two and hence a determinant zero of order at least two. The nullity is the gcd degree by dividing the kernel relation by the gcd. At \(v=0,u\ne0\) the coefficient of \(v\) is a nonzero monomial. Thus all these double roots are torus points. \(F_u\ne0\) there by the coprimality of the stripped \(R_v,R_u\) above, giving simple ramification (`M14`). Above zero the total ramification is \(e_0=\sum_{\rm downward}(h-\ell)\), and above infinity it is \(K-1\). Triangulating the base sphere with branch values among the vertices, faces and open edges lift \(K\)-fold and the vertex count loses the total ramification. Consequently
\[
 2g-2=-2K+e_0+(K-1)+M_v.
\]
[C] This recovers all seven reference genera and verifies \(g=I\) in every row. [P] For the general Baker bound and Khovanskii equality see [R: Baker (1893); Khovanskii (1978); statement in Castryck–Vercauteren, J. Symbolic Comput. 46 (2011)] (`E6`). The genus and nondegeneracy statements for these seven curves were first certified in Dossier #48 §163.4; this section is an independent re-derivation (`E2`). Equality alone would not prove nondegeneracy. For example \(v=(u-1)^2\) is rational with \(I=0\) and a repeated lower-face root.

### Exact mixed-area correction and polar law [P][C]

**[P] Contact formula.** Let \(G\) be another polynomial with polygon \(U\), nonzero on the generic point of the curve \(F=0\). At each edge normal \(n=(r,s)\), choose integers \(a,b\) with \(rb-sa=1\). In the unimodular coordinates
\[
 u=z^{-r}t^a,\qquad v=z^{-s}t^b,
\]
write \(\widehat F=z^{h_\Delta(n)}t^{-k_F}F\), where \(k_F\) is the least \(ai+bj\) among its terms, and define \(\widehat G\) analogously with its own support. At \(z=0\) each nonzero root \(\xi\) of \(\widehat F(0,t)\) gives one branch \(t=t_\xi(z)\). These are exactly the boundary points. The downward and top edges account for the sheets at zero and infinity just constructed, and the horizontal edge gives the \(S-i_K\) simple values at \(v=0,u\ne0\). A pole of \(v\) at finite \(u\) is impossible by constant leading coefficient. Write
\[
 c_E(G)=\sum_{\xi}\operatorname{ord}_z\widehat G(z,t_\xi(z)).
\]
At each boundary point the order of \(G\) is this individual order less \(h_U(n)\). A nonzero meromorphic function on a compact curve has total order zero, by integrating its logarithmic derivative around small deleted discs and cancelling the remaining paired edges. Its torus zeros therefore total
\[
 N(F,G)=M(\Delta,U)-\sum_E c_E(G).
\]
This also proves generic attainment for fixed support, since the finitely many conditions \(\widehat G(0,\xi)=0\) are proper linear conditions on its coefficients.

**[C]** To compute the corrections exactly, remove the initial power of \(t\) from \(\widehat F(0,t)\) to get the squarefree polynomial \(f\). Work in \(\mathbb Q[t]/(f)\), starting the root series at the class of \(t\). At order \(m\ge1\), subtract the current residual coefficient of \(\widehat F\) divided by the invertible initial derivative, times \(z^m\). Verify the residual vanishes. Starting with \(H=f\), replace \(H\) at each order \(m\ge0\) by its gcd with the new coefficient of \(\widehat G\) evaluated on the lifted series. Its degree counts roots with contact greater than \(m\). Summing these degrees until zero gives \(c_E(G)\). The seven irreducible polynomials are pairwise nonproportional, so these contacts are finite. The replay checks all pairs in both orders. For q13 and q17 the common upper edge costs seven, leaving ten. For f2 and f4 the count five can also be read off by subtraction. The difference is \(u^2-u^4\), giving \(u=\pm1\) in the torus, with two and three nonzero \(v\)-roots counted with multiplicity respectively.

**[P] Every polar direction.** For any nonzero complex direction \(w=(\alpha,\beta)\) let \(G_w=\alpha uF_u+\beta vF_v\). One can use the original polygon \(\Delta\) to clear powers even if differentiation annihilates some vertices. Thus the starting mixed area is \(A_2\). On a face, \(G_w\) at an edge root is a nonzero multiple of the edge derivative unless \(w\) is parallel to the normal. For \(w=n\), the operator in the chart is \(-z\partial_z\), with terms proportional to \(\widehat F\) disappearing on the curve. Hence the correction at \(\xi\) is
\[
 \operatorname{ord}_z\big(z\,\widehat F_t\,t_\xi'(z)\big)
 =\operatorname{ord}_z(t_\xi(z)-\xi)
 =\min\{j>0:[z^j]\widehat F(z,\xi)\ne0\}.
\]
The final equality follows by the unit derivative. If all higher layers vanished at the same root, the full curve would contain the monomial curve \(t=\xi\), excluded by irreducibility and the two-dimensional polygon. Hence the orders are finite, also ruling out an identically zero polar on the curve. Therefore **subtract from \(A_2\) exactly the listed losses for edges normal to \(w\)** and nothing else. In particular the two axis directions give \(M_v,M_u\). [C] Successive gcds with the parallel layers of \(F\) compute the displayed minimum at all roots. The independent contact algorithm with the actual differentiated support checks every exceptional direction. The order-three loss on the second edge of m17 comes from a length-one edge whose next two layers vanish at its root. Thus counting just common face roots can underestimate the correction, even for smooth nondegenerate curves.

## 184.3 · Exact successive minima and the failure of the proposed Euclidean collapse

### The slice theorem for all S, K [P]

Let q be an odd integer at least 3, \(S\ge K\ge1\), and
\[
 a=(q^{K-1},\ldots,1),\qquad A=\|a\|_1=(q^K-1)/(q-1),\qquad
 B=\|a\|_2=\sqrt{(q^{2K}-1)/(q^2-1)}.
\]
The lattice is the kernel of \(a\cdot z\bmod N\), hence of determinant N by the last coordinate. For \(K=1\) both minima equal N. For \(K\ge2\) the vectors \(v_j=e_j-qe_{j+1}\) give an integral basis for the zero slice by eliminating coordinates from the left. Adjoining \(e_K\) makes determinant one and the added height is \(1/B\), so the slice covolume is B. Replacing \(e_K\) by \(Ne_K\) gives a lattice basis. The first nonzero real slice has distance \(N/B\) in Euclidean norm and \(N/A\) in sup norm by duality, attained in the directions a and the all-ones vector respectively. The nearest integral point need not attain either distance.

[P] In the zero slice the last nonzero coordinate is a multiple of q and another coordinate must be nonzero. Thus all its \(K-1\) minima equal \(\sqrt{q^2+1}\) or q respectively. **In the whole lattice the following exact formulas replace that assertion.** Work in integer costs, Euclidean squared or sup unsquared. Write \(c=q^2+1\) or q respectively. For \(0\le r<c\) compute ranks \(h_r\) below, with \(h_0=0\). Let \(\mu\) be the smallest cost of a point off the zero slice. Then the entire list, in order, is

* r with multiplicity \(h_r-h_{r-1}\) for each \(1\le r<c\),
* c with multiplicity \(K-h_{c-1}\) if \(h_{c-1}>0\),
* otherwise \(K-1\) copies of c and one copy of \(\mu\).

[P] Here is a bounded digit recurrence for those numbers, involving no lattice basis reduction. Use \(A_j,B_j\) given by the same formulas at dimension j. For the ranks, compute spaces \(V_j(y,r)\) of homogenized rows over the rationals. Start with \(V_0(0,r)=\langle(1)\rangle\) for nonnegative r, taking all other zero-dimensional cases and negative budgets to be zero. Recursively put
\[
 V_j(y,r)=\sum_{u\equiv y\bmod q,\ |u|\le b(r)}
  \{(w,u w_0): w\in V_{j-1}((y-u)/q,r')\}.
\]
In squared cost use \(b=\lfloor\sqrt r\rfloor,\ r'=r-u^2\), and in sup cost \(b=r,\ r'=r\). Stop with zero if \(|y|>B_j\sqrt r\) or \(|y|>A_j r\) in the respective norms. Write \(\operatorname{pr}\) for deleting the first entry. Then
\[
 h_r=\dim\sum_{1\le t\le T(r)}\operatorname{pr} V_K(tN,r),\qquad
 T(r)=\left\lfloor\frac{B\sqrt r}{N}\right\rfloor
 \quad\text{or}\quad\left\lfloor\frac{Ar}{N}\right\rfloor .
\]
The formula for \(\mu\) is the first r with a nonzero summand, allowing \(r\ge c\). A finite upper endpoint is the cost of writing N by balanced base q digits, taking each least residue in \([-(q-1)/2,(q-1)/2]\) for \(K-1\) steps and keeping the remaining quotient as leading digit.

[P] Proof by induction on j gives precisely the span of \((1,z)\) for representations of y within budget. Appending the least digit u becomes a linear operation because of the leading 1. The dual-norm bounds give exactly the necessary truncations, and negation handles negative slices. Below c the zero slice contributes no nonzero vector. At c it spans the hyperplane, so any off-slice vector completes the rank. This proves the multiplicities and the endpoint rule, including ties. In particular the initial \(K-1\) minima have the proposed common value iff \(\mu\ge c\).

[P] **Scope and the weighted variant (`E5`).** The multiplicity rule, the zero-slice minima and the recurrence above are for the unweighted vector a. For the weighted lattice of the next subsection, with \(a'_j=q^{K-j}2^{i_j}\), the same recurrence applies with three changes. The digit congruence becomes \(u\equiv y\,2^{-i_j}\pmod q\), the update becomes \(y\mapsto(y-2^{i_j}u)/q\), and the truncation uses the suffix weight norms. The zero slice then contributes costs \(4^{\Delta_j}+q^2\) (Euclidean, squared) and \(\max(2^{\Delta_j},q)\) (sup) rather than \(q^2+1\) and q. The clean multiplicity rule is therefore special to the unweighted case. For example the row 41.26.3.B has eleven zero-slice vectors of squared norm \(4+9=13\). A sufficient condition is \(N\ge B\sqrt{q^2+1}\) or \(N\ge Aq\) respectively. Merely \(N>\sqrt{q^2+1}\) fails. At \((11,7,3)\), \(729+243+1=7\cdot139\) gives squared cost 3 off the zero slice.

[P] **Sup norm shortcut.** With \(m\ge(q-1)/2\) every integer of \([-mA,mA]\) has a representation in the cube of radius m. Induct on length by attaching the least digit, since the adjacent intervals centered q apart leave no integer gap. Thus if no vector off the zero slice occurs below q, \(\mu=\max(q,\lceil N/A\rceil)\) in this norm. Under this hypothesis the outer maximum is in fact redundant (`M16`). In particular
\[
 \lceil N/A\rceil\le\lambda_{K,\infty}\le\max(q,\lceil N/A\rceil).
\]
In Euclidean norm using balanced digits in the first nonzero slice gives
\[
 \frac{N}{B}\le\lambda_{K,2}\le
 \max\left(\sqrt{q^2+1},\
 \sqrt{(N/q^{K-1}+1/2)^2+(K-1)(q-1)^2/4}\right).
\]
Indeed the balanced low part has absolute value at most \((q^{K-1}-1)/2\). Consequently \(N=O(q^K)\) suffices for \(O(q)\) in sup norm and \(O(q\sqrt K)\) in Euclidean norm. These upper bounds do not assert uniform sharpness.

### In the positive critical corridor the last Euclidean minimum grows [P]

Fix q and take \(S_K=\lceil K\log_2 q\rceil\), \(0<\eta_K=N/q^K<1\). On a set of K of natural density one,
\[
 \lambda_{1,2}=\cdots=\lambda_{K-1,2}=\sqrt{q^2+1},
 \qquad \lambda_{K,2}^2\gg_q\log K .
\]
This even gives a subsequence with \(\eta_K\to0\) and unbounded last minimum. Thus an arbitrarily small normal distance need not give a short integral transversal.

[P] For \(H\le K<2H\) set \(l=\lfloor\log_q H\rfloor\). Except for \(o(H)\) indices one has \(\eta_K\ge1/l\). Indeed the fractional parts of \(K\log_2 q\) are uniformly distributed since q is odd and greater than one. For any nonzero integer frequency the geometric average is \(O(1/H)\), giving the interval statement by continuous upper and lower approximations and trigonometric polynomial approximation. Since the interval length is \(O(1/l)\to0\), qualitative equidistribution alone gives the \(o(H)\) count (`M15`). Now a point off the hyperplane of squared length \(\le l/100\) gives, up to sign, \(1\le t\ll_q l^{3/2}\) by Cauchy–Schwarz and
\[
 t2^{S_K}\equiv\sum_{j=0}^{l-1} z_{K-j}q^j\pmod{q^l}.
\]
The number of possible right sides is at most \(4^{l/100}(1+2/3)^l<2^l\). Indeed the sum of absolute integer digits is at most \(l/100\) by integrality, \(|z_i|\le z_i^2\). Cauchy–Schwarz alone would give only \(l/10\), for which the bound fails (`M15`), and summing weights \(4^{-|z|}\) per position gives \(5/3\).

[P] For a fixed t the period on the left is at least \(c_q q^l/t\). To see this put \(m=q^l/\gcd(q^l,t)\). For each prime \(p\mid q\), let \(g_p\) be the order of 2 mod p, \(b_p=v_p(2^{g_p}-1)\). An exponent giving 1 mod \(p^a\) is divisible by \(p^{\max(0,a-b_p)}\). In fact after the initial power \(g_p\), a p-th power raises the valuation by one by binomial expansion, and a power prime to p preserves it. Multiply these coprime lower divisors for \(p^a\Vert m\). The distinct \(S_K\) lie in an interval of length \(O_q(H)\), so each right side costs \(O_q(t)+1\) indices (`M15`). Summing gives \(O_q(2^l l^3)=o(H)\), proving the theorem by dyadic summation. Each fixed interval \(0<\eta_K<\epsilon\) has positive density, giving the asserted subsequence by diagonal choice. This is an arithmetic statement about lattices. A density-one restriction on K cannot rule out a single exceptional cycle.

### Direction of the actual vector [P]

Let \(z_j=2^{i_j}\). For closure one needs \(dz\in\Lambda\), equivalently z in the lattice with modulus M, with exact signed height determined by \(Dx=dQ\). The Euclidean normal length of z is \(Q/B=|x|N/(|d|B)\) at closure. It need not be a single slice spacing. Its tangent length is \(\sqrt{\sum4^{i_j}-Q^2/B^2}\). Uniformly,
\[
 2^{i_K}\le\|z\|_2<2^{i_K+1}/\sqrt3,\qquad
 \frac{Q}{B\|z\|_2}\le\frac{\sum_{r=0}^{K-1}(q/2)^r}{q^{K-1}}
 <\frac{q}{q-2}\,2^{-(K-1)} .
\]
Use \(i_{K-r}\le i_K-r\). Thus the tangent length is asymptotic to the full length and is of order \(2^S\) when trailing zeros are bounded. The proposed absolute normal estimate of order q is not a consequence of the corridor. For the mechanical positions \(\lfloor(j-1)S_K/K\rfloor\), each summand of Q lies between \(q^{K-1}/2\) and \(2q^{K-1}\), so the normal length has order K. No integrality of those mechanical words is presumed.

[P] In the weighted problem replace a by \(a'_j=q^{K-j}2^{i_j}\). Each coefficient is a unit mod N, so the determinant is still N. The ambient real hyperplane distances are obtained by substituting \(a'\) for a, though the nearest occupied nonzero slice uses \(\gcd_j a'_j\) times N if this gcd is not one. The digit relation in that hyperplane is \(2^{\Delta_j}e_j-qe_{j+1}\). These rows generate the integral kernel since their maximal minors have gcd one (the two extreme ones are a q-power and a 2-power), and the normal is the primitive part of \(a'\). Closure is exactly the special point \(d\mathbf1\) in the weighted lattice. In particular the presence of many other cube points does not prove closure. Conversely an exact exclusion \(\lambda_{1,\infty}>1\) would exclude that word at unit offset, but there is no such uniform lower bound.

### Reduced-basis certificates [P][C]

The labels give S.K.q and type. A is unweighted. B uses the mechanical word just specified with the displayed S,K. The named types are the actual supports of the seven curves where different, so the comparison does not depend on silently choosing a word for a pair. The m5 support equals its B row. Both tripling and the actual quintupling controls appear at \((7,3)\). Sup entries are unsquared. A caret gives multiplicity. The first table gives exact squared orthogonality defect, a lower bound for squared Euclidean covering radius and two bounds for sup covering radius. The second gives the squared Euclidean upper bounds. The final rows are the full bases in the indicated order, with commas separating coordinates and one vector per line.

[P] The generator starts with \(Ne_1\) and \(e_i+u_i e_1\), \(u_i=-a_i/a_1\bmod N\), using the respective weights. It performs rational LLL with parameter \(99/100\) then projected shortest-vector exchanges and size reductions. Here is a verification independent of the quality of the generating algorithm. With zero-based basis rows \(b_i\), let \(D_i\) be the leading i-row Gram determinant, \(D_0=1\), \(U_{ji}=D_{i+1}\mu_{ji}\) in Gram–Schmidt notation. Fraction-free elimination gives these integers by the bordered minor identity. Membership and \(D_K=N^2\) prove the lattice basis claim. The test \(2|U_{ji}|\le D_{i+1}\) for \(j>i\) proves size reduction.

[P] At a fixed suffix of integer coefficients \(c_j,\ j>i\), suppose the squared orthogonal contribution is \(r/D_{i+1}\). After adjoining \(c_i\) it is \(r'/D_i\) with
\[
 r'=\frac{D_i r+(D_{i+1}c_i+\sum_{j>i}U_{ji}c_j)^2}{D_{i+1}}.
\]
Integrality also follows as this numerator \(r'\) is the Gram determinant of the i earlier rows bordered by the current vector. Each admissible coefficient interval is obtained by an integer square root. Enumerate only one of opposite signs by requiring the last nonzero coefficient positive. At each projected start i, no nonzero point has squared projected length at most \((D_{i+1}-1)/D_i\). Thus these bases are HKZ-reduced, hence satisfy the LLL condition even with parameter 1 by testing the next projected vector. Orthogonality defect squared is \(\prod\|b_i\|^2/N^2\).

[P][C] For the Euclidean minima enumerate the whole ball through a tested full-rank radius, taking the costs of successive rank increases by integer elimination. In dimensions at most three enlarge it to contain the cube of the largest basis sup norm. In higher dimensions enumerate the entire unit cube by splitting the coordinates in half and matching opposite residues, retaining all hash collisions by linear probing. Each half has at most \(3^{13}\) codes, the table has \(2^{22}\) slots, and modular additions fit since \(2N<2^{64}\). Only the hash multiplication wraps, in unsigned arithmetic. The ball witnesses, supplemented in the unweighted case by explicit signed digits, already span at sup radius two. The replay independently checks both lists for every A row by the slice recurrence. The referee recomputed all 22 rows, including the weighted ones, with the weighted variant (`E5`). Every printed basis was also confirmed to be HKZ-reduced by exact enumeration. The HKZ basis norms need not equal the minima: for 7.3.3.B the norms are 25, 25, 30 and the minima 25, 25, 27 (`M16`).

[P] With \(\rho\) the covering radius, \(2\rho\ge\lambda_K\) in either norm. Indeed a segment between lattice points crosses a finite connected chain of intersecting closed covering balls, so vectors of norm at most \(2\rho\) generate the lattice. Half a slice spacing and the center of the unit cube give the other lower bounds. Rounding in reverse Gram–Schmidt order bounds \(\rho_2^2\le\sum_i D_{i+1}/(4D_i)\), and ordinary basis-coordinate rounding gives \(\rho_\infty\le\max_j\sum_i|b_{ij}|/2\).

```text
S.K.q.type N Euclidean^2 sup defect^2 rho2^2-lower rhoInf-lower rhoInf-upper
2.1.3.A 1 1 1 1 1/4 1/2 1/2
2.1.3.B 1 1 1 1 1/4 1/2 1/2
3.2.3.A 1 1^2 1^2 1 1/2 1/2 1/2
3.2.3.B 1 1^2 1^2 1 1/2 1/2 1/2
5.3.3.A 5 2,3,5 1^2,2 6/5 5/4 1 3/2
5.3.3.B 5 2,3,5 1^2,2 6/5 5/4 1 3/2
5.3.3.f2 5 2^2,9 1^2,2 36/25 9/4 1 3/2
5.3.3.f4 5 2^2,9 1^2,2 36/25 9/4 1 2
7.3.3.A 101 10^2,113 3^2,8 11300/10201 113/4 4 11/2
7.3.3.B 101 25^2,27 4^2,5 18750/10201 27/4 5/2 6
7.3.5.A 3 2^2,3 1^3 4/3 3/4 1/2 3/2
7.3.5.B 3 2^2,3 1^3 4/3 3/4 1/2 3/2
7.3.5.q13 3 2^2,3 1^3 4/3 3/4 1/2 3/2
7.3.5.q17 3 2^2,3 1^3 4/3 3/4 1/2 3/2
11.7.3.A 139 3,4^2,5^2,7^2 1^5,2^2 58800/19321 7/4 1 5/2
11.7.3.B 139 4^3,5,6,7^2 1^5,2^2 94080/19321 7/4 1 3
11.7.3.m17 139 4^3,5,6,7^2 1^5,2^2 109760/19321 7/4 1 7/2
27.17.3.A 5077565 7^3,9^4,10^10 1^9,2^8 1260236880000000/1031266653169 17/4 1 5
27.17.3.B 5077565 10,11^6,12^4,13^6 1^9,2^8 629849400672780288/1031266653169 17/4 1 8
27.17.3.p187 5077565 8,9,10,11^6,12^7,13 1^12,2^5 70957298552684544/1031266653169 17/4 1 8
41.26.3.A 342842572777 10^25,17 1^3,2^23 549100000000000000000000000/117541029708352541491729 13/2 1 7/2
41.26.3.B 342842572777 13^11,14^11,15^4 1^5,2^21 135247972569194401593694617600000/117541029708352541491729 13/2 1 15
Euclidean covering radius squared, upper bounds
2.1.3.A 1/4
2.1.3.B 1/4
3.2.3.A 1/2
3.2.3.B 1/2
5.3.3.A 55/24
5.3.3.B 55/24
5.3.3.f2 71/24
5.3.3.f4 71/24
7.3.3.A 119391/3640
7.3.3.B 787011/48100
7.3.5.A 13/8
7.3.5.B 13/8
7.3.5.q13 13/8
7.3.5.q17 13/8
11.7.3.A 657017068849/90345005520
11.7.3.B 1977195041/275064336
11.7.3.m17 28501176367/3918499200
27.17.3.A 2849615704064606491719740756371937197326388895441701032955983222156960452482496822557943/108188792629765907059384125375975251245866167624786885262028291387698806699871396168000
27.17.3.B 21533518543284090640985562204948560774683811826421589172032456255143058892690990063994936117119880939637/782688296619756367851362770890074812236078996870183606249588021630623930188427291852841426234567599280
27.17.3.p187 565974241353378930765162909388646714238330488479208892753391960342720210861487155072067680114397935263241/21067806179138151026963695441661446800360894830429521987891148100149613791821922979719993662263826872960
41.26.3.A 105414350919554302114886266318992713716853496934417131060156662921189277336572901674739700418436139776730690525717406993939216886809819384316031752115840277339489405972104295386144899120421010868374006564243282950046627290170509095079186948784492365023421543/2061352201341075432225567066652981989199368866634819573001062010781538973522761855089071382197091213573643636383077390020030008293987841241600551101888726277570195092922071753089189132512552222634810938576481739059819195229351229140985083290198411286657600
41.26.3.B 362041018310597977584954343712805122715582685528159915679560982246074813774982696380587998614440836466148814574746661215791929525565120357979208838762990689450093494214761495526876019294598569355072124360229144258889876512035655874288951112671705566762854961213/6949871885672843871392322596331575826716570818891742074521793772053315470960928553434552651165808795999343916164210025927288501193750202390425898970876318238757912045865832231580309138351996825490532051325022390853672553272328677937508183844510212201979944320
HKZ rows, same order
2.1.3.A
1
2.1.3.B
1
3.2.3.A
1,0
0,1
3.2.3.B
1,0
0,1
5.3.3.A
1,0,1
-1,1,1
0,2,-1
5.3.3.B
1,1,0
-1,1,1
0,-1,2
5.3.3.f2
1,1,0
-1,0,1
1,-2,2
5.3.3.f4
1,1,0
0,-1,1
1,-2,-2
7.3.3.A
-1,3,0
0,1,-3
-10,-3,-2
7.3.3.B
-4,3,0
0,4,-3
-1,-5,-2
7.3.5.A
1,1,0
-1,0,1
1,-1,1
7.3.5.B
1,1,0
-1,0,1
1,-1,1
7.3.5.q13
-1,1,0
0,-1,1
1,1,1
7.3.5.q17
-1,1,0
0,-1,1
1,1,1
11.7.3.A
1,1,0,0,0,0,1
-1,0,-1,-1,0,1,0
0,1,0,1,1,0,-1
1,0,0,-1,-1,1,-1
1,-1,-1,0,1,1,0
0,0,-1,-2,0,-1,-1
0,-1,-2,0,-1,-1,0
11.7.3.B
1,-1,0,1,1,0,0
0,0,-1,1,0,-1,-1
-1,0,-1,0,1,1,0
1,1,-1,0,0,-1,1
0,0,1,-2,0,-1,-1
1,2,0,0,0,1,0
-1,0,2,0,0,-1,1
11.7.3.m17
-1,-1,-1,0,1,0,0
1,0,0,-1,-1,1,0
1,-1,1,0,0,0,1
1,-1,0,1,0,-1,-1
1,1,1,1,1,1,1
-1,0,0,1,-1,2,0
-1,-1,2,0,0,0,-1
27.17.3.A
-1,0,-1,1,1,0,0,0,1,0,-1,0,0,0,1,0,0
0,0,-1,0,-1,1,1,0,0,0,1,0,-1,0,0,0,1
0,-1,0,-1,1,1,0,0,0,1,0,-1,0,0,0,1,0
-1,0,0,-2,1,0,0,0,1,0,-1,0,0,0,1,0,0
0,-1,0,0,-2,1,0,0,0,1,0,-1,0,0,0,1,0
0,0,-1,0,0,-2,1,0,0,0,1,0,-1,0,0,0,1
0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0
0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,3,0
1,1,-1,-1,0,-1,-1,0,-1,0,0,0,1,0,-1,0,-1
0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0
0,0,-1,0,0,-1,-2,0,0,0,1,0,-1,0,0,0,1
0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0
0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0
0,0,0,0,0,0,1,-2,-3,0,0,0,0,0,0,0,0
27.17.3.B
-1,0,-1,0,1,1,0,-1,0,1,1,0,-1,0,1,1,0
1,-1,0,1,-1,-1,-1,0,1,-1,-1,-1,0,1,1,0,0
0,-1,0,0,-2,0,-1,0,0,0,1,0,-1,1,1,-1,1
1,0,1,0,0,1,0,2,0,1,1,1,0,0,0,0,1
1,0,1,1,0,-1,1,1,2,0,0,-1,1,-1,1,0,0
1,2,1,-1,1,0,0,1,0,-1,0,1,1,1,-1,1,-1
-1,1,0,0,1,-1,2,-1,1,0,0,-1,-1,1,0,0,-1
0,1,0,-1,-1,-1,-1,-1,0,0,1,1,-1,-1,0,0,-1
-1,0,1,1,0,-2,0,-1,0,-1,0,-1,2,0,1,1,0
-1,-1,1,-2,-1,-1,0,0,-1,-2,0,1,1,1,0,0,0
-1,0,-1,0,1,1,0,1,1,0,-2,0,-1,0,1,1,0
-1,0,0,-1,1,2,1,-1,0,0,-1,1,-1,0,0,-1,1
0,0,0,0,0,0,0,0,0,0,0,0,2,1,-3,0,0
-1,-1,0,0,-1,0,1,0,-1,-1,-1,-1,-1,0,0,1,1
0,1,0,0,0,-1,0,1,-1,1,2,0,-1,-2,0,0,2
1,0,-1,0,-2,-1,0,-1,0,0,0,1,0,2,0,-1,-1
1,0,1,0,-1,-1,0,-1,-1,2,-1,0,1,0,-1,-1,0
27.17.3.p187
1,1,0,0,1,1,0,0,0,1,0,1,0,0,0,1,-1
0,0,0,1,-1,1,0,1,0,0,1,0,1,1,0,-1,1
-1,-1,0,0,-1,-1,0,0,0,-1,0,-1,0,0,0,1,-2
-1,0,0,0,1,0,0,1,1,0,1,0,-1,0,0,0,2
0,0,0,1,-2,-1,0,-1,0,0,-1,0,-1,-1,0,1,-1
0,0,0,0,0,0,0,0,0,0,0,0,0,-2,1,3,0
1,0,-1,-1,0,1,0,0,1,0,0,-1,1,0,2,0,0
2,1,-1,0,-1,1,0,-1,1,1,-1,0,0,1,-1,0,1
-2,-1,0,0,0,-1,0,-1,0,0,0,2,-1,0,0,1,0
0,-1,1,1,0,1,-1,1,-1,1,0,-1,0,0,-1,0,-1
0,0,0,-1,-1,2,0,-1,0,0,-1,0,-1,-1,0,1,-1
0,1,0,-2,0,1,-1,1,-1,1,0,-1,0,0,-1,0,-1
1,-1,-1,0,1,-1,1,0,-1,-1,-1,0,0,1,0,1,0
1,-1,0,0,0,2,-1,1,0,-1,-1,1,1,0,1,0,-1
0,0,-1,0,1,1,-1,-1,-1,0,0,-1,-1,1,1,0,-2
-1,1,0,1,1,0,0,-1,1,0,-1,-1,0,1,-1,1,-1
0,0,-1,0,1,1,1,0,1,0,-1,1,0,-2,-1,1,1
41.26.3.A
1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0,0
0,1,1,-1,0,-1,1,0,0,-1,1,1,0,-1,-1,1,0,1,-1,0,0,0,1,-1,1,1
1,1,-1,0,-1,1,0,0,-1,1,1,0,-1,-1,1,0,1,-1,0,0,0,1,-1,1,1,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,3,0,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0
0,1,1,-1,0,-1,1,0,0,-1,1,1,0,-1,-1,1,0,1,-1,0,0,0,1,0,-1,-2
0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0
41.26.3.B
-2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-1,-1
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,-3,0,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,-3,0
2,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
-2,-1,1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
2,1,-1,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
-1,0,-1,0,1,1,0,-1,0,-1,0,1,1,0,-1,0,-1,0,1,1,0,-1,0,1,1,0
-2,-1,1,-1,1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-1,-1,1,-1,3,0,0
2,1,-1,1,-1,1,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
-1,0,-1,0,1,1,0,-1,0,-1,0,-1,0,-1,0,-1,2,0,1,1,0,-1,0,1,1,0
1,0,1,0,1,0,1,0,1,-2,0,-1,-1,0,1,0,1,0,-1,-1,0,1,0,-1,-1,0
1,0,1,0,-1,-1,0,1,0,-1,-1,0,2,0,1,0,1,0,-1,-1,0,1,0,-1,-1,0
1,0,1,0,-1,-1,0,1,0,1,0,1,0,1,-2,0,-1,-1,0,2,0,1,0,-1,-1,0
1,0,1,0,-1,-1,0,1,0,1,0,-1,-1,0,1,0,-1,-1,0,2,0,1,0,-1,-1,0
-1,0,-1,0,1,1,0,-1,0,-1,0,1,1,0,-1,0,1,1,-2,1,0,-1,0,1,1,0
2,0,2,0,0,-1,1,-1,0,0,-1,-1,1,0,0,-1,1,2,-1,1,0,0,-1,-1,1,0
-1,0,-1,0,1,1,0,-1,0,1,1,-2,1,0,-1,0,-1,0,1,1,0,-1,0,1,1,0
-2,-1,1,-1,1,-1,-1,1,-1,1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-1,-1,1,3,0,0,0
2,0,-1,1,1,-1,1,0,-1,0,0,0,1,0,1,2,0,0,0,1,0,-1,1,1,-1,1
0,-1,0,0,0,1,0,1,2,0,0,0,1,0,1,2,0,0,0,1,0,-1,1,1,-1,1
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,-3,0,0,0,0,0
-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,2,0,-1,2,0,-1,0,-1,2,0,1,1,0
0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-1,3
```

## 184.4 · A simultaneous obstruction to using local success as a global test

**[P]** Fix any \(r\ge2\), any height floor and any threshold for the last Euclidean minimum. There are infinitely many primitive two-run words with \(K=n+1,\ S=\lceil K\log_2 3\rceil\), full group \(S_n\) on R, **good reduction of R at 7**, and
\[
 7^r\mid D,\quad 7^r\mid R(3)=P(2),\qquad D\nmid Q .
\]
Both marked roots are simple mod 7. Every point on the positive rational cycle for constant \(+1\) can be above the given floor. At the same time the first \(K-1\) Euclidean lattice minima can equal \(\sqrt{10}\) and the last exceed the threshold. This separates even deep marked local lifting combined with the large last minimum from integral closure. There is no assertion about passing every prime of a given D.

[P] Use the two runs at \(0,2,\ldots,n+1\) of the symmetric family (the second run contains every index from 2 through \(n+1\)). The unique long run ensures primitivity. Then \(Q=5\cdot3^n-2^{n+2}\). Start with \(n\equiv1\bmod6\), \(S\equiv1\bmod3\) at 7. The congruence \(5(3/2)^n=4\bmod 7^r\) determines a unique lift of n modulo \(6\cdot7^{r-1}\) since \(v_7((3/2)^6-1)=1\). With n fixed so, \(2^S=3^{n+1}\bmod7^r\) determines a unique lift of S modulo \(3\cdot7^{r-1}\) since \(2^3=1+7\). At each stage the seven next choices add the seven distinct multiples of the current modulus, by the binomial theorem. At level two \(n\equiv31\bmod42\), hence \(n\equiv3\bmod7\). For the scaled R the only possible repeated root of \((Y-1)f\) mod 7 is therefore 1, and division by \(Y-1\) removes the repetition. For P use
\[
 (3-X)P=3^n(3-X+X^2)-X^{n+2}.
\]
The derivative on the right at 2 is nonzero mod 7 since \(3\cdot3^n-(n+2)2^{n+1}\equiv 9-20\pmod7\). This proves simplicity at the mark. [C] The Gate 0 table gives the unique residues through level nine and an exact critical-length example at level three, using bit lengths to determine S.

[P] On the n progression the real values \((n+1)\log_2 3\) are uniformly distributed modulo the S modulus by the same geometric-sum argument as above. Thus the required ceiling congruence and any open subinterval for \(\eta=D/3^{n+1}\) in \((0,1)\) hold together with positive density. Choose a sufficiently large integer H, then an interval with closure inside \(H+1/3<5/(3\eta)<H+2/3\). Since
\[
 Q/D=\big(5/3-(4/3)(2/3)^n\big)/\eta ,
\]
the starting value lies strictly between H and \(H+1\) for large n. The first odd step followed by halving gives \((3x+1)/4>3H/4\), the next run increases, and the final halvings descend to x. Taking \(3H/4\) above the floor suffices. Intersect with the density-one lattice theorem. The construction follows the template of Dossier #40 §148.3 and Dossier #48 (main separation); the 7-adic depth, the Galois group and the lattice minima are new. These cycles lack integrality even when the marked local tests and the indicated geometric conditions hold simultaneously.

## Theorem M audit and elimination filter

[R: Theorem M, Test 53, extensions through Tests 93, 97, 133, 138, 153 and the recent dossiers] [P] A uniform implication cannot yield a conclusion that fails for a member of the class on which all its premises hold. The entries audit the precise information discarded. They do not assert that every certificate is invariant under every control.

| Row | 183 · fields and denominators [P] | 184 · geometry and lattices [P] |
|---|---|---|
| F0 · general rules | Algebra of a branch composite permits prescribed parity rules with no termination hypothesis. No inference from general decidability is used. | Integral caps and lattice counts exist for arbitrary branch lists, including nonterminating rules. |
| F1 · local symmetry | R and P at fixed q ignore d. Negation relates the two ternary signs over the adics. The positive sign of the actual start remains essential. | Terras lists and N ignore the offset. F coefficients do retain it, but the support alone does not. |
| F2 · sparse changes and ambient extensions | The high swap has word 10 and exactly the same word field. The old marked equation need not survive an edit. | All real slices are present. Two changed arrows can alter which integral labels encounter one, without changing the word polytopes. |
| F3 · bounded steering | Replacing the constant d by the individual offsets destroys its common factor. The ray needs only 1 and 7. | The all-ones ray obeys every prefix lower bound. Its actual carries are chosen at the visited sites. |
| F4 · exceptional sets | A distribution over primes or words does not control primes of the particular denominator. | Even the density-one Euclidean lower bound misses exceptional K. It would still test the wrong radius on enormous power vectors. |
| F5a · rational closure | Every word closes at its own odd-denominator rational. The joint construction passes an arbitrary 7-power. | The marked point lies on F at that rational parameter. A lattice point in a ball need not have the prescribed coordinates. |
| F5b · fixed complexity and simultaneous constraints | The finite classification cannot bound the degree of a counterexample. Independent signs in a multiquadratic field do not make numerator events independent. | The all-dimension recurrence decides one pair at a time. It gives no exclusion uniform over the ordered power set. |
| F6 · equivalent reformulations | Demanding a missed prime power for each remaining positive primitive word reinstates the exact denominator problem. | For unit offset the missing all-ones point in every eligible weighted lattice is already the desired cycle obstruction. Hitting 1 on every infinite parity lift is likewise circular. |
| F7 · termwise bounds | Orthogonality of characters or the size of a conjugacy class does not bound the particular character sum at Q below the single-hit threshold. | A discrete Fourier filter for congruence has terms of modulus one before normalization. A volume or square-root estimate cannot certify a zero at one target by itself. |
| F8 · entropy and capacity | Factor degrees count possible permutations. They impose no bit budget on an actual positive orbit. | The exact volume gap measures rounding at fixed mesh. It persists across both signs and at quintupling, where fair logarithmic slope has opposite sign. |
| F9 · unseen lifts | The high rational construction passes both marked tests at arbitrary depth at one prime. The all-ones prefix for the original map lifts to \(-1\bmod2^S\), never selecting a fixed positive start at every depth. | Any finite staircase test leaves continuations. The inverse neighborhood of 1 through any given finite depth can miss the swap. |
| F10 · switched attachments | The multiset of images is unchanged by the swap. Factoring a word field does not recover the association of sources to those images. | The swapped high two-cycle and the original two-cycle have the same word geometry. No equality of entire marked graphs is needed. |
| F11 · finite Haar registers | Haar-distributed local residues do not mark one prescribed positive lift or a varying offset history. | Even a complete finite parity bijection measures each cylinder once and says nothing about the ultimate positive lift. |
| F11-NF · norm analogues | The extension is an auxiliary field of roots. Neither norms nor inertia impose positivity in the original rational embedding. | Similar covolume constraints over other rings lack the ordered powers and fixed carry. The real estimates keep order but admit the rational examples. |
| F12-GGT · affine groups | The affine element of a closing word fixes a point without being the identity. Symmetry of the auxiliary roots cannot change that distinction. | A hyperplane kernel or undirected word metric records relations, without the directed positive branch selector. |
| F-REC · repeated records | Both evaluations equal Q. Repetition multiplies Q and D by the same geometric factor. Shared records are counted only once. | The two lattices are related by coordinate scaling. The area, Pick numbers and Ehrhart numerator are deterministic functions of one support. |
| F-LOC · local limits | A finite view of a word cannot see every denominator factor or an arbitrarily distant offset change. | Bounded-depth parity frequencies survive the sparse ray. Neither their limits nor a fixed local graph view forbid that trajectory. |

**Decision [P][H].** Reject Galois size, discriminant magnitude, square-class rank, intrinsic volume, generic mixed counts and successive minima as standalone global tests. Retain the exact single-word exclusion at a good prime, the local lifting tests, the signed-digit rank computation and the toric contact law as conditional tools. The unsolved steps are an all-prime obstruction for every eligible integral closure and a pointwise exclusion of escaping positive lifts. No improvement to an unconditional orbit floor or probability of convergence is claimed.

## Reproducible appendix · replay

[C] **Replay (`E1`).** The bundle contains:
- the standard-library Python modules `gate.py`, `gal.py`, `local.py`, `wild.py`, `tower.py`, `terr.py`, `poly.py`, `lattice.py`, `generate.py` and `radix.py`;
- the C11 unit `ternary.c`;
- the assembler `assemble.py`, the prose sources, a manifest and the eight literal tables.

The certified replay is **path-free**:
- The driver resolves its own directory and receives the repository root as an argument. It fails closed if the frozen statement digest differs from `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.
- The manifest lists only files inside the bundle, and the assembled manuscript is checked by a separate digest.
- It compiles `ternary.c` with `-std=c11 -Wall -Wextra -pedantic`, at `-O2` or `-O3` with identical output and no warnings, into a fresh temporary directory outside the bundle.
- Under `(ulimit -v 240000 && timeout 12s …)` it recomputes all eight tables, compares each byte for byte, and reassembles and compares the manuscript.

The Stage-2 relocated replay passes in 5.33 s with a 50.7 MB peak. Stored tables are never inputs to the calculations. No random seeds, network services, computer algebra system or floating-point decision are needed.

The table stems identify the checks:
- **Gate** covers the control and lifting witnesses.
- **Gal** covers Frobenius, the census and the resolvents.
- **Local** and **wild** cover the independent determinant and valuation computations and the lifted splitting field.
- **Tower** factors the full triangle and eliminates the square classes.
- **Terr** checks determinants, faces, root signs and the finite anchors of the analytic proof.
- **Poly** checks supports, projections and contacts.
- **Lattice** regenerates the bases, certifies the projected searches, cross-checks the radix recurrence and exhausts the unit cubes with the C matcher.

A passing replay certifies the finite calculations and the consistency of the document. The infinite deductions are the arguments in the text. Self-replay cannot detect an assertion-only weakening of a checker (`M18`). The independent recomputation in the Referee Certification Record covers that gap.

| Certificate | SHA-256 |
|---|---|
| `gate.table` | `e38e144cf1740d37da076c0c72292e2880c64137ef38600aef57cf3a7160d121` |
| `gal.table` | `d105f2379d124dd55c680f5ec08930465e2ebf38fa684147903fba07386c378b` |
| `local.table` | `61b3781bd2e48771e800eb262e5c40468e6a2bfc8d27cf4ec49574f39b436e09` |
| `wild.table` | `46c21253c3a4524ed8d555b3c40946f2a9796caf41aa5ea5c0d4db618e4f7e1a` |
| `tower.table` | `f552d78f32af082e8163afad87874902889a572adb1ed476889e88eac1a67c19` |
| `terr.table` | `0e42ca6d58f81a17c4cf84e2d9460bb74d3fd513bf3385301fa646e04d5f29b2` |
| `poly.table` | `b6957ee6145b5dd507327a5c38874233adef3fae2ac1a30bf790b6dc818bacb0` |
| `lattice.table` | `a08059400440a139f865070f8df95ef943c7be5b8d0ee5ae460b8f142879ddb7` |

---

## Referee Certification Record

- **Verdict.** `STAGE-2 CERTIFIED WITH ERRATA`: Wave 154 cross-model hostile refereeing of Candidate Dossier #58, whose Stage-1 is Wave 129A (Continents 183–184, Tests 210–211). **0 fatal errors, 7 errata (`E1–E7`), 21 minor notes (`M1–M21`).**
- **Integrity.**
  - The frozen statement digest `9932b904…c74f` was verified. The manifest verifies 34/34 in place.
  - The Stage-1 driver is **not** relocation-safe (`E1`). It changes directory to its original location, hardcodes the repository path, creates temporary files inside the original bundle, and its manifest lists a file outside the bundle. This recurs Dossier #56 `E1` and Dossier #57 `E1`.
  - With these dependencies removed, the relocated replay passes in 5.33 s (50.7 MB peak) under the 240 MB / 12 s cap. All eight tables and the assembled manuscript are byte-identical. The C11 unit compiles with zero warnings.
  - Tamper checks fail closed:
    - an unhashed table edit fails the manifest;
    - the same edit with a re-hashed manifest fails recomputation;
    - an output-changing source edit fails recomputation;
    - an untampered relocated copy passes;
    - an assertion-only weakening passes, which self-replay cannot detect (`M18`).
- **Independent recomputation.** The referee wrote clean-room standard-library Python and C11 code from the definitions alone: 59 programs, 197 capped runs. The checks span five families, with **564,664 exact assertions, 0 failures and 0 numerical mismatches**.
  - **Gate 0** (99,144):
    - all controls, cycles and rational closures;
    - unique start classes;
    - CF cycles, with CF1 reaching 1 below \(2^{16}\);
    - the swap and the ray (256 steps, 120 edits);
    - uniqueness of the 7-adic family through \(r=9\);
    - the critical sample; the derivative, squarefreeness and \(Q/D\) identities.
  - **Galois** (40,924):
    - the one-run discriminant law;
    - two-run certificates for \(n\le25\);
    - every control pattern, \(M=71\cdot14303\) and the unique root 3;
    - the Christoffel classification for \(m\le40\), with exact gcds and remainder sequences;
    - all 42 census rows, all 1,012 codes and all 37 exceptional rows;
    - the \(F_{20}\) sextic resolvent, with 52 its only integer root.
  - **Discriminants and tower** (249,790):
    - all 14 control discriminants, by two independent routines;
    - the \(S\le12\) census and the joint table, extended to \(S\le12\) and \(q=3,5,7\);
    - \(\pi\)-adic arithmetic in \(\mathbb Z_2[\omega][\pi]\) reproducing every wild row;
    - \(T=18\) by the conductor–discriminant formula;
    - all 820 radicands, rank 742, all 78 kernel relations and all 40 factor rows;
    - the global discriminant formula.
  - **Staircases** (151,172):
    - all 90 rows × 11 columns, with volumes by five methods, faces by brute-force face lattices and roots by Sturm sequences;
    - \(E(1)=c_n\) by words;
    - the counts 3413 and 366;
    - anchors to \(d=330\) and the central estimate to odd \(d=289\);
    - the analytic constants;
    - growth \(\to e^{-a}/(1-a)\).
  - **Polygons and lattices** (23,634):
    - the polygon rows;
    - the full mixed and torus matrices, from resultants modulo two 61/62-bit primes plus exact axis corrections;
    - the contact law on all 42 ordered pairs;
    - every edge loss;
    - all 22 lattice rows, including the weighted ones;
    - all 22 bases HKZ-reduced, by exact Fincke–Pohst through \(K=26\);
    - the slice theorem for \(q\in\{3,5\}\), \(K\le8\);
    - the tangent and normal inequalities over all words with \(S\le11\);
    - the corridor illustration to \(K=60\).
- **Dependency audit.**
  - Every \([R]\) is standard or re-proved; see the External dependency map.
  - Both arXiv citations were located. Thawinrak's Theorem 1 matches as attribution. Avila–Ferroni–Morales requires strictly positive increments, which is consistent with keeping \(q=3\) real-rootedness at \([H]\).
  - Prior-art overlaps with Dossiers #40, #43, #44, #45, #48, #50, #56 and #57 are recorded in the crosswalk.
  - No contradiction with the Elimination Filter or with any certified dossier was found. The genera agree with #48, the \(p187\) polygon with #45, and the Catalan count with #50.
- **Absorbed errata.**
  - `E1` Path-free, relocatable replay; the manifest is confined to the bundle.
  - `E2` Prior-art crosswalk: Dossiers #40, #45, #48, #50 and the control sources. The \(g=I\) certificate and the Catalan count are re-derivations.
  - `E3` The high swap is credited to Dossiers #50, #56 and #57, not Test 97.
  - `E4` The per-\(i\) telescoping inequality \(\Delta B_{d,i}[n-1]>0\) in the unimodality induction.
  - `E5` The scope of the slice theorem is the unweighted lattice; the weighted variant is given, and all 22 rows were verified with it.
  - `E6` External dependency map, with precise scopes of Thawinrak, Avila–Ferroni–Morales and the Baker–Khovanskii sources.
  - `E7` Corrected numerical summary:
    - the algorithm holds at every prime;
    - the census word set is all words of weight at least 2;
    - the marks are \(R(3)=P(2)=Q\) and \((2,q)\);
    - the tower field uses \(|D|\);
    - \(S_n\) is proved for odd \(n\) only;
    - the minima recurrence is for the unweighted lattice;
    - "refutes the proposed Euclidean collapse" replaces "disproof".
- **Absorbed minor notes.**
  - `M1` Oddness versus integrality in the swap.
  - `M2` \(P\) discriminant at \(i_1=0\).
  - `M3` Eisenstein detail and \(\varpi\)-normalization.
  - `M4` "Non-\(S_n\) cases" replaces "solvable exceptions".
  - `M5` Three one-line justifications in §183.1.
  - `M6` Code convention, distinct resolvent values, and the \(V_4\) divisor search.
  - `M7` Every prime; factorial cost.
  - `M8` Discriminant certificate semantics.
  - `M9` Wild subgroup \(\operatorname{Gal}(N/L_0)\) and Hasse–Arf.
  - `M10` Section numbering and the \(|D|\) radicands (signed radicands would give rank 743).
  - `M11` Staircase presentation: vertex integrality, \(E(1)\) for T and H, \(\delta\ge1\), Newton's inequalities, \(E(-1)=0\), the doubled hypothesis, the Fourier convention.
  - `M12` Meaning of 3413 and 366; the printed base facts.
  - `M13` Mixed-area normalization, the vertical edge, the slope-zero branch.
  - `M14` \(F_u\ne0\) from coprimality; \(\mathbb F_{1009}\) as a consistency check.
  - `M15` Integrality in place of Cauchy–Schwarz; qualitative equidistribution; \(O_q(t)+1\).
  - `M16` Redundant maximum; HKZ norms versus minima.
  - `M17` Weak rank lower bound; \(l\ne5\) essential.
  - `M18` Self-replay limits; `-O2`/`-O3`.
  - `M19` Public hygiene: no absolute paths or internal labels.
  - `M20` Even-\(n\) certificates exist but are not claimed; the Christoffel-prefix remark is unchecked and not load-bearing.
  - `M21` Continent-to-dossier mapping.
  - Autopsy and STATUS wording is referred to the maintainers' reconciliation pass.
- **Residual trust.**
  - The paper proofs were read by the referee, with no kernel check.
  - Not re-implemented independently: the factorial wild decision rule, the explicit \(\sigma\) automorphisms on \(p187\) (the filtration follows from verified differents and standard theory), and the \(\kappa\)-convolution identity of the positivity lemma (its conclusion was checked on every row and on 300 random cap lists).
  - The density-one corridor theorem was audited and illustrated to \(K=60\), not computed.
  - Census \(S_n\) equalities use the same Frobenius method as Stage 1.
  - Primality rests on deterministic Miller–Rabin below \(3.3\cdot10^{24}\).
  - Open (`[H]`):
    - real-rootedness of \(h^*\) at \(q=3\) beyond the 90 certificates (exploratory evidence to \(k=25\));
    - \(S_n\) for the two-run family at even \(n\);
    - an all-prime obstruction for every eligible integral closure;
    - a pointwise exclusion of escaping positive lifts.
