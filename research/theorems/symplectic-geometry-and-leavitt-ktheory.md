# Stage-2 Certified Dossier #53 — Symplectic Dynamics and Algebraic Graph Invariants of Collatz Maps: The Chamberland Standard Map, Baker Lifts and Finite Reversible Laws; Leavitt Path Algebras, Algebraic K-Theory, Hochschild Homology and Bowen–Franks Smith Forms (Continents 173–174)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 127B; cross-model hostile referee certification Wave 149; `0` fatal errors, errata `E1–E6` and minor notes `M1–M10` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work (0 lines). `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **open**. Nothing here proves or disproves it, and no numerical floor (including $2^{71}$) improves.
>
> **Scope of the fixed-point census (`E6`).** The complete real and complex census of §173.2 is for the four systems \((q,d)=(3,1),(3,-1),(3,5),(5,1)\). Among these four, only \((3,5)\) has nonreal fixed points (four). For general \(q\ge3,\ d>0\) the root rule of §173.2 enumerates and types all **real** fixed points only.
>
> **External dependency map (`[R]`, `E2`, `E3`):**
> - **Load-bearing external inputs:**
>   - Moser's stability theorem for an elliptic fixed point of a \(C^4\) area-preserving map with \(e^{ik\omega}\ne1\ (k=1,\dots,4)\) and nonzero first Birkhoff constant (J. Moser, *Stable and Random Motions in Dynamical Systems*, Princeton 1973, Thm 2.12; implementation in B. Khesin, S. Kuksin, D. Peralta-Salas, [arXiv:1911.04363](https://arxiv.org/abs/1911.04363), Appendix C). Enters §173.3 only.
>   - The Ara–Brustenga–Cortiñas long exact sequence in the form of J. Gabe, E. Ruiz, M. Tomforde, T. Whalen, [arXiv:1407.5094](https://arxiv.org/abs/1407.5094), Prop. 3.4. Enters the \(K_1\) formulas only; \(K_0=\operatorname{coker}B\) is classical.
>   - The graded-ideal theorem for row-finite graphs (M. Tomforde, *J. Algebra* 318 (2007); survey: G. Abrams, [*Leavitt path algebras: the first decade*](https://link.springer.com/article/10.1007/s13373-014-0061-7)). Its key uniqueness step is also proved inline in §174.3.
>   - The purely infinite simplicity criterion of G. Abrams and G. Aranda Pino, [arXiv:math/0509496](https://arxiv.org/abs/math/0509496).
>   - The Morita theorem of G. Abrams, A. Louly, E. Pardo, C. Smith, [arXiv:0812.0553](https://arxiv.org/abs/0812.0553), **Theorem 1.25** (equal determinant Franks pairs), with Corollary 2.9 for isomorphism.
>   - The identification of the talented monoid with the positive cone of graded \(K_0\) (R. Hazrat, H. Li, [arXiv:1903.09406](https://arxiv.org/abs/1903.09406)).
>   - The Hochschild resolution, the reduction to the core and the Connes SBI computation are proved inline. Weibel and Ara–Cortiñas are comparisons only.
> - **Repository context only (not proof inputs).** These are [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–2 and [`docs/STATUS.md`](../../docs/STATUS.md) §1, Tests 53–54, 59, 64, 76, 93, 116–117, 133, 153 and 186–197. They are cited for scope and for the `Theorem M` row labels. Several cited rows carry flags. The rows of Tests 116–117, 133, 153, 186, 193, 194 and 196 contain conditional sub-results or external-review recommendations. **None of them is used in any proof below.**
>
> **Prior art (`E1`):**
> - **The interpolation.** M. Chamberland, *A continuous extension of the 3x+1 problem to the real line*, Dynam. Contin. Discrete Impuls. Systems **2** (1996), 495–509. The function \(C\) of §173.1 is his interpolation (with offset \(d\) and multiplier \(q\)).
> - **[Stage-2 Dossier #32](./coalescence-and-entire-dynamics.md)** (§9.1, §11) and **[Stage-2 Dossier #51](./holomorphic-dynamics-and-boolean-coding.md)** (§169.1, §169.4). They already certify, for the one-dimensional map \(C=C_{3,1}\):
>   - the positive real fixed points \(p_i\in(i,i+1)\);
>   - the fixed point \(-1\) with multiplier \(3/2\);
>   - one-dimensional horseshoes;
>   - the five–eleven two-edit control.
>
>   The positive-axis part of §173.2 for \((3,1)\) therefore overlaps those dossiers. The planar standard map \(F\), its stability types, the complex census, the twist and the planar non-integrability are new.
> - **[Stage-2 Dossier #49](./permuton-braids-and-free-prob-connes.md)** (§167.5 and §168.6).
>   - §167.5 contains the \(\{1,7\}\) sparse escaping ray and the five–eleven control used in §0.3.
>   - §168.6 studies the undirected graph \(S_p\) with edges \(\{i,i/2\},\{i,(qi+d)/2\}\). The two-branch graph \(E^{(2)}_m\) of §174.6 is its directed form.
>   - Dossier #49 contains a Connes **metric** and no K-theory. The Leavitt, K-theoretic, homological and Smith-form results here are new to the repository.
> - **[Stage-2 Dossier #14](./shift-ideals-and-inverse-branch-cstar.md)** proves the sign-blindness of the inverse-branch \(C^*\)-algebras. Row F1 of `Theorem M` below is its algebraic counterpart.
>
> **Stage-1 autopsy:** [`wave127b-c173-symplectic-geometry-and-c174-leavitt-ktheory.md`](../autopsies/wave127b-c173-symplectic-geometry-and-c174-leavitt-ktheory.md). Where its summary differs from this dossier (fixed-point scope, attribution, flags), this dossier governs (`E1`, `E2`, `E6`).

**Continents 173 and 174 · Paper proofs and reproducible exact certificates · 0 Lean lines**

**[P] Verdict. Both global engines fail Gate 0. The conjecture remains open.** The standard map loses a longer cycle at its third entry. A faithful area extension needs room to store the past. The strongest forward algebra invariant already counts precisely the components one would need to exclude. No cycle or divergence exclusion for the frozen problem follows.

**[P][C] Permanent results.** The real plane map has nonzero first twist at the origin and full shifts on arbitrarily many symbols, with no global meromorphic first integral. The integer dynamics nevertheless reduces to three matrix traces. For inverse graph algebras a compact space of exit paths controls all proper graded ideals, and a single constant function gives the entire exit relation in ordinary \(K_0\). For the two-branch graphs the Smith group at \(q^k\), \(q=3,5\), is free of rank \(k\) at every depth. At unramified primes there is a cyclotomic norm formula, a characteristic-\(p\) test and, for tripling, forced even determinant. Singular examples occur already at \(p=5\).

**Scope and notation.** [P] indicates a mathematical deduction here. [C] indicates an exact finite calculation reproduced below. [R: source] identifies an imported fact or historical context. [H] marks an outstanding obligation or a proposal, including a proposal subsequently refuted. A proof using a named external theorem is conditional only on that stated standard input. No result here is a kernel certification. We use \(K\) for a field and, in word formulas only, for the number of odd letters. Direct sums and finitary matrix algebras use finite support. Graph operators act on finitely supported columns.

## 0. Gate 0 before permanent theory

[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–2, [`docs/STATUS.md`](../../docs/STATUS.md) Tests 186–197; context only, see the dependency map] The target uses raw even halving and odd \(3x+1\). We work with the shortcut \(T(x)=x/2\) if even, \(T(x)=(qx+d)/2\) if odd. [P] At \((3,1)\) each skipped entry is even and cannot be 1. The raw and shortcut hitting questions therefore agree. The four integer systems in order are \((3,1),(3,-1),(3,5),(5,1)\). The fifth is CF1. On nonzero binary polynomials its shortcut divides by \(t\) on even inputs and sends odd \(x\) to \(((1+t)x+1)/t\). General CF\(b\) replaces the final 1 by the polynomial with bit mask \(b\). A polynomial's displayed integer is its bit mask. We make no claim of a divergent integer orbit for unedited \(5x+1\).

[R: [`docs/STATUS.md`](../../docs/STATUS.md) Tests 186–197, context only] The earlier passes include logical and topological encodings, information and tree actions, curve and affine-group obstructions, parity plots, free probability, analytic combinatorics, coarse geometry, one-variable entire dynamics and binary codes. Here the independent questions are the dynamics of a **second-order reversible system** and the actual **algebraic graph relations**, including characteristic-dependent homology.

### 0.1 Proposed symplectic contradiction

[H] Encode a period by its graph polygon and a divergent orbit by a nonreturning chain. A candidate variational obstruction would force action defect at least \(cS\) along repetitions of a period of length \(S\), against zero for critical polygons. A recurrence obstruction would force \(N\) disjoint images of a positive-area cell of area \(a\) inside fixed area \(B\), with margin \(Na-B\to\infty\).

[P] **Gap ledger and kill.** (1) The graph encoder must make every orbit critical. At \((x_i,x_{i+1})\) the proposed map gives second entry \(2x_{i+2}-x_i\). This equals the required \(x_{i+2}\) exactly when \(x_{i+2}=x_i\). Even three entries from a genuine longer control cycle fail. (2) A universal cost for critical periods also fails. There are actual critical polygons of every period, repeated with zero Euler defect (§173.4). (3) A faithful lift must give a common bounded invariant area and a thick wandering cell for every exceptional orbit. The extension in §173.6 has infinite area. On a finite measure space recurrence addresses almost every point, allowing null exceptional histories. More strongly, if a countable deterministic factor has a wandering singleton with positive fibre mass, its successive inverse-time images in an invertible extension are disjoint and have equal positive mass, already contradicting finiteness. Positing the finite extension with every fibre positive assumes the desired obstruction.

### 0.2 Proposed algebraic contradiction

[H] An extra component gives a second primitive free summand in forward \(K_0\). A second cycle gives a new family of nonzero-degree Hochschild classes. A possible independent engine would bound \(\operatorname{rank} K_0<2\), or bound excess closed-necklace classes through weight \(L\) by \(o(L)\) while a period \(h\) supplies \(2\lfloor L/h\rfloor\). For escape one could try to force a second summand to cost a positive fraction of clipped vertices against a sublinear error.

[P] **Gap ledger and kill.** (1) On the actual forward graph the required rank bound is precisely connectedness, equivalent to hitting 1. Computing \(K_1\), the path groupoid or its algebra does not supply the bound. (2) Branching and the inverse exit relation allow as many components as desired. One can take disjoint copies. A divergent component has no positive-length closed walk, so its excess necklace count is zero. (3) Clipping forgets edges, and the two-branch graph permits both decisions independently. Even the signs and the unit offsets give isomorphic modular graphs. A small edited set can change the global answer without a positive fraction of local changes. No local-to-global rank inequality of the required kind has been obtained.

### 0.3 Exact common gauntlet

[P] (Both controls below are prior art: Dossier #49 §167.5 and Dossier #32; `E1`.) For the two edits use offset 7 at 5 and 11 only. For the ray start at 101 and at each successive odd ray site use 1 on \(3\bmod4\), 7 on \(1\bmod4\), with 1 elsewhere. The numerator is always \(2\bmod4\) and the ratio exceeds \(3/2\). This is a well-defined increasing escape, with at most \(1+\log_{3/2}(X/101)\) ray sites up to \(X\ge101\). Both edits preserve the cycle of 1. CF1 itself has only the root cycle. Indeed degree drops at an even step and on an odd run \(x+1\) is multiplied by \((1+t)/t\), so the run is finite unless \(x=1\). Degree cannot increase. The other CF offsets supply the carry-free adverse cycles.

[P] The graph-defect and signed-area identities below use only the sequence, including on masks. Every control admits the countable area extension (doubling gives a predecessor, or multiplication by \(t\)). Every control admits the reversible interpolation too. For an arbitrary \(O(n)\) mask or edited sequence on positive integers, add to the reference entire \(C\) the sum of value corrections times \(\operatorname{sinc}^4(\pi(z-n))\), with \(\operatorname{sinc}(s)=\sin(s)/s\). The tails on compact sets are \(O(n^{-3})\). This preserves the derivative at every integer. Thus even entire exactness is shared. The actual forward component functor detects the extra components on the adverse examples precisely by reading the changed global relation.

[C] The next strings give the full shortcut periods from the named starts. The first table uses the word definitions of §173.5. Defects count failed graph transitions. The 256-step test illustrates the ray induction. The CF search reports cycles whose least mask lies in \(1\le n<2^{\mathrm{bitlength}(b)}\).

```text
id q d S K D Q gcd
1 3 1 2 1 1 1 1
m1 3 -1 1 1 -1 1 1
m5 3 -1 3 2 -1 5 1
m17 3 -1 11 7 -139 2363 139
p187 3 5 27 17 5077565 189900931 1015513
p5 3 5 2 1 1 1 1
q1 5 1 5 2 7 7 7
q13 5 1 7 3 3 39 3
q17 5 1 7 3 3 51 3
id S graph-defects 2Area itinerary
1 2 0 0 1,2
m1 1 0 0 1
m5 3 3 -19 5,7,10
m17 11 11 -12851 17,25,37,55,82,41,61,91,136,68,34
p187 27 27 -17362970 187,283,427,643,967,1453,2182,1091,1639,2461,3694,1847,2773,4162,2081,3124,1562,781,1174,587,883,1327,1993,2992,1496,748,374
p5 2 0 0 5,10
q1 5 5 -48 1,3,8,4,2
q13 7 7 -33978 13,33,83,208,104,52,26
q17 7 7 -8945 17,43,108,54,27,68,34
CF1 1 0 0 1
CF13 3 3 -31 1,7,2
CF13 1 0 0 13
CF31 4 4 -45 1,14,7,11
CF31 1 0 0 31
CF35 5 5 -217 1,16,8,4,2
CF35 3 3 -147 7,21,14
CF35 2 0 0 13,26
CF35 1 0 0 35
edits 4 4 -226 5,11,20,10
ray steps edits end 256 130 127452799995660178700550881220896830417446320735
lift q d bidirectional-pairs 3 1 1152
lift q d bidirectional-pairs 3 -1 1152
lift q d bidirectional-pairs 3 5 1152
lift q d bidirectional-pairs 5 1 1728
lift q d bidirectional-pairs 0 1 1152
```

[P][C] In particular the minus, \(+5\) and quinary controls all have longer cycles with every graph transition defective. CF1 and the target root give zero defects even though their root periods differ. The two-edit cycle and sparse ray destroy exclusion under the very same volume and graph constructions. Neither engine survives. The remaining proofs are independent permanent theory.

## 173. Exact symplectic dynamics

### 173.1 Generating function and signs [P]

Put \(a=q-1\) and
\[
 C(z)=z/2+(az+d)(1-\cos\pi z)/4,\quad
 G(z)=z+\varepsilon(C(z)-z)/2,\quad F(x,y)=(y,2G(y)-x).
\]
Unqualified \(F\) below takes \(\varepsilon=2\). These are entire functions. On the plane the inverse is \((2G(x)-y,x)\), the determinant is 1 and \(RFR=F^{-1}\) for \(R(x,y)=(y,x)\). The primitive \(x\,dy\) changes by \(d(2yG(y)-2\int_0^yG(s)\,ds-xy)\). This proves exactness also for the holomorphic form on the complex plane pair. The reversors \(R,FR\) fix \(x=y\) and \(y=G(x)\) respectively.

With \(V(0)=0\) put
\[
 V(z)=\frac{3-q}{4}z^2-\frac d2 z+
 \frac{(az+d)\sin\pi z}{2\pi}+\frac{a(\cos\pi z-1)}{2\pi^2}.
\]
Then \(V'=2(z-C)\). The correct discrete Lagrangian with this derivative is
\[
 L(u,v)=\tfrac12(v-u)^2-\tfrac{\varepsilon}{2}V(u).
\]
Indeed varying a cyclic sum gives \(2u-u_- -u_+-(\varepsilon/2)V'(u)=0\). A plus sign in front of this \(V\) reverses the kick. All actions below have this normalization. For any period the Hessian acts by \(2G'(u_i)\xi_i-\xi_{i-1}-\xi_{i+1}\), counting both neighbors even if identical.

### 173.2 All fixed points, including the negative axis [P][C]

A fixed point for \(\varepsilon\ne0\) is \((z,z)\) with \(C(z)=z\). Its multipliers solve
\[
 \lambda^2-2b\lambda+1=0,\qquad b=1+(\varepsilon/2)(C'(z)-1).
\]
For real \(b\) the cases \(b>1,\ b<-1,\ |b|<1,\ |b|=1\) give positive hyperbolic, negative hyperbolic, elliptic, parabolic respectively. The repeated-root matrix is never scalar. For nonreal \(b\) neither multiplier is on the unit circle. This is also the stability rule at arbitrary real \(\varepsilon\). At zero kick every diagonal point is fixed parabolic and \(y-x\) is an integral.

Here is the full census at kick 2 for the four systems. (For \((3,1)\) the positive-axis fixed points and the multiplier \(3/2\) of the one-dimensional map at \(-1\) are prior art, Dossier #51 §169.1 and Dossier #32 §9.1; `E1`.) In all of them 0 is elliptic with \(C'(0)=1/2\), angle \(\pi/3\).

* For \(q=3,\ d=1,5\) there is exactly one \(p_i\in(i,i+1)\) for each integer \(i\ge0\), positive hyperbolic for even \(i\) and negative hyperbolic for odd \(i\). On the negative side write \(z=-u\). There is a positive hyperbolic point at \(u=d\), one **elliptic** point at \(u=d+s,\ 0<s<1/2\), and one point in each \(i<u<i+1,\ i\ge d+1\), positive hyperbolic for even \(i\), negative hyperbolic for odd \(i\). There are no others on the real axis. For \(d=-1\) reflect the \(d=1\) list, preserving types.
* For \(q=5,d=1\) the positive list has the same alternating types. The negative list has \(u=1/2\) positive hyperbolic and one in each interval \(i<u<i+1,\ i\ge1\), with the same even/odd rule.
* Only \(q=3,d=5\) has nonreal fixed points among these maps. There are four. The two upper ones are in disks of radius \(10^{-6}\) with centers \((-321671987+54365918\,\mathrm i)/10^8\) and \((-178328013+54365918\,\mathrm i)/10^8\). Both have nonreal trace. The others are conjugates.

**Proof.** Write
\[
 4(C-z)=(az+d)((q-3)/a-\cos\pi z)+2d/a.
\]
On the square \(|\Re z|,|\Im z|\le N\), integer \(N\) large, the product dominates the constant on the boundary. On the vertical sides the cosine is \(\pm\cosh(\pi\Im z)\), and on the horizontal sides its modulus is at least \(\sinh(\pi N)\). By Rouché there are \(2N+1\) roots with multiplicity. The cosine equation at level 0 or \(1/2\) has just one real root per unit interval and no nonreal roots, directly from its imaginary part. We now exhaust this count.

For \(q=3\) the real equation is \((2z+d)\cos\pi z=d\). On the positive half-axis the signs of \(C-z\) at successive positive integers alternate, starting positive. Just right of zero the sign is negative. On the negative side \(0<u<d\) is impossible by modulus. At \(u=d\) the derivative of \(C\) is \(3/2\). The next equation is \((d+2s)\cos\pi s=d\), with positive initial slope and reversed sign at \(1/2\). Thereafter the integer signs give the stated intervals. This accounts for \(2N+1\) roots at \(d=1\), and \(2N-3\) at \(d=5\). For the latter let \(f=5-(2z+5)\cos\pi z\). [C] At each disk center \(c\), \(|f(c)|<10^{-6}\), \(\Im f'(c)>18\), and the full square about it gives \(|f'(z)-f'(c)|<1\) and \(\Im f'(z)>18\). Comparing with \(f'(c)(z-c)\) on the circle gives one root per disk. This completes the count.

For \(q=5,d=1\) the positive signs give \(N\) points. On the negative side direct substitution gives \(u=1/2\), and the signs at integers \(u\ge1\) alternate. These exhaust the count again. In particular all listed roots are simple and signs of upward crossings give \(C'>1\). At a downward crossing for tripling,
\[
 C'=1-\tfrac12\cos\pi z+\tfrac\pi4(2z+d)\sin\pi z .
\]
On the alternating odd intervals the sine term is negative, with absolute value at least \(\pi\sqrt{8}/4\) on the positive side where \(\cos>0\), and at least \(\pi\sqrt{24}/4\) on the indicated negative side where \(2u-d\ge d+4\). These give \(C'<-1\). [C] The exceptional negative roots have \(s\) in \((27,28)/100\) and \((7,8)/100\) respectively, by opposite signs at their endpoints. The derivative \(1+(2\cos\pi s-\pi(d+2s)\sin\pi s)/4\) lies strictly between 0 and 1 in both boxes. For quintupling \(C'=3/2-\cos\pi z+(\pi/4)(4z+1)\sin\pi z\). On the odd intervals the cosine is positive, at most \(3/5\) by the fixed equation, and \(|4z+1|\ge5\) (on the negative side \(u>3/2\)). Thus \(C'<-1\). At \(-1/2\) it is \(3/2+\pi/4\). Reflection follows from \(C_{q,-d}(-z)=-C_{q,d}(z)\). This proves the census without numerical root counting.

**General real-parameter root rule [P].** For other \(q\ge3,\ d>0\) (the hypothesis \(q\ge3\) is used in the case \(v<1\); `M5`) the following scalar tests also enumerate all real fixed points with their type. For negative \(d\) reflect. On \(u>0\) away from even integers put
\[
 v=\cot(\pi u/2),\qquad H(u)=u(q-2-v^2).
\]
Positive roots solve \(H=-d\) and negative roots \(-u\) solve \(H=d\). Indeed \(4(C(u)-u)=(1-\cos\pi u)(d+H(u))\), and \(H\) extends oddly. No nonzero even integer is fixed. At either root
\[
 C'=1+\frac{H'(u)}{2(1+v^2)},\qquad H'=q-2-v^2+\pi u v(1+v^2).
\]
On \((2j,2j+1]\), \(j\ge0\), \(H\) rises strictly from \(-\infty\) to \((q-2)(2j+1)\). For \(v<1\) this follows immediately, and for \(v\ge1\) use \(\pi u v>1\) (on the first quarter-turn \(2s\cot s\ge\pi/2\) for \(0<s\le\pi/4\), by differentiation). These roots are positive hyperbolic. On \((2j+1,2j+2)\) it first rises to a unique maximum and then falls to \(-\infty\), since
\[
 H''=2\pi v(1+v^2)-(\pi^2u/2)(1+v^2)(1+3v^2)<0 .
\]
Use each monotone part once whenever the level is in its range, counting a maximum only once. The maximum gives trace 2, the rising part positive hyperbolicity. On the falling part the comparison of \(-H'\) with \(4(1+v^2)\) gives elliptic, trace \(-2\), negative hyperbolic in order of increasing magnitude. In particular the positive-axis falling root always has \(-v>\sqrt{q-2}\ge1,\ u>3/2\), giving \(C'<1-3\pi/4<-1\). Thus the alternating positive-axis classification holds far beyond the tested offsets. The interval checks above resolve the exceptional negative cases of the four systems.

### 173.3 First Birkhoff coefficient [P]

Use the phase increasing by \(\theta=\pi/3\) and positive action \(I\) normalized by enclosed area divided by \(2\pi\). In this convention the Birkhoff rotation is
\[
 t'=t+\theta+\tau_1 I+O(I^{2}),\qquad
 \boxed{\tau_1=-\left(\frac{d^2\pi^4}{16}+\frac{(q-1)\pi^2}{4}\right)} .
\]
Changing from radians to turns divides the displayed derivative by \(2\pi\). Reversing angle changes its sign. The error is \(O(I^2)\) because the rotation number and the action are both even in the Lindstedt amplitude (`M1`).

Indeed the centered recurrence is \(u_++u_-=u+A u^2+B u^3+O(u^4)\) with \(A=d\pi^2/4,\ B=(q-1)\pi^2/4\). At linear order the pair is \(r(\cos t,\cos(t+\theta))\), so \(dx\wedge dy=\sin\theta\,r\,dt\wedge dr\) and \(I=\sin\theta\,r^2/2\) to leading order. Set
\[
 u=r\cos t+r^2 A(1/2-\cos(2t)/4)+O(r^3),\qquad
 \omega=\theta+\nu r^2.
\]
The linear difference operator at harmonic \(j\) has multiplier \(2\cos(j\theta)-1\). Its values at 0 and 2 are 1 and \(-2\), giving exactly the two quadratic terms. At order three the fundamental gives
\[
 -2\sin\theta\,\nu=2A^2(1/2-1/8)+3B/4.
\]
The other harmonic is 3, with multiplier \(-3\), so its coefficient can always be solved. For the cubic normal form, parametrizing the pair by \(u(t),u(t+\omega)\) conjugates the map through degree three to rotation with that frequency. The linear change is nonsingular in \(r\cos t,r\sin t\). The fundamental at order three is free and changing amplitude at higher order leaves \(\nu\) unchanged. Equivalently any normalized Birkhoff parametrization must solve these same homological equations, since the quadratic solution is unique and a resonant cubic coordinate change cancels from the fundamental. Thus \(\tau_1=2\nu/\sin\theta\) as claimed.

[R: Moser, *Stable and Random Motions in Dynamical Systems* (1973), Thm 2.12, with the implementation in Appendix C of [Khesin, Kuksin and Peralta-Salas](https://arxiv.org/abs/1911.04363); `E3`] A \(C^4\) (in particular analytic) area-preserving map with an elliptic fixed point, avoiding resonances of orders 1 through 4 and having nonzero first Birkhoff coefficient, is KAM-stable. [P] The sixth-order resonance here is outside that list. The origin is accumulated by surrounding invariant curves of positive aggregate measure and is Lyapunov stable. This conclusion does not assert analytic foliation of a neighborhood. [C] The first interval below encloses the coefficient for the target.

### 173.4 Hyperbolic shifts, non-integrability and actual periods [P]

**Theorem.** For any real \(q>2,d\), and any real nonzero kick, there are compact invariant full two-sided shifts on arbitrarily many symbols in the real plane. No nonconstant global real-analytic, polynomial, rational or meromorphic first integral exists. The meromorphic assertion holds on \(\mathbb C^2\), and also for real local quotients defining a global meromorphic function on the real plane.

**Proof.** Choose \(M\ge2\) consecutive unit intervals starting at a large even \(X\), with \(J=[X,X+M]\). In each choose a closed subinterval cut out by cosine levels \((q-3)/(q-1)\pm\eta\) strictly between \(-1\) and 1. At its ends \(G(y)-y\) has opposite signs and magnitude growing linearly in \(X\), by §173.2. The sine has constant sign bounded away from zero there, so \(|G'|\ge L>2\) throughout for large \(X\). Each subinterval maps across \(J\) with inverse \(g_j\) of Lipschitz constant at most \(1/L\). Given a bi-infinite symbol sequence solve
\[
 z_i=g_{s_i}((z_{i-1}+z_{i+1})/2).
\]
This is a contraction on the complete sup-metric space of \(J\)-valued sequences. The unique solution depends continuously in product topology on the symbols, since \(n\) iterations depend on a finite window and their uniform error tends to zero. Disjoint strips and invertibility recover all symbols from \((z_0,z_1)\). Compactness gives a conjugacy. In the vertical cone \(|v|\ge|u|\), the derivative sends \((u,v)\) to \((v,2G'v-u)\) with expansion at least \(2L-1\) in sup norm. The inverse gives the horizontal counterpart. Iterated cone slopes contract by at most \((2L-1)^{-2}\), yielding the hyperbolic splitting.

Here is a direct analytic uniqueness argument avoiding any homoclinic regularity assumption. At every coded point there are distinct coded points converging to it with identical future from index 1 onward, by changing one remote past digit. Their differences satisfy \(|\Delta z_0|\ge(2L-1)|\Delta z_1|\), since violating this would give \(|\Delta z_2|>|\Delta z_1|\) and then unbounded growth by the same-branch mean value inequality. Changing a remote future digit gives the opposite cone. Limits of normalized secants thus supply two independent real directions. Any analytic function vanishing on a relative open piece of the set has zero differential throughout that piece. Iterating for every partial derivative proves local identical vanishing, also for holomorphic functions by restriction to real directions.

A full shift has a dense forward orbit by concatenating all finite words. A continuous invariant is constant there. For a meromorphic invariant, in each local quotient chart the nonzero analytic denominator cannot vanish on a relative open piece by the preceding argument. Thus the regular finite locus is relatively open dense. Intersect its countably many shift preimages with the dense-orbit condition (a countable intersection of open dense sets, by word concatenation). Compactness and Baire give a dense regular orbit. The invariant has a single value on that orbit, hence on the regular pieces. Apply analytic uniqueness to numerator minus that value times denominator, then analytic continuation. This proves the global statement. A local integral away from this set is a different question.

**Exact periods.** For \(q=3,d=1,\varepsilon=2\) use \(J=[20,22]\) and strips \([20+j+1/4,20+j+3/4]\), \(j=0,1\). At endpoints the cosine term has magnitude at least \(41\sqrt2/8\), and on the strips \(|C'|>20\) by the derivative formula. Thus the preceding rule defines exact real numbers for each periodic word. It gives least period equal to the least symbol period. The words 001 and 0011 have equal adjacent coordinates by reflection of indices about the midpoint of the first two positions, so meet \(\mathrm{Fix}(R)\). Word 0100 has \(z_0=z_2=C(z_1)\) and meets \(\mathrm{Fix}(FR)\) at \((z_1,z_2)\). Word 01 is likewise symmetric, and word 00101 also has \(z_0=z_1\) (`M4`). Reflection follows from uniqueness of the recurrence for a reflected word.

For any of these exact points put
\[
 M_i=\begin{pmatrix}0&1\\-1&2C'(z_i)\end{pmatrix},\quad
 \mathcal R=\frac{2-\operatorname{tr}(M_{S-1}\cdots M_0)}4,\quad
 A=\sum_i \left(\frac{(z_{i+1}-z_i)^2}2-V(z_i)\right).
\]
These are exact expressions by the unique contracting definition, with rational enclosures below. For clarity, with \(t_i=2C'(z_i)\), the traces in periods 2, 3, 4 are \(t_0t_1-2\), \(\prod t_i-\sum t_i\), \(\prod t_i-\sum_i t_i t_{i+1}+2\), by matrix multiplication. The integer orbit \((1,2)\) has trace 1, residue \(1/4\), action \(5/2+2/\pi^2\). The other displayed orbits are hyperbolic.

[C] In this table \(l:h\) means the closed interval \([l,h]10^{-k}\). The scales are 32 for \(\pi\), 16 for twist, 4 for the exceptional real derivatives and the imaginary parts of \(f'\) on the disks. Disk centers use scale 8. Periodic rows use scale 16 for each coordinate and 12 for the final two entries, residue and action.

```text
pi 314159265358979323846264338327950:314159265358979323846264338327951 twist/action -110228703901698317:-110228703901698316
reflected 1 3632:4344
reflected 5 4738:6096
disk -321671987 54365918 188223:188227
disk -178328013 54365918 188223:188227
word x_i (scale 16) residue action (scale 12)
int 10000000000000000:10000000000000000 20000000000000000:20000000000000000 249999999999:250000000001 2702642367284:2702642367285
01 205231388029532964:205231388029532965 215365803131030577:215365803131030578 1137164946482947:1137164946482948 22549299521402:22549299521403
001 205080164092588936:205080164092588937 205080164092588936:205080164092588937 215370325125839735:215370325125839736 77336986927027915:77336986927027916 26230021024539:26230021024540
0011 205077905992542510:205077905992542511 205077905992542510:205077905992542511 215219026195421071:215219026195421072 215219026195421071:215219026195421072 -5203463551647009224:-5203463551647009223 44070860751043:44070860751044
0100 205077937833753535:205077937833753536 215370391701171514:215370391701171515 205077937833753535:205077937833753536 204928705772849904:204928705772849905 5250896646904748856:5250896646904748857 29895172132976:29895172132977
00101 205080130339419167:205080130339419168 205080130339419167:205080130339419168 215368063566215693:215368063566215694 205231454567410167:205231454567410168 215368063566215693:215368063566215694 -351622533288390091006:-351622533288390091003 48779317124505:48779317124506
```

[P][C] Certificate logic. Machin's identity follows by taking the tangent of \(4\arctan(1/5)-\arctan(1/239)\) and checking its quadrant. The 42-term alternating sums bracket each arctangent using the first omitted term. Arithmetic rounds outward in units of \(10^{-42}\). After reduction by an integer for real trigonometry, all arguments have absolute value at most 6. Taylor through degree 80 has error below one unit since \(e^6<500\) (e.g. \(e<11/4\)) and \(500\cdot6^{81}10^{42}<81!\). The disk checks use real sine and cosine and hyperbolic sine and cosine. For the shift points only the final residual matters. It is less than \(10^{-23}\) per coordinate in \(C(z_i)-(z_-+z_+)/2\) at trial centers. Applying the inverse contraction bounds sup error by \(10^{-23}/(20-1)\). The printed intervals use larger boxes of radius \(10^{-22}\) verified inside the strips. No numerical convergence hypothesis is used.

### 173.5 What the integer orbit does measure [P]

For \(w=(w_0,\ldots,w_{S-1})\) put \(K=\sum w_i,\ D=2^S-q^K\) and
\[
 Q(w)=\sum_{j:w_j=1}2^j q^{\sum_{i>j} w_i},\qquad Q_i=Q(\operatorname{rot}_i w).
\]
Composing affine branches gives \(2^S x_S=q^K x_0+dQ\). Thus the formal rational return has \(x_i=dQ_i/D\), where \(D\ne0\) for the odd multipliers here. These have the prescribed parity in the odd-denominator rationals, directly modulo 2. The signed polygon with vertices \((x_i,x_{i+1})\) satisfies
\[
 \boxed{\mathcal A=\tfrac12\sum_i(x_i x_{i+2}-x_{i+1}^2)
 =-\tfrac14\sum_i(x_i-x_{i+2})^2
 =-\frac{d^2}{4D^2}\sum_i(Q_i-Q_{i+2})^2.}
\]
The middle equality is expansion and cyclic reindexing. The requested orientation is clockwise in signed area for every least period \(>2\), including self-crossing polygons in the algebraic sense. Equality holds exactly for periods dividing 2. The sign-reversed area is positive on m5, m17, p187, q13 and q17 and zero at the root 1. The Gate table verifies the exact doubled values and every rotation. This identity holds for arbitrary real lists even without a map, so the sign itself gives no integrality test.

### 173.6 An invertible piecewise-affine Baker extension [P]

Here is a bijection of the actual open positive quadrant, preserving the integer vertical lines as a family and satisfying
\[
 \lceil x'\rceil=T(\lceil x\rceil),\qquad x'=T(n)\quad\text{whenever }x=n\in\mathbb N_{>0}.
\]
The infinite vertical coordinate is essential to this construction. All arithmetic of the cuts is rational.

Label a point by \(n=\lceil x\rceil,\ u=n-x\in[0,1)\). Set \(s_n=1/2\) on even and \(q/2\) on odd sites, \(m=T(n)\). Decompose
\[
 4s_n u=j+t,\quad 0\le t<1,\qquad y=s_n(l+r),\quad 0<r\le1,
\]
with \(0\le j<4s_n\) and \(l\ge0\) integral. For each \(m\) list lexicographically all pairs \((a,b)\) with \(T(a)=m,\ 0\le b<4s_a\) integral. Split this list into \(L_0\) for \(b=0\) and \(L_1\) for \(b>0\). Both are finite and nonempty since doubling always supplies a predecessor. In the list containing \((n,j)\) let \(i\) be its zero-based index, \(B\) the list length and \(R=Bl+i\). For \(j=0\) set \((H,k)=(R,0)\). Otherwise take \(H=\lfloor R/3\rfloor,\ k=1+(R\bmod3)\). The map is
\[
 \boxed{(x',y')=(m-(k+t)/4,\ H+r).}
\]
For the inverse, the target gives \(m,k,t,H,r\) by these unique half-open cuts. If \(k=0\) take \(R=H\) and list 0, otherwise \(R=3H+k-1\) and list 1. Division by the list length gives \(l,i\), hence \(n,j\) and both original coordinates. In particular integer \(x'\) is equivalent to \(k=t=0\), exactly \(j=t=0\). The derivative on each continuity piece is \(\operatorname{diag}(s_n,s_n^{-1})\). Each rectangle maps bijectively to a rectangle of the same area, so Lebesgue area is preserved. The countable seams and their iterates are null. On the integer seams themselves use the designated one-sided branch cocycle, without claiming ordinary differentiability. Exactness here refers to the bijection and its piecewise area law. No smooth primitive across seams is assumed. It also works for edited \(T\) or CF with chosen positive slopes for which \(4s_n\) is integral and at least two. [C] The Gate transcript tests both composition orders on rational interior and boundary points, including the CF1 analogue with chosen odd slope \(3/2\).

If the forward odd frequency is \(\rho\), the two coordinate exponents are
\[
 \lambda_u=\rho\log q-\log2,\qquad \lambda_v=-\lambda_u,
 \qquad (\lambda_+,\lambda_-)=(|\lambda_u|,-|\lambda_u|).
\]
This follows by exact multiplication, including \(\rho=K/S\) on cycles. With fair parity the ordered pair is \(\pm\frac12\log(4/3)\) for 3 and \(\pm\frac12\log(5/4)\) for 5, with the expanding coordinate reversed. Fair parity describes e.g. Haar starts on the 2-adics, since lifting a length-\(j\) parity cylinder by adding \(2^j\) changes the next iterate by an odd number. All prefixes are uniform and the independent-bit strong law applies. There is no uniform probability on the countable strips. For comparison a positive divergent integer orbit tends to infinity (a repeated value would force a cycle), so the log correction \(\log(1+d/(qx))\) on odd steps has Cesàro mean zero. Telescoping then gives \(\liminf K_N/N\ge\log 2/\log q\). Thus substituting the fair exponent on a putative ternary escape would already exclude it by assumption. The edited ray realizes \(\rho=1\).

### 173.7 The exact integer and finite reversible maps [P]

On \(\mathbb Z^2\) the restriction is \(S(x,y)=(y,2T(y)-x)\). On the square of residues use \(S_m\) with \(T(y)\) evaluated on the least representative before reducing the output. For even \(m\) the doubled expression descends independently of representative. For odd \(m\) this convention matters. Any function in place of \(2T\) gives a permutation, with inverse \((2T(x)-y,x)\). It is a rotation followed by a shear, preserving counting area. No claim that a nonlinear permutation preserves the area of every triangle is intended.

Factor \(S_m=(S_mR)R\). The fixed sets have sizes \(m\) and \(m\gcd(2,m)\), since the second solves \(2y=2T(x)\). An invariant orbit under \(R\) has index action \(i\mapsto c-i\) and the other reversal \(i\mapsto c+1-i\). Together they fix two incidences, including length 1. Other cycles come in equal-length pairs. Hence **exactly \(m(1+\gcd(2,m))/2\)** cycles are symmetric. For a full length formula at any \(m\), form the \(m\)-state matrices
\[
 (B_b)_{ij}=[\,i+j\equiv2T(b)\pmod m\,].
\]
Equivalently and more directly, the fixed count at length \(n\) is
\[
 H_n=\sum_{x_0,\ldots,x_{n-1}}\prod_i (B_{x_i})_{x_{i-1},x_{i+1}}.
\]
Indices are cyclic, so this also covers \(n=1,2\). Each sequence is uniquely determined by the initial pair. The number of length-\(n\) cycles is \(n^{-1}\sum_{j\mid n}\mu(n/j)H_j\). One needs at most \(m^2\) pair visits to enumerate all cycles by marking them once.

**Exact dyadic laws and integer escape.** Since \(2T\) is even, the pair of parities interchanges at every step. Write \(a,b\in\{1,q\}\) for the slopes of \(2T\) at \(x,y\), and \(f,g\) for the corresponding constants 0 or \(d\). Translate each parity sector to its unique rational center
\[
 (x_*,y_*)=((2g+bf),(2f+ag))/(4-ab).
\]
This notation divides both entries by \(4-ab\). The equations are \(2y_*=ax_*+f,\ 2x_*=by_*+g\). The denominator is odd, and the center has the specified parities. Equal sectors have matrix \(S_a=\left(\begin{smallmatrix}0&1\\-1&a\end{smallmatrix}\right)\). A mixed sector returns after two steps by \(S_aS_b\), trace \(q-2\). All these matrices reduce to order 3 without fixed nonzero vector modulo 2.

On the integer lattice the even-even sector has least period 6 away from zero by \(S_1^3=-I\). The odd-odd sector is hyperbolic. Only the integral center can be periodic. In the mixed sector \(q=3\) gives period 12 except for the central two-cycle, and \(q=5\) gives hyperbolic return with only the integral central pair periodic. Indeed a nonzero rational displacement cannot lie on a stable eigenline of these hyperbolic matrices. Their discriminants 5 or 21 are nonsquares, so a rational eigenvector would force an impossible rational eigenvalue. Such displacements escape in both time directions. In particular there are no integer least periods 3 or 4 here, despite the real examples.

For \(m=2^k\) let the displacement have additive order \(2^j\), \(0\le j\le k-1\). For the single or double return matrix of trace \(t\), its period on this displacement is \(P_t(0)=1\), and for \(j>0\)
\[
 P_1(j)=\begin{cases}3&j=1\\6&j>1,\end{cases}\quad
 P_3(j)=3\cdot2^{\max(0,j-2)},\quad
 P_5(j)=\begin{cases}6&j=2\\3\cdot2^{\max(0,j-2)}&j\ne2.\end{cases}
\]
Double the period in mixed sectors. For the proof strip off powers of 2 from the vector. Its primitive reduction requires a multiple of 3. Cayley–Hamilton gives \(M^3=(t^2-1)M-tI\). At \(t=3\), \(M^3-I=4(2M-I)\). At \(t=5\), \(M^3-I=6(4M-I)\) and \(M^3+I=4(6M-I)\). Each parenthesis is invertible modulo 2. Starting at valuation at least two, squaring increases this valuation by exactly one with invertible leading matrix, while odd powers preserve it, by binomial expansion. This proves the formulas. Each sector has one center and \(4^j-4^{j-1}\) points of order \(2^j\) for \(j>0\). Pool both mixed sectors and divide counts by the stated periods for the complete decomposition.

**Finite integrability has limits.** Arbitrary first integrals on a finite set are precisely labels on cycles. Even the indicator of one cycle is a polynomial function over a prime field by interpolation. A meaningful uniform destruction result is as follows. For an odd prime \(p\nmid q-1\), no nonconstant polynomial of total degree \(D\) with \(2D<p-1\) is invariant under \(S_p\). On each parity strip the identity is polynomial of degree at most \(D\) in each variable, so interpolation first on all \(x\), then on at least \((p-1)/2\) values of \(y\), makes both affine branch identities global. Composing one branch with the other's inverse gives the shear \((x,y)\mapsto(x,y+(q-1)x+d)\). For at least \(p-1\) abscissas this forces independence of \(y\) by transitivity of translation and the degree bound. Interpolation and the first branch then force constancy. More generally the same proof excludes a proper nonempty invariant point set cut out by a polynomial of this degree **if** its defining polynomial transforms invariantly. For an absolutely irreducible curve of degree \(D<p\) one can drop the polynomial-invariance assumption if each parity strip contains more than \(D^2\) of its points and the rational point set is invariant. By Bézout both branch transforms must preserve the curve. If nonvertical, its generic vertical fibre over the algebraic closure is nonempty with at most \(D\) points but invariant under a nonzero translation of order \(p\), impossible. A vertical line fails the rotation branch. These assertions do not exclude sparse invariant point sets. [C] The bound is not claimed sharp. For \(p\le13\), \(q\in\{3,5\}\) and \(d\in\{1,-1,5\}\), even \(D=(p-1)/2\) admits only constants (`M7`).

### 173.8 Finite Baker choices and their obstruction [P]

A uniform square permutation factoring a deterministic map on the whole first coordinate would force each target column to have exactly one predecessor column, by cardinality. Many reduced \(T\)'s fail this, e.g. modulo 4 at \(q=3,d=1\), we have \(T(0)=0,\ T(2)=1,\ T(1)=2,\ T(3)=5\equiv1\). Thus an honest finite Baker model must specify the information it returns.

For \(m=2^k\) encode the first register by the low-bit-first length-\(k\) parity word \(w\) of \(x\), a permutation by the lifting argument. In registers \((w,y)\) send
\[
 (w,y)\mapsto(\lfloor w/2\rfloor+2^{k-1}(y\bmod2),
              \lfloor y/2\rfloor+2^{k-1}(w\bmod2)),
\]
then decode the first register. This rotates a \(2k\)-bit circle. The first output agrees with \(T(x)\) modulo \(2^{k-1}\). Periods divide \(2k\), and for \(n\mid2k\) the number of \(n\)-cycles is \(\sum_{j\mid n}\mu(n/j)2^j/n\). Reversing the circle and composing that reflection with rotation gives two involutions.

For odd \(m\) use an explicit strip permutation with clock \(y\mapsto y+1\). On even strips apply \(x\mapsto x/2\), and on odd strips \(x\mapsto(qx+d)/2\) if \(q\) is a unit. Division here is modular. This is a reversible storage of the chosen branch via the clock, without deterministic integer parity. For \(q\mid m=q^k\) use the odd branch only at its coincidence with the even branch, otherwise the even branch. To see why this degeneracy is forced for any two-choice permutation on a uniform square, suppose \(c_x\) counts the uses of the odd edge from column \(x\). Balancing targets after multiplying by 2 gives \(c_z=\sum_{qx+d=z}c_x\). The map \(x\mapsto qx+d\) is constant after \(k\) iterates, at its unique fixed point. Thus the balanced counts vanish everywhere else. In particular a nondegenerate uniform two-branch Baker lift there is impossible.

In either odd case compose all strips from clock 0 to obtain \(P(x)=Ax+B\). Cycles correspond to \(P\)-cycles with length multiplied by \(m\). The fixed count at \(P^n\) is \(\gcd(A^n-1,m)\) if this divides \(B\sum_{j<n}A^j\), zero otherwise. Möbius inversion gives the decomposition. Any such permutation admits explicit involutions by indexing each cycle from its least pair and using \(i\mapsto-i,\ i\mapsto1-i\). Only the even-modulus code claims the stated shortcut precision. The finite census in Appendix A tests both choices.

## 174. Graph algebras over an arbitrary field

### 174.1 Conventions and the exact homology dictionary

A vertex is a local idempotent. A directed edge \(e:v\to w\) has \(e=vew\) and a ghost \(e^*=we^*v\). Vertices are orthogonal, \(e^*f=\delta_{ef}r(e)\) and \(v=\sum_{s(e)=v}ee^*\) at every regular vertex, meaning a nonsink here. Degrees are \(0,1,-1\) respectively. All graphs are countable row-finite, with parallel edges retained. Let \(A_{vw}\) count edges \(v\to w\), and write
\[
 B:\mathbb Z^{(E^0_{\rm reg})}\longrightarrow\mathbb Z^{(E^0)},\qquad
 e_v\longmapsto e_v-\sum_{s(a)=v}e_{r(a)} .
\]
Thus sink columns are omitted from \(I-A^t\). Write \(B_G\) for this map on copies of an abelian group \(G\).

[R: Ara–Brustenga–Cortiñas sequence, [Gabe–Ruiz–Tomforde–Whalen, Proposition 3.4](https://arxiv.org/pdf/1407.5094)] For a field the applicable algebraic K-groups are
\[
 K_0=\operatorname{coker} B,\qquad
 K_1\cong\operatorname{coker} B_{K^\times}\oplus\ker B.
\]
[P] The splitting is noncanonical since the integral kernel is free. An entry \(s\) acts on \(K^\times\) by the \(s\)-th power. In particular a divergent component can contribute nontrivial units.

**Homology theorem [P].** Use ordinary Hochschild and cyclic homology over \(K\), graded by internal path degree \(j\), independently of homological degree. In internal degree zero the pair \((HH_0,HH_1)\) is
\[
 (\operatorname{coker}B_K,\ker B_K)
\]
with \(K\) additive. In each degree \(j=\pm n,\ n>0\), give **one copy of \(K\) to each of \(HH_0,HH_1\)** for each cyclic rotation class of closed edge words of length \(n\). All \(HH_i,\ i\ge2\), vanish. Denote by \(D:HH_0\to HH_1\) the Connes differential. On degree zero it is zero. On a necklace with primitive edge period \(h\mid n\) it is the scalar \(n/h\) up to orientation sign, in natural bases. Consequently
\[
 HC_0=HH_0,\quad HC_{2l}=\ker D\ (l\ge1),\qquad
 HC_{2l+1}=\operatorname{coker}D\ (l\ge0).
\]
Thus in positive characteristic even a nonzero weight can persist in every homological degree.

**Proof of the graph calculation.** [R: standard Hochschild projective resolution interpretation and Connes SBI sequence, [Weibel, §§9.1 and 9.6](https://math.mit.edu/~hrm/palestine/weibel/09-hochschild_and_cyclic_homology.pdf). Compare [Ara–Cortiñas, Theorem 4.4](https://ddd.uab.cat/pub/prepub/2011/hdl_2072_182297/Pr1042.pdf) for the finite graph formula.] [P] Here are the actual resolution and maps to address the weights, characteristic and infinite graphs. Let \(L=L_K(E)\). Take the multiplication resolution
\[
 0\to\bigoplus_{v\ {\rm reg}} Lv\otimes_K vL
 \xrightarrow{\partial}\bigoplus_v Lv\otimes_K vL
 \xrightarrow{\rm mult} L\to0,\qquad
 \partial(v\otimes v)=v\otimes v-\sum_{s(e)=v}e\otimes e^* .
\]
Each term before \(L\) is projective as a bimodule, a sum of idempotent summands. For verification let \(\delta\) be the vertex-relative derivation with
\(\delta(e)=s(e)\otimes e,\ \delta(e^*)=-e^*\otimes s(e)\) in the leftmost term. The cross terms in \(\delta(e^*f)\) cancel. In \(\delta(\sum ee^*)\) the two sums reduce to \(v\otimes v-v\otimes v\). The other relations are immediate from supports. On a supported \(a=vaw\), \(\partial\delta(a)=v\otimes a-a\otimes w\) by the generator formulas and Leibniz. Thus \(a\otimes b\mapsto a\delta(b)\) is inverse to \(\partial\) on the multiplication kernel (on \(\partial(v\otimes v)\) it gives \(\sum ee^*\otimes v=v\otimes v\)). This also proves exactness with local units. Equivalently the ordinary bar resolution uses projective outer factors split by vertices, and insertion of a common finite vertex unit contracts any finite bar cycle. The same finite-support observation allows normalized cyclic chains by taking finite unital corners and directed unions.

After cyclic tensoring the boundary becomes \(1-P\) from regular corners to all corners, where \(P(u)=\sum e^*ue\) on \(vLv,\ s(e)=v\). All elements are spanned by \(\alpha\beta^*\) of common range. For two positive path lengths \(P\) deletes a common first edge or gives zero. For a pure closed path or its ghost it rotates, and \(P(v)=\sum r(e)\). In weight zero the core consists of vertices, in nonzero weight of pure closed paths or their ghosts. For independence, multiply distinct equal-length real paths by their ghosts, and vertices are nonzero in the representation by prefixing on infinite paths and finite paths ending in sinks. Off the core the regular and total spaces agree modulo the core, since a sink corner consists only of its vertex. There \(P\) is locally nilpotent by deletion, so \(1-P\) is invertible by a finite geometric series on each element. This proves the kernel and cokernel formulas by passage to the core. A rotation orbit contributes the common class in the cokernel and the sum of distinct rotations in the kernel even when the characteristic divides its size.

The map on a normalized bar 1-chain \(a_0\otimes a_1\) to the small complex is the cyclic class of \(a_0\delta(a_1)\), by the inverse to \(\partial\) above (an overall sign depends on the bar boundary convention). In particular Connes' \(1\otimes u\) gives the cyclic class of \(\delta(u)\). Use a finite unit on the supports for a nonunital algebra. Vertex classes give zero, a pure real word gives the sum over all cut positions, and ghosts give the negative sum. Each distinct cut appears \(n/h\) times. SBI now gives the stated cyclic formulas, with periodicity from degree 3 onward.

**Two corrections [P].** Tensoring the integral cokernel computes only weight zero of \(HH_0\). Even in weight zero, tensoring the integral kernel can miss the torsion contribution to \(HH_1\). A nonzero Smith entry divisible by \(\operatorname{char}K\) becomes a zero map over \(K\). In addition every loop contributes classes of both signs, regardless of that entry.

### 174.2 All forward components [P]

A functional graph has out-degree one. Weak components are the equivalence classes of eventual meeting, allowing different time shifts. Indeed meeting is transitive by following the common future, and holds across each edge. A component contains either a unique directed cycle or an infinite nonrepeating cofinal ray. The latter is divergent on positive integers. Write \(\mathcal C,\mathcal D\) for those two sets of components, and \(h_U\) for a cycle length. Then
\[
 L_K(E^{\rm fwd})\cong
 \bigoplus_{U\in\mathcal C}M_U^{\rm fin}(K[t,t^{-1}])
 \oplus\bigoplus_{U\in\mathcal D}M_U^{\rm fin}(K).
\]
Here \(M_U^{\rm fin}\) denotes matrices indexed by the vertices supported in a finite square. To see this, send each vertex to its diagonal matrix unit, each edge to its corresponding matrix unit with coefficient 1 except one marked cycle edge of coefficient \(t\), and ghosts to reversed units of inverse coefficient. The relations hold. Every pair meets and hence supplies a matrix unit up to a Laurent power. Traversing the cycle allows any power. For injectivity, two path pairs with the same starts may be extended simultaneously at their common ends without changing their monomial, by out-degree one. In the acyclic case extending to the later meeting identifies them. In the cyclic case extend to a fixed cycle base. Paths from a given start to this base differ by full turns, and the coefficient exponent records their difference between the two arms. Equal exponents therefore allow identical extensions. Distinct matrix units and powers are linearly independent. This proves the claimed isomorphism.

Each forward relation identifies two vertices. Its cokernel over any group is one copy per component. A finitely supported kernel vector is invariant under pushing forward. Its support must be contained in the image of itself, hence on cycles, with constant coefficient on each. By §174.1,
\[
 K_0=\mathbb Z^{(\mathcal C\sqcup\mathcal D)},\qquad
 K_1=(K^\times)^{(\mathcal C\sqcup\mathcal D)}\oplus\mathbb Z^{(\mathcal C)}.
\]
A cyclic component has \(HH_0=HH_1=K[t,t^{-1}]\) as vector spaces, with powers in degrees \(h_U\mathbb Z\). A divergent one has \(HH_0=K,\ HH_1=0\). Higher groups vanish. The cyclic groups follow from §174.1 with \(D(t^l)=l t^l\) in logarithmic basis. Taking GK dimension as the supremum over finite generating subspaces, it is 1 if any cycle exists and 0 otherwise. Finite corners have bounded matrix size and Laurent support growing at most linearly in word length, and powers of one turn attain that bound.

[P] In the target the cycle of 1 already exists. Hence \(K_0\cong\mathbb Z\) alone, equivalently the simultaneous assertions \(K_0\cong\mathbb Z,\ K_1\cong K^\times\oplus\mathbb Z\), says precisely every positive integer hits 1. The extra free summand in \(K_1\) is a **componentwise** description. Abstract unit groups need not distinguish such summands by cancellation. The equivalence is F6 and yields no new bound.

### 174.3 Inverse components and all graded ideals [P]

Reverse every edge. Incoming degree is one. Integer children of \(y\) are \(2y\) and the positive integer \((2y-d)/q\) when present (automatically odd). For CF1 the children are \(ty\) and \((ty+1)/(1+t)\) when \(y(1)=1\). No vertex is a sink. A cyclic component is an oriented \(h\)-cycle with finitely many off-cycle child trees, the **exits**. Distinct trees cannot merge, by uniqueness of the parent. There is an exit because an unending doubling path cannot stay on a finite cycle. Write \(c_i\to c_{i+1}\) in inverse orientation, and \(B_i\) for the set of exit children at \(c_i\). Define \(X\) as the disjoint union over exit children of all infinite rays starting at them. A cylinder \(X_v\) comprises paths passing through an off-cycle vertex \(v\). This space is compact, with clopen cylinder basis, by finite branching and finitely many roots.

**Lattice theorem.** The complete graded ideal lattice is the open-set lattice of \(X\) with one **additional top**. An open \(U\) selects
\[
 H_U=\{v\ \text{off cycle}: X_v\subset U\}.
\]
The extra top selects the entire component. Arbitrary joins below top are unions, meets are interiors of intersections. In particular the greatest proper graded ideal \(J\) contains all the off-cycle vertices.

**Proof.** Heredity passes to descendants. Saturation puts a vertex in the set if all its children belong. A cycle vertex forces the whole component. Without one, every cycle vertex retains its cycle child. For a proper hereditary saturated set the union of selected cylinders recovers it by compactness: a cylinder covered by selected cylinders either has a selected ancestor or has a finite subcover which can be refined to a common depth, then saturation works upward. Conversely \(H_U\) is hereditary and saturated, and cylinders inside an open set cover it. [R: graded ideal theorem for row-finite graphs, Tomforde (2007); survey [Abrams, The first decade](https://link.springer.com/article/10.1007/s13373-014-0061-7)] These are exactly the graded ideals, generated by the selected vertices. [P] One can see the key uniqueness directly: quotient by the hereditary saturated vertex ideal gives the algebra on the remaining graph by the defining relations, with no regular vertex left without children. A nonzero homogeneous element can be multiplied on the right by a real path to remove ghosts without becoming zero (expand by the outgoing relations, stopping at sinks). Multiplying the resulting equal-length real combination on the left by a matching ghost isolates a nonzero scalar vertex. Thus a graded ideal containing no further vertex vanishes in this quotient.

**Atoms and branching.** [P] Minimal nonzero graded ideals correspond exactly to isolated ends. In every listed component there are countably infinitely many, dense in \(X\), and there is also a nonempty perfect set of nonisolated ends. For the integer controls every multiple of \(q\) has only the doubling child forever. Starting from any unit \(u\) one can double \(j\) times and then take the odd child \((2^{j+1}u-d)/q\) of prescribed residue modulo \(q\). Indeed 2 generates the units modulo \(9,25\), of orders 6 and 20 as is checked by \(2^3=-1\bmod9,\ 2^{10}=-1\bmod25,\ 2^4\ne1\bmod25\). Choose \(j\) sufficiently large in the corresponding progression. Thus one can create a unary ray or another unit in infinitely many different ways. Every cycle is made of units, since the inverse descendants of a nonunit never cycle. At least one cycle vertex has an off-cycle unit child, by following doubling until it leaves. A ray encountering units forever has arbitrarily late alternatives with nonisolated continuations. This proves the claims, including density in any cylinder. For CF1 replace units by \(y(1)=1\). The odd child after \(j\) shifts has value at 1 equal to \((j+1)y(1)+y'(1)\) in the binary field, by differentiating the numerator. Both choices occur infinitely often (this CF1 step is a sketch and is not used for the integer controls; `M6`). The root exits to \(t\), a unit in this sense. The same argument applies. An isolated end gives a line with no eventual branch. Its ideal is a finitary matrix algebra over \(K\), by extending path pairs to common later vertices on the line (indices are entrance paths to its unary tail, including the tail vertices). In particular these are minimal even among ungraded ideals.

**Structure beyond the lattice.** [P] The quotient by \(J\) is \(M_h(K[t,t^{-1}])\). There are nongraded ideals pulled back from Laurent ideals. The algebra is neither simple nor purely infinite. For the latter assertion even the definition requiring suitable infinite idempotents in nonzero hereditary corners fails on a unary vertex with corner \(K\), and the quotient has a nonzero field matrix quotient. A cycle vertex is infinite since the full turn has initial projection that vertex and final projection a proper subprojection by the exit. It is full by reachability. Its unital corner has invariant basis number by its Laurent quotient, so is not of unequal finite free-module type. The infinite algebra itself has local units and no global unit. It is not exchange. Exchange passes to quotients by the idempotent criterion. In the matrix Laurent quotient take \(a=(t+t^2)I\). An idempotent in \(aL\) has all entries divisible by \(1+t\), hence by all its powers by idempotence, so vanishes. Its complement cannot lie in \((1-a)L\) since \(1-t-t^2\) is a nonunit. This argument works in characteristic 2 as well.

**Growth.** [P] GK dimension is exactly **2** on every such component. Any finite generating space involves only a finite subgraph. Paths there have at most one part that can repeat, the unique cycle. Through length \(N\) there are \(O(N)\) such paths and their pairs span products of length at most a constant times \(N\), by ghost cancellation. For a matching lower bound take the full turn \(c\) based at an exit, and an exit edge \(e\). The \((c^i e)(c^j e)^*\) are matrix units for all \(i,j\ge0\) since distinct entrance paths diverge at the exit. A square of side proportional to \(N\) fits in length \(N\). On an inverse divergent component every finite subgraph is acyclic, so the algebra is locally finite-dimensional with GK dimension 0. These arguments also give the supremum for the full inverse algebra.

### 174.4 The exit algebra and its K-groups [P]

There is a concrete graded extension. Let \(C_{\rm lc}(X,G)\) denote locally constant functions into discrete \(G\). Then
\[
 0\longrightarrow M_{\mathbb Z}^{\rm fin}(C_{\rm lc}(X,K))
 \longrightarrow L_K(E^{\rm inv}_U)
 \longrightarrow M_h(K[t,t^{-1}])\longrightarrow0 .
\]
To prove the kernel formula, put exit roots at depth 0. For each off-cycle \(v\) of depth \(l\), there is exactly one path of every length \(n\ge0\) ending there, following the unique parent backwards. Map the pair of lengths \(n,m\) ending at \(v\) to the matrix unit of indices \(n-l,m-l\) times \(1_{X_v}\). For a fixed common depth these are independent matrix units over the finite partition since no path ending at that depth can properly extend another ending there. The outgoing relation refines to the next partition, increasing both lengths by one. Thus the assignments agree and give an injection on the union. Finite partitions refine to some common depth and the lower bound \(-l\) on indices disappears in the union, proving surjectivity. The span of those pairs is precisely the ideal generated by off-cycle vertices, by multiplication of paths and heredity. Degree is the difference of the indices.

For any abelian group \(G\) written additively, the exact answer on a cyclic component with exits is
\[
 \ker B_G=0,\qquad \operatorname{coker}B_G
 \cong G\oplus C_{\rm lc}(X,G)/G\mathbf 1.
\]
Indeed the tree-only relations replace each cylinder by the sum over its children. Refinement identifies the quotient with the function group (equalities can be checked at a common depth). On the cycle the relations say \(c_i=c_{i+1}+\sum_{v\in B_i}v\), interpreted with any common coefficient. Eliminate \(h-1\) vertices. This leaves one free cycle coordinate and exactly the constant function relation on all exits. For the kernel, coefficients in a finitely supported vector must agree with their parent at every vertex. A nonzero value propagates forever on an infinite descendant path, impossible.

Choose a reference exit end. Split off constants by evaluation. Every refinement adds one free \(G\) per extra child after choosing a preferred child for the old value and recording differences for the others. At level zero use one preferred root and the other root differences. The preferred choices can follow the reference end. Thus for all listed components the quotient is a direct sum of countably many copies of \(G\), because of infinite branching events. Combining with §174.1,
\[
 \begin{array}{c|c}
 K_0 & \mathbb Z^{(\mathbb N)}\\
 K_1 & (K^\times)^{(\mathbb N)}\\
 (HH_0)_0,\ (HH_1)_0 & K^{(\mathbb N)},\ 0\\
 (HH_0)_j,\ (HH_1)_j,\quad j\ne0 &
 (K,K)\ \text{if }h\mid j,\quad(0,0)\ \text{otherwise}.
 \end{array}
\]
There are no higher Hochschild groups. At weight \(j=lh\ne0\) the cyclic differential is multiplication by \(l\) in signed bases. This answers also for CF1, whose entire positive graph lies in its root component.

For completeness the acyclic inverse case has a useful direct-limit description. Choose a cofinal forward ray \(v_i\) with \(Tv_i=v_{i+1}\). All inverse descendant trees of \(v_i\) are nested, exhausting the component. Let \(Y_i\) be the compact end space from \(v_i\), a clopen subset of \(Y_{i+1}\) by prefixing the edge to \(v_i\). Their union \(Y\) with these open charts is locally compact. Then \(\ker B_G=0\) by propagation, \(\operatorname{coker}B_G=C_c(Y,G)\) of compactly supported locally constant functions by refinement and extension by zero. The graded ideal lattice is the open sets of \(Y\) by the same saturation proof. To identify the whole algebra with \(M_{\mathbb Z}^{\rm fin}(C_c(Y,K))\), use height \(-i\) at \(v_i\), increasing by one along each inverse edge, and the preceding path-pair proof on finite collections within some \(Y_i\). In particular all homology here is in internal degree zero, with \(HH_1=0\). Direct sums over components give the unrestricted inverse formulas, with no assumption on the number of unknown components.

### 174.5 Talented monoid and finite clips [P]

The talented monoid has generators \(v(n)\) for \(n\in\mathbb Z\), shift \(z:v(n)\mapsto v(n+1)\), and relations \(v(n)=\sum_{v\to w}w(n+1)\) at regular vertices. [R: [Hazrat–Li, The talented monoid of a Leavitt path algebra](https://arxiv.org/abs/1903.09406)] It identifies with the positive cone of the graded Grothendieck group, with shift convention fixed by these relations.

Here is an explicit computation including its addition and equality test. On an inverse cyclic component let
\[
 D_X=\bigoplus_{j\in\mathbb Z} C_{\rm lc}(X,\mathbb N_0).
\]
A tree vertex \(v(n)\) at depth \(l\) gives \(1_{X_v}\) in slot \(n-l\). Let \(b_i\) be the indicator of the exit trees at \(c_i\). At integer horizon \(N\) use \(D_X\oplus\mathbb N_0^h\), with cycle basis denoting \(c_i(N)\). From \(N\) to \(N+1\) keep \(D_X\) fixed and replace basis \(i\) by basis \(i+1\bmod h\) plus \(b_i\) in slot \(N+1\). Take the direct limit. The shift increases slots and horizon by 1. All maps are injective since the cycle coordinates are permuted and the function part is cancellative. Equality is checked by advancing to the larger horizon and comparing functions after finite refinement. These rules give exactly the presentation since every tree relation is a partition, every cycle relation advances a horizon, and conversely one recovers every stage from the generators. Group completion replaces nonnegative coefficients by integers.

Any proper shift-stable order ideal lies in \(D_X\), because a positive cycle coefficient dominates a shifted cycle generator and all vertices are reachable from the cycle. The quotient by the greatest such ideal is \(\mathbb N_0^h\) with cyclic shift on atoms. Its exact order recovers \(h\), even though ordinary K-groups here forget \(h\). In fact there is no nonzero periodic element before quotienting. For an element with no cycle part this follows from finite slot support. Otherwise any putative period can be multiplied to one divisible by \(h\). Advancing the original representative through that many levels adds a strictly positive total of exit functions, while shifting the representative preserves the sum over slots. Equality fails.

[C] The periods at the five roots 1 are **2, 1, 3, 5, 1**. On the other requested components m5, m17, p187, q13, q17 the periods are **3, 11, 27, 7, 7**. Thus this quotient alone does not distinguish m1 from CF1 or q13 from q17. For a forward cycle component the monoid itself is the cyclically shifted \(\mathbb N_0^h\) by advancing to the cycle. For a forward divergent component it is the free finite-support monoid on \(\mathbb Z\) with translation, by advancing to a cofinal ray and subtracting ray index from shift. For an acyclic inverse component the corresponding formula is \(\bigoplus_{\mathbb Z} C_c(Y,\mathbb N_0)\) using height in place of depth.

**Clipping theorem.** Take the induced inverse graph on \(1,\ldots,N\), keeping all vertices and only internal edges. Each component is either a rooted finite outward tree or a cycle with finite exit trees. Let \(s\) be its number of sinks, \(u=1\) for a bare cycle and 0 otherwise. Then
\[
 \ker B_G=G^u,\qquad \operatorname{coker}B_G=G^{s+u}.
\]
On a finite tree eliminate nonsinks from the leaves upward. For a cycle with exits there is one free cycle generator and one relation, the sum of all sink generators. Each sink occurs exactly once by unique ancestry, so the relation is primitive over every coefficient group. A bare cycle retains one free generator and one kernel copy. This proves the formula, including isolated vertices. Thus \(K_0=\mathbb Z^{s+u}\), \(K_1=(K^\times)^{s+u}\oplus\mathbb Z^u\), and weight-zero homology has dimensions \(s+u,u\). Closed weights come from every retained cycle whether or not it has exits. In the talented presentation finite trees reduce to their shifted sinks. With a cycle use the horizon formula with finite exit leaves, putting each sink in slot \(n-l\) for its depth \(l\) (a root expanded to depth \(l\) advances the shift by \(l\)). Bare cycles have only the cyclic quotient. GK dimensions in these three cases are 0 for trees, 1 for bare cycles and 2 for cycles with exits. Sum groups over components and take the maximum for growth. See Appendix A for the component containing each named start at two cutoffs.

### 174.6 Two-branch graphs, simplicity and the Morita boundary

[P] For every **odd** \(m>1\) use two labelled edges out of each residue (the directed form of the graph \(S_p\) of Dossier #49 §168.6; `E1`),
\[
 f_0(x)=2^{-1}x,\qquad f_1(x)=2^{-1}(qx+d)\pmod m .
\]
Keep both even when the endpoints agree. The inverse of 2 is modular. No inverse of \(q\) is needed to define these edges. This graph does not test the parity of \(x\). Scaling \(x\mapsto d^{-1}x\) conjugates unit offsets to 1 including at \(q^k\). If \(p\mid d\) this is not asserted. For example \(q=3,d=5,p=5\) reduces to offset zero. Here 0 is a separate two-loop component, and on nonzero residues \(A\) is \(P+P^2\) for the four-cycle \(P\) induced by multiplication by 3. The product of \(1-z-z^2\) over fourth roots of unity is \(-5\). The isolated zero contributes \(-1\), so the total determinant is \(+5\), giving Smith factors \(1,1,1,1,5\) by primality. This exceptional non-simple algebra is outside the unit-offset census.

When \(\gcd(m,2qd)=1\) both maps are permutations and their positive semigroup is their group. It contains \(x\mapsto2x\) and \(g(x)=qx+d\). Conjugating \(g\) by doubling gives \(qx+2d\), and composing with \(g^{-1}\) gives translation by \(d\). This is transitive, hence the directed graph is strongly connected. Every cycle has an exit because there are two edge labels. [R: [Abrams–Aranda Pino, Purely infinite simple Leavitt path algebras](https://arxiv.org/abs/math/0509496)] The row-finite criterion (no proper nonempty hereditary saturated sets, every cycle has an exit, every vertex reaches a cycle) proves pure infinite simplicity over every field. [P] There are \(2^n\) independent paths of length \(n\) from a given vertex, by multiplying by matching ghosts. Thus GK dimension is infinite, even in the nonunit cases. At \(m=q^k,\ q=3,5,\ q\nmid d\), the units form a proper hereditary saturated set, transitive under halving, and each nonunit has its halving child outside. The algebra is not simple. In fact each nonzero valuation stratum and zero are single halving cycles with exits to the units. Any nonempty hereditary set contains the units and can include any collection of those other strata. All such choices are saturated. The graded lattice follows.

**Classification discipline.** [P] For the classical one-vertex \(n\)-loop algebra, \(n\ge2\), \(K_0=\mathbb Z/(n-1)\), determinant \(1-n\). Noncyclic or infinite \(K_0\) rules out Morita equivalence, as does failure of simplicity. For finite cyclic \(K_0\) the only possible \(n\) is \(1+|\det B|\). [R: [Abrams–Louly–Pardo–Smith, Flow invariants](https://arxiv.org/abs/0812.0553), Theorem 1.25 (Morita) and Corollary 2.9 (isomorphism); `E3`] For finite purely infinite simple graphs, isomorphic \(K_0\) together with equal \(\det(I-A^t)\) gives Morita equivalence. For finite cyclic \(K_0\), \(|\det|\) is determined, so matching sign suffices. This gives equivalence with the \(n\)-loop algebra when the determinant is negative. It does not require matching unit classes. The positive-sign cyclic rows are left **[H]** for unrestricted algebraic Morita equivalence here. They are exactly a sign-change comparison for that size by the signed classification (equivalently comparison with a Cuntz splice, whose two added rows eliminate with a unimodular block of determinant \(-1\)). No conclusion from \(C^*\)-classification or the infinite-graph classification is imported into this case. In particular a positive determinant by itself is not used to prove inequivalence.

### 174.7 Arithmetic of the Smith matrix [P]

**The prime-power theorem.** For \(q=3,5\), unit \(d\), \(m=q^k,\ k\ge1\), the Smith diagonal of \(B=I-A^t\) is
\[
 \boxed{1^{m-k},\,0^k}.
\]
In particular \(K_0=\mathbb Z^k,\ K_1=(K^\times)^k\oplus\mathbb Z^k\). A rational triangularization alone would leave the torsion question unanswered.

**Proof over every field.** Normalize \(d=1\) and put \(h=1/2\bmod m\). Doubling is transitive on units at every level. Indeed the orders modulo \(q\) are \(q-1\) and \(2^{q-1}-1\) has valuation one at \(q\) in both cases. Raising a principal unit \(1+q^j u\) with \(u\) a unit to the \(q\)-th power raises this valuation by exactly one by binomial expansion, proving the claim. Work with the transpose equation on functions into an arbitrary field,
\[
 f(x)-f(x/2)=f(h(1+qx)).
\]
At zero it gives \(f(h)=0\). We prove that the restriction to units vanishes using only this condition and the equations on units. At level one this is immediate by transitivity. For \(k\ge2\) let \(L=(q-1)q^{k-2}\), \(a=2^L\). Then \(a\equiv1\bmod q^{k-1}\) but \(a\not\equiv1\bmod q^k\). Subtraction at \(ax\) and \(x\) shows that \(f(ax)-f(x)\) is constant \(c\) on units. Iterating gives \(qc=0\). Unless the characteristic is \(q\), this already gives \(c=0\).

In characteristic \(q\), sum the unit equations on \(x=2^j,\ 1\le j\le L\). The left telescopes to \(c\). These \(x\) represent all units modulo \(q^{k-1}\). If \(k\ge3\), group them by their residue modulo \(q^{k-2}\). Each group of \(q\) right arguments runs once over a complete lift fibre, also an \(a\)-orbit. Their values sum to \(q f(y)+q(q-1)c/2=0\). For \(k=2\) the right arguments run over the fibre of \(h\bmod q\) with just \(h\) omitted. The same zero sum still holds since \(f(h)=0\). Thus \(c=0\) in every characteristic. The function on units descends one level because \(a\) generates each fibre. Its equations and the value at \(h\) descend too, proving vanishing by induction.

Now the right side vanishes everywhere. The function is constant independently on each nonunit valuation stratum, including zero, and zero on units. There are \(k\) free values. The nullity is therefore \(k\) in characteristic zero and modulo every prime. A nonunit positive Smith entry would raise some prime nullity, which proves the theorem.

**Cyclotomic factorization and index test.** For \(p\nmid 2qd\) let \(H=\langle 2,q\rangle\le\mathbb F_p^\times,\ t=[\mathbb F_p^\times:H]\), and \(\zeta\) be primitive of order \(p\). On the character basis \(\chi_j(x)=\zeta^{jx}\),
\[
 (I-A)\chi_j=\chi_j-\chi_{j/2}-\zeta^{jd/2}\chi_{qj/2}.
\]
Let \(\Delta\) be the determinant of this displayed operator restricted to indices in \(H\), in any common order. The zero character contributes \(-1\). All other blocks are indexed by cosets of \(H\). Galois substitution \(\zeta\mapsto\zeta^u\) carries one block to the \(u\)-block by simultaneous permutation. Hence
\[
 \boxed{\det B=-N_{\mathbb Q(\zeta)^H/\mathbb Q}(\Delta)},\qquad
 r_p=t\,\operatorname{nullity}_{\mathbb Q(\zeta)}(B_H)
\]
where \(B_H\) denotes the displayed character block. In particular \(t\mid r_p\). For a nonzero determinant and any prime \(\ell\ne p\), the valuation of the determinant is divisible by the order of \(\ell H\) in \(\mathbb F_p^\times/H\). [P] **Proof (`E4`).** Fix \(\ell\ne p\). Let \(W\) be the unramified extension of \(\mathbb Z_\ell\) generated by a primitive \(p\)-th root of unity \(\zeta\), i.e. the Witt vectors of \(\mathbb F_\ell(\zeta)\). Since \(p\in W^\times\), the character matrix \((\zeta^{jx})\) is invertible over \(W\), with inverse \(p^{-1}(\zeta^{-jx})\). Hence \(B\) is \(GL(W)\)-equivalent to \((-1)\oplus\bigoplus_{uH}B_{uH}\), and the elementary divisors of \(B\) over \(\mathbb Z_\ell\) (which are those over \(W\)) are the union of those of the blocks. The Frobenius automorphism \(\phi\) of \(W\) sends \(\zeta\mapsto\zeta^\ell\) and carries the block \(B_{uH}\) entrywise to \(B_{\ell uH}\) after simultaneous reindexing. Since \(\phi\) preserves the valuation, blocks in one orbit of multiplication by \(\ell\) on \(\mathbb F_p^\times/H\) have identical elementary divisors. Every orbit has length equal to the order of \(\ell H\). So for each \(a\ge1\) the number of Smith entries divisible by \(\ell^a\), zeros included, is a multiple of that order. Summing over \(a\) gives the valuation statement. This explains a restriction beyond a numerical determinant factorization.

**The defining-prime test.** Work on the polynomial basis \(1,x,\ldots,x^{p-1}\) of functions on \(\mathbb F_p\). The operator preserves degree filtration with diagonal \(1-2^{-j}-(q/2)^j\). Consequently
\[
 \det B\equiv\prod_{j=0}^{p-1}(1-2^{-j}-(q/2)^j)\pmod p.
\]
Thus \(p\mid\det B\) exactly when \(2^j=1+q^j\bmod p\) for some such \(j\). The number of vanishing factors bounds the nullity from above by triangularity. No independence of the corresponding kernel candidates is assumed. For example \(q=3,p=7\) gives determinant 2, while \(p=17\) gives \(-34\).

**Tripling forces evenness at every odd modulus \(m>1\)** with unit offset. In the unit-offset presentation the column at \(-1\) is \(-e_{-1/2}\), and the column at \(-1/2\) is \(e_{-1/2}-2e_{-1/4}\). Their sum vanishes modulo 2, a nontrivial dependency. Thus even in nonsingular rows there is a 2-primary contribution. For \(q=5,p=43\) the determinant is \(-19\), so the assertion does not extend verbatim. Nor does universal divisibility by 3 hold. The nonzero determinants 2 and 6 for tripling already refute a universal prime-power pattern.

### 174.8 Exact decoder for all primes and all homological degrees [P][C]

Appendix B reports every prime \(5\le p\le199\) and both multipliers, plus both multipliers at \(3^1,\ldots,3^6\). The \(q=p=5\) row is a nonunit-multiplier case. All offsets there and throughout the table are units, normalized to 1. The columns give \(q,m,t,\det B,r\), a comma list of the Smith factors \(s_i>1\), and the one-vertex Morita verdict. A dash means no factors or no subgroup index as appropriate. Restore \(m-r-\#\{s_i\}\) leading ones and \(r\) trailing zeros. This is the full Smith form. For **each row over any field** the decoded answer is
\[
 \begin{aligned}
 \mathrm{BF}=K_0&=\mathbb Z^r\oplus\bigoplus_i\mathbb Z/s_i,\\
 K_1&=\mathbb Z^r\oplus(K^\times)^r
            \oplus\bigoplus_i K^\times/(K^\times)^{s_i},\\
 (HH_0)_0&\cong(HH_1)_0\cong K^{r+\#\{i:\operatorname{char}K>0,\ \operatorname{char}K\mid s_i\}} .
 \end{aligned}
\]
Verdicts Y and N mean equivalence established and ruled out respectively, and ? means the opposite-sign case of §174.6. [C] There are 18 Y, 57 N and 25 ?. Among the listed unit primes \(p\nmid2q\) (`M3`), 16 tripling rows and 4 quintupling rows are singular. The tripling rows 37 and 97 have nullity two. At 97 there is also a factor 2. At 197 there is a free generator and factors 2 and 394. For tripling at 7 weight-zero \(HH_1\) is zero in characteristic zero and one-dimensional in characteristic two, though the integral kernel is zero. In both characteristics weight 1 already has two independent classes.

**The remaining weights have an exact closed formula, with no matrix diagonalization.** For each row, each \(n\ge1\) and either sign define
\[
 T_n=\sum_{w\in\{0,1\}^n} g_w[\,g_w\mid dQ(w)\,],\quad
 g_w=\gcd(m,2^n-q^{|w|_1}),\qquad
 P_n=\frac1n\sum_{j\mid n}\mu(n/j)T_j.
\]
[P] The first sum counts based closed walks because each labelled word asks for the linear congruence \(D x=dQ\). A primitive necklace of length \(j\mid n\) yields exactly \(j\) based words at length \(n\), counting vertices and edge labels. This proves the formula for primitive counts \(P_n\) by inversion. In degree \(\pm n\), both \(HH_0,HH_1\) and \(HC_0\) have dimension \(\sum_{j\mid n} P_j\). All \(HH_i\) above 1 vanish. Each \(HC_i,\ i>0\), in that degree has dimension
\[
 \sum_{\substack{j\mid n\\\operatorname{char}K>0,\ \operatorname{char}K\mid n/j}} P_j .
\]
At weight zero all even and odd cyclic dimensions are those of weight-zero \(HH_0,HH_1\) respectively. These vector space formulas determine the full groups by direct sum. Every row has the loop at zero on edge 0, so both ungraded Hochschild groups in dimensions 0 and 1 have countably infinite dimension. This is another immediate check against a degree-zero-only interpretation.

[C] Sample primitive counts use the formula for lengths 1 through 8 and a second walk propagation for all displayed \(m\le43\).

```text
q m primitive-necklaces n=1..8
3 3 2 2 2 3 6 9 18 30
3 5 2 3 1 4 4 12 14 35
3 7 2 1 4 5 5 10 22 29
3 11 2 1 2 2 6 12 18 26
3 17 2 1 2 3 6 15 15 32
3 37 2 1 2 3 6 18 18 30
3 43 2 1 2 3 6 9 18 48
3 97 2 1 2 3 6 9 18 42
3 199 2 1 2 3 6 9 18 30
3 729 2 2 2 3 6 10 18 30
5 3 1 2 2 3 6 9 18 30
5 5 2 1 2 4 6 9 18 30
5 7 2 4 4 3 11 9 27 37
5 11 2 1 2 2 6 12 18 26
5 17 2 1 1 3 6 7 18 32
5 37 2 1 2 3 6 9 15 30
5 43 2 1 2 3 6 9 18 30
5 97 2 1 2 3 6 9 18 30
5 199 2 1 2 3 6 9 18 30
5 729 1 2 1 6 6 10 15 33
```

## Theorem M · row-by-row adversarial audit

[R: `Theorem M` in the [Wave 60 meta-barrier autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2; [`docs/STATUS.md`](../../docs/STATUS.md) Tests 53–54, 59, 64, 76, 93, 116–117, 133, 153 and 186–197 (labels only; flagged rows unused, see the dependency map); [rotating local limit and fusion graphs](./rotating-local-limit-and-fusion-graphs.md) §12] These labels classify failed implications. [P] The principle is soundness on a common class of models. A control invalidates a conclusion deduced solely from hypotheses it shares. It does not exclude future arguments using extra arithmetic.

| Class | [P] Symplectic test | [P] Graph-algebra test |
|---|---|---|
| F0 · General computation | Any linear-growth integer table has an entire reversible interpolation by the correction series. This includes the adverse computable edits. | Component and path relations apply to arbitrary functions. Even a computable table with finite predecessor lists permits extra components. |
| F1 · Profinite symmetry | (Algebraic counterpart of Dossier #14's sign-blind \(C^*\)-algebras.) \(C_{3,-1}(z)=-C_{3,1}(-z)\). Both have the same twist and the plane maps are conjugate by simultaneous negation. Positivity is additional data. | Every unit offset is conjugate on the two-edge graph. Finite positive integer samples can realize negative residues, so residue closure alone cannot require the positive lift. |
| F2 · Thin edits | Two edits give a genuine 4-cycle, and a logarithmic set gives escape while preserving the existence of the piecewise and entire extensions. | The forward rank can change under rare edge edits. Clipped local averages have vanishing sensitivity to those edits. |
| F3 · Bounded steering | Using only 1 and 7 preserves each slope on the ray. In the word formula pulling out a common \(d\) fails exactly at the edited letters. | Out-degree one and a doubling parent persist under both edits. Odd preimages need no longer be unique, so no two-child bound is silently imposed on the edits. |
| F4 · Typical versus marked | Recurrence almost everywhere and fair exponents do not constrain a chosen history. The ray's odd frequency is 1. | A finite-radius statistic can change on a vanishing fraction of roots while a single new component changes \(K_0\). No claim is made that the whole new basin has zero density. |
| F5a · Rational closure | Signed area holds for every list. \(w=110000,\ q=3\) has \(D=55,Q=5\), so \(5\mid Q\) while \(D\nmid Q\). The rational return \(1/11\) is positive but not an integer (`M9`). | The closed-walk sum admits a separate linear congruence for each word. Neither one proper divisor nor one chosen prime implies \(D\mid Q\). |
| F5b · Growing complexity | A fixed period search cannot control longer true returns. The full shift has every period without the first-order orbit constraint. | The complete finite Smith table ranges over moduli, with no bound on the modulus needed by an unknown denominator. The all-depth prime-power theorem is offset blind. |
| F6 · Circularity | Requiring graph invariance forces period at most two from the outset. A faithful finite-mass extension with all fibres positive would exclude wandering states by hypothesis. | Forward rank one is exactly the target. Replacing the graph by its path groupoid, monoid or algebra with no independent rank estimate does not alter the obligation. |
| F7 · Square-root estimates | A normalized indicator of one marked word on \(2^S\) inputs has mass \(2^{-S}\) and root mean square \(2^{-S/2}\). A root-mean-square error at that scale can hide it. | Character blocks compute an exact modular operator. There is no cancellation estimate isolating one positive integer among all labelled walks. |
| F8 · Drift and capacity | The fair horizontal exponent changes sign between 3 and 5. The sum stays zero in both and for the edited ray. | Entropy from \(2^n\) labelled paths gives infinite growth for both multipliers. This says nothing about which edge a marked integer must take. |
| F9 · Compatible lifts | The dyadic register can store arbitrary initial words. All ones of length \(k\) come from \(2^k-1\) at the target, by \(x+1\mapsto3(x+1)/2\). Their limit is \(-1\). | A compatible modular path can have no fixed positive starting lift. Even the odd-branch loop at \(-1\) persists at every odd modulus on the target. |
| F10 · Switching | Permuting the predecessor strip indices preserves the spectrum but changes histories. Even changing the destination at the two edited sites preserves branch slopes. | Switching bases inside the same weak component can change a period without changing its free rank. For instance a 2-cycle with a leaf entering it can become a 3-cycle by redirecting one arrow. Feeding trees can be retained. |
| F11-NF · Field changes | Complex hyperbolicity and determinant one do not encode the ordered positive integer lattice. The CF masks even admit the same interpolation method. | Field-independent vertex relations retain characteristic-sensitive homology. The weight-zero jump modulo 2 at \(q=3,p=7\) supplies no sign or height restriction. |
| F12-GGT · Group geometry | Nonintegrability of the real map coexists with exact rotation on an infinite integer sector. Symbolic complexity does not transfer to the marked subset. | A word fixing one residue need not be an identity transformation. The halving loop at 0 exists even when halving has large order. The coset factorization forgets each unit offset. |
| F-REC · Coupled records | The two exponents are negatives from the same branch record. Area and the graph defect are sums of squares and differences of the same entries. | Repetition of a word multiplies \(Q\) and \(D\) by the same geometric sum, giving identical rational start. The necklace counts explicitly remove these repetitions. |
| F-LOC · Local views | A change remote from any tested finite itinerary is invisible to it. The area extension is noncompact, so local conservation cannot bound total wandering area. | In bounded degree, \(O(1+\log N)\) changed edges in a clip alter radius-\(r\) balls at only \(O_r(1+\log N)\) roots by the ball bound. All edited graphs here have bounded degree. Component rank is global. |

[P] **Elimination filter.** Discard the unfaithful graph action, volume-only recurrence and forward rank as independent obstructions. Retain the analytic uniqueness lemma, dyadic order laws, exit boundary algebra, prime-power Smith theorem and coset valuation restrictions as unconditional tools. [H] Neither an all-start descent theorem nor an arithmetic obstruction to a new positive integer period has been obtained. The opposite-sign Morita rows are a separate algebraic limitation.

## Appendix A · finite dynamics and inverse clipping [C]

In the first block \(d=1\), each entry is number of cycles / largest period. The second block takes the smallest clip containing the whole named cycle, then \(N=8192\). It counts just its weak component in the induced graph. The code \(q=0\) denotes CF1. Rank here means **free cokernel rank**, nullity means integral kernel rank. The graph is clipped before taking the component, so vertices whose path leaves and returns are not counted.

```text
q m standard(#/max) baker(#/max)
3 2 3/2 3/2
3 4 6/6 6/4
3 8 14/12 14/6
3 16 38/12 36/8
3 32 118/12 108/10
3 64 406/24 352/12
3 128 1494/48 1182/14
3 256 5718/96 4116/16
3 3 3/6 2/6
3 9 9/22 5/18
3 27 27/82 14/54
3 81 81/354 41/162
3 243 253/1839 122/486
3 5 5/12 2/20
3 7 7/12 2/42
3 11 11/40 2/110
3 13 13/28 2/156
3 17 17/39 3/136
3 37 39/113 2/1332
3 97 97/515 3/4656
3 199 201/1277 2/39402
5 2 3/2 3/2
5 4 6/6 6/4
5 8 14/6 14/6
5 16 38/12 36/8
5 32 102/24 108/10
5 64 294/48 352/12
5 128 934/96 1182/14
5 256 3238/192 4116/16
5 3 3/5 1/9
5 9 11/22 3/54
5 27 27/113 1/729
5 81 83/322 5/4374
5 243 243/2601 1/59049
5 5 5/10 2/20
5 7 7/16 2/42
5 11 11/24 2/110
5 13 13/33 2/156
5 17 17/47 3/136
5 37 37/163 2/1332
5 97 97/531 3/4656
5 199 199/1246 3/19701
q d root N period vertices exitEdges sinks rank nullity
3 1 1 2 2 2 0 0 1 1
3 1 1 8192 2 5090 1 1138 1138 0
3 -1 1 1 1 1 0 0 1 1
3 -1 1 8192 1 1713 1 378 378 0
3 -1 5 10 3 3 0 0 1 1
3 -1 5 8192 3 1578 2 350 350 0
3 -1 17 136 11 30 5 8 8 0
3 -1 17 8192 11 1530 8 342 342 0
3 5 1 4 3 3 0 0 1 1
3 5 1 8192 3 766 1 171 171 0
3 5 187 4162 27 91 13 20 20 0
3 5 187 8192 27 251 19 59 59 0
5 1 1 8 5 6 1 1 1 0
5 1 1 8192 5 146 2 23 23 0
5 1 13 208 7 16 3 3 3 0
5 1 13 8192 7 68 4 11 11 0
5 1 17 108 7 8 1 1 1 0
5 1 17 8192 7 42 3 6 6 0
0 1 1 1 1 1 0 0 1 1
0 1 1 8192 1 8192 1 2049 2049 0
```

## Appendix B · full Smith census [C]

```text
q m index det r torsion L
3 5 1 0 1 - N
3 7 1 2 0 2 ?
3 11 1 0 1 - N
3 13 1 6 0 6 ?
3 17 1 -34 0 34 Y
3 19 1 0 1 - N
3 23 2 -4 0 2,2 N
3 29 1 0 1 - N
3 31 1 0 1 - N
3 37 1 0 2 - N
3 41 1 -1416 0 1416 Y
3 43 1 0 1 2 N
3 47 2 -3152 0 2,2,788 N
3 53 1 0 1 53 N
3 59 1 2676 0 2676 ?
3 61 1 8910 0 8910 ?
3 67 1 0 1 - N
3 71 2 -111912 0 2,55956 N
3 73 2 52704 0 4,13176 N
3 79 1 476370 0 476370 ?
3 83 1 49136 0 2,24568 N
3 89 1 141332 0 141332 ?
3 97 2 0 2 2 N
3 101 1 0 1 4 N
3 103 1 60976412 0 2,30488206 N
3 107 1 18363704 0 2,9181852 N
3 109 1 414200 0 2,207100 N
3 113 1 6915148 0 6915148 ?
3 127 1 -70862190 0 70862190 Y
3 131 1 -57693840 0 4,14423460 N
3 137 1 837886520 0 2,418943260 N
3 139 1 0 1 2 N
3 149 1 0 1 - N
3 151 1 320866812 0 320866812 ?
3 157 1 -1533670594 0 1533670594 Y
3 163 1 0 1 20 N
3 167 2 -462884162944 0 4,115721040736 N
3 173 1 0 1 - N
3 179 1 77048678018 0 77048678018 ?
3 181 1 69984539072 0 69984539072 ?
3 191 2 -4614343471368 0 2,2307171735684 N
3 193 2 -149510621376 0 2,2,37377655344 N
3 197 1 0 1 2,394 N
3 199 1 63790539724 0 63790539724 ?
3 3 - 0 1 - N
3 9 - 0 2 - N
3 27 - 0 3 - N
3 81 - 0 4 - N
3 243 - 0 5 - N
3 729 - 0 6 - N
5 5 - 0 1 - N
5 7 1 0 1 - N
5 11 1 0 1 - N
5 13 1 0 1 - N
5 17 1 0 1 2 N
5 19 1 30 0 30 ?
5 23 1 18 0 18 ?
5 29 1 -10 0 10 Y
5 31 2 -992 0 2,4,124 N
5 37 1 74 0 74 ?
5 41 2 20 0 2,10 N
5 43 1 -19 0 19 Y
5 47 1 1128 0 1128 ?
5 53 1 -636 0 2,318 N
5 59 1 15281 0 15281 ?
5 61 1 -9821 0 9821 Y
5 67 1 5964 0 2,2982 N
5 71 2 -109908 0 3,36636 N
5 73 1 -17798 0 17798 Y
5 79 2 -563112 0 18,31284 N
5 83 1 -49219 0 49219 Y
5 89 2 10040 0 2,5020 N
5 97 1 13321204 0 13321204 ?
5 101 1 2139382 0 2139382 ?
5 103 1 2748452 0 2748452 ?
5 107 1 5078648 0 2,2539324 N
5 109 1 -186390 0 186390 Y
5 113 1 -15216402 0 15216402 Y
5 127 3 -1744096 0 2,4,218012 N
5 131 1 23570952 0 2,11785476 N
5 137 1 1954082238 0 1954082238 ?
5 139 1 3680499824 0 3680499824 ?
5 149 1 835118866 0 835118866 ?
5 151 2 -60491783840 0 2,2,15122945960 N
5 157 1 -18851147 0 18851147 Y
5 163 1 8858106882 0 8858106882 ?
5 167 1 -13424058528 0 4,3356014632 N
5 173 1 -621277427 0 621277427 Y
5 179 1 -68940096516 0 68940096516 Y
5 181 1 2507985461284 0 2507985461284 ?
5 191 2 -1888902529350 0 1888902529350 Y
5 193 1 -1470141966528 0 1470141966528 Y
5 197 1 -3703466250987 0 3703466250987 Y
5 199 2 -443916846080 0 32,13872401440 N
5 3 1 -2 0 2 Y
5 9 - 2 0 2 ?
5 27 - 16 0 2,8 N
5 81 - -31840 0 2,2,7960 N
5 243 - 638871594075520 0 2,2,4,39929474629720 N
5 729 - -58096164893392554878166254051177649674475439360 0 2,2,2,4,1815505152918517339942695439099301552327357480 N
```

**Replay note: the Stage-1 integer algorithm [P]** (software documentation, `M8`). The working matrix is the transpose, with each labelled edge subtracted once even at collisions. Transposition leaves Smith factors and determinant unchanged. Swap a unit pivot to the last corner, record swap and pivot signs, and clear its column with row additions. The remaining block is a Schur complement and each such pivot gives a leading 1. On the smaller block, fraction-free elimination with row and column pivoting computes rank \(r'\), a nonzero maximal minor of absolute value \(b\) (1 at rank zero), and signed determinant when full rank. The update
\[
 a'_{ij}=(a_{kk}a_{ij}-a_{ik}a_{kj})/d_{\rm prev}
\]
is exact since the product difference of two bordered minors is the common leading minor times the doubly bordered minor, by the two-by-two Schur complement identity. Start with denominator 1. Thus pivots are nested minors, even under permutations of unused rows and columns. If no pivot remains the rank is exhausted. All divisions are checked.

The product of the nonzero Smith factors divides every maximal minor by unimodular equivalence and minor expansion. Hence the modulus \(b\) suffices. Reduce entries modulo \(b\). For a nonzero pivot \(t\) replace it by \(h=\gcd(t,b)\) by multiplying its row by a unit lifting \((t/h)^{-1}\bmod b/h\). Such a lift exists by avoiding zero modulo each prime of \(b\) missing from \(b/h\), by CRT. Reduce the pivot column and row by quotient subtraction. A nonzero remainder is smaller than \(h\), so restarting with the minimum strictly decreases the pivot. If the row and column are cleared but an entry is not divisible by \(h\), add its row into the pivot row to expose a smaller remainder by column subtraction. Otherwise split off \(h\). All later factors remain multiples of \(h\). A zero remainder block contributes entries \(b\) until rank \(r'\) is reached, then zeros. This recovers the integral factors since every positive factor divides \(b\), and prime-power reduction detects all their valuations up to those of \(b\), with rank separating factors \(b\) from zero. At \(b=1\) all positive factors are 1. The program checks divisibility order, determinant product and the independent defining-prime formula.

[C] A second implementation constructs the original matrix by congruence tests, then recomputes signed determinants modulo each field and nullities by ordinary pivot elimination. The check also tests coset multiplicities at every listed auxiliary prime different from the graph prime.

```text
rows ranks-and-residues Y N ? singular3 singular5 (unit primes)
100 1400 18 57 25 16 4
field primes 2 3 5 7 11 13 17 19 1000000007 1000000009 998244353 469762049 167772161 754974721
```

## Replay and integrity

The Stage-1 replay bundle contains:

- exact-arithmetic generators: C11 compiled with strict warnings, and stdlib-only Python with exact integers and rational bounds;
- a SHA-256 manifest over the manuscript, its template, the sources and six reference transcripts;
- a driver that does the following:
  1. checks the frozen [`Collatz/Statement.lean`](../../Collatz/Statement.lean) digest;
  2. checks the manifest;
  3. regenerates every transcript in a temporary directory inside the bundle;
  4. compares each transcript byte for byte;
  5. re-renders the entire manuscript byte for byte, including table placement.

The full replay runs in about 4.4 s under a 240 MB virtual-memory cap and a 12 s timeout. It neither builds nor edits the repository. The driver should change to its own directory, `cd "$(dirname "$0")"`, rather than to a fixed path. With that change a relocated copy verifies itself, while manifest edits, transcript edits, manuscript edits, template edits and a tampered frozen statement are all detected (`E5`).

## Referee Certification Record

**Wave 149 · cross-model hostile Stage-2 referee · verdict `CERTIFIED WITH ERRATA` · 0 fatal · 6 errata · 10 minor notes.**

- **Integrity.**
  - The frozen statement digest was recomputed and the 18/18 manifest digests verified.
  - The Stage-1 replay passed under `(ulimit -v 240000 && timeout 12s …)`.
  - Eight relocation and tamper tests were run. Every tamper was detected. One relocation defect was found and repaired in the replay description (`E5`).
- **Independent recomputation.** 237,926 exact assertions, 0 failures, in 31 referee jobs plus 100 per-row Smith jobs, all under the same limits. The referee code was written from the definitions, with no Stage-1 code reused.
  - **C174 Smith census.** An exact sparse-unimodular SNF, plus a modular SNF over \(\mathbb Z/|\det|\) for large blocks, for all 100 rows. Every row also has ranks over 20 fields from an independent C engine. The census confirms signed determinants, the 18 Y / 57 N / 25 ? verdicts, 16 + 4 singular unit-prime rows, nullity 2 exactly at 37 and 97, \(\det=-19\) at \((5,43)\), forced evenness, the defining-prime test, \(t\mid r_p\) and the coset-order law (6,097 checks).
  - **Cyclotomic norm.** \(\det B=-N(\Delta)\) holds exactly, with sign, on all 88 unit-prime rows, by character blocks over \(\mathbb F_\ell\) (\(\ell\equiv1\bmod p\)) and CRT (896).
  - **Prime-power theorem.** Checked through \(3^6\) and \(5^4\), with the explicit kernel (`M10`).
  - **Necklaces and clips.** Necklace counts agree by two methods; the clip rows and the clipping theorem were checked by exact SNF.
  - **C173 interval certificates.** Self-written rational intervals certify:
    - π and \(\tau_1\) brackets;
    - the full real census on \((-12,12)\), including the elliptic \(C'\) boxes;
    - both complex Rouché disks;
    - all coded periodic orbits, residues and actions inside the stated boxes.
  - **Twist.** The first Birkhoff coefficient \(\tau_1=-(A^2+B)\) was re-derived symbolically.
  - **Baker bijection.** Re-implemented and tested in both composition orders (53,750).
  - **Finite and dyadic laws.** The finite censuses and dyadic laws \(P_1,P_3,P_5\) (orbit enumeration, \(j\le9\)), the integer-sector periods \(\{1,2,6,12\}\) and \(\{1,2,6\}\), and \(\mathbb F_p\) non-integrability all check out.
  - **Float corroboration (not certificates).** The measured twist on invariant curves agrees within \(3\cdot10^{-3}\) relative error. The argument principle gives exactly \(2N+1\) zeros, four of them nonreal, only at \((3,5)\).
- **Absorbed errata.**
  - `E1` Prior-art credits: Chamberland 1996; Dossiers #32, #51, #49, #14.
  - `E2` Dependency map; flagged STATUS rows declared context-only.
  - `E3` Moser primary source, ALPS Theorem 1.25 and Corollary 2.9, Tomforde graded ideals; unverifiable survey DOI dropped.
  - `E4` Clean Witt-vector and Frobenius proof of the coset-order law.
  - `E5` Path-free, relocatable replay description.
  - `E6` Fixed-point census scope stated.
- **Absorbed minor notes.** `M1` \(O(I^2)\) error term; `M3` "unit primes"; `M4` 00101 symmetry; `M5` \(q\ge3\) in the root rule; `M6` CF1 sketch flagged; `M7` non-sharpness data; `M8` software paragraph relabelled; `M9` F5a wording; `M10` coverage boundary. `M2` (overloaded \(K\)) is left as harmless.
- **Residual trust.** Paper proofs were read by the referee, with no kernel check. The load-bearing external theorems are those in the dependency map.
