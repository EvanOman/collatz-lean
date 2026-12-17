# Stage-2 Certified Dossier #51 — Critical Orbits, Walsh Cancellation and Cycle Codes: Real-Analytic and Holomorphic Dynamics of the Chamberland Interpolation; Boolean Nonlinearity, Walsh Spectra and Cycle/Graph Codes (Continents 169–170)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 126B and Cross-Model Hostile Referee Certification Wave 147; errata `E1–E6` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **open**. Nothing here proves or disproves it, and no numerical floor (including $2^{71}$) improves.
>
> **External dependency map (`[R]`):**
> - **Load-bearing inputs:** none outside this document. The linear-forms step of §170.4 is proved inline by an interpolation determinant (no Baker-type oracle). Total positivity of generalized Vandermonde matrices, the mass-distribution argument of §169.5, the Li–Yorke definition and the normal-family definition of the Fatou set are proved or stated inline. The value of \(\pi\) uses an elementary arctangent identity.
> - **Repository context only (not proof inputs, `E3`):** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–2 and [`docs/STATUS.md`](../../docs/STATUS.md) §1. Tests 64, 95, 159, 161 and 170–193 are cited for scope and prior art, and Tests 53–54, 59, 64, 82, 93, 116–117, 133 and 153 for the `Theorem M` row labels. Several cited rows carry flags. The rows of Tests 82, 116–117, 133, 153, 159 and 170–187 contain conditional sub-results. The rows of Tests 159, 178–179 and 182–183 carry external-review recommendations; the one in the Test 159 row concerns Dossier #21 as used by Continent 131 (Test 158). None of these is used as an input here.
> - **Prior art (`E1`, `E2`):**
>   - **[Stage-2 Dossier #32](./coalescence-and-entire-dynamics.md) (Test 159).** It already certifies, for the same map \(F_1=C\):
>     - the exact integer-pair immediate components \(I_1=(L_1,R_1)\), \(I_2=(L_2,R_2)\) (§9.1), with \(L_1=l\), \(R_1=a\), \(L_2=r\) below;
>     - a **noninteger attracting positive 2-cycle** together with a 3964/38 split of the first 4002 positive crests (§11);
>     - Hausdorff dimension 1 for real escape with a strictly positive finite \((3/2)^j\)-amplitude limit;
>     - the five–eleven two-edit obstruction with integer derivatives preserved.
>   - **Earlier literature credited by Dossier #32.** M. Chamberland, *A continuous extension of the 3x+1 problem to the real line*, Dynam. Contin. Discrete Impuls. Systems **2** (1996), 495–509, gives the map and immediate-basin capture of integer cycles. N. Lygeros and O. Rozier, *Dynamique du problème 3x+1 sur la droite réelle*, [arXiv:1402.1979](https://arxiv.org/abs/1402.1979), give the right-tube method (Lemma 2.4) and the crest–integer escape equivalence (Corollary 3.4). §169.3 below is a variant of both.
>   - **[Stage-2 Dossier #49](./permuton-braids-and-free-prob-connes.md) (Test 192).** Theorem 167.6 is the sparse-edit robustness estimate of §170.2, with the same proof. Theorem 167.1, combined with the \(4D_{k+1}\) comparison of §170.1, already gives the single-mask integer bias rate \(O((1+\log k)k^{-1/4})\). §167.5 contains the \(\{1,7\}\) sparse escape and the five–eleven two-edit control used here.
>   - **New here.** The following are new:
>     - the companion basin \((a,h)\cup(b,j)\), its multiplier, and the complete real classification inside \([0,p_2]\);
>     - the certified itineraries of \(c_1,\ldots,c_{20}\) and the two infinite captured families;
>     - explicit horseshoes, entropy and pressure;
>     - the **fixed-amplitude** dimension spectrum (2);
>     - horizontal-band nonescape and the corrected superattracting interpolation;
>     - **mask-uniform** Walsh cancellation (integers) and the all-mask carry-free bound;
>     - the \(1/2\) versus \(3/8\) avalanche laws;
>     - the zero-oracle all-length distance-two classification;
>     - the exact graph codes.
>
> **Stage-1 autopsy:** [`wave126b-c169-holomorphic-dynamics-and-c170-boolean-coding.md`](../autopsies/wave126b-c169-holomorphic-dynamics-and-c170-boolean-coding.md). Where its summary differs from this dossier (novelty framing, `S_p` multiplicities, flags), this dossier governs (`E1`, `E2`, `E5`).

**Continents 169 and 170 · Paper proofs and reproducible finite certificates · 0 Lean lines**

**Abstract.** [P][C] The Chamberland shortcut interpolation has two different attracting two-cycles in its first trapping region: the integer pair and a noninteger companion already found in Dossier #32. We determine both real immediate basins exactly, classify every orbit of \([0,p_2]\), construct escaping sets with a prescribed leading amplitude and compute the dimensions of exponentially narrowing tracking regions. Every high horizontal band also contains points eventually on the integer cycle. On the arithmetic side we prove uniform decay of **all** normalized Walsh coefficients of the carry bit, including masks moving with the horizon. We give a complete length-independent classification of distance two at the cycle denominator for multipliers 3 and 5, including the correction for offset 5. The finite Schreier codes detect exceptional short orbits, even where the group has large girth. Neither proposed contradiction survives the controls.

**Reading key.** [P] denotes a deduction proved here. [C] denotes finite exact data in the replay, including rational interval inequalities. A combined label identifies a proof using those finite checks. [R: location] identifies context from the specified readings or an attribution. [H] marks a conjecture, a failed proof obligation still open or an unresolved classification. Definitions and algorithm instructions are conventions. Labels extend through the indicated argument. No result is presented as kernel-checked. All logarithms are natural except where a base is shown.

## 0. Gate 0 before extrapolation

[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), definitions `step`, `iter`, `Conjecture`] The target is hitting 1 from **each** positive natural under raw halving or odd tripling plus one. [P] Write \(T=T_{q,d}\) for halving on evens and \((qx+d)/2\) on odds, with odd \(q,d\). On the target an odd raw step is followed by an obligatory halving. The skipped value is even and cannot equal 1. Thus hitting 1 agrees, and a shortcut cycle of length \(S\) with \(K\) odd visits takes \(S+K\) raw steps. Failure gives either a cycle missing 1 or a trajectory tending to infinity, since a repeated value forces periodicity and an injective sequence leaves every finite set.

[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–2 and [`docs/STATUS.md`](../../docs/STATUS.md) §1, Tests 64, 95, 159, 161, 170–193; several of these rows carry conditional or external-review flags, none used here] The real crest problem and maximal escape dimension overlap Test 159 (Dossier #32), the degree question overlaps 161, and distance-only packing was already tested in 95. The integer-pair basin endpoints, the existence of the noninteger companion 2-cycle and the single-mask rate are prior results (see the prior-art map). Our new targets here are the companion basin and the complete classification of \([0,p_2]\), fixed-amplitude escape, **mask-uniform** estimates beyond the plot discrepancy of 192, and exact syndrome-dependent distances. We separate the group of 191 from the finite actions of 193. The overlap precludes calling both broad subjects untouched.

### Candidate A · A real or complex budget for arithmetic orbits

[P] Encoder. A positive integer cycle gives an attracting shortcut cycle on the target, and integer escape yields entire intervals of real escape (§169.3). A prospective contradiction would require each new cycle to spend a critical orbit unavailable to it, or every escaping interval to have length zero. A winning count would be at least one forced additional capture against zero free critical points, or a lower length \(2/(5n)>0\) against zero. **Kill.** The supply of real critical points is infinite. Even in the small trapping region a second attractor spends one of them. A local Fatou test can be imposed at will, including on a two-edit false map (§169.6). The interval argument leaves a genuine unsolved issue.

### Candidate B · Walsh cancellation and code packing

[P] Encoder. A period gives all its rotations in a zero-syndrome slice, and an escaping start gives one compatible word at every depth. To contradict a primitive period of length \(S\) by counting would require fewer than \(S\) marked words, for instance \(o(S)\). To erase a distinguished input by an average one needs error below its mass \(2^{-k}\) after controlling the background. **Kill.** The Walsh radius divided by \(2^k\) is at least \(2^{-k/2}\) by orthogonality, and even decay for every mask survives sparse escape. A minimum distance of four is attained by actual cycles: at \((S,K)=(11,7)\) the code is the rotation class of the primitive \(3x-1\) cycle at 17 (reflected), while at \((4,2)\) the two words encode the doubled pair \(\{1,2\}\) (`M8`). Positive proper-modulus codes can have full constant-weight exponential rate. Even an empty code at the wrong offset modulus says nothing about its cycles.

**Gap ledger.** [H] (1) Exclude open intervals of escape for the actual analytic shortcut, or exclude the specific shadow intervals. (2) Exclude *other* positive integer cycles despite an infinite critical supply. (3) Obtain a pointwise, sign- and offset-sensitive obstruction at the full denominator or along a distinguished infinite branch. No implication from our averaging or separation bounds to these gaps is asserted.

### Control witnesses

[P][C] Count positions from zero in chronological order, stored low bit first. The integer columns below use \(Q\) of §170.3. CF means polynomials over \(\mathbb F_2\) written as bit strings, with \(T(x)=x/z\) for constant coefficient zero, otherwise \(((1+z)x+d)/z\). The main CF map uses \(d=1\). The auxiliary cycles test nonunit-looking binary labels that are still units at \(z=0\). The last lines count inputs \(0\le x<2^k\) where some parity through index \(k\) changes.

~~~~text
q d start S K D Q gcd mask
3 1 1 2 1 1 1 1 1
3 -1 5 3 2 -1 5 1 3
3 -1 17 11 7 -139 2363 139 239
3 5 187 27 17 5077565 189900931 1015513 8018879
5 1 13 7 3 3 39 3 7
5 1 17 7 3 3 51 3 19
CF 1 [[1]]
CF 13 [[1, 7, 2], [13]]
CF 31 [[1, 14, 7, 11], [31]]
CF 35 [[1, 16, 8, 4, 2], [7, 21, 14], [13, 26], [35]]
ray-first256 edits last 130 127452799995660178700550881220896830417446320735
edits 5 11 -> 5 11 20 10 5
CF h3 AC 0 0 16 0
k affected inputs incl top level: two edits, sparse
4 10 0
8 65 29
12 245 352
16 812 2058
~~~~

[P] Changing \(d\) from 1 to 7 exactly at 5 and 11 gives the displayed four-step cycle. Independently, start at 101 and choose 1 on residues 3 modulo 4 and 7 on residues 1 modulo 4 **along this one ray**, leaving other sites unchanged. Each next value is odd and exceeds \(3x/2\), so the rule is consistent, computable, and changes at most \(O(1+\log X)\) sites through \(X\). Both rules have offsets \(1\bmod 6\) in the required range. These are direct witnesses, independent of any undocumented implementation of the controls. [R: attribution] Both controls were introduced earlier, in [Dossier #32](./coalescence-and-entire-dynamics.md) and [Dossier #49](./permuton-braids-and-free-prob-connes.md) §167.5 (`E2`). The ray rule is that dossier's "whichever of 1 and 7 makes \((3x+d)/2\) odd".

## 169.1 · All positive turning points and fixed points

[P] Put
\[
 C(x)=x+\tfrac14-b(x)\cos\pi x,\qquad b(x)=(2x+1)/4.
\]
Then \(C'=1-\tfrac12\cos\pi x+\pi b\sin\pi x\) and
\(C''=\pi\sin\pi x+\pi^2 b\cos\pi x\). The intervals \([2k,2k+1]\) are increasing branches mapping **onto** \([k,3k+2]\), for every \(k\ge0\). There is no \(c_0\).

For odd \(n\ge1\), set \(t=\pi(x-n)\) on \((n,n+1)\) and \(u=\tan(t/2)\). The derivative has the sign of
\[
 (u+3/u)/2-\pi(n+1/2)-t .
\]
Indeed multiplication by \(u/(1+u^2)\) recovers the derivative. The expression is strictly convex in \(t\) since both tangent and cotangent have positive second derivative on \((0,\pi/2)\). It tends to positive infinity at both ends and is negative at the midpoint. Thus its two simple zeros lie on opposite sides of the midpoint. Label them \(c_n,c_{n+1}\) in order. Strict monotonicity gives
\[
 C(c_n)>(3n+1)/2,\qquad C(c_{n+1})<(n+1)/2.
\]
For either zero, the derivative equation gives \(|\sin\pi c_i|=O(i^{-1})\), so the distance to its nearest integer is \(O(i^{-1})\) by the chord bound on sine. Taylor expansion with this bound gives
\[
 c_i=i+\frac{3}{\pi^2(i+1/2)}+O(i^{-3})\quad(i\ {\rm odd}),\qquad
 c_i=i-\frac{1}{\pi^2(i+1/2)}+O(i^{-3})\quad(i\ {\rm even}).
\]
In detail, the constant derivative term at the integer is \(3/2\) or \(1/2\), the linear coefficient is \((-1)^i\pi^2(i+1/2)/2\), and the discarded terms are \(O((c_i-i)^2+i|c_i-i|^3)\).

The nonnegative fixed points are 0 and \(p_i\) for \(i\ge0\) (on the negative axis \(-1\) is also fixed, with multiplier \(3/2\); it bounds \(A^*(0)\) below, `M1`), the unique solutions of \(\cos\pi x=1/(2x+1)\) in \((i,i+1)\). Only the positive-cosine half can contribute. On a rising half the difference increases strictly. On a falling half it is strictly concave, positive at the left endpoint and negative at the right, with the exception that at 0 it starts at zero with positive derivative. All \(p_i\) repel. On falling halves the strict downward crossing gives \(C'>1\) since \(C-x\) is minus \(b\) times the difference. On rising halves \(x>3/2\), \(b>1\), \(\sin\pi x<-\sqrt{15}/4\), giving \(C'<-1\). At zero the multiplier is \(1/2\).

## 169.2 · Immediate real components and the small trapping region

[P][C] Let \(F=C^2\), with superscripts on maps denoting iterates. Define \(m=C(c_2), M=C(c_1)\). Besides the integer cycle there are two return pairs below, a repeller \(a,b=C(a)\) and an attractor \(u,v=C(u)\), specified by the isolated roots of \(F(x)=x\) in the brackets below. In this section plain \(b\) is a point. Define \(r,l,h,j\) by
\[
 C(r)=a,\quad C(l)=r,\quad C(h)=b,\quad C(j)=h
\]
in the respective brackets. The **immediate basin** is the union of components of the real basin containing a vertex. The answers on the entire real line are
\[
 A^*(0)=(-1,p_0),\quad
 A^*(1,2)=(l,a)\cup(r,b),\quad
 A^*(u,v)=(a,h)\cup(b,j).
\]
The invariant region \([0,p_2]\) bounded by the first fixed point above 2 contains several basins. In fact \(C([0,p_2])=[0,p_2]\). [R: prior art, `E1`] The components of \(A^*(1,2)\), with the same endpoints \(L_1=l\), \(R_1=a\), \(L_2=r\), and the existence of an attracting noninteger positive two-cycle were already certified in [Dossier #32](./coalescence-and-entire-dynamics.md) §9.1 and §11. New here are the exact companion components \(A^*(u,v)\), the two multipliers and the complete classification of \([0,p_2]\) below.

**Certificate 169.** [C] Every bracket \(L..U\) below denotes \([L,U]10^{-12}\). The third entry on each fixed-point line is the derivative bracket. For each critical point we give a certified iterate entering the indicated immediate component, including the image bracket. The step shown is the **first** entry time (verified at Stage 2, `M2`). The last three lines certify signs for §169.4.

~~~~text
brackets in 1e-12 units
p0 277733766171..277733766172 1614291537007..1614291537008
p1 1577373244439..1577373244440 -2287546336786..-2287546336785
p2 2445707693657..2445707693658 5475094269949..5475094269950
a 1023686119759..1023686119760
b 2033420926765..2033420926766
r 1879857287267..1879857287268
l 931051707684..931051707685
h 1339839274268..1339839274269
j 2194104466967..2194104466968
u 1192531907046..1192531907047
v 2138656335516..2138656335517
m 989682355304..989682355305
M 2139239282727..2139239282728
multipliers ab uv 1214780131123..1214780131124 -230752632051..-230752632050
mesh convex increase contraction gap ordering OK
i c_i step target image
1 1180938708974..1180938708975 0 u 1180938708974..1180938708975
2 1958312215720..1958312215721 0 2 1958312215720..1958312215721
3 3084794846125..3084794846126 4 v 2058990702141..2058990702142
4 3977293182970..3977293182971 1 2 1994340147956..1994340147957
5 5054721916899..5054721916900 3 v 2063503970410..2063503970411
6 5984349313877..5984349313878 5 2 1998662106100..1998662106101
7 7040311858692..7040311858693 10 2 2022071435703..2022071435704
8 7988051867562..7988051867563 2 2 1998606549639..1998606549640
9 9031889137279..9031889137280 12 2 2021906801995..2021906801996
10 9990335537272..9990335537273 4 2 1999245398718..1999245398719
11 11026371147229..11026371147230 9 2 2021723122777..2021723122778
12 11991885525807..11991885525808 6 2 1999517203706..1999517203707
13 13022478393686..13022478393687 6 2 2027533729280..2027533729281
14 13993006710672..13993006710673 11 2 1999965928752..1999965928753
15 15019585804606..15019585804607 11 2 2001355971128..2001355971129
16 15993855508537..15993855508538 3 2 1999646512148..1999646512149
17 17017352141088..17017352141089 8 2 2022777870377..2022777870378
18 17994520474260..17994520474261 13 2 1999890849526..1999890849527
19 19015575434177..19015575434178 13 2 2018969067856..2018969067857
20 19995055515583..19995055515584 5 2 1999791899243..1999791899244
period left/100 signs of return minus input, intermediate enclosures
1 446 -60826419240..-60826419239 16140841403..16140841404
2 424 -30390762219..-30390762218 224202134730..224202134731 2736950042812..2845440674302
3 419 -26921838899..-26921838898 838752593070..838752593071 2470348164051..2578338912639 2505513131655..3278368127404
~~~~

**How the enclosures are obtained.** [P][C] The scale is \(Q_0=10^{90}\). Integer floors and ceilings round arithmetic outwards. Machin's identity \(\pi=16\arctan(1/5)-4\arctan(1/239)\) follows by doubling the first tangent twice to \(120/119\) and subtracting the second to obtain 1 in the first quadrant. Alternating series with 72 terms and next-term error locate the same floor of \(Q_0\pi\). Reduce the midpoint to its nearest integer, use parity, and round the residual angle to the scale. Its error is at most two units. For the exponential series on an argument of magnitude below 2 the recursive signed term error in scale units satisfies \(e_i\le 1+2e_{i-1}/i\), hence stays below 5. Summing through degree 162 costs under 815 units, with remaining analytic tail below one unit by the factorial check (geometric ratio below \(1/2\)). If a rounded term vanishes earlier, its exact size is below five units and the following tail is below \(5e^2\) units. Padding by 10000 units plus four times the midpoint radius therefore encloses both sine and cosine by their Lipschitz bounds. Every bisection uses strict signs, including when the target is itself an interval. Mesh checks use whole cells, including a centered mean-value enclosure for \(F(x)-x\) on \([1.03,1.16]\).

**Proof of the components.** [P][C] On \((-1,0)\), \(C(x)>x\) by \(|2x+1|<1\). Also \(C(x)<0\), directly on \(x\le-1/2\), and otherwise from \(C=x/2+(x+1/2)\sin^2(\pi x/2)\) and \((-x)(x+1/2)\le1/16\). On \((0,p_0)\) the orbit decreases to zero. Both endpoints of the proposed component are fixed. The signs at the extrema and \(M<p_2\) prove the trapping claim.

The checked order is
\[
 p_0<l<m<1<a<c_1<u<h<p_1<r<c_2<2<b<v<M<j<p_2 .
\]
On \([.989,1.024]\) the interval tests give \(F'>0,F''>0\). As \(F(1)=1,F'(1)=3/4,F(a)=a\), convexity gives \(F(x)>x\) below 1 and \(F(x)<x\) between 1 and \(a\). Monotonicity prevents crossing 1. The branch images are \(C((l,a))=(r,b)\) and \(C((r,b))=[m,a)\). Thus every orbit there is captured.

Likewise \(C((a,h))=(b,M]\), \(C((b,j))=(a,h)\), and \(F((a,h))=(a,C(M)]\) with \(C(M)=F(c_1)<1.20\). On \([1.16,1.20]\) the replay checks strict containment and \(|F'|<1/2\), so iteration converges to the unique fixed point there by geometric contraction. It checks \(F'>1\) on \([1.023,1.03]\) and \(F(x)>x\) on \([1.03,1.16]\). Every return below the trap and above \(a\) increases until entry, since an increasing sequence remaining below would limit to a fixed point. The endpoints of all four components reach the repelling pair. Thus none can be extended in the real basin.

For completeness \([m,M]\) is invariant. Points of \((p_0,m)\) increase until entry and those of \((M,p_2)\) decrease until entry, by the fixed-point list and branch ranges. Inside, after removing the immediate basins and the preimages of the repelling pair, only \([h,r]\) can support a remaining orbit. It can stay there only in \([1.4,1.8]\) since \(C(1.4)>r,\ C(1.8)<h\) and the branch is decreasing. There \(C'<-1\) uniformly by the mesh check. Distance to \(p_1\) expands unless zero. Consequently within \([0,p_2]\) every point outside the backwards orbits of \(p_0,p_1,p_2,a,b\) tends to one of the three attractors.

In particular **only \(c_2\)** is in the immediate integer pair basin, only \(c_1\) in the immediate companion basin, and no positive critical point is in the immediate zero basin. Of the first twenty, \(1,3,5\) index eventual companion captures and all others eventual integer captures. Outside an immediate basin does not mean chaotic or escaping.

## 169.3 · Infinite critical families and the scope of the escape test

[R: attribution, `E1`] The method is the right-tube method of Lygeros–Rozier (Lemma 2.4, Theorem 3.3), and the resulting crest–integer escape equivalence is their Corollary 3.4. Both are already used and credited in [Dossier #32](./coalescence-and-entire-dynamics.md) §9 and §10. We give a self-contained version with explicit constants.

[P] For \(n\ge2\) put \(I_n=[n,n+2/(5n)]\), also using this formula for \(I_1\). Then \(C(I_n)\subset I_{T(n)}\) for \(n\ge2\). (For completeness \(C(I_1)=[2,M]\subset I_2\) since \(M<2.2\), although this is not used, `M3`.) Write \(x=n+t/n,\ 0\le t\le.4\), and \(t'=T(n)(C(x)-T(n))\). At even \(n\)
\[
 0\le t'\le t/4+(\pi^2/8)(1+1/(2n)+t/n^2)t^2\le .92t .
\]
At odd \(n\ge3\),
\[
 t'=(1.5+1/(2n))\left[1.5t-(1+.5/n+t/n^2)n^2\sin^2(\pi t/(2n))\right].
\]
The upper bound \(\sin^2 y\le y^2\) gives nonnegativity. For \(y\le\pi/15\), \(\sin^2 y\ge .98 y^2\) by the cubic lower bound. Maximizing the resulting quadratic gives \(t'\le(5/3)9/(4\cdot .98\pi^2)<.4\). Also \(c_n\in I_n\) for odd \(n\ge3\), since at \(n+.4/n\) the negative sine term in \(C'\) has magnitude at least \((\pi n/2)(.4\pi/n)(1-(.4\pi/3)^2/6)>1.5\).

Thus each such odd crest escapes exactly when its integer does. If the integer hits 1 the shadow enters \([0,p_2]\), and otherwise it stays within the stated errors. A bounded integer orbit remains bounded and an unbounded one escapes by determinism. Even integer escape reduces by halving to odd escape. In particular an escaping positive integer forces a nondegenerate interval of real escape. Infinitely many odd crests converge to the integer pair, for example \(n=(4^j-1)/3,\ j\ge20\), since \(T(n)=2^{2j-1}\) and \(.4(.92)^{39}<.023<a-1\).

For \(n=2^j,\ j\ge1\), \(c_n\in[n-.12/n,n]\). Indeed at the left endpoint the negative sine contribution in the derivative dominates, since
\[
 (\pi n/2)(.12\pi/n)(1-(.12\pi/2)^2/6)>.58,\qquad
 1-\cos(.12\pi/n)/2<.51 .
\]
For \(-.12\le t\le0\) the same even formula gives \(t/4\le t'\le0\) since \(\pi^2(1.25)(.12)/4<1/2\). The last image lies above \(1-.03>l\) and at most 1. This gives another infinite family.

[H] An eventual classification of **all** higher critical points is not inferred. In particular universal odd-crest nonescape would settle integer nonescape. Even a nontrivial positive cycle would still have to be ruled out. No integer escape is exhibited.

## 169.4 · Horseshoes, entropy and pressure

[P] Put \(J_X=[X,11X/10]\) for \(X\ge100\). Use every even \(e\) with \([e,e+1]\subset J_X\), and the subbranch on \([e+1/4,e+3/4]\). At its ends the cosine is \(\pm1/\sqrt2\), so the images straddle \(J_X\) strictly. Throughout the subbranch \(X<C'<3X\) by the derivative formula. Each inverse \(g_e:J_X\to J_X\) thus contracts by at least the factor \(1/X\) in the sense \({\rm Lip}(g_e)\le1/X\), with mutually separated images. The alphabet size is
\[
 B_X=\lfloor(11X/10-1)/2\rfloor-\lceil X/2\rceil+1=X/20+O(1).
\]
Successive inverse images of \(J_X\) for any infinite word are nested with diameters tending to zero. They define a continuous bijection from one-sided sequences onto the survivor in these branches, with continuous inverse by separation. Applying \(C\) deletes the first letter. Repeating a primitive word (one distinguished symbol and \(m-1\) copies of another for \(m>1\)) gives least period \(m\). All orbit entries avoid integers. Taking disjoint shells proves infinite multiplicity for every \(m\). The last lines of Certificate 169 give small independent examples in \([4.46,4.47],[4.24,4.25],[4.19,4.20]\) by the intermediate value theorem. Earlier images are strictly below their starting intervals. If any entry were integral, returning to the noninteger start would be impossible.

For an explicit uncountable scrambled set take arbitrary binary strings and concatenate, at stage \(r\), \(r\) zeros followed by the first \(r\) bits of the string. Two distinct strings give infinitely many aligned long zero prefixes under shifting and infinitely many separated first symbols. Their orbit distances thus have lower limit zero and positive upper limit. This proves the Li–Yorke assertion and all periods directly, without a period-ordering theorem.

**Entropy convention.** [P] Large \([0,M]\) are generally not self-maps (a nearby odd integer overshoots). Put \(K_M=\{x\in[0,M]: C^j(x)\in[0,M]\ \forall j\ge0\}\). For a compact invariant set use the exponential growth of maximal sets separated at scale \(\epsilon\) in the first \(n\) iterates, taking the upper limit in \(n\) then \(\epsilon\downarrow0\). The shift above has entropy \(\log B_X\) since different length-\(n\) prefixes separate and agreement on \(n+O_\epsilon(1)\) symbols prevents separation. With \(X=10M/11\) and \(L_M=3/2+\pi(2M+1)/4\) we obtain
\[
 \log B_X\le h(C|K_M)\le\log L_M,\qquad h(C|K_M)=\log M+O(1).
\]
The upper bound follows by spacing initial points by at least \(\epsilon L_M^{1-n}\). It also works for points surviving only the first \(n\) iterates. In particular the leading coefficient is exactly one.

**Two pressures.** [P] For the locally constant potential \(-t\log e\) the exact symbolic pressure (logarithmic weighted word growth) is
\(\log\sum_e e^{-t}\), where \(e\) in this sum is the even label. For the geometric potential \(-t\log|C'|\) there is a convergent formula with explicit two-sided error. For a word \(w\) of length \(n\), compose the indicated inverses in coding order, first symbol outermost. Put
\[
 Z_n(t)=\sum_{|w|=n}|g_w'(X)|^t,\qquad
 \left|P_X(t)-n^{-1}\log Z_n(t)\right|\le \frac{2|t|}{n}.
\]
Indeed \(|C''|<8X\) on the branches, so the oscillation of the log derivative of any such inverse composition is bounded by \(8|J_X|\sum_{i\ge1}X^{-i}<2\). Products over concatenations therefore give
\(|\log Z_{n+m}-\log Z_n-\log Z_m|\le 2|t|\). Dividing a long length into blocks of fixed length \(n\) and a bounded remainder brackets both limiting slopes within \(2|t|/n\) of the indicated number. Letting \(n\) grow proves existence and the formula. Using the supremum on each cylinder changes the total by a factor at most \(\exp(2|t|)\). In particular \(P_X(0)=\log B_X\) and \(P_X(t)=(1-t)\log X+O_t(1)\). The derivative bounds also give strict decrease and a unique zero. The two potentials need not agree. For instance at the fixed point of any high branch \(C'=1-\cos(\pi x)/2+\pi b(x)\sin(\pi x)\sim\pi x/2\) by the fixed-point equation, whereas its even label is asymptotic to \(x\).

## 169.5 · Prescribed escape amplitude and a dimension spectrum

[P] Write \(y=x+1\), \(G(y)=C(y-1)+1\), \(\lambda=3/2\). The exact deficit
\[
 \lambda y-G(y)=(y-1/2)\sin^2(\pi y/2)
\]
forces \(y_n/\lambda^n\) to decrease weakly for positive starts. Fix **any** \(A>0\), \(0<\beta<1\), and \(0<a<b\) with \(b\beta<a\). Consider starts satisfying, eventually at every time \(n\),
\[
 A+a\beta^n\ \le\ y_n/\lambda^n\ \le\ A+b\beta^n. \tag{1}
\]
For \(1/\lambda<\beta<1\) their exact Hausdorff dimension is
\[
 \boxed{\ \frac{\log(\lambda\beta)}{\log(\lambda\sqrt\beta)}\ }. \tag{2}
\]
At equality \(\lambda\beta=1\) the dimension is zero (empty sets allowed). Below it there are no such starts. Consequently the escaping set has dimension **one even at each prescribed positive limiting amplitude**. This concerns dimension, without a Lebesgue measure assertion. [R: prior art, `E1`] Dimension one for the set of escaping points with *some* strictly positive finite limit of \(y_n/\lambda^n\) is in [Dossier #32](./coalescence-and-entire-dynamics.md). New here are each fixed \(A\) and the exact spectrum (2).

**Proof.** Denote the time windows by \(J_n\), their length by \((b-a)R^n\) where \(R=\lambda\beta\), and put \(D_*=\lambda\sqrt\beta>1\) for \(R\ge1\). A transition requires deficit between \(\lambda(a-b\beta)R^n\) and \(\lambda(b-a\beta)R^n\). Consequently \(y\) must be at distance comparable to \(\beta^{n/2}\) from an even integer. Differentiating the deficit gives on these two flanks \(|G'|\asymp D_*^n\), since the sine term of order \(\lambda^n\beta^{n/2}\) dominates the bounded terms. All implicit constants here depend only on the fixed parameters.

More explicitly, on each side of an even center take distances between \(c\beta^{n/2}\) and \(C_0\beta^{n/2}\). Since \(|s|\le|\sin(\pi s/2)|\le\pi |s|/2\) for \(|s|\le1\), one may take \(c>0\) so small that \(2A(\pi c/2)^2<\lambda(a-b\beta)\) and \(C_0\) so large that \((A/2)C_0^2>\lambda(b-a\beta)\). For large \(n\) these bands include every transition and are strictly monotone. Intersecting with \(J_n\) gives at most \(O(1+R^n)\) candidate intervals. Every center at distance at least 1 from the ends inside \(J_n\) gives a full inverse branch to \(J_n\) from \(J_{n+1}\) on the right flank, by opposite strict endpoint tests. For \(R>1\) choose all these right branches, at least \(c_1R^n\), with gaps at least 1.

Fix a large initial time \(N\). Cover survivors through time \(n\) at time \(N\) by composing inverse branches. With \(L=\sum_{i=N}^{n-1}i\) there are at most \(\exp(O(n))R^L\) cylinders of diameter at most \(\exp(O(n))D_*^{-L}\), absorbing the final window length. The sum of the \(s\)-powers tends to zero for \(s>\log R/\log D_*\), proving the upper bound, also for \(R=1\).

For the lower bound use the full branches just chosen and assign equal conditional mass to children. Concretely, recursively partition the unit interval into equal pieces with these child counts and map each address to the unique nested point, ignoring the countably many ambiguous endpoints. Every depth-\(n\) cylinder has mass at most \(\exp(O(n))R^{-L}\). Distinct cylinders are separated by at least
\(\delta_n=\prod_{i=N}^{n-1}(C_1D_*^i)^{-1}\)
for sufficiently large \(C_1\). Indeed at the first differing time the two selected intervals are separated by at least one. Pull that gap back through their common prefix. The derivative upper bound holds on each **whole flank**, so the mean-value theorem applies between both pulled-back endpoints even when intervening points leave the survivor set. If \(\delta_{n+1}\le r<\delta_n\), any interval of length \(r\) meets at most two such cylinders. For each \(s<\log R/\log D_*\) their combined mass is at most \(O_s(r^s)\) because the extra logarithmic cost is only \(O(n)\) against a quadratic surplus. Summing over a cover proves the lower dimension bound. The nested compact set is perfect and totally disconnected by branching and separation.

Passing back to time zero preserves the dimension assertion. The map \(C^N\) is onto the positive ray by continuity, its value at zero and \(C(x)\ge x/2\). Preimages of bounded positive compact windows lie in bounded intervals and the forward map there is Lipschitz. In the other direction its derivative has isolated zeros by the first nonzero Taylor coefficient, and on countably many remaining compact pieces the inverse is Lipschitz by the mean-value theorem. Countable unions preserve the upper bound by covering the pieces with successively halved budgets. A full Cantor subset can also be pulled back on a regular branch by restricting to a sufficiently deep cylinder avoiding the finitely many critical values on the compact range.

For \(R<1\), write \(y_n=2j_n+o(1)\). The deficit tends to zero, so \(2j_{n+1}-3j_n=o(1)\), an eventual integer equality. This would force a positive \(j_n\) divisible by all powers of 2. Finally (2) tends to 1 as \(\beta\uparrow1\), with \(a,b\) selected anew. The real line itself has dimension at most 1 by equal-mesh covers of bounded intervals.

## 169.6 · Entire dynamics and freedom in the integer derivatives

[P] For the standard interpolations \(C_{q,d}(z)=\tfrac{q+1}4z+\tfrac d4-(\tfrac{q-1}4z+\tfrac d4)\cos\pi z\) with \(q>1\) (so \(C=C_{3,1}\)), and also for the specified raw interpolation \(L=C_{6,2}\), write \(H(z)=Az+B-(Ez+B)\cos\pi z\) with \(A=(q+1)/4,\ E=(q-1)/4,\ B=d/4\). The maximum modulus is at most \(O((1+r)e^{\pi r})\) and at \(ir\) at least \(c r e^{\pi r}\) for large \(r\), by the two exponential terms in cosine. Thus the order \(\limsup \log\log M(r)/\log r\) is 1 and the type \(\limsup \log M(r)/r\) is \(\pi\). Along every nonreal ray exponential dominance gives indicator \(\limsup r^{-1}\log |H(re^{i\theta})|=\pi|\sin\theta|\). On either real ray \(A-E=1/2\) gives linear growth and the same formula. Critical values are unbounded, already by §169.1 for \(C\). In general a maximum between large consecutive even integers is interior since the intervening odd value dominates both endpoints. Critical values are singular values of the inverse by the local power series, so none of these maps belongs to class \(\mathcal B\) (bounded finite singular set).

For an explicit high-imaginary one-step estimate on the target, \(C=z+1/4-(z+1/2)\cos(\pi z)/2\) gives \(|C(z)|\ge |z|e^{\pi |y|}/6\) for \(|y|\ge10\). Indeed \(|\cos(\pi z)|\ge\sinh(\pi |y|)\), \(|z+1/2|\ge .95|z|\), and \(|z+1/4|\le1.025|z|\). Large modulus alone supplies no guarantee on the next imaginary part.

**Horizontal bands.** [P] For the target,
\[
 \Re C=x+1/4-\tfrac12(x+1/2)\cos(\pi x)\cosh(\pi y)
             -\tfrac12 y\sin(\pi x)\sinh(\pi y),
\quad
 \Im C=y(1-\tfrac12\cos(\pi x)\cosh(\pi y))
            +\tfrac12(x+1/2)\sin(\pi x)\sinh(\pi y).
\]
For every compact height band \(0<u<v\) and every sufficiently large odd integer \(n\), the imaginary part at \(x=n\pm1/4\) has opposite signs, positive on the left. Its \(x\)-derivative is strictly negative throughout for large \(n\), since the term \(\pi(x+1/2)\cos(\pi x)\sinh(\pi y)/2\) dominates uniformly. The unique zero \(x_n(y)=n+O(1/n)\) varies continuously by uniqueness and compactness. There \(\Re C/n=1+\cosh(\pi y)/2+O(1/n)\) uniformly. Pick a number strictly between the endpoint limits and take \(n\) the nearest odd integer to \(2^k\) divided by that number. For large \(k\) continuity now gives \(C(z)=2^k\) in the band. Thus **every** such band contains points eventually on \(\{1,2\}\), and reflection treats negative heights. A whole exterior strip of escape is impossible.

**A certified escaping itinerary.** [P] In \(3/4\le x\le5/4,\ y\ge10\), one has \(\Im C\ge(y/5)\cosh(\pi y)>e^{2y}\) using \(-\cos\pi x\ge1/\sqrt2\) and \(x+1/2\le7/4\). On the left side \(\Re C<3/4\) and on the right \(\Re C>5/4\), by the displayed formula and \(\tanh(\pi y)>.99\). Any continuous crossing from left to right contains a subarc in parameter space mapping to another crossing (take the first right hit and the preceding last left hit). Starting with a horizontal segment, iterate the construction and intersect the nested closed parameter intervals. Each such segment contains an orbit above an iterated exponential lower bound. The qualification on itinerary is essential.

**Multipliers and a sign trap.** [P] On integers \(C'_{q,d}\) equals \(1/2\) at even sites and \(q/2\) at odd sites. Thus the multiplier is \(q^K/2^S\). The raw \(L\) on the target has derivative 3 on odd sites and \(1/2\) on even sites and the same return multiplier after expanding the clock. In particular we get \(3/4\) at the target pair and \(9/8\) at the minus triple. Since \(Dx=dQ\), \(D=2^S-q^K\), a positive integer cycle with \(K>0\) attracts for \(d>0\) and repels for \(d<0\).

A natural first attempt at a superattracting interpolation still has derivative **\(q\)** at odd integers (`M4`). The corrected function is
\[
 S_{q,d}(z)=C_{q,d}(z)-
 \frac{(1-q)+(1+q)\cos\pi z}{4\pi}\sin\pi z .
\]
The numerator takes values \(2,-2q\) respectively, and the derivative of sine supplies the alternating sign. Thus both required value and zero derivative hold at every integer. The same recipe with \((6,2)\) treats the raw map. The correction contains a nonzero \(\sin(2\pi z)\) term, so this modified interpolation has type \(2\pi\) and order 1 by the same ray argument. The formulas above are used only as clock conventions; no priority for this correction is claimed.

Every finite integer cycle has return derivative zero. The Taylor remainder gives a disk where the return reduces distances to the vertex by at least a factor two. Iteration tends uniformly to the vertex on a smaller disk and all intermediate subsequences converge locally uniformly to the other vertices. This is a Fatou neighborhood by the normal-family definition. Even the edits can be installed: add
\[
 \sum_{n\in E}\delta_n\left(\frac{\sin\pi(z-n)}{\pi(z-n)}\right)^2
\]
with removable values and bounded changes of shortcut values \(\delta_n\). The tail and its first derivatives converge locally uniformly by comparison with \(\sum n^{-2}\), so values change as prescribed and first derivatives are preserved. This covers the two edits, the sparse ray and even the CF index map if one allows unbounded changes and uses fourth powers instead (changes are \(O(1+|n|)\) by bit length). This last interpolation is only of the integer labels. The **property of superattraction** cannot distinguish these maps. It does not follow that their Julia sets or global dynamics coincide.

## 170.1 · Uniform cancellation against every Walsh mask

[P] Let \(F_t(x)=\sum_{j<t}2^j f_j(x)\) record parities \(f_j=T^j(x)\bmod 2\), with the corresponding coefficient convention for CF. On two inputs differing by \(2^k b\) the first \(k\) decisions agree and the state difference at time \(k\) is \(q^{K_k}b\) by induction on the steps. In CF replace \(2^k\) by \(z^k\) and the multiplier by \((1+z)^{K_k}\). Thus
\[
 f_k=x_k\oplus\tilde f_k(x_{<k}).
\]
The parity map is triangular with diagonal 1, hence bijective by solving the bits in turn. The number \(K_k\) of early ones for a uniform input is binomial \((k,1/2)\). The carry on the lower half alone need not be balanced.

For \(N=2^k\), \(g(x)=(-1)^{\tilde f_k(x)}\), use the unnormalized transform \(W_k(u)=\sum_{x<N}g(x)(-1)^{u\cdot x}\) and \(\mathcal W_k=\max |W_k|\). Put \(\rho=\sqrt{2+\sqrt2}/2\approx0.9239<1\) and \(c=-\log_2(\rho)/4\approx0.0286>0\). The integer exponent is honest but small (`M5`). Then for the four integer maps
\[
 2^{-k}\mathcal W_k=O(k^{-c}),\qquad
 2^{-k}|W_k(0)|=O((1+\log k) k^{-1/4}).
\]
For CF both bounds hold with \(O(k^{-1/4})\). In particular for **all five maps**
\[
 {\rm nl}(\tilde f_k)=2^{k-1}-\mathcal W_k/2=2^{k-1}(1-o(1)).
\]
Indeed agreement minus disagreement with a linear mask equals its coefficient, and a constant term can reverse the sign. The bias is the deviation from zero of a signed mean. In the plot \((x/2^{k+1},F_{k+1}(x)/2^{k+1})\) it equals four times the lower-left half-square mass minus one. This proves the \(4D_{k+1}\) star-discrepancy comparison directly. [R: prior art, `E2`] Combined with [Dossier #49](./permuton-braids-and-free-prob-connes.md) Theorem 167.1 (Test 192), \(D_t\ll(1+\log t)t^{-1/4}\) for the four integer maps, this comparison already gives the single-mask integer bound \(2^{-k}|W_k(0)|=O((1+\log k)k^{-1/4})\). The proof below is self-contained and does not assume it. Its new content is uniformity over **all** masks, and the all-mask carry-free bound.

**Proof by high sections.** [P] Adjoin the free bit \(x_k\) and include it in the input mask. The normalized correlation is unchanged because the two top bits cancel. Split the \(k+1\) input bits into \(s\) low bits \(a\) and \(r=k+1-s\) high bits \(b\). With arithmetic on the \(r\)-bit ring the state after \(s\) steps is
\[
 t_a+d_a b,\qquad t_a=T^s(a),\qquad d_a=q^{K_s(a)}
\]
with the stated replacement in CF. The high output function is \(H(y)=(-1)^{f_{r-1}(y)}\). It reverses sign under the top-bit translation. The input character \(\chi(b)\) includes its highest bit. Taking absolute values after averaging over \(b\) absorbs any low input phase. The following proof still works if the output sign is multiplied by a product of bounded unit phases on earlier parity bits, since the low ones are fixed by \(a\) and the high ones preserve the sign reversal. In particular the bounds are uniform after weighting by \(\exp(i\theta K_k)\) for any real \(\theta\).

For a binomial \((s,1/2)\) variable the largest mass modulo \(L\) is at most \(1/L+O(s^{-1/2})\). Indeed partition the integers into blocks of length \(L\) and compare one selected term per block to its block average. The sum of oscillations is at most twice the central mass by unimodality. At \(s=2m\) the latter is \(\prod_{j=1}^m(1-1/(2j))\le(m+1)^{-1/2}\) by logarithms and integral comparison. The odd case follows by averaging neighbors.

For integers take \(M=2^r\asymp\sqrt k\), \(s=k+1-r\), ignoring bounded small \(k\). For \(q=3,5\) the order modulo \(M\) is \(M/4\) for \(r\ge3\). Indeed \(v_2(q^2-1)=3\) and each further squaring adds one by factoring the difference of squares. No odd power is 1 modulo 8. Thus each slope occurs with probability \(O(1/M)\).

Use normalized additive Fourier coefficients
\(\widehat H(j)=M^{-1}\sum_y H(y)\exp(-2\pi i jy/M)\).
Only odd \(j\) occur by sign reversal. Orthogonality of roots of unity gives inversion and \(\sum|\widehat H|^2\le1\). Regardless of the relation between translation and slope, averaging the triangle inequality gives
\[
 \mathbb E_a\left|\mathbb E_b H(t_a+d_a b)\chi(b)\right|
 \le\sum_{l\ {\rm odd}}|\widehat\chi(l)|\,
        \mathbb E_a|\widehat H(l d_a^{-1})|
 \ll M^{-1/2}\|\widehat\chi\|_1 . \tag{3}
\]
For fixed odd \(l\) the frequencies are distinct across slopes, so the last step is Cauchy–Schwarz. For the pure top bit the geometric sum gives \(|\widehat\chi(l)|\le 2/(M|\sin(\pi l/M)|)\) on odd indices, hence \(O(1+\log M)\) in sum.

For arbitrary Walsh masks we give the strict saving in (3). Splitting into independent digits shows that the magnitude at \(l\) is a product, over \(j=1,\ldots,r\), of either \(|\cos(\pi l/2^j)|\) or \(|\sin(\pi l/2^j)|\). Sum by growing the residues modulo \(2^j\). At a prefix with fraction \(x\) the two children have fractions \(x/2,(x+1)/2\). Their two weights are nonnegative with squares summing to one, in either mask order. At the next split the respective sums of child weights are
\[
 \sqrt{1+\sin(\pi x/2)},\qquad \sqrt{1+\cos(\pi x/2)}.
\]
Cauchy–Schwarz bounds the total two-level weight by \(\sqrt{2+\sqrt2}\). A single remaining level costs at most \(\sqrt2\). Thus \(\|\widehat\chi\|_1\le\sqrt M\,\rho^{\lfloor r/2\rfloor}\), proving the assertion for integers.

For CF take \(s=\lfloor k/2\rfloor\). Now \(\chi\) itself is additive on \(\mathbb F_2[z]/z^r\). The substitution \(y=t_a+d_a b\) yields just one Fourier coefficient in modulus, at \(\chi(d_a^{-1}\,\cdot)\). These characters are different for distinct slopes: multiply the nonzero difference of two inverse slopes of valuation \(j\) by \(z^{r-1-j}\) to expose the top bit. The order of \(1+z\) is \(2^{\lceil\log_2 r\rceil}\), since its \(2^i\)-th power is \(1+z^{2^i}\). The modular binomial bound and orthogonality give an average square \(O(k^{-1/2})\) and hence the asserted estimate.

**Two further checks.** [P] For \(3\pm1\), sign conjugacy on integers gives \(W_k^+(0)+W_k^-(0)=2\): pair \(x\ne0\) with \(2^k-x\), where the top parity toggles, and retain the two zero inputs. Also \(\sum_u W_k(u)^2=N^2\) by binary orthogonality, proving the lower bound used at Gate 0. The upper bounds establish the normalized limits, without claiming a leading equivalent for their absolute sizes.

## 170.2 · Avalanche, autocorrelation and thin perturbations

[P] Define \(A_{i,j}=\Pr(f_j(x)\ne f_j(x\oplus2^i))\) for uniform \(t\)-bit input, \(0\le i,j<t\). This convention puts input indices first. The diagonal is 1 and entries with \(i>j\) are zero. For \(i<j\), let \(R_j(a)=\sum_{x<2^j}g_j(x)g_j(x\oplus a)\), with \(g_j=(-1)^{\tilde f_j}\). Then
\[
 R_j(a)=2^{-j}\sum_u W_j(u)^2(-1)^{u\cdot a},\quad
 A_{i,j}=\tfrac12(1-2^{-j}R_j(2^i)),\quad
 \Delta_j=\max_{a\ne0}|R_j(a)|.
\]
Expand the square and sum over characters to force the XOR difference \(a\). This proves the formulas, including that the following triangular arrays give every entry for \(t\le17\).

**Fixed-offset limit.** [P] As \(i\to\infty\), \(A_{i,i+h}\to1/2\) for every fixed \(h\ge1\) on each integer map. CF has a different law. Put \(H_h(y)=(-1)^{f_h(y)}\) on \(h+1\) bits. Condition the flipped input bit to be zero by symmetry. Given its \(i\) lower bits \(a\), the time-\(i\) state is uniform in its parity class \(\tilde f_i(a)\), by the free high bits and the unit slope. Its partner is shifted by \(q^{K_i(a)}\). The parity becomes asymptotically fair jointly with the exponent modulo the fixed slope order: the difference of the two parity masses at each residue tends to zero by the phase-weighted estimate in §170.1 and finite Fourier inversion. The exponent alone tends to uniform by the binomial bound. Thus \(1-2A\) tends to the average of \(\mathbb E_y H_h(y)H_h(y+s)\) over the slope group. On integers this correlation is even in \(s\). The group and its negative together fill the odd residues (check modulo 8 and use the order, with smaller moduli by projection). The average over odd shifts vanishes by pairing shifts differing by \(2^h\).

For CF, translation by a slope is an involution swapping parity classes, so averaging over **either** class gives the same correlation even at finite \(i\). The exact expression for \(1-2A_{i,i+h}\) is the binomial average of \(\mathbb E_y H_h(y)H_h(y+(1+z)^j)\) over \(j\sim{\rm Bin}(i,1/2)\). For powers of two \(h\), pairing by multiplication by \(1+z^h\) gives limit zero for that signed expression. [C] At \(h=3\) the four unnormalized correlations in exponent order are \(0,0,16,0\) (Gate 0 table), hence the avalanche probability tends to **\(3/8\)**. Small maximum Walsh correlation need not imply ideal avalanche.

**Robustness.** [R: prior art, `E2`] This is [Dossier #49](./permuton-braids-and-free-prob-connes.md) Theorem 167.6, with the same three-grandparent proof, restated for Walsh and autocorrelation coefficients. [P] For either edit control and any set of \(O(1+\log X)\) changed sites up to \(X\) in the target, an input can change its first \(k+1\) parity bits only if its original orbit first meets such a site through time \(k\). From \(x<2^k\) the states reached are \(< 2\cdot3^k\) by the bound on \(y=x+1\). Each target value has at most two parents, \(2y\) and possibly \((2y-1)/3\). If both exist then \(y=2\bmod 3\) and \(2y\) has only one parent. Thus there are at most three grandparents. Summing over times, the exceptional fraction is \(O((k+1)(\sqrt3/2)^k)\). This bounds the change of **every** normalized Walsh coefficient by twice that fraction and every normalized autocorrelation by four times it, using the union bound on both inputs. The same reasoning applies on a full input cube with the appropriate horizon. Triangularity need not persist under edits. The estimate uses first contact, with no post-edit independence assumption.

**Certificate 170-A.** [C] The weight is \((2^k-W_k(0))/2\). Each mask and shift is the smallest maximizer in unsigned binary encoding. The sequence after the bar lists the numerators of the off-diagonal probabilities with denominator \(2^k\). Thus the table includes every \(k=1,\ldots,16\) (`M6`). In this range only the minus map at 1 and 2, the quinary map at 1, and CF at 1 are balanced. For example on the target \(T^2(2)=2,\ T^2(3)=8\), correcting the states in the suggested test without changing their parities.

~~~~text
map k wt W0 radius mask nl Delta shift | flip numerators i=0..k-1 (denominator 2^k)
3+ 1 0 2 2 0 0 2 1 | 0
3+ 2 1 2 2 0 1 0 1 | 2 2
3+ 3 1 6 6 0 1 4 1 | 2 2 2
3+ 4 5 6 6 0 5 4 1 | 6 6 6 6
3+ 5 9 14 14 0 9 20 17 | 10 10 14 10 10
3+ 6 23 18 18 0 23 28 20 | 22 26 26 34 26 30
3+ 7 47 34 38 10 45 52 1 | 38 50 54 54 70 50 54
3+ 8 111 34 58 20 99 108 1 | 74 110 118 110 118 134 110 118
3+ 9 241 30 90 80 211 228 1 | 142 206 230 250 242 262 254 222 254
3+ 10 505 14 142 160 441 468 1 | 278 402 446 474 510 522 538 498 478 506
3+ 11 1005 38 222 320 913 972 1 | 538 790 898 946 942 1046 1110 1090 994 994 1014
3+ 12 2027 42 378 480 1859 1996 1 | 1050 1538 1798 1910 1982 1882 2086 2246 2154 2010 2034 2026
3+ 13 4039 114 694 960 3749 4100 1 | 2046 3002 3510 3830 3922 4030 3762 4194 4434 4266 4066 4058 4066
3+ 14 8103 178 1110 1920 7637 8276 1 | 4054 5886 6942 7458 7938 7886 8246 7610 8330 8758 8498 8210 8150 8194
3+ 15 16243 282 1850 26752 15459 16788 1 | 7990 11550 13702 14874 15570 15950 15878 16694 15402 16414 17338 16982 16478 16270 16354
3+ 16 32587 362 3162 53504 31187 34060 1 | 15738 22790 27026 29482 31014 31902 32074 31882 33566 31318 32354 34442 33794 32886 32590 32698
3- 1 1 0 2 1 0 2 1 | 2
3- 2 2 0 4 3 0 4 1 | 4 4
3- 3 6 -4 4 0 2 8 6 | 4 4 4
3- 4 10 -4 8 3 4 8 1 | 12 8 8 8
3- 5 22 -12 12 0 10 16 19 | 16 16 16 12 12
3- 6 40 -16 20 63 22 24 20 | 32 32 32 36 28 32
3- 7 80 -32 40 21 44 48 7 | 60 60 60 60 72 52 56
3- 8 144 -32 60 43 98 72 7 | 124 132 128 116 124 136 112 120
3- 9 270 -28 88 86 212 128 7 | 232 256 252 260 248 268 256 224 256
3- 10 518 -12 132 160 446 264 7 | 460 492 496 496 520 528 544 500 480 508
3- 11 1042 -36 212 320 918 536 3 | 888 972 988 996 964 1056 1116 1096 996 996 1016
3- 12 2068 -40 384 480 1856 1112 3 | 1740 1888 1980 2000 2032 1904 2096 2252 2160 2012 2036 2028
3- 13 4152 -112 700 960 3746 2352 3 | 3416 3692 3860 4012 4012 4080 3784 4204 4440 4272 4068 4060 4068
3- 14 8280 -176 1116 1920 7634 4904 3 | 6708 7256 7632 7808 8120 7976 8296 7632 8340 8764 8504 8212 8152 8196
3- 15 16524 -280 1836 26752 15466 10144 3 | 13236 14204 15072 15564 15920 16132 15968 16744 15424 16424 17344 16988 16480 16272 16356
3- 16 32948 -360 3148 53504 31194 20808 3 | 26196 28036 29680 30852 31704 32252 32256 31972 33616 31340 32364 34448 33800 32888 32592 32700
3d5 1 0 2 2 0 0 2 1 | 0
3d5 2 1 2 2 0 1 0 1 | 2 2
3d5 3 3 2 6 6 1 4 1 | 2 6 6
3d5 4 7 2 6 4 5 4 1 | 6 6 10 10
3d5 5 17 -2 10 4 11 12 1 | 22 14 14 18 14
3d5 6 37 -10 18 23 23 28 18 | 38 38 26 34 34 30
3d5 7 67 -6 38 46 45 44 13 | 54 74 74 62 62 62 54
3d5 8 131 -6 58 11 99 84 107 | 126 126 142 134 122 122 118 122
3d5 9 259 -6 78 197 217 92 276 | 246 250 258 274 270 238 238 250 262
3d5 10 521 -18 126 703 449 180 1017 | 510 498 522 518 570 542 458 494 506 530
3d5 11 1039 -30 170 875 939 388 13 | 1026 1006 994 1082 1038 1134 1114 958 1010 1018 1018
3d5 12 2081 -66 258 1973 1919 580 13 | 2018 2026 2014 2038 2194 2042 2258 2166 1942 2058 2030 2030
3d5 13 4127 -62 442 5285 3875 1524 13 | 4146 4034 4098 4074 4046 4414 4038 4446 4254 3918 4142 4066 4038
3d5 14 8205 -26 630 64 7877 2932 13 | 8146 8246 8106 8270 8214 8034 8746 8054 8818 8370 7906 8250 8126 8138
3d5 15 16377 14 1066 29242 15851 5820 13 | 16274 16326 16534 16198 16534 16598 16018 17330 15942 17602 16366 16030 16454 16322 16370
3d5 16 32799 -62 2098 58485 31719 12212 13 | 32974 32686 32782 33126 32394 33102 33374 32238 34318 31526 35090 32018 32446 32826 32742 32770
5+ 1 1 0 2 1 0 2 1 | 2
5+ 2 1 2 2 0 1 0 1 | 2 2
5+ 3 3 2 6 4 1 4 1 | 2 2 6
5+ 4 5 6 6 0 5 4 1 | 6 6 6 10
5+ 5 15 2 10 1 11 12 3 | 14 14 18 14 22
5+ 6 29 6 22 15 21 28 34 | 30 34 34 38 26 34
5+ 7 61 6 26 31 51 52 106 | 78 66 66 66 70 58 70
5+ 8 125 6 50 168 103 68 35 | 142 134 122 118 150 126 126 134
5+ 9 275 -38 74 307 219 92 164 | 274 278 246 238 254 290 250 250 262
5+ 10 519 -14 122 615 451 148 892 | 578 522 514 514 498 482 582 490 502 474
5+ 11 1011 26 154 1991 947 228 128 | 1094 1114 1046 994 990 1010 962 1138 1006 1030 1010
5+ 12 2029 38 242 295 1927 412 832 | 2206 2102 2194 2122 2002 2058 2054 1870 2202 2014 2030 2074
5+ 13 4093 6 398 6862 3897 700 1280 | 4326 4242 4122 4338 4142 4074 4086 4210 3822 4338 4146 4054 4134
5+ 14 8179 26 634 7647 7875 1188 4608 | 8558 8498 8258 8174 8606 8338 8226 8282 8698 7654 8250 8286 8122 8198
5+ 15 16335 98 814 879 15977 2452 512 | 16990 16738 16806 16342 16314 16938 16686 16538 16538 17610 15334 16042 16490 16302 16410
5+ 16 32723 90 1346 26310 32095 4332 3 | 33662 33950 33078 33214 32582 32562 33494 33486 33322 33214 34890 30762 31262 32786 32654 32866
CF 1 1 0 2 1 0 2 1 | 2
CF 2 3 -2 2 0 1 0 1 | 2 2
CF 3 6 -4 4 0 2 8 5 | 4 4 4
CF 4 12 -8 8 0 4 8 1 | 4 8 8 8
CF 5 20 -8 12 16 10 16 12 | 12 12 12 16 16
CF 6 38 -12 20 4 22 32 1 | 16 24 28 20 32 32
CF 7 72 -16 32 8 48 72 1 | 28 40 56 60 40 64 64
CF 8 140 -24 64 64 96 144 1 | 56 68 100 120 128 88 128 128
CF 9 264 -16 112 128 200 296 1 | 108 124 176 228 248 272 192 256 256
CF 10 508 8 208 336 408 656 1 | 184 232 316 404 480 504 568 400 512 512
CF 11 1016 16 392 1792 828 1352 1 | 348 416 568 760 832 968 1016 1160 800 1024 1024
CF 12 2044 8 696 256 1700 2800 1 | 648 764 1028 1360 1712 1620 1928 2040 2320 1568 2048 2048
CF 13 4072 48 1360 32 3416 5704 1 | 1244 1412 1888 2464 3120 3684 3128 3848 4080 4560 3072 4096 4096
CF 14 8172 40 2376 1024 7004 11600 1 | 2392 2656 3468 4512 5704 6872 7704 6144 7696 8112 8848 6080 8192 8192
CF 15 16368 32 4736 16576 14016 23672 1 | 4548 5048 6424 8256 10420 12780 14656 15896 12288 15328 16016 17040 12160 16384 16384
CF 16 32760 16 8544 16704 28496 47808 1 | 8864 9596 12052 15216 19136 23296 27760 30536 32768 24728 30256 31440 32768 24448 32768 32768
~~~~

[P][C] The C11 butterfly replaces \((x,y)\) by \((x+y,x-y)\) one digit at a time, precisely multiplying by the character matrix. The second pass on squared entries gives the autocorrelation times \(N\). Intermediate magnitudes there are bounded by \(N^2\) by Parseval. The direct state iteration and a second direct check of both maximizers use signed 64-bit integers, with even the crude state bound \(6^{16}(2^{17}+5)<2^{63}\). The transforms and state generation take \(O(k2^k)\) operations per row, with \(O(2^k)\) working space.

## 170.3 · Exact cycle-code distance tests

[P] For a word of length \(S\ge1\), weight \(K\), positions \(i_1<\cdots<i_K\), let
\[
 Q(w)=\sum_{j=1}^K q^{K-j}2^{i_j},\qquad D=2^S-q^K,\qquad
 \mathcal C_{S,K,m}^{(q)}=\{w:|w|=K,\ Q(w)=0\bmod m\}.
\]
Use odd \(q\ge3\), \(m\ge1\) coprime to \(2q\), with modulus 1 allowed explicitly for degenerate denominators. Write \(d_{\min}=\infty\) for size below two. The affine composition has numerator \(q^Kx+dQ\) over \(2^S\) by induction. With \(\sigma\) the cyclic left shift,
\[
 2Q(\sigma w)=q^{w_0} Q(w)+Dw_0.
\]
Thus \(x=dQ/D\) is integral exactly for modulus \(m_d=|D|/\gcd(|D|,|d|)\), and then all rotations give integers. Reducing \(Dx=dQ\) modulo 2 shows the correct first parity and the identity gives the next state. This proves sufficiency, including repeated words. For \(K>0\) positivity additionally requires \(dD>0\). In particular a full-denominator code can encode negative starts.

**General exact rule.** [P] The following finite recurrence computes the full distance enumerator for arbitrary parameters with no primality assumption. Start the length-zero array at \((k,k',r,r',h)=(0,0,0,0,0)\) with mass 1. At position \(i\) for each \((b,b')\in\{0,1\}^2\) add the mass to
\[
 (k+b,k'+b',q^b r+b2^i,\ q^{b'}r'+b'2^i,\ h+|b-b'|)
\]
reducing the third and fourth entries modulo \(m\). Read the row \((K,K,0,0,h)\) at length \(S\). At \(h=0\) it is the size, otherwise twice the unordered count. The first occupied positive \(h\) gives the exact minimum. This follows by partitioning pairs according to their last two letters. For fixed \(m\) the state count per layer is at most \((S+1)^3 m^2\).

There is a sharper distance-two criterion. Take the two words \(P1u0V,P0u1V\), with common prefix length \(a\), \(r=|u|\) denoting length, \(j={\rm wt}(u)\), and \(\ell={\rm wt}(V)\). The later-minus-earlier difference is
\[
 q^\ell 2^a B(u),\qquad
 B(u)=2^{r+1}+2(q-1)Q(u)-q^j .
\]
Indeed the prefix has unchanged suffix weight and each intervening 1 gains one power of \(q\). Thus \(d_{\min}=2\) **iff** some permitted split has the first syndrome zero and \(m\mid B(u)\). Without intervening ones the second condition alone is \({\rm ord}_m(2)\mid r+1\) for \(m>1\). It does not produce the first zero. For \(q=3,S=3,K=2,m=5\), supports \(\{0,1\},\{1,2\}\) give \(5,10\), even though the order 4 exceeds the length. Conversely the table below includes \(q=3,S=8,K=3,m=5\) with minimum 4 despite room for that order. Hence no proposed order-only rule works.

**Two complementary arcs.** [P] If \(m\mid |D|\), the rotation identity shows that distance two requires
\[
 m^2\le B(u)B(v)\le
 \left(\frac{2(q-1)}{q-2}\right)^2 2^{S-K-1}q^{K-1}, \tag{4}
\]
where the rotated words are \(1u0v,0u1v\). Indeed rotation to the second disagreement exchanges the roles of the arcs, so both integers are divisible by \(m\). Moving every one as far left or right as possible bounds
\[
 \frac{q^j-2^j}{q-2}\le Q(u)\le 2^{r-j}\frac{q^j-2^j}{q-2}.
\]
It follows that \(B(u)\ge(q^{j+1}-2^{j+1})/(q-2)>0\) and \(B(u)\le[2(q-1)/(q-2)]2^{r-j}q^j\). The two arcs together have \(K-1\) ones and \(S-K-1\) zeros. This proves (4).

**All-length classification.** [P][C] In the following list a pair means \((S,K)\). For each modulus specified the list is **exactly** the set of parameters with distance two.
* \(q=3,\ m=|D|\) gives \((2,1),(3,2)\).
* \(q=3,\ m=|D|/\gcd(5,|D|)\) gives \((2,1),(3,2),(3,1),(5,3)\).
* \(q=5,\ m=|D|\) gives \((2,1),(5,2),(7,3)\).

For the ternary full denominator, every \(m>1\) thus gives distance at least four, sharply at \((4,2)\) and also \((11,7)\). For the quinary map distance two already occurs at a positive denominator 7 and at 3. In the latter case the words for 13 and 17 differ in just two positions. The proof for unbounded lengths follows. It includes an elementary large-exponent estimate to avoid reliance on a linear-forms oracle.

## 170.4 · Closing the all-length quantifier

[P] Assume \(0<K<S\), as the other slices have at most one word. By (4), with \(z=S\log2-K\log q\),
\[
 z^2\le 2\cosh z-2=\frac{D^2}{2^S q^K}
 \le\frac{400}{2^{K+1}q}. \tag{5}
\]
For \(K\ge4096\) this implies \(|z|<2^{-K/3}\). We prove impossibility for \(q=3,5\) in three ranges.

### Large range, \(K\ge2^{300}\)

[P] Suppose the displayed smallness holds. Put \(n=2^{\lfloor(\log_2 K)/6\rfloor}\), \(N=n^2,\ L=64,\ R=N/L\). Thus \(n\ge2^{50},\ n^6\le K<64n^6\) and \(0<S/K<3\). Use \(N\) nodes
\[
 x_{ij}=(Ki+Sj)/(4nK),\qquad 0\le i,j<n .
\]
They lie in \([0,1]\) and are distinct. Otherwise \(S/K=u/v\) in lowest terms with \(1\le v<n,\ 0<u<3n\). Since \(2^u\ne q^v\), integrating \(1/x\) between them gives \(|u\log2-v\log q|\ge 2^{-3n}\), impossible. Order the nodes increasingly.

Consider two square matrices in the same column order \((i,j)\), with rows \((t,r)\) ordered lexicographically for \(0\le t<L,\ 0\le r<R\):
\[
 U_{tr,ij}=x_{ij}^{r} 2^{it}q^{jt},\qquad
 V_{tr,ij}=x_{ij}^{r}\exp(y_t x_{ij}),\qquad
 y_t=4nt\log2.
\]
Here zero to exponent zero is one. We show \(U\) has nonzero determinant too small for its denominators.

**Lower bound on the model.** For increasing nonnegative \(x_i,y_j\) the determinant of \(\exp(y_j x_i)\) is at least
\(\prod_{i<j}(x_j-x_i)(y_j-y_i)/\prod_{r=0}^{N-1}r!\).
To see this, truncate the power series and expand by multilinearity, grouping distinct powers in increasing order. Each term is a product of two generalized Vandermonde determinants divided by the corresponding factorials. Each determinant is nonnegative: on distinct positive nodes it never vanishes since a combination of \(k\) distinct powers has at most \(k-1\) positive roots (divide by the lowest power, differentiate and use Rolle inductively). The sign is positive by factoring the lowest power out of each node column and sending the first node to zero, then inducting. Continuity includes zero. Keep just powers \(0,\dots,N-1\), whose ordinary Vandermonde formula follows by factoring all differences and comparing the leading coefficient. Pass to the limit.

Now coalesce groups of \(R\) row nodes at each \(y_t\) by using \(y_t+h j\) for \(0\le j<R\), dividing out all within-group differences and taking \(h\downarrow0\). Taylor expansion of each group shows the surviving rows are the successive derivatives divided by \(r!\): repeated derivative orders vanish and the least distinct orders \(0,\ldots,R-1\) contribute exactly the canceled Vandermonde. Undo these factorial divisors. Cross-group differences exceed one in the limit. The column spacings are at least \((4nK)^{-1}\ge n^{-8}\), and \(\prod r!\) for \(0\le r<N\) is at most \(N^{N^2/2}\). Thus
\[
 \det V\ge n^{-5N^2}.
\]

**Upper bound on the model.** Each row is a power series in \(x\). Separate powers \(<N/2\) and the tail. The low matrix has rank at most \(N/2\). Every low entry is at most \(e^{256n}\). The tail starts at exponential-series index at least \(N/3\) and is at most \(2n^{-N/6}\), because for \(l\ge N/3\)
\[
 (256n)^l/l!\le (768 e/n)^l\le n^{-l/2}
\]
by integrating \(\log x\) to bound the factorial. Expand by rows. At least \(N/2\) tails are necessary. The permutation expansion gives
\[
 |\det V|\le 2^N N!\,\exp(256nN)\,2^N n^{-N^2/12}<n^{-N^2/14}.
\]
For the last comparison, \(N!\le N^N\) and \(N\log4+N\log N+256nN<N^2\log n/84\) already at the stated lower bound on \(n\), by division by \(N^2\log n\).

**Transfer and contradiction.** The exponential factors differ by a ratio \(\exp(-jt z/K)\). Therefore each entry changes by at most \(128n e^{256n}2^{-K/3}\) and all entries are bounded by \(2e^{256n}\). Telescoping products in the determinant gives
\[
 |\det U-\det V|\le N!N(2e^{256n})^N128n\,2^{-K/3}<n^{-12N^2}.
\]
Indeed the positive logarithms together with \(12N^2\log n\) are below \(1000 n^4\log n < n^6\log 2/3\) for \(n\ge2^{50}\). Consequently \(0<|\det U|<n^{-N^2/16}\). But multiplying each row by \((4nK)^r\) makes the matrix integral, with total denominator at most
\((4nK)^{LR(R-1)/2}\le n^{N^2/16}\).
This contradiction proves the claim.

### Middle and finite ranges

[P][C] For \(4096\le K<2^{300}\) use the coprime \(A,B\) below. The replay verifies \(2^{300}<B\le2^{360}\) and \(|B\log_2 q-A|<2^{-302}\). Thus \(BS-KA\) is a nonzero integer and \(|S-K\log_2 q|>(1-1/4)/B\), incompatible with (5). The logarithm of \(x\) is enclosed by summing \(2u^{2i+1}/(2i+1)\) for \(0\le i<800\), \(u=(x-1)/(x+1)\), and bounding the tail by \(2u^{1601}/(1601(1-u^2))\), by integrating the geometric series. The rational approximation is merely a witness, its method of selection immaterial.

For \(1\le K<4096\), write \(r\) for the bit length of \(q^K\). For \(K\ge16\) the last bound in (5) is less than \(1/2\), forcing \(1/2<2^S/q^K<2\), hence \(S=r-1,r\). Below 16 the replay checks every \(K<S<r+10\) and the looser bound with factor 400 fails at \(r+10\) and thereafter by monotonicity of \(R+1/R-2\) on \(R>1\). It uses the factor 16 in (4) and the weaker ternary modulus allowing offset 5. Thus every possibility survives into the following printout or has already been excluded. The factor-400 form of (5) is used only to confine \(S\) to the scanned window. Inside the window the test is (4) itself, with factor 16 and the actual modulus (\(m=|D|\) for \(q=5\), \(m=|D|/\gcd(5,|D|)\) for \(q=3\)). With the factor-400 bound alone, quinary survivors would reach \(S=28\), beyond the census (`M7`).

~~~~text
q A B 3 2089720730534795844377584745069755489973429470301685313222884366028703709159435100421313736328829849481334614 1318466985549484752923741928582068607542945649833116511014809453159709758436251652197675241407637509405879707
S K D remaining (loose bound 16)
2 1 1
3 1 5
3 2 -1
4 2 7
6 2 55
4 3 -11
5 3 5
6 4 -17
8 4 175
7 5 -115
8 5 13
10 6 295
11 7 -139
12 8 -2465
19 12 -7153
q A B 5 2184817553808032288831633647450167593934327028656227317828467836916120894404046556097335575779844171470264589 940949704092373564338441019334239557102050951339890965635547413511389299173112568607383547078620532153782588
S K D remaining (loose bound 16)
2 1 -1
3 1 3
4 2 -9
5 2 7
7 3 3
9 4 -113
14 6 759
~~~~

[C] All these survivors have \(S\le20\). Certificate 170-B enumerates every full-denominator slice there, and the seven ternary survivors where the modulus can be divided by 5 are additionally enumerated at the adjusted modulus. Reading the positive distance-two counts proves exactly the three lists. No conjecture concerning the existence of other periods enters this argument.

## 170.5 · Rate comparison and the exact census

[P] Fix \(0<\epsilon<1/2\), \(\epsilon S\le K\le(1-\epsilon)S\). Uniformly for \(m>1\) coprime to \(2q\),
\[
 \left|\frac{|\mathcal C_{S,K,m}^{(q)}|}{\binom SK}-\frac1m\right|
 \le (S+1)\exp\!\left[-4\epsilon(1-\epsilon)\lfloor S/2\rfloor/m^2\right]. \tag{6}
\]
To prove this, first use independent Bernoulli bits of parameter \(K/S\). Partition into disjoint consecutive pairs and condition on their weights and any leftover bit. Each mixed pair has a fair orientation. In \(Q\) its change is \(2^{2i}q^\ell\) for pair \(i\) with \(\ell\) later ones, a unit independent of other orientations. For any nontrivial additive character the conditional magnitude is at most \((\cos(\pi/m))^J\) for \(J\) mixed pairs, by taking the modulus of the two-term average. Since \(1-\cos(\pi/m)\ge2/m^2\) and each pair is mixed with probability at least \(2\epsilon(1-\epsilon)\), averaging gives the exponential bound. The total weight event is determined by the conditioning and has probability at least \(1/(S+1)\) since \(K\) is a mode by the binomial ratio. Apply character orthogonality to test residue zero. This proves (6) for composite moduli too.

In particular the requested asymptotic holds at fixed primes and even for \(m^2\log S=o(S)\). At **fixed** \(m\) the minimum is eventually exactly two: prescribe the initial \(1\,0^{L}\) or \(0^{L}1\), \(L={\rm ord}_m(2)\). Their prefix contributions agree modulo \(m\) and the remaining suffix needs just one prescribed residue. The proof of (6) works for every residue, and the remaining density stays interior. No uniform large-prime asymptotic is possible. Even with \(K=\lfloor S/2\rfloor\), choose a prime greater than every \(Q\) (a prime divisor of a sufficiently large factorial plus one suffices). The code is empty while the proposed equivalent is positive.

**Benchmarks.** [P] Write \(v=\binom SK\), \(b_j=\sum_{i=0}^j\binom Ki\binom{S-K}i\). For a constant-weight code of distance at least \(2r\), \(1\le r\le\min(K,S-K)\), its size is at most
\[
 \min\left(2^{S-2r+1},\
 \frac{\binom S{K-r+1}}{\binom K{r-1}},\
 \frac{\binom S{S-K-r+1}}{\binom{S-K}{r-1}},\
 \frac{v}{b_{\lfloor(r-1)/2\rfloor}}\right).
\]
Puncturing \(2r-1\) bits is injective (Singleton). No two supports share a \((K-r+1)\)-subset, and complements give the second Johnson incidence bound. Swapping \(i\) occupied and vacant positions counts the Johnson ball. Balls of radius \(\lfloor(r-1)/2\rfloor\) are disjoint. A greedy maximal packing covers by balls of radius \(r-1\), giving the Gilbert–Varshamov existence bound \(v/b_{r-1}\) for the **best unrestricted** constant-weight code, without imposing a syndrome. For fixed \(r\) and \(K/S\to\alpha\in(0,1)\) these constant-weight bounds have rate \(H_2(\alpha)\) in bits per position: the ball factors are polynomial and \(2^{S H_2(K/S)}/(S+1)\le v\le2^{S H_2(K/S)}\) by the same mode estimate, where \(H_2(p)=-p\log_2p-(1-p)\log_2(1-p)\). The fixed-modulus slice has that very rate and eventual distance two. No rate conclusion of (6) at the exponentially sized full denominator follows.

**Certificate 170-B.** [C] All lengths 1 through 20 and all weights for both multipliers. In the first block absent rows mean zero words. Each following number after the bar is a positive Hamming distance and the count of unordered distinct pairs. The diagonal ordered count is the size, and off-diagonal ordered counts are twice those printed. The second block includes the full and adjusted p187 cases, m17, the common q13/q17 slice, two order tests, and the adjusted small cases. It appends every accepted mask. In particular the offset-5 case at \((27,17)\) has **zero** full-modulus words but **54** adjusted words with minimum six.

~~~~text
q S K m size | distance:unordered-count (empty slices omitted, K=0 included)
3 1 0 1 1 |
3 1 1 1 1 |
3 2 0 3 1 |
3 2 1 1 2 | 2:1
3 2 2 5 1 |
3 3 0 7 1 |
3 3 2 1 3 | 2:3
3 3 3 19 1 |
3 4 0 15 1 |
3 4 2 7 2 | 4:1
3 4 4 65 1 |
3 5 0 31 1 |
3 5 5 211 1 |
3 6 0 63 1 |
3 6 3 37 2 | 6:1
3 6 4 17 3 | 4:3
3 6 6 665 1 |
3 7 0 127 1 |
3 7 7 2059 1 |
3 8 0 255 1 |
3 8 4 175 2 | 8:1
3 8 8 6305 1 |
3 9 0 511 1 |
3 9 6 217 3 | 6:3
3 9 9 19171 1 |
3 10 0 1023 1 |
3 10 5 781 2 | 10:1
3 10 10 58025 1 |
3 11 0 2047 1 |
3 11 7 139 11 | 4:22 6:22 8:11
3 11 11 175099 1 |
3 12 0 4095 1 |
3 12 6 3367 2 | 12:1
3 12 8 2465 3 | 8:3
3 12 12 527345 1 |
3 13 0 8191 1 |
3 13 13 1586131 1 |
3 14 0 16383 1 |
3 14 7 14197 2 | 14:1
3 14 14 4766585 1 |
3 15 0 32767 1 |
3 15 10 26281 3 | 10:3
3 15 15 14316139 1 |
3 16 0 65535 1 |
3 16 8 58975 2 | 16:1
3 16 16 42981185 1 |
3 17 0 131071 1 |
3 17 17 129009091 1 |
3 18 0 262143 1 |
3 18 9 242461 2 | 18:1
3 18 12 269297 3 | 12:3
3 18 18 387158345 1 |
3 19 0 524287 1 |
3 19 19 1161737179 1 |
3 20 0 1048575 1 |
3 20 10 989527 2 | 20:1
3 20 20 3485735825 1 |
5 1 0 1 1 |
5 2 0 3 1 |
5 2 1 1 2 | 2:1
5 3 0 7 1 |
5 4 0 15 1 |
5 4 2 9 2 | 4:1
5 5 0 31 1 |
5 5 2 7 5 | 2:5 4:5
5 6 0 63 1 |
5 6 3 61 2 | 6:1
5 7 0 127 1 |
5 7 3 3 14 | 2:28 4:49 6:14
5 8 0 255 1 |
5 8 4 369 2 | 8:1
5 9 0 511 1 |
5 10 0 1023 1 |
5 10 4 399 5 | 4:5 8:5
5 10 5 2101 2 | 10:1
5 11 0 2047 1 |
5 12 0 4095 1 |
5 12 6 11529 2 | 12:1
5 13 0 8191 1 |
5 14 0 16383 1 |
5 14 6 759 14 | 4:28 8:49 12:14
5 14 7 61741 2 | 14:1
5 15 0 32767 1 |
5 15 6 17143 5 | 6:5 12:5
5 16 0 65535 1 |
5 16 8 325089 2 | 16:1
5 17 0 131071 1 |
5 18 0 262143 1 |
5 18 9 1690981 2 | 18:1
5 19 0 524287 1 |
5 20 0 1048575 1 |
5 20 8 657951 5 | 8:5 16:5
5 20 10 8717049 2 | 20:1
named cases and auxiliary examples | masks appended
3 11 7 139 11 | 4:22 6:22 8:11 | 1912 956 1934 478 1777 1821 1507 1595 967 1143 239
3 27 17 5077565 0 | |
3 27 17 1015513 54 | 6:27 10:243 12:513 14:432 16:162 18:54 | 128302064 92076760 64151032 96202996 46038380 131515772 32075516 99871586 116376530 131050890 48101498 113605882 125705878 103540694 23019190 132245870 79134238 95510334 65757886 16037758 122386401 49935793 58188265 128813817 65525445 98535333 127884053 92994037 117194029 72863661 130274013 24050749 56802941 110555075 123409907 62852939 121550379 51770347 100170331 11509595 126330299 86892423 112602087 108883031 66122935 118442871 39567119 90986447 83548335 102668015 47755167 32878943 71118303 8018879
5 7 3 3 14 | 2:28 4:49 6:14 | 112 56 100 76 28 50 38 14 97 73 25 67 19 7
3 8 3 5 6 | 4:12 6:3 | 164 82 138 145 41 69
3 8 3 7 6 | 2:4 4:6 6:5 | 200 100 50 193 137 25
3 3 1 1 3 | 2:3 | 4 2 1
3 6 2 11 3 | 4:3 | 36 18 9
3 5 3 1 10 | 2:30 4:15 | 28 26 22 14 25 21 13 19 11 7
3 8 4 35 2 | 8:1 | 170 85
3 7 5 23 0 | |
3 10 6 59 10 | 4:30 8:15 | 924 858 726 462 825 693 429 627 363 231
3 12 8 493 3 | 8:3 | 3510 2925 1755
~~~~

[P][C] The C11 recursion branches over both letters and prunes a requested weight only when unattainable. Its update is precisely the single-word recurrence of §170.3. It compares every accepted pair by XOR population count and checks the total. The largest required power is bounded by \(\max(5^{20},3^{27})\), and the extreme-support estimate above bounds \(Q\) by the same quantity. The storage limit is checked on every insertion. The masks use fewer than 28 bits. The named controls appear in the Gate 0 table with their actual integer numerators.

## 170.6 · Binary graph codes, exceptional cycles and stopping sets

[P] For an undirected graph on \(v\) vertices with \(n\) edge coordinates and \(c\) components, let \(H\) be the binary vertex-edge incidence matrix (a loop has zero column). The cycle code is \(\ker H\) and the cut code its row span. Their dimensions are \(n-v+c\) and \(v-c\), since a relation on rows is precisely a vertex labeling constant on each component. A nonempty even subgraph contains a cycle: walk unused edges until a vertex repeats, possible by even degree. Conversely each cycle has zero boundary. Hence the first distance is the girth, counting loops and parallel pairs when present. The second is the least positive cut size since row sums are exactly cut vectors. The zero code has infinite minimum.

For Tanner checks take all incidence rows for the cycle code, and one fundamental cycle per nontree edge of a spanning forest for the cut code. Each nontree edge and its tree path form an even subgraph, including the empty path for a loop. They are independent by the private nontree coordinates and span by dimension. A stopping set is a nonempty set of columns with no row meeting it exactly once. A zero column is precisely a singleton stop, and in its absence a pair stops exactly for equal columns. For simple incidence matrices a triple stopping set must form a triangle, since each used vertex must have degree at least two. Therefore **all** minimum stopping sets in the cases below are minimum codeword supports and conversely. This claim uses the specified checks and distances, without asserting basis invariance of arbitrary larger stopping sets.

### Path augmented by shortcut edges

[P] To remove any convention ambiguity use \(G_N^+\) on \([1,N]\) with consecutive edges and \(\{x,T_{3,1}x\}\) when both ends are present, ignoring loops and merging repeats. Let \(G_{N,l}\) be the induced graph on \([l,N]\) for \(l=1,2\). This convention is consistent with the triangle at \(N=4\) and the leaf at 1. For \(N\ge4\) put
\[
 n_l=N-l+\lfloor N/2\rfloor-1+\lfloor (N+1)/3\rfloor-1,\qquad v_l=N-l+1.
\]
The codes are
\[
 [n_l,n_l-v_l+1,3],\qquad [n_l,v_l-1,\delta_l],
\quad
 \delta_1=1,\quad
 \delta_2=\begin{cases}1&N\ {\rm odd},\ N\not\equiv2\bmod3,\\2&\text{otherwise}.\end{cases}
\]
Indeed the additional chords are \((a,2a)\) for \(a\ge2\) and \((2b+1,3b+2)\) for \(b\ge1\) within range. These give the count and the triangle \(2,3,4\). A chord cannot be a bridge. Every consecutive gap from 2 through \(2\lfloor N/2\rfloor-1\) is crossed by a doubling chord, since the integer gap intervals \([a,2a-1]\) cover without holes. When \(N\) is odd the last gap is crossed only for \(N=3b+2\). Thus there are exactly \(\mathbf1_{l=1}+\mathbf1_{N\ {\rm odd},\,N\not\equiv2\bmod3}\) bridges. If none, the cut at 2 has size two.

The exact triangles, subject to inclusion, are \(234,345,356,458\) (digits are vertices). Two path edges require a length-two chord. With one path edge the two chords must have common smallest or largest vertex. Their other endpoints differ by one only for \(x=3\) at the bottom (\(2x-(3x+1)/2=1\)) or \(y=8\) at the top (\((2y-1)/3-y/2=1\)). Three increasing chords cannot form a triangle since two factors at least \(3/2\) exceed the single-edge factor bound 2 in product. For any bridge-free instance the number of minimum cuts is exactly \(\sum_s\binom{m_s}2\), where each chord contributes a singleton signature and each path gap the set of chords crossing it, with \(m_s\) the multiplicity of signature \(s\). These are precisely the fundamental-cycle columns.

### Finite affine action

[P] Let \(S_p\) have vertices \(\mathbb F_p\), one undirected edge for each labeled arrow of \(A(x)=x/2,\ B(x)=(qx+d)/2\) at every vertex. Assume \(p\nmid2qd\). The natural four-valent permutation graph counts each loop twice in degree and once as an edge. It is connected since \(AB\) and \(BA\) differ by a nonzero translation, so their quotient generates all translations. For fixed odd \(q\ge3\) and all sufficiently large primes the exact answers are as follows.

* **Arrow multigraph.** The cycle code is \([2p,p+1,1]\) and the cut code \([2p,p-1,2]\). There are two minimum words in each.
* **Delete loops only.** The cycle code is \([2p-2,p-1,2]\) and the cut code \([2p-2,p-1,2]\). There are two minimum words in each.
* **Simple graph.** The cycle code is \([2p-4,p-3,3]\) and the cut code \([2p-4,p-1,2]\). There are four minimum cycle words and two minimum cuts.

Here “sufficiently large” can be implemented by requiring the two slopes to have orders above three and retaining all distinct rational incidences in the finite lists below under reduction. Explicitly discard primes dividing denominators or nonzero numerators of differences among the listed vertices, after scaling \(d\) to 1, and primes killing any nonzero slope-order test of degrees 1 through 3. These exclusions are finite. At smaller primes the incidence and signature formulas above remain exact.

**Explicit exclusions in the certified range (`E5`).** [C] The cut-code statements hold at **every** prime \(11\le p\le149\) for \(q=3,5\) in all three conventions. The simple-graph multiplicity 4 does not hold at every prime. The exceptions observed in this range are:
- \(q=3\): \(p=11,13,19\), with 3, 3, 8 minimum cycle words.
- \(q=5\): \(p=11,13,17,19,23\), with 3, 6, 2, 3, 3 minimum cycle words.

At \(p=19\), \(q=3\) and at \(p=13\), \(q=5\) the slope \(q/2\) has order 3, so \(B^3=\mathrm{id}\) and every \(B\)-orbit is a triangle. Take as listed vertices the two fixed points, the two shared-edge vertices and their images, and the twelve triangle vertices. Then the rule above excludes, within \([11,149]\):
- \(q=3\): \(\{11,13,17,19,23,29,31,37,43,53\}\).
- \(q=5\): \(\{11,13,17,19,23,29,31,41,47,59,61,67,89,103,109,113\}\).

Every observed exception lies in these sets, and every non-excluded prime gives exactly \([2p,p+1,1]/[2p,p-1,2]\), \([2p-2,p-1,2]/[2p-2,p-1,2]\) and \([2p-4,p-3,3]/[2p-4,p-1,2]\) with multiplicities 2, 2, 4 and 2, 2, 2.

**Proof.** Scale by \(d^{-1}\). Each permutation has a unique fixed point, 0 or \(1/(2-q)\). Away from them neither has two-cycles. Shared unoriented edges arise from \(Ax=Bx\) at \(x=-1/(q-1)\), or \(B(Ax)=x\) at \(x=1/(4-q)\). The first has agreeing orientations and the second opposite ones. They are distinct since otherwise a permutation would have a two-cycle or both would fix the same point. This proves all lengths and the first two girths.

Every nonloop edge lies on a permutation cycle of length at least three, even after simplification. Thus there are no bridges. At each fixed point the two remaining incident edges give a cut of size two. To count them, each permutation crosses any cut evenly with balanced orientations. A simple cut of size two used by both permutations would have to consist of the two shared edges, impossible by their opposite orientation patterns. Hence a size-two cut in any convention is preserved setwise on each side by one permutation, while the other takes one vertex out and one in.

Center coordinates at the fixed point of the preserving permutation. A side \(E\) of size \(m\) is invariant under a scalar of order above three, so \(\sum_{x\in E}x^j=0\) in the field for \(j=1,2,3\) by multiplication by that scalar. The other permutation is \(x\mapsto cx+a\) with \(a\ne0\). If \(u\) is added and \(v\) removed then \(u^j-v^j=ma^j\) for the same three powers by expansion. Since \(0<m<p\), division gives \(u+v=a\) and \(u^2+uv+v^2=a^2\), whence \(uv=0,\ m=\pm1\bmod p\). The singleton side is a fixed point, as claimed.

Finally a simple triangle must use two edges of one permutation and one of the other. Orient the two consecutive equal-color edges forwards (reversing the cycle if needed). The third closes either forward or backward. Over the rationals the \(AA\) cases have vertices \(x,x/2,x/4\) with \(x=4/(8-q)\) or \(-2/(2q-1)\). The \(BB\) cases have
\[
 \left(x,\frac{q+4}{q+2}x,2x\right),\quad x=\frac{q+2}{8-q^2},
 \qquad
 \left(x,\frac{q+1}{q+2}x,x/2\right),\quad x=\frac{q+2}{2-q^2}.
\]
These follow by solving \(B(A^2x)=x\), \(B(x)=A^2x\), \(A(B^2x)=x\), or \(A(x)=B^2x\). Each equation is linear with unique solution at the allowed primes (exclude the displayed denominators). The two \(AA\) starting values are different, the \(BB\) absolute ranges are disjoint, and their largest-to-smallest magnitude ratios are 2 versus 4 for \(AA\). Thus the four triples remain distinct after the specified reduction. This proves the simple girth and count. The group girths of Test 191 constrain words that act identically. A finite Schreier cycle requires only a fixed **point** of the word.

**Certificate 170-C.** [C] The first columns are vertex and edge counts. Each remaining triple is dimension, distance, number of minimum supports, first cycle and then cut. The replay tests every \(4\le N\le128\) on both domains and every prime from 11 through 149 for \(q=3,5\) in all three graph conventions, printing selected rows. The last seven rows use the same path construction with the indicated maps and CF binary labels. The checker builds fundamental cycles by breadth-first paths, checks their zero boundaries and counts zero columns, equal pairs, or zero-sum triples as appropriate. In the distance-three case each triple is counted by its three pairs and the count divided by three.

~~~~text
vertices n kcyc dcyc count kcut dcut count
G lo 1
4 4 1 3 1 3 1 1
5 6 2 3 2 4 1 1
6 8 3 3 3 5 1 1
7 9 3 3 3 6 1 2
8 12 5 3 4 7 1 1
10 15 6 3 4 9 1 1
11 17 7 3 4 10 1 1
16 26 11 3 4 15 1 1
32 56 25 3 4 31 1 1
64 114 51 3 4 63 1 1
100 180 81 3 4 99 1 1
128 232 105 3 4 127 1 1
G lo 2
3 3 1 3 1 2 2 3
4 5 2 3 2 3 2 2
5 7 3 3 3 4 2 2
6 8 3 3 3 5 1 1
7 11 5 3 4 6 2 2
9 14 6 3 4 8 2 5
10 16 7 3 4 9 2 3
15 25 11 3 4 14 2 5
31 55 25 3 4 30 2 4
63 113 51 3 4 62 2 11
99 179 81 3 4 98 2 15
127 231 105 3 4 126 2 15
Schreier q 3 multigraph / loop-deleted / simple
11 22 12 1 2 10 2 2
11 20 10 2 2 10 2 2
11 18 8 3 3 10 2 2
13 26 14 1 2 12 2 2
13 24 12 2 2 12 2 2
13 22 10 3 3 12 2 2
17 34 18 1 2 16 2 2
17 32 16 2 2 16 2 2
17 30 14 3 4 16 2 2
19 38 20 1 2 18 2 2
19 36 18 2 2 18 2 2
19 34 16 3 8 18 2 2
23 46 24 1 2 22 2 2
23 44 22 2 2 22 2 2
23 42 20 3 4 22 2 2
29 58 30 1 2 28 2 2
29 56 28 2 2 28 2 2
29 54 26 3 4 28 2 2
31 62 32 1 2 30 2 2
31 60 30 2 2 30 2 2
31 58 28 3 4 30 2 2
101 202 102 1 2 100 2 2
101 200 100 2 2 100 2 2
101 198 98 3 4 100 2 2
149 298 150 1 2 148 2 2
149 296 148 2 2 148 2 2
149 294 146 3 4 148 2 2
Schreier q 5 multigraph / loop-deleted / simple
11 22 12 1 2 10 2 2
11 20 10 2 2 10 2 2
11 18 8 3 3 10 2 2
13 26 14 1 2 12 2 2
13 24 12 2 2 12 2 2
13 22 10 3 6 12 2 2
17 34 18 1 2 16 2 2
17 32 16 2 2 16 2 2
17 30 14 3 2 16 2 2
19 38 20 1 2 18 2 2
19 36 18 2 2 18 2 2
19 34 16 3 3 18 2 2
23 46 24 1 2 22 2 2
23 44 22 2 2 22 2 2
23 42 20 3 3 22 2 2
29 58 30 1 2 28 2 2
29 56 28 2 2 28 2 2
29 54 26 3 4 28 2 2
31 62 32 1 2 30 2 2
31 60 30 2 2 30 2 2
31 58 28 3 4 30 2 2
101 202 102 1 2 100 2 2
101 200 100 2 2 100 2 2
101 198 98 3 4 100 2 2
149 298 150 1 2 148 2 2
149 296 148 2 2 148 2 2
149 294 146 3 4 148 2 2
path+shortcut N=128 in order 3+,3-,3d5,5+,CF,two edits,ray
128 232 105 3 4 127 1 1
128 231 104 3 3 127 1 1
128 231 104 3 5 127 2 16
128 216 89 3 3 127 2 27
128 252 125 3 10 127 1 1
128 232 105 3 5 127 1 1
128 232 105 3 4 127 1 1
~~~~

## Theorem M · Adversarial audit and interpretation

[R: docs/STATUS.md §1, Tests 53–54, 59, 64, 82, 93, 116–117, 133, 153 and 170–193] The following is an operational audit against the named barrier families in the permitted status text. It does not assume a formal theorem beyond that text. The references locate the historical labels. Each verdict concerns the precise proposed implication in this dossier.

* **F0 · General computation.** [P] A finite orbit algorithm guarantees the computed prefix only. Both the rule on a single computable ray and the terminating excursion of any finite length starting at a power of two admit finite simulation. Neither an algorithm nor bounded verification supplies an all-start bound.
* **F1 · Sign and unit symmetry.** [P] Reflection conjugates the two ternary signs on integers and gives the exact bias pairing. Moduli and syndrome calculations for \(d=\pm1\) coincide. The real multiplier distinguishes positive-cycle signs but still attracts the offset-5 cycles.
* **F2 · Thin edits.** [P] The two-site four-cycle and sparse escaping ray retain normalized spectral decay and admit the same zero-jet construction. An assertion based only on these properties fails on both.
* **F3 · Bounded-offset steering.** [P] Both edited families use only \(1,7\). The divisibility test with a common \(d\) breaks specifically at factoring \(d\) out of the affine numerator. That distinction survives, but the resulting single constant-offset condition still permits the other integer controls.
* **F4 · Average versus distinguished input.** [P] Uniformity over masks is stronger than one plot statistic. The exceptional-input bound of §170.2 proves it still cannot detect a single such ray. No claim about a full-density basin is used.
* **F5a · Rational or local closure.** [P] Every positive-weight word gives the rational return \(dQ/D\). One rotation or proper congruence need not ensure integrality. For instance at \(q=3,S=3,K=2\) every word has full modulus 1 yet the target returns are negative. For a proper nontrivial example \(q=3,S=6,K=2,w=110000\) has \(D=55,Q=5\), so the modulus 5 succeeds and the target start is \(1/11\).
* **F5b · Growing rank.** [P] The all-length determinant handles two almost-equal powers with an exponential margin forced by two disagreements. More disagreements change the weight of intervening terms in different directions. The two-arc divisibility argument no longer gives (4). No bounded-rank reduction of the general numerator is assumed.
* **F6 · Circularity.** [P] Solving the full positive integral return problem merely by imposing membership in the full code would restate the cycle test. The classification rules out a specific pair geometry, leaving solitary necklaces and widely separated rotations.
* **F7 · Square-root barrier.** [P] Parseval gives the absolute lower bound at Gate 0. The actual cancellation addresses linear approximations, while the mass of an individual word is far smaller.
* **F8 · Drift and capacity.** [P] The mean logarithmic slope of an equiprobable branch is \(\frac12\log q-\log2\), opposite in sign for 3 and 5. Both obey the Walsh theorem. No assertion of an escaping integer orbit for the unmodified quinary map is needed.
* **F9 · Lifts.** [P] Solving the triangular bit equations produces any finite parity prefix, including all ones. For the target the all-ones prefix comes from \(2^k-1\) (iterate \(x+1\mapsto3(x+1)/2\) on this branch). The limiting residue is \(-1\), outside the positive domain. Compatibility of finite lifts does not fix a positive start.
* **F10 · Switching.** [P] Coarse code parameters do not identify the map. At \(N=128\) the two-edit graph has the target's dimensions and distances but a different triangle count (5 versus 4). The single-ray row at \(N=128\) is **not** evidence of switching (`E4`): the only ray site up to 128 is 101, whose image 155 lies outside the window. That graph is therefore the target graph edge for edge. The two first differ at \(N=152\). The Walsh conclusion is stable under either edit. We do not assert equality of all inverse-tree counts. [R: Test 93 in docs/STATUS.md §1] The stronger switchable-family test concerns those additional counts.
* **F11-NF · Change of number field.** [P] Complex interpolation and binary incidence alone use no arithmetic obstruction from the real positive integers. The integral denominator and the order of the positive real line are used explicitly at the sign test. No transfer from a norm, a residue-field action or a complex orbit to positivity is available here.
* **F12-GGT · Group geometry.** [P] The explicit triangle list separates fixed points of individual affine words from relations in the group. Scalar conjugation even erases nonzero offsets in the finite action. Large group girth cannot supply the proposed code distance.
* **F-REC · Coupled records.** [P] The high-section argument uses one common random prefix and allows its translation to depend on its slope. It does not multiply probabilities across maps. In fact the first parity bit is identical across all five on the same input, so even two complete records cannot have independent product law.
* **F-LOC · Local views.** [P] For fixed radius, changing \(O(\log N)\) edges in a bounded-degree graph changes neighborhoods of \(O_r(\log N)\) roots by the elementary ball bound. This applies to the target path graph and these edits since each of the two odd offsets has at most one odd parent per target. Yet minimum distance can be set by a single loop or bridge. Neither typical local statistics nor these few exceptional supports certify a global basin.

**Final control verdict.** [P][C] The true integer offset matters to the admissible modulus and to actual starts. Carries matter to the avalanche limit. Superattraction and normalized Walsh cancellation survive the ternary minus cycles, the offset-5 cycles, the quinary cycles and the separately encoded CF cycles. The sparse ray escapes and the two-edit map cycles even though both retain these coarse properties. At the integer floor, including \(2^{71}\), the results force **no increase** in a minimum-start bound. The positive output is a collection of separation and classification theorems. [H] The frozen conjecture and the missing pointwise implications remain open.

## Reproduction

[C] The Stage-1 verification bundle contains `replay.sh`, a SHA-256 manifest, the drivers `verify.py` and `assemble.py`, one C11 program (`census.c`, Walsh transforms and code census), four Python programs (`gate.py`, `real.py`, `gap.py`, `graphs.py`), the manuscript template `paper.in` and the six transcripts `gate.out`, `real.out`, `walsh.out`, `gap.out`, `codes.out` and `graphs.out`. Run it from the bundle directory under a 240 MB address-space cap and a 12 s timeout:

~~~~sh
(ulimit -v 240000 && timeout 12s ./replay.sh)
~~~~

The only repository input is the frozen [`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. The runner uses the Python 3 standard library and a C11 compiler, with scratch space inside the bundle. It checks the SHA-256 of the inputs, all six regenerated transcripts and the Stage-1 manuscript against the manifest. It also verifies byte-for-byte substitution of each transcript into the manuscript template. Every fenced table in this dossier is byte-identical to those transcripts. The script certifies the finite claims, and the arguments marked [P] are mathematical proofs for inspection.

**Relocation (`E6`).** The six jobs relocate byte-identically. The Stage-1 driver and runner, however, pin the bundle, statement and manuscript to absolute scratch locations. A relocated copy therefore verifies the original location rather than itself: a tampered relocated copy still reported PASS. Before archiving, derive the bundle root from the script location and the statement path from the repository root, or run the jobs individually as the Stage-2 referee did.

## Referee Certification Record (Wave 147)

**Verdict.** `STAGE-2 CERTIFIED WITH ERRATA`: 0 fatal errors, 6 errata (`E1–E6`) absorbed, 9 minor notes (`M1–M9`).

**Replay and integrity.**
- **Digests.** All 17 Stage-1 SHA-256 digests verify: the frozen statement, 9 inputs, 6 transcripts and the manuscript. The frozen [`Collatz/Statement.lean`](../../Collatz/Statement.lean) digest is confirmed independently, and its unaccelerated map matches the Gate 0 encoding.
- **Bounded replay.** Under `ulimit -v 240000` and `timeout 12s` the full replay exits 0 in 3.6 s with `PASS 6/6`.
- **Per-job replay.** Each of the six jobs, compiled with `-std=c11 -pedantic -O3 -Wall -Wextra -Werror` where applicable, reproduces its pinned transcript byte for byte from a relocated copy under the same caps. Each takes at most 1.1 s and 12.3 MB.
- **Relocation of the runner fails** (`E6`).

**Independent recomputation.** All referee code was written from the mathematical definitions, without reusing Stage-1 programs. Every job ran under the same caps; the longest took 7.4 s. Across 13 check families there are **about 57,700 exact or interval-certified assertions, with 0 discrepancies.**
- **Certificate 170-A.** Fresh C reproduces all 81 rows byte for byte (1,328 values). It uses its own transform, and computes every autocorrelation directly in \(O(4^k)\) for \(k\le12\) (40,950 values) as well as by Wiener–Khinchin, cross-checked. Parseval and the weight identity are asserted on every row.
- **Avalanche derivation.** The exact finite conditional identity behind the fixed-offset limit reproduces **all 613** flip numerators with \(i+h\le16\) on all five maps. This uses \(1-2A_{i,i+h}=\mathbb E_a\mathbb E_{y\equiv t_a}H_h(y)H_h(y+q^{K_i(a)})\) for the integer maps, and the XOR version for CF. The CF closed form \(1-2A_{i,i+3}=\Pr(\mathrm{Bin}(i,\tfrac12)\equiv2\bmod4)\) is confirmed.
- **Gate-0 controls.** Checked: all six cycle rows, the CF cycles, both edit controls, the CF \(h=3\) correlations and the four affected-input rows (18 checks).
- **Certificate 170-B.** A Gosper-enumeration census with exact 128-bit \(Q\) reproduces:
  - all 93 full-denominator slices with \(S\le20\);
  - all 13 named slices, including mask sets;
  - the offset-5 slice \((27,17)\): 0 versus 54 words, minimum 6.

  Distance-two slices were also enumerated for **every** \(S\le20\) at all three moduli, and they are exactly the three lists of §170.3.
- **§170.4.**
  - **Witnesses.** Own rigorous logarithms at \(2^{-1400}\), using a different atanh decomposition, confirm both 300-bit witnesses: \(|B\log_2q-A|<2^{-364}\) and \(<2^{-361}\).
  - **Finite range.** An exact scan of all \(K<4096\) (8,200 slice checks) reproduces both survivor lists, all with \(S\le20\).
  - **Large range.** The interpolation-determinant argument was re-derived inequality by inequality.
- **Certificate 170-C.** Fresh C reproduces all 85 printed rows. It computes:
  - GF(2) ranks;
  - brute-force girth;
  - cut distances by edge-removal connectivity;
  - stopping sets brute-forced over the incidence checks **and** over a depth-first fundamental-cycle basis (Stage 1 used breadth-first).

  The minimum stopping sets coincide with minimum codeword supports in all 436 graphs. The \(G_N^+\) formulas hold for all 250 instances \(4\le N\le128\), \(l=1,2\), including the bridge count, \(\delta_l\), the four triangles and \(\sum\binom{m_s}2\). The `S_p` exclusion analysis is as in §170.6.
- **Certificate 169.**
  - **Interval arithmetic.** Own fixed-point interval arithmetic was written for the Stage-2 audit. It obtains \(\pi\) from Gauss' formula \(12\arctan\frac1{18}+8\arctan\frac1{57}-5\arctan\frac1{239}\) and uses explicit Taylor bounds.
  - **Roots.** All 13 points were re-isolated by strict sign change plus whole-bracket monotonicity and bisected to \(2^{-400}\).
  - **Brackets.** Every enclosure, both multipliers, the fixed-point derivatives and the 17-term order chain lie inside the printed brackets.
  - **Critical points.** All twenty critical captures were re-certified, with first entry times equal to the printed steps. The period-1, 2 and 3 examples, including least period, were re-certified as well.
  - **Mesh claims.** All seven mesh inequalities were certified by adaptive covers (1,729 cells).
  - **Negative controls.** False mesh claims fail as they should.
- **Analytic spot checks.** 2,925 interval-certified instances cover:
  - \(c_n\in I_n\) for odd \(n\le4001\), and \(C(I_n)\subset I_{T(n)}\) for \(n\le600\);
  - the \(2^j\) crest windows for \(j\le40\);
  - the horseshoe bounds for \(X\le1000\).

  The complex formulas of §169.6, a band solution of \(C(z)=2^{30}\) and the \(O(i^{-3})\) crest asymptotics are corroborated in floating point only (`M9`).

**Proof audit.** Every [P] argument in C169 and C170 was checked line by line, including quantifiers and edge cases.
- **§170.1.** Re-derived:
  - triangularity and the adjoined top bit;
  - the exact high-section state formula;
  - absorption of the low mask phase after the inner average;
  - the frequency substitution in (3);
  - the binomial mass bound modulo the slope order \(2^{r-2}\), and Cauchy–Schwarz over distinct frequencies;
  - the two-level tree bound \(\|\widehat\chi\|_1\le\sqrt M\rho^{\lfloor r/2\rfloor}\);
  - the carry-free single-coefficient argument with \(\operatorname{ord}(1+z)\ge r\).

  There is no loophole for masks moving with \(k\).
- **§170.3–170.4.** Re-derived:
  - the difference formula \(q^\ell2^aB(u)\) and the rotation identity;
  - both extreme-support bounds, and (4) and (5);
  - every inequality of the determinant argument: the node separation, the Cauchy–Binet lower bound with the confluent limit, the rank-\(N/2\) upper bound, the transfer and the denominator count.
- **§169.** Re-derived:
  - the derivative-sign identity and crest asymptotics;
  - the branch images and basin decomposition;
  - the tube constants;
  - the horseshoe distortion and pressure bracket;
  - the full-branch endpoint tests, the mass-distribution lower bound and the \(R<1\) emptiness argument of §169.5;
  - the band and strip arguments, and the superattracting correction.

No gap breaks a theorem.

**Absorbed errata.**
- **`E1`.** The integer-pair immediate components with the same endpoints, the existence of a noninteger attracting positive two-cycle of \(C\) capturing crests, and dimension one of escape at a positive finite amplitude were already certified in [Dossier #32](./coalescence-and-entire-dynamics.md). The tube method and crest–integer equivalence are due to Lygeros–Rozier, and the map to Chamberland. None of this was credited. Attribution is added, and the new content is identified.
- **`E2`.** [Dossier #49](./permuton-braids-and-free-prob-connes.md) Theorem 167.6 is the §170.2 robustness estimate with the same proof. Its Theorem 167.1 implies the single-mask integer bias rate. The \(\{1,7\}\) ray and two-edit controls predate this wave. Attribution is added. The new content is mask-uniformity, the all-mask carry-free bound, the avalanche laws and the coding results.
- **`E3`.** The cited [`docs/STATUS.md`](../../docs/STATUS.md) ranges contain undisclosed rows. Some have conditional sub-results (Tests 82, 116–117, 133, 153, 159, 170–187), and some carry external-review recommendations (Tests 159, 178–179, 182–183). They are now listed in the dependency map. None is a proof input.
- **`E4`.** The single-ray \(N=128\) row offered as switching evidence in F10 is vacuous, because the graph equals the target graph until \(N=152\). F10 now rests on the two-edit graph.
- **`E5`.** The simple-graph minimum-cycle multiplicity 4 for `S_p` holds only outside an exclusion list that was stated only abstractly. The Stage-1 autopsy and status row claim it for all \(11\le p\le149\), which is false at seven prime–multiplier pairs. The exceptions and the explicit excluded sets are now listed, and every exception lies in them.
- **`E6`.** The replay runner and the manuscript pinned absolute scratch and home locations, and a tampered relocated copy reported PASS. The public text is now repository-relative, and the repair is documented. The jobs relocate unchanged.

**Minor notes.**
- **`M1`.** §169.1 lists the nonnegative fixed points; \(-1\) is also fixed and bounds \(A^*(0)\).
- **`M2`.** The printed capture steps are first entry times.
- **`M3`.** The tube invariance is proved for \(n\ge2\); \(C(I_1)\subset I_2\) holds but is unused.
- **`M4`.** References to an unpublished prompt in §169.6 are rewritten self-containedly.
- **`M5`.** The integer Walsh exponent is \(c\approx0.0286\).
- **`M6`.** The table range is \(k=1,\ldots,16\).
- **`M7`.** The finite range needs the factor-16 test of (4) inside the window. The factor-400 bound only confines the window.
- **`M8`.** The \((4,2)\) distance-four witness is a doubled cycle; the primitive witness is \((11,7)\).
- **`M9`.** The Stage-2 complex-plane and asymptotic corroborations are floating point. The statements rest on the paper proofs and interval certificates.

**Scope.** These are paper proofs with exact replayed finite certificates. No Lean work is proposed. Both proposed engines fail the Gate 0 amplification test:
- the real/complex critical-budget engine;
- the Walsh/code-packing engine.

The two-edit cycle, the sparse \(\{1,7\}\) escape and the offset-5 and quinary cycles keep every certified coarse invariant while changing the orbit question. No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **`Collatz.Conjecture` remains open; neither direction is established here, and no numerical floor, including \(2^{71}\), improves.**
