# Stage-2 Certified Dossier #49 — Two Limits of Collatz Data and the Orbit They Miss: Permuton Limits and Positive-Braid Links of the Parity Plot; Free Probability, Lifshitz Tails and the Connes Incidence Metric (Continents 167–168)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 125B and Cross-Model Hostile Referee Certification Wave 145; errata `E1–E6` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **open**. Nothing here proves or disproves it, and no numerical floor (including $2^{71}$) improves.
>
> **External dependency map (`[R]`):**
> - **Load-bearing inputs:** none outside this document. The Seifert-matrix breadth bound (K. A. Miller, *All the ways I know how to define the Alexander polynomial*, Corollary 3.39, p. 17; verified) is used only for the minimum-genus identification in §167.4. The canonical genus, split count and skein degrees are proved inline. Stallings' fibering theorem for homogeneous braids (J. Stallings, *Constructions of fibred knots and links*, Proc. Sympos. Pure Math. 32 (1978), 55–60) is an attribution only; no result depends on fibering (`E3`).
> - **Repository context only (not proof inputs):** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and [`docs/STATUS.md`](../../docs/STATUS.md) §1–§2. Tests 170–191 are cited for scope and prior art. Tests 53–54, 59–60, 64, 76–77, 93–95, the C91–92 records, and Tests 133, 138, 153 and 191 are cited for the `Theorem M` row labels. Several cited rows carry flags: Tests 133, 153 and 170–187 contain conditional sub-results, and Tests 178–179 and 182–183 carry the Dossier #19 Lemma 19.1 external-review recommendation. Test 179 is quoted only for a numerical resistance enclosure, which does not depend on that lemma. No flagged row is used as a proof input (`E1`).
> - **Prior art (`E2`):** [Stage-2 Dossier #48](./diophantine-geometry-and-affine-group.md) (Test 191, §164.3–164.4) already certifies the shortest relator `AAbaBABaab` at \(q=3\), girth 12 for odd \(q\ge5\), the 598-class census, and the two-sided return law \(\exp(-\Theta(n^{1/3}))\) by the same killed-walk eigenfunction. The first-mixed-order statement of Theorem 168.3 is equivalent to that girth theorem. New here are the exact mixed cumulant values and the sign change at order 12, the spectral-projection upper bound, and the Tauberian inversion giving the edge exponent \(1/2\).
>
> **Stage-1 autopsy:** [`wave125b-c167-permuton-braids-and-c168-free-prob-connes.md`](../autopsies/wave125b-c167-permuton-braids-and-c168-free-prob-connes.md). Where its summary differs from this dossier, this dossier governs (`E6`).

**Continents 167 and 168 · Paper proofs and reproducible finite certificates · 0 Lean lines**

**Abstract.** [P] With ordinary labels, all ten parity plots converge to area measure. Two different sources of cancellation give explicit discrepancy estimates. The positive permutation links have total genus asymptotic to \(4^t/8\), and a projected cycle mass formula determines their limiting linking statistics. The modular operators converge to a marked affine group law whose edges have Lifshitz exponent \(1/2\). [P][C] The first mixed free cumulants occur at orders 10 and 12. At multiplier three their sum changes sign between those orders. [P] A vertex-constrained electrical formula gives the genuine incidence commutator metric. A tree's side branches cost nothing in this metric. [H] None of these results resolves the orbit problem.

**Reading key.** [P] denotes an inline proof, including deductions from explicitly stated definitions. [C] denotes an exact computation replayed by `replay.sh` in the companion verification bundle (see Reproduction). A combined tag separates a general argument from a finite enumeration. [R: source, location] identifies an external input. [H] marks an open assertion or a proposed implication. Tables use integer or rational data. No Lean changes or kernel claims.

## 0. Gate 0, before any asymptotic inference

[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), definitions `step`, `iter`, `Conjecture`] The target quantifies over **every positive natural number**. [C] Its SHA-256 is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [P] Write \(T(x)=x/2\) on evens and \(T(x)=(qx+d)/2\) on odds. For \((3,1)\) we group a raw odd step with its forced halving. The omitted intermediate value is even and at least four. Hence hitting 1 is unchanged, including time zero. A positive counterexample either eventually repeats away from 1 or tends to infinity, since infinitely many visits to a finite set force repetition.

[P] The controls in order are `3+`, `3-`, `3d5`, `5+`, `CF` for \((3,1),(3,-1),(3,5),(5,1)\) and the polynomial rule with \(2,q,d\) replaced by \(z,1+z,1\). Read a coefficient string as a binary integer, constant first. Polynomial parity is the constant coefficient. We also test other odd polynomial offsets. The additive fusion graph is the simple graph on \(1,\ldots,N\) with consecutive edges and the internal \(x,T(x)\) edges. Modular Schreier graphs instead keep edge multiplicities. The tree at 1 uses first hits, so the root has no outgoing edge.

**Proposed asymmetric test.** [H] Encode a forbidden orbit as a distinguished infinite sequence of parity points, closed paths, or witnessed omissions from the inverse tree. Seek a domain-independent upper bound on the mass or energy available to this probe. A winning margin would require either an amplification to a positive fraction at some controlled scale or an upper bound strictly below one atom there. The following red-team tests kill this passage before it becomes an engine.

1. [P] A start has mass \(2^{-t}\). Removing \(b\) rows of a permutation affects at most \(b(N-1)\) inverted pairs and at most \(b\binom{N-1}{k-1}\) pattern samples. Even a single changed permutation cycle can merge large components. Controlling lengths to \(o(N^2)\) gives no one-row exclusion. In fact `3-` has the cycle \(5,7,10\), and `3+` has the same limiting pattern law.
2. [P] A nonidentity affine word can have exactly one fixed vertex modulo \(p\). Its trace contribution \(1/p\) disappears in the group trace. Division by \(d\) conjugates the two generators to those for offset 1, including at \(d=-1\) and \(5\) when invertible. Thus even complete finite modular spectra cannot resolve this control. In particular a fixed point of an orbit word need not give a group relation.
3. [P] A missing component does not occur as a vertex of the first-hit tree. Near that root a long delayed modification is invisible to finite moments. Even knowing every tree distance as a function of depth gives no test of membership. Sections 167.5 and 168.5 below make these failures quantitative.

**Gap ledger.** [H] (1) Amplify one positive representative without assuming its future. (2) Distinguish the exact offset and integer carries simultaneously at that scale. (3) Enforce the unrestricted denominator or the entire escape tail, beyond finite lifts. [P] The proposed universal versions fail on the controls. We retain the structural theorems with no global elimination credit. The audit uses [R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md), sections 1–2 and [`docs/STATUS.md`](../../docs/STATUS.md), Tests 170–191 and open targets] for scope (several of these rows carry conditional or external-review flags; none is a proof input here, see the dependency map, `E1`). In particular the section-group and girth programs of Tests 189 and 191 do not by themselves supply the two limit laws below.

## 167.1. The parity plot in ordinary order

[P] Put \(N=2^t\), \(w_i=T^i(x)\bmod 2\) and \(F_t(x)=\sum_{i<t}2^i w_i\). Our \(\Phi\) sends an input to its parity string. All conclusions also specify the opposite convention. Write \(X_t(w)=F_t^{-1}(w)\). For \(k_i=\sum_{l\le i}w_l\),
\[
 X_t(w)=-d\sum_{i<t}w_i 2^i q^{-k_i}\pmod {2^t}.                 \tag{1}
\]
Indeed running one step backwards gives \(2y\) or \((2y-d)/q\), with the specified parity regardless of \(y\). Iterating leaves an irrelevant multiple of \(2^t\). This proves bijectivity, compatibility under truncation and preservation of the first differing bit in both directions. The proof in the polynomial ring is identical under the stated substitutions. In particular, it uses no linearity of \(F_t\).

**Theorem 167.1 [P].** Let \(D_t\) be the supremum over axis-parallel half-open rectangles of the absolute error between the number of points in the rectangle divided by \(N\) and area. With \(\gamma=\log_2(4/3)\), both directions satisfy
\[
 D_t\ll
 \begin{cases}
 (1+\log t)t^{-1/4}&\text{all four integer maps},\\
 (1+\log t)^{1+\gamma}t^{-\gamma/2}&\text{carry-free}.
 \end{cases}                                                     \tag{2}
\]
The same bounds hold conditionally on any fixed low-bit cylinder, replacing \(t\) on the right by the remaining depth and adding \(O(2^{-\text{remaining depth}})\). Thus the weak limit is precisely Lebesgue measure. Constants here are absolute for the stated maps. These are proved upper rates, with no optimality assertion.

**Proof.** [P] We work with uniform \(w\). At a cut after \(n\) bits, let \(K\) count ones below the cut. Conditional on those bits the high input digits are obtained from the shorter inverse by an affine unit and a translation. More precisely, with \(m=t-n\), \(u\) the \(m\) high parity bits and \(c\) the low input residue,
\[
 X_t(w)=c+2^n\big[B+q^{-K}X_m(u)\big]_{2^m}.                    \tag{3}
\]
Here \(B\) depends only on the prefix, by (1), and brackets denote reduction. The polynomial version uses \(z^n\) and polynomial addition. Any previously fixed low digits just supply an additional fixed unit and translation in the remaining coordinates. We prove uniform bounds with any such affine change. Their high digits occupy the same ordered grid up to a translation of less than one mesh. Conditional on the fixed digits, both remaining marginals are exactly uniform on their grids.

We need one elementary clock estimate. If \(K\) is binomial \((n,1/2)\), then for any \(J\ge1\)
\[
 \max_a\Pr(K\equiv a\bmod J)\le J^{-1}+2\sqrt{2/(n+1)}.         \tag{4}
\]
Partition the mass function on the integer line into blocks of \(J\), padded by zeros. The excess over a block average is at most its oscillation. Their sum is at most twice the mode by unimodality. The even central mass \(p_{2l}\) is \(\prod_{j=1}^l(1-1/(2j))\le (l+1)^{-1/2}\) by summing \(1/j\ge\int_j^{j+1}dx/x\). The odd mode is no larger than the previous even mode. This proves (4).

**Integer cancellation.** [P] Take \(m=\lfloor\frac12\log_2 t\rfloor\), \(M=2^m\), \(n=t-m\), treating bounded small depths trivially. For \(q=3,5\), \(q\) has order \(M/4\) modulo \(M\) for \(m\ge3\). Indeed \(v_2(q^2-1)=3\), successive squarings add one because the squares are 1 modulo 8, and odd further powers do not change the valuation. By (4) every value of the multiplier in (3), also after a fixed unit, has probability \(\le C/M\). No independence of \(B\) and \(K\) is claimed.

Replace the parity interval by a union of complete high cells, with error at most \(2/M\), and call the selected values of \(u\) the set \(J\). For an integer frequency \(h\ne0\) let \(g=(h,M)\). Orthogonality of the geometric sums gives
\[
 \sum_{a\bmod M}\left|\frac1M\sum_{u\in J}
       e^{2\pi i h a X_m(u)/M}\right|^2
 =\frac1M\#\{u,v\in J:X_m(u)=X_m(v)\bmod M/g\}\le g.
\]
The last inequality uses bijectivity. In the \(N\)-point exponential of (3) the entire prefix contributes only a phase. Cauchy–Schwarz after conditioning therefore bounds
\(\left|\mathbb E 1_J(u)e^{2\pi i h X_t/N}\right|\le\sqrt{Cg/M}\).
In particular no independence of the low input and its trajectory is needed.

For clarity, here is the interval smoothing step. Average the input indicator over translations by \(0,\dots,N/M-1\) grid points on the circle. The marginal error is at most \(2/M\). The normalized Fourier coefficients at \(1\le |h|\le N/2\) have magnitude at most
\[
 \frac1{|h|}\min(1,M/|h|),
\]
by two geometric sums and \(\sin(\pi |h|/N)\ge 2|h|/N\). The zero mode is the product of the grid marginals. On \(H\le h<2H\), \(\sum\sqrt{(h,M)}\le\sum_{2^j\le2H}2^{j/2}\lfloor 2H/2^j\rfloor\ll H\). Summing dyadic blocks below \(M\) costs \(O((1+\log M)/\sqrt M)\), and above \(M\) a geometric tail of \(O(1/\sqrt M)\). Grid rounding costs \(O(1/N)\). This proves the first estimate.

**Carry-free cancellation.** [P] Powers of \(1+z\) do not fill a positive proportion of all units. Instead let \(r=\lceil\log_2 t\rceil\) and condition on any values of the top \(r\) parity coefficients. Test a nonempty Walsh character of the top \(r\) input coefficients, meaning the sign \((-1)^{\lambda(X)}\) for a nonzero binary linear functional there. Let \(\ell\) be its largest active index, with the constant coefficient indexed by zero. Select all powers \(2^j\) in \([2r,\sqrt t/4]\), say \(b\) of them. Use the disjoint parity pairs at
\[
             i=\ell-2^j,\qquad i+1 .
\]
For large \(t\) they lie strictly below the conditioned bits and above a prefix of \(n=\lfloor t/2\rfloor\) bits. Reveal the intervening unpaired bits and the sum of each pair. A mixed pair still has an independent fair orientation. Changing it changes (1) by
\[
           z^i(1+z)^{1-K-c_j},
\]
where \(K\) counts prefix ones and \(c_j\) counts the ones between the prefix and this pair, plus one. All later exponents stay unchanged. A fixed unit \(U\) from the affine change multiplies this difference.

In \(\mathbb F_2[[z]]\), the coefficient of \(z^{2^j}\) in \((1+z)^a\) is bit \(j\) of \(a\), and lower coefficients use only lower bits. Indeed \((1+z)^{2^l}=1+z^{2^l}\), so binary factorization works modulo \(z^{2^j+1}\) even for negative exponents by reducing \(a\) modulo \(2^{j+1}\). Since \(U(0)=1\), the functional on the difference is **bit \(j\) of \(K\) plus a function of its lower bits**. Subtraction only introduces a borrow from below. This is the triangular step.

Average the orientations first. One nonzero tested difference kills the expectation exactly. With \(a\) mixed pairs, survival imposes \(a\) distinct triangular equations. At most the fraction \(2^{-a}\) of residues modulo \(2^{1+\max j}\) survives, and (4) bounds the corresponding probability by \(C2^{-a}\). For no selected pairs the trivial bound suffices. Averaging the independent pair sums now gives \(C(3/4)^b\), uniformly in the conditioned top parity and in the Walsh mask. This argument also works for a fixed odd polynomial offset by including it in \(U\).

A dyadic interval of top strings fixing \(l\) bits has indicator \(2^{-l}\prod(1\pm\chi_i)\) with Walsh coefficient absolute sum 1. A grid interval is a union of at most \(2r+2\) such intervals by successive bisection. Rounding both axes costs \(O(2^{-r})\), and the remaining error is \(O((r+1)(3/4)^b)\). Since \(b\ge\tfrac12\log_2 t-\log_2 r-O(1)\), (2) follows. Transposition gives the inverse statement. Uniform approximation of continuous functions by rectangular step functions proves weak convergence. ∎

**Explicit finite rates [P].** With the choices above, valid bounds for the unconditioned plots at \(t\ge64\), each capped at 1, are
\[
 D_t^{\rm int}\le \frac2N+\frac4M+
 14(m+2)\sqrt{4/M+2\sqrt{2/(t-m+1)}},\qquad
 D_t^{\rm CF}\le 4\cdot2^{-r}+3(2r+2)(3/4)^b .
\]
Indeed the integer frequency bound uses (4) with \(J=M/4\). Each dyadic frequency block of either sign costs at most \(2/(1-1/\sqrt2)<7\) times the displayed square root, times \(\min(1,M/H)\). These latter factors sum to at most \(m+2\). For the polynomial test \(2^{1+\max j}\le\sqrt t/2\), so (4) gives at most three times uniform residue mass. When \(b=0\) the capped estimate is trivial. These bounds and Theorem 167.2 give explicit finite errors even without a stopping-time input. **They are valid but vacuous at every computable depth (`E4`):** the integer bound first drops below 1 at \(t=515{,}427{,}448{,}751\approx2^{38.9}\) (it equals about 65.4 at \(t=64\)), and the carry-free bound first drops below 1 at \(t=2^{58}\) (at \(t=64\) it has \(b=0\)). The finite plots through \(t=14\) are certified only by the exact tables of §167.6, for example a largest aligned dyadic discrepancy of about \(0.0046\) at \(t=14\). The finite plots have discrete marginals, hence are empirical approximations to a permuton in the strict continuous-marginal convention.

**The original high-bit question [P].** For fixed \(0\le a,b<2^r\), \(m=t-r\), the fraction of \(0\le x_0<2^m\) with \(T^m(2^m a+x_0)\equiv b\bmod 2^r\) is \(2^{-r}+O(2^r D_t)\). Indeed its high parity label is exactly \(F_r(b)\). This includes \(a=0\). It proves the needed conclusion for the *sum* \(T^m(x_0)+q^K a\), without a false independence premise. In the integer case the numerator in the question is exactly divisible. With \(x_0\) uniform, \(K/m\to1/2\) in probability by variance \(m/4\), and
\[
             q^{-K}T^m(x_0)=x_0/2^m+
             d\sum_{i<m}w_i2^{i-m}q^{-k_i}.
\]
The first half of the error is \(O_d(2^{-m/2})\), the second \(O_d(q^{-K_{\lfloor m/2\rfloor}})\), exponentially small in probability. Since the first term is uniform on a fine grid, \(m^{-1}\log_2 T^m(x_0)\to\tfrac12\log_2 q\) in probability (omit zero). At three the exponent lies between \(0.79248\) and \(0.79249\), by \(2^{158496}<3^{100000}<2^{158497}\). The contraction exponent of a typical multiplier is \(1-\tfrac12\log_2 3\). Neither observation alone proves residue mixing or a typical hitting-time theorem.

## 167.2. All fixed patterns, monotone runs and a sign check

**Theorem 167.2 [P].** For \(N\ge k\) and any \(\sigma\in S_k\), writing \(t_\sigma\) for the fraction of \(k\)-subsets in that pattern,
\[
 |t_\sigma-1/k!|\le k^2D_t+\binom{k}{2}/N .
\]
In particular the inversion fraction tends to \(1/2\) at the rates (2). The excedance fraction is \(1/2+O(\sqrt{D_t})\), and
\[
            \mathrm{LIS}\cdot\mathrm{LDS}\ge N,\qquad
            \max(\mathrm{LIS},\mathrm{LDS})\ll N\sqrt{D_t}.
\]

**Proof.** [P] Sample \(k\) points independently. Define a tie to fail. Replace each distribution by area measure in turn. With the other points held fixed, each of the \(k\) possible horizontal insertion slots prescribes at most one vertical slot. Ties among the others give the empty set. The event is a union of at most \(k\) rectangles. Open interval endpoints are obtained by limits of half-open rectangles. At the outer endpoint 1 there is no atom. Summation proves the bound since repeated indices cost at most \(\binom{k}{2}/N\) and continuous ranks are uniform. For excedances approximate the strict upper triangle from both sides by \(h\) vertical strips, at cost \(O(1/h+hD_t)\). In an \(h\) by \(h\) grid a monotone chain visits at most \(2h-1\) cells, each of mass at most \(h^{-2}+D_t\). Take \(h=\lceil D_t^{-1/2}\rceil\). The two lengths ending at each index give distinct ordered pairs since either the increasing or decreasing length increases between any two indices in order. This proves the product bound. ∎

[P] Inversion count and both monotone lengths are unchanged on transposing the plot. Inverse excedances count original deficiencies. Negation gives \(F^-_t(x)=F^+_t(-x\bmod N)\) for the two signs of offset 1. The tail after zero is reversed, so the two inversion counts sum to \(\binom{N-1}2\), the two descent counts sum to \(N-2\), and \(\mathrm{LIS}^- =1+\mathrm{LDS}^+\), \(\mathrm{LDS}^-=\mathrm{LIS}^+-1\) for \(N\ge2\). The tail is nonempty and its entries exceed zero. [H] A sharp LIS or LDS growth exponent, or a random-permutation fluctuation law, is not inferred from fixed patterns. Adjacent descents are local statistics and are counted separately.

## 167.3. Positive links with all split factors retained

**Theorem 167.3 [P].** Let \(I=\mathrm{inv}(\pi)\), \(c\) be the number of cycles, and \(s=\#\{1\le j\le N:\pi[0,j)=[0,j)\}\). For the positive permutation braid the exact writhe is \(I\), the closure has \(c\) components and \(s\) nonsplit factors. For the canonical surface, writing \(g\) for the sum of genera,
\[
           \chi=N-I,\qquad 2g=I-N+2s-c,\qquad B=I-N.           \tag{5}
\]
\(B\) is the braid Bennequin number. Tubing the factors together gives a connected spanning surface of the same genus and Euler characteristic \(N-I-2(s-1)\). For every map here \(g/N^2=1/8+O(D_t+1/N)\).

**Proof.** [P] Sorting adjacent inverted pairs removes one inversion per move. Conversely every inversion needs an exchange. In a shortest sorting sequence every pair crosses at most once. All such sequences give the same positive braid. To see this, induct on remaining inversions. Different initial descents either commute and have a common two-step successor, or overlap in a strictly decreasing triple and have a common three-step successor by the braid relation. Apply induction to the shorter tails in both cases. Reversing the sorting convention if necessary yields the desired endpoint permutation. This establishes minimal length for that permutation, without identifying it with the minimum crossing number of the closed link.

Closure follows permutation cycles. For two distinct cycles \(C,D\) the linking number is
\[
 L(C,D)=\#\{i\in C,j\in D:i<j,\ \pi(i)>\pi(j)\}
        =\tfrac12\#\{(i,j)\in C\times D:(i-j)(\pi(i)-\pi(j))<0\}. \tag{6}
\]
Indeed the total number of pairs with the first coordinate smaller is unchanged by applying the permutation. The two directions of reversal therefore occur equally often, and each crossing has positive sign in the half-signed-crossing definition. This is also the matrix for the inverse, by reversing endpoint roles.

For an elementary test for splitting, join positions by inversion edges. A reversed pair \(i<j\) connects every intervening \(k\) to at least one endpoint. Thus components are intervals. Between successive components every value in the earlier one is smaller, so these intervals are precisely the consecutive blocks between cuts in (5). Each is permutation-invariant, including under cycling. A sorting braid never exchanges across such a cut. Blocks close in disjoint balls. Within a block contraction of cycles leaves a connected graph of nonzero linking numbers by (6), or a single component. A splitting sphere would give zero cross-linking (project separated balls separately), which is impossible. This proves the exact split count. A single fixed point inside a block may link other cycles.

The oriented braid surface has \(N\) disks joined by \(I\) bands. Its connected pieces are those blocks since every boundary between consecutive positions inside a block must be crossed. Euler characteristic gives (5). Removing two interior disks and joining by an annular tube decreases \(\chi\) by two and merges two pieces. Finally apply Theorem 167.2 and \(s,c\le N\). ∎

**Proposition 167.4 [P].** For `3+` the cuts at every \(t\ge3\) are \(1,N-2,N-1,N\). For `3-`, `5+` and `CF` they are \(1,N\) at every \(t\ge2\). For `3d5` they are \(1,N\) at every \(t\ge4\). At depth 1 all maps are identity. At depth 2 the two remaining maps are identity. At depth 3 `3d5` has cuts \(1,2,3,8\). In particular there is never a knot at positive depth, fibered or otherwise. (This already follows from the fixed point 0, which forces \(c\ge2\); the cut list is the substantive content.)

**Proof.** [P] The base lists in the respective stable cases are
\[
 (0,5,2,3,4,1,6,7),\quad (0,3,2,1),\quad
 (0,9,2,7,4,5,14,11,8,1,10,15,12,13,6,3).
\]
They follow by the two branches, and reduction gives all shorter lists. Zero is fixed. For `3+` the signed inputs \(-1,-2\) have the all-one and the initial-zero then all-one parity strings, giving the final singleton factors. Let \(M=N/2\). A cut \(j\le M\) must reduce to the same cut modulo \(M\), while \(j>M\) reduces by considering its final segment to the cut \(j-M\). For `3+` the only new interior possibilities beyond the asserted cuts are \(M-2,M-1,M,M+1\). The input \(N/8\) goes to \(5N/8\), by inserting initial evens, ruling out all four from depth 4. For the other groups the only new possibilities are \(M,M+1\), ruled out by \(N/4\mapsto3N/4\) or \(N/16\mapsto9N/16\) respectively above base depth. ∎

**Exact cycle recursion [P].** Above a cycle \(C\) at level \(t\), the next high bit is toggled by \(\epsilon_x=\mathrm{parity}(T^t(x))\) for the representative \(0\le x<2^t\), since adding \(2^t\) toggles this bit by the unit slope. In the polynomial case use \(z^t\). Thus if \(\sum_C\epsilon_x\) is odd there is one cycle of twice the length, otherwise two copies of the length. This determines every count at all depths from level zero, and proves all lengths are powers of two. For fixed points retain both lifts exactly when \(\epsilon_x=0\). More explicitly their sets are 0 and
\[
 \bigcup_{j=1}^t 2^{t-j}\{u<2^j:u\ \mathrm{odd},\ F_j(u)=u\}
\]
with shifts in the polynomial case. In `3-`, `5+` and `CF` only \(0,N/2\) survive because depth two has no odd fixed point. In `3d5` the odd lists at depths 1 to 5 are \((1),(1,3),(1,5),(5,13),()\) by the base lists and one lift, giving precisely eight fixed points from depth 4. In `3+`, 1 already fails at depth 3. The recursion and the full finite lists cover the varying fixed set. [C] Exact cycles are indexed in `cycles.txt`.

**Theorem 167.5 [P], a linking mass limit.** Let \(\theta_t=\sum_C (|C|/N)^2\). It is nonincreasing and converges to \(\theta\). Then
\[
 \lim_{t\to\infty}N^{-2}\sum_{C<D} L(C,D)=(1-\theta)/8 .
\]
For any two distinct compatible towers of cycles, with limiting mass fractions \(\alpha,\beta\), their normalized linking tends to \(\alpha\beta/4\). The same formulas apply to inverse permutations.

**Proof.** [P] Under compatible uniform labels at all levels (independent fair low-to-high bits), the events that two independent labels occupy the same cycle are decreasing, of probabilities \(\theta_t\). For any fixed level \(j\), membership in each of its cycles is a condition on finitely many low digits. By Theorem 167.1 the conditional probability of order reversal for a pair so restricted tends to \(1/2\), since the two limiting area samples are independent and coordinate ties have zero measure. This last implication also follows by a fixed grid, discarding shared rows and columns before refining it. Hence reversal and same cycle at level \(j\) have joint limit \(\theta_j/2\). Replacing \(j\) by \(t\) costs at most \(\theta_j-\theta_t\). Let \(j\) tend to infinity. Within-cycle inversions divided by \(N^2\) thus tend to \(\theta/4\), as each is counted twice in ordered sampling. Subtract from \(I/N^2\) and use (6). For two towers their projected cylinders are nested, with decreasing masses. Freezing both at \(j\) and bounding the loss by the two mass decreases gives reversal probability \(\alpha\beta/2\) in that ordered pair of cylinders. Apply (6). ∎

[P] The depth-14 fractions in the control certificate are upper bounds on \(\theta\). They already place total linking strictly above \( (1-\theta_{14})/8-\eta\) in units of \(N^2\) for every \(\eta>0\) and sufficiently large \(t\). No extrapolation of individual cycle counts is needed.

## 167.4. Degree conventions and an exact positive skein computation

[P] Normalize \(P_{\bigcirc}=1,\ v^{-1}P_+-vP_-=zP_0\). Use the Conway specialization \(P(1,z)\) and the one-variable Alexander normalization \(z=u^{1/2}-u^{-1/2}\). We use the defining isotopy and skein rules for these invariants. For any positive braid with the preceding notation,
\[
 \min\deg_v P=\max\deg_z P=H=I-N+1,\quad
 \min\deg_z P=1-c,\quad [z^H]P=v^H(1-v^2)^{s-1}.              \tag{7}
\]
For a single block the Alexander breadth in \(u\) is \(I_{\rm block}-N_{\rm block}+1\) with monic Conway leading term. For any split union its one-variable Alexander polynomial is zero, so no finite degree should be assigned. The sum of the block breadths is \(A_*=I-N+s\). All the nontrivial plots here have just one block of size greater than one. The following proof gives also an exact finite maximum formula for the other \(v\)-degree.

**Proof.** [P] In a positive word, braid relations, commutations and cyclic rotation preserve the closure and generator support. Within each connected support interval, take a word minimizing the occurrence counts lexicographically from the highest generator down among these finitely many rearrangements. The following reduction produces a square, a destabilization or a trivial circle. If the highest present index occurs once, rotate that letter to the end and destabilize it, removing its outside strand and crossing. If there is an unused generator, separate the blocks, or carry along unused outside strands as trivial circles. Otherwise the highest index occurs at least twice in the minimizing word. Between two successive copies of index \(i\) with no higher letter in the gap there must be at least two copies of \(i-1\), unless we can expose a square or reduce the vector. Zero copies gives a square by commuting and one gives \(i,(i-1),i\) after commutations, hence a vector reduction by the braid relation. With two or more copies descend to a consecutive pair of \(i-1\) in this gap. This terminates at a square. Every internal descent in this argument uses a gap with no higher letter. Destabilization in the singleton case is simply undoing the lone loop on the outside strand. It preserves \(I-N,s,c\) and the closure. This proves the required reduction allowing destabilizations and block separation.

At a square use \(P_{\sigma_i^2}=vzP_{\sigma_i}+v^2 P_{\emptyset}\) in the same surrounding braid. At disjoint union use the factor \((v^{-1}-v)/z\) per extra part, from the kink skein relation and reduction of one part to unlinks (switch bad crossings along an ordered traversal, smoothing to fewer crossings). Equivalently reduce every block in place, retaining the trivial circles. A leaf with \(a\) single smoothings, \(b\) double deletions, \(e\) destabilizations and \(k\) terminal circles has \(I=a+2b+e,\ N=k+e\). It contributes
\[
                v^H z^{H-2b}(1-v^2)^{k-1}.
\]
Fix any deterministic choices of rearrangements. The sole all-smoothing branch has \(b=0,k=s\) because support connectivity persists. This proves the leading coefficient and minimum \(v\)-degree. For the lowest \(z\)-degree, \(k\le c+a\) since double deletion preserves the permutation and one smoothing changes cycle count by one. The exponent \(a+1-k\) is therefore at least \(1-c\), attained on the all-deletion branch. There is no cancellation at minimal \(v\) in that coefficient. Finally
\[
       \max\deg_v P=H+2\big(\max_{\text{leaves}} k-1\big).
\]
This is a terminating combinatorial formula independent of the rearrangement choices. At maximal \(k\) all top \(v\)-terms have the same sign. In particular it is unnecessary to assume sharpness of a general upper braid-index bound. Specializing the leading coefficient for a connected block gives the breadth claim, and the extra unlink factor vanishes at \(v=1\). ∎

[P] The braid number \(B\) in (5) is maximal among representatives. In fact \(v^{-(w-n+1)}P\) has no negative \(v\)-powers for any braid of signed writhe \(w\) on \(n\) strands. For a positive braid this was just proved. At a negative crossing solve the skein relation as \(P_-=v^{-2}P_+-v^{-1}zP_0\). The normalized relation has no \(v\)-shift and reduces the number of negative letters. Induction and (7) prove maximality.

**Topological identification.** [R: [Seifert matrix bound, Corollary 3.39, p. 17](https://ymsc.tsinghua.edu.cn/__local/2/C7/42/E2F1C4F53C1C14CD905C40A1E80_C1007084_BA7E8.pdf#page=17)] For a connected spanning surface the Alexander breadth is at most \(2g+c-1\), from the size of its Seifert determinant. [P] Thus each nonsplit block attains minimum genus by (5) and (7). Cutting a connected surface along splitting spheres and capping the intersection circles cannot increase the sum of genera. Indeed each cut and cap either separates a piece or removes a handle. After discarding closed pieces, joining disconnected pieces for a given sublink by interior tubes preserves total genus. This gives the opposite inequality to the tubing construction in (5). [R: J. Stallings, *Constructions of fibred knots and links*, Proc. Sympos. Pure Math. 32 (1978), 55–60; a restatement is attributed to Theorem 2.3 of K. Miller, *Fibered links in \(S^4\)*, Proc. ICM 2026, [doi:10.1137/25M1806107](https://doi.org/10.1137/25M1806107), which this audit could not access (`E3`)] Each positive block with full generator support fibers on its braid surface, with a disk for a singleton. These identifications use standard link theory. The canonical genus, split test, and degree calculations above do not require a fibering assumption.

## 167.5. What a sparse perturbation can hide

**Theorem 167.6 [P].** For the base \(3x+1\) clock, change the rule at a set with \(O(1+\log X)\) members up to \(X\). On \(0\le x<2^t\) the fraction of altered length-\(t\) parity strings is
\[
                    O((t+1)(\sqrt3/2)^t).
\]
Thus the forward empirical measure still has the same limit and rate. This does not assert a new parity bijection.

**Proof.** [P] A target \(y\) has at most two predecessors, \(2y\) and \((2y-1)/3\) when integral. If both exist then \(y\equiv2\bmod3\) and \(2y\) has no odd predecessor. So there are at most three grandchildren. At depth \(j\) the bound is \(2\cdot3^{\lfloor j/2\rfloor}\). Until the first edit the orbit stays below \(4^{t+1}\) for these times, by \(T(x)\le 2x\) on positive inputs and \(T(0)=0\). Sum over the \(O(1+t)\) available edit sites and the geometric series of preimage bounds, then divide by \(2^t\). Even if the altered parity words collide, their disagreements are confined to this exceptional set. Any bijective completion of the unchanged rows obeys the same estimate, but need not encode the altered dynamics. ∎

**Three different controls [P][C].**

* At odd sites 5 and 11 put \(d=7\), elsewhere \(d=1\). This gives \(5\to11\to20\to10\to5\). Both offsets obey \(1\bmod6\). This control is bounded and changes the small root neighborhood.
* For an arbitrarily high **slot swap** choose \(r\equiv1\bmod3,\ r\ge4\), \(h=(4^r-1)/3,\ z'=(4h-1)/3\). The congruence \(4^r\equiv4\bmod9\) gives \(h\equiv1\bmod3\), so both are odd integers. Swap the outputs at \(h,z'\), originally \(2^{2r-1},2h\). Then \(h\leftrightarrow2h\) is a high cycle. This preserves all indegrees. It is a two-site functional edit, without a bounded-offset claim. For any prescribed radius the first-hit tree at 1 agrees through that radius for large \(r\), because all four endpoints exceed the old finite ball and no incoming edge to it changes.
* From any large odd seed, choose at each successive state whichever of 1 and 7 makes \((3x+d)/2\) odd. The two outputs differ by three. The resulting odd orbit grows by a factor greater than \(3/2\) each time. Extend the rule by 1 elsewhere. This is a well-defined deterministic logarithmically sparse edit with genuine escape and offsets \(d\in\{1,7\}\), both \(\equiv1\bmod6\). The seed can exceed any fixed inverse ball, and every new image is larger. Offsets restricted to the actual edited sites cannot simply be averaged along the escaping orbit.

[P] In fact the last construction is a counterexample to approximate parity-based exclusion at **every fixed finite depth together with the limiting law**. The seed can exceed all states examined up to the prescribed depth, while the limiting law follows from Theorem 167.6. The variable-offset controls do not define the original two affine permutations modulo \(p\). A proof allowed to test every labelled transition would detect them. This distinction matters for the audit.

**A denominator control [P].** Fix any modulus \(M\) prime to 6. Choose \(r\ge1\) with \(4^r=3^r\bmod M\), possible by finiteness of the unit group. For \(k=1\bmod r\), \(j,k-r-j\to\infty\), consider the chronological word
\[
          (10)^j(01)^r(10)^{k-j-r},\qquad D_l=4^l-3^l.
\]
Its rational periodic start is
\[
              x=1+\frac{4^j3^{k-j-r}D_r}{D_k}.                 \tag{8}
\]
Indeed the odd numerator contribution at index \(i\) is \(2^i\) times three to the number of later ones. Moving those \(r\) odd positions one place later adds their original sum to the all-\(10\) baseline \(D_k\). The geometric sum gives (8). The resulting fixed point follows the word in the odd-denominator rationals by the inverse-branch argument of (1). It is positive throughout, and the unique cyclic \(00\) makes the word primitive. A common divisor of \(D_r,D_k\) would make \(4/3\) have order dividing \(\gcd(k,r)=1\), forcing that divisor to be 1. Both are prime to 6. Hence the full reduced denominator is \(D_k\), which tends to infinity. Yet \(x\equiv1\bmod M\) and \(x\to1\) at the real, 2-adic and 3-adic places, by the explicit powers in (8). This supplies finite-lift shadows without any positive-integer cycle inference.

## 167.6. Exact finite permutation and link certificates [C]

The following data blocks are regenerated verbatim. In `perm.txt` the primed columns belong to the inverse, positions for the major index start at 1, `fix` counts fixed points, `c` counts cycles, `s` counts nonsplit factors and the linking columns sum and maximize over unordered distinct cycles. The other columns apply to both directions. `degrees.txt` lists \(B,H,\min\deg_z,A_*\) and the two integer comparison scales \(\lfloor2\sqrt N\rfloor,2^{\lceil t/2\rceil}\). The last column is a byte offset at depth 14. Formula (7) supplies both degrees represented by \(H\). The opposite \(v\)-extreme is specified by the exact skein maximum above, with no large skein expansion in this census.

<!-- exact perm.txt -->
```text
map t inv des maj exc des' maj' exc' LIS LDS fix c s genus lkSum lkMax
3+ 1 0 0 0 0 0 0 0 2 1 2 2 2 0 0 0
3+ 2 0 0 0 0 0 0 0 4 1 4 4 4 0 0 0
3+ 3 7 2 7 1 2 7 1 6 3 6 7 4 0 3 1
3+ 4 25 4 31 3 4 31 3 10 3 10 13 4 2 11 1
3+ 5 161 14 201 7 14 203 9 16 8 16 23 4 57 76 2
3+ 6 689 30 933 19 24 747 23 22 9 22 39 4 297 332 4
3+ 7 3161 70 4385 45 62 3803 53 30 20 30 63 4 1489 1536 19
3+ 8 13237 148 18653 99 108 13691 113 44 25 44 105 4 6442 6466 64
3+ 9 57929 314 79981 217 270 67899 237 60 44 58 165 4 28630 28378 256
3+ 10 246693 656 334799 457 464 235835 499 76 63 68 253 4 122712 121111 1062
3+ 11 1025921 1346 1376137 955 1102 1129787 1013 92 103 80 377 4 511752 503923 4217
3+ 12 4132541 2738 5611443 1963 1868 3849019 2037 114 161 96 565 4 2063944 2029793 16689
3+ 13 16630637 5518 22610987 3971 4430 18155323 4099 150 240 122 833 4 8310810 8167530 68199
3+ 14 66498421 11068 90746475 8019 7496 61359931 8221 214 359 144 1217 4 33240414 32662427 264695
3- 1 0 0 0 0 0 0 0 2 1 2 2 2 0 0 0
3- 2 3 2 5 1 2 5 1 2 3 2 3 2 0 1 1
3- 3 14 4 16 2 4 20 4 4 5 2 4 2 3 5 3
3- 4 80 10 82 6 10 88 8 4 9 2 6 2 31 33 7
3- 5 304 16 234 12 16 292 18 9 15 2 10 2 133 138 7
3- 6 1264 32 998 28 38 1268 34 10 21 2 16 2 594 590 19
3- 7 4840 56 3482 54 64 4324 72 21 29 2 28 2 2344 2329 23
3- 8 19148 106 13256 114 146 18948 140 26 43 2 48 2 9424 9333 71
3- 9 72376 196 49714 232 240 62916 278 45 59 2 82 2 35893 35610 81
3- 10 276060 366 186174 470 558 287940 552 64 75 2 136 2 137452 136487 284
3- 11 1068160 700 714310 966 944 966340 1080 104 91 2 222 2 532947 529710 1072
3- 12 4249924 1356 2780416 1974 2226 4537540 2120 162 113 2 344 2 2122744 2110882 3888
3- 13 16911508 2672 10952348 3996 3760 15395012 4194 241 149 2 528 2 8451396 8406043 15816
3- 14 67694732 5314 43606830 8098 8886 72849604 8284 360 213 2 794 2 33838779 33658849 63924
3d5 1 0 0 0 0 0 0 0 2 1 2 2 2 0 0 0
3d5 2 0 0 0 0 0 0 0 4 1 4 4 4 0 0 0
3d5 3 7 2 11 1 2 11 1 6 3 6 7 4 0 3 1
3d5 4 45 8 71 5 6 47 3 8 5 8 11 2 11 20 3
3d5 5 213 12 201 13 12 179 11 10 6 8 17 2 84 98 5
3d5 6 997 28 925 33 30 963 23 15 11 8 25 2 456 466 19
3d5 7 4377 60 3917 67 56 3603 53 21 19 8 39 2 2107 2105 24
3d5 8 17017 120 15383 135 134 17523 113 26 31 8 61 2 8352 8300 62
3d5 9 66801 254 65531 265 228 58291 239 34 46 8 95 2 33099 32880 82
3d5 10 264577 520 268821 537 542 277171 479 52 67 8 149 2 131704 130885 249
3d5 11 1059173 994 1023261 1047 928 947379 993 68 99 8 229 2 528450 525150 1147
3d5 12 4233489 2046 4209063 2069 2206 4517555 2019 98 152 8 335 2 2114531 2101731 3895
3d5 13 16946345 4074 16689355 4101 3740 15327923 4083 138 237 8 487 2 8468835 8417849 16559
3d5 14 67523585 8074 66046955 8175 8862 72626867 8201 198 363 8 689 2 33753258 33547735 66637
5+ 1 0 0 0 0 0 0 0 2 1 2 2 2 0 0 0
5+ 2 3 2 5 1 2 5 1 2 3 2 3 2 0 1 1
5+ 3 9 2 9 3 2 9 3 4 3 2 5 2 0 3 1
5+ 4 49 6 55 7 6 55 7 6 6 2 9 2 14 21 2
5+ 5 185 10 171 15 14 223 15 10 7 2 15 2 71 84 3
5+ 6 913 26 843 31 34 1095 31 14 11 2 23 2 415 424 19
5+ 7 3753 54 3351 63 54 3367 63 22 14 2 35 2 1797 1762 59
5+ 8 15617 110 14127 127 102 13223 127 27 23 2 51 2 7657 7382 231
5+ 9 63961 230 58843 255 262 67239 255 40 35 2 71 2 31691 30260 1011
5+ 10 270409 462 236367 511 578 295719 511 57 60 2 95 2 134647 127784 4347
5+ 11 1063953 974 990659 1023 958 980007 1023 81 93 2 125 2 530892 503659 15927
5+ 12 4182273 1926 3942315 2047 1726 3567655 2047 120 128 2 165 2 2089008 1980287 63567
5+ 13 16686929 3882 15933263 4095 4286 17541159 4095 170 176 2 211 2 8339265 7895614 261251
5+ 14 66993257 7858 64444791 8191 9410 76996647 8191 239 252 2 265 2 33488306 31684345 1060839
CF 1 0 0 0 0 0 0 0 2 1 2 2 2 0 0 0
CF 2 3 2 5 1 2 5 1 2 3 2 3 2 0 1 1
CF 3 21 6 27 3 6 27 3 2 7 2 5 2 6 9 2
CF 4 90 12 100 6 12 104 8 4 13 2 8 2 35 41 4
CF 5 364 24 386 12 24 404 18 6 23 2 14 2 161 173 4
CF 6 1276 42 1326 22 46 1520 40 10 35 2 22 2 597 611 17
CF 7 4752 78 4910 44 94 6128 82 16 51 2 34 2 2297 2281 67
CF 8 18096 148 18682 92 186 24016 162 26 73 2 54 2 8895 8791 76
CF 9 70396 288 73002 196 368 95104 314 38 105 2 86 2 34901 34344 270
CF 10 270744 550 279778 408 726 372928 614 60 143 2 138 2 134793 133267 296
CF 11 1050600 1074 1094682 846 1458 1494848 1200 92 187 2 214 2 524171 519440 1105
CF 12 4173360 2116 4323342 1758 2918 5973056 2336 138 243 2 330 2 2084469 2071681 1134
CF 13 16724948 4200 17184638 3636 5836 23914816 4554 200 325 2 506 2 8358127 8316828 4507
CF 14 66824608 8350 68370314 7512 11662 95562304 8870 292 437 2 778 2 33403725 33271277 17081
```

<!-- exact degrees.txt -->
```text
map t B H zMin A* floor2sqrtN halfPow t14matrixIndex
3+ 1 -2 -1 -1 0 2 2 -
3+ 2 -4 -3 -3 0 4 2 -
3+ 3 -1 0 -6 3 5 4 -
3+ 4 9 10 -12 13 8 4 -
3+ 5 129 130 -22 133 11 8 -
3+ 6 625 626 -38 629 16 8 -
3+ 7 3033 3034 -62 3037 22 16 -
3+ 8 12981 12982 -104 12985 32 16 -
3+ 9 57417 57418 -164 57421 45 32 -
3+ 10 245669 245670 -252 245673 64 32 -
3+ 11 1023873 1023874 -376 1023877 90 64 -
3+ 12 4128445 4128446 -564 4128449 128 64 -
3+ 13 16622445 16622446 -832 16622449 181 128 -
3+ 14 66482037 66482038 -1216 66482041 256 128 2522620
3- 1 -2 -1 -1 0 2 2 -
3- 2 -1 0 -2 1 4 2 -
3- 3 6 7 -3 8 5 4 -
3- 4 64 65 -5 66 8 4 -
3- 5 272 273 -9 274 11 8 -
3- 6 1200 1201 -15 1202 16 8 -
3- 7 4712 4713 -27 4714 22 16 -
3- 8 18892 18893 -47 18894 32 16 -
3- 9 71864 71865 -81 71866 45 32 -
3- 10 275036 275037 -135 275038 64 32 -
3- 11 1066112 1066113 -221 1066114 90 64 -
3- 12 4245828 4245829 -343 4245830 128 64 -
3- 13 16903316 16903317 -527 16903318 181 128 -
3- 14 67678348 67678349 -793 67678350 256 128 6429772
3d5 1 -2 -1 -1 0 2 2 -
3d5 2 -4 -3 -3 0 4 2 -
3d5 3 -1 0 -6 3 5 4 -
3d5 4 29 30 -10 31 8 4 -
3d5 5 181 182 -16 183 11 8 -
3d5 6 933 934 -24 935 16 8 -
3d5 7 4249 4250 -38 4251 22 16 -
3d5 8 16761 16762 -60 16763 32 16 -
3d5 9 66289 66290 -94 66291 45 32 -
3d5 10 263553 263554 -148 263555 64 32 -
3d5 11 1057125 1057126 -228 1057127 90 64 -
3d5 12 4229393 4229394 -334 4229395 128 64 -
3d5 13 16938153 16938154 -486 16938155 181 128 -
3d5 14 67507201 67507202 -688 67507203 256 128 8564948
5+ 1 -2 -1 -1 0 2 2 -
5+ 2 -1 0 -2 1 4 2 -
5+ 3 1 2 -4 3 5 4 -
5+ 4 33 34 -8 35 8 4 -
5+ 5 153 154 -14 155 11 8 -
5+ 6 849 850 -22 851 16 8 -
5+ 7 3625 3626 -34 3627 22 16 -
5+ 8 15361 15362 -50 15363 32 16 -
5+ 9 63449 63450 -70 63451 45 32 -
5+ 10 269385 269386 -94 269387 64 32 -
5+ 11 1061905 1061906 -124 1061907 90 64 -
5+ 12 4178177 4178178 -164 4178179 128 64 -
5+ 13 16678737 16678738 -210 16678739 181 128 -
5+ 14 66976873 66976874 -264 66976875 256 128 9723664
CF 1 -2 -1 -1 0 2 2 -
CF 2 -1 0 -2 1 4 2 -
CF 3 13 14 -4 15 5 4 -
CF 4 74 75 -7 76 8 4 -
CF 5 332 333 -13 334 11 8 -
CF 6 1212 1213 -21 1214 16 8 -
CF 7 4624 4625 -33 4626 22 16 -
CF 8 17840 17841 -53 17842 32 16 -
CF 9 69884 69885 -85 69886 45 32 -
CF 10 269720 269721 -137 269722 64 32 -
CF 11 1048552 1048553 -213 1048554 90 64 -
CF 12 4169264 4169265 -329 4169266 128 64 -
CF 13 16716756 16716757 -505 16716758 181 128 -
CF 14 66808224 66808225 -777 66808226 256 128 10744804
```

[P][C] Each list is generated directly from the branches. For LIS the smallest possible final entry of a subsequence of each length is stored. Replacing the first tail at least as large as the new entry is valid by extension of its predecessor and improves exactly that length, since a longer extension would need a smaller preceding tail. Negation computes LDS. The inverse is checked separately. At depth 14 reversing the sign of the unit offset at multiplier three exchanges the larger and smaller monotone statistics up to one, while `CF` exceeds \(2\sqrt N\) in both. This is a finite comparison.

[P][C] For every row, `cycles.txt` gives the exact fixed labels, cuts, multiplicities in lengths \(1,2,4,\ldots,N\), and cycles ordered by minimum, with length and within-cycle inversion count. At the byte offset on that row's header in `links.bin`, access zero-based \(i>j\) at relative offset \(4(i(i-1)/2+j)\) as an unsigned little-endian 32-bit integer. Reflect and put zero on the diagonal. This is the full linking matrix for either direction. The replay checks directional equality in (6) for every pair and \(I=2\sum L+\sum I_{\rm self}\). The binary appendix avoids printing millions of entries. The degree formulas use integer counters with maximum \(N^2\) for pairs, and 64-bit arithmetic for triples.

[P][C] The six triple counts at depth 14 follow. `grid4` is the largest \(|16\,\#\text{cell}-N|\) on the \(4\times4\) grid. `patterns.txt` supplies every depth (zero placeholder for the grid at \(t=1\)). For each middle entry multiply its left-smaller by right-larger counts for 123, and left-larger by right-smaller for 321. Two larger entries to the right of the first give 123 or 132. Two smaller give 312 or 321. Subtraction from the middle-peak and middle-valley totals gives the remaining counts. Replay checks all six directly through depth 6. Transposition sends a pattern to its inverse.

<!-- exact triples.txt -->
```text
map t 123 132 213 231 312 321 grid4
3+ 14 124618476168 121521078591 125327532974 121648217872 120042616424 119715617555 816
3- 14 119782115976 121715912604 120042616424 121454580170 125327532974 124550781436 816
3d5 14 120129565212 120323584747 122444558074 123867663454 122656604550 123451563547 928
5+ 14 122638222868 121241385967 123487369830 121981549718 121783352662 121741658539 400
CF 14 127450972352 117967172864 122858959840 115117533294 124777174738 124701726496 1152
```

## 168.1. The marked local limit and the empirical law

**Theorem 168.1 [P].** Let \(q\ge3\) be odd and \(d\ne0\) integral, fixed. Compose functions rightmost first. Mark the affine permutations \(a(x)=x/2,\ b(x)=(qx+d)/2\), using capitals for inverses. For primes \(p\nmid 2qd\), take their undirected Schreier multigraph, with a loop contributing twice, and adjacency \(A_p=U_a+U_a^*+U_b+U_b^*\). Its rooted marked radius-\(R\) balls agree, except at \(O_{R,q,d}(1/p)\) of vertices, with those of
\[
             G=d\mathbb Z[1/(2q)]\rtimes\langle 2,q\rangle .
\]
The normalized eigenvalue counting laws converge weakly to the identity spectral law \(\mu\) of the same sum on the group. Joint traces of fixed words also converge. For fixed \(q,d\) all sufficiently large primes allow a bad fraction bound of \(p^{-1}\sum_{l=1}^{2R+1}4^l\) at each fixed radius.

**Proof.** [P] The translations in the generators lie in the displayed additive group. The slopes generate \(\langle2,q\rangle\), with independent exponents by parity and unique factorization. The commutator \(ab(ba)^{-1}\) is translation by \(-d/4\). Conjugating multiplies translation lengths by the slopes, and integer sums give the full displayed translation group. Removing the shift from each generator now yields the split group.

Clear denominators in all nonidentity words through length \(2R+1\). Each resulting fixed-point equation is a nonzero integer linear polynomial or a nonzero constant. Exclude the finitely many primes annihilating both coefficients of any of them. Each remaining equation has at most one solution. Their union controls all unintended identifications between two paths of length at most \(R\), and also every extra edge between such endpoints. Group identities hold on every residue. This proves the marked claim. Enlarging the constant covers the finitely many exceptional admissible primes. The trace of a permutation counts fixed vertices, giving convergence also for each prescribed word. The bound is for fixed multipliers and offsets.

The adjacency norm is at most 4 by the four unitary summands. The normalized eigenvalue moments converge to the closed-word counts \(m_j=\langle\delta_e,A^j\delta_e\rangle\). These are the moments of the bounded self-adjoint operator's identity law. Equivalently, one can define the law by these limits on the compact interval. Polynomial approximation extends convergence to continuous functions. Explicitly, after rescaling to \([0,1]\), average the function at \(J/n\) with \(J\) binomial \((n,x)\). These are polynomials and converge uniformly by uniform continuity and variance \(\le1/(4n)\). Thus the limits determine a unique law. The homomorphism taking both generators to 1 modulo 2 exists by using the negative 2-exponent of the slope. It flips the adjacency sign on multiplying each vertex basis vector by its color sign. Hence \(\mu\) is symmetric and all odd moments vanish. Finite graphs can have loops and odd moments. ∎

## 168.2. Free cumulants, colored defects and a short-word census

[P] Use noncrossing partitions of positions on a circle (two blocks cannot alternate at four positions). Their moment expansion assigns one cumulant to each block in inherited order. This uniquely defines multilinear cumulants recursively since the one-block term occurs once. For a single variable put \(M(x)=\sum_{j\ge0}m_jx^j\), \(m_0=1\). The block of position one has \(r\) positions and leaves \(r\) independently partitioned gaps. Thus
\[
       M=1+\sum_{r\ge1}\kappa_r x^r M^r,\qquad
       \kappa_n=m_n-\sum_{r<n,\ r\ge1}\kappa_r[x^{n-r}]M^r.      \tag{9}
\]
This is triangular noncrossing inversion with no approximation. Writing \(G(z)=z^{-1}M(z^{-1})\) and \(R(w)=\sum_{r\ge1}\kappa_r w^{r-1}\) gives \(G^{-1}(w)=1/w+R(w)\) by substitution, as formal series at infinity and zero.

**Proposition 168.2 [P].** Both individual generators have infinite order. Each \(U+U^*\) therefore has the arcsine moments \(\binom{2l}l\) at even orders and zero at odd orders by counting balanced signs. These are also the moments of \(2\cos\theta\) for uniform angle by exponential expansion. The binomial series gives
\[
 G(z)=(z^2-4)^{-1/2},\quad R(w)=\frac{\sqrt{1+4w^2}-1}{w},
 \qquad \kappa_{2l}=2(-1)^{l-1}\frac1l\binom{2l-2}{l-1}.
\]
For the free group the two-variable expansion has no mixed blocks, so the sum has twice these cumulants, the 4-regular tree or KM law.

**Proof of the last assertion.** [P] In a free group, consecutive alternating centered polynomials in the two variables have trace zero. Each centered factor is a linear combination of nonzero powers of its own generator. Their product reduces to a nonempty word. The moment formula allowing only monochromatic noncrossing blocks has the same property. Indeed partition the letter string into alternating monochrome runs. In each partition some run has no block meeting both that run and another run. If any block connects different runs, choose a pair of connected positions with shortest span among all such pairs. A whole intervening run lies between them. Its letters cannot connect to another run strictly inside that span by minimality, nor outside it by noncrossing, nor to the bounding block by minimality or color. Otherwise every run is isolated already. Expanding the centered runs cancels precisely by inclusion-exclusion over the nonempty set of isolated runs. Inserting a deleted run with an internal noncrossing partition preserves noncrossing. Constants can be dropped and arbitrary polynomials follow by linearity. The two rules agree on single colors and on general strings by expanding the centered product and using shorter strings. Uniqueness of cumulants proves the assertion. ∎

**Theorem 168.3 [P][C].** The first nonzero mixed order of the limiting pair \(U_a+U_a^*, U_b+U_b^*\) is exactly 10 for \(q=3\), and 12 for every odd \(q\ge5\). At that first order, the value for each color string is the number of corresponding oriented identity words of shortest reduced length. In particular the sum is 20 at three, 48 at five and seven, and 24 for every odd \(q\ge9\). The following census proves exhaustiveness for an infinite range of \(q\). The first mixed order is exactly the girth of the group. The order statement therefore restates the shortest-relator theorem of [Dossier #48](./diophantine-geometry-and-affine-group.md), §164.3, which is rederived here. The cumulant values and the sign change at order 12 are new (`E2`).

**Proof.** [P] A relation must have zero net number of both \(a\) and \(b\), by its slope. Cancel inverse neighbors and cyclically strip inverse ends. In a shortest nonempty reduced relation there is no stripping. To test any balanced cyclically reduced string keep a slope \(2^i q^j\) of its prefix. Appending a lowercase letter decreases \(i\) by one, appending \(B\) first lowers \(j\) by one, and the translation increment divided by \(d\) is \(+2^i q^j\) for \(b\), \(-2^i q^j\) for \(B\), zero otherwise, **at this intermediate stage**. Then a capital increases \(i\) by one and \(b\) increases \(j\) by one. These steps are just right composition. Multiply the sum by \(2^{12}\), remove the lowest Laurent power and integer content, and retain the polynomial in \(q\). It is either zero identically or has nonzero constant term, so every integral root divides that term.

[C] `words.py` enumerates all four continuations except immediate inverse, through length 12. A prefix of length \(l\) with exponent imbalances \(u,v\) can be discarded if \(l+|u|+|v|>12\) because a letter reduces the sum by at most one. Keep balanced strings with no cyclic cancellation, and minimize over rotations and inverse rotations for representatives. Direct orbit cardinalities are checked. The 598 classes give exactly the rows marked by a root in the certificate. The coefficient list is ascending. The zero polynomial is the universal class. This is an integer-divisor exhaustion, with no sampling assumption for large multipliers.

[P] Write \(r_j\) for the number of reduced identity strings of length \(j\), including \(r_0=1\). In length 12 supplement the cyclic census with \(2r_{10}\), since a length-10 cyclic core allows two exterior letters without cancellation. Shorter nonempty cores do not occur. Let \(u_{n,j}\) be the number of free-tree walks of length \(n\) to a specified vertex of radius \(j\). The initial row is \(\delta_{0,j}\), and
\[
 u_{n+1,0}=4u_{n,1},\qquad u_{n+1,j}=u_{n,j-1}+3u_{n,j+1}\ (j\ge1),
 \qquad m_n=\sum_{j=0}^n r_j u_{n,j}=4^n p_n(e,e).
\]
The first two equations count the last step. The third partitions all words by their unique free reduction. This gives the full sequence with \(r_j\) obtained by the word test at each length, extending the clearing exponent accordingly.

For each prescribed color string, expanding in signs gives the same moments as on the free tree below the girth. At the girth all extra contributions are reduced relations using both colors. Every proper partition in cumulant inversion involves only shorter strings, so the entire excess goes to the mixed one-block cumulant. Summing over colors is valid by multilinearity. At \(q=3\), \(m_{12}-m_{12}^{KM}=840\). The order-10 defect contributes \(12\cdot4\cdot20=960\) through the partitions of sizes 10 and 2 (the two-block of size two must be adjacent on the circle). Hence the order-12 cumulant difference is **\(-120\)**. It would be incorrect to count only new relations at that order. ∎

## 168.3. Inverse trees and exact spectral data

[P] Take the undirected first-hit tree rooted at 1. Its children at \(y\) are \(2y\) and \((2y-d)/q\) if integral and positive, excluding 1 itself. The odd quotient is automatically odd. In the polynomial case the children are \(zy\) and \((zy+1)/(1+z)\) when divisible, again excluding 1. Each child has a unique image and first-hit depth one larger, proving this is a tree. The rule suppresses the return edge of the root, including a possible self-loop. The root spectral measure uses the root vector state. It needs no tracial assumption for the one-variable recursion (9).

[P] A return of length \(2l\) uses only the first \(l\) levels. Equivalently the even return series \(H_y(x)\) in half-lengths within the descendant tree satisfies \(H_y=(1-x\sum_{v\ {\rm child}}H_v)^{-1}\) by splitting successive first excursions. For a full rooted \(b\)-ary tree this solves \(H=1+bxH^2\), giving \(m_{2l}=b^l\binom{2l}l/(l+1)\) by the square-root expansion and only \(\kappa_2=b\) nonzero by (9). The KM root has four children with ternary descendants. The actual root width sequences differ from these regular models.

[C] `spectra.txt` gives the cyclic census, reduced counts, moment and cumulant rows, the full nonzero first mixed lists (lowercase denotes colors irrespective of sign), and depth-7 first-hit calculations. Ranges in square brackets **include the last even order**. Odd entries are zero. `spectrum.py` propagates integer walk counts on the actual truncated trees through step 14. The polynomial inverse uses exact polynomial long division.

<!-- exact spectra.txt -->
```text
length balancedCyclicWords classes
2 0 0
4 8 1
6 24 2
8 216 14
10 1520 76
12 12080 505
root representative orbit primitivePoly(ascending)
3 AAbaBABaab 20 -3,1
5 AAABabbaBBab 24 -5,1
7 AAAbaabABaaB 24 7,-1
3 AABabAbaBBab 24 -3,1
3 AABabbaBaBAb 24 -3,1
3 AAbaBBABaabb 24 -6,-1,1
3 AAbbABabaBaB 24 3,-1
all ABAbaBabABab 24 0
q reduced10 reduced12 m[0:12:even] k[2:12:even] mixedTotal[10,12]
KM 0 0 1,4,28,232,2092,19864,195352 4,-4,8,-20,56,-168 0,0
3 20 160 1,4,28,232,2092,19884,196192 4,-4,8,-20,76,-288 20,-120
  first mixed aabaababab=2 aabababaab=2 abaabaabab=2 abaabababa=2 ababaabaab=2 abababaaba=2 baabaababa=2 baabababaa=2 babaabaaba=2 bababaabaa=2
5 0 48 1,4,28,232,2092,19864,195400 4,-4,8,-20,56,-120 0,48
  first mixed aaababbabbab=2 aababbabbaba=2 abaaababbabb=2 abababababab=12 ababbabbabaa=2 abbabaaababb=2 abbabbabaaab=2 baaababbabba=2 babaaababbab=2 babababababa=12 babbabaaabab=2 babbabbabaaa=2 bbabaaababba=2 bbabbabaaaba=2
7 0 48 1,4,28,232,2092,19864,195400 4,-4,8,-20,56,-120 0,48
  first mixed aaabaababaab=2 aabaaabaabab=2 aabaababaaba=2 aababaabaaab=2 abaaabaababa=2 abaabaaabaab=2 abaababaabaa=2 ababaabaaaba=2 abababababab=12 baaabaababaa=2 baabaaabaaba=2 baababaabaaa=2 babaabaaabaa=2 babababababa=12
>=9 0 24 1,4,28,232,2092,19864,195376 4,-4,8,-20,56,-144 0,24
  first mixed abababababab=12 babababababa=12
tree widths0..7 m[0:14:even] k[2:14:even]
3+ 1,1,1,1,2,3,4,5 1,1,2,5,15,53,214,951 1,0,0,1,1,4,11
3- 1,1,1,2,2,3,3,5 1,1,2,6,22,89,380,1679 1,0,1,0,2,-2,4
3d5 1,1,1,1,1,2,2,3 1,1,2,5,14,43,144,522 1,0,0,0,1,0,2
5+ 1,1,1,1,2,2,2,2 1,1,2,5,15,52,199,809 1,0,0,1,0,1,2
CF 1,1,2,3,5,7,11,17 1,1,3,12,55,274,1446,7964 1,1,1,1,2,7,24
binary 1,2,4,8,16,32,64,128 1,2,8,40,224,1344,8448,54912 2,0,0,0,0,0,0
ternary 1,3,9,27,81,243,729,2187 1,3,18,135,1134,10206,96228,938223 3,0,0,0,0,0,0
KM 1,4,12,36,108,324,972,2916 1,4,28,232,2092,19864,195352,1970896 4,-4,8,-20,56,-168,528
```

[C] Finite primes need separate rows, since \(q\ge9\) does not specify a residue class. In `finite.txt` and `finiteK.txt` all **436** pairs of one of the three primes and \(1\le q\bmod p<p\) are included, with \(d=1\) by conjugacy. Each row starts with \(p,q\bmod p\), followed respectively by the 13 integer traces or 12 normalized cumulants as reduced fractions. `sample.txt` gives both for the selected rows. For a compact exact comparison, the traces are printed here. Divide each by \(p\) before using (9).

<!-- exact selected.txt -->
```text
p q tr0,...,tr12 (divide each by p)
101 3 101 4 416 64 3048 1024 27128 16314 271928 259876 2993356 4150150 35741256
101 5 101 4 416 64 3048 1024 27128 16384 271928 262144 2991336 4194304 35668152
101 7 101 4 416 64 3048 1024 27128 16384 271928 262126 2991336 4193094 35663688
101 9 101 4 416 64 3048 1024 27128 16384 271928 262144 2993356 4194304 35745720
139 3 139 4 568 64 4112 1024 35944 16384 351424 262144 3748948 4196702 43194128
139 5 139 4 568 64 4112 1024 35944 16384 351424 262144 3746168 4194304 43087376
139 7 139 4 568 64 4112 1024 35944 16384 351424 262144 3746168 4194304 43091384
139 9 139 4 568 64 4112 1024 35944 16384 351424 262144 3748948 4194304 43184120
199 3 199 4 808 64 5792 1024 49864 16384 476944 262144 4941988 4194304 54965648
199 5 199 4 808 64 5792 1024 49864 16342 476944 260632 4938008 4158004 54812816
199 7 199 4 808 64 5792 1024 49864 16384 476944 262144 4937988 4194700 54811232
199 9 199 4 808 64 5792 1024 49864 16384 476944 262144 4938008 4194304 54806456
```

[P][C] `finite.c` uses inverse pairs of permutations with multiplicities. At vertex \(x\) store \(v_j=A_p^j\delta_x\) through \(j=6\). Then sum \(\langle v_{j-1},v_j\rangle,\|v_j\|^2\) over all \(x\) for successive odd and even traces. Entries are at most \(4^6\), products at most \(4^{12}\), and the full traces are at most \(199\cdot4^{12}\), within the respective signed 32-bit and 64-bit types used. In particular the sample first moments are \(4/p\), unlike the limit. This holds when \(q\not\equiv2\bmod p\). If \(q\equiv2\bmod p\), then \(b\) has no fixed point and the first trace is 2. There is no assertion of exact finite-\(p\) freeness.

## 168.4. An exact double-logarithmic edge exponent

**Theorem 168.4 [P].** For every fixed odd \(q\ge3\) and nonzero \(d\) there are positive constants \(c_q,C_q\) such that for \(0<\varepsilon\le1\),
\[
 e^{-C_q/\sqrt\varepsilon}\le
 E(\varepsilon):=\mu([4-\varepsilon,4])
 =\mu([-4,-4+\varepsilon])
 \le e^{-c_q/\sqrt\varepsilon}.
\]
In particular \(\log|\log E(\varepsilon)|/\log(1/\varepsilon)\to1/2\). This specifies the exponent, without positing an asymptotic coefficient in the exponential.

**Proof, part I. Independent return bounds.** [P] We give the inputs directly, so the use of the return order recorded in [R: [`docs/STATUS.md`](../../docs/STATUS.md), Test 191, Continent 164; [Dossier #48](./diophantine-geometry-and-affine-group.md) §164.4] does not require importing its proof. The lower bound below is the same killed-walk argument as in Dossier #48 (`E2`).

For the lower bound on \(p_{2n}\), keep the net \(a,b\) counts \(u,v\) of the first \(n\) letters in \([-m,m]^2\), \(m=\lceil n^{1/3}\rceil\). The killed walk on this square has a nonnegative eigenfunction \(\cos(\alpha u)\cos(\alpha v)\) with eigenvalue \(\cos\alpha,\ \alpha=\pi/(2m+2)\). This follows by adding cosines and using zero boundary one step outside. The function is at most one, equal to one at the origin. Survival thus has probability at least \((\cos\alpha)^n\ge e^{-C n/m^2}\), using \(-\log\cos x=\int_0^x\tan y\,dy\le x^2\) on \([0,\pi/4]\) since \((\tan y)'\le2\).

Each surviving prefix slope is \(2^{-u-v}q^v\). Each translation increment divided by \(d\) is zero or that slope times \(1/2\) or \(-1/q\). Hence the final translation divided by \(d\) has denominator dividing \(2^{2m+1}q^{m+1}\) and absolute value at most \(n2^{2m}q^m\). Including the \((2m+1)^2\) slopes there are at most \(\exp(O_q(m+\log(2n)))\) endpoints. By symmetry the return at time \(2n\) is the sum of squared \(n\)-step masses. Cauchy–Schwarz on the surviving masses gives \(p_{2n}\ge\exp(-C_q n^{1/3})\).

For the upper bound we give an independent Hilbert-space argument. The ball of radius \(l\) has at least \(2^l\) elements. Indeed the positive words of length \(l\) have slopes fixing the number of \(b\)'s. For equal counts their chronological translation numerators after clearing \(2^l/d\) differ at the first differing bit by \(2^i\) times an odd integer modulo \(2^{i+1}\). Earlier terms have identical later counts, so no cancellation is possible.

Let \(P\) denote spectral projection onto \([4-\delta,4]\), \(f=P\delta_e\), \(E=\|f\|_2^2=E(\delta)\). Translations commuting with adjacency send \(f\) to \(P\delta_g\). For these translations \(S_s\),
\[
          \tfrac12\sum_{s=a,A,b,B}\|S_sf-f\|^2
                  =\langle f,(4-A)f\rangle\le\delta E .
\]
To justify the side of multiplication, take adjacency by left translations. The real kernel \(f(g)\) is symmetric under inversion, since the projection is self-adjoint and commutes with right translations. Thus the left and right step energies coincide by inversion. Equivalently all these identities follow by first taking real polynomials of the adjacency and then approximating the spectral indicator by bounded continuous ramps and polynomials in the scalar \(L^2(\mu)\) norm. In that construction \(\|f\|^2=E\) and \(f(e)=E\). The sharper pointwise estimate below uses the projection identity \(\langle P\delta_g,f\rangle=f(g)\), obtained also by taking the same limits in the two polynomial factors.

For \(|g|\le l=\lfloor1/(2\sqrt{2\delta})\rfloor\) the telescoping bound gives \(\|P\delta_g-f\|\le\sqrt E/2\). Thus \(|f(g)|\ge E/2\), so \(E\ge2^l E^2/4\). This gives \(E(\delta)\le\exp(-c/\sqrt\delta)\) for small \(\delta\), with the bound extended to 1 using symmetry \(E(\delta)\le1/2\). Splitting the normalized moment at \(|x|=4-\delta\) gives
\[
 p_{2n}=\int (x/4)^{2n}\,d\mu(x)
 \le 2E(\delta)+ e^{-n\delta/2}.
\]
Taking \(\delta=n^{-2/3}\) proves \(p_{2n}\le\exp(-c_q n^{1/3})\) after adjusting constants for bounded \(n\) (return is strictly less than one).

**Part II. Two-sided inversion using only the return bounds.** [P] Write \(e^{-C n^{1/3}}\le p_{2n}\le e^{-c n^{1/3}}\). Symmetry and the two elementary interval estimates give
\[
 2E(\varepsilon)(1-\varepsilon/4)^{2n}\le p_{2n}
 \le 2E(\varepsilon)+e^{-n\varepsilon/2}.
\]
For the upper tail take \(n=\lfloor a\varepsilon^{-3/2}\rfloor\) with \(a>0\) small. For sufficiently small \(\varepsilon\), \(n\ge(a/2)\varepsilon^{-3/2}\) and
\[
 \log(2E(\varepsilon))\le
 [-c(a/2)^{1/3}+2a/3]\varepsilon^{-1/2}
\]
by \(-\log(1-\varepsilon/4)\le\varepsilon/3\). Choose the bracket negative. For the lower tail take \(n=\lceil b\varepsilon^{-3/2}\rceil\) with \(b/2>C(b+1)^{1/3}+\log2\). Then the outside term costs at most half the lower return bound and
\(E(\varepsilon)\ge\tfrac14\exp[-C(b+1)^{1/3}/\sqrt\varepsilon]\).
Absorb constants as before. This proves the claim with no density or regular variation hypothesis. ∎

**Comparison [P].** For the 4-regular tree, the descendant resolvent series satisfies \(h=(z-3h)^{-1}\) by excursion decomposition. Taking the branch \(h\sim1/z\) gives
\[
 G=(z-4h)^{-1},\qquad h=(z-\sqrt{z^2-12})/6 .
\]
Consequently the density is \(2\sqrt{12-x^2}/(\pi(16-x^2))\) on \(|x|\le2\sqrt3\), zero outside. Indeed \(-\Im G(x+i\eta)/\pi\) is the convolution with \(\eta/(\pi(x^2+\eta^2))\). Its integral against a compactly supported continuous test function tends to the law by splitting the kernel at any fixed small distance. The quadratic branch is continuous up to the real axis from above and the denominator has no zeros there (the candidates \(\pm4\) fail the chosen branch), giving the claimed boundary density by local bounded convergence. The series identity extends from infinity by analytic continuation in the upper half-plane. The integrated edge order is \(\varepsilon^{3/2}\) at its own edge and zero near 4. For \(\mathbb Z^2\) expansion and integration over the uniform angle torus count precisely returns via \(2\cos u+2\cos v\). The deficit from 4 is \(u^2+v^2+O((u^2+v^2)^2)\) near its unique maximum, giving area fraction \(\varepsilon/(4\pi)+O(\varepsilon^2)\) by disk comparison. These are three different edge regimes. The group law for fixed \(q\) is independent of the nonzero offset. No claim transfers its Lifshitz exponent to the inverse tree, to the polynomial rule, or to finite primes at a shrinking scale.

## 168.5. The incidence metric, including its normalization

[P] A choice of edge representation is essential. Replace each undirected edge by two darts \(v\to w,w\to v\), with counting measure, including copies for parallel edges. Put \(df(v,w)=f(w)-f(v)\), represent the vertex algebra on vertices by multiplication and on darts by multiplication at the **tail**, and set
\[
            D=\begin{pmatrix}0&d^*\\ d&0\end{pmatrix}
 \quad\text{on }\ell^2(V)\oplus\ell^2(\vec E).
\]
For bounded degree \(\Delta\), \(\|d\|\le2\sqrt\Delta\) by summing squared differences. The lower commutator block sends \(\xi\) to \((f(w)-f(v))\xi(w)\). Its columns have disjoint supports, and the upper block is minus the adjoint for \(\bar f\). Thus
\[
 L_D(f)=\|[D,\pi(f)]\|=\sup_v\sqrt{E_v(f)},\qquad
 E_v(f)=\sum_{w\sim v}|f(w)-f(v)|^2 .
\]
Loops cost zero. With a single arbitrary orientation and tail action the column norm counts only incoming edges, so the undirected formula in the question would not follow. The edge maximum \(L_\infty(f)=\sup_{v\sim w}|f(w)-f(v)|\) is a different seminorm.

[P] On an infinite graph the bounded \(D\) does **not** have compact resolvent, since an invertible compact resolvent with bounded inverse would make the identity compact. This is a metric construction, or a finite spectral triple. For countable locally finite graphs one may add a real diagonal multiplication \(W\) with entries tending to infinity in an enumeration of both bases. It commutes with this representation, whose bounded multipliers preserve the diagonal domain. The diagonal operator is self-adjoint there, and addition of bounded self-adjoint \(D\) preserves the adjoint domain by subtracting the bounded summand in the adjoint definition. For imaginary parameter \(iR,\ R>\|D\|\), the inverse factors into the compact diagonal resolvent (a norm limit of finite truncations) and a bounded inverse by geometric series. This gives a compact-resolvent realization with exactly the same seminorm.

**Theorem 168.5 [P].** On a connected component, let \(L=d_{\rm graph}(x,y)\), \(k=\lceil L/2\rceil,\ h=\lfloor L/2\rfloor,\ P_L=\sqrt{k^2+h^2}\). Then
\[
 d_\infty=L,\qquad L/\sqrt\Delta\le d_D(x,y)\le P_L\le L
\]
for nontrivial components. The upper bound is attained on every tree. The lower factor is sharp even on simple graphs. Distinct components have infinite distance.

**Proof.** [P] Maximize \(f(y)-f(x)\) over real bounded potentials with seminorm at most 1. A phase and real part suffice for complex functions. Clipped distance from \(x\) attains the edge maximum by the triangle inequality and gives the lower bound on rescaling. On \(K_{2,\Delta}\) with \(\Delta\ge2\), the two vertices on the small side have distance 2. The sums of their absolute differences to the middle vertices are each at most \(\sqrt\Delta\), proving the reverse bound \(2/\sqrt\Delta\) by averaging. A single edge handles \(\Delta=1\). Constants on components prove the disconnected case.

Take a geodesic and let \(a_i\) be successive absolute increments. Then \(a_i^2+a_{i+1}^2\le1\). For \(L=2h\), disjoint pairs give \(h\sqrt2\) and constant \(1/\sqrt2\) attains it. For \(L=2h+1\), \(h\ge1\), weight the pair inequalities starting at \(2j-1,2j\), respectively, by
\((h-j+1)/(hk),j/(hk)\) for \(1\le j\le h\). They sum to 1 and give
\[
       \sum_{\rm odd}a_i^2/k+\sum_{\rm even}a_i^2/h\le1.
\]
Weighted Cauchy–Schwarz gives \(P_L\), attained by the alternating \(k/P_L,h/P_L\). The cases \(L=0,1\) are immediate. On a tree extend this path potential constantly along each attached branch. This preserves all vertex budgets, even at forks, and is bounded. ∎

[P] For a first-hit vertex \(v\) of depth \(L\), \(d_D(1,v)=P_L\), exactly \(L/\sqrt2\) at even depth and \(\sqrt{(L^2+1)/2}\) at odd depth. The free unit-edge resistance to \(v\) is \(L\), since each path edge is a cut carrying unit flow and zero elsewhere attains energy \(L\). This statement uses finite subtree exhaustion with free boundary, not a wired connection through infinity. [R: [`docs/STATUS.md`](../../docs/STATUS.md), Test 179, Continent 152] The certified resistance from the `3+` root **to infinity** lies in \([5.80823909,5.80823910]\). That row also carries an external-review flag on a branching-number lower bound, which this value does not use (`E1`). It is a different experiment from either of the preceding two-point distances.

**Theorem 168.6 [P], cycles.** On a simple cycle let the two arcs have lengths \(1\le L\le M\). The answer is \(L/\sqrt2\) if \(L=M\), \(2/\sqrt5\) if \((L,M)=(1,2)\), and \(P_L\) otherwise.

**Proof.** [P] Equal arcs give total squared increment at most \(L\) after adding the \(2L\) vertex inequalities. The total absolute increment is at least twice the potential gap. Cauchy–Schwarz and equal slopes give equality. On a triangle a gap \(a\) leaves at most \(\sqrt{1-a^2}\) on each of the two other edges. Hence \(a\le2\sqrt{1-a^2}\), attained by splitting the gap equally. For \(L=1,M\ge3\), put one unit on an internal long edge and zero on both end edges of that arc. For even \(L\), extend by constant long-arc slope \(P_L/M\). For \(L=2h+1\ge3\), use the optimal short increments and give both long-arc end edges \(h/P_L\), the others \(1/\sqrt2\). These respect all budgets, and the long arc has capacity at least \(2h/P_L+2h/\sqrt2\ge P_L\), since \((2h^2+1)^2\le2h^2(2h^2+2h+1)\) for \(h\ge1\). Scale the whole long arc down to the same gap. ∎

## 168.6. An exact finite graph formula with explicit error control

**Theorem 168.7 [P].** For any finite connected component, \(x\ne y\), let \(\lambda_v\ge0,\sum\lambda_v=1\). Give each copy of edge \(uv\) conductance \(\lambda_u+\lambda_v\), and let \(Q(\lambda)\) be its Laplacian, ignoring loops. A subscript on a determinant here deletes the indicated rows and columns. Then
\[
 d_D(x,y)^2=
 \left[\max_{\lambda}\mathcal C_{xy}(\lambda)\right]^{-1},
 \quad
 \mathcal C_{xy}(\lambda)=
 \frac{\det Q_{\{x\}}(\lambda)}{\det Q_{\{x,y\}}(\lambda)}          \tag{10}
\]
with continuous extension at singular weights. Thus one can also take the infimum of the corresponding effective resistances. For a formula without continuous optimization let \(C_j\) be the largest such ratio for positive integers \(a_v\) summing to \(2^j\), with \(\lambda_v=a_v/2^j\), for \(2^j\ge |V|\). Then
\[
  \frac{1}{C_j+2\Delta |V|\,2^{-j}}
       \le d_D^2\le\frac1{C_j},
 \qquad
 d_D^2=C_{j_0}^{-1}
      -\sum_{j\ge j_0}(C_j^{-1}-C_{j+1}^{-1}) .                 \tag{11}
\]
Every term is an explicitly bounded finite rational calculation. This is an exact convergent formula for all pairs, without a claim of efficient enumeration.

**Proof.** [P] Normalize \(f(x)=0,f(y)=1\). Clipping to \([0,1]\) only helps, so the minimum \(m\) of \(\max_v E_v(f)\) exists and is positive. Homogeneity gives \(d_D^2=1/m\). At a minimizer the convex hull of the active gradients in the free coordinates contains zero. Otherwise the closest point to zero in that compact hull has positive inner product with every active gradient (differentiate along each segment). Moving slightly opposite it lowers every active quadratic and the others stay strictly below \(m\), a contradiction. The minimizer is global even in unrestricted coordinates by clipping. A convex combination with zero gradient therefore minimizes the corresponding weighted sum of quadratics, by expansion into linear and nonnegative quadratic terms. Its value is \(m\), while any other weights have minimum at most \(m\).

The weighted energy is exactly \(\sum_{uv}(\lambda_u+\lambda_v)(f(u)-f(v))^2\) over undirected copies. With positive weights the interior matrix is positive definite since zero Dirichlet energy forces a constant. Eliminating the interior variables in the \(x\)-grounded matrix leaves the scalar minimum at \(y=1\), and block elimination gives the determinant ratio (empty determinant 1). The clipped formula is \(\Delta\)-Lipschitz in weight \(\ell^1\), since each clipped energy is at most \(\Delta\), so it extends even if the support disconnects. To approximate a simplex point, take \(a_v=\max(1,\lfloor2^j\lambda_v\rfloor)\). If their sum is too large, decrement only coordinates above one until exact. If too small, increment coordinates with deficits, at most once each. The total positive deviation is at most \(|V|\) in either case. This proves (11) by nesting the grids and telescoping. ∎

**Specializations [P][C].** For \(G_p=S_p\) use one undirected copy \(\{i,i/2\}\) and one \(\{i,(qi+d)/2\}\) for each residue in (10). It is connected since a nonzero commutator translation generates the additive prime field. For \(G_N^+\) insert the consecutive pairs and internal graph pairs once each. Thus (10)–(11) specify every entry even when the shortest path is far from optimal as a potential. The following closed evaluations illustrate both normalization and multiplicity.

* For \(q=3,d=1\), \(p=101,139,199\), \(d_D(0,1/2)=1,\ d_D(1,2)=1/\sqrt2\) (the argument \(1/2\) is modular). At \(p=5\) the respective values are \(1/\sqrt2,1/\sqrt3\). For the listed endpoints joined by \(m\) parallel edges the upper bound is \(1/\sqrt m\). Assign trial values 0 and 2 to the endpoints and their other neighbors on the respective sides, 1 elsewhere. [C] The sides are disjoint and the maximum squared vertex budget is exactly \(4m\) in every case.
* For `3+` fusion, \(d_D(1,2)=1\) for \(N\ge2\), since 1 is a leaf. For \(N=3\) also \(d_D(2,3)=1\). For **all \(N\ge4\)**, \(d_D(2,3)=2/\sqrt5\). The triangle \(2,3,4\) gives the upper bound. Put \(f(1)=f(2)=0,\ f(4)=1\), all other values 2. Vertex 2 has neighbors \(1,3,4\), and 3 has only 2 and 4 at other potentials. Their energies are 5. Vertex 4 has at most four unit differences (neighbors among \(2,3,5,8\)), all remaining vertices have energy at most one. This proves sharpness independently of the sample check.

[P] The formulas show why one cannot just divide graph distance by the square root of a local degree. They do not reduce the whole commutator metric to a fixed-radius observable.

## Joint red-team audit and disposition

### Controls [P][C]

* **`3+`.** The observed root is in its trivial orbit. An alleged second basin or escaping start is absent from this tree by definition. Its low-bit strings still have unique lifts. The direct argument for (2) uses no stopping theorem.
* **`3-`.** The modular matrices and all their metric spaces are isomorphic to the plus case under negation. The parity permutation is changed by reflection of the input tail, a detectable finite change, yet the limiting law and genus constant agree. The cycles of 5 and 17 survive all those common conclusions.
* **`3d5`.** Scaling the two modular generators changes no data at admissible primes. The finite split pattern and rooted tree distinguish it. It has a positive orbit through 187 missing 1.
* **`5+`.** The first mixed order moves and the fair logarithmic multiplier changes sign, but the two limit exponents in (2) for integer plots and Theorem 168.4 still apply. The cycles of 13 and 17 are certified. [H] No escaping positive integer for this exact map is assumed.
* **`CF`.** [P] For offset 1 every nonzero polynomial eventually reaches 1. Each even step lowers degree and each odd step preserves it for positive degree. An infinite odd tail forces \(f=1\), since \(T(f)+1=(1+z)(f+1)/z\) on odds, decreasing the finite \(z\)-valuation of \(f+1\) until parity changes. Nonzero inputs never map to zero. [C] Other offsets 13, 31, 35 display the cycles below. The first two examples through 1 illustrate nontrivial periodicity. For every odd polynomial offset \(d\ne1\), the polynomial \(d\) itself is also a fixed point disjoint from 1, by substitution. Offset 35 has a disjoint cycle through 7. The carry-free proof of (2) survives them. [P] This ring does not have the integer affine model of Theorem 168.1. In fact commutators of affine units over \(\mathbb F_2(z)\) are translations, so their squares are identities. Here the commutator of the two branches is nonzero since their translations in opposite products are \(1/z^2\) and \(1/z\). Its square gives a reduced length-8 relation, separating even the marked return test from the integer groups.
* **Sparse escape and two edits.** [P] Section 167.5 gives exact constructions, including the distinction between a bounded edit and a large slot swap. Any finite collection of root moments and low-depth plots can be preserved by moving the slot swap or the escape seed far enough away. Equation (2) still holds for their empirical forward plots. The tree distance formula holds on any resulting first-hit tree. One cannot infer exact equality of all edited braid data or a two-generator modular action from these facts.

### Theorem M, all requested rows

[R: [`docs/STATUS.md`](../../docs/STATUS.md), Tests 53–54, 59–60, 64, 76–77, 93–95, the C91–92 records, Tests 133, 138, 153 and 191] The labels below are operational checks against the barrier descriptions in the status ledger. They are not additional axioms or a claim that every imaginable use of these subjects has been ruled out.

* **F0, generality of the rule.** [P] The vertex-budget formulas apply to arbitrary graphs. The exact representation in (1) uses the two specified branches, but no argument here verifies termination merely from having an affine or programmable description. No undecidability result about the fixed target follows.
* **F1, sign and offset.** [P] The affine group, every marked modular operator at admissible primes and its graph metric are unchanged by scaling. Fixed point counts of the parity permutation and the root moments separate some controls. Their differences do not amount to an exclusion inequality.
* **F2, finite defects.** [P] The two-site bounded cycle changes no limiting empirical plot. A high swap leaves arbitrarily long prescribed root data and plot prefixes unchanged. Even finite operator changes are dangerous for a trace argument. Changing \(b\) rows gives rank at most \(b\), and for bounded norms the difference of normalized \(j\)-th traces is \(O_j(b/N)\) by telescoping, since each summand has that rank and bounded norm. This last estimate presupposes a common finite matrix model.
* **F3, local congruences and sparse steering.** [P] Low-bit compatibility tests extend uniquely for every word. Equation (8) defeats every fixed additional modulus, with any factors of 2 and 3 handled by letting the two outside runs grow. The sparse \(\{1,7\}\) rule defeats a counting test blind to the actual offsets on the path.
* **F4, density versus a start.** [P] An \(o(1)\) grid or empirical spectral discrepancy can absorb individual atoms. Even a positive basin density does not imply that the particular marked start is in the basin. This audit makes no unsupported assumption about the density of the predecessors of a fixed target.
* **F5a, rational cycles.** [P] The concrete primitive rational family (8) retains the entire denominator despite simultaneous local approximation. **F5b, unbounded rank.** [P] Neither a bounded order in (9) nor a collection of fixed-size patterns imposes an inequality uniform in the number of odd positions. There is no unbounded-rank height or divisibility estimate here.
* **F6, reformulation.** [P] Retaining the entire labelled compatible system recovers every parity prefix. Requiring that each positive label be a first-hit vertex, or recognizing each exceptional label by following every iterate, reinstates the original question. The loss is specifically in the passage to the statistics considered.
* **F7, pointwise cancellation.** [P] The orthogonality argument in (2) bounds an average, with no minimum over individual frequencies or starts. For instance changing a single row changes a normalized Fourier coefficient by at most \(2/N\). An estimate of the proved scale cannot exclude that change or force the absence of a specified residue.
* **F8, entropy and capacity.** [P] All five truncated parity strings carry exactly \(t\) fair bits at uniform input. The average log slope in the integer case is \(\frac12\log q-\log2\), of opposite signs at three and five. Quasirandomness and an edge exponent shared by both do not implement a negative-drift criterion along every orbit.
* **F9, lift blindness.** [P] Fix \(t\) low bits. All \(2^l\) possible next \(l\) parity bits occur on positive lifts by bijectivity at depth \(t+l\), adding a multiple of \(2^{t+l}\) if necessary. Such steering cannot keep the least positive representative fixed.
* **F10, switching outside the typical set.** [P] The sparse rule can be started past any finite observation horizon and agrees with the original map off a density-zero set, yet supplies an escaping ray. Its successive choices all act on that ray. This proves the switch for the observables in 167.5, without asserting equality of the two entire basins.
* **F11-NF, changes of ground ring.** [P] A direct boundary example uses \(\mathbb Z[\sqrt7]\), \(\pi=-3-\sqrt7,\ m=2+\sqrt7\). Their norms are 2 and \(-3\). Reduction modulo \(\pi\) has two elements by the absolute multiplication determinant and \(m\) is a unit there. Use \(x/\pi\) on the zero residue and \((mx+1)/\pi\) on the other. The inverse construction gives full parity coding at every power, since \(\pi\) and \(m\) are coprime (their integer norms are coprime). In the conjugate embedding \(|\pi'|=3-\sqrt7,\ |m'|=\sqrt7-2\). For \(|x'|\ge5\) the next magnitude is at least \(\min(1,|m'|-1/5)|x'|/|\pi'|\), a factor strictly larger than one since \(2\sqrt7>26/5\). Thus the start 5 escapes there despite negative fair log-norm drift. This separates the norm and parity package, without transferring the ordinary-order proof to this ring.
* **F12-GGT, geometric denominator.** [P] The affine fixed point of (8) agrees to arbitrarily high precision at the marked places, and the growing denominator is coprime to all fixed test primes eventually if the fixed modulus includes them. The group trace tests identity of an affine transformation, much stronger than its having a fixed point. Slope \(3^k/4^k\ne1\) makes this distinction explicit.
* **F-REC, shared records.** [P] For \(b\) parity encodings of the same uniform \(t\)-bit input, each is a bijection. The joint law has support \(N\), entropy \(t\) bits and total variation distance \(1-N^{1-b}\) from the product on \(N^b\) labels. Uniform plots and even vanishing short mixed cumulants do not give independent orbit records.
* **F-LOC, rooted neighborhoods.** [P] Altering \(b\) edges in graphs of uniformly bounded degree can change at most \(O_R(b)\) rooted radius-\(R\) balls, by counting the balls around their endpoints in both graphs. Theorem 168.1 has a vanishing exceptional proportion already. A fixed distinguished root needs separate treatment, supplied here by the high swap. General distances (10) may depend on distant edges, so this is not a locality assertion about every optimizer.

**Verdict.** [P] The unconditional output consists of limit, combinatorial, metric and separation theorems. Neither engine passes the amplification test at any floor. [H] The conjecture, global exclusion of nontrivial integer cycles and global exclusion of escape remain open here.

### Exact controls and reproducibility [C]

The first rows give the number of inverse inputs checked independently at depth 14 and the squared cycle mass \(\theta_{14}\). The cycle rows list one whole period with the repeated endpoint suppressed, including polynomial labels in integer bit notation. The escape seed is \(2^{80}+1\). The subsequent rows check the swap, (8), vertex energy witnesses, and the odd-cycle extension inequality. The angle and exponential bounds above are symbolic proofs and require no floating-point decisions.

<!-- exact checks.txt -->
```text
map inverseInputsChecked(t=14) sumLenSquared/N^2 floorSqrt4N ceilHalfPow
3+ 16384 146923/8388608 256 128
3- 16384 767515/134217728 256 128
3d5 16384 215713/33554432 256 128
5+ 16384 7222343/134217728 256 128
CF 16384 570635/134217728 256 128
q d cycle (clock T)
3 1 1,2
3 -1 5,7,10
3 -1 17,25,37,55,82,41,61,91,136,68,34
3 5 187,283,427,643,967,1453,2182,1091,1639,2461,3694,1847,2773,4162,2081,3124,1562,781,1174,587,883,1327,1993,2992,1496,748,374
5 1 13,33,83,208,104,52,26
5 1 17,43,108,54,27,68,34
CF 1 1
CF 13 1,7,2
CF 31 1,14,7,11
CF 35 7,21,14
twoEdits 5 11 20 10
swap 4 85 113
swap 13 22369621 29826161
swap 40 402975273204876391568725 537300364273168522091633
escape512 counts1,7 finalBitLength 248 264 380
shadow M,r,k,denBitLength 5 4 17 34
shadow M,r,k,denBitLength 7 2 9 18
shadow M,r,k,denBitLength 11 5 21 42
shadow M,r,k,denBitLength 35 4 17 34
shadow M,r,k,denBitLength 385 20 81 162
p x y parallel maxEnergy gapSquared distanceSquared
5 0 3 2 8 4 1/2
5 1 2 3 12 4 1/3
101 0 51 1 4 4 1
101 1 2 2 8 4 1/2
139 0 70 1 4 4 1
139 1 2 2 8 4 1/2
199 0 100 1 4 4 1
199 1 2 2 8 4 1/2
fusion (2,3) N=4..128 maxEnergy gapSquared distanceSquared 5 4 4/5
cycle extension L=3,5,...,1023 verified
```

The next block gives \(N^2\) times the largest cell discrepancy (precisely \(\max|N\cdot\#\text{cell}-2^{2t-a-b}|\) over aligned dyadic cells of depths \(a,b\)) among **all products of single aligned dyadic intervals** of depths 1 through \(t\) on each axis. This includes unequal depths and empty cells. Transposition preserves the maximum. It is a finite dyadic test of (2), not a claimed optimum over arbitrary rectangles. `boxes.c` groups inputs by their leading bits and counts each possible output prefix, including missing prefixes via the number of occupied cells.

<!-- exact boxes.txt -->
```text
map dyadicMaxNumerators(t=1..14)
3+ 1 4 12 48 128 448 1152 4352 9216 20480 49152 143360 417792 1245184
3- 1 3 8 32 96 384 1152 4096 9216 20480 49152 143360 417792 1245184
3d5 1 4 12 28 64 128 640 1280 4096 16384 40960 110592 417792 1048576
5+ 1 3 8 32 96 192 640 2048 4096 19456 30720 57344 237568 557056
CF 1 3 8 32 128 448 1280 3840 12288 37888 104448 311296 909312 2605056
```

[P][C] As an independent spectral check, `spectrum.py` also multiplies the affine maps on the left through length six, scaling translations by \(2^6q^6\). At each preceding step the translation denominators divide \(2^j q^j\) at depth \(j\), so every division is exact. It sums the squares of endpoint multiplicities and compares with the cyclic-word method for \(q=3,5,7,9,11,15,19,101\).

### Reproduction

The verification bundle contains `replay.sh`, `sources.sha256`, `outputs.sha256`, three C11 counters (`perm.c`, `boxes.c`, `finite.c`), four Python programs (`spectrum.py`, `checks.py`, `words.py`, `render.py`), the manuscript fragments, the tables above and the binary linking appendix `links.bin`. Run the replay under a 240 MB address-space cap and a 12 s timeout:

```sh
(ulimit -v 240000 && timeout 12s ./replay.sh)
```

The runner verifies the frozen statement, code, manuscript sources, rendered manuscript and every output via SHA-256. It recompiles the three C11 counters with `-Wall -Wextra -Werror`, regenerates the data with integer and rational arithmetic, and reconstructs the manuscript in memory for byte comparison. The driver and renderer pin the bundle's absolute location, and the jobs themselves relocate unchanged (`E5`). The numerical appendices are fenced text to retain exact columns. Generated binaries are temporary. No network, Lean build, third-party numeric library or repository write is needed. The Stage-1 data conventions are as follows: `des` counts \(\pi(i)>\pi(i+1)\), `maj` sums their 1-based positions, `exc` counts \(\pi(i)>i\), and LIS and LDS are strict.

## Referee Certification Record (Wave 145)

**Verdict.** `STAGE-2 CERTIFIED WITH ERRATA`: 0 fatal errors, 6 errata (`E1–E6`) absorbed, 9 minor notes (`M1–M9`).

**Replay and integrity.**
- **Digests.** All 31 Stage-1 SHA-256 digests verify: 18 source lines and 13 output lines. The source lines cover the frozen statement, 8 manuscript fragments, 3 C programs, 4 Python programs, `replay.sh` and the manuscript. The outputs are 11 tables, `links.bin` and the manuscript. The frozen [`Collatz/Statement.lean`](../../Collatz/Statement.lean) digest is confirmed, and its unaccelerated map matches the Gate 0 encoding.
- **Bounded replay.** Run under `ulimit -v 240000` and `timeout 12s`, the replay exits 0 in 5.0 s with a 36 MB peak and leaves the bundle byte-identical.
- **Per-job replay.** Each job reproduces its pinned output under the same caps, from a relocated copy, in at most 3.5 s.

**Independent recomputation.** All referee code was written from the mathematical definitions, without reading the Stage-1 programs. Every job ran under the same caps. In total there are **2,520 independent exact assertions, and every certified value agrees.**
- **Permutations and links, §167.1–167.6 (733 checks).**
  - **Tables and `links.bin`.** Fresh code regenerates `perm.txt`, `degrees.txt`, `cycles.txt`, `patterns.txt`, `triples.txt` and `boxes.txt` byte for byte. It also regenerates all 11,953,816 bytes of `links.bin`, which holds 70 linking matrices, one per map and per \(t\le14\).
  - **Formulas.** Eq. (1) is checked on all 16,384 words per map. Linking identity (6) and \(I=2\sum L+\sum I_{\rm self}\) are checked on all 70 matrices.
  - **Prop. 167.4.** The cut lists and witnesses are checked through \(t=14\), as are the fixed-point lists and the lift rule.
  - **Sign relations.** The \(3\pm\) reflection identities are checked.
  - **Controls.** Checked: the five shadow periodic points with exact denominators \(D_k\), the swaps at \(r=4,13,40\), and the 512-step escape row.
  - **Lemmas.** Checked: (4), the central-mass bound and the 2-adic orders.
- **Free probability and spectra, §168.1–168.4 (1,197 checks, of which 1,123 are exact).**
  - **Census.** The 598-class census and all 8 root rows are reproduced.
  - **Moments.** The moments are recounted by direct affine-group walks for eight multipliers.
  - **Mixed cumulants.** Exact multivariate noncrossing inversion over all colour strings gives mixed totals of \(20/-120\) at \(q=3\), \(0/48\) at \(q=5,7\), and \(0/24\) at \(q\ge9\).
  - **Trees and finite primes.** All inverse-tree rows are reproduced. All 436 finite-prime rows of `finite.txt` and `finiteK.txt` are byte-identical, and the \(d=1\) conjugacy holds for \(d=-1,3,5,7\).
- **Connes metric, §168.5–168.6 (224 checks).**
  - **Schreier rows.** The eight rows are exact two-sided certificates.
  - **Fusion graph.** \(d_D(2,3)^2=4/5\) in \(G_N^+\) for \(N=4,\ldots,128\), with an exact primal potential and an exact dual weight of conductance \(5/4\).
  - **Formula (11).** Grid steps of (11) bracket the exact value.
  - **Numerical corroboration.** The cycles, trees, \(K_{2,\Delta}\) and minimax duality on random multigraphs were corroborated in floating point.
- **Referee inline checks (590 checks).** These cover exact arithmetic for:
  - the exponent bracket;
  - the triple sums \(=\binom N3\);
  - the odd-geodesic weights and the cycle capacity inequality;
  - the arcsine and KM cumulants, and the \(840=960-120\) decomposition;
  - the \(\mathbb Z[\sqrt7]\) escape.

**Proof audit.** Every [P] argument in C167 and C168 was checked line by line, including quantifiers and edge cases.
- **Theorem 167.1, both cases.** The integer-case orthogonality and smoothing constants and the carry-free triangular Frobenius step were re-derived.
- **§167.4.** The skein reduction and leaf weights, and the Morton–Franks–Williams-type normalization, were re-derived.
- **Theorem 167.5.** The linking-mass limit was re-derived.
- **Theorem 168.4.** The killed-walk lower bound, the side-of-multiplication step in the spectral-projection upper bound (the kernel \(f=P\delta_e\) is inversion-symmetric) and the Tauberian inversion were re-derived.
- **Theorems 168.5–168.7.** The commutator computation, tree and cycle optimizers, minimax duality, Kirchhoff minor ratio and dyadic telescoping were re-derived.
- **Citations.** The Seifert-bound citation was verified at its stated location.

No gap breaks a theorem.

**Absorbed errata.**
- **`E1`.** Cited [`docs/STATUS.md`](../../docs/STATUS.md) ranges contain conditional rows (Tests 133, 153, 170–187) and external-review rows (Tests 178–179, 182–183). These were undisclosed. They are now listed in the dependency map, and none is a proof input.
- **`E2`.** The first-mixed-order statement equals the girth theorem of [Dossier #48](./diophantine-geometry-and-affine-group.md) §164.3, and the lower return bound repeats §164.4. Attribution is added, and the new content is identified.
- **`E3`.** The Stallings citation pointed to a secondary 2026 source whose theorem number could not be verified. The primary 1978 reference is now given. Fibering is not used.
- **`E4`.** The "explicit finite rates" are valid but vacuous below \(t\approx5.15\cdot10^{11}\) (integer maps) and \(t=2^{58}\) (carry-free). The thresholds are now stated.
- **`E5`.** Absolute scratch paths and the "from any directory" wording are removed. The pinned locations are documented, and relocation of the jobs was verified.
- **`E6`.** The Stage-1 autopsy and status row describe the candidate as verified. They present the order-10/12 result without the girth equivalence, and they omit the vacuity range and the [H] remainders. This dossier governs.

**Minor notes.**
- **`M1`.** The first finite trace is 4 only for \(q\not\equiv2\bmod p\). Otherwise it is 2.
- **`M2`.** The sparse escape uses only \(d\in\{1,7\}\).
- **`M3`.** The Test 179 enclosure is restated at its certified precision.
- **`M4`.** Part II's upper tail in Theorem 168.4 repeats Part I's direct bound. There is no circularity.
- **`M5`.** The exponent bracket is sharpened to \(2^{158497}\).
- **`M6`.** The constant 14 in the integer rate is conservative; 7 suffices.
- **`M7`.** "Never a knot" follows at once from the fixed point 0.
- **`M8`.** The table conventions (`des`, `maj`, `exc`, strict LIS/LDS, dyadic-box normalization) are made explicit.
- **`M9`.** The Stage-2 tree, cycle and duality corroborations are floating-point. The statements rest on the paper proofs.

**Scope.** These are paper proofs with exact replayed finite certificates. No Lean work is proposed. Both proposed engines fail the Gate 0 amplification test:
- the permuton/link statistics engine;
- the free-probability/metric engine.

The slot swap, the sparse \(\{1,7\}\) escape and the rational shadow (8) keep every certified invariant while changing the orbit question. No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **`Collatz.Conjecture` remains open; neither direction is established here, and no numerical floor, including \(2^{71}\), improves.**
