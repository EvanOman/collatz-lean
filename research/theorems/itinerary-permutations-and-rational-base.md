# Stage-2 Certified Dossier #57 — Itinerary Permutations, RSK Tableaux and Tree-Automorphism Subgroups; Rational Base-\(q/2\) Numeration, Three-Distance Spectra, Beatty Clocks and Continued-Fraction Cost of Rational Cycle Starts (Continents 181–182)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`**
> - Stage-1 is Wave 129B. Cross-model hostile referee certification is Wave 153. There are `0` fatal errors; errata `E1–E6` and minor notes `M1–M11` are absorbed (see the Referee Certification Record).
> - These are paper proofs with an exact computational replay. No Lean work (0 lines).
> - `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **open**. Nothing here proves or disproves it, and no numerical floor (including \(2^{71}\)) improves.
> - Both proposed global contradiction engines are **eliminated at Gate 0** (**Tests 208 and 209**).
> - Stage-1 autopsy: [`../autopsies/wave129b-c181-rsk-wreath-and-c182-rational-base.md`](../autopsies/wave129b-c181-rsk-wreath-and-c182-rational-base.md). Where it differs in scope or attribution, this dossier governs.
>
> **Prior-art crosswalk (`E2`, `E3`, `E4`). Read this before citing any item below as new.**
> - **Tree-group dimension** (§181.3) is already in [Dossier #28](./conway-frontier-and-tree-automorphism.md) §122.5 **Theorem P**.
>   - That theorem proves \(\delta=\dim_H\overline{\langle T,F\rangle}=\dim_H\overline{\langle T,F,M\rangle}\) by a convergent series, with \(g_n(H)=\delta2^n+O(n)\).
>   - It certifies \(1024\,\delta\in[647,691]\), from the orders \(h_1,\dots,h_{10}=1,3,7,13,25,47,90,176,348,690\). Through depth 8 these coincide with the \(j_t\) reproduced here.
>   - The Stage-1 depth-8 bracket \(\delta\in[156/256,177/256]\) is **superseded**, and \(g_t(H)=\delta2^t+o(2^t)\) is a **duplicate**.
>   - The localization method is [Dossier #47](./info-geometry-and-tree-groups.md) (C162), "Hausdorff dimension by localization", together with its collection procedure.
>   - **New here:** every odd 2-adic unit lies in \(J\). This settles the gap recorded in Dossier #28 §122.5, that powers of 3 "exclude 5 and \(-1\)" and so do not identify the hulls. Also new: \(\dim_H G_5=\delta/2\), the certified \(2^{-14}\) bracket for \(G_{-1}\), the projection test and the abelianization table.
> - **Sign of the itinerary permutation** (§181.1): the formula \(\operatorname{sgn}F_t=(-1)^{\sigma_{t-1}}\), the complete five-row character table and the cycle-lift rule are [Dossier #34](./peak-extremes-and-parity-dynamics.md) Prop. 134.1, eqs. (18)–(19), and its table. They also appear in [Dossier #28](./conway-frontier-and-tree-automorphism.md) §122.4. The derivation below is a **re-derivation**. The complement identity \(w_k^++w_k^-=2^k-1\) is [Dossier #51](./holomorphic-dynamics-and-boolean-coding.md) (C170) in weight form, and also Dossier #34 (\(W_{h^-}=2-W_{h^+}\)).
> - **CF1 valuation law** (§181.1a): the statement is new. Its proof reuses the inverse-coefficient formula (27) of Dossier #34 §9.1 (submask sums \(s\preceq k-i\)) and the cover-by-consecutive-blocks extremal technique of Dossier #34 §9.2.
> - **Insertion geometry** (§181.2): tail reversal, \(\mathrm{LIS}^-=1+\mathrm{LDS}^+\) and \(\mathrm{LDS}^-=\mathrm{LIS}^+-1\) are in [Dossier #49](./permuton-braids-and-free-prob-connes.md) §167 (C167). The shape law \(\lambda_-=E(\mu^\top)\) refines them. The tableaux, Greene sandwich, type-\(B\) length, Rothe and \(f^\lambda\) certificates are new to the repository.
> - **Continued-fraction cost** (§182.5) extends [Dossier #36](./optimal-transport-and-continued-fractions.md) §11–§13.
>   - #36 already has, for \(q=3,\ D>0\): the fixed point \(Q/D\); injectivity of \(Q\) at fixed weight; the grid lemma (16), "at most \(3\sqrt D/q_i\) points of the \(D\)-grid", with \(\zeta(1+s)^i\); Theorem 140.4, exponential exclusion of shallow expansions; and Theorem 140.5, \(m/\log D\to12\log2/\pi^2\) in probability on the fair slice.
>   - Theorem 140.5 is the leading constant the Stage-1 text called unavailable.
>   - The rotation identity \(2Q(w')=q^{w_0}Q(w)+w_0D\) is in [Dossier #37](./nonlinear-2adic-and-signed-rational-cycles.md).
>   - **New here:** \(q=5\), negative \(D\), pooling over all weights, the explicit constant \(1/16\) with an explicit exceptional bound, and the exact \(S\le18\) census.
> - **Ostrowski expansion** of \(\log_23\) and the grid comparison at convergents are in [Dossier #26](./noisy-collatz-and-skew-product.md) (Step 4). The \(\log_25\) expansion and the exact three-distance multiset are new to the repository, but they are the classical three-distance theorem.
> - **Gate-0 controls** are standard repository controls and are not new theory.
>   - The high swap \((h,z)=((4^r-1)/3,(4h-1)/3)\) is [Dossier #56](./quantum-info-and-optimal-transport.md).
>   - The edits \(d(5)=d(11)=7\) are Dossiers #47 and #48.
>   - The \(\{1,7\}\) ray is Dossiers #43 and #44, there started at 7.
>   - The three-grandparent bound is Dossier #49 Thm 167.6.
>   - Steering is \(F9\), from [Dossier #4](./rcwa-haar-entropy-classification.md).
> - **New relative to the repository:**
>   - C181: the exact \(v_2(w_k^-)\) criterion and fast window formula; the sharp CF1 envelope; the RSK shape law with tableaux, Greene, type-\(B\), Rothe and \(f^\lambda\) certificates; "all odd units in \(J\)"; \(\dim_HG_5=\delta/2\); the \(G_{-1}\) bracket; the projection test; abelianizations through \(N=256\).
>   - C182: the rational-base dictionary, the minimal three-state halving transducer and the length-loss balances; the arbitrarily-slow non-bounded-remainder construction (novelty to the literature not claimed, `M3`); the Beatty clock trichotomy (conditional, see below); the \(q=5\) and pooled continued-fraction theorem and the exact census.
>
> **External dependency map (`[R]`, `E5`).**
> - **Load-bearing, imported through the repository:** §182.4 (shortcut and ordinary clocks) uses [Dossier #21](./rotating-local-limit-and-fusion-graphs.md) §4.1 eqs. (4)–(6), §4.5 (resonance line) and §5 (\(0\le D(n)<16/25\)).
>   - Through #21 it uses, for \(p>0\), [Dossier #7](./haar-table-natural-density-mazur.md) **Theorem B**. That theorem carries a repository **External-Review Flag**, which recommends expert review of its §4.2 step 1.
>   - The input-mark bound uses [Dossier #20](./real-floor-parity-and-shift-synchronization.md) §20.7 eq. (11).
>   - Every §182.4 conclusion beyond the unit date-count bound is **conditional** on these inputs. No other section depends on them.
> - **Standard tools, re-derived or used in textbook form:**
>   - S. Akiyama, Ch. Frougny, J. Sakarovitch, *Powers of rationals modulo 1 and rational base number systems*, Israel J. Math. 168 (2008) (rational base \(p/q\) numeration, "AFS").
>   - A. Ostrowski (1922).
>   - V. T. Sós (1958), S. Świerczkowski (1959), J. Surányi (1958) (three distance).
>   - E. Hecke (1922), H. Kesten, Acta Arith. 12 (1966), I. Oren (1982) (bounded remainder intervals).
>   - D. J. Bernstein and J. C. Lagarias, *The 3x+1 conjugacy map*, Canad. J. Math. 48 (1996). \(F_t\) is its finite truncation.
>   - C. Schensted (1961), C. Greene (1974), M.-P. Schützenberger (evacuation), J. S. Frame, G. de B. Robinson, R. M. Thrall (1954) (hook length), and R. P. Stanley's survey of increasing and decreasing subsequences (reversal).
>   - A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Prop. 8.1.1 (type-\(B\) length).
>   - A. Abercrombie (1994) and Y. Barnea and A. Shalev (1997) (Hausdorff dimension of closed subgroups).
>   - R. Grigorchuk (branch-group commutator arguments).
>   - The Burnside basis theorem.
>   - H. Heilbronn (Euclidean mean).
>   - Gelfond–Schneider.
>   - The Logan–Shepp and Vershik–Kerov limit shape (benchmark only).
>
> **Corrected numerical summary (`E2`, `E6`).** Where these differ from summaries elsewhere in the repository, they take precedence.
> - \(\delta\in[647/1024,\,691/1024]\) (Dossier #28 Theorem P). The Stage-1 bracket \([156/256,177/256]\) is valid but weaker. Hence \(\dim_HG_5=\delta/2\in[647/2048,691/2048]\), and \(\dim_HG_{-1}\in[(1-2^{-14})\cdot647/2048,\ 691/2048]\). The **exact** statements are relative: \(\dim H=\delta\), \(\dim G_5=\delta/2\), and the \(G_{-1}\) bracket in units of \(\delta/2\). The value of \(\delta\) itself is not known exactly.
> - The finite orders lag the limits. \(g_8(G_{-1})=28\approx0.109\cdot2^8\) and \(g_8(G_5)=75\), against asymptotic scales near \(0.31\cdot2^8\)–\(0.34\cdot2^8\). The \(o(2^t)\) terms are non-effective (`M5`).
> - Partitions and RSK tableaux are certified through \(t=13\). Permutation, Lehmer and orbit data go through \(t=14\).
> - The three-distance multiset is **proved for every \(K\)**. It is **evaluated** at nine values of \(K\) per base, cross-checked by grid sorting for every \(K\le400\), and checked by the referee by sorting through \(K=190{,}537\).
> - Unbounded carry duration is proved on \(n=3^k-1\) in base \(3/2\) and by a residue construction in both bases. The family \(5^k-1\) is only observed (\(k\le9\), `M7`).
> - The linear CF bound \(L_{\rm CF}>S/16\) is unconditional with respect to randomness hypotheses but **asymptotic**: \(S\ge S_0(q)\), non-effective. The Hoeffding part of the exceptional bound is below 1 only for \(S\gtrsim5.8\cdot10^4\) (`M4`).
> - The Beatty table through \(X=10^5\) checks finite counts only. Density statements are conditional paper results.

**Continents 181 and 182 · Two Gate 0 eliminations (Tests 208 and 209)**

**Research verdict [P].** Neither proposed engine supplies an inequality excluding a single positive exceptional trajectory. The frozen conjecture, the exclusion of other positive cycles and the exclusion of divergence remain open.

**Reading key.** [P] is a paper proof. [C] is a bounded exact computation. [R: source] is an imported fact. [H] is an open question or unproved implication. A tag governs its argument up to the next tag. No kernel verification is claimed.

**Conventions.** \(L(2x)=x\) and \(L(2x+1)=qx+a\), with \(a=(q+d)/2\). The labels \(3+,3-,3d5,5+\) mean \((q,d)=(3,1),(3,-1),(3,5),(5,1)\).

CF1 acts on binary polynomials. It is the right shift at even masks, and \(((1+z)x+1)/z\) at odd masks, which equals the Gray map \(x\oplus(x\gg1)\) there.

The itinerary coding is \(F_t(x)=\sum_{i<t}2^i(L^ix\bmod2)\) for \(0\le x<2^t\), earliest bit low. Compositions are right to left. All logarithms are base two unless written \(\ln\).

---

## Gate 0 · proposed implications and falsification

### Test 208 · itinerary permutations

**[H] Proposal.** A bad start marks compatible rows of \(F_t\) at every depth. Seek a universal upper bound from the cycle, rank or group profile, together with a forced defect beyond it by at least one discrete unit.

**[P] Kill.**
- The coding satisfies \(F(Lx)=\lfloor F(x)/2\rfloor\) (deletion of the first 2-adic digit). There is no iteration of \(F\).
- \(F_t\) is a bijection by triangularity (§181.1), so every length-\(t\) word occurs exactly once. A marked prefix cannot by itself violate an unmarked shape or group inequality.
- \(3+\) and the cycling map \(3d5\) have identical signs at every depth.
- A high swap leaves every finite table literally unchanged.

### Test 209 · rational-base costs

**[H] Proposal.** Encode an orbit by accumulated digit costs, rotation errors and reduced denominators. Seek halving loss exceeding append gain on an escape, or a strictly positive log reduced denominator on every eligible nonroot return.

**[P] Kill.**
- Digit-length changes telescope exactly.
- Append also holds verbatim for \(5+\), which has positive cycles at 13 and 17.
- The rotation \(\alpha=\log_2q\) ignores \(d\).
- The exact balances \(3K/2\le S\le2K\) admit infinitely many formal counts.
- A fixed offset can erase the remaining denominator.

### Executable controls [P][C]

These are standard repository controls (crosswalk).

- **High swap.** For \(h=(4^{3j+1}-1)/3\) and \(z=(4h-1)/3\): \(h\equiv1\bmod3\), both are odd, and \(L(z)=2h\). Swapping the shortcut images of \(h\) and \(z\) installs \(h\to2h\to h\). With \(j=17\), \(h>2^{71}\). For \(x<2^t\), tracking \(x+1\) gives \(L^ix+1\le(3/2)^i2^t\le3^t\). So the first \(t\) steps stay below \(3^t\), and the swap avoids every fixed horizon (0 changed rows at \(t=8,12,14\)).
- **Bounded edits.** \(d(5)=d(11)=7\) gives the cycle \(5\to11\to20\to10\to5\).
- **Sparse escape ray.** Start at 101. Use \(d=7\) at visited \(x\equiv1\bmod4\) and \(d=1\) otherwise. Every numerator is \(2\bmod4\), so every step is odd and exceeds \(3x/2\). The 256 recorded steps use 130 edit sites, i.e. \(O(1+\log X)\) edits up to \(X\). The changed rows at depths \(8,12,14\) are 25, 309 and 762.
- **Affected-row bound.** Sparse edits change \(O((1+t)3^{t/2})\) rows at depth \(t\), via the three-grandparent bound of Dossier #49 Thm 167.6. This controls normalized counts only. It gives no stability of signs, subsequence optima or group orders. Edited tables can cease to be permutations: the distinct-output counts are 223, 3944 and 16089 for the edits.

| [P][C] control | What 181 sees | What 182 sees |
|---|---|---|
| \(3-\) | Reversed tail, opposite signs, cycles at 5 and 17 | Borrow at odd input; \(D<0\) offset by \(d<0\) |
| \(3d5\) | Same sign sequence, unit dilation, cycle at 187 | Addition before append; denominator 5 erased |
| \(5+\) | Same eventual sign, cycles at 13 and 17 | Literal append, distinct halving losses |
| CF1 and shifted offsets | Triangular, eventual even sign; offsets 13, 31, 35 cycle | Polynomial degree loss does not transfer to integers |
| Two bounded edits | No affine section needed for the planted cycle | Slope survives; uniform append fails at two sites |
| High swap | All prescribed finite tests identical | Image multiset preserved, recurrence changed |
| Sparse escape | Negligible changed fraction | Neither rotation nor histogram sees pathwise loss |

[P] **CF1 unshifted reaches 1 on positive masks.** An indefinitely odd run at fixed positive degree would force \(\sum_i\binom ji x_i\equiv1\) for all \(j\) under Gray iteration. Triangular substitution then kills all higher coefficients. Even steps lower the degree.

---

## 181.1 · Signs, weights and the orbit tower

**[P] Triangularity.** Changing \(x\) by \(2^kb\) leaves the first \(k\) decisions unchanged and changes the time-\(k\) state by \(q^Kb\), where \(K\) is the number of odd steps. For CF1, use \(z,1+z\) in place of \(2,q\).

Hence bit \(k\) of the code is \(x_k\oplus\tilde f_k(x_{<k})\), with \(\tilde f_k(x)=L^k(x)\bmod2\). So \(F_t\) is a rooted-tree automorphism of the low-bit tree (\(F_t\in W_t\)). It commutes with the top-bit flip, placing it in the centralizer \(C_2\wr S_{2^{t-1}}\).

**[P] Sign (re-derivation of Dossier #34 Prop. 134.1).** Let \(w_k=\sum_{x<2^k}\tilde f_k(x)\), with \(w_0=0\). Lifting a permutation of parent pairs contributes a square, so for \(t\ge1\)
\[
\operatorname{sgn}F_t=(-1)^{2^t-c_t}=(-1)^{w_{t-1}} .
\]
**Cycle lift.** XOR the flip bits around each cycle of \(F_{t-1}\). A zero sum gives two lifts of the same length; a one gives one doubled lift. Hence all cycle lengths are powers of two and \(c_t=2c_{t-1}-\sum_rb_r\).

**[P] Layer characters.** Let \(\epsilon_j\) be the layer-\(j\) flip parity, a character. Put \(T(x)=x+1\), \(M_q(x)=qx\) and \(A=T^aM_q\). Then
\[
F=(F,FA),\quad T=(1,T)\sigma,\quad M_q=(M_q,T^{(q-1)/2}M_q).
\]
So \(\epsilon_0(F)=0\) and \(\epsilon_{j+1}(F)=\epsilon_j(A)\).
- \(T\) has character 1 on every layer.
- \(M_q\) has character 0 at the root and \((q-1)/2\bmod2\) below.
- For CF1, \(A=(1+z)x+1\). Its characters are \(1,1,0,0,\dots\).

Adding characters gives:

| [P] sign of \(F_t\) | \(t=1\) | \(t=2\) | \(t=3\) | \(t\ge4\) |
|---|---|---|---|---|
| \(3+\) | + | + | − | − |
| \(3-\) | + | − | + | + |
| \(3d5\) | + | + | − | − |
| \(5+\) | + | − | − | − |
| CF1 | + | − | − | + |

**[P] Complement (Dossier #51).** For \(k\ge1\), \(w_k^++w_k^-=2^k-1\). The reason is \(F^-=F^+\circ U\) with \(U(x)=-x\), which preserves parity of states. Pair \(x\ne0\) with \(2^k-x\) and retain the zeros. Hence \(3\pm\) have opposite signs for all \(t\ge2\).

**[P] Exact valuation for \(3-\).** Let \(N=2^j\) and
\[
C_j=\sum_{0\le y<N,\ y\equiv1-N\ (3)}(-1)^{\tilde f_j^-(y)} .
\]
Then \(w_{j+1}^-=2w_j^-+C_j\). The odd section is \(3x+1\) on \([0,N)\); its reduction permutes residues, and the quotient is odd exactly on the displayed class. Hence, for \(1\le r\le k\),
\[
v_2(w_k^-)\ge r\iff\sum_{i<r}2^iC_{k-1-i}\equiv0\pmod{2^r}.
\]
[C] The valuations are \(3,4,4\) at \(k=6,7,8\) and \(1\) at \(k=9\). [H] No periodicity is asserted.

**[P] Window formula.** Take \(r=\lfloor k/2\rfloor\), \(s=k-r\) and \(x=a+2^rb\). Then \(L^k x\bmod2=f_s((L^ra+q^{K_r(a)}b)\bmod2^{s+1})\). Sliding the \(b\)-window by \(q^i\) visits every residue. This computes \(w_k\) exactly in \(O(k2^s)\) operations. [C] It covers \(k\le34\) for all four integer maps.

### 181.1a · A sharp divisibility law in characteristic two [P]

Invert the triangular map; this preserves each flip weight. On an inverse input \(y_0\dots y_{k-1}\) with next bit 0, put \(s_i=\sum_{h<i}y_h\). Then
\[
x\equiv\sum_{i<k}y_iz^i(1+z)^{-1-s_i}\pmod{z^{k+1}} .
\]
Its \(z^k\) coefficient is \(p(y)=\sum_iy_i[s_i\mathbin\&(k-i)=0]\) over \(\mathbb F_2\), by Lucas's theorem. This is formula (27) of Dossier #34 §9.1. Then \(w_k=(2^k-\sum_y(-1)^{p(y)})/2\), and an \(O(k^2)\) signed DP over \((i,s_i)\) evaluates it.

**Theorem 181.1a.** For \(k\ge1\),
\[
v_2(w_k^{\rm CF1})\ge\lfloor\log_2(k+1)\rfloor-1,\qquad
v_2(w^{\rm CF1}_{2^{m+1}-2})=m-1\quad(m\ge1).
\]

*Proof.* The indicator \([s\mathbin\&j=0]\) equals \(\sum_{d\preceq j}e_d(\text{preceding bits})\bmod2\). Number variables by \(j=k-i\). Each nonsingleton monomial with minimum \(j\) has size \(\le j+1\), and every size-\((j+1)\) set with minimum \(j\) occurs.

Keep the singleton signs and write each other factor as \(1-2m(y)\). Uncovered variables cancel, so
\[
\sum_y(-1)^{p(y)}=(-1)^k\sum_{\mathcal C\ \text{covering}}(-2)^{|\mathcal C|}.
\]
Order a cover by increasing minima. After \(a\) variables are covered, the next minimum is \(\le a+1\), so the union grows to \(\le2a+2\). Hence \(r\) terms cover \(\le2^{r+1}-2\) variables.

At equality every intermediate union is an initial segment. The unique minimal cover is then the blocks of sizes \(2,4,\dots,2^m\), the block-cover technique of Dossier #34 §9.2. Dividing by 2 gives the claim. ∎

[C] The envelope holds at every \(k\le512\). Equality holds at \(k=2,6,\dots,510\) with \(v=0,\dots,7\).

## 181.2 · Type \(B\), ranks and insertion geometry

**[P] Type-\(B\) length.** Write \(N=2m\), \(p=F_t\), \(u_i=p_i\bmod m\) and \(e_i=[p_i\ge m]\). The signed window is \((-1)^{e_i}(1+u_i)\). With \(b_i=\#\{j>i:u_j<u_i\}\),
\[
\ell_B=\sum_ib_i+\sum_{e_i=1}\bigl(1+2(u_i-b_i)\bigr)=\mathrm{inv}+\mathrm{neg}+\mathrm{nsp}
\]
(Björner–Brenti Prop. 8.1.1).

**[P] Quadrant ranks.** For the half-open rank \(R(i,j)=\#\{x<i:p_x<j\}\), the four quadrants are copies of \(U=\{(i,u_i):e_i=0\}\) and \(V=\{(i,u_i):e_i=1\}\), in block order \(U,V;V,U\). So for \(0\le i,j\le m\):
- \(R(i,j)=R_U(i,j)\);
- \(R(i,m+j)=R_U(i,m)+R_V(i,j)\);
- \(R(m+i,j)=R_U(m,j)+R_V(i,j)\);
- \(R(m+i,m+j)=|U|+R_V(m,j)+R_V(i,m)+R_U(i,j)\).

The Rothe diagram is \(\{(i,j):j<p_i,\ i<p^{-1}_j\}\). Its essential cells satisfy \(p_{i+1}\le j<p_i\) and \(p^{-1}_{j+1}\le i<p^{-1}_j\).

**[P] Chains.** An increasing chain cannot visit both off-diagonal blocks. If \(G_r\) is the largest union of \(r\) increasing chains, then
\[
2G_r(U)\le G_r(p)\le2G_r(U)+\max_{0\le j\le r}\{G_j(V)+G_{r-j}(V)\}.
\]
By Greene's theorem these bound every initial sum of rows. There is no universal self-transposition (consider the identity).

**[P] Unit signs and evacuation.** The minus tail is the positive tail \(w\) in **reverse** order, with no complementation, since \(F^-(x)=F^+(N-x)\) for \(x\ne0\) (Dossier #49 §167). By Schensted reversal,
\[
(P(\mathrm{rev}\,w),Q(\mathrm{rev}\,w))=(P(w)^\top,\operatorname{evac}Q(w)^\top).
\]
Restoring the fixed \(0\) adds a permanent cell to row 1 of both tableaux; the minimum is never bumped. With \(E\) the operation that lengthens row one by one, and \(\mu=\operatorname{sh}(w)\),
\[
\lambda_+=E\mu,\qquad\lambda_-=E(\mu^\top),\qquad\lambda_-^\top=(\mu,1).
\]
So the full shapes are **never conjugate** for \(t\ge1\), their Durfee squares agree, and \(\mathrm{LIS}^-=1+\mathrm{LDS}^+\).

**[P] Dimension certificate.** Let \(r=\ell(\lambda)\) and \(z_i=\lambda_i+r-i\). Then
\[
f^\lambda=\frac{N!}{\prod\text{hooks}}=N!\,\frac{\prod_{i<j}(z_i-z_j)}{\prod_iz_i!}.
\]
The two forms agree: the row-\(i\) hooks are \(\{1..z_i\}\setminus\{z_i-z_j:j>i\}\). Corner removal follows from \(\sum_iz_i\prod_{j\ne i}\frac{z_i-1-z_j}{z_i-z_j}=N\) (partial fractions).

[C] At \(t=13\), \((\mathrm{LIS},\mathrm{LDS})\) for \(3+,3-,3d5,5+\),CF1 are \((150,240),(241,149),(138,237),(170,176),(200,325)\). [H] No Plancherel limit is inferred.

## 181.3 · Tree subgroups: odd units, relative dimensions, a certified bracket

**Setup.** \(F=F^{3+}\), \(M(x)=3x\), \(U(x)=-x\), \(V(x)=5x\) and \(A=T^2M\). Define \(J=\overline{\langle F,T,M\rangle}\), \(H=\overline{\langle F,T\rangle}\) and \(G_u=\overline{\langle F,x\mapsto ux\rangle}\). Here \(U,V\) are not the plots of §181.2 (`M8`).

Since \(F^-=FU\) and \(F^{3d5}=FV^{-1}\), the three Stage-1 pairs \((F,F^-),(F,T),(F,F^{3d5})\) generate \(G_{-1},H,G_5\). Write \(j_t=\log|J_t|\), \(g_t(B)=\log|B_t|\) and \(\delta=\lim j_t/2^t\). The limit exists because \((1+j_m)/2^m\) is nonincreasing.

**Theorem 181.3 [P][C].**
- \(g_t(H)=\delta2^t+O(t)\), with \(\delta\in[647/1024,691/1024]\) (Dossier #28 Theorem P).
- \(g_t(G_5)=\delta2^{t-1}+o(2^t)\).
- The minus pair satisfies
\[
(1-2^{-14})\frac\delta2\le\liminf_t\frac{g_t(G_{-1})}{2^t}\le\limsup_t\frac{g_t(G_{-1})}{2^t}\le\frac\delta2 .
\]
- The exact index at every depth is \(2^{2^t-1-g_t}\).
- [H] Existence and value of \(\lim g_t(G_{-1})/2^t\) remain open.

### A. All odd multipliers lie in \(J\) [P] (new)

**Lemma.** At each depth let \(N\) be the normal closure of \(T\) in \(J\). Then \(M^2,V\in[J,N]\), and \(J\) at the next depth contains \(i(N)=(N,1)\).

*Proof.* Induct from depth 0. Let \(S\) be the root stabilizer of \(J_{m+1}\), which lies in \(J_m^2\).
- Its left projection is onto, via \(T^2=(T,T)\), \(F\) and \(M\). Its right projection is onto by \(T\)-conjugation.
- Let \(K\) be the left-supported kernel. It is normal in \(J_m\), and the right kernel equals \(TKT^{-1}=K\).
- By Goursat, \(S/(K\times K)\) is the graph of an automorphism \(\phi\) with \(\phi(T)=T\) and \(\phi(M)=TM\).
- With \(D=F^{-1}TF\), we have \(Y=F^{-1}T^{-1}FT=(A,A^{-1}D^{-1}T)\).

Suppose \(T\notin K\). Pass to the \(\phi\)-invariant quotient by \([\bar J,\bar N]\). \(T\) survives, because a nontrivial normal subgroup of a finite 2-group is not its own commutator with the group.
- There \(T\) is central, and \(T^2=1\) by \(MTM^{-1}=T^3\).
- \(D=T\), and \(M^2=1\) by induction.
- Hence \(A=M\), and \(Y\) forces \(\phi(M)=M^{-1}=M\), contradicting \(\phi(M)=TM\).

So \(N_m\le K\).

Modulo \([J_{m+1},N_{m+1}]\), \(T\) is central of order \(\le2\) and \(Y=1\), so \(i(T^2)=[Y,i(T)]\) vanishes.
- For \(b\in N_m\), \(i(b)\equiv TbT^{-1}\)-on-the-right. So the images of the left and right copies coincide. They commute by disjoint support and are generated by involutions, so the image is elementary abelian.
- Since \(T\in N_m\), we have \([T,b]\in[N_m,N_m]\), which dies in this image. Hence \(i(T^{-1}bT)\equiv i(b)\), and \((b,b)\equiv i(b)\,i(T^{-1}bT)\equiv i(b)^2\equiv1\) (`M2`).
- Finally \(M^2=(M^2,T^4M^2)\) and \(V=(V,T^2V)\) both vanish by induction. This also shows \(V\in J_{m+1}\). ∎

**Consequences [P].** Powers of 5 exhaust the units \(\equiv1\bmod4\), since \(v_2(5^{2^a}-1)=a+2\). Multiplication by 3 supplies the other class. So **every odd 2-adic unit multiplier lies in \(J\)**, including \(U\), which settles the gap noted in Dossier #28 §122.5. Moreover:
- \(j_{m+1}=1+j_m+\log|K_m|\).
- Generators of \(G_u\) commute with doubling, so \(g_t(G_u)=\log|\langle FA,\ x\mapsto ux+(u-1)/2\rangle_{t-1}|\le j_{t-1}\).

### B. Dimension mechanism [P][R: Dossier #47 localization; Dossier #28 Theorem P]

Each internal vertex contributes one bit, so \(\log|W_t|=2^t-1\) and \(1+j_{m+1}\le2(1+j_m)\). In the filtration metric, the Hausdorff dimension of a closed subgroup is \(\liminf g_t/(2^t-1)\) (Abercrombie; Barnea–Shalev).

With \(w=[DTD^{-1},T]\),
\[
[DT^{2u}D^{-1},T^{2v}]=i([DT^{3u}D^{-1},T^v]),
\]
so \(i^s(w)=[DT^{(2/3)^s}D^{-1},T^{2^s}]\in H\). [C] \(w\) moves all eight depth-3 vertices.

Let \(P\le J\) be open and level transitive. Then every nontrivial closed normal \(A_0\triangleleft P\) has log size \(\delta2^m+o(2^m)\). The argument (read at sketch level, `M6`) has three steps:
1. Local words give small-centralizer elements.
2. Sections supported at one depth-\(r\) vertex have log size \(\ge g_{m+r}(P)-(2^r-1)(1+j_m)\).
3. The double commutator \([[a,g],b]=[a,b]\) places copies of their derived subgroups in \(A_0\) at all \(2^r\) vertices.

Hence \(\delta=\sup_m2^{-m}g_m(B)\) for \(B\) the normal closure of the \(i^s(w)\). The root stabilizer of \(H\) projects onto \(J\) and contains \(i(w)\), giving \(g_t(H)/2^t\to\delta\). Dossier #28 Theorem P gives the sharper \(O(t)\) error and the interval \([647,691]/1024\).

### C. Projection test [P][C] (new)

Let \(G\le J\) be closed and preserve a finite antichain \(X\), with pointwise stabilizer \(S\). Suppose:
- vertex stabilizers have open section images; and
- for every \(v\ne w\), the joint stabilizer has a depth-transitive element in each projection and an element with distinct root bits.

Then the coordinates in \(X\) contribute \(\delta2^t\sum_{v\in X}2^{-|v|}+o(2^t)\) to \(g_t\). The proof shows that the kernels \(K_v\) are pairwise distinct: equal kernels would give a graph isomorphism, which must preserve the root character, contradicting distinct root bits. Successive commutators then give full leading images.

**[P][C] Hypothesis checks.** At a depth-\(t\) vertex \(x\):
- An \(F\)-edge has section \(FT^{L^t(x)}M^{\mathrm{popcount}(F_t(x))}\).
- A multiplier edge has section \(T^{\lfloor ux/2^t\rfloor}M_u\).

Openness is certified by full rank \(2l+1\) (\(l\in\{1,2,4\}\)) of loop labels in the Frattini quotient of \(J(l)\) (Burnside basis theorem). Every possible even-weight correction mask for \(V\) and \(UM^{-1}\) is tried.

- **\(u=5\):** all eight odd residues at depth 4.
- **\(u=-1\):** shells at exact 2-adic distance \(2^{-k}\), \(3\le k\le16\), from \(\{1,-1,1/3,-1/3\}\). This center set is invariant: \(F\) swaps \(1\leftrightarrow-1/3\) and fixes \(-1\) and \(1/3\), by their explicit itineraries, and \(U\) permutes the centers. The represented mass is \(1/2-2^{-15}\); the residual \(2^{-15}\) lies in four deeper cylinders.

[C] The tests cover 1,792 vertices, 3,209,472 ordered pairs and 3,682 orbits, with 0 failures. [H] The residual cylinders are not discarded.

### D. Finite collection and abelianization [P][C]

Collection proceeds by pivot keys \(2^j+v_{1+X}(f)\) in \(\mathbb F_2[X]/((1+X)^{2^j})\) (Dossier #47). The derived subgroup of a 2-generator group is the normal closure of the commutator, and the abelianization has at most two cyclic factors.

[C] In the table below, columns are \(\log_2\) values. "ab" gives the two cyclic factors; \(e_1,e_2\) are the generator orders in \(G^{ab}\). The bounds rows give \(N\), \(g_t(B)\) and \(1+j_t\).

| \(N\) | minus \(g\) / idx / der / ab / \(e_1,e_2\) | add \(g\) / idx / der / ab / \(e_1,e_2\) | five \(g\) / idx / der / ab / \(e_1,e_2\) | \(g_t(B)\) | \(1+j_t\) |
|---|---|---|---|---|---|
| 2 | 0/1/0/(0,0)/0,0 | 1/0/0/(0,1)/0,1 | 0/1/0/(0,0)/0,0 | 0 | 2 |
| 4 | 1/2/0/(0,1)/0,1 | 2/1/0/(0,2)/0,2 | 0/3/0/(0,0)/0,0 | 0 | 4 |
| 8 | 3/4/1/(1,1)/1,1 | 6/1/3/(1,2)/1,2 | 2/5/0/(1,1)/1,1 | 1 | 8 |
| 16 | 3/12/1/(1,1)/1,1 | 10/5/7/(1,2)/1,2 | 4/11/1/(1,2)/1,2 | 4 | 14 |
| 32 | 5/26/2/(1,2)/2,2 | 22/9/18/(2,2)/2,2 | 9/22/5/(2,2)/2,2 | 12 | 26 |
| 64 | 6/57/3/(1,2)/2,2 | 43/20/38/(2,3)/2,3 | 17/46/13/(2,2)/2,2 | 32 | 48 |
| 128 | 13/114/9/(1,3)/3,3 | 86/41/81/(2,3)/2,3 | 35/92/31/(2,2)/2,2 | 72 | 91 |
| 256 | 28/227/24/(1,3)/3,3 | 170/85/165/(2,3)/2,3 | 75/180/70/(2,3)/2,3 | 156 | 177 |

---

## 182.1 · The rational-base dictionary [P][R: Akiyama–Frougny–Sakarovitch]

Let \(n_{i+1}=\lfloor2n_i/q\rfloor\) and \(d_i=2n_i-qn_{i+1}\). Then \(n=\tfrac12\sum d_i(q/2)^i\), with a unique canonical word.

**Odd steps.** For \(d=qu+r\) with \(0\le r<q\),
\[
\mathrm{rep}_{q/2}\bigl((qn+d)/2\bigr)=\mathrm{rep}_{q/2}(n+u)\cdot r .
\]
So the odd rules are:
- \(3+\): \(n\cdot1\);
- \(3-\): \((n-1)\cdot2\);
- \(3d5\): \((n+1)\cdot2\);
- \(5+\): \(n\cdot1\).

The shifted rules propagate through arbitrarily long suffixes of ones, so they are genuinely unbounded prefix updates.

**Theorem 182.1 (halving) [P].** Read the digits of even \(n=2m\) least significant first, with carry \(c_i=n_i-2m_i\). Then
\[
b_i\equiv2^{-1}a_i-c_i\pmod q,\qquad c_{i+1}=(2c_i+2b_i-a_i)/q .
\]
For \(c_i\in\{0,1,2\}\), the numerator is a multiple of \(q\) in \((-q,3q)\), so three states close.

- **Minimality.** The prefixes \(\varnothing,1,10\) reach states \(0,1,2\), and their outputs on the next digit \(0\) differ (\(0,2,1\) for \(q=3\); \(0,4,3\) for \(q=5\)). Every finite low digit string begins some even expansion.
- **Unbounded duration.** Carry runs are unbounded: \(n=3^k-1\) has \(c_i=1\) for the first \(k\) steps in base \(3/2\). In general, choose a residue with a suffix of \(k\) ones. [C] \(5^k-1\) gives runs \(\ge k\) for \(k\le9\) (unproved, `M7`).

**[P] Lengths.** Put \(a_0=1\) and \(a_{i+1}=\lceil qa_i/2\rceil\); then \(L(n)=l\) on \([a_{l-1},a_l)\).
- Base \(3/2\): \(L(n)-L(n/2)=1\) if \(n\ge2a_{l-2}\), else 2.
- Base \(5/2\): the drop is 0 if \(n\ge2a_{l-1}\), else 1.
- Odd unit steps add exactly 1.
- For \(3-\) the odd change is \(1-[n=a_{l-1}]\); for \(3d5\) it is \(1+[n+1=a_l]\).

On a ternary unit cycle with \(S\) steps and \(K\) odds,
\[
h_1=2S-3K,\qquad h_2=2K-S,\qquad 3K/2\le S\le2K ,
\]
and for \(5+\): \(h_1=K\), \(h_0=S-2K\). Counts are necessary but not sufficient: the exact cycle criterion is a closed path of forced transducer and append edges.

[C] For \(n\le10^5\):
- Halving agrees with direct division for every even \(n\) in both bases.
- The loss histograms are \(\{1{:}\,15374,\ 2{:}\,34626\}\) (base \(3/2\)) and \(\{0{:}\,12752,\ 1{:}\,37248\}\) (base \(5/2\)).
- The telescoped balance \(L(1)-L(n)=K-h_1-2h_2\) holds on every \(3+\) trajectory.
- All six control cycles satisfy their balances.

## 182.2 · Ostrowski digits and the three-distance spectrum [P][R: Ostrowski; Sós–Świerczkowski–Surányi; Dossier #26]

Write \(\alpha=\log_2q=[a_0;a_1,\dots]\), with convergents \(p_j/b_j\) and \(e_j=(-1)^j(b_j\alpha-p_j)=1/(b_j\xi+b_{j-1})\). Then
\[
\frac1{b_{j+1}+b_j}<e_j<\frac1{b_{j+1}},\qquad e_{j-1}=a_{j+1}e_j+e_{j+1}.
\]

**Ostrowski expansion.** Every \(K\ge0\) has a unique Ostrowski expansion \(\sum d_jb_j\). Moreover:
- \(S-K\alpha=S-\sum d_jp_j-\sum d_j(-1)^je_j\), and the last sum lies in \((-e_0,1-e_0)\).
- \(D=2^S-q^K=q^K(2^{S-K\alpha}-1)\).

**Theorem 182.2 [P].** For \(K\ge1\), choose \(j\) with \(b_j+b_{j-1}\le K<b_{j+1}+b_j\), and write \(K=b_{j-1}+rb_j+s\) with \(1\le r\le a_{j+1}\) and \(0\le s<b_j\). Put \(u=b_j\), \(v=b_{j-1}+ru\), \(A=e_j\) and \(B=e_{j-1}-re_j\). The gap multiset of \(\{i\alpha\}_{i<K}\) is
\[
A^{[K-u]},\quad B^{[s]},\quad (A+B)^{[u-s]}
\]
(zero multiplicities dropped).

Proof: the successor permutation \(i\mapsto i+u,\ i-v,\ i+u-v\) partitions \([0,K)\), and \(vA+uB=1\) forces a single circuit.

[C] The formula is proved for every \(K\). Evaluated values:

| \(q\) | \(K\) | gaps (multiplicity × \(c\alpha+d\)) |
|---|---|---|
| 3 | 306 | \(253\times(53\alpha-84)\), \(53\times(401-253\alpha)\) |
| 3 | 15601 | \(14936\times(665\alpha-1054)\), \(665\times(23673-14936\alpha)\) |
| 3 | 397573379 | \(171928773\times(225644606\alpha-357638239)\), \(225644606\times(272500658-171928773\alpha)\) |
| 5 | 17 | \(14\times(7-3\alpha)\), \(1\times(16\alpha-37)\), \(2\times(13\alpha-30)\) |
| 5 | 397573379 | \(293699736\times(103873643\alpha-241187130)\), \(26319472\times(862024877-371253907\alpha)\), \(77554171\times(620837747-267380264\alpha)\) |

The certificate also gives \(K=1,2,7,17,79335,190537\) per base. Partial quotients through index 50:
- \(\log_23\): 1,1,1,2,2,3,1,5,2,23,2,2,1,1,55,1,4,3,1,1,15,1,9,2,5,7,1,1,4,8,1,11,1,20,2,1,10,1,4,1,1,1,1,1,37,4,55,1,1,49,1
- \(\log_25\): 2,3,9,2,2,4,6,2,1,1,3,1,18,1,6,1,2,1,1,4,1,42,6,1,4,2,3,1,2,6,1,3,4,1,8,1,4,1,2,2,7,1,4,1,1,3,3,1,3,1,1

## 182.3 · Bounded remainders and a refuted logarithmic alternative [P]

**Theorem 182.3a (interval Hecke–Kesten; classical).** For \(R(x)=x+\alpha\) and a half-open interval of length \(\gamma\), let \(D_n(I,x)=\sum_{j<n}(1_I(R^jx)-\gamma)\). Then \(D_n\) is bounded at one start iff \(\gamma\in\mathbb Z\alpha+\mathbb Z\). When \(\gamma=\{m\alpha\}\), \(|D_n|\le|m|\).

*Proof.*
- *Bounded direction.* Telescope \(1_{[0,\gamma)}(x)-\gamma=\{x-m\alpha\}-\{x\}\).
- *Converse.* A bound at one start propagates to all forward shifts, and then everywhere by right continuity and density. Then \(g=\limsup D_n\) solves \(g-g\circ R=1_I-\gamma\). So \(e^{2\pi ig}\) is an eigenfunction with eigenvalue \(e^{2\pi i\gamma}\), forcing \(\gamma\equiv m\alpha\). ∎

**Block lemma.** For a convergent denominator \(b\), \(\bigl|\sum_{i<b}\{y+i\alpha\}-b/2\bigr|<3\). This follows by comparison with the grid of step \(p/b\): at most one point wraps, the unwrapped shifts sum to less than 1, and the grid sum is within \(1/2\) of \(b/2\). For lengths \(\|b\alpha\|\) this gives \(|D_n|\le6\) uniformly.

**Theorem 182.3b.** For each irrational \(\alpha\) and each \(h(n)\to\infty\) (monotonicity not needed, `M3`), uncountably many lengths \(\gamma\notin\mathbb Z\alpha+\mathbb Z\) satisfy
\[
\sup_x|D_n(I,x)|\le6h(n)+1\quad\text{eventually}.
\]

*Proof.* Choose \(N_j\) with \(\inf_{n\ge N_j}h(n)\ge j\). Choose convergent errors \(\epsilon_j\), shrinking by factors \(\ge4\), with \(2\epsilon_j<\min(1/N_j,\min_{i\le N_j}\|i\alpha\|)\). Take \(\gamma\) to be a subsum.

For \(N_j\le n<N_{j+1}\), split \(I\) into \(\le j\) bounded-remainder pieces and a tail of length \(<2\epsilon_{j+1}\). The tail holds at most one sample, with expected count below 1. Distinct subsums are distinct, so removing the countable group leaves uncountably many lengths. ∎

This refutes the proposed alternative "every non-bounded-remainder length has \(\Omega(\log n)\) discrepancy along a subsequence". No published theorem is contradicted, and novelty to the literature is not claimed.

## 182.4 · Which Beatty statistic is sampled? [P][R: Dossiers #21, #7, #20; Gelfond–Schneider] (conditional)

Let \(\lambda=\log_23\), \(\beta=1/\lambda\) and \(A=\{\lfloor m\lambda\rfloor:m\ge1\}\). For \(t\ge1\):
- \(1_A(t)=\lfloor(t+1)\beta\rfloor-\lfloor t\beta\rfloor=[\{t\beta\}\ge1-\beta]\);
- \(\#(A\cap[1,X])=\lfloor(X+1)\beta\rfloor\);
- equivalently \(t\in A\iff\exists m:\ 2^t\le3^m<2^{t+1}\).

This unit discrepancy bound concerns **dates counted once**.

**Inputs (conditional; `E5`).** From Dossier #21 §4.1 eqs. (4)–(6): the basin density \(p\) exists, and there is a continuous \(\lambda\)-periodic profile \(P\) with
\[
\frac1X\sum_{n\le X,\,n\in\mathcal B}f(h-\tau(n))\to\delta_0^{-1}\int_0^\lambda fP,\qquad h=\log_2X,\ \delta_0=2-\lambda .
\]
Here \(p>0\) by Dossier #7 Theorem B, which carries an External-Review Flag, and \(P\) is then nonconstant.

**Theorem 182.4 (conditional).**
1. **Shortcut clock.** \(\tau\in A\) has frequency \(W(h)+o(1)\), with \(W(h)=\delta_0^{-1}\int_h^{h+1}P\). \(W\) is nonconstant: \(W'=P(h+1)-P(h)\), and a 1- and \(\lambda\)-periodic continuous \(P\) is constant. So the cluster set is \([\min W,\max W]\): **no natural density**. The logarithmic density is \(p\beta\).
2. **Ordinary clock.** \(\tau_C=\tau+O\in A\) has natural density \(p\beta\), with discrepancy \(o(X)\). Resonance (Dossier #21 §4.5) would need \(k/\lambda+m\lambda\in\mathbb Z\), which makes \(\lambda\) quadratic, impossible by Gelfond–Schneider.
3. **Inputs.** For any marks \(|a(n)|\le1\) that are functions of both clocks,
\[
\Bigl|\sum_{n\le X}(1_A(n)-\beta)a(n)\Bigr|\le2+\sum|a(n+1)-a(n)|=O(X/\sqrt{\log X})
\]
by Abel summation and Dossier #20 §20.7 eq. (11).

**Shell check [P][R: Dossier #21 §5].** On hits, \(0\le E=\tau\ln2-O\ln3-\ln n<16/25\). For \(\tau\ge1\), \(\tau\in A\iff ne^E\in\bigcup_j(3^j/2,3^j]\); the endpoints occur only at \(\tau=0\) (`M1`). So all hits with \(3^j/2\le n<3^je^{-16/25}\) lie in \(A\). Since \(e^{-16/25}>1/2\), this gives a linear-scale excess \((1-\beta)p(e^{-16/25}-1/2)3^j+o(3^j)\).

[C] The table below gives counts \(\#\{n\le X\}\) for \(n\in A\), \(\tau\in A\), \(\tau_C\in A\), and both \(n\in A\) and \(\tau\in A\). Every start \(\le10^5\) hits 1. These are finite counts only.

| \(X\) | \(n\in A\) | \(\tau\in A\) | \(\tau_C\in A\) | both |
|---|---|---|---|---|
| \(10^3\) | 631 | 531 | 663 | 334 |
| \(10^4\) | 6309 | 5758 | 6350 | 3626 |
| \(10^5\) | 63093 | 61885 | 63489 | 38964 |

## 182.5 · Continued-fraction cost of rational cycle starts [P][R: extends Dossier #36 §11–§13]

For chronological ones \(0\le i_1<\dots<i_K<S\), let
\[
Q=\sum_j2^{i_j}q^{K-j},\qquad D=2^S-q^K .
\]
Then \(2^SL^S(x)=q^Kx+dQ\), and the unique rational fixed start is \(dQ/D\), with odd denominator.
- Rotation gives \(2Q(w')=q^{w_0}Q(w)+w_0D\) (Dossier #37). Positive integer closure is equivalent to \(dD>0\) and \(|D|/\gcd(|D|,|d|)\mid Q\).
- At fixed \((q,S,K)\), \(w\mapsto Q\) is **injective**, since a rational start has one itinerary.
- Canonical floor CFs give \(b\ge F_{l+1}\) and \(\sum_{i\ge1}a_i\le b\). Hence the length is \(O_q(S)\). The word \(10\cdots0\) gives \([0;2^S-q]\), so the worst-case sum and maximum are \(2^{\Theta_q(S)}\).

**Theorem 182.5.** For \(q\in\{3,5\}\) there is a non-effective \(S_0(q)\) such that, for \(S\ge S_0\), all primitive length-\(S\) words outside a fraction \(\le2Se^{-S/5000}+O(S^22^{-7S/200})\) satisfy
\[
L_{\rm CF}(Q/D)>S/16 .
\]
Average and maximum lengths are therefore \(\Theta_q(S)\).

For \(q=3\) and \(D>0\), Dossier #36 Theorem 140.5 gives the leading constant \(m/\log D\to12\log2/\pi^2\) in probability on the fair slice. The Hoeffding term is below 1 only for \(S\gtrsim5.8\cdot10^4\) (`M4`).

*Proof.*
1. **Grid count (Dossier #36 eq. (16)).** On the grid \(\frac1B\mathbb Z\) with \(R=\sqrt B\), assign each point to the CF prefix stopped before its first convergent denominator \(\ge R\). A prefix of denominator \(r<R\) holds \(\le1+2R/r\le3R/r\) points. Using \(r\ge\prod a_i\) and \(\zeta(9/8)\le9\), short expansions number \(\le3B^{9/16}\sum_{j\le l}9^j\) per integer part.
2. **Concentration.** Hoeffding with \(z=\pm4/100\) shows that, except for mass \(2Se^{-S/5000}\), every prefix odd count is within \(S/100\) of \(i/2\). Then:
   - \(2^{(\rho-\alpha/100)S-1}\le|D|\le2^{6S/5}\), using \(3^{51}<2^{100}\) and \(5^{49}>2^{100}\);
   - \(Q\le S2^{(\rho+2\alpha/100)S}\), with \(\rho=\max(1,\alpha/2)\);
   - there are \(O(2^{9S/100})\) integer parts.
3. **Total.** Apply the grid count at \(B=|D|\) and \(l=\lfloor S/16\rfloor\) for each weight. Injectivity converts grid points into words. The exponent is \((6/5)(9/16)+9/100+1/5=193/200<1\), using \(9^5<2^{16}\). Proper powers cost \(\le2^{S/2+1}\). ∎

**[C] Exact census (all primitive words, both signs of \(D\), every rotation).**

| \(q\) | \(S\) | words | integral | total length | max length | mean length | Heilbronn comparator |
|---|---|---|---|---|---|---|---|
| 3 | 18 | 261,576 | 0 | 3,051,854 | 25 | 11.667178 | 10.434040 |
| 5 | 18 | 261,576 | 0 | 3,555,995 | 32 | 13.594500 | 12.481707 |
| 3 | 1–18 | 523,132 | 18 | 5,784,801 | 25 | 11.058014 | 9.825417 |
| 5 | 1–18 | 523,132 | 22 | 6,760,886 | 32 | 12.923862 | 11.785472 |

The comparator \(12\ln2\ln|D|/\pi^2\) is averaged with word multiplicities, without assuming coprimality. The quintic maximum partial quotient at \(S=18\) (mask 131071, \(K=17\)) has \(D<0\) and gives no positive return.

---

## Theorem M audit

| Row | 181 · permutation data | 182 · numeration data |
|---|---|---|
| F0 general computation | A triangular coding prescribes no stopping set | Finite-state halving interleaved with a growing branch needs a separate termination argument |
| F1 local symmetry | Sign breaks negation but agrees for the shifted cycle | Rotation ignores \(d\); append holds at \(q=5\) |
| F2 thin edits | A high swap preserves all finite tables | Two edits install a cycle |
| F3 bounded steering | Triangularity can fail after editing | Offsets \(\{1,7\}\) force sustained growth |
| F4 exceptional sets | One trajectory carries no mass in any limit plot | Mean CF length and hit densities allow exceptions |
| F5a rational closure | Periodic outputs have 2-adic preimages | The start is \(dQ/D\); for 187 the reduced denominator is 5 |
| F5b rank and uniformity | Open projections only where certified | No uniform reverse log estimate |
| F6 circularity | Forcing a positive input per exceptional row is the missing bridge | Positive log denominators for all eligible words would itself exclude cycles |
| F7 square-root scale | A row has mass \(2^{-t}\) | Concentration need not remove the chosen word |
| F8 capacity | Exactly \(2^t\) rows and \(2^t\) words | Append is deterministic given parity |
| F9 lift blindness | All-one prefixes lift to \(-1\) | Slope constrains \(D\), not divisibility of \(Q\) |
| F10 switching | Swaps preserve image multisets | Histograms forget who paid which cost |
| F11 change of field | CF1 grading differs from carries | Polynomial degree loss does not transfer |
| F12 affine geometry | Large dimension forces no positive representative | Affine fixed points live in odd-denominator rationals |

**[H] Elimination filter.** Both engines are retired at Gate 0. The missing positive-integer selection and forced-excess-cost lemmas are load-bearing. Nothing reduces the conjecture to the remaining group question, which asks whether the omitted \(2^{-15}\) shell mass carries full leading entropy.

---

## Replay and certificate appendix

**[C] Replay.** The bundle contains the C11 programs `afs.c`, `groups.c`, `joint.c`, `weights.c` and `words.c`; the Python verifiers `arithmetic.py`, `controls.py`, `crosscheck.py`, `perm.py` and `section.py`; and the assembler `assemble.py`, the builder `build.sh`, a manifest and the stored certificates.

The certified replay is **path-free** (`E1`):
- The driver resolves its own directory and receives the repository root as an argument. It fails closed if the frozen statement digest differs.
- It builds into a fresh temporary directory under `(ulimit -v 240000 && timeout 12s …)`.
- It compares all 20 certificates byte for byte, and reassembles and compares the manuscript.
- The manifest contains no paths outside the bundle.

Stored results are never inputs to the calculations.

| Certificate | SHA-256 |
|---|---|
| `codes.tsv` (map, depth, one-line, Lehmer, inverse Lehmer; \(t\le14\)) | `9e026a8b6fe2a1ee5599aa72ee5b316182ceb3c6da1a86543a58fdfa16eb91d6` |
| `rsk.tsv` (\(f^\lambda\), \(P\), \(Q\); \(t\le13\)) | `a09f015f6bded2faad2df83adf9490f657d586365c22fdc444153d77f0b4887f` |
| `digits.tsv` (both bases, \(n\le10^5\), carries) | `a8b42ca7d500dc875c7674d2d3997d54ffe6e5a908927fc990dae24f734abaa4` |
| `words.tsv` (\(q,S\),mask,\(K,Q,D\),gcd, length, sum, max) | `62b8ee2172ac08146f092f667c0d37c9f60748b23fbba00023114ef92fac8687` |
| `edges` (pair-test generator graphs) | `48955eb98bab7aea78f831fcaddb885d0a5eeb0091de72cf5e24a0a44634bead` |
| `w0` (weights \(k\le34\)) | `78943bec6548504db21a8b98338ac091e80d122b43b0e8cf91fe333204a9774e` |

**[C] Selected weights** (\(w_k:v_2\)):

| \(k\) | \(3+\) | \(3-\) | \(3d5\) | \(5+\) | CF1 |
|---|---|---|---|---|---|
| 6 | 23:0 | 40:3 | 37:0 | 29:0 | 38:1 |
| 7 | 47:0 | 80:4 | 67:0 | 61:0 | 72:3 |
| 8 | 111:0 | 144:4 | 131:0 | 125:0 | 140:2 |
| 9 | 241:0 | 270:1 | 259:0 | 275:0 | 264:3 |
| 31 | 1073700095:0 | 1073783552:8 | 1073696129:0 | 1073737957:0 | 1073662208:8 |
| 34 | 8589884793:0 | 8589984390:1 | 8589854119:0 | 8589966485:0 | 8590247152:4 |

CF1 only: \(v_2(w_{62})=4\), \(v_2(w_{126})=5\), \(v_2(w_{254})=6\), \(v_2(w_{510})=7\), \(v_2(w_{512})=8\).

**[C] Control cycles** (\(S,K,D,Q\)):

| cycle | \(S\) | \(K\) | \(D\) | \(Q\) |
|---|---|---|---|---|
| \(1\) | 2 | 1 | 1 | 1 |
| \(3-\) at 5 | 3 | 2 | −1 | 5 |
| \(3-\) at 17 | 11 | 7 | −139 | 2363 |
| \(3d5\) at 187 | 27 | 17 | 5077565 | 189900931 |
| \(5+\) at 13 | 7 | 3 | 3 | 39 |
| \(5+\) at 17 | 7 | 3 | 3 | 51 |

**[C] Notation (`M8`).**
- \(U,V\) denote plots in §181.2 and multipliers in §181.3.
- \(A\) is the affine section, the Beatty set and \(A_0\).
- \(B\) is the normal closure, the grid parameter and \(B'\).
- \(D\) is the cycle denominator and \(F^{-1}TF\).
- \(w\) is the weights, the tail and the commutator.
- \(\lambda\) is the shapes and \(\log_23\).
- \(K\) is the odd count and the kernel \(K_m\).
- \(\delta\) is the dimension, and \(\delta_0=2-\lambda\).

---

## Referee Certification Record

- **Verdict.** `STAGE-2 CERTIFIED WITH ERRATA` (Wave 153 cross-model hostile refereeing of Candidate Dossier #57; Stage-1 Wave 129B, Continents 181–182, Tests 208–209). **0 fatal errors, 6 errata (`E1–E6`), 11 minor notes (`M1–M11`).**
- **Integrity.**
  - The frozen statement digest `9932b904…c74f` was verified. The manifest verifies 35/35 in place.
  - The Stage-1 driver is **not** relocation-safe (`E1`). It changes directory to its original location before checking, and its manifest lists a file outside the bundle. A relocated copy therefore verifies the original instead of itself, which recurs Dossier #56 `E1`.
  - With the location dependency removed, the relocated replay passes in 4.92 s (40.9 MB peak) under the 240 MB / 12 s cap. All 20 certificates and the assembled manuscript are byte-identical. All five C11 programs compile with zero warnings under `-Wall -Wextra -pedantic`.
  - Tamper tests fail closed: a certificate digit fails the manifest; the same edit with a re-hashed manifest fails recomputation; an output-changing source edit fails recomputation. An untampered relocated copy passes. As with Dossier #56 `M2`, an assertion-only weakening is undetectable by self-replay (`M10`).
- **Independent recomputation.** The referee wrote clean-room C11 and standard-library Python code from the definitions alone (13 programs, 21 capped runs, all exit 0). The checks span 12 families: **7,703,676 exact assertions and 1,046,574 record-level comparisons, with 0 unexplained mismatches.**
  - **Weights and signs.** All 136 integer weights \(k\le34\) reproduce, by a meet-in-the-middle evaluator anchored by brute force. The complement identity holds, and the sign table holds through \(t\le34\) (CF1 \(t\le21\)).
  - **CF1.** The envelope holds at every \(k\le512\) and is sharp at all eight points \(2^{m+1}-2\). The DP is anchored by brute-force Gray iteration for \(k\le21\).
  - **Permutations.** All 70 code rows, all statistics, 65 shapes, 65 \(f^\lambda\) values and 65 tableau pairs for five maps reproduce. Evacuation and reversal were checked on the actual tails. The type-\(B\) formula was checked against BFS on all of \(B_1,\dots,B_5\). The \(C_j\) recursion and criterion hold.
  - **Groups.** An independent BSGS engine for tree 2-groups reproduces every entry of the \(N\le256\) table. It also confirms every finite consequence of Lemma A (\(U,V\in J_t\); \(M^2,V\in[J,N]\); \(i(N_{t-1})\le J_t\); right-projection surjectivity), the \(G_u\) reduction and the \(i\)-identity.
  - **Numeration.** Encoding, decoding, the transducer, the dictionary and the length laws hold for every \(n\le10^5\), and the loss balance holds on all \(10^5\) trajectories.
  - **CFs and gaps.** Both 51-term CFs reproduce from 420-digit logarithms. All 18 gap rows, including \(K=397{,}573{,}379\), reproduce by Sós's nearest-return method, a different route from the paper's. Direct sorting confirms them through \(K=190{,}537\).
  - **Census.** All 1,046,264 per-word records, 310 strata and 38 summary rows reproduce, including the comparator floors.
  - **Beatty and controls.** The Beatty table reproduces with exact power-comparison membership, and \(0\le E<16/25\) holds on every start. All controls reproduce, and the hard constants of §182.5 were checked exactly.
  - **Not re-implemented.** The loop-rank projection certificate for \(G_{-1}\) was replayed only. Its inputs (center invariance, shell masses, vertex and pair counts) were checked.
- **Dependency audit.**
  - Every internal `[R]` anchor was located: Dossier #21 §4.1 (4)–(6), §4.5, §5; Dossier #20 §20.7 (11); and Dossier #7 Theorem B, which carries an External-Review Flag.
  - Prior-art overlaps with Dossiers #4, #26, #28, #34, #36, #37, #43, #44, #47, #48, #49, #51 and #56 are recorded in the crosswalk.
  - No contradiction with the Elimination Filter or any certified dossier was found. The orders \(j_t\) agree with Dossier #28's \(h_n\) through depth 8.
- **Absorbed errata.**
  - `E1` Path-free, relocatable replay; the manifest is confined to the bundle.
  - `E2` Dossier #28 Theorem P supersedes the Stage-1 \(\delta\) bracket and already proves \(g_t(H)=\delta2^t+O(t)\). Odd units in \(J\), \(G_5\), \(G_{-1}\) and the projection test are new.
  - `E3` §182.5 is credited as an extension of Dossier #36 Theorems 140.4–140.5, which supply the \(q=3\) leading constant.
  - `E4` Crosswalk for signs (Dossiers #34, #28), CF1 proof ingredients (#34 §9), RSK reversal (#49), Ostrowski (#26) and Gate-0 controls (#56, #47, #48, #43, #44, #49, #4).
  - `E5` External dependency map: the §182.4 conditionality and standard literature (Akiyama–Frougny–Sakarovitch, Ostrowski, Sós, Hecke–Kesten–Oren, Bernstein–Lagarias, Schensted–Greene–Schützenberger, Frame–Robinson–Thrall, Björner–Brenti, Abercrombie and Barnea–Shalev).
  - `E6` Corrected summary: relative rather than "exact" dimensions; tableaux through \(t=13\); the three-distance formula proved for all \(K\) but evaluated at nine; \(3^k-1\) only; finite Beatty counts only; an asymptotic CF bound; "refutes the proposed alternative" in place of "disproves".
- **Absorbed minor notes.**
  - `M1` Shell endpoints \((3^j/2,3^j]\), immaterial.
  - `M2` The missing step \(i(T^{-1}bT)\equiv i(b)\) in Lemma A.
  - `M3` \(h\to\infty\) suffices; classical status; novelty not claimed.
  - `M4` Non-effective \(S_0(q)\); the Hoeffding term is meaningful only for \(S\gtrsim5.8\cdot10^4\).
  - `M5` Finite \(G_5,G_{-1}\) orders lag the limits; the loop-rank certificate was replayed only.
  - `M6` §181.3B–C were read at sketch level.
  - `M7` \(5^k-1\) is observed, not proved.
  - `M8` Notation overloads.
  - `M9` Public hygiene: no absolute paths, Stage-1 file names or internal labels.
  - `M10` Self-replay cannot detect an assertion-only weakening.
  - `M11` Continent labels are mapped to dossier numbers (C162 → #47, C167 → #49, C170 → #51).
  - Autopsy and STATUS wording is referred to the maintainers' reconciliation pass.
- **Residual trust.**
  - The paper proofs were read by the referee, with no kernel check.
  - The normal-subgroup estimate and the projection-test proof were read at sketch level.
  - §182.4 is conditional on Dossiers #21 and #7.
  - Open (`[H]`): the exact value of \(\delta\); existence and value of \(\lim g_t(G_{-1})/2^t\); a leading CF-length constant for \(q=5\); and periodicity of \(v_2(w_k^-)\).
