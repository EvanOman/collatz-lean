# Stage-2 Referee Report

**Manuscript:** "Unconditional circuit complexity via rectangular-matrix determinant spaces, and superlinear factor complexity and non-automaticity of parity words for divergent trajectories." Two parts: Part I (exponent 1/8) and Part II (exponent 1/7, Theorems A, B and C, §§4–5).

**Referee standard:** a line-by-line audit at the level of a top general journal, backed by an independent exact or numerical stress-test of every finite identity that can be checked. No edits were made to the source repository.

---

## 0. Summary of verdicts

| Claim | Verdict |
|---|---|
| **1a.** Part I: $m(K)\gg \log K(\log K/\log\log K)^{1/8}$, short-period partition bound, defect bound (2) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |
| **1b.** Part II, Theorem A: exponent $1/7$ for cycles and for prefixes of nonrepeating orbits | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |
| **2.** Theorem B ($P(N,n)/n\to\infty$) and Theorem C (non-automatic, non-morphic parity) | **STAGE-2 REJECTED / BLOCKING GAP**. The gap is one of verification, not a located error; see §3. The named examples (Thue–Morse, Rudin–Shapiro, paperfolding and Baum–Sweet in their standard 0/1 codings, $q=3$) are excluded rigorously by an elementary density argument, independently of Theorems B and C. |
| **3.** Hereditary ternary-tree bounds (14), pruning, energy and sumset bounds, and the binary-gap entropy bound (17) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |

The most delicate imported input is Evertse–Ferretti, Proposition 12.1. I checked it against the published text (Ann. of Math. 177 (2013), §12). Its specialization to $N=2$ (projective lines) is exactly display (11) of Part I and the corresponding display in Part II A5. This covers the degree ratio $r_h/r_{h+1}\ge 2m^2/\varepsilon$, the height condition $H_2(T_h)^{r_h}\ge (e^{\sum r}H_2(P))^{(N-1)(3m^2/\varepsilon)^m}$ with $N-1=1$, grids of size $N/\varepsilon=2/\varepsilon$, and the conclusion of a nonzero divided derivative with $\sum_h r_h^{-1}\sum_l i_{hl}\le 2m\varepsilon$. The invocation is correct.

---

## 1. Claim 1a (Part I, exponent 1/8)

### 1.1 Reduction to minimal nondegenerate zero sums (§1, §1.1)

- **Telescoping identity (3).** With $W_i=2^i3^{u-u_i}$ and the shift $c=Q/(3^v-2^b)$, $W_a(x_a+c)=W_{b'}(x_{b'}+c)$ on each exact power. Summing gives (3). Verified by hand.
- **Coverage of $[0,L]$.** Take a cut strictly inside a piece $[a,b')$. The left partial sum, before clearing denominators, is $W_a(x_a+c_a)$. This vanishes only if $x_a$ is the fixed point of the template's affine map, which would mean a return after one copy. That is impossible on a nonrepeating orbit, and on a cycle because the interval ($\le 3K/4$ shortcut steps) is shorter than a lap ($S\approx 1.585K$). An all-zero template has $c=0$, and that case is harmless because the partial sum is then $W_ax_a\neq0$. Boundary times are themselves term times, so the closed spans cover them. **Correct.**
- **Partition into minimal zero sums.** A zero-sum list of nonzero terms always splits into inclusion-minimal zero-sum sublists: remove one, and the remainder still sums to zero. Coverage is applied to this partition. **Correct.**
- **Choice of component and the bound $R\ge c_*T_0$.** There are at most $2r+2$ terms, so with the initial component of span $<L/2$, some other component has span $\ge L/(4r+4)$. The denominators $3^v-2^b$ are odd and prime to 3, so clearing them does not disturb the 2-adic or 3-adic structure. The coefficient cost is $O(r^2K^\eta)=o(T_0)$ because $T_0\ge K^\beta/(4r+4)$ and $\beta>\eta$. The bound $\log_2y\le L/4$ follows from $x_t+1\le(3/2)^t(M+1)$ together with $\log M=O(\log K)$. Removing the latest term (the $Y$ term if present) gives $2^{T_0}\mid\sum z_i$. Every nonempty subsum of the remaining $n$ terms is nonzero: the subset is a proper subset of a minimal zero sum, and the full remaining sum equals minus the removed term. **Correct**, including the case where intermediate terms cancel.
- **$\log M=O(\log K)$.** Any bound $\Lambda\gg K^{-C}$ for $|S\log2-K\log3|$ suffices, and Baker–Wüstholz or Matveev (two fixed logarithms) supplies one. **Correct.**

### 1.2 Lattice, successive minima and gap (§2.1)

- **Covolume.** The map $w\mapsto(\sum w_i,w_2,\dots,w_n)$ is unimodular. Together with CRT this gives index $2^{T'+\sum_{i>1}a_i'}\prod3^{b_i'}$, and the scaled covolume is $e^{R}$. **Correct.**
- **Successive minima.** Minkowski's second theorem for the unit cube gives $R-\log n!\le\sum u_i\le R$. Part I's upper bound "$\le R+n\log 2$", obtained by a lattice-point count, is valid but unnecessary (**minor**).
- **$\sum|u_i|\ll T'$.** Part I's justification ("integrality and the columns $6^{T'}e_i$") only bounds $u_n$ from above. Part II's argument is the correct one: vectors of norm $\le e^{-s}$ are supported on $\{i:\log|c_i|\ge s\}$, so $\sum u_i^-\le\sum\log|c_i|$, and hence $\sum u_i^+\le T'\log2$. **Minor: replace Part I's sentence with Part II's argument.**
- **Gap.** $u_1\le0$ because $z$ has norm 1, and $u_n\ge(R-\log n!)/n>R/(2n)$. At most $n-1$ minima split $[R/(4n),R/(2n)]$ into $\le n$ pieces, so some gap has length $\ge R/(4n^2)$. Since $z$ has norm $1<e^{u_{k+1}}$, $z\in U$. **Correct.**

### 1.3 Plücker height lower bound (6) and the basis-exchange lemma (§2.2)

- **Connectivity.** Let $C$ be the connected component of row 1, and suppose the sum row is not in $C$. Then $\sum_{i\in C}e_i^*|_U$ has basis support both inside and outside $C$, so it is $0$ and $\sum_{i\in C}z_i=0$. Since $\sum_{\text{all}}z_i\neq0$, this is a forbidden nonempty zero subsum. **Correct.**
- **Two bases sharing $k-1$ rows.** Take a shortest (hence chordless) path row1 $=b_0,n_1,b_1,\dots,n_l,b_l,s$, with the $b$'s basis rows and the $n$'s nonbasis rows. Modulo the off-path basis, $\{b_0,n_1,\dots,n_l\}$ and $\{n_1,\dots,n_l,s\}$ are triangular (lower-bidiagonal) in $b_0,\dots,b_l$, so both are bases. **Correct.** Stress-test: 233 random instances with no zero subsum ($2\le n\le6$, $1\le k<n$). In every case some $k-1$ coordinate rows completed both row 1 and the sum row to a basis.
- **Height inequality.** For the lower bound, $|a||a|_2|a|_3\ge1$, and $|b/a|_2\ge|r|_2\ge 1/|r|\ge1/(nH(U))$, where $r$ is the reduced numerator of $b/a$ by Cauchy–Binet. For the upper bound, Hadamard-type expansion at $\infty$ and divisibility at 2 and 3 apply, with the row-1 weight $-T'\log2$ carried by the sum row. Since $\log|c_i|\ge0$, $\sum_{i\in I}\log|c_i|\le\sum_{\text{all}}$. So $\log H(U)\ge R-ku_k-\log(nk!)\ge R/2-\log(nk!)$. **Correct.**

### 1.4 Column bounds (7)

Gaussian elimination with largest-entry pivoting at most doubles the sup norm per step. Rounding the residual coefficients to $|\theta|\le1/2$ (size reduction) gives $|(h_j)_i|\le e^{\alpha_i+O(n)}e^{u(\min(i,j))}$. Suppose a column uses only $h_1,\dots,h_k$. Each term of the minor on the last $p$ pivot rows takes one entry of that column, and that entry saves $u(i)-u_k\ge g$. **Correct.**

### 1.5 The space $V_d$, the distinguished basis and the variance (§3.1)

- **Chart bounds.** On $[I_p;Y]$ the minors are all minors of $Y$, together with 1. Diagonal products, which are leading terms in row-major lex order, layered on the $n-1$ diagonals give the lower bound $(1+\lfloor D/(n-1)\rfloor)^b$. Counting monomials of degree $\le 2Dl$ gives the upper bound, and $b\ge nl/2$ gives a ratio $\le 32^b$. Subdividing into $6b$ intervals forces some ratio $f(d)/f(d-s)\le2$ with $s\gg d/n^2$. **Correct.** Stress-tests used exact dimensions from the hook-content formula, cross-checked against SSYT enumeration. The sandwich and the $32^b$ ratio held for all $2\le n\le8$, $1\le p<n$ and the tested $D$. The good interval existed in every case with $n\le5$, $D_1=100n^2$, with $\min s n^2/d=0.574$.
- **Variance formula (8)/(6).** I verified it exactly, in rational arithmetic, as a weight-multiplicity statement for the $GL_n$-module of highest weight $(d^p)$, whose basis is SSYT of $p\times d$ rectangular shape. ${\bf E}t_i=pd/n$ holds, as do $b_0={\bf E}(t_i^2-t_it_j)=\frac{p(n-p)d(n+d)}{n(n^2-1)}$ and ${\rm Var}(\sum w_it_i)=b_0\sum(w_i-\bar w)^2$ for random integer weights. Every $(n,p,d)$ with $n\le5$, $d\le4$ and $\binom np^d\le2\cdot10^4$ was tested, with **exact equality** in all cases. Any product basis consists of weight vectors, so its row-count distribution is the character. The formula therefore holds for the distinguished basis. **Correct.**

### 1.6 Local conditions, Siegel's lemma and vanishing (§§3.2–3.3)

- With $|w_i|\ll T_j$ at each place, ${\rm Var}_v\ll\sum_j d_j^2T_j^2\ll BW^2$. Chebyshev with threshold $\theta BW/N^4$ discards $O(N^8/(\theta^2B))$. **This is exactly the source of the 8th power.** Marks are independent across tensor blocks, each with probability $\ge1/2$, and each marked block saves $s_jg_j\gg (d_j/n^2)(c_*T_j/4n^2)\gg W/N^4$. Retaining $\ge0.9\mathcal D$ basis elements at each of three places leaves $\ge2.7\mathcal D$ unknowns against rank $\le2\mathcal D$. The Siegel box with $J=(3U_0H_0)^4$ works because $U_0\ge1.35V_0$, so $J^{U_0-V_0}\ge J^{0.35V_0}>(3U_0H_0)^{V_0}$, using $4\cdot0.35>1$. The polynomial $P$ is nonzero by independence within each list. **Correct.**
- **Vanishing.** All substituted columns lie in the lattice, so the finite-place bounds hold exactly for every product of minors. At $\infty$, a $Z^{i}$-coefficient loses at most $i_j$ savings of size $O(T_j)$ in block $j$, costing in total $O(W\sum i_j/d_j)=O(c_2BW/N^4)$. The sum of the three log norms is $(3\theta-c_1/4+O(c_2)+o(1))BW/N^4<0$. Interpolation (degree $\le d_j$ per multiplier, grid of $2d_j+1$ points) extends the vanishing to all rational columns with $v_j\in U_j$. **Correct.**

### 1.7 Binary lines (§3.4) and the Evertse–Ferretti input (§3.5)

- **Frame.** The frame is chosen by a non-root of one product polynomial of total degree $\le 2^{BN}\cdot\mathrm{poly}(K)$, so the entries have log size $O(BN+\log K)$. By Cauchy–Binet, $(A_I)=\mathrm{compound}(B')\cdot p(U)$. Inverting the compound costs $O(n^2(BN+\log K+\log n))=o(T_j)$ in log height. **Correct.**
- **Spanning tree.** The product of the edge-ratio heights bounds the projective height: clear all edge denominators and use root paths. Since the tree has $<2^{n}$ edges, some adjacent ratio has log height $\gg T_j/2^{n_j}$. Transversality makes every $A_I\ne0$. **Correct.**
- **Restriction.** Subtracting the shared-column combination leaves all maximal minors unchanged. Vanishing of the directional coefficients for all directions $(X_1,Y_1)$ is equivalent to vanishing of all divided partials of weighted order $\le2B\varepsilon$. $P_*$ is homogeneous of degree exactly $d_j$ in $(X_j,Y_j)$ and is nonzero at $(1,0)$ by the frame choice. **Correct.**
- **Hypotheses of Proposition 12.1 (N=2), verified against the source.**
  - Degree ratio: $d_j/d_{j+1}\ge N^{40}/3\gg 2B^2/\varepsilon\asymp N^{20}$.
  - Height condition: the left side is $\gg W/2^N$. The right side is $\le\exp(B\log(3B^2/\varepsilon))\cdot(BN\log K)^{O(1)}BW/K^\gamma\le K^{-\gamma/2}W$, because $B\log(3B^2/\varepsilon)=O(C_0N^8\log N)\le(\gamma/4)\log K$ for small $c_0$.
  - **All exponential-in-$n$ or exponential-in-$B$ factors enter only as multiplicative losses against the height gain $K^{\gamma}$. None enters the count $B$ of separated scales.** That is the claimed mechanism, and it holds.

### 1.8 Counting (§4)

Each cheap scale yields a span in $[3t/(4r+4),3t]\subset[K^{\gamma},K]$. Index gaps of $\lceil45\log_4N\rceil$ give span ratios $\ge N^{45}/(4r+4)\ge N^{40}$, so there are $O(C_0N^8\log N)$ cheap scales. With $r\asymp c(\log K/\log\log K)^{1/8}$ this is less than half the $\asymp(1-\beta)\log_4K$ scales. Restricting a partition of period-$\le K^\eta$ pieces to the intervals adds $O(\#\text{scales})$ exact powers, so $J\gg_\eta r\log K$. Constant runs give $J\le2m$, and (2) follows by cutting at mismatches and isolating large letters. **Correct.**

### 1.9 Minor revisions for 1a

1. In (5), replace the lattice-point-count upper bound by Minkowski's $\sum u_i\le R$, and replace the "$|u_i|\ll T'$" sentence by Part II's support argument.
2. In §3.2, state explicitly that $|\alpha_i|,|u_i|,|\rho_i|,|\sigma_i|\ll T_j$, because the per-place variance bound $\ll W^2$ per block depends on it.
3. In §3.5, cite the proposition with its general hypothesis $(N-1)(3m^2/\varepsilon)^m$ and note that $N-1=1$. Also note that grid points are integer multiples of a primitive representative, so separate homogeneity removes the multiplier.
4. The Siegel lemma paragraph states "$J=(3U_0H_0)^4$" without the inequality that justifies it. Add one line.

---

## 2. Claim 1b (Part II, Theorem A, exponent 1/7)

Steps A1–A3 repeat Part I for a general odd $q$ and odd $d_0$. The only changes are coordinate rows at every $p\mid q$ and the requirement $\log_2(q/2)<(a-1)/4$. Both are correct, and the denominators $q^v-2^b$ are odd and prime to $q$.

### 2.1 The new mechanism (A4): one statistic, one displaced row

The Part I losses came from three separate per-place fluctuations of size $\sqrt B\,W$. Part II controls instead:

- $D=A+C+E$ on the input basis (coordinate rows, distinguished construction). Its row coefficients are $\log|c_i|+u(i)-{\bf 1}_{i=1}T_j\log2$, with $\ell^1$ norm $O(T_j)$. Combined with the scaling $d_jT_j\asymp W(n_j/N)^4$, the per-block variance is $\ll(d_jT_j)^2/n_j\le W^2/N$, so ${\rm Var}(D)\ll s_0^2=BW^2/N$. **Verified.**
- $Z=\sum_jT_j\log2\,t_{j,1}$. It has the same variance bound and the fourth moment $\ll W^2s_0^2+s_0^4\ll s_0^4$, because $B\ge N$ and $|Y_j|\le d_jT_j\log2\le3W$. **Verified.**

**Transition law (9).** The output rows are $(s,e_2,\dots,e_n)$ with $e_1=s-\sum_{i>1}e_i$. By multilinearity, an input product can reach an output product only if $t'_1\le t_1$, $t'_i\ge t_i$ for $i>1$ and $\sum t'=\sum t$. Expansion in a basis of weight vectors preserves the multidegree. Consequences:

- $\delta=Z-Z'\ge0$.
- $E'-E=T\log2(t_1-t'_1)+\sum_{i>1}\sigma_i(t'_i-t_i)\le\delta$, since $\sigma_i\le0$.
- $|A-A'|+|C-C'|\le 2\max|w|\,(t_1-t'_1)\ll\delta$.

**Correct.** Exact stress-test: input bases of standard monomials in coordinate rows were expanded in the output standard-monomial basis (row 1 replaced by the sum row) for $(n,p,d)\in\{(3,1,3),(4,2,1),(4,2,2),(3,2,3)\}$. All 157 nonzero transition coefficients satisfied $t'_1\le t_1$ and $t'_i\ge t_i$.

**Box and rank count.** The counting argument holds step by step:

- Retained inputs satisfy $D\le L_0s_0$, $Z\le\mu+L_0s_0$ and have $\ge B/4$ marks. They make up $\ge\mathcal D/2$ by one-sided Chebyshev and Chebyshev on the marks, since ${\bf E}D\le0$.
- A bad output reached from box $(a,c)$ forces $(L_1-L_0-2)s_0<\delta\le L_0s_0+\mu-Z'$. The output distribution of $Z'$ equals the input distribution by row symmetry, so ${\bf E}Z'=\mu$.
- Each output lies in $\ll(1+L_0+|\mu-Z'|/s_0)^2$ boxes. Using $x^2{\bf 1}_{x>\lambda}\le x^4/\lambda^2$ and the fourth moment, the bad (output, box) pairs number $O(L_1^{-2})\mathcal D\le\mathcal D/4$.
- Hence some box has $|I_{\rm box}|-\#\text{reachable bad}\ge\mathcal D/(4J)$.
- The projection of ${\rm span}(I_{\rm box})$ onto the bad outputs lands in the span of the reachable ones, so the kernel lies in the good-output span and has dimension $\ge\mathcal D/(4J)$.
- Siegel's lemma with $M=(3U_0H_0)^{8J+1}$ works because $(8J+1)\mathcal D/(4J)\ge2\mathcal D\ge V_0$. With $J\ll N^{10}$, the log coefficient size is $(BN\log X)^{O(1)}\sum d_j=X^{-\gamma+o(1)}BW$.

**All correct.**

**Product formula (A5).**

- The finite places contribute at most $c+(-a-c+L_1s_0)$, and $\infty$ contributes at most $a-c_1BW/N^4+O(c_2BW/N^4)+o(BW/N^4)$.
- The sum is negative iff $L_1s_0<\tfrac12c_1BW/N^4$, that is, $B\gg N^{7}$, using $s_0/(BW/N^4)=N^{7/2}/\sqrt B$. **This arithmetic is correct, and it is exactly where $N^8$ becomes $N^7$.**
- The Evertse–Ferretti check proceeds as before:
  - Degree ratio $\ge(2/N)^4N^{40}/3\gg N^{18}$.
  - Left side $\gg W/(N^42^N)$.
  - Exponential factor $\exp(O(C_0N^7\log N))\le X^{\gamma/4}$.

**Answer to the referee question.** Is "replacing row 1 by the sum row at 2 moves only occurrences of ONE row" fully rigorous? **Yes.** I found no hidden multi-place truncation or Siegel defect. The statistic actually controlled at 2 is the output $E'$, and its deviation from the input bookkeeping $E$ is one-sided ($\le\delta$) and paid for through $Z$, whose fluctuation is $O(s_0)$. The marks and the infinity savings are computed on the input basis only, which is the basis the infinity bound uses. Roth-index bookkeeping is unchanged from Part I.

### 2.2 Counting (A6)

$\gamma=(1+\eta)/4$, and spans lie in $[X^{(1+\eta)/2}/(4r+4),X]\subset[X^\gamma,X]$. The prefix version needs $\log_2y\le L/4$, which holds for $t\ge X^{(1+\eta)/2}$ once $X$ is large relative to $x_0$. **Correct.**

### 2.3 Minor revisions for 1b

1. The **onset depends on the start** for prefixes, as the manuscript says. Every restatement of the claim (including the abstract-level summary) must keep "for $X\ge X_0(x_0,\eta)$".
2. Define $u(i)$, the pivot-order assignment, before (5) rather than inside the proof.
3. In A4, say explicitly that the input basis serves both $\infty$ and every $p\mid q$, and that marks and infinity savings are computed on the input basis only.
4. Display the inequality $x^2{\bf 1}_{x>\lambda}\le x^4/\lambda^2$ and the identity ${\bf E}Z'=\mu$, both used silently in the bad-pair count.
5. A3's "half of which contain $\gg d/n^2$ copies" should say "a basis containing $f(d-s)\ge f(d)/2$ products divisible by $\Delta^s$".

---

## 3. Claim 2 (Theorems B and C)

### 3.1 What is rigorous

- **B1** (exact local law $L_b(t)=b+v_2(x_{t+b}-x_t)$) and the first-repeat bound. **Correct.**
- **B2** (summability $\sum1/x_t<\infty$ for $q=3$). Starts in $[2^j,2^{j+1})$ are separated by their first $j$ letters. Words with $\le3j/5$ ones have endpoints $\le(j+2)3^{3j/5}$, and the rest number $\le(5/2)^j(3/2)^{-3j/5}$. Both bases are below 2 ($1.9332$ and $1.9601$). **Correct.** Consequently $\lambda s(t)-t\to+\infty$.
- **Corollary for named sequences ($q=3$, standard 0/1 coding).** By B2, the parity word of a nonrepeating orbit has lower one-density $\ge1/\lambda\approx0.6309$. Thue–Morse, Rudin–Shapiro and regular paperfolding have density $1/2$. Baum–Sweet has density $0$, since "101" is forbidden and so at most $O(7^{l/3})$ accepted strings exist. **These four exclusions are rigorous and elementary.** Two caveats: (i) the complemented Baum–Sweet coding has density 1 and is *not* covered by this route; (ii) for $q\ge5$ the density threshold $\log2/\log q<1/2$ no longer excludes density-$1/2$ words.

### 3.2 Theorem B: why it is not certified

The reduction to one passage is correct: at most $An$ times below $2^n$, $\Omega(n)$ cost per launch, $O(1)$ passages. The Rauzy-graph compression is also correct. The branch-count identity $\#\{\text{right-special}\}=p(k+1)-p(k)+D_k$ with $D_k\le1$ was verified exhaustively on 400 random binary words at every order. So are the Fine–Wilf periodic-string propagation and the telescoping identity (13).

The arithmetic contradiction is a compressed sketch of an Adamczewski–Bugeaud-type Subspace argument in a non-standard framework. I reconstructed the steps one at a time:

- the algebra of S-unit sequences modulo constants;
- its fraction field $F$ "by eventual evaluations";
- the growth-rate function $\rho$ and its additivity (via a greatest-term order);
- the Cramer-type inequality $\rho(c_{ib})+\alpha_{i_b}\le\alpha_i$.

That last inequality becomes valid once "reference coordinates" is read as coordinates in the minimal spanning sublist and the maximization is over determinants of the coefficient matrix. Each step admits a plausible proof, but several are asserted in one sentence where a complete argument is needed:

- **(B-i)** That $\rho$ is well defined and multiplicative on $F$: rate of a sum equals the maximal term rate on *every* infinite restriction. This needs an explicit statement of the S-unit-sum lower bound used, its height normalization, and why the vector of distinct representatives has projective height $2^{O(n)}$ uniformly once $J$ is fixed.
- **(B-ii)** The independence of distinct classes on every infinite restriction. This invokes the Evertse–Schlickewei–Schmidt unit theorem for sequences, together with a countable diagonal stabilization of "every test of a fixed finite multiplicative word in slopes". The exact countable family and the order of extraction relative to the choice of $J$ and the cube $E$ must be specified. As written, it is unclear that the stabilizations made before $J$ is chosen survive the later extraction.
- **(B-iii)** In the final Subspace application, the triangularity of the replaced forms needs the greatest monomial $m_*$ to be greatest within the support of $\gamma^{s}\sum_bJ_bZ_b$ *for each b separately*, under a translation-invariant total order. This holds, but must be stated, because coordinates are indexed by pairs $(b,e)$.
- **(B-iv)** Exactly one step relies on the uncited manuscripts' "finite language argument" for provenance. Theorem B therefore currently rests on the reader reconstructing it.

**Verdict on B.** I found no false step and no counterexample. The proof, however, is not checkable at Stage-2 standard as written. Items (B-i) and (B-ii) are load-bearing and are currently asserted, not proved. This is **blocking for certification, and probably repairable** with a full write-up of perhaps 8–12 pages.

### 3.3 Theorem C: why it is not certified

Theorem C builds an Adamczewski–Faverjon/Philippon-type *two-completion lifting theorem* for a possibly singular Mahler system from scratch, in about two pages. The ingredients are:

- torus-translate orbit closures;
- C3: relative algebraic closedness of $k_0(X)$ in $F$, via purity of the branch locus, Riemann existence and weight width;
- C4: shifted pairs, the Nullstellensatz, a 2-adic implicit-function branch, a Siegel-type auxiliary construction and a Gauss-norm contradiction.

I checked the skeleton:

- The dimension count with $\nu=\lfloor cDd^{1/r_1}\rfloor$ is consistent.
- The norm upper bound $\exp\{(C'D-\nu\log2/2)L_n\}$ against the Liouville lower bound $\exp(-C'''DL_n)$ is consistent.
- The C1 argument that the lower one-density cannot equal $\theta=\log2/\log q$ (by Gelfond–Schneider) is correct.

However:

- **(C-i)** C3 asserts that the base change of $S^*E$ to $k(X)$ is a field equal to $E$, and that "pullback preserves normality". The sketch needs a precise statement: which finite étale or isogeny map, over which base, and why $E\subset$ the series field is stable under it.
- **(C-ii)** C4's claim that $g\not\equiv0$ uses that rational functional identities proved formally also hold in the real completion "since the series converge absolutely there". The real evaluation point $\alpha_i=2q^{-\epsilon_i}$ has $|\alpha_i|_\infty\in\{2,2/q\}$. Convergence of the *specific* series is proven in C1, but the identity $f=Rf_0$ involves rational functions whose real-analytic continuation to the iterates needs justification (no poles along the real iterates).
- **(C-iii)** For automatic sequences, Theorem C is logically redundant given Theorem B (Cobham: $p(n)=O(n)$). The headline "no integer base of automaticity survives" therefore inherits the status of B and C.

**Verdict on C.** Not verifiable at the required standard. No error was located, and it is plausibly repairable, but only as a stand-alone paper.

### 3.4 Overall Claim 2 verdict

**STAGE-2 REJECTED / BLOCKING GAP (verification gap).** "Unconditional superlinear complexity" and "exclusion of all $k$-automatic and all morphic parity words" should be downgraded to **[P-sketch]** until (B-i), (B-ii), (C-i) and (C-ii) are written out in full.

The rigorous statement available now is this: for $q=3$, Thue–Morse, Rudin–Shapiro, regular paperfolding and Baum–Sweet (standard codings) are excluded by density.

---

## 4. Claim 3 (hereditary trees, energy, sumsets, binary gaps)

- **Smallest child $\le h$.** Cycle points of $3x+d$ with $3\nmid d$ are units mod 3. Formal inversion $U$ with $a\in\{1,2\}$ makes failure depth increase by one along every binary edge, so each finite depth occurs at most once per path, giving $\le h$ points. A node with a common earlier failure has $\le h$ points. Otherwise $U^j$ has slope $2^s/3^j$, the three children map to distinct residues mod 3, and the failure child has $\le h$ points. **Correct.** Tested on 221 genuine primitive integer cycles of $3x+b$, built from random words with letters in $\{1,2,3,4\}$ by the rotation construction. In every case the smallest ternary child was $\le h$.
- **$P_3(B)\le\frac32hn\log_2n$.** A 3-AP satisfies $d_x+d_z\equiv2d_y\pmod 3$ at its first differing digit, which forces three distinct digits. That gives $\le3bc\le3bh$ per node. With $b$ the second-largest child, $nH(a,b,c)\ge nH_2(b/n)\ge2b$ (verified exhaustively for $n<50$), and the entropies telescope to $\le n\log_2n$. **Correct**, and confirmed on all 221 cycles.
- **Pruning $\ge\min(n,(n+H)/3)$.** I verified the three-case induction step exhaustively for $1\le H\le16$, $n\le50$ and all $a\ge b\ge c$, $c\le H$. The binary case $c=0$ is included. **Correct.**
- **Scalar inequalities.**
  - $a^{p_0}+b^{p_0}+4(ab)^{p_0/2}\le(a+b)^{p_0}$ and $a^\lambda+b^\lambda+(ab)^{\lambda/2}\ge(a+b)^\lambda$ hold on a 2001-point grid, with equality at $a=b$ and at the endpoints.
  - The series ratios are $0.1096$ and $0.5518$, both $<1$.
  - Part II's $(p_0-1)(3-p_0)/6$ agrees with Part I's $2(s-1)(3-s)/(3c)$ at $c=4$.
  - **Correct.**
- **Energy.** The three unordered sum types have distinct next digits. Mixed equal sums are bounded by $\sqrt{E_aE_b}$ (Cauchy–Schwarz on difference representations), giving $E\le E_a+E_b+4\sqrt{E_aE_b}$. Terminal energy is $\le a^3\le H^{3-p_0}a^{p_0}$. $E^{1/4}$ is subadditive over disjoint sets. Repeated pruning gives geometric sizes. **Correct.** For $h=0$, $E\le n^{p_0}$ held on all tested binary cycles.
- **Sumset.** With orientation chosen so the digit increments agree, the pure types are separate and the mixed types share one digit. The inequality $(a_0b_0)^t+(a_1b_1)^t+\max(\cdot)\ge((a_0+a_1)(b_0+b_1))^t$ reduces to the endpoints by the stated derivative sign. Random stress test, $6\cdot10^4$ samples: minimum relative slack $1.8\cdot10^{-6}\ge0$. The terminal case, unary splits with empty children, and differences all check. **Correct.**
- **Binary gaps.** For a pure $\{1,2\}$ open path, $H=1$, so $E_+(X_T)\le$ (constant) $T^{\log_26}$. Under $y_j\ll j^p$, B2 gives $S_T=\lambda T+O(\log T)$. The first $T$ gap words of length $\lceil p\log_3T\rceil+C$ are distinct, by congruence mod $2\cdot3^r$ and the size bound. Uniform window entropy $\le r\,H_2(\lambda-1+o(1))$ then gives $p\ge\lambda/H_2(\lambda-1)=1.61884\ldots$. **Correct.**

**Minor revisions for 3.**
1. State that the constants in $E_+\ll$ and $\min(|B+B|,|B-B|)\gg$ are absolute: the geometric fourth-root sum and $3^{-\lambda}$.
2. In the 2-tree induction, state explicitly how two nodes at different split depths are aligned (a unary split with an empty child), and note that this uses $b_0^t+b_1^t\ge(b_0+b_1)^t$.
3. The $p\ge\lambda/H_2(\lambda-1)$ bound needs $d_0=1$, $h=0$ along the whole prefix, and B2. Put those hypotheses in the boxed statement.

---

## 5. Independent verification performed

A standalone exact- and float-arithmetic script was run under a 240 MB virtual-memory cap and a 12 s timeout per section. All 24 checks passed, with 0 failures:

| Check | Scope | Result |
|---|---|---|
| Variance/mean formula (6)/(8) | all SSYT, $n\le5$, $d\le4$, $\binom np^d\le2\cdot10^4$, exact rationals | exact equality |
| $V_d$ dimension sandwich, $32^b$ ratio | hook-content, $n\le8$ | pass |
| Hook formula vs. enumeration | 4 cases | pass |
| Good interval $f(d-s)\ge f(d)/2$ | $n\le5$, $D_1=100n^2$ | pass, $\min sn^2/d=0.574$ |
| Transition monotonicity (9) | 4 $(n,p,d)$ cases, exact | 157/157 transitions |
| Basis-exchange lemma (6)/(4) | 233 random instances | pass |
| Rauzy branch identity | 400 random words, all orders | pass |
| Two scalar inequalities and series ratios | grid and closed forms | pass |
| 2-tree sumset inequality | $6\cdot10^4$ random | pass |
| Pruning induction step | $H\le16$, $n\le50$ exhaustive | pass |
| Entropy split $nH\ge2b$ | $n<50$ exhaustive | pass |
| Smallest child $\le h$, $P_3$ bound, $h=0$ energy | 221 real $3x+b$ cycles | pass |
| B2 bases; $\lambda/H_2(\lambda-1)$; degree-ratio exponents | closed form | pass |
| E–F Prop. 12.1 hypotheses | compared with the published text, §12 | match for $N=2$ |

These checks test finite instances and the exact statement of the imported theorem. They do not by themselves establish the asymptotic theorems.

---

## 6. Recommendation

- **Claims 1a, 1b and 3:** accept after the minor revisions listed in §§1.9, 2.3 and 4. The $1/7$ improvement is genuine. Its mechanism (controlling one displaced row through $Z$, with a fourth-moment bad-pair count) is sound. All exponential losses enter only against the $X^{\gamma}$ height gain, never into the count of separated scales.
- **Claim 2:** return for a complete proof. Until then, label Theorems B and C as proof sketches. Restrict the unconditional statement to the density exclusions in §3.1, and state the $q=3$ and standard-coding caveats there.
