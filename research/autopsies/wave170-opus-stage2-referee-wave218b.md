# Stage-2 Referee Report

**Manuscript:** *The parity permutation of the shortcut Collatz map: fixed words, rational orbits, cycle lifting and Boolean coordinates*

**Referee standard:** hostile, line-by-line, at the level expected of a top general journal. Every displayed identity in §§1–4 and the load-bearing parts of §5 were re-derived by hand. All finite claims were tested with two companion scripts, `verify.py` and `verify_arith.py`. These pure-Python scripts share no code with the submission, and each runs under a 240 MB virtual-memory cap and a 12 s timeout, finishing in about 4 s with **0 failures**. The submitted replay bundle was also run unmodified on a scratch copy and ended with `PASS: 0 errors`.

## Verdicts

| Claim | Verdict |
|---|---|
| 1. Fixed-point bounds, dimension zero | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |
| 2. Sign, cycle bounds, Haar benchmark, eventual order, Boolean coordinates | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |
| 3. Rational orbit classifications, backward denominators, integer involution | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |

No blocking gap and no counterexample were found. Every revision requested below concerns exposition, an unadvertised strengthening, or one weak side inequality that is asserted without proof. None affects a headline statement.

---

## Claim 1: fixed-point bounds and dimension

### 1a. Lower bound $\liminf F_n/(n\log_2 n)\ge 5/(2(1-\eta))>100/39$

**Constants.** $\eta=-\tfrac14\log_2\!\big((3+1/\sqrt2)/4\big)=0.0274266\ldots$, so $5/(2(1-\eta))=2.57050\ldots>100/39=2.56410\ldots$. The certified chain $1/\sqrt2<5/7$ gives $(3+5/7)/4=13/14$. Then $\eta>\tfrac14\log_2(14/13)>1/40\iff 14^{10}>2\cdot13^{10}$, which is true because $(14/13)^{10}\approx2.098$. With $\eta>1/40$ we get $5/(2(1-\eta))>5/(2\cdot39/40)=100/39$. ✔

**Power tests (the table in §3.1).**

- **Family A.** For the prefix $u=2^m-1$, $Q_m(u)=u$ and $T^m(u)=3^m-1$. Equation (1) then gives the condition $3^m=(\Phi(w)+1)/(w+1)$. ✔
- **Family B.** The manuscript writes "$T^{2r}(1/3)=2$", but equation (1) needs $T^{2r}$ of the **integer** prefix $u$, not of $1/3$. Writing $1/3=u+2^{2r}(-2/3)$ gives $T^{2r}(u)=2+2\cdot3^{r}$, because the prefix weight is $r+1$. The fixedness condition then becomes $2+2\cdot3^r+3^{r+1}w=\Phi(w)$, that is $(\Phi(w)-2)/(3w+2)=3^r$. This is the tabulated test, so the table is correct, but the one-line justification skips the correction term $2\cdot3^r$. **Minor revision:** display this step.
- **Ratios lie in $V_L$.** $\Phi(w)\equiv w\pmod 8$ on these classes, checked by hand. Family-A ratios are $\equiv1\pmod 8$, which forces even $m$, and family-B ratios are $\equiv3\pmod 8$, which forces odd $r$. Both are absorbed automatically by the count over $V_L$. ✔
- **Exhaustive check.** At $n=22$ with $3\le L\le 9$, `verify.py` compared the power tests with direct fixedness for every candidate word. There were **0 disagreements**, and the selected words are pairwise distinct: 188 from A and 20 from B, 208 in total, at most $F_{22}=324$.
- **Distinctness.** A and B overlap only at $m=2$. They are separated because B leaves more than $H_0$ bits after the two leading ones, while A leaves only $L\le H_0$. Within B, the first mismatch with $1/3$ falls at position $2r$, because digit $2r$ of $1/3$ is 0 and $w\equiv3\pmod4$ starts with 1. ✔

**Character bound (7).** I re-derived each step:

- **Linearization.** Since $2h\ge L$, $R(u+2^hv)=R(u)(1+2^h(B\Phi(v)-Av))\bmod 2^L$.
- **Primitive characters on $1+2^h\mathbb Z_2$.** A primitive character takes the form $e(cz/2^H)$ with $c$ odd, because the kernel of $V_L\to V_{L-1}$ is $\{1,1+2^{L-1}\}$.
- **Orientation flip.** Swapping the orientation of a weight-one pair at $j,j+1$ shifts the phase by $c(A+3^{-k-1}B)/2^{r'}$.
- **Bit change.** Turning on bit $m$ changes $D$ by $2^m(-1-3^{-\cdots})\bmod 2^{m+2}$. This bracket is $\equiv2\pmod4$ with probability exactly $1/2$ over the fresh bit $r'-3$.
- **Per-pair factor.** For the factor with index $r'$, the fresh bits $r'-3,r'-2$ are disjoint from those used by earlier factors, because $r'$ moves in steps of 2. This gives $(1/2)\cdot1+(1/2)\cdot\tfrac12(1+1/\sqrt2)=(3+1/\sqrt2)/4$ per pair over $L/4+O(1)$ pairs, and the dummy-$p$ union bound costs a factor $h+1\ll L$.
- **Orthogonality.** The error sum $\sum_s s\,2^{-\eta s}\cdot s2^s=O(L^22^{(1-\eta)L})$ is correct.

Numerically, the largest $|\mathbb E\chi(R)|$ over the first 32 primitive characters is $0.159/0.135$ at $L=10$, $0.066/0.081$ at $L=12$ and $0.025/0.048$ at $L=14$ for families A/B. These values decay well inside the proven envelope.

**Summation.** The main terms are $2(n-L)$ for A and about $(n-L-H_0)/2$ for B per $L$. Their total over $L\le\gamma\log n$ is $(5/2)\gamma n\log n(1-o(1))$, the errors total $O(\log^2 n\cdot n^{\gamma(1-\eta)})=o(n)$, and letting $\gamma\uparrow1/(1-\eta)$ finishes the bound. **Correct.**

### 1b. Upper bound $\log F_n=O(n/\log\log n)$, equation (8)

This is the most compressed argument in the paper. I checked each inequality separately:

- **State update.** $C'=(3^\epsilon C+\epsilon(1+3S))/2$, re-derived from (2). ✔
- **Chain rule.** It gives $h_L\ge(\log B-L)/N$. ✔
- **Mixture identity.** The equally weighted mixture of the four subblocks is $\mu_t$, which gives $\mathbb E\sum_i\lambda_i=4t\,h_t$ and $\mathbb E\sum_i\zeta_i=Lh_L$, hence both (9) and the amortization identity. ✔
- **Weighted fiber estimate $\mathbb E_sM\le1+L$.**
  - Lift probability: $2^{j}/2^{L-t}$. ✔
  - Local states for $x$ depend only on $\bar s$, because they are defined directly as $\Phi(X)-SX$ rather than propagated. ✔
  - Exact cancellation for each $j$: $2^{t-d}\cdot2^{L-(b+2)t}\cdot2^{-(L-j-t)}=1$. ✔
  - The final group $j\ge3t$ costs at most 1. ✔
- **Slope bound.** $\Pr(S_L=s,E)\le(1+N/|V_L|)\,L/N\le2L/|V_L|$, using $2^L\le n\le N$. ✔
- **Jensen step.** $\mathbb E_P\log M\le\log(1+L)+D(P\|R)$, and $D$ splits into the conditional mutual information plus the uniformization cost $p\log(2L/p)$. ✔
- **Surprisal tail and the maximum.** $\Pr(\zeta_i-\lambda_i>v)\le2^{-v}$. Bounding the maximum by $\sum\delta_i^+$ gives the cost $L(h_t-h_L)+4/\ln2$. ✔
- **Convexity inequality.** It follows because $d(3/4\|1/2)=0.189>1/8$. ✔
- **Clipping and Lipschitz costs.** Clipping costs $a/(e\ln2)$ and the Lipschitz constant is $O(\log L)$ on $[0,2]$. ✔
- **Telescoping.** On kept scales the $f^*$, $h$ and $P$ differences telescope with the correct signs, and skipped scales satisfy $h_L<h_t/2$ with $h$ nonincreasing, so they sum to $O(1)$. ✔

I found no error. However, the argument is presented at a density no referee can certify quickly. **Minor revision:** expand §3.2 into numbered lemmas covering the definition of $\mu_t$, (9), the fiber estimate, (10), the amortization step and the telescoping, with the constants carried explicitly.

### 1c. Dimension statements

- **Hausdorff and upper box dimension zero.** Every depth-$n$ ball meeting $\operatorname{Fix}(Q_\infty)$ reduces to a fixed residue, so $N_{2^{-n}}(\operatorname{Fix})\le F_n$. Hence $\overline{\dim}_B\le\limsup\log F_n/n=0$, and $\dim_H\le\overline{\dim}_B$. Both claims follow from $\log F_n=o(n)$ alone. ✔
- **Assouad dimension.** The **abstract and main conclusions claim only Hausdorff and upper box dimension zero**, but §3.2 then asserts **Assouad dimension zero**. The stronger claim is valid as proved. The identity $\Phi(u+2^my)=\Phi(u)+2^m3^{-\operatorname{wt}u}\Phi(y)$, re-derived from (2), places the fixed descendants of a fixed prefix in a fiber $\Phi(y)-3^sy=c_*$ with $c_*\in\mathbb Z_2$, and (8) is uniform in $(s_*,c_*)$. That yields $N(B_m\cap\operatorname{Fix},2^{-m-n})\le2^{O(n/\log\log n)}$ uniformly in $m$, which is Assouad dimension zero. **Minor revision:** state the Assouad result in the main conclusions, or demote it, so that the abstract and body agree.
- **Perfect-set remark.** The perfect-set remark and the warning that zero dimension does not imply countability (§6, square-position example) are correct.

### 1d. Exact counts (independent)

$F_n$ for $n=1,\dots,16$:

| Rule | $F_1,\ldots,F_{16}$ |
|---|---|
| $3x+1$ | 2, 4, 6, 10, 16, 22, 30, 44, 58, 68, 80, 96, 122, 144, 162, 182 |
| $3x-1$ | 2 throughout |
| $3x+5$ | 2, 4, 6, 8, then 8 throughout |
| $5x+1$ | 2 throughout |
| CF | 2 throughout |
| Lin | $2^{\lceil n/2\rceil}$ |

All agree with the text and Appendix A. A direct prefix traversal, which uses (1) but not (6), reproduces the following:

| Depth | Total | Odd | $h$ |
|---:|---:|---:|---:|
| 24 | 398 | 38 | 8 |
| 64 | 3854 | 112 | 16 |
| 128 | 10682 | 112 | 50 |

It also gives depths 25 and 26 as 434 and 470, with the 2/8/2 controls. Depth 256 was reproduced only through the submitted replay.

---

## Claim 2: sign, cycles, random benchmark, order, Boolean coordinates

### 2a. Sign formula $\operatorname{sgn}(Q_n)=(-1)^{\operatorname{wt}(f_{n-1})}$

**Proof.** $Q_n$ consists of two copies of $Q_{n-1}$, with sign $+1$, composed with $\operatorname{wt}(f_{n-1})$ transpositions at the last level. The proof is correct.

**Edge cases.**

- At $n=1$, the convention $f_0\equiv0$ gives $+$, which is correct since $Q_1=\mathrm{id}$.
- At $n=2$, $\operatorname{wt}(f_1)=s_1=c\bmod2$. This gives $+$ for $3x+1$ and $3x+5$, and $-$ for $3x-1$, $5x+1$, CF and Lin, all matching the direct permutations.

The formula therefore holds for **every** $n\ge1$. `verify.py` confirmed it for $n=1,\dots,16$ on all six maps (96 cases), and all 96 Appendix-A rows match exactly in $(F,c,e,\text{order},\text{sign},\text{histogram})$. The "sign quotient" caveat is also correct: at depths 3 and 4 both signs are $-$, while $\operatorname{wt}(f_3)=1$.

**Signature law (4).** It was re-derived by hand: $c+b\equiv q+(d-1)/2\equiv(d+1)/2\pmod 2$ for odd $q$. It was also confirmed via the full-monomial/weight-parity identity for $j\le12$, including the CF pattern $0,1,1,0,0,\ldots$.

### 2b. Wreath-section induction in $\mathbb F_2[z]$

**The three identities.** I reconstructed the section rules:

- $T_1$ emits nothing on 0 and emits $T_1$ on 1.
- $M$ emits $M$ on 0 and $M,T_1$ on 1.
- $Q$ emits $Q$ on 0 and $M,T_1^c,Q$ on 1.

From these rules:

- $Y_0+Y_1=P_K$, because $M$ is emitted to both sections and each $Q$ emits one extra $M$ into exactly one section.
- $X_0+X_1=X+Y+cP_K$.
- $X=u(Y_0-Y)$, from the potential $b\cdot z^{j}$ along the path from input 0, which changes by $z^j$ at each flip and by $uz^j$ at a $Q$ entered at 1.

All three identities were confirmed on 360 random first-level-trivial words for $3x\pm1$ and $3x+5$. The section rules themselves were confirmed numerically: $w(2y+b)=2\,\mathrm{sec}_b(y)+b'$ modulo $2^{21}$.

**The induction.** The text compresses a necessary detail. To pass from $r$ to $r+1$ one applies the hypothesis to the word *and to its sections at depths 1 and 2*, all of which are trivial through $3r$. The middle identity then gives $X\equiv0\bmod u^{r+1}$ for the word and these sections. The child identity gives $Y\equiv cP_K$ for the word and both depth-1 sections, and $Y_0+Y_1=P_K$ then gives $2cP_K=P_K$, so $u^{r+1}\mid P_K$ in characteristic 2. Written out this way the induction is **airtight**. **Minor revision:** state the inductive hypothesis as quantified over all positive words and sections.

**Consequences.**

- For $K=2^i$, $P_K=u^{K-1}$, checked for $i\le5$. Hence no section of $Q^K$ is trivial through $3K$ levels. This was checked exhaustively for $K=1,2,4$ at every $Q^K$-fixed vertex with $m+3K\le16$, for all three tripling rules.
- The counting step follows: the fraction of vertices with period at most $K$ is at most $(1-2^{-3K})^{\lfloor n/3K\rfloor}$. Cycles longer than $K$ number at most $2^n/(2K)$. Choosing $K\in[\log n/12,\log n/6]$ gives $c(Q_n)=O(2^n/\log n)$. Periodic points have Haar measure zero as a countable union of null sets. ✔
- **$5x+1$.** Since $b=2$, test (5) reduces to $1+l$. A cycle of length at least 4 descends from a doubling at even length and so doubles permanently. The section of $\Phi^2$ at a $Q^2$-fixed vertex is an odd-unit affine image of $\Phi(B+s\Phi(y))$ with $s\equiv1\bmod4$, re-derived from (2). Independently, **0 of the 256** pairs $(B,s)$ modulo 32 make this map affine; all 32×32 affine maps were tested. This gives at most $32\cdot31^{n/5}$ points of period dividing 2, and summing the splits gives $c(Q_n)=O(31^{n/5})$. ✔

### 2c. Haar-random $W_n$

- **PGF.** $G_{n+1}=(G_n^2+G_n)/2$ is correct.
- **Moments.** The mean $(3/2)^n$ and variance $m_n(m_n-1)/3$ hold exactly for $n\le8$ by rational polynomial arithmetic. The variance also matches the Galton–Watson formula $\sigma^2m^{n-1}(m^n-1)/(m-1)$ with $\sigma^2=1/4$.
- **Brute force.** Enumerating the full iterated wreath product for $n\le4$ (up to $2^{15}$ elements) reproduces $G_n$ exactly, and $\mathbb E\#\{\text{cycles of length }2^i\}=\binom ni2^{-i}$.
- **Martingale.** The branching coupling is exact, since a fair switch-XOR is independent over cycles. The $L^2$-bounded martingale and positivity of the limit both follow: the extinction probability solves $p=(p+p^2)/2$, and $p<1$ because $\mathbb EW=1$. ✔

### 2d. Lifting test (5) and eventual order

**Test (5).** I re-derived (5) independently. The depth-one signature of the return map is
$$\textstyle\sum_{u\in B}\big[c+(a_u\bmod2)+bK_u\big],\qquad \sum_u a_u\equiv1\ \text{after a doubling},\qquad \sum_u K_u=\sum_u\operatorname{wt}(u).$$
Here $l=|B|$ is the length of the cycle **before** doubling, and the doubled cycle has weight $\equiv l$. Hence, for the tripling rules, two consecutive doublings starting from even length force all later doublings, and this fails from a singleton. `verify.py` checked (5) against the actual lift for every doubling cycle at depths $1\le j\le12$ on all four integer rules.

**Orders.** The orders $e(n)=n-4$ (from depth 6), $n-5$ (from depth 9) and $n-3$ (from depth 4), together with the listed earlier exponents, match to $n=16$ independently and to Appendix A at $n=22$ or $24$.

**The $1/16$ mass.** The pair $5,17$ is a 2-cycle modulo 32 whose periods double at every level checked: $2,4,8,\ldots,256$ through depth 12, and $2^{10}$ at depth 14 for 80 sampled points of the two balls. The Haar mass $1/16$ therefore carries uncountably many points with infinite orbits, so there are continuum many distinct countable orbits. ✔

### 2e. Boolean coordinates

For all six maps and $j=1,\dots,12$, I recomputed the weight, ANF degree, number of terms, maximum $|W|$ and NL from scratch. Every row matches Appendix B. Specific confirmations:

- The degree formulas, including the CF covering formula $j-\max\{r:2^r+r\le j\}$.
- $\deg f_j=j$ exactly when the weight is odd.
- Parseval, and $W_{f^+}(0)+W_{f^-}(0)=2$.
- CF: $f_1=x_0$ and $f_2=x_0+x_1+x_0x_1$, so CF is nonlinear.
- Lin: $2^{\operatorname{wt}(j)}-1$ terms, degree 1, $\mathrm{NL}=0$, $2^{\lceil n/2\rceil}$ fixed words, order 2.

**Requested revisions:**

1. **Unproved CF bound.** The inequality $n/3<2^{e(n)}$ for CF in §5.1 has no proof. "Three consecutive doublings from even length are impossible" (which I re-derived as $|B|+\sum\operatorname{wt}$) gives only the **upper** bound $e(n)\le2n/3+1$, and hence $c(Q_n)\ge2^{n/3-1}$. The lower inequality holds in all computed data but must be proved or deleted.
2. **Walsh decay as a sketch.** The uniform decay $2^{-j}\max|W|\ll j^{-\delta}$ with $\delta=-\tfrac14\log_2(\sqrt{2+\sqrt2}/2)=0.02855$ is internally coherent: $M^{-1/2}(2+\sqrt2)^{r/4}$ with $2^r\asymp\sqrt j$ reproduces $\delta$ exactly. It is nevertheless a sketch that leans on an unpublished internal note, and it should be either expanded or tagged as a cited result.

---

## Claim 3: rational orbits

### 3a. Positive-integer involution, $Q^2(x)=x\iff x=2^a$

**Proof.** $\Phi(x)=-B(x)/3^{\operatorname{wt}x}$ is reduced, because the last summand of $B$ is a power of 2. If $Q^2(x)=x$, then $Q(x)=\Phi(x)$ has a power-of-3 denominator. The tail of $x$ is then a positive-integer $T$-cycle whose 2-adic code has a power-of-3 denominator. Constant tails are impossible: an all-zero tail would require reaching 0, and an all-one tail would mean strictly increasing iterates. A tail with $q=3^e$, $e\ge1$, forces $k=l/2$ and $\prod(3+1/z)=4^k$, so every odd state equals 1. The tail is therefore $\{1,2\}$, the denominator is exactly 3, and $\operatorname{wt}(x)=1$. No convergence hypothesis is used. **Correct.**

Checked exactly for $x\le20$. Examples: $Q(3)=-23/3$ and $Q^2(3)=-61$; $Q(5)=-13/3$ and $Q^2(5)=-27$; $Q(7)=-1595/3$ and $Q^2(7)=-10191/7$, all matching the trace table. Also $\operatorname{den}\Phi(x)=3^{\operatorname{wt}x}$ for every $x\le20$.

### 3b. Infinite-orbit certificates (circularity audit)

**Criterion.** A certificate $(m,i)$ with $i\ge1$ asserts three things:
- $Q^{2^{i-1}}x\not\equiv x\pmod{2^m}$;
- $v_2(Q^{2^i}x-x)=m$;
- $v_2(Q^{2^{i+1}}x-x)=m+1$.

Together these give exact periods $2^i,2^{i+1},2^{i+2}$, because periods at most double per level. That means two consecutive doublings from the even length $2^i$, so by the re-derived test (5) the point doubles forever.

**Exactness.** $Q^k(x)\bmod2^N=Q_N^k(x\bmod2^N)$ exactly. No cap, heuristic or assumed convergence enters the certificate. **The certificate scheme is non-circular.**

**Re-verification.**
- Using my own 8-bit-block evaluator modulo $2^{48}$ (validated bit-for-bit against step-by-step iteration), I re-verified **all 4,208** submitted certificates in the box. The box contains exactly 4,214 reduced odd fractions; the remaining 6 are exactly $\{-1,1/3\}$ and $\{1,-1/3\},\{-1/5,5/7\}$, confirmed as rational cycles.
- My own minimal-certificate search reproduces the quoted examples exactly: $(15,4)$ for 3, $(5,1)$ for 5, $(11,1)$ for 7, $(6,2)$ for 9 and $(36,9)$ for 11.
- In $1,\ldots,100$ the periodic integers are exactly $1,2,4,\ldots,64$ (seven of them). The other 93 integers carry certificates. ✔

### 3c. Fixed points with $b\le1000$

**Theory.** The necessary conditions (13) were re-derived: $\operatorname{den}(t)=b$ and $b\mid3^k-1$. In the uniform cutoff, $k\le5l/9$ for $h\ge9$ (via $3^5<2^8$), and the chain $\binom{k+J}{J}\le16^J(16/15)^k$ gives $l<36b$ and $q<54b^2$. The cases $h=1,3$ and the identity $k=k_0+L_0(h-1)/2$ also check.

**Computation.** Independently, for all $b\le97$ coprime to 6 and **every** $e$ with $3^eb<54b^2$, I enumerated 2,081 shift orbits. Of these, 214 pass $3^k\equiv1\pmod b$ and **0** have $\operatorname{den}(t)=b$, consistent with the submitted 0 out of 2,340 for $b\le1000$. The full $b\le1000$ census was reproduced only through the submitted replay. A brute-force check with exact $\Phi$ in the box $|p|\le301$, $q\le61$ finds only $-1,1/3$ as fixed points and only the two known pairs at period at most 4 (intermediate denominators $\le3000$).

### 3d. Cycles with every denominator $\le1000$

My independent construction of the directed denominator graph, with edges $q\to3^a\operatorname{den}(t)\le1000$ over all tail orbits, leaves exactly the edges lying on directed cycles $\{1,3\}\to\{1,3\}$, $5\leftrightarrow7$ and $85\leftrightarrow315$. **This matches the manuscript.** The subsequent rank-function certificate (27 states, 189 tests, 23 seeds) was reproduced through the submitted replay; I did not re-implement it. A brute-force check finds no cycle through denominators 85 or 315 with $|p|\le3001$.

### 3e. Unbounded backward denominators (Cesàro)

The proof checks line by line:

- $H(y_{i+1})\le H(y_i)+4q_i-s_i$, from (12), using $|y|\le2^m$, $|y|\ge2^{m-1}/q$, $l\le q$ and $|t|\le3^l$; the constant 4 holds for all $q\ge1$.
- The exceptional set with $q_i<k$ and $m_i<k$ has size $O(2^kk^2)$.
- Each doubling level contributes an unbiased bit over a full projected period.

These give $\liminf N^{-1}\sum_{i<N}q_i\ge e_k/10$ for every $k$, so the denominators are unbounded in mean. The $(1/10-o(1))\log N$ rate for permanently doubling orbits is also correct. ✔

### 3f. Finiteness for a fixed prime support

- **Denominator step.** $l=\operatorname{ord}_q2\gg_{\mathcal S}q$, and the equidistribution argument for $k/l\to1/2$ (Fourier averaging plus Cauchy–Schwarz) is correct. So are the product contradiction and the numerator step: a 2-adic limit of bounded-weight preperiodic words is an odd positive integer, which contradicts §4.2.
- **Lattice lemma.** The maximal-odd-count representative trick is correct. Absorption by time $a$ depends only on $(j,Y\bmod2^a)$, which is asymptotically uniform.
- **Synchronization chain.** The contraction $\lambda=(1+\sqrt3)/(2\sqrt2)$ at $k=0$ is exact. The Lyapunov function $V=\ln(A+k)+Z/(A+k)^3$ has the stated drift, with the logarithmic term dominating $O(\log k/(A+k)^3)$, and the finite-trap exclusion is standard. The bound $\mathbb EZ_{\rm next}\le\lambda Z+O(\log(k+2))$ at observation times is only sketched. **Minor revision:** expand the waiting-time estimate for even $D$ with $k\ge1$, around $h=v_2(3^k-1)$.

---

## Required revisions (all minor)

1. **§3.1, family B.** Display $T^{2r}(u)=2+2\cdot3^r$ for the integer prefix, rather than only $T^{2r}(1/3)=2$.
2. **§3.2.** Restructure (8) into numbered lemmas with explicit constants.
3. **Assouad dimension.** Reconcile the main conclusions (Hausdorff plus upper box) with the Assouad-zero statement in §3.2. The latter is valid and should be advertised or demoted consistently.
4. **§2, wreath induction.** Quantify the inductive hypothesis over all positive words and their sections at depths 1–2.
5. **§5.1.** Prove or delete $n/3<2^{e(n)}$ for CF.
6. **§5.3.** Expand the Walsh-decay sketch or mark it as imported.
7. **§4.6.** Expand the waiting-time estimate behind $\mathbb EZ_{\rm next}\le\lambda Z+O(\log(k+2))$.
8. **Citations.** Replace citations to unpublished internal notes and repository paths with self-contained arguments or public references.

## Reproducibility of this report

- **`verify.py`.** Covers: permutations, signs, cycles and orders for $n\le16$ on six maps; Appendix A and B rows; ANF and Walsh for $j\le12$; test (5); the wreath identities and nontrivial sections; the 5x+1 affine holes; the Haar PGF and exact group enumeration; fixed-prefix traversal to depth 128; the family A/B power tests; character-sum numerics; rational $Q$ on $1..20$; and the full box-certificate recheck. Result: about 4.2 s, 0 failures.
- **`verify_arith.py`.** Covers: the denominator graph to 1000; the fixed-point sieve for $b\le97$ with the proven cutoff; and the brute-force boxes. Result: about 4.2 s, 0 failures.
- **Submitted replay.** Run unchanged on a scratch copy: `PASS: 0 errors`.
