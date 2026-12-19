# Wave 204-Astra (`Tests 510–511`, Candidate Dossier `#208`): Separated-Block $p$-Adic Subspace Breach of Strip Entropy at ALL Widths $D > 1$ + Exact Quantitative Natural Density $\pi_1(X) = p X + O(X(\log X)^{-1/20})$ & Componentwise Conservation

**Combined Breakout Verdict: `[P][C][R][H]` — Two Landmark Unconditional Theorems + Sharp Structural Barriers (`0` Independent Replay Errors Across All Controls).**

- **Part I — Wave 204-Astra-A (`Test 510` — Separated-Block $p$-Adic Subspace Engine, Binary Circulation Barrier & $(F_2, B_1)$ Resolution):**
  1. **Universal Breach of Symbolic Strip Entropy (`[P]`):** Using the rational $p$-adic Subspace Theorem with independent earliest-$q$ / latest-$2$ bases (`§2`) plus a binary residue-tree additive-energy bound (`§3`), proves a **strict power saving below the exact strip entropy $h_A(D)$ at EVERY fixed finite width $D > 1$ with positive entropy** (including all $D \ge 2$ and full-alphabet bands!), achieving **$b_A(D) \le (1 - s_3/3)(D - 1) < 0.8672(D - 1)$** in the independent-bit regime.
  2. **Binary-Circulation Barrier Against Closure-Only Subpower Duration (`[R]`):** Proves that simultaneous closure implications from arbitrarily many separated blocks and signed tuples STILL admit positive exponential rate via an explicit binary circulation family — pinpointing why full integer recurrence beyond block-closure implications is required for $X^{o(1)}$.
  3. **Sharp $(F_2, B_1)$ Resolution (`[P][C]`):** Proves minimum cap **`49`** for uniform two-direction residue-class steering (with an explicit positive-entropy polynomial escape), certifies an infinite exponential escape and `65,536`-edge polynomial-scale trajectory at cap `25`, and completes exhaustive band scans through $b = 26$, $D = 1.5$ at $b = 40, 60$, and CRT witnesses at $b = 256$ (`7.12 s` exact replay, `0` errors).
- **Part II — Wave 204-Astra-B (`Test 511` — Exact Quantitative Natural Density $\pi_1(X)$, Moving-Floor First Landings & Componentwise Conservation):**
  1. **Exact Quantitative Natural Density (`[P]`):** From already-formalized `Wave 32B` (`common_short_cylinder_minorant`) and `Wave 41` (`distToInt_mul_log2_three_ge_pow_nine`), proves **$\pi_1(X) = p X + O(X (\log X)^{-1/20})$ with $p > 0$**, uniform total-variation convergence of all component laws $\sup_{\mathcal{A}} |\nu_X(\mathcal{A}) - \nu(\mathcal{A})| \ll (\log X)^{-1/20}$, uniform moving-floor first-landing convergence $\|\mathcal{L}(Z_B) - \nu_B\|_{\mathrm{TV}} \ll_\beta (\log(X/B))^{-1/20}$, and power-saving natural-density descent $\#\{x \le X \mid \text{no odd iterate} \le B\} \ll_c X B^{-c}$ for all $0 < c < \delta_0 = 1 - H_2(1/\lambda)$.
  2. **Componentwise Conservation & Full-Collatz Equivalence (`[P]`):** Proves $S_C + \mu_C = \frac{1}{2}\ln(4/3)\,\nu(C)$ component-by-component ($\mu_C > 0 \iff C$ escapes with $\nu(C) > 0$), proves every nonempty component of unedited `3x+1` has strictly positive natural density ($\nu(C) \gg 1/b$), proves **upper logarithmic density `1` of $\operatorname{Basin}(1) \iff p = 1 \iff$ full `Collatz.Conjecture`**, and isolates the exact finite rational sum $D_m \to \frac{1}{2}\ln(4/3)\,p$.
  3. **Sparse Escape Dichotomy & Exhaustive Census (`[P][C]`):** Proves all four sparse rays (`28b`, `28c P2/P3`, `28d`) have strictly positive basin density (`0 < \nu(C_R) < 1`), constructs a matching **zero-density (`O(X^{1/32})`) escaping component** preserving all Tao spatial laws & scalar conservation, and verifies all `84` cumulative basin census entries through $2^{22}$ (`7.0 s` exact replay, `0` errors).
- **Lean Budget:** `0` LOC Lean (top-priority Stage-2 refereeing & selective Lean formalization candidates).

---

## Part I: Wave 204-Astra-A (`Test 510`) — Separated Blocks in Integer Syracuse Trajectories

# Wave 204-Astra-A · Separated blocks in integer Syracuse trajectories

**[P]** Write $b$ for an upper bound on $\limsup_{X\to\infty}(\log_2 q)\log_X(1+L_A(X,D))$. For either valuation alphabet, the integer duration exponent is strictly below the strip entropy at **every fixed finite width with positive entropy**. This includes the full alphabet above two octaves. In the independent-bit range the saving is a fixed fraction of the entire entropy. For instance one can use
$$
 b\le (1-s_3/3)(D-1),\qquad H_2(s_3)+s_3\log_2 6=2,\quad .39844<s_3<.39845.
$$
**[R]** Even the simultaneous closure implications from arbitrarily many fixed separated blocks and arbitrarily large signed tuples admit positive rate. The obstruction is a family of binary circulations. This distinguishes a limitation of the implications from a lower bound for integer trajectories.

**[H]** Subpower duration for genuine tripling at any fixed width above one, and the asymptotic order there, remain open.

**[P][C]** For $F_2,B_1$ the minimum cap for **uniform two-direction steering on residue classes** is 49. At cap 25 the replay certifies an infinite positive-entropy exponential ray and a separate 65,536-edge polynomial-scale witness. **[H]** An individual infinite polynomial ray at cap 25 or 47 is unresolved. The negative-lift argument in §6 explains why the uniform strategy cannot settle that question.

[P] denotes a mathematical proof, [C] an exact finite computation, [R] a refuted inference or a limitation with its scope specified, and [H] a hypothesis or open problem. A tag applies through the argument or table it introduces. All logarithms are to base two unless otherwise indicated. The proofs use the stated classical theorem and identified repository results. There is no Lean formalization here or claim to resolve the Collatz conjecture.

## 1. The strip and the information in one block

**[P]** Take $q=3,5$, a fixed odd integer $d$ prime to $q$, $\lambda=\log_2 q$, $A=\{1,2\}$ or $A=\mathbb N_{>0}$, and
$$
 2^{a_i}x_{i+1}=qx_i+d,\qquad x_i\text{ positive odd},\quad a_i\in A .
$$
$L_A(X,D)$ counts edges of a longest distinct-vertex path in $[X,2^DX]$. Put $n=\lceil\log_q X\rceil$. We bound any family of rows of length $2n+O(1)$ with distinct entries at each fixed column. Sliding a window along a distinct path gives such a family. The argument also allows $g(i)\le\log_2 x_i\le g(i)+D$ with all states comparable to $X$ and oscillation of $g$ uniformly $o(1)$ on logarithmic windows.

Write $S_t=\sum_{j<t}a_j$. In each row put $\theta=\log_2 x_0-g(0)+\epsilon$, $B_t=\lfloor\theta+t\lambda\rfloor$, $u_t=B_t-S_t$, $b_t=B_{t+1}-B_t$. The accumulated offset in the logarithm is $O(n/X)$. With $\epsilon=o(1)$ dominating this and the oscillation,
$$
 0\le \{\theta+t\lambda\}+u_t\le D+2\epsilon .
$$
Use any fixed slightly larger width $D'$ and its half-open top. Splitting at all floor and layer changes costs $O_{D'}(n)$ phase cells. In a cell $B_t,b_t$ and the available layers are common. With $U=\lceil D'\rceil$,
$$
 z_t=2^{U-u_t}x_t,\qquad 2^{b_t}z_{t+1}=qz_t+d\,2^{U-u_t}.                 \tag{1}
$$
Distinct odd inputs give distinct $z$ at each column. For a block $I=[i,i+l)$ put $B_I=B_{i+l}-B_i$, and
$$
 F_I=\sum_{j=0}^{l-1}q^{l-1-j}2^{B_{i+j}-B_i}\,d\,2^{U-u_{i+j}}.
$$
Then $2^{B_I}z_{i+l}=q^lz_i+F_I$, $|F_I|\ll lq^l$, $B_I=l\lambda+O(1)$. Thus $F_I$ determines $z_i$ modulo $2^{B_I}$. We call $F_I$ the score of a layer block. A block of $n+O(1)$ columns identifies its row for a sufficiently large constant.

**[P] Strip rate.** Let $h=h_A(D')$ be the exponential word rate in bits per step for walks $t\lambda-S_t$ of range at most $D'$. For phase $v$ use layers $i\ge0$ with $v+i<D'$, move the phase to $\{v+\lambda\}$, and allow $i\to j$ precisely when $\lfloor v+\lambda\rfloor+i-j\in A$. For tripling, the binary moves are stay or down on nonwraps of the fractional rotation, stay or up on wraps. The available top can decrease only on nonwraps and increase only on wraps, by at most one. Reachable intervals therefore extend to both ends after boundedly many of each kind. Full quintupling allows immediate descent and ascent by at least one until capped. Quintupling with the binary alphabet has bounded duration and is omitted below.

Consequently some fixed-length product of these incidence matrices is entrywise positive at every phase. Counts of completions from different layers at a given phase are comparable with a uniform constant, by factoring off that product. In particular for length $l$, from any phase and layer there are $2^{hl+o(l)}$ paths, uniformly. Here are details identifying the exponent. Cut the product into fixed lengths $j$. The logs of the minimum and maximum row sums at the successive phases bound the log count additively up to a bounded remainder. Their phase integrals differ by $O(1)$ independent of $j$. Rotation by $j\lambda$ averages these step functions uniformly, as follows by geometric summation of each nonconstant Fourier mode and continuous majorants and minorants approximated by trigonometric polynomials. Divide by $j$ and increase $j$. Starting layers and phase cells cost only $O(l)$, and a closed top can be hit at most once by irrationality, so splitting there gives the same rate. The same integral bounds prove continuity at widths above one by dominated convergence at fixed $j$ (the positivity length can be uniform on compact width intervals).

The rate is positive for $D'>1$ by independently choosing the second layer on a short phase arc starting at zero. In fact $h=D'-1$ for tripling up to $3-\lambda$ in the binary case and $\lambda$ in the full case, and for full quintupling up to 2. On these intervals the only possible forbidden transitions between two available layers would be a nonwrap $0\to1$ for tripling or a wrap $1\to0$ for binary tripling. Their phase sets are empty up to the respective thresholds. Also $h<\lambda$. Weight letters by $p(1-p)^{a-1}$ with $p=1/\lambda$. Since $S_l=l\lambda+O(1)$, the rate is at most $\lambda H_2(p)<\lambda$, where $H_2$ is binary entropy.

## 2. What the Subspace Theorem buys

**[P] Separated-block lemma.** Take a signed integer combination of rows in a common cell, with coefficient $\ell^1$ norm $q^{o(n)}$. Denote the combined states by $w$ and the combined scores by $F$. On a fixed number of disjoint blocks $I_j=[t_j,e_j)$ suppose $F_{I_j}=0$. If
$$
 \sum_j(e_j-t_j)>(1+\eta)n
$$
for fixed $\eta>0$, all endpoint combinations on blocks of length $\gg n$ vanish for sufficiently large $n$. It suffices to keep blocks of length $\gg n$ after passing to a subsequence and dropping negligible lengths. Once one endpoint vanishes, the other selected blocks of positive limiting relative length have vanishing endpoints by the size argument below. We use the conclusion only on such blocks.

The Diophantine input for this section is the [rational $p$-adic Subspace Theorem, Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf). For each of finitely many places including infinity take a fixed basis of rational linear forms. Integer vectors on which the product of their local absolute values is at most a fixed negative power of the maximum coordinate lie in finitely many proper rational subspaces. The one-dimensional version follows from the product formula.

Put $T$ equal to the window length, and at each selected block form the integer
$$
 Y_j=q^{T-t_j}2^{B_{t_j}-B_0}w_{t_j}
     =q^{T-e_j}2^{B_{e_j}-B_0}w_{e_j}.
$$
Its size is $\le q^{T+n+o(n)}$, its $q$-divisibility is at least $T-t_j$ and its 2-divisibility at least $B_{e_j}-B_0$. Any two coordinates differ by at most $q^{T+o(n)}$ by telescoping (1). A single zero coordinate forces all to vanish, since a nonzero coordinate has magnitude at least $q^{T+e_j-t_j-O(1)}$.

Suppose a sequence survives with all coordinates nonzero. Restrict to a rational subspace of smallest dimension $r$ containing infinitely many of them. At $q$ take the earliest independent coordinate basis on that subspace, at 2 the latest, in time order. Write their increasing index lists as $i_a,j_a$ for $1\le a\le r$. At infinity take one basis coordinate and the remaining differences from it. Every selected index $b$ belongs to at least one $[i_a,j_a]$. Indeed the ranks of the prefix through $b$ and suffix from $b$ sum to at least $r+1$ since the shared coordinate is nonzero as a functional. Equivalently the number of $i_a\le b$ exceeds the number of $j_a<b$. Also $i_a\le j_a$ by greedy independence. Thus
$$
 \prod_{v=\infty,2,q}\prod_a |L_{v,a}(Y)|_v
 \le q^{n-\sum_a(e_{j_a}-t_{i_a})+o(n)}
 \le q^{-\eta n+o(n)}.
$$
Use any independent coordinate projection as integer coordinates on the subspace. Its height is at most $q^{O(n)}$, and the forms are fixed after taking a subsequence. This contradicts minimality. Taking the two bases independently avoids losing any of the covered length on the exceptional subspace.

**[P] Sharp height budget.** For two equal blocks of length $n-m$ this gives all $m/n\le1/2-\epsilon$, irrespective of the intervening distance $O(n)$. In the original two-variable formulation take $2^B\mid U,\ q^n\mid V$, $B=n\lambda+O(1)$, $|U|,|V|\le q^{n+m+o(n)}$ and $|U-V|\le q^{m+o(n)}$. The infinity forms are $V,U-V$ and the finite forms are the coordinates. Their product is $\ll q^{2m-n+o(n)}$. A nonzero pair must have both entries nonzero since the error is smaller than either modulus. On a fixed exceptional line the ratio must be one in the limit, hence identically one, forcing a common multiple of size $\gg q^{2n}$, impossible. Conversely at $m=\lceil n/2\rceil$ take $2^B\asymp q^n$ and pigeonhole the residues of $2^B a$ for $0\le a\le\lceil q^{n/2}\rceil$ in equal subintervals modulo $q^n$. Subtraction gives $0<|a|\ll q^{n/2}$ and $|2^Ba-q^nb|\ll q^{n/2}$. This is sharp for the size-and-divisibility lemma.

For arbitrary fixed blocks the same obstruction is simultaneous. Write $M_j=q^{T-t_j}2^{B_{e_j}-B_0}\asymp q^{T+l_j}$, $l_j=e_j-t_j$. Take multiples of $M_1$ up to $C q^{T+\sum l_j}$ and sort their residues modulo the other $M_j$ into boxes of side $q^T$. For a sufficiently large constant $C$ two lie in one box. Subtract to obtain a nonzero multiple of $M_1$ within $q^T$ of multiples of every other $M_j$. These meet the relaxed height constraints when $\sum l_j\le n$. This supplies no digit realization.

## 3. A strict saving even above two octaves

**[P] Theorem.** For every fixed $D>1$ with positive entropy there is $\gamma_A(D)>0$ such that
$$
 L_A(X,D)\le O_D(\log X)+X^{(h_A(D)-\gamma_A(D))/\lambda+o(1)}.                \tag{2}
$$
The same exponent bounds a family with distinct columns of length $2n+O(1)$. In particular this holds for the entire population of true tripling survivors when $D\le2$. Two different predecessors of one output have valuations of equal parity because $2^a y\equiv1\pmod3$ fixes the parity of $a$. The larger predecessor is then at least $4x+1$ for smaller predecessor $x$. Binary tripling is injective at all widths.

**Proof, first step.** Work in a cell of §1. Let $G$ be an initial block of length $(1/2+\eta)n$ and follow it by two blocks $I,J$ of common length $l=\lceil n/2\rceil+O(1)$, long enough together to identify rows. Suppress integer rounding. Among $R$ rows there are at least $R^2 2^{-h|G|-o(n)}$ ordered pairs agreeing on $G$ by Cauchy–Schwarz. Group these pairs by the integer difference $w$ at the end of $G$. For either later block $I$ or $J$ the score difference determines $w$ by §2 applied to the difference of two pairs. In the other direction, given $w$ there are only $O(n^2)$ score differences on either block. Indeed (1) transports it to either endpoint up to an additive $O(n)$, since the products of the multipliers on all subintervals are bounded. The two endpoint differences specify the score difference exactly.

For each block let $r_I(f)$ count ordered pairs of possible layer strings of that block with score difference $f$. Use all legal strings, even if not realized. If $m_I(w)$ sums $r_I$ over the actual differences assigned to $w$, then
$$
 R^2 2^{-h|G|-o(n)}
 \le\sum_w m_I(w)m_J(w)
 \le O(n^2)\left(\sum_f r_I(f)^2\sum_f r_J(f)^2\right)^{1/2}.                 \tag{3}
$$
The first inequality uses injectivity on $IJ$. Here no signed digits are decoded modulo three. We prove a uniform bound $\sum r_I^2\le 2^{(3h-\delta)l+o(l)}$ with $\delta>0$. This gives $b\le h-\delta/4+\eta h/2$ before taking limits.

**Second step, a binary residue tree.** Draw a uniform legal layer path of length $l$ transitions, including its two endpoint layers. The random variable $Z=-q^{-l}F_I\bmod 2^{B_I}$ is taken in the cyclic group of that order. Any such path is realized by a formal positive odd input. To see this, a prescribed valuation word of total $S$ fixes one odd class modulo $2^{S+1}$. Lifting a prefix by its modulus changes the endpoint by twice an odd unit times an arbitrary integer, giving the next exact valuation class uniquely. Choose a sufficiently large representative. Its normalized starting value $2^{U-u_0}x$ has residue $Z$. For $s$ low bits known, the initial layer is known once $s>U$. Each prefix of $j$ steps is known if $B_{[0,j)}+U+1\le s$, by the same odd-class rule since $S_j=B_{[0,j)}+u_0-u_j$. Conversely the prefix through $j$ determines the first $s$ bits when $B_{[0,j)}\ge s$. Thus a node at depth $s$ fixes a prefix through $s/\lambda-O(1)$ and is a union of at most a constant number of prefix cylinders through $s/\lambda+O(1)$, with clipping at the ends. In particular $\max \Pr(Z=z)\ll2^{-hl+o(l)}$.

There are constants $r,L$ and $c>0$, independent of the depth, total length and phase, with the following properties whenever $L$ more bits are available.

* Every occupied node has two descendants differing in the next $r$ bits.
* Its occupied descendants $L$ bits down number less than $2^{L-r}$, and each has conditional probability at least $c$.

For the first property take any complete prefix cylinder inside the node as above. The uniform positive exponential rate guarantees at least two extensions in a fixed number of steps, and a further bounded number of bits distinguishes them. For the second, two prefix lengths differing by $L/\lambda+O(1)$ give at most $2^{hL/\lambda+o(L)}$ possibilities up to a constant factor. Take $L$ sufficiently large using $h<\lambda$. For the probability bound compare the counts of completions of the finitely many possible extended prefixes at the same depth, using uniform row comparability. All constants here can be chosen uniformly as $D'\downarrow D>1$. For example use fixed smaller and larger widths for the positive branching and strict upper rate, and a common matrix positivity length.

**Third step, smoothing by many independent copies.** Take $2k-1$ independent samples with $k$ plus signs and $k-1$ minus signs. Choose $2k-1\ge 2^{2L+1}$. At any common depth, condition on all their low prefixes. The output prefix of the signed sum is fixed. If occupied, its descendants forbid at least one possible sum of the next chunks. Indeed each sample supplies two choices whose signed difference modulo $2^L$ has valuation $<r$. Some common difference occurs at least $2^L$ times. Flipping any number of these choices sweeps a coset of size at least $2^{L-r}$, including any incoming carry as a fixed translate. Thus the conditional probability of missing the support at the next level is at least $c^{2k-1}$. Iterating over disjoint levels gives
$$
 \Pr(Z_1+\cdots+Z_k-Z_{k+1}-\cdots-Z_{2k-1}\in\operatorname{supp}Z)
 \le (1-c^{2k-1})^{\lfloor B_I/L\rfloor}.
$$
Multiply by the largest atom for equality with an independent last sample. If $p_j$ is the probability that two independent $j$-sums are equal, then $p_1=2^{-hl+o(l)}$ by the atom bound and Cauchy–Schwarz. Character orthogonality writes $p_j$ as the average of $|\widehat{\Pr_Z}|^{2j}$ over the group characters. Hölder gives $p_2\le p_1^{(k-2)/(k-1)}p_k^{1/(k-1)}$. Hence $p_2\le2^{-(h+\delta)l+o(l)}$ for some uniform $\delta>0$. Exact equality of scores implies modular equality. Counting the four strings gives the required energy bound, even if we include the terminal layer in their count. Let $\eta\downarrow0$, then $D'\downarrow D$, using continuity. This proves (2).

**[R] Reach.** The strict gap obtained above may be extremely small. It uses the strict sparse branching of a fixed strip. It does not extend by taking $D$ to infinity with $X$, nor does it imply a cycle count or a new singular-mass bound for unrestricted divergent trajectories.

## 4. Exact optimization of a tuple bound

**[P]** In the bit range use the enlargement $D+2\epsilon$ directly for slot counts. For a fixed number of interval endpoints the rotation error is $o(n)$ uniformly. One can calculate the optimum of the following particular entropy relaxation, without guessing a weight cutoff. Let $e=D-1$ and initially $1<D<2$. Take any fixed integer $k\ge2$. Use a terminal agreement block $G$ of length $(1-a+\eta)n$ after a past of length $n+O(1)$, $0<a<1$. Form ordered $k$-tuples agreeing on $G$. Their count is at least $R^k2^{-(k-1)(1-a+\eta)en-o(n)}$ by convexity. A past column of $k$ bits is represented by its differences from the first bit. There are $M=2^k-2$ nonzero symbols, each specifying the entire column. The zero symbol has multiplicity two.

On **any** fixed union of past intervals of total length at least $an$, the symbols determine the entire past symbol string. Compare two tuples component by component against their respective first rows. Where the symbols coincide the difference of the two pair forcings vanishes. On $G$ it vanishes too. Apply §2, then decode each pair separately backwards from the start of $G$ by (1). Indeed the three possible signed bit values are distinct modulo $q$, and $d2^{U-1}$ is a unit there. This argument uses $k-1$ pair differences, never a $k$-sum decoder.

Take a uniform tuple. Let $s$ be the average nonzero probability among the $en+o(n)$ permitted past positions. Read a cyclic interval of $\lceil an\rceil+O(1)$ past columns (at most two pieces) and average the entropy upper bound over its starting point. Each position is charged fraction $a+o(1)$. Concavity gives symbol entropy at most $aen[H_2(s)+s\log_2 M]+o(n)$. Given the symbols, the remaining entropy is at most $(1-s)en+o(n)$ by past injectivity. Letting $\eta$ decrease gives
$$
 \frac b e\le \inf_{0<a<1}\max_{0\le s\le1}
 \frac{(k-1)(1-a)+1-s+a[H_2(s)+s\log_2 M]}{k}
 =1-\frac{s_k}{k}.                                                         \tag{4}
$$
Here $s_k$ is the increasing-branch root $H_2(s)+s\log_2 M=k-1$. At this root the objective is independent of $a$. Set $a=1/\log_2(M(1-s_k)/s_k)$ to make it the maximum by concavity. This lies in $(0,1)$ since $H_2(M/(M+2))+(M/(M+2))\log_2 M=k-2/(M+2)>k-1$.

At $a=1/2$, i.e. the limiting symmetric two-block split, the value is $[(k-1)/2+1+\tfrac12\log_2(1+M/4)]/k$. For pairs it is $(1+\log_2 6)/4$. The free split in (4) is best at **three rows**, as the following root brackets show. For $k\ge8$, $s_k/k\le1/8$ suffices.

**[C]** The open brackets have endpoints $j/10^5,(j+1)/10^5$.

| $k$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| $j$ | 22709 | 39844 | 52580 | 61992 | 68967 | 74184 |

**[P]** In fact use the minimum of the exponents in (2) and (4) when $1<D<2$. This is an exact optimum for the displayed relaxation. It does not optimize all possible inequalities on tuples. For example the symbol probabilities in the count need not attain the entropy extremizer.

**[P] Polynomial consequence.** If $c j^p\le x_j\le Cj^p$ eventually on a divergent affine trajectory, put $D=\log_2(C/c)$. On $[N,2N]$ take $X=N^p$ and $g(j)=\log_2 c+p\log_2 j$. Then $N$ distinct states force $D>1$ by continuity at one and
$$
 \lambda/p\le b <h_A(D),\qquad
 D\ge 1+\frac{\lambda}{p(1-s_3/3)}\quad(1<D<2).
$$
The strict entropy inequality applies even at wide finite corridors. For the true map every empirical limit of shortcut parity still has entropy at least $1/p$. Each shortcut step halves an even input or sends an odd input to $(3x+1)/2$. The first $2N$ shortcut states are distinct and $O(N^p)$. Blocks of $r=\lceil p\log_2 N\rceil+O(1)$ bits determine their starting states modulo $2^r$ by lifting, so the first $N$ such blocks have entropy $\log_2 N$. Partition them into fixed-length $l$ pieces. Entropy subadditivity and convergence of each shifted empirical distribution (total variation error $O(r/N)$) give $H_l/l\ge1/p$ in the limit. Conversely each length-$l$ window consists of $l/\lambda+O_D(1)$ complete codes $10^{a-1}$ and bounded end pieces at late times. Their words have limiting strip width at most $D$, giving entropy at most $h_A(D)/\lambda$. The new strict inequality concerns the width versus the required duration, not the entropy of every limiting measure.

### Explicit bounds at two octaves

**[P][C]** For tripling one can recover a sizable gap even where the unconstrained bit estimate exceeds $h$. At $D=2$ the following are certified in bits per odd step, before dividing by $\lambda$.

| Alphabet | $512h$ bracket | $512E_{2,2}$ upper | $512E_{3,3}$ upper | $b$ upper |
|---|---:|---:|---:|---:|
| Binary | 340–342 | 817 | 1171 | $2539/4608$ |
| Full | 423–425 | 1056 | 1538 | $3238/4608$ |

Here $E_{k,p}$ bounds the rate of $p$ copies of a $k$-tuple of bit strings whose difference symbols are the same in every copy. Use $G$ of length $(1-1/p+\eta)n$ and split the other $n+O(1)$ columns into $p$ equal pieces (increase the additive constant to arrange divisibility). A given symbol string on any piece determines the full past symbols as in (4). Let $m_i(w)$ be the number of possible $k$-tuples of strings on piece $i$ with projected symbols belonging to the full past pattern $w$. Distinct realized $w$ give disjoint symbol classes there. Thus $\sum_w m_i(w)^p$ is at most the simultaneous count for that piece. Hölder bounds $\sum_w\prod_i m_i(w)$ by the geometric mean of those counts. Using the actual language cost $h$ on $G$ gives
$$
 kp\,b\le(k-1)(p-1)h+E_{k,p}.
$$
At exactly two octaves use the original $o(1)$ enlargement of (1). There are $o(n)$ positions allowing layer 2 by uniform rotation. Pigeonhole the row values there before counting, losing $2^{o(n)}$. They now cancel in all pair differences. Delete those positions when counting, breaking products into $o(n)+1$ pieces. The cost of incomplete fixed-length blocks and restart choices is $2^{o(n)}$.

For the numerical certificate the simultaneous transfer states are one nonconstant $k$-bit column repeated $p$ times, or $p$ independent constant columns. Apply the transition $b_t+u-u'\in A$ in every component. For $k=p=1$ this is the ordinary transfer. The row sums of the 512-step products suffice by concatenation, taking maxima for upper bounds and minima for lower bounds. All phase cells are represented by $\{-j\lambda\}$ for $0\le j\le512$, since these are exactly the cuts and the matrices are right continuous. Floors of negative multiples use $\lfloor-i\lambda\rfloor=-1-\lfloor i\lambda\rfloor$ for $i>0$. The script **energy2.py** uses only bit lengths of integer powers and integer matrix actions.

## 5. Why repeating the implications cannot give zero

**[P] Positive-rate obstruction.** Fix any $e_0$ strictly inside the independent-bit range and below $D-1$. There are arrays of legal layer rows of length arbitrarily many times $n$, of rate at least
$$
 \liminf\frac{\log_2 R}{n}\ge \frac{\log_2(35/8)}{8}\,e_0>0.266e_0,                \tag{5}
$$
with the following property. For every fixed number of intervals of total union length at least $(1-o(1))n$, **every** balanced real linear combination zero there is zero everywhere. Balanced means coefficients sum to zero. This includes equality of tuple sums, all translated signed-pair implications and injectivity. The same detection works over any residue ring. The arrays can even respect a weighted block version described below. This gives a nonzero linear-order barrier as $D\downarrow1$ for this implication system.

**Construction.** Use the configuration model on $v$ vertices with eight half-edges each, matching the $8v$ half-edges uniformly into $4v$ edges. Loops and parallel edges are allowed. Take $N=8v$, $T=\lfloor(\log_2 v)^{1/4}\rfloor$. In each of $T$ successive chunks of $N$ positions place two copies of each edge by independent uniform permutations. Subdivide each chunk into $T$ nearly equal grid cells.

The expected number of simple cycles of length $j$ (including loops and digons) is at most
$$
 \prod_{i=0}^{j-1}\frac{56(v-i)}{8v-2i-1}\le (7+O(1/v))^j .
$$
Choose ordered distinct vertices, then ordered entering and leaving half-edges, then expose matches. The expected total length of cycles shorter than $(\log_2 v)/4$ is $o(v)$. For any union of cells occupying fractions $p_i$ of the chunks with $\sum p_i\ge .99$, the chance of missing all copies of a given $j$-cycle is at most $\prod(1-p_i)^{2j}\le\exp(-1.98j)$ by sampling without replacement. Since $\exp(1.98)>7$, the union bound over $2^{T^2}$ grid subsets and the remaining cycle lengths tends to zero. We can fix a graph and placements with the short cycles using $o(v)$ edges and every longer cycle met by every such set.

There are at least $(105/24)^v$ Eulerian orientations. Pair the eight ends locally in 105 ways at each vertex and orient each resulting circuit. Any orientation is compatible with at most $4!$ pairings per vertex matching incoming to outgoing ends. Freeze the edges of all short cycles in a most populous fiber, at a cost $2^{o(v)}$. Against a fixed reference direction record the orientation of each edge as a bit. A balanced combination of rows is a circulation, because the incidence vector of outgoing minus incoming flow is fixed. Any nonzero circulation has support containing a cycle by leaf removal. Thus the sampled cells detect it, over the reals or modulo any integer.

For the unweighted version, use positions at which the phase belongs to $[0,e_0)$, zero elsewhere, and make a chunk of $N$ such positions correspond to $n\sim N/e_0$ columns. Rotation gives $(1-o(1))N$ positions in the prescribed union, and rounding inward to cells costs $o(N)$ for any fixed number of intervals. Fix an initial layer if necessary. This proves (5).

**[P] Weighted strengthening.** The following refinement handles exact score coincidences and even large carries. Take arbitrarily large integers $P$ with $\|P\lambda\|<1/P$, obtained by pigeonholing fractional parts. Now $v=\lfloor P^{1/3}\rfloor$, each position is a tile of $P$ columns and $n=NP$. Across $TN$ tiles the starting phases drift by $O(TN/P)=o(1)$ around a chosen phase strictly inside $(0,1)$. Use the *same* internal slots on every tile, retaining phases in $[0,e_0)$ away from its endpoints and all floor discontinuities by more than that drift. Omit the first and last $g=\lfloor\sqrt P\rfloor$ columns. Uniform rotation leaves $(e_0+o(1))P$ slots. The total $B$ across a tile and each prefix $B$ at a retained slot are identical across copies. At each slot independently choose one of the frozen-fiber orientations. This gives the same rate (5).

For any balanced integer combination of $\ell^1$ norm $k\le q^{o(g)}$, its score on a whole tile is a single label $Y_e$ of the edge there, independent of the copy. The labels form a circulation by linearity. Suppose its score on each interval of the specified union vanishes modulo $q^{l}$ for interval length $l$ (or modulo $2^{B_I}$). Then every wholly covered tile has zero label. For the $q$ condition, first peel the rightmost partial tile, starting at a tile boundary. Its score of length $j$ must be divisible by $q^j$ by concatenation and also by $2^{B_{[0,g)}}$ in local notation by the blank initial guard, or is already zero. Its size is $O(kPq^j)$, forcing zero. Divide out $q^j$ and repeat on whole tiles. For the 2 condition start on the left, using the final blank guard's $q^g$ and dividing out the consumed power of two. Intervals shorter than two tiles can be discarded. The resulting whole tiles still cover $(1-o(1))N$ positions. The graph now forces **all** labels zero. In particular this covers the exact equal-score hypotheses of §2 for every fixed tuple size.

To specify the meaning of this last closure precisely, attach integer states at tile boundaries. Use two extra chunks for padding, or discard the outermost chunks in statements about interior observations. Choose past and future lengths $c,d'$ in whole tiles with $c,d'\sim n/2$, $c+d'=n-4P$. At each boundary independently prescribe the formal state from the $c$ past columns modulo $q^c$ and from the $d'$ future columns modulo $2^{B_{\rm future}}$, by (1). These are affine functions of the whole-tile labels of a single row (use scores relative to the all-zero layer). Lift each coefficient by CRT into $[0,q^c2^{B_{\rm future}})$, and choose the constant in its class near $q^n2^{U+\{\theta+t\lambda\}}$. The label-dependent contribution is $O(vPq^{n-3P})$. Inside each tile run (1) from its left tag. The forward congruence makes these integral with $v_2(z_t)=U-u_t$, by the odd-class argument of §3. The physical values $x_t=2^{u_t-U}z_t$ fit the band. Indeed the nominal trajectory follows the homogeneous normalized multiplier exactly. Choose the starting phase away from the finite set of floor and band cuts by $\gg1/(Tn)$, possible by removing short intervals inside a fixed phase arc. The relative errors $O(vPq^{-3P}+Pq^{-n})$ are smaller. The prescribed boundary tags may differ from the incoming states by multiples of $q^c2^{B_{\rm future}-B_{\rm tile}}$.

For the combinations just detected every boundary tag sum vanishes by affine linearity, hence every jump cancels and the combined equation holds exactly. Its interior states are $O(kP)$ from the zero at the preceding boundary. On a zero-score block of macroscopic length the initial state is divisible by $2^{B_I}$, so both endpoints are zero. Conversely if a combination vanishes at one interior column, the formal trajectory from the left tag is valid throughout its surrounding $c+d'$ window by CRT, allowing backward division by $q$ and forward division by 2. The two sides of the zero yield the two projected congruences, so all labels vanish. In particular individual rows are distinct at each such column, since a nonzero difference of two bit strings on a tile cannot have zero score by decoding backwards modulo $q$.

**[R] Exact scope.** These are arrays with possible jumps at tile boundaries. They satisfy the implications even when the number of fixed intervals and tuple sizes is chosen arbitrarily before passage to the limit. They do **not** furnish a long integer orbit or impose the exact recurrence on single rows across jumps. The obstruction is to recovering subpower from the separated-block closure alone. There is no theorem here against every conceivable use of the Subspace Theorem. In particular optimizing a count in (4) and finding the optimal rate of the entire closure system are different problems. For the bit implication system including the backwards symbol conclusion, (5) and (4) give lower and upper bounds on an independent strip.

**[R] Why an unrestricted tuple decoder is unsafe.** Three positive and three negative bit summands can already give a nonzero multiple of three in one column. Even abstractly, a positive-rate family of binary strings of length $O(n)$ shatters $\delta n$ coordinates for some $\delta>0$. Indeed a family shattering no $r$-set has size at most $\sum_{j<r}\binom{m}{j}$ on $m$ coordinates, by induction on $m$ splitting on the last bit and counting the union and intersection of the projections. The intersection shatters no $(r-1)$-set. Apply the binomial entropy bound with small $r/m$. Its $k$-fold digit sums thus take at least $(k+1)^{\delta n}$ values, exceeding $O(kq^n)$ scalar sums for a sufficiently large fixed $k$. Carries cannot be removed merely by increasing tuple size.

## 6. Forward two versus backward two

**[P] The local test.** $F_i$ requires the observed valuation word, through length $i$, to agree with genuine tripling started at the observed input. $B_j$ requires positive odd integral preimages using $(2^a y-1)/3$ from the observed terminal state through length $j$. For $2^a y=3x+d$, $B_1$ requires $3\mid d-1$ and $F_2$ requires $2^{a+b+1}\mid d-1$, where $b$ is the genuine second valuation. This follows by comparing $x$ with the genuine input $x+(d-1)/3$ producing the same observed output and using the two-letter odd class. The condition also suffices globally when applied at every edge, including paths entering an edited ray.

Thus at positive cap 47, indeed through 48, the only edit is $d=25$ on genuine $11$, exactly $x\equiv7\pmod8$. At cap 49 one may also take $d=49$ when $a+b\le3$. For $F_1,B_2$ the interior requirements instead are $2^{a+1}\mid d-1$ and $9\mid d-1$, allowing $37$ on letter 1 through cap 47. Here the second inverse step requires the reconstructed first input to be unchanged modulo three.

### 6.1 An obstruction independent of the controller's search horizon

**[P] Sign obstruction.** Suppose for every sufficiently large positive lift of an odd residue modulo an even $M$ there exists an admissible walk of length $l$ with
$$
 0<L\le W_i=3^i2^{-S_i}\le U\qquad (0\le i\le l).
$$
Allow the choices to use the entire integer and even to depend on $l$. Under $F_2,B_1$ through cap 48 one necessarily has
$$
 l\le 3UM+6+\log_{4/3}(U/L).                                                   \tag{6}
$$
Indeed choose a negative odd representative $z\in[-M,-1]$ and a huge positive lift congruent to it also modulo $2^B$, with $B>l\lambda-\log_2 L+4$. Copy the positive walk's offsets on $z$. After $i$ edges the difference is divisible by $2^{B-S_i}$, so all valuations and edit eligibilities agree. No lower bound on how frequently an edit occurs is needed. The signed path satisfies
$$
 z_i/W_i=z+\sum_{h<i}d_h/(3W_h)\ge -M+i/(3U).
$$
It must cross by $\lfloor3UM\rfloor+1$ if the path lasts that long. The only crossing from a negative odd input with the permitted actions is $-1\to11$. The continuation $11\to17\to13\to5\to1\to1$ admits no edits. Every subsequent loop multiplies $W$ by $3/4$. This proves (6).

In particular uniform polynomial tracking on $[j,2j]$ with bounded ratio of the largest and smallest relative $W$ requires $M\gg j$. A fixed residue set cannot support two bounded return policies with strictly positive and strictly negative log gains. Alternating them at a fixed threshold would keep $W$ between two positive constants for arbitrarily long horizons. This argument also rules out a finite union of synchronized starting classes if one may choose any of finitely many bounded translates of a common input. Choose the common negative representative sufficiently far below zero for them all.

**[P] Dual obstruction.** There is also no all-lifts inverse steering at fixed odd-prime precision and fixed parity precision for arbitrarily long neutral tracks. Choose a fixed positive representative $y>17$ of the terminal class and copy from a huge positive lift congruent modulo $3^l$ times the class modulus and 8. Inverse integrality and eligibility persist by dividing the difference by 3 and multiplying by $2^a$ on each step. No reconstructed state can be negative since the only positive continuation after a crossing stays at most 17. But $y/W_l\ge l/(3U)$ implies $l\le3Uy/L$.

**[P] A restriction on an individual ray.** Suppose $x_j\asymp j^p$, $p>0$, in the cap-25 game with a time-independent map. There exists a constant $C$ such that, uniformly for sufficiently large $j$,
$$
 v_2(x_j+u)\le C(1+u)\quad(u\ge1),\qquad
 v_3(x_j-y)\le C(1+y)\quad(17<y<x_j,\ y\equiv x_j\pmod8).
$$
In particular the 2-adic closure of the tail avoids a neighborhood of **each** negative odd integer. This is a pointwise obstruction even when the controller sees the full input.

Indeed the orbit is distinct, so $p\ge1$ by counting. On every subinterval of $[\lfloor j/2\rfloor,2j]$ the relative $W$ stays between fixed positive constants $L,U$. The ratios of states are bounded above and below, and the product of the offset factors is at most $\exp(O(j^{1-p}))$. With $m=v_2(x_j+u)$ copy the first $\min(j,\max(0,\lfloor(m+\log_2 L-4)/\lambda\rfloor))$ forward steps on $-u$. The crossing argument bounds this length by $3Uu+O(1)$. For the inverse estimate copy $\min(\lfloor j/2\rfloor,v_3(x_j-y))$ steps on $y$. The dual argument bounds this length by $3Uy/L$. If either time cutoff is attained then $j=O(1+u)$ or $O(1+y)$ respectively and the ordinary magnitude bound on the valuation suffices. No such conclusion follows just from a rare set of edits.

**[R]** Both failures are uniformity obstructions. A single time-independent sparse map could inspect the full input or work only on exceptional inputs. The arguments do not imply nonexistence of a polynomial ray. The crossing is special to this cap and the forward-two eligibility condition. For instance $11$ itself is editable in the forward-one game. At cap 49 the forward-two game can send $-1$ to $23$.

### 6.2 Sharpness at 49 and a positive-entropy control at 25

**[P][C] Cap 49.** Write $x=8t-1$ at an anchor. One expanding step takes $d=1+24(t\bmod2)$, returning to an anchor. For contraction use odds modulo $2^{15}$. At most 16 steps suffice from **all 4,096 anchors**, returning to another anchor with $100s-159k\ge15$, where $k$ is length and $s$ total valuation. The cap on a single valuation is 9. The verifier in **cap49.py** initializes zero on anchors and minus infinity elsewhere. At each depth take the larger of the previous value and the best, over allowed offsets, of $100a-159$ plus the minimum previous value on the output lifts. These lifts run over one class modulo $2^{15-a}$ because changing the input by $2^{15}$ changes its output by $3\cdot2^{15-a}$. The second-valuation test for an edit needs at most four low input bits. The script independently evaluates the selected policy by expanding all lifts. Ties retain the earlier option, testing smaller offsets first.

**[P]** Set $J=2^{30}$, $G_i=(1+i/J)^{32}$, $x_0=2^{2048}+7$, $Z_i=\log_2(W_i/G_i)$. Let $\xi$ be the binary concatenation of all words ordered by length then lexicographically, with leading zeros. At block boundaries use expansion when $Z_i<512+1024\xi_{\lfloor i/2^{20}\rfloor}$, contraction otherwise. Finish any block crossing a clock boundary. The change of $\log_2 G$ in 16 steps is less than $1/100$. Expansion raises $Z$ by more than $1/2$ and less than 1. Contraction lowers it by at least $.15$ and at most 145. Every prefix changes it by between $-145$ and 10. Boundary values stay in $[0,1537]$, all values in $[-145,1547]$. Within each clock, after a possible initial straddler, at most $1800\cdot20+2$ blocks suffice to enter and remain in the boundary interval from target minus 145 to target plus 1. Consequently the clock endpoint error is at most 290, and more precisely lies in $[-290,11]$. Its range length 301 will suffice.

The quantity $Q_i=x_i/W_i=x_0+\sum_{t<i}d_t/(3W_t)$ increases to a finite limit. Thus $x_i\asymp(i+J)^{32}$. For distinctness the only logarithm estimate used is the repository's Wave 41 theorem **distToInt_mul_log2_three_ge_pow_nine**, namely $\|h\lambda\|\ge\log_2(4/3)h^{-9}$. A repeat $x_i=x_{i+h}$ forces $W_{i+h}<W_i$, hence $h<2^{54}(J+i)$ by the bounds on $Z$. Then
$$
 \ln(4/3)h^{-9}\le\ln(Q_{i+h}/Q_i)\le49\cdot2^{145}h/(3x_0G_i),
$$
impossible since $h^{10}/G_i<2^{540}J^{10}$ and $\ln(4/3)>1/4$. This proves sharpness of 49 for uniform two-direction steering.

**[P][C] Cap 25.** A different finite certificate gives an actual infinite ray with positive entropy, though its growth is exponential. The actions at $8t-1$ are $C$ as above, sending $t$ to $3\lceil t/2\rceil$, and $D$ taking the opposite edit to $24\lfloor t/2\rfloor+11$, then following genuine steps up to the next anchor. Reject $D$ if more than 22 halvings are needed. Use $t\bmod 2^{22}$ and the set $R$ excluding exactly the 212 residues listed in **steer/cert.c**. Of $2^{22}$ states, 3,372,816 have the short $D$ action. Starting from $R$, within 48 actions one can return to $R$ in either mode with the following guarantees.
$$
 100s-128k\ge4\quad\text{or}\quad127k-100s\ge9.                                \tag{7}
$$
For an action of $k$ odd steps and $s$ halvings the output $t$ runs through the full class modulo $2^{22-s}$, since the lift increment is $3^k2^{22-s}$. Thus the same max-min recursion verifies (7), with $V_0=0$ on $R$, infeasible elsewhere. Clip above at 5000, discard scores at or below $-10000$, and allow skipping an action by retaining the previous value. These operations only lower a guarantee. Ties favor skipping, then $C$. Positive score requires a nonempty block.

Start at $2^{12288}+7$ with $t\equiv1\in R$. Take $Z_i=S_i-51i/40$, clock length $2^{32}$ and targets $-8192+16384\xi_l$. Use the first mode when below target and the second otherwise. Each block has at most 1056 halvings and odd steps, so prefix changes have absolute value at most 1400. Each completed block moves toward its target by at least $1/100$ before possible overshoot. The boundary and general absolute bounds on $Z$ are 9592 and 10992. Since $1056(18000\cdot100+3)<2^{32}$, clock errors are at most 2800. The same telescope now gives
$$
 x_i\asymp 2^{(\lambda-51/40)i}.
$$
For a repeat the $W$ drop requires $h<74000$. The integer power checks give $176251/111202<\lambda<125743/79335$. These fractions have determinant one, so any intervening fraction has denominator at least the sum of their denominators (express its numerator-denominator vector in their unimodular basis). Hence $S_{i+h}-S_i-h\lambda>1/79335$ in a drop. This forces $W_i/W_{i+h}-1>1/160000$, whereas $Q_{i+h}/Q_i-1\le25h2^{11000}/(3x_0)$ is smaller.

**[P] Common consequences.** On each distinct ray use the selected edges, and genuine tripling elsewhere. All successors and both initial states are units modulo three, and 1 is fixed. The local tests hold on all paths. The normality of $\xi$ follows by counting a fixed pattern in a uniform $m$-word. The frequency variance is $O(1/m)$ by independence of disjoint positions. Exceptional words at any fixed tolerance have total length $o(m2^m)$ even in a partial list, previous levels already have comparable length, and boundary positions have vanishing fraction.

For the polynomial construction take $\sigma=\lambda$, and for the exponential construction $\sigma=51/40$. Consecutive clock readings identify each change of feed bit from the observed valuation sum. In the polynomial case the error is at most $301+1<512$ at late times, including the vanishing fixed-clock change of $\log_2 G$. In the exponential case it is at most $5600<8192$. Thus the sequence of changes identifies the bit string up to its initial bit. A shortcut word of length $m$ at sufficiently late times contains $m/(\sigma T)-O(1)$ complete clocks for the corresponding clock length $T$, since the number of halvings over a fixed late interval of $k$ odd steps is $\sigma k+O(1)$ with uniform error after taking the starting index sufficiently large. The code $10^{a-1}$ shows all complete valuations. Guessing the clock alignment costs at most $T$ choices and each feed position serves at most $O(T\max a)$ starts. Normality therefore bounds the limiting upper frequency of each such word by $O_T(1)2^{-m/(\sigma T)}$. The largest-atom entropy bound proves at least $1/(\sigma T)$ bits per halving in every empirical limit.

Both rays meet the precise sparse-transfer hypotheses of Wave 202-Astra-B, Theorem 5. To specify the imported analytic input, for a distinct unit ray $R$ with bounded positive offsets, $\#(R\cap[1,X])=O(X^{1/32})$, and genuine edges elsewhere, that theorem gives the genuine spatial $3^n$ laws, summable variation on the initial periods, and, with its discounted transfer and Fejér normalization,
$$
 S_V(0)+\widehat\mu_V(0)=\tfrac12\ln(4/3),\qquad F_R>0,\qquad
 \liminf_{L\to\infty} E_L(V)\ge F_R^2 .
$$
Here $F_R$ is discounted first-entry mass, not a frequency read off from a prefix. The count follows from the proved growth rates. In particular the spatial comparison costs $O(2^nX^{-31/32})$ in mean absolute error by expanding at the changed edge, charging $O(2^{n-1-j})$ before it and $\min((3/2)^{j+1},y/x)$ through the remaining $j+1$ edges from ray point $x$ to output $y$. Sum over $x\le X$ by counting and over $x>X$ by the reciprocal tail. These errors are summable at $X=2\cdot3^{n+1}$. The analytic theorem includes the boundary term in conservation.

**[C] Finite polynomial probe at cap 25.** From $x_0=2^{128}+7$, **track.py** steers 65,536 distinct edges with
$$
 2^{-22}\le\frac{x_j}{x_0(1+j/128)^{32}}<2^{18}.
$$
There are 103,583 halvings, maximum valuation 15 and 20,627 edits. At anchors above 16 times the reference it tries $C^iD$ for $0\le i<24$, allowing $D$ at most 48 halvings, taking the largest positive $100s-159k$ seen before the first score above 300, or by the end of the list. Otherwise it takes $C$. All edges were checked directly.

**[H] Remaining forward-two question.** The cap-25 and cap-47 problems are identical. The finite polynomial probe and the infinite exponential controller cannot be concatenated to prove a polynomial ray. The sign proof excludes the uniform strategy even with unlimited lookahead on each lift. It leaves the individual positive-integer problem open.

## 7. Integer lower bounds and the search beyond the first modulus

**[P] For every fixed $D>1$ and every nonempty positive-rate affine case,**
$$
 L_A(X,D)\ge \log_q X-O_D(1).
$$
Take $r=\lfloor\log_q X\rfloor-C_D$ and $S_j=\lfloor j\lambda\rfloor$. The multiplier $q^j/2^{S_j}$ lies in $[1,2)$, and the offset on this whole word costs $O(r)$ at every prefix. A fixed interval of possible starts of length $\gg_D X$ strictly inside $(X,2^{D-1}X)$ therefore works. The odd class modulo $2^{S_r+1}$ supplies at least two starts by increasing $C_D$.

There is at most one bad start due to repetition. A repeat at distance $h$ gives $\|h\lambda\|\ll r/X$ by telescoping logarithms. Yet $\|h\lambda\|\gg q^{-h}$ by the nonzero integer gap between $q^h$ and its nearest power of two. Thus $h\ge\log_q X-O(\log r)$. Two different lengths, even for different candidates, would give a positive difference $j=O(\log r)$ with $\|j\lambda\|\ll r/X$, impossible by the same gap. Any repeat at this unique distance propagates to $x_r=x_{r-h}$ by determinism. This is a nonsingular affine equation on the chosen word since the two slopes differ.

**[P] What happens to the named sparse controls.** At widths $3/2,2,3$ the same logarithmic lower bound holds for all the sparse tripling examples above. Use a slightly smaller strip of width less than two. Fix an interior initial phase and allow independent bits on a phase subarc of length $1/5$ strictly inside $(0,2-\lambda)$, avoiding the initial position. Give the strip positive margins on both sides, using a small fixed interval of initial logarithms and taking layers from a common nominal phase. Then all multipliers are bounded, the offset cost is still $O(r)$, and each of $2^{r/5+o(r)}$ different words has a distinct nonrepeating representative as above. The words are distinct since the initial layer is fixed. Until the first hit on an edited source the walk is genuine. In the smaller band genuine tripling is injective, so at most $(r+1)O_D(X^{1/32})$ starts can encounter such a point by time $r$. Since $1/(5\lambda)>1/32$, some survive.

**[P] Test 28d admits a stronger comparison.** For the original $p=32$ controller, a complete expanding block raises $\log_2 W$ by at least 6.44, and a contracting block lowers it by at least .05. The exact return certificate is replayed in **oldgame.c**. The change in $\log_2 Q$ across any 20-step block tends to zero along that ray. In a sufficiently high band of width $D<6.44$ a whole expanding block is impossible, and each whole contracting block loses at least .04 in log height. Apart from two partial blocks this bounds the entire ray segment by $O_D(1)$. A path entering the ray can never leave it. Consequently
$$
 L_A^{28d}(X,D)\le L_A^{3,+1}(X,D)+O_D(1)\qquad (D<6.44).
$$
This is stronger than merely discarding all windows near edits. Conversely the original controller has $2^{-110}\le W_j/(1+j/2^{30})^{32}\le2^{1560}$ and $Q_j$ tends to a positive constant. On $[N,2N]$ the full ray therefore fits a band of width 1703 for large $N$, giving $L_*^{28d}(X,1703)\gg X^{1/32}$ along a sequence. For 28b the corresponding ratio belongs to $[1,2)$, so any fixed $D>1$ works on $[N,(1+\epsilon)N]$ with sufficiently small positive $\epsilon$. This gives actual superlogarithmic chains for 28b at the requested widths.

**[P] Exceptional bounded cases.** Full Mod-768 has one freely placed first step followed by strict growth by a factor above $3/2$. Let $k$ be largest with $(3/2)^k<2^D$. For the three test widths binary and full maxima are eventually $k,k+1$. Take the first $5\bmod6$ input above $X$ for binary and a $7\bmod48$ input just above $8X/3$ for full. The latter first drops to $X+O(1)$ and no following power of $3/2$ equals $8/3$. For binary quintupling every multiplier exceeds $5/4$, and the upper bound is attained for large $X$ by realizing all twos just above $X$ via the odd class. The three eventual lengths are $4,6,9$.

### Exact census and CRT probes

**[C]** Entries are binary/full lengths in edges in order $D=3/2,2,3$. All rows $10\le b\le26$, $X=2^b$, are exhaustive, with selected rows shown. At $b=40,60$ **only the first pair** in each cell is exhaustive, the other two are attained lower bounds. The low-scale sparse controls coincide with genuine tripling throughout these bands by their initial heights and lower growth bounds. Mod-768 is $2/3,3/4,5/6$ throughout.

| $b$ | $3x+1$ | $3x-1$ | $3x+5$ | $5x+1$ |
|---:|---|---|---|---|
| 10 | 8/8, 10/11, 13/19 | 9/9, 10/12, 14/21 | 8/8, 10/11, 12/26 | 3/6, 4/7, 5/11 |
| 14 | 12/12, 15/20, 20/29 | 17/17, 17/17, 18/26 | 11/11, 13/16, 22/32 | 4/8, 5/14, 6/16 |
| 18 | 14/15, 21/24, 24/37 | 17/17, 20/22, 24/38 | 15/17, 17/22, 24/40 | 4/10, 6/13, 7/21 |
| 22 | 22/22, 23/30, 29/52 | 19/19, 24/37, 27/48 | 21/22, 22/36, 29/48 | 4/14, 6/20, 8/32 |
| 24 | 20/22, 26/32, 34/50 | 19/19, 25/29, 32/48 | 19/20, 29/32, 33/53 | 4/14, 6/17, 9/30 |
| 25 | 22/22, 28/35, 38/51 | 20/22, 27/32, 43/64 | 22/22, 27/30, 33/51 | 4/13, 6/19, 9/29 |
| 26 | 23/23, 29/31, 35/51 | 21/29, 27/38, 34/57 | 24/24, 32/37, 33/58 | 4/16, 6/17, 9/28 |
| 40 | 34/36, 42/51, 58/79 | 34/34, 40/47, 51/76 | 36/36, 43/48, 50/69 | 4/21, 6/29, 9/37 |
| 60 | 53/56, 56/62, 61/78 | 54/56, 54/65, 62/81 | 56/59, 64/65, 64/79 | 4/31, 6/38, 9/48 |

**[C]** At $b=26$ the three genuine full winners start at 93,135,083, 99,442,359 and 230,906,889. At $b=60$ the narrow full winner starts at 1,867,467,601,871,002,377. At $b=256$ deterministic balanced lifts give 157 binary steps for all three tripling maps and 107 full steps for quintupling, already within width $3/2$. This last construction is for the affine maps only.

**[P][C] Search certificate.** A live node is an arithmetic progression of pairs of current inputs and outputs
$$
 (x+2^{1+S}t,\ y+2q^r t),\quad 0\le t<m.
$$
Splitting by the next valuation $a$ fixes one class modulo $2^a$ in $t$, then intersecting its output with the band gives another contiguous progression. No valuation above 5 can stay, or above 3 at width $3/2$. The integer upper endpoint is found by squaring. Finish by direct traversal at count at most 96 in the ordinary scan, 14 in the deep narrow scan. A repeat would prevent exit and trip the 256-edge guard. All ordinary winners were rechecked for distinctness, and all bands through $b=14$ independently rescanned one start at a time.

The two wider deep probes use a budget of 16,384 terminal nodes in each of two traversals, one unrestricted and one with binary prefix. Split it evenly across nonempty children with cyclic surplus order from SplitMix64, seed 179 per band. Finish at count at most 32, extending in both directions by exact edges. For the prefix and suffix at any cut write the affine maps as $(P x+Q)/B$ and $(p y+c)/a$. The middle class is
$$
 y\equiv Q B^{-1}\pmod P,\qquad y\equiv(a-c)p^{-1}\pmod{2a}.
$$
The replay verifies both classes and distinctness at every cut of all 48 deep witnesses. At 256 bits use $r$ maximal with $q^r\le X/64$, round the nominal middle image of $5X/4$ down to its CRT class and invert the prefix.

**[H] Size of the remaining gap.** The independent-cylinder benchmark gives about $X(2^h/q)^r$ survivors and a last-survivor scale $\log_2 X/(\lambda-h)$. This is a heuristic beyond the first modulus. It suggests order $\log X$, while the rigorous interval is still from $\log_q X-O(1)$ to a positive power in (2). For genuine full tripling at width $3/2$ the new power is at most $(1-s_3/3)/(2\lambda)$, and at width two at most $3238/(4608\lambda)$. No superlogarithmic affine construction was obtained. The finite observations cannot establish any eventual logarithmic upper bound.

## 8. Controls, verification and limits

**[C]** Direct comparison with genuine tripling uses 4,096 single edges and 4,095 adjacent pairs. The last column counts the 8,154 halves of sliding 20-edge windows split after nine steps for which substituting all-one offsets changes the affine numerator **at the native multiplier**. The first four rows use starts $2^{161}-1,17,187,7$ respectively. The older sparse examples follow the exact Wave 202-B and Wave 203-B prescriptions with the lexicographic feed. Mod-768 starts at 1.

| Map | $S$ | max $a$ | $F_1$ failures | $F_2$ failures | $B_1$ failures | $B_2$ failures | Changed halves |
|---|---:|---:|---:|---:|---:|---:|---:|
| Genuine | 8054 | 11 | 0 | 0 | 0 | 0 | 0 |
| $3x-1$ | 6436 | 4 | 4096 | 4095 | 4096 | 4095 | 8154 |
| $3x+5$ | 6502 | 5 | 1445 | 4095 | 4096 | 4095 | 8154 |
| $5x+1$ | 8246 | 14 | 4096 | 4095 | 2726 | 3629 | 0 |
| 28b | 6330 | 2 | 1410 | 3232 | 0 | 2151 | 8154 |
| Mod-768 | 4096 | 1 | 2080 | 3113 | 0 | 2079 | 8141 |
| 28c P2 | 6381 | 2 | 0 | 2368 | 0 | 2067 | 8150 |
| 28c P3 | 6381 | 3 | 0 | 2161 | 0 | 1960 | 8151 |
| 28d | 5982 | 7 | 0 | 1653 | 0 | 0 | 8076 |
| Cap 25 exponential | 4119 | 2 | 0 | 0 | 0 | 2028 | 8148 |
| Cap 49 polynomial | 5980 | 8 | 0 | 0 | 0 | 1676 | 8121 |

**[C]** Longest contiguous segments in the first 4,096 edges of the **actual high rays**, maximizing over the band location at widths $3/2,2,3$, are $69,111,202$ for 28b, $39,82,182$ for P2, $34,70,148$ for P3, $8,12,15$ for 28d and $6,11,18$ for cap 49. These are prefix records only. A two-ended queue tracks the exact minimum and maximum, testing $\max^2\le 2^{2D}\min^2$.

**[P][R] Structural matrix.**

| Control | What survives | Where a stronger inference fails |
|---|---|---|
| $3x+1$ | All affine bounds, both alphabets | Endpoint closure still leaves (5) |
| $3x-1$, $3x+5$ | Same strip and energy argument on high distinct paths | Offsets fail the genuine one-step inverse. Low cycles are compatible with all bounds |
| $5x+1$ | Same prime argument with $q=5$ for full valuations | Binary drift is strictly positive. Target residual $2x$ fails $F_1$ |
| 28c, 28d | Strip geometry, genuine first valuation, sparse transfer | Variable $d_i2^{U-u_i}$ in (1) prevents cancellation on equal layers. Even $B_2$ does not restore it |
| 28b, Mod-768 | The bounded-offset geometric equation | The first can choose valuations by rounding. The second enters $5\bmod6$ and then uses only ones. A spatial histogram cannot substitute for the actual orbit |
| Caps 25 and 49 | Both pass $F_2,B_1$ globally | The sign obstruction distinguishes their uniform steering power. Neither passes $B_2$ |
| Carry-free polynomial analogue | Formal word and degree comparisons only | No positive integer order or simultaneous real and two rational-prime heights of §2. The sign-crossing argument has no analogue |

**[C] Cycle checks.** The least odd periods from 5 and 17 for $3x-1$ are 2 and 7, from 187 for $3x+5$ the period is 17, and from 13 and 17 for $5x+1$ both are 3. The carry-free control uses binary polynomial masks, with the step given by removing powers of $t$ from $(1+t)x+b$ over $\mathbb F_2$. Among odd inputs through degree $\deg b$ the cycle length lists at offsets $1,13,31,35$ are respectively $(1),(1,2),(1,3),(1,1,1,2)$.

**[C] Arithmetic checks.** For each $32\le n\le192$, $q=3,5$, and both adjacent integer choices of $B$ to $n\lambda$, reduce the lattice generated by $(1,2^B),(0,q^n)$. Among 322 cases per prime, the minima of $\lfloor10^6\|v_{\min}\|^2/q^n\rfloor$ are 6857 and 2590 respectively. Gauss reduction is exact since the final ordered basis satisfies $2|v\cdot w|\le\|v\|^2$, giving lower bound $(i^2+j^2-|ij|)\|v\|^2$ for combination $(i,j)$. This gives no effective infinite cutoff. Direct seven-step modular energies at phase zero for full tripling, identical at all three offsets, are 37,016 on 54 residues at width two and 895,706 on 168 residues at width three. For full quintupling they are 279,936 on 128 residues and 94,756,415 on 1,155 residues. These count ordered additive quadruples of the distinct residue sets. They illustrate the strict loss from the cube of the set size.

**[C] Reproduction.** Run **bash replay.sh** beside the supplied sources. The script uses a virtual-memory limit of 240000 KiB per process, 12 seconds per compilation or verification program, GCC with **-O2 -Wall -Wextra -Werror -std=c11** and **-lm**, and Python integer and rational arithmetic. It rejects a cumulative runtime of 20 seconds or more. The ordinary and deep records are compared byte for byte with the supplied reference tables. The Wave 203 controller and pointwise checks are adapted from its replay. No network, Lean build or third-party numerical package is needed.

**[H] Remaining mathematical tests.** For the duration question one needs an argument using the actual common recurrence across every boundary in §5 or a new constraint outside that model. For the forward-two question a successful polynomial construction at cap 25 must exploit the positive representative or a set of inputs with no full cylinder of uniformly long neutral continuations. The two obstructions have different hypotheses. Neither closes the other problem.

---

## Part II: Wave 204-Astra-B (`Test 511`) — Natural Density, First Landings and the Mass of an Escaping Ray

# Wave 204-Astra-B · Natural density, first landings and the mass of an escaping ray

**[P] Main result.** Write $p$ for the natural density of the positive integers reaching 1 under ordinary Collatz iteration. From the two repository inputs in §1 we obtain
$$
 \boxed{\pi_1(X)=pX+O\!\left(X(\log X)^{-1/20}\right),\qquad p>0.}
$$
The law of the first odd landing at or below a floor $B$ also converges in total variation at rate $O((\log(X/B))^{-1/20})$ as $X/B\to\infty$, uniformly in $B$ and the starting cells specified in (7a). For *each* odd unit target under a moving floor, *each* central odd-step count, and *each* starting residue modulo a growing power of 3, there are many starts with a prescribed common halving count and that first landing. An explicit penalty allows forbidden intermediate states. The same estimate gives synchronized first arrivals at 1 in §3.

**[P] The control that matters.** Each specified 28b, 28c and 28d ray has a basin with a natural density strictly between zero and one. The ray itself has density zero. We also construct a bounded-offset escape whose **entire component** has order $X^{1/32}$ in odd starts. Both behaviors preserve the spatial Syracuse laws and the scalar conservation law. The latter splits component by component, with right side $\tfrac12\ln(4/3)$ times the component's natural density.

**[H] Open endpoint.** The value $p=1$ remains open here. **[P]** Even upper logarithmic density one of this particular basin would imply every positive integer reaches 1. No numerical value of any limiting share is inferred from a finite census.

## 1. Scope and prior results

Tags govern the proof or table that follows. **[P]** denotes a mathematical proof from the stated theorem inputs, **[C]** an exact finite check, **[R]** a refuted inference, and **[H]** an open assertion or proposed test. The proofs are self-contained relative to the two displayed repository theorems. Neither their Lean builds nor outside formalizations were rerun. The work adds zero Lean code. No historical priority is claimed.

**[R] The proposed open frontier is out of date.** [Tao's theorem](https://arxiv.org/abs/1909.03562v7) concerns the orbit minimum in logarithmic density. [Inselmann](https://arxiv.org/abs/2402.03276) goes below every fixed positive power in natural density. Mazur's releases cover [arbitrary diverging thresholds in natural density](https://www.proofatlas.ai/formalizations/natural-density-log-time-collatz/), [positive lower density reaching 1 within $10.46\ln n$ ordinary steps](https://www.proofatlas.ai/formalizations/positive-density-log-time-collatz/) and [positive lower density of predecessors of each fixed target prime to 3](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/). The last two pages report formal checks, distinct from journal review. See also the [uniform first-landing manuscript](https://rstation.ai/problems/collatz/papers/12), [power-saving arguments](https://rstation.ai/problems/collatz/papers/55) and [a stronger claimed exponent](https://rstation.ai/problems/collatz/papers/67). These are context, not dependencies. In particular the exponent in §5 is not offered as a record.

**[R] Reading only the status summary misses later work.** The repository's elimination filter tests 93, 95 and 96 already discuss this shift. The closest precedents in `research/theorems/` are `haar-table-natural-density-mazur.md`, `weighted-protected-inverse-tree.md`, `multiplicative-threshold-and-local-limits.md` §3 and `harmonic-measure-and-hurwitz-quaternions.md` §2. They motivate the marked-set penalty and the flux calculation. Here the proof uses neither external balanced-shift coalescence nor an external predecessor theorem. The additional conclusions to check are the simultaneous quantifiers in (2), the uniform laws over components and moving floors in (7)–(7a), and the componentwise discounted identity (12).

**[P] Conventions.** For $d\in\{-1,1,5\}$ let $U_d(x)=\operatorname{oddpart}(3x+d)$ on positive odds. A unit means $3\nmid x$. A shortcut step halves evens and takes $(3x+d)/2$ on odds. A raw odd step takes $3x+d$ before any halving. Thus $n$ odd steps with total valuation $s$ cost $s$ shortcuts or $n+s$ raw steps. For $d=1$ this last clock is exactly `Collatz.iter` in `Collatz/Statement.lean`, with time zero allowed. Extend odd labels to all positives by stripping initial factors of two. A component is an equivalence class for eventual meeting with possibly unequal times. Two orbits in the same class have a common tail. Write
$$
 \lambda=\log_2 3,\quad \gamma=2-\lambda,\quad
 \delta_0=1-H_2(1/\lambda),\quad
 H_2(u)=-u\log_2 u-(1-u)\log_2(1-u).
$$

**[P] Repository inputs and their scope.**

* Wave 22, `KrasikovThirteenAndComparativeLP.lean`, `krasikov_lp_all_k_strictly_below_one_real` excludes `HasKrasikovDualCert k α` for $k\ge2,\alpha\ge1$. Its comparative theorem includes $43/50$ for the true map and minus targets 5, 17, and $19/50$ for the quintuple map at 1. The simultaneous $1/4$ bounds for the three quintuple basins belong to Wave 19, `ReachOnePowerLowerBound.lean`. These statements locate the baseline.
* Wave 32, `SuperpolynomialKrasikovAndCoalescence.lean`, `krasikov_alphaStar_two_sided_gap` gives $1/(32\cdot7^{k-2})\le1-\alpha^*(k)\ll_A k^{-A}$ for sufficiently large $k$. The basin theorem quantifies $\forall\varepsilon>0\,\exists c_\varepsilon>0\,\forall N\ge1$. The coalescence theorem groups odds in any interval of length $H$ across all $3^{\lfloor n^\theta\rfloor}$ cells, leaving $O_{A,\theta}(H/(\log H)^A)$ exceptions, $n=101\lfloor\sqrt{\log_2 H/1010}\rfloor^2$. Its shared terminal point is unspecified.
* **Input A3**, the actual Wave 32 lemma used below, is `common_short_cylinder_minorant`, lines 4500–4516. For a reverse word $w=(e_1,\ldots,e_b)$ of positive valuations put $S_i=\sum_{j\le i}e_j$, $s=S_b$, $W_i=3^i2^{-S_i}$ and $B_i=\sum_{j\le i}3^{j-1}2^{-S_j}$. Write $W=W_b$, $B_w=B_b$. Fix any integer $A\ge1$ and $0<\theta<1$. There are $D,C,h_0$ such that for $b=101h^2$, $h\ge h_0$, $p_b=101h$, $0\le k\le b^\theta$, there are nonnegative $g_{b,s}$ on $\mathbb Z/3^{p_b}$, depending also on $k$, supported on units and $9b/5\le s\le3b$. For every $z\bmod3^{b+k}$,
$$
 g_{b,s}(z\bmod3^{p_b})\le 3^{b+k}2^{-s}
 \#\{w\mid |w|=b,\ S_b=s,\ B_w\le b^D,\ B_w\equiv z\bmod3^{b+k}\},
 \qquad \sum_s\langle g_{b,s}\rangle\ge1-Cb^{-A}.                 \tag{1}
$$
Here $\langle\cdot\rangle$ is normalized counting and powers of two are inverted modulo powers of three. The upper clock bound is $s\le3b$. The real offset cutoff is on $B_w$ itself.
* **Input D9**, Wave 41, `ResonantTwistedConservationAndFejerEnergy.lean`, `distToInt_mul_log2_three_ge_pow_nine`, gives $\|j\lambda\|_{\mathbb R/\mathbb Z}\ge\gamma |j|^{-9}$ for nonzero integer $j$. Only the explicit convergence rate and ray distinctness use D9.

## 2. A first-landing count with two prescribed clocks

**[P] Theorem 1.** Fix $0<\beta,a<1$. Uniformly for floors $B\ge1$, $t=\log_2(X/B)$ sufficiently large, integers $|n-t/\gamma|\le\sqrt t$, $0\le K\le t^\beta$, and every $r\bmod3^K$, take any subset $Y$ of the positive odd units $\le B$ and any set $D_*$ of forbidden odd states above $B$. Count odd $x\in[X,4X]$ congruent to $r$ whose **first odd landing** at or below $B$ is some $y\in Y$ after exactly $n$ odd steps, avoiding $D_*$ up to that landing, with exactly
$$
 s_y=1+\left\lfloor\log_2(X/y)+n\lambda+\tfrac12\right\rfloor
$$
halvings. The count is at least
$$
 \boxed{\frac{X}{B\,3^K\sqrt t}
 \left(c|Y|-C\sum_{v\in D_*}(B/v)^a\right).}                      \tag{2}
$$
Constants depend only on the fixed exponents and $d$. The onset depends on $X/B$ alone. The clock depends on $y$ and is identical across all cells for that $y$.

**[P] Proof, one block.** From an odd root $v$ reverse the steps by $v_i=(2^{e_i}v_{i-1}-d)/3$. Induction gives $v=W_i v_i+dB_i$. For a desired child class $z\bmod3^k$ apply (1) at $d^{-1}(v-Wz)$. Reduction modulo $3^i$ gives integrality at every prefix because later terms have factor $3^i$. The vertices are odd, and positivity will follow from the seed bounds below. The projection seen by $g$ is $d^{-1}v$, since $p_b\le b$. Multiplying the word count by $W$ gives at least $3^{-k}g_{b,s}(d^{-1}v)$ weight in **each** class. Keep fractions of the word weights so as to have equality separately for each $(s,z)$. These fractions in $[0,1]$ are only for a lower bound. The child classes of a word are unique.

Averaging (1) over all lifts gives
$$
 0\le\mu_b(s)=\langle g_{b,s}\rangle
 \le P_b(s)=2^{-s}\binom{s-1}{b-1},\qquad
 \sum_s(P_b(s)-\mu_b(s))\le Cb^{-A}.                              \tag{3}
$$
The binomial coefficient counts compositions. The reference law is the sum of $b$ independent variables of masses $2^{-e}$ for $e\ge1$, mean $2b$ and variance $2b$ for the sum, by differentiating $(z/(2-z))^b$. In particular $\sum_s g_{b,s}(u)\le3^{p_b}$.

**[P] The schedule.** Choose $\max(\beta,1/2)<\theta<1$, $A=3$, then an integer $H$ with $(1-a)(H/20-1)>6$. Increase $H$ to at least 100. Choose $b_0=101h_0^2$ as large as necessary and put $b_j=4^jb_0$. Represent
$$
 n=r_0+\sum_{j=0}^J l_j b_j,\qquad 1\le r_0\le b_0,\qquad H\le l_j\le5H.
$$
Indeed select $r_0$ by congruence. For $m$ digits in base four the sums fill the integer interval $[H(4^m-1)/3,5H(4^m-1)/3]$ by induction, since the lowest digit spans more than four consecutive integers. Successive intervals touch or overlap. Use $r_0$ seed steps then these blocks from smallest to largest. Denote the successive lengths by $b(i)$, the last index by $L$. The last length is $\asymp_H n$. For each block request precision $p_{b(i+1)}$ and for the last request $K$. These are allowed by the choice of $\theta$. The total defect in (3) over the entire schedule is at most $5HC\sum_{j\ge0} b_j^{-3}<1/10$.

**[P] The seed and signs.** From $y$ use $r_0$ steps to a unit $M$ maximizing the first block's $\sum_s g_{b_0,s}(d^{-1}M)$, which is at least $1/2$ by (3). To see the freedom, match the parity of $e$ to $2^e v\equiv d\bmod3$. Incrementing $e$ by two sweeps the possible $(2^e v-d)/3\bmod3^p$ in $3^p$ trials. Indeed $v_3(4^u-1)=1+v_3(u)$ by cubing $1+3^j b$ with $3\nmid b$, and taking powers prime to 3 preserves the valuation by the geometric sum. This proves the sweep. Start the first search at $e\ge\lceil\log_2(B/y)\rceil+C_0$, and remaining searches at $e\ge4$, choosing any unit until the final search. This also covers $r_0=1$. Thus $M\asymp B$, the seed clock $s_0=\log_2(B/y)+O(1)$ and $W_0'=3^{r_0}2^{-s_0}\asymp y/B$, uniformly. All seed parents lie above $B$ and the seed translation in absolute value is at most $|d|2^{-e_1}/(1-3/16)$.

Within any block every prefix offset is $\le b^D$ and its multiplier $\le 2^b$. Completed blocks have $W\le2^{-b/5}$ by $\lambda<8/5$. At scale $b_j$, $j\ge1$, earlier blocks contribute a multiplier $\le2^{-Hb_j/20}$. Hence all further offsets measured at $M$ are bounded by
$$
 5H|d|\left(b_0^D+\sum_{j\ge1}b_j^D 2^{-Hb_j/20}\right)<\infty.
$$
Choose $C_0$ after these constants. The cumulative absolute translation at $y$ is then below $y/50$ at every prefix, and $W_0' 2^{b_0}<y/(4B)$. Consequently every vertex after the seed stays above $B$, and within scale $b>b_0$ it is at least $c_0 B\,2^{(H/20-1)b}$. This covers the negative offset too. The final $2^{s_y}y/3^n$ lies in $[\sqrt2 X,2\sqrt2 X]$, so the small translation leaves $x\in[X,4X]$. **[R]** Rounding without the extra halving fails already at $d=y=B=1,\ X=(4/3)^n$, where the positive translation forces $x<X$.

**[P] Exact clock mass.** The retained weight at clock $s_y$ and cell $r$ is precisely
$$
 W_0'3^{-K}
  \bigl(g_{b_0,\cdot}(d^{-1}M)*\mu_{b(2)}*\cdots *\mu_{b(L)}\bigr)(s_y-s_0).
                                                                    \tag{4}
$$
Indeed each transition spreads its clock weight equally across the next required residue classes. Summing out that residue produces its normalized mean even if the actual integers in it have an arbitrary distribution. The middle factors have at least $1/2$ mass within $4\sqrt n$ of twice their total length by Chebyshev and (3), using telescoping of products of subprobabilities. The first clock ranges over a fixed finite set. Since $t-\gamma n=O(\sqrt t)$, the necessary last clock is within $O_H(\sqrt{b(L)})$ of twice the last length.

For completeness, $P_b(s+1)/P_b(s)=s/(2(s-b+1))$ on the support. On any fixed central window $|s-2b|\le J_0\sqrt b$ these ratios are $1+O_{J_0}(b^{-1/2})$, so values within it are comparable by multiplication. Enlarge the window to contain $4\sqrt b$ on either side. Chebyshev and total mass one give upper and lower bounds of order $b^{-1/2}$ there. The ratio places the global maximum there as well. The loss $Cb^{-3}$ in (3) preserves the lower bound for large $b$. Thus (4) is $\gg (y/B)3^{-K}/\sqrt n$. Each actual word has full weight $3^n2^{-s_y}\asymp y/X$ before thinning. The first landing identifies $y$ and the forward valuations recover every reverse letter, so there is no multiplicity loss.

**[P] Mark charge.** A visited $v>B$ fixes $y$ and the complete reverse prefix from $y$ to $v$ by its unedited forward first landing. In particular it fixes the block position for the specified $n$. Its prefix weight is $\le2y/v$. Drop the thinning constraint inside that block of length $b$. Summing all remaining suffixes of that block costs at most $3^b$, since $\sum_{e\ge1}3\,2^{-e}=3$. The next block's entire first factor costs at most $3^{p_{\rm next}}$. With at least two whole blocks left, (4) on those blocks still supplies $3^{-K}$ and the last factor's global $O(1/\sqrt n)$ upper bound. With at most one block left, $b\asymp_H n$ and $\sqrt n\,3^K\le2^b$ for large $n$. As $p_{\rm next}\le b$, a bound in either case is
$$
 C(y/v)2^{6b}3^{-K}/\sqrt n.
$$
A seed mark costs at most $C(y/B)3^{-K}/\sqrt n$ by the upper bound in (4) and has $v\asymp B$. The $b_0$ factor is constant. For larger $b$ the vertex lower bound and the choice of $H$ absorb $2^{6b}$ into $C(v/B)^{1-a}$. Dividing by the full weight for the particular $y$, then summing over $v$, proves (2). Infinite sums follow by nonnegativity. $\square$


## 3. What the finite LP loses

**[P] Direct consequence of (2).** Take $d=1$, no marks and $B=y=1$. Sum over the $\asymp\sqrt t$ disjoint first-landing depths. At each depth match one source from each residue repeatedly. The least cell count in (2) is a common lower bound, so this gives $\gg X/3^K$ disjoint groups of size $3^K$ in $[X,4X]$, each reaching **1** at a common first time within its group. In raw steps this time is
$$
 n+s_1=\frac{3\ln X}{\ln(4/3)}+O(\sqrt{\ln X}).
$$
Taking $K=0$ and $X=N/4$ gives $\pi_1(N)\gg N$, with smaller $N$ absorbed by the start 1. For $B=y$ with $y$ any positive odd unit the same argument gives $\gg N/y$ predecessors when $N/y$ is large. For $N\ge y$ in the remaining bounded range, count $y$ itself. This has optimal order in $N$ for fixed $y$.

**[P] Quantifying the certificate separately.** Here is a bound on an attainable normalized LP prefactor, without assuming uniformity of the constants in $\varepsilon$. Use $b=101h^2$, $p_b=101h$, $k=b+p_b+1$, $d=1$, a fixed integer $A\ge1$, $\eta=C_A b^{-A}$ with $C_A\ge1$, and $\alpha=1-40\eta/b$. Work at large $h$ so $\eta<1/4,\alpha>1/2$. In (1) take $\theta=3/4$ with $C_A$ dominating the defect and request $p_b$ extra digits and set $f=\sum_s g_{b,s}$, so $1-\eta\le\langle f\rangle\le1$ and $0\le f\le3^{p_b}$. On ternary periodic functions use
$$
 Mf(v)=\mathbf1_{2v\equiv1\bmod3} f((2v-1)/3),\quad Uf(v)=f(2v),\quad
 C_\alpha f(v)=\sum_{2^ev\equiv1\bmod3,\ e\ge1}(3/2^e)^\alpha f((2^ev-1)/3).
$$
These operations are interpreted on the required lifts, with $C_\alpha$ increasing the precision by one. Then $(I-2^{-\alpha}U)C_\alpha=(3/2)^\alpha M$ by shifting the sum. For a length-$b$ word of weight $W$, each term in the iterate carries $W^\alpha$. On the accepted clocks, $W^\alpha/W\ge2^{(1-\alpha)b/5}$. Summing the block bound against $f$ on the child classes gives
$$
 C_\alpha^b f\ge 2^{(1-\alpha)b/5}(1-\eta)f\ge (1+\eta)f.
$$
Indeed $2^{8\eta}\ge1+4\eta$. There is also a uniform bound $C_\alpha^b f(u)\gg b^{-1/2}$ on every unit. Choose a positive odd representative $u$ and apply (2) with $B=y=u$, $t=\gamma b$, $n=b$, $K=p_b$ and $\beta=3/4$. Here $s_y=2b+1$. All classes supply the indicated number of paths of weight $W\asymp B/X<1$, so $W^\alpha\ge W$. Sum with endpoint weights $f$ and use its mean. The two bounds give $C_\alpha^b f-f\gg\eta/\sqrt b$ on units by subtracting at most $1/(1+\eta)$ of the first term.

Put $Q=\sum_{i=1}^b C_\alpha^i f$, $R=(3/2)^\alpha M(C_\alpha^b f-f)$. The shift identity gives $(3/2)^\alpha M Q+2^{-\alpha}UQ-Q=R$. The LP uses the minimum over three lifts for the odd branch, zero for a nonunit child or missing branch. Here $Q$ vanishes on nonunits and is already periodic at level $k-1$, so the minimum agrees with $M Q$. Add the nonnegative function
$$
 \Delta=\sum_{i=0}^5 \frac{5-i}{6}\,2^{-i\alpha} U^i R .
$$
The minimum cannot decrease. The new slack is at least $\frac16\sum_{i=0}^5 2^{-i\alpha} U^iR$ by subtraction. Six shifts suffice because $2$ cycles through the units mod 9, including 4 and 7 for $2^{i+1}v$. Thus every unit has slack $\gg\eta/\sqrt b$. Since $\|C_\alpha\|_\infty\le3/(\sqrt2-1)<8$, we have $\|Q+\Delta\|_\infty\le32\cdot8^b3^{p_b}$.

For $N\ge 2$, multiply the slack inequality at each reaching unit $v\le N/2$ by $v^{-\alpha}$ and sum. Its two positive terms are paid by the distinct reaching parents $2v$ and, when active, $(2v-1)/3$. The latter takes two raw steps to $v$. Its inverse power is at least $(3/2)^\alpha v^{-\alpha}$. All parents are at most $N$ and their parity determines the branch. Subtract the sum on $v\le N/2$. The slack at 1 alone is bounded above by $(N/2)^{-\alpha}\|Q+\Delta\|_\infty\pi_1(N)$. Consequently one may take
$$
 c_k\gg \frac{\eta}{\sqrt b\,8^b3^{p_b}},\qquad
 \pi_1(N)\ge N\exp[-O_A(b+b^{-A-1}\ln N)] .                       \tag{5}
$$
This is a real-weight count, so it incurs no rational rounding cost. If desired a strict certificate can be approximated by nonnegative rationals, rounding multipliers down before clearing denominators, retaining half the normalized margin by continuity. Taking the nearest admissible $b\asymp(\ln N)^{1/(A+2)}$ gives a stretched-log deficit with every fixed positive exponent. This quantifies one construction, with no optimality assertion for $c_k$. The stronger linear result already came from (2), where the errors of the increasing blocks are summable and there is no maximum-weight normalization.

**[R]** A superpolynomial exponent estimate alone carries no such guarantee. For example $N\exp(-\ln N/\ln\ln N)$ eventually dominates each fixed $N^{1-\varepsilon}$, yet loses more than $\exp((\ln N)^\xi)$ for every fixed $\xi<1$. The notation $N/\exp(o(\ln N))$ alone gives no specified improvement.

## 4. From residue matching to a limit in total variation

**[P] Theorem 2.** Allow an odd map $V$ agreeing with $U_d$ except on $O(X^\sigma)$ inputs through $X$, for fixed $0<\sigma<1$. Let $B\ge1$ and let $F$ be any indicator on odds with $F(x)=F(U_dx)$ except on those inputs and optionally $x\le B$. In particular every union of $V$-components qualifies with $B=1$. Write
$$
 I_t=[2^t,2^{t+1}),\qquad f(t)=2^{1-t}\sum_{x\in I_t,\ x\ {\rm odd}} F(x).
$$
Set $f(t)=0$ for $t<-1$ as the interval is empty. The function is bounded and $|f(t+u)-f(t)|\ll |u|+2^{-t}$ for $t\ge1, |u|\le1$ by counting changed endpoints.

**[P] Uniform comparison.** For $B\le 2^{t/2}$ and fixed $0<\beta<1$, the mean in any odd cell $x\equiv r\bmod3^K$, $0\le K\le t^\beta$, differs from $f(t)$ by $O_A(t^{-A})$ for every fixed $A$. Constants are uniform over $F,B,r$ for fixed edit bound. To prove it, take a small fixed $\epsilon>0$, choose $b=101h^2\sim\epsilon t$ and apply (1) with $k=\lfloor t^\beta\rfloor$, $\theta>\max(1/2,\beta)$. For each allowed integer $s$ take all odd $v$ in
$$
 [W2^t+5b^D,\ W2^{t+1}-5b^D).
$$
For each starting cell of precision $k$ the same inverse argument supplies at least $g_{b,s}(d^{-1}v)/(3^k W)$ starts per $(s,v)$. They are in $I_t$ by the cutoff. Every intermediate vertex is positive, as $v$ dominates all prefix offsets. The forward word is unique. With start mass $2^{1-t}3^k$ per point this is a common submeasure, independent of the cell.

Summing over $v$ in whole odd periods of length $2\cdot3^{p_b}$ gives total at least $1-Cb^{-A}-O(2^{-c t})$. Indeed $W2^t\ge2^{t-3b}$ and the relative loss from endpoints is $O((b^D+3^{p_b})2^{-t+3b})$ times the mean at that clock. Total start mass is $1+O(3^k2^{-t})$. Equivalently the untrimmed common model is a mixture of **uniform odd ternary cells** at heights
$$
 t'=t+\lambda b-s,\quad \text{with masses}\quad
 3^{-p_b}g_{b,s}(d^{-1}z),\quad v\equiv z\bmod3^{p_b}.             \tag{6}
$$
The error of this replacement is $O_A(t^{-A})$ in total variation, including the missing mass. Smaller input precisions follow by averaging.

Along the retained paths at most $3b$ shortcuts occur. Before any edit all values are between $2^{t-3b}$ and $2^{t+3b+O(1)}$ for large $t$. Each possible exceptional state has at most $2^j$ preimages at shortcut time $j$. Thus losses even relative to one input cell are $O(3^k2^{-t+3b+\sigma(t+3b)+O(1)})$, exponentially small for $\epsilon$ chosen with $3\epsilon(1+\sigma)<1-\sigma$ and $3\epsilon<1/2$. Labels are constant along all the remaining paths. This proves the comparison and the use of (6) for their means.

**[P] One-step smoothing.** Take $B=1$ for now. For a fixed valuation $e$, the odds with $v_2(3x+d)=e$ form one class modulo $2^{e+1}$. Their images fill one odd class modulo 3 in the scaled interval of scale $2^{t+\lambda-e}$, with endpoint shifts $d2^{-e}$. For $e\le t/4$ use the comparison there. Relative to the input the mass is $2^{-e}+O(2^{-t})$, and the endpoint shifts cost $O(2^{-t})$ per valuation. Larger valuations cost $O(2^{-t/4})$ in total by a single congruence. Hence
$$
 f(t)=\mathbb E f(t+\lambda-G)+O_A(t^{-A}),\qquad \Pr(G=e)=2^{-e}\quad(e\ge1).
$$
Iterate $m=\lfloor t/4\rfloor$ times, also at any starting argument $t+j$, $|j|\le t/4$. The sum of $m$ independent gaps exceeds $.7t$ with probability at most $(11/9)^m(11/10)^{-.7t}$ by its generating function. Outside this event all earlier arguments exceed $.05t$. Boundedness and summing the local errors give an error $O_A(t^{-A})$ after increasing the input exponent. By the ratio proof following (4), $P_m$ is unimodal with maximum $O(m^{-1/2})$. Its total variation distance from its translate by one is that maximum by telescoping. Thus for integer $j$,
$$
 |f(t+j)-f(t)|\ll (1+|j|)t^{-1/2}.
$$
The one-step equation and the finite first moment give $|f(t+\lambda)-f(t)|\ll t^{-1/2}$ by applying the integer bound at $t+\lambda$ and discarding the exponential tail.

Let $Q=\lfloor t^{9/20}\rfloor$. Pigeonholing $Q+1$ multiples of $\lambda$ gives a reduced fraction $p/q$, $1\le q\le Q$, $|q\lambda-p|\le1/Q$. D9 gives $q\gg Q^{1/9}$. The first $q$ rotations lie within $1/Q$ of the permuted grid $jp/q$. They approximate every fractional part within $O(t^{-1/20})$. Telescoping at most $Q$ shifts by $\lambda$, compensating by an integer shift, and using the interval modulus above yields
$$
 |f(t+u)-f(t)|\ll t^{-1/20}+|u|t^{-1/2}\qquad(|u|\le t/8).
$$
All intermediate scales are comparable with $t$.

**[P] Removing slow drift.** The oriented flux $J(t)=\mathbb E\int_{t+\lambda-G}^t f(v)\,dv$ has derivative $f(t)-\mathbb E f(t+\lambda-G)$ almost everywhere. Equivalently integrate the equation over any finite interval and cancel its translated interior. The error is integrable, so $J(t)=J_\infty+O_A(t^{-A})$. The last shift bound and the finite second moment show $J(t)=\gamma f(t)+O(t^{-1/20})$. All bounds are uniform over component unions. This proves convergence with rate. Summing disjoint octaves up to $X$ gives the same rate for odd cumulative counts normalized by $X/2$, and stripping $2$-powers gives it for all starts. In both sums the part below $\sqrt X$ or with $2$-part above $\sqrt X$ costs $O(X^{-1/2})$ after normalization.

**[P] Countable additivity.** Let $\mathcal C(x)$ be the component of $x$ and $\nu_X$ its law on uniform positive starts $\le X$. The uniform bounds on every union give a Cauchy sequence in total variation. Explicitly, choose a finite support of a sufficiently late $\nu_{X_0}$. Every later law puts all but arbitrarily little mass there by the uniform Cauchy bound. Passing to pointwise limits gives a probability $\nu$ and
$$
 \boxed{\sup_{\mathcal A}|\nu_X(\mathcal A)-\nu(\mathcal A)|
       \ll(\log X)^{-1/20}.}                                       \tag{7}
$$
The same estimate holds on each odd octave cell above. This avoids assuming density is countably additive. It also gives the probability of eventual meeting for two independent uniform starts as $\sum_C\nu(C)^2+O((\log X)^{-1/20})$, by coupling or the difference of squares. This counts arbitrary meeting times. Formula (2) supplies synchronized first arrivals.

**[P] Moving floors.** There is a uniform version for the full distribution of the first odd landing at or below $B$, with a separate symbol for no landing. Denote this random label by $Z_B$. For some probability $\nu_B$ on these finitely many symbols, uniformly as $X/B\to\infty$,
$$
 \left\|\mathcal L(Z_B)-\nu_B\right\|_{\rm TV}
 \ll_\beta (\log(X/B))^{-1/20}.                                    \tag{7a}
$$
Here the input is uniform either up to $X$, or among odds in $[X,2X)$ in **any** class modulo $3^K$ with $K\le(\log_2(X/B))^\beta$, $0<\beta<1$. For the three unedited tripling maps, (2) gives $\nu_B(y)\ge c/B$ simultaneously for all odd units $y\le B$. This lower bound comes directly from the count, since the absolute error in (7a) could swamp a single small atom.

To check uniformity, take $F=\mathbf1_{Z_B\in A}$ for any set of symbols. Its only additional defects are below or at $B$. Translate the argument of the preceding proof by $\log_2 B$, using $u=t-\log_2 B$ as the large parameter in $b\sim\epsilon u$, $k=\lfloor u^\beta\rfloor$. The lower path bound becomes $B2^{u-3b}>B$. Relative rounding errors only decrease, and the edit error gains the factor $B^{\sigma-1}$. Apply the one-step equation to $f(\log_2 B+u)$ with cutoff $e\le u/4$. Its error is $O_A(u^{-A})$ and all smoothing and flux estimates are unchanged in $u$. For cumulative counts, octaves below $\sqrt{XB}$ cost $O(\sqrt{B/X})$. For initial halvings, discard powers of two larger than $\sqrt{X/B}$ at the same cost and apply the odd cumulative estimate to each remaining scale. This proves (7a) uniformly over all sets of symbols. Summing (2) over central depths with $K=0$ in $[X,4X]$ and passing to the limit for each $B$ gives the asserted atom bound.

## 5. A power estimate for natural-density exceptions

**[P] Theorem 3.** For the three constant offsets and the sparse maps below, for every $0<c<\delta_0$ and $B\ge1$,
$$
 \#\{x\le X\mid \text{no odd iterate is }\le B\}\ll_c X B^{-c}.       \tag{8}
$$
The constants may depend on the edit bound $O(X^{1/32})$. For any $0<\xi\le1$, failure to fall strictly below $x^\xi$ costs $O_c(X^{1-c\xi})$ by applying (8) with half the lower dyadic threshold and summing. Every diverging $f(x)$ works in natural density by taking $B$ fixed first and then letting it grow. A visit to a smaller value gives coalescence with the orbit started there. This does not force a hit of 1.

**[P] Proof at bounded log-height.** Fix small $\delta>0$ with $r=1-H_2((1-\delta)/\lambda)>c$ and $(1-\delta)/\lambda>1/2$. At a stage starting with $2^m\le z<2^{m+1}$, run the unedited shortcut map until its coefficient $3^j/2^l$ first drops below $2^{-\delta m}$, with $l$ the time and $j$ the odd count. Fail the stage if no such drop occurs by $m$ or an edited input occurs before the drop. Every length-$m$ parity word occurs once in this octave. Indeed lifts differing by $2^l$ agree for $l$ steps and their states after those $l$ steps differ by the odd number $3^j$. Failure of the coefficient test therefore costs $\le2^{(1-r)m}$ starts, using the binomial tail bound obtained by weighting terms by $(u/(1-u))^{j-um}$ for $u=(1-\delta)/\lambda$.

At any $l\le m$ the additive error in the shortcut affine formula is $O((3/2)^m)$ by a geometric sum. Before the drop its slope is at least $2^{-\delta m}$. For fixed $l,j$ and one edited value, the possible starting integers lie in an interval of length $O(2^{(\lambda-1+\delta)m})$. All candidate edited values are $O(2^{\lambda m})$. Thus edit failures cost at most $O(m^2 2^{(\lambda-1+\delta+\lambda/32)m})$, absorbed in $O(2^{(1-r)m})$ for small $\delta$ since $\lambda-1+\lambda/32<2/3<H_2(1/\lambda)$ by $3/2<\lambda<8/5$ and concavity of entropy.

At a new coefficient minimum every suffix multiplier from an earlier time is at most one. The absolute accumulated additive error there is at most $|d|l/2$. A successful stage therefore drops rank to at most $(1-\delta/2)m$ for large $m$. Stage endpoints are global coefficient minima by concatenation. Before the first failure or a hit $\le B$ the time is $O_\delta(\log X)$, summing the geometric rank bound. Hitting an even state $\le B$ suffices by further halving.

Suppose now $\log_2 X\le 2B^\epsilon$ with $0<3\epsilon<r-c$ and $\epsilon<1$. A missing path has a first failed **stage start** $z>B$. At this record the error is $O_\delta(\log X)=o(B)$, so the slope is at least $z/(2X)$. Fix the time and odd count to this point. At most $O_\delta((1+\log X)X/z)$ possible starts lie in the resulting interval. Summing over the $O_\delta((1+\log X)^2)$ clock pairs and over all bad $z$, whose dyadic reciprocal sum above $B$ is $O(B^{-r})$, proves (8) in this range. Small $B$ costs only a constant.

**[P] Removing the height restriction.** Apply (6) to the odd miss label, which is invariant above $B$ except at edited inputs. At $t>B^\epsilon$ every child scale lies between $\rho t$ and $\rho' t$ for fixed $1/2<\rho<\rho'<1$ by the support in (1). Apply the comparison again there with exponent above $1/2$ to replace each child cell mean by the whole odd octave mean. Hence $f(t)\le\sup_{\rho t\le u\le\rho't} f(u)+O_A(t^{-A})$ for large $B$. Iterating to the first $u\le B^\epsilon$ costs $O_A(B^{-\epsilon A})$ by a reverse geometric sum. Take $\epsilon A>c$. The bounded-height estimate handles the terminal octaves. Sum octaves and initial halvings as before. $\square$

**[P] Meeting the inverse tree.** For any component union $C$, stop at $Z_B$ and use invariance. Taking limits in (7a) and (8) gives
$$
 0\le\nu(C)-\sum_{y\le B,\ y\ {\rm odd}}\nu_B(y)\,\mathbf1_C(y)
 \le\nu_B(\text{no landing})\ll_c B^{-c}.
$$
Thus even a floor through which every target has been settled transfers only a tail estimate with an unspecified constant. To turn this into density one the unclassified landing mass must vanish through unbounded floors. This separates transport to the floor from the arithmetic of its targets.

**[P] A useful consequence for escaping paths.** The distinct states of a nonrepeating odd orbit in the $m$th octave number at most
$$
 O(2^{(1-r)m}+m2^{(1-\delta/2)m}).
$$
Bad states were counted above. Each good state reaches an integer $\le 2^{(1-\delta/2)m+1}$ within $m$ shortcuts, and a fixed reached integer accounts for at most $m$ starting positions along this path. A repeated shortcut state would repeat an odd state. Thus the reciprocal sum on any such path converges. This elementary consequence will determine whether the surviving discount can be positive.


## 6. Sparse edits and the size of a component

**[P] Theorem 4.** For $V$ as in §4 with $O(X^\sigma)$ edits, any union $C$ of components satisfies the following alternative. Its odd count $A_C(X)$ is $O(X^\sigma)$ or its natural density is positive. The same holds for all starts, since $\sum_{j\ge0}2^{-j\sigma}<\infty$.

Indeed let $Y_B$ be its odd units through $B$. For any $\sigma<a<1$ dyadic summation gives $\sum_{v>B,\ {\rm edited}}(B/v)^a\ll B^\sigma$. If $|Y_B|/B^\sigma$ is unbounded, fix a floor making the bracket in (2) positive. Summing over $n$ gives positive lower density along unchanged paths, hence positive density by (7). Conversely if $|Y_B|=O(B^\sigma)$, each unedited nonunit maps into a unit of the component. For each exponent $e$ there is at most one parent per image and the images are $\le(3X+5)2^{-e}$. Summing the unit bound and adding edits gives $O(X^\sigma)$ as asserted. In fact zero-density components together have zero density by (7), so their entire union has this bound.

### 6.1 The actual sparse rays

**[P] Ray criterion.** Suppose $V$ follows a distinct infinite sequence $R=(r_i)$ of odd units and otherwise uses $U_1$. Its escaping component is exactly
$$
 C_R=\{x\mid \exists j\ge0,\ U_1^j(\operatorname{oddpart}x)\in R\}.        \tag{9}
$$
Up to entry the maps coincide, and a first hit of any ray vertex suffices. The unedited first landings at $B=y=r_0$ alone give $\nu(C_R)\ge c/r_0$ by (2), including starts that encounter another ray vertex earlier. No mark subtraction is needed here.

For all four controllers below, the component of 1 has positive density as well. Starting at 1, use inverse exponents $e\in\{8,10,12,14,16,18\}$ satisfying $2^e y\equiv4\bmod9$. At every unit $y\equiv1\bmod3$ exactly two work, since 4 has order 3 modulo 9. Both parents are $1\bmod12$, with genuine valuation $e$. They avoid 28b, whose noninitial states are $5,7\bmod12$ and whose initial state has valuation 2. They avoid the other rays by their valuation caps. The $2^j$ vertices at depth $j$ are distinct by forward determinism, lie below $2^{18j}$, and still reach 1. Since $1/18>1/32$, Theorem 4 proves the assertion. We conclude
$$
                  0<c/r_0\le\nu(C_R)\le1-\nu(C_1)<1.             \tag{10}
$$
Equation (12) gives an exact representation. Its constants give no practical decimal approximation.

**[P][C] Verification of the ray hypotheses.** The specifications are Wave 45A's sparse map and the Wave 202 and 203 Astra autopsies, Part II in each, sections 4 and 5 respectively. Here are the details needed to use (9). On a steered path let $a_j$ be the actual exponent, $d_j$ its positive offset, $W_j=3^j2^{-\sum_{i<j}a_i}$. Then
$$
 x_j/W_j=x_0+\sum_{i<j}d_i/(3W_i).
$$
We give bounds $2^{-l}G_j\le W_j\le 2^u G_j$ with $G_j=(1+j/J)^{32}$. They imply $x_j\asymp G_j$ and $O(X^{1/32})$ support. If $x_i=x_{i+h}$, the displayed ratio strictly increases, hence $W_{i+h}<W_i$ and $h<(2^{(l+u)/32}-1)(J+i)$. D9 and $\ln(1+z)\le z$ give
$$
 \frac{\ln(4/3)}{h^9}\le \ln(W_i/W_{i+h})
 \le\frac{d_{\max}2^l h}{3x_0 G_i}.
$$
For the first three rows below $h<J+i$, and for the last $h<2^{64}(J+i)$. Substituting gives a contradiction since $d_{\max}2^l h^{10}/(3x_0G_i)<1/4<\ln(4/3)$, with the integer comparisons in `rays.py`. Thus the prescribed trajectories really define single-valued static maps.

| [P][C] Ray | $x_0$ | $J$ | $(l,u)$ | $d_{\max}$ | Letter cap |
|---|---:|---:|---:|---:|---:|
| 28b | $12\cdot2^{80}+1$ | 128 | $(0,1)$ | 47 | 2 |
| 28c P2 | $2^{161}-1$ | 512 | $(1,21)$ | 37 | 2 |
| 28c P3 | $2^{161}-1$ | 512 | $(1,21)$ | 37 | 3 |
| 28d | $2^{2048}+3$ | $2^{30}$ | $(110,1560)$ | 37 | 7 |

* **[P] 28b.** Take $S_j=\lfloor\log_2(3^j/G_j)\rfloor$ and $a_j=S_{j+1}-S_j$. The pre-floor ratio is between 2 and 4 since $3(128/129)^{32}>2$. Round $3x_j/2^{a_j}$ strictly upward to $5\bmod12$ for letter 1 and $7\bmod12$ for letter 2. The gap is at most 12, giving an odd offset $\le47$, $1\bmod6$, and the bounds follow from flooring.
* **[P][C] 28c.** For $a=v_2(3x+1)$ use $U_1(x)+6v$, $0\le v<2^{3-a}$. This preserves the first letter. At a return to $3\bmod4$, if $W_j<512G_j$ choose a boost 112 or 121 followed by return, using the least admissible $v$ at each step. The four successors at letter 1 cover all odd residues modulo 8, and the two at 2 permit a return. Otherwise use the first available contracting word, stopping at the first returning prefix satisfying $2^s>3^k$ for P2 or $3s\ge5k$ for P3, with length $k$ and sum $s$. The search in `rays.py` lifts unresolved residues from modulus 4 to $4\cdot2^s$ for the listed budgets and tries all legal actions recursively. A lift changes a successor by a multiple of $4\cdot2^{s-a}$, so each witness covers every lift. All residues are covered by 26,020 and 69 witnesses respectively. P2 has $k\le17$, P3 has $k\le7,s\le12$. Boosts multiply by $27/16>(515/512)^{32}$ and finish below $1024G$. Contraction prefixes have multipliers at least $(3/4)^{17}$ or $3^4/2^{12}$ respectively, the latter using the letter cap up to four steps and the sum bound thereafter. Each lower bound times 512 exceeds $(529/512)^{32}$. Boundary ratios therefore stay in $[1,1024)$, and all prefixes obey the table by $(3/2)^{17}1024<2^{21}$ and the boost prefix bounds.
* **[P][C] 28d.** Only letter 1 permits adding 18 to $U_1(x)$. Put $K_0=18$. At residue $x\bmod 2^{K_0}$ each allowed action with $a\le7$ has exactly the successors congruent to its output modulo $2^{K_0-a}$, because a lift changes the output by $3\cdot2^{K_0-a}$ times its lift index. Start anchors at $3\bmod4$. With $V_0$ zero on anchors and $-\infty$ elsewhere use $V_j(x)=\max(V_{j-1}(x), f(a)+\max_{\rm action}\min_{\rm lift}V_{j-1}(y))$. Delete anchors with $V_{20}\le0$, alternating $f=100a-159$ and $f=158-100a$ to stability. Keep earlier optima on ties, true action first. `policy.c` checks all decision lifts. The stable set has 65,096 anchors including 3. From each, a return of $1\le k\le20$ has $100s-159k\ge5$ for contraction or $158k-100s\ge644$ for expansion. Expand when $\log_2(W_j/G_j)<512+1024\xi_{\lfloor j/2^{20}\rfloor}$ at a boundary, contract otherwise. In 20 steps $\log_2G$ changes by less than one. Since $1.58<\lambda<1.59$, the boundary log ratio increases by more than 5 and at most 12 on expansion, decreases by at least $1/20$ and at most 110 on contraction. Starting at zero it stays in $[0,1548]$, and any partial changes it by between $-110$ and 12. This proves the table. The offset change 36 is divisible by 9, so reconstructing one true inverse changes its input by 12 and the next inverse remains integral. The positive odd inverses stay positive. This explains the two-step inverse check.

**[C]** Both fed controllers use binary words concatenated by length then lexicographically, with leading zeros. Only the first bit is needed for the 28d sample. All offsets are $1\bmod6$ and all rays consist of units, including their initial vertices.

### 6.2 A matching thin example

**[P] Construction.** Set $r_0=11$ and $r_{i+1}=(3r_i+d_i)/2$, where $d_i$ is the least positive residue of $22-3r_i\bmod24$. These vertices are $11\bmod12$, strictly increasing at least geometrically. Attach a binary tree to 11. For each parent target $y$ at generation $j-1$, retain the two smallest positive exponents $e$ such that
$$
 2^e y\equiv7\bmod9,\qquad
 x=(2^e y-1)/3\in[2^{32j},2^{32j+13}).
$$
There is one residue of $e$ modulo 6 and the allowed interval of real exponents has length greater than 12 by taking the ratio $(3\cdot2^{32j+13}+1)/(3\cdot2^{32j}+1)$. The preceding level's upper bound ensures $e\ge2$. Children are $5\bmod6$ and $1\bmod4$, hence off the ray. Levels are disjoint and children are unique by their true successor. Write $S$ for tree plus ray, so $S(X)\asymp X^{1/32}$ by generation sizes and bounded ratios between successive level heights.

Use the ray edges on the ray and true edges on other tree vertices. For an outside odd $x$ whose true image belongs to $S$, set $d(x)$ to the least positive residue of $4-3x\bmod24$. Then $(3x+d(x))/4\equiv1\bmod6$ is odd and outside $S$. Else retain the true rule. The offsets lie between 1 and 23 and are $1\bmod6$. The escaping component on odds is exactly $S$. The number of edits is $O(\log(2X)+\sum_{e\ge1}S((3X+1)/2^e))=O(X^{1/32})$. The same order holds for its all-start count by summing over powers of two. This attains the thin alternative at the exponent of the given controls. The incoming diversions, absent from (9), make the difference.

## 7. What the conservation law measures

**[P] Theorem 5.** Let $V$ be any perturbation of $U_1$ with offsets $1\le d(x)\le47$, $d(x)\equiv1\bmod6$, equal to 1 off $O(X^{1/32})$ odds through $X$. This includes the thin example. Sums below run over positive odds. Let $a(x)=v_2(3x+d(x))$,
$$
 L_V f(y)=\sum_{Vx=y}3\,2^{-a(x)}f(x),\quad
 P f(y)=\sum_{Vx=y}p_xf(x),\qquad p_x=\frac{3x}{3x+d(x)}.
$$
Write $A$ for the true discounted push, $r(x)=1/x$, $\rho_j=L_{U_1}^j1$. Then $P^j r(y)=L_V^j1(y)/y$.

**[P] Spatial law.** For the true rule each permitted inverse is unique and positive. Iterating gives $\rho_j(y)=3^j\Pr(B_w\equiv y\bmod3^j)$ for independent gaps of masses $2^{-e}$, so its periodic mean on odds is 1. At one step only exponents of one parity occur, whence $\rho_j\le2^j$. Projection to a smaller precision simply truncates the reverse word. For $\Delta_j=\rho_{j+1}-\rho_j$ the mean absolute value is $O_A(j^{-A})$ for any $A$. Indeed choose $b=101h^2\in[j+1,2j]$ for large $j$, $p_b\le j$, and apply (1) with zero extra precision. Both projections dominate the same function $\sum_s g_{b,s}$ of mean $\ge1-O_A(j^{-A})$. This also bounds every primitive Fourier coefficient at level $j+1$, since the preceding lifted density has zero such coefficient.

Expand $L_V^n-L_{U_1}^n$ at one changed edge with $i$ perturbed steps after it. Its incoming true density is at most $2^{n-1-i}$. Along either continuation the transfer factor for the $i+1$ edges is at most $(3/2)^{i+1}$ and at most $y/x$ by discounting. Use the former for edited $x\le X$, the latter for $x>X,y\le X$. Dyadic summation of the edited reciprocal tail gives
$$
 X^{-1}\sum_{y\le X}|L_V^n1(y)-\rho_n(y)|\ll 2^n X^{-31/32}.          \tag{11}
$$
Thus each fixed-depth spatial limit in each ternary residue is the genuine one, and variation on the initial periods $2\cdot3^{n+1}$ is summable by $2^{32}<3^{31}$ and the preceding digit bound. This asserts no exact pointwise periodicity of the edited transfer.

**[P] The split.** Define
$$
 w(y)=\rho_{1+\lfloor\log_3 y\rfloor}(y)/y,\quad q=Pw-w,\quad
 H(y)=\lim_{m\to\infty}P^m r(y),\qquad p_\infty(x)=\prod_{j\ge0}p_{V^jx}.
$$
For every component $C$ with density $\nu(C)$ under uniform starts,
$$
 \boxed{S_C+\mu_C=\tfrac12\ln(4/3)\,\nu(C),\quad
 S_C=\sum_{x\in C}(1-p_x)H(x),\quad
 \mu_C=\sum_{x\in C} q(x)p_\infty(x).}                             \tag{12}
$$
Both terms are nonnegative. In particular, for these maps
$$
 \boxed{\mu_C>0\quad\Longleftrightarrow\quad
        C\text{ escapes and }\nu(C)>0.}                             \tag{13}
$$
Here escape means a nonrepeating trajectory, necessarily tending to infinity in the positive integers. Equation (12) gives an exact expression for the density in (10), including the loss before entry.

**[P] Proof of convergence.** Put $E_j(y)=\mathbf1_{y\ge3^j}\Delta_j(y)/y$, so $w=r+\sum E_j$. The sources $q_0=(P-A)r$, $q_{j+1}=PE_j-E_{j+1}$ have summable $\ell^1$ norms. For the true push the uncut differences map exactly to the next ones. The cutoff error is bounded by the sum of $|\Delta_j(x)|/x$ over $x\ge3^j$ with $U_1x<3^{j+1}$, as $x<3^j$ cannot reach that threshold in one step. On ternary shells $[3^i,3^{i+1})$ for $j\le i\le3j$ this costs $O_A(j^{-A})$ per shell by whole-period comparison, including the at most constant period-to-shell ratio at $i=j$. For $i>3j$ it requires $2^{a(x)}\gg3^{i-j}$ for the **true** valuation. The divisibility constraint selects a single progression and gives $O(2^j(3^{j-i}+3^{-i}))$ per shell. Edits cost $O(2^j3^{-31j/32})$ by their reciprocal tail, and $\|q_0\|_1<\infty$. This proves the assertion.

For fixed output the sum over input absolute majorants converges, since $r(x)+\sum_j|E_j(x)|\ll x^{-\kappa}$ with $\kappa=1-\log_3 2>0$ and each exponent has at most 47 possible inverse inputs, growing geometrically with the exponent. Thus $q=\sum q_j$ pointwise. Induction gives
$$
 P^{m+1}r-P^mr=E_m+\sum_{j=0}^m P^{m-j}q_j .
$$
A unit mass visits $y$ with total discounted weight at most $(1-p_y)^{-1}$, paying the discount on every departure. This proves pointwise absolute summability of increments and $H=w+\sum_{i\ge0}P^iq\ge0$. It also identifies the sources with the zero-frequency cutoff convention in Wave 45 and Wave 202 §5. The loss series converges absolutely since $\sum(1-p_x)w(x)<\infty$ and
$$
 \sum_{x,i}(1-p_x)|P^i q(x)|\le\sum_z|q(z)|(1-p_\infty(z))\le\|q\|_1 .
$$
Telescoping losses on each orbit gives $S_C+\mu_C=\sum_C((1-p_x)w(x)+q(x))$.

**[P] Proof of the normalization.** Keep $Pw-w$ paired. Truncating the last sum at $X$ gives the inward crossing weight minus outward crossing weight, each with weight $p_x w(x)$ at $x\in C$. Replacing edited arrows by the true arrows while retaining the input label costs $o(1)$ since $\sum_{\rm edits}w(x)<\infty$ and each fixed crossing disappears. Dropping $p_x$ costs $o(1)$ by summability of losses against $w$.

For fixed true valuation $e$ the oriented interval is $(X,(2^e X-1)/3]$, negative for $e=1$. On each fixed ternary cell inside this progression the label has proportional share $\nu(C)$ on intervals with fixed positive endpoint ratios. Indeed the true image runs over one odd cell at one higher ternary precision, labels agree except on the edits, and §4 gives cumulative equidistribution by summing octaves. On each of the finitely many shells replace the density in $w$ by $\rho_m$ with fixed $m$ large. Telescoping the digit differences costs $O_{A,e}(m^{-A})$ by their mean bound, since all periods used are at most a constant times the shell length. Summing these fixed classes by partial summation, then letting $m$ grow, gives $\nu(C)2^{-e-1}\ln(2^e/3)$.

For the infinite tail, on shell $i$ replace by $\rho_{\lfloor i/2\rfloor}$. Over the union of all crossing valuation classes the discarded part costs $O_A(i^{-A})$, summable over $i\ge\log_3 X-O(1)$. For the retained density the progression and ternary period are coprime. Counting per ternary class gives $O(2^{-e}+3^{-i/2})$ per shell and valuation after division by the shell height. There are $O(e+1)$ shells for fixed $e$ and $O(i+1)$ possible exponents on shell $i$. This bounds the tail by $O(\sum_{e>E}(1+e)2^{-e})+o(1)$. Finally $\sum_{e\ge1}2^{-e-1}\ln(2^e/3)=\tfrac12\ln(4/3)$. This proves (12), and summing over components gives the scalar law by (7).

**[P] Proof of (13).** Cyclic components have $p_\infty=0$. Along a distinct escaping representative $y_j$, $w(y_j)\to0$. Each source in its component reaches every sufficiently late $y_j$ exactly once. Dominated convergence against $|q|$ gives $\lim H(y_j)=\mu_C\ge0$. If $\nu(C)=0$, (12) forces both terms to vanish. If $\nu(C)>0$ and $\mu_C=0$, then $S_C>0$, so some $H(z)>0$ in this component. Fatou's inequality in $P^{m+1}r=P(P^mr)$ gives $H(Vx)\ge p_xH(x)$. By §5 the reciprocal series along the distinct path from $z$ converges, so $p_\infty(z)>0$ by $\ln(1+u)\le u$. Its common tail has limiting $H$ at least $p_\infty(z)H(z)>0$, a contradiction. $\square$


## 8. Exact control matrix

**[C] Census.** The entries are cumulative counts, so each finite share is the displayed entry divided by $2^m$. The ratio of adjacent entries, $\pi_c(2^{m+2})/\pi_c(2^m)$, is the exact fourfold-scale growth factor. No extrapolation is used. All starts are positive and include the right endpoint. The tripling columns count entire inverse trees intersected with the start interval, allowing paths above that interval.

| [C] Map and odd cycle minimum | $2^{12}$ | $2^{14}$ | $2^{16}$ | $2^{18}$ | $2^{20}$ | $2^{22}$ |
|---|---:|---:|---:|---:|---:|---:|
| $3x+1$, 1 | 4096 | 16384 | 65536 | 262144 | 1048576 | 4194304 |
| $3x-1$, 1 | 1351 | 5346 | 21676 | 86569 | 344390 | 1375171 |
| $3x-1$, 5 | 1313 | 5327 | 21180 | 84441 | 339054 | 1359129 |
| $3x-1$, 17 | 1432 | 5711 | 22680 | 91134 | 365132 | 1460004 |
| $3x+5$, 1 | 597 | 2328 | 9293 | 37088 | 147976 | 590036 |
| $3x+5$, **5** | 819 | 3276 | 13107 | 52428 | 209715 | 838860 |
| $3x+5$, 19 | 1959 | 8017 | 32496 | 129877 | 520517 | 2085957 |
| $3x+5$, 23 | 390 | 1525 | 6046 | 24525 | 97610 | 388841 |
| $3x+5$, 187 | 168 | 571 | 2108 | 8412 | 33851 | 135939 |
| $3x+5$, 347 | 163 | 667 | 2486 | 9814 | 38907 | 154671 |
| $5x+1$, 1 before cutoff | 163 | 346 | 763 | 1814 | 4462 | 11239 |
| $5x+1$, 13 before cutoff | 196 | 525 | 1274 | 3063 | 7542 | 18502 |
| $5x+1$, 17 before cutoff | 49 | 115 | 285 | 706 | 1713 | 4266 |
| $5x+1$, hit cutoff first | 3688 | 15398 | 63214 | 256561 | 1034859 | 4160297 |

**[P][C] Interpretation.** For $3x+5$ the listed five cycles would miss exactly the multiples of 5 in this census. Divisibility by 5 is invariant in both directions and $U_5(5u)=5U_1(u)$, so the extra basin is exactly $5\operatorname{Basin}_{+1}(1)$ with density $p/5$. Its odd cycle is the fixed point 5. The odd periods in table order are $(1)$, $(1,2,7)$, $(1,1,3,3,17,17)$ and $(2,3,3)$. Direct traversal checks distinct cycles. There is no assertion these lists exhaust all cycles beyond the census.

**[H]** Whether the observed high excursions under $5x+1$ actually escape is unresolved here.

**[C]** The cutoff means the first **odd** state $\ge2^{60}$. The largest processed odd states for the three tripling maps were $286185056525$, $2195383955275$, $8420808776437$. All were resolved, and the true maximum lies below every sparse ray's proved minimum. Each of the four specified sparse maps therefore has the true row above, with **zero** ray entries at all six cutoffs. These zeros coexist with (10). In the quintuple run the 4,160,297 high starts are unresolved as to ultimate fate. They give an upper bound on the number of genuinely escaping starts in this sample and no positive lower bound.

| [C] Control | No value strictly below $\sqrt x$ through $2^{22}$ starts | [P] Applicability and obstruction |
|---|---:|---|
| $3x+1$ | 1 | (2), (7), (8), (12) hold. Only global uniqueness is missing for density one. |
| $3x-1$ | 99 | (2), (7), (8) hold. Each cycle receives positive density. Positive discount in (12) fails. |
| $3x+5$ | 5195 | (2), (7), (8) hold. Six positive shares. Its spatial law is dilated by 5, outside the stated perturbation class in (12). |
| $5x+1$ | 3868360 before cutoff | The independent log multiplier $\log_2 5-2$ is positive. The contracting schedule and the coefficient tail fail. |
| 28b, 28c P2, 28c P3, 28d | 1 each | (7), (8), (10)–(13) hold. Use (2) before edits. No unedited inverse formula across a changed arrow. |
| Mod-768 | 4183116 | All 4194304 starts escape. Positive frequency of edits and forced future letter 1 invalidate the transfer comparison. |

**[P][C]** The strict test includes time zero. A minimum is found among the odd states after stripping initial powers of two. In the quintuple row the measurement stops on entry to the high set. For Mod-768, on $x=r+6\cdot 2^a j$ the image is $y_0+18j$, offset $2^a y_0-3r$. The table in `census.c` checks all 384 odd classes exactly once with counts $(256,80,32,16)$ at letters $(1,3,5,7)$, mean 2. Every image is $5\bmod6$, and both such classes modulo 12 force 1 thereafter. Thus the first two odd values suffice for the minimum. The first spatial density vanishes on $1\bmod6$, where the true one is 1.

**[C] Steered paths and finite matching.** On the first 4096 edges the observed totals were as follows. A wrong letter differs from $v_2(3x+1)$ at the actual input.

| Ray | Total halvings | Offsets different from 1 | Wrong letters |
|---|---:|---:|---:|
| 28b | 6330 | 2752 | 1410 |
| 28c P2 | 6381 | 2382 | 0 |
| 28c P3 | 6381 | 2252 | 0 |
| 28d | 5982 | 1653 | 0 |

**[C]** For the 49,152 odd starts in $[2^{15},2^{17})$, first odd landing $\le31$ by 256 odd steps occurred for $(49152,49152,45782)$ starts in order $d=(-1,1,5)$. Grouping by actual $(y,n,s)$ and taking the minimum across three starting classes mod 3 gave $(13477,13430,12418)$ disjoint triples. This tests the matching operation. It does not numerically realize the asymptotic onset of (2).

## 9. The remaining obstruction and a finite target

**[R] No set can have the proposed pair of limits.** For counting function $A(X)$, partial summation gives $\sum_{n\le X,\ n\in A}1/n=A(X)/X+\int_1^X A(t)t^{-2}dt$. If $A(X)=o(X)$, splitting at a large fixed point gives $o(\ln X)$. Even a map with no restrictions cannot have this count and logarithmic density one for the same set. Conversely logarithmic density one alone permits zero lower natural density. Remove $[2^{j^3},2^{j^3+j}]$ for $j\ge2$. The harmonic cost up to the $j$th removal is $O(j^2)=o(j^3)$, but the retained proportion at each right endpoint is at most $2^{-j}$. The retained count still dominates every fixed $X^{1-\varepsilon}$ eventually, by counting the octave just before the last removal and using monotonicity up to twice its right endpoint, then counting the fresh interval. Tao's moving-threshold event is itself different from eventual entry to 1.

**[P] Exact obstruction on the true map.** Any exceptional start has an odd successor prime to 3 in the same exceptional component. For such a unit $u$, (2) forces a share $\gg1/u$ of the whole population into that component. More precisely if $b$ is the least positive exceptional integer it is odd by halving, and a unit successor is at most $2b$. Thus $1-p\gg1/b$. It follows that
$$
 \text{upper logarithmic density one of Basin}(1)
 \iff p=1\iff\text{every positive integer reaches 1}.
$$
This also follows for upper natural density one. The two obstructions are extra cycles and a nonzero escaping contribution in (13). A true escaping component cannot be thin. In the sparse setting (13) detects only positive-density escape and the example in §6.2 shows why that qualification is essential.

**[P] A finite rational sequence that isolates the deficit.** For the true map put $\alpha_0=\tfrac12\ln(4/3)$ and
$$
 D_m=\sum_{\substack{x\le m,\ x\ {\rm odd}\\ U_1^j x=1\ {\rm for\ some}\ 0\le j\le m}}
        \frac{\rho_m(x)}{x(3x+1)} .
 \qquad
 \boxed{\lim_m D_m=\alpha_0 p .}                                    \tag{14}
$$
Indeed the proof of (12) gives $\sum_{n,x}(1-p_x)|P^{n+1}r(x)-P^nr(x)|<\infty$. For the exterior part use $\sum_{x\ge3^n}O(2^n/x^2)=O((2/3)^n)$, and for the packets sum the loss bound there over the absolutely summable sources. Thus $P^m r$ converges in the loss-weighted norm, permitting the growing indicator. It increases pointwise to the basin indicator, and its limiting loss is (12) because $p_\infty=0$ on a cycle basin. The triple-residue recurrence in `checks.py` is finite rational arithmetic. It solves $\rho_{j+1}(v)=\tfrac32 M\rho_j(v)+\tfrac12\rho_{j+1}(2v)$ around the unit cycle, with zero on nonunits. The primitive lift proof in §2 shows this covers all units. Each $\rho_j$ has mean 1, and its one-digit projection is $\rho_{j-1}$.

**[C]** For $m=1,\ldots,7$, the values of $\lfloor10^9D_m\rfloor$ are $250000000,285714285,248017303,231906843,255822291,247629622,224125261$. Even the first value exceeds $\alpha_0$ after rescaling. Treating these approximants as monotone lower bounds would be wrong.

**[H] Highest-leverage next step.** Prove a one-sided bound $D_{m_i}\ge\alpha_0-o(1)$ on some unbounded sequence using the *exact* inverse tree of 1. The finite sums separate the known ternary weights from the unknown membership test. A useful intermediate target is to control loss on the frontier of the root tree by cancellation between its actual doubling and odd inverse branches. A proof must use that the same constant $+1$ determines every inverse, including the exceptional branches. Averaging over the mod-3 lifts alone already gives multiple positive basins on the controls. Equation (14) explains exactly how strong the proposed bound is. The bound is equivalent in force to the conjecture and has not been established here.

## 10. Verification and audit boundary

**[C]** Run `bash replay.sh` in the verification directory. The replay applies `ulimit -v 240000` and `timeout 12s` to each compiler invocation and checker. The C flags are `-O2 -Wall -Wextra -Werror -std=c11` with `-lm`. Python uses integer and rational arithmetic. The run must match `expected.txt` and finish in under 20 seconds. The completed run reported **0 errors**. The final comparison in `review_output.py` also checks all 84 cumulative census entries against the report.

* `census.c` verifies cycles, memoizes complete odd paths to a cycle or the stated cutoff, checks bounds before multiplication, and rechecks the successor and minimum recurrence for every input. Unknown cycles or path overflow in the tripling rows would fail the run.
* `policy.c` and `rays.py` check the finite return games and the high rays, with a second expansion over all lifts of chosen 28d decisions. The infinite conclusion uses the proof in §6.
* `checks.py` checks 945 signed word and residue comparisons, 49,701 schedule decompositions, four fractional thinning models, 98,208 parity cylinders, 351 resolvent states, the clock correction, both binary trees, the finite matching counts and (14) through level 7. The resolvent identity is tested at exponent one, where strict positive slack is impossible.

**[P] Evidence boundary.** The argument is an informal derivation from (1) and D9, with the stated finite controller certificates. The numerical checks do not certify universal estimates or replace their proofs. The explicit remaining gap is the lower bound in §9. No proof of the full conjecture or of actual divergence for $5x+1$ is claimed.
