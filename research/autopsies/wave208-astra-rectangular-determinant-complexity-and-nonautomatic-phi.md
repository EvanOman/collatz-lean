# Wave 208-Astra — Unconditional Circuit Complexity $m(K), m(x_0; X) \gg \log X (\log X / \log\log X)^{1/7}$ via Rectangular-Matrix Determinant Spaces (`Test 532`) & Unconditional Superlinear Factor Complexity / Exclusion of All $k$-Automatic, Sturmian, and Morphic Parity Words for Divergent Trajectories (`Test 533`)

> **Wave Status:** **`[P][C][R]` Major Unconditional Breakthroughs (Candidate Dossier #219 — Elimination Filter Tests 532–533)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11/Python & markdown synthesis per `docs/METHODOLOGY.md`; top Stage-2 / selective Lean candidate)
> **Independent Replay Audit:** `208-Astra-A` (`7.87 s`, `0` errors; `33,554,430` binary words through $K=24$) + `208-Astra-B` (`6.17 s`, `0` errors; six structured words through length `256` & full affine/polynomial/sparse control matrix) under `ulimit -v 240000` and `timeout 12s`.

---

## Part I — Wave 208-Astra-A (`Test 532`): Rectangular-Matrix Determinant Spaces, Polynomial Scale Bound ($N^8 \Rightarrow 1/8$), Tightened Hereditary Binary-Cycle Tree Bounds ($H^{3-p_0}$), and Exhaustive 33.5M Binary-Word Census

# Wave 208-Astra-A · Circuit complexity from determinants on rectangular matrices

## Result and scope

**[P]** Let $K$ count the odd vertices in one least period of a positive nontrivial $3x+1$ cycle. Write $2^{a_i}x_{i+1}=3x_i+1$, $S=\sum a_i$, $m=\#\{a_i>1\}$, $h=m_3=\#\{a_i\ge3\}$ and $A=\max a_i$. Indices are cyclic. All logarithms without a base are natural. Put
$$
 F(K)=\log K\left(\frac{\log K}{\log\log K}\right)^{1/8}.
$$
For sufficiently large $K$,
$$
 \boxed{m\gg F(K).} \tag{1}
$$
In particular every fixed exponent $1+\delta$ with $0<\delta<1/8$ is available. Here and below, all asymptotic claims concern hypothetical cycles. There is no assertion that such a cycle exists, and no computed onset for (1).

The stronger statement concerns the **shortcut word**, the circular concatenation of $10^{a_i-1}$. For every fixed $0\le\eta<1$, any partition into pieces each having *some* period at most $K^\eta$ needs $\gg_\eta F(K)$ pieces. A period $b$ means equality at distance $b$ whenever both positions are in the piece. It need not divide the piece length. Different pieces may use different words and periods. For $b_i={\bf1}_{a_i=1}$ this implies, simultaneously for $1\le j\le K^\eta$,
$$
 \boxed{h+\#\{i:b_i\ne b_{i+j}\}\gg_\eta F(K).}                 \tag{2}
$$
Thus a binary cycle would require many alternations even if arbitrary short periods were permitted. **[H]** I do not establish $h>0$ or $h\to\infty$. Section 5 gives quantitative lower bounds on $h$ in terms of several observable features and improves the dependence on $h$ in the hereditary tree bounds.

**What changes in the proof.** Wave 205-Astra-B §5.2 used exponentially many height intervals in the dimension. Here a gap between consecutive lattice minima still singles out one exceptional maximal minor. In the full polynomial ring on $\binom np$ independent symbols the share of that symbol can be exponentially small. On actual $n$ by $p$ matrices a positive proportion of a suitable basis contains $\gg d/n^2$ copies of the chosen minor at degree $d$. A trace calculation controls the fluctuation of the remaining weights. The nonvanishing step takes place on ordinary projective lines. This gives a polynomial count of separated scales. The exponential losses left in the proof affect only the starting height.

**Proof inputs.** All new arguments are given below. The two imported unconditional results used for (1) are the two-logarithm lower bound stated in §1 and the binary case of [Evertse–Ferretti, Proposition 12.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=40), stated in §3.5. In particular we do not assume a strengthened quantitative Subspace Theorem. [Weaver's periodic-dictionary paper](https://rstation.ai/problems/collatz/papers/15/v2) and Wave 205 give the earlier $\log K\log\log K$ comparison. The proof here is a mathematical argument, without a formal verification or a priority claim.

## 1. From cycles to sparse integer relations

**[P]** The shortcut map $T$ sends even $x$ to $x/2$ and odd $x$ to $(3x+1)/2$. Inserting the removed even steps recovers the original map. Every positive cycle meets an odd vertex. The allowed odd cycle is $(1)$, and a repetition in the shortcut word's **states** before the end gives a shorter odd return. A prescribed word of $J$ shortcut steps with $u$ ones acts as
$$
 2^J T^J x=3^u x+Q,\qquad
 Q=\sum_{i:\,\text{bit }i=1}2^i3^{\#\text{ones after }i}.
$$
This follows by appending one bit. With $M=\min x_i$ and $D=2^S-3^K$ it gives $D x_0=Q$ on a lap. Multiplying the odd equations gives
$$
 0<\Lambda=S\log2-K\log3=\sum_i\log(1+1/(3x_i))<K/(3M),\qquad S\le2K.
$$
The repository's Wave 41 theorem `distToInt_mul_log2_three_ge_pow_nine` gives $\Lambda\ge\log(4/3)K^{-9}$ by taking the integer $S$. Even $\Lambda\gg K^{-C}$ for some fixed $C$ suffices, as follows from [the two fixed bases case of Matveev's theorem](https://pub.math.leidenuniv.nl/~evertsejh/linearforms.pdf). Thus $\log M=O(\log K)$.

For completeness, $\Lambda=o(1)$ as $K\to\infty$. On all positive periodic shortcut states $T$ is a permutation. Among inputs in $[2^j,2^{j+1})$ the first $j$ bits distinguish the inputs, since equal parities decrease the binary order of the difference by one at each step. With $u\le3j/5$ ones the endpoint is at most $(2+j)3^{3j/5}$ by the displayed expansion, bounding their number by injectivity. The remaining words number at most $(5/2)^j(3/2)^{-3j/5}$ by weighting with $(3/2)^u$. Both exponential bases are below 2 by fifth powers. Hence reciprocals over all periodic states sum to a finite number. Disjoint cycles then have reciprocal mass tending to zero, proving the assertion. Consequently $S=\lceil K\log_2 3\rceil$ eventually.

### 1.1 Extracting a relation from a short description

Start at $M$. Set $\beta=(1+\eta)/2$ and take disjoint intervals $[t,4t)$ for powers $t=4^j$ with $K^\beta\le t\le K/4$. Write $L=3t$, $y=T^t M$, $Y=T^{4t}M$ and let $u$ be the number of ones in the interval. Since $T(x)+1\le(3/2)(x+1)$, we have $\log_2 y\le L/4$ for large $K$.

Call a scale cheap if the interval is a concatenation of at most $r$ **exact powers** of nonempty shortcut templates of length at most $K^\eta$. Assume $1\le r\le\log K$ and take a cheap scale. For a template of length $b$ and weight $v$, put $c=Q/(3^v-2^b)$. The denominator is nonzero. Its reduced numerator and denominator have magnitude at most $6^b$ by the word expansion. The shifted state $x+c$ is multiplied by $3^v/2^b$ on each copy. At relative time $i$ put $W_i=2^i3^{u-u_i}$ with $u_i$ the prefix weight. The relation is
$$
 3^u y+\sum_{[a,b')\ \mathrm{pieces}} c_{a}(W_a-W_{b'})-2^L Y=0. \tag{3}
$$
The letter $b'$ here denotes an endpoint. Clear the nonzero denominators by one common product. Keep the terms separate, omit zeros and attach their indicated times, including 0 and $L$ for the endpoints. Every coefficient apart from the factors $y,Y$ now has log magnitude $O(r K^\eta)$.

Split this finite list into inclusion-minimal zero sums by successively removing one. Their closed time spans cover $[0,L]$. Indeed, in the interior of a piece the sum of all terms to the left, before clearing, is $W_a(T^a y+c_a)$. A zero would mean the state returned after one copy of the template, strictly before a lap. Thus at least one component straddles every cut in a piece interior. Closedness gives coverage at the boundaries as well.

Select the component of the initial term if its span is at least $L/2$. Otherwise the other components cover at least $L/2$ in total length, so one has span at least $L/(4r+4)$, by coverage. Write $T_0$ for its span. Divide its terms by the common $2^{\min i}3^{u-u_{\max i}}$ and put one latest term on the other side, choosing the final $Y$ term if present. The remaining $n\le2r+1$ terms give
$$
 z_i=c_i2^{a'_i}3^{b'_i},\quad
 0\le a'_i,b'_i\le T_0,\quad a'_1=0,\quad
 2^{T_0}\mid\sum_{i=1}^n z_i,\quad
 R:=T_0\log2-\sum_i\log|c_i|\ge c_* T_0 .                     \tag{4}
$$
Here $c_i$ are nonzero signed integers, index 1 is an earliest term, and no nonempty subsum of the $z_i$ vanishes. Indeed the prefix weight changes by at most the elapsed time. The total coefficient cost is $O(r^2 K^\eta)=o(T_0)$ plus at most $\log y$ if the initial term occurs, then at most $T_0(\log2)/2$. One may take $c_*=(\log2)/3$. A single term with $a'_1=0$ cannot satisfy (4). Thus $n\ge2$. This reduction works even when some intermediate signed terms cancel exactly.

## 2. A polynomial bound for separated scales

**[P] Lemma.** Fix $c_*>0$ and $\gamma>0$. Suppose that $N\to\infty$ and $N^8\log N\le c_0\log K$, for a sufficiently small constant $c_0$. Among relations (4) with $2\le n\le N$ and $K^\gamma\le T_0\le K$, one cannot choose $B=\lceil C_0 N^8\rceil$ spans in increasing order, successive ratios at least $N^{40}$. Here $C_0$ is sufficiently large depending only on $c_*$, then $c_0$ can depend on $\gamma,C_0,c_*$. The forms, dimensions and all weights below can vary from span to span.

### 2.1 The integer lattice

Suppress the span index and write $T_0=T'$ in (4). Use coordinate rows at infinity and 3, and at 2 replace row 1 by the sum of all rows. Denote the three row matrices by $L_v$. Use the following local log bounds on a column, in the convention $|p|_p=p^{-1}$,
$$
 \alpha_i=\log|z_i|,\qquad
 \rho_i=-b'_i\log3,\qquad
 \sigma_1=-T'\log2,\quad\sigma_i=-a'_i\log2\quad(i>1).
$$
Their total is $-R$. Explicitly the lattice is
$$
 \mathcal L=\{w\in\mathbb Z^n: 3^{b'_i}\mid w_i\ (1\le i\le n),\quad
 2^{a'_i}\mid w_i\ (i>1),\quad 2^{T'}\mid\sum w_i\}.
$$
The integer columns satisfying the two finite bounds form a full lattice of index $\exp(-\sum_i(\rho_i+\sigma_i))$ by unimodularity and the Chinese remainder theorem. In the real norm $\max_i |x_i|e^{-\alpha_i}$ its scaled determinant is $e^R$. The column $z$ belongs and has norm 1.

Let $e^{u_1}\le\cdots\le e^{u_n}$ be the successive minima for this norm. Then
$$
 R-\log(n!)\le\sum_i u_i\le R+n\log2,\qquad |u_i|\ll T'.       \tag{5}
$$
The first bound follows by expanding a determinant of independent minimizing columns. For the upper bound count lattice points in the scaled cube of radius $H$ as $H\to\infty$. Its count is asymptotic to $(2H)^n e^{-R}$ by tiling with a bounded fundamental parallelepiped. In a residue class modulo $2^j$ times the lattice, divide differences by $2^j$. Their span has dimension at most $r_j=\#\{i:e^{u_i}\le2H/2^j\}$. Modulo twice the lattice they therefore give at most $2^{r_j}$ classes, by the rank of the lattice intersected with that span. Multiplying the branching bounds over $j\ge0$ gives at most $\prod_i(4H/e^{u_i})$ for large $H$. The individual bounds follow from integrality and the available columns $6^{T'}e_i$.

As $u_1\le0$ and $u_n\ge R/(2n)$ for large $K$, a gap across part of $[R/(4n),R/(2n)]$ gives some $1\le k<n$ with
$$
 u_k\le R/(2n),\quad u_{k+1}>0,\quad g=u_{k+1}-u_k\ge R/(4n^2).
$$
Let $U$ be the span of the first $k$ independent minimizing columns. It contains $z$, since otherwise there are $k+1$ independent columns of norm less than $e^{u_{k+1}}$.

### 2.2 Why this plane has large ordinary height

Let $H(U)$ be the maximum of the absolute primitive integer Plücker coordinates, obtained by dividing all maximal minors of a basis by their gcd. Then
$$
 \log H(U)\ge R/2-\log(n\,k!).                                \tag{6}
$$
On $U$ there are $k-1$ coordinate rows other than row 1 which form a basis both with row 1 and with the sum row. To see this, take a coordinate basis containing row 1. Join each nonbasis row, including the extra sum row, to each basis element in its support. The sum row is connected to row 1, since otherwise projection of the identity “sum equals sum of coordinates” onto the component of row 1 gives a nonempty zero subsum at $z$. A shortest path is of the form $f_0,e_1,f_1,\ldots,e_l,f_l,s$, with $f_0$ row 1, $s$ the sum. Keep the basis elements off the path and adjoin the $e_j$. Either $f_0$ or $s$ completes a basis, by the two triangular determinants along this chordless path. This includes $l=0$.

Evaluate on the minimizing columns. Let $a$ be the ordinary determinant for these rows with row 1, $b$ that with the sum row. Both are nonzero integers. The reduced numerator of $b/a$ is at most $nH(U)$ in absolute value, by expansion. Thus
$$
 (nH(U))^{-1}\le |a||a|_3|b|_2\le k!\exp(ku_k-R).
$$
The lower bound uses $|a||a|_3|a|_2\ge1$. For the upper bound the chosen rows include the entire saving $T'\log2$, and the coefficient costs of this subset are at most those of all rows. This proves (6).

### 2.3 Simultaneous bounds on columns

There are independent lattice columns $h_j$ spanning the same initial flags as the minimizing columns, and a permutation of the real rows, such that in that row order
$$
 |(h_j)_i|\le e^{\alpha_i+O(n)}\min(e^{u_i},e^{u_j}).           \tag{7}
$$
The bound refers to the original, unscaled columns. Here and subsequently the real row labels and their $\alpha$'s are permuted together. In the scaled coordinates perform elimination on the minimizing columns in order, pivoting on a largest remaining entry of the current column. The real residuals $v_j$ vanish in earlier pivot rows and have sup norm at most $2^n e^{u_j}$, since each elimination at most doubles the norm. Replace column $j$ by itself minus integer multiples of earlier original columns, from $j-1$ down to 1, rounding its coefficients in the residual basis so that it becomes $v_j+\sum_{i<j}\theta_i v_i$ with $|\theta_i|\le1/2$. This proves (7) and keeps the finite bounds.

Put $p=n-k$. Evaluate maximal minors on $p$ columns formed from the $h_j$ with integer multipliers of modulus at most $H$. In the real estimate each row costs $\alpha_i+u_i+O(n+\log H)$ in log magnitude. If the first column uses only $h_1,\ldots,h_k$, the minor on the **last $p$ rows** saves an additional $g$, since that column is capped at $u_k$ in every such row. At the finite places, after the corresponding $L_v$, every minor costs at most the sum of its row weights with no error. These bounds apply to all columns in multilinear expansions as well.

## 3. The auxiliary polynomial

### 3.1 The space of products of minors

For a variable $n$ by $p$ matrix $X$, let $V_d$ be the rational span of products of $d$ maximal minors, and $f(d)=\dim V_d$. The same space results after any invertible rational row change, by determinant expansion. Every element transforms under a column change $C$ by the factor $\det(C)^d$.

**[P] A basis with many copies of one specified minor.** For every large integer $D_1\ge100n^2$ there exist $D_1\le d\le2D_1$ and $s\gg d/n^2$ such that $f(d-s)\ge f(d)/2$. Indeed restrict to the chart $[I_p;Y]$. This is injective by column covariance on the dense open set where the first minor is nonzero. The minors there are all minors of $Y$ up to sign, including 1. With $b=p(n-p)$ and $l=\min(p,n-p)$,
$$
 (1+\lfloor D_1/(n-1)\rfloor)^b\le f(D_1)
 \le f(2D_1)\le {2D_1 l+b\choose b}.
$$
For the lower bound use the lexicographic order on entries in row-major order. The diagonal is the leading product of every minor. On each northwest to southeast diagonal of $Y$, take the entries with exponent at least $j$ as a single diagonal product, for each positive layer $j$. There are $n-1$ diagonals and at most $\lfloor D_1/(n-1)\rfloor$ layers per diagonal. Thus every monomial in the indicated box occurs as a different leading monomial, padding with 1. Since $b\ge nl/2$, the binomial upper bound is at most $32^b$ times the lower bound, by $\binom ab\le(ea/b)^b$. Subdivide $[D_1,2D_1]$ into $6b$ nearly equal integer intervals. At least one endpoint ratio is at most 2. Take $d$ to be that interval’s right endpoint and $s$ its length. Multiplication by the specified minor to power $s$ injects $V_{d-s}$ into $V_d$. Extend its products from a basis to a basis of products. At least half this basis now contains $s$ distinguished factors.

**[P] Row variance.** For any product basis in its own row coordinates, select a uniform basis member and let $t_i$ count occurrences of row $i$. For any real weights $w_i$,
$$
 {\bf E}t_i=pd/n,\qquad
 {\rm Var}\left(\sum w_i t_i\right)=
 \frac{p(n-p)d(n+d)}{n(n^2-1)}\sum_i(w_i-\bar w)^2.             \tag{8}
$$
Define $D_{ij}=\sum_a X_{ia}\partial_{ja}$ and $E_{ab}=\sum_i X_{ia}\partial_{ib}$. Row replacements preserve $V_d$ by multilinearity. Column covariance gives $E_{ab}=d\,{\bf1}_{a=b}$ there. The $D_{ii}$ act diagonally with entries $t_i$. The joint multiplicities are invariant under row permutations by conjugation, and $\sum t_i=pd$. For normalized trace $\tau$ and $i\ne j$,
$$
 b_0=\tau(D_{ij}D_{ji})=\tau(D_{ii}[D_{ij},D_{ji}])
 ={\bf E}(t_i^2-t_it_j).
$$
Use cyclicity and $[D_{ii},D_{ij}]=D_{ij}$. For example, the commutator in the trace equals $D_{ii}-D_{jj}$. The fixed sum gives variance $b_0\sum(w_i-\bar w)^2$. Expanding derivatives gives
$$
 \sum_{ij}D_{ij}D_{ji}=\sum_{ab}E_{ab}E_{ba}+(n-p)\sum_iD_{ii}
$$
since the second-order parts coincide. Taking traces yields $(pd)^2/n+(n^2-1)b_0=pd^2+(n-p)pd$, proving (8). In particular the standard deviation is $O(dT')$ for $d\ge n$ and $|w_i|\ll T'$.

### 3.2 Imposing the three sets of local conditions

Suppose the $B$ relations in the lemma exist. Subscript their data by $j=1,\ldots,B$, with span $T_j$. Put $W=K^2$ and choose $d_j,s_j$ by §3.1 with $D_1=\lceil W/T_j\rceil$, so $W\le d_jT_j\le3W$. In $\bigotimes_j V_{d_j}$ take three product bases, in the local rows at each place, using the distinguished construction at infinity. Write $\mathcal D=\prod_j f_j(d_j)$ for the common dimension. A basis element has weight equal to the sum of all its row weights with multiplicities. Use $\rho,\sigma$ at the primes and $\alpha_i+u_i$ at infinity, before any special saving. Let $\mu_v$ be the three means. Equations (5) and (8) give
$$
 \sum_v\mu_v\le\sum_j (p_j d_j/n_j)n_j\log2,\qquad
 {\rm Var}_v\ll BW^2 .
$$
The variances add because this is a tensor basis. At infinity call a block marked when its product contains at least $s_j$ distinguished factors. The expected number is at least $B/2$, with variance at most $B/4$. Each marked block saves at least $c_1 W/N^4$ by the gap and §3.1, for an absolute $c_1>0$ depending only on $c_*$.

Retain at each place the products of weight at most $\mu_v+\theta BW/N^4$, with $\theta=c_1/100$, and at infinity require also at least $B/4$ marks. By the second-moment bound the discarded fraction is $O(N^8/(\theta^2 B))+O(1/B)$, below $1/10$ by the choice of $C_0$. No common pattern of row weights is required.

There is a nonzero integer polynomial $P$ with an **integer expansion in each retained basis** such that all three coefficient lists have log sup norm
$$
 O\left(N^2\log(2K)\sum_j d_j\right).                            \tag{9}
$$
Here are details to avoid a cost exponential in the number of monomials. Equate the three expansions using two polynomial identities. There are at least $2.7\mathcal D$ unknowns and rank at most $2\mathcal D$. Keep independent rows of the ordinary coefficient equations. The log of their largest absolute entry is $O(N^2\sum d_j)$ by expanding determinants of linear forms. Also $\log\mathcal D\le\sum_j n_j p_j\log(d_j+1)$, since each matrix entry has degree at most $d_j$. For $U_0$ unknowns, $V_0$ independent rows and maximum entry $H_0\ge1$, the box $\{0,\ldots,J\}^{U_0}$ has at most $(3U_0H_0J)^{V_0}$ images. Take $J=(3U_0H_0)^4$ and subtract two distinct inputs with the same image. This gives (9). Linear independence within each list makes the common polynomial nonzero.

### 3.3 High order of vanishing

Independently in each block substitute one column $v_j+Z_j w_j$ and $p_j-1$ other columns. At first take $v_j$ an integer combination of the first $k_j$ columns from (7), and all remaining vectors arbitrary integer combinations of the full list, with multipliers in $[0,2d_j]$. For
$$
 \sum_j i_j/d_j\le 2B\epsilon,\qquad \epsilon=c_2/N^4,          \tag{10}
$$
the coefficient of $\prod Z_j^{i_j}$ is zero if $c_2>0$ is sufficiently small.

Indeed each determinant is linear in the varied column. A coefficient of degree $i_j$ can lose at most $i_j$ distinguished savings of size $g_j\ll T_j$ in that block. At each finite place its log norm is at most the retained threshold by integrality and the ultrametric inequality. At infinity add the errors from (7), expanding the determinants, choosing the varied factors, (9), and summing at most $\mathcal D$ products. Together with the sum of the means these cost $O(N^2\log(2K)\sum d_j)=o(BW/N^4)$ since $T_j\ge K^\gamma$. Thus the sum of the three log norms of any nonzero coefficient is at most
$$
 (3\theta-c_1/4+O(c_2)+o(1))BW/N^4<0 .
$$
This contradicts $|a||a|_2|a|_3\ge1$ for nonzero integers $a$. Each coefficient is itself a polynomial of degree at most $d_j$ in each individual multiplier in block $j$. Interpolation one variable at a time makes the vanishing valid for all rational columns with $v_j\in U_j$. No restriction on the heights of these rational columns remains.

### 3.4 Finding high rational points on binary lines

Choose integer invertible matrices $B_j'$ of size $n_j$ such that every $p_j$-column subset is transverse to $U_j$ and $P$ is nonzero on **every** joint selection of such subsets. This is possible with entries of log size $O(BN+\log K)$. In fact multiply the determinant conditions, the transversality determinants and the $\le2^{BN}$ evaluations of $P$ as polynomials in independent matrix entries. Each is a nonzero polynomial since the selected columns are free variables and $P$ is nonzero on matrices. The log of the total degree is $O(BN+\log K)$. Interpolate on integers from 0 to the total degree.

For one block let $A_I=\det[U,B'_I]$, using any fixed basis of $U$ and $p$ selected columns. The vector of $A_I$ is the vector of signed complementary Plücker coordinates acted on by the matrix of minors of $B'$, up to transpose and signs. Its projective log height is at least $\log H(U)-O(n^2(BN+\log K+\log n))$. Indeed the inverse substitution uses minors of the integer adjugate of $B'$ up to a common scalar. Expanding these minors bounds the log height increase by the stated error. Here projective height is the sup norm after primitive integer normalization. By (6) this log height is $\gg T_j$.

The graph on $p$-subsets joined by one exchange is connected. On a spanning tree the product of the rational heights of the adjacent ratios is at least the projective height of the vector. Orient edges away from a root, multiply all reduced denominators together and multiply this common scalar by the ratios along each root path. This gives integer representatives bounded by that product. Thus some adjacent ratio has log height $\gg T_j/2^{n_j}$.

For that pair keep the $p_j-1$ shared columns and vary the remaining one as $X_j b_j+Y_j c_j$ between the two choices. The transversality determinant vanishes at a rational binary point of log height $\gg T_j/2^{n_j}$ by the ratio just obtained. The joint restriction $P_*$ remains nonzero, by the frame choice, and is homogeneous of degree $d_j$ in each pair. At the chosen point the varied column equals an element of $U_j$ plus a combination of the shared columns. Subtract that constant combination before taking a directional expansion. Every maximal minor is unchanged, even with the direction present. Section 3.3 now implies that **all** partial derivatives of $P_*$ of weighted order (10) vanish there, since the directional coefficients vanish identically in the two direction parameters per block.

### 3.5 The binary nonvanishing input and parameter check

We use the following precise case of [Evertse–Ferretti, Proposition 12.1, equations (12.3)–(12.6)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf). For a nonzero multihomogeneous polynomial on $B\ge2$ pairs of variables, degrees $d_j$, and rational projective points $P_j$ on those binary lines, assume $0<\epsilon\le1$ and
$$
 \frac{d_j}{d_{j+1}}\ge 2B^2/\epsilon,\qquad
 d_j\log H_2(P_j)\ge(3B^2/\epsilon)^B
 \left(\sum_l d_l+\log H_2(P_*)\right).                        \tag{11}
$$
Then some partial derivative of weighted order at most $2B\epsilon$ is nonzero at the tuple. Here $H_2$ is Euclidean height on primitive integer representatives or the coefficient vector. In the proposition take ambient dimension 2, each hyperplane the line spanned by a representative, and the required grid of its multiples. Separate homogeneity of each derivative removes the nonzero scalar choices.

The degree ratios are at least $N^{40}/3$. For the second condition the left side is $\gg W/2^N$. By (9) and the frame bound, $\sum d_l+\log H_2(P_*)\ll (2BN\log K)^{O(1)} BW/K^\gamma$. Indeed the ordinary coefficient 1-norm of each substituted minor has logarithm $O(N(BN+\log K+\log N))$, and there are at most $\mathcal D$ products. Finally
$$
 B\log(3B^2/\epsilon)+N\log 2+O(\log(BN\log K))<(\gamma/2)\log K
$$
by first fixing $C_0,c_2$, then taking $c_0$ small. This proves (11), contradicting §3.4. The separated-scale lemma follows. The use of dimension 2 in (11) concerns only the final nonvanishing theorem.

## 4. Counting scales and interpreting the bound

**[P]** Take $r=\lfloor c(\log K/\log\log K)^{1/8}\rfloor$, $N=2r+1$ and $\gamma=\beta/2$. There are $\gg_\eta\log K$ allowed scales. If a scale is cheap, §1.1 gives a span between $3t/(4r+4)$ and $3t$. Greedily taking every next cheap index at least $\lceil 45\log_4 N\rceil$ indices farther gives the separation of §2. There are therefore $O(C_0 N^8\log N)$ cheap scales. For small enough $c=c(\eta)>0$ this is less than half the scales, and the hypothesis involving $c_0$ holds.

Any restriction of a period-$b$ word to a subinterval is again periodic with that period. It splits into whole copies of a rotated template and one leftover, itself a single copy of a shorter template. Thus a partition with $J$ cyclic pieces induces at most $2(J+2\,\#\mathrm{scales}+1)$ exact powers in total on the disjoint intervals. Every expensive interval needs more than $r$. This proves $J\gg_\eta F(K)$. Taking constant runs gives $J=2m$ and (1). The same proof holds starting at any polynomially bounded shortcut state.

For (2), cut the odd word after each $i$ with $b_i\ne b_{i+j}$. Isolate each of the $h$ large letters. On each remaining segment the binary valuation word has period $j$ wherever both indices lie inside it. Its shortcut expansion has period at most $2j$ or is shorter. Each isolated large letter gives at most two constant pieces. Apply the result with exponent $(1+\eta)/2$ to absorb the factor 2. In fact the sum of the number of mismatches and $3h+1$ bounds the resulting piece count. Taking $j=1$ and $h=0$ gives the alternation assertion.

**[R] Why changing the schedule alone was insufficient.** The old unnormalized product on a block paid roughly $y2^{-L}$ for a start $y$. Uniformly from $M$ the growth estimate only guarantees a fixed saving for $L$ comparable to or larger than the elapsed time. For that guarantee disjoint windows have geometrically increasing starting times. With shorter sliding windows, starts deep in a high excursion may fail the size test, and overlapping windows charge the same run repeatedly. A cover by subspaces also needs a bound on how many points lie in each subspace. A subspace can express an ordinary proportionality between consecutive terms. The argument above keeps geometric scales and replaces the exponential dimension cost. It does not establish optimality of $1/8$ or a general barrier for all uses of subspaces.

## 5. Large valuations, additive energy and the binary case

### 5.1 Exact tradeoffs

**[P]** Write $E=S-K-m$. Then
$$
 E=\sum_{a_i\ge3}(a_i-2),\qquad h\le E\le (A-2)h,\qquad
 2+\lceil E/h\rceil\le A\le 3+E-h\quad(h>0).                  \tag{12}
$$
The endpoints are attained at word level by distributing the $E$ units as evenly as possible or by leaving one unit in every bin but one. These are sharp constraints from the counts, without an integrality assertion. In particular $h=0$ precisely when $m=S-K$. In that case there are $2K-S$ letters 1 and $S-K$ letters 2. For $m=o(K)$, $E\sim(\log_2 3-1)K$ and $h\ge1$, with $A\ge2+E/h$. In the binary case $m=(\log_2 3-1)K+O(1)$ by §1. The maximum odd vertex $X$ satisfies $3X+1\ge 2^A M$.

**[P] Local test for $h$.** For any set of $n$ cycle vertices in a half-open interval of length $L$ and any $j\ge1$ with $2\cdot3^j\ge L$,
$$
 n\le 2^j+jh,\qquad h\ge (n-2^j)_+/j .                         \tag{13}
$$
Indeed at most $jh$ endpoints have a large letter in their preceding $j$ steps. Each remaining binary history determines one residue modulo $3^j$ by the affine identity. All points are odd, giving the extra factor 2 in spacing. Consequently, putting $\sigma=\log_3 2$ and summing over $[2^i M,2^{i+1}M)$ gives
$$
 M\Lambda\ll M^\sigma+h\log(2M).
$$
Use $\log(1+1/(3x))\le1/(3x)$ and both convergent geometric series. This gives a further positive lower bound when $M\Lambda$ dominates $M^\sigma$. It does not force that regime.

### 5.2 An improvement for many missing edges

**[P]** Let $C$ be a primitive cycle of $3x+d$ with $d$ odd and $3\nmid d$. This includes a positive rational $3x+1$ cycle after clearing its common reduced denominator. Here the missing outgoing edges in the binary graph on the whole cycle number exactly $h$, because each vertex has a unique valuation and its actual successor lies on the cycle. For $B\subseteq C$, $n=|B|>0$, put $H=\max(1,h)$, $\lambda=\log_2 3$ and $p_0=\log_2 6$. Write $E_+(B)$ for the ordered additive energy and $P_3(B)$ for the number of triples $x<y<z$ with $x+z=2y$. Then
$$
 \boxed{\begin{aligned}
 P_3(B)&\le \tfrac32 h n\log_2 n,\\
 E_+(B)&\ll H^{3-p_0}n^{p_0},\\
 \min(|B+B|,|B-B|)&\gg H^{1-\lambda} n^\lambda .
 \end{aligned}}                                                   \tag{14}
$$
For $h=0$ the last two constants can be taken as 1. The energy loss improves the direct path partition's $H^{4-p_0}$ by a factor $H$, and the growth lower bound improves by the same factor. For instance a subset with $|B+B|\le D_1 n$ forces $H\gg n D_1^{-1/(\lambda-1)}$. These statements require no bound on the orbit height.

**Tree.** Delete the $h$ large edges. Every remaining edge is inverted by $U(y)=(2^a y-d)/3$, with the unique $a\in\{1,2\}$ giving divisibility by 3. Stop at a multiple of 3. On each of the resulting $h$ paths the depth of first failure increases by one along an edge, with infinity allowed. For a binary cycle the depth is infinite everywhere. Thus at most $h$ vertices have any given finite failure depth. In the tree of residues modulo $3^j$, a node with an earlier failure contains at most $h$ points. Otherwise the first $j$ inverse decisions are common, and $U^j$ has slope $2^s/3^j$. The three children give distinct residue classes of the iterate modulo 3. The failure child therefore has size at most $h$. In particular the smallest of the three child sizes is at most $h$, hereditarily.

At their first differing digit three distinct points of a progression must occupy all three children. With sizes $a\ge b\ge c$ there are at most $3bc$ such progressions, since a point in each of the two smaller children and the choice of the midpoint child fix the third. The sum of all second-child sizes is at most $n\log_2 n/2$. Indeed the entropy of a split into sizes $a,b,c$ times their sum is at least $2b$ by grouping $a,c$ and using concavity of binary entropy between 0 and $1/2$. The entropies telescope. This proves the first inequality including the binary exclusion.

**Pruning.** In a tree of $n$ points stop at nodes of size at most $H$. At a larger ternary split discard just the smallest child. The retained set has at least $n/3$ points. More precisely the lower bound is $\min(n,(n+H)/3)$ by induction. If $a,b$ both exceed $H/2$, their bounds add to at least $(n+H)/3$ because $c\le H$. If only $a$ exceeds $H/2$, use $2b\ge c$. Otherwise $a+b\ge2n/3$ suffices. Unary chains may be suppressed.

**Binary estimates with arbitrary terminal sets.** The two numerical inequalities needed for $a,b\ge0$ are
$$
 a^{p_0}+b^{p_0}+4(ab)^{p_0/2}\le(a+b)^{p_0},\qquad
 a^\lambda+b^\lambda+(ab)^{\lambda/2}\ge(a+b)^\lambda .
$$
For $(s,c)=(p_0,4),(\lambda,1)$ scale $a,b$ to $1\pm\sqrt u$. The function $(1+\sqrt u)^s+(1-\sqrt u)^s+c(1-u)^{s/2}$ equals $2^s$ at 0 and 1. From degree $j=2$ onward the coefficients $2\binom{s}{2j}$ and $c(-1)^j\binom{s/2}j$ have opposite signs. The ratio of absolute values starts at $2(s-1)(3-s)/(3c)<1$ and is multiplied by $(2j+1-s)/(2j+1)$ at each increment. Hence the function is convex in the first case and concave in the second by its series on the interior, giving both inequalities by continuity.

Three unordered types of sums of two children have distinct next digits modulo 3. Their total energy is bounded by $E_a+E_b+4\sqrt{E_aE_b}$, by counting mixed equal differences and applying Cauchy–Schwarz. A terminal set of size $a$ has energy at most $a^3\le H^{3-p_0}a^{p_0}$. The first scalar inequality proves the bound on a pruned tree. Repeat pruning on discarded points, always retaining at least a third of the remainder. The fourth root of energy is subadditive, since the $\ell^2$ norm of a mixed sum convolution is at most $(E_aE_b)^{1/4}$ by the same difference count. Summing the geometrically decreasing fourth-root bounds proves (14).

For two pruned trees of sizes $a,b$ the sum or difference set has size at least $H^{1-\lambda}(ab)^{\lambda/2}$. If either node is terminal, the trivial $\max(a,b)$ suffices since the smaller size is at most $H$. Otherwise split at a common digit, retaining empty children if needed. Orient labels so the signed digit increments agree modulo 3. The two pure types have separate digits and the mixed types share one. With $t=\lambda/2$, the induction therefore needs
$$
 (a_0b_0)^t+(a_1b_1)^t+\max((a_0b_1)^t,(a_1b_0)^t)
 \ \ge\ ((a_0+a_1)(b_0+b_1))^t .
$$
Take positive sizes by continuity and $x=a_1/a_0\ge y=b_1/b_0$ by exchanging factors. The minimum of $(1+x^t+x^ty^t)/(1+y)^t$ on $[0,x]$ occurs at an endpoint since the derivative has the sign of $x^t y^{t-1}-1-x^t$, decreasing in $y$. At zero use $(1+x)^t\le1+x^t$, at $x$ use the second scalar inequality. This proves the claim. Apply it to the retained third against itself. For $h=0$ there are only binary splits all the way to singletons and no pruning loss.

**[P, R] Sharpness with only the branching information.** Put $D_j=\{\sum_{i<j}\epsilon_i3^i:\epsilon_i\in\{0,1\}\}$ and take $1+6(D_j+3^j[0,H-1]_{\mathbb Z})$. The lower digits are binary and each terminal cluster has size $H$. For $n=2^jH$ the sumset size is $3^j(2H-1)$ and the energy is $6^j(2H^3+H)/3$ by digit independence and the triangular interval convolution. Thus both powers of $H$ in (14) are sharp for the smallest-child condition alone. These sets need not have a common dynamical inverse.

### 5.3 Why the binary question survives

**[P, R]** For a positive binary word $w$ of length $K$ with $S>K\log_2 3$, put $Q(w)=\sum_{i<K}3^{K-1-i}2^{\sum_{l<i}a_l}$. The rotations satisfy $2^{a_i}Q_{i+1}=3Q_i+D$, so $b=D/\gcd(D,Q_i)$ is constant. The $Q_i/D$ are positive rational states, with exact valuations because the numerators and $D$ are odd. Multiplication by $b$ produces an integer cycle of $3x+b$, $b$ coprime to 6. A primitive word gives distinct states by determinism. In particular there are arbitrary large primitive examples, even with $S=\lceil K\log_2 3\rceil$, by taking one contiguous group of each letter. They pass binary branching and all the exact rational identities. For a positive $3x+1$ integer cycle one needs $b=1$. Repeating the divisibility check at every rotation adds no test. Negative-offset cycles have the opposite sign of $D$.

This explains the limits of arguments invariant under clearing the denominator. It does **not** rule out all $S$-unit methods. The lattice proof above uses small starting height, which clearing a large denominator need not preserve. No bound in (14) supplies a progression or an upper bound on the sumset of an integer cycle.

## 6. Peaks, minimum bounds and conditional results

**[P]** In the shortcut word write a circuit as $1^k0^l$ from a valley $z$ to the next $z'$, $k,l\ge1$. Then
$$
 z+1=2^k u,\quad 3^k u=2^l z'+1,\quad u\ \text{odd}.
$$
This follows by iterating the first branch in the coordinate $z+1$. The first even state has odd successor after exactly $l$ halvings, and adding 1 to that even state gives $3^k u$. In particular $k=v_2(z+1)$ and $l=v_2(3^k u-1)$. Over the circuits $\sum k=K$ and $\sum l=S-K$. Multiplying the equations gives
$$
 \Lambda=\sum_{\rm circuits}\left(\log(1+1/z)-\log(1+1/(2^l z'))\right)< m/M .
$$
Also $z'+1\le(3/2)^k(z+1)$, so the next log height $\log_2(z'+1)$ is at most $\lambda\log_2(z+1)$. Starting at the minimum gives the elementary Simons–de Weger comparison
$$
 K\le \log_2(M+1)\frac{\lambda^m-1}{\lambda-1},\qquad
 X\ge 2^{\lceil K/m\rceil}-1 .                                  \tag{15}
$$
Bounded $m$ is excluded for large $K$ already by the polynomial minimum bound. Equation (1) excludes even $m=o(F(K))$.

**[P] Quantile estimate.** If at least a fixed fraction $f>0$ of odd states lie below $Y$, then
$$
 \log(2Y)\gg_f \frac{K\log K}{m\log(eK/m)}.                     \tag{16}
$$
Take $l=\lceil\log_2(2Y)\rceil$. The first $l$ shortcut parities distinguish these starts. Over all $S$ cyclic starts the mean number of changes in such a block is $2m(l-1)/S$. At least $fK/2$ of the indicated starts have at most $4ml/(fK)$ changes. If $4m/(fK)\ge1/2$ the trivial $Y\ge fK$ suffices. Otherwise the number of these strings is at most $2\exp(l\,v\log(e/v))$ with $v=4m/(fK)$, by weighting binomial coefficients by $v^j$ and using $(1+v)^l\le e^{lv}$. Taking logs proves (16). Thus $m=o(K)$ makes every fixed positive quantile superpolynomial even after division by $M$. A fixed polynomial quantile ceiling forces $m\gg K$.

**[R]** The uniform occupation upper bound $\ll L^{0.94336}$ from Wave 205 restricts the number of vertices in a spatial interval, without putting a positive fraction near the minimum. Even the $K$-point global lower bound on $X$ obtained by inversion is only polynomial. Wave 203's $\log\operatorname{lcm}(x_i)\gg(\log X)^{3/2}$ compared with $K\log X$ yields $\log X=O(K^2)$, while iterating the growth inequality gives $O(K)$. A large one-run contributes many **different** odd states to the product. Replacing $K$ by $m$ in that product estimate has no justification. At a single jump the cofactor $u$ in $3^k u-1$ varies. For example, a $2$-adic estimate of the shape $l\ll\log(2u)\log(2k)$ would only force $\log(2u)\gg l/\log(2k)$. It allows $k,l$ of the same order as $\log z$ when $u$ is a fixed positive power of $z$. A fixed-base logarithm estimate cannot simply discard $\log u$. Even $u=(1+2^l z')/3^k$ can have large height, and the identity alone permits $u=1$ with arbitrarily long one-runs on open paths.

**[P, conditional]** Under $\mathrm{LF}(\mu)$, meaning $\Lambda\gg_\mu K^{-\mu}$ for positive small gaps, $M\ll_\mu mK^\mu$. In particular $\mathrm{LF}(1+\epsilon)$ for every $\epsilon>0$ gives $M\le mK^{1+o(1)}$, and $M\le K^{1+o(1)}$ when $m=K^{o(1)}$. The bound on $M$ alone supplies no hypothesis for (16) beyond a single start.

Under ordinary ABC, in the form $\max(a,b,c)\ll_\epsilon\operatorname{rad}(abc)^{1+\epsilon}$ for coprime positive $a+b=c$, the same circuit identity implies uniformly
$$
 k+l\le\log_2(z+1)+o(\log z),\qquad \log_2 z'\ge k\lambda-o(\log z).       \tag{17}
$$
Indeed $H=3^k u=2^l z'+1$ has radical input at most $6uz'$. Use $H\le(z+1)^\lambda$ and $\log H-\log(uz')=k\log3-\log z'$, then substitute $u=(z+1)/2^k$. Take fixed $\epsilon$ first and use that the minimum tends to infinity on distinct cycles. This restricts a large rise followed immediately by a large fall. Small $l$ still allows the elementary growth factor in (15). On the full lap ABC gives $\log M=o(K)$ directly from $D\le 2^S K/(3M)$ and $2^S\ll_\epsilon(6D)^{1+\epsilon}$. This is weaker than the unconditional two-log input. Near-squarefreeness in proportion in Wave 203 allows a sparse exceptional set of large jumps. Neither displayed use of ordinary ABC or $\mathrm{LF}$ yields a higher general exponent in (1).

**[H] A precise stronger hypothesis.** Suppose primitive nondegenerate signed sums of $n$ nonzero integers with sum zero satisfy
$$
 \log\max|t_i|\ll n\log\!\left(2n\,\operatorname{rad}\prod_i t_i\right)
$$
with an absolute constant, even just for terms supported on $\{2,3\}$ except for two terms sharing an extra factor $M$. This is a dimension-uniform hypothesis. A fixed-$n$ bound with an unspecified additive constant, such as the usual [Browkin–Brzeziński framework](https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/improved-lower-bounds-for-strong-nconjectures/881532D8B69924BBFA5C76A32A52063A), does not supply it.

**[P, conditional]** This hypothesis gives $m\gg K/\log K$. Apply (3) to a full lap at $M$, with $c=1$ on one-runs and 0 on zero-runs. The $2m$ boundary terms have distinct binary orders since the lap starts with a one-run and ends with a zero-run. None of their nonempty subsums vanishes. Moreover their total absolute size is $o(3^K M)$, since $W_i/(3^K M)\le e^\Lambda/(T^i M)$ by the open product identity and §1 gives summable reciprocals. Hence the root and boundary terms have no zero subsum, and adjoining $-2^S M$ gives a nondegenerate zero sum by complements. The gcd divides $M$ using the two endpoint terms. In fact it is 1 since the initial boundary term is $3^K$ and $3\nmid M$. The radical is at most $6M$, the height at least $2^S$, and $n=2m+2$. Substitute $M\ll K^{10}$. This calculation isolates the uniformity that would be needed for a near-linear conclusion.

## 7. Exact controls

**[C]** The tables count least odd periods except where repetitions are explicitly included. Each integer sample is labeled by multiplier, offset and starting minimum. The columns $k,l$ are the two **circular shortcut** run histograms. A caret denotes multiplicity, so `2^4` means four runs of length 2. A constant all-one lap has no circuit and is shown with dashes. AP counts unordered distinct progressions, energy counts ordered quadruples, and $+$ is the cardinality of the sumset. All arithmetic decisions in the replay use integers or rational numbers.

### 7.1 Integer cycles

| $q/d/x$ | $K$ | $S$ | $m$ | $h$ | $A$ | $k$ | $l$ | AP | $E_+$ | $+$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3/1/1 | 1 | 2 | 1 | 0 | 2 | `1` | `1` | 0 | 1 | 1 |
| 3/-1/1 | 1 | 1 | 0 | 0 | 1 | – | – | 0 | 1 | 1 |
| 3/-1/5 | 2 | 3 | 1 | 0 | 2 | `2` | `1` | 0 | 6 | 3 |
| 3/-1/17 | 7 | 11 | 2 | 1 | 4 | `3,4` | `1,3` | 0 | 107 | 26 |
| 3/5/1 | 1 | 3 | 1 | 1 | 3 | `1` | `2` | 0 | 1 | 1 |
| 3/5/19 | 3 | 5 | 1 | 1 | 3 | `3` | `2` | 0 | 15 | 6 |
| 3/5/23 | 3 | 5 | 2 | 0 | 2 | `1,2` | `1^2` | 0 | 15 | 6 |
| 3/5/187 | 17 | 27 | 6 | 2 | 5 | `1^2,2,3,4,6` | `1^4,2,4` | 0 | 633 | 145 |
| 3/5/347 | 17 | 27 | 7 | 2 | 4 | `1^3,2^2,5^2` | `1^5,2,3` | 0 | 569 | 152 |
| 3/5/5 | 1 | 2 | 1 | 0 | 2 | `1` | `1` | 0 | 1 | 1 |
| 3/7/5 | 2 | 4 | 1 | 1 | 3 | `2` | `2` | 0 | 6 | 3 |
| 3/7/7 | 1 | 2 | 1 | 0 | 2 | `1` | `1` | 0 | 1 | 1 |
| 3/29/1 | 1 | 5 | 1 | 1 | 5 | `1` | `4` | 0 | 1 | 1 |
| 3/29/11 | 9 | 17 | 5 | 2 | 4 | `1^2,2^2,3` | `1^3,2,3` | 1 | 197 | 40 |
| 3/29/3811 | 41 | 65 | 13 | 6 | 6 | `1^5,2,3^2,4^2,5,7,8` | `1^7,2^4,4,5` | 0 | 3321 | 861 |
| 3/29/7055 | 41 | 65 | 16 | 6 | 5 | `1^7,2^5,4,5,7,8` | `1^10,2^5,4` | 0 | 3321 | 861 |
| 3/29/29 | 1 | 2 | 1 | 0 | 2 | `1` | `1` | 0 | 1 | 1 |
| 5/1/1 | 2 | 5 | 1 | 1 | 4 | `2` | `3` | 0 | 6 | 3 |
| 5/1/13 | 3 | 7 | 1 | 1 | 5 | `3` | `4` | 0 | 15 | 6 |
| 5/1/17 | 3 | 7 | 2 | 2 | 3 | `1,2` | `2^2` | 0 | 15 | 6 |

The word from 17 under $3x-1$ is `1112114`. The last state is 91 and $3\cdot91-1=16\cdot17$. Both $3x+29$ cycles of period 41 have six large letters. Each has all 861 unordered pair sums distinct. Over $3x+7$, 11 is on the cycle from 5, and 3811 and 7055 enter that pair in 12 and 34 steps. The three positive multiples of the offset shown as fixed points illustrate scaling. The only progression in these samples is $(49,85,121)$ on $3x+29$ from 11. Full words, including the two length-41 words, are in **integer.tsv**.

### 7.2 Complete binary scan

**[C]** The census visits every marked word on $\{1,2\}$ of lengths 1 through 24 once, updating $(Q,S,3^K)$ by $(3Q+2^S,S+a,3\cdot3^K)$. Out of **33,554,430** words, **6,272,112** have $D>0$ and **3,070,766** have $S=\lceil K\log_2 3\rceil$. Exactly **24** have $D>0$ and $D\mid Q$, one all-two repetition per length. Hence the only primitive hit is the fixed point. This test uses no external verification floor. The largest possible $Q$ is $4^K-3^K$, so unsigned 64-bit arithmetic suffices. Independent binomial counts check both signature totals. The minimum reduced denominator on the ceiling signature at $K=17$ is 14303. The minima include repetitions.

<details>
<summary>Binary counts and minimum ceiling-signature denominators</summary>

| $K$ | Marked | $D>0$ | Returns | Ceiling | Min $b$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 1 | 1 | 1 | 1 |
| 2 | 4 | 1 | 1 | 1 | 1 |
| 3 | 8 | 4 | 1 | 3 | 5 |
| 4 | 16 | 5 | 1 | 4 | 47 |
| 5 | 32 | 16 | 1 | 10 | 13 |
| 6 | 64 | 22 | 1 | 15 | 5 |
| 7 | 128 | 29 | 1 | 21 | 1909 |
| 8 | 256 | 93 | 1 | 56 | 233 |
| 9 | 512 | 130 | 1 | 84 | 5 |
| 10 | 1024 | 386 | 1 | 210 | 13 |
| 11 | 2048 | 562 | 1 | 330 | 7727 |
| 12 | 4096 | 794 | 1 | 495 | 5 |
| 13 | 8192 | 2380 | 1 | 1287 | 502829 |
| 14 | 16384 | 3473 | 1 | 2002 | 45641 |
| 15 | 32768 | 9949 | 1 | 5005 | 13 |
| 16 | 65536 | 14893 | 1 | 8008 | 233 |
| 17 | 131072 | 41226 | 1 | 19448 | 14303 |
| 18 | 262144 | 63004 | 1 | 31824 | 1090879 |
| 19 | 524288 | 94184 | 1 | 50388 | 2254513 |
| 20 | 1048576 | 263950 | 1 | 125970 | 13 |
| 21 | 2097152 | 401930 | 1 | 203490 | 33587 |
| 22 | 4194304 | 1097790 | 1 | 497420 | 425525537 |
| 23 | 8388608 | 1698160 | 1 | 817190 | 158635 |
| 24 | 16777216 | 2579130 | 1 | 1307504 | 233 |

</details>

### 7.3 Profiles at the verification floor

**[C]** Use $X_0=2^{71}$ from [Bařina's published verification](https://link.springer.com/article/10.1007/s11227-025-07337-0) as an input. The replay does not repeat that search. The columns $U,V,W$ are the floors of $K/(3\Lambda)$, $K/(4\Lambda)$ and $97\cdot91/(162\Lambda)$. The first bounds $M$. The other two bound a **verified convergence floor**, the latter assuming $m\le91$, by [Hercher, Theorem 27 and Corollary 17](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf). The column $m_S$ is the first $m$ passing (15) with $\log_2(M+1)$ relaxed to the bit length of $U+1$. The column $m_H$ is $1+\lfloor162X_0\Lambda/97\rfloor$ by Corollary 17. The last column is the required $m$ **if binary**. A star denotes a principal continued-fraction convergent.

| $K$ | $S$ | $U$ | $V$ | $W$ | $m_S$ | $m_H$ | Binary $m$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5⋆ | 8 | 31 | 23 | 1045 | 1 | 205515251721712993369 | 3 |
| 17 | 27 | 146 | 110 | 1412 | 2 | 152077843344706099594 | 10 |
| 41⋆ | 65 | 1192 | 894 | 4753 | 3 | 45203026590692312044 | 24 |
| 306⋆ | 485 | 99780 | 74835 | 53302 | 6 | 4031117659119403389 | 179 |
| 665 | 1055 | 319 | 239 | 78 | 9 | 2733197916077514614339 | 390 |
| 15601⋆ | 24727 | 285817586 | 214363189 | 2994717 | 13 | 71748893376579444 | 9126 |
| 35437 | 56167 | 24919 | 18689 | 114 | 16 | 1869247765705464016328 | 20730 |
| 79335⋆ | 125743 | 7216102492 | 5412076869 | 14868160 | 16 | 14451530731347311 | 46408 |
| 190537⋆ | 301994 | 984572810980 | 738429608235 | 844671580 | 18 | 254380140078554 | 111457 |
| 397573379⋆ | 630138897 | 1252079477257659530 | 939059607943244647 | 514794581398 | 33 | 417385269260 | 232565518 |
| 72057431991 | 114208327604 | 4358487209795430953242 | 3268865407346573214932 | 9887269274851 | 44 | 21731751104 | 42150895613 |
| 137528045312⋆ | 217976794617 | 51012555828807148352152 | 38259416871605361264114 | 60632458675414 | 46 | 3543773083 | 80448749305 |
| 11571718688839⋆ | 18340740190704 | 299087729791847977584654083 | 224315797343885983188490562 | 4224935622121200 | 55 | 50857030 | 6769021501865 |

All rows through $397573379$ violate the minimum ceiling at this floor. The last three rows pass the first two tests and violate the $m\le91$ test. In particular the first of these signatures alone requires $m\ge21731751104$ using this floor. This says nothing about other signatures unless their gaps are controlled. A signature does not prescribe the word, $h,A$, run lengths, energy or sumset. Assigning these orbit statistics to an unrealized profile would be spurious.

For $a=2,3$ put $z=(a-1)/(a+1)$. Sum $2z^j/j$ over odd $j$ through 239, with upper tail $2z^{241}/(241(1-z^2))$. The formula follows by integrating the geometric series. Rational endpoints certify the continued-fraction quotients and all displayed floors. The geometric sum in (15) is evaluated with outward rational bounds on $\lambda$.

### 7.4 Rational cycle controls

**[C]** Each row is a cycle after clearing the denominator, which preserves all additive counts. The last column is its reduced denominator's bit length. The sample includes both sides of Wave 202's $P_2 E_0^j$ pairs ($j=0,2$), the two coprime and the 15-copy paired examples of §4.6, and Wave 203's switched pairs with zero-based switches $\{2,3,5,7,8,9\}$ and $\{0,3,7\}$ at 306 and 15601 respectively. The replay supplies every tile and verifies $Q_Y=5Q_X$ as an integer equality. These are finite representatives of infinite families. The floor word has letters $\lfloor(i+1)S/K\rfloor-\lfloor iS/K\rfloor$. The single-circuit word has $K-1$ ones followed by $1+S-K$.

| Word | $K$ | $S$ | $m$ | $h$ | $A$ | $k$ | $l$ | AP | $E_+$ | $+$ | Bits |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| floor | 17 | 27 | 10 | 0 | 2 | `1^3,2^7` | `1^10` | 0 | 561 | 153 | 23 |
| single | 17 | 27 | 1 | 1 | 11 | `17` | `10` | 0 | 561 | 153 | 23 |
| floor | 41 | 65 | 24 | 0 | 2 | `1^7,2^17` | `1^24` | 0 | 3321 | 861 | 59 |
| single | 41 | 65 | 1 | 1 | 25 | `41` | `24` | 0 | 3321 | 861 | 59 |
| floor | 306 | 485 | 179 | 0 | 2 | `1^52,2^127` | `1^179` | 0 | 186966 | 46971 | 476 |
| single | 306 | 485 | 1 | 1 | 180 | `306` | `179` | 0 | 186966 | 46971 | 476 |
| floor | 15601 | 24727 | 9126 | 0 | 2 | `1^2651,2^6475` | `1^9126` | 0 | 486766801 | 121703401 | 24712 |
| single | 15601 | 24727 | 1 | 1 | 9127 | `15601` | `9126` | 0 | 486766801 | 121703401 | 24712 |
| 202X | 17 | 27 | 4 | 2 | 5 | `1^2,7,8` | `1^2,4^2` | 0 | 561 | 153 | 23 |
| 202Y | 17 | 27 | 7 | 2 | 4 | `1^2,2^2,3^2,5` | `1^5,2,3` | 0 | 561 | 153 | 20 |
| 202X | 41 | 65 | 10 | 6 | 5 | `1^4,2^2,7,8,9^2` | `1^4,3^4,4^2` | 0 | 3321 | 861 | 59 |
| 202Y | 41 | 65 | 19 | 4 | 4 | `1^8,2^6,3^2,5^3` | `1^15,2^3,3` | 0 | 3321 | 861 | 59 |
| 202X | 147 | 233 | 40 | 20 | 5 | `1^14,2^12,6^2,7^5,8,9^6` | `1^20,3^14,4^6` | 0 | 43071 | 10878 | 226 |
| 202Y | 147 | 233 | 71 | 14 | 4 | `1^34,2^22,3^4,5^9,6^2` | `1^57,2^13,3` | 0 | 43071 | 10878 | 224 |
| 202X | 2547 | 4037 | 644 | 372 | 5 | `1^202,2^200,6^10,7^101,8,9^130` | `1^272,3^270,4^102` | 0 | 12971871 | 3244878 | 4027 |
| 202Y | 2547 | 4037 | 1247 | 242 | 4 | `1^622,2^382,3^52,5^141,6^50` | `1^1005,2^241,3` | 0 | 12971871 | 3244878 | 4025 |
| 202X | 1230 | 1950 | 314 | 190 | 5 | `1^115,2^79,5^2,7^57,8,9^60` | `1^124,2^22,3^120,4^48` | 0 | 3024570 | 757065 | 1165 |
| 202Y | 1230 | 1950 | 587 | 120 | 5 | `1^276,2^172,3^47,4^10,5^63,6^19` | `1^467,2^109,3^9,4^2` | 0 | 3024570 | 757065 | 1163 |
| 203X | 306 | 485 | 64 | 40 | 9 | `1^6,2^14,3^18,6^6,7^6,10^14` | `1^24,2^14,4^6,5^19,8` | 0 | 186966 | 46971 | 466 |
| 203Y | 306 | 485 | 119 | 53 | 4 | `1^20,2^55,3^19,4^6,5^19` | `1^66,2^46,3^7` | 0 | 186966 | 46971 | 466 |
| 203X | 15601 | 24727 | 2616 | 2588 | 11 | `1^11,2^1287,3^17,6^3,7^11,10^1287` | `1^28,2^1287,4^11,5^1264,6^25,10` | 0 | 486766801 | 121703401 | 24712 |
| 203Y | 15601 | 24727 | 6517 | 2595 | 6 | `1^1298,2^3893,3^51,4^11,5^1264` | `1^3922,2^2583,3^11,5` | 0 | 486766801 | 121703401 | 24709 |
| single | 665 | 1055 | 1 | 1 | 391 | `665` | `390` | 0 | 883785 | 221445 | 1054 |
| single | 35437 | 56167 | 1 | 1 | 20731 | `35437` | `20730` | 0 | 2511526501 | 627908203 | 56166 |
| single | 79335 | 125743 | 1 | 1 | 46409 | `79335` | `46408` | 0 | 12588005115 | 3147060780 | 125725 |
| single | 190537 | 301994 | 1 | 1 | 111458 | `190537` | `111457` | 0 | 72608506201 | 18152269453 | 301971 |

**[P, C]** Every listed rational set has distinct unordered pair sums. For single circuits $x_i+1=(3/2)^i(x_0+1)$ up to the last input and $x_0=(3^K-2^K)/D$. The 3-adic order of the sum of two powers is their smaller index, including equal indices. Subtract that power to recover the other. For the four single circuits beyond the base list the replay checks the closed formula directly. Otherwise it checks the cleared recurrence and least return.

For the remaining larger samples the replay certifies injection of unordered pair sums modulo $P=2^{61}-1$ on the cleared integers. Sorting the residues $a_i$ and adjoining $a_i+P$ gives exactly one representative per partner with total in $[P,2P)$. Keep only partners of index at least $i$. Sweep 1024 disjoint bins of width $2^{51}$ starting at $P$, rejecting the extra endpoint $2P$. Both boundary indices move monotonically. Within each bin an open-addressed table compares **full integers** and rejects any duplicate. The number inspected must be $K(K+1)/2$. The unsigned multiplication used to choose a table slot has no role in deciding equality. For smaller samples both sum and difference convolutions give the energy. Distinct unordered sums force $E_+=2K^2-K$ and no progression.

### 7.5 Carry-free controls

**[P, C]** Masks represent polynomials over $\mathbb F_2$, addition is XOR and the step removes the exact power of $t$ from $qx+b$. A zero numerator has no odd successor. An AP requires three distinct points, impossible in characteristic two because $x+z=2y$ gives $x=z$. This zero has a different explanation from the ternary obstruction.

| $q/d/x$ | $K$ | $S$ | $m$ | $h$ | $A$ | $k$ | $l$ | AP | $E_+$ | $+$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3/1/1 | 1 | 1 | 0 | 0 | 1 | – | – | 0 | 1 | 1 |
| 3/5/5 | 1 | 1 | 0 | 0 | 1 | – | – | 0 | 1 | 1 |
| 3/7/1 | 1 | 2 | 1 | 0 | 2 | `1` | `1` | 0 | 1 | 1 |
| 3/7/7 | 1 | 1 | 0 | 0 | 1 | – | – | 0 | 1 | 1 |
| 3/13/1 | 2 | 3 | 1 | 0 | 2 | `2` | `1` | 0 | 8 | 2 |
| 3/13/13 | 1 | 1 | 0 | 0 | 1 | – | – | 0 | 1 | 1 |
| 3/31/1 | 3 | 4 | 1 | 0 | 2 | `3` | `1` | 0 | 21 | 4 |
| 3/31/31 | 1 | 1 | 0 | 0 | 1 | – | – | 0 | 1 | 1 |
| 3/35/1 | 1 | 5 | 1 | 1 | 5 | `1` | `4` | 0 | 1 | 1 |
| 3/35/7 | 2 | 3 | 1 | 0 | 2 | `2` | `1` | 0 | 8 | 2 |
| 3/35/13 | 1 | 2 | 1 | 0 | 2 | `1` | `1` | 0 | 1 | 1 |
| 3/35/35 | 1 | 1 | 0 | 0 | 1 | – | – | 0 | 1 | 1 |

For $q=1+t$ no cycle can exceed $\deg b$. Above that degree the degree cannot increase and equality requires valuation 1. A return from below is impossible, and an all-one cycle forces $x=b$ by subtracting the fixed point. Thus the six linear-offset censuses are complete. For monic quadratic $q$ and $b=1$ the degree change is $2-a$, so $S=2K$. Enumerating primitive compositions up to rotation and dividing the carry-free numerator by $t^{2K}-q^K$ gives **810** cycles for mask 5 and **7** for mask 7 through $K=8$. The denominator is nonzero by its constant term, and replay checks every accepted edge. For mask 5 and $K$ a power of two, Frobenius gives $t^{2K}-(1+t^2)^K=1$. The word $(1^{K-1},K+1)$ yields $m=h=1$ for $K\ge2$, tested through 256. This rules out a formal characteristic-independent transfer of (1). Its proof used the ordinary integer product formula and binary rational heights.

<details>
<summary>Complete quadratic control matrix grouped by identical statistics, including five longer Frobenius samples</summary>

| $q$ | $K$ | $S$ | $m$ | $h$ | $A$ | $k$ | $l$ | AP | $E_+$ | $+$ | Count |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 1 | 2 | 1 | 0 | 2 | `1` | `1` | 0 | 1 | 1 | 1 |
| 5 | 2 | 4 | 1 | 1 | 3 | `2` | `2` | 0 | 8 | 2 | 1 |
| 5 | 4 | 8 | 1 | 1 | 5 | `4` | `4` | 0 | 40 | 7 | 1 |
| 5 | 4 | 8 | 2 | 1 | 4 | `1,3` | `1,3` | 0 | 40 | 7 | 2 |
| 5 | 4 | 8 | 2 | 2 | 3 | `1,3` | `2^2` | 0 | 40 | 7 | 1 |
| 5 | 4 | 8 | 2 | 1 | 4 | `2^2` | `1,3` | 0 | 40 | 7 | 1 |
| 5 | 4 | 8 | 3 | 1 | 3 | `1^2,2` | `1^2,2` | 0 | 40 | 7 | 3 |
| 5 | 8 | 16 | 1 | 1 | 9 | `8` | `8` | 0 | 176 | 29 | 1 |
| 5 | 8 | 16 | 2 | 1 | 8 | `1,7` | `1,7` | 0 | 176 | 29 | 2 |
| 5 | 8 | 16 | 2 | 2 | 7 | `1,7` | `2,6` | 0 | 176 | 29 | 2 |
| 5 | 8 | 16 | 2 | 2 | 6 | `1,7` | `3,5` | 0 | 176 | 29 | 2 |
| 5 | 8 | 16 | 2 | 2 | 5 | `1,7` | `4^2` | 0 | 176 | 29 | 1 |
| 5 | 8 | 16 | 2 | 1 | 8 | `2,6` | `1,7` | 0 | 176 | 29 | 2 |
| 5 | 8 | 16 | 3 | 1 | 7 | `1^2,6` | `1^2,6` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 3 | 2 | 6 | `1^2,6` | `1,2,5` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 3 | 2 | 5 | `1^2,6` | `1,3,4` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 2 | 2 | 7 | `2,6` | `2,6` | 0 | 176 | 29 | 2 |
| 5 | 8 | 16 | 3 | 3 | 5 | `1^2,6` | `2^2,4` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 3 | 3 | 4 | `1^2,6` | `2,3^2` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 2 | 2 | 6 | `2,6` | `3,5` | 0 | 176 | 29 | 2 |
| 5 | 8 | 16 | 2 | 2 | 5 | `2,6` | `4^2` | 0 | 176 | 29 | 1 |
| 5 | 8 | 16 | 2 | 1 | 8 | `3,5` | `1,7` | 0 | 176 | 29 | 2 |
| 5 | 8 | 16 | 3 | 1 | 7 | `1,2,5` | `1^2,6` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 3 | 2 | 6 | `1,2,5` | `1,2,5` | 0 | 176 | 29 | 12 |
| 5 | 8 | 16 | 3 | 2 | 5 | `1,2,5` | `1,3,4` | 0 | 176 | 29 | 12 |
| 5 | 8 | 16 | 4 | 1 | 6 | `1^3,5` | `1^3,5` | 0 | 176 | 29 | 4 |
| 5 | 8 | 16 | 4 | 2 | 5 | `1^3,5` | `1^2,2,4` | 0 | 176 | 29 | 12 |
| 5 | 8 | 16 | 4 | 2 | 4 | `1^3,5` | `1^2,3^2` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 4 | 3 | 4 | `1^3,5` | `1,2^2,3` | 0 | 176 | 29 | 12 |
| 5 | 8 | 16 | 2 | 2 | 7 | `3,5` | `2,6` | 0 | 176 | 29 | 2 |
| 5 | 8 | 16 | 3 | 3 | 5 | `1,2,5` | `2^2,4` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 3 | 3 | 4 | `1,2,5` | `2,3^2` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 4 | 4 | 3 | `1^3,5` | `2^4` | 0 | 176 | 29 | 1 |
| 5 | 8 | 16 | 2 | 2 | 6 | `3,5` | `3,5` | 0 | 176 | 29 | 2 |
| 5 | 8 | 16 | 2 | 2 | 5 | `3,5` | `4^2` | 0 | 176 | 29 | 1 |
| 5 | 8 | 16 | 2 | 1 | 8 | `4^2` | `1,7` | 0 | 176 | 29 | 1 |
| 5 | 8 | 16 | 3 | 1 | 7 | `1,3,4` | `1^2,6` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 3 | 2 | 6 | `1,3,4` | `1,2,5` | 0 | 176 | 29 | 12 |
| 5 | 8 | 16 | 3 | 2 | 5 | `1,3,4` | `1,3,4` | 0 | 176 | 29 | 12 |
| 5 | 8 | 16 | 3 | 1 | 7 | `2^2,4` | `1^2,6` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 4 | 1 | 6 | `1^2,2,4` | `1^3,5` | 0 | 176 | 29 | 12 |
| 5 | 8 | 16 | 4 | 2 | 5 | `1^2,2,4` | `1^2,2,4` | 0 | 176 | 29 | 36 |
| 5 | 8 | 16 | 4 | 2 | 4 | `1^2,2,4` | `1^2,3^2` | 0 | 176 | 29 | 18 |
| 5 | 8 | 16 | 3 | 2 | 6 | `2^2,4` | `1,2,5` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 4 | 3 | 4 | `1^2,2,4` | `1,2^2,3` | 0 | 176 | 29 | 36 |
| 5 | 8 | 16 | 3 | 2 | 5 | `2^2,4` | `1,3,4` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 5 | 1 | 5 | `1^4,4` | `1^4,4` | 0 | 176 | 29 | 5 |
| 5 | 8 | 16 | 5 | 2 | 4 | `1^4,4` | `1^3,2,3` | 0 | 176 | 29 | 20 |
| 5 | 8 | 16 | 5 | 3 | 3 | `1^4,4` | `1^2,2^3` | 0 | 176 | 29 | 10 |
| 5 | 8 | 16 | 2 | 2 | 7 | `4^2` | `2,6` | 0 | 176 | 29 | 1 |
| 5 | 8 | 16 | 3 | 3 | 5 | `1,3,4` | `2^2,4` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 3 | 3 | 4 | `1,3,4` | `2,3^2` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 3 | 3 | 5 | `2^2,4` | `2^2,4` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 4 | 4 | 3 | `1^2,2,4` | `2^4` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 3 | 3 | 4 | `2^2,4` | `2,3^2` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 2 | 2 | 6 | `4^2` | `3,5` | 0 | 176 | 29 | 1 |
| 5 | 8 | 16 | 3 | 1 | 7 | `2,3^2` | `1^2,6` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 4 | 1 | 6 | `1^2,3^2` | `1^3,5` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 4 | 2 | 5 | `1^2,3^2` | `1^2,2,4` | 0 | 176 | 29 | 17 |
| 5 | 8 | 16 | 4 | 2 | 4 | `1^2,3^2` | `1^2,3^2` | 0 | 176 | 29 | 8 |
| 5 | 8 | 16 | 3 | 2 | 6 | `2,3^2` | `1,2,5` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 4 | 3 | 4 | `1^2,3^2` | `1,2^2,3` | 0 | 176 | 29 | 18 |
| 5 | 8 | 16 | 3 | 2 | 5 | `2,3^2` | `1,3,4` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 4 | 1 | 6 | `1,2^2,3` | `1^3,5` | 0 | 176 | 29 | 12 |
| 5 | 8 | 16 | 4 | 2 | 5 | `1,2^2,3` | `1^2,2,4` | 0 | 176 | 29 | 36 |
| 5 | 8 | 16 | 4 | 2 | 4 | `1,2^2,3` | `1^2,3^2` | 0 | 176 | 29 | 18 |
| 5 | 8 | 16 | 5 | 1 | 5 | `1^3,2,3` | `1^4,4` | 0 | 176 | 29 | 20 |
| 5 | 8 | 16 | 5 | 2 | 4 | `1^3,2,3` | `1^3,2,3` | 0 | 176 | 29 | 78 |
| 5 | 8 | 16 | 5 | 3 | 3 | `1^3,2,3` | `1^2,2^3` | 0 | 176 | 29 | 39 |
| 5 | 8 | 16 | 4 | 3 | 4 | `1,2^2,3` | `1,2^2,3` | 0 | 176 | 29 | 36 |
| 5 | 8 | 16 | 5 | 3 | 3 | `1^3,2,3` | `1^2,2^3` | 0 | 200 | 26 | 1 |
| 5 | 8 | 16 | 6 | 1 | 4 | `1^5,3` | `1^5,3` | 0 | 176 | 29 | 6 |
| 5 | 8 | 16 | 6 | 2 | 3 | `1^5,3` | `1^4,2^2` | 0 | 176 | 29 | 15 |
| 5 | 8 | 16 | 4 | 2 | 5 | `1^2,3^2` | `1^2,2,4` | 0 | 200 | 26 | 1 |
| 5 | 8 | 16 | 3 | 3 | 5 | `2,3^2` | `2^2,4` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 4 | 4 | 3 | `1^2,3^2` | `2^4` | 0 | 176 | 29 | 1 |
| 5 | 8 | 16 | 3 | 3 | 4 | `2,3^2` | `2,3^2` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 4 | 4 | 3 | `1,2^2,3` | `2^4` | 0 | 176 | 29 | 2 |
| 5 | 8 | 16 | 4 | 4 | 3 | `1,2^2,3` | `2^4` | 0 | 200 | 26 | 1 |
| 5 | 8 | 16 | 5 | 2 | 4 | `1^3,2,3` | `1^3,2,3` | 0 | 200 | 26 | 2 |
| 5 | 8 | 16 | 4 | 1 | 6 | `2^4` | `1^3,5` | 0 | 176 | 29 | 1 |
| 5 | 8 | 16 | 5 | 1 | 5 | `1^2,2^3` | `1^4,4` | 0 | 176 | 29 | 9 |
| 5 | 8 | 16 | 5 | 2 | 4 | `1^2,2^3` | `1^3,2,3` | 0 | 176 | 29 | 40 |
| 5 | 8 | 16 | 4 | 2 | 5 | `2^4` | `1^2,2,4` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 5 | 3 | 3 | `1^2,2^3` | `1^2,2^3` | 0 | 176 | 29 | 20 |
| 5 | 8 | 16 | 4 | 2 | 4 | `2^4` | `1^2,3^2` | 0 | 176 | 29 | 1 |
| 5 | 8 | 16 | 5 | 1 | 5 | `1^2,2^3` | `1^4,4` | 0 | 200 | 26 | 1 |
| 5 | 8 | 16 | 6 | 1 | 4 | `1^4,2^2` | `1^5,3` | 0 | 176 | 29 | 15 |
| 5 | 8 | 16 | 6 | 2 | 3 | `1^4,2^2` | `1^4,2^2` | 0 | 176 | 29 | 34 |
| 5 | 8 | 16 | 4 | 3 | 4 | `2^4` | `1,2^2,3` | 0 | 176 | 29 | 3 |
| 5 | 8 | 16 | 7 | 1 | 3 | `1^6,2` | `1^6,2` | 0 | 176 | 29 | 7 |
| 5 | 8 | 16 | 6 | 2 | 3 | `1^4,2^2` | `1^4,2^2` | 0 | 200 | 26 | 2 |
| 7 | 2 | 4 | 1 | 1 | 3 | `2` | `2` | 0 | 8 | 2 | 1 |
| 7 | 4 | 8 | 1 | 1 | 5 | `4` | `4` | 0 | 40 | 7 | 1 |
| 7 | 8 | 16 | 1 | 1 | 9 | `8` | `8` | 0 | 176 | 29 | 1 |
| 7 | 8 | 16 | 2 | 2 | 7 | `4^2` | `2,6` | 0 | 176 | 29 | 1 |
| 7 | 8 | 16 | 5 | 3 | 3 | `1^3,2,3` | `1^2,2^3` | 0 | 176 | 29 | 1 |
| 7 | 8 | 16 | 5 | 2 | 4 | `1^3,2,3` | `1^3,2,3` | 0 | 176 | 29 | 1 |
| 7 | 8 | 16 | 5 | 2 | 4 | `1^2,2^3` | `1^3,2,3` | 0 | 176 | 29 | 1 |
| 5 | 16 | 32 | 1 | 1 | 17 | `16` | `16` | 0 | 736 | 121 | 1 |
| 5 | 32 | 64 | 1 | 1 | 33 | `32` | `32` | 0 | 3008 | 497 | 1 |
| 5 | 64 | 128 | 1 | 1 | 65 | `64` | `64` | 0 | 12160 | 2017 | 1 |
| 5 | 128 | 256 | 1 | 1 | 129 | `128` | `128` | 0 | 48896 | 8129 | 1 |
| 5 | 256 | 512 | 1 | 1 | 257 | `256` | `256` | 0 | 196096 | 32641 | 1 |

</details>

**[R, C] Variable offsets.** At 7 the offsets 1 and 25 give 11 and 23. Following each by offset 1 gives the same initial valuations $(1,1)$ but the two-step additive terms are $3+2$ and $3\cdot25+2$. A periodic bit template need not have a single repeated affine map in this setting. This breaks the telescope in (3). For the fixed negative and shifted controls the large-period mechanism can be compatible with small real cycles. It does not single out the sign or identify the terminal component. Under quintupling the two tripling branches no longer define the same ternary inverse.

## 8. Reproduction and limits

Run **./replay.sh** in the supplied audit directory. It applies a 240000 KiB virtual-memory ceiling, a 12-second timeout per compilation or program, and an overall timeout below 20 seconds. The C sources use GCC with **-O2 -Wall -Wextra -Werror -std=c11** and **-lm**. Python uses the standard library. The five TSV tables preserve the individual rows. The replay checks them against this report. **[C] PASS, 0 errors.**

Additional checks cover 2,712 common-basis cases, 21 exact minor-space dimension and moment calculations, the chart inequality on small dimensions, 1,796 power factorizations of actual shortcut prefixes, 6,000 circuits, the pruning inequality for all largest-child sizes through 50 with $1\le H\le16$, and 36 examples attaining the tree exponents. These checks test finite instances. They cannot establish (1) or the imported theorems.

| Question | Verdict |
|---|---|
| Does the exponential number of exceptional scale intervals persist here? | **[P]** The rectangular determinant construction gives a polynomial bound on separated scales. |
| Does a short-period binary description evade the bound? | **[P]** Equations (1)–(2) exclude it when the total piece count or the indicated defect is too small. |
| Does a large odd peak or large LCM force many large valuations? | **[R]** The proposed inequalities allow a small number of very large jumps. |
| Is $m_3>0$ for every nontrivial positive integer cycle? | **[H]** Open here. A positive lower bound on any source of ternary triple splits, or a contradiction to the common denominator being one, would add information absent from the present inequalities. |
| Are a quadratic logarithmic bound or a power of $K$ established? | **[H]** No. The near-linear result in §6 uses an additional uniform hypothesis. |

---

## Part II — Wave 208-Astra-B (`Test 533`): Tightened $N^7 \Rightarrow 1/7$ Exponent for Cycles & Divergent Orbits, Unconditional Superlinear Factor Complexity ($P(N,n)/n \to \infty$), Non-Automaticity / Non-Morphic Parity Exclusion, and 2-Adic $\Phi_1(x_0)$ Rigidity

# Complexity and 2-adic rigidity of nonrepeating shortcut trajectories

## Results at a glance

**[P]** For every fixed positive integer start with a nonrepeating $3x+1$ trajectory, the following bounds hold as the observation length grows.

| Object | Necessary behavior |
|---|---|
| [P] Circuits and pieces of period at most $X^\eta$, fixed $0\le\eta<1$ | At least a constant times $\log X\,(\log X/\log\log X)^{1/7}$. The same exponent holds on primitive cycles with $X$ odd vertices. |
| [P] Number of distinct $n$-factors in the first $N$ letters | Divided by $n$, it tends to infinity whenever $N/n\to\infty$. This excludes Sturmian, linear complexity and all automatic sequences. |
| [P] Morphic parity | No coding of a nonerasing prolongable substitution of reachable spectral radius greater than one, even with finite initial shifts. |
| [P] Parity integer | Irrational, with an exact precision test against eventually periodic streams. A positive proportional excess of matched bits beyond preperiod plus period infinitely often implies transcendence. |
| [P] Pure gaps 1 and 2 | Ordered energy $O(T^{\log_2 6})$ on $T$ odd states. A ceiling $O(j^p)$ requires $p\ge\lambda/H_2(\lambda-1)$ with $\lambda=\log_2 3$. |

**[R]** The scale improvement uses that the row change at 2 moves only occurrences of one row. The factor bound uses a different mechanism and does not provide an effective rate. The one-sided ternary tree has an initial boundary. Zero progressions on a binary cycle cannot simply be carried over. **[H]** The existence of a divergent orbit, exclusion of all polynomial ceilings and unconditional transcendence or non-Liouville status of the encoding remain open here.

**[P] Conventions.** $T$ sends even $x$ to $x/2$ and odd $x$ to $(3x+1)/2$. Write $x_j=T^j x_0$, $\omega_j=x_j\bmod2$, and
$$
 m(x_0;X)=\#\{0\le j<X:\omega_j=1,\ \omega_{j+1}=0\}.
$$
The final comparison uses the next bit even when it is outside the prefix. A period $b\ge1$ means agreement at distance $b$ wherever both positions belong to the factor. It need not divide the length. Cycle counts are circular and use one least lap. Inserting the skipped even steps gives ordinary Collatz iteration, so divergence and cycle correspondence are unchanged. On a positive integer orbit nonrepetition is equivalent to tending to infinity by determinism and finiteness of bounded sets. The same convention applies to the positive trajectories of the comparison maps. Unbased logs are natural, heights of rationals are maximum absolute numerator and denominator in lowest terms, and all indices begin at zero.

**Evidence key.** [P] denotes a proof, including a proof using named classical theorems. [C] denotes a finite exact computation. [R] marks a failed inference or a limitation demonstrated by the argument or controls. [H] marks an unsettled claim. A tag governs the ensuing argument, displays and table until the next tag. The determinant argument develops the earlier rectangular-minor construction. The width, ternary branching and return-game arguments are included to specify exactly which previous inputs are used. The cited research manuscripts give provenance for methods, with the required deductions given here.

## 1. A seventh power in the separated scale bound

**[P] Theorem A.** Write
$$
 F(X)=\log X\,(\log X/\log\log X)^{1/7}.
$$
Fix $0\le\eta<1$. Every partition of the first $X$ shortcut letters of a nonrepeating positive integer trajectory into factors, each having some period $\le X^\eta$, has $\gg_\eta F(X)$ parts for sufficiently large $X$ (onset may depend on the start). In particular $m(x_0;X)\gg F(X)$. The same bounds hold on a primitive positive cycle with $X=K$ odd vertices, using its entire circular shortcut word and periods $\le K^\eta$. Constants here are asymptotic. There is no claim of optimality or numerical onset.

**[P] A1. Reduction to integers.** The proof also works for fixed odd multiplier $q\ge3$ and fixed odd offset $d_0$ on positive paths. At each even input halve, and at each odd input use $(qx+d_0)/2$. With $u_i$ ones before position $i$, a length $J$ word acts by
$$
 2^J x_J=q^{u_J}x_0+d_0 Q,\qquad
 Q=\sum_{i<J:\,\omega_i=1} 2^i q^{u_J-u_{i+1}},
$$
by appending letters. For $q=3,d_0=1$, $x_t+1\le(3/2)^t(x_0+1)$. Generally replace 1 by a positive $c\ge |d_0|/(q-2)$ in the shift and 3 by $q$ in the base.

On a cycle start at the odd minimum $M$. With $S$ shortcut steps and $K$ odd steps,
$$
 0< |S\log 2-K\log q|=\left|\sum_{\rm odd}\log(1+d_0/(qx_i))\right|\ll_{d_0,q} K/M
$$
when $M$ is large, so $S=O(K)$. The fixed-base [Baker–Wüstholz theorem](https://assets.cambridge.org/97805218/07999/excerpt/9780521807999_excerpt.pdf#page=6) bounds a nonzero integer combination of the two fixed real logarithms below by a negative power of $\max(2,K,S)$, as the bases are positive algebraic and multiplicatively independent. Thus $\log M=O(\log K)$, also true for bounded $M$. The open path requires none of this input.

Take a fixed integer $a\ge4$ with $\log_2(q/2)<(a-1)/4$, e.g. 4 for tripling. Use disjoint intervals $[t,at)$, $t=a^j$, $X^{(1+\eta)/2}\le t\le X/a$. Write $L=(a-1)t$, $y=x_t$, $Y=x_{at}$. Then $\log_2 y\le L/4$. Within this interval restart prefix counts at zero and put $W_i=2^i q^{u_L-u_i}$. Suppose it is covered consecutively by at most $r$ exact positive powers of templates of length $\le X^\eta$, where $1\le r\le\log X$. For a template of length $b$ and weight $v$ put $c_b=d_0 Q/(q^v-2^b)$, indexed by the actual template. Its numerator and denominator have log size $O_{q,d_0}(b)$. On each copy the shifted state $x+c_b$ is multiplied by $q^v/2^b$. Telescoping gives
$$
 q^{u_L}y+\sum_{[i,j)} c_b(W_i-W_j)-2^LY=0.                  \tag{1}
$$
Clear denominators, keep the endpoint terms separate and drop zero terms. Split into minimal nonempty zero sums. Their closed time spans cover $[0,L]$ since the sum to the left of any interior cut of a piece $[i,j)$, before clearing, is $W_i(x_{t+i}+c_b)\ne0$. Equality would give a return after one template, impossible also on a cycle since the interval is shorter than a lap.

Use the component containing the initial term if its span is at least $L/2$. Otherwise choose another component of span at least $L/(4r+4)$ by coverage. Call the span $T$. Divide through by the common endpoint powers $2^{\min i}q^{u_L-u_{\max i}}$, then remove a latest term, choosing the $Y$ term if present. The remaining $n\le 2r+1$ terms satisfy
$$
 z_i=c_i2^{a_i}q^{b_i},\quad c_i\in\mathbb Z\setminus\{0\},\quad
 0\le a_i,b_i\le T,\quad a_1=0,\quad 2^T\mid\sum z_i,\qquad
 R=T\log 2-\sum_i\log|c_i|\ge c_* T.                           \tag{2}
$$
Here $a_i,b_i$ are local exponents only. No nonempty subsum vanishes. Indeed the change of prefix weight is at most $T$, the coefficient cost is $O(r^2 X^\eta)=o(T)$ plus at most $\log y\le T(\log2)/2$ when present. Take $c_*=(\log2)/3$. One term is impossible by divisibility.

**[P] A2. Lattice and height.** Fix $\gamma>0$. We show that for $N\to\infty$, $N^7\log N\le c_0\log X$, relations (2) with $2\le n\le N$ and $X^\gamma\le T\le X$ cannot occur at $B=\lceil C_0 N^7\rceil$ spans with consecutive ratios $\ge N^{40}$. First choose $C_0$ sufficiently large, then $c_0$ sufficiently small, depending only on fixed parameters.

For one relation put
$$
 \alpha_i=\log|z_i|,\quad \rho_i=-b_i\log q,\quad
 \sigma_1=-T\log2,\quad\sigma_i=-a_i\log2\quad(i>1).
$$
Use the lattice of columns $w$ with $q^{b_i}2^{a_i}\mid w_i$ and $2^T\mid\sum_i w_i$. At 2 the row system replaces row 1 by the sum, retaining the others. At primes dividing $q$ use coordinate rows, with log weights $\rho_i$ split proportionally to $v_p(q)\log p/\log q$ (normalized by $|p|_p=p^{-1}$). In the real norm $\max |w_i|e^{-\alpha_i}$ its scaled covolume is $e^R$ by the Chinese remainder theorem and unimodularity at 2. For the logarithms $u_1\le\cdots\le u_n$ of the successive minima, Minkowski's second theorem for a full lattice and the symmetric unit cube of volume $2^n$ gives
$$
 R-\log(n!)\le\sum u_i\le R,\quad u_1\le0,\quad
 \sum |u_i|\ll T.                                                 \tag{3}
$$
For the last inequality a vector of norm $\le e^{-s}$ is supported on indices with $\log|c_i|\ge s$ by divisibility. Count independent vectors and integrate over $s>0$. The sum of the negative parts is at most $\sum\log|c_i|$.

There is a gap $g=u_{k+1}-u_k\ge R/(4n^2)$ with $u_k\le R/(2n)$ and $u_{k+1}>0$, by considering the interval $[R/(4n),R/(2n)]$ in (3). Indeed $u_n\ge (R-\log(n!))/n>R/(2n)$ uniformly for large $X$. The first $k$ independent minimizing columns span a space $U$ containing $z$ by the gap. Its primitive maximal-minor height satisfies
$$
 \log H(U)\ge R/2-\log(n k!).                                    \tag{4}
$$
To verify this, on $U$ choose a coordinate row basis containing row 1. Join every other row, including the extra sum row, to its basis support. The sum row is connected to row 1 since otherwise projecting the identity expressing that row onto the component of 1 yields a forbidden zero subsum at $z$. A shortest path has form $f_0,e_1,f_1,\ldots,e_l,f_l,s$ from row 1 to the sum. Keep the basis outside the path and adjoin the $e_i$. Either $f_0$ or $s$ completes these $k-1$ rows to a basis by triangularity on the chordless path. For the resulting determinants $A,D$ on minimizing columns, the reduced numerator of $D/A$ has magnitude $\le nH(U)$ by expansion. Thus
$$
 (nH(U))^{-1}\le |A|\prod_{p\mid q}|A|_p\,|D|_2\le k!\exp(ku_k-R).
$$
The first bound follows by inserting $|A|_2$ and applying the product formula to the integer $A$. The second uses the entire $2^T$ divisor and at most the total coefficient cost. This proves (4).

In pivot order at infinity one may take independent lattice columns $h_j$ preserving the minimizing flags with
$$
 |(h_j)_i|\le e^{\alpha_i+O(n)}\min(e^{u_i},e^{u_j}).           \tag{5}
$$
Here the distinguished label 1 always means the original row replaced at 2, independently of pivot order. Row data follow their labels and $u_i$ on rows denotes the minimum assigned by pivot order, called $u(i)$ below. Indeed eliminate the minimizing columns successively in scaled coordinates, pivoting at the largest remaining entry. Each step at most doubles the sup norm, and residual $v_j$ vanishes on earlier pivot rows. From column $j$ subtract integer multiples of earlier original columns in descending order to leave $v_j+\sum_{l<j}\theta_l v_l$, $|\theta_l|\le1/2$, by rounding. This proves (5). Set $p=n-k$. On $p$ columns with integer multipliers $\le H$ in absolute value in this basis, real row weights are $w_i=\alpha_i+u(i)$ with error $O(n+\log(2H))$ per row. If the first column uses only the first $k$ vectors, the minor on the last $p$ pivot rows saves an additional $g$. The finite bounds hold without errors.

**[P] A3. Products of minors.** Let $V_d$ be the span of products of $d$ maximal minors on an $n$ by $p$ variable matrix. It is invariant under invertible rational row changes and transforms under right multiplication by $C$ by $\det(C)^d$. For any integer $D_0\ge100n^2$ some $d\in[D_0,2D_0]$ has a basis of products at least half of which contain $\gg d/n^2$ copies of the last-row minor. Here and below this means the one minor on all last $p$ rows.

Indeed restriction to the chart $[I_p;Y]$ is injective by covariance. With $b=p(n-p)$ and $l=\min(p,n-p)$, the dimension $f$ satisfies
$$
 (1+\lfloor D_0/(n-1)\rfloor)^b\le f(D_0)\le f(2D_0)\le {2D_0 l+b\choose b}.
$$
On this chart all minors of $Y$ and 1 occur up to sign. For each monomial in the indicated box, on each northwest to southeast diagonal group entries with exponent at least $j$ into a diagonal leading term of a minor for each layer $j\ge1$. Row-major lexicographic order gives that leading term. At most $D_0$ factors are used, padding with 1. The upper bound counts monomials by total degree. Its ratio to the lower bound is at most $32^b$ by $b\ge nl/2$ and the elementary binomial bound. Split the interval into $6b$ nearly equal integer intervals. Some right endpoint $d$ and interval length $s\gg d/n^2$ give $f(d-s)\ge f(d)/2$. Multiply a product basis by the special minor to power $s$ and extend.

For a uniform product basis member let $t_i$ count its occurrences of row $i$. In any such basis and its own coordinates,
$$
 {\bf E}t_i=pd/n,\qquad
 {\rm Var}\left(\sum v_i t_i\right)
 =\frac{p(n-p)d(n+d)}{n(n^2-1)}\sum_i(v_i-\bar v)^2.          \tag{6}
$$
For completeness put $D_{ij}=\sum_a X_{ia}\partial_{ja}$ and $E_{ab}=\sum_i X_{ia}\partial_{ib}$. The former preserve the space by row substitution and the latter act by $d\,{\bf1}_{a=b}$ by column covariance. Row counts diagonalize $D_{ii}$ and their joint multiplicities are permutation invariant. Their sum is $pd$. With normalized trace $\tau$, for $i\ne j$ cyclicity and commutators give
$\tau(D_{ij}D_{ji})=\tau(D_{ii}[D_{ij},D_{ji}])={\bf E}(t_i^2-t_it_j)=b_0$.
Thus the variance is $b_0\sum(v_i-\bar v)^2$. The second derivatives cancel in
$\sum D_{ij}D_{ji}=\sum E_{ab}E_{ba}+(n-p)\sum D_{ii}$.
Taking traces gives $(pd)^2/n+(n^2-1)b_0=pd^2+(n-p)pd$, proving (6).

**[P] A4. Counting the displaced rows.** Assume the $B$ spans exist, ordered increasingly. Use subscripts $j$ for their blocks. Take $W=X^2$, $D_{0,j}=\lceil W(n_j/N)^4/T_j\rceil$ in A3, so
$$
 W(n_j/N)^4\le d_j T_j\le 3W(n_j/N)^4.
$$
Take two tensor product bases of $\bigotimes V_{d_j}$ of common size $\mathcal D$. The input basis uses ordinary rows with the special copies from A3. The output basis uses the rows at 2. For either list of row counts define
$$
 A=\sum w_i t_i,\quad C=\sum\rho_i t_i,\quad E=\sum\sigma_i t_i,
 \quad D=A+C+E,\qquad Z=\sum_j T_j\log2\,t_{j,1}.
$$
Unsubscripted sums here include all blocks. Row 1 in $Z$ always denotes the original label, replaced on output by the sum. Use the same numerical weights on both lists. Write $\mu={\bf E}Z$ and $s_0=W\sqrt{B/N}$.

The two means of $D$ are nonpositive by (3), and on either basis
$$
 {\rm Var}(D)+{\rm Var}(Z)\ll s_0^2,\qquad {\bf E}(Z-\mu)^4\ll s_0^4.             \tag{7}
$$
Indeed the coefficients of $D$ in a block are $\log|c_i|+u(i)-{\bf1}_{i=1}T_j\log2$, with $\ell^1$ norm $O(T_j)$ by (3). Equation (6) gives variance $O((d_jT_j)^2/n_j)=O(W^2/N)$ for each statistic per block. The fourth moment follows by independence, since each centered block contribution to $Z$ is $O(W)$, so the sum of its fourth moments is $O(W^2s_0^2)$ and the paired terms are $O(s_0^4)$.

Retain input products with $D\le L_0s_0$, $Z\le\mu+L_0s_0$ and at least $B/4$ blocks containing the special copies. For a sufficiently large fixed $L_0$ this retains at least half by (7) and independence of the marks, each of probability at least $1/2$. On restricted columns their total saving is $\ge c_1 BW/N^4$ by A2–A3. Partition these inputs by the two intervals of length $s_0$ on a fixed grid containing $A,C$. Write $a,c$ for the respective upper endpoints. In such a box request only outputs with
$$
 E'\le -a-c+L_1s_0,                                                \tag{8}
$$
where $L_1$ is a large constant. Primes denote output statistics.

Here is the rank saving. In expanding an input in output rows, every occurrence of row 1 is either kept as the sum or moved to another row, by substitution of row 1 as sum minus the others. All other occurrences stay fixed. Expansion into the chosen output basis preserves each multidegree, since the basis consists of multihomogeneous products. Thus for any nonzero transition
$$
 \delta=Z-Z'\ge0,\quad E'-E\le\delta,\qquad
 |A-A'|+|C-C'|\ll\delta.                                          \tag{9}
$$
The last bound uses the $O(T_j)$ range of each weight in a block. If an output violates (8) and is reached from the box, then
$$
 (L_1-L_0-2)s_0<\delta\le L_0s_0+\mu-Z'.
$$
For that output the number of possible boxes is $\ll(1+L_0+|\mu-Z'|/s_0)^2$ by (9). Summing over outputs with $\mu-Z'>(L_1-2L_0-2)s_0$, the fourth moment in (7) bounds the total number of bad output and box pairs by $O_{L_0}(L_1^{-2})\mathcal D$ for $L_1>4L_0+10$. Choose $L_1$ so this is $\le\mathcal D/4$. This counts each forbidden coefficient only once per box even when many input products reach it.

There are at most $J\ll(1+BNW/s_0)^2$ boxes by the weight ranges. In one box the number of inputs exceeds the number of reachable bad outputs by at least $\mathcal D/(4J)$. Within its input span the rank of projection onto **all** bad outputs is bounded by this latter count of reachable ones. Consequently its intersection with the full good output span has dimension $\ge\mathcal D/(4J)$.

Take a nonzero integer polynomial $P$ in this intersection with integer expansions on both sides and log coefficient sizes at most
$$
 (BN\log(2X))^{O(1)}\sum_j d_j.                                   \tag{10}
$$
Indeed equate ordinary polynomial coefficients in the two lists. The matrix has $\le2\mathcal D$ columns and nullity at least $\mathcal D/(4J)$. Its log entry bound is $O(N^2\sum d_j)$ by determinant expansion, and $\log\mathcal D\le\sum n_j^2\log(d_j+1)$. Keep independent rows. For $U_0$ columns, rank $V_0$ and entry bound $H_0\ge1$, the integer box $[0,M]^{U_0}$ has at most $(3U_0H_0 M)^{V_0}$ images for $M\ge1$. Take $M=(3U_0H_0)^{8J+1}$ with integer $J$ an upper bound on the box count and subtract two inputs. Independence of each list ensures $P\ne0$. No height bound on a straightening matrix is needed.

**[P] A5. Contradiction on binary lines.** Substitute in each block a first column $v_j+Z_j^*w_j^*$ and $p_j-1$ further columns, initially using integer combinations of (5) with multipliers in $[0,2d_j]$, restricted to the first $k_j$ for $v_j$. All coefficients of $\prod (Z_j^*)^{i_j}$ with
$$
 \sum i_j/d_j\le 2B\epsilon,\qquad\epsilon=c_2/N^4              \tag{11}
$$
vanish. In fact finite log bounds sum to at most $c-a-c+L_1s_0$ by (8) and the input bound $C\le c$. The real log bound is at most
$$
 a-c_1 BW/N^4+O\left(W\sum i_j/d_j\right)+(BN\log(2X))^{O(1)}\sum d_j.
$$
Each determinant is linear in the first column, so at most $i_j$ savings of size $g_j=O(T_j)$ can be lost. The last error covers determinants, multipliers, summation and (10), and is $o(BW/N^4)$ since $T_j\ge X^\gamma$. Now $s_0/(BW/N^4)=N^{7/2}/\sqrt B$. Choose $C_0$ large and $c_2>0$ a small reciprocal integer. The product formula gives the vanishing. Interpolation in each multiplier (degree $\le d_j$) extends it to arbitrary rational columns with $v_j\in U_j$.

Choose in each block an invertible small integer frame such that every $p_j$-subset of its columns is transverse to $U_j$ and $P$ is nonzero on every joint selection. Multiply these conditions as polynomials in the entries, using determinants for transversality. Each factor is nonzero because the selected columns are free, and there are at most $O(B2^{BN})$ factors. Interpolation up to the total degree gives entries of log size $O(BN+\log X)$. In one block the vector of determinants $A_I=\det[U,\text{frame}_I]$ in any fixed basis of $U$ has projective log height $\gg T_j$ by (4). Indeed it is the signed complementary minor vector after invertible substitution. Reversing by minors of the integer adjugate costs $O(n^2(BN+\log X+\log n))$ in log height by expansion, negligible here.

Join $p$-subsets by a single exchange. On a spanning tree the product of heights of adjacent ratios dominates the vector height, by clearing all edge denominators and using root paths. Thus some adjacent ratio has log height $\gg T_j/2^{n_j}$. Keep the shared columns, varying the remaining one as a binary linear combination of the two alternatives. The transversality determinant vanishes at a rational binary point of that log height. The joint restriction $P_*$ is nonzero by the frame choice, of separate binary degrees $d_j$. At each point the varied column is in $U_j$ modulo the shared columns. Subtracting their constant combination preserves every minor throughout a directional expansion. Therefore (11) kills all partial derivatives of that weighted order at the tuple, by taking arbitrary directions in each pair.

Apply [Evertse–Ferretti, Proposition 12.1, (12.3)–(12.6)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=40) with ambient dimension 2, $B\ge2$ blocks, $0<\epsilon\le1$, hyperplanes the rational lines of those points and grids of multiples of a representative of size $2/\epsilon$. For a nonzero multihomogeneous polynomial it gives a nonzero divided partial of order (11) at nonzero grid representatives if
$$
 d_j/d_{j+1}\ge2B^2/\epsilon,\qquad
 d_j\log H_2(P_j)\ge(3B^2/\epsilon)^B(\sum_l d_l+\log H_2(P_*)).
$$
Here $H_2$ is primitive Euclidean height. Homogeneity removes the choice of multiples. The first ratio is $\ge N^{36}/3$. The second left side is $\gg W/(N^4 2^N)$, while the parenthesis is $\ll(BN\log(2X))^{O(1)}BW/X^\gamma$ by (10) and the frame bound, expanding each substituted determinant in coefficient 1-norm. Since $B\log(3B^2/\epsilon)+N\log2+O(\log(BN\log X))<(\gamma/2)\log X$ for small $c_0$, the hypotheses hold. This contradiction proves A2.

**[P] A6. Counting.** Take $r=\lfloor c_3(\log X/\log\log X)^{1/7}\rfloor$, $N=2r+1$, $\gamma=(1+\eta)/4$. Each cheap interval in A1 gives a span in $[L/(4r+4),L]$ within the required range. Greedily skipping $\lceil45\log_a N\rceil$ indices between chosen cheap intervals ensures the required separation. Thus $O(C_0 N^7\log N)$ intervals are cheap, less than half of $\gg_\eta\log X$ intervals for sufficiently small $c_3$, also ensuring the size hypothesis. A partition restricts to these intervals with at most its original count plus twice the number of intervals plus one pieces in total. Each restricted periodic piece splits into whole copies of a rotated template and at most one shorter leftover. This proves Theorem A. Cutting the circle at the minimum costs at most one additional piece. The number of constant runs is at most $2m+2$ with the stated convention, and $2m$ on a nonconstant lap.

**[R] Scope.** The gain from eight to seven comes from (7)–(9), replacing a full row-weight deviation by the displacement of a single row. The onset for prefixes must allow dependence on the start. If $y$ diverges then $2^X y$ has a zero prefix of length $X$. This proof gives no lower bound on the necessary number of scales in other constructions.

## 2. Repetitions, drift and superlinear complexity inside prefixes

**[P] B1. Exact local law.** Equal parity bits cause a difference to lose exactly one factor of 2 per step, since $q$ is odd. Different bits mean an odd difference. This works on $\mathbb Z_2$. Thus the number of matching bits from times $i<j$ is exactly $v_2(x_j-x_i)$, with infinity for identical states. The longest factor of period $b$ at $t$ has length
$$
 L_b(t)=b+v_2(x_{t+b}-x_t)
       =v_2((q^v-2^b)x_t+d_0Q_b),                             \tag{12}
$$
using the first $b$ letters there. This is an equality computable from $x_0,t,b$, including when the mismatch is immediate after the template. For $q=3,d_0=1$, a distinct pair gives
$$
 L_b(t)\le b+\lfloor\log_2|x_{t+b}-x_t|\rfloor
 \le b+\lfloor\log_2((3/2)^{t+b}(x_0+1)-1)\rfloor .
$$
More sharply the positive difference is at most $((3/2)^b-1)(x_t+1)$ and a negative difference has magnitude $\le(1-2^{-b})x_t$. Constant runs of zeros have length $v_2(x_t)$ at an even state, and runs of ones have length $v_2(x_t+1)$ at an odd state since $T(x)+1=3(x+1)/2$. The start $2^r-1$ attains the latter for every $r\ge1$. Equal length-$n$ factors also give $q^v\mid x_{j+n}-x_{i+n}$, with $v$ the number of ones.

**[P]** For the rest of §2 assume a nonrepeating positive trajectory. Let $P(N,n)$ count length-$n$ factors wholly in the first $N$ letters, $p(n)$ those anywhere. If $j$ is the first repeated start of an $n$-factor then $2^n\le|x_j-x_i|$ for some $i<j$, so for $q=3,d_0=1$
$$
 P(N,n)\ge\min\left(N-n+1,\max\left(1,1+\left\lfloor
 \frac{n-\log_2(x_0+1)}{\log_2(3/2)}\right\rfloor\right)\right),\quad N\ge n.
$$
In particular no long square at the very beginning is possible, since $L_b(0)\le b\log_2 3+O_{x_0}(1)$. More generally the excess matching length after a first template is $\le (\log_2(3/2))(t+b)+O_{x_0}(1)$. The coefficient is below one for tripling but above one for 5 and 7. The bound grows with the starting time, so it does not exclude unbounded run lengths at late positions. It gives no general lower bound on repetitions required of an orbit.

**[P] B2. Summable error for tripling.** On a nonrepeating orbit the map at every fixed time is injective on the orbit. For starts in $[2^j,2^{j+1})$ the first $j$ letters distinguish starts by (12). Those with at most $3j/5$ ones have endpoint $\ll_{d_0}(j+2)3^{3j/5}$ by A1. The other words number at most $(5/2)^j(3/2)^{-3j/5}$ by weighting by $(3/2)$ per one. Both exponential bases are below 2 by fifth powers. Consequently $\sum 1/x_t<\infty$, and with $s(t)$ the prefix weight,
$$
 x_t=(c+o(1))3^{s(t)}2^{-t},\qquad
 c=x_0\prod_{i:\omega_i=1}(1+d_0/(3x_i))\in(0,\infty).
$$
In particular $\lambda s(t)-t\to+\infty$, where $\lambda=\log_2 3$. If $g=\limsup(\lambda s(t)/t-1)$, the same first-repeat argument gives $\liminf j/n\ge 1/g$, with $1/0=\infty$. This summability proof uses the strict inequality $1/2<1/\lambda$. An estimate for the density of starts missing a floor does not give a return-time estimate along a specified orbit. The earlier lower bound $.059308$ on a supremum of density exponents is neither an endpoint estimate nor a pointwise complexity bound.

### B3. A stronger local theorem

**[P] Theorem B.** For every fixed start with a nonrepeating positive orbit, for any integers $N=N(n)$ with $N/n\to\infty$,
$$
 \boxed{\displaystyle P(N,n)/n\longrightarrow\infty.}
$$
This holds for all fixed odd $q\ge3,d_0$ as above. In particular $p(n)/n\to\infty$. Conversely a bounded ratio $N/n$ precludes this conclusion just by counting positions. The proof uses the finite language argument of [Weaver, §§3–8](https://rstation.ai/problems/collatz/papers/173), specialized and derived below, with an additional count of returns below the scale to obtain the prefix assertion. The constants are qualitative.

**[P] Isolating one passage.** Suppose $P(N,n)\le An$ along a subsequence, $A$ fixed. Of the possible starting times $0,\ldots,N-n$, at most $An$ have $x_t<2^n$, by distinct states and (12). Start a passage at the first time the state reaches or exceeds $2^n$, and end each at the first subsequent state below $2^{n/2}$, or at truncation. Start a new passage only after such an end. Eventually $x_0<2^{n/2}$. Each launch costs $\gg_q n$ distinct times below $2^n$ since growth of the shifted state is bounded by $q/2$. Only $O_{A,q,d_0}(1)$ passages can launch. Outside these passages all states are below $2^n$. Hence one passage, excluding a possible low end, gives words of lengths $T$ with $T/n\to\infty$, start $y$ satisfying $\log_2 y=n+O(1)$, states $\ge2^{n/2}$ throughout and local factor count $\le An$. Use only whole steps in this passage. We show this impossible.

**[P] Compressing the finite word.** At order $k$ use the directed graph of $k$-factors, edges the $(k+1)$-factors with their prefix and suffix. The number of branching vertices is $p_w(k+1)-p_w(k)+D_k$, where at most the final vertex lacks an exit, so $D_k\le1$. Also $p_w(k)\le p_w(n)+n-k$ for $k\le n$ by right extension except at the end. Summing from $\lceil n/2\rceil$ to $n-1$ gives some such $k$ with bounded branching. Mark those branches and the final vertex, $b=O_A(1)$ marks in all. The walk stops at the start of the last $k$-factor. An unmarked stretch has no repeated vertex, since its continuation is forced until a mark. Thus the initial path and each mark-to-mark arc have length $O_A(n)$, and the arcs have at most $2b$ labels, determined by their first edges. Read one letter per traversed edge.

Pass to a subsequence with fixed labeled graph of arcs and limiting ratios of their lengths to $n$. Long arcs have lengths $\ge an$ for some fixed $a>0$, short arcs have maximum length $l=o(n)$ (use 1 if absent). In a string of short arcs, after fewer than $b$ initial arcs either the string ends or a periodic part extends to the end of the string. Indeed take the first repeated mark among the first $b+1$ visits if available. The two equal $k$-words at distance $\le bl$ give a periodic interval of length at least $k$ starting at its first visit. Slide the $(b+1)$-visit window by one at a time. The resulting intervals overlap in at least $k-(b+1)l\ge2bl$ letters and have periods at most $bl$. Their periodic extensions agree, since a common interval of length at least the sum of two periods makes each extension have the other period by testing all residues. This covers the rest of the string and at least $k-bl$ letters beyond it, also for a shorter string with a repeat. The entry phases come from boundedly many simple loops, and exit phases are determined by the terminal mark since the following $k-bl$ letters determine any such extension. All counts are uniform in $n$.

For a word $W$ write its inverse affine action as $I_W(z)=g_W+\lambda_W z$ with $\lambda_W=2^{|W|}q^{-|W|_1}$ and $g_W=-(d_0/q)\sum_{i:\,W_i=1}2^i q^{-|W_{[0,i)}|_1}$. A periodic phase has a rational fixed point for its period, of odd denominator and log height $O_{q,d_0}(bl)=o(n)$, by A1. It realizes that parity phase by iterating the inverse branches. If the periodic part starts at time $O(n)$ after $y$, its length is $O(n)$ since its start state is $2^{O(n)}$ but $\ge2^{n/2}$, hence differs from the fixed point, and clearing its odd denominator in (12) bounds the agreement.

Remove the initial path and first short string as $W_*$. Then group each long arc with its following short string. If no long arc occurs, $W_*$ would already exhaust $T-k$ steps in $O(n)$ time, impossible. More generally, a final group among any fixed number would exhaust the walk in $O_J(n)$ time. By induction $W_*$ and the first $J$ groups have length $O_J(n)$ for each fixed $J$, and hence all exist eventually since $T/n\to\infty$. Group $j$ is $UV$, where $U$ contains the long arc and bounded initial short part, $V$ the periodic part. With entry and exit fixed points $P,Q$ (zero for empty $V$), $I_V(Q)=P$. Thus
$$
 I_{UV}(z)=R+\lambda_{UV}(z-Q),\qquad R=g_U+\lambda_U P.
$$
The pairs $(R,Q)$ lie in a bounded list of log height $O_A(n)$, independent of $J$.

**[P] Arithmetic contradiction.** Use places $\mathcal S=\{\infty,2\}\cup\{p:p\mid q\}$ and $M_j=2^{t_j}q^{-s(t_j)}$ where $t_j$ starts group $j$ (first group indexed by zero), counting from $y$ and restarting $s$. Clear all phase denominators by a common product $\delta$ of log size $o(n)$. Put $Y_0=\delta(y-g_{W_*})$ and include $\delta R,\delta Q$ for every label in a fixed-size list $Y$. These are $\mathcal S$-integers of height $\le2^{C n}$ for a fixed $C$ before choosing $J$. Telescoping gives
$$
 Y_0-\sum_{j<J}M_jY_{R_j}+\sum_{j<J}M_{j+1}Y_{Q_j}
     =\delta M_J x_{t_J},                                       \tag{13}
$$
where states here are relative to $y$. Writing $M(t)=2^t q^{-s(t)}=y\prod_{i<t:\omega_i=1}(1+d_0/(qx_i))/x_t$, every inverse slope up to time $O_J(n)$ is $\le 2^{n/2+o(n)}$ by the product formula for the trajectory, since the accumulated real log correction is $O_J(n2^{-n/2})$. The term $M_j g_U$ is a sum of $O_J(n)$ such slopes times $-d_0/q$, and $M_j\lambda_U P=M(t_j+|U|)P$, with both phase anchors of magnitude $\le 2^{o(n)}$. The initial constant uses the same sum formula. Therefore $|Y_0|=2^{n+o(n)}$ and every other individual left term of (13) is at most $2^{n/2+o(n)}$ in absolute value.

Use [Schlickewei's Subspace Theorem in the form of Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2). In dimension $\ge2$ fixed independent algebraic forms at each of finitely many places including infinity, one basis per place, put integer vectors with product of all absolute values $\le\|\mathbf x\|_\infty^{-\epsilon}$ in finitely many proper rational subspaces for fixed $\epsilon>0$. For $\mathcal S$-integers use projective height on the right, by dividing through to a primitive integer vector. The removed scalar has product of norms on $\mathcal S$ at least one.

By diagonal extraction stabilize each fixed group label, all normalized exponents of the $M_j$ at primes in $\mathcal S$, and $\alpha_i=\lim n^{-1}\log_2 |Y_i|$, taking zero coordinates identically zero or eventually nonzero. For identically zero coordinates use $\alpha_i=-\infty$. All other rates are finite by the height bounds. Also stabilize every test of a fixed finite multiplicative word in slopes being a given positive constant $\mathcal S$-unit (countably many tests). Quotient the group of these sequences by constant units, using eventual equality. This group is torsion-free by positivity. For each class take a representative, forming a rational algebra of finite sums, with products of representatives equal to representatives up to constant factors.

Distinct classes are independent over $\mathbb Q$ on every infinite restriction. Otherwise pass to a fixed minimal vanishing subsum and divide by one term. The unit theorem cited in C2 applies to these fixed rational coefficients and finitely generated rational unit groups, forcing a constant ratio on a further infinite restriction, impossible by stabilization. Hence the algebra embeds by eventual evaluations in a field of fractions $F$ (nonzero sums are eventually nonzero). For every nonzero sum its real log growth rate $\rho$, in units of $n$ bits, is the largest rate of its terms. Indeed any exponential loss along a subsequence gives the Subspace Theorem on the vector of its distinct representatives. Use coordinate forms except at infinity, replacing a largest term's coordinate by the fixed sum, passing to one maximizing index. The forms are independent, the original product is one, and projective height is $\le 2^{O(n)}$ for fixed terms. A loss $2^{-\epsilon n}$ gives a fixed negative power and a forbidden rational relation. One term is immediate. Extend rates to quotients by subtraction.

Choose an original sublist $Z_1,\ldots,Z_r$ spanning $Y$ over $F$ of smallest size among all infinite restrictions, retaining one such restriction. It is independent on every further infinite restriction, or substitution gives a smaller spanning list. Among bases from the list maximize $\rho(\det)-\sum_b \alpha_{i_b}$ in reference coordinates, writing $Z_b=Y_{i_b}$. If $Y_i=\sum c_{ib} Z_b$, Cramer's rule gives $\rho(c_{ib})+\alpha_{i_b}\le\alpha_i$ for nonzero coefficients. Fix a common nonzero denominator $D$ in the algebra, giving $d_{ib}=Dc_{ib}$. Every term of $d_{ib}$ therefore has rate $\le\rho(D)+\alpha_i-\alpha_{i_b}$.

Multiply (13) by $D$ and substitute. In some column $b_*$ of the resulting coefficients $J_b$ a term of $d_{0b_*}$ has rate $\rho(D)+1-\alpha_{i_{b_*}}$ by the real triangle inequality on $DY_0$. All terms introduced from the other summands in that column are at least $1/2$ lower in rate. Order classes by rate, breaking ties by a translation-invariant order (embed the torsion-free group into its rational vector space and use lexicographic comparison on a basis). Thus a fixed greatest monomial $m_*$ survives in $J_{b_*}$ for every cutoff $J$.

For fixed $J$ take a free basis of the finitely generated subgroup of the supports and $M_1$, with unit lifts $\gamma$. It has positive rank since $t_1\ge an$. Write the $J_b$ as Laurent polynomials in $\gamma$ with fixed rational coefficients. Take a large integer cube $E$ of exponent vectors centered at zero so that at least half as many shifts $s$ as $|E|$ translate all supports inside $E$, possible by a fixed boundary loss. Use the vector $(Z_b\gamma^e)_{1\le b\le r,\ e\in E}$ where $b$ ranges from 1 to $r$. At 2 replace the coordinate at $(b_*,s+e_*)$, $e_*$ representing $m_*$, by the linear form with value $\gamma^s\sum J_b Z_b$ for each such shift. The replaced minor is triangular with nonzero diagonal by the greatest-term order. Keep all other forms coordinate. The original product over $\mathcal S$ is at most $2^{Cnr|E|}$ by the height bound and the unit factors. Each replacement multiplies it by
$$
 \left|D\delta M_J x_{t_J}/(Z_{b_*}\gamma^{e_*})\right|_2
 \le 2^{-t_J+C_1 n+O_J(1)}
$$
with fixed $C_1$ by integrality and the heights of $D,Z_{b_*},m_*$, since $\gamma^{e_*}/m_*$ is constant. Choose $J$ first so $Ja>C_1+2(Cr+1)$, then the cube. The product is at most $2^{-n|E|}$ eventually, with projective height $\le2^{O_{J,E}(n)}$. The Subspace Theorem forces a rational dependence on an infinite restriction. Grouping by $b$ contradicts independence over $F$ because distinct Laurent exponents are distinct classes. This proves B.

**[P]** In particular Sturmian and all linearly complex words are excluded, including every automatic word by a second route. In a coded $k$-uniform fixed point an $n$-factor is covered by two adjacent images of length $k^l\in[n,kn)$, so there are at most $|\mathcal A|^2kn$ factors. No cube or stammering hypothesis is required. More quantitatively, the least prefix length containing every $n$-factor, when used as a recurrence measure, is at least $p(n)+n-1$ and has ratio to $n$ tending to infinity. This does not force the first collision to be superlinear. A cube-free word by itself actually passes A, since every period-$b$ part has length $<3b$. Even without cube-freeness Thue–Morse, Rudin–Shapiro and regular paperfolding have limiting density $1/2$, below the tripling threshold. The first follows by pairing, the second by the recursions for signs $r_{2i}=r_i,r_{2i+1}=(-1)^i r_i$ (the two sums of $r_i,(-1)^i r_i$ transform at doubling by the two-row Hadamard matrix, giving $O(\sqrt n)$ by iterating with bounded rounding errors), the third by pairing odd parts modulo 4 at each fixed valuation then bounding the tail by its density. Baum–Sweet has density zero since the binary pattern 101 is forbidden in an accepted positive index, giving at most $O(7^{l/3})$ acceptable length-$l$ strings by disjoint triples.

## 3. Non-automaticity by comparing two completions

**[P] Theorem C.** No nonrepeating positive orbit of the fixed shortcut with odd $q\ge3$ and fixed odd $d_0$ has, even up to deletion and prepending of finite words, a parity word coded letter by letter from a nonerasing substitution prolongable on $a$ whose reachable incidence matrix has spectral radius $>1$. In particular **no integer base of automaticity survives**. The theorem covers repeated dominant components, Jordan blocks and absence of an ordinary coding frequency. It concerns the parity of one orbit, not automaticity of a basin.

**[P] Provenance.** The comparison and auxiliary construction follow the approach of [Weaver, §§3–10](https://rstation.ai/problems/collatz/papers/16/v3) and the [exponentially growing case with frequency](https://rstation.ai/problems/collatz/papers/68). Here we give the argument, using the original possibly singular matrices, a grading by substituted lengths on an orbit torus, and minimum prefix costs. No result from either manuscript is assumed. We make no priority claim.

### C1. Growth, minimum costs and convergence

**[P]** Let $h(a)=av$ and $u=h^\infty(a)$. Discard unreachable letters. Let $M$ be the row incidence matrix, $\epsilon$ the column of coded bits and $L_j=|h^j(a)|$. Replacing $h$ by a power kills all peripheral phases by Perron–Frobenius on the irreducible diagonal blocks. Reset $h(a)=av$ after powering. Write $\lambda_0>1$ for the resulting radius. Then
$$
 L_j\sim c\,j^e\lambda_0^j,\qquad
 M^j{\bf1}/L_j\to \ell,\quad M^j\epsilon/L_j\to b,\qquad \ell_a=1.
$$
Indeed the leading Jordan term of the matrix powers is a nonzero nonnegative matrix times $j^e\lambda_0^j$, with algebraic entries by spectral projection. Every letter occurs in some $h^r(a)$, so $L_{j+r}\ge |h^j(i)|$ for that letter $i$, forcing the same leading order at $a$. In particular $\ell,b$ are algebraic, $M\ell=\lambda_0\ell$, and $\sum_{j\le n}L_j=O(L_n)$.

Let $s(m)$ count ones in the first $m$ coded letters. Write $s_0(m)$ for the actual orbit count, differing by $O(1)$ under the allowed shifts. We need convergence of $\sum_m 2^m q^{-s(m)}$ in the reals. For tripling one can already obtain it from the reciprocal estimate in §2. Here is a frequency argument also covering larger multipliers. A nonrepeating positive integer orbit tends to infinity. Its log recurrence gives
$$
 \log x_n=\log x_0+s_0(n)\log q-n\log 2+
 \sum_{i<n:\omega_i=1}\log(1+d_0/(qx_i)).
$$
The last sum is $o(n)$. Hence the lower density is at least $\theta=\log2/\log q$, unaffected by a finite change at the beginning.

In fact it cannot equal $\theta$. Give a bit cost $\epsilon_i-\theta$, so the full word $h^j(i)$ has cost divided by $L_j$ tending to $b_i-\theta\ell_i$. Let $m_j(i)$ be the minimum prefix cost in this word divided by $L_j$, including empty and full prefixes. At level $j+1$ take the minimum over occurrences $h(i)=r k t$ of the normalized full cost of $h^j(r)$ plus $m_j(k)$, then multiply by $L_j/L_{j+1}$. These recursions converge to the unique fixed vector of
$$
 m(i)=\lambda_0^{-1}\min_{h(i)=rkt}\left\{\sum_{l\in r}(b_l-\theta\ell_l)+m(k)\right\}.
$$
The maps are eventually uniformly contracting in sup norm and their errors at the fixed vector tend to zero, proving convergence by iteration. Freeze a minimizing occurrence in each row. Solving the linear equations by the convergent geometric inverse gives $m=A-\theta B$ with $A,B$ algebraic and $B\ge0$. On $[L_j,L_{j+1}]$ the minimum of $(s(n)-\theta n)/L_j$ tends to the full cost $b_a-\theta$ plus the corresponding minimum over prefixes of $h^j(v)$ normalized at level $j$. By the same occurrence formula on the nonempty word $v$, the limit is $A'-\theta B'$ with $A',B'$ algebraic and $B'\ge1$. Lower density $\theta$ forces this limit to be zero since $n/L_j$ is bounded above and below there. But $\theta$ is irrational by prime factorization and transcendental by [Gelfond–Schneider](https://mathworld.wolfram.com/GelfondsTheorem.html) applied to $q^\theta=2$. This proves strict inequality and real exponential convergence. In particular the orbit itself grows at least exponentially.

**[P]** Write $z^{[r]}=\prod_{i\in r}z_i$ with multiplicities and
$$
 H_i(z)=\sum_{m:u_m=i}z^{[u_{[0,m)}]},\qquad f=(1,(H_i)_i)^t,\qquad
 (Sz)_i=z^{[h(i)]}.
$$
By decomposing the fixed word into images,
$f(z)=B(z)f(Sz)$ with a constant block 1 and entries $B_{ki}=\sum_{h(i)=rkt}z^{[r]}$ on the letter block. Start at $\alpha_i=2q^{-\epsilon_i}$. At every $S^j\alpha$ the evaluated series are subseries of the convergent positive sum at $\alpha$ in the real place, since substituted prefixes have distinct lengths. They converge at 2 by the same lengths. Both identities hold at every iterate.

We will show that any rational row annihilating $f(\alpha)$ at 2 annihilates it in the reals. This suffices. The inverse parity series for an actual orbit is $-(d_0/q)\sum \omega_i 2^i q^{-s_0(i)}$. Finite tail modifications compose this value with invertible affine maps over $\mathbb Q$ in both completions by splitting the sum. At 2 the series equals the initial state. In the reals its difference from that state, with the series subtracted, is
$$
 \lim_n x_n2^n/q^{s_0(n)}
 =x_0\prod_{i:\omega_i=1}(1+d_0/(qx_i))>0
$$
by exponential growth and positivity, also for negative offset. Thus the asserted transport is impossible.

### C2. The parameter space and the grading

**[P]** Work over $\overline{\mathbb Q}$ with fixed embeddings into $\mathbb C_2$ and $\mathbb C$. After discarding a finite prefix of the parameter orbit and taking an arithmetic subsequence, its tail is Zariski dense in a translate $V$ of a torus, mapped onto itself by the new step. Here and below changing step means taking a substitution power, multiplying the corresponding matrices and transporting the initial row through all discarded steps.

Here are details. On the stable image of the monomial map (the connected image subtori stabilize by dimension) the restriction is a surjective isogeny, hence finite. The descending closures of the tails stabilize. This closed set maps onto itself by finiteness, so its finitely many irreducible components are permuted. After taking a power the orbit from a late point in a component stays in that component, and is dense there since the finitely many translates of its closure cover the stabilized set. More explicitly, take a late point belonging to just one component. If its subsequence closure were proper, each translate would have smaller dimension than its corresponding component and could not cover that component. Every further tail is dense as well.

To see the translate assertion, take the saturated lattice of characters constant on this component (saturation follows by irreducibility). In coordinates from an integral basis extending a basis of that lattice, the frozen coordinates are rational by the actual orbit points. If a nonzero Laurent polynomial in the free variables vanished on the component, group its terms at each orbit point into minimal vanishing sums. Within each group the ratios of terms have finitely many possibilities by the [Evertse–Schlickewei–Schmidt unit equation theorem, Theorem 1.1](https://arxiv.org/abs/math/0409604). Divide by one term, using fixed nonzero algebraic coefficients, characteristic zero, and the finite-rank group generated in each coordinate by 2 and $q$. Two terms already give a fixed ratio. A finite union of character level sets therefore covers a dense orbit, forcing some nontrivial free character constant, a contradiction. In free coordinates the resulting self map is a translated monomial isogeny.

Use original letter coordinates with the following indexing convention. $S$ now denotes the powered step, and $z_0$ is the actual late center, possibly obtained by a different number of original steps. Thus $z_n=S^nz_0$ and in all subsequent estimates $L_n$ denotes the original length at the corresponding iterate. Its ratios tend to the new $\lambda_0>1$. For every Laurent monomial on $V$ the limit
$$
 \nu(\chi)=\lim_{n\to\infty} v_2(\chi(z_n))/L_n
$$
is additive on the character lattice, insensitive to fixed nonzero constants, and satisfies $\nu(S^*\chi)=\lambda_0\nu(\chi)$. Original letter coordinates have weights $\ell_i$. Split off the saturated kernel of $\nu$ with coordinates $Y$, and use $X$ on a complementary lattice of rank $r\ge1$. The $X$-weights are rationally independent. The substitution on $Y$ is finite dominant, while $X$ maps to monomials in $X$ with coefficients Laurent monomials in $Y$ times constants. The induced integer matrix on $X$ exponents is nonsingular since the full one is.

For an original prefix of length $m$, if $|h^l(a)|\le m<|h^{l+1}(a)|$ for the powered substitution, its weight is at least $\lambda_0^l$ by nonnegativity and the eigenvector identity. This gives a lower bound of order $m/(1+\log m)^e$. We use **only** that latter bound, which holds in every case, and the following uniform consequence. For every $D$ there exists $m_D$ such that for all large $n$ and $m\ge m_D$ the evaluated prefix monomial has valuation at least $D L_n$. Indeed first choose one prefix of weight $>2D$ and use positivity of the lengths for all later letters. No uniform linear lower bound in $m$ is needed.

### C3. Why algebraic coefficients cannot introduce a new functional relation

**[P]** Regard the components of $f$ as series in the $X$ characters over $k_0=\overline{\mathbb Q}(Y)$. Their supports have only finitely many terms below any given weight by C2. Such series form a field with the least-weight valuation (invert a nonzero series by factoring its leading monomial and a geometric series). Set $F=k_0(X)(f)$. Substitution maps $F$ into itself. To see this, choose a maximal independent sublist $f_0$ over the rational function field and write $f=R f_0$. The identity for $f_0$ gives $f_0=A(S^* f_0)$ with $A$ square and invertible, since a left kernel violates independence. This is a formal argument only. We do not evaluate $A$ along the orbit.

We prove that $k_0(X)$ is relatively algebraically closed in $F$. The relative algebraic closure $L$ is finite since $F$ is finitely generated (take a transcendence basis and bound degrees by the residual finite degree), and $S^*L\subset L$. Enlarge the coefficient field to $k=\overline{k_0}$ inside the series construction and put $E=kL$. The finite dominant coefficient substitution extends to an automorphism of $k$ since $k_0$ is finite over its image. Write $P$ for the integer map of the $X$ exponent lattice. The induced substitution on series is injective and rescales weights by $\lambda_0$.

The field $S^*E$ has values in $\nu(P\mathbb Z^r)$. Coset monomials for $\mathbb Z^r/P\mathbb Z^r$ are linearly independent over it by distinct valuation cosets. Since these monomials form a basis of $k(X)$ over $S^*k(X)$, base change of $S^*E$ to $k(X)$ is a field of degree $[E:k(X)]$ over $k(X)$ and equals $E$. Geometrically the normalization of the $X$ torus in $E$ is the pullback of its coefficient conjugate under the translated monomial isogeny. Indeed the map is finite étale in characteristic zero, pullback preserves normality here, and the generic algebra just computed is a field.

The branch locus is consequently the pullback of its coefficient conjugate, since étaleness is tested after this étale base change. If nonempty it has divisorial components by [purity of the branch locus](https://stacks.math.columbia.edu/tag/0BMB), applied to a finite generically separable normalization over a regular torus, with equal local dimensions by finiteness and going down. Take the squarefree Laurent equation of the union of its divisorial components, possible in the factorial Laurent ring. Pullback remains reduced and must give the same equation up to a Laurent unit. But the difference of maximum and minimum exponent weights is positive for a nonunit, unchanged by coefficient conjugation and monomial factors and multiplied by $\lambda_0>1$ under pullback. This is impossible.

A connected finite étale cover of the torus over $k$ is a torus isogeny up to translation. For clarity, embed the countable algebraically closed field $k$ in $\mathbb C$. The cover remains connected. By [Riemann existence, Milne Theorem 3.4](https://www.jmilne.org/math/CourseNotes/LECc.pdf#page=28) on the smooth complex torus, its finite connected covers correspond to finite-index subgroups of $\mathbb Z^r$, all realized by integer monomial maps by lattice bases. The isomorphism descends in the sense of existence over $k$. For finite type affine coordinate algebras, write the isomorphism and its inverse on finitely many generators with the finite supports used over $\mathbb C$. Relations and inverse identities are a finite polynomial system over $k$ (ideal memberships can include the finitely supported witnessing multipliers). Apply the Nullstellensatz. A nontrivial such cover would put a root of $cX^v$ of order $l>1$ with $v\notin l\mathbb Z^r$ in $E$, by Smith normal form. Its valuation is impossible because the weights are rationally independent and all series values lie in $\nu(\mathbb Z^r)$. Hence $E=k(X)$. Rational functions there whose expanded coefficients lie in $k_0$ descend to $k_0(X)$ by invariance under coefficient automorphisms and uniqueness of normalized coprime representatives. This proves the assertion.

Thus in characteristic zero $F$ is linearly disjoint from algebraic extensions of its base (for a finite Galois extension use trivial intersection, then take Galois closures). The finitely generated field $F$ embeds in meromorphic germs at any orbit center. Indeed polynomial combinations after clearing denominators converge on the entire polycircle of fixed free-coordinate norms because original letter norms are all $<1$. Normalize the coordinates to units. A nonzero convergent Laurent series cannot be the zero germ there. Scale its maximum coefficient norm to 1 and reduce modulo the maximal ideal. Only finitely many terms remain, giving a nonzero Laurent polynomial whose Taylor expansion at the normalized unit center is nonzero. Reduction commutes with the Taylor coefficients since all binomial coefficients for integer exponents are integral. Formal zero also implies analytic zero, by grouping the convergent terms by their $X$ exponents. This proves the embedding. Independence of $f_0$ therefore persists on adjoining any finite algebraic branch in these germs.

### C4. An auxiliary polynomial with the original matrix products

**[P]** Suppose the transported rational row $\tau$ annihilates $f(z_0)$ at 2 and has nonzero real value. Put $A_j(z)=B(z)\cdots B(S^{j-1}z)$, $A_0=I$.

Every nonzero Laurent polynomial on $V$ has only finitely many zeros among $z_n$. Indeed the minimal-subsum argument in C2 reduces infinitely many zeros to infinitely many occurrences of a nonconstant character at one fixed value. Its value is $2^{a_n}q^{b_n}$ times a fixed constant, with integer exponents satisfying linear recurrences by monomial iteration. Such hits force hits on an infinite arithmetic progression by the [Skolem–Mahler–Lech theorem](https://adamczewski.perso.math.cnrs.fr/Chapter25.pdf#page=18) for characteristic-zero recurrences, applied to both exponent differences from their values at one hit and intersecting the finite unions of progressions. This is impossible. Every arithmetic suborbit is dense since otherwise finitely many images of its smaller-dimensional closure under the finite map would cover $V$.

The generic ranks of $A_j(z)$ stabilize at some $s$ by nesting. Fix $l\ge1$ in the stable range. Restart at a late parameter so that all products of lengths $l,2l$ on the subsequent orbit have rank $s$, possible by avoidance for those two lengths. Transport $\tau$ through the restart and reindex $z_n,L_n$. Adjacent length-$l$ maps send the image of the next injectively onto their own image, by rank $s$ of the product. Thus all products of lengths multiples of $l$ have rank $s$, and intermediate lengths $\ge l$ do as well by nesting.

Use **shifted pairs**
$$
 (U_n,z_n)=(A_{n+l}(z_0),z_n),\qquad f'(z)= f(S^l z).
$$
For a variable $m$ by $m$ matrix $U$ ($m$ is the length of $f$), let $I\subset\overline{\mathbb Q}(V)[U]$ consist of polynomial relations holding eventually at these pairs. Avoidance makes it a proper ideal and permits clearing denominators. In particular $\ker U_n=\ker A_l(z_n)$ for every $n$ by rank $s$. Some minor of $U$ of size $s$ is nonzero infinitely often. Invert it and use the Nullstellensatz over an algebraic closure of the function field to get a matrix $\phi(z)$ annihilating $I$ with this minor nonzero. Its kernel equals that of $A_l(z)$ by the vanishing of all $(s+1)$-minors of the vertically stacked matrices $U,A_l(z)$, which belong to $I$. For each $P\in I$, index shifting gives
$$
 P(\phi(z) A_j(S^l z),S^jz)=0\qquad(j\ge0),                    \tag{14}
$$
since $U_{n+j}=U_n A_j(S^l z_n)$.

Choose a late center $z_*=z_{n_0}$ where $\phi$ has an analytic algebraic branch retaining that kernel and the finitely many rational expressions for $f'$ in C3 are regular. Take a primitive element of the finite separable extension for $\phi$, avoiding its discriminant and the poles and zero norms of the finitely many required nonzero elements. Specialize a simple root and apply the 2-adic implicit function theorem. There is an invertible constant algebraic $G$ with $G\phi(z_*)=U_{n_0}$ by matching images of a common domain basis and extending. The shift is what makes this **left** correction possible without assuming any raw matrix invertible.


Set $F(U,z)=\tau U f'(z)$ and
$$
 g(z)=F(G\phi(z),z),\quad
 \Theta_n(z)=G\phi(z)A_{n-n_0}(S^l z),\quad n\ge n_0 .
$$
Then $\Theta_n(z_*)=U_n$, $F(\Theta_n(z),S^{n-n_0}z)=g(z)$, and $g(z_*)=0$ at 2. The germ $g$ is nonzero. Indeed $f'$ belongs to the formal field in C3, and its entries are in the rational span of $f_0$ by repeated use of the invertible rational system there. At a late center the coefficient matrix is regular, and these rational functional identities also hold in the real completion since the series converge absolutely there (clear denominators and group by character exponents). If the germ vanished, C3 would make every coefficient in the independent list vanish algebraically, hence at the center. This would force $\tau U_{n_0} f'(z_*)=0$ in the real completion as well, contrary to the transported value. Fix a number field $K_0$ containing all constants needed so far, including $G$, before choosing degrees. The ideal of eventual relations is defined over $\mathbb Q$ in rational torus coordinates, by splitting coefficients in a number-field basis after clearing denominators.

**[P] Counting variables.** For the auxiliary construction choose a possibly different integral character basis. Split off the saturated joint kernel of the limiting exponents of 2 and $q$ divided by $L_n$ (given on letters by $\ell_i,-b_i$). Constants do not affect these limits. Call the remaining $r_1\ge1$ coordinates fast and the kernel coordinates slow, of number $r_2$. Fast coordinates have log height $O(L_n)$, slow ones $o(L_n)$ by prime factorization. Every original letter of zero weight has zero projection to the fast exponents since $0\le b_i\le\ell_i$. Finiteness of the alphabet therefore bounds the fast exponent norm of any prefix monomial by a fixed multiple of its weight. This statement includes substituted prefixes in $f'$. It is important to retain fast directions invisible to $v_2$.

Take polynomials of separate degree at most $d$ in $U$ and Laurent boxes $[-D,D]$, $[-E,E]$ per fast and slow coordinate. Let $r_d$ be the rank of the matrix monomials modulo $I$ over the function field. The dimension modulo $I$ lies between
$$
 r_d(2D+1)^{r_1}(2E+1)^{r_2}\quad\text{and}\quad
 r_d(2D+1+C_d)^{r_1}(2E+1+C_d)^{r_2}.
$$
Use independent monomials for the lower bound and a common denominator for all other expressions for the upper. Partitioning matrix boxes gives $r_{2md}\le(2m+1)^{m^2}r_d$.

In a linear complement to $I$ in this box defined over $K_0$ choose $P_0,\ldots,P_d$ and form
$$
 \mathcal E(U,z)=\sum_{j=0}^d P_j(U,z) F(U,z)^j .
$$
In each power $F^j$ keep terms whose **series factors alone** have combined weight $<\nu$ before multiplying by $P_j$. This is finite by C2. After $U\mapsto GU$ the truncated expression has matrix degree at most $2md$ per entry, fast radius $D+O(\nu)$ and slow radius $E+O_{d,\nu}(1)$. For $D\ge d$ sufficiently large after $d$ to absorb $C_{2md}$, $\nu\ge D$ and $E$ sufficiently large after $\nu$, the target dimension modulo $I$ is $\le C r_d\nu^{r_1}(2E+1)^{r_2}$ with $C$ independent of the degrees. Choose $\nu=\lfloor c D d^{1/r_1}\rfloor$ for a sufficiently small fixed $c>0$, then $d$ sufficiently large, $D$ and $E$ in that order. The tuple dimension exceeds the target. Solve the homogeneous linear system over the fixed field for a nonzero tuple making this truncation after $G$ belong to $I$. Equation (14) for shifted pairs makes the truncated expression identically zero after substitution of $(\Theta_n(z),S^{n-n_0}z)$.

**[P] Norm contradiction.** Work on a fixed small closed polydisc of value-group radius around $z_*$ where the algebraic branch is analytic and each free coordinate divided by its center is 1 plus a function of Gauss norm $<1$. Every Laurent monomial after any iteration has Gauss norm equal to its center norm by integral binomial expansion. Raw matrix products have norm $\le1$ since the original letter norms are $<1$ and coefficients integral. The substituted $\Theta_n$ are uniformly bounded. Laurent boxes in $P_j$ cost at most $\exp(C'D L_n+o(L_n))$ for fixed degrees, with slow cost $O(E)o(L_n)$ and fixed coefficient cost. Every omitted product of series factors has norm at most $2^{-\nu L_n/2}$ for large $n$. Indeed pick a prefix cutoff of weight $>2\nu$ as in C2. Any factor beyond it suffices, and among the remaining finitely many products use convergence of their normalized valuations. Hence
$$
 \|\mathcal E(\Theta_n,S^{n-n_0}z)\|\le
 \exp\{(C'D-\nu(\log 2)/2)L_n+o(L_n)\}.
$$
Let $j_*$ be the first index with nonzero polynomial $P_{j_*}$. Divide the expression formally by $F^{j_*}$ before substitution. Afterwards the removed factor is the fixed nonzero germ $g^{j_*}$. The Gauss norm on a closed polydisc is multiplicative (normalize and reduce to the polynomial domain over the residue field). Thus the same bound up to a fixed factor holds for the quotient. Its center value is $P_{j_*}(U_n,z_n)$ because $g(z_*)=0$. These numbers are nonzero infinitely often by the complement choice and have absolute logarithmic height $\le C''(d+D)L_n+o(L_n)$. Indeed the fixed-size matrices have entries of height $O(L_i)$ at level $i$ in logarithmic units, and products cost $O(\sum_{i\le n+l} L_i)=O(L_n)$ by common denominators and the row norm at infinity. Polynomial evaluation costs at most each separate degree times the corresponding coordinate height plus a constant for fixed coefficients and support. The product formula $|a|_2\ge\exp(-[K_0:\mathbb Q]h(a))$ for nonzero $a\in K_0$ of absolute logarithmic height $h(a)$ now bounds their nonzero 2-adic norms below by $\exp(-C'''D L_n)$ for large $n$, with $C'''$ independent of the degrees. Choosing $d$ large first contradicts the upper bound. This proves the transport and Theorem C.

**[P]** For base $k$ take a most-significant-digit automaton with leading zeros ignored (add an initial state if needed). Map each state to its $k$ successors in digit order. The initial state is prolonged, and the sequence of reached states is fixed by grouping indices $kn+i$. The incidence row sums are $k$, so Theorem C applies. A least-significant-digit automaton can be reversed by storing the composed state maps, a finite set. This also explains why a finite-state description of the map itself would be a different assertion.

**[H]** The proof leaves polynomial-growth substitutions outside its scope. In that regime the length ratios can tend to 1, invalidating the branch-width contradiction and the sum-of-heights estimate. No exclusion of all morphic presentations is asserted.

## 4. What the 2-adic bounds actually say

**[P] D1. Direction of the map.** Here $\Phi_1(x)=\sum_{i\ge0}\omega_i2^i$ is the parity encoding, often called $Q_\infty$. Some authors use $\Phi$ for the opposite direction. Equal-prefix divisibility in B1 gives an isometry, onto by realizing all residues at every depth (the induced injections on finite rings are bijections). For $w=\sum w_i2^i$ its inverse is
$$
 \Psi(w)=-\sum_{i:w_i=1} 2^i3^{-1-\sum_{j<i}w_j}.
$$
This follows by dividing A1 by $3^{u_J}$ and taking the 2-adic limit. Fixed $q,d_0$ replace 3 by $q$ and supply a factor $d_0$. An eventually periodic word maps back to a rational by the geometric series. A rational in $\mathbb Z_2$ has eventually periodic bits by D2. Hence $\xi=\Phi_1(x_0)$ is irrational on a divergent orbit, since a periodic parity tail would give repeated states by isometry.

**[P] D2. Closeness to rational digit streams.** For $r$ with preperiod $t$ and period $b$ put $l=v_2(\xi-r)$. If the first $t+b$ bits agree, the next comparisons are exactly the comparison between positions $t$ and $t+b$ of the orbit, up to the first failure. Therefore
$$
 l=t+L_b(t)\quad\text{in this case},\qquad
 l\le t+L_b(t)\le\lambda(t+b)+\log_2(x_0+1)                    \tag{15}
$$
in all cases. The first bound is attained for every $t,b$ by copying the first $t$ bits and repeating the next $b$ bits. Thus a universal **upper** bound on precision is a **lower** bound on distance. The upper distance bound for this copying construction is $2^{-(t+b)}$, while arbitrary rationals have only the trivial upper bound 1, attained by the opposite parity.

For $r=A/Q$ reduced, $Q>0$ odd, $H=\max(|A|,Q)$, take $t=\lceil\log_2(|A|+1)\rceil$, $b=\operatorname{ord}_Q(2)$ for $Q>1$ and $b=1$ for $Q=1$. After removing the low $t$ bits $P$, the numerator $(A-QP)/2^t$ is an integer strictly between $-Q-1$ and 1. The endpoints $-Q,0$ give constant streams. In the interior the shifted numerator is determined by its residue modulo $Q$, which evolves by multiplication by $2^{-1}$ there, giving the stated period. Thus
$$
 |\xi-r|_2\ \ge\ (x_0+1)^{-1}\,3^{-b-t}
 \ \gg_{x_0}\ 3^{-Q}(H+1)^{-\lambda}.
$$
There is no positive separation depending on $Q$ alone, even for fixed odd $Q$. Choose $A$ congruent to $Q\xi$ modulo $2^m$ and to 1 modulo $Q$ for arbitrary $m$. Conversely the integer truncations approximate within $2^{-m}$ at height $<2^m$. One may replace $\lambda$ asymptotically in (15) by $1+g+o(1)$ by B2. In particular a sequence of Liouville-quality approximants ($l/\log_2 H\to\infty$, $H\to\infty$) would require
$$
 b/\log H\to\infty,\qquad b\ge(1/\lambda-o(1))l .
$$
The first condition cannot be dismissed by comparing period with log height. For instance $\operatorname{ord}_{3^j}(2)=2\cdot3^{j-1}$ since $v_3(4^u-1)=1+v_3(u)$ by binomial expansion first for units and then by cubing.

**[P] D3. A transcendence alternative.** If $l\ge(1+\epsilon)(t+b)$ for some fixed $\epsilon>0$ on infinitely many matched periodic approximations with $t+b\to\infty$, then $\xi$ is transcendental. Indeed the rational is $(2^b-1)^{-1}A$ with $A=(2^b-1)P-2^t V$, $P,V$ the unsigned prefix and template integers. Thus $|A|<2^{t+b}$. For algebraic irrational $\xi$ take coordinate forms at infinity and the first two coordinate forms at 2 on the integer triple
$$
 (2^b,1,A)
$$
with third form $\xi(X_1-X_2)-X_3$ at 2. The three forms are independent there since the last coefficient is $-1$. The product at infinity and 2 is at most $2^{t+b-l}$ after cancellation of $2^b$, at most a negative power of the sup norm. For unbounded periods first restrict to $b\to\infty$. The Subspace Theorem of B3 gives an infinite subsequence with $a2^b+c+dA=0$ for fixed rationals not all zero. On this subsequence $d\ne0$ and taking the 2-adic limit makes $\xi$ rational. For bounded $b$ take it fixed and apply the two-dimensional version directly to $(1,A)$ with last form $(2^b-1)\xi X_1-X_2$. The product is again $\le 2^{t+b-l}$, forcing $A$ constant on an infinite subsequence, impossible. This proves the alternative.

Thus algebraicity would force the first repeated start $j(n)$ to satisfy $j(n)/n\to\infty$, by copying a template between the repeated starts, so $t+b=j(n)$ and $l\ge j(n)+n$. It would also imply only finitely many $|\xi-A/Q|_2\le H^{-2-\epsilon}$ for each $\epsilon>0$ by applying the same theorem to $(Q,A)$ with coordinates at infinity and $X_1,\xi X_1-X_2$ at 2. Each rational line gives just one reduced fraction. This last argument uses the assumed algebraicity.

**[H]** Neither Liouville status nor algebraicity of a hypothetical divergent encoding is decided here. Superlinear factor counts give no linear upper bound on $j(n)/n$. A proof that $\Psi(w)$ is irrational or transcendental for a specified external word $w$ concerns a different number from $\Phi_1(x_0)$. A functional equation for a power series in a substitution proof likewise does not imply algebraicity of its 2-adic value.

**[P] D4. Two expansions.** For either isometry $f=\Phi_1,\Psi$ use the van der Put basis consisting of 1 and the indicators of $x\equiv m\bmod 2^{k+1}$, $2^k\le m<2^{k+1}$. The coefficients are $f(0)=0$ and $f(m)-f(m-2^k)$ of valuation exactly $k$. The sum telescopes along binary truncations. For $\Psi$ the difference is exactly $-2^k/3^{1+\operatorname{popcount}(m-2^k)}$. For $\Phi_1$, if $u$ counts ones among the common first $k$ letters and $y=T^k(m-2^k)$, it is
$$
 2^k\big(\Phi_1(y+3^u)-\Phi_1(y)\big).
$$
In the Mahler basis $\binom{x}{j}$ the coefficient is $\Delta^j f(0)=\sum_{i\le j}(-1)^{j-i}\binom ji f(i)$ with valuation $\ge\lfloor\log_2 j\rfloor$ for $j\ge1$. For $2^k\le j<2^{k+1}$ first expand $\Delta^{2^k}=(E-1)^{2^k}$, $E$ the forward shift. For $k\ge1$ subtract the constant $f(x)$ in every term. Each remaining term is divisible by $2^k$ since $v_2\binom{2^k}{i}\ge k-v_2(i)$ and $f(x+i)-f(x)$ is divisible by $2^{v_2(i)}$. Further differences preserve divisibility. The case $k=0$ is immediate. Uniform convergence and equality follow by integral binomial values on $\mathbb Z_2$, binomial inversion on nonnegative integers and density. These shared valuation laws do not distinguish divergence from periodicity.

## 5. Binary odd gaps, sparse defects and polynomial growth

**[P] E1. The initial boundary.** Restart at the first odd state. Write $2^{a_i}y_{i+1}=3y_i+d_0$ for consecutive odd states, $3\nmid d_0$, $X_T=\{y_0,\ldots,y_{T-1}\}$ and $h(T)=\#\{i<T:a_i\ge3\}$. Delete the large edges. For any subset of size $n$ of the first $T$ distinct vertices of a nonrepeating orbit put $H=1+h(T)$, or one plus just the number of deleted internal edges. With $p_0=\log_2 6$,
$$
 E_+\ll H^{3-p_0} n^{p_0},\qquad
 P_3\ll n\min(n,H)(1+\max(0,\log(n/H))).                         \tag{16}
$$
Energy counts ordered equal-sum quadruples and $P_3$ counts nonconstant unordered three-term progressions. In particular $h=o(T)$ gives $o(T^3)$ and $o(T^2)$ on the full set. For $h=0$ the energy is $O(T^{\log_2 6})$.

A unit $y$ modulo 3 determines the unique $a\in\{1,2\}$ with $2^a y\equiv d_0\bmod3$. Iterate the formal inverse $(2^a y-d_0)/3$ up to failure at a multiple of 3, with depth infinity if this never happens. Depth increases by one along a binary edge. At most $H$ points have any given finite depth. Inside one residue modulo $3^j$ either an earlier failure is common or the first $j$ decisions are common. In the latter case the iterate has slope $2^s/3^j$, so the next three children yield distinct residues modulo 3 and the failure child has size at most $H$. Thus in either case the smallest child has size at most $H$.

At the first distinct ternary digit a progression must use all three children. With sizes $a\ge b\ge c$ at most $3bc$ progressions split here (choose the midpoint child and the points in the smaller children). Charge $3\min(b,H)$ per middle-child point. At successive charges to a point the size $b$ at least halves. The geometric tail and at most $1+\log_2(n/H)$ charges above $H$ for $n\ge H$ give (16).

Stop at nodes of size $\le H$, otherwise discarding the smallest child. At least $\min(n,(n+H)/3)$ leaves survive by induction after suppressing unary nodes. If $a,b>H/2$ use $c\le H$, if only $a>H/2$ use $2b\ge c$, and otherwise $a+b\ge2n/3$. Two retained children have three distinct sum digits for the three unordered types. Their combined energy is at most $E_a+E_b+4\sqrt{E_aE_b}$ by counting mixed equal differences and applying Cauchy–Schwarz. The inequality
$$
 a^{p_0}+b^{p_0}+4(ab)^{p_0/2}\le(a+b)^{p_0}
$$
follows by scaling to $1\pm\sqrt u$. The left side is convex in $u\in[0,1]$ with equal endpoint values $2^{p_0}$. Indeed for degrees $j\ge2$ the first two terms contribute negative coefficients $2\binom{p_0}{2j}$ and the last contributes positive ones. The magnitude ratio starts at $(p_0-1)(3-p_0)/6<1$ and is multiplied by $(2j+1-p_0)/(2j+1)$ at each increment. Use the series on the interior and continuity. Terminal energy is at most $a^3\le H^{3-p_0} a^{p_0}$. This proves the estimate on retained points. Repeat on discarded points. The fourth root of energy is subadditive by the same mixed estimate and the triangle inequality on sum convolutions. Sizes decrease geometrically, giving (16).

**[P]** With infinite initial inverse depth and no large gaps there is no third child, so there are **zero progressions** and the energy constant can be 1. With finite initial depth $e$ a progression on an all-binary ray must first split at digit $j=e+i$, where $i$ is its earliest time. Indeed its failure child has exactly that depth and the others have greater depth. Thus the progression spans at least $2\cdot3^{e+i}$ by oddness. Under any polynomial ceiling every progression in $X_T$ meets the first $O(\log T)$ points. Even without that ceiling every sufficiently late block $[i,ci]$ with fixed $1<c<\lambda/(\lambda-1)$ is progression-free for offset 1, since odd growth is at most $(3/2)^{ci}(y_0+1)$.

**[R]** The path $9\to7\to11$ has gaps $2,1$ and is a progression as a set. It subsequently reaches 1. It refutes a binary path argument for global zero progressions and gives no counterexample on a divergent orbit. **[H]** Global zero progressions without the inverse-depth condition and existence of a divergent binary ray remain unresolved here.

**[P] E2. Entropy at a polynomial ceiling.** Retain the nonrepeating positive-orbit hypothesis. Suppose $d_0=1$ and $y_j\ll(1+j)^p$ for fixed $p>0$. By B2, $S_T=\sum_{i<T}a_i=\lambda T+O(\log(2T))$. In shortcut time the first $O(T)$ states are $O(T^p)$ including intervening halvings. For $r=\lceil p\log_2 T\rceil+C$ with sufficiently large fixed $C$, the first $T$ length-$r$ factors are distinct by (12). Hence $P(T+r,r)\ge T$ and $p_\omega(n)\gg 2^{n/p}$ by taking $T$ proportional to $2^{n/p}$ with a small constant. The first $T$ gap words of length $r=\lceil p\log_3 T\rceil+C$ are likewise distinct by endpoint congruence modulo $2\cdot3^r$. Summability alone rules out $p\le1$.

A sparse set of large gaps could carry many halvings. To avoid assuming otherwise, sample uniformly among these $T$ distinct gap windows. The mean sum is $\le(\lambda+o(1))r$ by summing through $T+r$, and the mean large-letter count is $o(r)$ if $h(T)=o(T)$. Window entropy is $\log_2 T$. By subadditivity and concavity this is at most $r$ times the entropy of a uniformly chosen position in the random window. These inequalities follow from nonnegative relative entropy, itself from $\log u\le u-1$. If $\delta=o(1)$ is the probability of a large letter, its contribution beyond the flag entropy $H_2(\delta)$ is at most $\delta\log_2(e(\lambda+1)/\delta)=o(1)$ by comparison with a geometric distribution of mean $(\lambda+1)/\delta$ on positive integers (zero contribution if $\delta=0$). The remaining alphabet is binary. Consequently
$$
 p\ge\lambda\quad(h=o(T)),\qquad
 p\ge\frac{\lambda}{H_2(\lambda-1)}\quad(h=0).                  \tag{17}
$$
Here $H_2$ is binary Shannon entropy in bits. For the second bound the frequency of twos tends to $\lambda-1$ by the prefix sum, also for pooled windows since only $O(r)$ boundary positions have incomplete multiplicity. The same improvement holds if $\sum_{i<T}(a_i-2)_+=o(T)$ by the mean identity and the same boundary argument for twos.

**[P]** For arbitrary positive growth B2 gives $S_T\le\lambda T+O(1)$. A limiting mean above $\lambda$ is impossible. Eventually constant or periodic gaps would give periodic parity. Fix $0\le\eta<1$. For $1\le j\le T^\eta$ cut the gap word after each mismatch at distance $j$ of the indicator of gap 1 and isolate the $h(T)$ large letters. Remaining segments have period $j$ or length at most $j$, hence shortcut period at most $2j$. Each large letter costs at most two constant pieces. Applying A to the length $S_T$ odd-start prefix with exponent $(1+\eta)/2$ gives
$$
 1+3h(T)+\#\{0\le i<T-j:{\bf1}_{a_i=1}\ne{\bf1}_{a_{i+j}=1}\}\gg_\eta F(T).
$$

**[P] E3. Width.** Suppose distinct odd states comparable to $X$ lie in $g(i)\le\log_2 y_i\le g(i)+D$ where $g$ oscillates by $o(1)$ uniformly on $O(\log X)$ consecutive positions. Put $r=\lceil\log_3(CX)\rceil+1$ with $y_i\le CX$. Each length-$r$ gap word occurs at most once by endpoint congruence. For a start with $\theta=\log_2 y_i-g(i)$ its partial sums through time $t\le r$ must belong to
$$
 [\theta+t\lambda-D-\epsilon,\theta+t\lambda+\epsilon],
$$
where $\epsilon=o(1)$ includes $O(r/X)$ from the real product. Candidate sets are fixed on $O_D(r)$ cells in $\theta$, counting endpoints separately. For $1\le D<2$ there are at most two choices per position and a double choice requires the phase in an arc of length $D-1+2\epsilon$. Irrational rotation by $\lambda$ visits any arc its length times $r$ plus $o(r)$ uniformly, by the geometric sum formula, trigonometric approximation of continuous majorants and minorants and bracketing arcs by a fixed fine grid. For $D\ge2$ take $m=\lfloor D\rfloor$. There are at most $m+1$ choices with the extra one limited to fraction $D-m+o(1)$, giving log count per position at most $\log_2 m+(D-m)\log_2(1+1/m)+o(1)\le D-1+o(1)$. For $D<1$ there is at most one choice. Thus duration is at most
$$
 O_D(\log X)+X^{\max(0,D-1)/\lambda+o(1)}.
$$
For a fixed octave $D=1$ even the second term is unnecessary. The arc of length $O(r/X)$ contains at most two phases since differences at distance $1\le h\le r/2$ are $\gg 3^{-h}$ modulo 1 by $|3^h-2^s|\ge1$ for the nearest exponent. Thus there are only $O(r)$ lists. Taking $[N,2N]$, $X=N^p$ and $g(i)=\log_2 c+p\log_2 i$ proves
$$
 c i^p\le y_i\le C i^p\ \text{eventually}\quad\Longrightarrow\quad
 \log_2(C/c)\ge1+\lambda/p .
$$

**[R]** A one-sided polynomial upper bound does not imply a narrow band. **[H]** No contradiction to all polynomial ceilings or to all bounded gaps is obtained.

## 6. Exact controls and limits of transfer

### 6.1 Integer trajectories

**[C]** The replay stops at the first repeated state or 4,096 shortcut steps, whichever comes first. The last column gives the bit length of the endpoint. The middle count uses transitions wholly in the recorded finite word. For trajectories running into a cycle, $(u,b)$ gives the first cyclic time and shortcut period. The full table also records gap and additive statistics, with the additive sample limited to the first 192 distinct odd states.

| $q,d_0$ | Start | Steps | Internal 10 | Distinct 12-factors | $(u,b)$ | End bits |
|---|---:|---:|---:|---:|---|---:|
| 3,1 | 27 | 71 | 17 | 60 | 69,2 | 2 |
| 3,1 | 703 | 109 | 25 | 98 | 107,2 | 2 |
| 3,1 | 837799 | 330 | 81 | 295 | 328,2 | 2 |
| 3,1 | 63728127 | 593 | 149 | 492 | 591,2 | 2 |
| 3,−1 | 5 | 3 | 1 | 0 | 0,3 | 3 |
| 3,−1 | 17 | 11 | 2 | 0 | 0,11 | 5 |
| 3,5 | 23 | 5 | 2 | 0 | 0,5 | 5 |
| 3,5 | 187 | 27 | 6 | 16 | 0,27 | 8 |
| 3,5 | 347 | 27 | 7 | 16 | 0,27 | 9 |
| 5,1 | 7 | 4096 | 1021 | 2573 | — | 616 |
| 5,1 | 27 | 7 | 2 | 0 | 0,7 | 5 |
| 5,1 | 21 | 4096 | 1039 | 2650 | — | 622 |
| 5,1 | 31 | 4096 | 995 | 2637 | — | 690 |
| 7,1 | 7 | 4096 | 1028 | 2580 | — | 1691 |
| 7,1 | 27 | 4096 | 1052 | 2592 | — | 1502 |

**[P]** In particular $27\to68\to34\to17\to43\to108\to54\to27$ for $5x+1$. The repeated state violates the open-path premise, and its finite lap gives no asymptotic test. **[H]** No infinite escape conclusion for any fixed integer $5x+1$ or $7x+1$ start in this table is used or proved.

### 6.2 Structured words

**[P]** For $N$ bits with $u$ ones the least nonnegative preimage is
$$
 z_N=(-3^{-u}Q_N)\bmod 2^N,\qquad D_N=2^N-3^u,\qquad x_N^*=Q_N/D_N.
$$
Indeed (A1) fixes this residue and the isometry makes it sufficient. Repetition of the word gives the rational initial state $x_N^*$ of the periodic extension, also congruent to $z_N$. The least positive start is $z_N$ unless zero, when it is $2^N$. Every finite word occurs. For any non-eventually-periodic word of linear complexity these least positive starts tend to infinity, since a bounded subsequence would give a single start realizing the whole word, contrary to B. Independently $z_{N+1}-z_N\in\{0,2^N\}$, so unbounded residues have full bit length infinitely often. This gives no uniform exponential lower bound at every index.

**[C]** The attached prefix table contains all $N=1,\ldots,256$ for each of six words, including the bits in time order, both unreduced and reduced cycle data, residue and least positive start. Each least start is iterated forward for all $N$ steps. Thue–Morse uses popcount modulo 2, Fibonacci uses $0\mapsto01,1\mapsto0$ starting at 0. The separate mechanical word uses floor differences at slope $\log_2 3-1$ and intercept zero, computed from bit lengths of $3^j$. Rudin–Shapiro uses the parity of overlapping 11 pairs in the index. Paperfolding tests whether the odd part of $j+1$ is 1 modulo 4. Baum–Sweet accepts zero and indices with only even-length zero runs. All indices begin at 0.

| Word | Least at 16 | Least at 40 | $Q_{40}$ | $D_{40}$ | Bits at 128,256 | Initial matches |
|---|---:|---:|---:|---:|---|---|
| Thue–Morse | 21782 | 406126548246 | 1631930776714 | 1096024843375 | 128,256 | 0,0,0,0 |
| Fibonacci | 61530 | 645318701146 | 509071292002 | 1099497278869 | 128,256 | 0,0,0,0 |
| Mechanical | 13122 | 1002174034754 | 5122122001322 | 1005368448949 | 128,256 | 0,0,0,0 |
| Rudin–Shapiro | 37992 | 611266827368 | 401459438296 | 1099506844807 | 126,256 | 0,0,0,0 |
| Paperfolding | 32955 | 225035976891 | 2795265738173 | 1068130568167 | 127,256 | 5,2,2,2 |
| Baum–Sweet | 15803 | 578052570555 | 922021938821 | 1099468581055 | 128,256 | 5,2,2,2 |

**[C]** Match lengths use the four tripling starts in the first four rows of §6.1, without shifts. **[P]** The Fibonacci coding and the supplied slope are distinct. The former already has no adjacent ones and the latter has frequency $\lambda-1>1/2$. Both frequencies or upper densities are below $1/\lambda$ (use $3^{5}<2^8$). These and the four density calculations in §2 exclude all six on divergent tripling paths. For large multiplier, C still excludes automatic words even when half density is supercritical. A mechanical irrational slope has linear complexity directly by cutting the intercept circle at the $n+1$ preimages of the floor discontinuities, and is covered by B.

**[P] Exponential obstruction for finite matches.** For **each** of the six words, with $s(N)$ its number of ones in the first $N$ positions and $z_N^+$ the least positive start,
$$
             2^N\ge z_N^+\gg_{\rm word} 2^N/3^{s(N)}.             \tag{18}
$$
In particular the liminf of $\log_2 z_N^+/N$ is at least $1-\lambda\delta>0$, where the limiting densities $\delta$ in table order are $1/2,(3-\sqrt5)/2,\lambda-1,1/2,1/2,0$. The limsup is 1 for all six.

Here are the uniform details. In each word the density on every length-$m$ interval tends uniformly to $\delta$. For the mechanical word this follows by subtraction of floors. For Fibonacci, split into images under a fixed substitution power, losing at most two end blocks. The two block densities tend to the indicated limit as the power grows, since the two lengths are consecutive Fibonacci numbers and the ones counts are the numbers two indices earlier, by the substitution recursion and the two roots of $z^2=z+1$. For Thue–Morse use adjacent aligned pairs, and for paperfolding count residues at each fixed valuation and then bound the remaining multiples of a high power of two. In an aligned block of length $2^j$ the Rudin–Shapiro signs are the length-$2^j$ initial signs times a constant sign and possibly a further sign flip on the second half, from the one adjacent pair across the digit boundary. Both sign sums are $O(2^{j/2})$ by the two-sum recursion of §2 (the flip sum is bounded by twice the half-prefix bound plus the full bound). For Baum–Sweet at most $O(7^{j/3})$ low strings avoid the forbidden triple on disjoint triples inside the $j$ digits. Leading zero padding adds no 101. In both cases use large fixed aligned blocks and then let $m$ grow, with two incomplete ends.

There is a uniform bound on the length matching any **fixed** positive cycle in any phase. Irrational densities already suffice, as does zero density since an all-even positive cycle is impossible. An interval of length $2^{j+1}$ contains an aligned block of length $2^j$. Its first half is an initial segment or complement for both Thue–Morse and Rudin–Shapiro by the digit rules. Unbounded intervals of fixed period would therefore make the whole initial sequence periodic. In each case an even period halves by reading even positions. An odd period $2l+1$ for Thue–Morse forces $t_{i+l}=t_{i+l+1}=1-t_i$ from even and odd positions, impossible. For Rudin–Shapiro an odd period is impossible since $r_{2i+1}/r_{2i}=(-1)^i$. For paperfolding and period $2^a b$, $b$ odd, take $i+1=2^{a+1}u$ with $u$ odd. The odd part after adding the period is $2u+b\equiv2+b\bmod4$. Choose the opposite odd class for $u$ to force a mismatch in a fixed residue class of $i$.

Thus on every length-$m$ interval the forward slope is $\le C2^{-\epsilon m}$ for fixed $C,\epsilon>0$. Every partial image of an actual matching start $x$ is its slope times $x$ plus an error in $[0,B]$ for fixed $B$, by summing the geometric series of suffix slopes times the injected halves. If at any time the state is $\le B+1$, all later matching states are bounded by $C(B+1)+B$. A long enough remaining match would therefore force a repetition and an arbitrarily long cyclic factor from one of finitely many cycles, excluded above. Hence for a fixed sufficiently large $D$ the state at $N-D$ exceeds $B+1$ whenever $N>D$. The contribution from $x$ there exceeds 1. This gives $x>2^{N-D}/3^{s(N-D)}\ge 2^{-D}2^N/3^{s(N)}$, proving (18), and unboundedness gives the stated limsup by the lift rule.

### 6.3 Variable offsets with proved escape

**[P]** For the three numbered tests below the listed choice rules prescribe a ray on odd states by $2^{a_i}y_{i+1}=3y_i+d_i$, with $d_i>0$ odd. Once distinctness is proved this defines a single map by using the genuine odd rule elsewhere. Put $W_j=3^j2^{-S_j}$ and $G_j=(1+j/J)^{32}$. The identity
$$
 y_j/W_j=y_0+\sum_{i<j}d_i/(3W_i)
$$
shows that $2^{-l}G_j\le W_j\le2^uG_j$ implies $y_j\asymp G_j$ for bounded offsets. The ratio $y_j/W_j$ then tends to a positive constant.

| Test | $y_0$ | $J$ | $(l,u)$ | Maximum allowed offset | Gap cap |
|---|---:|---:|---:|---:|---:|
| 28b | $12\cdot2^{80}+1$ | 128 | 0,1 | 47 | 2 |
| 28c, both | $2^{161}-1$ | 512 | 1,21 | 37 | 2 or 3 |
| 28d | $2^{2048}+3$ | $2^{30}$ | 110,1560 | 37 | 7 |

**[P] 28b.** Set $S_j=\lfloor\log_2(3^j/G_j)\rfloor$. The increments are 1 or 2 by $3(128/129)^{32}>2$. Round $3y_i/2^{a_i}$ strictly upwards to the first integer congruent to 5 or 7 modulo 12 respectively. The rounding gap is at most 12, giving the stated bound by oddness. The envelope follows by flooring. Its limiting log width around the smooth profile is at most one, contradicting E3 for a genuine orbit even with the same eventual gap schedule. Indeed such a schedule changes $W_j$ by a fixed factor up to time shift and still has summable reciprocals.

**[P] 28c.** With $a=v_2(3y+1)$ take successor $(3y+1)/2^a+6v$ with $0\le v<2^{3-a}$ for $a\le3$. At a return to $3\bmod4$ choose a boost if $W_j<512G_j$, otherwise a contraction. For boosts read successive bits of the concatenation of all positive-length binary strings by length then lexicographically, including leading zeros. Realize 112 or 121 respectively then return, choosing least admissible $v$ at each step. The four choices at 1 cover every odd class modulo 8, and at 2 one of two choices returns. A boost multiplies $W$ by $27/16>(515/512)^{32}$. For a contraction try the listed $(s,k)$ in order for total valuation and length, choosing the lexicographically first legal return. Truncate at the first returning nonempty prefix satisfying $2^s>3^k$ for cap 2 or $3s\ge5k$ for cap 3, using that prefix's totals.

**[C]** For cap 2 the budgets are $(5,3),(8,5),(13,8),(16,10),(21,13),(24,15),(27,17)$ and the unresolved counts are $16,30,442,214,2116,58,0$. For cap 3 they are $(4,2),(5,3),(7,4),(9,5),(10,6),(12,7)$ with counts $12,4,6,1,1,0$. There are 26,020 and 69 covering witnesses. **[P]** The search lifts only unresolved classes to modulus $4\cdot2^s$ and recurses on the exact remaining budgets, trying every allowed successor until success. A change by $4\cdot2^s$ preserves every usable valuation and changes a successor by $3\cdot4\cdot2^{s-a}$, proving coverage of all lifts. Contraction prefixes multiply $W$ by at least $(3/4)^{17}$ or $3^4/2^{12}$ respectively (use the cap through four steps and total budget thereafter). Either times 512 exceeds $(529/512)^{32}$. Boundary ratios $W/G$ thus stay in $[1,1024)$ by induction, since contractions decrease the ratio and boosts increase it. Inside blocks $G$ changes by a factor below two and $1024(3/2)^{17}<2^{21}$, giving the table.

**[P] 28d.** At a true gap 1 allow the extra choice of adding 18 to the odd successor, changing the offset from 1 to 37. For other gaps keep the genuine edge, rejecting gaps above 7. Work on odd residues modulo $2^{18}$. An action has all lifts of its output modulo $2^{18-a}$ as successors, since 3 is odd. Start with anchors $3\bmod4$. With $V_0$ zero there and minus infinity elsewhere compute
$$
 V_l(x)=\max(V_{l-1}(x), f(a)+\max_{\rm action}\min_{\rm lift} V_{l-1}(y))
$$
through horizon 20. Alternate contraction reward $100a-159$ and expansion reward $158-100a$, deleting anchors of nonpositive final value. Keep earlier optima on ties, true action first. **[C]** Stabilization leaves 65,096 anchors including 3. The certificate checks all lifts of recorded moves and guarantees returns with rewards at least 5 and 644 respectively.

**[P]** Expand when $\log_2(W_j/G_j)<512+1024\xi_{\lfloor j/2^{20}\rfloor}$ with the same feed as above. The replay stays in the first feed interval. Since $1.58<\lambda<1.59$ and $\log_2 G$ increases by less than one in 20 steps, expansion increases the log ratio by more than 5 and at most 12. Contraction decreases it by at least $1/20$ and at most 110. These lower and upper excursion bounds also bound partial changes by $[-110,12]$ using the gap cap. Hence the boundary range is $[0,1548]$ and the displayed envelope follows.

**[P] Distinctness for all four rays.** If $y_i=y_{i+h}$ then $W_{i+h}<W_i$. From the table $h<c(J+i)$ with $c=1/32,1,2^{64}$ respectively, using $(33/32)^{32}>2$. By the [Rhin bound recorded in the proof of Lemma 2.2](https://arxiv.org/pdf/math/0512006#page=11) for integer $h\ge1$ and any integer exponent of 2,
$$
 (500 h^{14})^{-1}<\log(W_i/W_{i+h})\le
 d_{\max}2^l h/(3y_0 G_i).
$$
The upper bound sums $\log(1+d_j/(3y_j))$ on this putative return. But $500d_{\max}2^l(cJ)^{15}<3y_0$ in every row and $h^{15}/G_i<(cJ)^{15}$. **[C]** The replay checks these rational comparisons. **[P]** Thus these are escaping orbits of well-defined maps, with no use of a conjectured integer escape.

**[C]** Expanding each of the first 4,096 odd edges into $10^{a-1}$ gives the following controls. A mismatch counts a pair $0\le i<96$, $i<j<128$ where the actual common prefix truncated at the sample end differs from the equally truncated valuation of the shortcut state difference. All fixed-offset samples in §6.1 had zero such mismatches.

| Test | Steps | Edited | Wrong first gap | Distinct 12-factors | Mismatches |
|---|---:|---:|---:|---:|---:|
| 28b | 6330 | 2752 | 1410 | 50 | 3743 |
| 28c cap 2 | 6381 | 2382 | 0 | 218 | 1728 |
| 28c cap 3 | 6381 | 2252 | 0 | 426 | 1666 |
| 28d | 5982 | 1653 | 0 | 1875 | 7254 |

**[R]** Agreement of every first valuation does not restore (12). In the affine identity each occurrence now carries its own $d_i$, and equal parity factors need not give equal constants. Even more directly, starting at 11 always choose the unique $d_i\in[1,24]$ congruent to $22-3y_i\bmod24$ and take $(3y_i+d_i)/2$. The output stays $11\bmod12$ and grows strictly. This variable-offset escape has constant all-one parity, refuting extensions of A, B, C and irrationality to arbitrary steering.


### 6.4 Polynomial controls

**[P]** Over $\mathbb F_2[t]$ use the constant term as parity and divide by $t$. For multiplier $1+t$ and fixed polynomial offset of constant term 1, degree stays bounded by the maximum of the initial degree and the offset degree, hence the orbit is eventually periodic. **[C]** With masks encoding coefficients from low to high, the odd returns from 1 at offset masks 13, 31 and 35 have lengths 2, 3 and 1.

**[P]** A genuinely divergent comparison needs a different multiplier. Use $m=1+t^2$ with odd numerator $mf+1$, starting at $f=1+t+t^3$. Here is the [Matthews–Leigh example with the explicit parity blocks](https://rstation.ai/problems/collatz/papers/198). Put $D=(1+t+t^2)f+1$. Odd inputs correspond to $t\mid D$ and give $D\mapsto mD/t$, while even ones give $D\mapsto(D+1+t)/t$. For $u=2^j$ the block starts with $D=t^{3u+1}(1+t)$, true initially. The first $3u+1$ bits are ones and leave $D=(1+t)^3(1+Y+Y^2+Y^3)$ with $Y=t^{2u}$ by Frobenius. The low summand $(1+t)^3$ corresponds to $f=t$, cycling with 1. The remaining part has valuation $2u$, falling by one per identical step. Thus the next $2u-1$ bits are $(01)^{u-1}0$. At their end the low part is $t(1+t)$ and the high part is
$$
 (1+t)^3(Y+Y^2+Y^3)\,m^{u-1}/t^{2u-1}
 =t(1+t)(1+Y^3).
$$
This is the next block after addition. The starting degrees $3u$ tend to infinity, hence no state repeats. Replacing $t$ by $t^e$ for any $e\ge1$ also gives divergence with multiplier $1+t^{2e}$, since each original step is followed by $e-1$ forced divisions.

**[R]** This ray has only $O(\log N)$ pieces of period at most 2 up to time $N$ and all gaps are 1 or 2. Its parity is 2-automatic. For position $i$, the block containing it is characterized by $5u\le i+5<10u$. The bit is one through $i+5=8u$, then alternates starting with zero. The intervals below $8u$ have binary leading three digits 101, 110 or 111, the equality is a power of two, and above it the remaining case uses the final digit. These are finite-state tests, with addition of 5 handled by reading low digits first and keeping bounded carry. Thus B and C fail in characteristic two even with parity isometry. At the arithmetic step the unit equation $t^{2^j}+(1+t)^{2^j}=1$ has infinitely many nondegenerate solutions. The 2-adic integer expansions in D are not expansions over this field, and a three-term progression here would force equal endpoints. **[C]** Through 11 blocks the replay finds 10,235 letters, 2,047 internal transitions 10, 36 distinct 12-factors and endpoint degree 6,144.

### 6.5 Elimination filter

| Claim | Fixed odd multiplier and offset | Actual boundary |
|---|---|---|
| [P] A, sparse periodic pieces and circuits | All $q\ge3$ in the stated positive regime, with minimal laps for cycles | [R] A fixed template needs a fixed affine constant, and the terminal nonvanishing input is in characteristic zero. |
| [P] B1 and D1, exact match and inverse | All such fixed maps with $q$ odd, using their own inverse | [R] The steered samples violate equality of match lengths. Polynomial parity is still isometric. |
| [P] B2, half-density exclusion and initial squares | Tripling with the stated shift adjustment for other offsets | [R] $1/2$ exceeds $\log_q2$ for 5 and 7. The argument only yields a match coefficient below 1 at 3. |
| [P] B3 and C, low complexity and substitution exclusions | All fixed $q,d_0$ in the stated class | [R] Repetition of an actual state invalidates the divergence premise. The polynomial ray defeats both conclusions. |
| [P] D2–D4 | Rational digit facts are independent of the dynamics. Use $\log_2 q$ and the growth shift for the precision bound. The isometric coefficient laws are common. | [R] The formula involving powers of 3 and coefficient $-1$ is specific to the target inverse. Singular limits in another completion cannot be identified without proof. |
| [P] E1–E3 | The ternary tree needs fixed tripling and $3\nmid d_0$. Width uses tripling and fixed offset, with bounded log corrections at large states. | [R] A third child can come from the initial boundary. Variable offsets spoil endpoint residues. For 5 and 7 there is no ternary inverse or three-child sum argument as stated. |

**[R]** None of A–E uses a property of the exact positive unit offset sufficient to distinguish the two shifted tripling controls. Exact formulas for the preimages do change with the offset. Neither the existence of shifted cycles nor the recorded long traces in larger multipliers constitute a disproof of an implication whose premise is nonrepetition.

## 7. Verification and outstanding questions

**[C]** Run **bash replay.sh** from the supplied replay directory. It sets the virtual memory ceiling to 240000 KiB, a 12-second timeout per compilation and program and a 14-second overall timeout. It compiles the finite game with GCC using **-O2 -Wall -Wextra -Werror -std=c11** and **-lm**. The Python checks use integers and rational arithmetic. The two tab-separated tables are regenerated and compared to frozen SHA-256 digests. The replay reuses the preceding determinant checks and the finite return-game and ray implementations, with new joint controls and algebraic tests. The files **prefix.tsv** and **controls.tsv** contain individual results. The independent table check recomputes every prefix numerator by direct summation, checks printed rows and verifies the count of numbered displays.

| Evidence | What was checked |
|---|---|
| [C] A | 2,712 common-basis cases, 21 exact minor dimension and moment cases, 1,796 power factorizations, 31,858 terms of the row substitution with weighted displacement bounds |
| [C] B–D | 36,868 finite graph orders, 126 substitution products, 24,878 distinct-endpoint period and precision identities, 1,536 prefix lifts, both expansions on finite input ranges |
| [C] E | 161,908 pruning checks, 36 tree examples, 2,036 distinct binary paths among the least representatives through ten gaps, seven with a progression |
| [C] Controls | 4,096 odd edges per steered sample, full finite covers and game checks, the integer traces and the polynomial blocks above, three dilations and 2,995 repeated gap-word congruences |

**[P] Proof audit.** The informal audit found no substantive gap in the stated deductions. The conclusions are informal mathematical proofs relative to the stated classical theorems. The main dependency chains are A1 → A2–A4 → A5 → A6, B1 → passage selection → graph compression → (13) → two fixed-form subspace applications, and C1 → C2–C3 → C4. The automatic conclusion has the shorter independent proof in B3. The rank check in A4 counts reachable discarded outputs per box before solving integer equations. The growth argument in C1 does not assume existence of an ordinary frequency. C4 uses shifted pairs to control the right kernel and charges every coordinate carrying leading rational height. The finite checks do not certify the infinite arguments, external theorems or asymptotic onsets. No formalization or priority claim is made.

**[H]** The remaining questions include a stronger scale exponent, a proof excluding every polynomial-growth substitution, a uniform irrationality measure in ordinary height, algebraic status of the parity integer and exclusion of all binary rays. The results impose necessary conditions. They do not establish that every positive start reaches 1.
