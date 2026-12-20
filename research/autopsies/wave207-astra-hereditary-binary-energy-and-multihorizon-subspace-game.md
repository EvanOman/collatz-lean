# Wave 207-Astra — Hereditary Integer Energy / 3-AP-Free Binary $\{1,2\}$-Cycles (`Test 526`) & Multi-Horizon Adaptive Climb-vs-Collision Subspace Game Pushing $c_{\mathrm{sup}} \ge 0.069418$ and Sealing Rectangular-Array Barriers at `0.90479` (`Test 527`)

> **Wave Status:** **`[P][C][R]` Landmark Unconditional Advances + Exact Barrier Closure (Candidate Dossier #216 — Elimination Filter Tests 526–527)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11/Python & markdown synthesis per `docs/METHODOLOGY.md`; prime Stage-2 / selective Lean candidate)
> **Independent Replay Audit:** `207-Astra-A` (`7.00 s`, `0` errors across `377` sets) + `207-Astra-B` (`11.08 s`, `0` errors across `1,253` control rows & SHA-256 certificate tables) under `ulimit -v 240000` and `timeout 12s`.

---

## Part I — Wave 207-Astra-A (`Test 526`): Hereditary Ternary-Tree Additive/Multiplicative Energy, 3-AP-Free Binary $\{1,2\}$-Cycles & Random Binary Circulation Exclusion

# Wave 207-Astra-A · Additive structure of integer Syracuse sets

## Verdict

**[P] One missing edge has a strong hereditary consequence.** Put $\lambda=\log_2 3$ and $p=\log_2 6$. If a finite set $S$ of positive odd integers satisfies $3S+1\subset 2S\cup4S$ with at most one exception, then **every** $m$-element subset $A\subset S$ satisfies
$$
 E_+(A),\,E_\times(A)\ll m^p,\qquad
 \min(|A+A|,|A-A|,|AA|,|A/A|)\gg m^\lambda .
$$
There is no band or height factor. On unions of binary cycles the additive constants are one and there are no nonconstant three-term arithmetic progressions. The proof uses a ternary residue tree with a controlled third child. The exponents are sharp for that tree condition.

**[P] The duration coefficient falls below the Wave 204 value.** For $1<D<2$ and either the binary or full valuation alphabet, the exponent in bits per $\log_3 X$ is at most
$$
 \boxed{\displaystyle \frac{5895491}{6800000}(D-1)<0.866984(D-1).}
$$
The gain comes from making three-row and four-row difference statistics obey the **same conditional law**. It uses the classical rational $p$-adic Subspace Theorem. The integer energy bound alone does not yield this gain.

**[P, R] The random circulations fail an additional arithmetic test.** On the weighted construction of Wave 204-Astra-A §5, **the maximum normalized log-size of a simultaneously realizable subfamily tends to zero in probability**. The elementary obstruction adds states from *different chunk starts*. Their sum must transport through the tile boundaries. A short rank test on the placements makes this impossible at positive rate. The unweighted random model has a still simpler obstruction. These results distinguish the given random construction from the entire abstract closure system. They do not classify adversarial placements.

**[P, R] Allowing a vanishing fraction of missing edges changes the problem.** For every fixed $D>1$ there are actual integer examples of cardinality $X^{1-o(1)}$. At matched sizes $X^{\delta+o(1)}$, $0<\delta<1/3$, one can have either simultaneous additive and multiplicative Sidon sets or nearly cubic additive energy, with the same number of paths, lengths and valuation words. Section 1 gives the exact maximum at any fixed band and defect budget as a graph statistic and the sharp exponent for mean length $c\log_3 X$, $0<c<1$.

**[H]** The existence of a nontrivial positive binary cycle for $3x+1$, subpower duration at fixed $D>1$, and a near-quadratic energy bound for all long binary chains remain unsettled here. No claim about the truth of the Collatz conjecture follows.

[P] marks a proof, [C] a finite exact computation, [R] a refuted inference or a limit with its scope specified, and [H] an open question. Tags govern the following argument or table. Logs are binary. The new tree, extremal-set and packing results have elementary proofs here. The duration corollary uses the named theorem as a black box, with its application proved in §4. No Lean code is involved.

## 1. Exact and approximate closure

### 1.1 The maximum before any asymptotics

**[P]** Write $T(x)=(3x+1)/2^{a(x)}$, $a(x)=v_2(3x+1)$. A binary edge has $a=1,2$. Its input is respectively $3\bmod4$ or $1\bmod8$, its output $2$ or $1\bmod3$. Thus an odd target has at most one binary predecessor. The outgoing edge is unique whenever it exists. Put
$$
 K(S)=|S|-|(3S+1)\cap(2S\cup4S)|.
$$
This counts exactly the vertices without an outgoing edge in the induced binary graph. Consequently $K$ is the number of path components, counting isolated vertices. In the finite host band write $C$ for the total number of cycle vertices and $\ell_1\ge\ell_2\ge\cdots$ for the vertex lengths of the path components, padded by zeros. Then
$$
 \max_{K(S)\le k}|S|=C+\sum_{i=1}^k\ell_i .
$$
Indeed a set touching $j$ host paths needs at least $j$ missing edges. Taking whole components attains the bound. For $K(S)\le\eta |S|$ take the largest such total for which $k\le\eta(C+\sum_{i\le k}\ell_i)$, restricting $k$ to actual paths. Completing any touched host cycle only improves feasibility.

Exact closure therefore means a union of cycles. The set $\{1\}$ works. Excluding every other example is already the binary cycle problem. One exception permits a single path plus cycles. For $3x+d$ with $3\nmid d$ the same parity test applies. The $3x+5$ orbit $19,31,49$ has word $113$, since $3\cdot49+5=8\cdot19$. The orbit $23,37,29$ has word $122$. Only the latter is binary. For full valuations two predecessors have exponents of the same parity, so for $d=1$ the larger is at least $4x+1$ if the smaller is $x$. Thus injectivity persists through $D=2$. Outside the injective regime exact closure can include in-trees, as in $\{1,5\}$ with full valuations.

### 1.2 How many exceptions are substantial?

**[P]** Fix $D>1$. Let $n=\lceil\log_3 X\rceil$ and let $M(X,D,\eta)$ be the maximum under the relative binary defect constraint. Write $P_r$ for the number of vertices admitting $r$ consecutive edges inside the host. On each selected path at most $r$ vertices lack that many successors. Also the union of host paths of length at least $r+1$ and all cycles has defect fraction at most $1/(r+1)$. Thus
$$
  P_r\le M(X,D,1/(r+1)),\qquad
  (1-r\eta)M(X,D,\eta)\le P_r.                                      \tag{1}
$$
Let $h(D)$ be the binary strip word rate defined below. For $0<c<1$,
$$
 \boxed{\displaystyle M(X,D,(cn)^{-1})=X^{1-c+c h(D)/\lambda+o(1)}.}  \tag{2}
$$
In particular the population exponent is generally larger than $h(D)/\lambda$ **below** the first modulus. For $1\ll1/\eta\ll n$ with $1/\eta=o(n)$ the maximum is $X^{1-o(1)}$.

Here are details justifying the rate and boundary convention. In a half-open log strip of width $W>1$, use phase $v_i=\{v+i\lambda\}$, floor increment $b_i=\lfloor v_i+\lambda\rfloor$, and layer $u_i\ge0$ with $u_i+v_i<W$. Allow $a_i=b_i+u_i-u_{i+1}\in\{1,2\}$. When $b_i=1$ stay or descend one layer, and when $b_i=2$ stay or ascend one. The top layer decreases by at most one on the former and increases by at most one on the latter. Any start can descend to zero in bounded time, and any end can reach zero backwards in bounded time. Both kinds of step occur with bounded gaps, by summing the floor increments. Thus every sufficiently long fixed-length transition product has all entries positive, uniformly for widths near $W$.

For words of $r$ steps at any phase and initial layer the count is $2^{rh(W)+o(r)}$ uniformly. To see this, the maximum and minimum row sums differ by a bounded factor, by factoring off the initial positive product. For a fixed block length $j$ bound the log count between the sums of log minimum and maximum row sums at phases spaced by $j\lambda$, plus a bounded remainder. These are step functions with finitely many cuts. Their time averages converge uniformly to their integrals. Indeed each nonconstant Fourier mode has a bounded geometric sum since $\lambda$ is irrational by unique factorization. One can sandwich an interval indicator by continuous ramps with arbitrarily small integral gap and approximate the ramps uniformly by trigonometric polynomials by convolving with $|\sum_{l=0}^{m-1}e^{2\pi ilx}|^2/m$ (integral one, mass off any neighborhood of zero tending to zero). The two integral bounds divided by $j$ differ by $O(1/j)$, which proves the claim. Fixed-block integrals are continuous in $W$ because their finitely many cut points move continuously and their values are bounded. The uniform gap proves continuity of $h$. For $1<W\le3-\lambda$, the only optional layer is 1, on a phase arc of length $W-1$. It can be entered on a wrap and left on a nonwrap, with no consecutive optional positions. Hence $h(W)=W-1$ there.

On a real trajectory of length $r=O(n)$ in the band, log height relative to $X$ equals its initial value plus $i\lambda-\sum_{t<i}a_t+O(r/X)$. Enlarging the width by $\epsilon$ and shifting the nominal initial height slightly upward accommodates the errors. There are $O(r)$ phase cells, obtained by cutting at changes of floors and top layers. Each word has total exponent $s=r\lambda+O_D(1)$ and fixes one odd class modulo $2^{s+1}$. Indeed lifting a prefix start by its modulus changes its endpoint by twice an odd unit times the lift parameter, giving a unique next valuation class. Conversely take one initial phase in width $D-\epsilon>1$ and initial layer zero. Every word there works throughout a fixed interval of starting log heights obtained by adding between $\epsilon/4$ and $\epsilon/2$ to the nominal start, subject to its residue. All homogeneous heights have a fixed margin, and the affine correction is $O_D(r)$ in absolute size by the bounded subinterval multipliers. Distinct words at this phase give disjoint starts.

For $r/n\to c\in(0,1)$ each class thus contributes at most $O_D(X/3^r)$ and in the lower construction at least $\gg_{D,\epsilon}X/3^r$. Sending $\epsilon$ to zero gives $P_r=(X/3^r)2^{rh(D)+o(n)}$. Use $r=\lceil cn\rceil$ for the lower side of (1) and $r=\lfloor(c-\epsilon)n\rfloor$ for its upper side, then let $\epsilon$ decrease. This proves (2). For $r=o(n)$ one word alone suffices for the last assertion. The argument does not extrapolate the class count beyond its modulus.

### 1.3 Matched integer examples at both energy extremes

**[P]** Fix $D>1$, $0<\delta<1/3$ and $r\to\infty$, $r=o(\log X)$. Use the word $s_i=\lfloor i\lambda\rfloor$, $a_i=s_{i+1}-s_i$, through $r$ edges. For starts $x$ in a fixed interior interval $c_1 X<x<c_2 X$, $1<c_1<c_2<2^{D-1}$, in its required residue class, all states fit. Write the states as $L_i(x)=m_i x+b_i$ with $m_i=3^i/2^{s_i}\in[1,2)$, $b_i=O(r)$. Distinct slopes are at distance at least $2^{-s_r}$. Restrict $x$ to a subinterval of length $X2^{-s_r}/16$ there. All $r+1$ image intervals are disjoint for large $X$. The progression of starts has $H=X^{1-o(1)}$ terms. Take the first $r$ states on each selected path, omitting $L_r$. There are exactly $M$ exceptions among $m=rM$ vertices for any $M$ chosen starts. Every binary endpoint count through depth $k\le r$ has at least $M(r-k)$ internal incidences.

* For $M=\lfloor X^\delta\rfloor$ consecutive progression terms, each of the $r$ columns is an arithmetic progression of step $2^{1+s_r-s_i}3^i=O(3^r)$. Therefore $|S\pm S|\ll r^2 M3^r=m^{1+o(1)}$. Cauchy–Schwarz gives $E_+(S)\ge m^{3-o(1)}$.
* For the same $M$ and $0<\delta<1/3$, some selection is Sidon for **both** operations. Regard each starting value as its own variable. Two distinct unordered pairs of entries cannot have identically equal sums. The coefficient contributed by one variable determines its multiset of at most two indices by reading the least 3-adic order and its multiplicity modulo three, then subtracting. For products, the roots $-b_i/m_i$ are distinct because $b_{i+1}/m_{i+1}-b_i/m_i=1/(3m_i)>0$. Factoring in each variable determines all indices.

For a precise selection argument draw $2M$ distinct starts uniformly. Each forbidden comparison of distinct unordered pairs is a nonzero polynomial of degree at most two in at most four variables. On independent uniform draws it vanishes with probability at most $2/H$, by induction on variables using the leading coefficient in the last variable and the univariate root bound. Conditioning the involved draws to be distinct costs at most a factor two for large $H$. The expected number of bad comparisons is $O((rM)^4/H)=o(M)$. Delete one path per bad comparison, then trim to $M$. This proves the assertion without assuming a greedy specialization preserves nonzero polynomials.

The same one-variable root test gives a single simultaneously Sidon path with $\lfloor c n\rfloor$ vertices for every fixed $0<c<1$, using the original fixed interior interval. Here there are $\gg X/3^r$ starts against $O(r^4)$ forbidden roots, including vertex coincidences through the omitted endpoint. Thus even the one-exception condition cannot force energy above the Sidon minimum at logarithmic lengths.

## 2. A hereditary theorem for actual integers

**[P] Theorem.** Suppose $3x+d$, with fixed odd $d$ prime to 3, gives the binary edges of a finite set of positive odd integers with at most one missing edge. Every subset $A$ of size $m\ge1$ satisfies
$$
 \begin{array}{ll}
 E_+(A)\le 8m^p,&\min(|A+A|,|A-A|)\ge(m/2)^\lambda,\\
 E_\times(A)\le8\cdot3^{4-p}m^p,&\min(|AA|,|A/A|)\ge(m/6)^\lambda .
 \end{array}                                                        \tag{3}
$$
Energy counts ordered equal pairs of sums or products. For zero missing edges the additive bounds improve to $m^p,m^\lambda$, respectively. For $K\ge1$ paths plus cycles multiply the two energy bounds by $K^{4-p}$ and replace $m$ by $m/K$ in both growth bounds.

The numerical exponents are familiar from discrete cubes, including [Kane and Tao’s cube energy inequality](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v24i2p31). Here the children may depend on the entire prefix. The third child, if present, comes from a missing predecessor. We prove the required inequalities directly.

### 2.1 The tree including the path boundary

**[P]** On any integer $y$ not divisible by 3, choose the unique $a\in\{1,2\}$ with $2^a y\equiv d\bmod3$ and set $U(y)=(2^a y-d)/3$. Stop at a multiple of 3. This formal inverse may pass outside the band or through nonpositive integers. It undoes every real internal binary edge. Define the failure depth as the first $j\ge0$ with $3\mid U^j(y)$, possibly infinite. Cycle vertices have infinite depth. Along the path the depths are the initial depth plus the index, so **at most one vertex fails at each finite depth**.

Split by residues modulo $3^j$, from $j=0$ upwards. A residue class determines the first $j$ inverse decisions or a common earlier failure. A node with an earlier failure has at most one point. Otherwise $U^j$ on this class has slope $2^s/3^j$ for some $s$, so its three children modulo $3^{j+1}$ give the three different residues of $U^j$ modulo 3. The failure child has size at most one. On cycles it is absent. This description survives arbitrary deletion. In particular a nonconstant arithmetic progression of length three in a union of cycles is impossible, since at the first differing ternary digit it needs all three children.

For addition, within a node the next digits add modulo 3 up to a fixed translate. For multiplication first restrict to one unit residue modulo 3. In a node $x=c+3^j t$, $j\ge1$, the next product digit depends on $t_1+t_2$ with unit coefficient $c$. More generally for two nodes with unit representatives $c,d'$ the varying part is $d't_1+ct_2$. For ratios use the linear part $(d')^{-1}t_1-c(d')^{-2}t_2$ modulo 3. These digit calculations justify the same arguments for both operations. The restriction at the multiplicative root matters.

### 2.2 Two scalar inequalities

**[P]** For $a,b\ge0$,
$$
 a^p+b^p+4(ab)^{p/2}\le(a+b)^p,\qquad
 a^\lambda+b^\lambda+(ab)^{\lambda/2}\ge(a+b)^\lambda.                 \tag{4}
$$
Normalize $a,b$ to $1+\sqrt u,1-\sqrt u$ by homogeneity. For $(s,c)=(p,4),(\lambda,1)$ the function
$$
 (1+\sqrt u)^s+(1-\sqrt u)^s+c(1-u)^{s/2}
$$
equals $2^s$ at both ends of $[0,1]$. For powers $u^j$, $j\ge2$, the two contributing coefficients $2\binom{s}{2j}$ and $c(-1)^j\binom{s/2}{j}$ have opposite signs. The absolute ratio of first to second at $j=2$ is $2(s-1)(3-s)/(3c)<1$, and at each increment is multiplied by $(2j+1-s)/(2j+1)<1$. Thus all coefficients from degree two onwards are positive for $p$ and negative for $\lambda$. The convergent binomial expansion on the interior gives convexity and concavity respectively, proving (4) by continuity.

### 2.3 Energy and growth

**[P]** Use either group operation, writing it additively. Suppress unary nodes and stop at singletons. Two children of sizes $a,b$ have disjoint output digits for the three unordered types of pairs. Their energy together is bounded by
$$
 E_a+E_b+4\sqrt{E_aE_b}.                                             \tag{5}
$$
Indeed the mixed energy counts equal differences in the two children and Cauchy–Schwarz applies. This proves $E\le m^p$ by (4) on binary trees.

With a possible singleton third child induct on $F(m)=8m^p-4m^2$. For positive $a,b$, the geometric mean of $1-\tfrac12 a^{2-p}$ and $1-\tfrac12 b^{2-p}$ is at most their arithmetic mean. Using also $a^{2-p}+b^{2-p}\ge2(ab)^{1-p/2}$ gives $\sqrt{F(a)F(b)}\le8(ab)^{p/2}-4ab$. Hence (5) costs at most $F(a+b)-8ab$. If a third child $\{z\}$ occurs, put $l=a+b$. Quadruples with exactly one $z$ have form $z+A=B+B$ or $z+B=A+A$ up to ordering, by the three digits. They cost at most $8ab$, since choosing an element in each large child fixes the remaining entry. Two occurrences on opposite sides cost $4l$, two on the same side at most $4\min(a,b)$, three are impossible, and four cost one. The extra cost beyond $8ab$ is at most $6l+1\le F(l+1)-F(l)$, using $p>2$. The singleton base case holds. This proves the energy assertion within a single tree.

For growth first consider two binary trees of sizes $a,b$. Their sumset has size at least $(ab)^t$, $t=\lambda/2$. Induct at the same digit depth, allowing an empty child. Order the children so the two digit increments agree in $\mathbb F_3$ after the unit multipliers above. The mixed types coincide in output digit and the two pure types each have their own digit. For child sizes $a_i,b_i$ the induction therefore needs
$$
 (a_0b_0)^t+(a_1b_1)^t+
 \max((a_0b_1)^t,(a_1b_0)^t)\ge ((a_0+a_1)(b_0+b_1))^t .
$$
By continuity take positive sizes and set $x=a_1/a_0\ge y=b_1/b_0$ after exchanging factors. The minimum of $(1+x^t+x^t y^t)/(1+y)^t$ on $0\le y\le x$ occurs at an endpoint, since its derivative has the sign of $x^t y^{t-1}-1-x^t$, a decreasing function. At zero use subadditivity of the $t$ power, at $x$ use (4). This proves all four growth claims on binary trees by using the appropriate signs or unit multipliers.

At every triple split discard its singleton child. Each such split remains a binary split in the pruned tree, so the number discarded is less than the number of surviving leaves. This leaves at least $m/2$ points. For multiplication split first into the two unit classes and the possible single multiple of 3. One class contains at least $m/3$ points. Use it for growth. For energy, when a set is partitioned into $h$ groups, the fourth root of energy is subadditive. Indeed the pair-sum count is the sum of the mixed convolutions, whose $\ell^2$ norms are at most $(E_i E_j)^{1/4}$ by the same difference count. The triangle inequality and $\sum m_i^{p/4}\le h^{1-p/4}m^{p/4}$ suffice. This handles the three classes and also $K$ paths by grouping all cycles with the first path. This proves (3).

**[P, R] Sharpness of the tree step.** For $C_j=\{\sum_{i<j}\epsilon_i3^i:\epsilon_i=0,1\}$, the set $1+6C_j$ has binary branching, additive energy $6^j$ and sum and difference sizes $3^j$. For products use $7^{C_j}=\{7^u:u\in C_j\}$, also odd. It has binary branching since $v_3(7^s-1)=1+v_3(s)$ for $s>0$ by expansion for $3\nmid s$ and repeated cubing. Its multiplicative energy is $6^j$ and its product and ratio sizes $3^j$. These are tree examples only. Optimality on actual chains is open.

### 2.4 What would an integer energy estimate have to achieve?

**[P]** In a common phase cell of §4 take $R$ rows, a fixed layer at the central column and $n+O(1)$ past positions, $1<D<2$. Equality of central integer differences forces equality of the entire past signed bit string. In the normalized recurrence (8) below, subtract two differences and read backwards modulo 3. The forcing digit lies in $[-2,2]$ times a unit, so it must vanish. Conversely equal strings give central differences congruent modulo $3^{n+O(1)}$, hence equal with a sufficiently large additive constant. Thus with $e=D-1$,
$$
  |A-A|\le 3^{en+o(n)},\qquad E_+(A)\ge R^4\,3^{-en-o(n)} .          \tag{6}
$$
This concerns actual central integers, because the normalization at that column is common. If $E_+(A)\le R^{2+\delta+o(1)}$ uniformly on these sets, then $b/e\le\lambda/(2-\delta)$ for positive rate $b=\limsup \log R/n$. Sidon energy would give $\lambda/2$. Even $\delta=1/6$ would give $6\lambda/11<0.865$. For binary sets with at most one exception, (3) gives only $\lambda/(4-p)>1$ by this comparison. There is no justification for substituting the energy of one orbit into the symbolic block count in Wave 204 §3, which uses all legal strings with multiplicities.

**[R]** For a binary set with at most one exception, a Balog–Szemerédi–Gowers extraction cannot yield an unbounded core of bounded doubling. Every $m$-point core already has doubling $\gg m^{\lambda-1}$. An energy premise $E\ge m^3/K'$ itself requires $K'\gg m^{3-p}$. [Freiman-type structure theorems](https://arxiv.org/abs/math/0505198) need a small sumset input, and the [Gowers–Green–Manners–Tao bounded-torsion theorem](https://arxiv.org/abs/2404.02244) does not discard the carries of an integer embedding. Standard sum-product lower bounds, including the [real-incidence approach](https://ocw.mit.edu/courses/18-225-graph-theory-and-additive-combinatorics-fall-2023/mit18_225_f23_lec_full.pdf), have no opposing small-product or small-sum upper bound from closure. Even a maximum-sized product set is compatible with §1.3. This diagnoses the direct comparisons, without excluding arguments using more information.

**[P, R] A stronger height comparison.** For any set of $m$ integers in this band, the multiplicity of a product $z$ is at most its divisor count. For each $\epsilon>0$, $a+1\le2^a\le l^{\epsilon a}$ for primes $l\ge2^{1/\epsilon}$. For each smaller prime the supremum of $(a+1)l^{-\epsilon a}$ is finite. Multiplying over prime powers gives $\tau(z)\ll_\epsilon z^\epsilon$. Since $z\ll_D X^2$, at $m\ge X^\delta$ for fixed $\delta>0$ this proves
$$
 E_\times(S)=m^{2+o(1)},\qquad |SS|=m^{2-o(1)}
$$
by summing multiplicities and applying Cauchy–Schwarz. The same argument for each fixed $k$ bounds the multiplicity of a $k$-fold product by $\tau(z)^{k-1}$. Thus the product side alone can satisfy [Bourgain–Chang’s higher-fold alternative](https://arxiv.org/abs/math/0309055). The [Rudnev–Stevens two-fold exponent](https://arxiv.org/abs/2005.11145) $4/3+2/1167$ following the Solymosi approach is already below the separate growth powers of (3). A lower bound on the least common multiple does not supply the missing upper bound on products.

## 3. Incidences and the missing arithmetic in the circulations

### 3.1 Exactly how many lines hit?

**[P, R]** For fixed odd $q,d$ and a word $w$ of length $k$ let $s_i=\sum_{j<i}a_j$. The line of its composition is
$$
 2^{s_k} y=q^k x+d\sum_{i<k}q^{k-1-i}2^{s_i}.
$$
For odd endpoints its equation forces every intermediate valuation. Reducing modulo $2^{a_0}$ first gives an integral first image. After substitution the remaining equation, reduced modulo two, forces that image odd. Iterate, using oddness of the final endpoint on the last step. Conversely the genuine itinerary gives the equation. For positive $q x+d$ throughout, the grid incidence count for any chosen alphabet is exactly the number of starts following it for $k$ steps and returning to $S$ at time $k$. Distinct words cannot duplicate a line with an odd hit. When the induced binary graph is injective and all intermediates must be in $S$, the count is exactly
$$
 I_k^{\rm int}=\#\{\text{cycle vertices in the induced graph}\}
               +\sum_{\text{induced paths }P}(|P|-k)_+ .
$$
The endpoint-only count may be larger. In particular $|S|-kK\le I_k^{\rm int}\le I_k\le |S|$.

This recovers the zero-accidental-incidence check of Wave 137B, Test 242. For $q=3$ the two compositions have numerators $9x+7d$ and $9x+5d$ over 8, hence difference $d/4$. Their odd domains are disjoint. A trajectory does not give invariance under every word. For $m=|S|$ and $L$ lines the [Szemerédi–Trotter upper scale](https://ocw.mit.edu/courses/18-225-graph-theory-and-additive-combinatorics-fall-2023/mit18_225_f23_lec_full.pdf) already includes $m^2$ points and $(m^2L)^{2/3}$. Counting all lengths through $O(\log X)$ supplies at most $O(m\log X)$ hits. For a direct three-dimensional lift, take points $(x,y,z)\in S^3$ and planes $2^{s_k}y-q^kx=dQ_w$ parallel to the $z$ axis. There are at most $m^2$ hits, and whole vertical fibers are collinear. Even the balanced $m^2$-point lift $(x,y,0)$ with $m^2$ planes would have [point-plane upper scale](https://www.bristol.ac.uk/people/person/Misha-Rudnev-f2d3f435-1483-44ef-86c4-b6fc5f16c24c/) $m^3$ before collinearity costs, against at most $m$ hits. The genuine scarcity of hits holds before invoking an incidence bound.

### 3.2 A sumset test across different starts

**[P]** The following elementary packing lemma is the key distinction from the aligned implications in Wave 204. It uses only integer states at tile boundaries, a common multiplier and small divisible score differences.

Let $A_0=3^P$, $B=2^b\asymp A_0$. Let $m$ labels occur twice per chunk of $N=2m$ tiles, in orders $\pi_c(1),\ldots,\pi_c(N)$. A row $\rho$ specifies an integer vector $Y(\rho)$ of length $m$, injectively. At tile time $t$ in chunk $c$, suppose
$$
 Bz_{t+1}(\rho)=A_0z_t(\rho)+F_t+Y_{\pi_c(i)}(\rho),\qquad
 z_t(\rho)\in\mathbb Z,\quad |z_t(\rho)|\le H .                         \tag{7}
$$
Here $i$ is the position in the chunk, $F_t$ is row independent, and $Y_e$ is divisible by $3^g$ with $|Y_e|\le C P A_0$. Choose $r$ disjoint windows, each of $L$ whole chunks. For each aligned tile across windows make a row of a matrix with one 1 in each of $r$ blocks of $m$ columns, at the corresponding edge. Suppose its rank is $rm-r+1$ and $2rCP A_0<B3^g$. If the first label has at most $J$ possible values then the number $R$ of integer-realized rows satisfies
$$
                 (R/J)^r\le 2rH+1 .
$$

Retain a largest fiber of the first label. Independently choose one row in each window. Map the ordered tuple to the sum of its $r$ initial states. For a collision, subtract the two sums of (7) at the first tile. The forcing difference is divisible by $B$ and by $3^g$, and strictly smaller than their product. Thus it vanishes and the next state sums agree. Continue through the windows. The concatenation of the $r$ label-vector differences lies in the matrix kernel. The kernel already contains the $r-1$ dimensional space of blockwise constants summing to zero. The rank assumption gives equality, and the fixed first labels force all constants zero. Injectivity of $Y$ proves the packing inequality. In particular no individual coincidence of the $r$ summands was assumed.

**[P] Why the rank holds.** Take independent uniform shuffles of two copies of each label, as in Wave 204. For fixed $r$ take $L=r+2$ and use $rL$ consecutive chunks. Work modulo two. For a putative nonconstant kernel vector let $h\ge1$ be the largest minority-bit count among its $r$ blocks. Expose all orders except those of a block attaining $h$. In each of the $L$ independent comparisons the minority positions of this block are uniform among $\binom{2m}{2h}$ choices. The other blocks prescribe them exactly. For that $h$ there are at most $[2(h+1)\binom mh]^r$ candidate vectors. Therefore the failure probability is at most
$$
 \sum_{h=1}^{\lfloor m/2\rfloor}
 [2(h+1)]^r\binom mh^{\,r-2L}=o(1),
$$
using $\binom{2m}{2h}\ge\binom mh^2$ and $\binom mh\ge m$. Modulo-two rank is a lower bound on rational rank by a nonzero minor. The matching upper bound follows from the constants. The argument is independent of the configuration graph and of the orientation fiber.

### 3.3 Application to Wave 204-Astra-A §5

**[P]** Recall the construction. An 8-regular multigraph on $v$ vertices has $m=4v$ edges. An Eulerian orientation is encoded by edge bits relative to reference directions. Balanced differences of orientations are circulations. Freeze short-cycle edges in a common fiber. In each chunk shuffle two copies of every edge. The aligned detection condition asks that any allowed large union of observed cells meet the cycle support of every nonzero circulation. The weighted version uses a tile of $P$ columns for each edge occurrence, $v=\lfloor P^{1/3}\rfloor$, $n=NP$ and $T=\lfloor(\log v)^{1/4}\rfloor$ chunks. A separate orientation is chosen at each retained internal slot. The slots have a final blank guard $g=\lfloor\sqrt P\rfloor$, a common floor prefix at that slot and common total floor increment $b$ on each tile. The phase choice in that construction is fixed across the rows.

For clarity, with $u_j\in\{0,1\}$, $z_j=2^{2-u_j}x_j$ and floor clock $B_j$, the normalized equation is
$$
  2^{B_{j+1}-B_j}z_{j+1}=3z_j+d\,2^{2-u_j}.                            \tag{8}
$$
In (7) use the all-zero-layer tile score for $F_t$. The additional label for edge $e$ is exactly
$$
 Y_e=-2d\sum_{j\ {\rm retained}}3^{P-1-j}2^{B_{tP+j}-B_{tP}}\,u_{e,j}.
$$
It is copy independent and divisible by $3^g$. Each summand is $O_d(3^P)$, and the last differing slot in two strings precludes equal labels by reduction modulo three after removing its power of three. Thus $J\le 2^P$, $H=O_D(3^n)$, and the strict smallness condition holds for every fixed $r$ at large $P$. The packing inequality gives
$$
    \frac{\log R}{n}\le\frac1N+\frac{\lambda}{r}+o(1).
$$
For every $\epsilon>0$ fix $r>\lambda/\epsilon$ before taking the limit. Eventually $T\ge r(r+2)$. This proves that the probability of even one realizable subfamily of rate above $\epsilon$ tends to zero. The certificate is uniform over the choice of subfamily. It also holds jointly with any placement property having probability tending to one, in particular the long-cycle detection event of Wave 204. In fact take $r=\lfloor\sqrt{T/2}\rfloor$, $L=r+2$. The same failure bound is at most $m(m+2)^r m^{-r-4}=o(1)$, and $rP=o(3^g)$. This gives a rate $O(1/\sqrt T)$ with probability tending to one.

**[P] Compatibility with positive aligned rate.** Here is a check that the rank test does not simply select placements that already failed the original aligned test. Match eight half-edges per vertex uniformly. The expected number of simple $j$-cycles, including loops and parallel pairs, is at most
$$
 \prod_{i=0}^{j-1}\frac{56(v-i)}{8v-2i-1}\le (7+O(1/v))^j .
$$
Indeed choose distinct vertices in order, choose ordered incident half-edges at each, and expose the matches. The expected total length below $j_0=(\log v)/4$ is $o(v)$, so the number of edges to freeze is $o(v)$ with probability tending to one. Subdivide each chunk into $T$ nearly equal cells. Any selection covering fractions $p_i$ with $\sum p_i\ge0.99$ misses a fixed $j$-cycle with probability at most $\prod_i(1-p_i)^{2j}\le\exp(-1.98j)$ by sampling without replacement. Since $\exp(1.98)>7$ (already its degree-six Taylor sum exceeds 7), the sum over $j\ge j_0$ times $2^{T^2}=v^{o(1)}$ tends to zero. Thus the original detection and the new rank test hold simultaneously with probability tending to one.

There are at least $(105/24)^v$ Eulerian orientations by pairing the eight local ends in 105 ways and orienting the resulting circuits. Each output orientation is compatible with at most $4!$ pairings per vertex. Freezing the short-cycle edges in the most populated fiber costs a factor $2^{o(v)}$. A nonzero circulation must have a cycle in its support by leaf removal. Hence the selected cells detect all nonzero balanced combinations of the remaining orientation bits, also over residue rings.

For the weighted schedule take arbitrarily large $P$ with $\|P\lambda\|<1/P$, by the pigeonhole principle on fractional parts and irrationality. The phase drift across the $TN$ tiles is $O(TN/P)=o(1)$. Start in a fixed interior arc and choose slots in a phase arc of length $0<e_0<\min(D-1,3-\lambda)$, omitting both guards of length $g$ and points within the drift distance of the two cuts. Uniform averaging in §1 leaves $(e_0+o(1))P$ slots, with common prefix floors. The resulting aligned code has rate at least $e_0\log(105/24)/8-o(1)$.

For completeness the guards also recover the aligned score test. In a balanced sum of coefficient norm $k=3^{o(g)}$, a length-$l$ partial score is $O(kP3^l)$ for $l\le P$. If a block score vanishes modulo $3^{\text{length}}$, peel its rightmost piece starting at a tile boundary. This piece is divisible by $3^l$ by concatenation and, if nonzero, by $2^{\lambda g+O(1)}$ from its blank initial guard. Size forces zero. Divide out $3^l$ and repeat. For the modulus $2^{\text{floor increment}}$ peel from the left using the blank final guard's $3^g$. Thus every wholly covered tile has zero combined label. Rounding any fixed number of intervals of total union length at least $(1-o(1))n$ inward to whole tiles and cells loses $O(N/T+1)$ tiles. The observed cells detect the combined labels, which form a circulation by linearity. This explains why the aligned score test can pass at positive rate even as the shifted packing bound forces zero rate.

**[P] Unweighted version.** Here a chunk consists of $N$ optional positions of the phase rotation in an arc of length $e_0$, with $n\sim N/e_0$. The first two chunks span $(2+o(1))n$ time columns by the uniform averaging in §1. They prescribe the normalized initial state modulo $2^{B_t-B_0}$ by (8), where $t$ ends those chunks and $B_t-B_0=(2+o(1))n\lambda$, hence at most one possible start of size $O(3^n)$. Its subsequent layer bits are forced by the actual iteration and $v_2(z)=2-u$. Fix any nonconstant edge-bit vector of minority size $h$. Conditional on the first two permutations, the third produces its required bit string with probability at most $\binom{2m}{2h}^{-1}$. Summing over vectors gives at most $2\sum_{1\le h\le m/2}1/\binom mh=o(1)$, by separating $h=1$ and using $\binom m2$ thereafter. At most two constant vectors remain. This proof treats a fixed floor clock and slot schedule independent of the shuffles.

**[R] Scope.** Aligned, balanced tuple implications only compare rows at common times. The new lemma uses a single extra transport implication for sums with **different time origins**. Independently chosen CRT tags can jump at a boundary even when all aligned tests pass. A jump invalidates the induction in (7). The rank test is sufficient, with an explicit failure condition, and is not asserted necessary. We have not proved that the grid hitting condition forces rank on every adversarial placement, nor that all abstract positive-rate codes have these repeated labels. No claim of logical minimality among all conceivable arithmetic conditions is needed.

**[P] Energy of the symbolic model.** If one orientation fiber has size $M$ and coordinatewise energy $E$, then taking its Cartesian power over $s$ independent slots gives energy $E^s$ because copying coordinates is injective and preserves pair-sum equality both ways. Tile-label vectors preserve this equality too, since a last nonzero difference of two pair sums has digit $\pm1$ or $\pm2$, a unit modulo three. A fixed fiber with $E>M^2$ can therefore have superquadratic energy in its powers. This observation gives no uniform excess exponent when $M$ itself grows. The rank obstruction works without any lower bound on energy.

## 4. A joint tuple bound for genuine band duration

### 4.1 The separation input

**[P]** Write $e=D-1\in(0,1)$, $n=\lceil\log_3 X\rceil$. Consider rows of $2n+O(1)$ steps in the band at fixed $d$ prime to 3, distinct at each fixed column. This includes sliding windows of a distinct path and all surviving starts since the map is injective here. Take $B_t=\lfloor\theta+t\lambda\rfloor$ with $\theta=\log(x_0/X)+o(1)$ shifted upwards by a common $o(1)$ larger than the log errors. Put $u_t=B_t-\sum_{j<t}a_j$. Then $0\le\{\theta+t\lambda\}+u_t<D+o(1)$ with a common enlargement. Thus there are only two layers, (8) holds exactly, and the optional positions have phase in an arc of length $e+o(1)$. Splitting at all floor and arc cuts costs $O(n)$ cells. Work in one cell. Every interval of length $l$ has $el+o(n)$ optional positions uniformly, by §1, with the estimate trivial for $l=o(n)$.

We give the separation argument to specify precisely the external input from Wave 204 §2. Use the [rational case of Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf). For fixed independent rational forms at each of $\infty,2,3$, a full basis at each place in dimension $r\ge2$, the integer vectors with product of all local absolute values at most a fixed negative power of their maximum norm lie in finitely many proper rational linear subspaces. For dimension one use the product formula. This is the only deep theorem used.

Take any signed combination $w_t$ of the normalized states with bounded integer coefficients and boundedly many rows. Suppose the combined forcing in (8) vanishes on disjoint intervals $[t_j,e_j)$, bounded in number with total length $\ge(1+\xi)n$, $\xi>0$ fixed. On every interval of length $\gg n$ the two endpoint values of $w$ are zero for sufficiently large $n$.

Indeed, for a contrary sequence take a subsequence on which relative lengths converge, dropping terms of zero limiting length and retaining positive excess. With $T$ the window length set
$$
 Y_j=3^{T-t_j}2^{B_{t_j}-B_0}w_{t_j}
    =3^{T-e_j}2^{B_{e_j}-B_0}w_{e_j}.
$$
They have size $O(3^{T+n})$, pairwise differences $O(T3^T)$ by telescoping (8), and divisibility by $3^{T-t_j}2^{B_{e_j}-B_0}$. Any zero coordinate forces all zero, since each nonzero multiple has size at least $3^{T+e_j-t_j-O(1)}$ whereas all the differences are $O(T3^T)$. Otherwise pass to a smallest-dimensional rational subspace containing infinitely many of the vectors. In dimension $r$ choose earliest independent coordinates $i_1<\cdots<i_r$ at 3 and latest independent coordinates $j_1<\cdots<j_r$ at 2. At infinity use one coordinate and the other differences from it in any coordinate basis. These are fixed forms in integer coordinates obtained by projecting onto a coordinate basis of the subspace. The intervals of indices $[i_a,j_a]$ cover all indices. Indeed prefix and suffix ranks through any index sum to at least $r+1$ because they share a nonzero functional. Greedy independence gives $i_a\le j_a$. The prefix rank counts $i_a$ up to the index, and the suffix rank counts $j_a$ from that index on, so at least one pair straddles it. Hence the spans from $t_{i_a}$ to $e_{j_a}$ cover the selected intervals. At infinity the bound is $3^{rT+n+o(n)}$, at 3 it is $3^{-rT+\sum_a t_{i_a}}$, and at 2 it is $3^{-\sum_a e_{j_a}+O(1)}$. Therefore the product in the theorem is at most
$$
  3^{\,n-\sum_a(e_{j_a}-t_{i_a})+o(n)}\le 3^{-\xi n/2}
$$
eventually. The norm is at most $3^{O(n)}$ and grows, contradicting minimal dimension. This proves separation.

### 4.2 One sampling law for two tuple sizes

**[P]** Take a past of $m=n+C$ step positions, $C$ a sufficiently large fixed integer. Its layer string identifies the row by (8) modulo $2^{B_m-B_0}>2^{D+2}X$ at the start. Let $G$ be the following layer block of length $\lceil(1-a+\xi)n\rceil$, $a=3/10$, $0<\xi<a$. Let $R$ count the rows. **Sample $G$ by a uniform row, then sample $k$ rows independently conditional on this $G$.** In particular there is no size-to-the-$k$ reweighting of the fibers. The tuple entropy is
$$
 k\log R-(k-1)H(G)\ge k\log R-(k-1)(1-a+\xi)en-o(n).
$$
Here and below entropy is in bits. At each optional past position take the tuple of bit differences against its first member. A nonzero symbol specifies every bit. The zero symbol leaves two choices.

The symbols on any cyclic interval of $\lceil an\rceil$ past positions determine the full past symbol sequence, even when comparing different $G$ fibers. For two tuples with those read symbols equal, compare their respective row differences against their first members. The difference of differences has zero forcing on that interval (at most two pieces), and on $G$ by internal agreement in each tuple. Section 4.1 forces zero at the start of $G$. Decode backwards by (8) modulo 3 as in (6). Each comparison involves only two pairs. No decoder for general $k$-sums is being assumed.

Let $s_k$ be the mean probability of a nonzero symbol, over optional past positions and the sampling. Give the symbols positive weights $w(\sigma)$ with $w(0)=1$ and total $Z$. For each read interval the entropy of its symbols is at most the sum of their cross entropies $\log Z-\mathbb E\log w(\sigma)$, by subadditivity and $\log u\le (u-1)/\ln 2$. Average uniformly over cyclic starting points, so every position is read a fraction $a+o(1)$ of the time. Given the full symbols there are at most two choices per optional zero and a unique choice elsewhere to specify the tuple of past strings. Writing $\beta=\log R/(en)$, we obtain
$$
 k\beta\le (k-1)(1-a+\xi)+1-s_k+
 a\left(\log Z-\mathbb E\log w(\sigma)\right)+o(1).                   \tag{9}
$$

For an optional position $i$ let $t_i(G)$ be the conditional row probability of a one. Set $v=\mathbb E[t_i(1-t_i)]$, $w_2=\mathbb E[t_i^2(1-t_i)^2]$, averaging uniformly over $i$ and by the common law of $G$. Conditional independence gives $s_3=3v$. For four rows the probabilities of a singleton minority and a two-two split are $A=4v-8w_2$ and $B=6w_2$. In particular $3A+4B=12v$. Use the following weights in (9).

| Rows | Nonzero patterns | Weight per pattern | Normalizer |
|---|---|---|---|
| 3 | 6 | $2^{-25/8}$ | $Z_3=1+6\cdot2^{-25/8}$ |
| 4 | 8 singleton, 6 split | $2^{-23/6},2^{-4}$ respectively | $Z_4=1+8\cdot2^{-23/6}+6\cdot2^{-4}$ |

Substitution yields, up to $O(\xi)+o(1)$,
$$
 \beta\le\frac{2(1-a)+1+a\log Z_3}{3}-\frac v{16},\qquad
 \beta\le\frac{3(1-a)+1+a\log Z_4}{4}+\frac{3v}{20}.
$$
The $w_2$ term cancels exactly. Average these inequalities with weights $12:5$ to cancel $v$, then let $\xi$ decrease. With $\log Z_3<7552/10000$, $\log Z_4<9533/10000$, the claimed bound follows. This is strictly below $1-0.39845/3$, so also below the unrounded three-row coefficient of Wave 204. The same inequalities hold even if the laws depend on $n$.

**[P, C] Numerical certificate.** With $M=10^6$, the four integer comparisons are
$$
 \begin{split}
 114626^8 2^{25}&>M^8,\quad 70154^6 2^{23}>M^6,\\
 (M+6\cdot114626)^{10000}&<2^{7552}M^{10000},\\
 (M+8\cdot70154+6\cdot62500)^{10000}&<2^{9533}M^{10000}.
 \end{split}
$$
They are replayed in `stress.py`. The convex combination of the two rational upper bounds is exactly $5895491/6800000$. The cell loss is subexponential. For an induced set with $K$ paths, all but at most $(2n+O(1))K$ vertices provide full rows, including every cycle vertex even when a row wraps. Thus
$$
 |S|\le (2n+O(1))K+X^{\,\frac{5895491}{6800000}\frac{D-1}{\lambda}+o(1)}.
$$
This applies in particular to one exception, and to the length in edges of a distinct path up to the same $O(n)$ term. For widths or alphabets where a prior bound is better one takes the minimum. The improvement is a compatibility constraint on the Wave 204 relaxation itself. It does not make the rate vanish.

### 4.3 Full valuations in a narrow band

**[P]** There is also an energy consequence for full valuations when $1<D<2$. Discard the first $n+C$ vertices of each path, retain the cycles, and group the remaining vertices by the phase cell of their preceding $n+C$ steps and by their final layer. Within each of $O_D(n)$ groups, the normalized endpoints branch at most twice at every ternary digit. Indeed their residue modulo $3^j$ determines the last $j$ forcing bits by backwards decoding in (8). Once they agree, the next digit has at most two choices by that same equation, since the two possible preceding digits $d\,2^{2-u}$ are different modulo three. At depth $n+C$ the residues separate distinct endpoints by size. The final normalization is common and all endpoints are units modulo 3. Thus §2 applies to each group after splitting units at the root for multiplication. For every $m$-point subset of the retained vertices both energies are $O_D(n^{4-p}m^p)$ and all four growth quantities are $\gg_D(m/n)^\lambda$. This loses only subpower factors for polynomial-size sets.

## 5. Exact controls

**[C]** All sizes count distinct vertices. The table encodes the requested ratios as exact fractions with common denominator $m$. The triple $(s,h,p_0)$ gives the numerators of $|S+S|/m, |S-S|/m, |SS|/m$ in that order. Vectors use depths $(1,2,4,8,16)$. The first entry of $I$, divided by $m$, is the literal $3S+1$ binary closure fraction. $I$ counts genuine binary endpoint incidences whether or not intermediate points are in $S$. $J$ uses the indicated native map, with an equals sign for $J=I$. For variable offsets $J$ counts observed internal binary windows using their recorded offsets. The native unrestricted counts for cycles are $m$ at all depths. The file `matrix.tsv` also records unrestricted native counts and genuine internal binary counts separately.

B and F are binary and full band winners. G takes the glide up to but excluding the first smaller odd state. M161, M1024 and A193 start at $2^{161}-1,2^{1024}-1,2^{193}-5$. The other glide seeds come from the examples of Waves 150B and 202-Astra-B. Ray rows use the first 257 vertices and “band” uses the earliest longest factor-eight window in the first 4,097 vertices. The records are limited to these finite samples.

| Sample | $m$ | $E_+$ | $E_\times$ | $(s,h,p_0)$ | $I$ | $J$ |
|---|---:|---:|---:|---|---|---|
| B24 / 1 | 15 | 435 | 435 | 120,211,120 | 14,13,11,7,0 | = |
| F24 / 1 | 15 | 435 | 435 | 120,211,120 | 14,13,11,7,0 | = |
| B24 / 2 | 27 | 1431 | 1431 | 378,703,378 | 26,25,23,19,11 | = |
| F24 / 2 | 33 | 2145 | 2145 | 561,1057,561 | 29,25,18,9,0 | = |
| B24 / 3 | 35 | 2415 | 2415 | 630,1191,630 | 34,33,31,27,19 | = |
| F24 / 3 | 51 | 5151 | 5151 | 1326,2551,1326 | 45,39,28,16,3 | = |
| $3x-1$ from 1 | 1 | 1 | 1 | 1,1,1 | 1,1,1,1,1 | = |
| $3x-1$ from 5 | 2 | 6 | 6 | 3,3,3 | 0,0,0,0,0 | 2,2,2,2,2 |
| $3x-1$ from 17 | 7 | 107 | 91 | 26,35,28 | 0,0,0,0,0 | 6,5,3,0,0 |
| $3x+5$ from 19 | 3 | 15 | 15 | 6,7,6 | 0,0,0,0,0 | 2,1,0,0,0 |
| $3x+5$ from 23 | 3 | 15 | 15 | 6,7,6 | 0,0,0,0,0 | 3,3,3,3,3 |
| $3x+5$ from 187 | 17 | 633 | 561 | 145,237,153 | 0,0,0,0,0 | 15,13,9,4,0 |
| $3x+5$ from 347 | 17 | 569 | 561 | 152,269,153 | 0,0,0,0,0 | 15,13,9,2,0 |
| $3x+29$ from 3811 | 41 | 3321 | 3321 | 861,1641,861 | 0,0,0,0,0 | 35,30,23,11,2 |
| $3x+29$ from 7055 | 41 | 3321 | 3321 | 861,1641,861 | 0,0,0,0,0 | 35,30,22,12,0 |
| $5x+1$ from 13 | 3 | 15 | 15 | 6,7,6 | 0,0,0,0,0 | 2,1,0,0,0 |
| $5x+1$ from 17 | 3 | 15 | 15 | 6,7,6 | 0,0,0,0,0 | 1,0,0,0,0 |
| G 27 | 37 | 4597 | 2701 | 508,815,703 | 32,28,21,13,2 | = |
| G 703 | 51 | 5327 | 5151 | 1304,2465,1326 | 44,38,30,18,3 | = |
| G 9663 | 34 | 2278 | 2278 | 595,1123,595 | 27,23,19,15,7 | = |
| G 77031 | 56 | 6216 | 6216 | 1596,3081,1596 | 50,44,33,22,6 | = |
| G 63728127 | 237 | 112101 | 112101 | 28203,55933,28203 | 211,187,148,96,39 | = |
| G 1027431 | 115 | 26335 | 26335 | 6670,13111,6670 | 101,88,65,36,5 | = |
| G 159487 | 45 | 4005 | 4005 | 1035,1981,1035 | 37,33,28,24,16 | = |
| G M161 | 420 | 352380 | 352380 | 88410,175981,88410 | 365,323,262,194,149 | = |
| G M1024 | 2565 | 13155885 | 13155885 | 3290895,6576661,3290895 | 2193,1907,1517,1196,1040 | = |
| G A193 | 199 | 79003 | 79003 | 19900,39403,19900 | 184,170,149,123,113 | = |
| 28b | 257 | 131841 | 131841 | 33153,65793,33153 | 72,17,1,0,0 | 256,255,253,249,241 |
| 28b band | 203 | 82215 | 82215 | 20706,41007,20706 | 65,24,5,0,0 | 202,201,199,195,187 |
| 768 | 257 | 131877 | 131841 | 33147,65775,33153 | 128,60,20,2,1 | 256,255,253,249,241 |
| 768 band | 6 | 66 | 66 | 21,31,21 | 3,2,0,0,0 | 5,4,2,0,0 |
| P2 | 257 | 131841 | 131841 | 33153,65793,33153 | 99,35,2,0,0 | 256,255,253,249,241 |
| P2 band | 183 | 66795 | 66795 | 16836,33307,16836 | 73,29,5,0,0 | 182,181,179,175,167 |
| 28d | 257 | 131841 | 131841 | 33153,65793,33153 | 136,69,19,0,0 | 256,255,253,249,241 |
| 28d band | 16 | 496 | 496 | 136,241,136 | 9,5,1,0,0 | 13,10,4,0,0 |
| plainLift | 70 | 35226 | 9730 | 1355,1355,2485 | 0,0,0,0,0 | = |
| tag | 70 | 44730 | 9730 | 1107,1107,2485 | 0,0,0,0,0 | = |
| tag5 | 350 | 419650 | 244650 | 54535,103531,61425 | 280,210,70,0,0 | = |
| seam | 140 | 109060 | 39060 | 7114,12013,9870 | 0,0,0,0,0 | = |
| AP | 288 | 393888 | 165600 | 31470,62227,41616 | 264,240,192,96,0 | = |
| Sidon | 288 | 165600 | 165600 | 41616,82657,41616 | 264,240,192,96,0 | = |

### 5.1 Sampling and comparisons

**[C]** For $m$ distinct positive integers the two Sidon minima are $2m^2-m$, obtained by allowing only the two orderings of each unequal unordered pair and one of each diagonal. All 27 binary winners for $16\le b\le24$ hit both minima. Of all 75 binary winners, 61 are additively and 75 multiplicatively Sidon. Of the 75 full winners the counts are 49 and 74. The three large special glides hit both minima. The glide from 27 has additive excess 1,896. Both length-41 shifted cycles hit both minima despite exact native full closure. The finite evidence supports neither a universal Sidon law nor a universal superquadratic excess.

For each of the six $b=24$ winners we drew eight matched sets in each of four classes, with a single Python integer sampler seeded by 207. Conditional lifts replace each entry uniformly in its class in the same band, resampling duplicates. The table gives **sums of per-set statistics** over 48 sets per row. Every row sums to 1,408 vertices.

| Preserved modulus | $\sum E_+$ | $\sum E_\times$ | $\sum(s,h,p_0)$ | $\sum I$ | Both Sidon |
|---|---:|---:|---|---|---:|
| 2, uniform odd | 96104 | 96096 | 25079,47388,25080 | 0,0,0,0,0 | 47 |
| $2^8$ | 96096 | 96096 | 25080,47392,25080 | 0,0,0,0,0 | 48 |
| $2\cdot3^5$ | 96096 | 96096 | 25080,47392,25080 | 0,0,0,0,0 | 48 |
| $2^8 3^5$ | 96096 | 96096 | 25080,47392,25080 | 0,1,0,0,0 | 48 |

These entries also specify all individual energy and incidence rows given their matched sizes, by using the simultaneous Sidon values and zero incidences except in two cases. Uniform odd F24 / 2 replicate 7 has $(E_+,E_\times,s,h,p_0)=(2153,2145,560,1053,561)$. Joint-lift F24 / 3 replicate 5 has the sole depth-two hit. Replicates start at zero. That hit has no internal first edge. The two matched sets in §1.3 use $X=2^{96},r=12,M=24$ with starts in the prescribed class at or above $9X/8$, taking consecutive or randomly spaced lifts. Their incidence vectors coincide.

**[C] Native ray checks.** The implemented controls follow Wave 202-Astra-B §§1,4 and Wave 203-Astra-B §5. Each step is checked as $2^a y=3x+d_i$ with odd $y$. For 28b start at $12\cdot2^{80}+1$, use successive differences of $\lfloor\log(3^j128^{32}/(128+j)^{32})\rfloor$ and round strictly up to residue 5 or 7 modulo 12 for letters 1 or 2. Mod-768 starts at 1 and uses only the four first-valuation classes reached on that ray. P2 starts at $2^{161}-1$, uses the concatenation of binary words by length then lexicographic order for the expansion choices and the first successful contraction row with lexicographically least offsets. For 28d start at $2^{2048}+3$. The exact game uses modulus $2^{18}$, horizon 20, cap 7 and offsets 1 and 37. It keeps the earlier optimum on ties and tests the genuine move first. Its surviving anchor count stabilizes at 65,096. All 4,096 edges fit the first clock with target 512.

| Ray | $\sum a$ | $\max a$ | $d_i\ne1$ | Genuine one-letter valuation failures | Genuine two-step backward failures |
|---|---:|---:|---:|---:|---:|
| 28b | 6330 | 2 | 2752 | 1410 | 2151 |
| Mod-768 | 4096 | 1 | 2080 | 2080 | 2079 |
| 28c P2 | 6381 | 2 | 2382 | 0 | 2067 |
| 28d | 5982 | 7 | 1653 | 0 | 0 |

**[R]** Inverse tests of bounded length do not ensure the row-independent forcing in (8). A genuine valuation at a source can coexist with a different successor. For $3x-1$, $3x+5$ and $3x+29$ the ternary argument survives, so it cannot alone exclude all cycles. Quintupling changes the multiplier and the residue argument. As a supplementary control, removing powers of $t$ from $(1+t)x+d$ over $\mathbb F_2[t]$ on odd masks of degree at most $\deg d$ gives cycle lists $(1),(1,2),(1,3),(1,1,1,2)$ at $d=1,13,31,35$ [C]. These masks have no ordered-integer band with the two rational primes used here.

### 5.2 An explicit circulation with integer tags

**[C]** Use two vertices joined by eight parallel edges, all references pointing in one direction. The 70 Eulerian orientations are the weight-four vectors. Four chunks each shuffle two copies of every edge, with seed 221 chosen for coverage. Divide each chunk in half. All 28 pairs of distinct cells meet at least seven edges, so their complement contains no cycle. A single cell succeeds in four of eight cases. This is a finite instance of the detection mechanism. The construction does not require extrapolating this small graph to large girth.

The orientations have 1,107 coordinatewise sums and $E_+=44,730$ against the Sidon minimum 9,730. The unweighted clock is $B_j=\lfloor\log((17/16)3^j)\rfloor$, with the first 64 positive positions of phase below $3/8$ carrying the copies. All 70 length-170 words fail at $X=3^{43}$ because the least nonnegative residue for $z_0$ exceeds $16X$. Their scalar scores have 1,107 sums. At $X'=3^{186}$, lifting the same words to the first admissible normalized starts at or above $17X'/4$ realizes every word in width $11/8$. The `plainLift` set consists of those 70 physical starts. The change of height and representative changes their energy.

For the weighted test use $P=53$, $A_0=3^{53}$, $B=2^{84}$, $X=A_0^{16}$ and the same clock. Retain one slot, index 12, at prefix floor 19 in each tile. Its coefficient is $-2^{20}3^{40}$. The exact 64-tile start residue again exceeds $16X$ for all 70 rows. At each interior boundary impose the past six tiles modulo $A_0^6$ and the future six modulo $B^6$. Lift each edge coefficient separately to the least nonnegative CRT representative and take the constant at or immediately below the nominal height in its class. Every tested column has 70 distinct tags. **All 3,640 joins fail equality**, while every jump is a multiple of $A_0^6 B^5$. At tile 24, counted from zero, all 70 complete interiors have the prescribed integral odd states and stay in width $11/8$. The `tag` set uses the physical starts, `tag5` the first five columns and `seam` both sides of the following join.

For $r=2,L=2$ the matrix in §3 has rank 15 over $\mathbb F_2$. Fixing the first bit to zero gives $35^2=1,225$ distinct mixed-window sums of label strings. A separate larger placement test with 64 labels, seed 207, $r=20,L=14$ gives rank $1261=20\cdot64-19$. The finite examples verify the mechanism. The asymptotic rank assertion is proved by counting in §3.

## 6. Verification and elimination filter

**[C]** Run `bash replay.sh` beside the supplied sources. The script applies `ulimit -v 240000` and `timeout 12s` per compiler or program, uses GCC `-O2 -Wall -Wextra -Werror -std=c11` and `-lm`, verifies reference hashes and rejects total elapsed time of 20 seconds or more. No network or third-party Python package is required. The reference run passed all five output comparisons on 377 sets in 6.863 seconds. A clean source-only extraction regenerated the same outputs in 7.277 seconds. Both runs had zero errors.

* `bands.c` visits all $2^{26}$ odd starts below $2^{27}$ once. The minimum and maximum occupied octave determine every requested band containing a prefix. A record is updated just before that octave range changes and at termination, retaining the longest initial binary prefix separately. No later prefix can fit after the octave span reaches three or the top octave exceeds 26. Before each update of the actual state $x<2^{27}$, so $3x+1<2^{29}$. The scan stops at 1 and a 512-vertex assertion detects any other trapped repeat. Direct independent scans through $b=13$ and verification of all 150 winners agree.
* `controls.py` checks first-edge intersections literally and checks binary lines by explicit word enumeration through depths 1, 2, 4 and 8 on all positive odds below 500 for five maps. For large sets `collisions.c` buckets sums, positive differences and products modulo $2^{61}-1$ using exact unsigned arithmetic with 128-bit products. Every repeated bucket, including its first pair, is recounted with Python integers. A singleton cannot hide an equality. Diagonals have weight one and unordered off-diagonal pairs weight two. Difference energy independently checks $E_+$. Both implementations agree on every sample of size 30 through 80.
* `rays.py` and `rays_policy.c` regenerate the four rays. `circulation.py` verifies the slot schedules by integer powers, CRT residues, affine recurrences, cell coverage and binary ranks. `stress.py` tests the tree invariant on 16,384 initial binary runs, the scalar-bound consequences with conservative rational exponents, the extremal tree models and the integer entropy certificate. `tables.py` renders the main and band tables from `matrix.tsv`.

| Inference under test | Verdict | Decisive check |
|---|---|---|
| Almost every source having an internal successor forces a power saving | [R] | $X^{1-o(1)}$ examples for $1/\eta=o(\log X)$ tending to infinity |
| A single path may contain arbitrary low-doubling cores | [R] | Hereditary simultaneous growth (3) |
| Many words supply many incidences per odd source | [R] | Exactly one possible word per depth |
| Small aligned energy alone kills the circulation model | [R] as a deduction from (3) | The tree exponent is insufficient in (6). The rank argument uses time shifts |
| Random weighted placements admit positive-rate bounded integer realizations | [R] | Shifted sum transport and full rank modulo two |
| The three- and four-row symbol laws can be optimized independently without loss | [R] | Common conditional variance in (9) |
| A uniform energy bound with $\delta=1/6$ in (6), or a replacement for rank on general long paths | [H] | Either would require arithmetic information beyond the corresponding comparison here |

**[H] Remaining gaps.** The first obstacle to extending the shifted argument is to obtain many distinguishable sums of transported forcings on genuine rows without the blank guards and repeated-label design. The second is to force such a conclusion at every positive rate. The argument does not supply these facts. Nothing here turns finite evidence for Sidon behavior into a universal theorem.

## Appendix · All band winners

**[C]** The host is $[2^b,2^{b+D}]$. Ties use the smallest start. For $u=m(m+1)/2$ and $e_*=2m^2-m$, deviations list
$$
 (E_+-e_*,\ E_\times-e_*,\ u-s,\ m^2-m+1-h,\ u-p_0).
$$
A lone 0 means all five vanish. For B the incidence vector is $(m-k)_+$ at the five depths, except at start 1 where all entries are 1. F lists the actual binary incidences separately. All rates use the row's own $m$ as denominator.

| $b$ | $D$ | B start | B $m$ | B deviations | F start | F $m$ | F deviations | F $I$ |
|---:|---:|---:|---:|---|---:|---:|---|---|
| 0 | 1 | 1 | 1 | 0 | 1 | 1 | 0 | 1,1,1,1,1 |
| 0 | 2 | 1 | 1 | 0 | 1 | 1 | 0 | 1,1,1,1,1 |
| 0 | 3 | 3 | 2 | 0 | 3 | 3 | 4,0,1,2,0 | 2,1,1,1,1 |
| 1 | 1 | 3 | 1 | 0 | 3 | 1 | 0 | 0,0,0,0,0 |
| 1 | 2 | 3 | 2 | 0 | 3 | 2 | 0 | 1,0,0,0,0 |
| 1 | 3 | 9 | 3 | 4,0,1,2,0 | 9 | 3 | 4,0,1,2,0 | 2,1,0,0,0 |
| 2 | 1 | 5 | 1 | 0 | 5 | 1 | 0 | 0,0,0,0,0 |
| 2 | 2 | 9 | 3 | 4,0,1,2,0 | 9 | 3 | 4,0,1,2,0 | 2,1,0,0,0 |
| 2 | 3 | 9 | 5 | 28,0,5,10,0 | 25 | 7 | 60,0,8,20,0 | 4,2,0,0,0 |
| 3 | 1 | 9 | 1 | 0 | 9 | 1 | 0 | 0,0,0,0,0 |
| 3 | 2 | 11 | 3 | 0 | 25 | 6 | 28,0,4,12,0 | 4,2,0,0,0 |
| 3 | 3 | 15 | 4 | 0 | 33 | 7 | 52,0,8,20,0 | 5,3,0,0,0 |
| 4 | 1 | 25 | 3 | 0 | 25 | 3 | 0 | 2,1,0,0,0 |
| 4 | 2 | 27 | 4 | 0 | 27 | 4 | 0 | 3,2,0,0,0 |
| 4 | 3 | 27 | 6 | 0 | 97 | 8 | 40,0,4,18,0 | 6,4,1,0,0 |
| 5 | 1 | 35 | 2 | 0 | 35 | 2 | 0 | 1,0,0,0,0 |
| 5 | 2 | 39 | 5 | 0 | 97 | 8 | 40,0,4,18,0 | 6,4,1,0,0 |
| 5 | 3 | 47 | 11 | 48,0,6,24,0 | 129 | 17 | 504,0,51,150,0 | 15,13,9,3,0 |
| 6 | 1 | 75 | 3 | 0 | 75 | 3 | 0 | 2,1,0,0,0 |
| 6 | 2 | 71 | 10 | 40,0,5,20,0 | 189 | 11 | 64,0,9,28,0 | 9,8,6,2,0 |
| 6 | 3 | 71 | 12 | 60,0,8,28,0 | 417 | 23 | 744,0,71,242,0 | 20,17,11,2,0 |
| 7 | 1 | 185 | 4 | 0 | 185 | 4 | 0 | 3,2,0,0,0 |
| 7 | 2 | 417 | 10 | 16,0,2,8,0 | 417 | 10 | 16,0,2,8,0 | 9,8,6,2,0 |
| 7 | 3 | 897 | 13 | 16,0,2,8,0 | 651 | 20 | 264,0,32,102,0 | 16,12,7,0,0 |
| 8 | 1 | 377 | 5 | 0 | 377 | 5 | 0 | 4,3,1,0,0 |
| 8 | 2 | 897 | 13 | 16,0,2,8,0 | 897 | 13 | 16,0,2,8,0 | 12,11,9,5,0 |
| 8 | 3 | 897 | 13 | 16,0,2,8,0 | 939 | 16 | 56,8,7,24,1 | 13,10,4,0,0 |
| 9 | 1 | 825 | 7 | 0 | 825 | 7 | 0 | 6,5,3,0,0 |
| 9 | 2 | 603 | 10 | 8,0,1,4,0 | 1299 | 13 | 8,0,1,4,0 | 9,5,1,0,0 |
| 9 | 3 | 1017 | 13 | 24,0,3,12,0 | 1071 | 18 | 40,0,6,20,0 | 16,14,10,3,0 |
| 10 | 1 | 1529 | 6 | 0 | 1529 | 6 | 0 | 5,4,2,0,0 |
| 10 | 2 | 3489 | 11 | 0 | 3489 | 12 | 0 | 10,9,7,3,0 |
| 10 | 3 | 1115 | 14 | 16,0,2,8,0 | 5625 | 20 | 8,0,1,4,0 | 16,12,7,1,0 |
| 11 | 1 | 2667 | 6 | 0 | 2667 | 6 | 0 | 5,4,2,0,0 |
| 11 | 2 | 4665 | 12 | 0 | 8017 | 14 | 8,0,1,4,0 | 10,6,1,0,0 |
| 11 | 3 | 4665 | 17 | 0 | 3951 | 21 | 36,0,5,18,0 | 18,15,9,1,0 |
| 12 | 1 | 6969 | 8 | 0 | 6969 | 8 | 0 | 7,6,4,0,0 |
| 12 | 2 | 5865 | 17 | 0 | 5865 | 17 | 0 | 16,15,13,9,1 |
| 12 | 3 | 5865 | 18 | 0 | 8487 | 26 | 24,0,3,12,0 | 22,18,10,2,0 |
| 13 | 1 | 15009 | 8 | 0 | 15009 | 8 | 0 | 7,6,4,0,0 |
| 13 | 2 | 14457 | 13 | 0 | 17673 | 16 | 8,0,1,4,0 | 14,12,8,3,0 |
| 13 | 3 | 20715 | 17 | 16,0,2,8,0 | 18411 | 26 | 8,0,1,4,0 | 22,18,10,0,0 |
| 14 | 1 | 18299 | 9 | 0 | 18299 | 9 | 0 | 8,7,5,1,0 |
| 14 | 2 | 51769 | 16 | 0 | 53817 | 21 | 0 | 19,17,13,5,0 |
| 14 | 3 | 54537 | 21 | 0 | 41067 | 30 | 0 | 26,23,18,10,0 |
| 15 | 1 | 40043 | 10 | 0 | 40043 | 10 | 0 | 9,8,6,2,0 |
| 15 | 2 | 45915 | 17 | 0 | 80697 | 22 | 0 | 19,16,11,7,0 |
| 15 | 3 | 38891 | 26 | 0 | 89865 | 34 | 16,0,2,8,0 | 31,28,22,13,5 |
| 16 | 1 | 100857 | 11 | 0 | 100857 | 11 | 0 | 10,9,7,3,0 |
| 16 | 2 | 90971 | 15 | 0 | 166785 | 19 | 0 | 17,15,11,3,0 |
| 16 | 3 | 226617 | 28 | 0 | 207867 | 37 | 24,0,3,12,0 | 31,25,13,2,0 |
| 17 | 1 | 141179 | 10 | 0 | 141179 | 10 | 0 | 9,8,6,2,0 |
| 17 | 2 | 226617 | 24 | 0 | 226617 | 24 | 0 | 23,22,20,16,8 |
| 17 | 3 | 226617 | 24 | 0 | 590241 | 43 | 0 | 40,37,31,19,3 |
| 18 | 1 | 305019 | 10 | 0 | 305019 | 10 | 0 | 9,8,6,2,0 |
| 18 | 2 | 423147 | 22 | 0 | 880033 | 25 | 0 | 23,21,17,10,2 |
| 18 | 3 | 968193 | 25 | 0 | 1342881 | 38 | 0 | 34,30,22,12,0 |
| 19 | 1 | 1008289 | 13 | 0 | 1008289 | 13 | 0 | 12,11,9,5,0 |
| 19 | 2 | 563247 | 23 | 0 | 1750681 | 27 | 0 | 23,19,12,4,0 |
| 19 | 3 | 651207 | 31 | 0 | 2500491 | 41 | 0 | 33,25,11,0,0 |
| 20 | 1 | 1371243 | 14 | 0 | 1371243 | 14 | 0 | 13,12,10,6,0 |
| 20 | 2 | 1584123 | 22 | 0 | 2444715 | 28 | 0 | 25,22,16,8,0 |
| 20 | 3 | 2682795 | 30 | 0 | 5226681 | 43 | 0 | 38,33,23,11,2 |
| 21 | 1 | 2681963 | 12 | 0 | 2681963 | 12 | 0 | 11,10,8,4,0 |
| 21 | 2 | 2435963 | 24 | 0 | 5294649 | 25 | 0 | 23,21,17,11,3 |
| 21 | 3 | 2435963 | 30 | 0 | 5393319 | 44 | 0 | 39,34,25,12,0 |
| 22 | 1 | 7420729 | 14 | 0 | 7420729 | 14 | 0 | 13,12,10,6,0 |
| 22 | 2 | 5655273 | 24 | 0 | 9281697 | 31 | 0 | 28,25,20,12,0 |
| 22 | 3 | 5873289 | 30 | 0 | 8800167 | 53 | 8,0,1,4,0 | 47,41,29,12,0 |
| 23 | 1 | 9840507 | 14 | 0 | 9840507 | 14 | 0 | 13,12,10,6,0 |
| 23 | 2 | 19667721 | 26 | 0 | 19667721 | 26 | 0 | 25,24,22,18,10 |
| 23 | 3 | 11298119 | 32 | 0 | 37215291 | 55 | 0 | 48,41,27,7,0 |
| 24 | 1 | 17803131 | 15 | 0 | 17803131 | 15 | 0 | 14,13,11,7,0 |
| 24 | 2 | 24372059 | 27 | 0 | 31025505 | 33 | 0 | 29,25,18,9,0 |
| 24 | 3 | 21921839 | 35 | 0 | 45724641 | 51 | 0 | 45,39,28,16,3 |

---

## Part II — Wave 207-Astra-B (`Test 527`): Multi-Horizon Adaptive Climb-vs-Collision Subspace Game ($c_{\mathrm{sup}} \ge 0.069418102$, Periodic Occupation $L^{0.930581898}$) & Fundamental `0.904794619` Rectangular-Array Floor

# Wave 207-Astra-B · Restarting at a minimum on open Collatz paths

## Results and scope

**[P][C]** Write $B_n(t)=\mathcal A_n^{(1,3)}(t)$ and $A_n(t)=\mathcal A_n(t)$. For the genuine shortcut,
$$
 \boxed{\quad |A_n(t)|\le |B_n(t)|\ll 2^{0.930876289\,n}
       \qquad(t\ge24n).\quad}
$$
For $C_0=1740$ and some $\beta'<\beta=0.930581898$, the same bound holds with exponent $\beta'$ for $t\ge C_0 n$. In particular
$$
 \boxed{c_{\rm sup}\ge 0.069418102,\qquad
 \sup_y\#(\mathcal P_d\cap[y,y+L))\ll_d L^{0.930581898},\qquad
 \sum_{\mathcal C}|\Lambda_{\mathcal C}|^{0.930581898}<\infty .}
$$
For $3x+1$, $F_1(B)$ denotes the natural density of starts whose odd orbit never visits $[1,B]$, and $c_{\rm sup}=\sup\{c\ge0:F_1(B)=O(B^{-c})\}$. The periodic assertions hold for each fixed nonzero odd tripling offset on positive cycles, with $L\ge1$. The constants are ineffective. These are mathematical proofs using the classical Subspace Theorem. There is no Lean certification.

The new step is to keep the first data block, move the second one to a later minimum and allow the guard to move again. A weak collision bound forces the next minimum to be lower. A binary residue together with a rounded real score transmits the needed differences across both gaps. Seven rows and two different bit precisions suffice for the limiting certificate.

**[P] What is optimized.** Section 5 solves a specified scalar relaxation of this adaptive game, including the finite clocks. Its exact limiting value is $0.930581898$ with the stated outward-rounded menu. The unrestricted bit precisions in the same two-piece estimate cannot lower the flat-profile cost below $0.9262066$. Even a rectangular array of arbitrarily many pieces and rows has a cost above $0.9047946$ in the moment estimate of §6. A separate construction tests the underlying separation implications on linearly rising profiles.

**[H] What remains open.** The two actual rates
$$
 \gamma_D(C)=\limsup_{n\to\infty}n^{-1}\log_2\max(1,|D_n(\lfloor Cn\rfloor)|),
 \quad D=A,B,\qquad \gamma_D(\infty)=\inf_C\gamma_D(C)
$$
satisfy $\gamma_A(\infty)\le\gamma_B(\infty)<\beta$. Their exact values are unknown. The maximum with 1 uses the nonnegative counting-exponent convention. Without it, eventual emptiness gives $-\infty$. For fixed linear clocks the quantities are nonincreasing in $C$ in the limit, by §1. Neither a flat formal profile nor a circulation provides a lower bound for genuine starts. No extra exponential saving from the merger sieve, sublinear primitive-cycle count or resolution of the Collatz conjecture is claimed.

Throughout, [P] denotes proof, [C] exact finite computation, [R] a refuted inference and [H] an open claim. The proof starts from the score method of Wave 206-Astra-B, Part II §2. Sections 6–8 develop the comparisons with Waves 204-Astra-A and 205-Astra-A/B. All logs are base two unless written $\ln$.

## 1. From starts to one drift profile

Use $T(x)=x/2$ for even inputs and $(3x+d)/2$ for odd inputs, with $d=1$ unless specified. Write $v_s=T^sz$, $k_s=\#\{i<s:v_i\ {\rm odd}\}$, $\lambda=\log_2 3$, $b_s=\lambda k_s-s$. In the octave $[2^{n-1},2^n)$, $B_n(t)$ requires odd $z$, distinct $v_0,\ldots,v_t$, all at least $z$, and $b_t\ge-1$. The extra condition for $A_n(t)$ excludes $v_i=T^jy$ for any $0<y<z,\ 0\le i,j\le t$. On a non-descending segment of length $Cn$ with $d=1$,
$$
 0\le \ln(v_s/z)-b_s\ln2\le Cn/(3z).
$$
Thus every such prefix satisfies the weight test for large $n$. For longer clocks simply restrict to the required fixed linear prefix.

**[P] Stronger input to the count.** We bound any starts in an arbitrary interval of length $2^n$ satisfying $b_s\ge-o(n)$ uniformly to time $Cn$. Neither the translate nor the absolute heights enter the bound. For a word $H$ of length $l$, weight $j$, and ones at zero-based indices $i$, put
$$
 F(H)=\sum_{H_i=1}2^i3^{j-k_{i+1}(H)},\qquad E(H)=3^{-j}F(H).
$$
Induction gives $2^l v_{\rm out}=3^j v_{\rm in}+dF(H)$ and
$E(HK)=E(H)+2^l3^{-j}E(K)$. The word specifies the residue $-dE(H)\bmod 2^l$ bijectively. Indeed, two lifts separated by $2^l$ after the same $l$ letters have images differing by the odd number $3^j$. This proves the assertion one bit at a time.

Pass to a subsequence attaining the upper rate $\rho$, taking a nonempty family whenever a positive rate is in question. Freeze the counts at a mesh spaced $\lceil\sqrt n\rceil$ letters apart, retaining a largest class at cost $2^{o(n)}$. Compactness of the scaled linear interpolants gives, uniformly on all retained rows, a common limiting drift $b(s)$, with $b(0)=0,\ b\ge0$ and slopes in $[-1,\lambda-1]$ in the secant sense. Any fixed finite set of additional cuts can now have exact counts frozen at polynomial cost. All selections below are made on the limiting profile before rounding the clocks. Lengths and log sizes are in units of $n$. We write “exponent at most $a$” for a bound $2^{an+o(n)}$.

On $[s,t]$ the additive part $dF/2^l$ has exponent at most $b(t)-\min_{[s,t]}b$, since $E=\frac13\sum_{H_i=1}2^{-b_i(H)}$. Hence a fixed balanced sum of states at $t$ has exponent at most $1+b(t)$ by using the full prefix. Balanced means its coefficients sum to zero. This cancels the translate.

Put $p=1/\lambda,\ h=H_2(p)=-p\log_2p-(1-p)\log_2(1-p),\ a=p\log_2(p/(1-p))$. A length $l$ word slice of drift $\Delta=\lambda j-l$ contains at most $2^{hl-a\Delta}$ words, by assigning each word probability $p^j(1-p)^{l-j}$. This is an alphabet bound. Given the first $n$ parities in a half-open interval of length $2^n$, all later symbols are deterministic.

## 2. A trial with two movable gaps

**[P] Geometry.** Use the following time order, permitting empty gaps.
$$
 I=[0,x),\quad J=[r,e),\quad e=r+y,\quad x+y=1,\quad
 G=[s,s+g),\qquad x\le r,\ e\le s.
$$
Use $v=b(x),\ u=b(r)=\min_{[x,r]} b,\ m=\min_{[r,e]}b,\ w=b(e)$, and $z_G=b(s)=\min_{[e,s]}b$. Write $D=w-m,\ \delta=u-m$. Choose the balanced cut
$$
                 x+u=y+D=g_0=(1+u+D)/2.                     \tag{1}
$$
The first trial has $r=x$. It exists uniquely since $2x+b(x)$ increases strictly and $1+b(1)-\min_{[x,1]}b$ is nonincreasing, with opposite inequalities at 0 and 1. For every trial,
$$
 1/(1+\lambda)\le x,y\le\lambda/(1+\lambda)<.614,\qquad
 g_0\le\lambda/2<.793 .
$$
Indeed $u\le v\le(\lambda-1)x,\ D\le(\lambda-1)y$ and $g_0\le\lambda\min(x,y)$.

Take $g>g_0$ sufficiently close. If $e+Ng<C$, one can choose the guard so that
$$
                         b(s+g)-b(s)\ge-w/N .               \tag{2}
$$
Start at $e$. If the test fails, move to a minimum over the proposed guard. Every move drops by more than $w/N$, keeps a record minimum since $e$, and advances by at most $g$. Nonnegativity precludes $N$ failures. In taking $g\downarrow g_0$ the strict margin is fixed first, then $n$ tends to infinity.

### 2.1 The separation calculation

We use the rational case of the [p-adic Subspace Theorem, Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf). For independent fixed forms at each of finitely many places including infinity, integer vectors with product of all local absolute values at most a fixed negative power of their sup norm lie in finitely many proper rational subspaces. We use the two coordinates at 2 and 3, and $U,U-V$ at infinity. The normalizations have $|p|_p=1/p$.

Here is the precise calculation used three times. Let $X,Z$ be balanced state combinations at $a_0,s$, with start drift $b_0$, end drift $z_G$, and binary divisibilities of exponents $l,g$, respectively. Suppose the error in homogeneous propagation from $X$ to $Z$ has exponent at most $z_G-M$. Set $L=s-a_0$, and take $U=3^{k_s-k_{a_0}}X,\ V=2^{Ln}Z$, using actual integer clocks in powers and subscripts. Their sizes have exponent at most $1+L+z_G$, and the error $U-V$ at most $L+z_G-M$. The two finite-place products save $l+L+g$ and $L+z_G-b_0$. The total product exponent is at most
$$
                   1-l-g+b_0+z_G-M.                       \tag{3}
$$
When this is negative and $l>b_0-M,\ g>z_G-M$, each nonzero coordinate dominates the error exponentially. They vanish together or have ratio tending to 1. The height is at most $2^{O(n)}$, so the theorem gives finitely many lines. An infinite surviving line must have $U=V$. In the applications $l+g>1+b_0$, so the required common multiple of $3^{k_s-k_{a_0}}2^{(L+g)n+O(1)}$ exceeds the size bound. Thus both vanish. The same calculation allows an upper bound $\alpha+b(t)$ on the state exponents in place of $1+b(t)$, changing both occurrences of 1 to $\alpha$.

**Two data words identify a row up to $2^{o(n)}$ choices.** For two rows sharing $I,J$, take the comparison at $0,r$ with divisibilities $x,y$. The forcing on $I$ cancels, and the remaining error has exponent at most $u-u=0$. Subdivide the initial interval into $O(2^{\epsilon n})$ intervals of length $2^{(1-\epsilon)n}$. Within each use (3) with $\alpha=1-\epsilon,\ M=u$, end drift $u$, to obtain equality of starts. Let $\epsilon\downarrow0$. This argument handles the equality $x+y=1$ without invoking a zero-margin theorem.

### 2.2 Projecting score differences through both gaps

Draw ordered $k$-tuples of rows, $k\ge2$ fixed, with a common word on $G$ within each tuple. Use the $k-1$ signed differences against row one. Group tuples by their vectors of state differences at $r,s$ together. On a piece $H$ let $f$ denote each signed difference of $dF(H)$, and $l_H$ its integer length. The observed labels are
$$
 \left(f\bmod 2^{l_H},\
  \left\lfloor\frac{f}{2^{l_H}2^{n\theta_H}}\right\rfloor\right),
 \qquad \theta_I=v-u,\quad\theta_J=w-z_G .                   \tag{4}
$$
Both scales are nonnegative. The floor records only the precision that survives the following drop. One may round its scale exponent to an integer.

**Claim.** On either piece one label vector occurs in at most $2^{o(n)}$ groups and each group has at most $2^{o(n)}$ label vectors.

Compare two tuples with the same $I$ labels. In one coordinate write $X,Y,Z$ for the differences of differences at $0,r,s$. Then $X$ is divisible by $2^{l_I}$ by the residue in (4), and $Z$ by $2^{|G|}$ because each tuple agrees internally there. At $x$ the forcing error has exponent at most $v-u$. Thus at $r$ it is at most zero, and at $s$ it is at most $z_G-\min(m,z_G)$. Since $z_G\le w$, this is at most $D$. Equation (3) applies with $b_0=0,l=x,M=\min(m,z_G)$, because $g>y+D$. Hence $X=Z=0$ and $Y$ has exponent at most zero. This gives the first multiplicity bound for $I$.

For the $J$ labels, $Y$ has binary divisibility $l_J$. The error at $e$ has exponent at most $w-z_G$, hence at $s$ at most zero. Use (3) from $r$ with $b_0=u,l=y,M=z_G$. The required margin is $g>x+u$. Also $y>u-z_G$, since $x+u=g_0<1$. Thus $Y=Z=0$.

Conversely a group fixes each difference at $r$, hence the corresponding initial difference to within exponent zero by the full prefix formula, after division by the common slope. This fixes the $I$ residue up to that multiplicity. Propagating backwards over the gap $[x,r]$ leaves uncertainty of exponent $v-u$ at $x$, giving at most $2^{o(n)}$ bins in (4) for each initial difference. The $J$ residue is fixed by the difference at $r$. Propagating backwards from $s$ gives uncertainty of exponent $w-z_G$ at $e$. This proves the claim, including when either gap is empty. $\square$

For $H=I,J$ let $R_H(f)$ count ordered $k$-tuples of piece words with the given vector of **binary** score-difference residues, on the fixed weight slices. Set $E_H=\sum_f R_H(f)^2$. The number of common-guard tuples is at most
$$
                         2^{o(n)}\sqrt{E_I E_J}.              \tag{5}
$$
Indeed for each group multiply the sums of word counts over its realized labels, using two-word identification. Apply Cauchy–Schwarz across groups. For either side, squaring a sum over the labels costs $2^{o(n)}$ by the claim, and their multiplicity across groups costs the same. Discarding the bin coordinate in the resulting sum of squares only increases it. By convexity the number of tuples is at least the number of rows to the $k$-th power divided by the number of possible guards to the $(k-1)$-st power. There is no independence assumption on orbit segments.

## 3. The $k$-row moment and the cost of one trial

**[P]** For $0<q<1$, let $\nu$ be the law of $E$ modulo $2^M$ for $M$ independent Bernoulli($q$) bits. Define
$$
 \begin{aligned}
 e_{k,M}(q)&=\sum_j\left(\sum_i\nu(i)\nu(i+j)\right)^k,\qquad
 A(q)=p\log_2(q/(1-q)),\\
 \tau&=(k-1)/k,\qquad c=\tau h/2,\\
 F_{k,M}(q)&=c-p\log_2 q-(1-p)\log_2(1-q)
                   +\frac{\log_2 e_{k,M}(q)}{2kM}.
 \end{aligned}                                               \tag{6}
$$
The notation $F_{k,M}$ is distinct from the integer score $F(H)$.

Equality of two $k$-row binary labels is equality of the respective vectors of differences against the first row. Normalizing each score by its own power of 3 is legitimate on the final common weight slice. In the auxiliary independent experiment, condition on all prefixes before a fresh $M$-bit chunk. If lower digits agree, the next comparison is between two independent vectors of differences of $k$ independent copies of $\nu$, each copy multiplied by its own odd unit, with a prescribed translation. This follows by concatenation of $E$, including the carry from known lower digits. The multiplier $d$ is a unit too.

Cauchy–Schwarz bounds this probability by the geometric mean of the two self-collision probabilities. For one vector to equal an independent copy of itself, the $k$ scalar differences between copies must all be equal. Their distributions are unit permutations of the autocorrelation in (6). Hölder bounds the sum of their product by $e_{k,M}$. Iterate over chunks, discarding fewer than $M$ letters per subpiece. Each of the $2k$ words on a slice of length $l$ and weight $j$ has probability $q^j(1-q)^{l-j}$ there. Thus the contribution to $\log_2 E_H/(2k)$ is bounded by
$$
              (F_{k,M}(q)-c)l-A(q)(\lambda j-l)+O(1).
$$
Different subpieces can use different precisions and biases.

Use $q_+,M_+$ on $I$ and the part of $J$ after a minimum, and $q_-,M_-$ before that minimum, with $1/2<q_-\le q_+<1$. Write $F_*=\max F_{k,M_\pm}(q_\pm)$, $A_\pm=A(q_\pm)$. The guard costs at most $hg+a w/N$ by (2). In (5), divide logs by $kn$ and let $g\downarrow g_0$. This yields
$$
 \rho\le F_*+c(u+D)-A_+(v+D)+A_-\delta+\tau a w/N.
$$
Since $v\ge u,\ w=m+D,\ \delta=u-m$, we obtain the key inequality
$$
 \boxed{\quad \rho\le F_*+P u-Q m-(Q-P)D,\quad
 P=\max(0,c-A_++A_-),\quad Q=A_- -\tau a/N.\quad}             \tag{7}
$$
Increasing $F_*,P$ or decreasing $Q$ preserves the bound. We will use only actions satisfying
$$
                         Q\ge0,\qquad 0\le P\le .815 Q.       \tag{8}
$$

## 4. Why a weak trial can be restarted

**[P] Restart lemma.** If $\delta\ge .2264D$, the next trial can start its second piece at a minimum $r'$ of the old $J$, with new $u'=m$. If $\delta<.2264D$, (7) gives $\rho\le F_*$ for **every** action satisfying (8). Indeed $P u-Qm=P\delta-(Q-P)m$ and $.815\cdot .2264<.185$.

For the first assertion choose $x'$ by
$$
  2x'+m=1+b(r'+1-x')-\min_{[r',\,r'+1-x']}b.                  \tag{9}
$$
On lengthening the interval by $h_0>0$, the terminal rise can fall by at most $h_0$, since the endpoint falls by at most $h_0$ and the minimum cannot increase. Thus on increasing $x'$ the right side grows at speed at most one. The left side grows at speed two. The signs at 0 and 1 give a unique root.

Write $\xi$ for the first balanced cut. All restart times are at least $\xi$. If $r'\le1$, evaluating (9) at $x'=r'$ gives left side $2r'+b(r')\ge2\xi+b(\xi)$, while the right side is at most $1+b(1)-\min_{[\xi,1]}b$. Thus $x'\le r'$. This is automatic for $r'\ge1$.

The earlier record condition also persists. On $[x,r']$ every height is at least $m$. If $x'<x$, subtract (9) from (1) to get $2(x-x')\le D-\delta$. On the added interval every height is at least
$$
 v-(\lambda-1)(D-\delta)/2\ \ge\ u-\delta=m
$$
since $(\lambda-1)/(\lambda+1)<.2264$. This proves $b(r')=\min_{[x',r']}b$. The new end $e'\le e+.614$. No strict time advance is needed in an iteration of inequalities. $\square$

In particular every $i$-th trial, numbered from 0, has $e_i\le1+.614i$. We can use
$$
 N_i=\max\{N\in\mathbb N:1+.614i+.793N<C\}                     \tag{10}
$$
while $N_i\ge1$. At a common threshold $\rho>F_*$, (7) forces $u_{i+1}\le(Pu_i+F_*-\rho)/Q$ when $Q>0$. It is the allowed height at the second observation that contracts. We never multiply independent probabilities for successive time windows.

**[R] The naive height recursion.** A word of $n+b_s+O(1)$ bits suffices to recover an actual positive state of that bit length. Applying independent upper counts at successive heights only gives their minimum, with multiplicities for possible earlier sources. For example, arbitrarily many copies of one random variable have the same joint entropy as a single copy. In the present problem the first $n$ symbols already determine every later symbol. Also $b_s\sim\omega s$ means log height $n+\omega s+o(n)$, not $(1+\omega)s$ except at the first unit clock. Matching lengths to successive log heights gives a geometric sequence of scales, without a corresponding supply of fresh random bits.

## 5. Exact game and numerical certificates

**[P] Definition.** The full collection of possible Subspace proofs does not specify a game. Here is a precise relaxation of (7)–(10). On each trial the optimizer has all safe actions in the declared menu. The adversary supplies a nonincreasing sequence $0\le u_{i+1}\le u_i\le.36$. The payoff is the minimum over all trials and actions of
$$
                         F_*+P u_i-Q u_{i+1}.                 \tag{11}
$$
Maximize this minimum. The cap follows from $u_0\le(\lambda-1)\lambda/(1+\lambda)<.36$. Taking $D=0$ gives the most permissive bound for fixed $u,m$. If a genuine profile cannot restart at trial $i$, it has rate at most the least $F_*$ there. In (11) we can set $u_i$ and all later entries to zero, weakening the previous constraint. The least $F_*$ cannot decrease as $N$ decreases. Thus (11) dominates every genuine profile, including early stops. Its adversary does not have to realize all transitions by one Lipschitz path.

**Exact solution.** Test a proposed rate $z$, starting with $U=.36$. At each trial the possible incoming heights form $[0,U]$. If $z\le\min F_*$, a zero continuation works. Otherwise require $F_*+P U\ge z$ for every action and replace
$$
 U\ \longleftarrow\ \min\left(U,\ \min_{Q>0}\frac{F_*+P U-z}{Q}\right).
                                                                    \tag{12}
$$
A failed requirement rejects $z$. Every output in the new interval is attained using the largest incoming height, since all $P\ge0$. This proves both directions and gives an exact rational specification of the optimum, also obtainable by intersecting finitely many linear inequalities. Dominance pruning uses the three coordinates $F_*,P,P-Q$, by writing the cost as $F_*+P(u_i-u_{i+1})+(P-Q)u_{i+1}$.

**[C] Menu.** Use $2\le k\le9$. The bias numerators over 10000 at 18 bits are $5750,5800,\ldots,6700$ in steps of 50, together with $5890$ and $5975,6025,\ldots,6675$ in steps of 50. At 20 bits use $6250,6275,6300,6325,6350,6450,6550,6700$. For each $k,q$ use the smaller certified cost. Each $F$ uses the upper moment estimate in §9. Round $F,c,\tau a/N$ up to billionths, use the lower $A_+$ and upper $A_-$ for $P$, and lower $A_-$ for $Q$, then enforce (8). Directed enclosures include a strict numerical cushion. The exact menu is in **bounds.tsv** and **verify.py**.

Every displayed upper endpoint below is infeasible in (12), and one billionth less is feasible. The lower endpoints are solely for the game. For both actual counts each upper endpoint is a valid big-O exponent by strict slack.

| $C$ | Trials available | Upper endpoint | $C$ | Trials available | Upper endpoint |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | .939845186 | 14 | 20 | .931442525 |
| 3 | 2 | .938893293 | 15 | 22 | .931346479 |
| 4 | 4 | .935601544 | 16 | 24 | .931250325 |
| 5 | 6 | .934608484 | 17 | 25 | .931193369 |
| 6 | 7 | .933574003 | 18 | 27 | .931118333 |
| 7 | 9 | .933026675 | 19 | 29 | .931069930 |
| 8 | 11 | .932601243 | 20 | 30 | .931047734 |
| 9 | 12 | .932317490 | 21 | 32 | .931025597 |
| 10 | 14 | .932064130 | 22 | 33 | .930959254 |
| 11 | 15 | .931863858 | 23 | 35 | .930925825 |
| 12 | 17 | .931712454 | 24 | 37 | .930876289 |
| 13 | 19 | .931535333 | $\infty$ | unbounded | .930581898 (value) |

**[P][C] Limit.** Setting the guard-drop charge to zero and minimizing over the entire menu gives
$$
 (k,q_+,q_-,M_+,M_-)=(7,.6300,.6125,20,18),\quad
 (F_*,P,Q_\infty)=(.930581898,.339416820,.416737641).
$$
The two separate upper costs are .930564947 and .930581898. The safety inequality is strict in the limit. The flat sequence gives the lower bound $F_*$ on every game value. Conversely fix any sufficiently large finite $N$ for which this action is safe, and keep using that same $N$ while (10) permits it. For $z>F_*$, (12) reduces the height at each trial by at least $(z-F_*)/Q$. A finite number of trials suffices. This proves the exact limit of (11). It is also the limit if the adversary must supply a coherent drift profile and we apply the same rounded trial costs, since $b\equiv0$ attains the lower bound. For the actual upper bound both unrounded costs using the certified moment are **strictly** below $F_*$. Repeat the finite argument with a threshold between their maximum and $F_*$. This yields the claimed $\beta'<\beta$, with no exchange of an infinite clock and the large-$n$ limit.

**[C] A finite horizon for the strict inequality.** For $N=2000$, the same action has $Q=.416528465$ and still satisfies (8). We have $1+.614\cdot249+.793\cdot2000<1740$. For the actual costs in (7), the strict cushion in §9 allows $F_*=\beta-5\cdot10^{-22}$. At threshold $z=\beta-10^{-22}$, a surviving trial would force $u_{i+1}\le .815u_i-4\cdot10^{-22}/Q$. Since $.815^{250}<10^{-22}$ and $u_0\le .36$, 250 trials give a contradiction. A rate strictly below $z$ suffices to use $z$ as $\beta'$ in the big-O bound. This is a clock multiplier, with no effective lower cutoff for $n$.

**[P] Arbitrary precisions.** With exact (6), all integers $k,M_\pm$, all biases in the stated order and strict limiting safety $P<.815A_-$, the same proof gives the exact variational value $\inf\max_\pm F_{k,M_\pm}(q_\pm)$ over these actions. The flat profile supplies the lower direction even if the optimizer changes the action after every observation. This infinite infimum is bracketed below and above in §6 and here. The finite menu does not certify its exact decimal expansion.

## 6. Multi-block tests and barriers

### 6.1 Separation in arbitrary fixed dimension

**[P]** At disjoint macroscopic pieces $[s_i,t_i]$ in chronological order with zero combined forcing for one balanced integer combination (coefficient norm $2^{o(n)}$), a sufficient test for vanishing of all observed endpoint combinations is
$$
 t_i-s_i>b(s_i)\quad\text{for each }i,\qquad
              \sum_i(t_i-s_i-b(s_i))>1.                     \tag{13}
$$
This sufficient test loses information on rising profiles. Equation (3) uses the actual minimum between observations and is sharper there.

To prove (13), with final clock $T$ and state combination $W$, use integer coordinates
$Y_i=3^{k_T-k_{s_i}}2^{ns_i}W_{s_i}=3^{k_T-k_{t_i}}2^{nt_i}W_{t_i}$.
After dividing by $3^{k_T}$ the sizes have exponent at most 1 and differences at most 0 by the full prefix formula. Each nonzero normalized coordinate has exponent bounded below by $t_i-s_i-b(s_i)+o(1)$ by divisibility. Thus either all vanish or none do. On a minimal rational subspace containing infinitely many surviving vectors take the earliest independent coordinate basis $i_a$ at 3 and latest $j_a$ at 2. At infinity take a basis coordinate and its differences with the others in that basis. Every index $i$ belongs to some $[i_a,j_a]$. Indeed the prefix and suffix ranks through $i$ sum to at least the dimension plus one because the shared coordinate functional is nonzero. Also $i_a\le j_a$. The product exponent is at most
$$
                  1-\sum_a(t_{j_a}-s_{i_a}-b(s_{i_a})).
$$
The spans cover all selected pieces, and the subtracted start heights in the sum are a subset of the nonnegative heights. This is strictly negative by (13). In fixed independent coordinate projections the forms on the subspace are fixed and rational. The Subspace Theorem contradicts minimality, with the product formula sufficient in dimension one.

### 6.2 What arbitrarily high moments can buy

**[P]** On the flat profile, split the unit past into $j\ge2$ equal pieces and use $k\ge2$ rows agreeing on a guard of length just over $1-1/j$. Each piece's score differences identify the guard-start differences by (3). Conversely those differences leave only $2^{o(n)}$ choices at every fixed cut by backward propagation. Thus Hölder in place of (5) uses the $j$-th moment on each piece. In a bit chunk, one takes $j$ independent copies of $k$ scores and requires their vectors of differences to coincide. The worst conditional probability bound must cover identical units and zero translations. For this choice write $e$ for the probability. With $R=1-1/k,\ S=1-1/j$, the cost of this estimate is at least
$$
       hRS-p\log_2 q-(1-p)\log_2(1-q)+\frac{\log_2 e}{kjM}.
$$
The term $hRS$ pays for the guard. There are at most $2^{M(k-1)}$ possible difference vectors, so $e\ge2^{-M(k-1)(j-1)}$ by convexity. The event also holds if every copy has a constant row vector, or if each row is constant across copies. Hence
$$
 e\ge\max\{(\sum\nu^k)^j,(\sum\nu^j)^k\}.
$$
The residue map is bijective. For example $\sum\nu^k=(q^k+(1-q)^k)^M$. The binomial entropy inequality with bias $q^k/(q^k+(1-q)^k)$ shows the cross entropy plus $\log_2(\sum\nu^k)/(kM)$ is at least $h/k$. Consequently the cost is bounded below by
$$
 \max\{h-(1-h)RS,\ h(RS+\max(1/k,1/j))\}
 \ \ge\ h-(1-h)h^2> .9047946.                              \tag{14}
$$
Indeed with $z=\sqrt{RS}$, the second term is at least $h(z^2+1-z)$. Use the first for $z\le h$ and the second for $z\ge h$. For $j=2$, the first bound decreases with $k$, the second increases, and they cross at $1/(1-h)\in(19,20)$. Checking 19 and 20 gives the sharper floor .9262066. These floors persist under mixtures of these costs. They concern the uniform conditional moment bound. A method exploiting joint laws or selective use of carries could evade them.

**[P] A geometric climb is easier in this game.** If $b(t)=\omega t$, $0<\omega\le\lambda-1$, then already $x=y=1/2,\ u=D=w/2=\omega/2$ at the first trial. Take the immediate guard. Both past pieces are rising. The bound before (7) becomes
$$
        F_{k,M_+}(q_+)+(c-A_+)\omega-\tau a\omega(1+\omega)/2 .
$$
For the limiting menu action $A_+>c$. Thus every such profile costs strictly less than the flat one. Even the single-word bound is $H_2((1+\omega)/\lambda)$ by taking the matching bias. No actual family of climbing integers is assumed here.

### 6.3 A positive-rate obstruction on rising formal trajectories

**[P]** There is a separate barrier to deriving rate zero merely by repeating the separated-score implications, even for arbitrarily many fixed observations, fixed tuple sizes and drifting heights. Here is an extension of the circulation construction of Wave 204-Astra-A §5 to shortcut words. Fix $0\le\omega<\lambda-1$. There are arrays of length $Tn$, $T\to\infty$, with common scaled drift $\omega t+o(1)$ on every bounded time interval, of rate at least
$$
                  \frac{\log_2(35/8)}8
                 \left(1-\frac{1+\omega}{\lambda}\right)>0.    \tag{15}
$$
For any fixed number of intervals of union length at least $(1-o(1))n$, take their disjoint components, with common row weights at cuts. A balanced combination whose score on each component vanishes, even just modulo the full binary power or the full ternary weight power, has zero combined tile labels everywhere. The assertion also holds for disjoint observations without coalescing adjacent ones. We give the construction to specify exactly which arithmetic it preserves.

Take $V$ vertices of degree eight with a uniformly random pairing of the $8V$ ends. Put $N=8V,\ T=\lfloor(\log_2 V)^{1/4}\rfloor$. In every chunk of $N$ tiles place two copies of each edge by an independent random permutation. Cut every chunk into $T$ nearly equal cells. For cycles of length $a$, including loops and digons, the expected count is at most
$$
 \prod_{i=0}^{a-1}\frac{56(V-i)}{8V-2i-1}\le(7+O(1/V))^a .
$$
Choose ordered distinct vertices and two ordered ends at each, then expose the required matches. The expected total length below $a_0=(\log_2 V)/4$ is $o(V)$. In any union of cells occupying fractions $p_i$ of the chunks with $\sum p_i\ge.99$, the probability of missing both copies of every edge of a particular cycle is at most $\prod_i(1-p_i)^{2a}\le e^{-1.98a}$. The union bound over $2^{T^2}$ cell sets and $a\ge a_0$ tends to zero since $7<e^{1.98}$. By Markov's inequality fix a graph and orders with short cycles using $o(V)$ edges and every longer cycle met by every such set.

Pair the eight ends locally in $105$ ways and orient the resulting circuits. Each Eulerian orientation admits at most $(4!)^V$ compatible pairings. Thus there are at least $(35/8)^V$ orientations. Freeze the short-cycle edges in a largest class at cost $2^{o(V)}$. Against a reference direction the edge bits of each orientation have fixed incidence divergence. Every balanced linear combination is a circulation. Any nonempty support of a circulation contains a cycle, by removing leaves. Consequently the indicated sets of cells detect every such combination.

Use tile length $P=V,\ n=NP,\ g=\lceil\sqrt P\rceil,\ K=\lceil(1+\omega)P/\lambda\rceil$. Set $S=P-K-4g,\ H=\lfloor S/(\lambda-1)\rfloor$. For large $P$, $H\ge S>0$ and $K-H\ge 2g$, since $\lambda K\ge P$. Begin with $g$ ones. Among $H$ middle symbols put a variable pair $10$ or $01$ when $\lfloor jS/H\rfloor$ increases at $j=1,\ldots,H$, otherwise a single one. Finish with $K-g-H$ ones and $4g$ fixed zeros. The length is $K+S+4g=P$. The first $j$ complete middle symbols have drift $j(\lambda-1)-\lfloor jS/H\rfloor=O(1)$, uniformly in $j$. Both runs of ones have length at least $g$. Each variable slot independently carries an entire frozen-class orientation, read at the tile's edge. Every row has the same weight $K$ per tile and the profile stated above. The number of independent slots divided by $P$ tends to $1-(1+\omega)/\lambda$, proving (15).

At fixed slot boundaries the numbers of earlier and later ones are independent of the swap. Hence the whole-tile score is affine in the edge bits, since a swap contributes $2^i$ or $2^{i+1}$ times the same power of three. The combined scores therefore form a circulation on the graph, identical on every copy. Allow integer coefficient norm $2^{o(g)}$.

For binary divisibility peel tiles from the left. A first partial tile ending at a tile boundary has fixed weight by the common cut counts. Its combined score is divisible by $2^l$ for its length $l$, by concatenation and the odd multiplier from the remaining suffix. Strip the common power of 3 from the final run of ones, whose own terms cancel. If there is any variable contribution left, its absolute size is at most $2^{l-g+O(1)}P\,2^{o(g)}$ by bounded middle drift and the final guard. The initial fixed ones contribute nothing at common weight. Thus the score vanishes. Divide out the consumed power of 2 and repeat. For ternary divisibility peel from the right. A partial tile starting at a tile boundary has combined score divided by $3^{\#\mathrm{ones}}$ of magnitude at most $P2^{o(g)-(\lambda-1)g+O(1)}$, since variable positions follow the initial guard and the fixed terminal terms cancel. Divisibility makes this an integer, hence zero. Continue after dividing out the consumed power of 3. Intervals shorter than two tiles can be discarded. Rounding the wholly covered tiles inward to cells loses $o(N)$ positions for a fixed number of intervals. The graph forces all labels zero.

One may attach positive integer states at tile starts with the prescribed residue $-3^{-K}F\bmod 2^P$. Take a single integer lift $a\in[0,2^P)$ of $-3^{-K}$ and use $aF$ plus a row-independent multiple of $2^P$ nearest the common homogeneous trajectory starting at $3\cdot2^{n-2}$. This preserves cancellation of the scalar label. The perturbation has size $2^{O(P)}$. Run the recurrence exactly within each tile. A detected combination now has zero boundary tags and zero incoming boundary sums. Its combined interior states are $2^{O(P)+o(g)}$ by the affine formula at common cuts. On any macroscopic exact zero-score observation with common counts at cuts, the combined equation holds across all intervening resets by splitting at boundaries. Its initial sum is divisible by the full binary power, hence both endpoints vanish.

**[R] Scope.** Individual boundary resets need not be genuine incoming states. The construction tests the stated implications. It leaves open the effects of exact single-row continuity, coarse-bin conclusions at subcritical total lengths and the actual inverse-merger tests. It does not give integer orbit lower bounds. In particular (14) and (15) are barriers to different relaxations.

## 7. Consequences for periodic states and mergers

**[P] Uniform occupation.** Let $\mathcal P_d$ be the union of the positive shortcut cycles. If the limsup exponent $\rho$ of its maximal occupation in intervals of length $2^n$ exceeds $\beta'$, take a realizing sequence. At the first crossing of drift below $-\epsilon n$ by time $C_0 n$, collect rows by clock and weight. Each class has images in an interval of length at most $2^{(1-\epsilon)n}+O_d(n)$, because the additive part at a prefix minimum is $O_d(n)$. The forward map permutes the union of cycles. Thus the crossing rows contribute at most $2^{(\rho+o(1))(1-\epsilon)n}$ for fixed small $\epsilon>0$, absorbing all clock and weight choices. Decrease $\epsilon$ to zero along a diagonal subsequence. The remaining full-rate family contradicts §5. The argument includes arbitrary translates, so for some $\beta''<\beta$ the maximal occupation is $O_d(L^{\beta''})$ by dyadic rounding.

For shortcut period $S$ and $K$ odd inputs, multiplication gives
$$
   \Lambda_{\mathcal C}=S\ln 2-K\ln 3
       =\sum_{x\ {\rm odd\ in}\ \mathcal C}\ln(1+d/(3x)).
$$
On positive cycles the summands have magnitude $O_d(1/x)$, including finitely many small inputs by increasing the constant. Subadditivity of the $\beta$-power and the dyadic occupation bound give a convergent geometric majorant $\sum_n O_d(2^{(\beta''-\beta)n})$. This proves the announced gap budget.

**[P] The sieve.** For each visited $v_i$ and inverse word of length $j\le t$ and weight $l$, the exact deletion test is
$$
      3^l\mid 2^j v_i-dF(H),\qquad
      0<2^jv_i-dF(H)<3^l z .
$$
For the positive maps the quotient follows that word by the binary residue bijection. For negative offsets one must also keep the inverse path in the allowed state domain, automatic for $d=-1$. This is an exact multi-step test. It is coupled to the individual location, while (7) controls balanced differences and never uses it. For example, at 20 bits and $3n$ the genuine counts are $901$ before deletions, $440$ through depth one and $221$ at full depth. No product of these fractions across windows is justified.

**[R]** A power bound only on $A$ does not automatically control the no-landing density. A smaller source joining later may have already visited the forbidden floor. Nor are arbitrary periodic points least sources. The proof above uses the stronger interval statement. The primitive-count implication in Wave 206 uses an additional estimate $M\ll K^{1+\mu}$ for cycle minima. Even with its quoted $\mu=4.116201$, the product $(1+\mu)\cdot .930876289$ exceeds one. For comparison $.19\cdot5.116201=.97207819$, so the exact .972 target would require $\gamma\le .972/5.116201$ by that argument.

## 8. A self-contained density transfer

This section gives the needed qualitative version of the paired-gap and renewal argument in Wave 205-Astra-A, Appendix A.1 and Appendix B, followed by a direct use of the longer clocks. Its purpose is to justify a **natural** density estimate uniformly as the floor changes.

Let $D_B(x)$ on positive odds be the indicator of never landing at an odd number $\le B$, including time zero. Write $U(x)=(3x+1)/2^{v_2(3x+1)}$ on odds. Then $D_B(x)=D_B(U(x))$ for $x>B$. Define
$$
 f(t)=2^{1-t}\sum_{x\ {\rm odd},\ 2^t\le x<2^{t+1}}D_B(x).
$$
It is bounded, including for negative $t$. We show that it has a limit for fixed $B$ and, for any $A>0,\ T$ large with $B\le2^{T/4}$,
$$
               \lim_{t\to\infty} f(t)
             \le\sup_{s\le T} f(s)+O_A(T^{-A}).              \tag{16}
$$

### 8.1 Primitive frequencies

**[P]** Take independent gaps $G_i$ of mass $2^{-e}$ on $e\ge1$, $S_i=\sum_{l\le i}G_l$, and $B_k^*=\sum_{i=1}^k3^{i-1}2^{-S_i}$. In a ternary modulus use inverse powers of 2. At any unit frequency modulo $3^{k+1}$, the expected modulus of the characteristic function of $B_k^*$ conditional on all disjoint pair sums and any leftover gap is $O_D(k^{-D})$ for every fixed $D$.

Here are details of the decay. Conditional on their sums the pairs split independently and uniformly. At a pair start after $i$ pairs the balanced frequency is $t_i=\xi 2^{-S_{2i}}\bmod 3^{r-2i}$, where $r=k+1$. Mark a pair with sum 3 and $|t_i|>\eta 3^{r-2i}$. The two splits differ in phase by $t_i/4$ in the residue ring, at circular distance at least $\eta/4$ after normalization. Thus each mark costs a factor at most $\exp(-\eta^2/8)$ by the elementary cosine bound. Other pairs cost at most one. We prove that for arbitrary $\varepsilon>0$ the expected product over the first $\lfloor15r/32\rfloor$ pairs is below $\varepsilon$ uniformly for large $r$.

At any fresh start write $t$ for its balanced unit, $r$ for its current conductor exponent and $s=v_2(t)$. First handle $s\ge S_0$, with a large constant $S_0$ chosen below. Since $s<1.6r$, the clock of $a=\lfloor9r/20\rfloor$ pairs exceeds $s+W$ with probability $1-o(1)$ by mean $4a$, variance $4a$, for a fixed large $W$. View gaps as waiting times for heads in independent fair tosses. Among disjoint five-toss groups at times $s+1,\ldots,s+W$, each pattern $11011$ gives a pair start at its first or second head followed by a pair sum of 3, whichever head has even index. With probability as close to 1 as desired there are at least $W/500$ such groups for large $W$, by the binomial variance.

For $n=s+b,\ 1\le b\le W$, the probability of a pair start $S_{2i}=n$ is $2^{-n}\binom{n-1}{2i-1}\ll n^{-1/2}$ per $i$. The total outside $|4i-n-1|\le H\sqrt n$ is $O(H^{-2})$ by binomial variance. In the central range $i\le .27s$ for $S_0$ large. A small frequency requires
$$
 2^b t_i=t/2^s+u3^{r-2i},\qquad
 |u|\le\eta(2^b+1),\qquad
 u\equiv-(t/2^s)9^i3^{-r}\pmod{2^b}.
$$
Indeed $9^i2^{-s}\le2^{-.1s}$ for large $s$, and $u$ is odd. For $b\le3$ there is no candidate if $\eta<1/10$. Otherwise 9 has order $2^{b-3}$ by successive squaring, since $v_2(9-1)=3$. In one period the candidate fraction is $O(\eta)$ by counting odd integers in the indicated range, also when the range contains none. Thus the probability of a small-frequency pair start at this $n$ is $O(H^{-2}+H\eta+2^W/\sqrt{S_0})$. Choose $H$ large, then $\eta$ small, then $W$ large and finally $S_0$ large. Markov's inequality makes the probability of more than $W/1000$ such starts arbitrarily small, and $\exp(-\eta^2 W/8000)$ arbitrarily small too. This gives expected product below $\varepsilon/2$ in the large-$s$ case.

When $s<S_0$, prescribe $S_0+2$ consecutive pair sums 3, an event of fixed positive probability. While small and divisible by 8 the frequency is divided exactly by 8 at each update. If small and not divisible by 8, the next balanced frequency has relative size at least $(1-9\eta)/8>\eta$ for $\eta<1/17$. A mark therefore occurs. Such a trial contracts expected product by a fixed factor less than one. Take a fixed number of trials making its power less than $\varepsilon/2$, stopping for one large-$s$ block if encountered. Their total length fits in $\lfloor15r/32\rfloor$ for all sufficiently large initial $r$. Conditional expectations give the claimed contraction. The remaining exponent is at least $r/16$, and the subsequent frequency is a unit. Induction with $\varepsilon<16^{-D}$ and a bounded initial range proves the estimate. Conditioning on the total clock, or inserting an indicator of any specified total clock before averaging, is allowed by the same bound.

### 8.2 Comparing residue classes

**[P]** For each $b$ let $h_s$ be the subprobability density of $B_b^*$ at total clock $s$ modulo $3^{b+1}$ with respect to uniform measure. Let $\bar h_s$ be its average over lifts of the residue modulo $3^b$. Then
$$
                       \sum_s\|h_s-\bar h_s\|_1\ll_A b^{-A}.
$$
To see this, split off the last $l=\lfloor b/12\rfloor$ gaps. For the head of length $a=b-l$ discard clocks outside $[1.8a,3a]$ and offsets $B_a^*>b^{A+4}$. The first loss is exponentially small by the generating function $z/(2-z)$ on either side of 1 and the second is $O(b^{-A-3})$ since $\mathbb E B_a^*=a/3$. At head clock $u$ the integers $2^u B_a^*$ are distinct. Subtract the last term $3^{a-1}$ and take the binary valuation to recover the last gap, then iterate, with the one-gap case fixed by the clock. They lie in $[0,2^u b^{A+4}]$, each with mass $2^{-u}$. Hence the normalized head density is bounded by $b^{A+4}+3^{b+1}2^{-u}\ll b^{A+4}$. Convolve it at fixed clocks with the independent tail $3^a2^{-u} B_l^*$. The discarded projection keeps only frequencies prime to 3, where the tail multiplier is $O_D(l^{-D})$ by §8.1 at conductor $l+1$. Parseval and Cauchy–Schwarz give the conclusion by taking $D$ sufficiently large, summing $O(b^2)$ clock pairs through $3b$, and discarding the exponential total-clock tail. Projection costs at most twice any discarded mass.

For $B\le2^{t/2}$, the quantity $f_r(t)$ defined like $f$ but restricted to $x\equiv r\bmod3$ and multiplied by 3 therefore satisfies
$$
                  f_r(t)=f(t)+O_A(t^{-A})                     \tag{17}
$$
uniformly in $r$. Indeed put $X=2^t,\ b=\lfloor t/100\rfloor$. Reverse the order of the gaps in the affine odd-iterate formula. At clock $s\le3b$, $W=3^b2^{-s}$, an input in the prescribed cell gives an odd endpoint
$$
 v\equiv B_b^*+Wr\bmod 3^{b+1},\qquad v\in W[X,2X)+B_b^* .
$$
Conversely this condition gives the original input by the inverse recurrence. Integrality follows by reducing along successive powers of 3, and inverse inputs are odd. All earlier heights exceed $B$ by the total clock bound. A total clock exceeding $3b$ costs exponentially little, by counting first $3b$ shortcut parity bits over full binary periods and a partial period of relative size $O(2^{3b}/X)$. For odd starts the first bit is fixed and the others are fair over a full period. The event requires at most $b$ odd letters there.

The real shift is $O(2^b)$ by the gap lower bound 1. Dropping it across at most $2^{3b+1}$ words has negligible normalized cost. Summing the congruence over words gives weight $2 h_s(v-Wr)/(WX)$ per odd $v$ in the unshifted interval, since each word has probability $2^{-s}$. Replacing by $\bar h_s$ costs $O(\|h_s-\bar h_s\|_1)$ by covering with full odd periods, since $WX\gg3^{b+1}$. The resulting sum is independent of $r$. Averaging proves (17).

### 8.3 Convergence and transfer

**[P]** Split the first gap at $t/4$. For gap $j\le t/4$ the odd images fill one odd residue class modulo 3 at scale $t+\lambda-j$, up to a translation $2^{-j}$. The normalization gives coefficient $2^{-j}$ multiplying the corresponding $f_r$. The omitted tail and boundary errors are exponentially small by the binary residue rule. Applying (17) gives
$$
 f(t)=\mathbb E f(t+\lambda-G)+O_A(t^{-A})\qquad (B\le2^{t/4}).
$$
For fixed $B$, iterate $\lfloor t/4\rfloor$ times for $t$ and $t+j$, $j$ any fixed integer. The probability of total gap above $.7t$ is exponentially small by the same generating function. Before that cutoff all intermediate scales exceed $.2t$ for large $t$, so the accumulated error is $o(1)$. The clock law after $m$ steps is $2^{-s}\binom{s-1}{m-1}$, unimodal by ratios and of maximum $O(m^{-1/2})$ by the central binomial bound. Its total variation distance from its unit shift equals its maximum. Thus $f(t+j)-f(t)\to0$, and the equation then gives the same for shift $\lambda$ by truncating the gap. Integer combinations of $1,\lambda$ are dense by irrationality and pigeonholing. Counting changed endpoints gives a modulus $O(|v|+2^{-t})$ for $|v|\le1$. Hence convergence of differences is uniform on bounded shifts by a finite net. The oriented integral $\mathbb E\int_{t+\lambda-G}^t f(s)\,ds$ is locally absolutely continuous with integrable derivative at infinity by the equation. It differs from $(2-\lambda)f(t)$ by $o(1)$, using the finite mean gap. This proves convergence. Summing octaves down from an arbitrary endpoint gives the same natural density on odds, then stripping initial twos gives it on all starts.

For (16) set $g(t)=\max(0,(T/2)^{-A}-t^{-A})$ for $t>T/2$, zero otherwise. For $t>T$, the concave tangent before clipping gives
$g(t)-\mathbb E g(t+\lambda-G)\gg_A t^{-A-1}$
since $\mathbb E G=2>\lambda$. The clipped part costs only $O_A(t^{-A}+1)$ times an exponential tail with $G>t/2$, including its first moment. Thus $f-g$ along these shifts is a bounded submartingale until the first clock at or below $T$, using the equation with exponent $A+2$. That time is finite almost surely by negative mean drift. Stop first at a bounded time and pass by bounded convergence to obtain (16).

Finally choose $T=B^\xi$, $0<\xi<1/4$, and a starting octave $[X,2X)$, $X=2^s,\ s\le T$. A miss stays above $B$ even at even states. From the current height $y$, seek the first coefficient at most $1/2$ within $\lceil C_0\log_2 y\rceil+O(1)$ steps, choosing the clock at least $C_0$ times its octave index. Each success is a new coefficient minimum, with additive part at most half the elapsed clock since each subsequent suffix slope to that minimum is at most one. A successful stage thus ends below $3y/4$ for large $B$. There must be a first failure within $H=O(T^2)$ elapsed steps. Its starting value $v>B$ is in an octave $[Y,2Y)$ with $O(Y^{\beta'})$ candidate failures by §5, increasing $\beta'<\beta$ slightly if needed.

For each fixed elapsed time and weight the relation is $v=q'x+e,\ 0\le e\le H/2$, with $q'\gg v/X$. Hence each $v$ has $O((1+H)X/v)$ original inputs per clock pair. Summing over $O((1+H)^2)$ pairs and all dyadic $Y>B/2$ bounds $f(s)$ by $O(T^6 B^{\beta'-1})$. Apply (16) with $A\xi>1$ and take $\xi$ small enough that $6\xi<\beta-\beta'$. This proves the asserted density exponent. The argument uses half-coefficient failures directly, so it needs no estimate on short cycle lengths or near-equality of powers.

## 9. Exact replay and controls

**[C]** Run **bash replay.sh** beside the sources. The replay sets the virtual-memory limit to 240000 KiB, gives each verifier, compiler and executable 12 seconds, and rejects total runtime of 20 seconds or more. It uses Python integers and rational arithmetic, and C11 compiled with GCC at **-O2 -Wall -Wextra -Werror -std=c11**, linked with **-lm**. No floating-point test, external data download or Lean build is involved. The reference check covers the count table, energy bounds, finite game and strategies. The verified run took **10.863 seconds** with **0 errors**.

### 9.1 Moment arithmetic

For $q=b/10000$ and each input residue $i$ modulo $2^M$, the parity bijection assigns mass $q^{j(i)}(1-q)^{M-j(i)}$ to $-E$. Reflection preserves autocorrelation. Round masses **up** after scaling by $2^{36}$, obtaining integers $w_i$. Compute the complete cyclic autocorrelation $r_j=\sum_i w_iw_{i+j}$ with number-theoretic transforms modulo 998244353 and 1004535809. Both are trial-divided and the required roots from 3 have exact order checked by the half-power. Multiplying opposite Fourier coefficients and applying the forward transform again gives $2^M r_j$ by character orthogonality. CRT is unique since $r_j\le r_0$ by Cauchy–Schwarz, and $r_0$ is checked directly against the modulus product and reconstructed value. Modular products fit 64 bits. The bounded sum of squares is checked during accumulation.

Choose the smallest shift $s\ge0$ with $r_0<2^{29+s}$, put $v_j=\lceil r_j/2^s\rceil$, $t_{0,j}=2^{30}$ and
$t_{k,j}=\lceil t_{k-1,j} v_j/2^{29}\rceil$.
The factors $v_j\le2^{29}$ make the products fit 64 bits. Thus
$$
             e_{k,M}(q)\le 2^{(29+s-72)k-30}\sum_j t_{k,j}.
$$
The verifier uses the right side in (6). The two $F$ columns bracket the resulting **upper estimator**. The asymptotic moment is unknown. The independent 8-bit direct convolution checks all powers through 9 and every rounding step in the summed results.

To evaluate $\log_2 x$, remove powers of 2 to leave $1\le x\le2$ and use $2\sum_{i<52} y^{2i+1}/(2i+1)$, $y=(x-1)/(x+1)$, in numerator and at $x=2$ in denominator. At scale $2^{152}$ the tail costs less than one unit since $y\le1/3$. Rounding $y$ down changes the sum by at most $2/(1-1/9)$ units. Each multiplication pair introduces at most two units of error propagated with ratio at most $1/9$. Including divisions and the factor 2, 1000 units suffice. The lower quotient and that value plus $2^{-115}$ enclose the logarithm. On the listed bias range and $1.58<\lambda<1.59$, the propagated error in $p,h,a,A,F,c,\tau a/N$ is less than $2^{-100}$ by the mean value theorem (the bias log magnitudes are below 2, $p$ stays in $[.62,.64]$, and the log-moment is divided by $2kM$). The added outward cushion of $10^{-21}$ before rounding to billionths exceeds this. All later comparisons in (8), (10) and (12) are integer or rational.

### 9.2 Survival at both clocks

Each entry is $B/A$ as two integer counts. **counts.tsv** contains all 1253 rows, with additional depth-one counts, starting at bit length 2. The four sparse maps use the same verified row at every tested bit length, including the smaller sources in the inverse test.

| Map | Bits | $n$ | $2n$ | $3n$ | $4n$ | $8n$ | $16n$ | $24n$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $3x+1$ | 14 | 367/113 | 106/24 | 42/8 | 13/2 | 0/0 | 0/0 | 0/0 |
| $3x+1$ | 20 | 13680/3977 | 2944/781 | 901/221 | 319/70 | 9/3 | 0/0 | 0/0 |
| $3x-1$ | 14 | 367/114 | 114/30 | 38/11 | 7/1 | 0/0 | 0/0 | 0/0 |
| $3x-1$ | 20 | 13648/3949 | 3044/843 | 1040/252 | 370/100 | 11/4 | 0/0 | 0/0 |
| $3x+5$ | 14 | 367/115 | 100/32 | 51/16 | 19/6 | 0/0 | 0/0 | 0/0 |
| $3x+5$ | 20 | 13725/3968 | 3115/845 | 1001/268 | 349/97 | 5/1 | 0/0 | 0/0 |
| $3x+7$ | 14 | 367/105 | 107/28 | 55/14 | 28/4 | 0/0 | 0/0 | 0/0 |
| $3x+7$ | 20 | 13676/3966 | 3037/845 | 1019/259 | 320/92 | 1/1 | 0/0 | 0/0 |
| $5x+1$ | 14 | 1916/917 | 1674/734 | 1582/678 | 1540/649 | 1474/593 | 1443/578 | 1436/574 |
| $5x+1$ | 15 | 3830/1826 | 3368/1474 | 3173/1355 | 3078/1286 | 2927/1192 | 2869/1168 | 2864/1164 |
| 28b | 20 | 13680/3977 | 2944/781 | 901/221 | 319/70 | 9/3 | 0/0 | 0/0 |
| 28c P2 | 20 | 13680/3977 | 2944/781 | 901/221 | 319/70 | 9/3 | 0/0 | 0/0 |
| 28c P3 | 20 | 13680/3977 | 2944/781 | 901/221 | 319/70 | 9/3 | 0/0 | 0/0 |
| 28d | 20 | 13680/3977 | 2944/781 | 901/221 | 319/70 | 9/3 | 0/0 | 0/0 |
| Mod-768 | 14 | 2731/683 | 2731/683 | 2731/683 | 2731/683 | 2731/683 | 2731/683 |

**[P][C] Enumeration.** Process odd starts in increasing order through the maximum requested clock for the map. At a state, first query its smallest recorded clock from a smaller start. Then insert or improve it. A separate tag detects repeats on the current path. The minimum of prior clocks seen by time $t$ supplies exactly the first deleting depth if it is at most $t$. A repeated suffix is dominated by the first visit. At a descent, every later possible meeting is covered at an earlier clock by the smaller state itself or its odd part. The intervening even states are too small to occur on an eligible later path. Induction on the source justifies both pruning and ignoring even sources. Multiplication and halving use checked four-limb integers. The threshold for multiplier $q_0$ is $q_0^{k_t}\ge2^{t-1}$, computed by integer powers. An independent enumeration keeps **every** path including evens, descents and repeats through nine bits and checks every reported clock and filter.

**Sparse specifications.** We use the static controls specified in Wave 204-Astra-B §6.1 and Wave 206-Astra-B §5.2. Only their edit floors matter here. Along their odd rays $r_i\ge r_0 W_i$ by positive offsets, with $W_i=3^i2^{-\sum_{j<i}a_j}$. In 28b the cumulative clock is $\lfloor\log_2(3^i/G_i)\rfloor$ with $G_i=(1+i/128)^{32}$, giving $W_i\ge1$. In 28c take $G_i=(1+i/512)^{32}$. Below ratio $W/G=512$, boosts 112 and 121 have prefix factors at least one and whole factor $27/16>(515/512)^{32}$. Above it the P2 and P3 contraction returns have prefix multipliers at least $(3/4)^{17}$ and $81/4096$ respectively by the letter caps 2 and 3, P2 length at most 17 and P3 total valuation at most 12. Both times 512 exceed $(529/512)^{32}$. Hence $W_i\ge1/2$. For 28d, $G_i=(1+i/2^{30})^{32}$. Returns of at most 20 letters have expansion $158k-100s\ge644$ or contraction $100s-159k\ge5$, with $s$ total valuation. Expansion below a threshold of at least 512 in $\log_2(W/G)$ increases that quantity by more than 5. Contraction loses at most 110 bits internally by the cap 7, plus less than one bit in $G$. Thus boundary ratios stay at least one and $W_i\ge2^{-110}$. These use the return guarantees of the specified controllers. The replay checks the inequalities needed here, without regenerating the policies.

The seeds are $12\cdot2^{80}+1,\ 2^{161}-1,\ 2^{161}-1,\ 2^{2048}+3$ in table order. All edited inputs therefore exceed $2^{74}$. The maximum genuine state checked through 480 steps from starts below $2^{20}$ is $45119577824$, using the same descent induction. No edit can occur on either side of any tested merger. This equality of finite tables has no asymptotic implication.

**Mod-768 specification.** For odd $x=r+6\cdot2^a j$ the next odd state is $y+18j$. Use the actual shortcut image $2^{a-1}(y+18j)$, then halve as usual. The complete triples $(a,y,\{r\})$ are
$$
\begin{array}{c|c|l}
1&5&1,3\\
1&11&5\\
1&17&11\\
3&11&7,9,19\\
3&17&43,45\\
5&11&21,31,33,69\\
5&17&129,165,175,177\\
7&17&79,81,117,127\text{ each shifted by }192i,\quad0\le i<4 .
\end{array}
$$
The replay checks unique coverage of all odd residues and computes actual intersections. For each tested $4\le n\le14$ the $B$ counts equal the count of $1,3,5,11\bmod12$ plus any of $7,9$ present, and both filtered counts equal the count of $1\bmod12$.

### 9.3 Elimination filter

| Test | Conclusion and scope |
|---|---|
| Fixed $3x+d$ | [P] The score argument survives sign and shift, as a counting theorem should. [C] The cycles through 5 and 17 for $d=-1$, 187 for $d=5$, and 5 for $d=7$ still close. |
| $5x+1$ | [R] The drift tangent cannot be used with the tripling sign since $1/\log_2 5<1/2$. [C] The cycles through 13 and 17 close. Finite survival does not establish escape. |
| Sparse 28b/c/d and Mod-768 | [R] A position-dependent odd offset need not give the same forcing for equal words. The failure is at guard divisibility and the common normalized score law. |
| Carry-free check | [C] With odd numerator $x\mathbin{\rm XOR}2x\mathbin{\rm XOR}d$, offsets $13,31,35$ exhibit periods $3,4,(2,3,5)$. [R] Bit evaluation fails additivity, so the ordered real estimate in (3) has no such justification. |
| Repeated collision or inverse deletion | [R] No multiplication of rate savings follows from deterministic overlapping windows. [H] A stronger estimate using the actual location and inverse-merger constraints could bypass the moment floors. |

The outstanding question is whether the arithmetic of one continuous integer trajectory forces a loss on the flat profiles that maximize the relaxed game. The exact census and the formal circulation separate this question from the numerical optimization.
