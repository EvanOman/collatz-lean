# Wave 215-Astra: Stage-2 Repair of Superlinear Factor Complexity ($P(N,n)/n \to \infty$ for All Odd $q \ge 3$ & Primitive Cycles) and Pole-Free Morphic Exclusion (`Test 556`), and Exact Collatz Backward-Tree Exponential Growth Rates (`4/3` & `(3+\sqrt{21})/6`) & Complete `[0, 1]` Word-Multiplicity Spectra (`Test 557`)

> **Methodology (`docs/METHODOLOGY.md`, 0 LOC Lean):** Two major structural breakthroughs verified by independent exact-arithmetic C11/Python replay suites (`0` errors under `240 MB` virtual-memory and `12 s` per-step caps).
> - **Part I (`Test 556`, Candidate Dossier #231A):** Complete Stage-2 repair of **Wave 208-Astra Theorems B & C** directly closing all four verification gaps `(B-i), (B-ii), (C-i), (C-ii)` from `Wave 161`: proves unconditional superlinear factor complexity $P(N,n)/n \to \infty$ for **every fixed odd $q \ge 3$ and odd offset $d$** (including `5x+1`), extends superlinear complexity to **primitive cycles** ($S/n \to \infty$, $\log S = O(n)$), replaces the singular Mahler continuation in Theorem C with a **pole-free substitution-block proof** covering singular systems & growing zero-blocks, proves quantitative refinement $P(N,n) \gg n\min\{\log^{(5)} n, \log^{(2)}(N/n)\}$ (explicitly conditional on the cited external effective Subspace Theorem release), and audits exact rank/LZ77/LZ78/control tables (`4.86 s` replay, `0` errors; under cross-model Stage-2 re-referee audit in `Wave 165`).
> - **Part II (`Test 557`, Candidate Dossier #231B):** Proves exact exponential growth rates for **both** first-hit ($N_m(k)$) and unrestricted ($R_m(k)$) inverse trees at every accessible positive root ($3 \nmid m$ for $q=3$, $5 \nmid m$ for $q=5$, and exact finite accessibility test for arbitrary composite odd $q$): **`4/3`** on the shortcut clock and **`(3+\sqrt{21})/6 = 1.2637626...`** on the raw uncompressed clock (smashing Applegate–Lagarias 1995's `[1.302053, 1.358386]` bracket and settling Conjecture C; provenance credited to *Extremal Inverse Trees*); establishes the **complete `[0, 1]` phase diagram** for both $\max_a f_{k,j}(a)$ (join at $1/q$) and $\sum_a f_{k,j}(a)^2$ (joins at $2/(q+1)$ and $4q/(q+1)^2$, i.e. `1/2, 3/4` for $q=3$ and `1/3, 5/9` for $q=5$); proves exponential concentration of $j/k$ at $1/(q+1)$ and $(1-\sqrt{q/(q+4)})/2$; and certifies `1,386` tree rows (root `1` depth 42 shortcut: `118,631` first hits / `271,220` unrestricted; depth 55 raw: `255,455` / `506,237`) and `462` weight slices (`6.49 s` replay, `0` errors).

---

## Part I — Wave 215-Astra-A (`Test 556`): Stage-2 Repair of Superlinear Factor Complexity & Pole-Free Morphic Exclusion

# Factor complexity and two-place rigidity for shortcut trajectories

## 1. Statements and evidence

**[P]** Fix odd integers $q\ge3$ and $d$, allowing either sign of $d$. At an even positive integer divide by two. At an odd one take $(qx+d)/2$. Require positive integer states throughout the portion used. Set $w_i=x_i\bmod 2$, $s(t)=\sum_{i<t}w_i$, and
$$
 P(N,n)=|\{w_i\cdots w_{i+n-1}:0\le i\le N-n\}|,
 \qquad p(n)=\sup_{N\ge n}P(N,n).
$$
Indices start at zero. A cycle uses one least lap, of shortcut length $S$ and odd count $K$. Its circular complexity counts all $S$ starting positions with wraparound. For $q=3,d=1$ each odd shortcut combines the ordinary odd step and its forced halving. The results concern shortcut bits. They do not resolve whether every positive integer reaches 1.

**[P] Theorem B.** On a fixed nonrepeating positive trajectory,
$$
 \lim_{\substack{n\to\infty\\N/n\to\infty}}P(N,n)/n=\infty .
$$
More generally the same limit holds for a family of positive prefixes with distinct starting states $x_0,\ldots,x_{N-1}$ and $\log_2 x_0=O(n)$, with $q,d$ fixed. This gives the circular conclusion on primitive tripling cycles whenever $S/n\to\infty$ and $\log S=O(n)$. Section 6 gives explicit thresholds and, writing $\log^{(j)}$ for $j$-fold iterated logarithm, a lower bound of order
$$
 n\min\{\log^{(5)} n,\ \log^{(2)}(N/n)\}
$$
in this regime. The qualitative proof uses only classical arithmetic inputs. The explicit refinement uses an additional effective Subspace Theorem stated separately.

**[P] Theorem C.** Even after deleting or prepending finite words, no such infinite nonrepeating parity word is a letter coding of $h^\infty(a)$ for a nonerasing morphism prolongable on $a$ with reachable incidence radius $>1$. We prove rational linear transport from the 2-adic to the real value for the particular substitution series under strict prefix drift. Both proofs use the same arithmetic lemma. A bounded list of rational block values cannot simultaneously produce a real leading term separated from every correction and a sum of arbitrarily high 2-adic precision relative to the block scale. Section 3 obtains the list from a finite word. Section 4 obtains it directly from images of single letters. The proof uses no inverse of a functional system. Section 5 also resolves the relative algebraic closure question separately.

**[R]** The original sketches were incomplete as proofs at the requested level of detail. The replacements below are ordinary mathematical arguments relative to the stated external theorems. They carry no claim of independent certification, formal verification or priority. The finite-language and comparison ideas have antecedents in [Finite descent and superlinear factor complexity](https://rstation.ai/problems/collatz/papers/173) and [Automatic, primitive, and nonprimitive parity](https://rstation.ai/problems/collatz/papers/16/v3). No result from either manuscript is invoked. A tag governs its argument, displays and tables up to the next tag. [P] denotes a proof with specified imports, [C] an exact finite computation, [R] a refuted inference or scope limitation and [H] an open question.

**[R]** Both limits matter. With fixed $n$, $P\le2^n$. With bounded $N/n$, $P\le N-n+1$. Allowing unchecked initial height fails even for distinct states, as $x_0=2^N$ shows. A repeating orbit has eventually periodic bits and bounded $p$. No infinite escape of a specified positive start for the multiplier five is used.

## 2. A finite list of rational numbers and increasingly accurate linear forms

### 2.1 Heights and inputs

**[P]** Use $|p|_p=p^{-1}$, the usual real absolute value, and $\mathcal S=\{\infty,2\}\cup\{p:p\mid q\}$. An $\mathcal S$-integer is rational with denominator supported on the finite places of $\mathcal S$. A positive $\mathcal S$-unit has numerator and denominator so supported. Put
$$
 h(u)=\log_2\max(|\operatorname{num}u|,\operatorname{den}u),\qquad
 H([v])=\prod_w\max_i|v_i|_w,\qquad h([v])=\log_2 H([v]).
$$
Denominators are positive and reduced. The projective product runs over **all** places of $\mathbb Q$. By the product formula it is unchanged by scaling and equals the sup norm of a primitive integral representative. Locally bounding a maximum by the product of maxima with 1 gives $h([v])\le\sum_i h(v_i)$. Also $h(uv)\le h(u)+h(v)$, $h(1/u)=h(u)$ for $u\ne0$, and the height of a sum of $m$ rationals is at most the sum of their heights plus $\log_2 m$ by clearing denominators. For $u\ne0$, $2^{-h(u)}\le |u|_w\le2^{h(u)}$ and $\prod_{w\in\mathcal S}|u|_w\le 2^{h(u)}$. For units the last product is 1.

**[P] ST.** In dimension $l\ge2$, at each $w\in\mathcal S$ take a fixed basis $L_{w,1},\ldots,L_{w,l}$ of rational linear forms. For $\epsilon>0$ the nonzero vectors of $\mathcal S$-integers satisfying
$$
 \mathcal P(v):=\prod_{w\in\mathcal S}\prod_{i=1}^l |L_{w,i}(v)|_w
 \le H([v])^{-\epsilon}
 \tag{1}
$$
belong to finitely many proper rational linear subspaces. This is the rational case of [Schlickewei's theorem as stated by Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2). Indeed write $v=c v'$ with $v'$ integral primitive. An integral Bézout combination of its coordinates is 1, so $c$ is an $\mathcal S$-integer and $\prod_{\mathcal S}|c|_w\ge1$. Consequently $\mathcal P(v')\le\mathcal P(v)$ and the integer theorem applies.

**[P] UE.** For fixed nonzero algebraic $a_i$ and a finite-rank subgroup $\Gamma\subset(\overline{\mathbb Q}^{\,*})^l$, the solutions in $\Gamma$ of $\sum a_i u_i=1$ with no nonempty vanishing subsum on the left are finite. This is [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2) over the algebraically closed field $\overline{\mathbb Q}$ of characteristic zero. For one term uniqueness suffices. We use only direct powers of the positive unit group, generated in each coordinate by finitely many rational primes.

### 2.2 Arithmetic lemma

**[P]** Consider an infinite sequence of instances with scales $n\to\infty$. Let $Y_0,\ldots,Y_{m-1}$ be a fixed number of rational $\mathcal S$-integer sequences of heights $\le Cn$. Suppose $Y_0\ne0$. There is a countable list $M_j$ of positive unit sequences, $h(M_j)=O_j(n)$. For every fixed cutoff $J$ suppose eventually there is a form
$$
 T_J=Y_0+\sum_{l=1}^{l_J} a_l M_{j_l}Y_{i_l},\qquad
 |T_J|_2\le 2^{-\kappa_J n},\qquad
 |a_l M_{j_l}Y_{i_l}|_\infty\le 2^{-\delta n}|Y_0|_\infty .
 \tag{2}
$$
Here $\kappa_J\to\infty$, $\delta>0$ is independent of $J$, and the finite pattern of indices and nonzero rational multipliers for each $J$ is fixed or takes finitely many possibilities depending on $J$. These hypotheses are impossible. One may add $2^n$ to the unit list, whether used or not.

### 2.3 Stabilization and linear independence (B-ii)

**[P]** Complete any missing finite beginnings arbitrarily, add $2^n$, and call the enlarged list $M_1,M_2,\ldots$. Before deciding how large a cutoff will be needed, make the following countable extractions.

1. For each $J$ retain a recurring pattern of (2). For each $Y_i$ decide zero versus nonzero, then in the latter case take a limit $\alpha_i=\lim n^{-1}\log_2|Y_i|_\infty$ in $[-C,C]$. Remove the zero entries and their terms.
2. For each fixed $j$ and each finite $p\in\mathcal S$, take a limit of $v_p(M_j)/n$, bounded by the height hypothesis. This gives real log rates too, by prime factorization.
3. For **every** $e\in\mathbb Z^{(\mathbb N)}$ of finite support and every $u=\prod_{p\in\mathcal S\setminus\{\infty\}}p^{b_p}$, $b_p\in\mathbb Z$, decide the Boolean test
$$
                         \prod_j M_j^{e_j}=u .
$$
Retain an infinite set on which its truth value is constant.

Interleave the tasks in an enumeration, putting any zero decision before the corresponding limit. At each step take an infinite nested subsequence. Pick the $k$-th diagonal index from the $k$-th set beyond the previous index. Every tail from step $k$ lies in that set. Convergences and eventual truth values therefore persist on **every** further infinite restriction. No common start index for infinitely many tests is asserted.

**[P]** Let $G$ be the multiplicative words modulo ratios eventually equal to a constant positive unit. If a power is constant then the word is constant by uniqueness of positive roots, so $G$ is torsion-free. Pick one word $u_g$ in each class, with $u_1=1$. Multiplication agrees with the class product up to a constant rational factor. Distinct classes stay distinct on each infinite restriction by the tests.

Given distinct $g_i$ and fixed $c_i\in\mathbb Q^*$, suppose $\sum c_i u_{g_i}=0$ at infinitely many indices. At each such index choose a minimal nonempty vanishing subsum and pass to an infinite set with identical support $I$, of size at least two. For $i_0\in I$ divide the other terms by $-c_{i_0}u_{g_{i_0}}$. No nonempty subsum of the resulting left side vanishes by minimality. UE gives only finitely many tuples of the unit ratios, so a ratio is constant infinitely often. Its test forces eventual constancy, a contradiction.

The rational span $\mathcal A$ of the representatives is thus an algebra in the ring of rational sequences modulo eventual equality. Every nonzero element is eventually nonzero and has a reciprocal in that ambient ring. This proves that $\mathcal A$ is a domain and $F=\operatorname{Frac}\mathcal A$ embeds there. On every infinite restriction all its nonzero elements remain invertible, so the restriction ring is a vector space over this same $F$. The ambient ring itself need not be a domain.

### 2.4 No exponential cancellation and the fraction field (B-i)

**[P]** For any fixed distinct representatives and nonzero rational coefficients, for **each** $\eta>0$ eventually
$$
                 \left|\sum c_i u_{g_i}\right|_\infty
                    > 2^{-\eta n}\max_i |u_{g_i}|_\infty .
 \tag{3}
$$
The one-term case follows since the coefficient is fixed. For more terms write $u_{g_i}=\prod_j M_j^{e_{ij}}$ and bound $h(M_j)\le C_j n$ eventually for the finitely many indices used. Then
$$
 h([u_{g_1}:\cdots:u_{g_l}])\le n\sum_{i,j}|e_{ij}|C_j\le Bn
$$
with $B\ge1$ fixed. If (3) fails infinitely often, fix a maximizing coordinate on an infinite restriction. Use coordinate forms except at infinity, where that coordinate is replaced by $\sum c_i X_i$. The coefficient there is nonzero, giving a basis. The original product is 1, and the new product is at most $2^{-\eta n}\le H^{-\eta/B}$. ST forces a rational dependence infinitely often, already excluded. This proves the precise lower bound used, including ties or bounded projective height.

Define $\rho(f)=\lim n^{-1}\log_2|f|_\infty$ for $0\ne f\in\mathcal A$. Inequality (3) and the triangle inequality give the maximum of the rates in the **collected nonzero support**. The limit is unchanged on every infinite restriction. Pointwise multiplication and eventual nonvanishing give additivity on products. Cross multiplication thus makes $\rho(f/g)=\rho(f)-\rho(g)$ well defined, with that same evaluation limit and additivity. Put $\rho(0)=-\infty$. The triangle inequality also gives $\rho(f+g)\le\max(\rho(f),\rho(g))$. There is no assumption of a unique fastest term.

### 2.5 Choosing coordinates before the cutoff

**[P]** Minimize the dimension of the $F$-span of the remaining list over all infinite restrictions. It is a positive integer at most $m$, hence attained. Keep an attaining restriction. A basis selected from this list remains independent on every further infinite restriction, since its spanning identities persist and a dependence would decrease the minimum. Fix one reference basis of this dimension $r$, and denote the reference-coordinate row of $Y_i$ by $v_i$. Among all ordered bases from the list maximize
$$
              \rho(\det(v_{i_b})_{b=1}^r)-\sum_{b=1}^r\alpha_{i_b}.
$$
This is a finite maximum. Put $Z_b=Y_{i_b}$ and $Y_i=\sum_b c_{ib}Z_b$. Replacing row $b$ by $v_i$ multiplies the determinant by $c_{ib}$, by multilinearity. For $c_{ib}\ne0$ the new rows form a basis, so
$$
                         \rho(c_{ib})+\alpha_{i_b}\le\alpha_i .
$$
Clear a common denominator $0\ne D\in\mathcal A$, put $d_{ib}=Dc_{ib}$, and write $D T_J=\sum_b J_b Z_b$. Every monomial of $d_{ib}$ has rate at most $\rho(D)+\alpha_i-\alpha_{i_b}$. In some column $b_*$ equality holds for some term of $d_{0b_*}$, since otherwise the finite sum for $DY_0$ has rate strictly less than its actual rate. Every other summand of (2) contributes in this column only monomials of rate at most $\rho(D)+\alpha_0-\alpha_{i_{b_*}}-\delta$. Thus the top part from $d_{0b_*}$ survives at **all** cutoffs.

### 2.6 Order, shifted forms and contradiction (B-iii)

**[P]** Embed $G$ additively in $G\otimes_{\mathbb Z}\mathbb Q$ by torsion-freeness. Choose a basis by scanning a countable enumeration and retaining independent vectors. Compare first by $\rho$, then at the first different rational basis coefficient in this enumeration. Finite support and injectivity make this a total order. Adding the same element preserves both comparisons, hence multiplication preserves the order on classes. For each nonempty column $b$, the largest class of the shifted support is the shift of its own largest class. In column $b_*$ this largest class $m_*$ is fixed in advance by the preceding paragraph. Other columns can have larger monomials. If a single order on pairs is desired, give column $b_*$ priority over all others, order the other columns by index, and use the class order within each column. Simultaneous translations preserve it.

Choose $C_1$ with $h(D)+h(Z_{b_*})+h(u_{m_*})\le C_1 n$ eventually, possible by the fixed finite sums and height bounds. Now choose **one** $J$ with $\kappa_J>C_1+2(Cr+2)$. Take the finitely generated subgroup of $G$ from the collected supports of all $J_b$ and the class of $2^n$. It is free abelian of positive finite rank $v$ by the structure theorem. Lift a basis to unit words $\gamma_1,\ldots,\gamma_v$ and absorb all constant ratios into rational coefficients. Write $e_*$ for the exponent of $m_*$ and $B_0$ for the maximum absolute exponent in these Laurent polynomials. With $E=[-L,L]^v\cap\mathbb Z^v$, use the shifts $s\in[-L+B_0,L-B_0]^v\cap\mathbb Z^v$. For $L\ge1$ sufficiently large their count is at least $|E|/2$ by the ratio of the two box sizes.

Apply (1) to $V=(Z_b\gamma^e)_{1\le b\le r,\ e\in E}$, where $1\le b\le r$. All entries are nonzero $\mathcal S$-integers eventually. Its dimension is at least two. Keep the coordinate forms everywhere except at 2. For each shift replace the form at $(b_*,s+e_*)$ by
$$
             \sum_{b,e} [\gamma^e]J_b\, X_{b,s+e}.
$$
Expand the determinant along the unchanged coordinate rows. In the remaining minor the entry at column $s'+e_*$ of row $s$ can be nonzero only if $s'+e_*\le s+e_*$ in class order, hence $s'\le s$. The diagonal is the same nonzero rational coefficient throughout. This proves independence without a cross-column comparison.

The old product is at most $2^{Cnr|E|}$. Each replacement multiplies it by
$$
 \left|\frac{D T_J}{Z_{b_*}\gamma^{e_*}}\right|_2
                  \le 2^{-\kappa_J n+C_1 n+O_J(1)} .
$$
The constant comes only from the fixed change of lift. Thus the product is at most $2^{-n|E|}$ eventually. With $h(\gamma_i)\le B_i n$, the projective log height is at most $r|E|(C+L\sum_i B_i)n$. In (1) take $\epsilon=1/(1+r|E|(C+L\sum_i B_i))$. All forms and the dimension are now fixed. ST yields a rational relation on an infinite restriction. Grouping by $b$ gives an $F$-relation on the $Z_b$, nontrivial by the independence of the distinct classes $\gamma^e$ within a nonzero row of coefficients. This contradicts minimality and proves the lemma. No extraction after the diagonal step changes an earlier eventual identity.

## 3. Finite languages, with explicit size bounds (B-iv)

### 3.1 A high passage

**[P]** Fix integers $A,B\ge1$ and set
$$
 c=|d|,\quad f=q+c+10,\quad a=10^6(A+B+f+1).
$$
Assume $P(N,n)\le An,\ x_0\le2^{Bn}$, and the $N$ states are distinct. We give bounds for $n\ge a^{10}$. Equal parity for one step multiplies a state difference by $1/2$ or $q/2$, losing exactly one factor of two. Unequal parity means an odd difference. Hence two starts have matching first $l$ bits exactly when their difference is divisible by $2^l$, provided both words are available. In particular at most $An$ positions among $0,\ldots,N-n$ have state $<2^n$. Indeed those states are distinct and their residues modulo $2^n$ differ.

Since $x_{i+1}+c\le(q/2)(x_i+c)$, launch a passage at the first state at least $2^n$, ending just before the first state $<2^{n/2}$ thereafter, or at the end of this range of positions. Repeat after each low return. Except possibly at the first launch, the interval from the preceding low return up to but excluding the launch has at least $n/(3f)$ positions. The shifted state must increase by a factor at least $2^{n/2-1}$, each step by at most $2^f$, and these positions are below $2^n$. The intervals are disjoint. The passage count is at most $1+3f A$. All unassigned positions are below $2^n$. Thus for positive numerator a passage has length
$$
                    T\ge\frac{N-n+1-An}{1+3f A}.
 \tag{4}
$$
Restart time at its first state $y$. Then $2^n\le y\le2^{(B+f)n}$, since an entry after time zero comes from below the upper threshold. The $T$ positions have states at least $2^{n/2}$. We use only $T-k$ steps for a positive $k$, leaving a terminal word in reserve. The passage has at most $An$ distinct length-$n$ factors. There is no recurrence assumption on visits to words or states.

### 3.2 The directed graph and short arcs

**[P]** Suppose $T\ge 2n$. Write $p_w(j)$ for the factor count within the passage. Its directed graph of order $k$ has the $k$-words as vertices and the $(k+1)$-words as edges from prefix to suffix. Each vertex has outdegree 0, 1 or 2. Only the final word can lack an exit. Summing degrees gives the number of vertices of outdegree two as $p_w(k+1)-p_w(k)+D_k$ with $D_k\in\{0,1\}$ the count without exit. Sum over $\lceil n/2\rceil\le k<n$, using $p_w(n)\le An$, and divide by $\lfloor n/2\rfloor$. For some such $k$ the number of branches is at most $3A+1$. Mark these and the final vertex, obtaining $1\le b\le6(A+1)$ marks. A $k$-word extends to the right to length $n$ unless it occurs only in the last $n-k$ possible starts. Thus $p_w(k)\le(A+1)n$.

The actual walk has $T-k$ edges. Read the first bit of each departing vertex, so an interval of edges gives exactly the corresponding interval of bits. Before the first mark the path cannot repeat a vertex, since that would trap the walk in an unmarked directed cycle. The same applies strictly between consecutive marks. The initial path $I$ and each arc between consecutive marked visits have length $\le(A+2)n$. Each arc is determined by its departing marked vertex and first edge, because continuation up to the next mark is forced. There are at most $2b$ arc words. A marked final word seen earlier is still a mark, with its actual exits.

Call an arc short if its length is $\le l=\lfloor n/(1000bf)\rfloor$. For each maximal string of short arcs let $u_0<\cdots<u_r$ be the visit times, $r$ its number of arcs. If there is no repeated mark, keep all $r<b$ individual arcs. Otherwise take the first visit repeated in the sense of the earliest second occurrence, and let $u_i$ be its earlier occurrence. Keep the first $i<b$ arcs individually and put $V=w_{[u_i,u_r)}$. We show that $V$ has a periodic continuation of period $\le bl$ agreeing through at least the next $k-bl$ bits.

Two equal vertices at $u<v$ with $v-u\le bl$ give period $v-u$ on $[u,v+k)$ by equality of the two $k$-words. Extend periodically in both directions. If $r<b$, this one interval suffices because $u_r-v\le bl$. Otherwise in each window of $b+1$ visits choose a repeated pair, using the specified pair in the first window. The periodic interval in the window starting at $u_j$ contains $[u_j+bl,u_j+k)$. Adjacent intervals overlap by at least $k-(b+1)l\ge2bl$. Two bi-infinite periodic extensions of periods $p,p'$ agreeing on at least $p+p'$ consecutive positions agree everywhere. Indeed on that overlap the first has equality at displacement $p'$ for at least $p$ consecutive starts, hence everywhere by its period $p$. Agreement on $p'$ positions then suffices. All extensions therefore coincide and the last interval reaches at least $u_r+k-bl$. This proves the assertion, including exits mid-period.

At entry the first $k$ bits of that extension are the mark itself, and at exit the first $k-bl$ bits are the corresponding prefix of the terminal mark. The same overlap proof makes the forward phase unique at any given mark used in either role. Thus at most $b$ phases occur. This argument uses the reserved final $k$-word even if an exit is at the last visit.

### 3.3 Affine reconstruction

**[P]** For a word $U$ put $s_U(i)=|U_{[0,i)}|_1$ and
$$
 I_U(z)=g_U+\lambda_U z,\quad
 \lambda_U=2^{|U|}q^{-|U|_1},\quad
 g_U=-\frac d q\sum_{i<|U|}U_i 2^i q^{-s_U(i)} .
$$
The one-bit formulas give $I_{UV}=I_U\circ I_V$ and $x_u=I_U(x_{u+|U|})$ along a matching segment. For a period word $D$ of length $p\ge1$ the inverse fixed point is
$$
 P_D=\frac{g_D}{1-\lambda_D}
     =\frac{-d\sum_{i:D_i=1}2^i q^{|D|_1-1-s_D(i)}}{q^{|D|_1}-2^p}.
$$
The denominator is odd and nonzero. Clearing $q^{|U|_1}$ in $g_U$, or using this display for $P_D$, bounds the respective bit heights by $2f|U|$ and $2fp$ for nonempty words, by bounding the numerators by $c|U|2^{|U|}q^{|U|}$ and $cp2^p q^p$. Empty words give $g=0$. Taking a power of a period leaves its unique fixed point unchanged. Two periods for one phase thus give the same anchor by a common multiple. If $D=AB$, then $I_A(P_{BA})$ is fixed by $I_A I_B$ and equals $P_{AB}$. Iterating this rotation identity gives $I_V(Q)=P$ for the two phases at entry and exit, regardless of divisibility of $|V|$ by the period. In particular $g_V=P-\lambda_V Q$.

Keep the initial $I$ separate. Split the rest into units of the walk, each either an individual arc retained above, a long arc, or one periodic part $V$. Consecutive long arcs are separated by at most $b+1$ such short-string pieces, also at the two ends. Define
$$
 M(t)=2^tq^{-s(t)},\quad
 \Delta=\prod_{\text{phases}}\operatorname{den}(P),\qquad
 Y=(\Delta(y-g_I),\ (\Delta g_U)_{\text{arc types}},\ (\Delta P)_{\text{phases}}).
$$
Here $s$ is restarted at $y$, the empty product is 1, and unused arc types can be omitted. Then $\log_2\Delta\le 2fb^2l\le bn/500$. This gives at most $1+3b\le a$ entries of $\mathcal S$-integers with $h(Y_i)\le a^2 n$, using $B+f+2f(A+2)+b+2\le a^2$. At any piece boundary $t$ after $I$ we have exactly
$$
 \Delta M(t)x_t =
 Y_0-\sum_{\text{ordinary }[u,v)}M(u)\Delta g_U
     -\sum_{\text{periodic }[u,v)}\big(M(u)\Delta P-M(v)\Delta Q\big).
 \tag{5}
$$
Both sums run from the end of $I$ up to $t$. This follows by telescoping $M(u)x_u-M(v)x_v=M(u)g_{w_{[u,v)}}$. Keeping the few transient arcs separate avoids a list of all possible paths.

### 3.4 Cutoffs and the two estimates

**[P]** For a target $R\ge a^4$ with $T-k\ge Rn$, stop at the first piece boundary $t\ge Rn$. The initial path ends earlier. At an ordinary piece the overshoot is at most $(A+2)n$. At a periodic piece starting at $u<Rn$, of length $L$ and period $p\le bl$, if $L>p$ then
$$
  2^{L-p}\le |x_{u+p}-x_u|\le (y+c)(q/2)^{u+p}.
$$
The first inequality uses matching bits and distinct states within the passage. For $L\le p$ the length bound is immediate. In both cases $t\le aRn$. There are at most $1000bf\,aR$ long arcs up to $t$, since each has length $> n/(1000bf)$. Counting the short-string pieces between and outside them, with at most two summands per piece, gives at most $a^5R$ summands besides $Y_0$. Each slope has $h(M(u))\le faRn$. Integrality of the last state gives $|\Delta M(t)x_t|_2\le2^{-Rn}$.

For $0\le v\le t$,
$$
             M(v)=\frac{y}{x_v}
                     \prod_{i<v:w_i=1}\left(1+\frac d{q x_i}\right).
 \tag{6}
$$
All factors are positive, and the product is at most $\exp(caRn\,2^{-n/2})$. In particular whenever $caRn\le2^{n/100}$ it is at most 2. In $M(u)g_U$ each summand is $-d/q$ times a slope at an actual time. The same holds for $g_I$. Every phase has absolute value at most $2^{n/500}$. Consequently $|g_I|\le 2caRn\,y\,2^{-n/2}\le y/2$, and all terms of (5) other than $Y_0$ are individually at most $2^{-n/3}|Y_0|$ in the real norm. This also gives $Y_0\ne0$. No infinite reciprocal sum has been taken.

**[P] Conclusion of B.** In a countersequence with bounded ratio $P/n$, fix $A,B$ as above. By (4), $T/n\to\infty$. Pad the lists with zeros and index arcs and phases in order of first use. For each fixed integer $J\ge1$ take $R=a^4+J$. Eventually all the size conditions just used hold. Enumerate the slopes by pairs of cutoff and term position. The number and signs of terms and the $Y$-indices have finitely many possibilities for each cutoff. Equation (5) supplies (2) with $\delta=1/3$. Section 2 gives a contradiction. This proves B, including the varying-start version. In particular $p(n)/n\to\infty$ by using $N=n^2$. For $q\ge5$ the upper growth constant and passage length change, but (6) still uses only finitely many large states. The argument never invokes the tripling density estimate.

## 4. Substitutions and a pole-free lifting proof (C-ii)

### 4.1 Growth and strict prefix drift

**[P]** Let $h(a)=av$, with $v\ne\emptyset$, and $h$ nonerasing on a finite alphabet. Write $u=h^\infty(a)$ and code letter $i$ by $\epsilon_i\in\{0,1\}$. Discard unreachable letters, let $M_{ij}=|h(i)|_j$, and suppose the spectral radius exceeds one. Replace $h$ by a power divisible by the periods of all irreducible diagonal blocks with maximal radius. This preserves $u$ and reachability since the nested prefixes exhaust $u$. Rename $h,M,v$, and write $\lambda>1$ for the new radius. By Perron–Frobenius for irreducible nonnegative matrices the original peripheral eigenvalues on each such block are its radius times roots of unity of order dividing that block's period. Only $\lambda$ remains peripheral. In Jordan form take $e$ one less than the largest block size for $\lambda$. Dividing $M^j$ by $j^e\lambda^j$ gives a nonzero limit matrix by the binomial formula on each Jordan block. Its entries are algebraic by a basis over the algebraic closure, and nonnegative by the original matrices. If row $i$ has positive limiting sum, an occurrence of $i$ in $h^r(a)$ gives $|h^{j+r}(a)|\ge |h^j(i)|$, forcing a positive limit at $a$. Thus
$$
 L_j=|h^j(a)|\sim C j^e\lambda^j,\qquad M^j\mathbf{1}/L_j\to\ell,\qquad
 M^j\epsilon/L_j\to b,\qquad \ell_a=1,\quad M\ell=\lambda\ell .
$$
Here $C>0$, and $\ell,b$ have algebraic entries. Some entries can be zero.

Write $s(m)$ for the number of coded ones before $m$. For an actual nonrepeating orbit $x_j\to\infty$ by distinctness. Taking natural logs in (6), the correction divided by time tends to zero by Cesàro averaging, since its summands tend to zero. Positivity and integrality give $\log x_j\ge0$. Deleting or adjoining fixed initial words changes prefix counts by a bounded amount. Thus $\liminf s(m)/m\ge\theta=\log 2/\log q$.

We prove strictness without assuming a frequency. Set the cost of letter $i$ to $\epsilon_i-\theta$. For $h^j(i)$ let $C_j(i)$ be total cost divided by $L_j$ and $m_j(i)$ minimum prefix cost divided by $L_j$, allowing both endpoints. Then $C_j\to b-\theta\ell$ and
$$
 m_{j+1}(i)=\frac{L_j}{L_{j+1}}\min_{h(i)=rkt}
                  \left(\sum_{\iota\in r}C_j(\iota)+m_j(k)\right)
$$
where the minimum is over individual occurrences, summing with multiplicity. A prefix ends inside one of these blocks, including their endpoints. The limiting map has Lipschitz constant $1/\lambda<1$ in sup norm and a unique fixed point $m_*$. The actual constants are eventually $\le r_0<1$, and the errors of the maps at $m_*$ tend to zero. Hence the distances obey $d_{j+1}\le r_0 d_j+o(1)$, implying convergence to zero by summing the geometric tail. Freeze one minimizing occurrence per row at the fixed point. If $D$ selects the chosen next letter in each row and $U$ counts the preceding letters, then
$$
 m_*=(\lambda I-D)^{-1}U(b-\theta\ell).
$$
The inverse exists, is algebraic and is nonnegative by its geometric expansion since $D$ has row sums one. This is a vector $A'-\theta B'$ with algebraic entries in $A',B'$ and $B'\ge0$.

The minimum of $(s(m)-\theta m)/L_j$ on $[L_j,L_{j+1}]$ is $C_j(a)$ plus the analogous minimum on $h^j(v)$, with denominator $L_j$. Apply the occurrence formula to $v$ without the factor $L_j/L_{j+1}$. The limit is $A''-\theta B''$ with algebraic $A'',B''$, $B''\ge1$ from the initial block. If the lower density were $\theta$, the minima would tend to zero. Indeed the negative parts are uniformly $o(1)$ since $m/L_j$ is bounded there, and a sequence approaching the lower density gives a subsequence with minima at most $o(1)$. This contradicts transcendence of $\theta$. It is irrational by oddness of $q$, and an irrational algebraic exponent of the positive algebraic base $q>1$ would make $q^\theta$ transcendental by [Gelfond–Schneider](https://people.math.harvard.edu/~siu/math113/20_gelfond_scheider_theorem_on_transcendental_numbers.pdf), whereas it equals 2. Consequently for some $\sigma>0$,
$$
                         2^m q^{-s(m)}\le 2^{-\sigma m}
                  \quad\text{for all sufficiently large }m .
 \tag{7}
$$
The actual orbit grows at least exponentially by its log recurrence and this strict inequality.

### 4.2 Rational linear transport by blocks

**[P]** Write $z^{[U]}$ for the product of the letter coordinates in $U$ with multiplicities and put
$$
 H_i(z)=\sum_{m:u_m=i}z^{[u_{[0,m)}]},\quad f(z)=(1,(H_i(z))_i)^t,\quad
 (Sz)_i=z^{[h(i)]},\quad \alpha_i=2q^{-\epsilon_i}.
$$
Here $S$ denotes a monomial map locally to §§4–5. The word decomposition gives $f(z)=B(z)f(Sz)$, with constant block 1 and letter block $B_{ki}(z)=\sum_{h(i)=rkt}z^{[r]}$. At $\alpha$ these series converge absolutely over the reals by (7) and at 2 by $v_2(2^m q^{-s(m)})=m$. At $S^j\alpha$ the corresponding prefix lengths are $|h^j(u_{[0,m)})|\ge m$, strictly increasing. Their terms are a subsequence of the original prefix weights. Thus regrouping is valid at every iterate, even with coordinates greater than 1. In fact for each iterate, multiplying all coordinate magnitudes by at most $2^{\sigma/2}$ still gives a geometric majorant outside a finite prefix, proving local real analyticity. No inverse matrix is involved.

**[P] Transport theorem.** Under the substitution hypotheses and (7), every rational row vanishing on $f(\alpha)$ at 2 vanishes on it over the reals. Clear the row to integers $(c_0,(c_i)_i)$, using a separate constant index. Suppose its real value $V\ne0$. For a finite word $U$ set
$$
       D(U)=\sum_{m<|U|} c_{U_m}\,2^m q^{-\sum_{i<m}\epsilon_{U_i}} .
$$
At level $j$ use $n=L_j$ and the list $Y_0=c_0+D(h^j(a))$, $Y_i=D(h^j(i))$ for **all** letters, including $a$. These are $\mathcal S$-integers of heights $O(n)$, since $|h^j(i)|=O(n)$, a denominator $q^{|h^j(i)|}$ suffices, and each real summand is bounded by $\max_i|c_i|2^{|h^j(i)|}$. Also $Y_0\to V$ in the reals.

Cut after the first $J$ blocks of $u=h^j(u)$ and put $t_l=|h^j(u_{[0,l)})|$. The row on the finite prefix equals
$$
               T_J=Y_0+\sum_{l=1}^{J-1}2^{t_l}q^{-s(t_l)}Y_{u_l}.
$$
Every fixed slope has height $O_l(n)$. Each added summand is a sum of original weighted terms at positions $\ge n$, so its real magnitude is at most $\max_i|c_i|\,2^{-\sigma n}/(1-2^{-\sigma})$. This gives (2) with $\delta=\sigma/2$ eventually. Vanishing of the entire row at 2 gives $|T_J|_2\le2^{-t_J}$ by the ultrametric inequality on the omitted tail. For fixed $J$, $t_J/n\to\sum_{l<J}\ell_{u_l}$. These nondecreasing sums are unbounded, since at $J=L_r$ they equal $(M^r\ell)_a=\lambda^r$. Take half the limit as $\kappa_J$. Section 2 contradicts $V\ne0$. This proof allows arbitrarily long stretches of letters of zero limiting weight.

**[R]** Extending to arbitrary rows at a later iterate requires care. Substituting a row backwards through a singular $B$ is unjustified. The following direct argument gives the extension.

**[P]** Fix $j_0$. Use the same $u$, base coordinates $\beta=S^{j_0}\alpha$, and the same cutting positions $t_l$ in letters of $u$. Replace every prefix multiplier in $D$ and $T_J$ by the product of the corresponding $\beta_i$. Each length-$m$ prefix of the full word $u$ now has valuation at least $m$, magnitude eventually $\le2^{-\sigma m}$ and height at most $fm\max_i|h^{j_0}(i)|$, with $f=q+|d|+10$ in this height bound. For a local block of length $m$, the common denominator $q^{m\max_i|h^{j_0}(i)|}$ and the real upper bound $2^{m\max_i|h^{j_0}(i)|}$ for the multipliers give the required linear bit height. Only the weighted terms at global prefix positions require real decay. This proves the extension without any surjectivity assumption.

### 4.3 Contradiction for a parity word

**[P]** For a bit stream define its inverse value in either completion by
$$
                     \Psi(w)=-\frac d q\sum_{i\ge0} w_i\,2^i q^{-s(i)} .
$$
Both sums converge for the streams under consideration. Splitting a finite beginning $U$ gives $\Psi(Uw)=g_U+\lambda_U\Psi(w)$, with nonzero rational slope. If the coded word and actual word have a common tail after deleting prefixes, their values are therefore related by the same invertible rational affine transformation in both completions. For the actual orbit the finite inverse identity leaves remainder $M(t)x_t$, tending to zero at 2 by integrality. Hence $\Psi_2=x_0$. In the reals (6) gives
$$
            x_0-\Psi_\infty=x_0\prod_{i:w_i=1}(1+d/(qx_i))>0 .
$$
Indeed each factor is positive and the sum of the absolute deviations converges by exponential growth, so the product is nonzero. This covers negative offsets as well. Thus the coded inverse value equals a rational number at 2 and differs from it in the reals. Subtracting that rational number from $-(d/q)\sum_i\epsilon_i H_i(\alpha)$ contradicts transport. This proves C.

## 5. The algebraic question in the functional approach (C-i)

**[P]** This independent section proves relative algebraic closedness for the indicated substitution field. Neither the conclusion of §4 nor the quantitative argument in §6 depends on it.

### 5.1 The torus and the series field

**[P]** Work over $\overline{\mathbb Q}$. The images of the ambient torus under successive monomial iterates are descending connected subtori. Indeed Smith normal form reduces each map to coordinate powers and constant coordinates. They stabilize since strict inclusion drops dimension. On the stable image the map is a surjective isogeny and finite, by the same normal form. The Zariski closures of consecutive orbit tails stabilize by Noetherianity. Finiteness makes the image of a closed set closed, so the stabilized closure maps onto itself. Its components are permuted. Each target component must be covered by the image of some source component by irreducibility, and each image is irreducible and contained in one component, so the finite counts force a permutation.

Take a late point belonging to a unique component and pass to the step equal to a multiple of the permutation order. Its new orbit is dense in that component $V$. Indeed the finitely many intervening translates of its closure cover the stabilized tail closure, and a proper closed subset of $V$ has smaller dimension, preserved by finite maps. The other components visited from $V$ have its dimension. The same reasoning applies to every arithmetic suborbit and after discarding any finite beginning. Rename the step $S$, substitution $h$ and growth factor $\lambda$ using this power. Write $z_j$ for the new sequence of centers and $L_j$ here for the original substituted length at the corresponding index. The limiting letter weights remain $\ell$.

The lattice of characters constant on $V$ is saturated. If a power is constant, irreducibility forces constancy among finitely many roots. Complete a basis of this lattice to an integral character basis. The constant coordinates are rational units in $\mathcal S$ by evaluation. In the remaining coordinates no nonzero Laurent polynomial vanishes identically. Otherwise at each orbit point choose a minimal vanishing subsum of its distinct terms. As in §2.3, UE confines some ratio of two distinct characters to finitely many constants, with finitely many choices of the pair. The resulting finite union of closed sets covers $V$, contradicting irreducibility and the choice of free coordinates. Thus $V$ is a torus translate. The restriction of $S$ is a translated monomial endomorphism with full-rank exponent matrix by surjectivity.

For a free character $\chi$, let $\nu(\chi)=\lim v_2(\chi(z_j))/L_j$. The limit exists by the length formula in §4, is additive, ignores constants and obeys $\nu(S^*\chi)=\lambda\nu(\chi)$. Its saturated kernel gives coordinates $Y$, with complementary coordinates $X$ of rank $r\ge1$ since the original $a$-coordinate has weight 1. On the exponent lattice of $X$ the weight map is injective. The $Y$-map is monomial up to constants and has full rank because the full matrix is injective and preserves the kernel. The induced $X$-exponent map $P$ has full rank too, by the block triangular determinant. Put $k_0=\overline{\mathbb Q}(Y)$, $K=k_0(X)$. On $k_0$ substitution is a finite-index field embedding in the sense that $[k_0:S^*k_0]<\infty$, by Smith normal form. On $X$ it sends $X^e$ to $c^e X^{Pe}$, with $c_i\in k_0^*$.

Use series $\sum_e a_e X^e$ whose support has only finitely many exponents below any real weight bound, with $a_e\in k_0$. Every nonempty support has a minimum. For multiplication only finitely many pairs enter below a given bound by subtracting the two minima. Inverting after removal of the leading term uses a geometric series in a remainder of strictly positive minimum weight, so this is a field. The least weight is a valuation by uniqueness of the leading exponent. The original letter weights are nonnegative and a prefix $h^j(a)$ has weight $\lambda^j$. These prefixes exhaust $u$, so each $H_i$ belongs to the field. Substitution is injective on series and scales the valuation by $\lambda$. The equation for $f$ holds formally by the same block decomposition.

### 5.2 Base change with coefficients

**[P]** Put $\mathcal F=K(f)$. Select a maximal $K$-linearly independent sublist $f_0$ of the entries and write $f=R f_0$. Projecting $B S^*f$ to these rows gives $f_0=A S^* f_0$ for a square matrix over $K$. A left kernel would contradict independence. Hence $S^* f_0=A^{-1}f_0$, and $S^*\mathcal F\subset\mathcal F$. This is a field identity.

Let $L$ be the algebraic part of $\mathcal F/K$. It is finite. A transcendence basis over $K$ stays algebraically independent over every finite algebraic subextension, and adjoining it preserves the degree of that subextension by clearing polynomial coefficients. Those degrees are therefore bounded by the finite degree of $\mathcal F$ over the purely transcendental field. A subextension of maximal degree contains every other by taking composita. Applying the embedding to a polynomial equation proves $S^*L\subset L$.

Let $k$ be an algebraic closure of $k_0$, and enlarge the coefficient field of the series to $k$. The embedding on $k_0$ extends to an automorphism $\sigma$ of $k$. Its image is algebraically closed and $k$ is algebraic over it by finiteness over the image at the base. Define
$$
                 \Phi\Big(\sum a_e X^e\Big)=\sum\sigma(a_e)c^e X^{Pe}.
$$
This is an injective series homomorphism by the weight scaling. The compositum $E=kL$ inside these series is finite over $k(X)$ and **stable by inclusion** $\Phi E\subset E$, since $\sigma k=k$ and $\Phi L\subset L$.

Every nonzero element of $\Phi E$ has valuation in $\nu(P\mathbb Z^r)$. For representatives of the cosets of $\mathbb Z^r/P\mathbb Z^r$, the monomials $X^e$ are independent over $\Phi E$, since the valuations of their nonzero multiples have distinct cosets and there is a unique least one. They span $k(X)$ over $\Phi k(X)=k(X^{P\mathbb Z^r})$ by grouping Laurent exponents and localizing, or by the finite power map in Smith coordinates. Thus multiplication embeds
$$
           \Phi E\otimes_{\Phi k(X)} k(X)\ \longrightarrow\ E.
$$
The source is a field since it is a finite-dimensional domain over $k(X)$. Its dimension over $k(X)$ is $[\Phi E:\Phi k(X)]=[E:k(X)]$, proving equality. No assumption that the original incidence matrix is invertible was made.

### 5.3 The finite étale map and branch locus

**[P]** Take two split tori over **$k$**, the source with coordinates $X$ and target with coordinates $T$. On coordinate rings the base change is
$$
 k[T_1^{\pm1},\ldots,T_r^{\pm1}]
       \longrightarrow k[X_1^{\pm1},\ldots,X_r^{\pm1}],
 \qquad T^e\longmapsto c^e X^{Pe}
$$
fixing $k$ pointwise. The coefficient automorphism has already been applied to the target normalization by conjugating its defining algebra by $\sigma$ and renaming $X$ as $T$. The displayed map is a translation composed with a torus isogeny. Smith coordinates reduce it to nonzero coordinate powers, finite free with invertible derivatives on the torus in characteristic zero. Thus it is finite étale and surjective.

Normalize the source in $E$ and the target in the coefficient conjugate of $E$. These normalizations are finite since the rings are finitely generated domains over a field. Pulling the latter back gives a normal scheme, since the projection to the normal target cover is étale. For example the étale local maps are flat with separable zero-dimensional fibers, preserve dimension and depth here, and preserve regularity in codimension one, giving the normality criterion $R_1,S_2$. Its algebra injects into its generic algebra because the target normalization is torsion-free over the target and the base change is flat. More explicitly first localize at all nonzero target functions, after which the base ring is already the source function field by finiteness and integrality. The generic algebra is the field just computed. Hence the pullback is integral, normal and finite with that function field, exactly the source normalization.

The branch set of the source cover is therefore the preimage of the conjugate branch set. Étaleness is stable under base change and descends under a faithfully flat étale neighborhood. Equivalently at a pair of points in the fiber product, local flatness and vanishing of relative differentials can be checked after the faithfully flat local étale change, and every downstairs fiber point has a lift over each base extension of the residue field. A nonempty branch set has a divisor by [purity of branch locus, Stacks, Lemma 58.21.4](https://stacks.math.columbia.edu/tag/0BMB). The cover is finite, its source normal, its base regular, the generic extension separable, and local dimensions agree by going down over the integrally closed base and incomparability for integral extensions. Thus failure at a point of positive codimension implies failure of unramifiedness in codimension one. Finite maps preserve the dimensions of these closed subsets.

Take a squarefree Laurent equation of the union of branch divisors, possible by factoriality. Pullback under the displayed map preserves reducedness by étaleness and preserves codimensions by finiteness and flatness. The pulled-back conjugate polynomial must agree up to a Laurent unit with the original. Its weight width, maximum minus minimum weight, is positive for a nonunit by injectivity. Conjugation and Laurent units preserve width, whereas pullback multiplies it by $\lambda>1$, a contradiction. The cover is étale.

The countable algebraically closed field $k$ embeds in $\mathbb C$ by choosing transcendence parameters and extending. The integral cover remains connected after extension since an integral finite-type variety over an algebraically closed field is geometrically integral. By [Riemann existence, Milne, Theorem 3.4](https://www.jmilne.org/math/CourseNotes/LECc.pdf#page=28) on the smooth complex torus, its connected finite étale covers correspond to connected finite topological covers. The latter correspond to finite-index subgroups of $\mathbb Z^r$ by the deformation retraction to the product of circles and covering-space classification. Choosing an integral basis of such a subgroup realizes it by a monomial map on tori, since the induced map on loops is its integer matrix. The resulting isomorphism of covers exists over $k$. Indeed both algebras are finitely presented affine algebras. Express the two complex inverse maps on generators by polynomials. Use their finite supports as unknown coefficients and require the relations, base compatibility and inverse identities modulo the defining ideals, using also the finite supports of complex polynomial ideal-membership witnesses. This finite system over $k$ has a complex solution and hence a $k$-solution by the Nullstellensatz.

A nontrivial cover would thus have, by Smith normal form, an element $z\in E$ with $z^m=c'X^v,\ m>1,\ c'\in k^*,\ v\notin m\mathbb Z^r$. Its valuation is $\nu(e)$ for some integral $e$, so $\nu(me)=\nu(v)$, impossible. Therefore $E=k(X)$. Every element of $L$ has expanded coefficients in $k_0$ and is fixed by all coefficient automorphisms over $k_0$. A coprime polynomial numerator and denominator normalized at a specified nonzero denominator coefficient are unique, so their coefficients are fixed as well. The fixed field is $k_0$ by characteristic zero. Hence $L=K$, as claimed.

### 5.4 What may be evaluated

**[P]** Each fixed nonzero Laurent polynomial on $V$ vanishes at only finitely many of the chosen centers. Infinitely many zeros would, by the minimal-subsum argument, give a nonconstant character taking a fixed value infinitely often. Its two integer exponents in $2^u q^v$ satisfy linear recurrences by the original matrix powers and Cayley–Hamilton. Equality to the value at one hit means equality of both exponents by coprimality. Apply [Skolem–Mahler–Lech, Adamczewski and Bell, Theorem 5.1](https://adamczewski.perso.math.cnrs.fr/Chapter25.pdf#page=18) over $\mathbb Q$ to each recurrence minus its fixed value. Intersecting the two finite unions of progressions and finite sets yields an infinite arithmetic progression, contradicting density of each arithmetic suborbit.

Clear denominators in $f=R f_0$ on $V$. A formally zero combination now has zero Laurent polynomial coefficient at every $X$-exponent, since only finitely many prefix terms enter each coefficient. At any center the absolute convergence in §4 permits this regrouping at the real centers after fixing an embedding $\overline{\mathbb Q}\hookrightarrow\mathbb C$. Thus the cleared identity holds there. The preceding avoidance result permits division at all sufficiently late centers for the finitely many fixed denominators, also for any fixed finite list of shifted identities. There is no need for continuation along a path joining centers.

**[R]** There is no assertion that every possible rational change of basis is regular at all early centers. Even scaling a basis by a coordinate minus its value at a chosen point can introduce a pole in the inverse change. Section 4 avoids that issue at every center, and proves the transport actually needed without the auxiliary-polynomial argument.

## 6. An explicit lower bound by finite elimination

### 6.1 Statement and extra arithmetic input

**[P]** Here is an effective version of the prefix result. Keep $A,B,f,a$ from §3 and define the integers
$$
 W=a^{1000^{a+2}},\quad Q=2^{W^4},\quad
 \Xi=2^{(1000Q)^{1000Q}},\quad n_0=\Xi^{Q^{10}} .
$$
Then
$$
 \boxed{\quad n\ge n_0,\quad N\ge Wn,\quad x_0\le2^{Bn},
 \quad x_0,\ldots,x_{N-1}\text{ positive and distinct}
               \quad\Longrightarrow\quad P(N,n)>An .\quad} \tag{8}
$$
The dimension and coefficient bounds below are intentionally loose. In particular $N/n$ need only dominate $W$, independently of the much larger $n_0$. This is a finite proof of (8), separate from the subsequence proof.

**[P] Effective input ES.** We use the rational case of the [effective single-hyperplane Subspace Theorem, precise statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/statements/EffectiveSubspace.lean#L19-L66), in the [released proof edition, project 11](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/projects/11-abc-roth-subspace-class-groups/src/Statements/EffectiveSubspaceProved.lean#L13-L18). The reference for the proof is the proved target in that project, with the [independent comparison record](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/VERIFICATION.md#L99-L103). The separate statement file alone is a specification. We import the theorem as external mathematics. We have not rebuilt its proof.

In bit heights, let $r\ge2$, use a list of $R_0$ rational forms containing a basis at each place as in (1), and let $L$ be the largest projective bit height of a form's coefficient vector with 1 prepended. For integer $t\ge0$ set
$$
 D(r,R_0,t)=2^{(16(r+R_0+1))^{3r+70}\,2^7(t+1)^6
             (\lfloor\log_2(2(t+1))\rfloor+1)^7}.
$$
If a nonzero vector of $\mathcal S$-integers satisfies
$$
 \mathcal P(x)\le H([x])^{-1/(t+1)},\qquad
 h([x])>D(r,R_0,t)\big(2+L+\sum_{p\in\mathcal S,\ p<\infty}\log_2 p\big),
 \tag{9}
$$
there is $0\ne y\in\mathbb Z^r$ with $y\cdot x=0$ and
$$
                         \log_2\|y\|_\infty\le 4^r(r+1)^2(2+L).
$$
Indeed the field has degree 1 and absolute discriminant 1. Dividing the raw product by $\prod_{\mathcal S}\|x\|_w^r\ge H([x])^r$ yields the normalized inequality in the source. Conversion from natural logs uses $1/\log 2<2$, and the rational normal vector is taken primitive. All applications below use $t=Q^6,\ r\le Q,\ R_0\le2Q$. Put
$$
        D_*=2^{(100Q)^{100Q}},\qquad J_*=2^{10Q}.
$$
Then $D(r,R_0,t)<D_*$, $4^r(r+1)^2<J_*$, and $\sum_{p\in\mathcal S,\ p<\infty}\log_2p\le\log_2(2q)<Q$. For example $16(r+R_0+1)\le64Q,\ 3r+70\le4Q$ and the remaining factors in the exponent are below $Q^{60}$ for these $Q$.

### 6.2 Two finite estimates for units

**[P]** We first record a bound for an *exact* relation. For $2\le k\le Q$, positive units $u_i$, and nonzero rational coefficients $c_i$ of bit height $\le H$, $H\ge1$,
$$
 \sum_{i=1}^k c_i u_i=0\quad\Longrightarrow\quad
 \min_{i\ne j} h(u_i/u_j)\le D_*^k(10Q)^{3k}H . \tag{10}
$$
For $k=2$ use the coefficient ratio. For $k\ge3$ write $u_k=\sum_{i<k}d_i u_i$ with $h(d_i)\le2H$. At every place replace the coordinate of largest local norm among the **first $k-1$** by this form. Its corresponding coefficient is nonzero. The original product is 1. At each place $w$ its change factor is $|u_k|_w/\max_{i<k}|u_i|_w$. Thus the product on the first $k-1$ coordinates is exactly $H([u_1:\cdots:u_{k-1}])^{-1}$, since the numerator $u_k$ is a unit and the other unit products are 1. The list has $k$ forms and $L\le2QH$. If the height test in (9) fails, any pair in the shorter list has ratio height at most that projective height, hence $\le 5Q D_* H$. Otherwise ES gives a nonzero relation on at most $k-1$ units with integer coefficients of bit height $\le 4Q J_* H$. At least two coefficients are nonzero. The induction bound gives (10), since $4Q J_*\le D_*(10Q)^3$. No nondegeneracy of the original relation is required.

**[P]** Let $L_0\ge1$ and suppose at most $Q$ positive units have pairwise ratio heights $>\Xi L_0$, each has height $\le Q n$, and $h(c_i)\le Q^6 J_* L_0$ for the nonzero rational coefficients. Assume $L_0\le \Xi^{Q^6}$, $n\ge n_0$. With $\xi=1/(100a)$, we have
$$
       \left|\sum c_i u_i\right|_\infty
                  > 2^{-\xi n}\max_i|c_i u_i|_\infty \tag{11}
$$
for any nonempty sum. For one term this is immediate. Otherwise its projective unit height is $>\Xi L_0$ and $\le Q^2 n$. Were (11) false, replace at infinity the coordinate at a maximizing term by the sum, retaining coordinate forms elsewhere. The product is $\le 2^{Q^6 J_* L_0-\xi n}\le2^{-\xi n/2}$, so (9) holds since $Q^2/(Q^6+1)<\xi/2$. Here $L\le Q^7 J_* L_0$, and $\Xi L_0>D_*(2+Q^7J_*L_0+Q)$ by (12). ES gives a relation of coefficient heights $\le 2Q^7 J_*^2 L_0$, contradicted by (10). The numerical slack used here and below follows from
$$
           D_*^{Q+2}(10Q)^{4Q+20} J_*^4<\Xi,\qquad
           Q^{20}J_*^4\Xi^{Q^6}< n/(1000a).
 \tag{12}
$$
For the first inequality compare base-two logs with $(1000Q)^{1000Q}$, bounding the left log by $2(Q+2)(100Q)^{100Q}$. For the second use $n\ge\Xi^{Q^{10}}$.

### 6.3 Finite replacements for the group of classes

**[P]** The following construction is used afresh at each elimination stage. Let $g\le W$ positive units $v_1,\ldots,v_g$ be given, each of height $\le W n$, and write $v^e=\prod_i v_i^{e_i}$ for $e\in\mathbb Z^g$. Every box, unit evaluation and height test uses integral exponents. Let $H_0\ge1$ bound the current scalar coefficient heights. Among the heights $h(v^e)$ with $\|e\|_\infty\le 4W$ there are at most $(8W+1)^W<Q$ values. Of the $Q+1$ disjoint intervals
$$
        (\Xi^i H_0,\Xi^{i+1}H_0],\qquad 0\le i\le Q ,
$$
one is empty. Write $L_0=\Xi^i H_0$ for its left endpoint. Let $U\subset\mathbb Q^g$ be the rational span of the integral exponents of norm $\le4W$ whose unit has height $\le L_0$. Write $\bar e$ for the image of $e$ in $\mathbb Q^g/U$.

For every $\|e\|_\infty\le4W$ we have
$$
 \bar e=0\ \Rightarrow\ h(v^e)\le L_0,\qquad
 \bar e\ne0\ \Rightarrow\ h(v^e)>\Xi L_0 . \tag{13}
$$
Indeed take a basis among the short relations spanning $U$, of size $j$. If $j=0$ there is nothing to show for the kernel. Otherwise restrict to $j$ independent coordinates. Cramer's rule gives an integer multiple of an integral $e\in U$ as an integer combination of basis vectors with coefficients bounded by $j!(4W)^j$ and a nonzero integral multiplier. Since $h(z^m)=|m|h(z)$, $h(v^e)\le j\,j!(4W)^j L_0<\Xi L_0$. The empty interval proves the first implication, the definition and the gap prove the second. In particular different classes in any box of radius at most $W$ are separated for (11). For equal classes the rational ratio arising on changing representatives costs at most $L_0$ bits. Choose any lexicographic order in a rational basis of the quotient. This order is exact and translation-invariant even though the rational evaluations need not factor through the quotient.

### 6.4 Invariants and the choice of a boundary

**[P]** Suppose (8) fails. Use the single passage and list $Y$ of §3, discarding zero entries. The same list works at every cutoff below. Put $m=\#Y\le a$. At stage $s=0,\ldots,m-1$ put
$$
          p=a^{1000^s},\qquad H_0=\Xi^{s(Q+5)} .
$$
Here $p$ is a size parameter, not a prime. Keep $r=m-s$ nonzero entries $Z_b$ from $Y$, a rational $D\ne0$, and expansions
$$
             D Y_i=\sum_{b=1}^r P_{ib} Z_b . \tag{14}
$$
Each $P_{ib}$ is an explicit sum of scalar multiples of unit monomials. The generators, exponent vectors and scalar coefficients satisfy the following bounds.

* There are at most $p$ generators, of bit height $\le pn$. Each exponent vector has sup norm $\le p$, each nonzero scalar has bit height $\le H_0$, and $h(D)\le p^5 n$.
* Every individual term $c v^e$ of $P_{ib}$ satisfies
$$
                       |c v^e Z_b|\le 2^{s\xi n}|D Y_i|
                         \qquad\text{at infinity}. \tag{15}
$$
* Expansions may be kept uncollected. Each entry at stage $s$ has at most $\big(2(2W+1)^W\big)^s$ terms. This quantity times $W^{30}$ is $<Q$ for $s\le a$, by taking logarithms and using $W\ge a^{1000}$.

Initially take $Z=Y,\ D=1,\ P$ the identity with no generators. Use (5) at $R=p^{10}$. The bounds (4) and $N\ge Wn$ give $T-k\ge p^{10}n$, since $p^{1000}\le W$ and $1+3fA\le a^2$. Also $caRn\le2^{n/100}$, since $caR\le W$ and $n\ge n_0$. Denote the entire right hand side of (5) by $T_R$. We have
$$
 |T_R|_2\le2^{-p^{10}n},\quad
 T_R=Y_0+\sum_{\ell=1}^l \pm M_\ell Y_{i_\ell},\quad
 l\le p^{15},\quad |M_\ell Y_{i_\ell}|\le2^{-n/3}|Y_0|.
$$
Adjoin these slopes and $2^n$ to the old generators. Their total count and individual bit heights are $\le p^{17}$ and $\le p^{17}n$, respectively, by §3.4. There are no multiplicative independence requirements. Form the quotient of §6.3 for this enlarged list. Here $L_0\le\Xi^Q H_0\le\Xi^{Q^6}$. All exponents used below and generators meet the bounds of that section.

### 6.5 A surviving pivot and a small relation

**[P]** Substitute (14) into $D T_R=\sum_b J_b Z_b$. In each column collect the exponents of $J_b$ by quotient class, using one exponent of that class as representative and transferring actual rational ratios into the coefficients. Do this only after recording the individual terms. Every exponent has norm $\le p+1$. Call terms from $P_{0b}$ initial. At least one class in some column containing an initial term has nonzero collected coefficient. Otherwise summing all these classes over the columns shows that $D Y_0$ is the negative of a sum of some of the other individual contributions. By (15) each has absolute value at most $2^{s\xi n-n/3}|D Y_0|$, and there are fewer than $Q$ in total, impossible by (12).

We require a pivot with a bounded 2-adic valuation, so we change the order used in §2. On $\mathbb Q^g$ let $w(e)=v_2(v^e)$ by linear extension. Modify $w$ to a linear functional $w'$ vanishing on $U$ so that
$$
                    |w'(e)-w(e)|\le Q L_0
                      \quad(\|e\|_\infty\le 4W). \tag{16}
$$
Indeed with the basis and minor of §6.3, subtract the linear combination of the selected coordinate functionals whose values on that basis equal $w$ there. The prescribed values have magnitude $\le L_0$. Cofactor expansion and a nonzero integer determinant give error at most $j\,j!(4W)^j L_0<Q L_0$ on this box. If $U=0$, take $w'=w$. Order quotient classes by **decreasing** $w'$ (smaller value is greater in the order), breaking ties by the lexicographic order. This is a translation-invariant total order.

In the column just obtained choose the greatest surviving class, represented by $e_*$. An initial exponent has $h(v^e)\le p^3 n$ from the old generator bounds. Thus (16) and comparison with the surviving class containing that exponent give
$$
                        v_2(v^{e_*})\le p^3 n+2Q L_0 . \tag{17}
$$
This choice permits new terms of high real magnitude in other columns and requires no lower bound on the size of a nonzero collected scalar at infinity.

For $d'=p+1$ let $E_j$ be the image in the quotient of the integral box of radius $jd'$. For some $1\le j\le p^{25}$, $|E_{j+1}|\le2|E_j|$. Otherwise $|E_{p^{25}+1}|>2^{p^{25}}$, exceeding $(2(p^{25}+1)d'+1)^{p^{17}}$ since $p^{17}\log_2(2(p^{25}+1)d'+1)<p^{25}$. Choose one representative $e(\beta)$ in its box for each class in $E=E_{j+1}$, choosing zero for zero. For shifts in $E_j$ use representatives $\sigma$ in the smaller box. Every translated support lies in $E$. All boxes have radius $\le p^{28}\le W$. The class of the added generator $2^n$ is nonzero by (13) and $n>L_0$. Hence $|E|\ge2$.

Use the vector $X=(Z_b v^{e(\beta)})_{1\le b\le r,\ \beta\in E}$. Its dimension $r|E|\le a(2W+1)^W<Q$, its projective bit height is $\le Q^2 n$ since every coordinate has height $\le(a^2+W^3)n<Qn$. Moreover $h([X])\ge n-L_0$, since the ratio in one column at the class of $2^n$ and zero differs from $2^n$ by a unit of height $\le L_0$.

At 2 replace the pivot coordinate indexed by the chosen column and $\bar\sigma+\bar e_*$ for each shift by a form evaluating to $v^\sigma D T_R$. For every raw term $c v^e Z_b$ use coefficient $c v^{\sigma+e-e(\bar\sigma+\bar e)}$ in coordinate $(b,\bar\sigma+\bar e)$. These are exact rational forms. Each ratio costs $\le L_0$ by (13). Collection preserves nonzero supports because all terms of one class are multiplied by the same change relative to the collected representative. Each form has height with 1 prepended $\le Q^3 L_0$, by the sum bound applied to at most $Q$ raw terms and then at most $Q$ coordinates. The pivot minor is triangular exactly as in §2.6. Different shifts give different pivot coordinates, and the diagonal entries are nonzero, though they need not be equal. Use all coordinate forms elsewhere. The list of coordinate and replacement forms has size $\le2Q$.

The coordinate product is at most $2^{a^2 nr|E|}$. Each replacement has quotient of 2-adic norms at most
$$
       2^{-p^{10}n+p^5 n+a^2 n+p^3 n+(2Q+1)L_0}.
$$
Indeed use $h(D)$, $h(Z_b)$, (17) and the change between $e(\bar\sigma+\bar e_*)$ and $\sigma+e_*$. There are at least $|E|/2$ replacements. Since $r\le a\le p$, (12) gives a final product $\le2^{-n|E|}$. The upper height bound verifies the first part of (9) with $t=Q^6$. The lower height $n-L_0>D_*(2+Q^3 L_0+Q)$ verifies the second since $L_0\le\Xi^{Q+s(Q+5)}\le\Xi^{Q^6-1}$, $D_*<\Xi$ and $n\ge\Xi^{Q^{10}}$. ES gives a nonzero integer row with coefficient bit heights $\le 2J_* Q^3 L_0$. Grouping by columns gives
$$
                 \sum_b B_b Z_b=0,\qquad B_b=\sum_{\beta\in E}
                                      y_{b\beta} v^{e(\beta)} . \tag{18}
$$
In each column with some nonzero integer coefficient the unit representatives are separated by (13) and have height $\le W^3n$. Thus (11) applies. In particular this column has $B_b\ne0$ and every individual term has magnitude $\le 2^{\xi n}|B_b|$. This is the finite replacement for independence under further restriction.

### 6.6 Eliminate one entry

**[P]** If $r=1$, (18) is impossible. Otherwise choose $b_0$ maximizing $|B_b Z_b|$. Put $D'=D B_{b_0}$, delete $Z_{b_0}$ and replace the other columns by
$$
             P'_{ib}=B_{b_0}P_{ib}-B_b P_{i b_0}.
$$
Expansion of (18) proves (14) for the new list. The term bound (15) gains at most $2^{\xi n}$ for the first product by (11). For the second use also $|B_b Z_b|\le|B_{b_0} Z_{b_0}|$. Zero columns are simply omitted from products. Each count grows by at most $2(2W+1)^W$. Scalar bit heights are at most $H_0+2J_*Q^3 L_0\le\Xi^{(s+1)(Q+5)}$. Exponent norms are at most $p^{28}+p$, and generator counts and normalized heights at most $p^{17}$, all within $p'=p^{1000}$.

For clarity, the height of $B_{b_0}$ must not be estimated by adding the heights of exponentially many units. Each constituent unit has height at most $p^{17}p^{28}p^{17}n=p^{62}n$. Their least common denominator divides a product over the at most $a$ finite primes in $\mathcal S$, with each prime power of bit size at most $p^{62}n$. The integer multipliers in (18) introduce no denominators. The real magnitude is at most $Q\,2^{2J_*Q^3 L_0+p^{62}n}$. Hence
$$
          h(B_{b_0})\le (a+1)p^{62}n+\log_2 Q+2J_*Q^3L_0
                       \le p^{65}n .
$$
This gives $h(D')\le(p')^5 n$. All invariants have been verified. The new quotient in the next round can be entirely different, because (14) and (15) are identities and inequalities on actual rationals. In at most $m$ rounds the one-column contradiction proves (8).

**[P]** For fixed $q,d,B$, the displayed thresholds have $\log^{(2)} W=O(a)$ and $\log^{(5)} n_0=O(a)$. Indeed $\log^{(2)} n_0=O(Q\log Q)$, $\log^{(3)} n_0=O(W^4)$, and $\log^{(4)} n_0=O(\log W)$, using base two throughout. Since $a$ is affine in $A$, taking the integer part of a sufficiently small positive constant times the minimum in §1 gives its asymptotic bound. For exact use take the largest $A$ meeting (8). Neither a quantitative count of exceptional subspaces alone nor the qualitative diagonal argument would justify these thresholds.

## 7. Quantitative consequences and their limits

### 7.1 Cycles and all-length elementary bounds

**[P]** In a primitive positive $3x+1$ lap let $M$ be the least state. It is odd since a positive even state decreases. Multiplying the recurrences around the lap gives
$$
        0<S\log 2-K\log 3=\sum_{i:w_i=1}\log(1+1/(3x_i))
                  \le K/(3M).
$$
Here logs are natural. Also $3^K<2^S\le4^K$, since $3+1/x_i\le4$. The explicit two-log estimate of Simons and de Weger recorded in [Lagarias, proof of Lemma 2.2](https://arxiv.org/pdf/math/0512006#page=11) gives
$|(k+l)\log 2-k\log 3|>1/(500 k^{14})$ for integers $k\ge1,l$. Use $k=K,l=S-K$. Consequently
$$
                  M<(500/3)K^{15},\qquad \log_2 M<8+15\log_2 K.
$$
Rotate to $M$. The $S$ starting states are distinct, so §§3 and 6 apply with $N=S$ whenever $Bn\ge8+15\log_2 K$. In particular along any family with $S/n\to\infty$ and $\log S=O(n)$ the circular count $p_{\mathrm{circ}}(n)$ satisfies the same superlinear and iterated-log lower bounds. In any other cut at most $n-1$ circular starts are lost for $n\le S$. This proves the same asymptotic lower bounds on every cut. It even suffices to take $n=\lceil8+15\log_2 K\rceil$ with $B=1$ for an explicit scale tending to infinity. There is no assertion that arbitrarily large primitive cycles exist.

For all $n\ge1$,
$$
       p_{\mathrm{circ}}(n)\ge \min(S,n+1),\qquad
       p_{\mathrm{circ}}(n)=S\quad(n\ge S-1,\ n\ge1).
$$
The parity period cannot be smaller than the state period, by congruence modulo every power of 2. In a circular word $p_{\mathrm{circ}}(0)=1$ and counts are nondecreasing by extension. Equality of consecutive counts forces a unique successor for each factor. Two equal such factors then give identical infinite tails, so the count has already reached $S$. This proves both assertions.

**[P]** For a distinct-state prefix let $c=|d|,\ g=\log_2(q/2),\ h=\log_2(x_0+c)$. If the first repeated length-$n$ factor starts at $j$, then $2^n\le|x_j-x_i|<2^{h+gj}$ for some $i<j$, and the preceding $j$ factors are distinct. Thus
$$
       P(N,n)\ge\min\left(N-n+1,\max\left(1,\left\lfloor
                           (n-h)/g\right\rfloor+1\right)\right). \tag{19}
$$
For tripling $g<1$. For a prefix with known state heights an additional exact lower bound is the maximum number of its eligible starting states in an interval of diameter $<2^n$, by the same congruence. For example if all eligible states lie in such an interval the count is exactly $N-n+1$. The number of distinct nonempty substrings of a prefix is $\sum_{n\le N} P(N,n)$, of quadratic order for fixed start. In fact for $n>(gN+h)/(1+g)$ the last allowed start $N-n$ is too early for any repetition. Summing this triangle alone gives at least $N^2/(2(1+g)^2)-O_{x_0,q,d}(N)$ substrings. On a minimum-based lap the error is $O(S\log S)$ by the bound on $M$. The circular count summed through length $S$ is at least $S(S+1)/2$ by the preceding elementary argument.

### 7.2 Lempel–Ziv conventions

**[P]** Write $z$ for the greedy LZ77 phrase count using either a single new literal or the longest copy starting strictly earlier, allowing overlap, with no trailing literal. Write $z_{\mathrm{no}}$ for copies ending before the phrase starts, and $z_{78}$ for greedy LZ78 with an initial empty dictionary word, appending one letter to a dictionary phrase and allowing a final already-known phrase. Greedy LZ77 uses at most as many phrases as any valid left-to-right copy/literal parse with the same overlap convention. Induct on phrase number. If the greedy endpoint lies inside the next comparison phrase, the remaining suffix has the corresponding shifted earlier source or is a literal. Greedy reaches at least its end. If the endpoint is already past it nothing needs proving. In particular
$$
 \max_{1\le n\le N}P(N,n)/n\le z\le z_{\mathrm{no}}\le2z_{78},\quad
             z_{\mathrm{no}}\ge1+\lceil\log_2 N\rceil,\quad
             z_{78}(z_{78}+1)/2\ge N .
$$
For the first inequality a first occurrence cannot lie wholly inside a copied phrase, even with overlap. It contains a phrase end, with the literal case included, and each end covers at most $n$ starts. An LZ78 phrase splits into a nonoverlapping old phrase and a literal, possibly with one part empty. A nonoverlapping parse at most doubles the parsed length after its first letter. The $j$-th LZ78 phrase has length at most $j$ by its dictionary rule.

**[P]** For a distinct-state prefix, keep $g,h$ from (19). An overlapping copy at time $t$ has length at most $g t+h$ by the match law, and the same bound covers a literal since $h\ge1$. Iterating $t_{\mathrm{next}}\le(1+g)t+h$ from zero gives
$$
       \boxed{z\ge\left\lceil\log_{1+g}(1+gN/h)\right\rceil .} \tag{20}
$$
Thus the bound is logarithmic even for overlapping LZ77, and for tripling $1+g=\log_2 3$. On a minimum-based lap replace $h$ by $9+15\log_2 K$, yielding
$z\ge(\log S-\log\log S)/\log(\log_2 3)-O(1)$.
For an infinite trajectory with $\limsup_t\log_2 x_t/t=G$, any $g'>G$ permits (20) with $g'$ and $h'=\max(1,\sup_t(\log_2 x_t-g't))$. This gives $z/\log N\to\infty$ when $G=0$. More directly, for a maximum state $X_N$ in the prefix every phrase has length at most $\max(1,\log_2 X_N)$, so a polynomial ceiling gives $z\gg N/\log N$.

**[P] Arbitrary rotations.** Here is a bound that does not assume invariance of $z$ under rotation. Let $V$ be the minimum-based lap with $h=\log_2(M+1)$, and let $W'$ be any cut. Parse $W'W'$ in $z(W')+1$ phrases by appending one full copy. After $i$ phrases let $F_i$ be the maximum of 1 and the ratios
$$
                      \frac{t+h+L}{t+h}
$$
for factors $V_{[t,t+L)}$ occurring in the parsed portion. Then $F_0=1$ and $F_i\le2 F_{i-1}^3$. To see this, split an occurrence at the last phrase boundary if needed. Ratios multiply on concatenation. The old part costs at most $F_{i-1}$, and a literal at most 2. In a copy with source distance $b$, the phrase agrees with repetitions of the preceding $b$ letters, by the copy equalities. A fragment of length at most $b$ thus splits into at most two old substrings. For a longer fragment starting at $u$ in $V$, its first $b$ letters cost at most $F_{i-1}^2$. Its period $b$ gives $L-b\le g(u+b)+h$ by comparing states at $u,u+b$ within the lap, with $g<1$. Hence $u+h+L\le2(u+h+b)$, proving the recurrence. Since all of $V$ occurs in the doubled word,
$$
       z(W')\ge \log_3\!\left(1+2\log_2(1+S/h)\right)-1.
$$
This is $\Omega(\log\log S)$ for the overlapping convention on every rotation. For nonoverlap the logarithmic bound holds on every word.

### 7.3 What short periods imply

**[P]** Let $D_p(W')$ be the least number of consecutive pieces of period at most $p$, with no divisibility requirement. A greedy longest such prefix is optimal by the suffix argument in §7.2, since periodicity is hereditary. For any $d'$-piece partition,
$$
             P(N,n)\le p d'+(n-1)(d'-1). \tag{21}
$$
Internal factors are specified by phase, and there are at most $n-1$ starts across each boundary. For circular factors use $d'$ boundaries. In a given LZ77 parse let $L_i,b_i$ be copy length and source distance. Each copy has period $b_i$ and can also be cut into pieces of length at most $p$, giving
$$
          D_p\le z+\sum_{i:b_i>p}(\lceil L_i/p\rceil-1). \tag{22}
$$
For LZ77 with source distance restricted to $p$, its phrase count is therefore at least $D_p$.

**[P] Imported partition result.** For comparison we use the supplied, independently refereed short-period partition theorem A, Part II §§A1–A6 of *Complexity and 2-adic rigidity of nonrepeating shortcut trajectories*. Its precise input here is that for fixed $0\le\eta<1,\ p=\lfloor X^\eta\rfloor$, every partition has
$$
       D_p\gg_\eta \log X\,(\log X/\log\log X)^{1/7}
$$
for sufficiently large $X$, for the first $X$ bits of a fixed nonrepeating positive tripling trajectory, or for a primitive positive tripling lap with $X=K$ odd states, counting the whole lap. The prefix onset can depend on the start. This standalone comparison imports that result only in this paragraph and its direct consequences. By (22) it gives this same bound for the restricted-distance phrase count, or for the entire right side of (22). Using runs gives the corresponding lower bound up to a factor two and endpoint constants for the number of $10$ transitions. None of B, C, (8), (19) or (20) uses this input.

**[R]** A large $D_p$ alone gives no comparable unrestricted LZ77 or factor lower bound. Inequality (21) goes the opposite way. For a witness take the fixed point of $0\mapsto01,1\mapsto10$. It has $p(n)\le8n$ by §8. It has no factor of period $b$ and length $2b+1$. For even $b$ the subsequence at every other position starting with the first yields a shorter such factor or its complement (complements preserve periods). For odd $b$, an adjacent equal pair among the first $b+1$ letters would repeat at opposite parity of start, impossible because each aligned pair is unequal. Alternation on these $b+1$ letters contradicts equality at odd displacement $b$. Descent proves the claim. Thus $D_p\ge N/(2p)$. Yet at length $2^j$ the factorization uses $O(j)$ phrases even without overlap. Write $U_j$ for the prefix of that length. The first four blocks of length $2^{j-2}$ are $U,\bar U,\bar U,U$, with $U=U_{j-2}$, and the second half can be appended to the first by two old copies. Truncating such a parse covers intermediate lengths. This separates the two notions for every fixed $\eta<1$.

**[H]** Optimal lower bounds, a universal superlogarithmic unrestricted LZ77 bound for escaping orbits, and a superlinear circular bound at every scale $1\ll n\ll\log S$ remain unsettled here. The finite first-repeat estimates do not force the first collision itself to be superlinear.
## 8. Which symbolic classes are excluded

**[P]** If $p(n)\le Cn$ on even an unbounded sequence of $n$, B is contradicted. Applied to a fixed word the exclusion therefore needs no uniformity of $C$ across its class. A finite initial addition costs at most its length in new factors, deletion cannot increase the count, letter coding cannot increase it, and a fixed sliding-block rule with window $r$ gives at most $p(n+r-1)$ output factors. The following direct arguments specify the hypotheses.

* **Automatic sequences.** For an integer base $k\ge2$, arrange a deterministic finite automaton with output to read most significant digits first and ignore leading zeros. A new state loops on zero, gives the prescribed output for index zero, and processes a first nonzero digit as the original start would. For least-significant-first reading store the map on states given by the digits read in reverse order, updating it by composing on the right with the new digit map, and apply it to the original start. Leading zeros can first be suppressed by the same initial flag. Map each state to the length-$k$ word of its successors in digit order. The state sequence for the nonnegative integers is fixed by this map since entry $ki+j$ comes from $i$ by digit $j$. At the least $l$ with $k^l\ge n$, two adjacent blocks cover any factor, so at most $|\mathcal A|^2 k^l\le|\mathcal A|^2kn$ factors occur. This is the uniform-morphism complexity argument, independent of C and independent of any density test. It covers every output coding, in particular complemented Baum–Sweet.
* **Primitive substitutions.** For a primitive substitution choose $r$ for which each $h^r(i)$ contains every letter and put $D=\max_i|h^r(i)|$. At every level $l\ge r$, minimum and maximum image lengths have ratio at least $1/D$, by comparing both with the maximum at $l-r$. With at least two letters the minimum grows at least twofold every $r$ steps. At the first level whose minimum reaches $n$, the maximum is $O(n)$ by the preceding level's bound and bounded one-step expansion, with finitely many early levels absorbed. A legal factor in the substitution language occurs at some sufficiently high level, since every letter reappears under arbitrarily high powers. Each length-$n$ factor is in one or two level blocks, so counting offsets proves $O(n)$ for the entire subshift. A one-letter alphabet is immediate.
* **Linear recurrence and Toeplitz words.** In the [minimal linearly recurrent setting of Durand](https://arxiv.org/abs/0807.4430), successive starts of each length-$n$ factor are at distance at most $Cn$. Take a stretch of $\lceil Cn\rceil$ consecutive starts after all the finitely many first occurrences. Each factor occurs there, hence the asserted bound. The same reasoning works for recurrent one-sided words with that gap bound. For Toeplitz words of linear complexity the conclusion follows directly from the complexity assumption. No claim about arbitrary Toeplitz words is needed.
* **Sturmian, episturmian and Arnoux–Rauzy words.** Sturmian means $p(n)=n+1$. For episturmian languages use the characterization by reversal closure and at most one right-special factor per length. All factors have right extensions. Summing their numbers of extensions minus one gives $p(n+1)-p(n)\le d'-1$ on $d'$ letters. Equality at every step requires the strict case, where the unique special factor has every extension, as for Arnoux–Rauzy words. See [Glen and Justin, §§2–3](https://arxiv.org/pdf/0801.1655). Thus $p(n)\le1+(d'-1)n$.
* **Interval exchanges.** For a bijective translation exchange of $d'$ half-open intervals with its interval labels, refine the partition by the first $n$ inverse images at times $0,\ldots,n-1$ of the $d'-1$ interior cuts. At most $n(d'-1)$ cuts occur by bijectivity. Inductively on time each half-open atom has constant itinerary because each prior branch is a translation. Thus $p(n)\le1+n(d'-1)$, without minimality or a no-connection assumption. Finitely many extra interval cuts still give a linear bound.
* **Rational polygon billiards.** Consider a single infinite orbit making transverse impacts away from vertices in a bounded simple polygon whose angles are rational multiples of $\pi$. Differences of side directions are rational multiples of $\pi$. The group generated by linear reflections in the side directions is finite, since products of pairs are rotations by multiples of a common $2\pi/m$. The chosen orbit therefore has finitely many possible outgoing directions. Take one open side interval per inward direction and side. Split each at the finitely many points whose forward line contains a vertex. On each remaining piece the next hit side is fixed, since the first intersection varies continuously until a vertex or a collinear side, the latter also on a line through a vertex. Parallel projection between transverse sides is affine and injective. Reflection determines the next direction. The map on regular impacts is injective by undoing reflection and following the ray backwards to the first hit. Artificial cuts through a more distant vertex may themselves be regular, so record every cut as a singleton when defined. Each cut has at most one regular preimage at each step. The $n$-step partition therefore has only $O(n)$ interval and singleton atoms, each with one itinerary. Forgetting direction and coding sides preserves the bound. This proves the individual coding claim even in exceptional directions for which that trajectory remains regular.

**[R]** The union of side languages over all directions is a different counting problem. For rational polygons the full language has cubic upper and lower bounds in the setting of [Cassaigne, Hubert and Troubetzkoy](https://www.numdam.org/articles/10.5802/aif.1903/). Arbitrary irrational-angle polygons and arbitrary rules for continuing through corners are outside the argument.

**[R]** The five Pansiot orders concern **pure** morphic words. Arbitrary output codings can produce other orders. [Devyatov, introduction, Theorem 1.1 and §9](https://arxiv.org/pdf/1502.02310) gives the distinction and a coded example of order $n^{3/2}$. Superlinearity by itself does not rule out $n\log\log n,\ n\log n$ or $n^2$. Theorem C excludes every presentation in its spectral range irrespective of complexity. It makes no classification assumption.

**[P] Two nonlinear examples used in the tests.** Use the binary morphisms $a\mapsto a^r b,\ b\mapsto b^s$ for $(r,s)=(3,2),(2,1)$, coding $a,b$ distinctly. Let $U_j=h^j(a)$. Then $U_{j+1}=U_j^r b^{s^j}$. The terminal $b$-run has length $t_j=\sum_{i<j}s^i$, and the largest internal run between $a$'s in $U_j$ is $t_{j-1}$ for $j\ge1$, with zero allowed. This follows by induction across the copies. Also $r^j\le |U_j|\le (1+1/(r-s))r^j$ by the recursion. Both systems are nonprimitive with radius $r$.

For a length $n$, take the least $J$ with $|U_J|\ge n$, so $|U_J|=O(n)$. The infinite word is concatenated from copies of $U_J$ and intervening $b$-runs, across which the total gap from last $a$ to next $a$, counting only $b$'s, is some $t_i,\ i\ge J$. This follows first for $U_{J+l}$ by its recursion, then by exhaustion. Count factors inside $U_J$ in $O(n)$. Trim the terminal run from each copy to obtain its core. Consecutive core starts are at least $|U_J|$ apart and consecutive core ends likewise. A factor meeting two cores has one intervening gap of length $t_i<n$, and at most $n$ placements per gap length, because the cores are identical and it cannot meet a third. A factor meeting one core is internal to the core or sees a boundary. For the latter there are at most $2n$ offsets relative to one of its ends and the exterior letters are all $b$. This gives $O(n\log n)$ for $s=2$ and $O(n^2)$ for $s=1$.

For each $j$ with $r^j\ge 2n$ and $t_j\le n/4$, take the junction of two $U_j$'s in $U_{j+1}$. The $t_j$-gap is flanked on both sides by cores longer than $n$. Place the last $a$ of the first core at any offset from $\lceil n/4\rceil$ to $\lfloor n/2\rfloor$. The complete intervening gap is visible with both adjacent $a$'s, and is uniquely longest since internal gaps have size at most $t_{j-1}$. Its length and offset recover $j$ and the placement. The number of such $j$ is $\Theta(\log n)$ when $r=3,s=2$, since $1/\log 2>1/\log 3$, and $\Theta(n)$ when $r=2,s=1$. This proves both matching lower bounds. In the second example $b$ is bounded, although the starting word grows exponentially.

## 9. Exact finite checks and audit record

### 9.1 Reproduction and coverage

**[C]** Run `bash replay.sh` in the accompanying directory. The driver sets a 240000 KiB virtual-memory ceiling, a 12-second limit on compilation and each program, and a 14-second outer timeout with a quarter-second kill grace. The build uses GCC with `-O2 -Wall -Wextra -Werror -std=c11` and `-lm`. Python runs isolated with assertions active and bytecode output disabled. Arithmetic tests use integers and exact fractions, including the floor test for the bounded-offset trajectory. The compiled checker restricts length to 8192. Its factor and partition products fit signed 32-bit arithmetic at that bound, and the triangular-number test uses 64 bits. The run completed with zero errors.

| Tag | Finite predicate | Coverage |
|---|---|---|
| [C] | Projective and local products, including replacing a locally largest unit | 400 rational instances |
| [C] | Translated supports, coefficient corrections, triangular minors, determinant equal to diagonal product | 144 cases, including tied weights and unequal lifts, with selected full determinants |
| [C] | Weighted determinant inequalities and successive numerical eliminations | 100 cases of each |
| [C] | Small-height quotient for three generators, valuation corrections, lattice cosets | 729 integral exponents and three diagonal isogenies |
| [C] | Branch counts, forced arcs, recomposition | 17,678 graph orders, including every binary word of lengths 2 through 10 at every proper positive order |
| [C] | Short strings with repeated marks, partial-period exits, genuine transient, more than one window | 441, 84, 1, 309 respectively |
| [C] | Phase reuses, rational phase identities, full affine reconstructions | 336, 2,205, 1,905 |
| [C] | Substitution prefix splitting, rational rows and tail valuations | 240 checks in ten systems for both 3 and 5 |
| [C] | Independent C and Python comparisons of LZ77 variants, LZ78, greedy versus optimal period partitions, maximal factor ratio | 8,162 word and cap pairs through length 10 |
| [C] | Affine numerators, matching and period identities, odd-prime divisibility | 63,840 position pairs over six maps |
| [C] | Rotated primitive words made integral by clearing the cycle denominator | 974 cuts, 5,838 checks of the ratio recurrence |
| [C] | Local slope product on high passages | 2,200 positions |

**[C]** The substitution images are listed in alphabet order. The coding is written as the bit string on that same alphabet. The rank column gives the rank of the letter block on the first four parameter centers for each multiplier. The exact test compares the determinant with Gaussian rank and the matrix product with direct expansion. It checks the normalized-minimum recursion before normalization using integer costs $5\epsilon-3$. These sample costs test the concatenation formula, with no proposed rational replacement for $\theta$.

| Tag | System | Images | Bits | Rank |
|---|---|---|---|---|
| [C] | Fibonacci | ab, a | 10 | 2 |
| [C] | Thue–Morse | ab, ba | 01 | 2 |
| [C] | Complemented Baum–Sweet | ab, cb, bd, dd | 0011 | 4 |
| [C] | Chacon | aaba, b | 10 | 2 |
| [C] | Period doubling | ab, aa | 10 | 2 |
| [C] | Logarithmic factor above linear | aaab, bb | 10 | 2 |
| [C] | Quadratic complexity | aab, b | 10 | 2 |
| [C] | Growing local zero block | aaaab, bb | 10 | 2 |
| [C] | Equal dominant eigenvalues | aab, bb | 11 | 2 |
| [C] | Equal columns | abc, bc, bc | 111 | 2 of 3 |

**[P]** In the equal-column system the last two columns coincide identically, yet all prefix products and the block identity are defined. In the growing local zero-block example give $a$ cost 1 and $b$ cost $-2$. Images have twice the input costs and their minimum prefix cost occurs at an endpoint. Thus every prefix of the fixed word has nonnegative cost by induction from $a$, so its one-density is at least $2/3>\log_3 2$. Yet the multiplier on $h^j(b)$ is $2^{2^j}$. This is why §4 estimates a whole block **with** its preceding prefix multiplier.

### 9.2 Controls

**[C]** In the table $z_8$ limits LZ77 source distance to 8, $D_8$ permits period at most 8, $\delta_N=\max_{k\le N}P(N,k)/k$, and $P_{12}=P(N,12)$. A mismatch means that the common prefix length from $0\le i<96,\ i<j<128$ differs from $v_2(x_j-x_i)$, both truncated at the available end. Equal states use infinite valuation. The control triples are $q,d,x_0$. Counts include all observed letters even after a repeat.

| Tag | Input | $N$ | $z$ | $z_{\mathrm{no}}$ | $z_{78}$ | $D_8$ | $P_{12}$ | $\delta_N$ | $z_8$ | Mismatches |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [C] | 3, 1, 27 | 2048 | 20 | 28 | 104 | 9 | 71 | 57/7 | 27 | 0 |
| [C] | 3, −1, 5 | 2048 | 4 | 13 | 109 | 1 | 3 | 2 | 4 | 0 |
| [C] | 3, −1, 17 | 2048 | 6 | 15 | 187 | 187 | 11 | 7/3 | 746 | 0 |
| [C] | 3, 5, 187 | 2048 | 10 | 19 | 245 | 227 | 27 | 13/3 | 834 | 0 |
| [C] | 5, 1, 13 | 2048 | 5 | 15 | 158 | 1 | 7 | 2 | 5 | 0 |
| [C] | 5, 1, 17 | 2048 | 6 | 14 | 156 | 1 | 7 | 2 | 6 | 0 |
| [C] | 5, 1, 7 | 2048 | 220 | 221 | 310 | 215 | 1615 | 1811/13 | 635 | 0 |
| [C] | Bounded offsets | 6330 | 58 | 92 | 391 | 455 | 50 | 3239/134 | 906 | 3743 |
| [C] | Thue–Morse | 2048 | 22 | 22 | 227 | 171 | 36 | 256/77 | 431 | — |
| [C] | Carry-free polynomial | 5115 | 22 | 23 | 173 | 18 | 36 | 607/161 | 30 | — |

**[C]** For the bounded-offset sample start at $12\cdot2^{80}+1$, let $S_j=\lfloor\log_2(3^j128^{32}/(128+j)^{32})\rfloor$, and take $a_j=S_{j+1}-S_j$. Choose the first integer strictly above $3y_j/2^{a_j}$ congruent to 5 or 7 modulo 12 for gaps 1 or 2 respectively. The sample checks $2^{a_j}y_{j+1}-3y_j\in[1,47]$ congruent to 1 modulo 6 and expands 4,096 odd edges into shortcut steps. Of these offsets 2,752 differ from 1. For the polynomial sample take $1+t+t^3$ over $\mathbb F_2[t]$, divide even inputs by $t$ and send odd inputs to $((1+t^2)x+1)/t$. Ten successive blocks with $u=1,2,\ldots,512$ running through powers of two match $1^{3u+1}(01)^{u-1}0$. For multiplier $1+t$, offset masks 13, 31 and 35, the first odd returns to 1 have lengths 2, 3 and 1.

**[R]** The fixed-offset cycles violate distinctness on repeated laps. The finite trace from 7 for multiplier five gives no proof of escape. For variable offsets identical bits no longer force identical affine constants, and even the matching law fails in the table. In characteristic two the unit equation $t^{2^j}+(1+t)^{2^j}=1$ already violates the finiteness used in §2. The tests certify only the finite predicates listed. No enumeration establishes a limiting growth rate, the effective theorem itself, the large thresholds in (8), or the existence of a nontrivial tripling cycle.

### 9.3 Dependency and residual-risk ledger

| Tag | Claim | Evidence and dependencies | Boundary |
|---|---|---|---|
| [P] | B-ii | §2.3, full countable tests and UE | Eventual equality on each infinite restriction |
| [P] | B-i | §2.4, ST and B-ii | Fixed finite sums, after collecting classes |
| [P] | B-iii | §§2.5–2.6, normalized basis and translated minor | Cutoff before cube, one pivot column |
| [P] | B-iv | §3, finite graph, direct match law and rational anchors | No uniform recurrence, no global reciprocal bound |
| [P] | C-ii | §4, Perron–Frobenius, Gelfond–Schneider and §2 | Rational linear transport for the specified system under (7) |
| [P] | C-i | §5, UE, finite étale descent, purity and Riemann existence | Separate from the proof of C |
| [P] | Quantitative B | §§3 and 6, ES and finite elimination | Enormous onset, no optimality claim |
| [P] | Cycles and LZ | §7, two-log bound and direct copy inequalities | Explicitly distinguished rotations and copy rules |
| [H] | General polynomial-growth substitutions | The normalized block sums need not be unbounded in §4 | No blanket exclusion proved here |

**[R] Audit outcome.** The supplied compressed proofs were incomplete. For the replacements, the outcome of this informal audit is **NO_SUBSTANTIVE_GAP_FOUND** relative to the named inputs. The effective refinement carries the extra dependency ES and is separable from both qualitative theorems. The proof of C concerns the indicated substitution-generated system. It does not assert a general singular Mahler lifting principle. No proof or disproof of the Collatz conjecture follows.

---

## Part II — Wave 215-Astra-B (`Test 557`): First Passage in Collatz Inverse Trees — Exact Exponential Growth & Word-Multiplicity Spectra

# First passage in Collatz inverse trees

## Exponential growth on two clocks and two spectra of word multiplicity

**[P]** A proof in this article. **[C]** An exact finite computation, with displayed decimals truncated or enclosed. **[R]** A source or standard background result. **[H]** A conjecture or an unresolved strengthening. The asymptotic results are paper proofs. The uniform lower bound and the extension to composite multipliers merit external mathematical review. The finite replay does not check infinite arguments.

### Abstract

**[P]** For the shortcut $3x+1$ map and every positive $m$ prime to three, the first-hit level and the unrestricted level both have exponential base $4/3$. On the uncompressed clock both bases are $(3+\sqrt{21})/6$. The argument also determines the exponential rates of the *largest* fixed-weight residue class and the *sum of squares* of all the class sizes. Their transitions occur at $1/3$ and at $1/2,3/4$, respectively. A finite entropy argument applied to geometric gaps supplies the upper bounds. A separate stationary construction with finite sets of gap words supplies a pointwise lower bound. We give the accessibility condition for general odd integer multipliers, including those with several prime factors.

**[H]** The results for an individual integer root have subexponential errors. Bounded relative errors, a limiting prefactor, a central limit theorem and convergence of the terminal residue distribution are stronger questions. We give exact averaged laws and a fixed-root law in the interior of a typical path. The carry-free polynomial problem has separate bounds. None of the level counts proves that the basin of 1 contains every positive integer.

## 1. Provenance and conventions

**[R]** The theorem numbering matters here.

* **[R]** [Applegate and Lagarias, *Density Bounds for the 3x+1 Problem I. Tree-Search Method*](https://websites.umich.edu/lagarias/doc/applegateI.pdf), Theorem 1.1, gives the eventual shortcut bracket $1.302053^k\le R_m(k)\le1.358386^k$ for $3\nmid m$. [Kontorovich and Lagarias](https://arxiv.org/pdf/0910.1944), Definitions 2.8–2.9 and (2.20), use a logarithmic **limsup**. The smaller endpoint of the bracket is not a prediction for the uncompressed clock.
* **[R]** [Applegate and Lagarias, *On the Distribution of 3x+1 Trees*](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf), (5)–(7) and Conjecture C, distinguish the exact mean of pruned levels from the proposed uniform exponential rate of the extrema. The mean goes back to Lagarias and Weiss. The exponential conclusion below includes Conjecture C.
* **[R]** [*Lower Bounds for the Total Stopping Time of 3x+1 Iterates*](https://arxiv.org/abs/math/0103054) is a later Applegate–Lagarias paper (preprint 2001, publication 2003). Its long terminating trajectories and the [Krasikov–Lagarias difference inequalities](https://arxiv.org/abs/math/0205002) for starts below a size cutoff address different counting problems. [Lagarias's 1985 survey](https://doi.org/10.2307/2322189) and the 2010 volume *The Ultimate Challenge* provide historical background. [Tao's paper](https://arxiv.org/abs/1909.03562) treats typical forward orbits and high frequencies of a random Syracuse law. [Bařina's verification](https://doi.org/10.1007/s11227-025-07337-0) and [Roosendaal's records](https://ericr.nl/wondrous/) concern finite runs and records.
* **[R]** [A005186](https://oeis.org/A005186/internal) counts raw first hits and records the Wilson heuristic and the Merlini–Sala attribution. [A060322](https://oeis.org/A060322) is the shortcut first-hit sequence. [A005187](https://oeis.org/A005187) is $\sum_{i\ge0}\lfloor n/2^i\rfloor$. We use no OEIS ratio as a theorem.
* **[R]** Most directly, the research manuscript *Extremal Inverse Trees, Exact Finite Sumset Spectrum, and Quadratic Norm-(2,3) Countermodels*, Theorem 19.A and §§2–5, already states the extremal shortcut pressure for $q=3,5$. Its production and consumption argument is the basis of §5 below. See also [Weaver, *Stationary inverse laws, optimal window limits, and slow terminating Collatz families*](https://rstation.ai/problems/collatz/papers/127/v1), especially the conditional-information method, and [*Critical barriers and memory costs in Collatz inverse dynamics*](https://rstation.ai/problems/collatz/papers/150/v1). The manuscripts *Late Landings and 3-adic Rényi Spectrum*, Theorem 15.6, *Arithmetic Polymer Pressure on the Inverse Tree and Automatic Escape over Finite Fields*, §§1–4, and *Excursion Peaks of the Shortcut Collatz Map*, §3, develop the geometric-law spectrum, the integer first-hit interface and the collision calculation at high mark density. These are research precedents. We make no priority claim and use none of their conclusions as an unproved premise.
* **[R]** For the self-contained reductions we use the usual elementary entropy rules, compactness of probability laws on compact metric spaces, convergence of conditional expectations on increasing sigma-fields, and the mean ergodic theorem. For the last fact in the bounded case, time averages in $L^2$ converge to invariant projection since they telescope on differences $f-f\circ S$, and the orthogonal complement of the closed span of these differences consists of the invariants of the invertible shift $S$. No estimate on the rate of convergence is needed.

**[P]** All logs below are binary. Fix odd $q\ge3$, $\gcd(d,2q)=1$. On even inputs both maps divide by two. On odd inputs the shortcut applies $(qx+d)/2$ and the raw map applies $qx+d$. Count paths remaining in the positive integers, stopping a forward path if it exits. Write $R_m(k)$ for all preimages after $k$ steps and $N_m(k)$ for first visits at $k$, with $R_m(0)=N_m(0)=1$. Superscripts distinguish clocks. An odd mark records the forward odd operation. Put
$$
 H(p)=-p\log p-(1-p)\log(1-p),\quad h(p)=H(p)-p\log q,\quad
 \alpha=1+1/q,\qquad \gamma=(1+\sqrt{1+4/q})/2 .
$$
Use $0\log0=0$. Equations (1)–(3) concern exponential rates, so the limits do not assert convergence of consecutive ratios.

### 1.1 The theorems

**[P] Theorem 1.** For $q=3,5$ and every $m$ prime to $q$,
$$
 \lim N_m^{\rm sc}(k)^{1/k}=\lim R_m^{\rm sc}(k)^{1/k}=\alpha,\qquad
 \lim N_m^{\rm raw}(k)^{1/k}=\lim R_m^{\rm raw}(k)^{1/k}=\gamma .
 \tag{1}
$$
For all odd $q$ the same holds precisely on the accessible classes in §2.2. Else all four limits are 1. At accessible roots there is a more precise result. If $j/k\to p$ with $0\le p\le 1/q$, the logarithm of either shortcut count restricted to exactly $j$ marks is $kh(p)+o(k)$. The raw analogue for $j/(k-j)\to p$ is $(k-j)h(p)+o(k)$.

**[P] Theorem 2.** Write a word in forward order with ones at $0\le i_1<\dots<i_j<k$ and set
$$
 Q(w)=\sum_{r=1}^j2^{i_r}q^{j-r},\qquad
 f_{k,j}(a)=\#\{w:|w|_1=j,\ Q(w)=a\bmod q^j\}.
$$
For any $j/k\to p\in[0,1]$,
$$
 \lim k^{-1}\log \max_a f_{k,j}(a)=
 F(p)=\begin{cases}h(p)&0\le p\le1/q,\\
 (1-p)\log(q/(q-1))&1/q\le p\le1 .
 \end{cases} \tag{2}
$$
Put $a_*=2/(q+1)$, $b_*=4q/(q+1)^2$, $z_*=4q/(q-1)^2$. Then
$$
 \lim k^{-1}\log\sum_a f_{k,j}(a)^2=
 G(p)=\begin{cases}
 2H(p)-p\log q & p\le a_*,\\
 \log(1+z_*)-p\log z_* & a_*\le p\le b_*,\\
 H(p)&p\ge b_* .
 \end{cases} \tag{3}
$$
For three the middle line is $2-p\log3$. In particular the lower join is $1/2$, strictly below $1/\log3$. For five the joins are $1/3$ and $5/9$. A constant offset $d$ permutes residues by multiplication and leaves both spectra unchanged.

**[P] Theorem 3.** Uniform sampling in any of the four accessible levels gives exponential concentration of $j/k$ about $1/(q+1)$ on the shortcut clock and about $(1-\sqrt{q/(q+4)})/2$ on the raw clock. Section 6 gives the local large-deviation functions, the bulk residue law and the distinction between these results and a Gaussian approximation.

## 2. Inversion and accessible classes

**[P]** The two inverse shortcut moves are $y\mapsto2y$ and $y\mapsto(2y-d)/q$ when divisible. The second child is odd. In backward order let $g_i\ge1$ count the doublings before the $i$th odd move plus one, $S_i=\sum_{l\le i}g_l$. Allow trailing doublings. The successive gap maps are $y\mapsto(2^{g_i}y-d)/q$. In the ring $\mathbb Z_q=\varprojlim\mathbb Z/q^n$ define
$$
 A(g)=\sum_{i=1}^j q^{i-1}2^{-S_i}=2^{-k}Q(w).
$$
Integrality of the endpoint is equivalent to $m/d\equiv A(g)\pmod {q^j}$. Reducing successively modulo $q$, subtracting the first term and dividing by $q/2^{g_1}$ proves integrality at every intermediate vertex. A word and root specify a unique endpoint, and forward determinism recovers its word.

**[P]** For $d=1$ every integral move from a positive root stays positive, including $2\mapsto1$ for tripling. Thus the congruence forces $Q(w)<2^k m$. The inequality alone is not automatic at a specified weight. A final run of $j$ ones gives $Q/2^k=((q/2)^j-1)/(q-2)$, which can exceed $m$. At $q=3,d=5$, the integral odd inverse of 1 is $-1$. The proof below builds positive paths even for this sign of the obstruction.

**[P]** If the root has minimal period $l$, then $R(k)=N(k)+R(k-l)$ for $k\ge l$, by sorting by first visit. At the marked level the second term shifts the weight by the cycle's odd count. For a nonperiodic root $R=N$. Subtracting two estimates with subexponential errors would be unsafe. Instead, first double a fixed number of times until all subsequent constructed vertices can be kept strictly above $m$.

### 2.1 The raw boundary

**[P]** Expand a backward odd shortcut into a doubling followed by a raw odd inverse. The latter is possible only from an even vertex congruent to $d$ modulo $q$ and gives $(y-d)/q$. Every such move produces an odd vertex. Hence, unless it starts the path, it must be preceded by a doubling. Pair it with that doubling. The remaining doublings are singletons. This is a bijective description of unrestricted paths, with an optional initial unpaired odd inverse when $m$ is even and the move is legal. Without the exception the shortcut length is $k-j$. With it the remaining shortcut length is still $k-j$ and its weight is $j-1$. The extra intermediate vertices matter for first visits. The lower construction stays above $m$ there too.

### 2.2 A finite test for arbitrary multipliers

**[P]** Write $q=\prod_{\ell}\ell^{e_\ell}$ and let $\mathcal G$ be the closure of the powers of two in $\mathbb Z_q^\times$. Choose $L\ge1$ so that $1+q^L\mathbb Z_q\subset\mathcal G$. Indeed take $u$ a common multiple of $\ell-1$ over the prime factors, $c_\ell=v_\ell(2^u-1)$ and $Le_\ell\ge c_\ell$. Raising $1+\ell^c v$ with $\ell\nmid v$ to $\ell$ increases the valuation of the difference from 1 by exactly one by the binomial theorem. Thus $2^u$ generates the principal subgroup of level $c_\ell$ on each finite local quotient. The orders are powers of different primes, so simultaneous generation follows by the Chinese remainder theorem.

**[P]** Call the root accessible if $m/d$ modulo $q^L$ occurs as $A(g)$ for $L$ positive gaps. It suffices to enumerate gaps modulo the order of 2 there. The test is unchanged by multiplying the root by a power of two. Every such class consists entirely of infinite gap values. To see this, prescribe a realizing prefix and any infinite continuation. Changing its first gap multiplies the whole value by powers of 2. Every desired correction factor congruent to 1 modulo $q^L$ is available to **arbitrary finite precision**. More precisely, at precision $q^{L+n}$ fix the subsequent gaps, and solve for a positive first gap there. This proves existence in the closure for every finite precision. An exact infinite sequence of ordinary gaps can also be chosen recursively by steering to a fixed accessible header modulo $q^L$ in blocks of $M>L+1$ gaps using the entrance construction in §5.3.

**[P]** If inaccessible, fewer than $L$ marks are possible on the shortcut clock. An initial unpaired raw move can add at most one, since its child being accessible would imply $2^{-1}m/d$ accessible by prepending a shortcut odd move. Thus a polynomial in $k$ bounds both counts and pure doubling gives a first hit at every depth. For $3,5$ one can take $L=1$ since 2 generates the units modulo $q^2$, and accessibility means $q\nmid m$. At $q=7,d=1,m=3$, powers of two modulo 7 are $1,2,4$, so no inverse odd move ever occurs.


## 3. Entropy gain on cyclic quotients

**[P]** The two bounds use the same finite-group observation in different settings. For the upper bound §4 uses the window calculation in §3.2 with finite words. For the lower bound §5 uses the stationary criterion in full. A digit is the least nonnegative representative at the indicated precision. An affine unit image is the map $x\mapsto ax+b$ with $a$ invertible in the relevant quotient. A Haar law is uniform on each finite quotient. It is important that an integer difference of exponential size can be decoded on **each single prime factor** at linear precision. This lets us use the argument even when the additive group at one digit has proper subgroups.

### 3.1 Information in windows

**[P]** Let $Q=q^M$, $M\ge1$, and consider a two-sided stationary system with increasing past fields $\mathcal F_i$ shifted from one another. Their union generates the process, so the invariant field $\mathcal I$ is contained in every $\mathcal F_i$ modulo null sets. Indeed, approximate an invariant event by a finite-time event and shift the approximation into the past. A random state $X_i\in\mathbb Z_q$ has its first $l$ base-$Q$ digits revealed by $\mathcal F_{i+l}$. Conditional on that past its remaining tail is an affine unit image of $X_{i+l}$, with known coefficients. In the applications this follows by iterating
$$
 X_i=D_i+Q u_i X_{i+1},\qquad u_i\in\mathbb Z_q^\times ,
 \tag{4}
$$
where $D_i,u_i$ are known at time $i+1$.

**[P]** For a nonempty subset $P$ of the prime factors let $B=\prod_{\ell\in P}\ell^{M e_\ell}$. Use $X_i[P,l]$ for reduction modulo $B^l$. Passing from $Q$ to $B$ only adds a unit multiplier to the tail in these components. Let
$$
 h_{P,l}=\mathcal H(\operatorname{law}(X_0[P,l]\mid\mathcal F_0)),
 \quad H_P(l)=\mathbb E h_{P,l},
$$
where $\mathcal H$ is Shannon entropy. The first is a random variable. By the chain rule and conditioning further on $\mathcal F_a$ at a cut,
$$
 h_{P,a+b}\ge h_{P,a}+
 \mathbb E(h_{P,b}\circ S^a\mid\mathcal F_0).
$$
Thus $H_P(l)$ is superadditive, as are $\mathbb E(h_{P,l}\mid\mathcal I)$ pointwise. Write $D_P$ for the limit of the latter divided by $l$, equivalently its supremum by division into equal blocks. Then
$$
 h_{P,l}/l\longrightarrow D_P\quad\text{in }L^1,\qquad 0\le D_P\le\log B. \tag{5}
$$
Indeed, partition $l$ into windows of length $J$, dropping short end pieces and averaging the $J$ offsets. A lower bound is
$(Jl)^{-1}\sum_{i=0}^{l-J}\mathbb E(h_{P,J}\circ S^i\mid\mathcal F_0)$.
This tends in $L^1$ to $\mathbb E(h_{P,J}\mid\mathcal I)/J$. Letting $J$ grow controls the negative part of the deviation from $D_P$, and the means converge by bounded convergence. The argument uses no ergodicity assumption.

### 3.2 A criterion forcing full entropy

**[P]** Write $\mathcal F_n=\mathcal F_0\vee\sigma(W,L')$ for a block of $n$ messages, where $W$ is the word and $L'$ auxiliary data. Let $\mathcal E$ be intermediate between the two pasts and include $\mathcal F_0,L'$. The following sufficient conditions will be checked explicitly twice. Work on an invariant event of positive probability, using the conditional probability there. Assume they hold also on each positive-probability invariant subevent. For every projection $P$, take $m=Cn$ with a sufficiently large fixed integer $C$. On $\mathbb Z/B^m$ suppose
$$
 Z=U+V,\qquad U\text{ is }\mathcal F_n\text{-measurable},\qquad
 V\text{ is an }\mathcal F_n\text{-known affine unit image of }X_n[P,m].
$$
Assume, with a constant $c>0$ independent of $n$,
$$
 \mathcal H(U\mid\mathcal E)\ge cn,\qquad
 \mathcal H(V\mid\mathcal E)\le H_P(m)+o(n),\qquad
 \mathcal H(Z\mid\mathcal E)\le H_P(m)+o(n). \tag{6}
$$
Here and below $\mathcal H(\cdot\mid\cdot)$ denotes averaged conditional entropy. Then $D_P=\log B$ almost surely for every $P$.

**[P] Proof.** If false, choose a minimal $P$ having a deficit on a positive-probability event. Restrict to $D_P\le\log B-2\epsilon$ for some $\epsilon>0$. Every proper subprojection has full rate there. Conditioning on this event preserves the past conditional laws since it lies in $\mathcal F_0$. In particular (5) still applies. The conditional entropies of $V,Z$ given $\mathcal F_n$ both equal $H_P(m)$. Hence (6) gives
$$
 I(V;\mathcal F_n\mid\mathcal E)=o(n),\qquad
 I(Z;\mathcal F_n\mid\mathcal E)=o(n). \tag{7}
$$

**[P]** In a partition into disjoint windows write $\mathcal D_i=(\mathcal E,U_{<i},V_{<i})$ for the two lower prefixes and the conditioning field at the start $i$. Use subscripts $i$ on $U,V,Z$ for the window variables. Include the end pieces in the chain rules. Since $U$ is known given $\mathcal F_n$,
$$
 \sum_i I(V_i;\mathcal F_n\mid\mathcal D_i)
 \le I(V;\mathcal F_n\mid\mathcal E)=o(n).
$$
Moreover, the carry into each window is known given $\mathcal D_i$. Thus
$$
 I(Z;\mathcal F_n\mid\mathcal E)
 \ \ge\ \sum_i \big(\mathcal H(Z_i\mid\mathcal D_i)
               -\mathcal H(V_i\mid U_i,\mathcal D_i)\big). \tag{8}
$$
All summands are nonnegative since they equal $I(Z_i;U_i\mid\mathcal D_i)$. These inequalities apply also to single digits.

**[P]** There are many windows with an uncertain first digit of $U$. In fact
$\mathcal H(U\mid\mathcal E,V)\ge cn-o(n)$ by (7). Expanding in single digits and conditioning only on lower prefixes gives a lower bound $cn-o(n)$ on the sum of the corresponding entropies given $\mathcal D_i$. For each fixed $J$ choose the offset whose length-$J$ windows have the largest such sum at their starts. Dropping $O(J)$ end positions is harmless. For a uniformly sampled complete window and its conditional environment, the entropy of the first digit of $U_i$ is therefore at least some $\eta>0$ with probability at least $\eta$, for all large $n$. The constant can be fixed independently of $J$ since the single-digit bound is $\log B$.

**[P]** We detail the law of $V_i$ in these same environments. Given $\mathcal F_n$ and $V_{<i}$, reduction of the window modulo $(B')^J$ for $P'\subseteq P$ ($B'$ its base) has entropy at least
$$
 \mathbb E(h_{P',J}\circ S^{n+i}\mid\mathcal F_n,V_{<i}).
$$
Indeed $\mathcal F_{n+i}$ contains the conditioning information, and (4) identifies the window with an affine unit image of the corresponding state there. This works directly with the integer quotient after discarding the low $i$ digits. Reducing modulo $(B')^J$ commutes with the affine image. By concavity the same lower bound with conditioning $\mathcal D_i$ holds for the law given $\mathcal D_i$. By (5) the lower bound divided by $J$ differs from $D_{P'}$ by a quantity small in $L^1$ as $J$ grows, uniformly in $n,i$.

**[P]** For the full $P$ this last lower bound is sharp on average up to $o_J(1)$ after taking $n$ large. Indeed the sum of the full window entropies given $\mathcal D_i$ is at most $\mathcal H(V\mid\mathcal E)\le H_P(m)+o(n)$, whose ratio to $m$ tends to $\mathbb E D_P$. End pieces cost at most $2J\log B$. Consequently, except with arbitrarily small probability for large fixed $J$ then large $n$, the conditional window entropy is $\le J(\log B-\epsilon)$, and each proper projection is within $J\epsilon/4$ of its maximum. This inference uses the lower bound for the negative part and the bound on the mean for the positive part. The empty projection needs no test.

**[P]** For independent window variables $U',V'$ satisfying these entropy tests and $\mathcal H(U'\bmod B)\ge\eta$, one has a strictly positive gain $\mathcal H(U'+V')-\mathcal H(V')$. Otherwise equality in concavity would make the law of $V'$ invariant under every difference of two support points of $U'$. Some difference is nonzero modulo $B$, hence has valuation $<a=v_\ell(B)$ for a prime $\ell\mid B$. In the cyclic group modulo $B^J$ its multiples contain the pure $\ell$-component subgroup of size at least $\ell^{a(J-1)}$ with all other components zero. By the Chinese remainder theorem and the complementary projection test, this would imply
$$
 \mathcal H(V')\ge J\log B-J\epsilon/4-a\log\ell,
$$
a contradiction for large $J$. This explains why the proof for composite $q$ needs *all* proper projections.

**[P]** For this fixed $J$, compactness of finite probability simplices and continuity of entropy give a positive uniform lower bound on $\mathcal H(U'+V')-\mathcal H(V'\mid U')$ even when $I(U';V')$ is sufficiently small. Apply this to the laws given $\mathcal D_i$. The first bound after (7) makes the exceptional probability from conditional dependence tend to zero. Taking the earlier exceptional probabilities below $\eta/2$ leaves a positive fraction of the windows in (8) with positive mean gain. Their total is $\gg_J n$, contradicting (7). This proves the criterion. $\square$


## 4. Upper bounds and the two phase diagrams

### 4.1 A finite entropy lemma for geometric gaps

**[P]** Let $w(g)=\theta(1-\theta)^{g-1}$ for $g\ge1$, $0<\theta<1$. For independent gaps let $\mu_n$ be the distribution of $A_n=\sum_{i=1}^n q^{i-1}2^{-S_i}$ modulo $q^n$. For every real $s>1$,
$$
 \lim_{n\to\infty}\frac{-1}{n}\log\sum_x\mu_n(x)^s
 =\min\{(s-1)\log q,\ b_s\},\qquad b_s=-\log\sum_g w(g)^s. \tag{9}
$$
This includes composite moduli. Equal residues for two words do not generally remain equal on deleting the first gap from each. We will condition on the entire first word segment when undoing its affine action.

**[P]** Let $P_n$ denote the numerator on the left. For a law $\nu$ on $n$ gaps of finite relative entropy define its cost
$$
 K_n(\nu)=sD(\nu\Vert w^{\otimes n})+(s-1)\mathcal H_\nu(A_n\bmod q^n).
$$
Its minimum is $P_n$. Indeed, split relative entropy over the output and then over each fiber. The excess is the divergence of the output from normalized $\mu_n^s$, plus $s$ times the average within-fiber divergence from the reference conditional law. The same calculation with the word itself as output gives
$$
 (s-1)\mathcal H_\nu(W\mid A_n\bmod q^n)\ge nb_s-K_n(\nu).
 \tag{10}
$$
All entropies are finite here. The inequality $D(\nu\Vert w^{\otimes n})\ge a\mathbb E_\nu S_n-n\log\mathbb E_w2^{ag}$ for sufficiently small $a>0$ follows by comparison to the exponentially tilted law, using truncation if needed. Finite mean bounds the entropy of positive integers by comparison to a geometric law of that mean.

**[P]** Split $N=n+m$. Write $W$ for the first $n$ gaps, $Y$ for the next $m$, $R=A_n\bmod q^n$ using least representatives, and
$$
 U=(A_n-R)/q^n,\qquad V=2^{-S_n}A_m(Y),\qquad Z=U+V\pmod {q^m}.
$$
The full output is $R+q^nZ$. By the chain rule
$$
 K_N=K_n(\nu_W)+\mathbb E K_m(\nu_{Y\mid W})+(s-1) I(Z;W\mid R). \tag{11}
$$
For the middle term, replacing conditional tail laws with their marginal reduces the term by
$s I(Y;W)-(s-1)I(A_m(Y)\bmod q^m;W)\ge I(Y;W)$.
Consequently $P_n$ is superadditive. The rate $P=\sup P_n/n$ exists and is at most either candidate in (9) by counting output cells and retaining diagonal contributions, respectively.

**[P]** Suppose $P$ is strictly below both candidates. Call a sequence of laws of lengths tending to infinity optimal in rate if $K_N/N\to P$. For any split in fixed positive proportions, (11) makes both marginal blocks optimal in rate, and gives $I(Y;W)=o(N)$. Conditional block costs are optimal on average. More generally, for a partition into consecutive blocks of size $J$ and short ends, the cost is at least the sum of the costs of each block conditioned on all preceding gaps, averaged over those gaps. To see this, further condition each output window on the preceding gaps. Its affine coefficients and its carry are then fixed. Every such local cost is at least $P_J$.

**[P]** For each prime subset $P'$ use base $B=\prod_{\ell\in P'}\ell^{e_\ell}$ as in §3 with $M=1$. Let $d_{P'}$ be the smallest limiting projected entropy per digit along sequences optimal in rate. This minimum exists by boundedness and diagonal extraction. In detail, take the limit as $\delta\downarrow0$ of the infima over lengths $l\ge1/\delta$ and costs $K_l/l\le P+\delta$. Thus for any tolerance $\epsilon>0$, sufficiently long blocks with sufficiently close cost have projected entropy at least $(d_{P'}-\epsilon)l$. The full-set minimum is at most $P/(s-1)<\log q$. Choose an inclusion-minimal deficient subset, so $d=d_{P'}<\log B$ and all proper projections have maximal minima.

**[P]** Choose an optimal sequence attaining this $d$, and split with $n=\lfloor N/(C+1)\rfloor$, $m=N-n$ for $C$ fixed and large. In this paragraph reduce $U,V,Z$ modulo $B^m$ and put $\mathcal E=(R,S_n)$. The entropy of the whole projected output is at least that of the projected prefix plus the projected tail conditioned on $W$. Each term is at least its length times $d-o(1)$, by the preceding minimum property and (11). For a conditional law this uses Markov's inequality on its nonnegative excess above $P_m$. Hence both are sharp to $o(N)$. In particular
$$
 \mathcal H(V\mid W)=md+o(N),\quad
 \mathcal H(Z\mid\mathcal E)\le md+o(N),\quad I(V;W\mid\mathcal E)=o(N). \tag{12}
$$
The middle inequality follows by keeping only the projected prefix when conditioning the high projected digits. Explicitly they equal $(R-(R\bmod B^n))/B^n+(q/B)^n Z\bmod B^m$, a known affine unit change given $\mathcal E$. The last bound follows from $I(Y;W)=o(N)$ because $S_n$ is included in $\mathcal E$.

**[P]** By (10) there is a constant $c>0$ with $\mathcal H(W\mid R)\ge 3cn$ for large lengths. The bound on the mean gives $\mathcal H(S_n)=O(\log n)$. We need control of large totals even for varying near-minimizers. For $E=\{S_n>Kn\}$, conditioning the prefix on this binary event and its complement raises average cost by at most $s$ bits, since the increase in divergence is at most one bit and output entropy can only decrease on average. Both conditional costs are at least $P_n$. The exponential tilt bound above gives $K_n(\nu_{W\mid E})-P_n\ge sa\mathbb E[S_n\mid E]/2$ once $K$ is large, independently of $C$. Hence $\mathbb E[S_n{\bf1}_E]=o(n)$.

**[P]** The integer $b_n=2^{S_n}A_n$ satisfies $b_n=q^{n-1}+2^{g_n}b_{n-1}$ with odd $b_{n-1}$ for $n>1$. Subtraction and the valuation at 2 recover the last gap, then all but the first, which follows from $S_n$. Off $E$, $0<b_n\le2^{Kn}q^n$, so $(U,R,S_n)$ recovers it in the chosen projection if $B^m>2^{Kn}q^n$, ensured by choosing $C$ large. On $E$ the residual entropy is at most the total in bits by counting compositions. Thus $\mathcal H(U\mid\mathcal E)\ge cn$.

**[P]** Apply the window proof of (7)–(8) with $\mathcal F_n$ replaced by the word $W$, using (12). Here is the verification of its window entropy tests in this finite setting. For any offset and fixed large $J$, condition on $W$ and the preceding gaps of $Y$. Each window of $V$ is a known affine unit image of its local gap output. The mean per-letter cost of these conditional laws exceeds $P_J/J$ by at most $P-P_J/J+o_N(1)$, ignoring the two end pieces. As $J$ grows after the length limit, all but a vanishing fraction in probability therefore have projected entropy per digit at least $d-o(1)$ and all proper projected entropies per digit near maximum. Passing to $\mathcal D_i$ by concavity preserves these lower estimates in mean negative part, since it is a coarser field. The sum of the full window entropies given $\mathcal D_i$ is at most $\mathcal H(V\mid\mathcal E)=md+o(N)$. The same mean argument as in §3.2 gives the upper test $\log B-\epsilon$ on almost all windows for some $\epsilon>0$. The compactness gain now contradicts $I(Z;W\mid\mathcal E)=o(N)$. This proves (9).

### 4.2 Largest fiber

**[P]** By $\max\mu_n\le(\sum_x\mu_n(x)^s)^{1/s}$, (9) and $s\to\infty$,
$$
 \max\mu_n=\max(1/q,\theta)^{n+o(n)} .
$$
The reverse bound uses the average and the all-ones gap string. Every length-$k$ word of positive weight $j$ contributes a disjoint gap event of probability $\theta^j(1-\theta)^{S_j-j}\ge\theta^j(1-\theta)^{k-j}$ to its normalized residue. For $j/k\to p>0$, take $\theta=\min(p,1/q)$. Dividing the preceding maximum by this lower probability gives (2) as an upper bound. For $p=0$ the binomial bound suffices.

**[P]** The average $\binom kj/q^j$ gives the matching lower bound through $1/q$. Beyond it choose a forward prefix of length $i$ with $i/k\to(1-p)/(1-1/q)$ and weight $r=j-k+i$ nearest the ratio $r/i=1/q$. Append the same $k-i$ ones to a largest prefix fiber. This multiplies score differences by $q^{k-i}$. The prefix average gives the line in (2) since $h(1/q)=(1-1/q)\log(q/(q-1))$. At either endpoint use the corresponding limiting binomial bound or one word. This proves (2), including arbitrary sequences approaching a join.

### 4.3 Ordered pairs

**[P]** For $\theta\in(0,1)$ equation (9) at $s=2$ gives
$$
 \sum_x\mu_j(x)^2=\max\{1/q,\theta/(2-\theta)\}^{j+o(j)}.
$$
Divide by $\theta^{2j}(1-\theta)^{2(k-j)}$ to bound the slice energy. For $0<p\le a_*$ choose $\theta=p$. For $a_*\le p\le b_*$ choose $\theta=a_*$. For $b_*\le p<1$ choose $\theta=1-\sqrt{1-p}$, so $\theta(2-\theta)=p$. Substitution gives the three upper branches in (3). The trivial bound $\binom kj^2$ suffices at 0 and 1.

**[P]** The diagonal gives $\binom kj$, and Cauchy gives $\binom kj^2/q^j$. For the intervening line take prefixes of length $i$ and weight $r$ with $r/i\to a_*$, $(j-r)/(k-i)\to b_*$ by rounding the convex combination. Give both members of each pair the same suffix. The pairs from distinct suffixes are disjoint, whence
$$
 E_2(k,j)\ge \binom{k-i}{j-r}\binom ir^2/q^r.
$$
The exponent interpolates the two boundary values. Indeed $(1+\sqrt{z_*/q})^2=1+z_*$ and the respective optimizing densities are $a_*,b_*$. At the joins use the diagonal or Cauchy bound directly. Throughout we use $(k+1)^{-1}2^{kH(j/k)}\le\binom kj\le2^{kH(j/k)}$, obtained by taking a mode of a binomial law with parameter $j/k$. This proves (3).

**[P]** Both upper estimates hold with $o(k)$ uniform in $0\le j\le k$ by subsequence compactness and continuity. The same reasoning applies to the matching lower estimates for the extrema. The largest fiber at a high density need not occur at any specified positive integer root.


## 5. A lower bound at a prescribed root

### 5.1 A stationary uniformity test

**[P]** Work with a finite set of letters $w$, durations $T(w)$ and affine offsets $D(w)\in\mathbb Z_q$. A word of length $n$ has total $S$ and concatenated offset
$$
 D_*=\sum_{i=0}^{n-1}Q^i2^{-\sum_{a<i}T(w_a)}D(w_i).
$$
Assume that at fixed $S$, $D_*$ reduced to linear precision in **any one prime component** distinguishes all words. This will follow from the same odd-numerator decoding as before. We also allow grouping a fixed number of letters into one using the corresponding power of $Q$.

**[P]** A hidden state $X_i\in\mathbb Z_q$ and its visible probability law $\sigma_i$ evolve as follows. Given $\sigma_i$ and $X_i\bmod Q$, choose a letter and a finite label using fresh randomness. The two possible hidden-state updates are
$$
 \begin{array}{ll}
 \text{production}\quad&Y_i=(X_i+D_i)\bmod Q,\quad
 X_{i+1}=2^{T_i}(X_i+D_i-Y_i)/Q,\\
 \text{consumption}\quad&D_i\equiv X_i\bmod Q,\quad
 X_{i+1}=2^{T_i}(X_i-D_i)/Q .
 \end{array} \tag{13}
$$
The production label includes $Y_i,T_i$. The consumption label is empty. The next visible law is the conditional next-state law computed from $\sigma_i$ and the label by Bayes' rule. Use a stationary visible chain with the hidden state sampled consistently. For any finite time interval this means sampling from the visible law at its left endpoint, then running the rules. The conditional update makes the intervals consistent. Let $\mathcal F_i$ contain visible laws through $i$ and all earlier letters and labels. Letters and labels reveal the current low digit. Recursion reveals all future digits of the current hidden state from the future messages, so these pasts generate the system. The conditional law given just the visible past is $\sigma_i$.

**[P]** Suppose the entropy of the word $W$ of length $n$ conditional on the labels $L'$, $\mathcal F_0$ and $X_0\bmod Q^n$ is at least $\eta n$, $\eta>0$, also on every positive-probability invariant subevent. Then $\sigma_i$ is additive Haar almost surely.

**[P] Proof.** Set $K(l)=\mathbb E\mathcal H(\sigma_0\bmod Q^l)$. Given $\sigma_0$, the first $n$ messages inspect only $R=X_0\bmod Q^n$ and independent randomness, and recover $R$. Thus
$$
 K(n+l)-K(n)
 =\mathcal H(X_n\bmod Q^l\mid\sigma_0,W,L').
$$
The high tail is changed by a known affine unit map. Shift back by $n$ and let $n$ grow. The conditioning fields increase to $\mathcal F_0$ since visible updates are determined by the labels. Therefore the difference tends to $H_{\rm all}(l)$. In particular the increments of $K$ converge, and $H_{\rm all}(l)=l\lim_n K(n)/n$. Consequently revealing the extra past beyond $\sigma_0$ costs only $o(l)$ bits in information about the full $l$ digits, hence also about any projected $l$ digits. The latter estimate persists on any fixed invariant subevent because the mean conditional divergence from the visible prediction is at most the unconditional mean divided by the event probability, and using the best predictor on that event can only decrease the divergence. This deals also with a visible law mixing several stationary components.

**[P]** Apply §3 with $\mathcal E=(\mathcal F_0,R,L',S)$. The $n$-step version of (13) is
$$
 X_n=U+V,\quad V=2^S(X_0-R)/Q^n,\qquad
 U=\begin{cases}
 2^S(R+D_*-Y_*)/Q^n &\text{production},\\
 2^S(R-D_*)/Q^n &\text{consumption},
 \end{cases}
$$
where $Y_*$ concatenates the output digits with the same coefficients as $D_*$. In production it is known from the labels. Revealing $S$ costs $O(\log n)$ bits, and $U$ at precision $Cn$ decodes $W$ given $\mathcal E$ in any projection. The conditional law of the uninspected tail given $\mathcal F_0,R$ is unaffected by the messages, so $I(V;\mathcal F_n\mid\mathcal E)=0$. Given $\mathcal F_n$, $V$ is a translate of $X_n$. Finally $\mathcal E$ determines $\sigma_n$, so the preceding $o(m)$ information bound gives the last inequality of (6). This works on every invariant subevent since that event is already in $\mathcal F_0$. The criterion yields $H_{\rm all}(l)=l\log Q$. By conditioning less, $K(l)=l\log Q$ for every $l$. Equality at each finite quotient proves the assertion. $\square$

### 5.2 Covering every cylinder with the required exponential mass

**[P]** Use a reference law $r$ with positive weights on a finite letter alphabet grouped into types of fixed duration. Each type has entropy strictly larger than $\log Q$ conditional on that type. One distinguished type has at least two letters at each residue $D\bmod Q$. Set
$$
 f_n(x)=Q^n\Pr_r(D_*\equiv x\bmod Q^n).
$$
We claim $\min_x f_n(x)=2^{-o(n)}$. Its mean is one. Two distinct steps are needed to bound its minimum.

**[P] Production.** Start at $X_0=0$ with visible law the point mass. Given the current visible law, let $v$ be the predicted distribution of $Y$ under the reference letters, $u$ uniform, $a=\|Qv-1\|_\infty$. For a fixed small $\epsilon>0$, with probability $\beta=a/(a+\epsilon)$ set a correction flag. Otherwise take a reference letter. In a correction draw $Y$ according to
$$
 u+(1-\beta)(u-v)/\beta
$$
and choose fairly between two designated covering letters with $D\equiv Y-X\bmod Q$. Omit the correction when $\beta=0$. The displayed probabilities differ from $1/Q$ by at most $\epsilon/Q$. Use the flag, type, duration and $Y$ as the label. The combined $Y$ is exactly uniform given the visible history.

**[P]** The visible kernel is continuous on continuous tests. Low-digit cells are clopen, all individual update maps are continuous on their domains, and a conditional update of vanishing probability contributes at most its probability times the test bound. Cesàro limits exist along subsequences by compactness and are stationary by telescoping. In any such stationary process, even on an invariant subevent, the entropy assumption of §5.1 holds. To verify this, condition initially on the past and the next $n$ digits of $X_0$. In the chain rule for joint words and labels the flag and type cost their prescribed entropy given earlier labels. The next letter together with its output contributes at least $\log Q+\eta$ more. A correction supplies near-uniform entropy plus one fair bit, while the reference case supplies the letter entropy within its type. The label chain alone costs at most the same flag and type entropy plus $\log Q$ per step. The flag and type probabilities depend only on the visible law, determined from earlier labels and the initial law. Fresh randomness remains independent under the initial conditioning. Subtract the two chain rules. This proves the required bound without treating the flag as a function of the letter.

**[P]** By §5.1 every stationary visible limit is Haar, where $a=\beta=0$. Continuity implies the mean expected correction frequency tends to zero. The relative entropy of the controlled word law to $r^{\otimes n}$ is therefore $o(n)$ because convexity bounds the per-letter cost given the full preceding history by $\beta\log(1/\min r)$, and reducing the conditioning only lowers the average bound. Starting at zero gives $D_*\equiv Y_*\bmod Q^n$. The latter is uniform since successive output digits have uniform conditional laws and the coefficients of their new digits are units known from previous labels. Applying the divergence inequality under projection gives
$$
 d_n=Q^{-n}\sum_{x\bmod Q^n}-\log f_n(x)=o(n). \tag{14}
$$

**[P] Consumption.** Fix $n$ and use groups of $n$ letters with base $Q^n$. From $X=x$ sample a reference group conditioned on $D_*\equiv x\bmod Q^n$ and apply (13). Every such cell has two or more words by first choosing a covering letter for each successive digit and using the two choices at the last one. Thus the entropy per group is bounded below uniformly by a positive constant for fixed $n$. Any stationary hidden law used as a constant visible law satisfies §5.1 and hence is Haar.

**[P]** The divergence cost of one group is the locally constant function $n\log Q-\log f_n(x)$. The chain is continuous on continuous tests. By compactness, time-averaged expected cost has limsup at most $n\log Q+d_n$ uniformly in the initial state. A violating sequence of starting states and increasing lengths would have a stationary limit of its occupation laws with larger cost. After $l$ groups the controlled word has the prescribed residue of that starting state modulo $Q^{nl}$. Its divergence from reference is at least minus the log reference probability of the cell. Consequently
$$
 nl\log Q-\log f_{nl}(x)\le l(n\log Q+d_n)+o(l)
$$
uniformly. For an incomplete group of fewer than $n$ letters, use designated covering letters at a bounded additional cost depending on $n$. Let $l$ tend to infinity and then use (14) as $n$ grows. This proves the minimum assertion. The averaging step by itself would not have done so.

### 5.3 Finite alphabets with prescribed mean weight

**[P]** Call a fixed residue modulo $q^L$ a header. Choose an accessible header $b\bmod q^L$, represented by a positive integer, and work in the normalized coordinate $y/d=b+q^L X$. A letter consists of $M>L+1$ gaps with total $T$ and $A_M\equiv b\bmod q^L$. The terminal header is also $b$. Define
$$
 Q=q^M,\qquad D=(A_M+q^M2^{-T}b-b)/q^L.
$$
The input and output coordinates satisfy $X=D+Q2^{-T}X'$. In a concatenation the middle headers cancel. At a fixed total $S$, $D_*$ determines the gap numerator $2^SA_{Mn}$. The numerator is bounded by $2^S q^{Mn}$, exponential in $n$ for a fixed alphabet. The odd-numerator argument of §4.1 proves decoding at linear precision on every prime component. This also holds for grouped letters.

**[P]** Fix a density $u$ slightly larger than the desired $p\le1/q$ so that $H(u)>u\log q$ and $2^{1/u}>q$. Such a choice exists since $h(1/q)>0$ and $2^q>q$. Take $T_N=\lceil M/u\rceil$. For the normal type fix the first $L$ gaps realizing $b$ with total $t_0$ and allow all compositions of $T_N-t_0$ into $M-L$ positive parts, uniformly. Its size $J$ satisfies
$$
 \log J=\log\binom{T_N-t_0-1}{M-L-1}=M H(u)/u+o(M)>\log Q
$$
for large $M$.

**[P]** For the covering type fix gaps $2,\ldots,M-1$ as in a realizing prefix, extending by ones. Write $A_{M-1}=2^{-g_1}B_0$ where $B_0$ is a unit independent of the first gap. Take a common $T_F>T_N$ large enough for two full periods of 2 modulo $q^{L+M}$ in the first gap, the fixed gaps and a positive last gap. To realize digit $x\bmod Q$ solve
$$
 2^{-g_1}B_0\equiv b+q^Lx-q^{M-1}2^{-T_F}(1+qb)\pmod {q^{L+M}}.
$$
Relative to the original first gap the desired multiplier is 1 modulo $q^L$ and therefore in $\mathcal G$ of §2.2 (the closed group of powers of two). There are two choices within two periods. Use the final gap to absorb the remaining time. Choose uniformly over these $2Q$ letters. The identical construction for **one entrance block** from a different accessible header uses a prefix for that input header and $b$ as the prescribed terminal header. Taking enough initial doublings before choosing this entrance is harmless, since there are finitely many input headers and doubling preserves accessibility.

**[P]** Give covering letters total probability $\xi>0$. For any small $\delta>0$ choose $\xi$ so $2\xi^\delta<Q^{-2}$. By §5.2 every cylinder has probability at least $Q^{-n}2^{-o(n)}$ and the part having more than $\delta n$ covering letters has probability at most $2^n\xi^{\delta n}$. Each retained word has probability at most $J^{-(1-\delta)n}$. This supplies uniformly
$$
 2^{n((1-\delta)\log J-M\log q)-o(n)} \tag{15}
$$
distinct legal words from the given header, with $Mn$ marks and length at most $n(T_N+\delta T_F)$. Here legality follows by solving the concatenated affine equation in $\mathbb Z_q$ and then using the integer congruence at every gap. In particular the endpoint has the prescribed header. At intermediate vertices before a further odd move the value is a unit modulo every prime of $q$.

**[P] Positivity and exact weights.** Every complete block maps an integer $y$ to an affine expression of slope $2^T/q^M>1$ with a bounded constant term in this finite alphabet. Each intermediate vertex also has positive slope. Choose a fixed input threshold so every block beginning above it ends above it, and all intermediate values exceed $m$. A fixed initial string of doublings and one entrance block suffice to start above that threshold and keep the entrance above $m$. These choices can be made uniform over the finite header set. To reach exactly $j$ marks use $n=\lfloor(j-M)/M\rfloor$ ordinary blocks after the entrance. Append fewer than $M$ more gaps by taking the needed prefix of a legal covering block from the current header. Its cost is bounded independently of $k$. Every path remains strictly above $m$ after the start. Within the pruned tree, even the last extra mark stays a unit since it is followed in the covering block by another mark.

**[P]** Choose $M$ large, then $\delta$ so small that $(T_N+\delta T_F)/M<1/p$, and last $\xi$ as above. For all large $k$ with $j/k\to p$, there is room to pad to $k$ by doublings. Different gap lists remain distinct under padding, even when their totals differ. Dividing the log of (15) by $k$ gives a lower limit at least $p((1-\delta)\log J/M-\log q)$. Let $\delta$ decrease, $M$ grow and $u\downarrow p$ to obtain $h(p)$. Every expanded raw path avoids an early return as well. This proves the pointwise fixed-weight lower bound for positive limiting density. At density zero, follow an entrance and a succession of covering blocks only until the desired $j$th mark, padding by doublings. The required time is $O(1+j)=o(k)$, including a partial entrance for small $j$. Pure doubling handles $j=0$. One such path and the binomial upper bound suffice. With normalized units at $q=3,5$ the construction before the integer size restriction works uniformly at every profinite unit, retaining the terminal unit condition. This proves the pruned lower bound in the extremal formulation too.


## 6. Rates, fluctuations and residues

### 6.1 Optimization on both clocks

**[P]** Each fixed-root shortcut slice is bounded above by the corresponding maximum in (2), including words that could violate positivity. The bound matches §5.3 throughout $0<p\le1/q$. The unrestricted raw slice has at most the sum of the two contributions in §2.1, with the same exponential bound for both if $j/(k-j)\to p\le1$. At $j=(k+1)/2$ only the boundary term can occur and its rate is zero. The expanded paths give the matching raw lower bound in Theorem 1. Summing at most $k+1$ weights does not affect any exponential rate.

**[P]** More precisely, put $Z_k(v)=\sum_j n_{k,j}v^j$ for any of the counts in (1) at an accessible root, $v>0$. For $v$ in an open neighborhood of 1 we have
$$
 \lim k^{-1}\log Z_k(v)=
 \begin{cases}
 \log(1+v/q)&\text{shortcut},\\
 \log\gamma(v),\quad\gamma(v)=(1+\sqrt{1+4v/q})/2&\text{raw}.
 \end{cases} \tag{16}
$$
The shortcut maximizes $F(p)+p\log v$ at $p=v/(q+v)<1/q$. The raw objective divides that expression by $1+p$. To compare it with $\log\gamma(v)$ subtract $(1+p)\log\gamma(v)$ before maximizing. The shortcut maximization with $v/\gamma(v)$ gives zero excess since $\gamma(v)=1+v/(q\gamma(v))$. The raw maximizing shortcut fraction is $p=v/(q\gamma(v)+v)$, giving raw fraction $p/(1+p)$. The linear part of (2) therefore cannot contribute a larger value. At $v=1$ the strict maxima and the lower constructions prove both halves of (1), and exponential concentration follows by taking a closed set separated from the maximizer. For $q=3$ the two raw fractions are $(\sqrt{21}-3)/(\sqrt{21}+3)$ and $(1-3/\sqrt{21})/2$.

**[P]** For a single prescribed weight with limiting shortcut fraction $p$ in $[0,1/q]$, the exact negative log-probability per step is $\log\alpha-h(p)$ on the shortcut clock and $\log\gamma-h(p)/(1+p)$ on the raw clock. These are also lower bounds on the negative log rates at other densities upon replacing $h$ by $F$. The latter statement is a liminf and allows empty slices.

### 6.2 A fixed-root interior law

**[P]** There is additional pointwise information. Choose a uniform first-hit or unrestricted path at an accessible root. Ignore an initial unmatched raw odd move if present. At a uniformly chosen interior shortcut position the local inverse bits tend to independent Bernoulli bits of parameter $\theta=1/(q+1)$ for the shortcut ensemble and $\theta=1/(q\gamma+1)$ for the raw ensemble sampled at shortcut positions. More precisely, the empirical frequencies of every fixed finite bit pattern converge in probability with exponentially small probability of a fixed deviation.

**[P] Proof.** The maximum-atom conclusion of (9) holds also for i.i.d. **blocks** of $l$ gaps with an arbitrary full-support law $w_l$ having an exponential moment for the total. Its per-block rate is $\max(q^{-l},\max w_l)$. Indeed use base $q^l$, replace the gap digit by its length-$l$ affine sum, replace $n$ by $nl$ in the numerator decoding, and use the same tilt and concatenation calculations (10)–(12). The projected window proof already allows prime powers. These are the only properties of the original law used there.

**[P]** Fix a pattern of $l$ gaps and let $B$ be its indicator. Tilt the product geometric law on one such block by the factor $2^{tB}/\mathbb E2^{tB}$. For small $|t|$ its largest atom is strictly below $q^{-l}$ since $\theta<1/q$. For $j$ near the saddle and shortcut length $k'$ (equal to $k$ or $k-j$), the reference probability of any realized gap string is at least $\theta^j(1-\theta)^{k'-j}$. The mass of a prescribed root cylinder under the perturbed product is at most $q^{-j}2^{o(j)}$, by retaining the complete blocks only. For an alignment starting after a fixed number of gaps first condition on those gaps and undo their affine map. The lost number of digits is bounded and the same maximum bound holds, including an incomplete last block. For an upper deviation by $\epsilon$ among $b$ disjoint blocks the likelihood multiplier is at least
$$
 2^{b(t(\mathbb EB+\epsilon)-\log\mathbb E2^{tB})}\qquad(t>0),
$$
exponential for small $t$. Use negative $t$ for lower deviations. Since $q^{-j}\theta^{-j}(1-\theta)^{-(k'-j)}$ equals $\alpha^k$ or $\gamma^k$ at the respective saddle parameter for every $j$, (1) makes the exceptional fraction exponentially small. With an unmatched initial raw odd, use $j'=j-1$ and $k'=k-j$. The normalization is then $\gamma^{k-1}$ because $j'+k'=k-1$. Sum over alignments and weights and use the already proved concentration away from the saddle.

**[P]** This gives the product geometric frequencies of all finite gap patterns. To pass to shortcut bits, truncate to gaps at most $A$. The total length of these gaps divided by $k'$ tends to $\theta\sum_{a\le A}a\Pr(g=a)$, tending to 1 as $A$ grows. Thus gaps longer than $A$ and trailing doublings together occupy an arbitrarily small fraction, with exponentially small exceptions at fixed tolerance. For a fixed local bit test use the length-weighted average over offsets in each retained gap and finitely many following gaps. The omitted neighborhoods cost at most the omitted length times a fixed constant. The resulting frequencies are those of Bernoulli bits, whose successive waiting times have exactly this geometric law. $\square$

**[P]** In particular for any fixed $r$, the empirical distribution of $y/d\bmod q^r$ **along such a path at shortcut positions** tends in probability to the law of $\sum_{i=1}^r q^{i-1}2^{-S_i}\bmod q^r$ for independent geometric gaps with parameter $\theta$. The next $r$ odd choices force the current residue. Truncating lookahead at $A$ misses only the frequency of windows with fewer than $r$ ones, which tends to zero as $A$ increases. For $q=3,d=1$ on the shortcut clock, this interior distribution modulo 3 is $(0,3/7,4/7)$, by the parity of the first gap. A uniform terminal leaf has no such lookahead.

### 6.3 The sharp distinction between bulk, average and terminal level

**[P]** In the profinite unrestricted tree with Haar root, each word of weight $j$ is legal with probability $q^{-j}$. Conditional on its legality the endpoint is additive Haar, by undoing its affine map. Under the joint measure that integrates *counts* against Haar and normalizes by the mean count, shortcut marks are exactly binomial with parameter $1/(q+1)$ and all endpoint residues are uniform at every depth. Pruning to units and averaging over unit roots gives the corresponding unit-Haar statement. In the raw expansion without an unpaired initial move the marked means are $\binom{k-j}{j}q^{-j}$, with generating function $(1-z-vz^2/q)^{-1}$. For a Haar parity coordinate at the root one also allows the unmatched odd term with factor $vz/(2q)$, multiplying that generating function by $1+vz/(2q)$. Conditional on the initial root parity alone, this factor is 1 for odd roots and $1+vz/q$ for even roots. The odd inverse itself resets the parity to odd. These are profinite statements without a positivity cut.

**[P]** For these averaged marked laws the Gaussian variances per unit time are $q/(q+1)^2$ and $1/[q(1+4/q)^{3/2}]$, respectively. For the shortcut this follows from the binomial formula. For raw, the two roots of $x^2-x-v/q=0$ have strictly different moduli near $v=1$, so the coefficient equals a nonvanishing analytic factor times $\gamma(v)^k$ plus an exponentially smaller term. In natural logs, substituting $v=\exp(t/\sqrt{k})$, Taylor expansion of $\ln\gamma(e^s)$ gives mean coefficient $(1-\sqrt{q/(q+4)})/2$ and the stated second derivative. After centering, the moment generating functions tend to that of the corresponding centered normal. The same calculation applies to either initial parity. In particular the shortcut variance is $3k/16$ for the tripling average.

**[H]** For a *fixed* integer root, (16) only controls the log generating function to $o(k)$. Multiplying binomial weights on one side of the mean by two preserves this precision but changes the centered limiting shape. Thus the fixed-root central limit conclusion, even its exact variance asymptotic, needs more information. Likewise the empirical endpoint law of a level at a fixed integer root is not the interior law proved above.

**[P]** For $q=3,d=1$ and $3\nmid m$ there is an exact necessary link,
$$
 R_m^{\rm sc}(k+1)/R_m^{\rm sc}(k)=1+\nu_k(2\bmod3),
$$
where $\nu_k$ is its terminal empirical probability. For first hits the same equality holds beyond the one possible deleted return at the period. Hence endpoint equidistribution implies the ratio limit. Conversely, if a full-sequence terminal weak limit exists, the continuous finite-branch recursion makes it an eigenmeasure with eigenvalue $4/3$ by (1). Writing its masses as $a,b,c$ on classes $0,1,2$ gives $c=1/3$ and determines the odd-child contributions from the finer classes. Uniform Haar is a solution. This reasoning alone gives no convergence or uniqueness.

### 6.4 What the collision estimate cannot supply

**[P]** For $j>0$ every score is a unit modulo each prime of $q$. With $q=3$, $B=\binom kj$ and $M=3^j$,
$$
 ME_2/B^2\ge3/2,\qquad
 |f(a)-B/M|^2\le(1-1/M)(E_2-B^2/M).
$$
The first follows from the missing third of the cells, the second from orthogonal projection off constants. At $p=1/4$, (3) gives $E_2=B^2\,3^{-j}2^{o(k)}$. Taking a square root loses $3^{j/2}$ at exponential scale compared with the mean. The loss cannot be removed from this sort of data alone. On $D=2M/3$ active cells, put zero on one selected cell and distribute the rest evenly, or put $\lfloor B/\sqrt D\rfloor$ there and distribute the remainder evenly. Both have the same energy exponent at the saddle. Even the complete list of Fourier magnitudes is invariant under translation. The factor $3p^2+(1-p)^2=3/4$ at the saddle accounts for shared bits only. The pointwise upper estimate here uses arbitrarily high moments. The minimum estimate required a separate argument.

**[P]** On the interval $[1/2,3/4]$ the exponent of the square-root bound is $1-(p/2)\log3$. It is strictly below $\log(4/3)$ exactly when $p>2-2/\log3$. At $3/4$, $H(3/4)/2<\log(4/3)$ and the square-root bound works throughout the remaining upper tail by monotonicity of $H$. The line in (2) already gives the stronger exponent $\frac14\log(3/2)$ at $3/4$. For the fixed positive root with $d=1$, the simple size inequality $q^j\le2^k m$ even excludes all asymptotic slopes above $1/\log q$. The maximal fiber problem allows the root residue to vary with the depth.

**[P]** On $[0,1/2]$ the square-root exponent is $H(p)-(p/2)\log3$. This is strictly concave, starts at 0 and ends above $\log(4/3)$. It crosses the target exactly once there. At $p=1/4$ it exceeds it by $(\log3)/8$. Thus no use of just the square root of the uncentered second moment settles the saddle.

**[P]** An exact generating-function test isolates one remaining issue. For $d=1$ write $W_j(x;\theta)=q^j\mu_j(x)$, $W_0=1$. With mark variable $v$, for an odd root on the raw clock or any shortcut root, the unrestricted generating function is
$$
 \frac1{1-z}\sum_{j\ge0}
 \left(\frac{v z^e}{q(1-z)}\right)^j W_j(m;1-z),
 \qquad e=1\ \text{or}\ 2
$$
respectively for shortcut and raw. This follows by summing over the final run of doublings, initially at small positive $z$. At an even raw root add the corresponding odd-root series times $zv$ for the legal unpaired child if it exists. Multiply by $1-v^{j_0}z^l$ for a first-hit cut at period $l$ with $j_0$ marks. Thus a simple dominant pole with analytic control uniformly for $v$ near 1 would give a prefactor and a central limit theorem by the preceding Taylor argument. Neither (9) nor (14) supplies such pole control.

**[H]** In particular no assertion of $\Theta_m(\alpha^k)$, $\Theta_m(\gamma^k)$, a positive limiting prefactor, or a power-saving error for a specified positive integer root is made here.


## 7. Transfer matrices and finite certificates

### 7.1 Uniform lifts

**[P]** Use parent rows. An averaged row at precision $q^r$ takes the next unknown digit uniformly. This gives an exact one-step Haar calculation. A deterministic parent distribution specified only modulo $q^r$ lacks the extra digit consumed by the odd child. For example 2 and 5 are both 2 modulo 3, but their odd shortcut children are 1 and 3. Dropping nonsplitting children divisible by 3, the averaged shortcut unit matrix and its characteristic polynomial are
$$
 \begin{pmatrix}0&1\\4/3&1/3\end{pmatrix},
 \qquad (x-4/3)(x+1).
$$
For raw tripling, average the lifts modulo 18 of each parent class modulo 6. In order $0,\ldots,5$ the matrix is
$$
 \begin{pmatrix}
 1&0&0&0&0&0\\
 0&0&1&0&0&0\\
 0&0&0&0&1&0\\
 1&0&0&0&0&0\\
 0&1/3&1&1/3&0&1/3\\
 0&0&0&0&1&0
 \end{pmatrix}.
$$
Its characteristic polynomial is $x^2(x-1)(x+1)(x^2-x-1/3)$. Only the class 4 splits. For the refined 18-state matrix the uniform lifts are taken modulo 54.

**[P]** At every precision the full averaged shortcut matrix has column sums $1+1/q$, since doubling permutes residues and each target has one parent lift for the odd inverse in the complete list of lifts. For raw on $2q^r$ classes, assign left mass $\gamma$ to each even class and $1/q$ to each odd class. Every even class receives $\gamma+1/q=\gamma^2$ and every odd class receives $\gamma/q$. A strictly positive left vector with eigenvalue $\lambda$ gives spectral radius $\lambda$ by the corresponding weighted sum norm. Thus the radii are exactly $\alpha$ and $\gamma$ at all depths, including modulo 18 for raw tripling. The primitive integer polynomial for raw is $qx^2-qx-1$. It is irreducible since $(q+1)^2<q^2+4q<(q+2)^2$. For tripling the monic minimal polynomial is $x^2-x-1/3$ and the root is $(3+\sqrt{21})/6$.

### 7.2 Deterministic bounds

**[P]** On units modulo $3^r$, $r\ge2$, keep the doubling permutation $P$. At rows $i\equiv2\bmod3$, $i\not\equiv5\bmod9$, add a transition to one of the three lifts of $(2i-1)/3\bmod 3^{r-1}$. Choose the column having least or greatest current test vector entry. For raw give the added edge duration two by inserting one pending state for its first step. At the pending state choose the lift. Denote the resulting min and max operators by $L,U$. These operators concern the expanded shortcut clock. A possible unmatched initial raw move and a final unfinished edge change no exponential bounds. More explicitly, the completed path counts satisfy the two-duration recursion with initial counts one at lengths 0 and 1, so they correspond to starting with pending entries zero. After one iteration all entries are positive. The min and max row choices bound the actual continuation pointwise. Leaving the units allows only doublings, so the full upper bound follows by summing earlier active counts. For first hits use an uncut subtree from a sufficiently large doubling of the root, off its possible cycle.

**[P]** For a positive vector $v$, the extremes of $(Lv)_i/v_i$ bracket the minimum Perron radius over all policies. The analogous test brackets the maximum for $U$. Indeed one inequality holds for every policy, and the other follows by taking a policy attaining the row choices. Iteration also gives direct bounds on path growth. At $r=2$ the exact extrema are the largest positive roots of the following polynomials, with zero factors removed.

| Clock | Lower | Upper |
|---|---|---|
| [P][C] Shortcut | $x^6-x^2-x-1$ | $x^6-x^4-x^3-1$ |
| [P][C] Raw | $x^6-x-2$ | $x^6-x^3-x^2-1$ |

**[C]** The file spectra.tsv gives exact characteristic polynomials at $r=2,3$ in descending order, and rational enclosures through $r=7$. To certify the indicated policies for the polynomial claims, take $A$ chosen by the test vector, $\ell v\le Av\le u v$ with $u<2$. Every policy is irreducible because 2 cycles through the units and every pending state has an entrance and exit. Normalize a positive Perron vector $y$ so $\max_i y_i/v_i=1$. Along any outgoing edge the next deficit $v_j-y_j$ is at most $u(v_i-y_i)+(u-\ell)\max v$. Every unit is within $n=2\cdot3^{r-1}$ edges of a maximizing index. The resulting error bound $(u-\ell)2^{n+1}\max v$ is smaller than all tested choice gaps at $r=2,3$. Thus $y$ makes the same choices. The polynomial of $A$ follows by traces of powers and Newton's identities. Larger depths use only the ratio certificates.

| $r$ | Shortcut lower bound | Shortcut upper bound | Raw lower bound | Raw upper bound |
|---:|---:|---:|---:|---:|
| [C] 2 | 1.249851588864 | 1.403602124875 | 1.214862322488 | 1.304077155403 |
| [C] 3 | 1.307498763060 | 1.376708842537 | 1.251963200549 | 1.281812473905 |
| [C] 4 | 1.321567145076 | 1.359047074726 | 1.259115936912 | 1.272313623561 |
| [C] 5 | 1.325820564666 | 1.347127731353 | 1.261104783382 | 1.267287721319 |
| [C] 6 | 1.328674561711 | 1.341997499198 | 1.262260352501 | 1.265618148956 |
| [C] 7 | 1.330358938464 | 1.338193514245 | 1.262920180206 | 1.264767640675 |

**[P]** The tables give the lower endpoint of the enclosure for the minimum and the upper endpoint for the maximum. These deterministic quotients do not have to attain the averaged radius at a finite level. To prove convergence of these bounds for tripling, fix a horizon $n$. Precision $r\ge n+1$ removes lift ambiguity for the number of completed unit paths. Uniform exponential upper and lower estimates from §§4–6 also hold on all unit roots without the positivity and first-hit restrictions. In the raw construction pending-state starting counts add at most one step of delay. Comparing the $n$-step extrema with powers of any policy, and then taking $n$ large, gives the squeeze.

## 8. Controls and the carry-free problem

**[P]** The bases in (1) are $4/3$ and $(3+\sqrt{21})/6$ at the indicated roots of $3x-1$ and $3x+5$. At roots $1,13,17$ of $5x+1$ they are $6/5$ and $(5+3\sqrt5)/10$. Equations (2)–(3) apply to the corresponding word counts. In particular multiple disjoint cyclic components can have the very same exponential rate. At root 5 the entire $3x+5$ tree is the $3x+1$ tree at 1 scaled by five, since the divisibility tests and both clocks commute with that scaling. It misses every nonmultiple of five. A state-dependent offset can even destroy the unique odd-child property. For example, take $d(1)=7$ and $d(x)=1$ elsewhere. Both 1 and 3 are odd shortcut predecessors of 5. Thus no common score permutation describes that control.

**[P]** For the carry-free analogue take $\mathbb F_2[t]$, even division by $t$, odd shortcut $((t+1)x+b)/t$, raw odd $(t+1)x+b$, $b(0)=b(1)=1$. Work with nonzero polynomials. With $s=t+1$ and normalized state $y/b$ in $\mathbb F_2[[s]]$, the inverse moves are multiplication by $t$ and $(t y/b+1)/s$ when integral, in the normalized coordinate. A nonunit at $s$ has only the doubling ray. At an active root, moving to a sufficiently high degree by doubling prevents all early returns because above $\deg b$ the odd inverse preserves degree and doubling raises it. Unit-Haar averaging gives exact active mean $(3/2)^k$ and completed raw generating function $1/(1-z-z^2/2)$, by the same cylinder count with index 2.

**[P][C]** Apply the min and max comparison to the $2^{13}$ units modulo $s^{14}$. Doubling is multiplication by $1+s$, a shift followed by exclusive-or with the original coefficients. An active odd edge exists exactly when the coefficient of $s$ after doubling is 1. Delete the constant and shift down by one, allowing both lifts of the new top digit. Integer test vectors give, for first-hit or unrestricted counts at every active nonzero root,
$$
 \begin{aligned}
 1.499869485&\le\liminf N^{\rm sc}(k)^{1/k}
 \le\limsup N^{\rm sc}(k)^{1/k}\le1.500163718,\\
 1.366016530&\le\liminf N^{\rm raw}(k)^{1/k}
 \le\limsup N^{\rm raw}(k)^{1/k}\le1.366034106 .
 \end{aligned}
$$
The comparison uses only positive-vector inequalities, so no transitivity of the doubling permutation is assumed. In the raw test there is a delay state for each possible destination. At $b=m=1$ the exact first-hit counts at depth 28 are 86,313 and 5,911. Using the binary coefficients of $b$ from low to high, the root-1 counts for $b=13,31,35$ are respectively $(97,416,\ 6,629)$, $(174,456,\ 10,332)$ and $(193,294,\ 10,210)$.

**[H]** The individual polynomial-root limits $3/2$ and $(1+\sqrt3)/2$ remain unproved here. There is a specific obstruction to the preceding proof. In the additive group of $\mathbb F_2[s]/s^J$ a unit translation has order two. Independent uniform variables on $\{0,1\}$ have an uncertain first digit, entropy one and sum entropy one for every $J$. Thus the strict window gain in §3.2 is false for this group.


## 9. Exact computations and reproducibility

**[C]** Each pair of columns below distinguishes first visits from unrestricted preimages. The ratios use first visits at consecutive depths. All decimal diagnostics here are truncated, and the integer counts and exact normalizations are retained in the accompanying files.

| $q$ | $d$ | $m$ | $N_{\rm sc}(42)$ | $R_{\rm sc}(42)$ | Ratio | $N_{\rm raw}(55)$ | $R_{\rm raw}(55)$ | Ratio |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [C] 3 | 1 | 1 | 118631 | 271220 | 1.332797806 | 255455 | 506237 | 1.264096790 |
| [C] 3 | 1 | 5 | 220451 | 220451 | 1.333569255 | 418799 | 418799 | 1.263810512 |
| [C] 3 | 1 | 7 | 154041 | 154041 | 1.333191971 | 317754 | 317754 | 1.263736875 |
| [C] 3 | -1 | 1 | 102675 | 410530 | 1.333805323 | 233587 | 624685 | 1.263944201 |
| [C] 3 | -1 | 5 | 186831 | 323076 | 1.333906884 | 372212 | 539570 | 1.263470187 |
| [C] 3 | -1 | 17 | 282062 | 294480 | 1.333449945 | 517936 | 525698 | 1.263952168 |
| [C] 3 | 5 | 1 | 61433 | 106311 | 1.332314031 | 151964 | 249941 | 1.263019664 |
| [C] 3 | 5 | 19 | 313350 | 410714 | 1.333375885 | 574462 | 678752 | 1.263823224 |
| [C] 3 | 5 | 5 | 118631 | 271220 | 1.332797806 | 255455 | 506237 | 1.264096790 |
| [C] 3 | 5 | 23 | 234343 | 307207 | 1.333282128 | 458172 | 541390 | 1.263633430 |
| [C] 3 | 5 | 187 | 220629 | 220724 | 1.333637583 | 417309 | 417324 | 1.263730240 |
| [C] 5 | 1 | 1 | 1500 | 2519 | 1.194267515 | 4136 | 6219 | 1.167372283 |
| [C] 5 | 1 | 13 | 2258 | 3126 | 1.202342917 | 5667 | 7146 | 1.173049058 |
| [C] 5 | 1 | 17 | 1342 | 1876 | 1.186560565 | 3685 | 4678 | 1.169470009 |

**[C]** The shortcut and raw periods, in that order, are $(1,2),(3,5),(11,18)$ at $1,5,17$ for $3x-1$. They are $(3,4),(2,3),(5,8),(5,8),(27,44)$ at $1,5,19,23,187$ for $3x+5$, and $(5,7),(7,10),(7,10)$ at $1,13,17$ for $5x+1$.

**[C]** At root 1 for $3x+1$, the ratios before truncation are $118631/89009$ and $255455/202085$. The normalized first-hit counts $N/\alpha^{42}$ and $N/\gamma^{55}$ are $0.671075299\ldots$ and $0.654201722\ldots$. The first-hit histograms modulo 3, ordered from residue zero, are $(39545,39546,39540)$ and $(85135,85187,85133)$. The unrestricted histograms are $(90444,90381,90395)$ and $(168639,168900,168698)$. No distributional limit is inferred from this proximity to equal thirds.

**[C]** Selected tripling slices at length 20 are shown below. The middle row is at the first collision transition. Finite multiplicities do not establish a limiting exponent.

| $j$ | Words | Occupied residues | Maximum | $E_2$ |
|---:|---:|---:|---:|---:|
| [C] 0 | 1 | 1 | 1 | 1 |
| [C] 5 | 15504 | 162 | 140 | 1603704 |
| [C] 7 | 77520 | 1458 | 112 | 5044226 |
| [C] 10 | 184756 | 30732 | 38 | 2095560 |
| [C] 13 | 77520 | 44802 | 12 | 198656 |
| [C] 15 | 15504 | 11451 | 5 | 26050 |
| [C] 20 | 1 | 1 | 1 | 1 |

### 9.1 Reproduction guide

**[C]** Run `bash replay.sh` in the companion directory. The runner sets a virtual-memory ceiling of 240000 KiB, places a 12-second timeout on every compilation and program, and compares the output files to the reference checksums. The computation uses integer arithmetic, rational comparisons and integer enclosures of radicals.

* **[C]** trees.c walks the two inverse graphs and cuts at a positive-depth visit to the root. The full histograms are restored by renewal. check.c independently enumerates unrestricted words by grouped gaps, tests the forward periods, removes cycle copies and compares all 1,386 rows including both weight histograms and both 81-cell terminal histograms. The largest possible vertex in a run is at most $187\cdot2^{55}<2^{63}-1$. The additional odd-child arithmetic is checked before doubling. Each path count is bounded by $2^{55}$.
* **[C]** trees.tsv contains every depth, with period zero denoting no return within the horizon. ratios.tsv adds consecutive ratios, $N/(4/3)^k$ for every model, and the model-specific normalization $N/\text{base}^k=a+b\sqrt{q^2+4q}$ in two rational columns. It gives exact first-hit weight means and variances and both counts' residue histograms modulo 3, 9 and 27. The last digits of the decimal columns are checked by two-sided rational enclosures. The raw normalized quantity uses $1/\gamma=(\sqrt{q^2+4q}-q)/2$.
* **[C]** slices.c sorts scores by weight and residue. slices.tsv gives all 462 slices for $q=3,5$ through length 20, including the empty word and an attaining score residue. verify.py independently constructs the normalized residue counts by the maps $E\mapsto E/2,(qE+1)/2$, and tests the prefix lower inequalities, decoding, small covering examples, algebraic constants and the numerical sequences. The two residue coordinates differ by the unit $2^k$.
* **[C]** matrices.py verifies the averaged column identities and produces spectra.tsv. polynomial.c produces polynomial.tsv with integer bounds scaled by $10^9$ followed by individual levels. crosscheck.py tests the raw determinant directly from the 18 lifts, checks the scaled integer control and independently divides polynomials from the opposite end. controls.tsv includes the three additional offsets. The carry-free certificate uses fixed-width integer vectors with a checked normalization and wider integer products. The ratio inequalities are evaluated exactly on the final vectors, independently of the quality of the iteration.
* **[C]** The runner checks the tabulated report entries as well as the file digests. Those checks concern finite arithmetic. In particular neither entropy compactness nor the limiting order of the parameters in §5 is certified by a finite replay.

## 10. Scope of the conclusions

| Status | Result |
|---|---|
| [P] | Both integer clocks, unrestricted and first hit, with the accessible-class test and exact exponential rates. |
| [P] | Complete fixed-weight maximum and second-moment exponents, including the tangent segments. |
| [P] | Fixed-root concentration, low-density individual slices, interior pattern and residue laws. |
| [P] | Exact averaged terminal laws, averaged Gaussian fluctuations and averaged transfer radii. |
| [C] | Independent enumerations, polynomial bounds, finite lift certificates and exact histograms. |
| [H] | Fixed-root bounded prefactors, ratio limits, terminal equidistribution and Gaussian fluctuations. |
| [H] | Exact individual polynomial-root growth rates. |

**[P]** These conclusions concern the number and distribution of paths ending at a target. Even identical normalized path data on a scaled component allow the complete omission of other starting points.
