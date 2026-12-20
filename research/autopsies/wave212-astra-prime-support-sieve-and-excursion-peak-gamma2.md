# Wave 212-Astra: Unconditional Prime-Support Growth & Simultaneous Prime Avoidance (`Test 550`), and Excursion-Peak $\Gamma_{\mathrm{peak}}$ Bounds, Exact $3$-Adic Collision Energy, & Tilted Fourier Obstruction (`Test 551`)

> **Methodology (`docs/METHODOLOGY.md`, 0 LOC Lean):** Two break-out-of-the-rut structural investigations verified by exact-arithmetic C11/Python replay suites (`0` errors, all checksums matched under `240 MB` virtual-memory and `12 s` per-step caps).
> - **Part I (`Test 550`, Candidate Dossier #228A):** Unconditional prime-support growth $\omega(\prod x_i) \gg (\log N)^{3/2}\sqrt{\log\log N} + \frac{\log X}{\log\log X}$ and $\log\operatorname{rad}, P^+(\prod x_i) \gg (\log N \log\log N)^{3/2} + \log X$ for every nontrivial positive `3x+1` cycle and every divergent orbit prefix; ABC upgrade; uniform single-prime survival radius $\rho_p = 1 - \frac{1+o(1)}{p}$; explicit ceiling refutation of finite-CRT extinction; $y \ge 19$ rough-run upper bound $O(B^{\log_2(3/2)})$ & $y \ge 31$ binary-alphabet `73`-switch kill; and exhaustive all-prime chain census (`13`, unique start `2,312,267` through `10^7`).
> - **Part II (`Test 551`, Candidate Dossier #228B):** Exact exponential $3$-adic collision-energy rate $\lim \frac{1}{t}\log_2 E_2(t, k) = 2 - \lambda p$ ($u < p \le 3/4$) and $H(p)$ ($3/4 \le p \le 1$) with critical excess $t^{1/4} B \ll E_2 \ll t^{1/2} B$; polynomial obstruction to rapid Fourier decay for tilted $2/3 < p < 1$; unconditional logarithmic surplus $\gg 3^n n^{\log_2 3 - 1}$ on infinitely many Mersenne starts; unconditional Subspace-enhanced quadratic-peak count $O(2^{0.356411 n})$ within $2n$ steps and long-clock first-drop exceptional exponent `< 0.92776547`; and explicit backward-lifted starts exceeding peak exponent `2.00126` (`4.67 s` replay, `0` errors).

---

## Part I — Wave 212-Astra-A (`Test 550`): Prime Support and Simultaneous Prime Avoidance on Odd Collatz Orbits

# Prime support and simultaneous prime avoidance on odd Collatz orbits

## Main results

**[P]** Consider one least lap of a nontrivial positive cycle, or the first $N$ odd states of a fixed divergent positive orbit. Write $N=K$ for the cycle and $N=T$ for the prefix. Let $X$ be the largest observed odd state, $h=\log X$, $u=\log N$, $s=\omega(\prod x_i)$, $P=P^+(\prod x_i)$ and $R=\operatorname{rad}(\prod x_i)$. With natural logarithms and in the large-$N$ range,
$$
\boxed{\begin{aligned}
 s&\gg u^{3/2}\sqrt{\log u}+h/\log h,\\
 \log R,\ P&\gg (u\log u)^{3/2}+h .
\end{aligned}}                                                    \tag{1}
$$
The two summands come from different arguments. A word of moderate length identifies a short list of possible primes at each return scale. Two-variable unit-equation counting then bounds the ambiguity left at one edge. Separately, summing recurrence costs over all powers of a prime gives the height bound. In particular, $s/\max(\log N,\sqrt{\log X})\to\infty$. No conjectural estimate for general unit equations enters (1).

**[P]** Assuming ordinary rational ABC, the height terms improve to $h$ for $s$ and $h^{3/2}$ for $\log R$ and $P$. In addition $s\ge(\log R)/\log P$. In the polynomial-in-$h$ smoothness regime this last inequality gives $s\gg h^{3/2}/\log h$ under ABC. The unconditional length terms in (1) remain available.

**[P]** At a single prime the normalized survival radius for independent geometric gaps, or independent binary gaps with both letters of positive probability, is
$$
                       \rho_p=1-\frac{1+o(1)}p .
$$
The proof works uniformly on compact interior ranges of the parameter. It uses two-letter Fourier cancellation and the resolvent at the forbidden state. It requires no order conjecture for 2.

**[P] [R]** At every fixed finite sieve, exponentially many primitive valuation words survive simultaneously along a subsequence of the exact ceiling signatures $S=\lceil K\log_2 3\rceil$. One can require the denominator difference to be a unit at every sieve prime, all rotations to have bounded discrepancy, and all the rational states to be of order $K$. The same finite words have positive integer realizations as open paths. These constructions disprove extinction by the proposed finite residue test. They do not give a nontrivial closed integer orbit.

**[C] [P]** For $y\ge19$, the number of odd starts $\le B$ giving at least $1+\lfloor\log_2 B\rfloor$ consecutive $y$-rough odd states is $O(B^{\log_2(3/2)})$. For $y\ge31$ the binary alphabet permits at most 73 switches. Consequently it admits neither a nontrivial rough cycle nor an infinite rough escape. For arbitrary gaps a rough integer cycle must have large gaps, with a quantitative lower bound in §6.

**[C]** Among odd starts through $10^7$ the unique longest all-prime chain has length 13 and starts at $2\,312\,267$. The longest 5-rough chain before 1 has length 67, or 59 if every vertex must stay in the box. The replay certifies 10,335 finite cycles across comparison maps and factors the odd states of 148 listed delay records.

**[H]** The existence of an all-prime nontrivial $3x+1$ cycle, a general fixed-$y$ extinction threshold for integer cycles or escapes, and the mixed unbounded-exponent and powerful cases unconditionally remain unresolved here. Neither half of the Collatz conjecture is claimed.

**[P] Reading convention.** A tag covers its paragraph, associated proof, displays and tables until the next tag. [P] denotes a proof including deductions with explicitly stated inputs, [C] replayed exact arithmetic, [R] a failed inference or scope barrier, and [H] a hypothesis or open claim. The proofs are mathematical arguments without formal verification. The estimates are lower or upper bounds as indicated, with no optimality claim.

**[P] Notation.** An odd state is $y$-rough here if no prime $5\le p\le y$ divides it. This convention allows 3. An all-prime cycle of minimum $M$ is $y$-rough for every $y<M$. Use $P^+(1)=1$ and $\omega(1)=0$. A fixed divergent start means a single initial integer held fixed as the observation time increases.

## 1. Local arithmetic and the unit equation

**[P]** Use odd positive states with $3x_i+1=2^{a_i}x_{i+1}$, $a_i\ge1$, and odd $x_{i+1}$. Inserting the forced halvings recovers the ordinary positive-integer iteration. Consecutive states are coprime. Every state with an incoming edge is prime to 3. A repeat on an infinite orbit forces eventual periodicity, so divergence implies distinctness. A cycle is always indexed by its least odd period, which can be even. For a block starting at $i$ write $A_l=\sum_{j<l}a_{i+j}$ and
$$
 Q_{i,r}=\sum_{l<r}3^{r-1-l}2^{A_l}.
$$
Induction gives
$$
 2^{A_r}x_{i+r}=3^r x_i+Q_{i,r},\qquad
 (x_i,x_{i+r})\mid Q_{i,r},\qquad
 0<Q_{i,r}\le 3^r 2^{A_r}\quad(r\ge1).                          \tag{2}
$$
On a cycle put $S=\sum a_i$, $D=2^S-3^K$. Then $D x_i=Q_{i,K}$ and $D>0$. The multiset of odd-prime valuations of $3x_i+1$ is the shifted multiset for $x_i$. The product identity spends no additional prime support. For a linear list the total of the internal letters satisfies
$$
 A_{N-1}\log 2\le (N-1)\log4+\log x_0-\log x_{N-1}.
$$
On a cycle $S\le2K$. All length estimates below with total letter sum $O(N)$ hold uniformly with the constant in that budget fixed. In particular they hold eventually for every fixed divergent start. A finite prefix with a freely varying, arbitrarily large initial state deserves a separate bound.

**[P] Unit count for every prefix.** For $b$ finite rational primes the number of ordered pairs of nonzero rational units outside those primes satisfying $u+v=1$ is at most
$$
                        3\cdot 7^{2b+3}.                          \tag{3}
$$
This is [Evertse, *Inventiones* 75 (1984), Theorem 1](https://pub.math.leidenuniv.nl/~evertsejh/publications.shtml), in the [rational-prime convention of Lagarias and Soundararajan, p. 6](https://arxiv.org/pdf/1102.4911#page=6). Clearing denominators gives a primitive triple and conversely, with the entries ordered. The number-field expression $3\cdot7^{d+2|\mathcal S|}$ counts the infinite place when using this convention. No sharper normalization is needed.

**[P]** Apply (3) to $(2^{a_i}x_{i+1},-3x_i)$ over the union of the endpoint primes and $\{2,3\}$. Both entries are nonzero, neither singleton vanishes and the second entry identifies the source. Thus
$$
 E\le3\cdot7^{2s+7},\qquad E=K\ \text{or}\ T-1.                  \tag{4}
$$
Equivalently one can absorb 3 into a coefficient in the coefficient version of the theorem. In the smooth case with $P\ge3$ one may take $b\le\pi(P)$ directly in (3). The missing endpoint of an open path matters. Formula (4) also excludes an infinite nonrepeating path over a fixed finite prime set, regardless of an initial height budget.

**[R]** A factor of $2^S-3^K$ need not divide any state. At $p\mid D$ integrality requires $p\mid Q_{i,K}$, and the quotient can still be a unit. At $(K,S)=(17,27)$ the difference is divisible by 5 whereas the shifted cycle with minimum 187 has least state prime divisor 7. This distinction blocks a direct transfer of largest-prime-factor theorems for exponential differences. A moving alphabet of primes also precludes treating a fixed-set height constant as uniform.

## 2. A return-distance bound for the number of primes

**[P] Theorem.** For $N$ distinct odd states with internal gap sum at most $C N$,
$$
 \log N\ll_C 1+\frac{s^{2/3}}{(\log(2+s))^{1/3}}.                \tag{5}
$$
In particular an orbit segment with $P\le y$ satisfies $\log N\ll_C 1+y^{2/3}/\log(2+y)$. This last statement uses the ordinary prime number theorem. Here and below the short final part of a prefix is handled explicitly.

**[P] Proof.** Bounded $s$ is covered by (4). Put
$$
 L=\lceil(s\log s)^{1/3}\rceil,\qquad
 2^J\in[\log s,2\log s),\quad H=2^J L,\quad B_0=s/L.
$$
For large $s$ we have $L^2/\log L\asymp B_0$ and $H=O(B_0)$. If $N<4(H+1)$ the logarithmic estimate follows immediately. Otherwise choose $I$ uniformly from $0,\ldots,N-H-2$. The source and its successor each have at least $H$ following edges. We encode $I$ in bits. A code of mean length $O_C(B_0)$ suffices, by the prefix-code inequality. Indeed, for lengths $l_i$, $\sum 2^{-l_i}\le1$ by disjoint binary cylinders, so convexity gives $\log_2(N-H-1)\le\mathbb E l_I$.

**[P]** First encode the $H+1$ letters starting at $I$ in unary, each positive integer $a$ using $a-1$ ones and a zero. Each letter occurs in at most $H+1$ windows and there are at least $N/2$ choices of $I$, so this costs $O_C(H)$ on average. The global list of $s$ primes and the parameters of the given trajectory may be part of the fixed decoding rule. The decoder needs to distinguish positions within this one trajectory.

**[P]** Work at either endpoint $i=I,I+1$. For each prime of $x_i$, let its distance be the first later occurrence of that prime, or infinity if none occurs before the sample ends. For $d\le H$ all primes of distance at most $d$ lie in the known set
$$
                  U_i(d)=\{p:p\mid\prod_{r=1}^d Q_{i,r}\}.
$$
By (2) the expected logarithm of this product is $O_C(d^2)$, since $\mathbb E A_r\le 2Cr$. An integer with $v$ distinct primes is at least $(v+1)!$, whence $\mathbb E |U_i(d)|\ll_C d^2/\log(2d)$ by convexity of $v\log(1+v)$, or by splitting at $v=d$. For any one prime the indices whose next occurrence is farther than $d$ apart are themselves spaced by more than $d$. Consequently the expected number at our endpoint with distance $>d$ is at most $2s(1/d+1/N)$.

**[P]** Send the distance-$\le L$ subset as a bit mask of $U_i(L)$, at mean cost $O_C(B_0)$. For each $d=2^j L$, $0\le j<J$, send the subset at distances $(d,2d]$ in $U_i(2d)$. If the universe has size $v$ and the subset size is $k$, send $k$ in unary with a terminator, then the rank among the $\binom vk$ choices in a fixed order. This costs at most $k+2+k\log_2(ev/k)$ with zero last term at $k=0$. Writing $\mu=\mathbb E k$, $\nu=\mathbb E v$, the expected last term is at most $\mu\log_2(e\nu/\mu)$ by the log-sum inequality (apply Jensen to $\log$ with weights proportional to $k$). Here
$$
       \mu\ll B_0 2^{-j},\qquad \nu\ll_C B_0 4^j .
$$
The bound is increasing in $\nu$ and in $\mu$ up to $\mu=\nu$. Enlarging the latter universe bound if necessary gives mean cost $O_C(1+B_0(1+j)2^{-j})$. These costs sum to $O_C(B_0)$. Finally encode the subset with distance $>H$ in the full prime list using the same rule. Its mean size is $O(s/H)$ and its mean cost is $O(1+(s/H)\log(2H))=O(B_0)$. All universe sizes are known before decoding the corresponding subset.

**[P]** The two supports are now known and their expected combined size is $O_C(B_0)$ by the same estimates. Encode the index of the actual edge among the compatible solutions of (3), using the ceiling of the logarithm of that bound in base two. This costs $O(1+\omega(x_I)+\omega(x_{I+1}))$. An ordered finite list of the actual compatible edges would work equally well, so no effective enumeration assumption is involved. This recovers $I$ by distinctness. All fields have either a terminator or a length determined by earlier fields. The prefix-code inequality proves (5).

**[P]** Inverting (5) gives $s\gg_C u^{3/2}\sqrt{\log u}$, since (4) already gives $\log s\ge\log u-O(1)$. Moreover $R\ge(s+1)!$ and $\log R\le\sum_{p\le P}\log p\ll P$. These prove the length terms of (1). A single cutoff with a list of all distant primes would waste a factor of order $\log s$ in the coding cost. The intermediate distance classes are essential to this estimate.

**[R]** This is a statement about the prime support of a sequence of edges with short affine descriptions. It supplies no subexponential bound for arbitrary sets of independent unit-equation solutions. No circuit-count estimate or inference from low factor complexity is used.

## 3. Peak height, powers of one prime, and ABC

**[P]** Let $W$ be a window of $w$ states ending at a maximum $X$. On cycles allow wrapping, including repeated laps when necessary. On a prefix take $w$ no larger than the number of states through the maximum. For $w\le h$,
$$
 x_{-j}+1\ge(2/3)^j(X+1),\qquad
 \sum_W \log x_i\ge wh-\tfrac12 w(w-1)\log(3/2)-o(w).
$$
Here $-j$ denotes distance back from the peak. The first inequality follows from $x_{i+1}+1\le(3/2)(x_i+1)$. The internal sum of letters in $W$ is at most $2(w-1)$ by telescoping into the peak. A fixed divergent start eventually permits $w=\lfloor h\rfloor$ since the peak cannot be reached before $(\log(X+1)-\log(x_0+1))/\log(3/2)$ steps.

**[P]** For each prime $p$ and $e\ge1$, write $n_e=\#\{i\in W:p^e\mid x_i\}$. Pair consecutive hits of this power. Their time intervals use disjoint edges. Summing (2) over these pairs gives
$$
 (n_e-1)_+ e\log p\le (w-1)\log 12 .
$$
Hence, with $b=\lfloor h/\log p\rfloor$,
$$
  \sum_{i\in W}v_p(x_i)\log p
 \le b\log p+(w-1)\log 12\sum_{e=1}^{b}\frac1e
 \le h+O(w\log(2+h)).
$$
Sum over the $s$ primes and take $w=\lfloor h\rfloor$. This proves $s\gg h/\log h$, and hence $\log R,P\gg h$. For an arbitrary short prefix with the peak at index $j$ the same argument gives $s\gg wh/(h+w\log(2+h))$ with $w=\min(j+1,\lfloor h\rfloor)$ for large $h$. It would be invalid to assume a long preceding window for a freely chosen start.

**[H] ABC input.** For each $\epsilon>0$ assume $c\ll_\epsilon\operatorname{rad}(abc)^{1+\epsilon}$ for positive coprime integers $a+b=c$.

**[P] Under ABC.** The primitive single step $3x_i+1=2^{a_i}x_{i+1}$ gives
$$
 \log\operatorname{rad}x_i+\log\operatorname{rad}x_{i+1}
 \ge (\log x_i)/(1+\epsilon)-O_\epsilon(1).
$$
The left side summed over the window is $O(s(h+w))$ by the $e=1$ bound. Taking $w=\lfloor h\rfloor$ proves $s\gg h$. This applies unconditionally if every state in the window is squarefree, by directly summing ordinary heights.

**[P] Sharper radical estimate under ABC.** For completeness the following argument recovers the earlier peak-window constant and applies it to divergent prefixes as well. For a fixed $r\ge2$ and fixed $r-1$ letters, the numerators $3^i x+Q_{0,i}$ for $0\le i<r$ are affine forms with distinct rational roots. Indeed $Q_{0,i}/3^i$ increases strictly from 0. For fixed such forms $F_i$, ABC gives
$$
                \log\operatorname{rad}\prod F_i(x)\ge
                      (r-1-\delta)\log x                          \tag{6}
$$
for every fixed $\delta>0$ and sufficiently large positive integer $x$.

**[P]** To see (6), send the extreme roots to 0 and 1 by a rational affine map. For a remaining interior image $a/(a+b)$ with $a,b$ positive integers, compose with $t^a(1-t)^b$ divided by its maximum on $[0,1]$. This sends both endpoints to 0 and that image to 1. The number of marked images decreases, and the finite critical values stay in $\{0,1\}$ by differentiation. At termination the rational polynomial $F=P_0/b_0$ of degree $n$ sends all marked points to 0 or 1. The polynomial $F(F-1)$ has $n+1$ distinct complex zeros since the excess multiplicities sum to $\deg F'=n-1$. After taking the squarefree part over the rationals and removing the marked linear factors, the remaining degree is $n+1-r$. The gcd of $P_0(x)$ and $b_0-P_0(x)$ is bounded by $|b_0|$. Divide through, permute signs to a positive triple, and apply ABC. Its height is $\gg x^n$ and its radical is $\ll x^{n+1-r}\operatorname{rad}\prod F_i(x)$, including only fixed denominator factors. Choose $\epsilon$ with $n\epsilon/(1+\epsilon)<\delta$ and absorb constants. This proves (6). Powers of 2 removed from the numerators cost at most a factor of 2 in the union radical.

**[P]** For $w=\lfloor t\sqrt h\rfloor$ with fixed $t>0$, split the peak window into disjoint groups of $r$ states. Discard a last partial group and groups with any internal letter above $A$. At most $2w/A$ full groups are discarded. The retained lists range over a fixed finite set and their log heights are $h-O(w)$. Apply (6) with $\delta=1/r$, first taking $h\to\infty$, then $A\to\infty$, then $r\to\infty$. Thus $\sum_W\log\operatorname{rad}x_i\ge(1-o(1))wh$. No uniformity in a growing polynomial degree is required.

**[P]** Subtract at most $\sum_{i<j}\log Q_{i,j-i}$ for collisions, since each common prime divides the corresponding $Q$ and a prime occurring $v$ times loses only $v-1\le\binom v2$ copies. From a start $j$ steps before the peak the full suffix satisfies $2^{A_j}\le3^j(1+o(1))$ by telescoping and the preceding height bounds. Dropping $j-i$ letters gives $2^{A_i}3^{-i}\le(3/2)^j(1+o(1))$. Hence a span $m\le j$ there costs at most $(m-1)\log3+j\log(3/2)+\log m+o(1)$ in $\log Q$. Summing first over $m$ then $j$ costs at most $\beta w^3/6+o(w^3)$ for $\beta=\log3+2\log(3/2)$. Optimizing $t-\beta t^3/6$ gives
$$
       \log R\ge(c-o(1))h^{3/2},\qquad
       c=\tfrac23\sqrt{2/\beta}.
$$
The prime number theorem gives $P\ge(c-o(1))h^{3/2}$. With uncapped valuations, pairwise minimum valuations cover the excess beyond the maximum by pairing every occurrence with a maximal one. This recovers $\log\operatorname{lcm} x_i\ge(c-o(1))h^{3/2}$ unconditionally. For squarefree states both results coincide without ABC.

**[P] Comparison.** The following are simultaneous lower bounds up to positive constants. The term $(\log R)/\log P$ is always available when $P>1$.

| Quantity | Unconditional | Assuming ABC |
|---|---|---|
| $s$ | $u^{3/2}\sqrt{\log u}+h/\log h$ | $u^{3/2}\sqrt{\log u}+h$ |
| $\log R$ and $P$ | $(u\log u)^{3/2}+h$ | $(u\log u)^{3/2}+h^{3/2}$ |

**[P]** For $h=O(u)$ the length terms already dominate the displayed ABC height terms. At $h\asymp\sqrt K$ or $h\asymp K$ the height terms dominate. For a smooth orbit with $P\le y$ we obtain $h\ll y$ unconditionally and $h\ll y^{2/3}$ under ABC. The two-variable count is used for length, never to restrict the size of a moving prime by itself.

## 4. The killed affine walk

### 4.1 What the matrices count

**[P]** Let $m$ be a product of distinct primes at least 5, and $V_m=\{r\bmod m:(r(3r+1),m)=1\}$. Its size is $\prod_{p\mid m}(p-2)$. Define row-source partial permutation matrices
$$
 (P_{m,a})_{rt}={\bf1}_{2^a t=3r+1\bmod m},\qquad r,t\in V_m .
$$
Set $l=\operatorname{ord}_m2$. The following are exact finite formulas, including when $m$ has many factors.
$$
 T_m(z)=\frac{\sum_{a=1}^{l}z^aP_{m,a}}{1-z^l},\quad
 G_m(z)=\frac{1-z}{z}T_m(z),\quad
 B_m(b)=(1-b)P_{m,1}+bP_{m,2}.                                  \tag{7}
$$
Here $0<z,b<1$. The geometric law is $\Pr(a=j)=(1-z)z^{j-1}$. In particular $G_m(1/2)=T_m(1/2)$ uses weights $2^{-a}$. Binary counting uses $T_m^{(2)}(z)=zP_{m,1}+z^2P_{m,2}$ at any $z>0$, or $B_m(z/(1+z))$ after normalization. For any of these matrices $A$ the exact radius is the largest nonnegative zero of $\det(tI-A)$. In particular for $G_m$ take the largest root of
$$
 \det\!\left((1-z^l)tI-(1-z)\sum_{a=1}^l z^{a-1}P_{m,a}\right)=0 .
$$
This specifies the algebraic number at rational weights without numerical eigensolvers. The exact values and bounds below concern survival per odd edge.

**[P]** For $p=5$ the order $1,2,4$ for rows and columns gives
$$
 G_5(1/2)=\frac1{15}\begin{pmatrix}4&8&1\\8&1&2\\1&2&4\end{pmatrix}.
$$
Each row loses one of four exponent classes, with unequal masses. The lethal residue 3 indeed maps to 0 for every gap. At general $p$ a row loses one class modulo $l$ precisely when $-3(3r+1)\in\langle 2\rangle$, otherwise none. At 7 there are only three powers of 2, namely $1,2,4$. For instance $r=1$ loses a class while $r=3$ loses none. An order anomaly changes which rows lose mass. Wieferich lifting concerns prime powers and does not change this prime-level test.

**[P]** On the full field the maps $f_a(r)=(3r+1)2^{-a}$ are permutations. The two compositions of $f_1,f_2$ have equal slope and translations differing by $1/4$. Their quotient generates all translations modulo any $m$ in question. In a finite permutation group inverses are positive powers. Thus every residue can reach 0 by a word of positive probability. With a finite maximum path length, some power of the killed operator has every row sum strictly below one. Consequently each normalized radius is $<1$, including for binary gaps. Deleting just 0 at a prime has the same nonzero spectrum as deleting also $-1/3$, whose row becomes zero. At composite $m$ first delete all nonunits, then the newly zero rows and corresponding columns. The loops at $-1$ with letter 1 and $+1$ with letter 2 give positive lower bounds.

**[P]** For exactly $K$ edges with total $S$ the marked closed count is
$$
 C_m(K,S)=[z^S]\operatorname{tr}T_m(z)^K,\qquad
 C_m(K,S)\le |V_m|\inf_{0<z<1}\rho(T_m(z))^K z^{-S}.              \tag{8}
$$
Use $T^{(2)}$ and $z>0$ for binary gaps. The bound follows from positivity and the sum of eigenvalue powers, including for reducible graphs. A fixed sum has no single probability transition matrix independent of the remaining budget. Equivalently the exact binary coefficient is $[v^{S-K}]\operatorname{tr}(P_{m,1}+vP_{m,2})^K$. For open paths of $K\ge2$ vertices the first $K-1$ vertices must be active. The final one need only be a unit, which is automatic from an active predecessor. Thus the weighted count with a marked starting residue is $\mathbf1^T T_m(z)^{K-2}\mathbf1\cdot z/(1-z)$ for $K-1$ edges. The geometric probability for a uniform initial residue is $\mathbf1^TG_m(z)^{K-2}\mathbf1/m$.

**[P]** At slope $\sigma=S/K$, the normalized exponential upper base per edge for the general alphabet, relative to the unrestricted coefficient on the exponential scale, is
$$
  \frac{\inf_z \rho(G_m(z))z^{1-\sigma}/(1-z)}
       {\sigma^\sigma/(\sigma-1)^{\sigma-1}}.                     \tag{9}
$$
For binary words divide $\inf_{0<b<1}\rho(B_m(b))b^{1-\sigma}(1-b)^{\sigma-2}$ by $(\sigma-1)^{1-\sigma}(2-\sigma)^{\sigma-2}$. These denominators follow from Stirling applied to $\binom{S-1}{K-1}$ and $\binom K{S-K}$. The unsieved minimizers are $z=1-1/\sigma$ and $b=\sigma-1$. Substitution gives an upper bound even without optimizing the killed walk. At any fixed interior slope the loss in the optimized single-prime bound is also $(1+o(1))/p$ by §4.2. Indeed the limiting unsieved objective has a unique interior minimum. For the general alphabet $\rho(G_p(z))$ stays bounded below near 1 uniformly for large $p$, since each row loses at most $(1-z)/(1-z^l)$ and $l\to\infty$. At 0 the letter-1 loop suffices. Binary endpoints follow from the two loops. This confines minimizers to a compact interior interval.

**[R]** Formula (9) is an upper envelope. A trace can vanish for specific contents or have lattice restrictions. A putative decay $\rho_p(1/2)^K$ for the exact ceiling slope ignores both the tilt and the coefficient problem.

**[P] A smaller exact determinant for long orders.** On the units let $E,O$ denote the partial permutation matrices for $r/2,(3r+1)/2$ respectively, omitting nonunits. The unrestricted-gap matrix on units is $(1-z)O(I-zE)^{-1}$ after normalization. Its deleted rows for preimages of zero are zero, so the exact radius is also the largest nonnegative root of $\det(t(I-zE)-(1-z)O)$. Multiplication by $I-zE$ proves the formula. This version uses only two sparse matrices and no order-length sum.

### 4.2 Proof of the prime asymptotic

**[P]** Let $A$ act on functions on the whole field by averaging $f_a$. Write $L_0=\log p$. All estimates below are uniform when the geometric or binary parameter ranges in a fixed compact subset of $(0,1)$. We first prove for some fixed $C,c>0$
$$
 |A^n(x,y)-1/p|\le \exp(-c\lfloor n/L_0^C\rfloor).               \tag{10}
$$
On the character $e_p(tx)=\exp(2\pi i tx/p)$, two letters $(a,b)$ replace the frequency by $9t/2^{a+b}$ with a unit phase. With either order of the letters, conditioning on the unordered pair leaves the frequency unchanged between the two orders. For the pair $\{1,2\}$ the phases differ by $e_p(t/4)$, since the constants are $5/8$ and $7/8$. The absolute value of their average is at most $1-c_1\| (t/4)/p\|^2$, where $t/4$ is taken in the field and the norm is distance to an integer after division by $p$. This distance is at least $|t|_p/(4p)$ with $|t|_p$ the least absolute representative's magnitude. The inequality follows by multiplying that representative of $t/4$ by four.

**[P]** In a block of $n_0=\lceil\log_4 p\rceil+2$ pairs, choose $A_0=O(\log\log p)$ large enough that all letters are at most $A_0$ with probability at least $3/4$, by the geometric tail (take at least 2). Put $\delta=2^{-2A_0-5}$. If every frequency before a pair had magnitude $<\delta p$ on this event, the first $n_0-1$ updates would be integer equalities $2^{a+b}t'=9t$ in least representatives, since the possible difference has absolute value $<p$. They force $4^{n_0-1}\mid t_{\rm initial}$, impossible at nonzero frequency. Thus with probability at least $3/4$ a first large frequency is reached. Its occurrence **before** the next pair is determined by previous unordered pairs. The fresh pair is $\{1,2\}$ with probability bounded below independently of $p$. There is no conditioning on future small letters here.

**[P]** Conditional on the unordered pairs, the phases average independently over their orders because every successive frequency depends only on preceding sums. By the triangle inequality the sum of absolute Fourier coefficients for the block applied to a nonconstant character is at most $1-c_2\delta^2$. All frequencies stay nonzero. Iterate this contraction in Fourier coefficient $\ell^1$ and expand a point indicator, whose nonconstant coefficients have total norm below one. Since $\delta^{-1}$ is at most a power of $L_0$, this proves (10) after enlarging $C$.

**[P]** Short returns have negligible total mass even on a polynomial-in-$L_0$ time interval. Take $j_0=\lfloor c_3\log p\rfloor$. Choose a fixed $B_1$ large enough that the sum of the first $j_0$ letters exceeds $B_1 j_0$ with exponentially small probability in $j_0$ (apply Markov to the product of exponential moments at a sufficiently small positive argument). Then choose $c_3>0$ small enough that $3^{j_0}2^{B_1j_0}<p$. Off the exceptional event, (2) excludes a return from 0 at all times $1,\ldots,j_0$. At time $j_0$, for a fixed sum and a given endpoint there is at most one such word. Indeed $Q$ lies strictly between 0 and $p$, and $Q-3^{j_0-1}$ recovers the first gap by its exact 2-valuation when $j_0>1$. Divide by that power, repeat for the tail, and use the sum for the last gap. Each word has probability $\le q^{j_0}$ for some $q<1$. Summing over $O(j_0)$ sums and the exception gives $\max_y A^{j_0}(0,y)\ll p^{-\eta}$ for some $\eta>0$. Double stochasticity preserves this upper bound for all later times.

**[P]** For real $1-2/p\le t<1$ and large $p$, (10) gives the continued resolvent formula
$$
 ((tI-A)^{-1})_{00}=\frac1{p(t-1)}
     +\sum_{n\ge0}t^{-n-1}\big(A^n(0,0)-1/p\big)
     =\frac1{p(t-1)}+1+o(1).                                    \tag{11}
$$
Indeed the constant mode gives the pole and (10) justifies a convergent geometric series on the complement. Cut the sum at $\lceil L_0^{C+3}\rceil$. All weights before the cutoff are $1+o(1)$ uniformly, the $n=0$ term gives $1+o(1)$, positive-time terms contribute $o(1)$ by the preceding bounds, and (10) makes the weighted tail $o(1)$. This argument also excludes any pole other than 1 on the displayed interval.

**[P]** By the cofactor formula the zeros in (11) are eigenvalues of the matrix deleting 0. For any fixed $0<\epsilon<1$ the expression is positive at $1-(1+\epsilon)/p$ and negative throughout $[1-(1-\epsilon)/p,1)$. It therefore has a zero between those points. The Perron root is real, at least that zero and strictly below one. This proves $p(1-\rho_p)\to1$ for both normalized laws. The proof controls a rare hit directly, without equating the missing row mass to the spectral loss.

### 4.3 Exact finite certificates

**[C]** Entries in the next table are within $10^{-6}$ of the indicated radius. The exact root prescription is (7). The file `spectral.tsv` gives lower and upper integers in units of $10^{-12}$, with width at most 15 such units for each entry here. The columns refer to $G_p(1/2),G_p(37/100),B_p(1/2),B_p(3/5)$ respectively. The second and fourth are rational tilts for use in (8) and (9).

| $p$ | order of 2 | geometric | tilted geometric | binary | tilted binary |
|---:|---:|---:|---:|---:|---:|
| 5 | 4 | .835154 | .867033 | .809016 | .800000 |
| 7 | 3 | .844452 | .830342 | .884646 | .910304 |
| 11 | 10 | .889595 | .871289 | .880095 | .896001 |
| 13 | 12 | .914089 | .921779 | .911370 | .910169 |
| 17 | 8 | .934389 | .934056 | .949289 | .946844 |
| 19 | 18 | .957124 | .963506 | .949634 | .944505 |
| 23 | 11 | .953800 | .952956 | .954810 | .954483 |
| 29 | 28 | .966540 | .969384 | .976303 | .974411 |
| 31 | 5 | .966516 | .966341 | .964700 | .963215 |
| 37 | 36 | .973145 | .972551 | .977770 | .980980 |
| 41 | 20 | .974729 | .975248 | .974605 | .973321 |
| 43 | 14 | .975033 | .975291 | .976512 | .975514 |
| 47 | 23 | .977552 | .976776 | .976431 | .976400 |
| 53 | 52 | .980051 | .979693 | .979582 | .979594 |
| 59 | 58 | .982046 | .981816 | .983336 | .983962 |
| 61 | 60 | .982229 | .982003 | .981640 | .981502 |
| 67 | 66 | .984220 | .983734 | .983719 | .983594 |
| 71 | 35 | .985218 | .985742 | .985531 | .986399 |
| 73 | 9 | .986535 | .986662 | .987313 | .986818 |
| 79 | 39 | .986964 | .986691 | .986134 | .986117 |
| 83 | 82 | .987302 | .987134 | .986829 | .986707 |
| 89 | 11 | .988921 | .988652 | .987873 | .987839 |
| 97 | 48 | .989502 | .989637 | .989580 | .989884 |
| 101 | 100 | .989846 | .989725 | .990627 | .990867 |

**[C]** Here are joint results for all primes from 5 through the indicated cutoff. Single decimals have error below $10^{-6}$. Brackets are outward bounds. The final binary row uses projection to the preceding sieve for the upper bound and the fixed loops for the lower bound. The last geometric row at $1/2$ also incorporates the letter-1 loop. Additional tilts are in the data file.

| Cutoff | Active states | $G(1/2)$ | $G(2/3)$ | $B(1/2)$ | $B(3/5)$ |
|---:|---:|---:|---:|---:|---:|
| 7 | 15 | .688060 | .678420 | .707106 | .721110 |
| 11 | 135 | .607834 | .608492 | .637647 | .671205 |
| 13 | 1,485 | .563235 | .555672 | .602731 | .647053 |
| 17 | 22,275 | .520889 | .518310 | .562744 | .612214 |
| 19 | 378,675 | [.500000,.513400] | .493425 | [.5,.562745] | [.6,.612215] |

**[P] [C]** At the ceiling slope $\lambda=\log_2 3$ the upper bases in (8) for cutoffs 17 and 19 are respectively below $1.64$ and $1.55$, using $z=9/20$ and $1/2$. The replay checks with $1.584<\lambda<1.585$ by integer powers. For the ceiling the rounding costs at most $z^{-1}$, independent of $K$. Projection is valid because every surviving path projects to a surviving path for the smaller sieve at the same letters, with the same weight. Taking maximum row sums of powers and then roots proves monotonicity.

**[P] Verification principle.** The replay uses positive integer test vectors $v$ with entries at most $2^{55}$. Componentwise $l v\le Av\le u v$ implies $l\le\rho(A)\le u$ by iteration and the weighted maximum norm. Minima and maxima of successive certificates may be intersected. Normalized substochastic matrices already have upper bound 1. For binary matrices the program deletes edges between strongly connected components, which preserves the eigenvalues by block triangularity. It checks each diagonal block and takes the maximum. Adding part of the previous vector during iteration affects only selection of the next test vector. The final inequalities always use the original weights on the diagonal blocks.

**[P]** For the geometric computation extend $v$ by zero off the active set and put $g(t)=(1-z)v(t)+z g(t/2)$ on units. Then $(G_m v)(r)=g((3r+1)/2)$. Sweep each doubling orbit, starting from zero 144 updates before the first requested value. Each integer division rounds down. The missed tail plus rounding error is bounded by $2^{55}(7/10)^{144}+10/3<5$ at all tested parameters. Thus a computed integer $w$ brackets the exact coordinate in $[w,w+5]$ (binary uses $[w,w+1]$). Outward ratios use widened integer products. No floating-point convergence decision certifies an entry.

## 5. Shared letters, closure and the finite-sieve obstruction

**[P]** With $m=\prod_{5\le p\le y}p$, the same gap must be read at each prime. In CRT order,
$$
                T_m(z)=\sum_{a\ge1}z^a\bigotimes_{p\mid m}P_{p,a}.
$$
The tensor product of the individual averages would draw new letters independently for each prime. Exact independence holds for the starting residues conditioned on a fixed open word and uniform initial CRT class. It does not hold for the survival events averaged over words.

**[C] [R]** Even at 35 the geometric joint radius is below the product of the two geometric marginal radii. Conversely, survival at large cutoffs has fixed-loop lower bounds which every product tending to zero must eventually violate. Through 101 the products of the marginal rates at $1/2$ and $37/100$ lie respectively in $[.352660963,.352660964)$ and $[.357770037,.357770038)$. At the latter tilt the product is in $[.354420393,.354420394)$ through 103 and $[.350946116,.350946117)$ through 107. It crosses $(1-z)z^{\lambda-1}$ at 107. This arithmetic check applies only to the independent model.

**[P] Closure.** For each prime with $p\nmid D$ there is precisely one fixed starting residue $Q_{0,K}/D$. It survives precisely when none of the rotated numerators vanishes. At $p\mid D$ the affine map is a translation. There are no fixed points unless $p\mid Q_{0,K}$, in which case all $p$ starting residues are fixed before imposing avoidance. The number surviving is $p-\nu_p$, where $\nu_p$ counts distinct preimages of zero at the $K$ observed times. For one word multiply the numbers of admissible starting residues by CRT. Summing gives the trace in (8). Replacing each positive multiplicity by 1 counts unmarked rooted words. The two totals differ by at most a factor $|V_m|$ but either may be zero.

**[C]** Exact counts at three signatures are shown as unmarked / marked, including repetitions. The last column uses the binary alphabet at $(12,20)$. The file `content.out` includes each individual prime through 101, every prefix product through 29 starting at 5, and both alphabets at all three signatures. The general unsieved counts are 31,824, 75,582 and 5,311,735.

| Sieve through | $(12,19)$ | $(12,20)$ | $(17,27)$ | Binary $(12,20)$ |
|---:|---:|---:|---:|---:|
| 5 | 4536 / 4536 | 9708 / 11394 | 341649 / 358479 | 54 / 54 |
| 7 | 288 / 288 | 858 / 1026 | 9588 / 10081 | 54 / 54 |
| 11 | 48 / 48 | 180 / 204 | 918 / 986 | 24 / 24 |
| 13 | 0 / 0 | 72 / 84 | 357 / 391 | 12 / 12 |
| 17 | 0 / 0 | 24 / 24 | 85 / 85 | 0 / 0 |
| 19 | 0 / 0 | 12 / 12 | 34 / 34 | 0 / 0 |
| 23 | 0 / 0 | 12 / 12 | 0 / 0 | 0 / 0 |
| 29 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |

**[P] [C]** The first signature has negative $D$, so it tests the automaton only. For instance at the single prime 23 it has 1,404 surviving words and 18,348 marked paths. At $(17,27)$ the binary count already vanishes at 5. The enumeration takes the lexicographically first rotation in each necklace and weights it by its least period. Each rotated numerator is updated by $2^{a_i}Q_{i+1,K}=3Q_{i,K}+D$. The replay also computes selected traces independently by summing paths with remaining letter budgets.

### 5.1 Why every finite sieve leaves exponential room

**[P]** Let $l=\operatorname{ord}_m2$. At $r=-1$ all letters $1+jl$ with $j\ge0$ are loops. Therefore for all $0<z<1$ and $\sigma>1$,
$$
   \frac{z^{1-\sigma}}{1-z^l}
   \le \rho(T_m(z))z^{-\sigma}
   \le \frac{z^{1-\sigma}}{1-z}\min_{p\mid m}\rho(G_p(z)).
                                                                    \tag{12}
$$
The left side tends to infinity at both endpoints, with minimum $(1+c)^{1+c}/c^c>1$ for $c=(\sigma-1)/l$ by setting $v=z^l$. Thus **no finite modulus can make this coefficient bound subunit**. At $z=1/2$ the raw radius is already below one for every nonempty sieve. The missing factor in an extinction inference is $z^{-S}$.

**[P] Stronger word-level counterexample.** Fix $m$ once and for all and put $b=\operatorname{lcm}(\operatorname{ord}_m2,\operatorname{ord}_m3)$. Infinitely many $K\equiv1\bmod b$ have $S=\lceil\lambda K\rceil\equiv1\bmod b$ and $1/4<S-\lambda K<3/4$. Indeed the fractional parts of $\lambda n+\lambda/b$ are dense by irrational rotation, applied to $K=bn+1$ and the open interval $(1/(4b),3/(4b))$. Here $D\equiv-1\bmod m$. Use $a_i=1+l e_i$ with nonnegative integers $e_i$ of sum $H=(S-K)/l$. Every such word fixes $-1$ uniquely modulo $m$, including at every rotation. There are exactly $\binom{K+H-1}{H}$ such words and their exponential base tends to the lower base in (12). Words of proper period dividing $K$ contribute at most $K$ times the largest count with both $H,K$ divided by a common factor at least 2, exponentially smaller by Stirling.

**[P]** One can also force bounded discrepancy and primitivity together. Set $e_0=2$. On the remaining $K-1$ sites take consecutive floor differences of slope $(H-2)/(K-1)$, so every other entry is zero or one. For large $K$ this slope tends to $(\lambda-1)/l\in(0,1/2)$ since $m$ contains at least one prime $\ge5$ and $l\ge3$. Ones are isolated, so linearly many disjoint pairs $10$ can be independently left alone or changed to $01$. The unique 2 makes every resulting cyclic word primitive. Each swap changes any one prefix count by at most one, and only one pair can straddle that cut. Hence $A_j-j S/K=O_m(1)$, also on rotations by subtraction. The identity
$$
      \frac{Q_{i,K}}D=
      \frac{\sum_{j<K}2^{A_j-\lambda j}}{3(2^{S-\lambda K}-1)}
$$
puts every rational state between $c_m K$ and $C_m K$ with positive constants. Each is odd in the sense of having odd numerator and denominator, and is a unit at every sieve prime. At most $O_m(K)$ such rooted words can be actual integer cycles since an integer start determines its entire word. Exponentially many therefore fail integrality despite satisfying these local tests.

**[C]** For $m=35$ a direct floor-word example with letters 1 and 13 has $(K,S)=(61,97)$, $D\equiv-1\bmod35$, $Q\equiv1\bmod35$, and reduced denominator $31\,282\,850\,202\,880\,064\,644\,204\,601\,069$. It is a modular survivor only.

**[P]** For open words, the final condition $3^Kx+Q_{0,K}\equiv2^S\bmod 2^{S+1}$ specifies one odd starting class. Solving backward in the affine equalities shows that all earlier valuations are exact. Equivalently one may first lift the last odd value and work back one letter at a time. This class and $x\equiv-1\bmod m$ have infinitely many common positive representatives. The word can be made to occur entirely above any fixed floor. More simply $x=2^{K+1}m-1$ realizes $K$ successive gaps of 1 with every vertex congruent to $-1\bmod m$. Thus no length bound depending only on $y$ holds for arbitrary positive rough segments.

**[R]** These finite witnesses can change the initial integer at every depth. Neither compactness in the 2-adics nor exponential multiplicity of rational cycles yields a single escaping positive integer. The equivalence needed for integer closure is $D\mid Q_{0,K}$ along with positivity. CRT survival at a fixed set does not impose it.

## 6. Integer bounds, sieve levels and the binary exception

### 6.1 From residue weights to counts of starts

**[P]** Let $F(B,K,y)$ count odd positive starts at most $B$ whose first $K$ odd states have no prime divisor in $[5,y]$. Here repetitions of 1 are allowed. For $m$ any subproduct of the sieve primes and $0\le t\le K-1$, take the shortcut matrices $E:r\mapsto r/2$ and $O:r\mapsto(3r+1)/2$ on the units modulo $m$, dropping edges leaving the units. Then for $t\ge1$
$$
 F(B,K,y)\le
 \left(\left\lfloor\frac{B-1}{2^t m}\right\rfloor+1\right)
            \mathbf1^T O(E+O)^{t-1}\mathbf1 .                    \tag{13}
$$
Each $t$-bit shortcut parity string fixes one class modulo $2^t$. Inductively, changing the input by $2^j$ preserves the first $j$ bits and changes the result by an odd factor, giving both next bits. Intermediate halvings preserve odd-prime avoidance. The first bit must be odd, and CRT combines the two classes. The same argument works when all observed vertices must also stay below $B$.

**[P]** If $\rho(T_m(z))<1$, then $\sum_{t\ge0}z^t(E+O)^t$ converges entrywise. To see this, split words uniquely into initial even steps and blocks $O E^{a-1}$. The block matrix on units has zero rows off $V_m$ and restriction (7) on $V_m$, so it has the same nonzero spectrum. The initial even series converges for $z<1$. This gives a constant $C_{m,z}$ such that
$$
        F(B,K,y)\le C_{m,z}(B2^{-t}+1)z^{-t}.
$$
Take $t=\min(K-1,\lfloor\log_2 B\rfloor)$. The critical value for this method is the positive solution of $\rho(T_m(z))=1$, equivalently $z=1/\rho(E+O)$ by the same series decomposition. Monotonicity is strict by comparing the powers of $z$ termwise and using the positive loop.

**[C] [P]** At the six primes through 19, $\rho(G_m(2/3))\le493425793769/10^{12}<1/2$. Thus $\rho(T_m(2/3))<1$ and
$$
                 F(B,K,y)\ll B(3/4)^{\min(K-1,\lfloor\log_2 B\rfloor)}
                            \quad (y\ge19).                      \tag{14}
$$
In particular at and beyond the stated horizon this is $O(B^{\log_2(3/2)})$. Every all-prime path stays rough up to its first prime $\le19$. Each of those primes reaches 1 in a bounded number of steps by the verified small-start scan. Deleting a fixed number of final vertices therefore suffices for the same bound on all-prime starts, with an enlarged constant. This also bounds the number of starts $\le B$ on any collection of entirely rough cycles or infinite rough orbits.

**[P]** A second, finite bound captures arbitrary $y$ and small $K$. For a fixed word of $k-1$ gaps, $1\le k\le K$, of total $A$, write $x=x_*+2^{A+1}n$ for its unique cylinder, $1\le x_*<2^{A+1}$. Let $L$ be its number of starts in $[1,B]$. At each sieve prime let $\nu_p$ be the number of distinct zeros of the $k$ affine states as functions of $n$. Each slope is invertible modulo $p$. If $\nu_p=p$ the word contributes zero. Otherwise for any chosen subproduct $m$ its contribution is at most
$$
                  \left\lceil L/m\right\rceil
                     \prod_{p\mid m}(p-\nu_p).                  \tag{15}
$$
For a full period this is exact. The $\nu_p$ can be much smaller than $k$ because zeros may coincide.

**[P] A quadratic sieve with explicit remainder.** For $Z\ge1$ let $\mathcal D$ consist of the squarefree $d\le Z$ composed of the sieve primes. Put $\nu(d)=\prod_{p\mid d}\nu_p$ and
$$
 \mathcal G=\sum_{d\in\mathcal D}\prod_{p\mid d}\frac{\nu_p}{p-\nu_p}.
$$
Another upper bound for the contribution is
$$
             L/\mathcal G+
        \mathcal G^{-2}\left(\sum_{d\in\mathcal D}
              d\prod_{p\mid d}\max(1,\nu_p/(p-\nu_p))\right)^2 . \tag{16}
$$
Indeed put $g_p=\nu_p/(p-\nu_p)$, and let $f_p$ equal $g_p$ on allowed residues and $-1$ on excluded ones. This has mean zero and second moment $g_p$. Write $f_d=\prod_{p\mid d}f_p$, with $f_1=1$. By CRT these functions are orthogonal in the mean over a full common period. On survivors $\sum_{d\in\mathcal D} f_d=\mathcal G$, so the square of the sum divided by $\mathcal G^2$ majorizes the survivor indicator. For each product $f_d f_e$ the full-period mean is nonnegative. The final incomplete period has length at most $de$ and each summand has absolute value bounded by the two products of maxima in (16). Summing gives (16).

**[P]** To make the bounds finite, sum the minimum of $L$, (15) and (16) over words with $A\le H$ and add at most
$$
 \left\lceil B/2^{H+1}\right\rceil
       \sum_{j=0}^{k-2}\binom Hj
$$
for the tail. A longer sum means the next $H$ shortcut bits after the initial odd bit contain at most $k-2$ odd bits. One may minimize over $k,H,Z$ and the selected primes and combine with (13).

**[P] Fixed length corollary.** For each fixed $k\ge1$ and $y\ge5$,
$$
           F(B,k,y)\ll_k B/\log^k(2+\min(y,B)).
                                                                    \tag{17}
$$
Here are details for uniformity in the word. Use $H=\lfloor(\log_2 B)/4\rfloor$, $Z=B^{1/12}$. Retain only primes $p>2k$ in (16). Its remainder is $O(Z^4)$ per word. For primes outside the divisors of $\Delta=\prod_{i<j} Q_{i,j-i}$ the $k$ roots are distinct by (2). Moreover $\log(2\Delta)\ll_k A+1$. For $Y=\min(y,Z^{c_k})$, consider the full Euler product for the good primes up to $Y$ with local terms $1+k/(p-k)$. Viewing its normalized terms as a probability on squarefree products, the expected log product is $\sum k\log p/p\ll k\log(2Y)$ by the prime number theorem and partial summation. Choose $c_k>0$ sufficiently small. For large $B$ at least half the mass lies at $d\le Z$ by Markov's inequality. The full product before deleting divisors of $\Delta$ is $\gg_k\log^k(2Y)$ by Mertens' product theorem. The deleted factors cost at most $(2+A)^{O_k(1)}$, since there are $O_k(1+A)$ such primes and the sum of reciprocals of any $j$ distinct primes is at most $1+\log(j+1)$. Thus $1/\mathcal G\ll_k(2+A)^{O_k(1)}/\log^k(2Y)$. There are only polynomially many words per $A$ for fixed $k$, $L\le B/2^{A+1}+1$, and the tail and total remainders are $o_k(B/\log^k B)$. This proves (17), including $k=1$ by the empty word. For all-prime paths one may take the sieve up to $B^{1/4}$ and add $O_k(B^{1/4}(1+\log B)^k)$ exceptional starts. Indeed a small observed prime and a word of length at most $k-1$ determine at most one start, and each letter is $O_k(1+\log B)$ from forward growth. No uniformity as $k$ grows is asserted.

### 6.2 Length and the minimum

**[P]** Let $M$ be the least state of a nontrivial cycle. Telescoping gives
$$
 0<S\log2-K\log3=\sum_i\log(1+1/(3x_i))\le K/(3M).
$$
By [Rhin's estimate quoted by Waldschmidt, PDF p. 106](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=106), for integer coefficients $b_0,b_1,b_2$ with $B'=\max(|b_1|,|b_2|)\ge2$, the nonzero form in $1,\log2,\log3$ has absolute value at least $(B')^{-13.3}$ and for sufficiently large $B'$ at least $(B')^{-7.616}$. Apply it to $(0,S,-K)$, with $K\le S\le2K$. Thus $M\le K(2K)^{13.3}/3$ always and $M\le K(2K)^{7.616}/3$ eventually. A rough cycle has $M>y$ because $M>1$ is prime to 6. In particular these are unconditional, if coarse, extinction cutoffs in $y$ as a function of $K$. An all-prime cycle is rough for $y<M$.

**[R]** The direction is a lower bound on $K$ at given $M$ or $y$. It gives no upper bound on $K$ at fixed $M$ or fixed $y$. For a cycle of maximum $X$, (14) gives $K\ll X^{\log_2(3/2)}$ if it is 19-rough, and (1) gives an independent length bound in terms of its prime support. Counting small starts cannot be multiplied across rotations as if all $K$ states were $\le M$.

**[C] [P] Binary restriction.** For $m=5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot31$ the replay recomputes the earlier switch certificate. Set $D_a(0)=V_m$ and
$$
             D_a(j)=\bigcup_{r\ge1} P_{m,a}^{-r}D_{3-a}(j-1)
$$
where inverse images follow active edges only. A start in $D_a(j)$ permits $j$ switches beginning with $a$, since the final active vertex always permits one further edge to a unit. Conversely cutting at the first switch proves necessity. The preimage union is evaluated by propagating new bits backward to stabilization. Each of the 7,952,175 coordinates for the first seven primes carries a 29-bit subset for 31. The two counts at $j=72,73,74$ are $(4,2),(0,2),(0,0)$. One starting class for 73 switches is $544411719\bmod1152646495$.

**[P]** A mixed closed binary word could be repeated to give arbitrarily many switches. Thus every cyclic strongly connected component uses just one label and is a permutation cycle. Both labels have fixed loops. For every sieve containing these primes,
$$
       \rho(B_m(b))=\max(b,1-b),\qquad
       \rho(T_m^{(2)}(z))=\max(z,z^2).
$$
Every trace coefficient with $K<S<2K$ in the binary alphabet is exactly zero. This is a concrete instance where even the optimized upper envelope can miss exact extinction. In positive integers a constant letter 1 grows and a constant letter 2 strictly decreases above 1. Hence there is no nontrivial binary rough cycle. An infinite rough binary path is eventually constant. Infinite ones would require $2^r\mid x+1$ at their start for all $r$ since the shifted state multiplies by $3/2$. Infinite twos force 1. This excludes binary rough divergence as well.

**[P]** On an unrestricted rough cycle with $y\ge31$ let $J$ count letters $\ge3$. Removing these cuts the other letters into at most $J$ binary paths. Each has at most 74 runs. A run of ones starting at $x$ has length at most $\log_2(x+1)$ and a run of twos has length at most $\frac12\log_2(x-1)$ by the two exact shifted recurrences. Therefore
$$
             J\ge\frac K{1+74\log_2(X+1)}.                        \tag{18}
$$
On an open path replace the number of binary pieces by $J+1$ and exclude the terminal fixed point. In particular any rough divergent orbit needs infinitely many large gaps. For a purely binary segment starting at $x>1$, each run changes $x+1$ by at most a factor $(3/2)^r$ over $r$ steps. Thus its length is $O(\log(x+1))$ by iterating the run bound at most 74 times. The orders of growth for runs cannot be improved to a constant by a finite sieve.

**[R]** A superlinear bound on circuit or word complexity is compatible with the unrestricted alphabet here. In particular the construction in §5.1 has a positive density of letters $1+l$ for fixed $m$. A proof for all-prime cycles would need a further arithmetic restriction on such large gaps or on the denominator, beyond this finite graph.

## 7. Perfect powers, powerful states and bounded factor counts

### 7.1 An unconditional restriction on arbitrary mixed powers

**[P]** Call a nonunit state a perfect power if it has some expression $u^m$ with $u,m\ge2$. No common exponent is assumed. For every fixed $A\ge2$, only finitely many all-perfect-power cycles can contain even one state that is an $m$th power with $2\le m\le A$. In an all-perfect-power divergent tail, after deleting a finite initial part **every available exponent must exceed $A$**. These claims allow arbitrarily large valuations $a_i$.

**[P] Proof by using the incoming edge.** Write $3u^n+1=2^a v^m$ with the target exponent $m$ fixed, $n\ge2$ arbitrary and $u,v>1$. Absorb $2^{\lfloor a/m\rfloor}$ into $v$ and set $r=a\bmod m$. This leaves finitely many polynomials
$$
                    u^n=f_r(V)=(2^r V^m-1)/3 .
$$
Each has $m\ge2$ simple complex roots. The [Schinzel–Tijdeman theorem, Theorem 6 in Tijdeman's ICM account](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1978.1/ICM1978.1.ocr.pdf#page=385) bounds $n$ for such a fixed rational polynomial and integer $V,u$ with $|u|>1$. For each resulting $n$, apply [Bérczes, Evertse and Győry, *Publ. Math. Debrecen* 82 (2013), Theorems 2.1 and 2.2](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4) to $2^r V^m-1=3u^n$ over $\mathbb Q$ with just the infinite place. The integral polynomial has nonzero discriminant and fixed nonzero multiplier 3. For $n\ge3$ its degree is at least 2 and for $n=2$ it is at least 3 unless $m=2$. Thus the solutions, hence the original edges by extracting the odd part of $V$, form a finite set except possibly for square to square.

**[P]** For an odd square $u^2$, the next gap is exactly 2 by reduction modulo 8. Three consecutive squares would give $16w^2-9u^2=7$ and $(4w-3u)(4w+3u)=7$, forcing $u=w=1$. Thus after a nontrivial square-to-square edge in an all-power tail or cycle the next state must have exponent $n\ge3$. If the middle state is $v^2$ this gives $(3v^2+1)/4=w^n$. The same fixed-polynomial exponent theorem and fixed-$n$ height theorem apply to $3v^2+1=4w^n$. This bounds the exceptional middle states too. Distinctness on the tail and determinism from each state prove both assertions. The argument does not bound the starting state of a finite chain whose last edge is an isolated Pell edge.

**[P] Consequences.** With all exponents from a fixed finite set, divergence is impossible and at most finitely many cycles are possible. More generally, for any $\epsilon>0$, on an all-power divergent tail one has $\sum_i x_i^{-\epsilon}<\infty$. In fact the sum over all $u^n$ with $u\ge2$ and $n\ge A>1/\epsilon$ is bounded by $\sum_{u\ge2}u^{-A\epsilon}/(1-u^{-\epsilon})<\infty$. For cycles the same bound is uniform outside a finite exceptional family, for each fixed $\epsilon$. Hence $N\le X^\epsilon O_\epsilon(1)$ for every $\epsilon>0$, so the maximum outruns every fixed polynomial in length. This is a maximum bound, with no claim of monotone pointwise growth.

**[P] Common exponent.** If all states are squares they decrease above 1. If every state is an $m$th power for one $m\ge3$, a gap 1 or 2 would give $|2^a v^m-3u^m|=1$. For each of these coefficients $(v,u)=(1,1)$ is already a positive solution in absolute value. [Bennett, *J. reine angew. Math.* 535 (2001), Theorem 1.1](https://personal.math.ubc.ca/~bennett/B-Crelle2.pdf) permits at most one for fixed positive coefficients and exponent at least 3. Hence all nontrivial edges in this class shrink. In fact any gap 1 or 2 forbids a common divisor $\ge3$ of the two exponents. This proves nonexistence for a common exponent and leaves the mixed unbounded case distinct.

### 7.2 Powerful and squarefree states

**[P]** A powerful integer is one in which every prime divisor occurs to exponent at least 2. Such integers have the unique form $u^2v^3$ with $v$ squarefree, obtained by putting every odd exponent's prime in $v$. Up to $B$ there are $O(\sqrt B)$, by summing $\sqrt B/v^{3/2}$. Thus an all-powerful distinct list has $X\gg N^2$. If the possible squarefree $v$ are confined to any fixed finite set, there is also a finiteness obstruction.

**[P]** Indeed three successive such states $x_0,x_1,x_2$ with two fixed gaps produce a cubic polynomial in $x_0$ by multiplying the three affine numerators from (2), including the identity form. Their roots are distinct. The product equals $2^{2a_0+a_1}(v_0v_1v_2)^3(u_0u_1u_2)^2$, so Theorem 2.2 just cited bounds $x_0$ for each choice of the two gaps and the three $v_i$. On cycles the gap budget $\le2K$ ensures two adjacent gaps both $\le4$ on at least $K/5$ starting positions, by deleting at most $2(2K/5)$ positions. The same estimate up to $O_{x_0}(1)$ holds on long fixed-start prefixes. Consequently bounded $v$ permits only finitely many cycles and no divergent tail. More generally, states in any finite collection of square classes have density tending to zero on distinct long cycles and on fixed divergent trajectories. To prove this, partition into blocks of $r$ states and discard blocks with any internal gap $>A$. Outside them three such states at any prescribed sites have the same cubic argument, with only finitely many patterns. Their starting states are distinct, so only finitely many retained blocks have three. The upper density is at most $2/r+O(r/A)$, and taking $A$ then $r$ large proves the assertion.

**[P] Under ABC.** The argument of (6) on fixed-length groups, now over the entire cycle or prefix, shows
$$
        \frac1N\sum_i\left(1-\frac{\log\operatorname{rad}x_i}{\log x_i}\right)
                     \longrightarrow 0 .                        \tag{19}
$$
Distinct cycles have minima tending to infinity because a fixed state has only one future. On a divergent trajectory discard an initial segment. Within each retained group log heights differ by $O_{r,A}(1)$, so (6) bounds the sum of deficits by $1+1/r+o(1)$. Discarded groups have proportion $O(r/A)+O(r/N)$. This proves (19) by the same order of limits. A powerful state above 1 has deficit at least $1/2$. Thus powerful states have density zero under ABC, implying finitely many entirely powerful cycles and no entirely powerful divergent tail. This includes variable-exponent perfect powers. The exceptional finite set has not been emptied.

**[P]** Conversely there are arbitrarily long strictly increasing squarefree segments avoiding any prescribed finite sieve. For $k$ states use $x_j=3^j2^{k-j}t-1$ for $0\le j<k$. The gaps are exactly 1. Restrict $t$ to multiples of the sieve product, so every displayed state is $-1$ modulo it. All coefficients are even and every odd prime dividing a coefficient causes no square obstruction for that form. For each remaining prime the forbidden classes modulo $p^2$ number at most $k$, and the zero class for the parameter always survives. Thus the finite CRT densities have positive product bounded away from zero for fixed $k,y$, since $\sum_p k/p^2<\infty$. For the remaining parameter up to $U$, primes $p>Z$ remove at most $O_{k,y}(U/Z+\sqrt U)$ choices by summing $U/p^2+1$ up to $O_{k,y}(\sqrt U)$. Choose $Z$ large, then $U$ large. This proves the assertion without a prime-tuple conjecture.

**[P]** If instead $\Omega(x_i)\le R_0$ counts prime factors **with multiplicity**, then
$$
        N\le\binom{s+R_0}{R_0},\qquad X\le P^{R_0}.
$$
The first inequality counts nonnegative exponent vectors of sum at most $R_0$. Hence for fixed $R_0$, $s\gg_{R_0} N^{1/R_0}$ and $P\gg_{R_0}N^{1/R_0}\log N$, as well as $P\ge X^{1/R_0}$. For primes $s=N$ and $P=X$ exactly. Squarefree states need not have bounded $\Omega$, and bounded $\Omega$ need not imply squarefreeness.

**[H] [R]** The increasing forms above are also admissible for simultaneous primality because parameter zero survives modulo every prime and their roots are distinct. The prime-tuples conjecture would yield arbitrarily long prime segments. This inference is conditional and would still say nothing about closing a cycle.

## 8. Exact census and controls

### 8.1 Longest consecutive chains

**[C]** Starts are all five million positive odd integers below $10^7$. Length counts odd vertices before 1. The first pair of columns allows arbitrarily high later vertices. The second pair requires every vertex to stay below $10^7$. Each witness is the least maximizing start. The prime test includes 3. The rough test ignores divisors 2 and 3 and tests every prime from 5 through $y$ inclusive.

| Condition | Length | First start | In-box length | First start |
|---|---:|---:|---:|---:|
| Prime | 13 | 2312267 | 13 | 2312267 |
| $y=5$ | 67 | 1735707 | 59 | 6469849 |
| 7 | 34 | 3183387 | 34 | 5524761 |
| 11 | 31 | 4143571 | 31 | 4143571 |
| 13 | 23 | 7483907 | 22 | 1403247 |
| 17 | 21 | 2712471 | 21 | 2712471 |
| 19 | 20 | 4298669 | 18 | 5877009 |
| 23 | 18 | 1209001 | 18 | 5877009 |
| 31 | 18 | 1209001 | 18 | 5877009 |
| 61 | 15 | 3790359 | 15 | 3790359 |
| 83 | 14 | 3719091 | 14 | 3719091 |
| 97 | 13 | 8601121 | 12 | 4190929 |
| 101 | 12 | 4190929 | 12 | 4190929 |
| 120 | 12 | 4190929 | 12 | 4190929 |
| 500 | 10 | 3922687 | 10 | 4554611 |
| 1000 | 10 | 6068009 | 9 | 1349207 |
| 10000 | 9 | 1349207 | 9 | 1349207 |

**[C]** The entire prime record is
$$
2312267,\ 3468401,\ 2601301,\ 7621,\ 1429,\ 67,\ 101,\
19,\ 29,\ 11,\ 17,\ 13,\ 5 .
$$
The successor is 1. The two independent box scans give a single maximizing start. The two maximizers for $y=5$ with unbounded continuation include a start divisible by 3, which is allowed here.

**[P] [C]** For every real $y\ge5$, the `envelope` rows in `chains.out` determine the answer. For length $j$ store the maximum over starts of the minimum prime divisor $\ge5$ seen in that prefix, using $2^{64}-1$ as an infinity sentinel. Missing lengths within a plateau share its right endpoint's value. Take the largest $j$ whose value strictly exceeds $y$, treating the sentinel as infinity. Scanning may stop once 5 has appeared and primality has failed, since all further lengths then fail every cutoff. Modes 0 and 1 are as above, and 2 and 3 include terminal 1 once. The `chain` rows give mode, cutoff (0 for primality), length, first start and number of ties. If repeated 1 is allowed, there is no finite maximum for roughness, even starting from 1 alone.

**[C]** For other conditions with every nonunit vertex inside the box the maxima are as follows. A smallest-prime-factor sieve computes exponent minima, maxima, gcd and sum at every odd integer. A condition remains valid exactly until its first failed bit or an exit. This tests all consecutive chains by starting at every vertex.

| Family | Length | First start | Ties |
|---|---:|---:|---:|
| Perfect powers | 2 | 225 | 3 |
| Powerful | 2 | 225 | 3 |
| Squarefree | 74 | 3775163 | 1 |
| $\Omega\le1$ | 13 | 2312267 | 1 |
| $\Omega\le2$ | 40 | 2654989 | 3 |
| $\Omega\le3$ | 115 | 2991147 | 2 |
| $\Omega\le4$ | 150 | 8644249 | 1 |
| $\Omega\le5$ | 158 | 5249505 | 1 |

**[C]** For instance $225=15^2\to169=13^2\to127$. The ordinary-delay calculation inducts in order of starting integer by running each new odd start to its first strict drop. The maximum encountered unhalved numerator is $60\,342\,610\,919\,632$. The loop bounds and overflow checks are assertions, so their failure cannot silently truncate an orbit. Outside the box prime tests use trial division by the sieve primes through the square root, with failure if the list is exhausted.

### 8.2 Integer cycles and record delays

**[C]** The following rows use $qx+d=2^a x'$. The two prime columns are the least and greatest prime divisors of the whole odd-state product. The final column is the maximum of the individual $\Omega$ values. Only key rows are printed here. The file `cycles.tsv` contains all rows, including fixed points, scaled cycles and all 16 listed minima at $d=-467$ of signature $(53,84)$.

| $q,d$ | Minimum | $K,S$ | Least prime | $P$ | $s$ | Max $\Omega$ |
|---|---:|---:|---:|---:|---:|---:|
| $3,-1$ | 5 | 2,3 | 5 | 7 | 2 | 1 |
| $3,-1$ | 17 | 7,11 | 5 | 61 | 8 | 2 |
| $3,5$ | 19 | 3,5 | 7 | 31 | 3 | 2 |
| $3,5$ | 23 | 3,5 | 23 | 37 | 3 | 1 |
| $3,5$ | 187 | 17,27 | 7 | 2081 | 21 | 2 |
| $3,5$ | 347 | 17,27 | 7 | 2549 | 23 | 3 |
| $3,29$ | 3811 | 41,65 | 5 | 2277097 | 58 | 4 |
| $3,29$ | 7055 | 41,65 | 5 | 700919 | 57 | 4 |
| $3,343$ | 177337 | 94,149 | 5 | 31417721 | 136 | 4 |
| $3,-467$ | 436099 | 53,84 | 5 | 278886919 | 92 | 7 |
| $5,1$ | 1 | 2,5 | 3 | 3 | 1 | 1 |
| $5,1$ | 13 | 3,7 | 3 | 83 | 4 | 2 |
| $5,1$ | 17 | 3,7 | 3 | 43 | 3 | 3 |

**[C]** The input inventory is the union of 8,738 distinct $(d,M,K,S)$ rows from the earlier global-divisibility scan, an independent exhaustive minimum sweep of 2,148 rows for $0<|d|\le499$, $(d,6)=1$, $M\le50000$, $K\le1500$, and three $5x+1$ cycles. The sweep tries each admissible minimum and stops on first weak descent or the period cap. Every imported row is regenerated from the minimum, checking positive odd states, exact divisions, strict inequality above the minimum at all intermediate positions, and exact return and sum. The union has 10,335 rows. Among its 9,941 tripling rows with $K>1$, 2,475 are entirely squarefree, 35 entirely prime, and one entirely powerful. The last is the scaled $3x+425$ pair $25,125$. The longest entirely prime row has $K=10$ at $3x+145$ from 23.

**[R]** These totals include scalings and describe the specified finite inventory. No completeness is claimed for arbitrary offsets, all rational necklaces or all integer cycles outside the stated ranges. The replay verifies each supplied minimum but does not repeat the full earlier search for missing minima outside the new sweep.

**[C]** Delay counts ordinary steps to first reaching 1. The odd-state statistics omit 1 and initial halvings. The input table is the 148-entry [OEIS A006877 data file](https://oeis.org/A006877/b006877.txt) credited there to the delay-record computations. The replay independently finds all 54 strict ordinary-delay records through $10^7$ and checks that the input agrees in that range. Beyond it the orbits and strictly increasing delays are checked, with record status supplied by the list. The start 9663 is included as a comparison and is not counted as a record. For an empty support the data files use prime extrema 1 and $s=0$.

| Start | Delay | Odd steps | $P$ | $s$ |
|---:|---:|---:|---:|---:|
| 27 | 111 | 41 | 1619 | 36 |
| 703 | 170 | 62 | 55667 | 59 |
| 9663 | 184 | 66 | 2677967 | 77 |
| 77031 | 350 | 129 | 4874003 | 130 |
| 837799 | 524 | 195 | 679270157 | 209 |
| 8400511 | 685 | 256 | 10497093983 | 300 |
| 63728127 | 949 | 357 | 127291000553 | 473 |
| 13041683433700108329 | 2429 | 915 | 14497324241652284604150977 | 1697 |
| 14727207461063895711 | 2442 | 920 | 7105458840668342189327 | 1557 |

**[P] [C]** In the product computation 204,249 distinct nonunit state values were factored. The replay treats the system factor utility as an untrusted source of candidate divisors. It checks the products and recursively certifies 108,707 primes including auxiliary divisors. For each $p>2$ it certifies the factorization of $p-1$ and finds $a$ with $a^{p-1}=1\bmod p$ and $\gcd(a^{(p-1)/r}-1,p)=1$ for every prime $r\mid p-1$. Then the order modulo any prime divisor of $p$ is $p-1$, forcing that divisor to be $p$. The recursion starts at 2. This uses integer identities throughout.

### 8.3 Control comparison

**[P] [R]** At every prime not dividing a fixed offset $d$, scaling residues by $d$ conjugates the tripling automaton for $+1$ to the one for $+d$. At primes of the offset it ceases to be invertible. For $p\mid d$, $p\ne2,3$, a nonzero state then stays nonzero. The cycles $5\to7\to5$ at $-1$ and $23\to37\to29\to23$ at $+5$ are genuine all-prime controls. The former hits 5 and the latter avoids all primes through 19, with 5 dividing its offset. Neither contradicts the binary statement with all specified primes active. Sign conjugacy alone already precludes a sign-specific theorem from the normalized local operators. The two-variable unit equation also survives a fixed nonzero shift by dividing by $d$ and enlarging the prime set. For $5x+1$, reduction at 5 has zero multiplier, so the tripling matrices at 5 do not apply. The control from 13 contains $33=3\cdot11$.

**[C]** The bounded-offset tests use the earlier gap and return policies, replayed for 4,096 odd edges each. The columns count changed offsets, wrong genuine first gaps, adjacent pairs with nontrivial gcd, failures of $(x_i,x_{i+2})\mid3+2^{a_i}$, and hits at 5 among source vertices. The control file also gives the hit counts through 19.

| Test | Changed | Wrong gap | Common divisor | Two-step failures | Hits at 5 |
|---|---:|---:|---:|---:|---:|
| 28b | 2752 | 1410 | 229 | 260 | 813 |
| 28c, cap 2 | 2382 | 0 | 384 | 313 | 831 |
| 28c, cap 3 | 2252 | 0 | 286 | 250 | 827 |
| 28d | 1653 | 0 | 27 | 225 | 807 |

**[P] [R]** The actual two-step constant is $3d_i+2^{a_i}d_{i+1}$. Observing the correct first gap at every edge does not recover the common affine constant. Yet bounded positive offsets from a finite alphabet can be encoded alongside the gaps at a cost linear in the window length. For (5), use the actual positive $Q$ with the offsets inserted, which changes its log bound by a fixed additive constant, and use (3) after dividing by the current offset. Thus support growth itself is compatible with these steered paths. It cannot distinguish the target from them.

**[C] [R]** With multiplier $1+t$ over $\mathbb F_2[t]$, polynomial offsets encoded by masks 13, 31 and 35 give first returns from 1 in respectively 2, 3 and 1 odd steps. The characteristic-zero counting input fails here because $t^{2^j}+(1+t)^{2^j}=1$ for every $j$, with fixed support. The ordinary integer height and prime estimates cannot be inferred from carry-free parity alone.

## 9. Verification and remaining gaps

**[C]** Run `bash replay.sh` in the companion directory. It needs Bash, GCC with widened integer support, Python 3.11 or later, and GNU coreutils. It uses no network. The driver sets a 240,000 KiB virtual-memory limit per process, applies 12-second timeouts to each compiled program and Python invocation, and has a 14-second overall timeout. It compiles with `gcc -O2 -Wall -Wextra -Werror -std=c11` and links with `-lm`. The numerical certificates use integer or rational operations. Parallel jobs have separate outputs, and the final audit checks result hashes.

**[C]** The spectral and content files contain the exact enclosures and counts. The chain files give cutoff envelopes, ties and family maxima. The cycle and delay tables give individual product statistics. The binary switch computation adapts the earlier soft-sieve recurrence, and the offset generators and minimax policy reproduce the earlier complexity controls. The source data files are `seeds.txt` and `delay.txt`. The earlier peak-window calculation, complexity results and global-divisibility controls are used for comparison. No claim here depends on an unreviewed announcement about ABC or general unit-equation counts.

| Status | Inference | Scope |
|---|---|---|
| [P] | Local returns compress the set of possible edge supports | Quantitative length bound (5), uniform at bounded mean gap |
| [P] | Layer-by-layer return spacing controls repeated powers | Quantitative peak bound with the stated backward window |
| [P] | Single-prime rate loss is asymptotic to $1/p$ | Both gap laws, prime level, fixed interior parameters |
| [R] | Multiply separate survival rates to obtain integer extinction | Fails even at two primes and fails exponentially on ceiling words |
| [P] [C] | Binary extinction at a finite sieve | Survives arbitrary excursions but does not extend to arbitrary gaps |
| [R] | Fixed-exponent finiteness covers all mixed powers | Both exponents can leave every fixed finite set |
| [H] | Exclude integer all-prime cycles or infinite all-prime escapes | Requires additional arithmetic beyond the fixed shared-letter test |
| [H] | Exclude all powerful or mixed-power cycles unconditionally | The finite and conditional restrictions above leave this open |

**[H]** A remaining quantitative question is whether denominator divisibility forces more large gaps than the height budget permits on a rough cycle. The finite sieve only gives (18), whereas the elementary budget allows $J\le(S-K)/2$. A second question is whether a uniform restriction on neighboring large, different exponents can replace a fixed-polynomial bound in §7. These are separate gaps. Neither is assumed in the results.

---

## Part II — Wave 212-Astra-B (`Test 551`): Excursion Peaks of the Shortcut Collatz Map & Exact $3$-Adic Collision Energy

# Excursion peaks of the shortcut Collatz map

## Abstract

**[P]** Let $T$ halve even integers and send odd $x$ to $(3x+1)/2$. For a positive integer $x$ put $M(x)=\sup_{j\ge0}T^j x$ in the extended reals. Write $\lambda=\log_2 3$, $c=\lambda-1$, $u=1/\lambda$, and $H(q)=-q\log_2 q-(1-q)\log_2(1-q)$, with zero endpoint terms. All logs below are binary unless marked $\ln$. An infinite orbit with no repetition has infinite supremum, and every one of its infinitely many states has the same property.

**[P]** For words of length $t$ with $k/t\to p>u$, the count of ordered pairs with equal ternary residue has exponential rate
$$
 \lim \frac1t\log E_2(t,k)=
 \begin{cases}2-\lambda p&u<p\le3/4,\\H(p)&3/4\le p\le1.\end{cases}
$$
At the optimizing slope $k=3t/4+O(1)$ the excess over the diagonal grows by at least a factor of order $t^{1/4}$. The geometric-gap law has a different normalization. For every fixed tilt $2/3<p<1$ its largest primitive Fourier coefficient has a polynomial lower bound. In particular the rapid decay theorem for fair gaps cannot extend verbatim to this range.

**[P][C]** Among $2^{n-1}\le x<2^n$, the number reaching $2^{2n}$ by step $2n$ is
$$
 \boxed{O(2^{0.356411n})}.
$$
The proof uses the rational $S$-adic Subspace Theorem. The first $n$ bits alone give an upper exponent of $0.49144495\ldots$. The bound for a first drop delayed beyond a sufficiently large fixed multiple of $n$ is $O(2^{0.92776547n})$. These constants are ineffective. Finite witnesses constructed by inverse branches include an 81-bit start with exponent above $1.95$ and a 76-bit start with exponent above $2$.

**[P][H]** Infinitely many Mersenne starts $x=2^n-1$ reach $\gg3^n n^c$. This proves a logarithmic surplus over $x^\lambda$. The exponent $\Gamma_{\rm peak}=\limsup_{x\to\infty}\log M(x)/\log x$ is at least $\lambda$. A fixed power improvement, the proposed equality to $2$, and eventual emptiness at the quadratic level by step $2n$ remain unresolved here. No assertion about convergence of all orbits is made.

**[P]** Tags govern each following argument, display or table until the next tag. [P] indicates proof or an identified published theorem, [C] replayed finite arithmetic, [R] a barrier, refutation or control match, and [H] an open assertion. The proofs are on paper. The replay checks finite certificates and identities, with no claim of formal verification of asymptotic arguments.

## 1. What the literature and the model say

**[P][H]** [Kontorovich and Lagarias, Definition 2.7 and §4.3](https://arxiv.org/pdf/0910.1944) give the statistic, Theorem 4.3 for their random walk, and Conjecture 4.2 for the integer problem. Their model result credits Lagarias and Weiss, Theorem 2.3. [Applegate and Lagarias](https://arxiv.org/abs/math/0103054) prove a lower bound on finite total stopping times for infinitely many starts. [Krasikov and Lagarias](https://arxiv.org/abs/math/0205002) count starts reaching 1. [Tao, Theorem 1.3](https://arxiv.org/pdf/1909.03562) concerns almost-bounded minima in logarithmic density. None of these statements supplies the proposed power improvement. I found no verified such improvement in the sources checked. I leave the date of first priority for the elementary bound unspecified.

**[P]** The project's peak-height analysis (`1–3 of *Peak Heights beyond the Binary Horizon and Dynamics of the Parity Permutation*) already distinguishes the binary horizon from a prescribed-window variance estimate and gives a density-one logarithmic surplus. Its *Late Landings and 3-adic Rényi Spectrum* treats geometric laws. I give separate proofs here for the fixed slices and the geometric collision rate used below. The earlier separated-block and rectangular-moment arguments are developed explicitly in `5–7. No unpublished result is needed as a black box.

**[P]** An odd step of the uncompressed map inserts the intermediate $3x+1$ before the compulsory halving. Thus the two suprema differ by at most a factor two, so the limsup exponent is unchanged. All exact peaks and clocks here use the shortcut. First drop means $\sigma(x)=\inf\{j\ge1:T^jx<x\}$, with $\inf\varnothing=\infty$.

**[P]** For $g(p)=\lambda p-1$, $I(p)=1-H(p)$, one has
$$
 I(p)-g(p)=D_2(p\Vert3/4)\ge0
$$
by expansion and strict concavity of the logarithm. Equality holds only at $3/4$. Hence $1+g(p)/I(p)$ has unique maximum $2$ on the climbing range. For $t=\lfloor\alpha n\rfloor$, $k=\lfloor pt\rfloor$, $B=\binom tk$, $m=3^k$, and a target interval of length $L\asymp 2^{(1+\alpha g(p))n}$, Stirling gives
$$
 BL/m=2^{(1-\alpha I(p))n+O(\log n)} .
$$
For $p$ interior the prefactor at equality is of order $n^{-1/2}$. The exponent in this formula describes the mean over translates of the interval.

**[R]** For $t>n$, each word can represent at most one start in the entire input box. Replacing that upper bound by $2^{n-t}$ is invalid. An exponentially large mean over translates allows a particular translate to be empty.

## 2. Endpoint lifts with uniform control of the input size

**[P]** For $w_i\in\{0,1\}$ in chronological order, let $k_i=\sum_{j<i}w_j$, $b_i=\lambda k_i-i$, $k=k_t$. Define
$$
 Q(w)=\sum_{i:w_i=1}2^i3^{k-k_{i+1}},\qquad
 E(w)=Q(w)/3^k=\tfrac13\sum_{i:w_i=1}2^{-b_i}.
$$
Composition gives $2^tY=3^kx+Q$ and $E(vw)=E(v)+2^{|v|}3^{-|v|_1}E(w)$. Exactly one class $x\equiv-E(w)\pmod{2^t}$ realizes the word. After any prefix the two binary lifts give outputs differing by the odd integer $3^{k_i}$, so induction gives bijectivity. In particular at fixed weight all scores are distinct even modulo $2^t$.

**[P]** For a positive integer $Y$, the sole ternary condition
$$
 2^tY\equiv Q(w)\pmod m
 \tag{1}
$$
gives a positive integer $x=(2^tY-Q)/m$. Indeed, reading backwards, a final zero doubles the target. A final one forces $Y\equiv2\bmod3$ and replaces it by $(2Y-1)/3$, a positive odd integer. The reduced congruence follows by cancelling the final step. This also proves necessity. The two residue conditions describe the same lift.

**[P] Uniform size lemma.** On any finite simple segment the sum of reciprocals of its states is bounded by an absolute constant. To prove this, count states below $2^j$, omitting the last $j$ positions. Choose $0<\epsilon<1-\lambda/2$. Those whose next $j$ parities have $b_j\ge-\epsilon j$ number at most $2^{H((1-\epsilon)/\lambda)j+O(\log j)}$ by the binary bijection. All others have $j$-step image at most $2^{(1-\epsilon)j}+(3/2)^j$, since the offset is at most $(3/2)^j-1$. Those images are distinct. Both exponents are strictly below one, and the $j$ omitted positions cost at most $j$. Summing the resulting dyadic bounds against $2^{1-j}$ proves the lemma.

**[P]** For $t=O(n)$ and $Y\ge2^{\gamma n}$, $\gamma>0$ fixed, the reciprocal sum up to the endpoint is still $O(1)$. If a state repeats, the endpoint belongs to the eventual cycle. If the cycle minimum is at least $\sqrt Y$, its contribution is at most $(t+1)/\sqrt Y$. Otherwise a lap has length at least $\log((Y+1)/(\sqrt Y+1))/c$ by $T(v)+1\le(3/2)(v+1)$. Only a bounded number of laps occur. Apply the simple-segment bound to each lap and to the transient. Now
$$
 1\le\frac{2^tY}{3^kx}
 =\prod_{i:w_i=1}(1+1/(3T^i x))\le \exp\!\left(\sum_{i<t}\frac1{3T^i x}\right)=O(1).
$$
Consequently (1) in the proposed octaves really gives $x\asymp2^n$ with constants depending on fixed horizon parameters. An exact input octave still requires testing the two inequalities on $2^tY-Q$. A bound on $E$ uniform over all formal words would have been unjustified.

**[P] A constructive surplus.** For each $j\ge1$ there is a unique $r\bmod 2^j$ with $9^r\equiv-7\bmod 2^{j+3}$. Indeed $v_2(9^{2^i}-1)=i+3$ by squaring, and the subgroup $1\bmod8$ has exactly $2^j$ elements. Take $0\le r<2^j$ and $n=2(r+2^j)$. Starting at $2^n-1$, the first $n$ odd steps give $3^n-1$. Three halvings give $v=(3^n-1)/8$ with $2^j\mid v+1$. Another $j$ odds give
$$
 T^{n+3+j}(2^n-1)=(3/2)^j(3^n+7)/8-1.
$$
Since $2^{j+1}\le n<2^{j+2}$, this proves the asserted surplus on an infinite subsequence. It has a larger logarithmic power than the earlier density-one construction, with a weaker quantifier on the scales.

**[C]** The first five $(j,n)$ are $(1,6),(2,14),(3,30),(4,46),(5,110)$. The replay checks the lifting congruences through $j=80$ and the actual final odd runs through $j=13$.


## 3. Fixed-slice second moments

**[P]** Write $f_{t,k}(r)$ for the number of words with $Q\equiv r\bmod 3^k$. Begin with $f_{0,0}(0)=1$, giving impossible slices zero mass. By the last bit,
$$
 f_{t,k}(r)=f_{t-1,k}(r)+
 {\bf1}_{k\ge1,\ r\equiv2^{t-1}\ (3)}f_{t-1,k-1}((r-2^{t-1})/3).
$$
Evaluate the second term only on its indicated domain. Then $E_2=\sum_r f_{t,k}(r)^2$. A shared suffix with $a$ ones multiplies the difference of equal-weight prefix scores by $3^a$. A shared prefix of length $b$ multiplies the remaining difference by $2^b$.

**[P] Rank bound.** In a single residue class the distinct nonnegative $E$ values differ by integers. Each word has at most $\lfloor E\rfloor$ earlier words in increasing score order within its class. Thus
$$
 B\le E_2\le B+2\sum_w E(w),\qquad
 \sum_w Q(w)=\sum_{i=k}^t\binom ti(3^i-2^t).
 \tag{2}
$$
For the identity start with Bernoulli($3/4$) bits. Replace them in order by fair bits. The decrease in the probability of at least $k$ successes at replacement $i$ is one quarter the probability of exactly $k-1$ successes among the other positions, earlier bits already fair. Equivalently this is the original expectation of $\mathbf1_{k_t=k,w_i=1}2^i3^{-k_i}/3$ by changing the first $i$ likelihoods. Summing and multiplying by $4^t$ proves (2), including $\sum Q\le4^t$.

**[P]** If $k/t\ge3/4+\epsilon$, the slice mean of $2^i3^{-k_i}$ is at most $[2(1-2k/(3t))]^i$. This is the elementary symmetric mean bound for sampling $i$ of $k$ entries $1/3$ and $t-k$ entries 1 without replacement. Averaging two entries while fixing their sum increases the elementary symmetric sum by its nonnegative product coefficient. Repeatedly averaging extremes gives equality of all entries in the limit. Equation (2) gives $E_2=O_\epsilon(B)$. At $k=3t/4+O(1)$ it gives $E_2\ll\sqrt t\,B$ by Stirling.

**[P] Matching exponential lower bound.** For $u<p<3/4$, cut at $i=3t-4k$ and put $j=i/2+O(1)$ ones in the prefix. Fix a common suffix of weight $k-j$. Cauchy–Schwarz on prefix classes, then summation over suffixes, gives
$$
 E_2\ge \binom{t-i}{k-j}\binom ij^2/3^j
       =2^{2t-\lambda k-O(\log t)}.
$$
The suffix slope is $3/4+O(1/t)$ and $H(3/4)=2-3\lambda/4$. At the boundary use the diagonal and (2) even for $k/t=3/4+o(1)$. Together these prove the abstract's limit. The collision entropy per letter is $2H(p)-(2-\lambda p)$ below $3/4$ and $H(p)$ above it.

**[P] Critical excess.** Take $k=3t/4+O(1)$, $\sqrt t\le i\le2\sqrt t$, $|j-i/2|\le\sqrt i$. Restrict prefixes so drift has strict minimum at their end and suffixes so theirs has strict minimum at their start. Each restriction retains a fixed positive fraction uniformly. Read the prefix in reverse with increments negated, and the suffix forward. In both walks the mean increment is bounded below by a positive constant. Force a fixed large number $R$ of favorable initial letters at constant cost. The remaining population still has positive mean bounded away from zero. For small fixed $\theta>0$ its average $\exp(-\theta\,\mathrm{increment})$ is at most $\rho<1$ by Taylor expansion. The symmetric mean bound gives probability at most $e^{-\theta cR}\rho^s$ of being nonpositive after $s$ further steps. Sum over $s$ and choose $R$ sufficiently large.

**[P]** The resulting pairs for different $(i,j)$ are disjoint by the unique minimum. The preceding Cauchy lower bound with these restrictions is $\gg B/i$ for each pair of indices. Indeed $\binom ij\gg2^i/\sqrt i$ and $\binom{t-i}{k-j}\gg4^{t-i}3^{j-k}/\sqrt t$ by Stirling within a bounded number of standard deviations. Thus
$$
 t^{1/4}B\ll E_2\ll t^{1/2}B .
$$

**[P]** Restricting instead to words with all $b_i\ge0$ retains at least $B/t$ words when $b_t\ge0$, by rotating after a minimum. They have $E\le t/3$, so every residue has multiplicity at most $1+t/3$ there. Thus the support exponent is $H(p)$ throughout the climbing range, even when unrestricted collision counting underestimates support exponentially.

### Fourier inversion and the actual threshold

**[P]** Use $\widehat f(h)=\sum_r f(r)e^{2\pi ihr/m}$ and let $J=2^t I\bmod m$ for an interval of $L\le m$ consecutive integers. Orthogonality and Cauchy–Schwarz give
$$
 N=\frac{BL}m+\frac1m\sum_{h\ne0}\widehat f(h)\widehat{\mathbf1_J}(-h),
 \qquad |N-BL/m|^2\le(E_2-B^2/m)L(1-L/m).
 \tag{3}
$$
The two nonzero squared norms before division by $m^2$ are $mE_2-B^2$ and $mL-L^2$. For $0<L<m$ the strict sufficient condition is
$$
 \frac{mE_2}{B^2}<\frac1{1-L/m}.
$$
For longer intervals count complete periods first.

**[R]** For $\alpha>1$ the allowed relative excess is only $O(2^{n-t})$. Even an unspecified $o(1)$ would not suffice. The last one leaves a unit modulo 3, so relative energy is at least $3/2$. More strongly $mE_2/B^2\ge m/B$ is exponentially large since $\lambda p>1\ge H(p)$. The same diagonal obstruction applies to all probability weights supported on the slice, including block tilts. Paley–Zygmund gives support at least $B^2/E_2$ but no prescribed location. Translation preserves every Fourier magnitude.

**[C][R]** At $(p,k,t)=(0.65,9,14)$, where $9/14>u$, the interval in §8 has mean $2002\cdot38/19683>3$ and no hit. This refutes a bare finite product-size guarantee.

**[H]** A sufficient replacement is signed cancellation to less than $BL$ in absolute value before division by $m$ in (3), along the desired sequence. A pointwise obstruction at other frequencies does not disprove such cancellation.


## 4. Geometric gaps and a change in Fourier behavior

**[P]** Take independent gaps with $\Pr(G=a)=p(1-p)^{a-1}$ on positive integers. Write $S_i=\sum_{j\le i}G_j$ and $\mu_k$ for the law of $Z_k=\sum_{i=1}^k3^{i-1}2^{-S_i}\bmod3^k$, with inverses taken modulo $3^k$. This is the law of $2^{-t}Q$ on words starting with one, mixed over $t=S_k$ with individual probabilities $p^k(1-p)^{t-k}$, by reversing the gaps. Conditioning on $S_k=t$ makes those compositions uniform. The full fixed slice additionally allows initial zeros.

**[P]** With $\mu_0$ the point mass on the trivial group and $r=1-p$, memorylessness gives
$$
 \mu_k(y)=r\mu_k(2y)+p\,{\bf1}_{2y\equiv1\ (3)}\mu_{k-1}((2y-1)/3),
 \quad
 \widehat\mu_k(2h)=r\widehat\mu_k(h)+p e^{2\pi ih/3^k}\widehat\mu_{k-1}(h).
 \tag{4}
$$
Evaluate the last probability only on its indicated domain. These equations specify the exact finite spectra. For $D_k=\sum\mu_k^2$ the primitive Fourier shell has squared mass $3^kD_k-3^{k-1}D_{k-1}$ by projection and Parseval. Group the first inverse gap by parity. Each fixed gap embeds the preceding law by an injection, odd and even groups have disjoint supports, and their masses are $1/(2-p)$ and $r/(2-p)$. Convexity gives $D_k\le(1+r^2)D_{k-1}/(2-p)^2$.

**[P]** For $1/2\le p<1$ the exact rate is
$$
 \lim D_k^{1/k}=p/(2-p).
$$
Equal gap sequences give the lower bound $(p/(2-p))^k$. For the upper bound use the triangle inequality in $\ell^2$ over $t$, bounding each unweighted norm by $\sqrt{E_2(t,k)}$. Truncate at $t\le Ak$ for a sufficiently large constant $A$. The omitted probability is exponentially smaller than $(p/(2-p))^{k/2}$ by Markov applied to $\exp(\theta S_k)$ for $0<\theta<-\ln r$. Squaring costs at most $Ak$ by Cauchy. The remaining sum has weights $p^{2k}r^{2(t-k)}=(p/(2-p))^k q^k(1-q)^{t-k}$ with $q=1-r^2\ge3/4$. By (2) its normalized sum is polynomially bounded. The weighted diagonal at each $t$ is a binomial probability, and the weighted $\sum E$ is bounded by the unconditioned Bernoulli($q$) expectation, at most $t/3$ from the geometric sum in §3. This suffices for the limit.

**[P]** [Tao, Proposition 1.17](https://arxiv.org/pdf/1909.03562#page=12) gives $O_A(k^{-A})$ for every fixed $A>0$, uniformly in unit frequencies, for $p=1/2$. Its variable is (4) with fair gaps, up to ordering and Fourier sign. The project's *TaoThreeAdicMeasureAndFourier* proves, among other results, the fair-law contraction $D_k\le(5/9)^k$, Parseval, strict modulus below one off zero, and squared modulus $1/3$ at conductor 3. These statements do not assert rapid unit-frequency decay for a tilted law.

### A polynomial obstruction at every sufficiently high conductor

**[P]** Fix $2/3<p<1$. Take $t$ nearest $k/p$ and condition on $S_k=t$, an event of probability $\asymp_p k^{-1/2}$ by Stirling. Force the first $j=O(\log k)$ chronological bits to be ones. The conditional probability is $\asymp_p p^{j-1}$ by the sampling product. Choose small $\theta\in(0,1)$ so $2^\theta(1-p+p3^{-\theta})<1$, possible since $p>u$. For the residual word $v$, subadditivity of the power $\theta$ and the symmetric mean bound applied to $3^{-\theta w_i}$ give $\mathbb E E(v)^\theta=O_p(1)$ uniformly, since its slope tends to $p$. Thus with probability at least half, $E(v)\le K_p$. Since $E(1^jv)=1+(2/3)^j(E(v)-1)$, the circle variable $2^t Z_k/3^k\bmod1$ has mass $\gg_p k^{-1/2}p^j$ within $(K_p+1)(2/3)^j$ of zero. Here multiplication by $2^t$ removes the modular denominator on the selected clock.

**[P]** Let $J=\lfloor(3/2)^j/(4(K_p+1))\rfloor$. The Fejér kernel $J^{-1}|\sum_{\ell=0}^{J-1}e^{2\pi i\ell x}|^2$ is nonnegative, at least $4J/\pi^2$ there by the sine formula, and has constant coefficient one. Choose $j=\lceil A\log k\rceil$ with $A\log(3p/2)>1/2$. The expectation grows without bound. Some $1\le h<J$ therefore satisfies $|\widehat\mu_k(2^t h)|\gg_p k^{-1/2}p^j$. If $3^d\Vert h$, this is a primitive coefficient at level $k-d$, where $d\le\log_3 J$. Writing $U_k$ for the maximum primitive modulus, (4) gives $U_k\ge[p/(2-p)]U_{k-1}$ by lifting a maximizing unit. Consequently
$$
 U_k\gg_{p,A} k^{-1/2+A\log p-A(c/\lambda)\log((2-p)/p)} .
$$
For an unmixed fixed slice with $k/t\to p>2/3$, omit the clock probability and choose a sufficiently large constant $j$. The same argument on $Q/3^k$ gives modulus bounded below at a frequency of conductor $3^{k-O_p(1)}$ for the normalized counting law.

**[P][C]** At $p=3/4$, taking $A=4$ gives $U_k\gg k^{-13/4}$.

**[R][H]** This rules out uniform superpolynomial decay for these geometric tilts. The optimal pointwise rate, analogous behavior at $p=0.65$, and the exact polynomial factor at the fixed-slice transition remain unresolved here.


## 5. General horizon bounds

**[P]** Put $r=\gamma-1>0$, $X_n=[2^{n-1},2^n)\cap\mathbb N$, and count starts in $X_n$ reaching $2^{\gamma n}$ through $\lfloor Cn\rfloor$ steps by $P_n(\gamma;C)$. Write $P_n(\gamma)$ for the unrestricted count. An upper rate $B$ means $\limsup n^{-1}\log\max(1,P_n)\le B$. Every strictly larger exponent is then a big-O bound. Emptiness will be stated separately.

**[P] Elementary bounds.** If $r\ge cC$ the count is zero, including equality, by $T^j x+1\le (x+1)(3/2)^j$. Otherwise, for crossings up to time $an$ with $a=\min(1,C)$ and $r<ca$, the exact exponential rate is
$$
 1-J_a(r),\qquad J_a(r)=
 \begin{cases}
 r & r\le a g(3/4),\\
 a I((1+r/a)/\lambda)&a g(3/4)<r<ac .
 \end{cases} \tag{5}
$$
At a clock $vn$ a first crossing requires $b_{vn}\ge rn-O(1)$ by §2, since that prefix is simple. There are at most $\lceil 2^{n-vn}\rceil$ starts per word. Minimize $v I((1+r/v)/\lambda)$ for $r/c\le v\le a$. The derivative in the interior is $I(p)-(p-u)I'(p)$, decreasing as a function of $p>u$ and zero at $3/4$. This gives (5). For the reverse inequality use a slightly larger drift at $v<a$ and count the exact representatives of every such word in the octave. Approach the optimal parameters by continuity.

**[P]** For $C>1$ handle later crossings separately. Put $s=(cC-r)/\lambda$. At most $sn+O(1)$ of the first $n$ letters can be zeros, giving upper rate $H(s)$ for $s<1/2$, otherwise 1. Combine early and late by their maximum, ignoring empty branches. A fuller elementary estimate on a given limiting profile is supplied below. Neither $2$ nor $\lambda$ alone gives the emptiness boundary for arbitrary $C$.

### A power saving for a larger range of clocks

**[P]** Put $d_0=1-\lambda/2$. For every
$$
 C<1/d_0+\gamma/c
$$
there is an effective positive saving. Here is a computable family. Choose $0<m<1$ and $d_0<v<1$ so $C-(\gamma-m)/c<(1-m)/v$. Take $R$ a positive integer so $w=(1-m)/(Rv)<m$. An upper rate is one minus
$$
 \min\{m(1-H(u)),\ r,\ w I((1-v)/\lambda)\}.             \tag{6}
$$
Such choices exist by strictness at $m=0,v=d_0$. If the first two parameters require a short clock, this estimate can also be intersected with (5) and the later-crossing bound.

**[P] Proof.** Along a first-crossing path, a record minimum $y$ of log height $hn+O(1)$ has at most $2^{(1-h)n+o(n)}$ preimages. Freeze the elapsed time and odd count at polynomial cost. Every suffix multiplier into this minimum is at most one, so the offset is $O(n)$, and the common slope is $\gg y/2^n$ for $h\ge m$. Thus a count at this minimum transfers with the stated loss. For variable $h$ sort by dyadic bins. If the minimum remains above $2^{mn}$ and at least $\lfloor hn\rfloor$ steps follow it, count its first $\lfloor hn\rfloor$ bits using non-descent and §2. This saves $h(1-H(u))$. If fewer follow, a climb of at least $r n-O(1)$ from that minimum costs at least $r$ by $I\ge g$ and the same word count.

**[P]** Otherwise take successive first crossings of descending log levels $1-i(1-m)/R$, $1\le i\le R$, starting at the initial state. Overshoots are at most one bit. Reascending from the last requires at least $(\gamma-m)n/c-O(1)$ steps. Some descent stage therefore takes at most $wn$ steps. Its start is a record minimum, and its log drop is $vwn+O(1)$. At duration $an\le wn$ this requires at most $(a-vw)n/\lambda+O(1)$ odd inputs. Its cost is at least $w I((1-v)/\lambda)$ by convexity of $I$ (the perspective decreases up to the typical duration). Transfer as above and sum over levels and clocks. This proves (6).

### Unrestricted time

**[P]** For any $0<\theta<1$, the portion of the unrestricted count whose path stays above $2^{\theta n}$ until its first crossing satisfies the same minimum argument, with saving at least $\min(\theta(1-H(u)),r)$, **provided the minimum and the relevant prefix can be located in a bounded linear clock**. For arbitrarily late first crossings one can instead ensure the following estimate without that proviso. Define
$$
 B_n=\{y\le 2^{\theta n}: M(y)\ge2^{\gamma n}\}.
$$
Then for any $\delta<0.07223453$,
$$
 P_n(\gamma)\ll_{\theta,\delta}2^{(1-\min(r,\theta\delta))n}
 + (1+n)^3 2^n\!\!\sum_{\substack{y\in B_n\\ y>2^{\theta n}/2}}\frac1y .      \tag{7}
$$
The second term may always be capped by the octave size. It contains unknown all-time information.

**[P] Proof.** Apply the sufficiently long non-descent estimate of §7 in its relaxed form. Starting at height $h n$ above the floor, wait for the first coefficient drop below $-\epsilon hn$ within $Khn$ steps. On success restart there. Each success is a new coefficient minimum relative to the original input, and adds at most half the total elapsed clock as offset from that input. Heights therefore decrease geometrically on the log scale until landing, with total clock $O(n)$. Stop also on a first crossing of the target or the floor. Failed tests before either event cost $2^{(1-h\delta')n+o(n)}$ after transfer at a coefficient minimum, for some $\delta'>\delta$. If the target interrupts a test, the actual minimum before the target has a bounded linear clock, so the preceding minimum argument applies. If the floor interrupts first, the landing lies above half the floor, is a record minimum, and belongs to $B_n$ for any start counted. The same frozen-clock multiplicity argument gives the second term. The proof also works for $\delta$ arbitrarily close to the displayed endpoint by choosing the relaxed estimate with fixed strict slack.

**[R][H]** Equation (7) does not yield a uniform power saving for the full unrestricted count without control of the landing term. A divergent orbit would force $\Gamma_{\rm peak}=\infty$. A single such orbit need not occupy a specified fraction of each octave. No assertion of an unconditional sublinear bound for all unrestricted starts follows here.


## 6. Separated observations for peaks

### Fixed profiles and a separation lemma

**[P]** Pass to a subsequence attaining the upper rate and freeze the first crossing clock and odd counts at cuts every $\lceil\sqrt n\rceil$ steps, retaining a largest class. This costs $2^{o(n)}$. By equicontinuity pass to a common limiting drift $b(s)=\lim b_{\lfloor sn\rfloor}/n$ on $[0,t]$, extending constantly over any vanishing end discrepancy. Here $t$ is the limiting clock divided by $n$, $b(0)=0$, $b(t)=r$ by bounded overshoot and §2, and $-1\le b'\le c$ almost everywhere. Any fixed number of additional cuts can now have counts frozen exactly at polynomial cost. Lower-case times and lengths in exponents are in units of $n$. An exponent $a$ for a size means an upper bound $2^{an+o(n)}$.

**[P]** Write $q(s)=(c-b'(s))/\lambda$ for the local zero fraction. Counting exact-weight subslices on an observed union $U$ of fixed intervals costs exponent at most $\int_U H(q)$. Indeed refine by a fixed mesh, apply the binomial bound on each piece, then take mesh to zero using convergence of interval averages in $L^1$ and continuity of $H$. In particular a single interval $[s,e]$ gives the elementary rate
$$
 -\min_{[0,s]}b + (1+b(s)-(e-s))_++\int_s^e H(q).
 \tag{8}
$$
For given state at $s$, the preimage loss is at most $-\min_{[0,s]} b$ by normalized propagation. For a given word, the possible states there number at most $1+2^{(1+b(s)-(e-s))n+o(n)}$. The elementary optimization at a fixed $s$ uses $e=\min(t,s+1+b(s))$.

**[P]** Use ordered disjoint observed blocks of starts $s_i$, lengths $l_i$, and heights $u_i=b(s_i)$. Let $W_i$ be integer combinations of states at these starts, with $2^{nl_i}\mid W_i$ using actual integer lengths. Normalize by the exact multiplier, $D_i=2^{ns_i}3^{-K_i}W_i$, where $K_i$ is the frozen count at that cut. Suppose each $D_i$ has exponent at most $a$ and $D_{i+1}-D_i$ has exponent at most $-d_i$. If all $W_i$ are nonzero along an infinite subsequence, necessarily
$$
 \sum_i l_i\le a+u_1+\sum_{i>1}(u_i-d_{i-1})_+.             \tag{9}
$$
Here and below $z_+=\max(z,0)$.

**[P] Proof.** Use the rational case of [Schlickewei's $p$-adic Subspace Theorem, Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf). For fixed independent rational linear forms at each of $\infty,2,3$ in dimension at least two, integer vectors whose product of local absolute values is at most a fixed negative power of the sup norm lie in finitely many proper rational subspaces. The normalizations are $|p|_p=p^{-1}$.

**[P]** Let $K$ be the last observed count, $Y_i=3^K D_i=3^{K-K_i}2^{ns_i}W_i$. Choose a rational subspace of minimal dimension $m$ containing infinitely many of these integer vectors, counting occurrences along the subsequence. On it use the earliest independent coordinate indices $i_1<\cdots<i_m$ at 3, the latest $j_1<\cdots<j_m$ at 2. Their paired spans cover all observations. Indeed prefix and suffix ranks through any index sum to at least $m+1$ since the shared coordinate functional is nonzero. Thus some pair brackets each index, and $i_b\le j_b$ by the greedy basis choices. At infinity take $Y_1$ and $Y_{i_b}-Y_{i_b-1}$ for $b>1$, using the immediately previous observation. These are independent by triangularity. The local product exponent, cancelling the common $3^K$ factors, is at most
$$
 a-\sum_b(s_{j_b}+l_{j_b}-s_{i_b})+
 u_1+\sum_{b>1}(u_{i_b}-d_{i_b-1}).
$$
The spans pay for every observed length. Strict violation of (9) gives exponential smallness. Project to the earliest basis, retaining integer coordinates of size $2^{O(n)}$ and fixed rational forms. The theorem contradicts minimality for unbounded norms. Bounded norms give a finite set of points, whose repeated points with zero product lie on a proper kernel, also impossible. In dimension one use the product formula for a nonzero integer times fixed nonzero form factors. This proves (9).

### Omitting many gaps

**[P]** For two rows agreeing on observed words, take state differences. Their divisibilities hold by the binary bijection. Normalized differences are unchanged on each observed word. In a gap $G$ the change has exponent at most $-\min_G b$ because an odd step contributes $2^{-b_i}/3$ to the normalized state. Suppose the first and final pieces are observed, the gaps are internal, and
$$
 \sum_G\bigl(|G|+b(\mathrm{end}\ G)-\min_G b\bigr)<t-1.          \tag{10}
$$
Then the logarithmic size of any fiber of observed words has exponent at most $d=\max(0,-\min_{\cup G} b)$. Otherwise two starts are separated by more than $2^{(d+\epsilon)n}$, so no normalized difference vanishes. Since $d\le1$ by §2 and positivity, (9) applies with $a=1$ and contradicts (10). If $d=1$ the bound is automatic.

**[P]** Put $L=t-1>0$, $z=\int_0^1q$, $V=\int_0^1(\lambda q-c)_+$, $A=\int_0^1 H(q)$, $D=\lambda(1-z)+V=1+\int_0^1(b')_+$. For $L\le D$ the rate satisfies
$$
 \rho\le\min\left(A,\ V+(1-L/D)A+\int_1^t H(q)\right).        \tag{11}
$$
To see this, remove the middle fraction $R<L/D$ of each of many equal cells in $[0,1]$. Cost in (10) is at most the integral of $1+(b')_+$ over the gaps. It tends to $RD$, and omitted entropy tends to $RA$, by approximation of integrable functions by step functions. Fix the mesh before letting $n$ grow. The fiber loss is at most $V$. Take $R\uparrow L/D$. The same reasoning permits arbitrary bounded measurable removal fractions supported in $[0,1]$ by step approximation, or the entire first unit as a limit when $L>D$. The general profile bound is the minimum of (8), (10) with its entropy and fiber costs, and one, maximized over feasible profiles and $r/c\le t\le C$.

**[P] A closed region of strict improvement.** For $1<C\le2$, write $L_0=C-1$, $s=(cC-r)/\lambda$. Suppose $0<s<1/2$ and $\gamma\ge\lambda$. Choose $0<p<s$ now denoting a **zero** fraction, and $q_*=(s-p)/L_0\in(0,1/2)$. Put $a=H'(p)$, $b_*=H'(q_*)$, $D_*=\lambda(1-p)$, $f=1-L_0/D_*$. Assume
$$
 a\ge2\lambda,\quad H(p)+ac/\lambda\ge1,\quad
 D_*\ge1,\quad b_*>fa,\quad b_*c/\lambda\ge1/D_*,
 \quad 2b_*/a\ge1+L_0/D_*^2 .
 \tag{12}
$$
Then an upper rate is
$$
 \boxed{\max\{H(p),\ fH(p)+L_0H(q_*)\}.}                  \tag{13}
$$
It improves the first-unit bound whenever the second entry is below $H(s)$.

**[P] Proof.** The entropy tangent gives $A\le H(p)+a(z-p)-2V$. Indeed beyond $q=c/\lambda$ the tangent minus $2(\lambda q-c)$ starts at least at one and is nondecreasing. If $A\le H(p)$ we are done. Otherwise $z-p\ge2V/a$. The total zero budget is $s-(c/\lambda)(L_0-L)$. The tail tangent gives
$$
 \int_1^t H(q)\le L_0H(q_*)-b_*(z-p)-b_*c(L_0-L)/\lambda ,
$$
where the omitted length term is nonpositive since $H(q_*)-b_*q_*\ge0$. Also $D\le D_*+V$, so
$$
 1-L/D\le f+(L_0-L)/D_*+L_0 V/D_*^2 .
$$
Use $A\le1$ in the last two terms and the improved tangent in the first. The excess over the second entry of (13) is at most
$$
 (1+L_0/D_*^2-2f)V-(b_*-fa)(z-p)+(1/D_*-b_*c/\lambda)(L_0-L)\le0 .
$$
This proves (13), also by continuity for limiting clocks.

**[P][C]** At $C=\gamma=2$, $p=0.06747$ satisfies (12). The entries of (13) start $0.35641045$ and $0.35637302$. Hence the big-O exponent $0.356411$. In fact for $C=2$ and $1.96\le\gamma<2\lambda-1$ one can take $p=2s/3$, $q_*=s/3$. Then $s<2/15$, $a\ge2\lambda$ and the tangent at $c/\lambda$ is at least one by checking $p=4/45$ and monotonicity. The remaining conditions follow from $b_*>a$, $D_*>1$ and $ac/\lambda>1$. Since $f\le c/\lambda<0.37$ and
$$
 H(s/3)/H(s)\le
 \frac{\log(1/s)+\log(3e)}{3(\log(1/s)+1)}<0.6
$$
by $-(1-s)\log(1-s)\ge s$ on $[0,1/2]$ and $\log(3e)<3.1$, both entries improve $H(s)$. The strict inequalities also give a neighborhood in $(\gamma,C)$ on the allowed side of (12).

**[P][C] A check against all single intervals.** At the quadratic point let a formal profile have zero fractions $0.06,0.076,s-0.068$ on $[0,1/2],[1/2,1],[1,2]$. It is increasing in drift and reaches the required endpoint. For (8) the full-length end reaches time 2 when the start is $\ell=1/2+(u-0.47)/0.924$. Before $\ell$ the cost derivative is $\lambda(1-q(s'))H(s-0.068)-H(q(s'))$ at start $s'$, positive on the first piece and negative on the second. After $\ell$ the derivative is $\lambda(1-q(s'))-H(q(s'))>0$. The two candidate minima have costs $0.35768529\ldots$ and $0.36506090\ldots$. Thus even the best one-interval relaxation on this profile is weaker than the uniform bound (13). This comparison is between proof methods. No claim of a realized profile is required.

**[P][R] Pointwise limit of the argument.** For every fixed $C>1$ the number of even letters by time $\lfloor Cn\rfloor$ tends to infinity uniformly over the octave. Otherwise take a subsequence of words with boundedly many even letters. Use $W_i=T^{s_i n}x+1$ at the starts of the macroscopic odd runs, which are divisible by the corresponding binary powers. All gaps, including leading and trailing ones, have total length $o(n)$ after passing to a subsequence on which run lengths divided by $n$ converge. The normalized shifted state is unchanged on an odd run, and even steps add a bounded multiple of the inverse multiplier. Thus $a=1$, $u_1=0$ and all gap charges in (9) vanish in the limit, forcing $C\le1$. The same proof applies at any limiting clock above one. Consequently the maximum through $Cn$ is $o(2^{(1+cC)n})$ for $C>1$, since each even step reduces the shifted all-odd bound by a factor at most $4/9$ and an earlier maximizing clock with a macroscopic time deficit already suffices. The little-oh improvement leaves the power exponent unchanged. At $C=2$ neither (13) nor this argument proves a ceiling of $x^2$.


## 7. First-drop exceptional sets

**[P]** Let $S_n(C)=\#\{x\in X_n:\sigma(x)>Cn\}$. A survivor has $b_i\ge-o(n)$ throughout the clock since the total log correction is $O(Cn/2^n)$. Repetitions are allowed. For $0<C\le1$ the exact rate is $1-C(1-H(u))$. Use the endpoint weight bound for the upper rate, and rotate weight slices with slope just above $u$ to nonnegative drift for the lower rate. For $C=1$ first prescribe $(1-\epsilon)n$ letters with slope above $u$ sufficient to gain $\epsilon n+O(1)$ bits, then allow arbitrary remaining steps. Let $\epsilon$ tend to zero. For $C>1$ take any shorter available bound by inclusion.

**[P][C]** The following are valid big-O exponents for $S_n(C)$.

| Minimum $C$ | Upper exponent |
|---:|---:|
| 2 | 0.939845186 |
| 3 | 0.938893293 |
| 4 | 0.935601544 |
| 8 | 0.932601243 |
| 24 | 0.930876289 |
| 1740 | 0.930581899 |
| sufficiently large fixed $C$ | 0.92776547 |

**[R]** The earlier $0.925459$ calculation uses distinct consecutive states confined to a box. It does not directly count arbitrary starting integers with merging trajectories and no upper wall. Below, the sign of a height coefficient pinpoints the distinction.

### The common moment calculation

**[P]** Freeze a drift profile as in §6, with $b\ge0$ unless specified. Select data pieces of individual lengths $l_i$ and a final guard of length $g$. In an ordered tuple of $k$ rows require the guard word to agree internally. With $N$ rows and at most $D$ possible guards there are at least $N^k/D^{k-1}$ tuples by convexity. On each data piece, for each row against the first, let $f$ be the difference of the two $Q$ scores. Use labels
$$
 (f\bmod 2^{nl_i},\ \lfloor f/2^{n(l_i+\theta_i)}\rfloor).
 \tag{14}
$$
The first component determines the state difference at the start modulo $2^{nl_i}$ by the common weight. The second controls its forcing error at the end to exponent $\theta_i$ when comparing two tuples. Powers in bin boundaries may be rounded.

**[P]** Suppose data words identify a row up to exponent $\epsilon_0$. Partition the data into $j$ classes. Group tuples so that within each class, label vectors determine groups and conversely, both up to exponent $\epsilon_0$. Let $R_i(c')$ count ordered $k$-tuples of all words on the prescribed piece slice with the given vector of first label components, and $E_i=\sum_{c'} R_i(c')^j$. Then
$$
 N^k/D^{k-1}\le 2^{O_{k,j}(\epsilon_0)n+o(n)}\prod_i E_i^{1/j}.
 \tag{15}
$$
For each group multiply the class counts of possible word tuples, then sum over groups by Hölder. Within each class raising the sum over compatible labels to the $j$th power costs the stated multiplicity, and summing over groups costs it again. Forgetting the bin coordinate after taking powers can only increase the resulting sum. The products factor over pieces by counting all words.

**[P]** For $m$ independent Bernoulli($q$) letters let $\nu$ be the distribution of $E\bmod 2^m$. Write
$$
 e=\sum_{c_2,\ldots,c_k}\left(\sum_x\nu(x)\prod_{a=2}^k\nu(x+c_a)\right)^j,\quad
 \tau=(k-1)/k,\quad s_j=(j-1)/j,\quad h=H(u),
$$
$$
 A_q=u\log(q/(1-q)),\quad
 F_q=\tau s_j h-u\log q-(1-u)\log(1-q)+\frac{\log e}{kjm}.
$$
For a piece with drift rise $\Delta$,
$$
 \frac{\log E_i}{kjn}\le (F_q-\tau s_j h)l_i-A_q\Delta+o(1).
 \tag{16}
$$
For the proof take $kj$ independent words. On the exact weight slice equality of binary score differences is equivalent to equality of differences of $E$. Expose successive chunks of $m$ bits, imposing the weight only at the end. By concatenation, after lower digits agree, each next vector of differences is translated by known carries and formed from independent samples of $\nu$ multiplied by separate fixed odd units. Hölder over the $j$ copies bounds coincidence by the geometric mean of their self-coincidences of order $j$. For one such self-coincidence, transpose the array. The $j-1$ differences across copies must be equal in all $k$ rows. Each row law is a permutation by its fixed unit of the same law. Hölder over rows bounds this by the unscaled coincidence $e$. Multiply over chunks, dropping an incomplete final chunk. Dividing by the probability of each of the $kj$ words on the slice proves (16). For finitely many subslices with exact weights fixed, one may change $q,m$ at their boundaries by the same conditional proof.

### Two pieces with a moving minimum

**[P]** Here $j=2$. Use pieces $[0,x],[r,e]$ with $y=1-x$, $e=r+y$, $r\ge x$. In this subsection write
$$
 v=b(x),\quad U=b(r)=\min_{[x,r]}b,\quad m_0=\min_{[r,e]}b,\quad
 w=b(e),\quad D_0=w-m_0,\quad \delta=U-m_0.
$$
Balance $x+U=y+D_0=g_0$. Initially $r=x$, with a unique solution since $2x+b(x)$ increases strictly while $1+b(1)-\min_{[x,1]}b$ is nonincreasing and the endpoint inequalities reverse. As $U\le cx$, $D_0\le cy$, both lengths are at most $\lambda/(1+\lambda)<0.614$ and $g_0\le\lambda/2<0.793$.

**[P]** For $g$ just above $g_0$, if $e+Jg<C$, take a guard $[s,s+g]$ with $z=b(s)=\min_{[e,s]}b$ and rise at least $-w/J$. Starting at $e$, each failure permits moving to a new minimum in the tested interval, losing more than $w/J$. There cannot be $J$ failures. Thus $\log D/n\le hg+aw/J+o(1)$ by the entropy tangent, with $a=u\log(u/(1-u))$.

**[P]** The two words identify a row up to exponent zero. Partition the original interval into subintervals of length $2^{(1-\epsilon)n}$. Inside one, differences at $0,r$ have normalized exponent $1-\epsilon$ or less and their normalized change has exponent $-U$ since the first forcing cancels. A zero at either end forces the other by divisibility. Equation (9) rules out nonzero differences. Let $\epsilon\downarrow0$.

**[P]** Group tuples by state differences against the first row at both $r,s$. Use $\theta_1=v-U,\theta_2=w-z$. Compare two tuples using differences of differences $X,Y,Z$ at $0,r,s$ respectively. Equal first-piece labels give divisibility exponents $x,g$ at $0,s$ and normalized change exponent $-\min(m_0,z)$ or smaller. Equation (9) forces vanishing since $x+g>1+D_0$. Indeed $z-\min(m_0,z)\le D_0$, and a zero propagates since $x>0$ and $g>D_0$. Then $Y$ has exponent at most zero. Equal second-piece labels give divisibilities $y,g$ at $r,s$ and normalized change exponent $-z$. Now $y+g>1+U$ and $y>U-z$ because $x+U<1$, giving the same conclusion. Conversely the group fixes the difference at $r$ and hence the initial difference to exponent zero by backwards propagation using $b\ge0$. Uncertainty at the first end is at most exponent $v-U$ and at the second end at most $w-z$. Thus each fixed starting difference allows only exponent zero many bins in (14). This verifies (15).

**[P]** For $q_-\le q_+$ use the minus choice from $r$ to a minimum in the second piece, and the plus choice elsewhere. Put $F_*=\max F_{q_\pm}$, $B=\tau h/2$. Equations (15)–(16) as $g\downarrow g_0$ give
$$
 \rho\le F_*+B(U+D_0)-A_+(v+D_0)+A_-\delta+\tau aw/J
 \le F_*+P U-Qm_0-(Q-P)D_0 ,
$$
where $P=\max(0,B-A_++A_-)$, $Q=A_- -\tau a/J$. Retain actions with $Q>0$, $P\le0.815Q$. If $\delta<0.2264D_0$ the bound is at most $F_*$ since $0.815\cdot0.2264<0.185$.

**[P]** Otherwise restart at a minimum $r'$ of the second piece, with $U'=m_0$. Choose $x'$ by
$$
 2x'+m_0=1+b(r'+1-x')-\min_{[r',r'+1-x']}b.
$$
The right side increases at speed at most one as $x'$ increases, by the slope lower bound $-1$ and monotonicity of the minimum. Its endpoint comparisons with the left side give a unique root. If $r'\le1$, testing $x'=r'$ and comparing with the initial balanced cut gives $x'\le r'$ since $r'$ is at least the initial cut. If $x'<x$, the same speed bound and the old balance give $2(x-x')\le D_0-\delta$ (at $x$ the new terminal rise is nonnegative). On the added interval the drift is at least $v-c(D_0-\delta)/2\ge m_0$ since $c/(2+c)<0.2264$. The required minimum property persists. The next end is at most $e+0.614$.

**[P][C]** Initially $U\le0.36$. At trial $i$ take the largest integer $J$ with $1+0.614i+0.793J<C$. To exclude rate $z_0$, as long as $z_0>\min F_*$ replace the current upper bound $U$ by
$$
 \min\left(U,\ \min_{\rm actions}(F_*+P U-z_0)/Q\right).
$$
A negative answer excludes $z_0$. The finite schedule in `stopping.py` proves the first five rows. At $C=1740$ take 250 trials with $J=2000$, $(k,q_+,q_-,m_+,m_-)=(7,0.63,0.6125,20,18)$. Outward bounds in billionths for $(F_*,P,Q)$ are $(930581898,339416820,416528465)$. An excess of one billionth forces a negative bound since $0.815^{250}Q<10^{-9}$. This recovers the earlier $0.93058$ scale without identifying the game value with a true survivor exponent.


### A rectangular estimate for long clocks

**[P]** We prove more generally that for some $\epsilon>0,K<\infty$ the count with $b_i\ge-\epsilon n$ through $\lceil Kn\rceil$ has upper rate strictly below $0.92776547$. Use $j=4,k=3$. Choose small $\sigma>0$, a fixed large $M$ and $l=(1+\sigma)/M$ with $\lambda l<\sigma/4$. Then choose $\eta$ much smaller, and $\epsilon\le\eta$. Select $M$ data pieces of length $l$, the first at zero. From each end seek a new start where the next two time units never go below the starting drift minus $\eta$. On failure move to a minimum in those two units, decreasing the drift by more than $\eta$. At most $(c(1+\sigma)+\epsilon)/\eta$ failures are possible in total, since increases occur only across data. Hence a fixed sufficiently large $K$ suffices. Use one final successful start for the guard.

**[P]** Let the data start and end heights be $u_i,v_i$, the guard start $u_{M+1}=z$. Then $u_1=0$, $u_i-\eta\le u_{i+1}\le v_i$, the drift in each gap is at least $u_{i+1}$, and on each piece at least $u_i-\eta$. In particular $-\epsilon\le z\le c(1+\sigma)$. Distribute positive weights $l+u_{i+1}-u_i$ greedily to a least loaded class among the $j$ classes. Loads differ by at most $\lambda l$. For $g=s_j(1+z)+2\sigma<2$ we have $g>z$ with slack and for each class $A$
$$
 g+\sum_{i\in A}(l+u_{i+1}-u_i)>1+z+\sigma/2 .
$$

**[P]** Agreement on all data gives divisibilities $l$ and normalized changes of exponent at most $-u_{i+1}$ across successive starts. A zero propagates both ways since $l>\eta$. Equation (9) with $a=1$ gives identification by total length $1+\sigma$. Group tuples by guard-start differences alone, using (14) with $\theta_i=v_i-u_{i+1}$. Equality of one class of labels gives divisibilities at that class and the guard. From selected $i$ to the next selected start $b$ (possibly the guard), normalized changes have exponent at most $-u_{i+1}+O(M\eta)$ by the bin precision and subsequent drift floors. A zero forces zero at the guard since $g-z$ is strictly positive and normalized errors have exponent at most $O(M\eta)$. Conversely zero there propagates backwards by $l-u_i>-u_{i+1}+O(M\eta)$ for small enough $\eta$. In (9) the charges including the first height sum to at most $z-\sum_{i\in A}(u_{i+1}-u_i)+O(M^2\eta)$ by telescoping and approximate monotonicity. The load inequality excludes all nonzero comparisons. Conversely a fixed group leaves uncertainty of exponent at most $O(M\eta)$ at each data start and $\theta_i+O(M\eta)$ at its end by backward propagation. For each fixed start difference this gives exponent $O(M\eta)$ many bins. This proves (15) with loss tending to zero for fixed $M$.

**[P]** The guard has log count at most $n(hg+O(\eta)+o(1))$. The sum of data rises is at least $z$. Thus (15)–(16) give
$$
 \rho\le F_q+(\tau s_j h-A_q)z+O(\sigma)+O_M(\eta).
$$
First choose $\sigma$, then $M$, then $\eta$, then the horizon. The coefficient on $\sigma$ is bounded independently of $M$. This order of choices is important for a finite, though unspecified, clock.

**[C]** The exact computations in `moments.py` give the following outward upper bounds, with the final column indicating the direction certified for the height coefficient.

| $k$ | $j$ | $m$ | $q$ | $F_q$ upper | $\tau s_jh-A_q$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 4 | 11 | 0.62758 | 0.92776547 | $<-0.000029$ |
| 4 | 6 | 8 | 0.6 | 0.92545868 | $>0$ |

**[P][R]** Strict slack in the first line proves the long-clock assertion and supplies (7). The second line is useful at $z=0$. Applying it indiscriminately at positive heights loses the stated exponent. This explains why the confinement number cannot just replace the general stopping-time bound.

## 8. Reproducible finite evidence

**[C]** Run `bash replay.sh` in the accompanying directory. The replay compiles with `gcc -O2 -Wall -Wextra -Werror -std=c11` and links the math library. It imposes a 240000 KiB virtual-memory limit per process, 12 seconds per calculation and 14 seconds for the combined run. It requires the output checksums. No downloading or floating-point decisions are involved.

### Slice and Fourier tables

**[C]** Take $t=\lceil k/p\rceil$, hence $\lfloor pt\rfloor=k$. The five requested tilts and $1\le k\le13$ give 65 cases. For a reproducible small interval test set $n=\lceil t/3\rceil$, $I=[\lceil m2^{n-t}\rceil,\lceil 2m2^{n-t}\rceil)$. This uses the actual clock and weight in the height scale. The final runs of the table are below. Entropy means $\log(B^2/E_2)/t$, truncated to eight decimal places.

| $p$ | $k$ | $t$ | $B$ | support | max fiber | $E_2$ | entropy | hits |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| .65 | 13 | 20 | 77520 | 44802 | 12 | 198656 | .74423245 | 22 |
| .70 | 13 | 19 | 27132 | 17527 | 8 | 56872 | .71894655 | 19 |
| .75 | 13 | 18 | 8568 | 6050 | 5 | 15364 | .67901218 | 8 |
| .80 | 13 | 17 | 2380 | 1810 | 4 | 3772 | .62072810 | 2 |
| .85 | 13 | 16 | 560 | 456 | 3 | 792 | .53932558 | 0 |

**[C]** At the exact $3/4$ slice $(16,12)$ the counts are $B=1820$, support $1356$, $E_2=2968$, three hits. Every strict Cauchy test fails. `energy.tsv` gives percent tilt, $k,t,m,B$, support, maximum multiplicity, energy, $n$, endpoints and hits. `renyi.tsv` compares entropy to $\log(m)/t$. `geometric.tsv` gives the separate exact rational $D_k$ and primitive squared mass through $k=6$ for these tilts and the fair law. The latter uses the cyclic recurrence (4) along the powers of two, directly checking orbit length, mass, contraction and projections.

**[P][C]** `coefficients.dat` encodes **every complex coefficient exactly**. A row $(100p,k,j,i,a,b)$ contributes $aZ^i+bZ^{i+d}$ for $d=3^{j-1}$. Sum rows at that tilt, depth and $j$ and set $Z=\exp(2\pi ih/3^j)$ for each unit $h$ to obtain $\widehat f(3^{k-j}h)$. Missing rows vanish, the constant frequency is $B$. The reduction uses $Z^{2d}=-1-Z^d$. With $f_j$ the histogram folded to $3^j$, the coefficients are $f_j(i)-f_j(i+2d)$ and $f_j(i+d)-f_j(i+2d)$.

**[P][C]** The squared shell sum is $d\sum_i2(a^2+b^2-ab)$ since the sum of primitive characters at a difference $v$ is $3^j\mathbf1_{3^j\mid v}-d\mathbf1_{d\mid v}$. For interval coefficients $(u,v)$ the signed shell contribution before normalization is $d\sum_i(2au+2bv-av-bu)$. `shells.tsv` gives percent tilt, $k,j$, folded energy and the two shell sums. The replay verifies both against differences of successive folded counts, totals the shells, checks direct forward iteration of hits and independently enumerates combinations in Python. Squared discrepancy products use widened integers and are checked again with arbitrary precision.

### Peak census and larger lifts

**[C]** The requested prefix maximum is over $2\le x<2^n$, excluding the undefined denominator at 1. The following ranges compress all 19 rows per map. The exact statistic in every cell is $\log M/\log x$ at the displayed pair. The finite prefix maximum can be dominated permanently by one small start and is not an estimator that discards early outliers.

| Odd branch numerator | $n$ | maximizing $x$ | $M$ | ratio truncated |
|---|---:|---:|---:|---:|
| $3x+1$ | 4 | 3 | 8 | 1.89278926 |
| $3x+1$ | 5–22 | 27 | 4616 | 2.55998222 |
| $3x-1$ | 4 | 9 | 28 | 1.51655162 |
| $3x-1$ | 5–7 | 17 | 136 | 1.73395162 |
| $3x-1$ | 8–20 | 153 | 16606 | 1.93174421 |
| $3x-1$ | 21–22 | 1467393 | 3293075932912 | 2.02992093 |
| $3x+5$ | 4–22 | 3 | 76 | 3.94200336 |
| carry-free | 4 | 5 | 7 | 1.20906195 |
| carry-free | 5–22 | 17 | 31 | 1.21204681 |

**[P][C]** The carry-free convention identifies the integer bits with polynomial coefficients over $\mathbb F_2$. Divide by $X$ on even inputs, and use $((1+X)f+1)/X$ on odds. In bit encoding this odd operation is XOR of the input and its right shift. Degree never increases, so the intrinsic degree-height peak ratio is exactly one for every positive-degree input. The table uses integer bit values for comparison. For each of these four maps the program follows uncached states to an already solved state or a repeated state. It assigns the whole cycle its maximum before unwinding the transient and checks the peak recurrence for every cached start. Only new absolute peak records can improve a log ratio, since later denominators are larger. The Python checker retraces those candidates and compares disjoint rational enclosures, checking small ranges separately.

**[C]** `maxima.tsv` includes two additional controls through $2n$ steps only. For $5x+1$ at $n=22$ the maximizing pair is $(7,3183073)$ and for $3x+d(x)$, $d(x)=1+6\mathbf1_{3\mid x}$, it is $(31,4616)$. The former trajectory segment gives no proof of divergence. The offset is in the required bounded congruence class.

**[C]** The search seeds come from the [Roosendaal path record table](https://www.ericr.nl/wondrous/pathrecs.html), [Göransson's record computation](https://collatz.talonsystems.no/) and the [larger candidate list by Little-Success-3029](https://www.reddit.com/r/Collatz/comments/1yaem7a/records_de_hauteur/). Only the inputs are taken from these sources. The replay recomputes all shortcut heights and checks every listed path to 1.

**[C]** For each seed $s$, use targets $T^a s$ at $a=12,18,22,26,30$. Enumerate inverse branches to depth 30, always allowing doubling and allowing $(2y-1)/3$ at $y\equiv2\bmod3$. Multiples of three have no odd ancestor under further doubling and can be pruned after testing the current node. Choose the smallest odd predecessor above the designated cutoff and at most $4s$ outside the seed orbit. Check the join, both residue formulas of §2 and the full forward trajectory. Three results from `lifts.tsv` follow. Each tuple $(a,b)$ means $T^b x=T^a s$.

| Seed $s$ | $(a,b)$ | Constructed $x$ | First peak time | Ones | First 1 | Ratio truncated |
|---:|---:|---:|---:|---:|---:|---:|
| 42442462583433118674943 | (12,14) | 56589950111244158233257 | 422 | 314 | 1068 | 2.00126035 |
| 1260917476768580817891967 | (12,14) | 1681223302358107757189289 | 337 | 261 | 1065 | 1.95277370 |
| 11906939580479701115940975 | (12,19) | 18815904522239527689388207 | 374 | 287 | 1124 | 1.96336455 |

**[C]** The respective shortcut maxima are

- $3421016137608217761204320547160943838806741432$
- $202845017203345459060082809826793006815030426480$
- $41986224814903877908228085859845361199135798048868$

**[R]** These lifts share peaks with smaller inputs, so they cannot be new absolute path records. The first listed seed itself has ratio $2.01231025\ldots$. Neither that finite value nor any fixed number of lifts supplies a limsup inequality.


### Control comparison and numerical safeguards

**[C]** The common clock test in `controls.tsv` uses the octave $[2^{t-1},2^t)$, the number of distinct initial $t$-bit words, crossings of $2^{2t}$ by $2t$, no drop through $2t$, and largest peak through $2t$. At $t=12$ the 2048 inputs give the following counts in file order.

| Map | Words | Crossings | No drop | Largest peak |
|---|---:|---:|---:|---:|
| $3x+1$ | 2048 | 0 | 34 | 638468 |
| $3x-1$ | 2048 | 0 | 33 | 417718 |
| $3x+5$ | 2048 | 0 | 29 | 3405154 |
| carry-free | 2048 | 0 | 0 | 4095 |
| $5x+1$ | 2048 | 198 | 431 | 208577473958 |
| variable offset | 1371 | 0 | 32 | 638468 |

**[P][C][R]** For a constant odd tripling offset $d$ prime to 3, the score becomes $dQ$, a unit permutation on the ternary group. Thus every collision energy and conductor energy is identical for $+1,-1,+5$, although the interval phases and actual excursions can differ. The checker compares all slices through length ten and verifies the indicated cycles at $5,17$ for the negative offset, $187$ for offset five, and $13,17$ for quintuple-plus-one. For the quintuple map the multiplier and modulus change and the fair drift is positive. The polynomial map lacks the real tripling multiplier. The variable offset depends on the evolving state and the same binary word need not give a common forcing term. Its smaller word count illustrates this failure. None of the shared moment estimates excludes cycles.

**[P][C]** The two-piece moments use the transposed formula $e=\sum_d(\sum_x\nu(x)\nu(x+d))^k$. The binary input law is the reflection of $\nu$. Round its masses up in units $2^{-36}$, recover autocorrelations by number-theoretic transforms at primes $998244353,1004535809$, and combine by the Chinese remainder theorem. The code checks trial divisors, the root orders, and that the product exceeds the zero-shift sum of squares, which bounds every autocorrelation by Cauchy. If $z$ is the integer correlation and $s$ the common shift used to fit 29 bits, start at $2^{30}$ and iterate $t\mapsto\lceil t\lceil z/2^s\rceil/2^{29}\rceil$. The resulting sum divided by $2^{30}$ and multiplied by $2^{(29+s-72)k}$ bounds $e$ above. The pairs of precisions and biases used in the schedule are specified by `stopping.py`. Rounding upper costs up and lower slope bounds down to billionths precedes the action test.

**[P][C]** The rectangular check rounds masses up in units $1/D$, where $D=2^{17}/q^{11}$ for three rows and $5^8$ for four. Let $P$ be the sum of the $k$th powers of the integer masses and $R$ the sum of their products at the specified shifts. Then $R\le P$ by Hölder. Starting at $2^{38}$, apply $t\mapsto\lceil t\lceil2^{32}R/P\rceil/2^{32}\rceil$ a total of $j$ times. The sum times $2^{-38}(P/D^k)^j$ bounds $e$ above. Four-row enumeration sorts the three shifts with permutation multiplicity. For triples put a largest circular gap last, dividing the six orders by the number of ties. No three distinct points have nontrivial rotational symmetry on a group of order a power of two. A double point has three orders, keeping one antipodal representative, and a triple point has one. The replay verifies total multiplicities and size bounds. Scaled products use unsigned 128-bit intermediates.

**[P][C]** For rational log enclosures, normalize $x=2^a v$ with $1\le v<2$ and use $y=(v-1)/(v+1)$. Compute the first 52 terms of $2\sum_{i\ge0}y^{2i+1}/(2i+1)$ by downward integer rounding at scale $2^{144}$, including the evaluation at 2. The tail is below one scaled unit as $y\le1/3$. Rounding the initial $y$ costs at most three units by differentiation. The power recurrence propagates error with factor at most $1/9$, so term division and recurrence floors cost fewer than $2\cdot52(1+9/8)$ units. An allowance of 512 units encloses each natural log. A lower numerator divided by an upper denominator gives the lower binary log with error below $2^{-130}$. The entropy and moment comparisons use much larger slack. For example the entropy arguments used in numerical tests lie between $0.03$ and $0.97$, where $|H'|<6$, and errors from the fixed rational combinations in the moment bounds are below $10^{-25}$. The peak comparisons use both interval endpoints and resolve exact rational ties by integer powers. All displayed decimal truncations refer to the underlying real ratios or to specified upper estimates.

## 9. What survives the tests

| Status | Mechanism | Consequence |
|---|---|---|
| [P] | Ternary lift plus simple-path reciprocal sum | Uniform input scale, including tilted clocks |
| [P] | Rank counting and shared suffixes | Exact fixed-slice exponential collision rate |
| [R] | Global Parseval and support size alone | Exponential deficit for a prescribed short interval |
| [R] | Transplant of rapid fair-gap Fourier decay | Polynomial obstruction at every fixed tilt above $2/3$ |
| [P] | Removing separated gaps with a height charge | Strict counting improvement near the quadratic point |
| [P] | Repeated first drops and the moving floor | Power saving below the clock in (6), and the landing remainder in (7) |
| [R] | Positive counting exponent interpreted as existence or emptiness | Neither conclusion follows |
| [H] | Interval-specific signed discrepancy, or a new arithmetic family | Needed for a fixed lower-exponent gain by these routes |
| [H] | Global peak law and all-time landing remainder | No resolution of the quadratic conjecture |

**[H]** The immediate lower-bound question is whether a prescribed positive interval can be missed along all sufficiently large clocks at some fixed climbing slope with $1+\alpha g(p)>\lambda$ and $\alpha I(p)<1$. The remaining upper-bound question already appears for $C=2$ in trying to replace an exponentially small fraction of starts by an empty set above a fixed exponent smaller than $2\lambda-1$.
