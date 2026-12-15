# Stage-2 Certified Dossier #29 — Extremal Statistics, Fano Obstruction and Reachability Orders of Collatz-Type Graphs, and the Geometry of the Affine Group $G_{q,d}$ (Continents 125–126)

> **Epistemic Status:** **`STAGE-2 CERTIFIED` (Stage-1 Wave 115B + Cross-Model Hostile Referee Certification Wave 125, errata `E1–E4` absorbed).** Paper mathematics with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **External dependency map (`[R]`):** only R. Strebel, *Notes on the Sigma invariants*, [arXiv:1204.0214](https://arxiv.org/abs/1204.0214) v2, (A2.1)–(A2.2) and Theorem A2.3, for the definition and generator-independence of $\Sigma^1$. The independence argument needed here is also proved in §9.
> **Scope boundary:** Permanent negative and structural theory. Every theorem holds verbatim for the controls $3x-1$, $3x+5$ and $5x+1$, which have nontrivial positive cycles. Nothing here proves or refutes cycle-freeness or non-divergence. Stage-1 record: [`wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md`](../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md).

**Tags.** `[P]` proof given here; `[C]` replayable finite assertion; `[R]` checked external or repository reference; `[H]` hypothesis or open question. A tag governs its whole paragraph, display or table. A computational enclosure of a limit carries both `[P]` and `[C]`.

**[H]** On positive integers the frozen map halves even inputs and sends odd inputs to $3x+1$. The target says every orbit reaches 1. Nothing below assumes this, finite stopping time, absence of other cycles, or random parity beyond an initial binary horizon.

---

## Main results

- **[P]** For three time conventions, the box-induced graphs have limiting independence, matching and vertex-cover densities and a hard-core pressure at every activity $\lambda>0$. At multiplier 3 they are identical for offsets $d=1,-1,5$. The proof uses finite incoming trees and exact additive increments, and it remains valid in components with an infinite forward path.
- **[P][C]** For the shortcut the limiting independence density lies in $[0.59473175,0.59475017]$ at $q=3$ and $[0.63779696,0.63806783]$ at $q=5$. The pressure intervals at $\lambda=1$ are disjoint too, and the same separation holds for the other two clocks (Table 1).
- **[P]** The doubling and branching hypergraphs have Property B. For two fixed positive time gaps, the **only** obstruction to Property B for distinct orbit triples of any countable partial function is a seven-point **Fano** configuration on a cycle coset (Theorem 5). The $3x-1$ control realizes it. After identifying mutually reachable vertices, the reachability order has dimension at most two, with exact width densities.
- **[P]** In the branch generators every positive word has word length exactly its letter count. Over $\mathbb Q$ the BNS complement of $G_{q,d}$ has **two** points; over the carry-free function field it has **three**. The three arithmetic places give a bi-Lipschitz word-metric estimate, yet their local integrality tests can miss the **entire** reduced cycle denominator (Theorem 13, `F12-GGT`). This blindness persists under any fixed finite set of extra congruences and under exponentially improving approximation at the three places.

**[R]** Scope follows [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and §§1–2 of [`docs/STATUS.md`](../../docs/STATUS.md). The prior shortcut local limit is Theorem 92.1 of [`multiplicative-threshold-and-local-limits.md`](./multiplicative-threshold-and-local-limits.md). The control and layout results of [`wave111a`](../autopsies/wave111a-c109-rotating-local-limit-and-c110-fusion-graphs.md) (certified as [`rotating-local-limit-and-fusion-graphs.md`](./rotating-local-limit-and-fusion-graphs.md)) concern other invariants. We use only the height coordinate and derive the incoming law needed here. No new local weak limit is claimed. Continent 126 concerns affine maps on the whole ring, independently of the parity-tree automorphism problem.

---

# I. Continent 125 — Extremal statistics, colourings and orders

## 1. Three clocks and the box graph

**[P] Conventions.** Let $q\in\{3,5\}$ and let $d\ge-1$ be odd with $q\nmid d$. Put
$$
T(x)=\begin{cases}x/2&2\mid x\\ (qx+d)/2&2\nmid x,\end{cases}\qquad
C(x)=\begin{cases}x/2&2\mid x\\ qx+d&2\nmid x,\end{cases}\qquad
U(x)=\operatorname{oddpart}(qx+d)\ \ (x\text{ odd}).
$$
Let $V_N=[1,N]\cap\mathbb Z$ (odd elements only for $U$) and $\rho=1,1,\tfrac12$ respectively. The **box graph** $G_N$ keeps exactly the arrows $x\to F(x)$ with **both** ends in $V_N$. For independence, matching, cover, hard-core and proper colouring we use the underlying simple graph: loops are discarded and antiparallel pairs identified. All extensive quantities are divided by $N$, also for $U$; multiply limiting $U$ values by 2 for normalization per odd vertex. Logarithms are natural unless a base is shown.

**[P] Why the box convention matters.** Keeping exterior endpoints gives a different model. Excluding loops, the number of odd sources whose arrow leaves the box is $(\tfrac12-\tfrac1q)N+O_d(1)$ for $T$ and $(\tfrac12-\tfrac1{2q})N+O_d(1)$ for $C$. Their images are distinct exterior vertices, so adding them creates pendant leaves and even changes the vertex normalization. In $G_N$ an odd shortcut arrow requires $x\le(2N-d)/q$, an odd raw arrow $x\le(N-d)/q$, and an even preimage $2y$ requires $y\le N/2$. For $U$, intermediate values may exceed $N$. An infinite tree without a ceiling and a rule that requires intermediate $C$-states inside the box do not compute the same three observables.

## 2. Extinction of the incoming computation

**[P] Theorem 1.** Sample $u$ uniformly on $(0,1]$ and $z$ independently as a uniform $q$-adic integer (uniform compatible residues modulo every $q^k$). Here $u$ represents $y/N$ and $z$ represents $y/d$. For $C$, also sample a fair independent parity bit at the root. Build predecessors by the table below and suppress every entry with new height greater than 1.

| clock | new height | new residue | admission and parity |
|---|---:|---|---|
| $T,C$ | $2u$ | $2z$ | always, even |
| $T$ | $2u/q$ | $(2z-1)/q$ | $2z\equiv1\bmod q$, odd |
| $C$ | $u/q$ | $(z-1)/q$ | even parent and $z\equiv1\bmod q$, odd |
| $U$ | $2^ju/q$ | $(2^jz-1)/q$ | each $j\ge1$ with $2^jz\equiv1\bmod q$, odd |

The resulting incoming tree is almost surely finite, and its finite truncations give the limiting frequencies of the corresponding incoming computations in $G_N$. In particular the offset disappears, including for negative $d$.

**[P] Proof of the sampling assertion.** The integer predecessors are $2y$, $(2y-d)/q$, $(y-d)/q$ and $(2^jy-d)/q$ in the listed rows. An odd inverse consumes exactly one residue digit, after which the known precision drops by one. Parity tests follow by reduction mod 2, and divisibility in the last row gives the exact valuation $j$. For fixed depth and $u\ge\delta>0$ only finitely many exponents occur, since after $i$ odd inverses all heights are at least $\delta/q^i$. On any fixed path, bounded additive errors vanish after division by $N$. Heights exactly equal to a cutoff form a finite set. On each remaining interval, residues are equidistributed by counting progressions modulo $2q^k$, using invertibility of $d$ modulo $q^k$. Let $\delta\downarrow0$. Two distinct incoming paths to the same root cannot merge at a common vertex, since determinism would force a return to the root; the bounded-cycle exception is handled in Theorem 2.

**[P] Proof of extinction.** A specified inverse path with $k$ odd inverses and $s$ doublings ends at height $2^su/q^k$. Its residue condition has probability at most $q^{-k}$, because after clearing denominators the numerator has unit coefficient $2^s$ on $z$. No independence between branches is used. For $\theta>0$, majorize the height indicator by $(q^k/(2^su))^\theta$. At depth $n$ this bounds the conditional probability of a surviving path by $u^{-\theta}B^n$, where
$$
B_T=2^{-\theta}(1+q^{\theta-1}),\qquad B_U=q^{\theta-1}\sum_{j\ge1}2^{-j\theta}=\frac{q^{\theta-1}}{2^\theta-1}.
$$
Both equal 1 at $\theta=1$, with derivatives $\tfrac12\log q-\log2$ and $\log q-2\log2$ there. Take $\theta$ slightly above 1 for $q=3$ and slightly below 1 for $q=5$.

For $C$, read inverses from the root. Apart from a possible initial odd inverse, each odd inverse is preceded by an even inverse; pair them. A pair has the shortcut weight $2^{-\theta}q^{\theta-1}$ and an unpaired even step has weight $2^{-\theta}$, so the block weights sum to $B_T$. Truncate at $n$ blocks and use $(1+q^{\theta-1})u^{-\theta}B_T^n$. In all cases, integrating over $u\ge\delta$ bounds the tail by
$$
\delta+c\,\delta^{-\theta}B^n,\tag{1}
$$
which tends to zero exponentially for a suitably decreasing $\delta$. The tree is finitely branching for every $u>0$, so unbounded size would need unbounded depth. $\square$

## 3. Extremal densities and pressure

**[P] Theorem 2.** On the finite random tree of Theorem 1, define root messages bottom-up over children $i$ (empty products equal 1):
$$
b=\prod_i(1-b_i),\qquad R=\lambda\prod_i(1+R_i)^{-1}.
$$
The limits of $\alpha/N$, $\nu/N$, $\tau/N$ and $N^{-1}\log Z(G_N;\lambda)$ exist unconditionally and equal
$$
\boxed{\ \rho\,\mathbb E b,\qquad \rho(1-\mathbb E b),\qquad \rho(1-\mathbb E b),\qquad \rho\,\mathbb E\log(1+R)\ }\tag{2}
$$
They are computable by convergent bounded-depth rational computations for rational $\lambda$, with elementary log intervals. The pressure is 1-Lipschitz in $\log\lambda$ (its derivative is the normalized mean occupation, at most $\rho\le1$), so rational activities determine it at every real $\lambda>0$.

**[P] Proof.** *Cycles are negligible.* Each component of a finite partial function ends in one sink or one directed cycle. For any length bound $L$, each $T$- or $C$-word has at most one fixed point, since its multiplier $q^k2^{-s}\ne1$. A cyclic $U$-word of length $k$ satisfies $2^{\sum j_i}=\prod_i(q+d/x_i)\le(q+|d|)^k$, so bounded lengths allow finitely many exponent lists and fixed points. Cycles longer than $L$ number at most $N/L$. Hence there are $o(N)$ cycles.

*Cutting cycles.* Cut one arrow per directed cycle to obtain a forest. Deleting an edge changes each optimum by at most 1. For the partition function, removing one fixed endpoint from each set containing both ends of the edge is injective, so $Z(G)\le Z(G-e)\le(1+\lambda)Z(G)$. Loops and 2-cycles cause no larger error. At incoming depth $h$, at most $h+1$ roots per cut see the missing arrow.

*Exact increments on a tree.* At each vertex, let the increment be the optimum on its descendant (incoming) tree minus the sum of the child optima. For independence, excluding the root gives 0 and including it gives $1-\sum b_i$, which yields $b=\prod(1-b_i)$. For matching, the root either stays free or gains one edge to a child, whose own matching then loses its increment. So the matching increment is 1 iff some child has matching increment 0, which by induction equals $1-b$. Gallai gives $\tau=|V_N|-\alpha$ in every graph. For hard-core weights, the ratio of included to excluded partition sums is $R$, and the log-increment is exactly $\log(1+R)$.

*Limit.* Summing increments telescopes to the optimum. Replacing depth-$h$ messages by arbitrary admissible boundary values changes bounded root contributions only on trees that reach depth $h$, and by Theorem 1 and (1) their proportion vanishes as $N\to\infty$ and then $h\to\infty$. No Gibbs uniqueness or forward-orbit hypothesis is used. The same per-edge bounds give identical limits under any $o(N)$ arrow changes. Finally, $\lambda^{\alpha}\le Z\le2^{|V_N|}\lambda^\alpha$ for $\lambda\ge1$ gives $f(\lambda)/\log\lambda\to\lim\alpha/N$. $\square$

## 4. Numerical certificates

**[P][C] Table 1 (bounds on limits).** Closed intervals, both endpoints in units of $10^{-8}$. The middle column applies to both $\nu/N$ and $\tau/N$.

| clock, $q$ | $\alpha/N$ | $\nu/N=\tau/N$ | $f(1)$ |
|---|---:|---:|---:|
| T, 3 | 59473175–59475017 | 40524983–40526825 | 52152721–52152741 |
| T, 5 | 63779696–63806783 | 36193217–36220304 | 54360453–54360484 |
| C, 3 | 64895476–64896796 | 35103204–35104524 | 55096072–55096091 |
| C, 5 | 65166477–65191487 | 34808513–34833523 | 55865881–55865900 |
| U, 3 | 29431871–29690205 | 20309795–20568129 | 26269600–26269810 |
| U, 5 | 30557472–32758402 | 17241598–19442528 | 27406934–27413975 |

**[P]** Hence moving from $q=3$ to $q=5$ strictly increases all three independence densities and pressures at $\lambda=1$, and strictly decreases both dual densities. The pressure functions therefore differ. No strict ordering at intermediate activities is needed.

**[P][C] Stage-1 certificate.** A deterministic quadrature over height cells. Ignore $u\le2^{-24}$ at cost at most $2^{-24}$ per unscaled expectation at $\lambda=1$. Use $K=10,7$ and step $s=3,4$ for $q=3,5$. Split the rest at all breakpoints $q^i/2^j$ with $0\le i\le K$, $j\ge0$, using the right endpoint of each right-closed cell. Set $J_i=\lfloor\log_2(q^i/u)\rfloor$ and precision $k=\max(2,K-\lfloor J_0/s\rfloor)$. Average over **all** $q^k$ residues (and both root parities for $C$), and return the whole interval $[0,1]$ for both messages at the $k$-th odd inverse. All earlier tests are constant on the cell. There is no sibling-independence approximation. The memoized state after $i$ odd inverses and $j$ halvings is the residue modulo $q^{k-i}$ at height $2^ju/q^i$. Each operation $m/(1+R_i)$ is rounded outward on the $2^{-29}$ grid.

**[P] Log certificate.** For $x=j/2^{14}$ and $y=x/(2+x)\le\tfrac13$, evaluate $2\sum_{i=1,3,\dots,21}y^i/i$, rounding down in units of $2^{-30}$. The scaled tail is below $2^{31}3^{-23}/(23\cdot\tfrac89)<1$. Each power step loses at most $e/9+\tfrac83$, so at most 4 units by induction. Division floors bring the total to at most $2\cdot11\cdot5=110$ units. Linear interpolation of the concave logarithm underestimates by at most $2^{-28}/8$ before rounding. Adding 128 units therefore bounds the upper endpoint. All products fit in signed 64-bit integers, since $q^K\le78125$ and height cross products are at most $2^{24}(q^K)^2$.

**[C] Table 2 ($N=10^6$, exact).** Columns give independence, matching, cover, simple chromatic number, directed cycles (including fixed points), width and height of the cycle-quotiented internal order, and the lower endpoint $l$ of the finite pressure interval $[l,l+1]\cdot10^{-10}$ for $N^{-1}\log Z(G_N;1)$. The count $i(G_N)=Z(G_N;1)$ is exact. Table 1 is **not** inferred from Table 2; finite values can sit slightly outside the limit intervals because of finite-size effects (e.g. C 3,+1).

| map | $\alpha$ | $\nu$ | $\tau$ | $\chi$ | cycles | width | height | $l$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| T 3,+1 |594747|405253|405253|2|1|333334|218|5215275034|
| T 3,−1 |594742|405258|405258|3|3|333333|174|5215271926|
| T 3,+5 |594744|405256|405256|3|6|333333|180|5215273334|
| T 5,+1 |637945|362055|362055|3|3|400000|211|5436046212|
| C 3,+1 |648961|351039|351039|3|1|416666|295|5509606396|
| C 3,−1 |648965|351035|351035|3|3|416667|265|5509608595|
| C 3,+5 |648963|351037|351037|3|6|416667|275|5509608195|
| C 5,+1 |651802|348198|348198|3|3|450000|301|5586588493|
| U 3,+1 |295888|204112|204112|2|1|208334|131|2626971770|
| U 3,−1 |295884|204116|204116|3|3|208333|121|2626970135|
| U 3,+5 |295867|204133|204133|3|6|208333|109|2626969254|
| U 5,+1 |314657|185343|185343|3|3|206250|99|2741006502|

**[P][C] Finite algorithm (Stage-1).** Peel indegree-zero vertices, accumulating per parent the two independent-set optima, the two counts conditional on root occupancy, and the matching numbers with the root free or unrestricted. Process each directed cycle as a weighted path, conditioning on the first vertex. Matching takes the larger of the open path and the closing-edge case. A 2-cycle has one simple edge and a loop has none. Counts are exact GMP integers, and logs are bounded by an odd series through order 47, with total error $<10^{-16}$. The equality $\nu=\tau$ in Table 2 is empirical at these cutoffs; an odd triangle has $\nu=1<2=\tau$.

## 5. Property B and the role of cycles

**[P] Convention.** A strict triple has three distinct vertices; a repeated image may be treated as a smaller constraint only when specified. An ordinary edge has two distinct ends. Keeping a loop as a singleton forbids every proper colouring, which matters at $U(1)=1$ for $3x+1$ and $T(1)=1$ for $3x-1$.

**[P] Theorem 3.** For all four maps, each family below with a separating pair has chromatic number exactly 2. This remains true when the remaining entry repeats an endpoint and the pair is kept.

| family | separating colouring |
|---|---|
| $\{x,2x,qx+d\}$ on all or on odd $x$; $\{x,2x,(qx+d)/2\}$ on odd $x$; a parent with both inverse children; all doubling pairs together | $v_2(x)\bmod2$ |
| $\{x,(qx+d)/2,(qx+d)/4\}$ when integral | the last two form a doubling pair, coloured by $v_2\bmod 2$ |
| $\{x,qx+d,T^2x\}$, $\{x,4x+1,qx+d\}$ | ordinary parity ($qx+d$ and $x$ have opposite parity) |
| $\{(2v-d)/q,4v\}$ where integral and positive | odd versus even |
| $\{x,4x+1,U(x)\}$, also when the two sources are not siblings | parity of the number of successive steps $y\mapsto(y-1)/4$ that stay in the positive integers |

**[P]** The last rule works because $x\mapsto4x+1$ adds exactly one such step. Actual consecutive odd $U$-siblings are $x$ and $2^hx+(2^h-1)d/q$ with $h=\operatorname{ord}_q2=2,4$ at $q=3,5$. Their raw odd images differ by the factor $2^h$, so $\lfloor v_2(qx+d)/h\rfloor\bmod2$ separates them. Consequently the sibling hypergraph of each $U$ map is 2-colourable, and no finite subfamily needs three colours. No single colouring in the table is claimed to work for arbitrary unions of rows.

**[P] Theorem 4.** For any countable partial function $F$, the simple graph has chromatic number 1 if it has no edges, 3 if $F$ has an odd directed cycle of length at least 3, and 2 otherwise. A single binary colouring avoids every monochromatic connected vertex set of size at least 3. It therefore handles at once the path triples $\{x,Fx,F^2x\}$ (for each of $C,T,U$ separately), all strict parent-and-two-children triples, and numerical arithmetic progressions among such consecutive triples.

**[P] Proof.** An undirected simple cycle forces a directed cycle, since every edge needs a source on it and each vertex supplies at most one. A component contains at most one cycle. Alternate colours around a cycle, leaving one equal-coloured edge if its length is odd, and alternate into all attached trees. In acyclic components alternate by undirected distance from any base vertex, also when there is no terminal vertex. The monochromatic edges form a matching, which proves the triple assertion. A third colour on one endpoint of each defect edge gives a proper colouring, and odd cycles require it. $\square$

**[C] First cutoff with $\chi=3$** (least maximum element of an odd cycle of length at least 3; "$>10^6$" means none through that cutoff):

| clock | $3,+1$ | $3,-1$ | $3,+5$ | $5,+1$ |
|---|---:|---:|---:|---:|
| T | $>10^6$ |10|4|8|
| C |4|20|20|16|
| U | $>10^6$ |91|37|43|

**[P][C]** Before these cutoffs $\chi=2$ once there is an edge. The first non-loop $U$ edge appears at $N=5,3,7,3$, and the first edge for the other clocks at $N=2$. The $3,-1$ cycle $5,7,10$ is a triangle for $T$ and collapses to a single simple edge ($5\leftrightarrow7$) for $U$. The $3,+5$ shortcut already has the triangle $1,4,2$, so its 27-step cycle at 187 is far from the smallest odd cycle there. **[H]** The infinite $T$ and $U$ dichotomies at $3,+1$ are open; an even nontrivial cycle or an escaping orbit need not violate bipartiteness.

## 6. Fixed gaps, varying gaps and Schur constraints

**[P] Theorem 5 (fixed gaps; Fano obstruction).** Fix $0<u<v$ and keep only triples of distinct vertices $\{x,F^ux,F^vx\}$. On a directed cycle of length $m$, skip the test if $0,u,v$ are not distinct modulo $m$. Otherwise put
$$
g=\gcd(m,u,v),\quad n=m/g,\quad a=u/g,\quad b=(v-u)/g,\quad c\equiv-v/g\pmod n .
$$
The hypergraph has a binary colouring **unless** some such cycle has $n=7$ and $\{\pm a,\pm b,\pm c\}$ is the set of all six nonzero classes modulo 7. In that exceptional case its chromatic number is 3.

**[P] Reduction.** On a cycle, the translates of the triple split into cosets modulo $g$. Off the periodic set, require $x$ to differ in colour from $F^ux$ when defined. This extends any colouring of periodic points by induction on distance to the periodic set. On components that never reach it, the graph of $F^u$ is a forest, so alternate. In the reduced cyclic problem on $\mathbb Z_n$, $\gcd(a,b,n)=1$, and since $a+b+c\equiv0$ the same holds for every pair of sides. If $n$ is even some reduced side is odd, and position parity works.

**[P] Odd cyclic lemma (reduced triples, $n$ odd).** Write $\langle x\rangle$ for the representative of $x$ in $[-\tfrac{n-1}2,\tfrac{n-1}2]$. Suppose that for some multiplier $k$
$$
\langle ka\rangle+\langle kb\rangle+\langle kc\rangle\ne0 .
$$
Then the sum is $\pm n$ and all three terms share a strict sign, so in circular order the three multiplied points have gaps at most $\tfrac{n-1}2$. They therefore cannot lie in any $\tfrac{n+1}2$ consecutive residues, which would leave a gap of at least $\tfrac{n+1}2$. Colour $t$ by which of the two arcs cut after residue $\tfrac{n-1}2$ contains $kt$. This works for every translate, even for non-unit $k$.

**[P]** Suppose instead the sum vanishes for every $k$. No two sides are opposite, or the third would be 0. Two equal sides $s$ are also impossible: some multiple of $s$ has centred value $n(h-1)/(2h)>n/4$, where $h\ge3$ is the additive order, and twice that cannot be cancelled by one centred value. Consider the unnormalized DFT in $k$ of $\langle ks\rangle$. By periodicity it vanishes at frequencies not divisible by $\gcd(s,n)$, and it is nonzero at frequency $s$. For a unit $s$ and nonzero frequency $t$ its magnitude is
$$
\frac{n}{2\,|\sin(\pi t s^{-1}/n)|},
$$
obtained by permuting $k\mapsto ks$, shifting the centred ramp to $0,\dots,n-1$, and differentiating $\sum_{j<n}X^j=(1-X^n)/(1-X)$ at the relevant root of unity.

Cancellation at frequency $a$ requires another side whose gcd with $n$ divides $a$, and by pairwise coprimality that side is a unit; rename it $b$. At frequency $b$, a non-unit side contributes zero, and a different unit side (other than $\pm b$) has strictly smaller magnitude. Hence both other sides are units. The centred values of $b/a$ and $b/c$ then have distinct magnitudes at least 2, which is impossible for $n=3,5$. For $n\ge9$, with $\theta=\pi/n$, cancellation would require
$$
1\le\frac{\sin\theta}{\sin2\theta}+\frac{\sin\theta}{\sin3\theta}=\frac1{2\cos\theta}+\frac1{4\cos^2\theta-1}<1,
$$
where the strict inequality uses $\cos(\pi/9)>93/100$ (the map $t\mapsto4t^3-3t$ increases for $t>\tfrac12$, equals $\tfrac12$ at $\cos(\pi/9)$, and is less than $\tfrac12$ at $0.93$). **So $n=7$, and then the three sides are units with pairwise distinct $\pm$ classes. Since $\{\pm1\},\{\pm2\},\{\pm3\}$ are the only such classes modulo 7, $\{\pm a,\pm b,\pm c\}$ contains all six.** *(Erratum E3 absorbed; the lemma needs the reduced hypothesis $\gcd(a,b,n)=1$.)*

**[P] The Fano case.** The seven translates then contain each unordered pair exactly once, forming a Fano plane. In a proper binary colouring every line would have exactly one equal-coloured pair, giving 7 in total. But a split of seven points has at least $\binom32+\binom42=9$ equal-coloured pairs. Three colours suffice: use two colours on one line and a third on its complement. Every other line meets the chosen line in exactly one point, since its three points lie on two other lines each and these six lines are distinct. $\square$

**[P][C] Consequences.** The $3x-1$ odd cycle $17,25,37,55,41,61,91$ of $U$ gives the Fano obstruction for $(u,v)=(1,3)$, and so do the length-7 cycles of the $5,+1$ shortcut. For fixed $(u,v)$ the infinite-graph obstruction is decidable: only $m=7g$ with $g\mid\gcd(u,v)$ matters. Enumerate the finite branch words of those lengths, solve the affine fixed-point equations, and check positivity, integrality, itinerary and least period; for $U$ the exponent bound from Theorem 2 makes this finite. Under a convention that keeps two-position degeneracies on a cycle, one instead gets ordinary step-$s$ edges, which are bipartite exactly when $m/\gcd(m,s)$ is even. A one-position degeneracy cannot be coloured.

**[P][C] Complete test for gaps $(1,3)$.** Only $m=7$ matters. With no vertex cutoff, the period-seven cycles of the twelve systems (listed by least element) are exactly $U_{3,-1}$ at 17, $T_{5,1}$ at 13 and 17, and $C_{5,1}$ at 1. Exactly these three systems require three colours for these gaps. Method: all length-7 shortcut words for $T$; all raw words of length 7 for $C$; for $U$, odd starts with exponent lists satisfying $2^S\le(q+|d|)^7$. Formula (5) gives the unique rational candidate for each word, which is then iterated.

**[P] Unbounded gaps.** For any finite palette, all time gaps together force a monochromatic triple on long distinct orbits, even with equal gaps. $T$ and $C$ have arbitrarily long halving paths. For $U$, choose a large odd $x\equiv-d/(q-2)\pmod{2^{L+1}}$; each step $(qx+d)/2$ loses one bit of this congruence, so the orbit stays odd and strictly increases for $L$ steps. Colour focusing gives the required van der Waerden bound. Set $L_0=1$ and $L_{h+1}=2(r^{L_h}+1)L_h$. In a length-$L_h$ word with no monochromatic 3-term progression there is a centre $c$ with $h$ pairs $c-d_i,c-2d_i$, monochromatic in pairwise distinct colours, all different from the colour at $c$. Among the first $r^{L_h}+1$ consecutive blocks, two are coloured identically at distance $D$. Take the earlier block's centre. At $c+2D$, the directions $d_i+D$ reproduce the old pairs and direction $D$ adds the colour of $c$. Stage $r$ is impossible. This is a progression of **times**, independent of any numerical progression of values.

### Schur–Collatz thresholds

**[P]** Let $N_*(r)$ be the first $N$ for which $[1,N]$ admits no $r$-colouring meeting the constraints. All of $[1,N]$ is coloured even though $U$ contributes edges on odds only. Ordinary Schur permits $x=y$, so doubling pairs are already forbidden and the branching families add nothing. Strict Schur requires $x<y$. Ordinary-Schur finiteness for every $r$ follows by colouring each pair $i<j$ with the colour of $j-i$ and extracting a monochromatic triangle. Greedily retain the largest single-colour forward neighbourhood; starting from $A_{r+1}$ vertices, where $A_0=1$ and $A_{j+1}=1+rA_j$, this suffices.

**[C] Table 3.** Entries are $N_*(2),N_*(3)$. $TU$ is the union of the $T$ and $U$ edges. $H$, $O$, $S$ are the triples $\{x,2x,qx+d\}$ on all $x$, the same on odd $x$, and $\{x,2x,(qx+d)/2\}$ on odd $x$; any doubleton is kept. Map columns use simple edges.

| Schur convention and control | none | T | U | TU | C | H | O | S |
|---|---|---|---|---|---|---|---|---|
| ordinary 3,+1 |5,14|5,13|5,14|5,12|4,13|5,14|5,14|5,14|
| ordinary 3,−1 |5,14|5,14|5,14|5,14|5,14|5,14|5,14|5,14|
| ordinary 3,+5 |5,14|4,13|5,14|4,13|5,14|5,14|5,14|5,14|
| ordinary 5,+1 |5,14|5,14|5,14|5,14|5,14|5,14|5,14|5,14|
| strict 3,+1 |9,24|5,13|7,19|5,12|4,13|8,22|8,22|7,21|
| strict 3,−1 |9,24|5,14|8,22|5,14|5,14|6,21|7,21|7,21|
| strict 3,+5 |9,24|4,13|8,21|4,13|5,14|8,23|8,23|8,22|
| strict 5,+1 |9,24|5,14|9,23|5,14|5,14|9,23|9,24|9,24|

**[P][C] Certificate method.** Generate all constraints with maximum at most 30 and bucket them by maximum. In increasing vertex order, forbid a colour iff all earlier members of some constraint ending at that vertex have it. Try every used colour plus at most one fresh colour. Every valid colouring has a unique renaming by order of first appearance, so the search is complete. The maximum feasible prefix is below 30 in every case. For $3,+1$ under ordinary Schur, three-colour witnesses for $T$, $U$, $TU$ are `010212202010`, `0110220220110` and `01122020110`. Adding doubling pairs to strict Schur restores the ordinary thresholds in all four rows. If the entire universe is restricted to odd numbers, Schur triples disappear and Theorem 4 applies instead.

## 7. The reachability order

**[P] Theorem 6.** Reachability is in general only a preorder; already $1\leftrightarrow2$ for $T_{3,1}$ breaks antisymmetry. Contract each strongly connected component (each directed cycle) to a class and order classes by forward reachability. For paths that stay in $V_N$, the result $P_N$ is a rooted forest order with
$$
\begin{aligned}
\dim P_N&=1\ \text{if }P_N\text{ is a chain, otherwise }2,\\
\operatorname{width}P_N&=\#\{y:\deg^-(y)=0\}+\#\{\text{directed cycles with no external incoming arrow}\},\\
\operatorname{height}P_N&=\max_{x\in V_N}\bigl(1+\#\text{arrows from }[x]\text{ to its terminal class}\bigr).
\end{aligned}\tag{3}
$$
The height line is an exact linear-time evaluation. Initialize every label to 1. When peeling a source $x$, raise its successor's label to the maximum of its old value and $x$'s label plus one. On a remaining cycle take the maximum label there, without adding the cycle length. The answer is the largest terminal label.

**[P] Proof.** Each class has at most one immediate successor. Take two postorders of the forest, the second with the list of roots and every list of children reversed. Comparable classes keep their order in both, and incomparable classes swap at their first separate subtrees, so the two orders form a realizer. Leaves form an antichain, and the subtrees below incomparable classes are disjoint and each contains a leaf, which gives the width formula (including isolated cycles). The unique upward path maximizes chain length from each start. $\square$

**[P] Widths.** For the shortcut put
$$
A_N=\#\{N/2<y\le N:\ y\ge(q+d)/2,\ 2y\equiv d\bmod q\}.
$$
The width is exactly $N-\lfloor N/2\rfloor-A_N$ plus the isolated-cycle term, so
$$
\lim_N\frac{\operatorname{width}P_N}{N}=\frac{q-1}{2q}.
$$
For $C$, the odd slot in the top half has density $1/(2q)$ there, giving $\tfrac12-\tfrac1{4q}$. For $U$, put $h=\operatorname{ord}_q2$ and $j(u)=\lfloor\log_2(q/u)\rfloor$. **Since 2 is a primitive root modulo $q$ for $q=3,5$ ($h=q-1$),** each nonzero residue class mod $q$ has exactly one admissible exponent class, and $\min(h,j(u))$ residue classes have a child. *(Erratum E4 absorbed.)* Hence
$$
\frac12\int_0^1\Bigl(1-\frac{\min(h,j(u))}{q}\Bigr)du=\begin{cases}5/24,&q=3,\\33/160,&q=5.\end{cases}
$$
At $q=3$ the second slot contributes on $u\le3/4$. At $q=5$ the third and fourth contribute on $u\le5/8$ and $u\le5/16$. The $o(N)$ cycle bound removes isolated cycles. The dimension is eventually 2. For every clock the height is $o(N)$: all but the first $h$ classes of a longest chain have an incoming path of length $h$, and by (1) such vertices have arbitrarily small limiting density.

**[P] Quantitative shortcut height.** For some $\epsilon_q>0$ and large $N$, the internal shortcut height lies between $\lfloor\log_2(N/q)\rfloor+1$ and $O_d(N^{1-\epsilon_q})$. For the upper bound take $L=\lfloor c\log_2N\rfloor$ with $c>0$ small. A prescribed $L$-bit itinerary is one residue class modulo $2^L$, since each affine branch maps classes bijectively (its numerator coefficient is odd). So for $M=q^{K_L}/2^L$ and real $s$, the empirical mean of $M^s$ over $[1,N]$ is at most $(1+2^L/N)[(1+q^s)/2^{1+s}]^L$, and the bracket has log-derivative $\tfrac12\log q-\log2$ at $s=0$.

For $q=3$ take small $s>0$. By Markov, outside $O(N^{1-\epsilon})$ starts $M\le N^{-\eta}$, and then $T^L(x)=Mx+O_d((q/2)^L)=O_d(N^{1-\eta'})$. Along one chain these images are distinct before the terminal cycle, so after discarding the last $L+1$ classes the bound follows. For $q=5$ take small $s<0$: off a power-saving set $M\ge N^\eta$, so a start whose next $L$ steps stay in the box is $O_d(N^{1-\eta})$ once $(q/2)^L=o(N)$.

For the lower bound, use the chain $q\cdot2^k,\dots,q$. No cycle contains a multiple of $q$: going backwards along a cycle, halving preimages of multiples of $q$ stay multiples of $q$, but any cycle contains the image of an odd step, which is a unit mod $q$. For the standard shortcut, 1 and 2 are one class, and the chain from the largest power of two has $\lfloor\log_2N\rfloor$ classes for $N\ge2$.

**[P] Full-domain reachability.** If paths may leave $[1,N]$ before returning, use the first-return map $R_N(x)=T^{j(x)}x$, where $j(x)$ is the first $j\ge1$ with $T^jx\le N$ (undefined if none). Then (3) holds exactly with $R_N$ in place of $T$; this is a formula, not an algorithm for detecting non-return. The dimension proof is unchanged. At $q=3$ the same height upper bound holds, since a typical start lands back inside at time $L$, and the lower bound applies too.

**[P]** At $q=3$ the limiting full-domain shortcut width is computable by a converging rational procedure. For each $h$, keep only return arrows with $j\le h$. A vertex has an incoming arrow for this map iff some nonempty inverse path of at most $h$ steps reaches the box, with arbitrary intermediate heights (truncate at the first point inside in inverse time). For a normalized residue $z\bmod3^h$, let $m_h(z)$ be the least cumulative multiplier over points of such paths. Starting from $m_0=+\infty$, $m_h(z)$ is the minimum of
$$
2\min(1,m_{h-1}(2z)),\qquad \tfrac23\min(1,m_{h-1}((2z-1)/3)),
$$
the second only when $2z\equiv1\bmod3$. The limiting indegree-zero fraction is $W_h=\mathbb E(1-1/m_h)_+$. Cycles contribute $o(N)$ for the true return map as well. Each missing arrow hides at most one target, and the missing arrows come from starts that spend their first $h$ steps outside, whose limiting fraction is
$$
E_h=2^{-h}\sum_{w\in\{0,1\}^h}\Bigl(1-\max_{1\le j\le h}2^j/3^{K_j(w)}\Bigr)_+\longrightarrow0 \text{ exponentially}.
$$
Hence the true width density exists, equals $\lim W_h$, and lies in $[W_h-E_h,W_h]$ for every $h$.

**[C]** At $h=10$:
$$
\frac{12341}{62208}\ \le\ \lim_N\frac{\operatorname{width}P_N^{\rm full}}N\ \le\ \frac{10051}{46656}<\frac13 .
$$
**[H]** Sharp height growth beyond these bounds, and a vanishing long-return error at $q=5$, are not established; the positive-drift argument at 5 applies only to paths confined to the box.

---

# II. Continent 126 — The affine group $G_{q,d}$

## 8. Presentation and the free positive monoid

**[P] Theorem 7.** Compose as $gh=g\circ h$ and write $(t,r):x\mapsto t+rx$, so $(t,r)(s,l)=(t+rs,rl)$ and $[g,h]=g^{-1}h^{-1}gh$. Let $X=f_0=(0,\tfrac12)$, $Y=f_1=(\tfrac d2,\tfrac q2)$ and $A=\mathbb Z[1/(2q)]$. Then
$$
G_{q,d}:=\langle X,Y\rangle=dA\rtimes\langle2,q\rangle,
$$
and the positive monoid $\langle X,Y\rangle^+$, with identity adjoined, is free on $X,Y$. In particular $G_{3,1}=G_{3,-1}$ as subgroups and $G_{3,5}$ has index 5 in them. Rescaling $x\mapsto dx$ identifies all three abstractly, with marked generators. At $5,+1$ the ring is $\mathbb Z[1/10]$. The two multipliers give non-isomorphic groups, because their characteristic derived subgroups $\cong\mathbb Z[1/6]$ and $\mathbb Z[1/10]$ differ in 3-divisibility.

**[P] Presentation.** $[X,Y]$ is translation by $-d/q$; in the other common convention $XYX^{-1}Y^{-1}$ translates by $-d/4$, since $XY(x)=(qx+d)/4$ and $YX(x)=(qx+2d)/4$. Define the **words**
$$
u=X^{-1},\quad B=uY,\quad c=uBu^{-1}B^{-1},\quad v=c^{-1}B,
$$
which act by $2x$, $qx+d$, $x+d$ and $qx$. A presentation on $X,Y$ is
$$
\boxed{\ \langle X,Y\mid [u,v]=1,\ \ ucu^{-1}=c^2,\ \ vcv^{-1}=c^q\rangle\ }\tag{4}
$$
All relations hold by substitution. Conversely, on abstract $u,v,c$ with these relations, any finite set of conjugates $u^iv^jcv^{-j}u^{-i}$ lies in one cyclic subgroup (take coordinatewise lower exponents and apply the two power relations). So the normal closure of $c$ is locally cyclic and abelian. Each of its elements maps to a nonzero translation, so it has infinite order, and the closure embeds faithfully into translations. The quotient $\langle u,v\mid[u,v]\rangle\cong\mathbb Z^2$ embeds in the slopes $2^iq^j$. In this presentation $X=u^{-1}$ and $Y=u^{-1}cv$ recover the words, using $u(cv)u^{-1}(cv)^{-1}=c$, so (4) presents $\langle X,Y\rangle$. Modulo 5, $\mathbb Z[1/6]$ has kernel $5\mathbb Z[1/6]$, which gives index 5.

**[P] Structure.** The derived subgroup is the translation subgroup: the quotient is abelian and $ucu^{-1}c^{-1}=c$. So the group is metabelian, hence solvable and amenable (directly: over a large square of exponents $(a,b)$, take translations $2^aq^bd\,E$ for a long interval $E$ on a common denominator grid, which gives Følner sets). It is torsion-free.

**[P] Positive words.** Write words chronologically $w_0\cdots w_{n-1}$, with $g_n=f_{w_{n-1}}\cdots f_{w_0}$ and $K_j=\sum_{i<j}w_i$. Then
$$
r_n=q^{K_n}2^{-n},\qquad t_n=dQ_n2^{-n},\qquad Q_n=\sum_{j:w_j=1}2^jq^{K_n-K_{j+1}}.\tag{5}
$$
The slope determines $n$ and $K_n$, and since $d,q$ are odd the numerator mod 2 determines $w_0$. Cancel it on the right and repeat. So there is no nontrivial positive relation. This is compatible with signed relations in an amenable group. The group acts on the whole localized ring; only the parity-selected branch is the integer step at a given input.

## 9. The BNS invariant and the carry-free comparison

**[R] Convention.** [Strebel, (A2.1)–(A2.2), PDF p. 22](https://arxiv.org/pdf/1204.0214#page=22): $G_\chi=\{\chi\ge0\}$, the Cayley graph has right-multiplication edges, and $[\chi]\in\Sigma^1$ iff the subgraph spanned by $G_\chi$ is connected. Independence of the generating set is [Theorem A2.3, PDF p. 24](https://arxiv.org/pdf/1204.0214#page=24). Replacing nonnegative by nonpositive reverses the rays named below.

**[P] Generator independence (self-contained).** Replace each letter of one finite generating set by a fixed word in another, with uniform prefix loss $D$. For an endpoint $g$, choose a positive power $h$ of a letter in the second alphabet with $\chi(h)\ge D$. Connect $1$ to $h^{-1}gh$ in the first nonnegative graph, translate on the left by $h$, and substitute words. Join the endpoints by the power paths $1\to h$ and $gh\to g$, which stay nonnegative.

**[P] Theorem 8.** Characters kill translations and are given by $\chi(a,b)=\alpha a+\beta b$ on slope exponents ($r=2^aq^b$). For all four controls,
$$
S^1\setminus\Sigma^1(G_{q,d})=\{[(1,0)],[(0,1)]\}.\tag{6}
$$
In particular, the claim that the archimedean place contributes a third missing point over $\mathbb Q$, and the claim that finite presentation comes from the missing points' convex hull containing the origin, are both false over $\mathbb Q$. Two non-antipodal points are consistent with the Bieri–Strebel criterion, and finite presentation is proved directly by (4).

**[P] Proof.** Use the generators $u,v,c$. A translation letter at a reachable lattice position $(a,b)$ adds $\pm d2^aq^b$, and every lattice point of the half-plane is reachable by taking the positive-character steps first. So the out-and-back paths generate exactly the additive span of these monomials over the half-plane, and the reachable translations form a subgroup. On the ray $(1,0)$ the span is $d\mathbb Z[1/q]$, which excludes $d/2$; on $(0,1)$ it excludes $d/q$. Off these two rays there are always admissible monomials $(-i,b)$ and $(a,-j)$. If $b\le-j$ or $a\le-i$, a single monomial already yields $d/(2^iq^j)$ after multiplying by a positive integer. Otherwise the two numerators over the common denominator, $q^{b+j}$ and $2^{a+i}$, are coprime, and Bézout applies. Hence every translation is reachable, then every admissible slope. In particular the character $-\log(\text{real slope})$ lies in $\Sigma^1$: real size does not obstruct integer multiples. $\square$

### Function-field analogue

**[P] Theorem 9.** In characteristic 2, let $z$ be the halving variable, $w=1+z$, $\mathcal A=\mathbb F_2[z,z^{-1},w^{-1}]$, and $b$ a nonzero polynomial with constant term 1. The branches are $x/z$ and $(wx+b)/z$. The group is
$$
b\mathcal A\rtimes\langle z,w\rangle,\qquad S^1\setminus\Sigma^1=\{[(1,0)],[(0,1)],[(-1,-1)]\}.
$$
It is metabelian and amenable, with translation torsion of order 2. The three missing rays correspond to the places $z$, $w$ and $\infty$, and their convex hull contains 0. Positive words are again free.

**[P] Proof.** $u=X^{-1}$ multiplies by $z$, $B=uY$ acts as $wx+b$, and $uBu^{-1}B^{-1}$ translates by $(1+z)b=wb$. Conjugating by $B$ gives $c$, translation by $b$. Set $v=c^{-1}B$, so $v(x)=wx$. One finite presentation in these generators is
$$
[u,v]=1,\quad c^2=1,\quad [c,ucu^{-1}]=1,\quad vcv^{-1}=c\,(ucu^{-1}).
$$
With $c_i=u^icu^{-i}$, commutation at distance 1 starts an induction. Conjugating commutation at distance $l$ by $v$ shows that $c_ic_{i+1}$ commutes with $c_{i+l}c_{i+l+1}$. All cross pairs commute at distances $\le l$ except $(c_i,c_{i+l+1})$, so writing $a=c_i,y=c_{i+l+1}$, the identity forces $ay=ya$. The $c_i$ span an $\mathbb F_2$-space mapping isomorphically to $\mathbb F_2[z^{\pm1}]b$, since the $z^ib$ are linearly independent. Its increasing union under conjugation by negative powers of $v$ is faithful after clearing a common $w$-denominator, and the quotient is faithful on slopes.

The three valuations exclude the three rays by additivity of the lower valuation bound. At any other direction the minimum among $0,\chi(z),\chi(w)$ is unique. Dividing $1+z+w=0$ by the minimal term writes 1 as a sum of two monomials of strictly positive character, and iterating brings any monomial into the admissible span. Translation size in the marked word metric is comparable (constants not optimized) to the sum of the three positive pole orders of $t/b$, by the same partial-slope bounds and Horner construction as in Theorem 10. The natural model is a product of three trivalent trees, with no ordered real positivity test.

## 10. Explicit word metric and the three factors

**[P] Theorem 10.** Use the generating set $X^{\pm1},Y^{\pm1}$. For $(t,r)$ with $r=2^aq^b$, set $s=t/d$ and
$$
i_2=(-v_2(s))_+,\quad i_q=(-v_q(s))_+,\quad \Phi=|a|+|b|+\log_2(1+|s|)+i_2+i_q,\quad v_p(0)=+\infty .
$$
Then for $q=3,5$
$$
\boxed{\ \Phi/(4+\log_2q)\ \le\ |(t,r)|\ \le\ 48\,\Phi\ }\tag{7}
$$
Scaling by $d$ only changes the archimedean normalization.

**[P] Proof.** *Lower bound.* In a product of length $l$, partial slope exponents have absolute value at most $l$, so $|a|,|b|\le l$. Each nonzero normalized translation summand is a preceding slope times $\tfrac12$ or $-\tfrac1q$, so $i_2,i_q\le l$. Generator slopes are at most $q$ and normalized translations at most 1 in absolute value, so $1+|s|\le1+\sum_{j<l}q^j\le q^l$.

*Upper bound.* The defining words give $|u|=1$, $|c|=6$ and $|v|\le8$ ($v$ reduces freely to $X^{-1}YX^{-1}Y^{-1}XY$, of length 6). Let $M=2^{i_2}q^{i_q}s\in\mathbb Z$. For $M\ne0$ its binary length is at most $1+\log_2(1+|s|)+i_2+i_q\log_2q$. Build the translation by Horner's rule: double by conjugating with $u$, then add a signed $c$ when the next digit is 1, at most 8 letters per digit. Divide out the denominators by conjugating with $u^{-i_2}v^{-i_q}$, costing at most $2i_2+16i_q$, and append the slope at cost at most $|a|+8|b|$. Since $\Phi\ge1$ for a nonzero translation, the total is at most $48\Phi$. A zero translation needs only the slope. $\square$

**[P] Tree model.** In the Bruhat–Tits tree at $p$, take the balls $y+p^h\mathbb Z_p$ as vertices, each joined to its parent and its $p$ children. Any two balls have a smallest common ancestor, so this is a tree of valence $p+1$; in lattice language these are the homothety classes spanned by $(p^h,0)$ and $(y,1)$. Affine maps preserve adjacency. With $o_p=\mathbb Z_p$ and $h=v_p(r)$, the smallest ball containing $o_p$ and $go_p$ has exponent $\min(0,h,v_p(t))$, so
$$
D_p(g)=d(o_p,go_p)=h-2\min(0,h,v_p(t)).\tag{8}
$$

**[P] Real model.** Positive slopes preserve $|dz|/\operatorname{Im}z$. At basepoint $i$,
$$
\cosh D_\infty(g)=\frac{1+r^2+t^2}{2r},\tag{9}
$$
via $\zeta=(z-i)/(z+i)$ and the line element $2|d\zeta|/(1-|\zeta|^2)$. For general $d$, the basepoint $i|d|$ replaces $t^2$ by $s^2$. Table 4 uses the unscaled basepoint $i$.

**[P] Product estimate.** For $D=D_2+D_q+D_\infty$ with the normalized real basepoint,
$$
\Phi/2\le D\le3\Phi .
$$
Each tree distance dominates both its absolute slope exponent and its pole order, and is at most their sum with the pole order doubled. Minimizing (9) over $r$ gives $D_\infty\ge\operatorname{arsinh}|s|\ge\log(1+|s|)$, and also $D_\infty\ge|\log r|$. The path from $i$ to $s+i$ followed by a vertical segment gives $D_\infty\le2\operatorname{arsinh}(|s|/2)+|\log r|\le2\log(1+|s|)+|\log r|$. Since $1+\ln5<3$, the display follows. The Euclidean product metric lies between $D/\sqrt3$ and $D$. By invariance, the orbit map is bi-Lipschitz for the left-invariant word metric; no transitivity on the product is claimed.

## 11. Speed, orientation and the real running minimum

**[P] Theorem 11.** For every positive word, including every actual shortcut itinerary, with $K=K_n$:
$$
|g_n|=n,\qquad D_2(g_n)=n,\qquad D_q(g_n)=K,\qquad
D_\infty(g_n)=\operatorname{arcosh}\frac{2^{2n}+q^{2K}+d^2Q_n^2}{2^{n+1}q^K}.\tag{10}
$$
The signed word speed is identically 1, with no typicality assumption, because every generator changes $-v_2(r)$ by $\pm1$. If the first odd letter is at index $j_0$, (5) gives $v_2(t_n)=j_0-n$ (a unique lowest power) and $v_q(t_n)=0$ (from the last odd term). With no odd letter, $t_n=0$. So $-v_2(t_n)=n$ holds iff the first letter is odd. (8) and (9) then give (10).

**[P] Orientation.** For $j\ge i$, $|g_jg_i^{-1}|=j-i$. Chronological products are geodesics for the **right**-invariant word metric, and $g_n^{-1}$ is a geodesic for the left-invariant one. In the left-invariant metric on $g_n$ itself, even bounded steps can fail. At an even step, $g_i^{-1}Xg_i$ has translation $-t_i/(2r_i)$, of $q$-valuation $-K_i$ after the first odd letter, so its $q$-tree displacement is $2K_i$. This is unbounded already along the standard $1,2$ orbit. The inverse products are tree geodesics at 2 and geodesics with pauses at $q$.

**[P] Real drift.** Let $s_j=\log r_j$ and $m_n=\min_{0\le j\le n}s_j$. Then
$$
t_n=\frac dq\,r_n\sum_{j<n:\,w_j=1}e^{-s_j},\qquad D_\infty(g_n)=s_n-2m_n+O_{q,d}(\log(n+2)).\tag{11}
$$
A prefix minimum occurs at the endpoint or just before an odd letter, since a 0 strictly decreases $s_j$. The summands share a sign, so $\max(1,r_n,|t_n|)$ lies between $\min(1,|d|/q)e^{s_n-m_n}$ and $(1+n|d|/q)e^{s_n-m_n}$. Apply (9) and $\log y\le\operatorname{arcosh}y\le\log2y$. If $K_n/n\to\eta$, put $\gamma=\eta\log q-\log2$. Then $m_n/n\to\min(0,\gamma)$ and
$$
(D_2,D_q,D_\infty)/n\to(1,\eta,|\gamma|),\qquad D_{\ell^2}/n\to\sqrt{1+\eta^2+\gamma^2}.
$$

**[P] Geodesic tracking.** In the trees, the inverse paths move at linear speeds $1$ and $\eta$ with $o(n)$ error. In the real plane the inverse point has height $e^{-s_n}$ and real part $-(d/q)\sum_{j<n:w_j=1}e^{-s_j}$. For $\gamma>0$ this converges to some $\xi$ with tail $e^{-\gamma n+o(n)}$. Move horizontally to the vertical line over $\xi$ at cost $2\operatorname{arsinh}(e^{o(n)}/2)=o(n)$, then vertically. For $\gamma<0$ use the line over 0 upward, and for $\gamma=0$ (11) gives an $o(n)$ distance to a constant path. This yields a product geodesic tracked sublinearly.

**[P] Typical finite samples.** For $x$ uniform on $[2^L,2^{L+1})$ and $n\le L$, the parity bits are independent and fair (§7). So $K_n$ has mean $n/2$ and variance $n/4$, and the running-minimum statement holds in probability (Chebyshev on a mesh plus bounded increments). The real speed is $|\tfrac12\log q-\log2|$. This is a finite-horizon sampling statement.

**[P] Periodic and hypothetical divergent orbits.** A repeated word of length $S$ with $K$ odd letters has $\eta=K/S$. For a positive integer trajectory tending to infinity,
$$
\log(x_n/x_0)=s_n+\sum_{j<n:\,w_j=1}\log\bigl(1+d/(qx_j)\bigr)=s_n+o(n),
$$
so $\liminf K_n/n\ge\log_q2$, $m_n=-o(n)$ and $D_\infty=s_n+o(n)$. **[H]** No existence of a divergent standard orbit, and no frequency on one, is inferred. A non-periodic integer orbit leaves every finite set.

## 12. Lines, denominators and the precise scope of `F12-GGT`

**[P] Theorem 12 (fixed point and line test).** For a nonempty word, let
$$
D=2^S-q^K,\qquad x_*=\frac{dQ}{D}=\frac t{1-r},\qquad L_p=\{x_*+p^h\mathbb Z_p:h\in\mathbb Z\},
$$
with $Q$ as in (5) for unit offset. For every prime $p$,
$$
d(o_p,L_p)=(-v_p(x_*))_+=(v_p(D)-v_p(dQ))_+,\qquad
\operatorname{den}(x_*)=\prod_pp^{d(o_p,L_p)}=\frac{|D|}{\gcd(|D|,dQ)}.\tag{12}
$$
A zero numerator means denominator 1 and all distances 0. For $K>0$, a positive integer orbit with this itinerary exists iff $x_*>0$ and $o_p\in L_p$ for every $p\mid D$, equivalently iff $D\mid dQ$ with positive quotient. For the standard map this reads $D\mid Q$, $D>0$, with at least one odd step. The least period can be a proper divisor of the word length.

**[P] Proof.** The real axis of the element is the vertical geodesic over $x_*$, with translation length $|\log r|$. In the tree the line consists of the balls centred at $x_*$, and the element shifts their exponent by $v_p(r)$. A ball $y+p^h\mathbb Z_p$ is at distance $(h-v_p(y-x_*))_+$ from the line, which gives (12) by factorization. When $v_p(r)\ne0$ the line is the translation axis, of length $|v_p(r)|$.

When $v_p(r)=0$ the element is elliptic and the line is pointwise fixed, **not** an axis. Since $g(y)-y=(1-r)(x_*-y)$, a ball is fixed iff $v_p(1-r)+v_p(y-x_*)\ge h$, so the fixed subtree is the tube of radius $v_p(1-r)$ about the line. For $p\nmid2q$ every group element fixes $o_p$, so distance to the fixed subtree would be the wrong test.

For $K>0$, $D$ is coprime to $2q$, so fixed points are automatically integral at both building primes. If $x_*$ is a positive integer, then $Q\equiv w_0\pmod2$ and the fixed-point identity mod 2 force $x_*\equiv w_0$. The same holds for every rotation, so every step is a legal integer step and the return is genuine. The same argument works for rationals with odd denominator. For $K=0$ the only finite fixed point is 0. Example: the word `100` at $3,+1$ has $x_*=1/5>0$, with distance 0 at 2 and 3 but distance 1 to $L_5$. $\square$

**[P] Exact group information survives.** In $A\rtimes\langle2,q\rangle$, conjugating $(0,r)$ by $(s,l)$ gives $((1-r)s,r)$. So a word with $K>0$ is conjugate to its pure slope iff $x_*\in A$, which here means $x_*\in\mathbb Z$. More precisely, the additive order of $t$ in $A/(1-r)A$ is $\operatorname{den}(x_*)$, and conjugacy preserves it. Inside $G_{q,d}$ itself one needs $x_*/d\in A$, so this marked-subgroup test rejects the integral cycle 187 of $3x+5$ ($187/5\notin A$). The conjugacy criterion alone gives no bound excluding a second positive fixed word.

### A family that defeats fixed local precision

**[P] Theorem 13 (`F12-GGT`, restricted blindness).** Fix any $M\ge1$ coprime to 6. At $3,+1$ there are arbitrarily long primitive positive rational cycle words, each paired with a word fixing 1, sharing the same word length, slopes, both tree displacements, all three translation lengths, and building-prime line distances. Their finite fixed points agree modulo $M$ and approach each other exponentially at the real, 2-adic and 3-adic places. Yet the primitive word's fixed point has reduced denominator **the entire** $2^S-3^K$.

**[P] Proof.** Choose $m\ge1$ with $4^m\equiv3^m\pmod M$ (finiteness of the unit group). Let $k\to\infty$ with $k\equiv1\pmod m$, and put $j=\lfloor(k-m)/2\rfloor$. Compare
$$
w=(10)^k,\qquad w'=(10)^j(01)^m(10)^{k-j-m}.
$$
The chronological pair maps are $(3x+1)/4$ and $(3x+2)/4$. Changing pair $i$ (zero-based) adds $4^i3^{k-1-i}$ to the fixed-point numerator, so
$$
x_*(w)=1,\qquad x_*(w')=1+\Delta/D,\qquad D=4^k-3^k,\qquad \Delta=4^j3^{k-j-m}(4^m-3^m).
$$
Euclid on exponents gives $\gcd(4^k-3^k,4^m-3^m)=4^{\gcd(k,m)}-3^{\gcd(k,m)}=1$. So $\gcd(\Delta,D)=1$, $M\mid\Delta$ and $\gcd(M,D)=1$, and $x_*(w')=(D+\Delta)/D$ is reduced. The defect has 2- and 3-valuations $2j$ and $k-j-m$, and real size $O_m((3/4)^{k-j-m})$. Cyclically $w'$ contains a unique `00` and a unique `11`, so it is not a proper power. (10) gives identical tree data. Finally $w'$ is the conjugate of $w$ by the real translation $\Delta/D$, which changes the hyperbolic displacement by at most $2|\Delta/D|$. $\square$

**[P] Scope.** Positivity, integrality at the building primes, translation lengths, and agreement with an integral point to any **fixed** local precision cannot force integrality. This is a failure of those tests, not of the full information in the product action: exact (9) with known $r$ and translation sign recovers $t$ and hence $x_*$, and the preferred line at every denominator prime also solves the test. The approximating word and its integral comparator differ in primitivity, so arguments that need two primitive comparators are not ruled out. No nontrivial standard integer cycle is produced.

### Exact displacement and BFS checks

**[C] Table 4.** Words are chronological. The length equals both the word distance and $D_2$, $K=D_q$, and the last column is the exact $\cosh$ of the real distance from $i$. Large words: $W=111111011101101001011110000$, $V=111110011111010100011011010$, $B=2^{27}\cdot3^{17}=17332899271409664$.

| $q,d$ | word | length | $K$ | $D$ | $Q$ | $x_*$ | $\cosh D_\infty$ |
|---|---|---:|---:|---:|---:|---:|---:|
|3,+1|0|1|0|1|0|0|5/4|
|3,+1|1|1|1|−1|1|−1|7/6|
|3,+1|10|2|1|1|1|1|13/12|
|3,+1|01|2|1|1|2|2|29/24|
|3,+1|100|3|1|5|1|1/5|37/24|
|3,+1|10100|5|2|23|7|7/23|577/288|
|3,+1|1001|4|2|7|11|11/7|229/144|
|3,−1|110|3|2|−1|5|5|85/72|
|3,−1|11110111000|11|7|−139|2363|17|7280521/4478976|
|3,+5|100|3|1|5|1|1|49/24|
|3,+5|11100|5|3|5|19|19|5389/864|
|3,+5|$W$|27|17|5077565|189900931|187|$468125335037908789/B$|
|3,+5|$V$|27|17|5077565|352383011|347|$1569518120622400789/B$|
|3,+1|$W$|27|17|5077565|189900931|187/5|$35376971901907657/B$|
|5,+1|11000|5|2|7|7|1|849/800|
|5,+1|1110000|7|3|3|39|13|3353/3200|
|5,+1|1100100|7|3|3|51|17|3461/3200|

**[P][C]** Full signed affine BFS with exact fraction pairs gives sphere sizes $1,4,12,36,108,314,864,2302$ through radius 7 for every $q=3$ control (identical, as the marked rescaling predicts), and $1,4,12,36,108,324,948,2640$ at $q=5$. All 255 positive words of length at most 7 have word length equal to letter count. For the length-27 words, exactness follows from $|g|\ge|v_2(r)|=n$ since every generator changes $v_2$ by $\pm1$. The approximation check for Theorem 13 uses $M=35$, $m=4$, $k=5,9,17$, with $(D,\Delta)=(781,525)$, $(242461,75600)$ and $(17050729021,1567641600)$.

---

# III. Logical-transfer audit

## 13. Why the global inferences fail

**[P] Graph statistics and colourings.** A directed cycle is a single cycle of a pseudoforest, and an escaping trajectory gives arbitrarily long paths in growing boxes. A contradiction from these objects would need either a forced change, bounded away from zero, in some normalized statistic, or an unavoidable forbidden colouring configuration on **every** bad trajectory. But cutting a cycle costs $O(1/N)$ per cycle in every normalized statistic, a finite cycle can be even, infinite paths and consecutive orbit triples are 2-colourable, the Fano obstruction singles out only the cycle lengths of Theorem 5, and a Schur obstruction can live entirely in the standard basin.

**[P] Group geometry.** A positive cycle gives an affine word with a positive finite fixed point and zero building-prime line distances; an escaping trajectory gives a word ray. A geometric contradiction would need a positive forced distance defect for the former, or a speed or displacement incompatible with the latter. The uniform lower bound on the building-prime defect is identically zero, and the word speed on every ray is 1. Theorem 13 shows extra fixed precision cannot restore a growing separation. Exact detection in (12) still needs the arithmetic the argument was supposed to supply.

**[P][C] Five-control gauntlet.** NC = no other positive cycles, FC = finitely many cycles, ND = no divergence. A finite list of known cycles refutes neither FC nor ND.

| control | graph and Ramsey test | group and geometric test | inference lost |
|---|---|---|---|
| $3x-1$ | Same limiting statistics by (2), yet 5 and 17 give cycles; the $U$ seven-cycle realizes the Fano exception. | Same subgroup and scaled marking, BNS and positive word speeds; positive fixed points use $D<0$. | Sign-insensitive NC fails. Real sign distinguishes this sign change but not shifted positive cycles. |
| $3x+5$ | Same statistics; shortcut triangle at 1 and 27-step cycle at 187. | Index-5 subgroup, same marked metric; the same word at unit offset fixes $187/5$. | Positivity, unit-prime data and marked geometry do not give NC; the missing arithmetic at 5 is explicit. |
| $5x+1$ | Bounds separate 5 from 3, but the same recursion and path colouring coexist with cycles at 13 and 17. | Same shape of (6)–(11), different valuation prime, typical real drift of opposite sign. | Universal structural NC fails; no integer divergence at 5 is used. |
| carry-free $\mathbb F_2[z]$ | Functional colouring proofs still apply. Encoded cycles: $1,7,2$ at $b=13$; $1,14,7,11$ at 31; $13,26$, $7,21,14$ and $1,16,8,4,2$ at 35. No order cutoff exists. | Free positive words and exact halving speed survive; torsion appears and a third exceptional ray appears. | Neither parity coding nor positive freeness forces cycle uniqueness; real positivity and integer carries are absent. |
| $O(\log X)$ bounded-offset edits | All normalized optima and pressures survive by the edit bound. An all-odd escaping path exists, and consecutive triples stay 2-colourable. | Each chosen branch lies in $G_{3,1}$; no single constant-offset marking describes the edited rule; the dyadic exponent is still $-n$. | Bulk statistics and linear word growth cannot imply ND; the exact unit-offset recurrence is what fails to transfer. |

**[P][C] Explicit escape.** Start at $a_0=109$. Choose $e_i=1$ if $3a_i+1\equiv2\pmod4$ and $e_i=7$ otherwise, and set $a_{i+1}=(3a_i+e_i)/2$; use offset 1 off this ray. Every term is odd and $a_{i+1}>3a_i/2$. This is a single consistent map with at most $1+\log_{3/2}(X/109)$ edits up to $X\ge109$, all offsets $\equiv1\pmod6$; it was checked for 512 steps. In the original group its length lies between $n$ and a constant multiple of $n$, and in the enlarged alphabet it is exactly $n$. For a finite cycle edit, $d(5)=d(11)=7$ gives $5\to11\to20\to10\to5$ in shortcut time. These are controls, not standard trajectories.

### Meta-Barrier classification

**[R]** Labels follow [`wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md), the corrections and inverse-pairing distinction of [`wave99a-theorem-m-inversion-and-f10.md`](../autopsies/wave99a-theorem-m-inversion-and-f10.md), and Tests 76, 116–117, 133 and 138 of [`docs/STATUS.md`](../../docs/STATUS.md). They are used only as a check on logical transfer.

**[P]** If the premises and derivation are uniform on a class and the conclusion fails on one member, the derivation is invalid under those premises. A row outside scope supplies no positive implication. In particular, a spin pressure does not measure the density of the basin of 1.

| class | application [P] |
|---|---|
| F0, periodically linear systems | Functional-graph colouring is more general still: it works for any endofunction with cycles or escaping rays. |
| F1, closed local or profinite tests | Offset relabeling preserves the limiting inputs. At 2 and $q$ every rational fixed point with nonzero odd count passes; Theorem 13 defeats any further fixed list of precisions at 3. |
| F2, stability under edits | Changing $e$ arrows costs at most $2e$ in each optimum and $2e\log(1+\lambda)$ in log pressure. Planted cycles and escaping edits vanish after normalization. |
| F3, bounded offsets | The steering uses only offsets 1 and 7. Freeness of a fixed pair says nothing about the whole edited alphabet. |
| F4, exceptional sets | Limits of bounded incoming observables and a typical prefix law give no pointwise statement. |
| F5a, rational cycles | Every parity word has a rational fixed point; sign and building primes still admit `100` and Theorem 13. |
| F5b, non-uniform fixed rank | Even a fixed set of places plus arbitrary fixed precision fails. Tests that grow adaptively with the word are not ruled out. |
| F6, equivalent observables | Counting terminal components, or demanding conjugacy separation for all words, reinserts the open problem. Bipartiteness sees only odd cycles. |
| F7, termwise Fourier detection | The cyclic ramp computation is a finite classification. It gives no estimate for $Q\equiv0\bmod D$ on long parity words. |
| F8, entropy versus capacity | The typical drift sign changes at 5. No independently mixed residue process replaces actual orbits. |
| F9, lift blindness | A finite parity cylinder does not determine its high lift. Theorem 13 and the steering ray show two ways bounded local data miss the global constraint. |
| F10, inverse pairing | Tree messages keep real sibling dependence, but their averages lose the attachment of exceptional high paths to particular low targets. |
| F-REC, shared records | The four controls are compared through separate identities. No independent failure probabilities are multiplied across multipliers. |
| F-LOC, local limits | (1)–(2) show why these extensive observables factor through the height-marked local law. A specific cycle can vanish from that law. |
| F11-NF, norm analogues | (12) uses the individual rational primes dividing a rational denominator. Norm data in other fields are not substitutes. |
| **F12-GGT (new)** | Signed length, tree displacements, translation lengths, local integrality, and any fixed accuracy of real and finite-place comparison all admit Theorem 13. Exact real reconstruction, full conjugacy and moving denominator primes are **excluded** from this negative claim. |

## 14. Elimination filter and open gaps

| candidate | disposition | decisive test |
|---|---|---|
| normalized graph statistics force NC or ND | **[P] eliminated** | identical limits at 3 across offsets; sparse steering |
| ordinary branching, consecutive or sibling Property B forces convergence | **[P] eliminated** | explicit colourings (Theorems 3–4) |
| fixed-gap chromatic obstruction excludes every nontrivial cycle | **[P] eliminated** | Theorem 5 isolates only seven-point quotient cycles |
| three missing rational BNS points, or sublinear speed collapse | **[P] false** | (6); the slope homomorphism ($|g_n|=n$) |
| three-place local fixed-point test proves integrality | **[P] false** | (12), `100`, Theorem 13 |
| incoming recursions, Fano classification, both cutoff orders, metric estimates | **[P] reusable** | proofs with explicit hypotheses and finite checks |
| joint arithmetic at the primes of $D$, or orbit-specific integer lifts | **[H] unresolved** | no strict inequality at the target follows |

**[H] Gap 1 (cycles).** For standard primitive positive words other than rotations of `10`, a sufficient obstruction would have to force $\sum_{p\mid D}d(o_p,L_p)\log p>0$, i.e. $\operatorname{den}(x_*)>1$. The current uniform lower bound is 0. (12) by itself is equivalent to a denominator test and gains nothing above any verification floor.

**[H] Gap 2 (escape).** For a fixed escaping start, one needs a restriction that uses the exact $+1$ and integer carries beyond the available initial parity bits, and that contradicts every such path. The word speed leaves no deficit, and the normalized observables tolerate the steering ray. Neither obstruction has a winning margin, and no global positive engine is advanced.

## 15. Reproduction

**[C]** The Stage-1 bundle contains `replay.sh`, `SHA256SUMS`, `RESULTS.sha256`, C sources `local.c` (height-cell messages) and `finite.c` (exact GMP box counts), Python scripts `integrate.py`, `finite.py`, `ramsey.py`, `geometry.py`, `return.py` and `verify_tables.py`, six rational height-cell tables (`T3/T5/C3/C5/U3/U5.dat`), and the exact count files `small.hex` and `million.hex` (SHA-256 `846565bb536fb3a1a3f3d2c2c806ee82a8c7f66127d5343b7293dec2af62fe78`). Every job runs under its own `ulimit -v 240000` address-space cap and `timeout 12s`. Requirements: Bash, a C11 compiler, GMP and Python 3.

**[C] Relocatable replay (erratum E1 absorbed).** The shipped script changes into a fixed absolute directory, `SHA256SUMS` names the frozen statement by an absolute path and the manuscript by a parent-relative path, and the GMP include path is host-specific. To replay elsewhere:
1. Point the script at its own directory (`cd "$(dirname "$0")"`).
2. Supply the local GMP include prefix.
3. Check `replay.sh` against its recorded digest **before** editing, then run the edited copy with the self-digest line omitted.

The Stage-2 referee ran exactly this procedure. The relocated replay regenerated all 13 outputs **byte-identically** in 8.9 s, close to the 12 s outer cap, so allow headroom on slower hosts:

```bash
(ulimit -v 240000 && timeout 12s ./replay.sh)
```

**[C]** `local.out` lists each clock's Table 1 bounds in units of $10^{-8}$. `finite.out` lists clock, $q$, $d$, $N$, $\alpha$, $\nu$, $\tau$, $\chi$, directed cycles, width, height, $\lfloor\log_2Z\rfloor$, and both finite log-pressure endpoints in units of $10^{-10}$. `geometry.out` holds sphere sizes, displacement data and controls. `ramsey.out` holds colouring witnesses, directed cycles through 5000, and the period-seven calculation. `return.out` lists $h,W_h,E_h,W_h-E_h$.

**[P]** Finite integers certify specific graphs. Rational height intervals, together with the extinction estimate, certify asymptotic statements. Neither certifies the frozen universal assertion.

---

## Referee Certification Record

**Verdict: `CERTIFIED WITH ERRATA`.** 0 Fatal, 4 Errata (`E1–E4`, all absorbed above), 9 Minor notes.

**Integrity.** The frozen statement hash `9932b904…c74f` was verified and the repository was untouched. `SHA256SUMS` passed 21/21 and `RESULTS.sha256` 13/13. The capped in-place replay exits 0. A relocated replay regenerated all 13 outputs byte-identically (8.9 s, 82.6 MB).

**Independent recomputation.** The referee wrote fresh code from the definitions, with no Stage-1 code reused, and ran every job under `(ulimit -v 240000 && timeout 12s …)`: 22 check families, 1,171,137 elementary assertions, 0 failures. Highlights:
- **Table 1.** A separate certified engine (exact 0/1 independence intervals, outward-rounded IEEE pressure intervals, exact rational cell weights, a different precision schedule) gives enclosures **strictly inside all 18 Stage-1 intervals**. It independently certifies all six $q=3<q=5$ separations, e.g. T3 $\alpha/N\in[0.594733172,0.594748581]$ and T5 $f(1)\in[0.543604570,0.543604670]$.
- **Table 2.** A forest DP with exact cycle-vertex splitting and log-domain pressure matches all 108 fields at $N=10^6$. Ninety-two small boxes were brute-forced, including Dilworth width and an explicit 2-realizer.
- **Combinatorics.** The Fano criterion holds for all 1771 $(m,u,v)$ with $m\le23$. The reduced cyclic lemma holds for 161,906 triples with $n\le101$. The gaps-$(1,3)$ classification was confirmed with no cutoff. All 64 Schur pairs, the 10 finite $\chi=3$ cutoffs and the 3 witnesses check out.
- **Orders.** The width densities $\tfrac{q-1}{2q}$, $\tfrac12-\tfrac1{4q}$, $5/24$ and $33/160$ hold, the $A_N$ identity holds in 488 boxes, and the return enclosure $[12341/62208,10051/46656]$ was confirmed by direct path enumeration.
- **Group theory.** Presentation (4) and freeness through length 14 hold. The radius-7 spheres agree for all four controls. Theorem 10 and the product estimate hold on every ball element (observed $|g|/\Phi\le6$, $D/\Phi\in[0.593,2.609]$). The Table 4 rows and (10)–(12) were checked on every word of length at most 10. Theorem 13 was confirmed on 34 $(M,k)$ families. The BNS reachability was checked in 120 directions per $q$. The $\mathbb F_2(z)$ relations and polynomial cycles hold, and the 512-step escape ray checks out.

**Citation.** Strebel, arXiv:1204.0214 v2: (A2.1)–(A2.2) on PDF p. 22 and Theorem A2.3 on PDF p. 24 match the convention used.

**Absorbed errata.**
- `E1`: relocatable replay procedure.
- `E2`: notation and claims now self-contained; no reference to unstated sources.
- `E3`: the $n=7$ step of the Fano lemma is now justified, with the reduced hypothesis stated.
- `E4`: the primitive-root hypothesis for the $U$ width is stated.

**Minor notes reflected.**
- Direct $|g|\ge|v_2(r)|$ certificate (replacing the mod-55 BFS).
- Word lengths of $u,c,v$ corrected to come from the defining words.
- Theorem A2.3 page reference.
- Finite-size remark on Table 2 versus Table 1.
- The 27-step antecedent clarified.
