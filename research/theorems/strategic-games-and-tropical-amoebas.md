# Stage-2 Certified Dossier #45 — When the Player, the Residue and the Integer Disagree: Strategic Games and Tropical Amoebas (Continents 159–160)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 123A and Cross-Model Hostile Referee Certification Wave 141; errata `E1–E5` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **open**. Nothing here proves or disproves it, and no numerical floor (including $2^{71}$) improves.
>
> **External dependency map (`[R]`):**
> - **Load-bearing inputs:** none. Every theorem is proved inline or certified by the replayed finite computations described below.
> - **Repository context only (not proof inputs):** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3 and [`docs/STATUS.md`](../../docs/STATUS.md) §1–§2 (Tests 170–183 for prior continents; Tests 53–54, 59–60, 64, 72, 76, 93–94, 116–117, 133, 138 and 153 for the `Theorem M` row identifiers used in §161.1). Of these rows, Test 171 carries a conditional flag (hypothesis `(H5)` and a $t^{1/2-\varepsilon}$ growth input) and Test 133 carries an `[R]` tag. Neither is used in any argument here. The §161.1 audit uses only the row labels and proves each row's statement inline.
> - **Classical context (attribution, not proof inputs; the needed statements are proved inline):** loopy impartial games and generalized Sprague–Grundy values (C. A. B. Smith; Fraenkel and coauthors), Maker–Breaker and Waiter–Client games, Karp's maximum cycle mean and max-plus spectral theory, Kapranov's lifting theorem for tropical hypersurfaces, and the order map, spine and Ronkin function of amoebas (Forsberg–Passare–Tsikh; Passare–Rullgård).
>
> **Stage-1 autopsy:** [`../autopsies/wave123a-c159-strategic-games-and-c160-tropical-amoebas.md`](../autopsies/wave123a-c159-strategic-games-and-c160-tropical-amoebas.md). Where its summary differs from this dossier, this dossier governs (`E5`).

**Continents 159 and 160 · Paper proofs and reproducible finite certificates**

**Status.** [H] The frozen Collatz conjecture remains open. No Lean work. [P] marks a proof given here, [C] a replayed finite certificate, [R: location] a contextual reference and [H] a conjecture or open question. A theorem's tags apply through its argument. Conventions and definitions carry no evidentiary claim.

**Abstract.** [P][C] Either player can force termination in the signed game, yet optimal normal play draws from 5. Both terminal conventions give aperiodic outcomes. We certify infinite-board generalized values through 3,072. For edits from 1 to 7 the infimal budget for positive limsup growth is zero. A finite cover of all odd starts gives sustained exponential escape at budget $1/4$. An adversarial three-bit game has a sharp jump at $1/2$. We compute the residue cycle means even after removing constant paths and exhibit exponentially many words sharing the entire tropical cycle hypersurface with a genuine cycle while failing integrality. For the target itself, primitive critical-line words with identical tropical data separate at arbitrarily deep powers of 5. Seven real amoebas have only vertex components, including the cycle through 187 with 66 candidate interior orders.

## 0. Gate 0 before the two investigations

[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), definitions `step`, `iter`, `Conjecture`] The target uses $n/2$ at even $n$, $3n+1$ at odd $n$, and asks for a finite visit to 1 from every positive start. [C] The verifier checks the specified SHA-256 directly. [P] We use the clock $T_{q,d}(n)=n/2$ on evens and $(qn+d)/2$ on odds, $q,d$ odd. For $q=3,d=1$, expanding each odd step inserts precisely one even intermediate value greater than 1. A length $S$ path with $K$ odd steps takes $S+K$ raw steps and misses no hit of 1.

[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3 and [`docs/STATUS.md`](../../docs/STATUS.md) §1, Tests 170–183, §2] Prior work includes cumulative gaps and damage laws (170–171), random environments and proof complexity (172–173), transducers and word polygons (174–175), smooth and additive tests (176–177), analytic shifts and electrical trees (178–179), first descent and rewriting (180–181), information and statistical mechanics (182–183). The questions here involve strategic quantifiers, repeated lifts of one integer, simultaneous bivariate corners and loss of coefficient data. Univariate Newton polygons and a zero classical resultant alone would repeat Test 175.

### 0.1 Two proposed contradictions, both rejected

**G. Uniform potential.** [P] A trajectory avoiding 1 gives paths in every existential residue graph. Put $L=\log_2 q$, $w=eL-1$, where $e$ indicates an odd input. For $q=3,d=1$
$$
\log_2(x_t/x_0)=\sum_{i<t} w_i+\sum_{i<t,\ e_i=1}\log_2(1+1/(3x_i)).
$$
[H] A sufficient engine would bound the first sum by $B-\eta t$ and the second by $\eta t/2+O(1)$ on every survivor, giving a diverging margin $\eta t/2$. [P] At fixed precision the first bound fails on the odd loop. Even deleting both constant vertices leaves positive mean for $k\ge3$ in the binary graph. Arbitrarily long all-odd runs occur from $2^h-1$ or arbitrarily large positive lifts. In the true graph a high cycle needs its additive correction and an escaping trajectory could have vanishing log speed. The gaps are (G1) selecting coherent positive lifts with a uniform deficit and (G2) paying for the correction on recurrent and transient paths. Choosing a helpful sign changes G1.

**V. Simultaneous tropical obstruction.** [P] A cycle gives one point $(2,q,x)$ on a Laurent curve and a coherent choice of units at every prime. [H] The desired engine would force $\log(|D|/\gcd(D,dQ))\ge cS$ on large primitive nontrivial positive-chamber candidates against the required zero. [P] Tropical corners omit the residue of the initial form. Section 160.2 gives an exponential fiber with exactly one divisible word. The missing input (V1) is a bound on cancellation at the actual units for primes of the moving denominator. Exact evaluation simply computes the denominator again. The fiber disproves recovery of divisibility in general, without settling a specialized exclusion for primitive $+1$ words.

### 0.2 Control ledger

[P][C] The following are falsifiers of specific inferences.

* **$3x+1$.** Positive lifts of the maximal binary loop refute horizon-uniform contraction. The words f2 and f4 below satisfy $S=\lceil K\log_2 3\rceil$ and fail divisibility. At primes dividing $D$ two endpoint terms can already tie while $Q$ stays a unit.
* **$3x-1$.** Sign reversal conjugates the two constants on residue rings. Cycles through 5 and 17 survive. The negative sign of $D$ matters. A policy allowed to change sign can leave a real cycle.
* **$3x+5$.** The cycle through 187 requires the factor 5. Moving one exponent leaves the valued hulls intact. Dropping the factor rejects the genuine control.
* **$5x+1$.** Both 13 and 17 cycle. Binary symbolic play persists while fair multiplier drift changes sign. No assertion of integer divergence for this map is needed.
* **Carry-free.** Read bit masks in ascending powers of $z$, so 3 denotes $1+z$. Divide by $z$ on evens and send odd $f$ to $((1+z)f+b)/z$. The low-digit proof uses only the unit constant of $1+z$. Degree is bounded by $\max(\deg f_0,\deg b)$ by induction. Nontrivial cycles persist at the masks below. Cancellation here is in characteristic two.
* **Sparse escape and two edits.** Section 159.4 builds an $O(\log X)$-support map with an escaping positive ray. Independently, change the offsets only at 17 and 35 to 19 and 31. The shortcut cycle is $17,35,68,34,17$. Both modifications have $1\le d\le47,\ d\equiv1\bmod6$. The cycle uses varying coefficients, so a constant-coefficient identity need not survive.

[C] Polynomial cycles starting at mask 1, with the return omitted.

| mask | cycle |
| --- | --- |
| 1 | 1 |
| 13 | 1,7,2 |
| 31 | 1,14,7,11 |
| 35 | 1,16,8,4,2 |

[P] For the last two modifications every fixed-length forward observation at a uniform start in $[1,X]$ differs from the unedited observation on $O_h(\log(2X))$ starts at most. Before its first edit the path is unedited, heights are $O_h(X+1)$, and each edited site has at most $2^j$ preimages at step $j<h$. This addresses finite spatial observables even when the entire observed path is retained.

## 159. Strategic Collatz dynamics

### 159.1 Three boards and two terminal conventions

Write P for a loss of the player to move, N for a win, D for a draw under optimal play. Infinite play draws. Repetition need not end the game. Normal 1 is terminal P. Under “the mover reaching 1 loses”, terminal 1 is N. We call the second convention misère and do not assign normal nimbers to a misère sum.

**Proposition 159.1 (clock and depth).** [P] On a terminating deterministic orbit let $\tau$ be the first hitting time. Allow steps $1,\ldots,\min(m,\tau)$. The normal value is $\tau\bmod(m+1)$, and misère P occurs at $\tau\equiv1\bmod(m+1)$. The options are consecutive smaller times. Their least missing nonnegative integer (mex) is as stated, and the same window contains a previous misère P exactly off that residue at positive times.

On the first-hit inverse tree keep all positive preimages except the returning copy of 1. Children are $2x$ and, when eligible, $(2x-d)/q$, with corresponding polynomial operations in the carry-free case. Every vertex has the doubling child, including multiplication by $z$. A repetition away from the root contradicts unique forward first-hit time. At depth $j\le k$ every move decreases the same remaining depth $k-j$ by one. Thus the nimber is $(k-j)\bmod 2$, misère P exactly for odd remaining depth. With $A_j$ the size of level $j$, the counts of 0 and 1 are
$$
\sum_{j\equiv k\ (2),\,j\le k}A_j,\qquad
\sum_{j\not\equiv k\ (2),\,j\le k}A_j .
$$
Start with the singleton 1. Replace labels by their stated children, so $A_{j+1}=A_j+\#\{\text{eligible second children at level }j\}$. This gives the all-depth distribution. Branching alone cannot produce nimber 2 here. With no cutoff and downward play only there is no terminal and all positions draw.

For the height truncation $G_N$ use vertices $1,\ldots,N$ and **reverse** each shortcut arrow with both ends present, retaining loops and cycles. This differs from cutting at a depth and from undirected geography. The next theorem gives an exact finite algorithm for every $N$, including hypothetical extra cycles.


### 159.2 Certificates for infinite-board play

**Theorem 159.2 (finite tests, infinite values).** [P] Add a Nim heap of size $j$, allowing a move to any smaller heap instead of a board move. In normal play compute losing and winning predicates by the least simultaneous closure on pairs $v=(x,j)$
$$
 W(v)=\bigvee_{u\in O(v)}L(u),\qquad
 L(v)=\bigwedge_{u\in O(v)}W(u).
$$
Here $O$ is the option set and the empty conjunction is true. For standalone misère replace the terminal rule and use just layer zero. A proof of either predicate gives a finite strategy tree by induction on rounds. Conversely a forcing strategy has a finite tree because an infinite finitely branching tree has an infinite branch, obtained by following infinite subtrees. Unclassified states have no losing successor and have an unclassified successor, hence draw.

There is at most one losing heap $j$ at $x$. Every larger heap moves to it, and every smaller heap is winning as its option. Each smaller heap therefore needs a distinct board follower losing at that heap, since lowering the heap cannot win. Thus $j$ is at most the board outdegree. Give $x$ this finite value if it exists. Otherwise give $x$ the value $\infty(E)$, where $E$ is the set of finite values among board followers. Exactly those heap sizes win, all others draw. With outdegree at most two, $E$ has at most one member since two finite followers supply an ordinary mex (all options at that mex win, including every smaller heap). It suffices to test $0,1,2$. In particular $\infty(\{0\})$ wins without a heap.

For a direct sum check, a finite value $i$ has options at all smaller values and none at $i$. Every move from it that does not give a smaller finite value has a reply restoring $i$ at smaller proof rank of the losing heap test. The response in the test cannot be a heap reduction. In a sum of equal finite values match a decrease in the other component or restore the same value. The common value and then the sum of ranks decrease lexicographically after each reply. Unequal finite values win by matching. For $\infty(E)+i$ with $i\in E$, move to the matching pair. For $i\notin E$ no move leads to a losing pair and a drawing move exists from the heap test, replacing a heap reduction by the available finite decrease. Two infinite values likewise have no losing option and allow play within the infinite pair by choosing an infinite follower. This proves the classification for pairs.

On a finite interior declare each exterior pair **neither** predicate for a lower computation, and **both** predicates for an upper one. Take least closures within each. Every lower proof remains valid. Truncating an actual finite proof at its first exits puts it in the upper closure. Equality therefore certifies even a draw. Winning strategies choose a losing follower of earlier rank. A drawing strategy stays among draws when necessary. The queue in `games.py` computes the same closure as simultaneous rounds, since each update adds a predicate and revisits all its dependents.

**Theorem 159.3 (signed choice).** [P] At odd $n>1$ take either $(3n\pm1)/2$. At evens halve. Write $a=\lfloor(3n+1)/4\rfloor$, so the choices are $2a$ and the odd $b=3n-2a$. Either designated player can force a hit of 1 within $O(\log n)$ moves. At each own odd turn choose $2a$. In a pair beginning with that player's turn the steps either go odd-even or start even. The resulting height is at most $(3n+2)/4$, strictly smaller above 2. At 2 one hits 1 immediately. An initial opponent move costs at most one extra growth step.

In normal play $5\to7\to10\to5$ draws. The exits at 5 and 7 are 8 and 11, both N since 8 halves to 4 of value 0 and 11 can choose 16 of value 0. The other player can punish any exit. Thus the cycle and all its dyadic multiples draw. In fact $G(5)=\infty(\{1\})$, $G(7)=G(10)=\infty(\varnothing)$ since 11 has value $\infty(\{0\})$ as certified below [C].

[P] There is a second exact descent on outcomes whenever $a$ is odd. Then $a\ge3$ and $a(b)=\lfloor(3b+1)/4\rfloor=(3a\pm1)/2$ is a follower of $a$. If $a$ is N, $2a$ is P. If $a$ is P, $a(b)$ is N and $b$ can win via $2a(b)$, making $n$ P. If $a$ is D, $a(b)$ is N or D, so $b$ is N or D and $2a$ is D. In all cases $n$ and $a$ have the same outcome.

**Aperiodicity.** [P] Doubling applies the invertible permutation swapping N and P and fixing D. Any eventual period gives a global odd period $h$ by dropping the power of 2 and multiplying any congruent pair by a sufficiently high power of 2. Choose the smallest such $h$. Use large odd representatives in each class. If $3\mid h$, shifting the class by $h/3$ preserves both successor classes, contradicting minimality. Otherwise the nonempty P set (1 normal, 2 misère) is closed under $a\mapsto3a\pm1$ on classes, since both successors of P are N and doubling swaps N and P. These maps are permutations, so the set is invariant under their quotient, translation by 2. All classes would be P, impossible. This rules out eventual periodicity of both outcome sequences and of normal generalized values.

[C] Rule `mix` substitutes $(5n+1)/2$ for the minus choice, and `dec` substitutes $n-1$. The normal columns count `0,1,2,a,b,c,d` in that order, with letters denoting infinity indexed respectively by $\varnothing,\{0\},\{1\},\{2\}$. Misère columns count P,N,D. Complete value strings in `data/sign.txt`, `data/mix.txt` and `data/dec.txt` are indexed from 1 with one line per convention. $B$ is the search boundary and $N$ a certified prefix: every value on $[1,N]$ is fixed by equal lower and upper closures. (Stage 2, `E1`.) $N$ is not claimed to be the largest certified prefix at that $B$. The independent recomputation certifies $[1,3314]$, $[1,144]$ and $[1,894]$ at the same boundaries, and $[1,16952]$ for `sign` at $B=320{,}000$, with identical values on every overlap.

| rule | B | N | normal | misere | normal1..24 | misere1..24 |
| --- | --- | --- | --- | --- | --- | --- |
| sign | 40000 | 3072 | 410,390,2,1960,167,141,2 | 1440,1632,0 | 0110c0a1aab1aab0aabac0a0 | NPPNNNNPNPPPNPPNNPPNNNNN |
| mix | 5000 | 120 | 4,3,0,108,0,5,0 | 10,18,92 | 01c0caa1aaaaaaa0aaaacaaa | NPNNNPDPDPDNDDDNDDDNNDDP |
| dec | 5000 | 768 | 342,276,150,0,0,0,0 | 310,458,0 | 010021010020210011010021 | NPNNNPNPNPNNPPNNPPNNNPNP |

[C] Signed finite 2 first occurs at 1643. (Stage 2, `E5`.) Of the 2,270 infinite values on the signed prefix, 2,103 are normal-play draws (letters `a`, `c`, `d`). The 167 positions of value $\infty(\{0\})$ (letter `b`) are first-player wins, since heap 0 lies in their index set. The mixed game already draws normally at 3 and under misère at 7. [H] The absence of misère draws on the signed prefix or of draws on the decrement prefix is not extrapolated.

[C] The same encoding for inverse games, with tree depth 16, $G_{4095}$ and its root at 1. `cf` uses $b=1$. (Stage 2, `E2`.) The columns tree0 and tree1 count the vertices of nimber 0 and 1 in the depth-16 first-hit inverse tree of Proposition 159.1. On $G_{4095}$ the root 1 has options, so the convention “reaching 1 loses” is replaced by the general misère rule: a player with no move wins, so every vertex without options is N. On the forward boards this general rule reduces to the convention of §159.1, since 1 is their only terminal. The misère columns below use this rule. Treating only the root specially would reduce misère to normal play, for example 2437 P positions instead of 1487 for `3+`. Per-vertex strings are in `data/inverse-*.txt`.

| map | tree0 | tree1 | normal | misere | rootG | rootMis |
| --- | --- | --- | --- | --- | --- | --- |
| 3+ | 157 | 117 | 2437,1344,314,0,0,0,0 | 1487,2608,0 | 0 | P |
| 3- | 132 | 103 | 2436,1343,315,0,1,0,0 | 1484,2611,0 | b | N |
| 3+5 | 76 | 60 | 2438,1343,314,0,0,0,0 | 1486,2609,0 | 1 | N |
| 5+ | 45 | 35 | 2612,1343,140,0,0,0,0 | 1403,2692,0 | 0 | N |
| cf | 1192 | 790 | 2095,1578,421,0,0,1,0 | 1594,2501,0 | c | N |

### 159.3 Positional thresholds

**Theorem 159.4 (productive forks and the exact bias).** [P] Retain edges admitting arbitrarily many further forks along a ray, discard terminal unary rays, then suppress every remaining one-child stretch including the initial stem. Give one edge to each resulting link, irrespective of its old length. This prescription matters even on infinite trees. For the four integer controls and the $b=1$ polynomial control the resulting tree is the full binary tree.

Indeed a multiple of $q$ can only double forever since $q\nmid d$. From any unit $x$, a candidate odd child after $j$ doublings requires $2^{j+1}x\equiv d\bmod q$. The orders of 2 modulo $3,9,5,25$ are respectively $2,6,4,20$, by $2^2=4,\ 2^4=16$, and $4^3\equiv1\bmod9,\ 16^5\equiv1\bmod25$ with no proper divisor giving 1 for the stated orders. The successful indices come once per $q-1$, and exactly one in each $q$ successes gives a nonunit quotient. Eventually positivity and exclusion of the root cost nothing. Both the doubling and unit branches have the same property recursively.

For $f(1)=1$ in the carry-free case, the additional child at $z^jf$ is $(z^{j+1}f+1)/(1+z)$. Its evaluation at 1 is $j+1+f'(1)$ modulo 2 by formal differentiation. Thus productive extra children occur every other step, apart from the root exception. At $f(1)=0$ there is only the unary ray. This also shows why merely calling every fork binary without pruning is unsafe.

Let Maker move first taking $m\ge1$ free edges, then Breaker take $b\ge0$. Arbitrary locations are allowed. Maker seeks a ray in the union of the edges eventually claimed. Maker wins exactly for $b\le m$. To see sufficiency, grow the root component. Its free boundary starts at 2. Breaker could preblock distant edges, so charge **all** Breaker edges in still accessible subtrees to the boundary as well. More precisely count the $2+t$ outgoing edges of a connected Maker subtree of $t$ edges, less the total number of Breaker moves used. This lower bound on free boundary stays positive before and throughout each Maker turn for $b\le m$. The infinite connected union contains a ray by finite branching.

For $b>m$ Breaker successively removes free edges on the immediate boundary, stopping when sealed. These cuts are incomparable and each remains on the boundary forever. After $j$ rounds at most $mj$ edges are connected to the root, so $bj\ge2+mj$ forces sealing by then. Preclaimed disconnected edges cannot increase this bound. This gives a uniform finite depth beyond which Maker fails. In the Waiter variant where Waiter wants Client to own a ray, Waiter offers $b+1$ edges and Client keeps one. At $b=1$ offer the two children at the current tip each time. At $b=0$ offer a prescribed ray. At $b\ge2$ Client can avoid both root edges forever. These are exact thresholds for the specified compressed games.

On the original tree a Breaker moving first can take the unary initial edge. With Maker first and $m=b=1$, after $1\to2$ all four integer controls have only the doubling child at 2 (the odd preimage for $3x+1$ is the excluded root). The polynomial case has one extra child with evaluation zero. Breaker cuts the live child and then the next edge of the unary ray. If Maker initially plays elsewhere Breaker takes the stem. This explains why a branching number alone cannot set this bias.


### 159.4 Steering, density and the growth clock

Here 1 is **live**, unless explicitly made absorbing. Calendar time counts shortcut steps including forced halvings. Let $K_t,E_t$ count odd inputs and uses of $+7$ up to time $t$. Use $E_t\le\rho K_t$ for a prefix budget or $\limsup E_t/K_t\le\rho$ for an asymptotic budget. Define $v^+(\rho;x_0)$ as the supremum of $\limsup t^{-1}\log_2 x_t$ over admissible plays with $d\in\{1,7\}$, and $v^-$ with liminf. Write $g=\log_2(3/2)$. All positive integer orbits have infinitely many odd visits, since repeated halving of a positive integer must stop. The frequently used quantity $\tfrac12\log_2(3/4)$ is the mean **multiplier** log for a fair parity bit. It is negative and cannot be the limiting log-height per step of any positive integer orbit.

**Theorem 159.5 (extremizers and alternation).** [P] For every listed offset set bounded above by $B>0$, $x_{t+1}+B\le(3/2)(x_t+B)$. From an odd input the offsets 1 and 7 give opposite output parities. Choose 7 precisely at $1\bmod4$ and 1 at $3\bmod4$. After stripping initial evens the orbit remains odd and grows at least by $3/2$ each time. Thus the unrestricted value for both $\{1,7\}$ and $\{1,3,5,7\}$ is $g$ in either sense from every start. For $\{-1,1\}$ take the odd successor. Above 1 this grows since $x'-1\ge(3/2)(x-1)$. From powers of 2 both possible trajectories after arrival at 1 stay in $\{1,2\}$, so their value is zero. From all other starts it is $g$.

For zero-sum alternating **calendar** turns with either sign, Min's even-successor rule in 159.3 enforces a visit and thereafter boundedness. Nonnegative log height gives value zero and every Max policy is optimal against optimal play. On rounds owned by the same player across even moves the pairing argument would not apply. In the related game where Max first chooses a sign and Min can impose one additional exact halving only when the result is even, with cost one calendar unit per halving, Max keeps the odd ray above 1. The values are then the preceding unrestricted signed values. These specify who actually controls each parity.

On the unique all-odd $\{1,7\}$ ray the change of variable $m=(x+1)/2$ gives $m'=3\lceil m/2\rceil$, edit digit $m\bmod2$. Eventual periodicity of the digits with period $h$ would iterate $y\mapsto(3^h y+C)/2^h$ with $C>0$. Subtract its negative rational fixed point, of odd denominator. The difference would have to be divisible by $2^{hj}$ for every $j$, hence vanish, impossible. A constant run of length $r$ at time $t$ forces $2^r\mid x_t+d$, so $r\le\log_2(x_0+7)+tg$. Iterating this affine bound on consecutive run endpoints forces at least a constant times $\log t$ runs, and hence occurrences of each digit, for large $t$. This does not give a positive density.

[C] From 17, the following are cumulative edits, final bit length and residue modulo $1\,000\,000\,007$. [P] Freeze the offset on this strictly increasing ray and put 1 everywhere else. There are at most $1+\log_{3/2}(X/17)$ ray sites up to $X\ge17$, giving the sparse control used at Gate 0.

| steps | edits | bits | residue |
| --- | --- | --- | --- |
| 32 | 14 | 24 | 9448811 |
| 256 | 128 | 155 | 494035766 |
| 1024 | 506 | 604 | 203589979 |
| 8192 | 4137 | 4797 | 842197545 |

**Theorem 159.6 (zero infimum for positive limsup).** [P] For each fixed start and $0<\rho\le1$, even with the prefix constraint,
$$
 \frac{\rho g}{6+\rho}\le v^+(\rho;x_0)\le g .
$$
In particular the infimum of budgets giving a positive value is exactly zero. This statement permits recurrent excursions.

First, force a return by taking the even output at each odd $x>7$, then halving. The pair gives $y\le(3x+7)/4$, or $y-7\le(3/4)(x-7)$. Intervening halvings only help. Within $1+\log_{4/3} x$ paid odd steps the height is at most 7 by integrality. From there unedited play reaches 1 (the path from 7 is $7,11,17,26,13,20,10,5,8,4,2,1$, and 3 goes to 5). For a general initial state run unedited until $\rho K_t\ge1+\log_{4/3}x_t$. If this never happens, $x_t\le x_0 2^{2K_t-t}$ implies $K_t\ge(t-\log_2 x_0)/2$. The liminf rate is then at least $\rho\log_2(4/3)/2>\rho g/(6+\rho)$, since $(4/3)^3>3/2$. Otherwise the accumulated credit pays for the return.

From 1 wait $W=\lceil(3h+8)/\rho\rceil$ unedited laps $1,2,1$, then take $h$ all-odd steps. The peak satisfies $x+7\le8(3/2)^h$ and $x\ge(3/2)^h$. At most $2h+8$ further paid odd steps suffice to return, since $8(3/4)^8(27/32)^h<1$. The waiting laps prepay every prefix of the entire excursion. Repeat with $h$ growing faster than the total previous elapsed time. At peaks the rate is at least $hg/(2W+h+o(h))$ in the limit. This proves the bound.

**Theorem 159.7 (uniform sustained escape).** [P][C] For every positive start and the asymptotic budget, each row below guarantees
$$
 v^-(1/b;x_0)\ \ge\ p\log_2 3-1>0,
$$
where $b$ is the denominator and $p$ the indicated odd fraction. In particular the last row gives growth even from a single initial odd integer without waiting or returning. The policy has bounded memory and finite lookahead in low bits.

| den | H | oddFraction | internal | unresolved |
| --- | --- | --- | --- | --- |
| 2 | 7 | 3/4 | 8 | 1,1,2,1,1,1,0 |
| 3 | 18 | 2/3 | 159 | 1,2,2,2,4,4,6,7,5,10,15,18,18,32,13,12,7,0 |
| 4 | 25 | 12/19 | 2220 | 1,2,3,5,7,7,14,28,42,66,75,79,156,161,290,438,361,229,37,60,90,32,27,9,0 |

Proof. Start at an odd time. Seek a block of length $h\le H$ ending at odd height with $K\ge ph$ and $bE\le K$. Concatenation keeps the budget with an additive discrepancy at most $H$ inside a block. Each block multiplies height by at least $3^K/2^h$. At most $H$ uncovered halvings at the end cost a bounded log error. Odd counts tend to infinity. The strict sign in the last row is the integer inequality $3^{12}>2^{19}$.

For coverage, at stage $h$ a node represents an undecided odd residue modulo $2^h$. Its list contains triples $(x,K,E)$ at time $h-1$ on the least representative, initially $(1,0,0)$. Moving to the other lift modulo $2^{h+1}$ adds $2\cdot3^K$ to $x$ by affine composition. The past parity decisions stay valid because a difference initially divisible by $2^h$ loses exactly one power of 2 per step. For each lift advance every triple, taking both odd choices or the unique even one. Merge equal $(x,K)$ at minimum $E$, as every future lift adds the same amount to them. Drop $bE>K+H-h$ since even all future odd steps cannot pay the deficit. Close the lift immediately if a qualifying triple exists. The output column lists open counts after each stage. The final zeros exhaust all starts. The search is constructive, since storing a predecessor for the minimizing triple recovers the block. It can equally be recomputed from the observed residue. At binary precision $H+1$ even an opponent supplying future high bits cannot change the certified block.

[P] Time-sharing the rows gives the convex hull in coordinates $(E/K,t/K)$ as upper bounds on cost and time per odd step. For example schedule blocks to give each policy a target share of total odd visits by always taking a policy behind its target. For two policies the discrepancy changes toward zero by at most $H_{\max}$ per block, bounding it. Iterating binary mixtures or using long batches gives the same bounds for several policies.

[P] For a strict prefix cap at any of the three budgets one can also achieve sustained escape from every start. Follow the initial unedited strategy of 159.6. If credit never suffices to return, the positive lower rate there applies. Otherwise return, wait enough free laps at 1 to fund an extra reserve of $H$ edits and start the block policy. Each full block preserves the reserve and within any block at most $H$ edits are needed. Thus the lower bound under the prefix convention is at least $\min(\rho\log_2(4/3)/2,p\log_2 3-1)>0$.

[H] Define $\rho_-=\inf\{\rho:v^-(\rho;x_0)>0\}$ with the asymptotic budget. We obtain $0\le\rho_-\le1/4$. Its exact value, the full intermediate integer value curve, attainment at zero, and the limiting density on the forced all-odd ray remain open here. With a zero **prefix** budget one gets exactly unedited play. With zero asymptotic budget sublinear edits remain possible. Positive limsup from 159.6 is not sustained escape. Neither the fair-bit drift nor a finite quotient supplies an integer lower bound of $1/2$.

### 159.5 What finite minimax actually measures

**Theorem 159.8 (three-bit discontinuity).** [P][C] At state $i\bmod8$, Max chooses 1 or 7 on odds. Min chooses either lift of the divided result, i.e. its residue modulo 4 plus a high bit. Score the calendar average of $e\log_2 3-1$. Max must respect the asymptotic budget against every play with infinitely many odd inputs. Give plays with finitely many odd inputs score $-1$ and no terminal budget condition. From state 5 the exact value for either limiting convention is
$$
 V_3(\rho)=
 \begin{cases}
 -1 & 0\le\rho<1/2,\\
 \log_2(3)/(2-\rho)-1 & 1/2\le\rho\le1 .
 \end{cases}
$$
Min can enforce $5\xrightarrow{7}3\xrightarrow{1}5$, sending a deviation to the even trap 0. Below half, Max must break this loop. For an upper bound above it Min routes the same first two actions to 3 then 1, punishing deviations as before. At 1 an edit returns to 1, while after a free move Min routes through 2 (rather than 6) back to 1. Thus $t/K\ge 2-\rho-o(1)$ on infinite odd play. For the matching policy, always edit 5 and never edit 3 or 7. At 1 edit a fraction $\rho$ of its visits using successive differences of $\lfloor j\rho\rfloor$. Edited 5 always goes to 3 or 7, pairing each such cost with a free odd step apart from a possible final singleton. At 3 the free successors are 1 and 5, at 7 they are 3 and 7. Only a free choice at 1 introduces an even, precisely one via 2 or 6. Thus the budget holds and $t/K\le2-\rho+o(1)$. The finite transition identities are checked in `games.py`. At two bits from 1, Min can keep 1 on edits and trap 0 on a free choice, requiring budget 1 for positive score. With existential high bits the unedited odd loop already gives the maximum at every precision.

**Proposition 159.9 (a genuine lower bound for adversarial completions).** [P] Let $\theta=\log_3 2$, $H$ be binary entropy in bits and let $\rho_0\in(0,1/2)$ solve
$$
 H(\rho_0)=\frac{1-H(\theta)}{\theta}.
$$
Continuity and strict increase on that interval give existence and uniqueness (use $1/2<\theta<2/3$ and concavity of $H$). No fixed number of exposed low bits suffices to guarantee positive upper multiplier mean at asymptotic budget $\rho_0$, even allowing clairvoyance about a typical completion.

Indeed, for a fixed length $t$ parity word and specified edited odd slots exactly one start modulo $2^t$ works. The two next lifts differ at the current input by an odd number after division, so select opposite next parities. For uniform independent bits the fraction of starts admitting some play of given $K,E$ is at most
$$
2^{-t}\binom tK\binom KE\le 2^{t[H(p)+pH(E/K)-1]},\qquad p=K/t .
$$
The inequality follows by taking one term of the binomial expansion at its empirical parameter. At $p=\theta$ and budget $\rho_0$ the exponent vanishes. Its derivative in $p$ is $\log_2((1-p)/p)+H(\rho_0)$, negative already at $\theta$ since multiplying by $\theta$ gives $1+\log_2(1-\theta)<0$. For $p\ge\theta+\epsilon$ there is still uniform exponential decay at budget $\rho_0+\delta$ for some $\delta>0$. Summing over the polynomially many counts and all lengths beyond a cutoff gives a tail tending to zero. Taking countably many $\epsilon$ proves the assertion almost surely, also in each fixed cylinder. Min can reveal one such consistent tail. Ordinary positive integers form a null set in this argument. Together with 159.7, the infimum over precisions of the robust positive-score threshold for odd starts lies in $[\rho_0,1/4]$.


## 160. Valued cycles, tropical transfers and real amoebas

### 160.1 The cycle point and the entire valued curve

Index odd positions $0\le i_1<\cdots<i_K<S$, $K>0$. Set
$$
 A_w(u,v)=\sum_{j=1}^K u^{i_j}v^{K-j},\quad
 D=2^S-q^K,\quad Q=A_w(2,q),\quad
 F=dA_w+xv^K-xu^S .
$$
Unless specified otherwise $x\ne0$ is a **fixed coefficient**. For the target $q=3,d=1$ these are the question's polynomials. For a three-variable version replace $x$ by the coordinate $X$. The order of the two endpoint signs is important.

**Proposition 160.1 (exact arithmetic test).** [P] A shortcut cycle with this marked start must have $x=dQ/D$ by multiplying the recurrences by successive powers of 2. This rational value actually realizes the word in the odd-denominator rationals. Indeed it satisfies $2^S x=q^Kx+dQ$. Reduction modulo 2 determines $x\bmod2$ from $i_1=0$ or $i_1>0$. Removing that step, or moving it to the end by the affine equation, gives the rotated equation. To see the latter directly, if the first affine branch is $B$ and the remaining composition $C$, then $CBx=x$ gives $BC(Bx)=Bx$. This proves the assertion inductively. In the integer controls all branches preserve positivity on admissible positive inputs. Thus positivity and $D\mid dQ$ suffice, with primitivity of the word excluding repetitions. In the other direction a repeated word gives a repeated orbit by uniqueness of the shorter affine fixed point.

We have $v_2(Q)=i_1$ by the unique first term and $v_q(Q)=0$ by the unique last term for prime $q$. Here $D$ is prime to $2q$. The usual unit conditions on $x$ therefore require an odd marked start and an offset prime to $q$. For an even mark $v_2(x)=i_1$ when $d$ is odd. The complete remaining condition is
$$
 v_p(d)+v_p(Q)\ge v_p(D)\qquad(p\mid D).
$$
There is only one rational $x$ to test. Over the tropical semifield this is the exact half-space condition **on evaluated valuations**. Replacing $v_p(Q)$ by $\min_j(i_jv_p(2)+(K-j)v_p(q))$ gives only a lower bound. It is exact for a unique minimum. With a tie the initial unit sum must be computed, then each higher residue if necessary. For $p\mid D$ every summand has weight zero, while $v_p(D)>0$ also comes from an endpoint tie. No min-plus expression of the separate input valuations alone detects these cancellations.

[C] IDs m5,m17 use $(3,-1)$, p187 uses $(3,5)$, q13,q17 use $(5,1)$, and f2,f4 use $(3,1)$. The last two use the trial coefficient $x=1$ for the geometry. Their forced rational coefficients are $19/5,31/5$. The remainder is $dQ\bmod |D|$. All seven words are primitive, checked by testing every nonzero cyclic shift. The first five are also generated by iterating from the stated start.

| id | x | S | K | positions | D | Q | gcd | remainder |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| m5 | 5 | 3 | 2 | 0,1 | -1 | 5 | 1 | 0 |
| m17 | 17 | 11 | 7 | 0,1,2,3,5,6,7 | -139 | 2363 | 139 | 0 |
| p187 | 187 | 27 | 17 | 0,1,2,3,4,5,7,8,9,11,12,14,17,19,20,21,22 | 5077565 | 189900931 | 1015513 | 0 |
| q13 | 13 | 7 | 3 | 0,1,2 | 3 | 39 | 3 | 0 |
| q17 | 17 | 7 | 3 | 0,1,4 | 3 | 51 | 3 | 0 |
| f2 | 1 | 5 | 3 | 0,1,2 | 5 | 19 | 1 | 4 |
| f4 | 1 | 5 | 3 | 0,1,4 | 5 | 31 | 1 | 1 |

**Theorem 160.2 (corner, multiplicity and lifting formula).** [P] For every prime, including 2, 3 and all divisors of $D$, put $h=v_p(d)$, $c=v_p(x)$. In valuation coordinates $(a,b)$ form the finite list
$$
 h+i_j a+(K-j)b,\quad c+Sa,\quad c+Kb .
$$
The tropical curve is the union over pairs of terms of their equality line intersected with the half-planes on which both are minimal. This is an exact polyhedral formula even for collinear supports. For variable $X$, replace $c$ by the third coordinate and append exponent 1 to the endpoints, 0 to the staircase. For trivially valued complex coefficients use $h=c=0$. The complex amoeba in §160.6 is a different real set.

For an explicit dual subdivision, lift each exponent $m$ to height $l_m=h$ or $c$. For every noncollinear triple $i,j,k$ solve
$$
 (m_j-m_i)\cdot y=l_i-l_j,\qquad (m_k-m_i)\cdot y=l_i-l_k.
$$
Keep $y$ iff $l_m+m\cdot y\ge l_i+m_i\cdot y$ for all $m$. Take the hull of the equality set, deduplicate and include faces. This enumerates exactly the projected lower faces by the equation of a supporting plane. The dual edge to $[m,n]$ has multiplicity $\gcd(|m_1-n_1|,|m_2-n_2|)$. Indeed the initial polynomial on this edge is a monomial times a univariate polynomial in the primitive edge monomial, with nonzero extreme coefficients and degree this gcd. The primitive monomial can be completed to unimodular coordinates by Bézout, so the degree counts roots with multiplicity in the transverse coordinate even for repeated residual roots. Equivalently this is the integer slope jump. For three variables take the gcd over all coordinates of the dual segment. With $c=h$ there is just one polygon and the rays are its inward primitive normals with these weights. Rescaling a nonzero $c-h$ of fixed sign rescales the corner coordinates by its absolute value.

Here is a direct hypersurface lifting argument. A unique least valuation cannot cancel. For a rational corner choose scale factors with the given valuations in an algebraic closure of $\mathbb Q_p$, then divide out the least valuation. Substitute powers of one variable with an integer direction separating every pair of support exponents (avoid finitely many hyperplanes). After clearing a monomial the resulting univariate polynomial has integral coefficients with at least two unit terms. It must have a unit root in the algebraic closure. Indeed factor it there and normalize each linear factor to have maximum coefficient norm 1. Reductions multiply without becoming zero over the residue field, so the scalar left over is a unit. Without a unit root every factor reduces to a monomial and so would the product. Substituting the root gives the required lift, already before completion. The real curve is the closure of such valuation vectors by rational polyhedral density. Irrational coordinates need not occur literally in $\mathbb C_p$, whose nonzero valuations are rational since any convergent sequence with nonzero limit eventually has constant norm. The calculation over the algebraic closure need not produce a point over $\mathbb Q_p$ or retain the units 2 and $q$.

[C] Vertices below are in cyclic order, lengths refer to consecutive edges including the last-to-first edge, and facets count full-dimensional lower cells in prime order $2,3,5,11,13,17,139$. `data/geometry.txt` lists every cell. Primes not dividing $dx$ all have the flat subdivision, including any unlisted divisor of $D$. Thus the table with the displayed formula specifies all the corner loci. In particular 2 and 3 are flat throughout these examples.

| id | vertices | lengths | interior | facets |
| --- | --- | --- | --- | --- |
| m5 | 0,1 1,0 3,0 0,2 | 1,2,1,1 | 1 | 1,1,2,1,1,1,1 |
| m17 | 0,6 3,3 7,0 11,0 0,7 | 3,1,4,1,1 | 15 | 1,1,1,1,1,4,1 |
| p187 | 0,16 5,11 9,8 12,6 22,0 27,0 0,17 | 5,1,1,2,5,1,1 | 66 | 1,1,5,4,1,4,1 |
| q13 | 0,2 2,0 7,0 0,3 | 2,5,1,1 | 5 | 1,1,1,1,2,1,1 |
| q17 | 0,2 1,1 4,0 7,0 0,3 | 1,1,3,1,1 | 5 | 1,1,1,1,1,3,1 |
| f2 | 0,2 2,0 5,0 0,3 | 2,3,1,1 | 3 | 1,1,1,1,1,1,1 |
| f4 | 0,2 1,1 4,0 5,0 0,3 | 1,1,1,1,1 | 3 | 1,1,1,1,1,1,1 |

[P] At $(a,b)=(v_p(2),v_p(q))$ the true controls pass by their actual equations. Even f2 and f4 pass at **every** prime with trial $x=1$. At 2 the first monomial ties $v^K$, at 3 the last ties $u^S$, and elsewhere all tie. Their failed remainders are visible only after fixing the units.

### 160.2 A large fiber of identical tropical data

**Theorem 160.3 (one divisible word in a binary family).** [P][C] Take the p187 block $B$ and the block $B'$ changing $i_{12}=14$ to 15. For each $r\ge1$ the $2^r$ ordered concatenations of these blocks have identical tropical hypersurfaces, dual geometric subdivisions and edge weights at **all primes**, for the same nonzero constant coefficients. They have identical tropical resultants as defined below. Exactly one gives an integral $3x+5$ cycle. At least $2^r-\sum_{s=1}^{\lfloor r/2\rfloor}2^s$ of the words are primitive.

The hull of the block points $(j-1,i_j)$ for either choice has cyclic vertices
$$
 (0,0),(5,5),(8,9),(10,12),(16,22),(13,19).
$$
This follows by testing the signed edge determinants at the listed positions [C]. A concatenation takes the union of copies translated by $t(17,27)$, $0\le t<r$. The lifted staircase is therefore unchanged as a convex hull, even before adding the two endpoints. This proves the geometric statements, including for variable $X$, but does not identify marked nonvertex terms of the initial polynomials. For primitivity observe that the cyclic gap of 5 between the last and first odd positions of a block occurs only there. Any period preserves these boundaries, hence is a block period. The number of repeated binary block strings is at most the indicated sum.

Put $a=2^{27}, b=3^{17}, G_t=a^t b^{r-1-t}$. The candidate fixed point is
$$
 187+\frac{5\cdot 2^{14}3^5\sum_{t:\ B'}G_t}{a^r-b^r}.
$$
Indeed $a^r-b^r=(a-b)\sum_t G_t$ and the change of $Q$ in one block is $2^{14}3^5$. A nonempty change raises the value by strictly between 0 and 4, since $5\cdot 2^{14}3^5<4(a-b)$. If integral, the increment must be divisible by $2^{14}3^5$ since the denominator is prime to 6. Impossible. The unchanged word is a repeated genuine cycle. Thus the ambiguity already occurs for two primitive words at $r=1$. For $r>1$ the true member repeats, a necessary limitation of this example.

[C] Exhaustive checks for $1\le r\le10$, selected rows below.

| blocks | choices | divisible | bitsD |
| --- | --- | --- | --- |
| 1 | 2 | 1 | 23 |
| 2 | 4 | 1 | 51 |
| 4 | 16 | 1 | 106 |
| 8 | 256 | 1 | 215 |
| 10 | 1024 | 1 | 269 |

**Theorem 160.3a (primitive critical-line families for the target).** [P][C] Fix $m\ge1$. There are arbitrarily large $K=12n$ with $S=\lceil K\log_2 3\rceil$ and $5^m\mid D$ supporting $2^n$ distinct primitive necklaces, with the following simultaneous properties for $3x+1$.

1. The marked words have the same tropical hypersurface at every prime for any **common nonzero** trial $x$, also as a surface in three variables. The two tropical resultants agree throughout the family. Even $x=1$ passes every valuation corner at $(2,3)$.
2. The maximum discrepancy of odd positions from a line of slope $S/K$ stays bounded independently of $n$. The least rational height in **every** necklace tends to infinity on the chosen sequence.
3. Exactly half fail divisibility already modulo 5. The fraction passing $5^m\mid Q$ is $1/(2\cdot5^{m-1})+o(1)$. For $m>1$ the absolute error is at most $\tfrac12\cos(\pi/5^{m-1})^{n-1}$. This is a test at one prime power, with no assertion of integrality for the passing words.

**Construction.** Write $L=\log_2 3$. Choose $n=5^{m-1}j,\ S=4\cdot5^{m-1}\lceil3jL\rceil$ along a subsequence where $0<\lceil3jL\rceil-3jL\to0$. Indeed $L$ is irrational by unique factorization. Among $N+1$ fractional parts of successive multiples of $3L$, two lie within $1/N$. The positive index difference gives either a fractional part close to 1 or a small positive $\delta$. In the latter case multiply the index by $\lfloor1/\delta\rfloor$ to get within $\delta$ of 1 from below. The indices cannot stay bounded. Now $S-12nL\to0^+$, so eventually $S$ is the required ceiling. Both $K,S$ are multiples of $4\cdot5^{m-1}$. Since $2^4,3^4\equiv1\bmod5$ and raising $1+5^a t$ to power 5 preserves 1 modulo $5^{a+1}$, $5^m\mid D$.

Let $h=S/4-4n$. For large $n$, $0<h<n$ by $16<12L<20$. Block $j=1,\ldots,n$ has length $16+4(\lfloor jh/n\rfloor-\lfloor(j-1)h/n\rfloor)$, hence the last has length 20. Every block has 12 odds. Use either of the first two lists in each ordinary block, then either of the last two in the final marker block, with intervals inclusive.
$$
\begin{array}{ll}
 A=(0,\ldots,7,10,11,14,15), & B=(0,\ldots,7,11,12,14,15),\\
 C=(0,\ldots,8,10,13,16), & E=(0,\ldots,8,10,14,16).
\end{array}
$$
The first pair share hull vertices $(0,0),(7,7),(11,15),(10,14)$ in coordinates (zero-based odd index, position). The second pair share $(0,0),(8,8),(9,10),(11,16)$, by direct edge tests. Translation by the fixed block starts therefore proves the tropical claims as in 160.3. Every block start is within 4 of its linear target and every internal displacement lies in $[0,20]$, giving discrepancy at most 24. The marker starts a run of nine ones, possibly joined to two previous ones. This is the unique maximal run of **odd length at least nine**, since ordinary block starts produce lengths 8 or 10. Its end locates the marker unambiguously, proving primitivity and excluding cyclic duplicates. For every rotation $Q\ge(3^K-1)/2$, hence the minimum is at least
$$
 (3^K-1)/(2(2^S-3^K))\longrightarrow\infty .
$$
This part uses only the positive-chamber slope limit.

The ordinary block numerators are both 0 modulo 5 and differ by $46080=5\cdot9216$. The marker numerators are 616945 and 641521, respectively 0 and 1 modulo 5. Each contribution is multiplied by $2^{\text{preceding length}}3^{\text{following odd count}}$, a unit equal to 1 modulo 5. This gives the exact split. Condition on marker $C$ and divide the numerator by 5. Modulo $M=5^{m-1}>1$ the result is a fixed term plus $n-1$ independent fair binary choices of adding a unit, when counting the family uniformly. At any nonzero frequency $a\bmod M$ a unit $u$ contributes a factor of modulus $|1+\exp(2\pi i au/M)|/2\le\cos(\pi/M)$. Average the characters over $a$, which gives the indicator of zero by summing a geometric progression. Bounding the $M-1$ nonconstant terms proves the stated error. For $m=1$ there is no further test. This gives an arbitrarily small passing fraction **inside one tropical fiber** by choosing $m$ and then $n$. Fixed trial coefficients matter here, since giving the curve the actual evaluated rational $x$ can put the missing denominator in the input.

[C] The checker composes block counts modulo the stated power via $Q(uv)=3^{K_v}Q(u)+2^{S_u}Q(v)$, independently enumerating all 32 words in the first row. The floor is the integer part of the displayed minimum bound, passPPB the passing proportion multiplied by $10^9$ and rounded down, countMod the passing count modulo $1\,000\,000\,007$. Full exact histograms in hexadecimal are in `data/fibers.txt`. The samples need not be successive members of one approximating sequence.

| blocks | K | S | modulus | floor | passPPB | countMod |
| --- | --- | --- | --- | --- | --- | --- |
| 5 | 60 | 96 | 5 | 0 | 500000000 | 16 |
| 49 | 588 | 932 | 5 | 16 | 500000000 | 974740338 |
| 102 | 1224 | 1940 | 5 | 122 | 500000000 | 952742563 |
| 205 | 2460 | 3900 | 25 | 0 | 100000000 | 39270028 |
| 2550 | 30600 | 48500 | 125 | 4 | 19999999 | 353176412 |
| 2762 | 33144 | 52532 | 5 | 250 | 500000000 | 588223188 |


### 160.3 Tropical resultants versus determinants

**Theorem 160.4.** [P] Use the min-plus Sylvester permanent as the tropical resultant (missing coefficients have weight $+\infty$). For $R(z)=A_w(z,q)$ and $P(t)=A_w(2,t)$, the two values with $z^S-q^K$ and $t^K-2^S$ are
$$
 v_p(q)\,U,\qquad v_p(2)\,U,\qquad
 U=\min_j\{K i_j+S(K-j)\}.
$$
They depend only on a supporting line of the common staircase, proving the remaining claim in 160.3.

Indeed for $f$ of degree $m<n$ and $Z^n-B$, put $\alpha=v_p(B)/n$. Weight column $j$ by adding $j\alpha$ and subtract $i\alpha$ from a row shifted by $i$. The $n$ rows of $f$ have minimum $u=\min_j(v_p(f_j)+j\alpha)$, the $m$ binomial rows minimum $n\alpha$. The net change per permutation is $mn\alpha$, by summing the indices. Choosing one minimizing $j$ in every $f$ row fills columns $j,\ldots,j+n-1$. Use the constant binomial term in shifts below $j$ and the leading one in the other shifts. Thus the original minimum is $nu$. Substitution gives the formulas. The same computation includes constant $f$.

The ordinary determinant valuation is at least this number, with equality when the minimizing determinant term is unique. More generally, scale by the least weight after the row and column normalization and test the residual determinant. Its vanishing is precisely failure of equality. This can also be seen by multiplying $f$ on the quotient by $Z^n-B$. Evaluation at the $n$ distinct roots diagonalizes that multiplication over a splitting field (interpolation), so its determinant is the product over roots. It is zero if there is a common root. The scaled reductions can be tested even when the residue characteristic divides $n$, using the determinant itself.

[C] Let $A,B$ here denote the ordinary products with monic binomial first, in the order $R,P$. The checker builds the two multiplication matrices by wrapping powers, computes exact determinants using fraction-free elimination with divisibility checks, and records their full signed integers in `data/geometry.txt`. The last columns reduce them modulo $1\,000\,000\,007$. $V$ independently recomputes $U$ from $P$. The tropical predictions for $v_2 A,v_q B$ are both zero.

| id | v2A | U | vqA | vqB | V | v2B | A_mod | B_mod |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| m5 | 2 | 2 | 2 | 0 | 2 | 2 | 36 | 1000000003 |
| m17 | 0 | 49 | 49 | 0 | 49 | 49 | 651717185 | 235766528 |
| p187 | 2 | 366 | 366 | 0 | 366 | 366 | 87199925 | 100005536 |
| q13 | 0 | 6 | 6 | 2 | 6 | 6 | 113296833 | 14400 |
| q17 | 0 | 10 | 10 | 0 | 10 | 10 | 357421833 | 9216 |
| f2 | 0 | 6 | 6 | 2 | 6 | 6 | 66339 | 576 |
| f4 | 0 | 8 | 8 | 2 | 8 | 8 | 597051 | 2304 |

[P][C] Already m5 gives $A=36$, hence $v_2 A=2$ despite tropical zero, and p187 also has $v_2A=2$. On the other side q13 and the two impossible $S=5$ words have $v_qB=2$ against tropical zero. (Stage 2, `E3`.) The genuine cycle q13 shows excess as well, so excess does not separate genuine from impossible words. A resultant tests all binomial roots at once, not a chosen evaluation at $(2,q)$. Neither a tie nor a nonzero product decides the divisibility test.


### 160.4 Tropical transfers and mean-payoff games

**Theorem 160.5 (duality, potentials and eigenvectors).** [P] For a finite directed graph with real edge weights, put
$$
 (A_{\max}\phi)(u)=\max_{u\to v}(w_{uv}+\phi(v)),\quad
 (A_{\min}\phi)(u)=\min_{u\to v}(w_{uv}+\phi(v)).
$$
Empty extrema are the additive zeros of the two semirings. Allow parallel labelled edges. Iteration computes the extremal sums on paths by induction. A positive kernel $\sum_{u\to v} c_{uv}\exp((w_{uv}+\phi(v))/\epsilon)$, $c_{uv}>0$ fixed, after $\epsilon\log$, tends to the first expression, by bounding it between its largest exponential times the smallest coefficient and that exponential times the sum of coefficients. Negation gives the second. This uses positive weights before taking logarithms. Cancellation in an oscillatory transfer is a different operation.

Let $\lambda$ be the largest cycle mean, assuming a cycle exists. It suffices to consider simple cycles by splitting at repetitions. Then
$$
 \lambda=\min_\phi\max_{u\to v}\{w_{uv}+\phi(v)-\phi(u)\}.
$$
Summation around a maximizing cycle gives one inequality. For the reverse take $\phi(u)$ to be the maximum total of $w-\lambda$ on paths starting there, including the empty path. Removing cycles never decreases the total, so a simple path suffices. Prepending an edge proves
$\phi(v)-\phi(u)\le\lambda-w_{uv}$.
The equality subgraph contains exactly the critical circuits among its circuits, since all slacks are nonnegative. The same argument with signs reversed gives the minimum. Any trajectory has upper mean at most the largest reachable cycle mean by telescoping. Following a simple route to an attaining cycle and then repeating it gives that value for both upper and lower means, using a positional policy. This proves the game interpretation for a single player choosing **the full edge**. A minimizer choosing the high bit after the offset calls for a nested max-min, as in 159.8.

For clarity, the inequality alone is a super-solution. When every vertex reaches a maximizing circuit, define $H(u,c)$ as the maximum adjusted path sum to a critical vertex $c$, taking $-\infty$ if inaccessible. The columns satisfy the eigen-equation, since at $c$ an empty optimum can be replaced by a zero circuit. Every finite maximum of translates that is finite everywhere is an eigenvector. Conversely follow tight edges of an eigenvector to a repeated vertex, hence to a critical circuit. Telescoping and the potential inequality yield
$\phi(u)=\max_c(H(u,c)+\phi(c))$.
Columns from one mutually accessible tight class differ by constants (concatenate the two tight paths). This describes the eigenspace, with the analogous sign rule for the minimum. With restricted reachability work on the appropriate classes, since a single finite global eigenvector can fail.

**Theorem 160.6 (exact spectra).** [P] Draw a shortcut edge on residues if some positive lift realizes it. In the formulas below a fraction $p$ of odd labels means the value $pL-1$. Use $k\ge1$.

1. **Binary precision $2^k$.** The minimum and maximum fractions are 0 and 1. Their critical circuits are the loops at 0 and $\xi=-d/(q-2)\bmod2^k$. Only for particular offsets and multipliers is $\xi=-1$. Indeed the length-$k$ parity word is a bijective coordinate on residues by the lift argument of 159.9. Edges shift one place and append either bit. Constant words are the indicated solutions. This also applies to the carry-free graph modulo $z^k$, using formal parity weights (actual degree gain is different).
2. **Delete both constant vertices.** For $k=1$ nothing remains. For $k\ge2$ the minimum and maximum fractions are $1/k,(k-1)/k$. No surviving cyclic word has $k$ equal consecutive bits. At equality every successive length-$k$ block contains exactly one minority bit, so the word is a rotation of $(01^{k-1})^\infty$ or its complement. Each is realized and these give all critical circuits, coinciding up to rotation at $k=2$. The graph is strongly connected. From a surviving word append alternating bits starting opposite its last bit, then arrange the last alternating bit opposite the first of the target and append that target. No forbidden run forms. Thus each extremal eigenspace has one generator. Deleting just one constant retains the other extreme, with the affected bound unchanged for $k\ge2$.
3. **Odd precision $3^k$, full graph.** Both parity choices exist at every residue by choosing the lift parity. The maps are $E(x)=x/2,\ O(x)=(qx+d)/2$ in the residue ring. Fractions 0 and 1 are attained because each map has a circuit. The minimum circuits are precisely the orbits of the permutation $E$ (0 and the orbits on each valuation layer). For $q=3$ the maximum is the unique loop $\xi=-d$, since $O(x)-\xi=(3/2)(x-\xi)$. For $q=5,d=1$ the odd permutation is a single cycle of length $3^k$. Indeed $3O(x)+1=(5/2)(3x+1)$. For $a=5/2$, $v_3(a^j-1)=1+v_3(j)$ by the binomial expansion for a power prime to 3 and then cubing, which adds one each time. Hence $v_3(O^j(x)-x)=v_3(j)$. (Stage 2, `M4`.) The conjugation identity is to be read in $\mathbb Z_3$ before reduction, since $x\mapsto3x+1$ is not a bijection on $\mathbb Z/3^k$. Directly, $O^j(x)-x=\frac{a^j-1}{a-1}(O(x)-x)$ with $O(x)-x=(3x+1)/2$ a 3-adic unit, which gives the same valuation.
4. **Delete 0 and the odd fixed point at matching prime precision $q^k$** for $q=3,5$. At $k\ge2$ the extrema are 0 and $(k-1)/k$. A nonzero multiple of $q$ stays in its even orbit. For the upper bound $k$ odd moves land exactly on the deleted $\xi$. The pattern $O^{k-1}E$ repeats on a unique circuit up to rotation. Indeed $EO^{k-1}$ has multiplier divisible by $q$, so its fixed equation has one solution. The start equals $\xi/2\bmod q$ and differs from $\xi$ by a unit. After $j$ odd moves the difference has valuation $j$ for $j<k$, and all states are units. Equality forces that pattern by the block argument. Minimum circuits are precisely intact even cycles. At $k=1$ no circuit survives, since the odd image is deleted and 2 generates the units modulo 3 and 5. For $q=5$ at precision $3^k$ there is no odd fixed point to delete.
5. **Exact gap graph on ternary units.** At each step pick $1\le a\le M$, send $x\mapsto(qx+d)2^{-a}$, and keep only unit endpoints. Every finite label path occurs with those exact odd-to-odd gaps, by imposing its binary parity word, including the final odd bit, and the initial odd-modulus residue simultaneously. The score per return is $L-a$. For $q=3$ the maximum and minimum are $L-1,L-M$, with the constant-label loops $d/(2^a-q)$ for the respective extremal $a$. Contraction modulo powers of 3 implies uniqueness of the circuit for each such label. The same statement holds at precision $5^k$ for $q=5$. On ternary units for $q=5,d=1$ an input $1\bmod3$ has no unit successor. From 2 only even $a$ return to 2 modulo 3. Thus for $M\ge2$ the extrema are $L-2,L-2\lfloor M/2\rfloor$. The respective affine permutations on the 2-class have their fixed point $1/(2^a-5)$ there, and **all** their circuits are critical. For $M=1$ none survives. With unbounded $a$ there is no finite minimum. Scoring per calendar step instead of per return gives $L/\bar a-1$, by dividing total reward by total time.

[C] Bellman checks for the binary deletions through $k=9$, ternary deletions through $k=6$ for $q=3$, and ternary gap graphs through $k=4,\ M=2,5,8$ are in `data/spectra.txt`. Shown are the largest deleted cases. Spans are maxima of the zero-initialized potential after replacing a fraction $a/b$ by integer costs $\pm(be-a)$. The verifier checks every inequality and removes indegree-zero vertices from the tight graph until a nonempty cyclic core remains.

| q | d | base | k | edges | min | max | spanMin | spanMax |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 3 | 1 | 2 | 9 | 1018 | 1/9 | 8/9 | 8 | 8 |
| 3 | 1 | 3 | 6 | 1451 | 0 | 5/6 | 0 | 5 |
| 3 | -1 | 2 | 9 | 1018 | 1/9 | 8/9 | 8 | 8 |
| 3 | -1 | 3 | 6 | 1451 | 0 | 5/6 | 0 | 5 |
| 3 | 5 | 2 | 9 | 1018 | 1/9 | 8/9 | 8 | 8 |
| 3 | 5 | 3 | 6 | 1451 | 0 | 5/6 | 0 | 5 |
| 5 | 1 | 2 | 9 | 1018 | 1/9 | 8/9 | 8 | 8 |

[P] **Positive lifts and window length.** Every binary graph path of $t$ moves prescribes $k+t$ parity bits and has arbitrarily large integer representatives. The odd-modulus argument in part 5 likewise gives arbitrarily large representatives. Hence restricting individual edges or any fixed finite paths to positive lifts preserves these obstructions. In contrast the infinite all-odd path requires $x=\xi$ in $\mathbb Z_2$, since $x_j-\xi=(q/2)^j(x-\xi)$. For $3x+1$ it has no positive integer start. More generally a periodic word forces the unique rational point of 160.1 by iterating its affine map and using divisibility by $2^{rS}$ for all $r$. Passing from paths realizable to every finite depth to a single positive integer is exactly where the projection fails.

### 160.5 Ultradiscretization

**Theorem 160.7 (support pressure).** [P] Use a uniform binary start modulo $2^n$ and take the shortcut log multiplier $Y_n=K_n L-n$ in bits. For the moment generating function with natural exponential,
$$
 M_n(s)=\big((e^{-s}+e^{s(L-1)})/2\big)^n,\qquad
 \lim_{\epsilon\downarrow0}\epsilon\ln M_n(s/\epsilon)
 =n\max\{-s,s(L-1)\}.
$$
Indeed the parity bijection gives exactly the binomial multiplicities. Factoring out the largest exponential bounds the error by $n\epsilon\ln2$. The normalized limit is the support function of $[-1,L-1]$. Its Legendre–Fenchel dual is 0 on that interval and $+\infty$ outside, by testing $s=0$ and sending $s$ to either infinity. A zero-temperature support function loses the binomial entropy cost. The fair mean comes instead from differentiation at zero **before** this limit. This calculation concerns multipliers, without an additive correction.

For the odd-to-odd Syracuse convention take independent gaps of law $2^{-a}$ on $a\ge1$. This is also the exact fair-bit model conditional on a first odd, by counting successive strings of zeros terminated by a one. Then
$$
 M_n(s)=\big(e^{sL}/(2e^s-1)\big)^n,\qquad s>-\ln2 .
$$
The series diverges otherwise by the geometric ratio. The scaled limit per return is $s(L-1)$ for $s\ge0$, $+\infty$ for $s<0$, with dual zero on $(-\infty,L-1]$ and infinite elsewhere. Truncating and renormalizing at $M$ gives the support function of $[L-M,L-1]$. On any fixed finite graph, with positive probabilities on the permitted edges, the same largest-term estimate over paths gives the extreme path rewards at fixed length. Optimizing starting vertices and then dividing by length and taking the long-time limit gives the cycle means by 160.5, since a bounded initial or final path has vanishing cost per step. No identification of a discontinuous parity rule with a real analytic interpolation is required.


### 160.6 Real amoebas and their exact spines

Use $R=(\ln r,\ln s)$, $r,s>0$, and $F=\sum c_m u^{m_1}v^{m_2}$ from 160.1. The amoeba is the set of $R$ whose product of circles contains a zero. The Ronkin function $N_F$ is the normalized angular average of $\ln|F|$. Define its spine as the corner set of the maximum of its affine extensions from open complement components.

**Theorem 160.8 (seven solid amoebas).** [P][C] For **each** of the seven rows in the hull table the full set of complement components is indexed exactly by the vertices in that row, respectively $4,5,7,4,5,4,5$ components. There are no bounded components. For a vertex $m$ the exact open component and the spine are
$$
 \mathcal U_m=\operatorname{int}\{R:N_F(R)=\ln|c_m|+m\cdot R\},\quad
 \mathcal S=\{R:\max_{m\ {\rm vertex}}(\ln|c_m|+m\cdot R)\ \text{ties}\}.
$$
Here $|c_m|=x$ on the two endpoints, $|d|$ elsewhere. Thus the table and formula give explicit piecewise-linear spines including their offsets. For f2 and f4 the same formulas and component counts hold with **any** positive $x$, in particular their forced rational values. The spine need not be the boundary of the amoeba.

An alternative exact component formula using roots on one circle is useful for reading this result. Sort the $S$ moduli of roots of $F(u,se^{i\theta})$ in $u$, including multiplicities, as $\alpha_j(\theta)$, with sentinels 0 and $+\infty$. Then $(\ln r,\ln s)\in\mathcal U_{(a,b)}$ exactly when
$$
 \max_\theta\alpha_a(\theta)<r<\min_\theta\alpha_{a+1}(\theta)
 \quad\text{and}\quad
 \#\{v:F(r,v)=0,\ |v|<s\}=b
$$
with multiplicity. This describes all the open regions without a numerical plot. On the whole plane
$$
 N_F(R)=\ln x+\frac{1}{2\pi}\int_0^{2\pi}
          \sum_{j=1}^S\ln\max(r,\alpha_j(\theta))\,d\theta .
$$
A convergent series with explicit error appears in 160.9.

**Proof of the component machinery.** [P] The circle mean of $\ln|re^{it}-z|$ equals $\ln\max(r,|z|)$. Away from equality factor the larger term and integrate the logarithmic power series. At equality the only singularity is logarithmic and integrable, with passage to the limit justified by $|1-\rho e^{it}|^2=(1-\rho)^2+4\rho\sin^2(t/2)$ for $\rho$ near 1. Factoring in $u$ proves the integral and continuity. The leading coefficient is the nonzero constant $-x$. Roots vary continuously as an unordered multiset, as follows by bounding all roots on compact coefficient sets and factoring along any convergent subsequence. The formula also ensures absolute integrability of the logarithm since its positive part is bounded on each torus.

At a zero-free torus the two angular windings are integers $(a,b)$ independent of the other angle by continuity. For a circle polynomial they count the interior roots, by factoring and deforming each factor to a constant or a monomial without crossing zero. Thus the displayed root test is equivalent to a zero-free torus of that order. Along any line of integer direction $n$ in log space, average first around the phase circle of direction $n$. Angular averaging is unchanged by this extra rotation. The resulting one-variable Laurent mean is convex by the circle formula, with slopes between the least and largest $n\cdot m$. Identically vanishing slices form a null set by the absolute integrability just shown. By continuity and density of rational directions, $N_F$ is convex. On a zero-free box it is affine with slope $(a,b)$, from the root counts. The directional winding is $n\cdot(a,b)$ by decomposing a torus loop into coordinate loops, or by lifting its argument to the angle plane. Thus each order lies in the Newton polygon, by the finitely many integer supporting normals.

Conversely a torus zero prevents affinity on any open box about its log radius. For nearby $v$ phases a root modulus remains strictly between the horizontal extremes, so the horizontal mean acquires a slope increase on a positive-measure set of angles. For any given order, two affine patches would define the same supporting plane by convexity applied in both directions. Its equality set is convex and the interior is therefore a single component. Each vertex occurs by going far out in a direction exposing it. In this region the corresponding monomial dominates, and after factoring it the log series has zero constant term beyond the leading logarithm, since all other exponents point strictly down the exposing functional. This gives the asserted vertex plane. An interior order cannot have an unbounded component, since along any sequence tending to infinity some vertex plane exceeds its plane by an amount tending to infinity (use a small ball around the interior point contained in the hull).

Each edge polynomial here, after removing a monomial, is a binomial or a geometric sum with equal coefficients [C]. All its nonzero roots have one modulus, by solving the binomial or multiplying the sum by $1-t$. A component of boundary order extends indefinitely in the outward normal direction. Indeed the slope bound on that ray and the supporting lower plane force equality, also from a small open box. Perturb within the box to avoid the exceptional face-root radius. Far along the ray the normalized polynomial converges uniformly to the zero-free edge polynomial on that torus, so has its winding, one of the two vertices. This rules out nonvertex boundary orders. It also gives the tentacle data. For a primitive edge direction $e$, write the edge as a monomial times $f_e(u^{e_1}v^{e_2})$. The asymptotic lines are $e\cdot R=\ln|\zeta|$ for nonzero roots of $f_e$, with outward normal direction and total multiplicity the lattice length. Necessity follows by face dominance off those lines, and existence by varying the transverse radius on either side, since the two winding vectors differ. This concerns the actual face roots, in contrast to the inward valuation rays at a flat prime.

It remains to exclude interior orders. Use the following real sign test throughout. At a zero-free torus the ratio of the signs at $(-r,s)$ and $(r,s)$ is $(-1)^a$, and changing the second sign gives $(-1)^b$. Complex conjugation reflects the half-circle path into the reverse second half, so its continuous argument change on the first half is $\pi$ times the winding. Whenever one group of equal frequencies strictly dominates on a slice, the winding on that slice equals its frequency by straight-line deformation.

**Five short exclusions.** [P]

* For m5, $F=5v^2-5u^3-v-u$. The only interior candidate is $(1,1)$. Since $F(-r,-s)>0$, the other two mixed sign points must both be negative. They require $r+5r^3<s-5s^2$ and $r+5r^3>s+5s^2$, an impossibility.
* For q13 and f2 write $F=v^2+uv+u^2+xv^3-xu^S$ with odd $S=7,5$. Unless the last term dominates, $F(r,s)>0$. Also $F(-r,s)>0$, so $a$ is even. If $b$ is odd then $F(-r,-s)<0$ forces $xv^3$ dominance. Otherwise $F(r,-s)>0$ implies $r^2-rs+s^2>x(r^S+s^3)$. On $(u,v)=(-rt,st)$, $|t|=1$, degree 2 dominates, so $a+b=2$ lies on the boundary.
* For q17 and f4 replace $u^2$ by $u^4$. Again suppose $F(r,s)>0$, since otherwise the last term dominates. Odd $a$ forces $uv$ dominance by $F(-r,s)<0$. Even $a$ and odd $b$ force $xv^3$ dominance by $F(-r,-s)<0$. With both even, $F(r,-s)>0$ gives $s^2+r^4>rs+x(s^3+r^S)$. On $(rt,-st^2)$ degree 4 dominates. The only nonnegative even solutions of $a+2b=4$ are the two vertices.

**The m17 exclusion.** [P][C] Work with $-F$, which has positive staircase and $+17u^{11}-17v^7$. Unless $v^7$ dominates it is positive at $(r,s)$. At $(-r,s)$ and $(r,-s)$ the values are
$$
 A'\mp(B'+17r^{11}+17s^7),\qquad
 A'=s^3(s-r)(s^2+r^2),\quad B'=r^5(s^2-rs+r^2).
$$
If they have equal signs, the degree-6 term dominates on the diagonal through $(-r,s)$, so $a+b=6$ is a boundary order. Otherwise $a$ is odd and $b$ even. The edge inequalities leave only $(1,6),(3,4),(5,2),(7,2)$. Substitute $u=zt,v=t$ and divide by $t^6$. The polynomial
$$
 A+Bt+Ct^5,\quad A=1+z+z^2+z^3,\quad B=z^5(1+z+z^2)-17,\quad C=17z^{11}
$$
must have either one or three roots inside $|t|=s$ for **every** $|z|=R=r/s$, and no boundary root.

Three is impossible. Neither $A$ nor $B$ can vanish on this circle, since the resulting polynomial then has counts $1,5$ or $0,5$. The winding of $A^4C/B^5$ is $4\operatorname{ord}A+11-5\operatorname{ord}B\ne0$, since $\operatorname{ord}A=0$ or 3. It therefore takes a negative real value $-\lambda$. Rescaling the variable gives $1+t-\lambda t^5$, $\lambda>0$. The unique positive root is of largest modulus, strictly so by the triangle inequality and strict decrease of $(1+r)/r^5$. With no negative roots the other four pair by conjugation. With two negative roots of distinct magnitudes $r_1<r_2$, one has $1+\lambda r^5<r$ between them, so exactly one root lies inside each such circle by dominance. At $r_2$ the reverse triangle inequality forces every root of that modulus to be negative real. Thus the two negative roots are the smallest pair. In the double case take limits, using the same equality criterion and the simple stationary point of $1-r+\lambda r^5$. The remaining conjugate pair prevents separation after the third root in every case.

For a single inner root $\rho$ and four outer roots $\rho_i$, the coefficient $B=-A/\rho-C\rho^4$ has the winding of $C\prod_i(-\rho_i)$, since $-A/\rho=C\prod_i(-\rho_i)$ dominates $C\rho^4$. Interpret the quotient by the product when $\rho=0$. This is also the winding at fixed $t=s$, by deforming $s-\rho$ toward $s$ and each $s-\rho_i$ toward $-\rho_i$. Products are continuous without ordering the outer roots. Hence $a=\operatorname{ord}B$. For $R\le13/10$, the constant 17 dominates. For $R\ge41/25$,
$$
 |1+z+z^2|\ge(\sqrt3/2)(R^2-1)
$$
by completing the square in $\cos\arg z$, and multiplication by $R^5$ exceeds 17. Thus $a$ is 0 or 7 outside the intervening annulus, impossible for the sum-7 candidates.

[C] Throughout that annulus `annulus.py` finds a phase with $A^4C/B^5<-256/3125$ real. At this value $1-r+\lambda r^5$ has no positive zero, since the maximum of $(r-1)/r^5$ on $r\ge1$ is $256/3125$ at $5/4$. Thus the four smaller roots come in conjugate pairs, precluding a unique smallest root.

| first | last | step | radius | grid | strips | boxes |
| --- | --- | --- | --- | --- | --- | --- |
| 1300 | 1610 | 5 | 2500000000 | 1000 | 63 | 402 |
| 1612 | 1640 | 1 | 500000000 | 2000 | 29 | 114 |

[P][C] Strip centers are the listed arithmetic progressions in thousandths. Radius is in units of $10^{-12}$. For the angular parameter $T$ use $z=R(1+iT)/(1-iT)$ and grid spacing one over the listed grid. For each radial strip the endpoint imaginary parts of $Z=A^4C\overline B^5$ have opposite signs. Every intervening box certifies $3125\Re Z<-256|B|^{10}$, so $B\ne0$ and a phase exists for each radius by continuity. Centers and radii in `data/angle.txt` use scale $U=10^{12}$, recording radial center, radial error, left and right angular parameters, right sign and grid increment. The initial complex disk error in scaled units is $2+\Delta R+4\Delta T$ since the phase derivative is bounded by 2 and $R<2$. Multiplying disks of centers $z,w$ and radii $a,b$ costs $|z|b+|w|a+ab$ plus two last units for rounding the center. Integer square roots rounded up bound all norms. The first and last strips cover the endpoints and successive strips overlap or touch (90 joins touch and 2 overlap, so the cover of $[13/10,41/25]$ has no gap).

**The p187 exclusion.** [P][C] The following finite cover is a proof over all positive real radii. It uses no floating-point argument or sampled inference between uncertified circles. Let $p_i=(X_i,Y_i)$ range over the 19 support points in the order of `hole.c`. The seven primitive inward edge normals in the order of the hull table are
$$
 (1,1),(3,4),(2,3),(3,5),(0,1),(-17,-27),(1,0).
$$
At a vertex $p$ maximizing $p\cdot R$, write $R=n_{\rm prev}\ln x+n_{\rm next}\ln y$ with $0<x,y\le1$. Indeed the two adjacent edge inequalities cut out precisely this cone, by resolving $R$ in the two linearly independent normals. Dividing magnitudes by $e^{p\cdot R}$ gives
$$
 |c_i| x^{n_{\rm prev}\cdot(p_i-p)} y^{n_{\rm next}\cdot(p_i-p)}
$$
with nonnegative integer exponents. The seven closed parameter squares cover all cases, including harmless limiting points at zero. Subdivide dyadically. With $U=2^{24}$ use iterative floor and ceiling products to enclose these amplitudes in scaled integer intervals. A box is discarded by either of two rules.

1. If the lower sum on one edge exceeds the upper sum off it, choose phases aligning all terms on that face. This is possible for the equal-sign geometric sums and for any binomial. The phase loop in the normal direction keeps them aligned. Its winding is the face frequency, which excludes every interior order.
2. Start with the 66 strictly interior lattice points, enumerated by all seven inequalities. For the first four directions $n=(H,K)$, take integers $b,c$ with $bK-cH=1$ and sample loops with phases $(b\gamma+H\theta,c\gamma+K\theta)$. If a torus in the box were zero-free with order $m$, every such loop would have winding $n\cdot m$. Each certified winding therefore removes inconsistent candidates. Empty intersection discards the box. A failed winding test adds no constraint.

Here are the error and topology details for rule 2. Let $v_i$ be signed midpoints rounded to scaled integers, $e$ the sum of rounded-up half widths, $s_0=\sum|v_i|$. Remove an integer frequency $j$ nearest the weighted mean of $n\cdot p_i$ with weights $|v_i|$. For $\ell_i=n\cdot p_i-j$ put $w_2=\sum |v_i|\ell_i^2$. The midpoint loop has second derivative bounded by $w_2$ in scaled units. Traverse each quadrant on the grid $2\arctan(k/64)$, $0\le k\le64$, plus the quadrant angle. Consecutive angles differ by at most $2/64$. The error from chord interpolation is bounded by $w_2/(2\cdot64^2)$, by integrating the second derivative against the linear interpolation kernel (at distance $t$ in an interval of length $h$, the absolute kernel integral is $t(h-t)/2$). The grid also supplies $\gamma$.

The initial unit-circle coordinates are rational, truncated toward zero at scale $U$, with norm at most one. Each complex multiplication truncated the same way preserves that bound and adds less than $2/U$ Euclidean error. Powers of exponent $l$ therefore have error at most $4l/U$ by induction. Phase exponents for $\gamma$ are between 0 and 119 and $|\ell_i|\le50$. Even $4(119+50)<900$. Rounding 19 amplitude products and the final coordinate division costs less than 40 scaled units. Thus the integer tolerance
$$
 e+100+\lfloor900s_0/U\rfloor+\lfloor w_2/(2\cdot64^2)\rfloor
$$
covers the phase, chord, amplitude and floor errors together. Each accepted segment has both endpoints strictly beyond this tolerance in the same signed coordinate half-plane. The actual loop is homotopic to the computed polygon there by straight interpolation. Count upward minus downward crossings of the positive horizontal ray, assigning points on the axis to the lower side. The common half-plane test ensures a crossing segment has both horizontal coordinates of the same strict sign. Restore the removed frequency. This proves each accepted winding for the whole box. All products fit signed 64-bit arithmetic, since amplitudes total at most $459U$, circle components at most $U$, and the largest accumulated complex products are bounded by $2\cdot459U^2$ plus rounding, below $2^{61}$.

[C] The C verifier asserts that every last box was discarded, with the following visited counts. (Stage 2, `E5`, `M2`.) The split and closed columns follow from visited = split + closed and visited at depth $d+1$ = 4·split at depth $d$. In total 12,544 boxes are discarded, 8,180 of them at depth 9. The recursion never assumes that an unresolved box is empty.

| depth | visited | split | closed |
| --- | --- | --- | --- |
| 0 | 7 | 5 | 2 |
| 1 | 20 | 14 | 6 |
| 2 | 56 | 28 | 28 |
| 3 | 112 | 64 | 48 |
| 4 | 256 | 132 | 124 |
| 5 | 528 | 278 | 250 |
| 6 | 1112 | 575 | 537 |
| 7 | 2300 | 1038 | 1262 |
| 8 | 4152 | 2045 | 2107 |
| 9 | 8180 | 0 | 8180 |

This completes the interior exclusions and the proof of 160.8.


### 160.7 Certified Ronkin values

**Theorem 160.9 (an exact series on and off the amoeba).** [P] Put
$$
 P(z,w)=F(rz,sw),\quad A=\sum_m|c_m|r^{m_1}s^{m_2},\quad
 h=1-P(z,w)P(z^{-1},w^{-1})/A^2
$$
for these real coefficients. With $\operatorname{CT}$ the constant Laurent coefficient,
$$
 N_F(\ln r,\ln s)=\ln A-\frac12\sum_{j\ge1}\frac{\operatorname{CT}(h^j)}j .
$$
On the torus $0\le h\le1$, so integration of increasing partial sums of $-\ln(1-h)$ gives the identity, including singular tori by the finite logarithmic integral proved above. For an explicit remainder put $B=xr^S$. For $0<\delta<1$ the amount to subtract after $J$ terms is at most
$$
 S(A/B)^{1/S}\delta^{1/S}(\ln(1/\delta)+S)
 +\frac{(1-\delta^2)^{J+1}}{2(J+1)\delta^2}.
$$
Indeed at fixed second phase, $|P|/A<t$ implies at least one distance from the first unit-circle coordinate to a polynomial root is at most $(tA/B)^{1/S}$. A disk of radius $\eta<1$ cuts out at most fraction $\arcsin(\eta)/\pi\le\eta$ of the unit circle, by the chord bound (for larger $\eta$ use 1). Summing over roots and integrating the resulting tail for $-\ln(|P|/A)$ below $\delta$ proves the first term. Elsewhere a geometric sum bounds the rest. For instance $\delta=J^{-1/4}$ for $J>1$ makes this error tend to zero.

[C] At $(r,s)=(2,q)$, mass is $A$, CT1 is $A^2\operatorname{CT}(h)$. The interval for the **natural-log** Ronkin value is $[\mathrm{low},\mathrm{high}]/10^6$. These are enclosures, with the exact function specified above.

| id | mass | CT1 | low | high |
| --- | --- | --- | --- | --- |
| m5 | 90 | 4462 | 3806662 | 4032175 |
| m17 | 74358 | 2933624806 | 10523499 | 10680577 |
| p187 | 50197430272 | 1306554445148226361202 | 23946082 | 24048290 |
| q13 | 3328 | 5665322 | 7416979 | 7485459 |
| q17 | 4352 | 9688322 | 7685243 | 7753723 |
| f2 | 78 | 4198 | 3465735 | 3761044 |
| f4 | 90 | 5974 | 3465735 | 3830999 |

[P][C] The lower bound is the larger endpoint plane by convexity, or the circle formula in each variable. The upper bound is the smaller of the four-term series upper bound and $\tfrac12\ln\sum |c_m r^{m_1}s^{m_2}|^2$ by the tangent-line bound for $\ln$ and orthogonality. For the genuine cycles there is a further bound. Let $a=x\max(2^S,q^K)$, $p=\min(2^S,q^K)/\max(2^S,q^K)$, $\delta=1-p$. The staircase mass is $a\delta$. The two endpoints together have modulus $a|1-pe^{i\theta}|$ with uniform $\theta$. Its log mean is $\ln a$. By the triangle inequality and $\ln(1+t)\le t$,
$$
 N_F-\ln a\le\int_0^1\frac{\delta\,dt}{\sqrt{\delta^2+4pt^2}}
 \le\delta\left(1+\frac{\ln(1/\delta)}{2p}\right).
$$
Use $\sin(\pi t/2)\ge t$ and split at $t=\delta$. The checker applies this bound only for the matching mass and uses the minimum of the available upper bounds. Integer logarithms are reduced to a power of 2 and a factor $y\in[1,2]$. For $z=(y-1)/(y+1)$ integrate the geometric expansion of $2/(1-z^2)$ through odd power 29 in the logarithm. The omitted positive tail is at most $2z^{31}/(31(1-z^2))$. All remaining operations use integers or rational fractions.

[P] Consequently the real and non-Archimedean pictures fail in different ways. The real vertex planes resolve edge radii and can respond to coefficient sizes. At a flat prime the dual fan ignores those sizes. Even the exact real **existence** of a point at $(2,q)$ for the rationally forced coefficient is shared by f2 and f4. Detecting membership in the integral lattice requires more than the number of holes, the spine or a valuation lift.

## 161. Adversarial audit and elimination filter

### 161.1 Theorem M, row by row

[R: [`docs/STATUS.md`](../../docs/STATUS.md) §1, Tests 53–54, 59–60, 64, 72, 76, 93–94, 116–117, 133, 138 and 153] These are operational checks under the dossier's row identifiers. The bounded source gives summaries rather than the full original formal statements. The audit tests both proposed engines against the named failure modes. It does not invoke a stronger external meta-theorem.

* **F0. General dynamics and universality.** [P] Finite impartial closure works on arbitrary finite-outdegree boards with bounded tests, and cycle-mean duality on arbitrary finite digraphs. Neither procedure entails a theorem on unbounded deterministic termination. The two-edit cycle disproves any conclusion from having these algorithms.
* **F1. Sign and conjugacy.** [P] On every residue ring, $x\mapsto-x$ transports lifted arrows for $d$ to those for $-d$, preserving parity labels via integer lifts. The tropical coefficient valuations agree. Positivity breaks this symmetry only after choosing an actual rational lift. The m5 and m17 tests force that distinction.
* **F2. Local changes of the rule.** [P][C] The two-site support at 17 and 35 forces a cycle while leaving every fixed-time spatial limiting experiment unchanged. Games allowing extra actions cannot certify the unique original edge. The explicit constant-coefficient equation is sensitive to these edits, but its integer obstruction V1 is missing.
* **F3. Bounded offsets and rational probes.** [P] Sparse odd steering preserves the multiplier alphabet and escapes. Arbitrarily prescribed finite odd strings are also compatible with unedited lifts. The tropical fiber contains positive rational impostors even with a fixed offset. None forces global unit cancellation.
* **F4. Averaging and exceptional starts.** [P] The entropy bound gives almost-everywhere impossibility at small budgets, and the support function keeps the extremal paths. Neither operation decides existence for a distinguished integer. Fixed-depth inverse counts address only the component already reaching the root.
* **F5a. Affine and fixed-data tests.** [P] Rescaling $d,x$ by the same positive factor multiplies $F$ by that factor, preserving its zero locus. Normalized curves cannot in general distinguish a rational orbit from a scaled integral one. At p187 the missing factor is exposed by the gcd.
* **F5b. Growing rank.** [P] More exponents or primes do not make convexification injective. The $2^r$ family loses the edit pattern even with all valued hulls. In 160.3a an unbounded prime-power filter acts on a single primitive target family and visibly changes the passing count. The proof uses no uniform estimate for a growing set of independent cancellation conditions. [H] Such an estimate for the target has not been obtained.
* **F6. Circularity.** [P] Restricting a policy to the unique true orbit gives back the original path. Requiring the rational fixed point to be an integer gives back $D\mid dQ$. A strict Lyapunov function on the full positive graph is not produced by the finite potentials.
* **F7. Individual bin versus averaged size.** [P] Max-plus selects the best path and the Ronkin average integrates logarithmic size. Neither supplies a bound on the individual residue bin 0 of $dQ\bmod |D|$. The p187 tropical family has one hit among $2^r$, making the lost information explicit without assuming Fourier independence.
* **F8. Drift and entropy.** [P] The fair multiplier mean is $L/2-1$, negative at 3 and positive at 5. Both have the same extremal binary fractions, and negative spatial drift coexists with the sparse ray. The sign change does not turn an averaged conclusion into a universal one.
* **F9. Lift blindness.** [P] At precision $2^k$, modifying odd offsets by multiples of $2^{k+1}$ preserves divided residue edges. More strongly the full parity-coordinate graph is independent of odd constant offset. Min's high-bit response, existential continuation and a single fixed integer have different quantifiers.
* **F10. Density-one switching.** [P] A fixed-depth density test cannot distinguish the unedited map from either the sparse or the two-site modification by §0.2. This argument does not assert that the infinite-time basins have equal density. No such assumption enters the rejection.
* **F11-NF. Change of arithmetic domain.** [P] The cylinder proof needs a binary digit, unit multiplier and division after matching the residue. With polynomial masks it still works, but the Archimedean height argument becomes a degree bound. Neither averages over complex tori nor a residue graph recover the ordered positive rational integers. No number-field rigidity is established.
* **F12-GGT. Local geometric displacement.** [P] The exact log denominator is $\sum_{p\mid D}\max(0,v_p(D)-v_p(dQ))\ln p$ by prime factorization. At the distinguished primes $2,q$ it vanishes for every word. Extending a geometric test to all exact displacements requires the same missing residue calculation, while all tropical hulls together fail 160.3.
* **F-REC. Shared start.** [P] For a fixed policy and common binary start the joint length-$h$ parity histories of any fixed collection of constant odd multiplier maps have at most $2^h$ possibilities, since all are functions of that one residue. A single map already attains $2^h$. Multiplying independent costs for different maps is therefore unjustified.
* **F-LOC. Local graph limits.** [P] For fixed radius $h$, the graph ball at a uniform integer in a height truncation changes only if within $h$ of an edited edge in either graph. Bounded degree (even a finite offset menu gives a uniform bound) gives $O_h(\log(2X))$ affected centers among $X$. All compressed trees here have the identical bias threshold. No local-root statistic in this argument recovers the global basin.

### 161.2 Referee verdict

[P][C] The controls expose the following precise breaks. On signed choices a forced hit can still lose. On budgeted paths recurrence can pay for large limsup peaks. Inverse depth parity persists at all levels. Fixed-precision paths can use different positive lifts at every horizon. Initial forms can cancel at designated units, and valuation ties alone cannot tell when they do. The results survive checks of the boundary cases $k=1$, a live versus absorbing 1, even marked starts, negative $D$, a nonunit offset at 5, and real-root multiplicities on edges.

**Eliminated as global engines.** [P] G fails even after deleting its two extreme binary vertices at all $k\ge3$. V loses exact divisibility even with all prime subdivisions. No improvement at a numerical floor, including $2^{71}$, follows. No formalization is proposed.

**Remaining questions.** [H] A strictly positive necessary budget for sustained integer escape or a proof that none is needed, an exact intermediate-budget integer value curve, a global misère classification and a uniform bound on the target's actual moving-prime cancellations are unresolved here. No conjectural item is used in the certificates.

## Reproduction

[C] Run the bundle driver `replay.sh` as `(ulimit -v 240000 && timeout 12s ./replay.sh)`. File names such as `games.py`, `hole.c` or `data/sign.txt` in this dossier refer to the Stage-1 verification bundle, which is archived with the wave outputs and is not a repository build input. (Stage 2, `E4`.) The driver `replay.sh` and the checker `verify.py` pin absolute bundle and checkout paths. A relocated copy therefore re-verifies the original location rather than itself. The inner pipeline `compute.py` is location-independent: run from a relocated copy, it regenerates all 27 outputs byte for byte. The bundle uses Python 3 standard library and a C11 compiler. It verifies the frozen source, the manifest of scripts, manuscript and data, then recomputes the data in a private temporary directory under the bundle. Every generated table is compared byte for byte with its saved file and its occurrence in this manuscript. The complete strings, facet lists, determinants, angular witnesses and spectral summaries are also compared. The SHA-256 manifest is external to the manuscript to avoid a self-hash. No file in the checkout is a build output.

---

## Referee Certification Record

**Verdict.** **`STAGE-2 CERTIFIED WITH ERRATA`** (Wave 141 cross-model hostile refereeing of Stage-1 Wave 123A). **0 fatal errors**, **5 errata** (`E1–E5`, all absorbed), **7 minor notes** (`M1–M7`).

**Integrity and replay.**
- The frozen [`Collatz/Statement.lean`](../../Collatz/Statement.lean) hash was verified.
- All 38 bundle manifest hashes verified.
- The bounded replay `(ulimit -v 240000 && timeout 12s ./replay.sh)` exited 0 in 3.9 s with 46 MB peak memory. It regenerates every table and compares the manuscript byte for byte.
- The location-independent inner pipeline reproduces all 27 outputs byte for byte from a relocated copy (`E4`).

**Independent recomputation.** All referee code was written from the mathematical definitions. Every job ran under the same memory and time caps. Every value agrees.
- **Continent 159 games.**
  - Two independent closure solvers reproduce all three forward boards (counts, misère counts, prefixes, full strings) and all five inverse boards.
  - They also reproduce the values at 5, 7, 10 and 11 and the first finite 2 at 1643.
  - The outcome descent of Theorem 159.3 has 0 mismatches for every odd $n\le16{,}952$ on the certified prefix.
- **Continent 159 steering.**
  - The steering covers for $b=2,3,4$ (8, 159 and 2,220 internal nodes) reproduce.
  - So do the ray tuples, $V_3(\rho)$ at seven values of $\rho$ (exact linear programs over all 4,096 positional Min strategies), and the constants of Proposition 159.9.
- **Continent 160 tropical data.**
  - Table 160.1, the hull table and the tropical passes all reproduce.
  - The $2^r$ family is checked exhaustively for $r\le10$ (2,046 words).
  - The necklace family is checked exhaustively at $n=5$.
  - All 42 entries of the Theorem 160.3a table and all 56 entries of the Theorem 160.4 table reproduce, plus the referee's own min-plus permanents.
  - All 111 Karp spectral cases reproduce.
- **Continent 160 amoebas.**
  - 37 edge polynomials and 53 exact sign and dominance checks pass, and the 7 Ronkin enclosures reproduce.
  - The m17 annulus certificate was re-proved with outward-rounded dyadic interval arithmetic: 92/92 strips and 516 boxes, with a gap-free cover of $[13/10,41/25]$.
  - The p187 exclusion was re-proved by a different winding certificate: 7/7 cones, 66 interior candidates, every box closed.
  - Negative controls, with a flipped strip sign and a planted bounded component, are correctly rejected.
  - A floating-point sweep of 252,355 tori found only vertex orders.

**Proof audit.** Every `[P]` argument in §§0, 159, 160 and 161 was re-derived line by line. This includes the loopy-closure soundness, the aperiodicity argument, the Maker–Breaker and Waiter–Client thresholds, the steering inequalities, the tropical lifting and resultant formulas, Karp duality, the amoeba component machinery, the m17 and p187 exclusions, and the Ronkin series with its remainder. The error budget of the p187 integer verifier was checked term by term against the stated tolerance. No gap breaks a theorem.

**Absorbed errata.**
- **`E1`.** $N$ is a certified prefix, not the maximal one. The larger certified prefixes are recorded in §159.2.
- **`E2`.** The general misère rule on the inverse boards and the definitions of the tree0 and tree1 columns are now stated.
- **`E3`.** The resultant-excess commentary is completed: p187 has $v_2A=2$ and the genuine cycle q13 has $v_qB=2$.
- **`E4`.** The replay pins absolute paths. Relocation behaviour is documented, and the absolute path is removed from the reproduction note.
- **`E5`.** The Stage-1 [autopsy](../autopsies/wave123a-c159-strategic-games-and-c160-tropical-amoebas.md) misstates five details:
  - its "2,270 loopy draws" are 2,103 draws plus 167 first-player wins;
  - the p187 cover discards 12,544 boxes, of which 8,180 lie at depth 9;
  - the $K=33{,}144$ row of Theorem 160.3a has $m=1$, while the $m=3$ row has $K=30{,}600$;
  - its resultant-excess list is incomplete (as in `E3`);
  - 90 of the 92 strip joins touch and 2 overlap.

  This dossier governs.

**Minor notes.**
- **`M1`.** Symbols $A$, $B$ and $h$ are reused locally.
- **`M2`.** The p187 verifier asserts only the visited column; the split and closed columns follow from it.
- **`M3`.** Min's routing at 1 in Theorem 159.8 is clarified.
- **`M4`.** Theorem 160.6(3) is to be read 3-adically.
- **`M5`.** The referee's floating-point sweeps are evidence only, with partial coverage near the m17 annulus. They are not load-bearing.
- **`M6`.** The $\Omega(\log t)$ run count in Theorem 159.5 is terse but correct.
- **`M7`.** The p187 verifier does not assert nonnegativity of its phase index. It holds for all four directions used.

**Scope.** These are paper proofs with exact, replayed finite certificates. No Lean work is proposed. Both global engines (G: uniform residue potentials; V: simultaneous tropical obstruction) are eliminated at Gate 0. No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **`Collatz.Conjecture` remains open; neither direction is established here, and no numerical floor, including $2^{71}$, improves.**
