# Wave 9F · Three pair types, ten-circuit gluing and signed sphere decoding

No positive integer cycle was found. The 200-circuit construction gives a rigidity obstruction to introducing two independent order-eight contrasts with three one-fall rise types. A ten-circuit gluing on the original signature reaches **80/80** incoming digits. Four bounded starts clear **164 shortcut bits** in seven fully enumerated prefix classes. All four have seven-prime sphere completions and all four completions retain a denominator prime. The longest prefix is **171 bits**. The unrestricted whole-height count at 215 remains open.

The floor for every ordinary replay is $2^{71}=2361183241434822606848$. Tick zero is the starting state and a crossing is strict. A shortcut odd step consumes two ordinary ticks. The floor exclusion uses Bařina’s published finite computation. The modular and parity obstructions below hold independently of that external result. [Bařina](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Wave 8F definitions and starting charts](../wave8/8f-cycle-forcing-order-eight-repair.md)

## 1. Why the third rise type does not cancel the component

Set $k=2438425051595107335801557824$, $s=3864812267597295609689840565$, $a=3^k$, $b=2^s$, $A=a^2$, $B=b^2$, and $T=A^2+B^2$. For four normalized phase offsets $C_0,\ldots,C_3$, the four-pair moment modulo $T$ equals $A^2[A(C_0-C_2)+B(C_1-C_3)]$. Write the two contrasts as $x,y$. The complete integral solution of the two-variable congruence is

$$
T\mid Ax+By
\quad\Longleftrightarrow\quad
(x,y)=q(A,B)+r(B,-A),\qquad q,r\in\mathbb Z .
$$

Consequently $x^2+y^2=T(q^2+r^2)$. The only lattice point with $|x|,|y|<A<B$ is zero. For the physical one-fall offsets $P_t=A+2^t3^{2k-t}-2^{2k+1}$, any difference between two distinct admissible rises is nonzero and has absolute value below $A$.

There is an earlier obstruction even if a type selector depends jointly on the two phases. In squared variables the inherited degree-154 factor has degree 77. Here divisibility is in $\mathbb Z[X]$, with the physical integer weights held fixed and $X$ a formal phase variable. Every degree-at-most-99 multiple is a linear combination of the factor’s 23 shifts. Put its 100 coefficients in a $4\times25$ array $c$ by the Chinese remainder theorem. Each shift, and hence each such array, satisfies

$$
c_{pq}+c_{00}=c_{p0}+c_{0q},
\qquad c_{0q}+c_{2q}=c_{1q}+c_{3q}.
$$

Three distinct $P_t$ form no arithmetic progression. The two consecutive gaps have different 2-adic valuations, given by their different lower rise indices. Thus a pair sum of the three values determines its unordered summands. The rectangle identity would carry any two differing rows in one column across all columns. The alternating identity would then force a balanced four-slot pattern on all three labels, which is impossible. Hence an onto three-type coefficient array is constant in its four-phase coordinate. The specific Wave 8F period-25 gauge, marked at $0,1,2,3,19$, is itself divisible by the common factor, so subtracting it leaves this obstruction on the independent type part. This argument covers arbitrary assignments to the 100 pair positions under the stated symbolic divisibility hypothesis.

**A primitive three-rise construction.** Use base rises $k,k+1,k+2$ on residues $0$–$4$, $5$–$9$, $10$–$24$ modulo 25. Let $g=1$ on phases 0 and 3 modulo four and zero elsewhere. The physical first rise and fall are $t+g,1+g$ and the cut displacement is $1-g$. The second circuit restores the pair rise and adjusts the total fall by the difference of the adjacent displacements. The normalized transfer weight is $2P_t-gA$. The resulting positive word has least circuit period 200 and retains the full degree-154 factor in both its chronological numerator and determinant. Every rotated rational valley is strictly above $2^{82}$. Directed rational log bounds give a common integer lower bound of 8827789022381274548854228.

With $U=P_k,V=P_{k+1},W=P_{k+2}$, let $H=UA^{20}+VA^{15}B^5+W(A^{10}B^{10}+A^5B^{15}+B^{20})$ and $\Phi=\sum_{i=0}^4 A^{20-5i}B^{5i}$. After removing the common factor, the determinant and numerator are

$$
D'=(B-A)T\Phi,\qquad N'=2TH-A(A^2-AB+B^2)\Phi .
$$

Here $N'\equiv A^{22}B\pmod T$, so **the exact component gcd is 1** throughout this construction. All of $17,151,11551,12251,329009$ survive in its reduced denominator. In fact **1 is maximal for a primitive word in this three-rise, binary-gauge family** under the inherited symbolic-factor requirement. To see why even a jointly chosen gauge cannot help, write a four-cell relation as $2(P_a+P_b-P_c-P_d)=A\delta$, where $|\delta|\le2$. All offsets and $A$ are odd, so $4\mid\delta$ and $\delta=0$. The offsets and flags therefore satisfy the rectangle and alternating identities separately. The three offsets depend only on the 25-phase. A binary rectangle-additive flag depends on a single coordinate. A 25-phase flag makes the physical word repeat. A nonconstant balanced four-phase flag selects two adjacent slots. Its four-slot quotient by $A+B$ is one of $A^2,AB,B^2,A^2-AB+B^2$, all units modulo $T$. The period-25 contribution is zero there and $\Phi\equiv A^{20}\pmod T$. This accounts for every binary gauge in this family. Wave 8F’s two-rise word exhibited a gcd of 17.

**Full-cancellation control.** Fix $g=1$ throughout. Now $T$ cancels identically and the quotient is $(2H-A\Phi)/[(B-A)\Phi]$. Its least physical circuit period is **50**. The prime 17 leaves the determinant, while $151,11551,12251,329009$ survive. The script prints the numerator and determinant residues modulo each prime square. The remaining cyclotomic factors have orders 1 and 25 in the squared variables, so the control has no order-16 factor. More generally, every one of the 21 admissible shifts of the degree-79 product $F(1+X^2)$ has period 25. From a normalized physical weight $2^eP(r,h,f)$ at fixed $r+h$, one recovers $e$ by its 2-adic valuation, then $r$ by the valuation of $P-3^{r+h}$, and finally $f$ from the offset. The fixed shortcut budget $2s$ and adjacent displacements fix the last fall. Thus symbolic cancellation forces periodicity in this normalization. Numerical cancellation at the actual giant powers with different physical fall types remains open.

## 2. Exhausting the old outgoing word and locking ten circuits

The original height box is $2^{71}\le y<5296673413428764729312537490$ and $2y\le x<3y$. The arrival test solves $2^H z+1\equiv0\pmod{3^d}$ inside each actual terminal-fall budget. We first exhaust all six phases of $H$ modulo 6 at the return anchor $y$, allowing arbitrary residues at both optional moduli. An empty return census excludes every joint branch, independent of how many internal transfer repairs are available.

| Fixed outgoing word at $y$ | Dyadic rows in box | Rows coprime to 3 | Exact return census |
|---|---:|---:|---|
| Inherited Wave 8F eight | 2,243,227 | 1,495,485 | One at 76, zero at 77 or deeper |
| Alternative eight preserving its first six | 4,486,455 | 2,990,970 | One at 77, zero deeper |
| Alternative eight preserving its first five | 2,297,064,905 | 1,531,376,603 | 13 at 77, seven at 78, two at 79, one at 80 |
| Same alternative with its ninth fixed | 287,133,113 | 191,422,076 | Three at 77, one at 80 |
| Same alternative with its tenth fixed | 35,891,639 | 23,927,759 | One at 77, one at 80 |

The inherited candidate $y=2313042829259390849035590911$ crosses at tick 364, state 1920355146962209256032. Thus the inherited joint counts at 77, 78 and 79 are all zero. Its original ninth compensation circuit fails at each of the two Wave 8F anchors. Freezing their actual ninth and tenth outgoing circuits instead retains 76/76 and passes the product transfer modulo $85085=385\cdot13\cdot17$. Holding the first eight at $x$ and the first six at $y$ permits a revised ten-circuit pair with 77/77. These two intermediate pairs have one violation of the auxiliary $7R\ge12F$ entrance bound on the $x$ arc.

The 80/80 pair changes more of the outgoing words. It preserves the first original circuit at $x$, the first five at $y$, the original 84+85 circuit counts, both rise budgets and both shortcut budgets $84s+1,85s-1$. Every entrance of these two arcs passes $7R\ge12F$. Their anchors satisfy the 8-, 9- and 10-circuit outgoing locks individually and jointly, including the next odd valley. The dyadic bit lengths at $x,y$ are respectively $(37,61),(39,64),(51,67)$. Disjoint internal fall transfers after the tenth circuit repair both whole arcs modulo 85085. This tests the 5005 and 6545 locks simultaneously.

| Exact depth | Anchor | Integer | Incoming last fall | First ordinary tick below floor | State |
|---|---|---:|---:|---:|---:|
| 80 | $x$ | 1446521466903074413793550847 | 109614473142116784653424906249 | 237 | 1516774235553702384203 |
| 80 | $y$ | 629192085674622880333487359 | 109429300692989313286366760593 | 285 | 1428279742153640268127 |

The other return in the final ten-circuit census is $y=2765997839060045292232826111$ at depth 77. Its first crossing is tick 333 at 2265502661881280540645. For discovery at $x$, a step divisible by $3^{40}$ has square zero modulo $3^{80}$, so along such a progression the ternary logarithm is affine. Two exact floor sums count the exponents inside the budget, and binary search locates their indices. The script logs the first crossing for all 29 affine-search anchors. The ten outgoing circuits at $x$ were learned from a successful anchor and then held fixed for the check. The six terminal phases of the looser eight-circuit return give 4, 5, 6, 1, 3 and 4 distinct depth-77-or-higher arrivals. The ninth lock retains four of the 23, and the tenth retains two. Only the displayed $y$ reaches 80 even with eight fixed. The 80/80 pair attains the maximum simultaneous depth for these nested return words, height box and inherited terminal-fall interval.

## 3. Unrestricted early directions and four sphere completions

Let $p_j=\lfloor js/k\rfloor$. Use disjoint adjacent swaps of unlike mechanical bits, in either direction from the earliest eligible rank, with at most 44 active moves. A move $j\mapsto p_j+e$ changes the prefix residue by $-(2^{p_j+e}-2^{p_j})3^{-j-1}\pmod{2^d}$. Lean proves the geometric height interval in chronological rank order and the exact integer-window test. For residue $r$ and lower endpoint $l$, the unique possible representative is $l+((r-l)\bmod 2^d)$ when the window is shorter than $2^d$. The upper endpoint is inclusive.

The original integer window is

~~~text
3105531192521262986938876367792943026032072394566930231
3105531192521262986938876440975910103507601931926457126
~~~

Before height filtering there are 5442802877309728096128909312 distinct 164-bit prefixes. At 215 bits the internal matching count is 175109583702744151233175799629647023. Allowing rank 136 to move from 215 to 214 gives **243225869482146914335950377661184966** extendible prefixes. The boundary choice consumes one edit and forbids its neighboring edge.

| Height and edit domain | Earlier checkpoint | At 150 | At 164 | At 215 | Longest |
|---|---:|---:|---:|---:|---:|
| Full height interval, seven 45-bit prefix classes | 12,225,676 at 115 | 405 | 4 | 0 | 171 |
| Contiguous interval of radius $2^{54}$ about the 171-bit winner, all directions and early patterns | 2,124,586 at 77 | 1 | 1 | 0 | 171 |
| Full height interval, at most eight edits through bit 123, both signs at all ranks | 376 at 123 | 0 | 0 | 0 | 147 |

The first census holds only the first 45 bits fixed in each class. It uses the baseline or one left shift at rank 2, 7, 12, 18, 23 or 28. All seven classes were selected before remote switches. The contiguous interval was selected after finding the winner and overlaps the first census. The last census joins all 90 eligible early edges by splitting each matching after its fourth edge. All 376 lifts were replayed. The three rows overlap and cannot be added. The full interval has **26,873,856** distinct initial matching classes. Its unrestricted count is at least four at 164 and is undetermined at 215. The current whole-window join examines 995,328 middle-segment matchings per initial class, or 26,748,301,344,768 interval probes for all classes before replay.

After the height census, use 52 switch coordinates and a marker of one, giving squared norm 53. The modulus is $M=19882528939260416253406291$, the product of $31,991,1381,1741,24121,71881,155251$. In the conditioned charts four remote right moves are selected by four-sum searches on multiplicative orders, a generalized CRT and exact Beatty-position counts. The complete affine search leaves all free signs available. Integer Fincke–Pohst and a separate subset join agree. Each blind chart has zero leaves. Each conditioned chart has one, suffix mask 15. Below, $(p,c)$ gives an additional prime dividing the full determinant and the nonzero full chronological numerator residue modulo $p$.

| Matched bits | Active moves at seven primes | Free signs | First ordinary tick below floor | State | Seven-prime completion $(p,c)$ | Nine-prime completion $(p,c)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 171 | 41 | 15 | 935 | 1816932621147711533128 | (5,2) | (11,1) |
| 168 | 34 | 22 | 995 | 1244565738811207475701 | (7,4) | (11,6) |
| 167 | 33 | 23 | 964 | 1227814342645468349300 | (5,1) | (11,5) |
| 165 | 33 | 23 | 1111 | 1557200776197898750412 | (7,6) | (11,10) |

A second search replaces the remote moves and enforces 5 and 7 in addition to the original seven primes, at modulus 695888512874114568869220185. Each new conditioned chart again gives one norm-53 leaf and each blind chart gives zero. All four full determinants vanish modulo 11 while their chronological numerators have the nonzero residues above.

The 171-bit start is **3105531192521262986938876439112411280817509164681944059**. After 171 matched bits its next actual bit is even. Rank 108 belongs at 171, its right neighbor at 172 is occupied, and its left alternative would already have appeared. The 165-bit start is **3105531192521262986938876409174687721480233188664957947**. Its first strict crossing at tick 1111 answers the thousand-tick question positively. Both associated modular words already fail the additional prime test.

## Reproduction and verification

~~~sh
python3 -B scripts/wave9_9f.py
lake env lean Collatz/Wave9/CycleForcingThreePairGluing.lean
~~~

Pass `pairs`, `gluing`, or `sphere` to run one attack. Run `python3 -B scripts/wave9_9f.py gluing-wide` for the larger auxiliary return census. For additional complete whole-height prefix classes, `python3 -B scripts/wave9_9f.py sphere --sphere-shard FIRST STOP` takes a half-open interval of omission-first matching indices in $[0,26873856)$. The executable uses arbitrary-precision integer or rational arithmetic for every divisibility, height, lattice and replay check. Huge power differences are represented symbolically and evaluated modulo explicit moduli. The three experimental charts are independent.

The prescribed Lean command exited zero with zero warnings on Lean and Mathlib v4.36.0. All 28 public theorems have individual end-of-file axiom checks. Their union is `propext`, `Classical.choice` and `Quot.sound`. A source scan of the module and its ten transitive local imports found no proof placeholders, native decision shortcut or custom axiom. The frozen statement retained SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.

Lean verifies the physical pair transfer and quotient, explicit primitive-chart gcd, strict rational valley floors, and the algebraic lemmas used in the three-rise rigidity argument. It verifies the two depth-80 anchors and first crossings, the chronological geometric and dyadic projections, the 171- and 165-bit replays, their two seven-prime lattice points, and their residual congruences at 5 and 7. The search-domain cardinalities, uniqueness of the decoded masks, nine-prime repairs, and prime-square tables are exact Python results. [Lean declarations](../../Collatz/Wave9/CycleForcingThreePairGluing.lean) · [Reproduction script](../../scripts/wave9_9f.py)

## Wave 10 priorities

1. Search physical pairs with a variable internal fall and a numerical order-eight cancellation. Apply the contrast lattice norm bound before spending time on prime screens. A purely symbolic multiple of $F(1+X^2)$ repeats.
2. Start from the 80-digit return. Change one of the first eight return circuits or the terminal-fall budget to go deeper than 80. Releasing just circuits nine and ten still leaves zero returns at 81.
3. Batch the outstanding first-45-bit classes with shared signed matching tables. The present four integers have a fixed early mismatch that remote switches cannot repair. Reserve the next decoding run for longer prefixes and include 11 in the defect at the outset.
