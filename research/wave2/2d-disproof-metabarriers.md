# Wave 2D · Disproof search and limits of the three positive attacks

**The search produced no witness for $\neg\mathrm{Collatz.Conjecture}$.** Its strongest counterexample to a proposed cycle-exclusion method is a positive rational orbit with 15,601 odd steps and minimum above 185,491. Every pair among its 40,328 ordinary phases passes even the combined binary–ternary real spacing test. Its reduced denominator has 24,687 bits. On the escape side, factor counting rules out every Sturmian itinerary of a natural start, and a two-pattern density bound shows why an escape candidate cannot be cube-free. On the descent side, arbitrarily many exact valuation resets can occur while every forward iterate stays above the start and every smaller seed with a prescribed reverse clock misses the entire prefix. The cycle and escape alternatives for positive integers both remain open. [Frozen target](../../Collatz/Statement.lean) · [Wave 1 disproof dichotomy](../../Collatz/Wave1/AdversarialBarriers.lean)

Here $T(x)=x/2$ at even inputs and $T(x)=(3x+1)/2$ at odd inputs. Words are chronological. A shortcut odd update consumes two steps of the frozen map. The search uses exact integers throughout. [Experiment](../../scripts/wave2_2d.py) · [Lean module](../../Collatz/Wave2/DisproofAndMetaBarriers.lean)

## 2A · A direct search for positive integer cycles

For a word with $k>0$ odd bits at positions $i_1<\cdots<i_k$ in $S$ shortcut steps, put

$$
D=2^S-3^k,\qquad N=\sum_{\ell=1}^k3^{k-\ell}2^{i_\ell}.
$$

For $D>0$, the rational $N/D$ has precisely the prescribed orbit. Every rotation has the same reduced denominator $d=D/\gcd(D,N)$. These assertions follow from the affine word equation and the fact that $D$ is prime to 6. A non-root primitive word with $d=1$ would disprove the frozen conjecture. The suggested pair $(k,S)=(665,1054)$ has $D<0$, so its words cannot produce a positive standard cycle. [Wave 1 cycle equation and divisibility criterion](../wave1/1a-diophantine-cycles.md)

### Exhaustive populations

A meet-in-the-middle search gives the **exact minimum** $d$ in each row. At $(29,46)$ it required tables of 817,190 and 490,314 half-words.

| Odd steps $k$ | Shortcut period $S$ | Population of marked words | Minimum $d$ |
|---:|---:|---:|---:|
| 5 | 8 | 56 | 13 |
| 17 | 27 | 8,436,285 | 5 |
| 22 | 35 | 1,476,337,800 | 425,525,537 |
| 23 | 37 | 6,107,086,800 | 31,727 |
| 27 | 43 | 265,182,149,218 | 2,279 |
| 29 | 46 | 1,749,695,026,860 | 39,409 |
| 41 | 65 | 151,584,480,450 **with all odd-to-odd gaps in $\{1,2\}$** | 44,835,377,399 |

The first six rows cover 2,022,469,037,019 marked words across those six count pairs, including rotations. The seventh population counts marked **gap** words. The $d=5$ witness has chronological bits `011010111110011111010100011`, starting at $814/5$. Five is the smallest possible nonunit reduced denominator prime to 6. The search recovers $d=1$ for the root at $(1,2)$, for the $3n-1$ control at $(7,11)$, and for the $5n+1$ control at $(3,7)$. The script replays every returned witness with its actual sign, parity and closing numerator.

**Why one split covers every rotation class.** Set $h=\lfloor S/2\rfloor$. The cyclic counts across all length-$h$ windows average $kh/S$ and change by at most one per shift. Some rotation therefore has exactly $\lfloor kh/S\rfloor$ odds in its first half. For a split $LR$, the total numerator is $3^{|R|_1}N_L+2^h N_R$. Hash the two summands against each other modulo $D/d$, trying divisors $d$ in increasing order. A hit means the reduced denominator divides the trial divisor, so the first hit attains the minimum. The script verifies the supplied prime factorizations. In the binary-gap row, rotate to balance the number of gaps equal to two in the first half of the gap word.

### High-complexity coprime words with enforced cancellation

The second search uses a fixed-seed gap word and chooses disjoint neighboring pairs. A switch transfers one halving from the right gap to the left gap. It changes just one prefix exponent, so each switch adds a fixed $3^v2^u$ to $N$, independently of the other switches. A subset-sum meet-in-the-middle enumerates **all** switch masks for which $g\mid N$, with $g\mid D$. Every full $D$-hit must appear on that list. This tests integrality over seven families covering **73,148,858,368** marked words. Denominator optimization in this experiment is restricted to target hits.

| $(k,S)$ | Switches | Target $g$ | $g$-hits | Dyadic spacing passes among hits | Selected $\lfloor n_{\min}\rfloor$ | Selected $d$ bits | Raw mixed spacing, rounded down |
|---|---:|---:|---:|---:|---:|---:|---:|
| (41,65) | 16 | 551 | 118 | 9 | 314 | 50 | 0.335 |
| (94,149) | 27 | $7^3\cdot30{,}809$ | 14 | 0 | 437 | 119 | 0.048 |
| (200,317) | 31 | 17,609,063 | 116 | 72 | 524 | 286 | 0.891 |
| (306,485) | 17 | 929 | 119 | 67 | 3,336 | 466 | **1.386** |
| (388,615) | 35 | 283,135,537 | 134 | 0 | 186 | 582 | 0.002 |
| (1277,2024) | 31 | 21,790,067 | 101 | 101 | 809 | 1,991 | **2.334** |
| (3937,6240) | 35 | 2,437,502,579 | 14 | 14 | 1,414 | 6,200 | **8.726** |

There were zero $D$-hits. In each row the largest gcd among target hits is exactly the displayed $g$, so their smallest denominator is exactly $(2^S-3^k)/g$. The prime-power row shows that enforcing a full cube of 7 together with a separate factor can still leave 119 bits. The selected mask prioritizes passing the dyadic test, then gcd, then minimum phase height. Seeds are 21 except for the final row, which uses 4.

**What the spacing test measures.** Write every ordinary phase as $P_i/D$, including each intermediate $3x+1$ omitted by the shortcut. For distinct phases define

$$
L_{ij}=\frac{|P_i-P_j|}{D\,2^{v_2(P_i-P_j)}3^{v_3(P_i-P_j)}} .
$$

A common future gap word with $s$ halvings and equal endpoint parity gives a factor $2^{s+1}$ in the starting difference. A common past with $a$ odd steps gives a factor $3^a$ at its endpoint. At their common cut the product divides the numerator difference since $D$ is a unit at 2 and 3. If the two phases were distinct integers, their real distance would be at least that product. When $\min L_{ij}\ge1$, **all** such real lower bounds hold simultaneously, for every window length and every cut. The packing inequalities follow by sorting each class. A mixed value below one can use more valuation than any chosen window demands, so by itself it does not certify failure of a specific window bound. The dyadic-pass column applies the analogous test with only the 2-part to all *compressed* phases. [Original spacing theorem](../../Collatz/Wave1/DiophantineCycles.lean) · [Two-sided and optimal-cut proposals](../../Collatz/Wave2/CycleRigidity.lean)

- At $(306,485)$, mask `0x1f2de` has 75 different four-gap factors and 243 eight-gap factors. All 306 factors are distinct by length 16. Its minimum odd phase is between 3,336 and 3,337 and its maximum odd phase exceeds $262{,}341{,}353{,}714{,}015{,}022$. Its ordinary phases satisfy $1.386\le\min L_{ij}<1.387$.
- At $(3937,6240)$, mask `0x56a0c2883` has 263 four-gap, 1,949 eight-gap and 3,699 sixteen-gap factors. All 3,937 are distinct at length 30. A mechanical gap word would have at most $t+1$ length-$t$ factors. The gcd is $23\cdot47\cdot1093\cdot2063=2{,}437{,}502{,}579$. The odd-phase span has a 590-bit integer part, and $8.726\le\min L_{ij}<8.727$ across **all 10,177 ordinary phases**. At the minimum phase $x=p/d$, 12 is the first precision $h$ for which $[p d^{-1}]_{2^h}>\lfloor x\rfloor$. The corresponding first precision in the 306-odd example is 14. This single-phase test uses its actual height and local representative, information discarded by the pairwise span bounds.

**The height test from 2A.** The seven selected words above have minima below 2A's independently checked 32,768 small-start cutoff. A separate single-word replay at the closer upper convergent $(k,S)=(15{,}601,24{,}727)$ clears that cutoff. With seed 21, 29 switches and mask `0x1db1e3`, its minimum is in $(185491,185492)$ at gap index zero. Its exact gcd is $25\cdot1{,}051{,}459=26{,}286{,}475$, and its reduced denominator has 24,687 bits. It has 423 four-gap, 5,524 eight-gap and 13,636 sixteen-gap factors. All 15,601 factors are distinct at length 36. Across **all 40,328 ordinary phases**, $292.379\le\min L_{ij}<292.380$. At the minimum, 19 low bits first exceed the real upper band. This single-word search stops at the first hit of its proper target and is additional to the seven exhaustive mask populations.

The large replay checks that all raw phase numerators are distinct modulo $2^{64}$ and, separately, modulo $3^{40}$. Thus every removed product in $L_{ij}$ is at most $2^{63}3^{39}$. Let $\delta$ be the smallest ordinary gap between sorted numerators. The global minimum after stripping is at most $\delta$. Discarding a point whose nearest neighbor is farther away than $\delta\,2^{63}3^{39}$ therefore preserves the exact minimum. This leaves 2,226 points for the mixed residue-class calculation. [Single-word replay](../../scripts/wave2_2d.py)

These examples refute a universal spacing-versus-span violation over non-root positive rational words. All displayed minima still lie below the published computational verification of positive starts below $2^{71}$. Their significance is the failure of the proposed spacing certificate. None approaches an integer disproof that evades the published search. [Track 2A's height and span bounds](2a-cycle-rigidity.md) · [Bařina's verification result](https://link.springer.com/article/10.1007/s11227-025-07337-0)

## 2B · Which symbolic escape candidates survive?

Let $P_w(h)$ count the distinct length-$h$ factors of the infinite word $w$, and $\theta=\log 2/\log 3$. On an injective natural orbit, the first $P_w(h)+1$ starting positions give two equal length-$h$ windows with different states. By parity bijection the states agree modulo $2^h$, and their real distance is at least $2^h$. Since $2(T(x)+1)\le3(x+1)$, this yields

$$
P_w(h)\ \ge\ \frac{h\log 2-\log(n+1)}{\log(3/2)}.
$$

**Lean checks the finite inequality underlying this count.** If $3^P(n+1)\le 2^{P+h}$, all states from times 0 through $P$ fit below $2^h$. On distinct states their length-$h$ windows are distinct. In particular $h\ge5(n+1)$ forces **$h+2$ distinct windows** starting by time $h+1$ on an injective orbit. For irrational mechanical codes, varying the intercept partitions the circle at at most $h+1$ thresholds $-j\alpha\bmod1$, $0\le j\le h$, with half-open endpoints. Their irrational frequency precludes eventual periodicity. More generally every Sturmian word has complexity $h+1$ and is aperiodic. Thus **no Sturmian itinerary has a natural lift**, including at slopes above $\theta$. This is a paper corollary of the Lean finite theorem. The coefficient in the general bound is $1/\log_2(3/2)=1.70951\ldots$. [Finite window theorems](../../Collatz/Wave2/DisproofAndMetaBarriers.lean) · [Parity bijection](../../Collatz/Wave1/AdelicSpectral.lean)

There is a sharper paper bound for a putative injective positive orbit with $p=\limsup_m o_m/m$. Distinctness bounds the product of the odd additive corrections by $\exp((1+\log m)/3)$. For each $\varepsilon>0$, the maximum height through time $P$ is consequently at most a constant times $P^{1/3}(3^{p+\varepsilon}/2)^P$, using $p\ge\theta$. Apply the same collision argument and take $\varepsilon\downarrow0$. For $p>\theta$ it gives $\liminf_h P_w(h)/h\ge1/\log_2(3^p/2)$, which is $17.6548\ldots$ at $p=2/3$. At $p=\theta$ it forces $P_w(h)/h\to\infty$. [Wave 1 telescoping argument](../wave1/1b-adelic-spectral.md)

### Explicit aperiodic, bounded-power words

**A genuinely cube-free binary word cannot belong to $E_\theta$.** In fact it suffices to forbid just `111` and `110110110`. Parse the complete tokens preceding successive zeros as $A=110$ or $B\in\{10,0\}$. There can be at most two consecutive $A$'s. The score $8\,\#1-5\,\mathrm{length}$ adds 1 for $A$ and at most $-2$ for $B$. Every completed group through a $B$ therefore scores at most zero. The remaining at most two $A$'s and two trailing ones score at most eight. Thus every avoiding word of length $h$ has at most $5h/8+1$ ones. Lean checks this finite implication in `two_cube_density_bound`. The boundary constant is attained by `11011011`. Since $3^5=243<256=2^8$, $5/8<\theta$. At least one of the two specified cubes must occur arbitrarily late on every threshold itinerary.

A quantitative paper consequence counts disjoint occurrences. Cut a prefix at the leftmost forbidden cube, remove it, and repeat on the remaining suffix. With $r$ cubes this splits the rest into at most $r+1$ avoiding pieces. Each removed cube scores at most nine. Consequently $8o_h-5h\le17r+8$. Even at the critical density the lower limiting number of disjoint occurrences per bit is at least $(8\theta-5)/17>0.00279$. This forces *short* repetitions. It supplies no arbitrarily high power of a single root.

All three tile constructions below have density exactly $2/3>\theta$ because every tile has the same length and weight within its construction. Their marker lets one recover the Thue–Morse labels $t_i=\operatorname{popcount}(i)\bmod2$. The Thue–Morse word is cube-free, so none of the encodings is eventually periodic. [Overlap-free Thue–Morse sequences](https://dmtcs.episciences.org/articles/400)

1. **A fourth-power-free word that still fails to lift.** Encode 0 and 1 respectively by `001101110111` and `001110111011`. Both have eight ones and no run longer than three. The marker `00` occurs only at tile boundaries. A fourth power of period $p\ge4$ contains an entire marker and a copy shifted by $p$, so $12\mid p$. After rounding up to a tile boundary, three complete copies remain. Decoding gives a Thue–Morse cube. The four ordered tile pairs exhaust periods $p\le3$ and contain no such fourth power.
2. **A lift-minimizing fifth-power-free word.** Use length-27 tiles with a leading `000`, followed by seven runs of one to four ones separated by single zeros, with 18 ones total. Discard a tile $x$ if $x\texttt{00}$ contains a fifth power of period at most five. Label by parity of the first ones-run. The two permitted alphabets have 1,071 and 1,018 tiles. At each prescribed Thue–Morse label, choose the tile giving the *least* representative at the next boundary. A fifth power of period at least six contains a whole marker and a shifted marker, forcing $27\mid p$ and a decoded cube. For $p\le5$, a fifth power containing a whole marker likewise forces a shifted marker. Without one it lies inside a tested $x\texttt{00}$. For either code a marker of length $s$ inside a power of length $N$ can be shifted left or right within that power when $N-s\ge2p-1$.
3. **A fifth-power-free word with exponential factor complexity.** Split each of the preceding two alphabets by parity of tile index. Prescribe this extra bit by concatenating every finite binary word in length/lexicographic order, then minimize the next lift among that half-alphabet. Each tile reveals its extra bit, so $P_w(27h)\ge2^h$ for every $h$. This explicit word survives both the fixed-root repetition test and the low-factor-complexity test above. Whether this particular word has an ordinary lift remains unresolved here.

The first code shows why bounding exponents is insufficient to evade *every application* of a block estimate. Thue–Morse begins $011$. Applying $0\mapsto01,1\mapsto10$ repeatedly gives aligned prefix tiles $UVV$, where $U,V$ each comprise $d=2^j$ tiles. Put $P=4096,\ Q=6561,\ c=40724/(Q-P)$. The individual tile offsets are 40,724 and 34,532. Composition gives $C(V)\le c(Q^d-P^d)$, and if $z$ is the integer after $U$, then $z+c\le(Q/P)^d(n+c)$. With $\Delta=Q^d-P^d$, two copies of $V$ require $P^{2d}\mid\Delta z+C(V)$ by conjugating the affine map by $\Delta x+C(V)$ and using $\gcd(P,Q)=1$. Its positive right-hand side yields

$$
n+c\ \ge\ \frac{P^{3d}}{Q^d(Q^d-P^d)}\ >\ (P^3/Q^2)^d.
$$

Since $P^3/Q^2>1596$, this rules out every fixed natural start and gives an exponential lower bound for $r_{36d}$ along the displayed depths. The roots vary and the argument needs only two copies. Repeated label blocks need not give repeated **tiles** in the two greedy encodings, so the same calculation does not settle them.

### Exact dyadic lifts through 2,000 bits

The one-bit update maintains $x=T^m(r_m)$ and $g=3^{o_m}$. If the next requested parity differs from $x\bmod2$, add $2^m$ to $r_m$ and $g$ to $x$ before taking the next shortcut. Otherwise keep $r_m$. For a greedy tile whose least residue is $a\bmod2^{27}$, the required extension digit is $[(a-x)g^{-1}]_{2^{27}}$. The code computes every depth and prints exact hex integers at four checkpoints. It independently checks the affine inverse $[-N\,3^{-o_m}]_{2^m}$ and replays each checkpoint from the reported integer. [Lift implementation](../../scripts/wave2_2d.py)

| Infinite itinerary | $m=200$ | $m=500$ | $m=1,000$ | $m=2,000$ | Longest run of unchanged lifts through 2,000 |
|---|---:|---:|---:|---:|---:|
| Fixed 12-bit Thue–Morse code | 200 / 82 | 497 / 213 | 1000 / 453 | 2000 / 979 | 13 |
| Greedy 27-bit code | 200 / 72 | 499 / 165 | 1000 / 327 | 2000 / 651 | 17 |
| Greedy with all binary decorations | 199 / 70 | 499 / 177 | 1000 / 349 | 1986 / 688 | 17 |
| Mechanical, slope $\sqrt{41}/10$ | 200 / 97 | 500 / 250 | 1000 / 503 | 1999 / 1004 | 10 |

Entries are **bit length of the least lift / cumulative number of jumps**. For example, the fixed code's exact 200-bit lift is `0x8a5cf88db942af209e3f641456062110b01e3190006236b16c`. At complete tile boundaries between depths 200 and 2,000, the greedy bit deficit $m-\operatorname{bitlength}(r_m)$ has minimum/median/maximum $8/10/17$, against $0/1/8$ for the fixed code. Greedy selection buys substantial constant factors at those boundaries. At every jump $r_{m+1}\ge2^m$ by definition. Any unbounded tower therefore has full bit length at infinitely many depths. The finite samples establish neither an asymptotic jump frequency nor infinitely many jumps for either greedy code.

### The short-interval moment, with all times checked at finite height

For **every $1\le H\le65{,}536$ and every $m\ge0$**, the maximum of $R_m(H)=2^m\sum_{n=1}^H 2^{o_m(n)}/(H3^m)$ is attained at $H=83,m=45$, with sum $\sum_{n=1}^{83}2^{o_{45}(n)}=42{,}060{,}480{,}512$. Its exact value is

$$
\frac{1479871596569275068841984}{245207954643719196987369}
=6.03516961233778\ldots
$$

The scan compares every height prefix by integer cross-multiplication. Every tested seed is in $\{1,2\}$ by time 213, after which $R_{m+2}(H)=8R_m(H)/9$. Thus times 0 through 214 suffice. At $H=27,97,1024$ the peaks occur at $m=45,42,46$, respectively. At $H=65{,}536$ the maximum is exactly 1. For the hypothesis $\sum_{n\le H}2^{o_m(n)}\le C H^A(3/2)^m$, the peak forces $C\,83^{A-1}\ge6.0351696\ldots$. The general hypothesis allows both constants to vary. The independent 2B scan finds the same peak through $H=131{,}072$. [Wave 2B moment scan](2b-escape-obstruction.md) [Exact hypothesis and stopping-time implications](../wave1/1b-adelic-spectral.md)

Across the same seeds and all times, the largest $2^{o_m}/(3/2)^m$ is $2^{149}/3^{87}$ at seed 60,975, with $(m,o_m)=(87,62)$. The largest $3^{o_m}/2^m$ is $3^{50}/2^{67}$ at the same seed. These are exponentiated odd excesses over the moment and escape thresholds, respectively.

| Seed | First below start | First hit of 1 | Moment-weight peak $(m,o_m)$ | Slope peak $(m,o_m)$ |
|---|---:|---:|---:|---:|
| 27 | 59 | 70 | (45,33) | (45,33) |
| 837,799 | 105 | 329 | (172,113) | (32,27) |
| $2^{512}-3$ | 2 | 4,454 | (661,598) | (512,510) |
| $2^{512}-1$ | 1,994 | 4,454 | (512,512) | (512,512) |
| $2^{512}+1$ | 2 | 2,216 | (1,1) | (1,1) |

There is an exact comparison at arbitrarily large heights. For $m=h$, the seed $2^h-1$ contributes the individual ratio $(4/3)^h$. Yet $R_h(2^h-1)=2^h(3^h-1)/((2^h-1)3^h)$ tends to one. The parity bijection gives total mass $3^h$ on $1,\ldots,2^h$, and deleting the final all-even start subtracts exactly one. Thus a record individual weight can coexist with an almost average moment at the height containing it.

The program also tests 703, 6,171, 77,031, and all four perturbations $-3,-1,+1,+3$ at exponents $16,32,64,128,256,512$. Each listed start hits 1. The moment result has unrestricted time and a finite height cutoff.

## 2C · Arbitrarily many expanding stages and a bounded-clock join obstruction

For a list $K_1,\ldots,K_r$, `stageWord` appends $1^{K_i}0$ for **each** stage, including the last. The final even symbol certifies the exact length of the last run. Dropping that symbol gives the alternative prefix convention. A zero-length stage is a single even step.

- **Exact CRT realization.** `word_in_odd_progression` gives an $n>B$ realizing any parity word $w$ in any specified class $c\bmod M$ for $M$ coprime to 2. `arbitrary_stage_climb` specializes it to $M\mid n$ and the listed stages. The proof takes the canonical dyadic representative from `ParityBijection` and lifts it by a multiple of $2^{|w|}$ to impose the other congruence. Ternary divisibility applies to the starting value. If $3\mid x$ and $x$ is odd then $2T(x)=3x+1\equiv1\bmod3$, so divisibility by 3 cannot persist through that update.
- **Growth at the resets.** `expanding_stages` proves that if all $K_i\ge2$, every prefix stays at least as high as the initial state, and $8^rT^{|w|}(n)\ge9^r n$. For $110$, the endpoint is $(9n+5)/8$. Additional initial odds only raise the start of that last $110$. The restriction on lengths matters. A stage $10$ sends $n$ to $(3n+1)/4$, which drops for $n>1$.
- **Smaller seeds cannot meet these prefixes on a bounded reverse clock.** `multistage_no_bounded_join` fixes any $B,N$ and any list of extra runs of lengths $\ge2$. Write $w=1^B(1^{K_1}0)\cdots(1^{K_r}0)$. It produces $n>N$ with **$3^{|w|}\mid n$** that reads $w$, and proves $T^s(m)=T^t(n),\ s\le B,\ t\le|w|\Rightarrow n\le m$. The initial actual run merges the first $B$ odds with the next run. For $t\le B$ use Wave 1's mixed barrier. At time $B$, the all-odd path from $n$ strictly exceeds every $T^s(m)$ with $m<n,\ s\le B$. Every subsequent stage stays above that height. The forward clock can therefore cross any prescribed number of valuation resets.

For example, the least positive simultaneous solution of the word $1^6 0 1^3 0 1^2 0$ and $3^{14}\mid n$ is 69,750,036,927. Its three reset endpoints are 397,248,257,191, 670,356,434,011 and 754,150,988,263. Taking $B=4$ in the class-wide theorem `multistage_join_bound` excludes every smaller seed with reverse clock at most four throughout those 14 forward steps.

These statements defeat a universal numerical descent requirement by the $r$-th reset and a join procedure with the stated bound on the smaller seed's clock. A procedure with an input-dependent, unbounded reverse clock or a different decreasing rank can still succeed. In the other direction, 2C also constructs starts with fixed $v_2(n+1)=3$ requiring unbounded join horizons across that stratum. In particular 2C's `adaptive_join_before_drop` targets specific mixed-barrier inputs that join a smaller seed while their forward orbit is still above its initial height. Such a join is compatible with every theorem here. [Wave 2D theorems](../../Collatz/Wave2/DisproofAndMetaBarriers.lean) · [Wave 2C adaptive family](../../Collatz/Wave2/AdaptiveDescent.lean)

## Simultaneous local agreement with an integer

`nearTwoGhost`, `nearTwoGhost_limit`, and `nearTwoGhost_leastPeriod` certify the family $0(10)^t$. The phase *before* its marked starting phase has word $0(01)^t$ and value

$$
\frac{4(4^t-3^t)}{2\cdot4^t-3^t}
=2-\frac{2\cdot3^t}{2\cdot4^t-3^t}.
$$

The marked $0(10)^t$ phase is half that value. For $t\ge1$ the displayed denominator is reduced, the least period is $2t+1$, and the $t$ odds are isolated. The distance from 2 is less than $1/H$ when $H\ge1,\ t\ge3H+1$.

`simultaneousGhostNearOne` takes $q=2\cdot4^{2j}-3^{2j}$, $p=q-12^j$. It proves $0<p<q$, coprimality, real approximation and cyclic trace $(10)^j0(10)^j$. The stronger `ghostNearOne_allModuli` covers **every additional modulus $M>1$ coprime to 6**. For every real precision parameter $H\in\mathbb N$ and lower bound $B$ it supplies $a>0,\ j>B,\ 0<p<q$ with

$$
\gcd(q,12^jM)=1,\qquad 12^jM\mid q-p,\qquad H(q-p)<q
$$

and a genuine periodic trace $(10)^{j+1}0^a(10)^j$. Explicitly choose $a,b>0$ with $2^a\equiv3^b\equiv1\bmod M$, $j=ab(3H+B+1)$, $c=2^a,\ F=4^j,\ G=3^j$. Then $q=4cF^2-3G^2,\ q-p=4(c-1)FG$. The single cyclic zero run of length $a+1$ forces primitivity, so the latter word has $2j+1$ circuits in least period $4j+2+a$. For this general family that last counting argument is on paper. The theorem allows an unreduced fraction with unit denominator at all specified places. Reducing it preserves the agreements.

Taking $j$ large enough for the 2- and 3-parts and packing all other prime powers into $M$ defeats any fixed collection of local congruence tests coupled to real approximation at the marked integer 1. The $M=1$ case is already covered by the preceding family. The more general Wave 1 theorem about an **arbitrary** real interval, independently prescribed binary prefix and arbitrary auxiliary residues remains a paper theorem. [Lean ghost declarations](../../Collatz/Wave2/DisproofAndMetaBarriers.lean) · [General Wave 1 paper theorem](../wave1/1d-adversarial-barriers.md)

## Wave 3 elimination filter

| Candidate mechanism | What it must now establish |
|---|---|
| Universal cycle exclusion by factor complexity and span | Supply an integer-specific obstruction in the regime of the $(15601,24727)$ witness. Maximizing the product of binary and ternary spacings over cuts still leaves every pair far enough apart. A residual-denominator theorem forcing $d>1$ for all remaining primitive, non-root contracting words with at least one odd update would suffice for the cycle half. |
| A divergence witness from high odd density | Exhibit one positive ordinary lift of an infinite code. Bounded runs and bounded exponents are compatible with real expansion. Sturmian complexity precludes such a lift, and the fixed tile code fails by varying-root squares. The decorated greedy code leaves a concrete open lift test beyond both filters. Its reduced affine fixed-point heights would also have to evade Track 2B’s small-height test. |
| A moment proof | Establish a single pair $C,A$ for all heights and times, including the measured peak. The fixed-height computation gives a necessary constraint on $C,A$. The missing bound is uniform as $H$ grows. |
| Adaptive descent, joining or rewriting | Produce a strictly smaller seed or a well-founded rank with the necessary input-dependent clocks on every residual class. Finitely many observed resets, a favorable sign-control comparison, or termination of a proper rewrite subsystem leave the full termination obligation open. |
| A disproof of the frozen target | Produce one non-root **integral** positive cycle, or one fixed positive input that provably escapes every finite bound. The surviving rational cycles, finite prefix lifts and long returning integer climbs furnish neither witness. |

## Reproduction and trust

From the repository root, run

~~~sh
lake env lean Collatz/Wave2/DisproofAndMetaBarriers.lean
python3 -B scripts/wave2_2d.py all
~~~

The module imports three Wave 1 modules. Lean 4.36.0 checked all **13 public theorems** with an individual `#print axioms` for each. The command exited 0 with no warnings, proof placeholders or custom axioms. The union of printed axioms was `propext`, `Classical.choice`, and `Quot.sound`. The Python entry points `cycles` and `escape` reproduce the finite searches independently. The combined Python run exited 0. The factor-count asymptotics, combinatorics of the infinite tile codes and variable-square calculation are paper deductions. The denominator minima, finite lift records, and moment maximum are exact computational results. The frozen statement retained SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.
