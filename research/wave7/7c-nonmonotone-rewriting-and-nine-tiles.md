# Wave 7C · Adaptive return ranks and nine linked tiles

The eleven-label terminating fragment now permits every `L0` firing at every spelling of `7 · 2^a`. One computable rank drops on that entire family and on all three positive control pairs. At allowance 80 there is an explicit excluded firing at each value `487 · 2^a`. Allowance 83 captures it. [Lean theorems](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

For increasing block keys there is an exact answer to the one-sided small-denominator question. At modulus $P$ and error budget $P/2$, the least denominator among the first $t+1$ keys is $\lceil P/(2(K_t-K_0))\rceil$. On an actual eight-tile path it takes 59 bits. A growing lower bound for *every* integer survivor would already imply that each positive integer eventually exits the tile grammar. Conversely, explicit legal periodic words rule out every universal lower bound $x_0\ge c\,2^{\gamma J}$ with $c>0$ and $\gamma\ge27$. Whether any $0<\gamma<27$ works remains open. [Block-spacing proofs](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

The smallest nine-tile start found is **122387416304408561016079870997849678733174072** (147 bits). Its first ordinary hit of one is step **1,783**. The exhaustive run below $2^{134}$ found **4,816,291** seven-tile starts, **69** eight-tile starts and **zero** nine-tile starts. Every positive-depth start has residue at least 17,208 modulo $2^{27}$. Since $2^{27}\mid 2^{134}$, the global depth-nine minimum lies in $[2^{134}+17208,\;122387416304408561016079870997849678733174072]$. The upper endpoint is about $0.343\cdot 2^{148}$. The $2^{148}$ search covered 228 of 4,096 pages and found two nine-tile starts. [Witnesses and raw-time certificates](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean) · [Search](../../scripts/wave7_7c.py)

## Rewriting

In printed order the implicit leading value is one, `0` multiplies by three, `f` doubles and `t` doubles and adds one. Thus `0t` and `tt` both encode seven. The Wave 6C witness is the firing $0t f^a\to tt f^a$. In particular, `0tt` evaluates to 15 and $0 f^a$ evaluates to $3\cdot2^a$. More generally, fix the ordered list of radices after the leading `0`, with product $P$. The possible suffixes realize every integer in $[3P,4P)$ exactly once, by successive Euclidean division. This characterizes all the mixed spellings of $7\cdot2^a$ on which the leading conversion can fire. [Earlier witness and digit convention](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

At a word $w$ of positive value $n$, allow $L_h(n)=h+\lfloor\log_2 n\rfloor$ shortcut steps. If the first visit to one occurs at $d<L_h(n)$, assign the pair $(d,\mathrm{conversionWeight}(w))$ in lexicographic order. Every other word receives a common top element. The strict fuel endpoint matters. At $n>1$ we have $n\le2T(n)$, so the budget after a step is at least the previous budget minus one. A captured arithmetic edge therefore decreases the first coordinate by one. A conversion at a captured value strictly decreases the second. At a saturated source any target is weakly below it. This proves global weak decrease for every positive rewrite and strict decrease from a captured firing to every subsequent return. The guard can be evaluated in finite time on any input. [Rank and return proofs](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

The new relation takes the union of Wave 6C's `Combined` with `L0` at captured sources. Induct on the well-founded rank, then on the old well-founded relation for equal-rank steps. This retains every old permission and all eleven labels under arbitrary scheduling. For every positive $m$, adding $a$ binary zeros preserves capture status and adds exactly $a$ to a captured time. The explicit seven firing changes $(11+a,4+a)$ to $(11+a,2+a)$, a drop of two even at arbitrarily large $a$. At allowance 80, `0ttffttt` followed by $a$ copies of `f` supplies a genuinely uncovered `L0` edge. The odd core 487 takes 90 shortcuts and has budget 88. Both endpoints tie at the top. At allowance 83 the time is $90+a$ and the budget is $91+a$. The exclusion depends on spelling. At the same value 487 the word `0f0001` is already covered by the old `0f0` guard, as is every binary-zero extension of that spelling. [Strict extension and next residual family](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

The primary-coordinate drops for $27\to890$, $27\to107$, and $515\to2051$ are 22, 6, and 52. In chronological order the seven signed odd-command changes on the canonical 17-loop are $+7,-1,+56,-1,-55,+45,-47$. Three rises obstruct a globally weak orientation of that signed loop by this rank. Of 7,421 positive edges from mixed words of length at most five, 7,420 drop strictly and one ties. Of 73 consecutive marked-source pairs on the seven test orbits, 68 drop strictly. Python also checks both dyadic families at all 257 exponents from 0 through 256. The Lean quantifier on those families covers every natural exponent. [Experiment](../../scripts/wave7_7c.py)

## What increasing block keys force

Put $B=2^{27}$, $M=3^{18}$, and $P=B^k$. The normalized source key is $K_i=x_i\bmod P$ for a complete $k$-tile block. A certificate has $a<b\le t$, $1\le q\le Q$, $0\le d\le D$, and $qK_b+d\equiv qK_a\pmod P$. For increasing keys put $\Delta=K_t-K_0$. The quantity $q(K_b-K_a)+d$ is a positive multiple of $P$, so $Q\Delta+D\ge P$ is necessary. When $Q\Delta\le P$ and $Q>0$, this condition is also sufficient. The endpoints work with $q=Q$ and $d=P-Q\Delta$. [First-period criterion](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

For $D=P/2$ the exact condition for any positive $t$ is $Q\Delta\ge P/2$, including when the denominator budget extends beyond the first period. Choose $q=\lceil P/(2\Delta)\rceil$. Then $P/2\le q\Delta\le P$ and $d=P-q\Delta$ works. Since $\Delta\ge t$, the order-only deadline is $\lceil P/(2Q)\rceil$ if that many complete blocks fit. The integer keys $K_i=i$ attain it in the abstract ordering problem. A conventional two-sided approximation can choose the other sign and need not cross a positive period. The sign in this certificate forces the crossing. [Sharp threshold and deadline](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

The minimum eight-tile witness from Wave 6C gives a check inside the actual alphabet. For $k=7$ its two keys are 485977965229965824089369059987345297272 and 1402779079471665300592715598059949643064. With $D=2^{188}$, the least possible denominator is **427921445957404409**. A small bound uniform in block length cannot be inferred from key ordering or from success of the earlier five-block denominator-four certificate. [Kernel equivalence for every denominator budget](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

The seven runs of lengths one through four provide a base-four encoding. Kernel checks over 64 disjoint intervals of 256 encodings give exactly 2,089 words after the original grammar tests. The same intervals show every positive-depth source residue is at least 17,208. Lean verifies full one-tile survival at 17,208, so this first-tile minimum is sharp. For the full alphabet of size $A=2089$, the first $A^k+1$ complete blocks contain two identical ordered $k$-tuples, provided they fit. Their keys coincide, so $q=1,d=0$ by position $b\le A^k$. The corresponding height inequality is $B^{b+k}<M^b(x_0+59)$. Substituting the worst-case deadline gives $(B/M)^{A^k}B^k$, which decays for large $k$. A genuinely early certificate with bounded $b$, $k=J-b$, $d\le B^k/2$ and $q\le C2^{\beta J}$ would yield $x_0+59\ge c2^{(27-\beta)J}$, for a constant $c>0$ depending on the uniform bounds. [Alphabet pigeonhole and height](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

The affine and window constraints alone admit a sharp counterexample to a growing floor. Take $y_0=40$ and $y_{i+1}=64\lfloor My_i/(64B)\rfloor+104$. Each center is 40 modulo 64. Each offset $By_{i+1}-My_i$ lies in $(40B,104B]$, inside the sharp offset extrema. At every finite depth the dyadic divisibility, five-trit congruences, and common sharp real windows hold. For $J=2t+1$ and $k=t+1$, all keys at positions $0,\ldots,t$ strictly increase. The grammar rejects the very first center. This distinguishes an obstruction to the geometric argument from a counterexample on legal paths. [Relaxed construction and key order](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

For the genuine alphabet let $g_*(J)$ be the least positive survivor capped at $J$, using $J$ if there are no survivors. It is nondecreasing and is a universal lower bound. The assertion $g_*(J)\to\infty$ is **equivalent** to every positive integer failing at some finite depth. In the reverse direction, take a maximum of the exit depths for the finite set of starts up to any fixed height. A start surviving every depth would give an unbounded positive shortcut orbit, since $Bx_{i+1}=Mx_i+c_i$ and $M>B$. Positivity gives the exponent $\gamma=0$ with $c=1$. A positive exponent would in particular prove this exit property. [Height-floor equivalence](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

### The endpoint exponent

A legal representative exists strictly below $2^{27J}$ for every positive $J$. More strongly, for every $\varepsilon>0$ and every depth cutoff there is a larger or equal depth with a positive survivor $n<\varepsilon B^J$. Thus even $\gamma=27$ fails for every fixed positive coefficient. The remaining interval for a positive universal lower exponent is $0<\gamma<27$. The construction provides arbitrarily small fractions of the period along a subsequence, which suffices to exclude the endpoint exponent. [Periodic construction](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

Here is how to choose the words. If $C$ is the composed offset for $k$ tiles, maintain $30M^k=C+y$ with $24B^k\le y\le45B^k$. For the next tile of offset $c$, replace $y$ by $My-cB^k$. Four legal offsets cover the entire allowed interval at each step. Their source residues are 108074872, 80046040, 14575448 and 80521672. Append one final tile of offset 14836183480. For the resulting word of length $l=k+1$ and offset $C'$, put $D=M^l-B^l$. Direct substitution gives $C'=30D+e$ with $0<e\le 20000000000 B^k$. Since $D\ge M^k$, the fractional excess $e/D$ tends to zero. [Interval cover and integer invariants](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

Repeat this word to depth $J$, taking sufficiently large multiples of $l$ for which $B^J\equiv1\pmod D$. Such multiples exist by coprimality and Euler's theorem. The parity bijection supplies the positive representative $n<B^J$ and the affine equations supply the sharp windows. The repeated block identity implies $B^J\mid Dn+C'$. Write $Dn+C'=qB^J$. Once $C'<B^J$, we have $0<q\le D$ and $q\equiv e\pmod D$, hence $q\le e$. Consequently $n/B^J\le e/D$. [Repeated-block lift](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

## Nine-tile search and finite census

### Two forward witnesses below $2^{148}$

The projected six-term join found the 147-bit start on page 223 and a 148-bit start on page 211. In each column below, bit zero is the first decision of its 27-step tile. Each start has a full sequence of 243 shortcut decisions.

| Tile | Source mod $B$, page 223 | Offset, page 223 | Parity mask, page 223 | Parity mask, page 211 |
|---:|---:|---:|---:|---:|
| 1 | 22603064 | 5969144584 | `0x7abddb8` | `0x7b75de8` |
| 2 | 57741688 | 5772741832 | `0x775dd78` | `0x77b5bd8` |
| 3 | 129795144 | 7144570744 | `0x5bbdee8` | `0x6f6eeb8` |
| 4 | 95411272 | 8902240120 | `0x7bb76e8` | `0x76af7b8` |
| 5 | 94400888 | 5019708616 | `0x577bd78` | `0x76bb7b8` |
| 6 | 98931416 | 6441715816 | `0x5ddedd8` | `0x776eb78` |
| 7 | 42995576 | 4838170312 | `0x75d7778` | `0x775db78` |
| 8 | 133943160 | 5048295112 | `0x7abb778` | `0x7babd78` |
| 9 | 45248376 | 4935859912 | `0x6dbd778` | `0x7b6ed78` |

| Page | Start | Center after nine tiles | First ordinary hit of one |
|---:|---:|---:|---:|
| 223 | 122387416304408561016079870997849678733174072 | 1702515540463449983448622895614077018699666015302 | 1,783 |
| 211 | 178664574236373362359414574646457102393622344 | 2485379815610621956290159089540826153023680952546 | 1,463 |

For either row, write $r=M/B$, $L=4147566280/(M-B)$ and $H=14836183480/(M-B)$. At each center $x_i$ the sharp real window is $[(x_i+L)/r^i,(x_i+H)/r^i]$. The intervals are nested, so $(x_9+L)/r^9$ belongs to all ten, from $i=0$ through $9$. The two terminal centers are respectively 6 and 2 modulo 8. A tenth tile requires its source to be divisible by 8, so both fail. The statement `near_nine_witnesses` records the bit lengths, survival in the original predicate, parity masks, terminal centers and tenth-tile failure. The statement `near_nine_first_hits` gives the ordinary times and excludes every earlier hit. [Witness and hitting-time statements](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

### A 152-bit predecessor and its conditional minimum

A separate nine-tile witness, **3112461555069875607170242380886278503616468184** (152 bits), came from a backward extension. Fix the seventh tile of an eight-tile search at source residue 17208. Moving its known term to the left of the six-term join lets the quotient predict both remaining tiles. For each eight-tile start $y$, an immediate predecessor must have $c\equiv By\pmod M$ and $x=(By-c)/M$. The 2,089 offsets are distinct modulo $M$. The search verifies the lookup and replays the resulting start. Page 1392 at height $2^{156}$ found $y=8984143865547117865823710035171257490376236872$, whose predecessor uses $c=5851444840$. The fixed tile appears eighth in the resulting nine-tile path. [Fixed-tile search and predecessor lookup](../../scripts/wave7_7c.py)

The following masks encode all 243 shortcut decisions of this predecessor. One common real parameter lies in all ten sharp windows, including the terminal window. The endpoint is 43297050682249115945320304746923968163126611771345, an odd number. The next tile requires an even first decision. The ordinary trajectory first reaches one at step 1,568. [Parity, windows, failed tenth tile, and first hitting time](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

| Tile | Source mod $B$ | Offset | Parity mask |
|---:|---:|---:|---:|
| 1 | 30397656 | 5851444840 | `0x5edbbd8` |
| 2 | 7085896 | 6777687160 | `0x6ddbde8` |
| 3 | 96279496 | 8344488952 | `0x6deef68` |
| 4 | 73021240 | 6089574664 | `0x6f75bb8` |
| 5 | 31552584 | 7807766392 | `0x75eeee8` |
| 6 | 29840088 | 7765035112 | `0x7bbadd8` |
| 7 | 7016824 | 5549788360 | `0x76bdd78` |
| 8 | 17208 | 5097266440 | `0x57bd7b8` |
| 9 | 93458296 | 4610498248 | `0x6bb7778` |

This path also gives an attained minimum under a single block-congruence hypothesis. For the two consecutive six-block keys at 0 and 1 take $q=995$ and $d=3682650398755625454539014851577986797760327344$. Retaining $x_0$ in the displacement bound gives
$$
 B B^6+qB x_0\le qM(x_0+59)+dB.
$$
The resulting arithmetic lower bound is the 152-bit start minus 67. Each of those 67 smaller integers fails the first tile grammar. Hence every positive survivor through at least seven tiles satisfying this same congruence starts at or above the 152-bit start. This predecessor attains the conditional floor at depths seven, eight and nine. At larger depths the same conditional inequality holds, while this witness has exited. [Adjacent displacement, congruence and attained minimum](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

### Search coverage and the depth-eight census

The four-list join uses $A_i=(-c_i B^i M^{-i-1})\bmod B^9$ for the first eight tiles. Write $\sum A_i=qB^8+x$ with $0\le x<B^8$. Substitution into the affine identity yields $x_8\equiv-M^8q\pmod B$, enough for the ninth lookup. Each admissible word selects one dyadic residue. The program groups the eight contributions into four pairs. For an exclusive height cutoff $2^h$, chop the terms at bit $s=\min(152,h-4)$ and retain the next 64 bits. The eight discarded fractional parts sum to less than eight. Thus every true match has a circular truncated sum in $[-7,2^{h-s})$. The interval may include extra candidates when $s+64<216$. The arbitrary-precision reconstruction of $q,x$ checks the cutoff and exact lookup. [Search code](../../scripts/wave7_7c.py)

Pages partition the middle bits of the left four-term sum. For left page $p$, only the right pages $-p-2,-p-1,-p$ can qualify, with indices taken modulo the page count. The candidate pair IDs reconstruct the eight original digits. Every accepted nine-tile start is independently run forward through the grammar, parity bits, affine equations, ternary congruences and nested rational windows. An independent base-$B$ digit lifting exhausts three restricted-alphabet instances. A synthetic $6^8$-tuple control exercises circular carries and both exclusive cutoff boundaries. [Checks and implementation](../../scripts/wave7_7c.py)

| Exclusive cutoff | Search coverage | Seven | Eight | Nine |
|---|---|---:|---:|---:|
| $2^{134}$ | All 4,096 six-term pages | 4,816,291 | 69 | 0 |
| $2^{141}$ | Six-term pages $[0,8)$ of 4,096 | 1,204,794 | 19 | 0 |
| $2^{148}$ | Projected six-term pages $[0,228)$ of 4,096 | — | 69,042 | 2 |
| $2^{164}$ | Four-list pages $[0,48)$ of $2^{22}$ | — | 920,318 | 18 |

At $2^{148}$, projected pages $[0,164)$ contained 49,423 eight-tile starts and zero forward nines. Pages $[164,228)$ added 19,619 eight-tile starts and the two forward nines above. The independent, unprojected full-alphabet join found 19,286,389 seven-tile starts and 305 eight-tile starts on page 211, and 19,275,949 seven-tile starts and 326 eight-tile starts on page 223. Both eight-tile counts and the unique nine-tile witness on each page agree between the two joins. A page index selects middle bits of a modular sum, so a page interval does not give a lower cutoff on the starts in the remaining pages.

The fixed-seventh run with source residue 17208 and cutoff $2^{156}$ exhausted pages $[512,2048)$ of its 4,096 pages. It produced 56,687 eight-tile starts, no forward nine and one nine by prepending. The $2^{159}$ run on pages $[0,512)$ of the same fixed-tile search produced 150,842 eight-tile starts, four forward nines and one by prepending. Prefix closure carries the exhaustive $2^{134}$ lower cutoff to every depth $J\ge9$.

The partial scans use different page partitions and overlap in their numerical ranges. In the $2^{164}$ scan, eleven of the eight-tile starts were below $2^{148}$ and all eleven failed the ninth tile. The density scale $2^{144}$ motivates the search interval. Only the first row exhausts its interval in this wave. [Page algorithms](../../scripts/wave7_7c.py)

The resulting finite-depth lower bounds for the unrestricted alphabet are $17{,}208$ at depths one through seven, $485977965229965824089369059987345297272$ at depth eight, and $2^{134}+17{,}208$ at every depth at least nine. The first bound follows in Lean from the one-tile residue floor and is sharp at depth one. The second is the attained global depth-eight minimum by the exhaustive join. The third combines the exhaustive depth-nine cutoff with the Lean residue floor. These give finite increases in the height bound. Divergence with depth remains open.

The sixteen rows from the earlier exhaustive search are embedded in `eightRows`. Lean checks that their initial values are distinct, positive and below $2^{132}$, that every row satisfies the original sharp-window predicate at depth eight, fails at depth nine, and records the exact first ordinary hitting time. Those times range from 1,302 to 1,747. Full-interval exhaustion requires the join's no-omission argument. [Finite census theorem](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

There is also an exact, kernel-checked census over a union of residue classes. For each listed row take its low 124 bits. For every $n<2^{132}$ in those classes, $n$ survives eight tiles **if and only if** it occurs in the table. Each class has 256 possible lifts. The first 124 shortcut decisions determine an affine formula for the center at that time. The checker tests later markers and grammar only as needed. Full-interval minimality still uses the computational exhaustion. [Census on classes](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

## Reproduction

Run the commands at repository root. The page joins use the existing NumPy/Numba environment.

```sh
lake env lean Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean
python3 -B scripts/wave7_7c.py rewriting
py=python3
python3 -B scripts/wave7_7c.py replay --seed 122387416304408561016079870997849678733174072
python3 -B scripts/wave7_7c.py replay --seed 178664574236373362359414574646457102393622344
python3 -B scripts/wave7_7c.py replay --seed 3112461555069875607170242380886278503616468184
"$py" -B scripts/wave7_7c.py audit
"$py" -B scripts/wave7_7c.py fixed --tile 0 --bits 156 --first-page 1392 --pages 1
"$py" -B scripts/wave7_7c.py projected --projection 20 --bits 148 --first-page 0 --pages 228 --jobs 5 --prepend
"$py" -B scripts/wave7_7c.py frontier --bits 148 --first-page 211 --pages 1
"$py" -B scripts/wave7_7c.py frontier --bits 148 --first-page 223 --pages 1
"$py" -B scripts/wave7_7c.py frontier --bits 134 --first-page 0 --pages 4096 --jobs 5
"$py" -B scripts/wave7_7c.py frontier --bits 141 --first-page 0 --pages 8 --jobs 2
"$py" -B scripts/wave7_7c.py hunt --bits 164 --page-bits 22 --first-page 0 --pages 48 --jobs 2
```

The full Lean command above exited successfully with zero warnings. The 39 public theorems each have an EOF dependency audit. Across all 39, Lean reports only `propext`, `Classical.choice`, and `Quot.sound`. The Python audit independently recovered both target-zone witnesses on their original pages using their nine-symbol subalphabets, as well as the 152-bit predecessor. [Lean source](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean) · [Replay and audit](../../scripts/wave7_7c.py)

The frozen target quantifies over every positive start under ordinary iteration. The rewriting results, path bounds, and individual hitting times leave that statement open. Its source SHA-256 is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [Frozen statement](../../Collatz/Statement.lean)

## Wave 8 priorities

1. Classify the odd cores whose first-hit excess $d(n)-\lfloor\log_2 n\rfloor$ exceeds a chosen allowance. Seek a new guard that covers whole residual families without first computing their exact time to one. Test on the 487 ray and on larger missed cores at allowance 83.
2. Exploit the actual parity grammar to force key spread before the factor $(B/M)^b$ cancels the period crossing. Require a proposed bound to distinguish the relaxed center-40 example and to pass the 59-bit denominator test on the genuine eight-tile path.
3. Exhaust projected pages $[228,4096)$ below $2^{147}$. The first 228 pages already cover this cutoff, and the 147-bit witness lies inside it. The least positive nine-tile start across all pages would settle global minimality. Formalize the no-omission argument for page partitioning and validate the independent joins before promoting the computational minimum to a Lean theorem.
