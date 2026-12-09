# Wave 9C · Bounded odd-core excursions and overlapping tile keys

The least positive nine-tile start is **9784510233627311926778239705155371738715352** (143 bits, page 1683). An exact four-limb scan exhausted all 4,096 pages below $2^{147}$ and found 14 nines among 615,168 starts with at least eight tiles. This is a computational global minimum. Lean replays the witnesses individually. The new terminating guard also reopens the 491 ray and the old 57,395,627 wall. At delay 34 the next blocked ray above 491 is 703, and the least nonempty terminal value is 937.

## Bounded return guards and terminal spellings

Write $S(c)=\operatorname{core}(T(c))$, where $T$ is one shortcut and the core removes factors of two. Starting at an entry core $c$, take the **first** of the next $D$ odd-core iterates strictly below $c$. Restart at that lower core. Failure to find a drop rejects the entry. The anchors are 1, 487, and 731. The last two have fixed certificates of 90 and 89 shortcuts. The entry core decreases at every restart, so at most $c$ restarts suffice. The recognizer uses no hitting-time queries.

`Bounded D h` retains the Wave 8C edges and permits tag 8 (`L0`) at every spelling whose decoded value has an accepted core. Lean proves termination for **every** $D,h$ and arbitrary scheduling of the eleven labels. An accepted value reaches one by composing the certified excursions. For any such value, the full rewrite relation is accessible by induction on the number of shortcuts to one and the conversion weight. At a rejected source the well-founded Wave 8C relation accounts for every permitted edge. The new arithmetic test includes the Wave 8C tree for $D\ge1$. [Guard and accessibility proofs](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean)

At allowance 80, delay 34 enables all $491\cdot2^a$ firings, including an edge absent from Wave 8C for **every** exponent. The successive record lows from 491 are 415, 125, 47, 23, 5, 1. They take 3, 9, 1, 34, 3, 1 odd updates. At every delay of at least three, the genuine word return from 25 to 29 permits both marked firings and its continuation reaches a word of value 11. The return from 19 passes through 29 before dropping to 11. Further descent from 11 makes the whole recognizer accept 25 and 29 at delay 3. Lean checks the minimum delays by monotonicity and the adjacent accepting and rejecting computations.

The **next blocked odd ray above 491 is 703** at $D=34,h=80$. Every exponent has a blocked firing there. No intermediate odd core has any blocked firing at any exponent. More generally, on an odd ray and at positive delay and allowance 80, a blocked spelling exists precisely when the core is prime to three, lies outside the power-of-two cone, misses the old timed test, and fails the bounded guard. [Ray classification and marked word path](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean)

**Terminal capture.** At any positive delay a terminal word is either empty (value 1) or entirely ternary with most-significant digit zero and all four numeric permissions failing. Before applying the permission tests, words of that shape with $k$ additional digits encode exactly $[3\cdot3^k,4\cdot3^k)$. From any exponent on a blocked ray at allowance 80, at least one of the **next five exponents** has an actual terminal spelling. The five-doubling bound follows from an explicit cover of $[1,3)$ by normalized ternary intervals. At $D=34,h=80$, **937** is the smallest value of any nonempty terminal. It reaches one in 173 ordinary steps. Its first odd update is 703, whose first lower core is 157 after 51 odd updates. Both 937 and 703 first pass the bounded guard at delay 51. Universal capture for the rejected values in those ternary intervals is equivalent to the frozen conjecture. [Terminal classification, recurrence and least terminal value](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean)

For the Wave 8D wall, $57{,}395{,}627=4\cdot3^{15}-1$. Its next cores are 86,093,441, 64,570,081, and 48,427,561. Its first local drop takes three odd updates, while the complete chain first accepts at delay 15. Delay 34 gives a successor at **every** spelling of the wall. The arithmetic guard on the incoming marked value 174,761 first accepts at delay 63. At that delay Lean verifies the original marked firing, its legal continuation to the former terminal spelling, and an outgoing edge. [Original wall](../wave8/8d-redteam.md) · [Reopened word path](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean)

## Consecutive overlapping block keys

Take $B=2^{27}$, $M=3^{18}$, and the canonical representatives $K_j=x_{i+j}\bmod B^k$. A run of $m$ strictly increasing keys at consecutive tile positions requires $k+m-1$ complete tiles. Its span is $K_{m-1}-K_0$. Wave 8C’s one-tile witnesses attain 64 for two keys and 3,072 for three. Applying its triple and pair inequalities gives 3,136 for four increasing keys. All four overlapping-block minima below exceed those inherited bounds.

| Tiles per block $k$ | Consecutive keys $m$ | Minimum span, exhaustive arithmetic | Attaining positive start, kernel replay |
|---:|---:|---:|---:|
| 2 | 3 | 3,089,345,792 | 220921936492389418242819463068376 |
| 2 | 4 | 45,652,898,960 | 13350287025512824429180710492508300289848 |
| 3 | 3 | 51,497,393,437,607,520 | 41429874423938790236714187472170364262360 |
| 3 | 4 | 719,730,057,125,727,344 | 2772683122371021821866378011280993390383134511832 |

For a tile of offset $c$, let $T_s(c)=-B^scM^{-s-1}\bmod B^k$, with missing end terms zero. The sum of the $k$ terms is the block key. A first-key difference is therefore a sum of $k+1$ contributions $T_{s-1}(c_s)-T_s(c_s)$ modulo $B^k$. The search sorts the first two contributions as pairs, joins the remaining ones in the circular interval $[1,S]$, and discards a wrap in the actual increasing keys. To extend a prefix, only the final term is unknown. Binary searches of its sorted representatives enumerate every extension strictly above the previous key and at most $K_0+S$. Using each displayed span as the inclusive ceiling gives exactly one minimizing tile tuple in each case. The independent untruncated search and the high-limb search with exact final tests agree. [Executable arithmetic](../../scripts/wave9_9c.py) · [Affine identity and equality witnesses](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean)

**Kernel lower bounds for two-tile blocks.** `sharp_two_tile_lower` proves both rows for $k=2$ on the entire grammar. Of the 4,363,921 ordered middle pairs, an exact bit mask retains 36,608 and a second mask retains 2,370. The certificate lists the surviving bit positions and the kernel checks that clearing them leaves zero. Only 70 distinct increasing three-key tuples span strictly less than 45,652,898,960. Exact predecessor, successor and extension checks give both minima. The bridge to actual paths uses the Wave 8C completeness proof for all 2,089 legal source residues. [Full-alphabet certificate](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean)

**Three-tile blocks.** The kernel proves universal floors of **45,652,898,960** for three keys and **143,523,849,504** for four, valid even when $k>3$. Write $d_1,d_2$ for successive increasing-key differences. The exact congruence is $B d_2+c_0\equiv M d_1+c_1\pmod{B^k}$. On a sufficiently short span it becomes equality. A circular boundary check excludes a short rise across a $B^2$ page. Projection would therefore produce one of the short two-tile triples, and all 70 violate the required equality. Applying the equality twice gives the four-key floor. Lean also proves each displayed sharp $k=3$ bound with the minimizing **first two offsets** fixed and all following letters free. This covers 9,116,230,969 continuations for three keys and 19,043,806,494,241 for four. A separate certificate fixes the interior offsets while allowing all 2,089 possibilities at each end. Every finite legal offset tuple is realized by a positive survivor below one block period. The two unrestricted sharp lower bounds for $k=3$ still depend on the external enumeration. [Longer-block transfer and equality witnesses](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean)

For a run starting at tile $i$, with $t=m-1$, the envelope gives
$$
B^{i+t}(K_0+S)\le M^{i+t}(n+59).
$$
The denominator comparison depends on the error budget. For Wave 7C's half-period budget the minimum feasible denominator is $\lceil B^k/(2(K_t-K_0))\rceil$. Thus the sharp minimum spans give **upper** bounds on that minimum denominator. In table order these are 2,915,569, 197,298, 23,475,476 and 1,679,694. A larger span lowers the required denominator for this budget. [Half-period characterization](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

| Known witness | $k$ | First tile $i$, zero-based | Actual three-key span | Start-height lower bound using the minimum span alone | Actual minimum denominator |
|---|---:|---:|---:|---:|---:|
| Seven tiles, 112 bits | 2 | 3 | 7,848,250,209,621,376 | 15,417,053 | 2 |
| Seven tiles, 112 bits | 3 | 1 | 1,748,539,969,378,299,435,785,248 | 2,141,248,844,042,759 | 1 |
| Nine tiles, 147 bits (page 223) | 2 | 1 | 7,697,957,566,466,768 | 128,454,173 | 2 |
| Nine tiles, 147 bits (page 223) | 2 | 4 | 13,639,033,669,262,848 | 5,341,037 | 1 |
| Nine tiles, 147 bits (page 223) | 3 | 3 | 685,621,762,198,331,014,362,768 | 256,993,262,338,920 | 2 |

The new 143-bit census minimum has no increasing triple for either block length. Python found no increasing four-key run of either length on any of the fourteen nine-tile starts. The 129-bit eight-tile witness has no strictly increasing triple for either block length. None of the three benchmark starts has an increasing four-key run for either length. Dropping $K_0$ in the displayed inequality keeps this comparison independent of the observed initial key. The strongest resulting floors in the table have 51 and 48 bits on the 112- and 147-bit starts. [Kernel benchmark census](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean)

## Exhaustion below $2^{147}$

A page is a bucket of the negated right triple of affine terms. Page numbers do not sort starts by size. Each legal six-tile prefix fixes one residue modulo $B^6=2^{162}$, which exceeds the height bound. The two sorted pair tables contain $2{,}089^2$ entries each. Adding the third letter on each side, with one duplicated period for circular lookup, enumerates the two triples. The right triple owns its page. For a right subinterval $[s,s+w)$ the conservative left interval is $[s-3,s+2w+3)$, where $w=2^{37}$ at the 147-bit cutoff. Wave 8C’s rounding proof supplies the three-unit margin and the endpoint congruence modulo $B^2$. Wave 9C proves these conditions already hold for eight tiles. [Projected join proof](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean)

The speedup uses the seventh source and the eighth source’s low four bits. A legal seventh source with offset $c$ is congruent to $(8B-c)M^{-1}$ modulo $16B$. In coordinates $y=x+1$, an odd shortcut maps $y$ to $3y/2$, and an even shortcut maps it to $(y+1)/2$. Inverting a tile splits its six internal zero positions into two groups of three. Their contributions give two tables of 64 entries. The resulting 4,096 combinations contain all 2,089 genuine extended residues. Lean checks a pair of indices and the next marker for every source residue and proves the low- and high-bucket congruences, including the carry. The C code tests the original alphabet after this filter. It reconstructs the start from six full 216-bit terms, checks the cutoff, and replays the affine steps with checked exact divisions. Four 64-bit limbs and unsigned 128-bit intermediates suffice. Truncations in lookup keys implement reductions in the specified cyclic groups. [Kernel factor cover](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean) · [C scanner](../../scripts/wave9_9c_scan.c)

The original Wave 8C Python code independently generated all eight-tile rows on pages $[220,232)$. The seeds and ninth-tile decisions matched exactly, including the known page-223 witness. The comparison covers 1,877 eight-tile starts and one nine. Its SHA-256 is `52c37760fc71eb53e35720f4f4b4854cde97b3ba3d38ecd0755e47cff169576c`. A C build with undefined-behavior instrumentation also reproduced these rows. The scanner’s 426,156-byte serialized input has SHA-256 `b2feb0fe8b7394d47308f5acd74f64554295553efde42461940b146a39c3ceaa`. A census digest hashes ASCII lines `page decimal_seed depth\n`, sorted by numeric page then seed. Depth is capped at nine. [Driver and serialization](../../scripts/wave9_9c.py) · [Original Python join](../../scripts/wave8_8c.py)

| Pages | Strict cutoff | At least eight tiles | At least nine tiles | Canonical SHA-256 |
|---|---:|---:|---:|---|
| `[0,228)` | $2^{148}$ | 69,042 | 2 | `b172a1473e635471ed488a4a9d7624da04736734fbe04dafc8971ad6aa7f724c` |
| `[0,228)` | $2^{147}$ | 34,270 | 1 | `e9de7ff234cef1f9b2b000187132dd918af39f4df3de5216a090e7852dca574a` |
| `[228,292)` | $2^{147}$ | 9,670 | 0 | `3ca13c50ab5305dab60028f5eea0c2f20e2d812118b913155c4188850744d754` |
| `[0,292)` | $2^{147}$ | 43,940 | 1 | `72ebd20c97bc525b2c6e11c09b5ed0254af3737ff1318ae6c33af36827e5614b` |
| `[292,4096)` | $2^{147}$ | 571,228 | 13 | `41f1d66ae54370f3a4431eabb1357b546a088443f44f02dd3ae7c45f06ed771b` |
| `[0,4096)` | $2^{147}$ | 615,168 | 14 | `2399e26026f14dc4325a0a189c82545d269c027e9e991aa48c502012284786fb` |

The final binary ran for 24 minutes with at most six scanner workers. GCC 13.3.0 compiled the C source with SHA-256 `f90eeac7664b0fe3cf13e90e465065cc9d8f0b925faa33c9a668c4c9a5426b30`. Each of the 4,096 pages has exactly one completion record. Python independently checked the assigned page, eight affine steps and ninth-tile decision for every emitted row. The historical 148-bit prefix also contains the out-of-range page-211 hit, which has a separate Python and Lean replay. At the older full-range cutoffs the same data recover 16 eights below $2^{132}$ and 69 below $2^{134}$, zero nines in both cases, and the published least eight-tile start. The original Python join also agrees on every seed at pages 0 and 4095, including the circular boundary.

**All fourteen nine-tile starts below the cutoff**, in increasing order. First passages use the ordinary Collatz clock, with the odd update and subsequent halving counted separately. Each flight theorem includes the nine chronological 27-bit parity masks, the exact ninth endpoint, rejection of the tenth tile, the first step strictly below $2^{71}$ with its landing value, and the first visit to one. The mask’s low bit is the earliest shortcut. [Lean flight certificates](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean) · [Python replay including all ten centers](../../scripts/wave9_9c.py)

| Page | Positive start | Bits | First step below $2^{71}$ | Landing value | First step to 1 |
|---:|---:|---:|---:|---:|---:|
| 1683 | `9784510233627311926778239705155371738715352` | 143 | 902 | 1770249074661699620774 | 1,314 |
| 412 | `10326950721108402675051021140270985215410552` | 143 | 959 | 1706416903278514264624 | 1,402 |
| 2985 | `11915745638250524825959017766071198696675128` | 144 | 990 | 1995810957785661035191 | 1,353 |
| 3779 | `24990008298117284582743555063449026380133592` | 145 | 1,056 | 1612746562762037019929 | 1,654 |
| 3279 | `41038033318193218727874019215667644985327576` | 145 | 940 | 2116700898324307766920 | 1,236 |
| 3128 | `45820489473843263925827366326665345529273416` | 146 | 1,003 | 1214151724261619937115 | 1,598 |
| 809 | `57260444844544825234397523549940788067800952` | 146 | 998 | 1348700231191041602513 | 1,451 |
| 2624 | `69071299952064653308017995129404166780981112` | 146 | 1,127 | 1932197084793362250982 | 1,503 |
| 4044 | `73752536952797828906147504249688191188342600` | 146 | 1,440 | 1771917144585340018079 | 1,888 |
| 3298 | `96528029974161418868705694051819289723443064` | 147 | 854 | 1344508373331095731396 | 1,382 |
| 450 | `104333103901476142568675468560342935615053640` | 147 | 1,045 | 1773354465225480541001 | 1,356 |
| 223 | `122387416304408561016079870997849678733174072` | 147 | 1,009 | 1824200330684953708558 | 1,783 |
| 1747 | `143901758921216009320558559851839178192854856` | 147 | 996 | 2259620767911090890867 | 1,566 |
| 3987 | `161718808047941098382992947217089674844362616` | 147 | 1,103 | 1255225393748664057988 | 1,636 |

All fourteen reject tile ten. The complete numerical census therefore also excludes every positive start with ten or more tiles below $2^{147}$. The global least nine is the minimum of these rows because every smaller positive integer lies inside the searched interval. The compiled exhaustion establishes completeness. The kernel verifies all listed flights and identifies the minimum of the displayed list.

**Partial kernel exhaustion.** For each of the page-1683 minimum and the page-223 witness, fixing its first 135 source bits leaves 4,096 positive lifts under the cutoff. A kernel check of all 2,089 legal sixth-source residues excludes the other 4,095 lifts in each case. There is also a certificate independent of the left triple. Fix the right offsets at tile positions 3 and 4 to 8,902,240,120 and 5,019,708,616. A 4,096-bit page mask then excludes 2,429 page buckets for those two offsets, across all left triples. On page 223 the same check forces the sixth offset to be 6,441,715,816. Covering all pairs of right offsets this way would require $2{,}089^2$ cases just for those positions. The complete page census still has an external computation in its trust base. [Cylinder and page-mask proofs](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean)

## Reproduction

The required Lean command completed in **156.73 seconds** with zero warnings. EOF audits cover all 59 public theorems. Every reported axiom set is a subset of `[propext, Classical.choice, Quot.sound]`. The frozen `Collatz/Statement.lean` retained SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [Lean module and audits](../../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean)

Run from the repository root. The scan and its original-Python comparison run under the NumPy-enabled interpreter already used for Wave 8C. The temporary directory holds the compiled helper and raw rows. Use `--keep-logs DIRECTORY` on a new scan to retain those rows for `summarize`.

```sh
lake env lean Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean
OPENBLAS_NUM_THREADS=1 python3 -B scripts/wave9_9c.py scan --jobs 4 --cross-check
OPENBLAS_NUM_THREADS=1 python3 -B scripts/wave9_9c.py overlaps
python3 -B scripts/wave9_9c.py replay --seed 9784510233627311926778239705155371738715352
```

## Wave 10 priorities

1. Close the full-alphabet three-tile-block lower bounds. The two exact minima and their attaining tuples give explicit targets for a sparse two-constraint join. A direct extension of the two-tile checker would create 4,363,921 middle rows before testing extensions.
2. Extend the right-bucket certificate from one fixed pair of offsets to a batch sharing a sorted circular interval. Check interval coverage and the rejected endpoint residues inside Lean. This would move more of the global-minimum computation into the kernel.
3. Test a family of arithmetic excursion certificates against the 703 ray and the smallest terminal walls. The exact minimum delay of 51 gives a regression test. The equivalence with terminal capture identifies what a proof for every rejected terminal would have to establish.
