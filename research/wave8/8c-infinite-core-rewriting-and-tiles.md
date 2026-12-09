# Wave 8C · Arithmetic guards, sharp key gaps and the nine-tile search

A computable odd-core guard strictly extends the terminating eleven-label relation at fixed allowance. Its accepted cores have unbounded excess over the Wave 7C hitting-time budget. In the linked-tile grammar, two increasing keys can be 64 apart, but three must span at least 3,072. Both bounds are attained. The two modular joins used in Wave 7C have different no-omission arguments and different page partitions. [Lean proofs](../../Collatz/Wave8/InfiniteCoreRewritingAndTiles.lean) · [Search and independent controls](../../scripts/wave8_8c.py)

## Rewriting beyond fixed fuel

Let `core(n)` discard the factors of two from a positive integer, and put $S(c)=\operatorname{core}(T(c))$ for an odd core $c$. The recognizer accepts at 487 or 731. At every other core it recurses precisely when $S(c)<c$, continuing at $S(c)$. Otherwise it rejects. The strict inequality makes the test total. Evaluating the guard needs odd-core arithmetic and comparisons. The two anchors have fixed shortcut certificates of lengths 90 and 89.

For each accepted core $c$ and every $a\ge0$, `Guarded h` enables every legal `L0` conversion whose source decodes to $2^a c$. It also includes every old `Extended h` edge. The termination proof accounts for arbitrary scheduling. An accepted input reaches a certified anchor by induction on the core. From any word whose value reaches one in $k$ shortcuts, every full rewrite is accessible by induction on $k$ and then on conversion weight. An arithmetic step consumes a shortcut and a conversion preserves value while decreasing weight. At a source where the new guard fails, the old well-founded relation handles every permitted edge. This proves termination without requiring a decrease in decoded value at each intermediate word. [Guard and accessibility proofs](../../Collatz/Wave8/InfiniteCoreRewritingAndTiles.lean)

The tower starts with $c_0=487$. For residues 1, 4, 7 modulo 9 choose $e=8,6,4$, respectively, and set
$$
c_{j+1}=(2^e c_j-1)/3.
$$
The first cores are 487, 41,557, 886,549 and 18,913,045. Each new core is odd and congruent to one modulo three. Its next odd core is its predecessor. It costs $e$ shortcuts to return there, while the binary logarithm increases by at most $e-1$. Thus for every $h\le 80+j$ and every $a$, the old timed test misses $2^a c_j$ and the new guard accepts it. The inequality $c_j\ge j+487$ excludes coverage by a finite core set. By `residual_ray_iff`, the arithmetic guard rejects a ray precisely when the strict-descent rule from $c$ reaches a nonanchor $z$ with $z\le S(z)$. Existing permissions can still cover particular spellings on a rejected ray. [Tower and residual-ray theorems](../../Collatz/Wave8/InfiniteCoreRewritingAndTiles.lean)

For the entire eleven-label relation at allowance 80, a blocked spelling exists at value $2^a c$ **if and only if** all four tests hold. The odd core $c$ is nonzero modulo three, $3c+1$ is not a power of two, the old timed test misses $c$, and the new tree rejects $c$. The criterion applies at every exponent. Its converse constructs a mixed spelling that avoids the earlier word-prefix guard. The tower has newly enabled firings outside every old permission, while $491\cdot2^a$ still has a blocked firing for every $a$. [Exact residual classification](../../Collatz/Wave8/InfiniteCoreRewritingAndTiles.lean)

The proposed class $c\equiv1\pmod4$ illustrates why a single local drop does not settle every return. For $c=4m+1>1$, two shortcuts reach $3m+1<c$. But the trajectory $9,14,7,11,17$ returns to the marked odd-core class at 17. The intervening cores are 7, 7 and 11. There is also a return in the actual word system. The L0 source `0fft` decodes to 25. After its firing, ten rewrites with other labels reach `0tft`, an L0 source decoding to 29. In between, the shortcut value fell to 19. A value-induction argument needs control of the subsequent return or a descent tree that actually certifies the smaller input. Termination for the unrestricted union with every such congruence-class firing remains open.

## How much the parity grammar forces

Write $B=2^{27}$, $M=3^{18}$ and $K_i=x_i\bmod B^k$ for a complete block of $k>0$ tiles. The low residue $K_i\bmod B$ is a legal first-tile source. The Lean certificate lists 2,089 distinct residues in increasing order and replays their 27 parity decisions against the original grammar in 66 batches. The parity bijection and Wave 7C’s exact alphabet cardinality make this list exhaustive. A second check on overlapping triples gives the two distances. The equality witnesses satisfy the affine equations, five-trit congruences and common sharp windows. [Grammar reconstruction and gap proofs](../../Collatz/Wave8/InfiniteCoreRewritingAndTiles.lean) · [Wave 7C alphabet census](../../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean)

| Increasing keys | Sharp span | Legal start | One-tile keys |
|---|---:|---:|---|
| Two | 64 | 10162307634815800 | 11264824, 11264888 |
| Three | 3,072 | 839612899587239859428920 | 96181816, 96183000, 96184888 |

The bounds apply across adjacent periods as well as within one period. On a strictly increasing prefix with $t$ transitions they give
$$
K_t-K_0\ \ge\ 3072\lfloor t/2\rfloor+64(t\bmod2).
$$
Sharpness here is established for $t=1,2$. At block length three the relaxed center-40 orbit has keys 40, 168 and 552. Its first two transitions span only 512. On the genuine eight-tile witness the first seven-block gap is 916801114241699476503346538072604345792. The least denominator for error budget $2^{188}$ is still **427921445957404409** (59 bits). The local spread bound does not settle a positive asymptotic height exponent. [Sharp examples and denominator check](../../Collatz/Wave8/InfiniteCoreRewritingAndTiles.lean)

## Why the joins retain every small survivor

**Eight additive terms.** For the offsets $c_i$ of a genuine survivor, use the representatives
$$
A_i=(-c_i B^i M^{-i-1})\bmod B^9,\qquad 0\le i<8.
$$
The affine equations telescope to $\sum_i A_i\equiv n\pmod{B^8}$. Put $T=2^s$, $W=2^{h-s}$ and $C=2^{64}$, with $TC\mid B^8$. After division by $T$, the eight discarded remainders can produce a carry from zero through seven. Therefore the truncated sum has a representative $z\in[-7,W)$ for every $0<n<2^h$. If $l,r$ are the two four-term limb sums, write their low parts modulo $W$. Their sum lies in $[0,2W-2]$, so for $W\ge7$ and $WN\mid C$, the right page can only be $-p-2,-p-1,-p\pmod N$, where $p=\lfloor l/W\rfloor\bmod N$. At $h=147$ the chop is 143, $W=16$, and this join uses 22 middle page bits by default. The nine unexamined high bits of the eight-tile period can produce extra candidates. Exact reconstruction applies the exclusive cutoff. [Circular window and wraparound theorems](../../Collatz/Wave8/InfiniteCoreRewritingAndTiles.lean)

**Six projected terms.** The published 4,096-page scan uses six terms modulo $B^8$. Write their sum as $n+B^6q$. The seventh source is $-M^6q\pmod{B^2}$. Its first four parity decisions force residue 8 modulo 16, which gives $q\equiv8\pmod{16}$. Subtract $8B^6$ from the first term and negate the three right terms, always taking representatives modulo $B^8$. The right page is determined by adding those three separately truncated terms at bit 110, reducing modulo $2^{56}$, and dividing by $2^{44}$. This formula has no height parameter.

Set $H=2^{h-110}$. The two signed triples give an inclusive middle-key difference window $[-3,H+3]$. With $h\le148$, rounding each triple's upper limbs against the same right-page anchor recovers $q\bmod B^2$ after restoring the marker shift. The proof includes the unsigned 64-bit wrap before the ten-bit shift, the carry in the four-bit hash projection, and the next source modulo $B$ after one affine step. Thus the survivor's own tuple passes the arithmetic filters. Theorems about these filters do not certify execution of every Python page, allocation, loop or hash-table operation. [Projected-join proof](../../Collatz/Wave8/InfiniteCoreRewritingAndTiles.lean) · [Original two kernels](../../scripts/wave7_7c.py)

## Search below the exclusive bound of $2^{147}$

| Projected six-term pages | Scope | Eight-tile starts | Nine-tile starts below $2^{147}$ |
|---|---|---:|---:|
| $[0,228)$ | Wave 7C ran at $2^{148}$, which includes the present cutoff | 69,042 at the larger cutoff | 1, on page 223 |
| $[228,292)$ | New four-worker run at $2^{147}$ | 9,670 | 0 |
| $[292,4096)$ | Open | — | — |

The new run completed 64 pages in 893.9 seconds of page-search time on the shared machine. The budget was 875 seconds with the last four-page batch run to completion. Together the runs cover **292 of 4,096** pages at this height. Page numbers partition modular sums, so their order gives no ordering of candidate integers.

The smallest known nine-tile start is still **122387416304408561016079870997849678733174072**. The Wave 7C kernel certificate gives its depth-nine survival, failure at depth ten, and first ordinary hit of one at 1,783. Its other witness, on page 211, exceeds this cutoff. The prior exhaustive search below $2^{134}$ and the sharp first-residue floor give the current global interval
$$
2^{134}+17208\ \le\ \min\{n>0:\mathrm{Survives}(n,9)\}\ \le\ 122387416304408561016079870997849678733174072.
$$
The lower endpoint uses the earlier computational exhaustion. Global minimality of the upper endpoint is open. [Wave 7C census and witnesses](../wave7/7c-nonmonotone-rewriting-and-nine-tiles.md)

The exact new interval can be reproduced without a wall-clock cutoff.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B scripts/wave8_8c.py scan --first-page 228 --pages 64 --jobs 4 --seconds 0
OPENBLAS_NUM_THREADS=1 python3 -B scripts/wave8_8c.py audit
```

The audit compares the projected and unprojected six-term joins against direct base-$B$ digit lifting on the two witness subalphabets. At height $2^{147}$ the page-223 subalphabet contributes its known witness, and the page-211 subalphabet contributes no eight-tile start. The comparisons include pages 0 and 4095. On a separate synthetic alphabet, direct enumeration of all $6^8=1,679,616$ tuples and the actual four-list kernel at chop 143 recover exactly two positive matches, at 1 and $2^{147}-1$. The control also tests zero, $2^{147}$, and wraparound at the end of the period. [Reproducible controls](../../scripts/wave8_8c.py)

## Proof audit

**LEAN_CHECKED_EXACT_STATEMENT.** With Lean and Mathlib v4.36.0, `lake env lean Collatz/Wave8/InfiniteCoreRewritingAndTiles.lean` exited 0 with zero warnings. All 26 public theorems have end-of-file dependency reports. Together they use only `propext`, `Classical.choice` and `Quot.sound`. The file contains zero proof placeholders, custom axioms or native decision tactics. An independent check compared all 2,089 listed residues with the Python grammar generator and recovered both minimum gaps, including the wrap to the next period. [Verified Lean file](../../Collatz/Wave8/InfiniteCoreRewritingAndTiles.lean)

The arithmetic claims concern the actual positive rewrite relation and the original `Survives` predicate. The page counts come from the Python execution. The frozen ordinary-iteration conjecture remains open. Its SHA-256 is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [Frozen statement](../../Collatz/Statement.lean)

## Wave 9 priorities

1. Start from the residual 491 ray and its first odd-core increase. Seek a symbolic return certificate allowing that increase, then test it against the genuine 25-to-29 marked return and prove well-foundedness under arbitrary scheduling.
2. Compute the attainable three-key spans for overlapping blocks at $k=2$ and $k=3$. Certify the smallest ones in the grammar and compare their resulting denominator bounds with the seven-block witness.
3. Resume the six-term projected scan at page 292. Cover $[292,4096)$ with disjoint intervals and replay every new minimum. A kernel claim of global minimality also requires a checked certificate for exhaustive traversal and reconstruction of all pages.
