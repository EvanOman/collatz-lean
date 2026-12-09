# Wave 6C · Stateful rewriting and linked-tile height

**The finite-state obstruction holds at every state cardinality.** The positive 27-to-890 trace defeats any most-significant-first digit machine whose **observable score** is extensive on reachable binary reads. A separate, computable rank weakly orients the entire positive system, strictly separates all three test pairs, and increases on three signed odd edges. Its strict region can be enlarged with a computational horizon. Every finite horizon still ties some unit-valued `L0` firings. [Lean proofs](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

**The global least positive eight-tile start is 485977965229965824089369059987345297272** (129 bits, exhaustive computation). Lean checks all eight tiles, failure of tile nine, and the first ordinary hit of one at step 1,310. Of the 1,202,986 seven-tile starts below $2^{132}$, 16 reach depth eight and zero reach depth nine. [Kernel witness](../../Collatz/Wave6/StatefulRewritingAndTiles.lean) · [Exact search](../../scripts/wave6_6c.py)

The frozen conjecture asks whether every positive natural number reaches one under ordinary iteration. The certificates here concern specific terminating fragments, obstructions to classes of certificates, height bounds on specified tile paths, and an individual ordinary orbit. The unrestricted conjecture remains open. [Frozen statement](../../Collatz/Statement.lean)

## 1. The machine boundary

In printed order the suffixes after the implicit leading one are `tftt` for 27 and `tfttttftf` for 890. Start at the complete word for 27 and read five more binary digits. In Lean a low-order extension is a list cons. Extensiveness makes the final observable at least the initial one. The 130-step positive derivation in the opposite score direction contains all eleven tags. Antisymmetry forces equality on every edge, hence at least one actual tied instance per tag. The trace is the same for every machine. No transition merger, finite-state bound, or order-preservation of the individual update functions enters this argument. [Wave 5D trace and tied-instance theorem](../../Collatz/Wave5/Wave5RedTeam.lean) · [Observable theorem and Wave 5C machine specialization](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

Any globally weak score strict on an entire tag must violate the inequality from 27 to the five-digit extension. Allowing a transition to inspect the score still leaves the obstruction in force whenever each binary read increases or preserves the reported score. An arbitrary terminal readout changes the expressivity of the model. A single state can accumulate a one-to-one base-six encoding with the extensive updates $a\mapsto 6a+d$ and leading sentinel 1. The theorem `arbitrary_terminal_readout` factors **every** function on mixed words through this accumulator and a decoder. Its claim is expressivity. The decoder acquires the mathematical burden of orienting the rules. [Proof of injectivity and factorization](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

## 2. Strictly larger terminating fragments

Keep every non-`L0` step and the Wave 5C permission at multiples of three. One new permission applies at every spelling of
$$
 n=2^a m,\qquad m\text{ odd},\qquad 3m+1=2\cdot2^b .
$$
The shortcut orbit hits one at time $a+1+b$. A double induction on the remaining certified arithmetic time and the conversion weight proves full mixed-rewrite accessibility from each such source. Elsewhere the old restricted relation supplies induction. This argument covers arbitrary schedules, including conversions interleaved with arithmetic. The concrete new `L0` step on printed `01` has value 10. Unbounded **odd** sources in residue one modulo three start at 85 and satisfy $x_{j+1}=64x_j+21$ by extending the printed mixed word with `ftftft`. They obey $3x_j+1=2^{8+6j}$. [Cone, well-foundedness, and strict-inclusion witnesses](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

A second permission depends only on the mixed spelling. Restore `L0` whenever the printed word starts with **`0f0`**, followed by any mixed-digit suffix. The deletion score uses a table at the most significant three digits and then applies the Wave 4 multiplier and adjacent-digit cost. There are $1+5+25+125=156$ initial entries. A finite check handles conversions near the leading boundary. Beyond that boundary the difference between the new and old scores is multiplied by the same power of two on both sides of a swap. Once three common outer digits have been appended, strictness propagates through arbitrary further context. The resulting natural score strictly orients all ten unmarked rules and every marked occurrence in this word class. [Prefix score and context proof](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

The union of the multiples, arithmetic cone, and word guard is well-founded. On unit values outside the cone, the prefix score strictly decreases until the path enters a fully accessible cone source. A path ending at a multiple of three started at a multiple and lost conversion weight. These two inductions supply well-foundedness under unrestricted scheduling. At value 37, printed `0f0t` supplies an actual marked edge outside the earlier cone and multiples. More generally, at every value in $[18\cdot2^k,19\cdot2^k)$ at least one spelling admits the marked step by appending $k$ binary digits. The word guard applies to the displayed spellings. The arithmetic cone applies to every spelling. [Combined termination, interval theorem, and strict witness](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

The resulting residual obligation is exact. The conjecture is equivalent to every infinite labelled derivation eventually having all its `L0` firings inside one of these three guards. An infinite suffix obeying the guards would contradict combined well-foundedness. [Residual-firing equivalence](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

## 3. A sign-sensitive return rank and its limits

Let $d_h(n)$ be the shortcut time to the first visit to one, capped at $h$. Let $C(w)$ be the existing conversion weight. With a second cutoff $W$, use the following natural score on a mixed spelling $w$ of $n$.
$$
 R_{h,W}(w)=d_h(n)(W+1)+
 \begin{cases}\min(W,C(w))&d_h(n)<h,\\W&d_h(n)=h.\end{cases}
$$
At saturation every spelling has the same maximal score. An arithmetic step from the interior decreases the primary coordinate by one. A conversion preserves value and strictly lowers its unclipped conversion weight. These facts prove **global weak decrease on every positive local step**. If $d_h(n)<h$ and $C(w)\le W$, every available step is strict. The explicit choice $W=3\cdot 2^h$ suffices for the entire interior, since $C(w)+3\le3n$ and $n\le2^h$ there. In particular, a captured `L0` firing strictly pays for the entire path to any later return, regardless of the intervening local schedule. A unit `L0` step at value $7\cdot2^h$ ties for every $h,W$. Its source starts with printed `0t` and lies outside all three restoration guards. Thus this score resolves the sign and trajectory controls while leaving a specific infinite family of plateaus. [Global rank and plateau proofs](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

With $h=80$ and $W=255$ the three positive drops on the binary spellings are **1,534** for $27\to107$, **5,627** for $27\to890$, and **13,310** for $515\to2051$. The signed odd deltas on the canonical 45-command 17-loop, in order, are
$$
 (+1797,-251,+14342,-250,-14074,+11526,-12025).
$$
These are three distinct increasing edges on that loop. The prior universal margin for a given strict tag is a **net** increase. The prior minimum of three increasing edges for strict `f2` concerns the entire 164-word signed component. A uniform $4mn$ crossing-grid requirement also presupposes strictness on the designated crossing tag. [Exact rank controls](../../Collatz/Wave6/StatefulRewritingAndTiles.lean) · [Earlier margins and component analysis](../wave5/5c-carry-rewriting-and-height.md)

The search also tested 144 signed integer formulas combining $\lfloor256 T^d(n)/n\rfloor$ (stopped at one), the Wave 5C carry feature, a signed residue modulo nine, and conversion weight. It screened all 7,421 positive edges out of all 3,906 mixed words through length five, the three binary comparisons, the seven signed odd commands, and 73 consecutive unit-`L0` source pairs on seven positive orbits. Twenty-four formulas passed the endpoint comparisons and 22 of those had at least three signed increases. Among those 22, none weakly oriented the short-word sample or strictly oriented all sampled returns. The fewest positive failures was 786, including `f → ε`. For $W=255$ the first clock horizon passing the endpoint and signed tests was 65. Horizons 65, 80 and 160 strictly oriented 59, 65 and 73 of the 73 return pairs, respectively. The global weak claim comes from the theorem. The return counts describe the finite corpus. [Reproducible experiments](../../scripts/wave6_6c.py)

## 4. Height without a repeated tile block

Write $B=2^{27}$, $M=3^{18}$ and $r=M/B$. For the composed offset $C_a$ of a length-$k$ block starting at position $a$, let $K_a$ be the least nonnegative solution of $M^kK_a+C_a\equiv0\pmod{B^k}$. Coprimality and the affine block identity give $K_a=x_a\bmod B^k$. This is the normalized inhomogeneous translation. Its ordinary order can be tested even when every tile in the path differs. [Affine identity](../../Collatz/Wave5/CarryRewritingAndHeight.lean) · [Key identification](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

For $a<b$ with both blocks inside the segment, integer centers strictly increase. If $K_b\le K_a$, their quotients by $B^k$ must differ by at least one. Consequently
$$
 B^b(B^k+K_b)\le M^b(x_0+59).
$$
More generally, choose any increasing positions $p_0,\dots,p_t$ and let $D$ count the weak descents $K_{p_{i+1}}\le K_{p_i}$. Quotients never decrease and each such descent adds at least one. The resulting lower bound is $B^{p_t}(B^kD+K_{p_t})\le M^{p_t}(x_0+59)$. For example, the least Wave 5 seven-tile path has seven distinct offsets. At $k=4$, its keys at positions 1 and 2 are 291840913987555330930263163396920 and 209329252544247271973874514125624. Even that single inversion implies $x_0\ge64072557325704441934851158282658$. [Period-wrap proofs](../../Collatz/Wave6/StatefulRewritingAndTiles.lean) · [Seven-tile data](../wave5/5c-carry-rewriting-and-height.md)

A second test works in either key order. Suppose $q>0$, $d\ge0$, and $qK_b+d\equiv qK_a\pmod{B^k}$. Then $q(x_b-x_a)+d$ is a **positive** multiple of $B^k$, giving
$$
 B^k B^b \le q M^b(x_0+59)+d B^b .
$$
This is informative when a small $q,d$ can be established for a family of offsets. For example, the 129-bit eight-tile start 485977965229965824089369059987345297272 has increasing five-block keys at $a=1,b=3$. With $q=4$ and $d=2415853351509711620781544917942017226752$, they satisfy $4K_b+d=4K_a+B^5$. The kernel-derived lower bound $x_0\ge427650759096604329621590691409626867468$ applies to every segment satisfying this same congruence. All eight offsets in this example differ. A small ordinary difference between unnormalized affine offsets alone supplies no such certificate. [Inhomogeneous spacing and numerical threshold](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

Swapping two length-$k$ blocks gives two orders $AB$ and $BA$. For $k>0$, at least one positive realization incurs $x_0+59\ge (B^2/M)^k$, since one of the two orders has a weak key descent. For any finite dictionary of blocks, transposition pairs each strictly ascending ordered pair with a descending pair. At least half the ordered pairs have a weak descent, including ties. This argument uses no distribution assumption. [Swapped-block and pair-count theorems](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

A separate counting theorem addresses the population of small starts. For a parity alphabet $S$ and $t\le J$, at most $|S|^t$ aligned depth-$J$ representatives below $B^t$ can occur. Their initial numbers inject into the allowed depth-$t$ representatives simply by shortening the type of the same number. There are exactly $|S|^J$ aligned representatives in one depth-$J$ period by the parity-block bijection. Thus for the 2,089-tile alphabet at most a fraction $2089^{t-J}$ of paths have least residue below $B^t$. For $J=8,t=7$, at most one part in 2,089 lies below $2^{189}$. The `small_survivor_count` specialization includes every actual sharp-window survivor. The integer 2,089 is the computed grammar cardinality. The theorem uses the cardinality of the actual grammar predicate. A typical-height estimate of this form allows an exceptional small minimum. [Height counts](../../Collatz/Wave6/StatefulRewritingAndTiles.lean) · [Aligned parity bijection](../../Collatz/Wave4/RewritingAndTiles.lean)

The same real shadow lies in every pulled-back interval. Once a legal affine path is fixed, the terminal interval of width $(\mathrm{hi}-\mathrm{lo})r^{-J}$ is nested inside all earlier windows. Its variable is the real shadow $\alpha$. Treating its width as an additional probability penalty on the integer representative $x_0$ would count the real test twice. The unrestricted minimum-height growth with depth remains open. [Nested-window theorem](../../Collatz/Wave4/RewritingAndTiles.lean)

## 5. The first eight-tile start

The complete scan of $0<x<2^{132}$ found **1,202,986** seven-tile starts, **16** eight-tile starts and **zero** nine-tile starts. Pages $[0,704)$ contributed 207,237 / 4 at depths seven and eight, and pages $[704,4096)$ contributed 995,749 / 12. The least depth-eight start, **485977965229965824089369059987345297272**, lies strictly between $2^{128}$ and $2^{129}$. The exhaustive interval contains every smaller positive integer, establishing global minimality computationally. For scale, $(B/2089)^8=2^{127.7712\ldots}$ is a reciprocal density. Uniformly shifting the search interval would predict about 18.75 hits below this cutoff. The exhaustive calculation uses the actual unshifted residues. [Search and controls](../../scripts/wave6_6c.py)

Lean proves the **original** sharp-window predicate `Survives seed 8` for this integer. The proof checks each grammar word, exact affine equation, binary divisibility, and modulus 243. It uses the lower endpoint of the last real window as the common parameter for all nine centers. After 216 shortcut steps the endpoint is **2342060958274374821336223188880499808453261**. Its residue is 5 modulo 8, so its first shortcut bit already breaks the next tile. Lean also checks the next full grammar test and proves the ordinary first hit, $\mathrm{iter}(1310,x)=1$ with $\mathrm{iter}(j,x)\ne1$ for every $j<1310$. [Eight-tile witness, failed ninth tile, and ordinary first-hit proof](../../Collatz/Wave6/StatefulRewritingAndTiles.lean)

The chronological parity mask below puts the first decision in the least significant bit.

| Tile | Source mod $B$ | Offset | Parity mask |
|---:|---:|---:|---:|
| 1 | 4902776 | 5492432584 | `0x77ab778` |
| 2 | 16897336 | 6655146760 | `0x77aedb8` |
| 3 | 89097160 | 9323357176 | `0x7b77768` |
| 4 | 66172728 | 5792598280 | `0x7addbb8` |
| 5 | 94993112 | 7158603880 | `0x76ef5d8` |
| 6 | 49083464 | 8348340088 | `0x7b76ee8` |
| 7 | 86876888 | 6230128744 | `0x75bddd8` |
| 8 | 24080760 | 5740670152 | `0x7aebd78` |

For a path with offsets $c_i$, its starting cylinder has residue $\sum_i -c_i B^i M^{-i-1}$ modulo the corresponding dyadic period. The program joins **six** contributions but computes each of them modulo $B^8$. Write their unreduced sum as $F=qB^6+x$ with $0\le x<B^6$. Multiplying by $M^6$ and using the affine block equation yields $x_6\equiv-M^6q\pmod{B^2}$. This single quotient therefore supplies both the lookup at tile seven and enough bits to compute the lookup at tile eight. Each path to depth six has a unique representative below $B^6$, which is well above the search cutoff. Each legal binary parity word has its own dyadic source residue. [Exact join](../../scripts/wave6_6c.py)

All 2,089 source residues are 8 modulo 16. Thus a valid seventh source requires $q\equiv8\pmod{16}$. Subtract $8B^6$ from the left triple and negate the right triple. Modulo $16B^6=2^{166}$ the two resulting keys must differ by less than the starting-height cutoff $H$. Chopping each contribution at bit 110 gives 56-bit keys. The three omitted fractions on either side have sum in $[0,3)$, so a circular search with a three-unit allowance at either endpoint retains every true match. The right key assigns the triple to exactly one of 4,096 pages. Duplicated sorted pair tables and overlapping left intervals include the wraparound cases. [Page and subpage traversal](../../scripts/wave6_6c.py)

A second 64-bit limb starts at bit 152. For a genuine match its difference is within $3+H/2^{152}$ of $1024(q-8)$ modulo $2^{64}$. At the supported cutoffs $H\le2^{148}$ this is less than half the 1,024-unit spacing. Rounding recovers $q\bmod B^2$ after restoring the shift. The code filters on the seventh source and recomputes the full $F,x,x_6$ with Python integers before accepting a candidate. Every depth-eight hit receives a separate forward parity, affine, trit, and rational-window replay. Pair IDs fit in signed 32 bits. Triple IDs extend to $2089^3-1$ and use 64 bits. [Filters and exact replay](../../scripts/wave6_6c.py)

Three eight-symbol subalphabets were separately exhausted by lifting one base-$B$ digit at a time. At their respective cutoffs $2^{129},2^{134}$ and $2^{139}$, each had one seven-tile and one eight-tile start. All three sets of counts and witnesses matched the join. A 33-symbol control compared full-width near-pair keys on 47 pages, including the circle endpoints and a witness page. All 54 matches agreed, with no duplicates. The grammar was also independently regenerated by enumerating the seven run lengths in $\{1,2,3,4\}$, applying the sum and padded fifth-power tests, constructing the affine offset, and replaying the parity bits. This recovered the same 2,089 triples and both sharp offset extrema. [Reproducible join controls](../../scripts/wave6_6c.py) · [Tile grammar](../../Collatz/Wave5/CarryRewritingAndHeight.lean)

## Verification and evidence boundary

The pinned Lean and Mathlib versions are v4.36.0. The module has 35 public theorems and one EOF axiom inspection per theorem. The requested command emitted zero warnings, and the union of the printed dependencies is `propext`, `Classical.choice`, and `Quot.sound`. The kernel checks witness membership and first hitting time. The global minimum and population counts depend on the exhaustive Python/Numba join and its grammar enumeration. The frozen statement's SHA-256 is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [Lean module](../../Collatz/Wave6/StatefulRewritingAndTiles.lean) · [Frozen statement](../../Collatz/Statement.lean)

```sh
lake env lean Collatz/Wave6/StatefulRewritingAndTiles.lean
python3 -B scripts/wave6_6c.py rewriting
python3 -B scripts/wave6_6c.py replay --seed 485977965229965824089369059987345297272
py=python3
"$py" -B scripts/wave6_6c.py audit
"$py" -B scripts/wave6_6c.py tiles --bits 132 --first-page 0 --pages 4096 --jobs 5
```

## Wave 7 priorities

1. **Residual rewriting.** Search the remaining unit-valued `L0` returns outside the arithmetic cone and the `0f0` guard. Start with the observed ties at $7\cdot2^h$ when testing a replacement for the capped clock, then test the three positive endpoint drops and the signed-17 margins. For a new prefix certificate, require strict decrease through arbitrary mixed suffixes and a marked edge outside the combined fragment.
2. **Extremal height.** For the increasing-key paths that evade the wrap bound, seek a uniform bound on the first position and denominator of a certificate $qK_b+d\equiv qK_a\pmod{B^k}$ with small $d$. Compare the resulting lower bound with the exact least residue on the 16 eight-tile paths. An extremal result needs control of the exceptional paths left by the population estimate.
3. **Certified exhaustion and depth nine.** Make page membership, rounding, and no-omission checks replayable in Lean for the interval below the eight-tile minimum. Extend the quotient lookahead by one radix digit for a depth-nine search. Use the zero count below $2^{132}$ as a regression check and the reciprocal-density scale near $2^{144}$ to choose the first search interval.
