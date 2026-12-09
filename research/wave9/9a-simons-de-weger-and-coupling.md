# Wave 9A — circuit counts, odd-step floors and four-circuit coupling

**Lean proves that every nontrivial positive cycle has at least 67 maximal circuits and at least 190,537 odd steps.** The odd-step bound holds at every circuit count. The unconditional circuit exclusion reaches 66. The 68- and 69-circuit theorems have larger raw convergence hypotheses, both verified independently in C. Four-circuit overlap gives bases 1.558383 and 1.543960, and the real and modular bounds rule out every positive four-quarter lift of the specified ghost family. [Lean module](../../Collatz/Wave9/SimonsDeWegerAndCoupling.lean)

## Circuit exclusions

For a nonempty closed path, let m count maximal odd runs followed by maximal even runs in the shortcut map, and let K count its odd steps. The trivial cycle has valley 1. Simons and de Weger excluded 1 ≤ m ≤ 68 in Theorem 3(b) of their 2005 paper. [Simons and de Weger, *Acta Arithmetica* 117 (2005)](https://www.impan.pl/shop/publication/transaction/download/product/82263)

**At most 65 circuits implies valley 1.** The seven-circuit certificate takes every odd start below 2³⁵ to an endpoint below 2⁸⁴ and charges at most 150 odd steps. It splits dyadic progressions when the next rise and fall differ between their members. A uniform rise and fall give an exact affine image. A previously certified shorter path can finish a branch. At length 65, the proof first raises K to 397,573,379. Accounting separately for the rise on the returning edge then puts every valley at or above 2³⁵, with at least 63 at 2³⁶ and 60 at 2⁴⁹. Their reciprocal sum is at most 2/2³⁵ + 3/2³⁶ + 60/2⁴⁹, below the next directed logarithmic gap. The resulting K ≥ 6,586,818,670 exceeds the budget of a path from a valley below 2⁴⁹. Rotation and the imported upper bound finish the contradiction. The four-circuit growth result below has a separate proof. [Exclusion and prefix](../../Collatz/Wave9/SimonsDeWegerAndCoupling.lean) · [Inherited circuit budgets](../wave8/8a-sixty-plus-circuits.md)

**The 66-circuit calculation is close.** The raw floor first raises K to 397,573,379. From below 2³⁴, the eight-circuit check charges at most 150 odd steps and returns below 2⁸⁴. Bounding the first 65 circuits and the final rise separately then puts every valley at or above 2³⁴. The bounds on the number of high valleys are as follows.

| Valley at least | 2³⁵ | 2³⁶ | 2³⁸ | 2⁴² | 2⁴⁹ |
|---|---:|---:|---:|---:|---:|
| Number among 66 | 65 | 64 | 63 | 62 | 61 |

The resulting reciprocal bound is **59,581/2⁴⁹**. It clears the gap 630,138,897 log 2 − 397,573,379 log 3 by about 6.37 × 10⁻¹⁵. Hence K ≥ 6,586,818,670. The three-circuit prefix from below 2⁴⁹ gives a budget of at most 5,804,788,234 for all 66 circuits, forcing every valley above the final threshold. The eight-circuit certificate covers 1,172 dyadic cells. The independent full-tree replay visits 1,839,683 nodes. [66-circuit proof](../../Collatz/Wave9/SimonsDeWegerAndCoupling.lean) · [Finite replay](../../scripts/wave9_9a.py)

The high-floor argument gives two conditional kernel statements. Convergence of every positive start below 2³⁷ suffices for m ≤ 68, and convergence below 2³⁸ suffices for m ≤ 69. With a valley floor F and circuit cap M, the three sufficient reciprocal comparisons are

$$
M/F\le 1.75\times10^{-9},\qquad
(M-55)/F+55/2^{49}\le 10^{-10},\qquad
(M-67)/F+2^{-39}+2^{-46}+65/2^{49}\le10^{-11}.
$$

Directed gaps raise K through 397,573,379, 6,586,818,670 and 72,057,431,991. At that point the available circuit budget contradicts a low valley. The raw hypotheses for both conditional statements passed the independent C replay. Extending the kernel raw theorem to either of those endpoints remains open in this module. [Threshold lemmas](../../Collatz/Wave9/SimonsDeWegerAndCoupling.lean) · [Arithmetic checks](../../scripts/wave9_9a.py)

## Four-circuit growth

Let H(x) = log₂(x+1). The effective four-circuit estimate is H(v) ≤ 1.558383⁴ H(x) + 64. The prime number theorem in Mathlib gives base 1.543960 with a uniform additive constant whose numerical value is unspecified. Both estimates are unconditional Lean results. The four-edge estimates improve the Wave 8A three-edge bases 1.563503 and 1.552056. [Wave 9A module](../../Collatz/Wave9/SimonsDeWegerAndCoupling.lean) · [T8 power bounds](../../Collatz/Theory/ChebyshevAndSharpPade.lean)

Write $d_i=(x_i+1)/2^{k_i}$ for the cofactor at a valley and $A_i=2^{f_i+k_{i+1}}$. The exact relation $A_i d_{i+1}=3^{k_i}d_i+2^{f_i}-1$ transports the initial cofactor through three successive interfaces. In the growth proof, apply T8 at the outgoing intermediate height. Of each adjacent pair, either its first edge has the early rate or its second edge has the late rate. Enumerating the eight choices for three interfaces bounds the product of four rates. A stronger path argument reads from the final edge. When it fails the late bound, the preceding edge pays the early rate. This controls an arbitrary path, including its incomplete initial block.

| T8 exponent | Early rate | Late rate | Four-edge base | Base for a full path |
|---|---:|---:|---:|---:|
| 14, effective | 1.52139458 | 1.54318000 | 1.558383 | 1.552854 |
| 9, PNT | 1.48823407 | 1.51996723 | 1.543960 | 1.535838 |

The effective full-path height envelope is 2(H(x)+16)·1.552854ᵐ. Multiplying it by m bounds the total number K of odd steps. The PNT envelope is 2(H(x)+2C)·1.535838ᵐ for a single C ≥ 0 working for every path. The numerical replay compares rational products by integer cross-multiplication. [Exact replay](../../scripts/wave9_9a.py)

## Which ghost lifts are integral?

**No four-quarter lift with all four lengths positive has an integral entry**, for any lengths or any of the 16 edit masks of the published K,S family. An actual rational fixed lap satisfies 1 < x < 8(K¹⁸+1). The upper bound has 14,368 bits. If x were an integer n, transporting the terminal powers of three around the four quarters would give 3¹⁰⁰⁰⁰ ∣ 9⁴(n−1), hence n ≡ 1 mod 3⁹⁹⁹². The first integer in that class strictly above one exceeds the real ceiling. This excludes even lifts whose aligned displacements vanish. It uses the denominators and the real location of the same fixed point. [Wave 9A proof](../../Collatz/Wave9/SimonsDeWegerAndCoupling.lean) · [Wave 8D ghost and signed controls](../wave8/8d-redteam.md)

For the published edited quarter, every finite prefix from its rational entry has nonintegral endpoint. At the three previously surviving interior cuts, the displacements have residues 273, 400 and 197 modulo 437. Each actual displacement exceeds 2⁷⁹⁰ and is nonintegral by reduction at 5. Symmetry-aligned displacements still vanish exactly. For lengths $q_i$ and edit bits $e_i$, the composition of the four quarters has a fixed residue modulo 5 exactly when $\sum_{i=1}^4 (1+3e_i-2^{q_i})\equiv0\pmod5$. Of 256 length tuples modulo four, 205 fail for each mask having 0, 1, 3 or 4 edits, and 204 fail for each two-edit mask. The surviving residue tuples pass only this local modulus test.

For four independent shifts in {0,1,2,3} of the displayed Wave 8A length families, rational enclosures retain both original real strips for 5/256 tuples at 19 and 1/256 at 23. The two enclosures can jointly accommodate odd representatives for 0/256 and 3/256 tuples respectively. The three latter length tuples are (25,1,12,72), (25,1,23,61) and (25,1,34,50). All three still fail the mod-23 obstruction. These are exact finite counts from the replay. Lean also proves all four phases lie in (1,2) once each length is sufficiently large, uniformly over edits. Thus the original positive displacement strips cannot persist under all independent lifts. [Family and strip replay](../../scripts/wave9_9a.py)

## Cyclic phase estimates

For each window of odd sources, remove the additive ones by rescaling the coordinates as in Wave 8A. Choose a smallest rescaled coordinate. Relative to that anchor, each reciprocal ratio is bounded by the dyadic representative of a power of 3. In a cycle of K odd sources, translate the window to every starting position. Each column of the resulting sum counts every source once, including when the window wraps more than once. This proves the uniform bound

$$
S\log 2-K\log 3\;\leq\;\frac{KC_n}{3F}\left(1+\frac1{3F}\right)^{n-1}.
$$

Here F is a lower bound on every odd source, and Cₙ is the largest anchor mean. The table of thresholds below uses outward rational enclosures for both logarithms. Each integer passes the determinant comparison and its predecessor fails that comparison. The threshold for one particular test need not be optimal for the underlying cycle problem. [Cyclic sum and determinant proof](../../Collatz/Wave9/SimonsDeWegerAndCoupling.lean) · [Exact arithmetic](../../scripts/wave9_9a.py)

| Window width | First sufficient F for the 190,537 cutoff |
|---:|---:|
| 36 | 5,317,305,095 |
| 53 | 5,244,783,413 |
| 72 | 5,283,243,244 |
| 108 | 5,255,416,598 |
| 144 | 5,249,881,033 |
| 306 | 5,213,863,096 |
| 665 | 5,208,144,696 |
| 15,601 | 5,205,485,820 |
| **79,335** | **5,205,376,363** |
| 111,202 | 5,205,380,301 |

**5,205,376,363 is the exact minimum over all positive window widths for this scalar test.** Width 79,335 attains it, with maximizing anchor 0. Lean proves sufficiency at widths 36, 53 and 665. The three larger widths and global optimality use independent directed integer arithmetic. They do not enter the unconditional odd-step theorem. [Finite-width replay and exclusion of all other widths](../../scripts/wave9_9a.py)

For the lower bound, write $\theta_j=\{j\log_2 3\}$. The mean of $2^{-\{\theta_j-t\}}$ over the unit circle is $1/(2\ln 2)$. Averaging over j and taking the maximum gives $C_n\ge 1/(2\ln2)$. A refinement integrates over the successive arc lengths $d_i$ and uses concavity, giving $1/2\le C_n\sum_i(1-2^{-d_i})\le C_n n(1-2^{-1/n})$. Even equally spaced phases would require F ≥ 5,205,366,685 once the affine correction is included. The Lean module separately proves the elementary lower bound $C_n\ge0.70710678$.

At F = 5,205,376,362, the integral bound and the linear term of the affine correction exclude every width n ≥ 176,168. For each of the remaining 176,167 widths the exact replay exhibits a row whose lower bound already fails. It needs only 13 offsets, tried from both ends. Directed 80-bit mantissas enclose the powers of three. At the next integer F, every row at n = 79,335 passes the determinant comparison. Monotonicity in F finishes the scalar optimality argument. [Enumeration and rounding checks](../../scripts/wave9_9a.py)

### A bound that uses odd integrality

The scalar limit can be passed using a rotation of the actual integer orbit. Below 190,537 odd steps, the existing floor and a strict rational bracket for S/K leave precisely four candidate (S,K) pairs: (125743,79335), (200978,126803), (251486,158670) and (276213,174271). Put T = 7,216,102,493. For each candidate, the sum over one lap of 1/xⱼ − 1/T is nonnegative. Start just after a minimum of its cumulative sums. Every forward prefix from that same anchor has nonnegative excess, including prefixes longer than a period. In particular the anchor is at most T. [Candidate clocks and rotation lemma](../../Collatz/Wave9/SimonsDeWegerAndCoupling.lean)

Set F = 2³². On a progression with current value b + gq, each odd step adds at most ⌊16,384 T/max(F,b)⌋ + 1 − 16,384 to the integer upper bound for the scaled excess. Negative credit removes the whole progression. A raw iterate below F also removes a candidate anchor. The 22 bands have width 2²⁷. They require 194,102 visited nodes and 44,462 singleton checks, with at most 22 eight-shortcut jumps per scalar check. This proves that a raw floor of 2³² suffices at every circuit count. The rotation and scanner cover repeated traversals as well as primitive cycles. [Kernel proof](../../Collatz/Wave9/SimonsDeWegerAndCoupling.lean) · [Independent anchor replay](../../scripts/wave9_9a.py)

## Raw stopping-time sieve

After r shortcut steps, a start c+2ʳq has image Tʳ(c)+3ᵏq, with k odd steps in the parity word of c. When Tʳ(c)<c and 3ᵏ≤2ʳ, one comparison covers the whole progression, including arbitrarily large q. The forward-only depth-18 sieve leaves 7,495 of 131,072 odd classes, or 5.72%. At depth 20 it leaves 27,328 of 524,288 odd classes, or 5.21%. Percentages over all starts are half the percentages over odd starts. [Sieve and raw replay](../../scripts/wave9_9a.py)

The new Lean grid starts at 1,342,185,472. Its three progressions split through 18 shortcut steps. The forward and inverse tests retire 3,183,427,584 starts from the band of 3,221,225,472. There are 9,228 surviving progressions, each with 4,096 lanes. In each 54-bit lane the checker keeps a flag until its orbit falls below its own starting value. Up to 80 packed rounds process all lanes together. When a range of flags becomes zero, the verifier skips that entire range. It uses exact scalar eight-step jumps for remaining lanes, including those that exceed the packed arithmetic limit. Strong induction gives the exclusive raw endpoint **4,563,410,944**, sufficient for the prefix-anchor proof. [Packed descent and induction](../../Collatz/Wave9/SimonsDeWegerAndCoupling.lean)

The independent C replay covers every integer in [1,342,185,472, 274,877,906,944), up to 2³⁸ exclusive. The depth-20 sieve retired 266,406,830,281 starts. The remaining 7,128,891,191 starts took 14,234,447,184 twelve-step jumps to reach a smaller positive integer. The longest check used 45 jumps after the first 20 shortcuts, at 14,500,812,391. In 451 jumps the input exceeded the 64-bit range. The program checks the 128-bit arithmetic before it can overflow. Strong induction extends the imported lower interval. [C implementation](../../scripts/wave9_9a_replay.c) · [Wave 8A lower interval](../wave8/8a-sixty-plus-circuits.md)


## Reproduction and next bounds

From the project root, the proof check and the two independent replay sizes are

```sh
lake env lean Collatz/Wave9/SimonsDeWegerAndCoupling.lean
python3 -B scripts/wave9_9a.py --raw-limit 4563410944
python3 -B scripts/wave9_9a.py --raw-bits 38
```

The complete Lean v4.36.0 / Mathlib v4.36.0 single-file check exited 0 with zero warnings. On one core it took **1,956.27 seconds** (32 min 36 s), exceeding the 300-second target. Peak resident memory was 10,831,760 KiB. All 34 public theorems have individual end-of-file axiom reports. Their union is exactly `propext`, `Classical.choice` and `Quot.sound`. The final source scan found no `sorry`, `admit`, custom `axiom` or `native_decide`. The checked module SHA-256 is `0cbd521512b838840a9602cd413b9533bd979d7edef814bc530ec74d2003ae6a`. The frozen statement retains `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [Proof and axiom reports](../../Collatz/Wave9/SimonsDeWegerAndCoupling.lean)

The Python program uses rational arithmetic for the logarithm enclosures, phase comparisons, and displacement intervals. It compiles the two C replays in a temporary directory under `scripts/`. The Lean declarations elaborate independently of Python and C. The expensive finite circuit hints are private noncomputable definitions. [Driver](../../scripts/wave9_9a.py) · [Prefix replay](../../scripts/wave9_9a_prefix.c) · [Raw replay](../../scripts/wave9_9a_replay.c)

1. **Close 67 and 68 in the kernel.** For 67, a nine-circuit endpoint from below 2³⁵, together with the existing counts, would put all valleys above 2³⁵ and recover the same reciprocal bound 59,581/2⁴⁹. The alternative for 68 and 69 is to extend raw convergence to 2³⁷ and 2³⁸. The C replay verifies every start needed for that route.
2. **Use the larger C prefix table.** The independent prefix scanner takes 12 circuits from below 2³⁵ to below 2⁸⁴ with a rise budget of 365. It also checks ten from 2³⁶, nine from 2³⁷ and eight from 2³⁸, with respective budgets 317, 291 and 265. For 70 circuits the proposed valley counts give reciprocal bounds 13,071/2⁴⁷ and 5,185/2⁴⁹. The replay checks those inequalities. Transferring the full prefix table and its count hypotheses into a practical kernel certificate is open.
3. **Extend the denominator argument to other words.** The four-quarter obstruction uses the long terminal run of gap two and the published exponents. A different word may lack that divisibility. A general result would need to derive the modulus and real interval from the word itself. The Collatz conjecture remains open.
