# Wave 5E · Algebraic cycle forcing

**No positive integer counterexample was found.** The largest constructed primitive rational orbit has 1,081,456 shortcut steps and 135,702 maximal circuits. It cancels between 99.23% and 99.24% of the determinant's logarithmic size. Its reduced denominator still has 8,308 bits. A separate search at periods of trillions of steps or more produced 39 nonbalanced words satisfying selected modular divisibility conditions. Their first parity bits already exclude every integer in their admissible starting interval. [Lean proofs](../../Collatz/Wave5/CycleForcingAlgebraic.lean) · [Exact search](../../scripts/wave5_5e.py)

The frozen conjecture quantifies over ordinary Collatz iteration. A shortcut odd update counts as two ordinary steps. A word of length $S$ with $K$ odd inputs therefore represents $S+K$ ordinary steps. The published minimum and circuit bounds motivate separate experiments at two scales. Shorter determinants allow exhaustive comparisons and full rational replay. The astronomical experiment also clears the $2^{71}$ height floor. Wave 5A already gives an unconditional Lean exclusion through 20 circuits. [Frozen statement](../../Collatz/Statement.lean) · [Wave 5A](5a-unconditional-circuits.md) · [Bařina](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Hercher, including corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)

## Control calibration

Every run starts with the four signed maps. At $S=2,3,5,8,11$, an independent enumeration of every nonzero mask filters on the sign of $cD$ and full divisibility $D\mid cN$. MITM, 4-tree and 8-tree must return exactly that set for each $c$. Exact reduced-fraction replay checks parity at every step, the endpoint and first return. Separate exhaustive comparisons check the intermediate pruning predicates for both tree depths. These are finite calibration tests. For $3n-1$, positive cycles have negative $D$.

| Odd update before halving | Primitive minima automatically recovered on the short grids | Additional control |
|---|---|---|
| $3n-1$ | 5, 17 | 17 has $(K,S)=(7,11)$ |
| $3n+5$ | 5, 19, 23 | MITM finds 187 and 347 at $(17,27)$ |
| $3n+13$ | 13, 211, 227, 251, 259, 283, 287, 319 | MITM finds 131 at $(15,24)$ |
| $3n+29$ | 29 | MITM at $(41,65)$ finds 3811 and 7055 |

The long $+29$ join was given the signature, with no starting state or target parity word. Independent dictionaries of 32-step and 33-step snippets from seeds up to 150,000 gave 24 marked hits and two distinct cycles after rotation. The seven witnesses in `control_minima` certify the period, odd count and strict minimum. Complete half-word MITM at the longer $+5$ and $+13$ signatures returned 54 and 24 primitive marked words, respectively. The $+13$ join also found 56 repetitions of shorter cycles. Both $+29$ minima already appear in Helms’s table. [Helms, Table 2](https://go.helms-net.de/math/collatz/Collatz_3x_r.pdf#page=7)

## Common rises and the surviving divisor

Write $A_g=3^g-2^g$, $M=\gcd(A_g,2^L-1)$. Each local numerator is a multiple of $A_g$ when every rise is a multiple of $g$. Also $3^K\equiv2^K\pmod{A_g}$. Since $A_g$ is odd for $g>0$, multiplication by $2^K$ preserves the gcd. In the contracting case the exact intersection is
$$
  \gcd(D,A_g)=M,\qquad
  D\mid N\ \Longleftrightarrow\ D/M\mid N/M .
$$
For $q=D/M$, positive totals and a nonempty list of $m$ positive rises, Lean proves
$$
  D=qM<q\min(2^L,3^g),\qquad M^m<3^K<2^S .
$$
In particular, at $m\ge92$ common-rise cancellation removes less than $S/92$ bits of the original $S$-bit scale. The fraction of the actual denominator cancelled is $\log_2 M/\log_2 D$ when $D>1$. A small positive gap can make $D$ smaller than $2^S$, so a constant percentage of $D$ does not follow from $L/S$ alone. The terms with suffix powers of three and prefix powers of two are the repository's `circuitOffset`. [Circuit equations](../../Collatz/Theory/SyracuseAndCircuits.lean) · [Simons and de Weger](https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf)

The exact Farey walk generated all upper convergents and intermediate fractions up to its height bound. Keeping these and the listed multiples in the working range yielded 281 distinct pairs at $100\le S\le65{,}180$. The tightest binary gap score was 15 at $(K,S)=(15{,}601,24{,}727)$. Trial primes through 2,000 gave the richest smooth **part** at $(5568,8832)$, a 113-bit product of 16 distinct primes, including $31^2$. No complete factorization of its remaining cofactor is assumed.

- With $m\ge92$, the largest common factor on that grid was $24{,}424{,}336{,}950{,}065$, at $g=256$, $(K,S)=(25{,}600,40{,}576)$. It left 40,531 bits.
- On that pair, take 100 rises of length 256 and balanced positive falls. A unit transfer between two adjacent falls doubles just the intervening numerator term. A 16+16-bit meet after removing the common rise forced $353\cdot449$ on the residual. Mask `0x377f` produced exact gcd $3{,}871{,}184{,}133{,}574{,}452{,}305$ and a 40,514-bit reduced denominator. Full replay verified primitive period 40,576 and a minimum between 61 and 62.
- A second screen selected $L$ divisible by the exact order of 2 modulo $A_g$, using the nearest contracting $S$ at each $K$. Of 90,071 eligible order-directed pairs, 6,387 saturated $A_g$. The largest saturated factor was $387{,}158{,}345$, at $g=18$, order 1008, $(K,S)=(18{,}954,30{,}042)$. Its residual has 30,012 bits. The order search was capped at 24,000 for $2\le g\le96$.
- For $K_0=4u, S_0=4v+2$, write $x=3^u, y=2^v$. At double index the plus factor is $x^4+4y^4=(x^2-2xy+2y^2)(x^2+2xy+2y^2)$. The scan verified 1,199 exact Sophie Germain splits. At $(K,S)=(33{,}144,52{,}532)$ the three factors have 26,257, 13,133 and 13,135 bits. These are algebraic factors and can themselves be composite.

All 281 grid pairs already fail a height-only necessary condition for an integer cycle above $X=2^{71}$. Indeed $3^K/2^S=\prod_i(1-1/(3x_i+1))\ge1-K/(3X+1)$, where $x_i$ are the odd states. The script checks $D(3X+1)\le K2^S$ with integers. Thus these finite signatures can calibrate rational forcing even when integer cycles above the published floor are already excluded.

## Repeated blocks, perturbed blocks and a sharp obstruction

For one block set $A=2^{S_0}, B=3^{K_0}$, and let $C_i$ be the local numerator. Define $E_r=\sum_{i=0}^{r-1}A^iB^{r-1-i}$. Then $D_r=(A-B)E_r$. For $r>0$, $E_r=\prod_{d\mid r,\,d>1}\Phi_d(A,B)$. In particular the single factor $\Phi_r$ accounts for the whole cofactor at prime index. The Lean product uses Mathlib's cyclotomic polynomial homogenized at its degree.

If $C_i=C+\delta_i$, let $T=\sum_i A^i B^{r-1-i}\delta_i$. The numerator is $CE_r+T$. Each cyclotomic condition reduces to $\Phi_d(A,B)\mid T$. The exact full test is $T=E_r t$ for an integer $t$ with $A-B\mid C+t$. This accounts for overlapping prime powers between the base and repetition factors.

**Width obstruction.** For positive coprime $A,B$, if the span of the local numerators is strictly below $A+B$, divisibility by the entire $E_r$ forces all of them equal. Equal offsets at fixed word length and odd count determine the same word. To see the width threshold, subtract the putative quotient. The resulting digits admit integer carries with zero endpoints and updates $Ac_{i+1}-Bc_i$. Any positive excursion has an upward crossing worth at least $A$ and a downward crossing worth at most $-B$. Negation handles a negative excursion. When all offsets have the form $C+Hf_i$ with $H$ a unit modulo $E_r$, apply the threshold to the normalized $f_i$. In particular all odd valley offsets can be normalized by 2.

The strict endpoint is attained by actual valley blocks. At $(S_0,K_0)=(11,6)$, the offsets 1441 and 6995 differ by exactly $2(2048+729)$. Their concatenation clears $E_2=2777$. The primitive 22-step fraction is $5537/1319$, with minimum $313/1319$. This example separates clearing the cofactor from clearing the remaining base denominator. The formal period criterion tests all shifts, including shifts across block boundaries.

## A million-step primitive rational cycle

Use the chronological words $W=11111000, V=11110100$, with $(A,B,C_W,C_V)=(256,243,211,227)$. For distinct odd coprime $p,q\ge3$, put $r=2pq$. Mark block $i$ with $V$ when $i\equiv0\pmod{2p}$ or $i\equiv1\pmod{2q}$, and use $W$ elsewhere. These sets of phases are disjoint. Writing $U_h=A^h-B^h$, the two geometric sums give
$$
 x_0=\frac{211}{13}
       +16\left(\frac{B^{2p-1}}{U_{2p}}
              +\frac{AB^{2q-2}}{U_{2q}}\right).
$$
The reduced denominator divides $\mathrm{lcm}(U_{2p},U_{2q})$, while the raw determinant is $U_{2pq}$. As both primes grow, the missing logarithmic fraction is $O(1/p+1/q)$. The circular occurrences of 000 mark the ends of plain blocks, forcing any period to preserve block alignment. The exceptional positions have different even and odd cardinalities, so a preserving block shift is even and preserves both individual cosets. It is then divisible by both $2p$ and $2q$. Thus the family gives arbitrarily high fractional cancellation at primitive periods.

| $p,q$ | $K$ | $S$ | Maximal circuits | Bits of $D$ | Bits of gcd | Bits of reduced $d$ |
|---|---:|---:|---:|---:|---:|---:|
| 3, 5 | 150 | 240 | 38 | 240 | 128 | 113 |
| 257, 263 | 675,910 | 1,081,456 | 135,702 | 1,081,456 | 1,073,149 | 8,308 |

For the large row, $d=\mathrm{lcm}(256^{514}-243^{514},256^{526}-243^{526})$ exactly. Lean certifies the reduced phase, symbolic parity replay at every block and the minimal return time by deleting each possible prime divisor from the exhibited period. Python independently steps every phase with a fixed odd denominator, checks the parity against the prescribed bit, checks that every state exceeds 1, rejects all early returns, and recomputes the gcd. The minimum has integer part 16. The kernel independently certifies that every state exceeds one and verifies the bit lengths of $D$ and its gcd with the actual block numerator. In fact $U_h\ge13hB^{h-1}$ gives $16<211/13<x_0\le157811/9477<17$ throughout this family. Its two local offsets also lie strictly inside the width obstruction. Larger parameters can drive the cancellation ratio closer to one while preserving both reasons for nonintegrality.

## Exact CRT and tree forcing

At $(K,S)=(376,596)$, replace a 12-letter interior patch in each segment with a fixed-weight alternative. Each segment keeps its own length and odd count, so choosing another segment cannot change its weight $2^{S_{\rm before}}3^{K_{\rm after}}$. All modular hits were recomputed from the reconstructed whole word. Denominator-one candidates enter a dedicated integer replay. In the table $P=5\cdot7\cdot17\cdot37\cdot149$, $P'=7^2P$, and best values exclude repeated words. [Wagner's generalized birthday method](https://people.eecs.berkeley.edu/~daw/papers/genbday.html)

| Search | List sizes | Target | Hits / primitive marked hits | Largest primitive gcd | Smallest primitive $d$, bits | Log cancellation |
|---|---|---|---:|---:|---:|---:|
| MITM | $128^4$ | $P$ | 290 / 128 | 22,961,645 | 567 | 4.13–4.15% |
| 4-tree | $384^4$ | $P$ | 50 / 42 | 3,280,235 | 570 | 3.65–3.67% |
| 8-tree | $256^8$ | $P'$ | 1,063 / 1,062 | 160,731,515 | 564 | 4.60–4.62% |

The exact minimum primitive denominator in these three joins is $(2^{596}-3^{376})/160731515$. Minimum primitive circuit counts were 211, 212 and 202 respectively. The same three runs against full $D$ yielded zero hits. MITM exhausts its 268,435,456 combinations. The 4-tree requires each pair to sum to zero modulo 149. The 8-tree adds a second subgroup filter modulo $149\cdot37$. The tree nulls apply only to combinations surviving their filters. Counts refer to marked words and can include rotations of one orbit.

## Perturbations at astronomical periods

The upper Farey branch supplies 52 coprime pairs with $10^{12}\le K\le10^{22}$. Strict rational intervals for $t=S\log2-K\log3$ certify contraction. They use 80 positive terms of the atanh series for each logarithm and an explicit rational bound on its tail. All residues use modular powers or exact integer arithmetic. The baseline has odd positions $e_i=\lfloor iS/K\rfloor$. Euclidean substitutions compute its affine triple modulo $P$ without expanding the word. The script cross-checks the substitutions at 272 small signatures. Wave 2A already excludes integral baseline words at these coprime pairs. [Established floor-word gcd theorem](../../Collatz/Wave2/CycleRigidity.lean)

For the new masks, move independently selected 1-bits one position to the right into free slots beyond the measured prefix. All counts are preserved and the weights add exactly. An edit at odd index $i$ adds $2^{e_i}3^{K-1-i}$. A 14+14 MITM forced the chosen small-prime product at 39 of 52 pairs, including 14 multi-prime cases. The other 13 had no prime divisor of $D$ through 2,000. For every pair, the baseline minimum exceeds $2^{71}$. Indeed rotating a floor word to another odd start gives $e'_j\ge\lfloor jS/K\rfloor$, so each numerator term is at least $3^{K-1}/2$. A unit right displacement costs at most another factor of two in this lower bound at any odd phase. The smallest state lies at an odd phase. Substituting the rational upper gap bounds gives a uniform lower bound above $2^{77}$ even for the perturbed words.

There is an independent obstruction even after forcing the target primes. A one-place right displacement gives $3N\le2K2^S$. For a lower bound $0<t_{\rm lo}<t$, every integer start must satisfy
$$
 x\le\left\lfloor\frac{2K(1+t_{\rm lo})}{3t_{\rm lo}}\right\rfloor=U .
$$
This uses $e^t\ge1+t$. Take $T=\mathrm{bitlength}(U)+32$ unchanged initial bits. If their affine equation is $2^T y=b x+c$, the least possible start is $R=(-c)b^{-1}\bmod 2^T$. All 52 pairs have $R>U$. This excludes every suffix staying in the same displacement band after the prescribed prefix, including every one of the $2^{28}$ patch choices at each pair.

The strongest selected CRT product was $24{,}693{,}743=23\cdot563\cdot1907$ at $K=11{,}571{,}718{,}688{,}839, S=18{,}340{,}740{,}190{,}704$, with move mask 13,747,225. The common 121-bit prefix gives
$$
 U=598175459583703669648434071,\qquad
 R=1258613761933057455076475595107752955.
$$
The formal prefix certificate excludes *all* natural starts up to that stated $U$. The calculation assigning the rational gap endpoints and this $U$ to the astronomical signature is in Python. No astronomical state, full determinant, full gcd, or integer replay is inferred from a modular hit.

## Proof audit and reproduction

The accepted statement of `not_conjecture_of_compressed_circuit` assumes $D>0$, $D\mid N$, and an odd quotient $x=N/D>1$. Run lengths may be zero, so the result also covers every positive tuple in the question. The proof expands the exact compressed offset, derives the prescribed parities from the affine equation, and exhibits a return under the frozen `Collatz.iter` at $S+K$. If $x$ reached 1, a later multiple of that return time would put $x$ among $1,2,4$. Oddness and $x>1$ exclude all three. The conjecture remains open.

Run from the repository root with assertions enabled.

```sh
python3 -B scripts/wave5_5e.py
lake env lean Collatz/Wave5/CycleForcingAlgebraic.lean
```

Both commands exited successfully. The single-file Lean check used Lean and Mathlib v4.36.0. All 32 public theorems have individual EOF axiom reports. The run emitted zero warnings and the union of the reported axioms was `{propext, Classical.choice, Quot.sound}`. The source contains no proof placeholders, custom axioms or native decision procedure. The Python run uses arbitrary-precision integers, modular exponentiation and exact fractions. Its logarithmic cancellation intervals come from integer bit-length bounds on powers of the gcd and determinant. All finite factorizations, full-word searches and astronomical scans have the bounds stated above.

## Wave 6 cycle-forcing priorities

1. **Change the early bits at a height-admissible signature.** At $(K,S)=(11571718688839,18340740190704)$, enumerate unit displacements inside the first 121 positions. Keep only prefixes whose least dyadic lift is at most the height cap. Apply the existing 28 later moves to force $23\cdot563\cdot1907$ for survivors. Record how many prefixes pass before spending a full-denominator search on them.
2. **Build twists from attainable integer carries.** For coprime block coordinates $A,B$, normalize the local offsets by any spacing invertible modulo $E_r$. Keep block alphabets of width at least $A+B$. Start with the 11-step threshold pair and search additional offsets for a carry excursion whose corrected quotient satisfies $A-B\mid C+t$. Record separately whether the geometric and base factors clear.
3. **Combine a small gap with denominator compression.** Replace the eight-step block in the two-period construction with a near-convergent block. Choose positive and negative offset changes so the interval of possible starting values contains an integer above $2^{71}$. Test its prefix lift before increasing the two defect periods. Rank surviving examples by the actual reduced denominator and the least rational phase.
