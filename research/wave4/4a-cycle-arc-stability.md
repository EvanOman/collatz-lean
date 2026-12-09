# Wave 4A · Stability of maximal Collatz circuits

**A nontrivial closed path with at most 20 maximal circuits would require at least 72,722,580,972,698,292,428,980,549,124,384 odd steps.** The kernel proof raises the circuit cutoff from five to twenty and uses the individual reciprocal heights at the stages where a common floor is insufficient. It assumes no external orbit-verification floor. [Lean theorem](../../Collatz/Wave4/CycleArcStability.lean)

**The joint height and ternary test separates the 6,557-valley ghost.** At one rotation the ghost needs six odd steps in three circuits. Two eligible integer starts survive both height bounds and the past residue. Their rise sums are four and three. The cap comes from the cycle counts and a short word at its minimum. Lean checks the exclusion and the generic certificate.

**The sharp asymptotic log-height multiplier is $\delta=\log_2 3$ over two circuits, three circuits, and in fact every fixed positive number of circuits.** This is a paper deduction from Schlickewei's $p$-adic Subspace Theorem. It includes arbitrarily large odd cofactors. The sharp constant for the *smaller* of two consecutive step multipliers is $\sqrt\delta$. At finite heights the two-circuit multiplier can exceed $\delta$. Lean checks exact finite stability identities, their loss bounds, and explicit integer examples. The paper argument gives a qualitative subexponential bound in the circuit count with no computable rate supplied here. [Schlickewei's paper](https://www.degruyterbrill.com/document/doi/10.1515/crll.1976.288.86/html) · [Product form, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

## Finite stability and exact residues

An edge of a `CircuitPath` is a maximal run of $k>0$ odd shortcut steps followed by $\ell>0$ even steps. Write $x+1=2^k d$, with $d$ odd and positive. The endpoint is the odd valley $y$, where $2^\ell y+1=3^k d$. If the next circuit has rise $k'$ and cofactor $d'$, then
$$
2^{\ell+k'}d'=3^k d+(2^\ell-1),\qquad
2^\ell y\equiv-1\pmod {3^k}.
$$
The ternary valuation is exactly $v_3(2^\ell y+1)=k+v_3(d)$. Thus $k'=v_2(3^k d+2^\ell-1)-\ell$. At $\ell=1$, $y+1=(3^k d+1)/2$ and
$$
 k'\ge s\quad\Longleftrightarrow\quad d\equiv -3^{-k}\pmod {2^{s+1}}.
$$
Exact rise $s$ is the difference between the threshold classes for $s$ and $s+1$. For $s\ge2$ one needs only $k\bmod 2^{s-1}$ and $d\bmod 2^{s+1}$. For higher thresholds the parity of $k$ alone leaves several classes possible. The period follows by squaring $3^{2^{n+1}}=1+2^{n+3}u$ with odd $u$. [Lean module](../../Collatz/Wave4/CycleArcStability.lean)

| Successor threshold at fall one | Required cofactor residue |
|---|---|
| $k'\ge2$ | $d\equiv7,5\pmod 8$ for $k\equiv0,1\pmod2$, respectively |
| $k'\ge3$ | $d\equiv15,5,7,13\pmod {16}$ for $k\equiv0,1,2,3\pmod4$, respectively |

**A bounded cofactor does not bound the absolute next rise.** With $d=5$, for every $n$ there is an actual first circuit with $\ell=1$ and $k'\ge n+2$. Lifting $5\cdot3^k+1$ by one binary digit either keeps $k$ or adds $2^{n+1}$. The script gives $k=508661$ for $k'\ge20$. Exact equality in $\log(2y+1)\le\delta\log(x+1)$ requires $d=1$ and $\ell=1$. Two such equalities in succession force $x=y=z=1$. [Lean proofs](../../Collatz/Wave4/CycleArcStability.lean) · [Exact replay](../../scripts/wave4_4a.py)

For $h(x)=\log(x+1)$ define the loss
$$
 L=(\delta-1)\log d+\log\frac{2^\ell y+1}{y+1}.
$$
Lean proves $h(y)+L=\delta h(x)$. The second summand is between $(\ell-1)\log 2$ and $\ell\log2$. For an $r$-circuit path, $h(x_r)=\delta^r h(x_0)-\sum_{i=1}^r\delta^{r-i}L_i$. Thus $h(x_r)/h(x_0)\ge\delta^r-\varepsilon$ exactly when the weighted losses sum to at most $\varepsilon h(x_0)$. This gives a finite test using all cofactors and falls. Replacing each $L_i$ by $(\delta-1)\log d_i+(\ell_i-1)\log2$ gives a necessary budget on observable integers. The error in this replacement is at most $\log2\sum_{j<r}\delta^j$. [Lean proofs](../../Collatz/Wave4/CycleArcStability.lean)

## Sharp growth at large integer heights

Here $H(x)=\log_2(x+1)$, $r$ is fixed, and $x$ ranges over positive odd integers. The conclusion is
$$
 \sum_{i=1}^r k_i\le H(x_0)+o_r(H(x_0)),\qquad
 \limsup_{x_0\to\infty}\frac{H(x_r)}{H(x_0)}=\delta .
$$
The error is uniform in the run lengths and cofactors at that fixed $r$. This section gives the number-theoretic proof. No Subspace Theorem is imported into the Lean library.

**Two circuits.** Put $U=3^k d$, $V=2^{\ell+k'}d'$, so $V-U=2^\ell-1$. Use forms $(U,V-U)$ at infinity and $(U,V)$ at 2 and 3. Their product of local absolute values is at most
$$
 U\,2^\ell\,2^{-\ell-k'}3^{-k}=d/2^{k'}.
$$
The height of the vector is at most $2U\le2(x+1)^\delta$. If $k'\ge\log_2 d+\varepsilon H(x)$ on an infinite sequence, the product decays as a negative power of the height. Schlickewei's theorem puts a subsequence on a fixed rational line. On such a line every vector is an integer multiple of a primitive vector, and the product is bounded below because all displayed forms are nonzero and $g|g|_2|g|_3\ge1$ for positive integers $g$. This is a contradiction. In particular, bounded $d$ implies $k'=o(H(x))$. With bounded $d$ and $\ell$, the first multiplier tends to $\delta$ and the next is at most $1+o(1)$, since its gain is bounded by $(\delta-1)k'$ bits. If $d$ grows, the available extra rise is at most $\log_2 d+o(H(x))$, and $k=H(x)-\log_2 d$ has already paid that cost. [Schlickewei's theorem and the primitive-vector convention](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

**Any fixed number of circuits.** Index the circuits $1,\ldots,r$ with edge $i$ from $x_{i-1}$ to $x_i$. The case $r=1$ follows from $2^{k_1}\le x_0+1$. Suppose for contradiction that $\sum k_i\ge(1+\varepsilon)H(x_0)$ along an unbounded sequence of starts. If an intermediate valley stays bounded on a subsequence, its deterministic suffix has bounded rise sum. Induction on $r$ bounds the prefix, a contradiction. We can therefore assume all intermediate valleys tend to infinity. The one-step Hercher estimate bounds $H(x_i)\le\delta^i H(x_0)$, and the two factor equations then bound every $k_i,\ell_i=O_r(H(x_0))$.

Write $D_i=\sum_{j<i}\ell_j+\sum_{j=2}^i k_j$ and expand the first $r-1$ transitions as
$$
 U+\sum_{i<r} E_i=S,\quad
 U=3^{\sum_{j<r} k_j}d_1,\quad
 E_i=3^{\sum_{i<j<r}k_j}2^{D_i}(2^{\ell_i}-1),\quad
 S=2^{D_r}d_r.
$$
All quantities are positive integers of height at most $(x_0+1)^{C_r}$. At each insertion, $E_i/(U+\sum_{h<i}E_h)=(2^{\ell_i}-1)/(3^{k_i}d_i)<1/x_i$. Induction gives $E_i/U\to0$ for each $i$. This dominance matters on exceptional subspaces.

Choose a rational subspace $T$ of smallest dimension containing infinitely many of the vectors $(U,E_1,\ldots,E_{r-1})$ and restrict to it. Take a basis of the error coordinate forms restricted to $T$, indexed by $J$. Together with $U$ they are coordinates on $T$, since no fixed rational combination of the errors can equal $U$. Every omitted error is a fixed rational combination of the chosen errors. In these coordinates, $S$ has coefficient one on $U$.

Use those coordinates as the linear forms at infinity and 3. At 2 replace $U$ by $S$ and retain the chosen errors. The forms are independent at each place. Their product satisfies
$$
 P\le d_1\,2^{-D_r}\prod_{i\in J}(2^{\ell_i}-1)
 \le d_1\,2^{-\sum_{i=2}^r k_i}
 \le 2^{-\varepsilon H(x_0)}.
$$
Indeed $|U|_\infty |U|_3\le d_1$, $|S|_2=2^{-D_r}$, and the powers of two and three in each $E_i$ cancel in its product of norms. The remaining factor is at most $2^{\ell_i}-1$. To apply the primitive-vector formulation, divide the coordinate vector by its gcd $g$. This divides the local product by $(g|g|_2|g|_3)^{\dim T}\ge1$ and decreases the height, preserving the negative-power inequality. In dimension at least two the Subspace Theorem now puts infinitely many points on a proper rational subspace of $T$, contrary to minimality. In dimension one the nonzero product has a fixed positive lower bound by the same integer-scaling argument. This proves the rise-sum estimate, including $r=3$. [Product form of the Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

For an upper bound on the final height, each edge satisfies $y+1\le 3^k d=(3/2)^k(x+1)$. Hence $H(x_r)\le H(x_0)+(\delta-1)\sum k_i$. For the matching lower bound take $x_0=2^k-1$ with $k\equiv1\pmod {2^{2r+1}}$. The first edge has $\ell=1$ and $x_1=(3^k-1)/2\equiv1\pmod {2^{2r}}$. A valley $t\equiv1\pmod8$ has $(k,\ell)=(1,1)$ and $t'-1=3(t-1)/4$. The next $r-1$ circuits therefore have both lengths one and $x_r$ is a fixed positive proportion of $3^k$, up to an additive constant. The limiting endpoint exponent is $\delta$. The kernel theorem `mersenne_unit_arc` constructs such paths with an arbitrarily large first rise and an arbitrary prescribed number of subsequent unit circuits.

**How close can every step be?** The sharp limsup of $\min_i H(x_i)/H(x_{i-1})$ is $\alpha=\delta^{1/r}$. The upper bound follows by multiplying the step ratios. For attainability prescribe all falls one and
$$
 k_i=\frac{N(\alpha-1)\alpha^{i-1}}{\delta-1}+O(1)
$$
by rounding upwards. Their sum is $N+O_r(1)$. Read the shortcut parity word of these runs and one final odd bit. The word specifies one residue modulo $2^{1+r+\sum k_i}$. Choose a representative between this modulus and twice the modulus, so $H(x_0)=N+O_r(1)$. Each step with one fall satisfies $H(x_i)=H(x_{i-1})+(\delta-1)k_i+O(1)$. Thus $H(x_i)=N\alpha^i+O_r(1)$ and every step ratio tends to $\alpha$. For $r=2$ this puts the asymptotic simultaneous shortfall at $\delta-\sqrt\delta\approx0.326$. Finite words admit integer starts by CRT. Their size is precisely what matters to this exponent calculation. For a 1,028-bit CRT start and rises $(453,571)$, both observed ratios lie in $[1.25,1.26)$. For a 1,029-bit start and rises $(290,339,395)$, all three lie in $[1.16,1.17)$. The script checks the rises, unit falls, and ratio intervals with integer arithmetic. [Parity cylinders](../../Collatz/Wave3/TwoSidedCycles.lean) · [CRT examples](../../scripts/wave4_4a.py)

**Finite heights.** On all odd $x<2^{22}$, direct exhaustion gives the following exact maxima of the endpoint ratio. In either row the listed start is the only one at or above $161/100$. One further two-circuit start, 1,835,007, crosses $8/5$. Both listed comparisons to $8/5$ are also checked in Lean by integer powers.

| Circuits | Start | Rise sum | End | $H(\mathrm{end})/H(\mathrm{start})$ |
|---:|---:|---:|---:|---:|
| 2 | 28,287 | 19 | 15,677,509 | 1.616334 |
| 3 | 159,487 | 24 | 335,604,991 | 1.638723 |

Two larger starts improve the lower bounds on the all-height maxima. The two-circuit path from 5,095,423 to 108,561,438,877 has ratio in $[1.645,1.646)$. The three-circuit path from 125,687,199 to 34,315,188,682,441 has ratio in $[1.671,1.672)$. The script verifies both by shortcut iteration, valuations and integer powers.

For $r=2,3$ the all-height supremum lies **strictly between $\delta$ and $\delta^r$** and is attained at finite height. Every individual edge has $H(y)<\delta H(x)$, including at the root, and the large-height limsup is $\delta$. The finite witnesses exceed $\delta$, which reduces the global maximum to a finite set. This argument supplies no search cutoff. The exact numerical global maxima remain undetermined. [Exhaustive finite comparison](../../scripts/wave4_4a.py)

**Dependence on the number of circuits.** Fix $A>\delta$ and a block length $r$. The limsup gives a finite $C_r$ for which $H(x_r)\le A H(x_0)+C_r$ on every path. Iterate this affine bound in blocks. With $H(x_0)\ge1$ and at most $r-1$ leftover circuits, every intermediate height is bounded by $C'_r H(x_0) A^{m/r}$. Since each rise costs at most its starting height in bits, $K\le C'_r m H(x_0) A^{m/r}$. For every $\eta>0$, choose $r$ so that $A^{1/r}<1+\eta$. This gives $K\le C_\eta m H(x_0)(1+\eta)^m$ uniformly on positive integer paths. It breaks the exponential base $\delta$ on paper. It supplies neither a polynomial dependence on $m$ nor an effective threshold for a specific cutoff. Distribution of low checkpoints would offer a separate effective route. [Wave 3 checkpoint theorem](../wave3/3b-twosided-cycles.md)

## Two caps and an arriving ternary residue

For $r$ complete circuits the checker computes both the total rise $K_r$ and the final valley from the **same** odd integer $x$. Given a past residue $a\pmod{3^b}$, it enumerates the lifts $x=(a\bmod 3^b)+j3^b$ below $2^B$. It accepts the proposed ceiling $L$ iff every eligible start whose endpoint is below $2^{B'}$ has $K_r\le L$. `scanArc_spec` and `scanArc_realizes` connect the calculation in both directions to maximal `CircuitPath`s. `conditioned_multi_rise_of_past` derives the arriving residue from an actual Syracuse past. Conditioning bounds the rise sum while allowing every intermediate word. [Lean module](../../Collatz/Wave4/CycleArcStability.lean)

The script reconstructs Wave 2D's seed-21, mask `0x1db1e3` rational orbit. It verifies $(K,S)=(15601,24727)$, 6,557 valleys, a 24,687-bit reduced denominator, and phase zero as the minimum. The row labels use zero-based odd-gap phases. “Start” counts odd positive integers meeting the start cap and residue. “Both” also imposes the endpoint cap. The last column gives a witness with the start and endpoint caps alone. Each of the three joint ceilings is attained. [Fixture and replay](../../scripts/wave4_4a.py)

| Phase and cap source | $r$ | $(B,b,B')$ | Residue $a$ | Start / both | Ghost sum | Joint max | Max without endpoint | Witness without residue $(x,K_r,y)$ |
|---|---:|---|---:|---:|---:|---:|---:|---|
| $2\to11$, measured | 2 | $(18,7,21)$ | 1,282 | 60 / 58 | 9 | 8 | 18 | $(159,10,577)$ |
| $15600\to5$, count-derived | 3 | $(31,18,30)$ | 183,569,044 | 3 / 2 | 6 | 4 | 7 | $(15,6,1)$ |
| $15600\to11$, count-derived | 4 | $(31,17,33)$ | 54,428,881 | 9 / 7 | 12 | 8 | 20 | $(63,15,445)$ |

For the three-circuit row, write $u$ for the marked minimum. If $u\ge2^{29}$, the Eliahou inequality at floor $2^{29}$ contradicts the kernel-checked integer comparison $(3\cdot2^{29}+1)^{15601}<2^{24727}(2^{29})^{15601}$. The gap immediately before $u$ is 3, giving $3x+1=8u$. The five future gaps $[1,2,1,1,2]$ give $128y=243u+287$. Hence $x<2^{31}$ and $y<2^{30}$. The 18 gaps arriving at $x$ determine its residue. All three candidate triples are
$$
(570989533,4,90332329),\quad (1345830511,7,1437173501),\quad
(2120671489,3,894658285).
$$
The middle triple exceeds the endpoint cap. The surviving maximum is four. Lean proves this inequality for every closed integer path with the counts, minimum, surrounding gap words, and three-circuit segment specified in `ghost_joint_exclusion`. `ghost_joint_word_impossible` reconstructs the forced three circuits directly from the flanking gaps and rules out those local words at the specified minimum. Python identifies their occurrence in the complete rational word. The measured two-circuit row additionally uses the actual rational heights. These are local obstructions to that fixture. Wave 3D's growing-width family still rules out arbitrary fixed-depth, single-phase interval tests as a universal cycle criterion. [Wave 3D, §2](../wave3/3d-redteam.md) · [Lean exclusion](../../Collatz/Wave4/CycleArcStability.lean)

## Frequency on closed paths

The growth statistic on all controls is $H(y)/H(x)$ with $H(t)=\log_2(t+1)$, including the closing edge. The script tests each rational threshold by positive integer power comparisons. Each entry counts cyclic starts of runs of length one, two and three whose every edge reaches the threshold. A long run counts at every admissible cyclic starting phase. [Control replay](../../scripts/wave4_4a.py)

| Closed path | Valleys | Threshold $1.05$ | $1.20$ | $1.58$ |
|---|---:|---:|---:|---:|
| Wave 2D rational ghost | 6,557 | $(18,3,1)$ | $(1,0,0)$ | $(0,0,0)$ |
| Positive rational four-circuit control | 4 | $(3,2,1)$ | $(3,2,1)$ | $(3,2,1)$ |
| $3n-1$, cycle of 5 | 1 | $(0,0,0)$ | $(0,0,0)$ | $(0,0,0)$ |
| $3n-1$, cycle of 17 | 2 | $(1,0,0)$ | $(1,0,0)$ | $(0,0,0)$ |

The four-circuit rational control has $(k,\ell)=[(900,1),(526,1),(834,1),(1,1320)]$, total $(2261,3584)$, and a 3,582-bit reduced denominator. Its two middle edges both have ratios in $[1.58,1.59)$, giving at least one near-$\delta$ pair in every four edges on repeated traversal. The long fall closes the path. The integer stability calculation requires positive integral odd cofactors. A closed rational path can have a cofactor below one, so it can repeat high-growth edges at positive frequency. For signed controls the script uses $v_2(x-1)$, the peak $3^k d+1$, and the negative sign in the arriving ternary offset. All 216 tests for $r=2,3,4,5$ and $1\le b\le18$ keep the true integral signed trajectory. Those two cycles supply finite control frequencies. The fixed-two-circuit result also implies that for any $a>\sqrt\delta$, sufficiently large positive integer starts cannot support two consecutive ratios above $a$. It gives no effective starting-height threshold. No nontrivial positive integer cycle is known on which to measure a frequency. [Exact signed and rational circuits](../../scripts/wave4_4a.py)

## Unconditional odd-step cutoffs

For every nonempty closed maximal circuit path starting at $x\ne1$, the Lean theorem gives
$$
 m\le20\quad\Longrightarrow\quad K\ge72{,}722{,}580{,}972{,}698{,}292{,}428{,}980{,}549{,}124{,}384.
$$
Here $K$ counts odd inputs in the shortcut map. The start may be any valley and the displayed period may be a repeated traversal. The proof internally verifies its descent floor and logarithmic constants. Hercher's published exclusion through 91 circuits covers arbitrary $K$ under the results used in that paper. The present result concerns the bound established inside this Lean kernel. [Formal cutoff](../../Collatz/Wave4/CycleArcStability.lean) · [Hercher's article and corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)

Write $\Lambda=S\log 2-K\log 3$. For one edge the strict inequality $2^{k+\ell}y<3^k(x+1)$ gives a log correction below $1/x$. Summing along the closed path cancels the endpoint terms and gives $0<\Lambda<\sum_i 1/x_i$, with repeated valleys counted. At a common verified floor $N$ this implies $\Lambda<m/N$. The nineteen-circuit proof uses this common-floor specialization. A dyadic descent tree proves that every positive integer below $2^{20}$ reaches one. A branch can be discharged when its affine image is lower throughout the branch. The remaining singleton starts receive bounded shortcut descent checks, followed by strong induction. Any nontrivial closed path therefore has *every* valley at least $2^{20}$. [Reciprocal bounds and descent tree](../../Collatz/Wave4/CycleArcStability.lean)

For a lower approximant $p/q$ and upper approximant $P/Q$ with $Pq-pQ=1$, a candidate with $0<\Lambda<P\log 2-Q\log3$ has $K\ge q+Q$. This directed comparison retains the sign of the linear form. Three certified two-rise computations raise the common floor between successive applications. Rotate the closed path to a proposed small valley and apply the corresponding *open* path ceiling in the third column. A contradiction raises every valley to the next floor.

| Available floor | Lower and upper approximants used | Open rise ceiling justifying this floor for $m\le19$ | Consequent $K$ |
|---|---|---:|---:|
| $2^{20}$ | $50508/31867$, $24727/15601$ | certified descent region | $\ge47468$ |
| $2^{21}$ | $50508/31867$, $75235/47468$ | 45,617 from $x<2^{21}$ | $\ge79335$ |
| $2^{23}$ | $176251/111202$, $125743/79335$ | 75,172 from $x<2^{23}$ | $\ge190537$ |
| $2^{29}$ | $16785921/10590737$, $301994/190537$ | 142,440 from $x<2^{29}$ | $\ge10781274$ |

The two-rise transfer uses $9\cdot2^J(z+1)\le4\cdot3^J(x+1)$ when the first two rises total at most $J$. The $B=21$ computation successively uses $(B,M)=(21,31),(37,46),(62,74),(103,114)$ with $J=M-2$. Eleven remaining circuits starting below $2^{168}$ cost at most $168\cdot270$ odd steps by the geometric bound with the upper slope $65/41$. The shorter fifteen-circuit proof uses the $8/5$ chain alone after the descent floor and, like the nineteen-circuit proof, gives $K>35\cdot10^{30}$. [Certificate rows and directed comparisons](../../Collatz/Wave4/CycleArcStability.lean)

At $K\ge10781274$ the rotated chain supplies $N=2^{128}-1$. Take
$$
 q=2180796053156940756896192173706,\quad
 p=3456479965974452268626125476129,\quad e=q\log3-p\log2.
$$
The 64-digit enclosures prove $e>0$ and $q(19/N)+(35\cdot10^{30})e\le\log2$. If $K\le35\cdot10^{30}$, then the integer $qS-pK$ would satisfy $0<(qS-pK)\log 2=q\Lambda+Ke<\log2$. The two rational Taylor checks use 224 and 388 terms. They are replayed locally because the Wave 3 numerical bounds are private. [Final determinant and calibration](../../Collatz/Wave4/CycleArcStability.lean)

### What changes at twenty circuits

At $m=20$ the bound $20/2^{20}$ is already too weak for the first large denominator jump. The pair $1054/665$, $485/306$ first gives $K\ge971$. Some rise has at least 49 odd inputs, so its valley is at least $2^{49}-1$. The individual reciprocal sum now gives $\Lambda<19/2^{20}+1/(2^{49}-1)<24727\log2-15601\log3$ and $K\ge47468$.

Suppose two distinct circuit positions have valleys below $2^{21}$. Split the closed path at those positions. If one arc has at most eight circuits, their combined rise sum is at most $21\cdot67+45617=47024$. If both have at least nine, both have at most eleven and the combined rise sum is at most $2\cdot21\cdot270=11340$. Both bounds contradict $K\ge47468$. Repeated visits to the same value still count as separate positions. Thus at most one reciprocal costs $2^{-20}$ and all remaining reciprocals cost at most $2^{-21}$. This gives $K\ge79335$. Repeating the split at $2^{23}$ gives $23\cdot67+75172=76713$ in the unbalanced case and $2\cdot23\cdot270=12420$ in the balanced case, giving $K\ge190537$ after the directed comparison.

Finally, starting below $2^{29}$ permits at most 147,202 rises through twenty circuits. This certificate checks the two-rise rows $(29,37),(49,62),(83,93)$ and bounds the remaining fourteen circuits from below $2^{136}$. Rotation therefore forces every valley to be at least $2^{29}$, and the next denominator jump gives $K\ge10781274$. The geometric weight for twenty circuits at slope $65/41$ is at most 17,184, enough to raise the common floor to $2^{128}-1$. The same 64-digit Taylor bounds now certify the final unimodular pair below.

| | Numerator | Denominator |
|---|---:|---:|
| Lower $p/q$ | 59359521881679554191162820996351 | 37451688512927616592938370649045 |
| Upper $P/Q$ | 55903041915705101922536695520222 | 35270892459770675836042178475339 |

Here $Pq-pQ=1$. The outward-rounded lower bound for $P\log2-Q\log3$ exceeds $9.80\times10^{-34}$, while $20/(2^{128}-1)<5.88\times10^{-38}$. Thus $K\ge q+Q=72722580972698292428980549124384$. The 64-digit interval for $\delta$ contains the mediant $(p+P)/(q+Q)$, so this calculation leaves the endpoint possible. [Twenty-circuit proof and final calibration](../../Collatz/Wave4/CycleArcStability.lean)

## Lean theorem inventory

Every public theorem is in `Collatz.Wave4.CycleArcStability`. The table gives the complete inventory. The finite computations use kernel reduction.

| Scope | Public theorems |
|---|---|
| Exact 2-adic and 3-adic endpoint coupling | `endpoint_coupling`, `incoming_three_valuation`, `adjacent_valuation`, `one_fall_coupling` |
| Successor classes and infinite integer families | `one_fall_threshold`, `one_fall_threshold_two`, `one_fall_residue_table`, `five_cofactor_unbounded_successor`, `mersenne_unit_arc` |
| Exact Hercher equality | `doubled_log_equality_iff`, `consecutive_doubled_equalities_root` |
| Log-height losses and near-extremizer budgets | `step_loss_identity`, `step_loss_bounds`, `arc_loss_identity`, `arc_loss_bounds`, `arc_near_extremal_iff`, `two_circuit_near_extremal_iff`, `near_arc_cost_budget` |
| Scan, path existence and both directions of certificate correctness | `scanArc_spec`, `scanArc_realizes`, `conditionedCheck_iff`, `conditionedCheck_paths_iff`, `conditioned_multi_rise`, `conditioned_multi_rise_of_past` |
| Finite growth and ghost rows | `finite_growth_witnesses`, `ghost_measured_row`, `ghost_joint_row`, `ghost_joint_exclusion`, `ghost_joint_word_impossible`, `ghost_four_circuit_row` |
| Individual reciprocal window and valley floors | `individual_reciprocal_gap`, `reciprocal_gap_le_of_floor`, `certified_valley_floor`, `rotated_valley_floor` |
| Directed rational comparisons and finite cutoffs | `directed_gap_cutoff`, `linear_gap_cutoff`, `fifteen_circuit_lower_bound`, `nineteen_circuit_lower_bound`, `twenty_circuit_bootstrap`, `twenty_circuit_lower_bound` |

## Wave 5 priorities

1. Make the two-circuit estimate effective. A bound for $k'-\log_2 d$ with specified constants and height threshold would turn the Subspace Theorem argument into a usable finite test. The explicit CRT witnesses and the two finite maxima are checks on any proposed bound.
2. Extend the twenty-circuit cutoff by bounding how many low **positions** can occur. The two-low-valley split already improves the reciprocal sum. A three-way split or stronger pair-height row should first be tested at the exact directed comparison that fails for the next $m$.
3. Test families of increasing word length with two or more coupled endpoints. Record the past depth and cap source, and rerun each test with one condition removed. The present ghost provides a positive test for separation and the signed integer cycles provide controls for false exclusions.

Reproduce from the repository root with `lake env lean Collatz/Wave4/CycleArcStability.lean` and `python3 -B scripts/wave4_4a.py`. The Lean toolchain is 4.36.0 and the manifest pins Mathlib v4.36.0. [Lean source](../../Collatz/Wave4/CycleArcStability.lean) · [Python replay](../../scripts/wave4_4a.py)

Both commands passed on the final sources. The Lean check took 381 seconds under concurrent load and emitted no warnings. The EOF audit covered all 40 public theorems. Its axiom union was `propext`, `Classical.choice`, and `Quot.sound`. The module has zero placeholders and zero custom axioms. Checked Lean source SHA-256 was `c3e936d08f034471588ceb3558f1423ffaa9d33df3e630a22917300adc7afbbf`.
