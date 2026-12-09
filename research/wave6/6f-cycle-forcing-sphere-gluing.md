# Wave 6F · Three-tail gluing, quotient repair and affine sphere decoding

The two Wave 5F ramps admit a short exclusion. Nine outgoing circuits at $m=169$, or seven at $m=200$, already force the starting integer above the upper bound for a minimum. Moving the minimum to a terminal cut also fails. A separate primitive 200-circuit rational word repairs modulus 11, has a common factor exceeding $b^{154}/4$ for $b=2^s$, and still has a reduced denominator divisible by 11551 and 12251. The affine sphere decoder recovers all twelve missing norm-37 masks. No positive integer cycle clearing the floor was found. [Lean declarations](../../Collatz/Wave6/CycleForcingSphereGluing.lean) · [Exact experiments](../../scripts/wave6_6f.py)

## Floor and closure

Times on the ordinary clock count $3x+1$ and its next halving separately. A shortcut circuit $(r,f)$ consists of $r$ odd shortcuts and then $f$ extra halvings. $K$ counts odd inputs and $S$ counts shortcut steps. For an anchored parity word with odd positions $p_j$, put

$$
D=2^S-3^K,\qquad N=\sum_{j=0}^{K-1}2^{p_j}3^{K-1-j}.
$$

A nontrivial positive integer cycle requires a positive $D$, divisibility $D\mid N$, the prescribed parity itinerary, a return to the same integer and a minimum at least $2^{71}$. The floor applies at intermediate ordinary times too. The external finite verification and Hercher’s bounds give the search thresholds $K\ge1.375\cdot10^{11}$ and $m\ge92$. The Lean lemma `raw_floor_of_verified_range` explicitly takes the convergence range as a hypothesis. All short signatures below are decoder or polynomial calibrations. [Bařina](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Hercher and corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) · [Frozen statement](../../Collatz/Statement.lean)

## 1. What survives three or four movable falls

The ramp signatures are $m(k,s)$, where

$$
k=2438425051595107335801557824,\qquad
s=3864812267597295609689840565.
$$

For $L=s\log 2-k\log 3>0$, the circuit recurrence gives
$mL=\sum_i\log(1+(1-(2/3)^{r_i})/x_i)<m/x_{\min}$.
An exact rational lower enclosure for $L$ therefore gives
$x_{\min}<C=5296673413428764729312537490$.
At any odd rotation the first summand of $N$ alone gives
$x_i\ge1/[3(e^{mL}-1)]$. An upper enclosure $u>mL$, $u<1$, gives the uniform lower bound $(1-u)/(3u)$. Its integer floors are 10447087600451212483851158 and 8827789022381274548854228. This lower bound covers every allocation and every odd rotation. Intermediate states on a fall exceed its arriving valley. [Wave 5F ramp construction](../wave5/5f-cycle-forcing-lattice-gluing.md)

**Joint arrival condition.** Write the redistributed falls as $f,g,h$. At fixed $f+g+h$, only the coefficients proportional to $2^f$ and $2^{f+g}$ change in the word numerator. The theorem `three_tail_sensitivity` gives both coefficients for arbitrary intervening words. For adjacent arriving cuts, let the last rise have length $r$, the final fall $H$, the previous fall $P$, and the final integer $x$. An integer penultimate valley would equal $2^r(2^H x+1)/3^r-1$. Consequently, for $h$ at most the previous rise length, $h$ digits at that earlier arrival require

$$
 3^{r+h}\mid 2^{P+r}(2^H x+1)+3^r(1-2^P).
$$

If $v_3(2^H x+1)=d<r$, the right side has valuation exactly $d$, for every $P$. This explains why a pair of independently moved modular reference residues can look promising even after joint integer gluing is impossible. The theorem `linked_terminal_digits` proves this divisibility directly from two actual circuit fits.

| Wave 5F seed | $m=169$ | $m=200$ |
|---|---:|---:|
| Unique bounded integer | 38685626227676764676873471 | 38685626228498017459846655 |
| Digits at cut 0 | 60 | 61 |
| Two-fall lifts with / without the old slope certificate | 7 / 70 | 21 / 70 |
| Three-fall reference allocations | 3,003 | 4,186 |
| Four-fall reference allocations | 79,079 | 129,766 |
| Best minimum of the two local depths with the penultimate fall changed | 61 | 61 |
| First ordinary tick below $2^{71}$ | 278 | 206 |
| State at that tick | 1873433906082689792677 | 1440665158077096079001 |

The grids fix the old 58-digit reference classes. Their exponent period is $2\cdot3^{57}$. Each tail is at least two. One fall absorbs the slack. In four tails the extra free fall advances from its reference value in multiples of the same period. Stars and bars independently gives the counts in the table. The preceding cut’s reference depth compares its incoming residue to its old value. Zero grid points pass the exact linked terminal test. Transporting the first cut through the actual four outgoing circuits produces depths 94 and 101 since the numerator difference gains exactly 34 and 40 powers of three. Counting those digits again would overstate agreement.

**Alternative cuts exclude the whole terminal simplex.** Before the edited tail, the prefix has $K_i$ rises and at most $2i+1$ falls, including every allowed one-place boundary displacement. Since $3^{12}>2^{19}$ and $7K_i\ge12(2i+1)$, every such noninitial valley exceeds the starting valley. Any remaining prospective minimum lies just before a terminal rise $r_i$ with $2^{r_i}>C$. Its dyadic condition $2^{r_i}\mid x_i+1$ already excludes $x_i<C$. At cut 0 a prefix with coefficients $A,B,c$ requires $x\equiv-cA^{-1}\pmod B$. Across the overfamily allowing *every* early flag after circuit four, the least residues are

| $m$ | Prefix rises (base fall 2) | Flag cases | Smallest residue |
|---:|---|---:|---:|
| 169 | 8,8,9,9,10,11,12,14,17 | 32 | 239860764768383133445512915901695 |
| 200 | 9,9,11,11,12,14,17 | 8 | 98652469985384945066559880703 |

Both exceed $C$ even with no endpoint-parity constraint. This closes all 70 previously uncertified two-tail lifts at each circuit count and all positive redistributions among the last three or four falls of these ramps, including those outside the 58-digit grids. The upper bound is on a *minimum*. The alternate-cut argument is necessary to use it at cut 0.

**New bounded residue trials.** For each ramp, 8,192 consecutive slots on its five-circuit dyadic class supplied 5,461 units modulo 3. Exponent lifting and the available fall budget determine the best final-arrival depth for each trial within the scanned fall interval. Its upper endpoint reserves six steps of the two-fall budget, and its lower endpoint enforces the slope certificate. The mixed modulus exceeds $C$. The three- and four-tail allocations of each winning start have an all-valley slope certificate. Raw replay of every one of the 10,922 units stopped at its first below-floor state.

| $m$ | Best integer and local depth | Three final falls | First below-floor tick and state |
|---:|---|---|---|
| 169 | 38685775015692501557501183, **70** | $(3, 1894175324399275408956121262, 239165264179970542878163661632)$ | 273, 1665280987963986006554 |
| 200 | 38742916479388350846549503, **68** | $(3, 3529658124396642769835353217, 281747785076041012007821194586)$ | 332, 2284744008292733694160 |

For the four-tail versions use $(3,3,P-1,H)$ in place of $(3,P,H)$, transferring one halving from $P$ to the formerly fixed preceding fall of two. The first failed digits are 71 and 69. These depths describe partial incidence with a terminal suffix. Neither integer follows the complete proposed word.

### Independent arrivals on two different ramps

A second four-fall construction keeps both total signatures and changes the rises. Split each word into $n_A+n_B=84+85$ or $100+100$ circuits. The halves have signatures $(n_Ak,n_As+1)$ and $(n_Bk,n_Bs-1)$. Each half has two variable terminal falls with a fixed sum. Changing the final fall in one half preserves the other half’s incoming exponent. After five protected circuits, rises start at a base of eight and distribute the remainder geometrically in ratio $5/2$.

Every internal prefix slope is at least one. The total slope of the first half exceeds $1/3$ and that of the second exceeds one. With positive affine offsets, a hypothetical closed orbit at the two cuts obeys $y<x<3y$. The minimum is $y$, so both cuts are below $3C$, while the signature-wide lower bound above still applies. At each cut the mixed modulus exceeds $3C$. Both candidate integers are uniquely identified within the relevant height range.

The sampled targets obey $x=2y+1$, a search choice. The two incoming exponents vary independently. Among 131,072 dyadic slots per signature, two pairs at $m=169$ and one at $m=200$ passed at least 65 digits at both cuts. The best pairs by minimum depth, with sum of depths as tiebreaker, were

| $m$ | Bounded integers $(x,y)$ | Exact incoming depths $(x,y)$ | Full forward arc defects modulo 5, $A,B$ | First raw floor crossings, $x,y$ |
|---:|---|---|---|---|
| 169 | 77379845013380273227282943, 38689922506690136613641471 | **67, 66** | 1, 1 | 111, 301 |
| 200 | 78110845541482128720952319, 39055422770741064360476159 | **65, 65** | 2, 3 | 114, 415 |

Here an arc defect is $2^{S_A}y-3^{K_A}x-N_A$ on the first half, with $x,y$ exchanged on the second. A single nonzero defect excludes the pair. In the first row the incoming falls at $x,y$ are respectively 120461877153056953142144397030 and 80463611308424008909394040252. In the second they are 129898819281959943276112223196 and 91360136976606276882946018908. The Lean theorem `twin_ramp_arrival_depths` checks the first nonzero digit in all four cases. The script emits both compensating falls and first below-floor states.

Each signature had 43,690 unit pairs in the sample. All 87,380 raw start replays per signature hit the floor. A further nine-word test at each winner varies only three falls. Change the final falls of the halves by $i,j\in\{-1,0,1\}$ and change the penultimate fall of the first half by $-i-j$. Both exponents move independently at fixed total length. The program checks all internal slopes, positivity, and both depths in all nine cases. Changing either exponent by one erases that arrival’s first ternary digit while leaving the other depth unchanged if its exponent is fixed. This neighborhood is centered on the independently found four-fall allocation.

## 2. Seven simultaneous cancellations in the quotient

Set $a=3^k, b=2^s, c=a-2^k$ for the giant pair above. Mark the boundaries $i=2,4\pmod8$ and $i=1,3,5,7,39\pmod{50}$. Let $e_i$ be their union indicator. Give circuit $i$ the fall $s-k+e_{i+1}-e_i$. The supports are disjoint by parity, so $2^{e_i}=1+\mathbf1_8(i)+\mathbf1_{50}(i)$. The resulting word has least circuit period 200 and every rational valley exceeds $2^{82}$.

Let $H_j(u)=\sum_{i<j}u_i b^i a^{j-1-i}$,
$z=(b^2+a^2)(b^4+a^4)$, and
$q=\sum_{i=0}^{24}b^{2i}a^{48-2i}$. Then

$$
 Q=D/F=(b^{50}-a^{50})z,\qquad R=N/(cF)
 =qH_8(1+\mathbf1_8)+zH_{50}(\mathbf1_{50}).
$$

The original $F=D/\operatorname{lcm}(b^8-a^8,b^{50}-a^{50})$ is unchanged and $4F>b^{144}$. Indeed $b^8-a^8=(b^2-a^2)z$, $b^{50}-a^{50}=(b^2-a^2)q$, and $q\equiv a^{48}\pmod z$ by grouping terms in fours. Since $\gcd(a,b)=1$, $\gcd(q,z)=1$. At the unmarked cut 0 the exact rational valley is $cR/Q$.

| Prime dividing $Q$ | Old $N/F\bmod p$ | Repaired $N/F\bmod p$ |
|---:|---:|---:|
| 5 | 0 | 0 |
| 11 | 7 | 0 |
| 17 | 0 | 0 |
| 41 | 15 | 0 |
| 151 | 141 | 0 |
| 389 | 376 | 0 |
| 881 | 92 | 0 |
| 11551 | 9678 | 4189 |
| 12251 | 418 | 7890 |

These are all prime divisors of $Q$ through 20,000. Each has valuation one in $Q$, checked modulo $p^2$. The seven zeros remove the entire corresponding prime factors. Five cancellations are new, at 11, 41, 151, 389 and 881. The old word already canceled 5 and 17. At 11 the old *unreduced* numerator was 3. Division by $F$ accounts for the old quotient residue 7. Lean proves common divisibility by the seven-prime product 1983800176765 and excludes every integer at the repaired cut modulo 11551.

**Optimality in a specified cube.** Allow any subset of the four even classes modulo 8 and any subset of the 25 odd classes modulo 50. The additive polynomial across the cube is $2^{e_0}N/F$ because toggling class zero can mark the starting cut. The multiplier is a unit at every tested prime, so its presence preserves every zero test. An exhaustive 14/15 split joins all $2^{29}=536870912$ masks. For each of the nine possible eight-prime subproducts in the table, exactly the same twelve masks pass, and all twelve have a period dividing 40 or 100. The displayed primitive mask attains seven. Thus seven is the exact maximum count among these nine primes over this cube of primitive words. This result leaves other periods, unequal rises and larger primes open.

There is also an obstruction covering *all* equal-rise fall patterns at this signature. Every integer valley satisfies $2^k\mid x_i+1$, hence $x_i\ge2^k-1$. The universal minimum bound in §1 gives $x_{\min}<C<2^{100}$, whereas $k>100$. No redistribution of the falls at these equal rises can give an integer loop, even if it passes every tested prime.

**How much denominator survives.** The chronological numerator has a further homogeneous common factor

$$
G=(b^2+a^2)(b^8+b^6a^2+b^4a^4+b^2a^6+a^8).
$$

Write $A=Q/G=(b^2-a^2)(b^4+a^4)(b^{40}+b^{30}a^{10}+b^{20}a^{20}+b^{10}a^{30}+a^{40})$ and $B=R/G$. Exact polynomial division gives degrees 46 and 45. Their univariate resultant at $a=1$ has absolute value 1846881. A separate fraction-free determinant of their $91\times91$ Sylvester matrix reproduced 1846881. Homogenizing the integral resultant identity bounds the numerical gcd by that integer because $A$ is monic in $b$, hence $\gcd(A,a)=1$. Evaluating both forms modulo the resultant gives $\gcd(A,B)=151$, and $151\nmid c$. Consequently the exact symbolic reduced denominator is

$$
 \boxed{\displaystyle\frac{A}{151\gcd(A,3^k-2^k)}}.
$$

The final scalar gcd remains unevaluated. With $b=2^s$, $G>b^{10}$, so $FG>b^{154}/4$. The directed logarithm enclosure gives $2^{-93}<(b-a)/b<2^{-92}$. In particular $A>(b-a)b^{45}$, $c<b$, and $A<10 b^{46}2^{-91}$. The surviving denominator lies strictly between

$$
 2^{173916552041878302436042825324}
 \quad\text{and}\quad
 2^{177781364309475598045732665896}.
$$

Full integer gcds in the two *polynomial calibrations* $(k,s)=(3,5),(41,65)$ independently reproduce the formula $A/\gcd(A,cB)$, with denominator bit lengths 230 and 2988. The script emits both full decimal integers. The giant result uses exact factors, valuations and bounds. Its decimal expansion and its final scalar gcd were not computed.

## 3. Exact affine sphere enumeration

Fixing the marker at 1 gives the translate with coordinates $2z_i-1$. When a weight is a unit modulo $M$, eliminate its coordinate from the congruence and translate the resulting rank-$t$ kernel by a particular solution. Otherwise keep the scaled residue coordinate $Q(\sum w_iz_i-T+jM)$ with $Q=1+\lfloor\sqrt{t+1}\rfloor$. The remaining squared-radius budget is $t$. Each of the first $t$ coordinates is odd. A point in this ball must therefore have all those coordinates in $\{-1,1\}$ and residue zero. The full squared norm, including the marker, is exactly $t+1$. The Lean bijection works also for even moduli and does not cancel a factor of two modulo $M$.

The implementation reduces the integer row basis with the Wave 5F de Weger reducer. Let $d_i$ be the determinant of the first $i$ rows’ Gram matrix, with $d_0=1$. At level $i$ let $C_i$ be the scaled affine offset after choosing later coefficients, and let $U$ be the remaining squared budget times $d_{i+1}$. Fincke–Pohst enumerates **every** integer $z_i$ satisfying

$$
 |C_i+z_i d_{i+1}|\le \operatorname{isqrt}(d_i U).
$$

The child budget is $(d_iU-(C_i+z_i d_{i+1})^2)/d_{i+1}$. Every division checks its remainder. A nearest-plane translation centers the initial coset. The implementation packs signed offsets into a Python integer after bounding each coordinate’s magnitude from the projected budget and all later coefficient bounds. The bias and width leave room on both sides, so updates cannot carry into adjacent fields. Each leaf reconstructs its actual vector and rechecks the original congruence.

### Norm-37 acceptance benchmark · decoder calibration only

Here $(K,S)=(190537,301994)$, $t=36$ and $M=15661\cdot714517$. Bit zero denotes the first switch in Wave 5F ordering. The two lists agree exactly with independent meet-in-the-middle enumeration of the respective $2^{36}$ cubes. Individual LLL rows still decode zero masks in both. The circuit chart visited 19,551,739 projected nodes after 370 LLL swaps. The parity chart visited 28,163,112 after 350 swaps.

| Chart | Complete affine sphere output in hexadecimal |
|---|---|
| 169-circuit chart | 1d53d51b0, 5394549b5, 87db06e5b, a0c884435, a42fa4c51, d2073860a |
| Dispersed parity chart | 5c0b1a5c9, 95a4976b4, d13ff43be, d2f538143, dfb5975fd, f3acb6c72 |

### Astronomical signatures

The base word has odd positions $\lfloor jS/K\rfloor$. Each switch moves one selected odd bit one step into the following even slot. Nonadjacent selected indices keep the edits disjoint. On any rotation to an odd input the $j$-th odd displacement is at least $jS/K-2$. Each summand of the rotated numerator is therefore at least $3^{K-1}/4$. For $0<L=S\log2-K\log3<u<1$, **every odd state** is at least $K(1-u)/(12u)$. The code checks the floor before decoding. The initial circuit count is $S-K$ and each switch removes at most one circuit. The smallest circuit-count lower bound across the table is 965384991651. The smallest all-odd height lower bound is 12753138957064259042726, already above $2^{71}$.

| Base $(K,S)$ or index | Multiplier | Switches | $M$ | Bits | All modular masks | Enumeration nodes |
|---|---:|---:|---:|---:|---|---:|
| (137528045312, 217976794617), index 23 | 12 | 38 | 495791820583085845 | 59 | 0x0 | 1,056,392 |
| (11571718688839, 18340740190704) | 1 | 32 | 460809938123 | 39 | none | 385,830 |
| same | 4 | 39 | 19290141722398098729085 | 75 | none | 73,274 |
| (31150961018190238869556, 49373105075258054570781), index 45 | 12 | 40 | 53863284802264486409315 | 76 | none | 309,747 |
| index 53, the pair in §1 | 12 | 40 | 187262418731180201045 | 68 | 0x0 | 1,152,595 |
| index 53, periodic edits | 60 | 40 | 128066994346319291041 | 67 | 0x0, 0x80010002, 0x810040101, 0x890050103 | 78,718 |

Each listed modulus is a product of distinct trial-certified primes. The script verifies $2^S\equiv3^K\pmod M$ at the actual multiplied exponents. Multiplying the convergent signatures supplies the displayed larger prime products. The 39-bit row tests the unmultiplied 11.57-trillion signature.

For the last row the six primes are 31, 991, 1381, 1741, 24121 and 71881. Over 60 base blocks, move relative odd index 1 in the blocks $0\bmod12$, and index 6 in the blocks $0\bmod20$. The two geometric sums vanish at all six primes. The four masks have least block periods 1, 20, 12 and 60. Coprimality of the base signature forces any repetition to use whole base blocks, and translation of the actual edit set determines the period. The last mask is a primitive **word** with 85583232960131296433296964457 circuits. Its certified all-odd height floor is 1076295095118539076968121723577492205161955075885685071.

A dyadic prefix excludes every modular hit in the table. At this particular origin $p_j\le jS/K+1$, so $N\le (2K/3)\,2^S$. For a directed lower enclosure $0<\ell\le L$ the value at the tested cut is at most $2K(1+\ell)/(3\ell)$. This justifies the rejection even when the origin is above the minimum. On the primitive 67-bit hit the least 215-bit dyadic representative is 38391170151708209175076144967711371228508558401806530351057140105. The upper cap is 8610360760948312615744973983693941768904227471210106495.

## Verification and evidence boundary

From the repository root, run

    python3 -B scripts/wave6_6f.py
    lake env lean Collatz/Wave6/CycleForcingSphereGluing.lean

The prescribed Lean command exited zero on Lean and Mathlib v4.36.0, with zero warnings. All 20 public theorems have EOF axiom queries. Their dependency union is `propext`, `Classical.choice` and `Quot.sound`. The source contains no proof placeholders, declared axioms, or native decision shortcuts. The proof-audit outcome for the formal statements is **LEAN_CHECKED_EXACT_STATEMENT**.

The full Python run exited zero after all three experiments. The entry point also accepts **tails**, **repair** and **sphere**. It checks stars-and-bars counts, observed first crossings, exact quotient identities, independently recomputed prime residues, LLL Gram data and affine enumeration leaves. Thirty-six small decoding fixtures exercise signed weights, composite moduli, zero targets and nonunit weights against brute force. A separate exhaustive cross-check also matched all 2,079 three-weight cases with weights drawn from $\{-2,0,3\}$, all moduli from 2 to 12, and every target residue. Large exponents use modular exponentiation and directed rational inequalities. The full giant determinant is never allocated.

| Claim | Scope and evidence |
|---|---|
| Gluing and range compatibility | Lean proves the fixed-length sensitivity and the two-cut necessary equations from actual circuits. It checks the short-prefix exclusion for every allowed early flag, the two original first floor crossings and the new twin-ramp incoming depths. The common cap and the family-wide alternative-cut argument use the exact inequalities above. |
| Primitive repaired rational loop | Lean proves the rotated floor and recurrence, absence of proper circuit rotation, full rational parity itinerary, the same giant common factor, both quotient identities, common divisibility by the seven-prime product and nonintegrality at 11551. Exact polynomial arithmetic and the exhaustive defect cube establish the further degree-10 factor and optimal seven-prime score. |
| Sphere | Lean proves the centered-mask equivalence, uniqueness of the decoded binary mask and its exact squared norm. Exhaustiveness for the particular fixtures is a Python result from the projected-ball enumeration. The 36-switch cases have a second complete enumeration. |
| Frozen conjecture | The frozen statement has Git blob 8493dbac3eb4e830238916b64699c6b6aa5cbc23. These exclusions concern specified periodic words. The positive-integer convergence conjecture remains open. |

## Wave 7 cycle-forcing priorities

1. Impose both full arc transfers modulo 5 while lifting the two independent terminal exponents. Retain the verified height caps and outgoing prefixes, and measure the largest simultaneous depth among pairs that actually pass both transfers.
2. Break the seven-prime ceiling by allowing unequal rises within a fixed-length period block. Require a quotient identity preserving $FG$ or a comparably large factor, then test 11551 and 12251 before larger primes.
3. Place editable coordinates *inside* the dyadic prefix of the 67-bit primitive fixture. First require the actual per-cut height cap, then enumerate the surviving affine cosets at squared norm 41. Record the first primitive word that passes both the prefix and product tests.
