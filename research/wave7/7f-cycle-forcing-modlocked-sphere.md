# Wave 7F · Mod-locked gluing, unequal rises and prefix-capped sphere decoding

Both full arc transfers pass modulo **385** at simultaneous incoming depths **71/71** and **70/70**. A primitive 200-circuit unequal-rise word retains the degree-154 common factor and cancels **11551, 12251 and 329009**. Four primitive 60-block words pass both the 215-bit height window and an **85-bit** modular test at squared norm 45. Every bounded integer reported in these searches drops below the floor. A 135-bit test then excludes the entire 57-position prefix schedule. The old scalar gcd is exactly 17 at primes through $10^{41}$, with larger factors unresolved. [Exact search](../../scripts/wave7_7f.py) · [Lean source](../../Collatz/Wave7/CycleForcingModLockedSphere.lean) · [Wave 6F](../wave6/6f-cycle-forcing-sphere-gluing.md)

The ordinary clock counts every halving and every application of $3x+1$. A circuit $(r,f)$ consists of $r$ odd shortcuts followed by $f$ additional halvings. Write $K=\sum r$, $S=\sum(r+f)$, and $D=2^S-3^K$. The input floor is $2^{71}=2361183241434822606848$. We use the published finite verification and the cycle bounds $m\ge92$, $K\ge1.375\cdot10^{11}$. A nontrivial integer cycle requires an exact positive integer return with every intervening state clearing the floor. A rational fixed point or a divisibility test at a proper divisor of $D$ establishes a different predicate. [Bařina](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Hercher, including corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) · [Frozen statement](../../Collatz/Statement.lean)

## 1. Both arcs locked during the lift

Use the two Wave 6F twin ramps, their original five-circuit outgoing prefixes, and
$$
k=2438425051595107335801557824,\qquad
s=3864812267597295609689840565.
$$
Each half has two terminal falls with fixed sum. Each half's final exponent $H$ indexes all its possible transfers modulo an odd modulus, since changing $H$ by a full exponent period leaves both fall powers invariant. For an arc from $x$ to $y$ with affine offset $N_A$, its defect is $2^{S_A}y-3^{K_A}x-N_A$. The search first solves the two complete transfer equations for $(H_A,H_B,x,y)$ modulo the exponent period and modulus. It then lifts strictly inside a surviving branch.

For precision $t\ge1$, the ternary exponent period is $2\cdot3^{t-1}$. Its gcd with the mod-5 period four is two. A specified mod-four phase and a ternary exponent class can therefore be realized together exactly when their parities agree. This extends coordinatewise to independently movable falls with any joint closure predicate on their mod-five powers. A fixed fall budget still requires the resulting class to meet its allowed interval. At modulus 385 the period is 60. For $t\ge2$ the common divisor is six, which gives the stronger starting test $x\equiv-2^{-H}\pmod9$ at the arrival. The script lifts seven base-three digits per lookup, verifies each table is injective, respects the per-half budget, and reevaluates the complete transfers independently at 5, 35 and 385.

**The old relation $x=2y+1$ is obstructed.** If both arrivals are ternary units, that relation forces $x\equiv y\equiv2\pmod3$, so both incoming exponents are even. For $m=169$ the second arc forces $x=y+1\pmod5$ for every phase, giving $(x,y)=(1,0)\pmod5$. The first arc requires $2y=x+C(H_A)$, with $C=(3,0,1,4)$ at phases $0,1,2,3$. This forces $H_A\equiv3\pmod4$. For $m=200$ the first arc always requires $2y=x+2\pmod5$, already impossible on that slice. Exhausting all phases gives respectively 4, 12, 24 joint transfer classes for the old relation at 5, 35, 385 for $m=169$, and zero at all three moduli for $m=200$. None survives parity. This exclusion applies throughout these fixed charts.

**Independent anchors succeed.** We retain the two protected outgoing classes, the slope certificate and their cut bounds. The exact logarithm enclosure gives $y<C=5296673413428764729312537490$, $y<x<3y$ for potential integer closures. For the search we take the smaller range $2y\le x<3y$. At each anchor the outgoing power of two times $3^{70}$ exceeds $3C$, making each mixed representative unique in the applicable window. All tested ramp prefixes satisfy the inherited slope bound. The following results stop at the first successful 70-digit branch and make no global depth-optimality claim.

| $m$ | $(H_A,H_B)\bmod60$ | $(x,y)\bmod385$ | $x$ | $y$ | Exact digits at $x,y$ |
|---:|---|---|---:|---:|---|
| 169 | 0, 0 | 145, 109 | 185860342194386176769112575 | 92930171091276645642067199 | 71, 71 |
| 200 | 0, 19 | 1, 39 | 706125635886882511060892671 | 353062817922452693049884159 | 70, 70 |

| $m$ | Penultimate and last falls, arc $A$ | Penultimate and last falls, arc $B$ | Slots tried at $y,x$ |
|---:|---|---|---|
| 169 | 3512102907332529617928643964, 116304423236851285388687106120 | 29663929263172571906172917118, 91578984097013431374331115700 | 434511, 203549 |
| 200 | 9665518564698830370694254668, 132973203035519997018134019240 | 49830513091971643954183624064, 92808208508247183434644649839 | 9835, 361044 |

| $m$ | First below-floor tick from $x$ | State | First tick from $y$ | State |
|---:|---:|---:|---:|---:|
| 169 | 301 | 1802169269100605267506 | 256 | 1873027407861520541432 |
| 200 | 163 | 2277522662388728811850 | 356 | 2084430057305798037701 |

## 2. Retaining the degree-154 factor under unequal rises

Set $a=3^k$, $b=2^s$, $A=a^2$, $B=b^2$, $q=9709293824$. Alternate rises $k+q,k-q$ and keep the Wave 6F flags $e_i$ on indices $2,4\bmod 8$ and $1,3,5,7,39\bmod50$. With $d_i=7(i\bmod2)+e_i$, assign circuit length $s+d_{i+1}-d_i$. All extra falls are positive. The total signature is $(200k,200s)$ and no proper rotation fixes the rise/length pairs. Every rational valley exceeds $2^{71}$. The first summand of the rotated chronological numerator gives the stronger numerical uniform lower bound $8827789022381274548854228$ at every odd state, by the Wave 6F directed bound on $200(s\log 2-k\log 3)$.

Pair successive circuits at the even cuts. In coordinates $Y_j=2^{d_{2j}}X_{2j}$ their exact transfer is
$$
 B Y_{j+1}= A Y_j+ U E_j+V O_j,
\quad U=3^{k-q}(3^{k+q}-2^{k+q}),\qquad V=128b(3^{k-q}-2^{k-q}).
$$
Here $E_j=1+\mathbf1_{1,2\bmod4}(j)$ and $O_j=1+\mathbf1_{0,1,2,3,19\bmod25}(j)$. At cut zero $d_0=0$. Write $\Phi_{25}(A,B)=\sum_{i=0}^4 B^{5i}A^{20-5i}$. The pair determinant and offset have the factorizations
$$
D=F_{154}D',\qquad N=F_{154}N',\qquad
D'=(B-A)(B^2+A^2)\Phi_{25}(A,B),
$$
$$
N'=U\Phi_{25}(A,B)(A^2+AB+B^2)+V(B^2+A^2)J(A,B).
$$
The degree-20 form $J$ is the 25-term odd weight polynomial divided by $B^4+B^3A+B^2A^2+BA^3+A^4$. The short even polynomial has a factor $B+A$. Applying each short-period identity to the 100-pair sequence gives the two quotients for arbitrary integer $U,V$. In the original variables $F_{154}$ is exactly Wave 6F's degree-144 factor times $(b^2+a^2)(b^8+b^6a^2+b^4a^4+b^2a^6+a^8)$, with $4F_{154}>b^{154}$.

The choice of $q$ makes $3^{k-q}-2^{k-q}$ vanish modulo 11551 and 12251. The ratio $b/a$ has order 25 and 50 at those primes, respectively. The even term of $N'$ vanishes there through $\Phi_{25}$. At 329009 the ratio is one and the sums of the two 100-term boundary weights are 150 and 120. The search checks all 20,563 displacement residues in the chosen $q$ progression at each length shift from zero through seven. Seven is the first shift for which $150U+120V=0$ there. Direct chronological evaluation modulo each $p^2$ reproduces the factored offset.

| Prime divisors of the Wave 6F degree-56 quotient through 50,000,000 | Where they cancel |
|---|---|
| 5, 11, 41, 389, 881, 1662041, 8054951 | Already included in $F_{154}$ upon passing to the degree-46 denominator |
| 17, 151, 11551, 12251, 329009 | Each has valuation exactly one in both $D'$ and $N'$ |

The latter five primes have product **119515648016030003**. This exhausts the primes of $D'$ in this finite range. There is an independent obstruction to integrality at larger factors. Put $T=B^2+A^2$. Modulo $T$, $B^2=-A^2$, so $A^2+AB+B^2=AB$ and $\Phi_{25}(A,B)=A^{20}$. Since $A,B$ are coprime, $N'\equiv U A^{21}B\pmod T$ gives $\gcd(T,N')=\gcd(T,3^{k+q}-2^{k+q})$. Thus the reduced denominator contains a divisor at least $T/(3^{k+q}-2^{k+q})>b^2$.

### What can be evaluated in the old scalar gcd

For the old word, set $c=3^k-2^k$, $t=s-k$ and $P(x)=(x^2-1)(x^4+1)\sum_{i=0}^4 x^{10i}$. Since $2$ is a unit modulo $c$, replacing $3^k$ by $2^k$ gives $g=\gcd(D',c)=\gcd(P(2^t),c)$. The Wave 6F resultant determining its polynomial gcd with a *different* numerator does not evaluate $g$.

Factor $k=2752\cdot101793016187\cdot8704483351301$ and $t=6179\cdot230844346334712457337479$. The script verifies primality of the three large factors using Lucas certificates. Exact modular powers and Euclidean gcds give
$$
\gcd(3^{2752}-2^{2752},P(2^t))=17,\quad
\gcd(c,2^{8\cdot6179}-1)=85,\quad
\gcd(c,2^{50\cdot6179}-1)=1 .
$$
Checking modulo $17^2$ gives $v_{17}(g)=1$. For any further prime $p\mid g$, the order of $3/2$ must contain one of the two large prime factors of $k$. Also $\operatorname{ord}_p(2)$ divides either $8t$ or $50t$. The last two gcds, together with $5\nmid D'$, force that order to contain $230844346334712457337479$. Both orders divide $p-1$, which is even. Consequently
$$
g=17g_*,\qquad
p\mid g_*\ \Longrightarrow\ p\ge46996684566253638579489093537545147 .
$$
We also exhaust the two progressions $p=1+2j\cdot230844346334712457337479\cdot q_i$ through $10^{41}$, with $q_i$ the two large prime divisors of $k$. The progressions contain 2,127,809 and 24,883 positive indices. Sieving out small factors below 3000 leaves 297,713 and 3,502 moduli. Testing the original scalar divisibilities at each remaining modulus excludes every additional prime through $10^{41}$. The function `old_scalar_valuation` evaluates the exact valuation for any supplied prime by lifting to successive prime powers. **The value of $g_*$ is unresolved.** The old reduced denominator is $D'/(151\cdot17g_*)$. Materializing $c$ alone would take more than $10^{26}$ bytes. A bound on possible prime factors does not determine whether $g_*=1$.

## 3. Prefix-first affine sphere decoding

Take the 60-fold signature $(K,S)=60(k,s)$ and the mechanical odd positions $p_j=\lfloor jS/K\rfloor$. At most 44 independently chosen switches move an odd position one place right into a following even position. From the Wave 6F directed logarithm enclosures the cap at this specific cut is
$$
U=8610360760948312615744973983693941768904227471210106495.
$$
There are 79 eligible internal moves with $j\ge1$ in the first 215 shortcut positions. Requiring successive selected odd indices to differ by at least two gives a greedy schedule of 57. An internal move at odd index $j$ adds $-2^{p_j}3^{-j-1}$ to the start modulo $2^{215}$. Thus every early mask has a canonical representative $R$, and $2^{215}>U$ makes it the only possible start in the height window. The code joins sorted half sums with both possible modular carries, checks $2^{71}\le R\le U$, rederives $R$ from the chronological transfer, and replays every ordinary tick in the fixed prefix before searching the corresponding suffix coset.

The full congruence uses weights $2^{p_j}3^{K-1-j}$ and target given by the negative baseline chronological numerator. The modulus for squared norm 41 is $128066994346319291041=31\cdot991\cdot1381\cdot1741\cdot24121\cdot71881$. For squared norm 45 multiply by 155251, obtaining $19882528939260416253406291$ (85 bits). Each factor is trial-certified prime and each product divides $D$ at the actual exponents. The short-vector enumeration uses the Wave 6F integer Fincke–Pohst decoder with its exact de Weger LLL reduction. Fixing $p$ prefix signs consumes $p$ units of squared radius. The remaining sphere search has $t-p$ switch coordinates, with total full-vector squared norm $1+t$ after restoring the fixed prefix and marker. Thus the node counts below are conditional searches with the fixed dimensions removed. Every leaf is reconstructed as a full mask and rechecked modulo the original product. A separate meet-in-the-middle enumeration gives exactly the same suffix masks on every surviving coset in all ten charts.

**Blind placement.** Among all $2^{36}$ choices on the first 36 eligible prefix switches, exactly 15 pass the height window and fixed-prefix replay. Completing those charts with four or eight external switches gives zero modular hits at either norm, with 15 projected nodes per chart across all 15 survivors. All 15 actual integers drop below the floor between ordinary ticks 898 and 1544 inclusive.

**Placement conditioned on a modular completion.** Two exact sparse joins found four further prefixes. The first joins five of 28 switches to six of 29 in $[\lfloor U/4\rfloor,\lfloor U/2\rfloor]$ (46,684,965,600 choices). The second joins six to six in the 16-bin height interval below (178,959,034,800 choices). Each scan gives exactly two prefixes. Each chart repeats its first selected move every 12 blocks and its other selected moves every 20 blocks. For every prime in its product the block ratio $z=2^s3^{-k}$ satisfies $z^{60}=1$ and $z^{12},z^{20}\ne1$, so both geometric sums vanish. These placements deliberately supply a modular completion. All switches in the final chart are independent, and exact enumeration checks whether other completions exist. Coprimality of $k,s$ forces every repetition to span whole base blocks. Translation of the actual displaced odd indices gives least period 60 in all four words.

| Chart | Selected odd indices inside the prefix | Early switches | Sole full mask at each norm | FP nodes at norms 41, 45 |
|---|---|---:|---|---|
| A | 27, 29, 41, 56, 63, 68, 80, 85, 90, 94, 111 | 14 | 0x3ffffffff8 | 29, 59 |
| B | 32, 39, 46, 51, 63, 78, 85, 109, 114, 116, 123 | 14 | 0x3ffffffff8 | 31, 35 |
| C | 1, 3, 8, 39, 54, 63, 73, 97, 104, 111, 116, 121 | 13 | 0x7ffffffffb | 54, 61 |
| D | 5, 25, 29, 32, 39, 63, 80, 82, 111, 126, 131, 133 | 13 | 0x7ffffffffe | 41, 38 |

Mask bits index the early switches in ascending order, starting at bit zero, then the remote switches in their generated order. Each chart has exactly one early mask in the requested window. A and B activate 35 switches, C and D activate 38. Restoring either complete set of coordinates gives the corresponding norm-41 or norm-45 point.

| Chart | Unique bounded integer | First mismatched shortcut index, from zero | First ordinary tick below floor | State |
|---|---:|---:|---:|---:|
| A | 2519309334002346853279953252956285804324190528311548923 | 217 | 1108 | 1684336841670801261547 |
| B | 2978201880887654011566110176469845361709069044163697659 | 216 | 1294 | 2159794446281311432025 |
| C | 3169126679654478263045328641843016623837929947568407673 | 219 | 1070 | 1238677165083975188675 |
| D | 3115827092854104475098504643737087963128528359977363323 | 216 | 1077 | 2055112792710436511917 |

**A stronger height exclusion.** At the tested origin put $L=S\log2-K\log3$ and let $\delta_j$ be the one-place displacement. The exact rational fixed point is
$$
X=\frac{\sum_{j<K} e^{jL/K}\,2^{-\{js/k\}+\delta_j}}{3(e^L-1)}.
$$
The fractions $\{js/k\}$ are the multiples of $1/k$, each repeated 60 times. In bin $[i/g,(i+1)/g)$ its count is $60(\lceil(i+1)k/g\rceil-\lceil ik/g\rceil)$. Bound $2^{-x}$ at the bin endpoints using $\lfloor2^{16}2^{-i/g}\rfloor$, certified by integer $g$th-power comparisons. In the unscaled numerator at most 44 added displacements contribute at most 44 extra units before the common exponential bound. For $0<\ell<L<u<1$ use $1\le e^{jL/K}\le1/(1-u)$ and $\ell<e^L-1<u/(1-u)$. Flooring the resulting endpoints gives necessary inclusive bounds on any **integer** equal to the rational cut.

| Bins | Integer lower bound | Integer upper bound | Targeted prefixes inside |
|---:|---:|---:|---|
| 16 | 3038707410577286504108545322724856990611362057204842185 | 3173309989306405557374395091446106152527741852942128115 | C, D |
| 256 | 3101295823689445849760883994051145094987190159694120432 | 3109770070959361104944531996852056597435899889939464284 | none |

The 256-bin interval also excludes all 15 blind representatives. These bounds apply to the chosen origin across the sparse family and are independent of the observed parity mismatches and floor crossings.

**Exclusion of all 57-position subsets.** The same grid admits an exact geometric sum,
$$
\sum_{j<K}2^{-\{js/k\}}=\frac{60}{2(1-e^{-\lambda})},\qquad \lambda=\log(2)/k.
$$
Using $1/\lambda\le1/(1-e^{-\lambda})\le1+1/\lambda$, this lies between $K/(2\log2)$ and $K/(2\log2)+30$. Allowing 44 switches and the same directed exponential bounds gives the necessary integer interval
$$
[3105531192521262986938876368440314221006699194816240362,\;
3105531192521262986938876440975910103507601931926457126].
$$
Its width is 72535595882500902737110216764. Subtract the lower endpoint, project modulo $2^d$, and test the closed interval from zero to that width. At $d=130$, 35 prefix weights are nonzero, and exactly two projected masks pass. At $d=135$, 36 weights are nonzero and **no** projected mask passes. Every later move has zero weight in this projection. This excludes all $2^{57}$ choices at the designated early positions, restricted to at most 44 moves total across the full word. The result also allows arbitrary eligible forward unit moves after the tested prefix within that same budget.

## Verification and scope

Run from the repository root with assertions enabled.

```sh
python3 -B scripts/wave7_7f.py
lake env lean Collatz/Wave7/CycleForcingModLockedSphere.lean
```

The prescribed Lean command exited zero with zero warnings on Lean and Mathlib v4.36.0. The file contains 16 public theorems, all queried at EOF. Their axiom union is `propext`, `Classical.choice` and `Quot.sound`. The source scan found zero proof placeholders, custom axiom declarations or native decision shortcuts. The proof-audit outcome for these exact statements is **LEAN_CHECKED_EXACT_STATEMENT**. The Bařina verification range enters the interpretation of a floor crossing as external evidence.

The combined Python run exited zero. The sphere run with the independent suffix enumeration also exited zero. The entry point accepts `tails`, `repair` and `sphere`. It uses arbitrary-precision integers for exponents, modular powers, CRT, Euclidean gcds, Gram data, sphere bounds and ordinary orbit states. Directed logarithm bounds and polynomial quotients use exact fractions. LLL reconstructs its unimodular transformation and recomputes Gram data; the decoder checks exact division at every projected node. Two materialized unequal-rise words check the polynomial identities against direct chronological composition. Small wraparound-window examples compare the meet-in-the-middle output to complete mask enumeration.

| Claim | Evidence and limits |
|---|---|
| Exponent lock and concrete ramps | Lean proves the simultaneous parity compatibility criterion for any joint mod-five predicate. It checks all four complete mod-385 transfer equations, exact arrival depths including their first failed digit, and the first ordinary floor crossings. Python determines the old-slice exclusion and finds the representatives. |
| Unequal-rise loop | Lean proves the concrete signature, positive falls, primitivity, periodic rational valleys and all 200 single-circuit equations with a strict floor. It also identifies the paired offset with the chronological circuit offset, establishes common divisibility of numerator and determinant by the degree-154 factor times the five-prime product, and proves the residual obstruction. The prime-power tables and the old scalar-gcd bounds are Python results. |
| Prefix and sphere | Lean connects the early switch coefficients to the chronological dyadic equation, characterizes the full-prefix itinerary, and proves the norm-ball bijection including the representative, window and forward floor predicates. The particular mask counts, Fincke–Pohst exhaustions, cut enclosures and replays are exact Python calculations. |
| Frozen conjecture | The contract remains $\forall n>0,\;\exists k,\;\mathrm{iter}\ k\ n=1$, Git blob `8493dbac3eb4e830238916b64699c6b6aa5cbc23`. None of the searched integers returned to its start above the floor. |

## Wave 8 cycle-forcing priorities

1. **Two cuts.** Keep both mod-385 transfers and impose the next outgoing parity digits at *both* anchors before lifting $H_A,H_B$. Measure how many joint branches survive beyond the two protected five-circuit prefixes and beyond depth 71.
2. **Unequal rises.** For a new paired block, first compute its numerator modulo $T=B^2+A^2$. Seek a construction in which both independent block coefficients contribute there. The present word leaves a denominator divisor greater than $b^2$ in this single component. For the old scalar gcd, an upper bound on the orders or a covering identity for the remaining progressions would address the global question directly.
3. **Sphere placement.** Test the 22 eligible early moves omitted by the greedy spacing rule, or change the early edit family to include left shifts. Derive its own two-sided geometric height interval and require a nonempty 135-bit projection before selecting remote switches. Only then extend surviving prefixes through the next parity mismatch or a second cut and enumerate their norm-41/45 cosets.
