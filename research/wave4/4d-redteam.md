# Wave 4D · Barriers, hidden basins, and the disproof search

**Two adjacent circuits with bounded first fall have sharp asymptotic log-height exponent $\delta=\log_2 3$.** Every finite prescription of positive rises and falls occurs on positive integers, including arbitrarily long rises. The cost is the least odd cofactor of the initial valley. Lean computes its exact residue class. The sharp asymptotic exponent uses an external, ineffective theorem on the powers of 2 and 3 dividing a quadratic. There is no numerical cutoff from that argument.

The signed rewrite loop uses the missing swap three times. The positive rewrite system rules out the entire Wave 3D reset-color family in every dimension, and the shared conversions alone force a quadratic lower bound on any natural score strict on that swap. The 6,557-valley ghost fails an endpoint-capped two-rise test at seven ternary digits. A positive-offset control follows a geometric survivor fit to within 0.51% for seven measured stages and retains 12,174 permanent survivors out of 100,000. The enlarged cycle and escape searches produced no witness to $\neg\,\mathrm{Collatz.Conjecture}$. [Lean declarations](../../Collatz/Wave4/Wave4RedTeam.lean) · [Exact experiments](../../scripts/wave4_4d.py)

## 1. Which rewrite barriers survive the controls?

In printed words, digits run most significant first, $f,t$ encode binary zero and one, and $L,R$ are the boundaries. Lean stores the digits in the reverse order. A dynamic step on a binary numeral followed by normalization back to binary fixes a particular rewrite trace. Yolcu, Aaronson and Heule’s unary impossibility result and their binary–ternary termination equivalence concern different rewrite systems. The following obstructions use the repository’s actual binary–ternary constructors. [Yolcu, Aaronson and Heule](https://arxiv.org/abs/2105.14697) · [Repository encoding](../../Collatz/Wave2/AdaptiveDescent.lean)

| Control and start | Shortcut return, with final state repeated | Local steps | $f2\to1f$ |
|---|---|---:|---:|
| $3n-1,\;17$ | 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34, 17 | 45 | 3 |
| $5n+1,\;13$ | 13, 33, 83, 208, 104, 52, 26, 13 | 21 | 1 |
| $5n+1,\;17$ | 17, 43, 108, 54, 27, 68, 34, 17 | 20 | 0 |

The signed trace uses $f0,f1,f2,t0,t1,t2$ respectively $5,7,3,4,5,3$ times, $L0,L1,L2$ respectively $3,2,2$ times, $fR\to R$ four times and $tR\to1R$ seven times. The 5-map has **quinary** conversion digits. In addition to its two boundaries, the trace from 13 uses $f0,f1,f2,f3,f4,t1,t3,L0,L1,L3$. The trace from 17 uses $f0,f1,f3,f4,t2,t3,L0,L1,L3$. Some right-hand sides differ from the ternary system. The script checks the value after every conversion and prints all multiplicities.

**The even boundary changes the answer.** In any preorder, weak decrease on all nine conversions and the even boundary, together with strict decrease on $f2$, forces failure of weak decrease on at least one of the seven listed **signed** odd-boundary contexts. Chaining the 45 inequalities gives a strict self-inequality otherwise. With the even boundary removed, the very system proposed as an obstruction admits a strict lexicographic ranking on all its rules. Its coordinates are $v_2(\mathrm{value}(w)-1)$ (zero at zero by convention) and the existing conversion weight. Conversions preserve the value and reduce the second coordinate. A signed odd update divides the power of two in $\mathrm{value}(w)-1$ by two. Any successful positive relative proof must distinguish the signed boundary at a concrete context. Strict decrease on the positive odd boundary is a separate question. [`minus17_boundary_obstruction` and `minus_odd_and_conversions_strict`](../../Collatz/Wave4/Wave4RedTeam.lean)

**Two independent obstructions hold on the positive system.**

- Let a scalar score be built by composing arbitrary natural-valued digit functions on a base value $z$. If the binary-one function $t$ is strictly increasing, weak orientation of all eleven rules precludes strict $f2$. Indeed the even boundary and the chain $t(f(z))\le 2(z)\le t(z)$ force $f(z)=z$, where $2$ denotes the ternary digit function. The leading-zero rule, $f1$, and $t(z)\ge z$ give $1(z)\ge t(z)$. The even rule in the context of $1$ and strict $f2$ give $2(z)>f(1(z))\ge1(z)$, contradicting $2(z)\le t(z)$. All scalar natural affine interpretations are covered, including zero slopes. When the binary-one slope is zero, appending that digit erases the strict comparison. The formal affine corollary is `no_scalar_affine_relative_f2`. [`no_scalar_relative_f2`](../../Collatz/Wave4/Wave4RedTeam.lean)
- The four-letter blocks $fftt$ and $0121$ exchange order under 16 internal swaps. Four swaps use $f2$. Crossing $m$ copies with $n$ copies forces a score drop of at least $4mn$ for any natural-valued score weak on conversions and strict on $f2$ in context. The words have $4(m+n)$ letters. This excludes every globally linearly bounded natural score, including any finite-state additive score with bounded transition and boundary costs. The argument allows any number of states. Unrestricted multidimensional natural matrices can have faster growth. [`f2_quadratic_grid` and `no_linear_f2_rank`](../../Collatz/Wave4/Wave4RedTeam.lean)

**The whole Wave 3D reset-color family.** A digit $e$ acts on score $s$ and finite state $q$ by $(s,q)\mapsto(K_e s+c_{q,e},\mathrm{color}(e))$, with positive integer multipliers and natural transition costs. Weak-11, strict-$f2$ orientation is impossible in this family in **every dimension**. The shared swaps force a common binary multiplier $b$ and a common ternary multiplier $a$. The odd boundary forces $a\le b$. When $b=1$ the quadratic obstruction applies. When $b\ge2$, strict $f2$ and the positive odd rule force a positive score at the binary numeral for 5. Every numeral beginning with binary $101$, with $m$ trailing digits, then scores at least $b^m$. Let $M$ bound the costs, choose $j=M+4$, and take $q=\lfloor5\cdot2^{4j}/3^{2j}\rfloor$. The numeral $2^{2j}(q+1)-1$ has at most $3j+3$ stored binary digits. After $2j$ odd updates and binary normalization its endpoint $3^{2j}(q+1)-1$ lies in $[5\cdot2^{4j},6\cdot2^{4j})$. Its score is at least $b^{4j}$, exceeding the initial bound $Mb^{3j+3}$, although every step is weakly decreasing. Here the reset depends only on the digit and the multiplier is independent of the entering state. Matrices with unrestricted mixing between coordinates remain open. [`relative_multiplier_rigidity` and `no_reset_color_relative_f2`](../../Collatz/Wave4/Wave4RedTeam.lean)

## 2. Exact height cost and the two-circuit exponent

Write $x_i+1=2^{k_i}d_i$, where $d_i$ is odd. The circuit equation is $2^{\ell_i}x_{i+1}+1=3^{k_i}d_i$. For a list of positive rises and falls, start at its end with $v=1,T=1$, representing an arbitrary odd terminal valley. Working backwards, at a block $(k,\ell)$ set

$$
 M=2^{\ell+T},\qquad D=\big[(3^k)^{-1}(2^\ell v+1)\big]_M,\qquad
 v\gets 2^kD-1,\qquad T\gets T+k+\ell .
$$

Here brackets take the least nonnegative residue. The final $v$ is positive. The allowed starts are **exactly** $v+2^Tj,\ j\ge0$, with $T=1+\sum_i(k_i+\ell_i)$. At the first block the cofactors are **exactly** $D+Mj$, with $D$ odd and $0<D<M$. This holds for maximal circuits on the actual shortcut path and includes the final odd bit. For three rises of length 16, each followed by a fall of length 1, the least cofactor is 16,871,999,295 modulo 68,719,476,736. The least start is 1,105,723,345,797,119. The modulus gives the spacing. The residue gives the actual cost of a particular prescription. [`multi_circuit_realizability` and `exact_first_cofactor`](../../Collatz/Wave4/Wave4RedTeam.lean)

**Realization does not imply near-saturation of $\delta^r$.** For a path with total rise length $K$ from $x$ to $z$, the kernel proves $2^K(z+1)\le3^K(x+1)$. If $K\le a k_1$, its log-height ratio is at most $1+a(\delta-1)$. In particular any prescribed pair of equal positive rises has ratio at most $2\delta-1<\delta^2$, at every admissible cofactor. A separate asymptotic argument gives a sharp answer even when the two rise lengths vary independently. [`chain_growth`, `comparable_rises_log_bound`, and `equal_rise_pair_gap`](../../Collatz/Wave4/Wave4RedTeam.lean)

### A sharp asymptotic bound from the part supported on 2 and 3

Fix $B\ge1$. For every $\varepsilon>0$ there is a constant $C_{B,\varepsilon}$ such that all two-circuit paths $x\to y\to z$ whose **first** fall is at most $B$ satisfy
$$
 z+1\ \le\ C_{B,\varepsilon}(x+1)^{\delta+\varepsilon}.
$$
The second fall may be arbitrarily long. Along paths with two prescribed fixed falls (including 1 and 2), the large-start limsup of $\log(z+1)/\log(x+1)$ equals $\delta$, even if both rises must tend to infinity.

**Upper bound.** Let $k,h$ be the two rises, $b$ the first fall, $U=x+1=2^k d$ and $t=2^b y+1=3^k d$. Put $c=2^b-1>0$. Then $t+c=2^b(y+1)$ is divisible by $2^{b+h}$. Hence $P=2^{b+h}3^k$ divides $t(t+c)$, and is supported entirely on $\{2,3\}$. Bugeaud, Evertse and Győry’s Theorem 2.1(i) applies to the separable integer polynomial $X(X+c)$, of degree two. For every $\eta>0$ it bounds its $\{2,3\}$-part by $C_{B,\eta}t^{1+\eta}$, after taking the maximum over the finite list of shifts. The theorem’s constants here are ineffective. [Bugeaud–Evertse–Győry, Theorem 2.1(i)](https://arxiv.org/pdf/1708.08290#page=3)

Since $t=(3/2)^kU\le U^\delta$,
$$
 (b+k+h)\log 2\le \log U+\eta\log t+O_{B,\eta}(1)
                 \le (1+\delta\eta)\log U+O_{B,\eta}(1).
$$
Finally $z+1\le(3/2)^{k+h}U$. Choosing $\eta$ sufficiently small gives the assertion. In particular $2^{b+h}\le C_{B,\eta}\,d\,t^\eta$, quantifying the cost in the first cofactor of a large successor rise. Lean checks the polynomial divisibility and the transfer of an explicit divisor bound into a log-height budget. The analytic bound on the polynomial is an external paper input. [`consecutive_rise_divisor` and `two_circuit_log_budget`](../../Collatz/Wave4/Wave4RedTeam.lean)

**Sharpness.** For any $k,h$ and fixed falls $b,c'$, use the least start from the realization theorem. Then $U\le 2^{k+h+b+c'+1}$. The two exact endpoint equations give $2^{b+c'}(z+1)\ge(3/2)^{k+h}U$. Let both rises tend to infinity. Dividing logarithms gives a lower limit at least $\delta$ and the upper bound gives the reverse inequality. More generally, grouping a fixed number $r$ of circuits into pairs gives a limsup upper bound $\delta^{\lceil r/2\rceil}$ for bounded falls. This last bound has no claimed sharpness for $r>2$. Allowing $B$ to grow changes the polynomial and loses the uniform constant. The quadratic asymptotic argument alone gives no effective all-height certificate. The explicit two-circuit bound below uses an additional published theorem.

For the least start with fixed falls, the same inequalities give $\log_2 U=K+o(K)$, hence $\log_2 d=h+o(k+h)$ as $K=k+h\to\infty$. For equal large rises this pins the least first cofactor to $2^{h+o(h)}$. Lean also checks the reverse finite gain inequality $2^{K+\sum\ell_i}(z+1)\ge3^K(x+1)$ and a least-start sandwich for arbitrary $k,h>0$ at falls $(1,1)$. [`chain_growth_lower` and `least_pair_sandwich`](../../Collatz/Wave4/Wave4RedTeam.lean)

There is a weaker **effective** saving. Theorem 2.2 of the same paper gives a computable $0<\kappa_B<1/2$ with $P\ll_B t^{2-2\kappa_B}$. The preceding algebra gives exponent $\delta^2-2\kappa_B\delta(\delta-1)$, with an effectively computable multiplicative constant. Numerical values of that constant and $\kappa_B$ were not evaluated here. [Bugeaud–Evertse–Győry, Theorem 2.2](https://arxiv.org/pdf/1708.08290#page=3)

**An explicit bound valid even at small heights.** For every positive integer path of two circuits whose first fall $b$ is between one and six, including every first fall requested here,
$$
                  (z+1)^4\ \le\ (x+1)^9 .
$$
Write $e=(y+1)/2^h$. The two numbers $2^{b+h}e=t+2^b-1$ and $3^k d=t$ differ by one of $1,3,7,15,31,63$. Bennett, Filaseta and Trifonov, Theorem 2.1 for primes 2 and 3, gives $\max(d,e)>t^{0.285}$ unless the first number is at most 1,000 or the pair appears in its finite exception table. None of its absolute differences is in that six-element set. In the small alternative $x+1\le t\le1000$, and Lean checks the bound for every two-circuit path starting at $x\le1000$. In the large alternative $t^{57}\le(de)^{200}$. Lean proves this pointwise cofactor inequality implies the displayed bound. In log terms the exponent before rounding is $\delta+(143/200)\delta(\delta-1)<9/4$, using $3^{41}<2^{65}$. Python independently checks all 435,968 eligible starts with $t\le1{,}771{,}561$, covering the entire height of the published exceptional table. This explicit all-height result uses the cited theorem. Its finite cases and the implication from the cofactor inequality are kernel-checked. [Bennett–Filaseta–Trifonov, Theorem 2.1](https://people.math.sc.edu/filaseta/papers/BFTpaper0207.pdf#page=4) · [`cofactor_separation_nine_fourths` and `small_pair_nine_fourths`](../../Collatz/Wave4/Wave4RedTeam.lean)

**Cross-check against Track 4A.** Its stronger, paper-only argument permits arbitrary falls for each **fixed** circuit count $r$. We checked the exceptional-subspace step. On a subsequence where all intermediate valleys diverge, each additive error in the expanded recurrence is $o(U)$ relative to its leading term $U$. After restriction to a minimal rational subspace, $U$ stays independent of a basis of the error coordinates. Replacing $U$ by the sum at the 2-adic place preserves independence. Dividing the integer coordinate vector by its gcd can only reduce the product of local norms, so Schlickewei’s primitive-vector theorem still gives a contradiction. If an intermediate valley stays bounded, take a constant subsequence and use the deterministic suffix and shorter prefix. This proves $\sum k_i\le\log_2(x+1)+o_r(\log(x+1))$ on paper. Together with the exact least-start progression, for fixed $r$ and bounded falls it gives
$$
       \log_2 d_{1,\min}=\sum_{i=2}^r k_i+o_{r,B}\!\left(\sum_{i=1}^r k_i\right).
$$
The error is additive in the **total** rise count. Each prescribed bounded-fall shape thus has realizations, but even when all its rises tend to infinity the sharp fixed-$r$ endpoint exponent is $\delta$. For $r>1$, $\delta^r$ cannot be approached at large height. The dependence on $r$ in the error is ineffective. [Track 4A’s fixed-length proof](4a-cycle-arc-stability.md) · [Schlickewei’s Subspace Theorem, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

### How far ternary-conditioned height caps see

At each valley of the original $(15601,24727)$ rational cycle, fix its residue modulo $3^b$, its starting height and the height after $r$ whole circuits. Ask whether an odd positive integer in that residue class and beneath the starting cap can collect at least the ghost’s rise sum and end beneath the endpoint cap. Residues are computed by inverting the reduced denominator. Traversing $b$ past odd gaps fixes this same residue, because the unknown starting term is multiplied by $3^b$. An integer witness can use different individual rises. A rejection requires exhausting the candidates in that class. The script distinguishes complete rejections from unfinished witness searches. [Wave 3B’s height-only experiments](../wave3/3b-twosided-cycles.md) · [Wave 2D ghost construction](../wave2/2d-disproof-metabarriers.md)

| Window at odd phase 2 | Ternary residue | Integer caps on start, end (inclusive) | Ghost rise sum | Largest integer rise sum | Attaining start → end |
|---|---|---|---:|---:|---|
| Two circuits, exact floors | 1,282 mod 2,187 | 208,678 and 2,005,583 | 9 | 8 | 51,583 → 20,657 |
| Two circuits, rounded up to dyadic bands | same | 262,143 and 2,097,151 | 9 | 8 | 51,583 → 20,657 |
| Five circuits, exact floors | 67 mod 243 | 208,678 and 48,790,738 | 22 | 21 | 173,083 → 26,978,935 |
| Five circuits, rounded up to dyadic bands | same | 262,143 and 67,108,863 | 22 | 23 | 226,543 → 2,482,859 |

For two circuits and five ternary digits **all 6,557 valleys pass** the exact-floor test, 6,554 with the same individual rises and falls. At seven digits two phases are exhaustively excluded, 6,554 have witnesses and one search was unresolved. Phase 2 alone suffices for exclusion. Its rounded test has 60 odd candidates at the starting cap, of which 58 also meet the endpoint cap. Lean certifies the universal bound of eight for actual integer circuit paths in this rounded cell. The association of the cell and target nine with the large rational word is an exact Python calculation. [`phase_two_ternary_cap`](../../Collatz/Wave4/Wave4RedTeam.lean)

**A different high-minimum ghost survives both caps at every valley.** Take $k_0=31{,}150{,}961{,}018{,}190{,}238{,}869{,}556$ and $s_0=49{,}373{,}105{,}075{,}258{,}054{,}570{,}781$. Write $A=2k_0-s_0,\ B=s_0-k_0$, and repeat the gap block $(1,2)^A2^{B-A}$ four times (the superscripts mean repetition). Swap the first pair $1,2$ to $2,1$. All rises are at most three, and all falls are one, including windows crossing the end of the word. The determinant and the unswapped affine numerator vanish modulo five by summing the four scaled blocks. Swapping moves one odd position and changes the numerator by $2\cdot3^{4k_0-2}$, a unit modulo five. The reduced denominator is therefore divisible by five. The close upper approximation $s_0/k_0$ supplies a height floor $>2^{77}$ at every rotation. This uses the count-only bound $1/[3(\exp(\tau)-1)]$ with $\tau=4(s_0\log2-k_0\log3)>0$, certified by rational log bounds. The word is represented by run lengths. [Wave 3D high-minimum construction](../wave3/3d-redteam.md) · [Compressed arithmetic checks](../../scripts/wave4_4d.py)

For any of its $r$-circuit windows with $K$ odd inputs and $S'$ shortcut steps, CRT supplies an integer of the **same** circuit shape in the arriving ternary class with $x<2^{S'+1}3^b$. The chain bound gives $z+1\le(3/2)^K2^{S'+1}3^b$. Here $K\le3r$ and $S'=K+r$, so both caps pass whenever $2^{r+1}3^{3r+b}<2^{77}$. This includes **five circuits with 29 ternary digits** and **eight circuits with 18 ternary digits** at every valley. Each local test may select its own integer. A synchronized integer orbit satisfying all overlapping windows would be a stronger requirement. [`bounded_ternary_comparison`](../../Collatz/Wave4/Wave4RedTeam.lean)

The comparison valleys can also respect a fixed floor of $2^{71}$. There is just one rise of length three in the entire cyclic word. All others are at most two. For both displayed tests the CRT period is therefore at most $2^{3r+2}3^b<2^{64}$. Choose a representative with $U=x+1$ between $11\cdot2^{71}$ and $11\cdot2^{71}+2^{64}$. Each circuit gives $U'=(3/2)^kU/2+1/2$. Every contiguous product of at most eight of these multipliers lies between $(3/4)^8$ and $(3/2)(9/8)^8<4$. The script checks $11(3/4)^8 2^{71}>2^{71}+1$ and $4(11\cdot2^{71}+2^{64}+8)<2^{77}$. Thus every comparison valley can lie in $[2^{71},2^{77})$. This strengthened band calculation is a paper deduction with exact integer comparisons. The fixed floor lies below the rational cycle minimum. Requiring the witnesses to lie in the ghost’s own height interval changes the test.

## 3. Positive-offset controls and survival

The odd-to-odd **branch-slope** drift is the same for every odd positive offset $d$. For $j\ge1$, $v_2(3n+d)=j$ singles out one odd residue modulo $2^{j+1}$. Among odd 2-adic inputs this has mass $2^{-j}$, so the mean valuation is two and the mean log slope is $\log3-2\log2$. Individual real size ratios also contain the additive term. Lean checks uniqueness of the residue by invertibility of three. [`one_valuation_class`](../../Collatz/Wave4/Wave4RedTeam.lean)

The raw basins of 1 and 19 for $3n+5$, and of 1 and 211 for $3n+13$, are disjoint. For $3n+29$, 3,811 is the strict minimum of a primitive 106-step raw cycle coprime to 29, and its basin is disjoint from the root basin. The proof uses full return windows and the comparability of two target visits on a deterministic orbit. For $3n+7$ the root reaches the 5-cycle by $1\to10\to5$. The 5-cycle avoids returning to 1, yet a start can visit both points. Scoring the destination cycle as a substitute for a witnessed path to 1 would misclassify these starts. [Control basin theorems](../../Collatz/Wave4/Wave4RedTeam.lean)

There is also an unconditional positive-density obstruction for **every odd $d>1$**. Multiplication by $d$ intertwines every raw iterate of $3n+1$ with that of $3n+d$. Thus at every cutoff $X$ and every horizon at least $\lfloor X/d\rfloor$ starts survive. The 211 and 3,811 examples give additional components coprime to their offsets. The finite measurements below do not estimate an asymptotic lower density for either particular primitive basin. [`scaled_offset_orbit` and `offset_survivor_floor`](../../Collatz/Wave4/Wave4RedTeam.lean)

**Exact finite counts.** Stage zero contains all starts $1,\ldots,X$. Stage $j\ge1$ removes starts whose first raw visit to 1 occurs at a time in $[0,16j]$. Every sampled orbit was followed until a known suffix or a repeated state. The permanent count is exact for the indicated initial interval. The script also prints $X=1{,}000,2{,}500,10{,}000$ and every conditional rate through stage 16.

| $d$, $X=100{,}000$ | $S_4$ | $S_8$ | $S_{16}$ | Permanent | First start in named cycle basin → total |
|---:|---:|---:|---:|---:|---|
| 1 | 75,363 | 34,970 | 518 | 0 | 1 → 100,000 |
| 5 | 93,324 | 87,255 | 85,890 | 85,835 | 3 → 49,575 (minimum 19) |
| 7 | 80,602 | 41,034 | 31,234 | 30,856 | 1 → 85,715 (minimum 5, includes starts that visited 1) |
| 11 | 93,227 | 82,804 | 80,228 | 80,179 | 3 → 71,089 (minimum 13) |
| 13 | 79,164 | 55,616 | 52,587 | 52,561 | 99 → 3,309 (minimum 211) |
| 29 | 95,634 | 92,452 | 92,092 | 92,086 | 2,531 → 360 (3,811), 5,859 → 293 (7,055) |
| 991 | 98,468 | 90,516 | 64,035 | 12,174 | 31 → 9,838 (3,001), 2,689 → 301 (2,689) |

The height scale for detecting a particular basin is its least predecessor. The two $d=29$ basins both escape a complete scan through 2,500 although other non-root basins are already visible. At $d=991$ one large-minimum basin is visible from 31 and the other first appears at 2,689. High cycle minimum alone predicts neither the first observed predecessor nor the frequency.

**How convincing can a geometric fit look?** At $d=991,\ X=100{,}000$, stages 10 through 16 give counts 84,144, 80,508, 76,744, 73,188, 70,162, 67,354 and 64,035. Matching the two ends gives retention $q=0.95550371$ per stage. The greatest relative error on those seven counts is 0.501%. Extrapolation to stage 64 predicts 7,204. The true count is 12,174 and already constant from stage 40. This is a retrospective fit on a selected interval. Several other controls plateau much earlier. Directly comparing conditional hazards also catches some controls quickly. At $d=5$ the last measured hazard is only about 0.009%, while $d=1$ removes 48.7% of its small surviving cohort at that stage. A finite good fit does not justify the arbitrarily-many-stages, common-cutoff quantifiers in the density reduction. [Experiment](../../scripts/wave4_4d.py) · [Density reduction](../wave3/3a-density-amplification.md)

There is a second limit-order issue even at $d=1$. Any start hitting 1 by raw time $h$ is at most $2^h$, because each raw step sends $n$ to at least $n/2$. Thus $|S_j(X)|\ge X-2^{16j}$. With $j$ fixed, the surviving fraction for these experimental stages tends to one as $X$ increases. Testing the 4B density criterion requires a stronger stage schedule or richer certified events. Track 4B also finds a first-stage obstruction for its own logarithmic clock. [`fixed_raw_horizon_floor`](../../Collatz/Wave4/Wave4RedTeam.lean) · [Track 4B’s stage quantifiers and clock analysis](4b-density-and-renewal.md)

## 4. Active disproof search

### Cycles

For a marked shortcut word with $k$ odd inputs in $S$ steps, write $D=2^S-3^k>0$ and $N$ for its affine offset. The sole positive rational periodic point has reduced denominator $d=D/\gcd(D,N)$. The minimum odd numerator $p$ in such a return obeys $2^S p^k\le(3p+d)^k$. Checking all divisors through an attained denominator, followed by the full bounded minimum-phase search at each divisor, gives the following **global minima over all words at each displayed pair**. Common cyclic rotations count once in the cycle-count column. The $d=1$ scan also covered each $30\le k\le50$ at the least $S$ with $2^S>3^k$. The existing cutoff already excludes integer cycles at these counts. [Enumeration and certificates](../../scripts/wave4_4d.py) · [Wave 3D minimum search](../../scripts/wave3_3d.py)

| $(k,S)$ | Least reduced denominator | Cycles at this denominator | Least numerator found |
|---|---:|---:|---:|
| (31,50) | 851 | 2 | 4,109 |
| (32,51) | 5,462,734,586,759 | At least one | — |
| (37,59) | 1,175 | 1 | 17,641 |
| (38,61) | 1,033 | 1 | 4,375 |
| (39,62) | 7,369 | 11 | 99,127 |
| (43,69) | 21,787 | 10 | 35,557 |
| (48,77) | 82,367 | 28 | 119,873 |
| (49,78) | 613 | 1 | 7,139 |

At (32,51), $D=73\cdot5{,}462{,}734{,}586{,}759$. A Lucas certificate with base 7 verifies the large factor is prime. Exact minimum searches exclude $d=1,73$. A binary-gap meet-in-the-middle search attains the other prime, which settles the minimum without counting all cycles at that denominator.

**Large-pair search.** At $(190537,301994)$, start at the lower mechanical shortcut word and independently switch 36 specified, disjoint $01$ pairs to $10$. Moving an odd input one place changes a single affine-numerator summand. Two lists of $2^{18}$ subset sums cover all **68,719,476,736** marked words exactly. Of these, 4,387,484 have numerator divisible by 15,661 and four pass the product test $15{,}661\cdot714{,}517=11{,}190{,}050{,}737$. For each finalist this product is its full gcd with $D$ and its reduced denominator has **301,937 bits**. One switch mask is `0x3bbc96a1f`. The code replays all 301,994 positions of each finalist in affine blocks, checking divisibility and the final return. Any integer solution in the family must pass the product test. Every member is thus excluded at $d=1$. Larger gcds coprime to part of the filter might occur among rejected words, so this enumeration determines neither the minimum denominator in the full family nor at the entire pair. [Meet-in-the-middle implementation](../../scripts/wave4_4d.py)

### Escape and odd-excess peaks

Write $o_m(n)$ for the odd inputs in $m$ shortcut steps and $R_m(H)=2^m\sum_{n=1}^H 2^{o_m(n)}/(H3^m)$. Comparing integer cross-products over **all** $H\le524{,}288$ yields the unchanged maximum
$$
 R_{45}(83)=\frac{42{,}060{,}480{,}512\,2^{45}}{83\,3^{45}}=6.035169612337781\ldots.
$$
On the new range $131{,}072<H\le524{,}288$ alone, the maximum is $R_{35}(491971)=1.0063676261213368\ldots$, with unscaled sum 720,925,235,200. All seeds are in the $\{1,2\}$ cycle by time 294. Checking time 295 as well covers both parities, since thereafter $R_{m+2}(H)=8R_m(H)/9$ for every tested height. This tail identity makes the finite-height claim uniform in time. [Exact sweep](../../scripts/wave4_4d.py) · [Wave 2B moment definition](../wave2/2b-escape-obstruction.md)

The largest **individual** tilt $2^{o_m(n)}(2/3)^m$ through 524,288 occurs at $n=270{,}271,\ m=124,\ o_m=88$ and is approximately 45,219.26. Among the 8,193 seeds centered at 63,728,127 the center wins, at $m=411,\ o_m=262,\ T^m(n)=1{,}221{,}157{,}772$, with base-two log tilt 21.5804. All 8,193 reach 1 by time 592. In 65-seed neighborhoods centered at $2^k-1$ for $k=24,32,48,64,96,128$, each center wins at $m=o_m=k$. The highest log tilt here is $128\log_2(4/3)=53.1248\ldots$. These neighborhood comparisons concern single seeds. Proving escape would require one fixed positive seed that eventually leaves every finite set.

## Wave 5 elimination filter

| Direction | Elimination test for the next claim |
|---|---|
| Full rewrite termination | A single Wave 3D reset-color matrix, of any finite dimension or coefficient size, cannot finish the proof by weakly orienting all rules and strictly orienting $f2$. For a new interpretation, test the quadratic crossing family, the $101$-prefix growth example and the seven signed-boundary contexts. A sequence of interpretations needs a valid relative-termination argument at each removal. |
| Circuit growth | Arbitrarily long prescribed runs are realizable. Use the exact least cofactor when translating their existence into a height bound. Any proposal that approaches $\delta^2$ on large positive integer starts with bounded first fall contradicts the quadratic S-part estimate. The explicit all-height paired exponent is at most 9/4 whenever the first fall is at most six. Controlling longer intervening falls remains essential for effective unrestricted cycle bounds. |
| Ternary windows | Reproduce the phase-2 rejection with a shared integer obeying both caps. Then test the high-minimum, bounded-rise ghost. Five circuits and 29 ternary digits, or eight and 18, permit locally correct witnesses even above $2^{71}$. Synchronizing witnesses, tracking a common tighter height interval, or increasing precision with the word adds information these tests omit. |
| Survivor amplification | Count actual visits to 1. Check the conditional rates at the same $X$ across stages and control their product as the number of stages grows. Test on $3n+7$, where a marked-point basin differs from the eventual cycle basin, and on $3n+991$, where a short geometric fit misses a measured plateau. Distinguish coprime components from the explicit floor $\lfloor X/d\rfloor$ due to scaling. |
| Cycle disproof | Require positive return, reduced denominator one, and avoidance of the root, then replay the itinerary on the frozen raw clock. A modular match is only a candidate. At $(190537,301994)$, four strong matches still leave 301,937 denominator bits. |
| Escape disproof | Fix the positive start before taking the time horizon to infinity. The large individual tilts and all-height-through-524,288 moment sweep bound finite data. A disproof still needs a single orbit that eventually leaves each finite set. |

## Reproduction and proof scope

From the repository root run

```sh
lake env lean Collatz/Wave4/Wave4RedTeam.lean
python3 -B scripts/wave4_4d.py all
```

The Python modes are `rewrites`, `ghosts`, `basins`, `cycles` and `peaks`. The scripts use integer or rational arithmetic for the searches, maxima and certificates. Decimals report tilt, curve-fit and hazard summaries. The finite basin scan is exhaustive on its intervals and the peak search covers its whole infinite time tail. The $2^{36}$-word count is exhaustive only for its specified switches.

Lean 4.36.0 exited 0 on the requested module without warnings. All **30 public theorems** have matching individual `#print axioms` commands. Eight concern rewriting, nine concern control maps, two establish the smooth-divisor and logarithmic interfaces, and eleven concern circuit realizability, growth and cap certificates. The complete axiom output contains only `propext`, `Classical.choice` and `Quot.sound`. The module contains zero `sorry` and zero custom axioms. The combined Python run exited 0, and the final `ghosts` run independently replayed the explicit nine-fourths finite check and the common-floor comparison.

The exact-statement audit applies to those 30 declarations. The external Diophantine estimates, the deductions combining them with the local theorems, and the compressed large-ghost argument are identified above. The frozen statement retains SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. Both the conjecture and its negation remain open. [Frozen statement](../../Collatz/Statement.lean)
