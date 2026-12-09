# Wave 8D · Harmonic bank limits, rewrite re-entry and a deep escape search

**The strongest arithmetic reduction is exact.** Every positive odd orbit visits a core equal to one modulo four infinitely often. Ruling out arbitrarily late such visits *before the first hit of one* is equivalent to the frozen conjecture. The guarded word system can stop one arithmetic update short of the next visit. Its missing obligation is capture of the values represented by terminal words.

**The escape search found 152 consecutive tiles and a separate 45,359-step flight to one.** All 136 starts returned. The exact all-time moment winner through $H=33,554,432$ is still $R_{45}(83)$. The frozen target quantifies over every positive integer on the ordinary clock, where an odd update and its subsequent halving count separately. A disproof still requires one start avoiding one at every time. [Frozen target](../../Collatz/Statement.lean) · [Wave 8D proofs](../../Collatz/Wave8/Wave8RedTeam.lean) · [Numerical replay](../../scripts/wave8_8d.py)

## 1. What a calibrated bank event can certify

Let $X_k\to\infty$, let $S_k\subseteq[1,X_k]$ be the survivors, and give each start $n$ weight $1/n$. Write $H(D)=\sum_{n\in D}1/n$. The endpoint is an actual iterate at a start-dependent time. Each member of the integer bank reaches one. Let $E$ be the set of survivors whose endpoint matches an occupied residue, $A$ the set of integer hits, and $W=E\setminus A$. Membership in $W$ means that the endpoint quotient is absent from its bank residue fiber, including when the bank occupies several levels. Put $P=H(E)/H(S)$, and let $\mu$ be the model probability of that same event.

For any set $D$ disjoint from the root basin whose starts all survive warm-up, `finite_event_cap` gives

$$
\mu\le 1-\frac{H(D\cap[1,X_k])}{H([1,X_k])}
       +|\mu-P|+\frac{H(W)}{H(S)}.
$$

Indeed, the genuine hits and the sampled bad starts are disjoint subsets of $S$. Also $H(E)=H(A)+H(W)$ and $H(S)\le H([1,X_k])$. Abel summation transfers the lower natural density of $D$ to its lower harmonic share. Hence `stopped_event_cap` proves that if both displayed errors tend to zero, then $\limsup_k\mu_k\le1-\underline d(D)$. The survival premise matters. Conditioning on a handpicked subset of the good basin could yield empirical probability one. In the 8B protocol, warm-up removes only genuine bank hits, so every bad start survives. Holding $X$ fixed and refining the precision gives a finite-cohort experiment. The density conclusion uses $X_k\to\infty$. [8B protocol and partition](8b-harmonic-meetings-and-quant-tao.md) · [Density and Abel summation](../../Collatz/Theory/KrasikovLagariasAndDensity.lean)

| Control | Excluded mass and resulting model cap under the two vanishing errors |
|---|---|
| $3n-1$ | The basins at 1, 5 and 17 are pairwise disjoint. The cap is at most $1-\underline d(B_5)-\underline d(B_{17})$. The cited signed linear-growth theorem makes both deductions strictly positive. |
| $3n+991$ | Every multiple of 991 stays a multiple of 991 on the raw clock. This gives an unconditional excluded set of density $1/991$ and a cap $990/991$. The excluded set can include more than one dynamical basin. |
| $T(n)=(n+7(n\bmod2))/2$ | The root basin is **exactly** the classes $1,2,4\pmod7$. Its complement has density $4/7$, giving the cap **$3/7$**. Doubling permutes the three root residues, and each positive trajectory descends into $[1,7]$. |

**The cap is attained.** For the toy, take bank $\{1\}$ and modulus $3^{X+1}$. Stop root-class starts on their first visit to one and stop every other start immediately. Every endpoint is below the modulus. Lean proves that the wrong-level set is empty at every cutoff and that $P$ tends to $3/7$. The fixed scalar model mass $3/7$ therefore has vanishing discrepancy while a set of density $4/7$ avoids one forever. This toy comparison uses its exact limiting mass. The two signed measurements below use the Syracuse model.

### Exact finite bank measurements

We used the smallest published 8B cutoff, $X=10,000$, to keep the exact empirical fractions easy to reproduce. The raw inverse bank has height at most $X$, depth at most $2\lceil\log_2 X\rceil=28$, and only odd endpoints. After stripping initial twos, observations 0 through 4 exclude warm-up hits. Observations 5 through 10 stop at the first bank hit, or at the tenth odd endpoint. The $-1$ bank had 120 entries and 8,682 surviving starts. The $+991$ bank had 10 entries and 9,858 survivors. The model is the signed pushforward of the $k$-wait Syracuse law. The empirical clock stays fixed across the twelve tested precisions. [8B experiment](../../scripts/wave8_8b.py) · [8D exact experiment](../../scripts/wave8_8d.py)

Each positive table entry $v$ encloses the quantity in $[v,v+1]\,10^{-9}$. A zero in a wrong-weight column is exact. $H(W)$ is **unnormalized**. The replay also prints the discrepancy enclosure and can emit the exact values underlying the table.

| $k$ | $-1$ model $\mu$ | $-1$ empirical $P$ | $-1$ $H(W)$ | $+991$ model $\mu$ | $+991$ empirical $P$ | $+991$ $H(W)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 180218541 | 295846236 | 1276185542 | 35952673 | 56857490 | 126016057 |
| 7 | 66599456 | 78799448 | 62735479 | 9631110 | 43310177 | 25723981 |
| 8 | 23394483 | 69237192 | 9275488 | 2420924 | 39905594 | 519524 |
| 9 | 8566620 | 68312944 | 4108266 | 752248 | 39835418 | 0 |
| 10 | 3293213 | 67869128 | 1627011 | 240080 | 39835418 | 0 |
| 11 | 1281242 | 67607217 | 162733 | 79204 | 39835418 | 0 |
| 12 | 539409 | 67578109 | 0 | 25816 | 39835418 | 0 |
| 13 | 236538 | 67578109 | 0 | 7466 | 39835418 | 0 |
| 14 | 108494 | 67578109 | 0 | 2453 | 39835418 | 0 |
| 15 | 51095 | 67578109 | 0 | 782 | 39835418 | 0 |
| 16 | 24431 | 67578109 | 0 | 255 | 39835418 | 0 |
| 17 | 11853 | 67578109 | 0 | 82 | 39835418 | 0 |

Aliases disappear at $k=12$ for $-1$ and $k=9$ for $+991$. At $k=17$ the discrepancies are at least $0.067566256$ and $0.039835335$, respectively. Thus these measurements exhibit persistent model error after every observed alias has disappeared.

**Exact output.** For $P$ and $H(W)$, `banks --exact` emits reduced numerator and denominator in hexadecimal. An independent replay of all 10,000 separate raw starts reproduced every one of the 48 fractions. For $\mu$ the program gives an exact integer-polynomial expression at every precision, expanded reduced fractions through $k=10$, and an independently computed residue of each common-denominator numerator modulo $1,000,000,007$. The larger model fractions are supplied in factored form. Their full integer expansions were not computed.

Here is the interpretation of that form. Set $G_0=1$, $t_h=2\cdot3^h$, and work at level $j$ in $\mathbb Z[z]/(z^{3^j}-1)$. Write $Tf(z)=f(z^2)$. Compute
$$
 G_j=(I+2T)\prod_{h=0}^{j-2}
  \bigl(I+2^{t_h}T^{t_h}+2^{2t_h}T^{2t_h}\bigr)\,[zG_{j-1}(z^3)].
$$
The factors enumerate each exponent $0\le e<t_{j-1}$ once, with coefficient $2^e$. For the emitted list $J$ of distinct doubling phases in the bank pulled back by $d^{-1}$, the exact rational is
$$
 \mu_k(R)=\frac{\sum_{e\in J}[z^{\,2^e\bmod 3^k}]G_k}
 {\prod_{h=0}^{k-1}(2^{t_h}-1)}.
$$
The factorization has 153 sparse factors at $k=17$. It is independent of the grid enclosure used for the decimals. A cyclic geometric recursion evaluates numerator residues at every precision. Full integer evaluation, sparse-factor expansion and the previous direct geometric sum agree on every atom through $k=6$. The level-17 numerator residues for the two banks are 890846278 and 647267458. [Factorization, empirical weights and independent evaluations](../../scripts/wave8_8d.py)

### The exponent limit has two separate gaps

1. **All subunit exponents can hold at density zero.** Lean applies the prime number theorem to the set of primes. For each real $\gamma<1$, eventually $\pi(X)\ge X^\gamma$, yet $\pi(X)/X\to0$. Adding the singleton 1 realizes the same example as a root basin. Send 1 and every prime to 1, and send every other positive integer to the fixed point 4. Taking a sequence of exponents tending to one supplies no uniform linear lower bound.
2. **Even an attained linear lower bound permits a positive-density counterexample.** In the Wave 7D toy, one positive constant and one onset work simultaneously for all $\gamma\le1$ on the root basin. The entire complement of density $4/7$ avoids one. Mazur's predecessor premise concerns each eligible target. Even with that premise available, the ordinary-map reduction needs upper density one for the root basin. [Mazur reduction](../../Collatz/Wave3/DensityAmplification.lean) · [Toy lower bound](../../Collatz/Wave7/Wave7RedTeam.lean)

For the signed control, `reflected_row` identifies the homogeneous KL right-hand sides at $a$ and $-a$. The residues $2,5,8\pmod9$ become $7,4,1$. Divisibility by three makes the divided integer-child formulas reflect exactly. This permutes the homogeneous finite-conductor weights. KL report $0.8417$ rounded down at level 11 and prove a positive-map lower bound at $0.84$. T9's local exponent is precisely $21/25$. Additive height corrections still matter when transferring homogeneous rows to actual signed trees. Wave 6D gives a separate transfer argument with slack and a local kernel theorem at $0.52511776\ldots$. [KL, Theorem 6.1 and Table 2](https://websites.umich.edu/lagarias/doc/krasikov.pdf) · [T9 certificate](../theory/t9-krasikov-lagarias-lp.md) · [Wave 6D signed transfer](../wave6/6d-redteam.md)

El Jaouhari's archived theorem supplies a linear predecessor count for each of 1, 5 and 17 in $3n-1$. These three basins therefore each have growth exponent one. Density shares may differ. The external result supplies the explicit positive-density hypotheses of `signed_linear_control`; the present file proves the consequence and does not import the archive. [El Jaouhari, signed theorem and formalization](https://zenodo.org/records/23025918) · [Kernel proof of pairwise disjointness](../../Collatz/Wave3/Wave3RedTeam.lean)

## 2. The exact re-entry trap

For the positive Syracuse map $S$, when $c\equiv3\pmod4$ one has $2(S(c)+1)=3(c+1)$. If $c+1=2^{r+1}u$ with $u$ odd, the first $r$ odd cores have residue three and core $r$ has residue one. Starting the argument at any later odd core proves cofinal recurrence. The raw-clock equivalence in `conjecture_iff_no_unbounded_pre_hit_returns` follows by applying this fact on each tail. A divergent positive orbit would visit the marked class infinitely often. The target orbit itself visits one repeatedly, which is why “before the first hit” is essential.

For a well-founded old word relation $O$, let $M$ contain the newly restored edges. Lean proves
$$
 \mathrm{WF}(O\cup M)\quad\Longleftrightarrow\quad\mathrm{WF}(O^*;M)
$$
with well-foundedness oriented in the direction of termination. Thus a nonterminating path needs infinitely many *legal* marked firings connected by old word paths. This applies to any marked set and to 8C's terminating descent-to-anchor subsystem. The concrete positive class tested in 8D is Wave 7C's eleven-label `Extended h` with tag 8 restored whenever the odd core of the decoded source is $1\pmod4$. For every allowance, its termination **together with capture of every terminal word's value** is equivalent to the frozen conjecture. The forward implication from the conjecture to termination holds outright. [7C word system](../wave7/7c-nonmonotone-rewriting-and-nine-tiles.md) · [8C descent-to-anchor guard](8c-infinite-core-rewriting-and-tiles.md)

At allowance 80, an actual permitted L0 at **174,761** has a continuation using only other labels to the all-ternary terminal spelling with value **57,395,627**. Its very next arithmetic odd core is **86,093,441**, equal to one modulo four. The blocked value itself reaches one in 129 shortcuts. This example defeats the proposed simulation of all arithmetic returns by legal word paths. Whether termination *alone* implies the conjecture for this specific guard remains open. The extra 8C descent-to-anchor test also rejects that terminal value immediately because its next core is larger.

Two actual closed signed schedules expose the importance of scheduling. On $3n-1$, the odd 17-cycle is $17,25,37,55,41,61,91,17$. Reordering two legal operations gives a 45-command circuit in which the only L0 sources are $25,82,61$, with odd cores $25,41,61$, all one modulo four. Here $17\to25$ rises. The contracting class for this sign is **three** modulo four. On the seven-command 5-cycle its single L0 source is 7, and its odd-core itinerary is $7\to5\to7$. Both guarded signed word systems have explicit infinite derivations. [Signed schedules and positive blocked spelling](../../Collatz/Wave8/Wave8RedTeam.lean)

## 3. Three interior cuts and arbitrarily many aligned cuts

Take the published convergent exponents $K,S$ and the edited quarter with $A=2K-S$, $L=2S-3K$. Its cyclic gap word is $(2,1)(1,2)^{A-1}2^L$. It is primitive because there is exactly one adjacent pair $(1,1)$ in the cyclic word. Gap $d$ acts by $g_d(x)=(3x+1)/2^d$. The edited pair maps $x$ to $(9x+7)/8$, an ordinary pair scales $x+5$ by $9/8$, and a final gap 2 scales $x-1$ by $3/4$. The kernel checks that this literal gap list has length $K$, sum $S$, and folds back to its rational entry $x$. The cleared coefficients $(a,b,d)$ in $d x=a x+b$ are $(2,4,2)\pmod5$, which excludes every integer fixed point.

The kernel bounds $0<S\log2-K\log3<2^{-800}$. For every rotation, its offset is at least $3^{K-1}$, so each odd phase exceeds $2^{792}$. The first offset summand is odd and every later summand contains a positive power of two. The closing denominator $2^S-3^K$ is odd as well. Thus all rotated phases are odd in the 2-adic sense and $3x_i+1=2^{d_i}x_{i+1}$ has the stipulated exact valuation. In modulo 437 arithmetic the same arc has coefficients $(303,158,202)$ and $d-a=336$ is a unit. Consequently every gap prefix has a consistent representative at both 19 and 23, even if the positions are selected after inspecting the word. With $u=g_2(x)$ as the anchor, the next three endpoints have the following simultaneous representatives.

| Phase | $x$ | $u$ | $v_1=g_1(u)$ | $v_2=g_1(v_1)$ | $v_3=g_2(v_2)$ |
|---|---:|---:|---:|---:|---:|
| Value modulo 437 | 284 | 104 | 375 | 126 | 204 |
| $3v_i+1-4u$ modulo 437 | | | 273 | 400 | 197 |

For any fixed $k$, repeat the quarter $k+1$ times and cut after laps $1,\ldots,k$. Each $v_i=x$, so every displacement $3v_i+1-4u$ is **exactly zero**. There is one compatible integer tuple above any prescribed floor $F$. Choose $U=541+1311F$ and every $V_i=721+1748F$. These give the same phases modulo 437 and all $3V_i+1-4U=0$ over the integers. The argument covers arbitrarily many symmetry-aligned cuts. A test requiring primitive distinct phases or narrow Archimedean windows on them has an additional hypothesis. Exact window tests at arbitrary positions remain open. [7A obstruction](../wave7/7a-fifty-plus-circuits.md) · [8A family tests](../../Collatz/Wave8/SixtyPlusCircuits.lean) · [8D ghost](../../Collatz/Wave8/Wave8RedTeam.lean)

**Every fixed finite prime list has a control, even with adaptive positions (paper proof).** Given an upper prime limit $P$, choose $M$ divisible by 2 and every $p-1$ for $5\le p\le P$. Irrationality of $\log_2 3$ and density of irrational rotations give arbitrarily large $K,S\equiv1\pmod M$ with $0<S\log2-K\log3<2^{-800}$. In detail, take $K=1+Mt$ and choose $S=1+Mj$ just above $K\log_2 3$ in its required progression. The fractional parts of $t\log_2 3+(\log_2 3-1)/M$ approach one from below. Then $D=2^S-3^K$ is prime to 6 and equals $-1\pmod p$ for each other tested prime. Also $D\equiv5\pmod8$ and $D>0$, so $D>1$.

Choose two lists of $K$ gaps from $\{1,2\}$ of sum $S$ that differ only by swapping the initial $(1,2)$ to $(2,1)$. Such lists exist since $S/K\to\log_2 3\in(1,2)$. Their two fixed-point numerators differ by $2\cdot3^{K-2}$, coprime to $D$. At least one numerator therefore fails integer divisibility by $D$. Every rotated phase has denominator dividing $D$, hence simultaneous representatives at all tested primes and their powers. Each rotated numerator is at least $3^{K-1}$, giving the same altitude bound. The prime list is chosen **before** the ghost. An adaptive test that factors the actual reduced denominator can detect its missing prime.

T8's effective pair slope is $2.4704$ with additive term 9. Wave 7D's scalar obstruction applies to its square-root base and exponent 18 with any fixed floor and positive constants. For sufficiently large $m$, integer triples satisfy the signed log gap and scalar budget. The rational ghost tests the additional cut conditions. Neither argument gives an integral positive cycle or invalidates exclusions of particular 8A families. [T8 hypotheses](../theory/t8-chebyshev-and-sharp-pade.md) · [7D scalar obstruction](../wave7/7d-redteam.md)

## 4. All-time moments and first passages

For the first $m$ shortcuts let $o_m(n)$ count odd sources, $W_m(H)=\sum_{n=1}^H 2^{o_m(n)}$ and $R_m(H)=2^mW_m(H)/(3^mH)$. Two full sweeps agreed over **every** $1\le H\le2^{25}$ and every $m\ge0$.

| Inclusive $H$ band | Winning $m$ | Winning $H$ | $W_m(H)$ | Last shortcut entry into $\{1,2\}$ | First seed attaining that time |
|---|---:|---:|---:|---:|---:|
| $1$–$2^{21}$ | 45 | 83 | 42,060,480,512 | 348 | 1,723,519 |
| $2^{21}+1$–$2^{22}$ | 21 | 2,097,503 | 10,462,719,539 | 373 | 3,732,423 |
| $2^{22}+1$–$2^{23}$ | 21 | 4,194,655 | 20,923,072,742 | 415 | 6,649,279 |
| $2^{23}+1$–$2^{24}$ | 23 | 9,263,615 | 103,978,395,459 | 440 | 15,733,191 |
| $2^{24}+1$–$2^{25}$ | 23 | 17,652,223 | 198,121,574,286 | 441 | 31,466,382 |

The new band's maximum is $184662691447570432/184648487398120269$. The all-band maximum is **$1479871596569275068841984/245207954643719196987369=6.035169612337781\ldots$**. Blocks use exact base-$2^{32}$ limbs. A block can be skipped if its right-end mass divided by its left endpoint cannot win. The second sweep also skips repeated parity periods whose ratio above one already decreases toward one. A separate computation of the entry times agrees for all bands. At $m=441$ every start is in $\{1,2\}$, and thereafter $R_{m+2}=(8/9)R_m$. Checking through $m=442$ accounts for both parities. Comparisons for winners use integer cross-products. Lean independently evaluates the winning finite sum. Exhaustiveness of the sweep is an external computation. [Exact moment kernel and checks](../../scripts/wave8_8d.py)

**Escape search.** Eight deterministic starts begin immediately with 152 linked tiles. Another 128 starts have exactly 4,096 bits. Each prescribes a run of $L$ odd shortcuts, a legal dyadic tile word, and a compatible ternary predecessor itinerary. CRT combines the powers of 2 and 3. The replay checks every prescribed past valuation, tile parity, affine update and raw first passage. Glide is the first raw time strictly below the seed. The floor is the first raw time strictly below $2^{71}$.

| Initial odd shortcuts | Starts | Linked tiles after the run | Raw glide range | Raw floor range | Raw first-one range |
|---:|---:|---:|---:|---:|---:|
| 0 | 8 | 152 | 1 | 36,562–38,105 | 37,013–38,654 |
| 32 | 32 | 149 | 8,278–9,063 | 36,068–39,273 | 36,640–39,698 |
| 190 | 32 | 143 | 8,807–9,860 | 36,727–41,623 | 37,157–42,257 |
| 1,040 | 32 | 111 | 12,103–13,678 | 40,558–43,029 | 41,130–43,534 |
| 1,360 | 32 | 100 | 13,298–14,603 | 40,899–44,828 | 41,404–45,359 |

The longest first-one flight has 3,160 odd sources in its first 4,060 shortcuts. At raw step 2,720 it begins exactly 100 consecutive sharp-window tiles. It first drops below its start at **14,435**, first crosses the floor at **44,758**, landing at **2,173,910,755,832,472,723,167**, and first reaches one at **45,359**. Lean certifies the bit range, odd run, 100-tile success, 101-tile failure and both floor/one first passages. The full starting integer is defined by `Escape.start`. Its unsigned big-endian SHA-256 is `5b187c2962ce6b1ed272b62cdc288d8035eaeb493b10b8c493bf180d2a709ce5`.

The latest floor crossing belongs to another start, variant 25 in the same family, at **44,828**, landing at **1,964,716,375,720,195,806,526** before reaching one at **45,204**. Variant 11 has the longest measured glide, **14,603**. Variant 10 attains the greatest peak/start ratio at raw step **7,241**. It lies in $[2^{955},2^{956})$, and the replay prints the exact fraction. The search was deterministic and targeted. The extrema apply to these 136 starts. [Full seeds, exact peak ratio and first passages](../../scripts/wave8_8d.py)

## Verification and reproduction

```sh
lake env lean Collatz/Wave8/Wave8RedTeam.lean
python3 -B scripts/wave8_8d.py banks --exact
python3 -B scripts/wave8_8d.py moments --bits 25
python3 -B scripts/wave8_8d.py escape --all-seeds
```

The specified Lean command exited 0 under Lean and Mathlib v4.36.0 with **zero warnings**. All **40 public theorems** have individual EOF dependency reports. Their union is exactly `propext`, `Classical.choice` and `Quot.sound`. A source scan found none of the four forbidden constructs. The checked module has SHA-256 `82c94292197b69a55c5de4d16783bdcca4a70aa0331b371b256109a37b4e9926`. The frozen file retains SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.

The kernel checks apply to the statements in the module, including the explicit gap word and the first passages of the identified 4,096-bit start. The finite-prime-list extension is proved on paper above. The finite bank census, global sweep over the stated height interval, and other 135 flights were checked by the numerical replay. The structured CRT search found no disproof of the ordinary conjecture.

## Wave 9 Elimination Filter

| Route | Evidence required to advance |
|---|---|
| Harmonic bank calibration | Show the model's bank mass approaches one on a cutoff sequence retaining all bad starts. Control both scalar discrepancy and normalized wrong-level mass on that sequence. |
| Raise the KL exponent | Supply a uniform linear bound to reach positive lower density. To reach the frozen target via Mazur, separately force upper density one for the ordinary root basin. |
| Restore L0 on an infinite class | Prove well-foundedness of the **legal word returns**. To derive the conjecture from termination, prove that every terminal word's value is captured. |
| Add synchronized cuts | Force comparable constraints at distinct primitive phases, or a denominator-sensitive obstruction. Test any proposed rule on the joint high integer representatives. |
| Improve only the fixed exponential budget | Add integral path information that rejects the scalar survivors and survives the rational controls. |
| Extrapolate the moment maximum | Control all $H>2^{25}$ before asserting a global-in-height bound. |
| Claim escape from a long prefix | Exhibit one fixed positive start and an invariant excluding one at every future time. Every start reported here has an exact return. |
