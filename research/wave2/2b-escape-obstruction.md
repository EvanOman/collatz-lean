# Wave 2B · Escape, least dyadic lifts, and short-interval transfer

**An escaping positive integer exists exactly when one threshold word has bounded least dyadic lifts.** Lean proves both directions for the compressed map and connects escape to the frozen ordinary map. Every hypothetical escaping itinerary must also have arbitrarily large homogeneous multipliers and a minimum rate of growth of its factor complexity. These results exclude every Sturmian itinerary, every periodic expanding tail, and an infinite family of expanding aperiodic substitutions that includes the tilted Thue–Morse experiment. The general aperiodic case remains open. [Lean module](../../Collatz/Wave2/EscapeObstruction.lean)

**The short-interval moment hypothesis implies the original Collatz conjecture** with an explicit uniform logarithmic bound on total hitting time. The exact maximum of the normalized moment over **all times** and every height $1\le H\le131072$ is **6.035169612337781…**, attained at time 45 and height 83. Extension of the estimate to all heights remains open. [Reproducible experiments](../../scripts/wave2_2b.py)

## Escape at the critical density

Let $x_j=T^j(n)$, with an odd update $T(x)=(3x+1)/2$. Let $o=o_m$ count the odd inputs among $x_0,\ldots,x_{m-1}$. Throughout, escape means $x_j\to+\infty$, with a separate eventual cutoff for each bound. A repetition produces a periodic tail, while distinct natural values eventually leave each finite set. Ordinary and compressed escape are equivalent because every compressed step takes one or two ordinary steps and the intermediate odd update is larger than its input.

For $n>0$ the exact identity, encoded by cross multiplication, is

$$
  2^m x_m=3^o n\prod_{j<m,\ x_j\ {\rm odd}}
                        \left(1+\frac1{3x_j}\right).
$$

On an injective orbit the sorted odd inputs $z_i$, indexed from zero, satisfy $z_i\ge i+1$. The inequality
$(3z_i+1)^3(3i+2)\le(3z_i)^3(3i+5)$ telescopes. In particular

$$
  3^o n\le 2^m x_m,\qquad
  2(2^m x_m)^3\le(3^o n)^3(3o+2).
$$

This is a finite integer form of the harmonic correction. For each $p,q\in\mathbb N$ with $3^p<2^q$, exponential growth of $(2^q/3^p)^m$ eventually exceeds any fixed polynomial correction. Hence $p m\le q o_m$ eventually. The reverse implication requires the sign. Every actual positive cycle of length $b>0$ has at least one odd step, and its return equation gives $3^a<2^b$ for its odd count $a$. Its rational frequency $a/b$ lies strictly below some rational cut $p/q<\theta$, where $\theta=\log 2/\log 3$. A finite transient disappears along repetitions of the period. Thus all the lower cuts hold exactly on escaping positive orbits, including the possible case of lower limiting density equal to $\theta$.

**Even the critical case requires large upward fluctuations.** Among the first $M+1$ distinct positive states, one is at least $M+1$. For every $M$, Lean gives some $j\le M$ with

$$
 \frac{3^{o_j}}{2^j}\ \ge\ \frac{M+1}{n}\left(\frac{2}{3M+2}\right)^{1/3}.
$$

In particular escape is also equivalent, on a positive integer, to $\sup_j 3^{o_j}/2^j=\infty$. For the converse, a bounded orbit bounds the multipliers by the exact affine formula, and every orbit with a repetition is bounded. An $E_\theta$ word with $o_m\le \theta m+O(1)$ can never have a natural lift. For example, start with the mechanical word with prefix counts $\lfloor\theta m\rfloor$ and independently swap or keep the two bits in each disjoint adjacent pair. Every prefix count changes by at most one. Infinitely many pairs are mixed, since the original word has no consecutive zeros and its density is less than one. This produces uncountably many threshold words to which the exclusion applies. The real-logarithm interpretations here follow from the integer statements.

## The lift test and expanding blocks

Write $C=C(u)$ for the positive-offset affine coefficient, $b=|u|$, $a=|u|_1$, $h=2^b$, and $M=3^a$. A prefix starts at $r$ exactly when $2^b\mid M r+C$. The Wave 1 parity bijection selects its unique $0\le r_b<2^b$. Thus $r_b=[-C M^{-1}]_{2^b}$, including $r_0=0$. Compatibility gives $r_{m+1}=r_m$ or $r_m+2^m$. Boundedness, eventual constancy, and the existence of one natural start following the entire word are equivalent. Positivity requires some nonzero lift. The all-zero tower has the all-even word and fails the threshold cut $p/q=1/2$. Consequently

$$
 \big(\nexists n>0:\ T^j(n)\to\infty\big)
 \quad\Longleftrightarrow\quad
 \forall w\in E_\theta\ \forall K\ \exists m\ge K:\ r_{m+1}(w)>r_m(w).
$$

Suppose $u$ is expanding, so $\Delta=M-h>0$. Then $C>0$ and $\Delta$ is odd. The affine branch composition and its fixed point are

$$
 F_u(x)=\frac{Mx+C}{h},\qquad x^*(u)=-\frac C\Delta.
$$

This rational follows the parity word in the odd-denominator model. If the orbit reads $L$ copies from time $t$, shifting by the fixed point gives the exact identity

$$
 h^L(\Delta x_{t+bL}+C)=M^L(\Delta x_t+C).
$$

Write $\Delta=gd,\ C=gc$, for example with $g=\gcd(\Delta,C)$. Cancel $g$, then use the coprimality of $M$ and 2. The result is **$2^{bL}\mid d x_t+c$**, with positive right-hand side. In particular $2^{bL}\le\Delta x_t+C$. The one-letter case recovers $2^L\mid x_t+1$.

| Expanding word in chronological order | $\Delta$ | $C$ | Fixed point for $3n+1$ | Fixed point for $3n-1$ |
|---|---:|---:|---:|---:|
| 1 | 1 | 1 | −1 | 1 |
| 110 | 1 | 5 | −5 | 5 |
| 11110111000 | 139 | 2,363 | −17 | 17 |

For $3n-1$ the distance numerator is $d x_t-c$. It vanishes at these three positive starts. Lean checks the actual word and return for each sign. In particular the minus map has positive periodic threshold words, so the threshold-to-escape implication fails there. For $5n+1$ an expanding word again has a negative fixed point and the positive-distance argument survives with $M=5^a$. For example, the word 110 fixes $-7/17$. The 5-map threshold is $\log 2/\log 5<1/2$.

**Which sparse defects does this exclude?** The shifted-height estimate yields

$$
 2^{t+bL}\le 3^t(n+1)\max(\Delta,C).
$$

For fixed $u$, unbounded excess $bL-t\log_2(3/2)$ is impossible. This excludes every eventually expanding-periodic tail and includes arbitrarily late clean runs with $bL\ge t$. Every eventually periodic word in $E_\theta$ has an expanding period since $\theta$ is irrational. Merely requiring $L\to\infty$, or requiring the exceptional letters to have density zero, does not imply the needed excess. For example, put zeros at the squares and ones elsewhere. It has density one, while its late one-runs have length $O(\sqrt t)$. The displayed timing bound permits these lengths. Zero-density defects alone remain an open case here.

**Which single prefixes force a jump?** For an arbitrary expanding prefix of length $m$, its least lift still satisfies $2^m\mid d r_m+c$. For any earlier depth $s<m$, the test $d r_s+c<2^m$ proves some index $k$ with $s\le k<m$ is a jump. Thus a subsequence of prefixes with $\max(d,c)/2^m\to0$ forces unbounded lifts. The reduced height matters. An expanding prefix may have large raw $M-h,C$ and a large common divisor. For repeated copies the fixed point stays the same at every power. For general words its reduced height can grow fast enough that this particular test is silent.

## Aperiodic words

**Factor complexity.** Let $P_w(b)$ be the number of distinct contiguous length-$b$ factors in the infinite word. Equal factors at two times force the two starting integers to agree modulo $2^b$. If these integers differ, they are separated by at least $2^b$. Thus all the factors starting at times $0,\ldots,N$ are distinct on an injective orbit whenever their starting values are below $2^b$. The height bound makes $3^N(n+1)\le2^{b+N}$ sufficient. Lean proves that every dictionary covering these factors has at least $N+1$ entries. Taking the greatest admissible $N$ gives

$$
 P_w(b)\ge \frac{\log 2}{\log(3/2)}b-O_n(1)=1.70951129\ldots\,b-O_n(1).
$$

In particular $P_w(b)\le b+K$ at every length excludes escape. All Sturmian words have $P_w(b)=b+1$. For an irrational mechanical word, the next $b$ letters depend only on the starting rotation phase. The $b+1$ endpoints $-j\alpha\pmod1$, $0\le j\le b$, partition that phase space into at most $b+1$ half-open intervals. Such a word is aperiodic, so realizing it on a positive integer would force an injective orbit. This excludes **every slope and intercept**, even though individual Sturmian words can differ considerably in which powers they contain. On a hypothesized orbit with actual odd density $p\ge\theta$, the product correction gives $\log x_j=(p\log3-\log2)j+o(j)$. For $p>\theta$, applying the dictionary bound with this growth gives $\liminf_{b\to\infty}P_w(b)/b\ge\log 2/(p\log 3-\log 2)$. Here the error in the logarithm of the height is $o(j)$. For $p=\theta$ it forces $P_w(b)/b\to\infty$. These last asymptotic refinements are paper consequences.

**Squares with changing roots.** At times $t,t+s$, a shared $b$-letter factor and unequal starting values force $2^{s+b}\le3^s(x_t+1)$, even when the occurrences overlap. A square with root length $b$ at a fixed time thus forces a genuine midpoint return once $b>3x_t$. Expansion makes that return impossible. The Sturmian probe of slope $1/\sqrt2$ exhibits expanding square prefixes of half-lengths $3,17,99,577,3363$ within 8,192 bits. Shared-factor spacing survives sign reflection on distinct orbits. Replacing 3 by 5 in the worst-case shifted-height estimate gives $5/2>2$, so it does not give the same square exclusion.

**Complementary substitution.** Start from *any* two words $U,V$ of length $b$ and equal odd count $a$, with $M_0=3^a>h_0=2^b$. Recursively replace the pair by $(UV,VU)$. Set $D=M_0-h_0, I=C(U)+C(V)$. At level $k$, both words $P,Q$ have scale $h=h_0^{2^k}$ and multiplier $M=M_0^{2^k}$, and there is a positive integer $g$ with
$M-h=gD, C(P)+C(Q)=gI$. These identities propagate with $g'=(M+h)g$. In the concatenated prefix $PQ$, the gap and offset share the factor $g$.

$$
 \Delta(PQ)=gD(M+h),\qquad
 C(PQ)=g[D C(P)+hI],\qquad
 D C(P)+hI\le MI .
$$

The cylinder inequality at any fixed time $t$ now requires

$$
   (4^b)^{2^k}\le (2D x_t+I)(3^a)^{2^k}.
$$

Since $3^a\le3^b<4^b$, the entire substitution word has no natural lift. This mechanism works for a single prefix $PQ$ built from two different blocks. The same proof on paper works for odd multiplier $q$ and positive offset 1 when $2^b<q^a<4^b$. The coded Thue–Morse experiment takes $U=1101,V=1110$. Both $27$ and $125$ lie between $16$ and $256$, so this also excludes a positive $5n+1$ lift. On the minus control, an integer agreement $d x_t=c$ is possible. If it occurs for the actual word at an expanding prefix, that prefix returns exactly to $x_t$, which would give a periodic tail. Hence an aperiodic coded word cannot use this exception indefinitely.

The formal $3n+1$ result has a second proof for this exact code. Every aligned four-letter word contains three ones, and $16^j(x_{4j}+6)\le27^j(n+6)$. Its Thue–Morse recursion produces a square with root of length $4j$ beginning at time $4j$ for every $j=2^k$. The height and spacing bounds force $x_{8j}=x_{4j}$ once $4^j>n+6$, contradicted by the expanding root. The proof checks the coding and all these delayed squares inside Lean.

## Lift measurements

Each row follows 8,192 compressed parity bits. The greedy process chooses the no-jump bit whenever that choice keeps **every** prefix density at least $2/3$. It generates a different word for each control. The other rows use the same bits on all three maps. The Bernoulli row uses the first seed in the fixed series starting at 20261204.

| Word | Odd count on $3n+1$ | Jumps, $3n+1$ | Jumps, $3n-1$ | Jumps, $5n+1$ | Longest flat on $3n+1$ |
|---|---:|---:|---:|---:|---:|
| Periodic 110 | 5,462 | 8,191 | 2 | 4,096 | 1 |
| Mechanical slope $1/\sqrt2$ | 5,792 | 4,177 | 4,015 | 4,140 | 15 |
| Tilted Thue–Morse | 6,144 | 4,150 | 4,043 | 4,102 | 12 |
| Bernoulli $p=0.7$ | 5,709 | 4,077 | 4,115 | 4,097 | 13 |
| Greedy floor $2/3$ | 5,462 | 1,359 | 1 | 1,328 | 89 |

A jump at step $i$ adds $2^i$ to the lift. Reflection gives $r_m^-=-r_m^+\pmod{2^m}$ on the same word, so above the first nonzero binary digit the two digit strings are complementary. For the greedy minus control the seed becomes 1 on the very first jump and stays there. The $3n+1$ greedy run proves only a finite jump count. No lower bound for its asymptotic jump density follows.

The script also tracks $\log_2((d+c)/2^m)$ after exact gcd reduction, over expanding prefixes only. Negative values can detect a jump by comparing against the earlier lift. They have a different interpretation on the minus map when the distance numerator vanishes.

| Word | $m$ | $3n+1$ log height | $5n+1$ log height |
|---|---:|---:|---:|
| Sturmian, expanding square | 6,726 | −2,954.210 | −1,203.596 |
| Same Sturmian, later prefix | 8,192 | +988.530 | +5,257.466 |
| Tilted Thue–Morse, substituted prefix | 8,192 | −3,317.987 | −1,051.794 |
| Bernoulli, first seed | 8,192 | +858.955 | +5,064.632 |
| Greedy | 8,192 | +466.920 | +4,483.796 |

Across 16 Bernoulli seeds the jump-count ranges were 3,998–4,194, 3,999–4,195, and 4,035–4,179 respectively. There is also a probabilistic reason for infinite jumps. Conditional on the past, precisely one choice of the next bit jumps, so its probability is $p$ or $1-p$. For $0<p<1$, the chance of no jump throughout the next $k$ positions is at most $\max(p,1-p)^k$. The bounded martingale-difference law of large numbers gives lower jump density at least $\min(p,1-p)$ almost surely. This is an almost-sure assertion under a word law and allows exceptional individual words. Full-support Bernoulli words also contain arbitrarily long powers of each fixed block almost surely, by independent disjoint trials. It is the *timing* of those occurrences that matters for the block test.

## The short-interval estimate and its controls

Write $S_m(H)=\sum_{1\le n\le H}2^{o_m(n)}$ and $R_m(H)=2^m S_m(H)/(H3^m)$. In Lean the precise hypothesis is $\exists C,A\in\mathbb N\ \forall H\ge1\ \forall m,\ 2^m S_m(H)\le CH^A3^m$. Ceilings of real constants suffice on this domain. All constants are independent of $H,m$.

Take $H=n$. Until an odd input in $\{1,3,5\}$ is reached, $(3x+1)^3\le32x^3$ on odd steps. Even steps halve exactly. Therefore $8^m x_m^3\le n^3 32^{o_m}$. Raising the individual moment inequality to the fifth power gives $256^m\le P\,243^m$, where $P=n^3(Cn^A)^5$. Since $256^{16}\ge2\cdot243^{16}$, and each of $1,3,5$ reaches 1 within five compressed steps, Lean gets the **total** compressed hitting-time bound

$$
 j\le 16(\lfloor\log_2 P\rfloor+1)+5 .
$$

This is $O(\log(2+n))$ for fixed constants. The standard orbit then reaches 1 by the clock identity $j+o_j\le2j$. In the other direction, a uniform logarithmic hitting time implies the moment inequality on paper. After the hit, the two-cycle contributes at most one odd bit per pair of steps. A polynomial factor in $n$ absorbs the initial transient on summation. A uniform bound of this kind controls the time to 1 for every seed.

**Exact finite-height result, uniform in time.** For $3n+1$, the maximum over every $m\ge0$ and every $1\le H\le131072$ is

$$
 \frac{42{,}060{,}480{,}512\cdot 2^{45}}{83\cdot3^{45}}
   = 6.035169612337781\ldots .
$$

The maximizing pair is $(m,H)=(45,83)$, and seed 27 uniquely attains the highest odd count, 33, in that interval. The scan compares integer cross products for every height and time through 223. By time 222 every tested seed had entered $\{1,2\}$. Thereafter $R_{m+2}(H)=8 R_m(H)/9$ for every tested height. This checks the entire remaining time range. At $m=32$ the peak is only $2^{1.24369\ldots}$ at $H=221$, illustrating what a powers-of-two time grid misses.

The three-map comparison scans every $H\le131072$ at $m=8,16,32,64,128,256,512$, and every $H\le8192$ at $m=1024,2048,4096$. Entries give the maximizing $H$ and $\log_2 R_m(H)$, rounded after integer comparisons.

| $m$ | $3n+1$ | $3n-1$ | $5n+1$ |
|---:|---:|---:|---:|
| 32 | 221, +1.24369 | 1, +13.2812 | 10,682, +0.05536 |
| 64 | 2,239, +0.64080 | 1, +26.5624 | 114,757, −0.20676 |
| 512 | 130,631, −36.23049 | 1, +212.4992 | 69, −7.02436 |
| 4,096 | 8,027, −343.49500 | 1, +1699.9936 | 7,085, −265.76350 |

The minus map has $R_m(1)=(4/3)^m$, which rules out every fixed $C,A$. The same tilt on the 5-map can decay on the sampled intervals despite its known positive cycles away from 1. Its slope threshold lies below the fair frequency, and the cubic contraction inequality used for 3 fails. At $H=2^m$, parity bijection gives mass $3^m$ for all three maps. Removing its last, all-even seed gives $R_m(2^m-1)=(1-3^{-m})/(1-2^{-m})$ for $m\ge1$. Thus the spectacular all-odd plus trajectory from $2^m-1$ does not produce a large **interval** peak at that height. No finite height range bounds the growth of the maximum as $H\to\infty$.

## Short-interval Syracuse character sums

For every odd seed $1\le y\le H$, advance $J$ odd epochs by $y\mapsto(qy+d)/2^{v_2(qy+d)}$. The empirical law $\mu$ is the histogram of endpoints modulo $243$. At $q=3$ the reference $\nu$ independently samples each halving exponent with $\Pr(A=a)=2^{-a}$ for $a\ge1$. Five odd steps erase the initial residue modulo $3^5$. The code sums the geometric tails exactly in each exponent class modulo $\mathrm{ord}_{243}(2)=162$. The two signs give reflected reference laws. At $q=5$ every branch permutes the residues, so the reference uses uniform initial residues and stays uniform.

Each table entry is the total variation distance followed by the greatest absolute discrepancy in a primitive character, $\max_{3\nmid h}|\sum_r(\mu(r)-\nu(r))e^{2\pi ihr/243}|$. The histograms and reference probabilities are exact. The displayed Fourier maxima use floating-point evaluation. All 32,768 odd seeds through $H=65535$ contribute. The script also reports $H=255,4095$ and intermediate epochs.

| Odd epochs | $3n+1$ | $3n-1$ | $5n+1$ |
|---:|---:|---:|---:|
| 5 | 0.03420, 0.04235 | 0.03377, 0.04190 | 0.02523, 0.01619 |
| 24 | 0.42575, 0.42102 | 0.48062, 0.58201 | 0.06062, 0.02506 |
| 192 | 0.99603, 1.08649 | 0.78971, 0.91586 | 0.06882, 0.02823 |

By epoch 192 the plus histogram is concentrated at 1, whereas the independent reference assigns 1 mass about 0.0039683. Thus a uniform-in-time approximation by that reference fails even on this interval of returning orbits. The minus data also separate sharply at late times, for a different positive cycle structure. Tao's theorem uses approximate transport for a **first-passage** random variable and gives a logarithmic-density conclusion. Our fixed-epoch experiment measures a different distribution. In particular, assuming long-time stationary mixing on a fixed short interval would discard the arithmetic information that entry into a cycle reveals. [Tao, *Almost all orbits of the Collatz map attain almost bounded values*](https://arxiv.org/abs/1909.03562)

## What remains for Wave 3

1. **Pointwise lift growth.** It suffices to force one strict jump beyond each cutoff for every single threshold word. A candidate for escape now needs unbounded multipliers, sufficient factor complexity, and reduced fixed-point heights large enough to evade the jump test. Words of critical density with bounded *upper* discrepancy are eliminated, as are all the complementary expanding substitutions above. High-complexity words with no suitably early returns and no small reduced heights remain. A Bernoulli-almost-sure jump result cannot resolve the exceptional words that encode ordinary integers.
2. **Defects and approximate substitutions.** For two successive prefixes in a proposed coding, bound the gcd of $3^{o_m}-2^m$ and $C_m$, or prove a replacement for the invariant $C(P)+C(Q)=gI$ when a controlled number of letters change. The actual target is $d r_s+c<2^m$ beyond each $s$. Merely showing a large gcd, increasing repeat lengths, or a small fraction of defects supplies no such comparison.
3. **A height-uniform moment bound.** By positivity, the desired polynomial interval estimate is equivalent up to one extra power of $H$ to $\sup_m 2^{o_m(n)}(2/3)^m\le Cn^A$ for each $n\ge1$, with common constants. One direction takes $H=n$ and the other sums the individual inequalities. A transfer argument needs an upper bound on that excess before each individual stopping time, including the rare starts dominating the interval sum. The minus seed 1 falsifies any sign-blind argument immediately. The finite-height maximum provides a benchmark for a proposed estimate and leaves the height dependence open.

## Lean theorem registry and verification

All 49 public theorems below belong to `Collatz.Wave2.EscapeObstruction`. The definitions use the Wave 1 compressed parity convention and import the two requested Wave 1 modules. The registry distinguishes the general finite dictionary theorem and the exact Thue–Morse exclusion from the real asymptotics derived above.

| Subject | Kernel-checked declarations |
|---|---|
| Prefix arithmetic and reconstruction | `minimalLift_eq_mod_iff`, `minimalLift_compatible`, `minimalLift_next`, `natural_word_iff_bounded`, `wordOdds_itinerary`, `minimalLift_congruence`, `bounded_lift_iff_eventually_constant` |
| Exact correction, threshold, and clocks | `escape_product_identity`, `distinct_correction_bound`, `distinct_product_bounds`, `threshold_of_injective`, `escapes_iff_threshold`, `escapes_iff_ordinary` |
| Escape and jumps | `escape_exists_iff_bounded_lift`, `no_escape_iff_infinite_jumps`, `multiplier_spike`, `escape_unbounded_multiplier`, `escapes_iff_unbounded_multiplier`, `bounded_threshold_word_constraints` |
| Powers, sign, height and timing | `expandingBlock_identity`, `expandingBlock_reduced_dvd`, `expandingBlock_size`, `expandingBlock_signed_fixedPoints`, `signed_expanding_phases`, `expandingBlock_timing`, `no_late_long_expanding_blocks`, `no_expanding_periodic_tail`, `no_small_height_expanding_prefixes`, `reduced_height_forces_jump` |
| Repeated factors and dictionary size | `sameBlock_spacing`, `sameBlock_growth`, `squarePrefix_size`, `long_squarePrefix_returns`, `expandingSquare_length`, `factor_dictionary_size`, `factor_dictionary_growth`, `no_escape_additive_complexity` |
| Four-letter cap and exact coded word | `cappedFours_height`, `cappedFours_delayedSquare_returns`, `no_injective_cappedFours_delayedSquares`, `noNatural_codedThueMorse` |
| Complementary substitutions | `concatenation_coefficients`, `complementary_invariant`, `complementary_reduction`, `complementary_prefix_bound`, `no_natural_complementary_substitution` |
| Conditional moment theorem | `prehit_cube_bound`, `shortInterval_stopping_bound`, `shortIntervalMoment_implies_conjecture` |

From the repository root, reproduce the kernel check and the complete experiment with

~~~sh
lake env lean Collatz/Wave2/EscapeObstruction.lean
python3 -B scripts/wave2_2b.py
~~~

Both commands exited 0. Lean 4.36.0 checked the isolated module and all 49 final `#print axioms` queries. The axiom union is `propext`, `Classical.choice`, `Quot.sound`. The module contains zero proof placeholders and zero custom axioms. The exact form of the conditional conclusion is `Collatz.Conjecture` from the frozen statement, whose SHA-256 is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. The finite moment maximum is an integer Python computation with a two-cycle tail argument. The unbounded-height estimate and the universal exclusion of escape remain unproved. [Frozen statement](../../Collatz/Statement.lean) · [Wave 1B](../wave1/1b-adelic-spectral.md) · [Wave 1D](../wave1/1d-adversarial-barriers.md)
