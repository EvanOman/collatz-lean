# Wave 4B · Conditional survivor decay and Syracuse renewal phases

The nested-survivor criterion holds for constant and variable hit rates. The conditional inequalities must hold at a common cutoff through each finite depth. For the Syracuse law, every primitive Fourier coefficient at conductor $3^k$, $k\ge2$, has modulus at most **$3/7$**. The pair-product proof also gives an explicit conductor-dependent bound and reduces further decay to counting total-three pairs whose actual phase is far from an integer. [Wave 4B Lean module](../../Collatz/Wave4/DensityAndRenewal.lean)

The experiment rules out one proposed mechanism for proving the survivor criterion. At $X=10^6$, all plus-map starts reached 1 by stage 14. Yet after stage 4, a fresh four-Syracuse-step block on the 303,478 survivors had total variation **0.497798** from the model modulo 81, up from **0.004435** on fresh starts. The particular first-stage hit rate also tends to zero as $X\to\infty$. The parity argument below explains that limit independently of the data. [Reproducible experiment](../../scripts/wave4_4b.py)

## Certified removal and the sign control

Let $S_j(X)$ be a finite set of starts, with $S_0(X)=[1,X]$. Each stage is a subset of its predecessor. A start removed from one stage to the next must belong to the specified target $A$. For $A=\mathrm{Basin}(1)$, membership requires a finite raw path to 1. With $P_r=\prod_{j<r}(1-\delta_j)$, the rate hypothesis is

$$
\forall r\,\forall M\,\exists X\ge M\,\forall j<r,\qquad
|S_{j+1}(X)|\le(1-\delta_j)|S_j(X)|.
$$

At that same $X$, every start outside $A$ survives through depth $r$, giving $|[1,X]\setminus A|\le |S_r(X)|\le XP_r$. Taking the upper density in $X$ gives $1-P_r\le\overline d(A)$. If $P_r\to0$, the upper density is one. Wave 3A's Mazur reduction then gives the frozen `Collatz.Conjecture` under `HasPositiveLowerDensityPredecessors`. The proof only needs $\delta_j\le1$ to multiply the inequalities. For rates in $[0,1]$, divergence of $\sum_j\delta_j$ suffices. For example, $\delta_j=1/(j+2)$ leaves exactly $P_r=1/(r+1)$. [Wave 3A reduction](../../Collatz/Wave3/DensityAmplification.lean) · [T3 density conventions](../../Collatz/Theory/KrasikovLagariasAndDensity.lean)

For every disjoint set $B$, each finite product satisfies $P_r\ge\underline d(B)$. This obstruction needs no Mazur hypothesis. In the minus-map specialization, Lean supplies disjointness for the basins of 1 and 5, or 1 and 17. Positivity of the chosen basin's lower natural density is an explicit premise. The finite counts below independently identify which basins the observed survivors occupy. [Wave 3D minus basins](../../Collatz/Wave3/Wave3RedTeam.lean)

## When two nearby phases can both be bad

Use zero-based pair index $j$, modulus $N=3^k$, and $B$ equal to the cumulative wait **including the pair being tested**. Write $z(j,B)=9^j2^{-B}\xi\bmod N$ and $d(z)=\operatorname{dist}(2z.\mathrm{val}/N,\mathbb Z)$. Moving from one tested phase to the next multiplies by $9\,2^{-b}$, where $b$ is the **next** total. In T4's recursion a pair first multiplies its incoming frequency by $2^{-b}$ to obtain the tested $z$, then passes $9z$ to the tail. The two conventions agree in `pairDistanceSum_transport`. [T4 pair definitions](../../Collatz/Theory/FourierAndRenewal.lean) · [Tao, §7.1](https://arxiv.org/html/1909.03562v7#S7.SS1)

Let $U,V$ be the centered integer representatives of $2z(j,B),2z(j+1,B+3)$. Then $8V\equiv9U\bmod N$. If both distances are at most $\varepsilon$ and $17\varepsilon<1$, then $|8V-9U|<N$, hence $8V=9U$. Lean proves the exact test in this regime,

$$
\max(d(z(j,B)),d(z(j+1,B+3)))\le\varepsilon
\quad\Longleftrightarrow\quad
\exists t\in\mathbb Z,\quad U=8t\ \land\ 9|t|\le N\varepsilon .
$$

On the left-hand event $V=9t$. Exceptions survive even at primitive frequencies and arbitrarily large $k$. Take $\xi=32$ and the first two pair totals both equal to three. Their distances are at most $8/N$ and $9/N$. Conversely, a sufficiently small first phase whose centered numerator fails the divisibility test must exit the bad set on that step. The proof uses modular division by eight throughout. [Exact window, converse and primitive example](../../Collatz/Wave4/DensityAndRenewal.lean)

For displacements $(a,b)$ up and right, $(2^b+9^a)\varepsilon<1$ forces the integer identity $2^bV=9^aU$ at bad endpoints. The two lattice segments through their common upper-left corner then consist entirely of bad sites. In the rightward and downward cone, a displacement $(a,-c)$ multiplies the phase distance by exactly $9^a2^c$ while the scaled starting distance stays below a half period. Its $\varepsilon$ sublevel set there has boundary $a\log9+c\log2=\log(\varepsilon/d_{\rm corner})$ for $d_{\rm corner}>0$. For a primitive frequency and $2j<k$, $d(z(j,B))\ge9^j/3^k$. This excludes a terminal strip for any fixed small $\varepsilon$. Tao's full Lemma 7.4 also constructs the global disjoint triangle decomposition and proves separation for all its components. [Tao, §7.2, Lemma 7.4](https://arxiv.org/html/1909.03562v7#S7.SS2)

## Quantitative Fourier bounds

Write $\phi_k(\xi)=\widehat{\mathrm{syrLaw}_k}(\xi)$ using T4's counting-measure convention.

**Total-three and white visits.** Let $C$ count totals equal to three among $m$ independent pairs. Each pair has this total with probability $1/4$. Lean gives $\mathbb E\,2^{-C}=(7/8)^m$ and $\Pr(C\le r)\le2^r(7/8)^m$. Thus the probability of at most $\lfloor m/8\rfloor$ such pairs decays exponentially. Let $W_\varepsilon$ count those pairs whose *transported* phase has distance $>\varepsilon$. Each such visit contributes at least $\varepsilon^2$ to T4's sum $D$ of squared distances. For $\varepsilon\ge0$, every frequency satisfies

$$
|\phi_{2m}(\xi)|\le\mathbb E\exp(-2\varepsilon^2 W_\varepsilon),
\qquad
|\phi_{2m}(\xi)|\le e^{-2R}+\Pr(D<R).
$$

Both expectations use the independent positive geometric waits. The second inequality holds for any real $R$. [T4 disintegration](../../Collatz/Theory/FourierAndRenewal.lean) · [White-count and tail comparisons](../../Collatz/Wave4/DensityAndRenewal.lean)

**Primitive spacing alone.** The primitive phase floor and mark probability $1/4$ yield the following unconditional even-conductor bound directly from `fourier_syrLaw_pair_product` and `conditioned_pair_fourier_decay`,

$$
|\phi_{2m}(\xi)|\le
\prod_{\ell=1}^{m}\frac{3+\exp(-2/81^\ell)}4 .
$$

The right side is about 0.993903 at $m=1$ and 0.993827 at $m=2$. It stays **at least $159/160$** at every depth. Each factor's deficit from one is at most $81^{-\ell}/2$, whose sum is $1/160$. This lower bound concerns the expression on the right only. [Grid product and obstruction](../../Collatz/Wave4/DensityAndRenewal.lean)

**Small conductors.** At modulus three, Plancherel and conjugate symmetry give $|\phi_1(\xi)|^2=1/3$ for both primitive characters. At modulus nine, the numerators of the masses in the three fibers modulo 3 are $(0,0,0)$, $(8,11,2)$ and $(16,4,22)$, all over 63. Subtract the median in each fiber. A primitive character annihilates every function constant on those fibers, and the residual has $\ell^1$ mass $27/63=3/7$. T4's one-step Fourier recurrence averages unit phases times coefficients at projected unit frequencies. Any uniform primitive bound therefore propagates to the next conductor. Thus $|\phi_k(\xi)|\le3/7$ for all $k\ge2$, including odd $k$. [T4 exact small laws](../../Collatz/Theory/FourierAndRenewal.lean) · [Shift residual and conductor induction](../../Collatz/Wave4/DensityAndRenewal.lean)

## Survivor experiment

The raw map halves an even input and sends odd $n$ to $qn+d$. Stage zero includes every start. For $j\ge1$ the deadline is $T_j=2j\lceil\log_2X\rceil$ raw steps at the reported scales. A hit at time zero counts. Only a witnessed visit to 1 removes a start. The program records known non-1 cycles separately and keeps every other missing hit censored at the deadline. It uses exact integers, exact rational model laws through modulus 81, and a parity-block shortcut checked against raw iteration. The last scale uses one common sample of 100,000 distinct starts drawn without replacement with seed 4002. [Experiment and self-checks](../../scripts/wave4_4b.py)

| $X$ | Cohort | Plus first-round hit rate | Plus first empty stage | Minus final survivors (5 + 17) | $5n+1$ final survivors (13 + 17 + unresolved) |
|---:|---:|---:|---:|---:|---:|
| 10,000 | census | .078700 | 10 | 3,213 + 3,543 | 383 + 87 + 9,274 |
| 100,000 | census | .033020 | 11 | 32,104 + 34,866 | 1,670 + 380 + 96,968 |
| 1,000,000 | census | .013885 | 14 | 323,351 + 348,970 | 7,327 + 1,671 + 986,678 |
| 10,000,000 | sample | .006570 | 13 | 32,577 + 34,884 | 314 + 73 + 99,405 |

In the same order of cutoffs, the first-round minus hit rates were .062000, .026500, .011007 and .005440. The $5n+1$ rates were .014000, .003570, .000888 and .000310.

For $X=10^6$ the stride is 40. Each cell gives $|S_j|$ and the hit rate **from stage $j-1$ to $j$**, where $\delta_{j-1}=1-|S_j|/|S_{j-1}|$. The executable also outputs the intermediate stages. A zero denominator gives an undefined rate.

| Stage $j$ | $3n+1$ | $3n-1$ | $5n+1$ |
|---:|---:|---:|---:|
| 1 | 986,115 / .013885 | 988,993 / .011007 | 999,112 / .000888 |
| 2 | 788,370 / .200529 | 874,258 / .116012 | 997,374 / .001740 |
| 4 | 303,478 / .424099 | 699,921 / .069671 | 996,150 / .000413 |
| 6 | 37,995 / .689261 | 675,386 / .009897 | 995,837 / .000119 |
| 8 | 2,624 / .760955 | 672,488 / .000706 | 995,782 / .000006 |
| 10 | 101 / .812963 | 672,323 / .000065 | 995,751 / .000017 |
| 12 | 4 / .857143 | 672,321 / 0 | 995,687 / .000027 |
| 14 | 0 / 1 | 672,321 / 0 | 995,676 / 0 |
| 20 | 0 / undefined | 672,321 / 0 | 995,676 / 0 |

All 672,321 late minus survivors reached one of the two known non-1 cycles. Every later stage has exactly zero hit rate for that cohort. For $5n+1$, the 986,678 unresolved starts through $10^6$ retain an unknown eventual fate. Finite equality of two consecutive survivor counts here establishes only the rate for that interval. [Experiment](../../scripts/wave4_4b.py)

### Which residues move toward the model?

For each $b=1,\ldots,4$, the program records the original survivor modulo $3^b$, the endpoint after $b$ accelerated odd steps from its odd part, and at selected stages the endpoint of a **fresh** block started from the odd part of the actual state at the raw deadline. It also records original residues modulo $2,4,8,16$. For the plus map, $b$ odd steps erase the initial affine term modulo $3^b$. This makes the matched endpoint comparison with T4 meaningful. The minus affine offset has the opposite sign, so its matched independent-wait reference is the reflection of the plus law. For $5n+1$ the ternary comparison is a cross-map diagnostic. Each TV value uses half the $\ell^1$ distance. [Law and path definitions](../../Collatz/Theory/FourierAndRenewal.lean) · [Implementation](../../scripts/wave4_4b.py)

| $3n+1$, $X=10^6$ | Stage 0 | Stage 4 | Stage 8 |
|---|---:|---:|---:|
| Original starts mod 81 vs uniform | .000018 | .005113 | .071270 |
| Original starts mod 81 vs Syracuse law | .506059 | .505481 | .506675 |
| Original starts mod 2 vs uniform | 0 | .057062 | .202744 |
| Original starts mod 4 vs uniform | 0 | .057553 | .230183 |
| Original starts mod 8 vs uniform | 0 | .086013 | .291159 |
| Original starts mod 16 vs uniform | 0 | .086893 | .319360 |
| Four odd steps from original starts, mod 81 vs law | .004435 | .081523 | .266103 |
| Fresh endpoint mod 3 vs law | .000034 | .096200 | .182292 |
| Fresh endpoint mod 9 vs law | .000223 | .234847 | .344700 |
| Fresh endpoint mod 27 vs law | .001128 | .415077 | .534713 |
| Fresh endpoint mod 81 vs law | .004435 | .497798 | .667690 |

Original starts already include multiples of three, whereas the positive Syracuse law gives them zero mass. At the largest sampled scale the fresh mod-81 plus distances at stages 4 and 8 were .471139 and .619162. The discrepancy persists across scales. Stage 8 at the smallest cutoff has just 15 surviving starts, so its measurements carry much less information. The fresh probe conditions only on survival up to the deadline. It follows the raw map through any subsequent hit of 1, which can concentrate endpoint mass. A marginal TV statistic at fixed precision does not estimate the conditional probability of a raw path to 1.

At $X=10^6$ the late minus survivors had start TV .002020 from uniform modulo 81. Against the mixture of uniform raw-cycle time laws, weighted by the observed 5- and 17-basin counts, their **starting** TV was .776904, while their **actual state at time 800** had TV .053379. The latter measures phase bias at one fixed observation time. The fresh endpoint TVs from the reflected Syracuse law were .004381 initially, .555505 at stage 4, .622745 at stage 8 and .636405 at stage 20, all modulo 81. For $5n+1$, the fresh mod-81 TVs from the plus reference were .506141, .504949, .503826 and .505154. Membership, initial residue, and orbit location give different answers to the proposed invariant-measure test. [Experiment](../../scripts/wave4_4b.py)

### Why this first-stage hit rate goes to zero

Lean checks the deterministic parity inequality below. The binomial count and asymptotic estimate that follow it are deductions on paper.

Put $L=\lfloor\log_2 X\rfloor$ and let $a$ count the odd steps in the first $L$ shortcut iterations, where an odd step includes its subsequent halving. The endpoint $y$ occurs at raw time $L+a$ and $2^L y\ge3^a n$. If a raw hit occurred by that time, then $y\le4$ by the 1-cycle. If a hit instead occurred between $L+a$ and $T$, each remaining raw step can reduce the state by at most a factor of two. Consequently every start hitting by $T$ satisfies

$$
3^a n\le4\cdot 2^L \quad\text{or}\quad n6^a\le2^T .
$$

This is `fast_raw_hit_parity_obstruction`. Wave 1's parity bijection identifies the distribution of $a$ on a full residue system modulo $2^L$ with $\mathrm{Binomial}(L,1/2)$. Each residue occurs at most twice up to $X$. Chebyshev bounds the fraction on a full residue system with $a<2L/5$ by $25/L$. Also discard $n<2^L/L$. Altogether these exclusions affect $O(X/L)$ starts. For the rest, $3^a n/2^L\ge3^{2L/5}/L\to\infty$. At $T=2\lceil\log_2X\rceil$, $2^T\le4\cdot2^{2L}$ and $n6^a/2^T\ge(36/32)^{L/5}/(4L)\to\infty$. Both alternatives eventually fail. Thus **$\delta_0(X)=O(1/\log X)$**. A uniform positive rate from stage zero is impossible for this schedule on the plus map itself. The variable-rate theorem permits $\delta_0=0$. [Parity bijection and affine identity](../../Collatz/Wave1/AdelicSpectral.lean) · [Checked finite obstruction](../../Collatz/Wave4/DensityAndRenewal.lean)

## Public Lean theorems

All declarations below are in `Collatz.Wave4`. The first group uses Wave 3A's raw `Basin` and density conventions. The renewal groups use T4's `pairDistanceSum`, `pairTotalsMean`, and `syrLaw`. [Checked source and trailing axiom audits](../../Collatz/Wave4/DensityAndRenewal.lean)

| Result | Declarations |
|---|---|
| Density conventions and rate products | `densityAt_eq_naturalDensityRatio`, `survivalProduct_tendsto_zero_of_sum`, `survivalProduct_harmonic` |
| Finite counting and upper density | `survivor_count_bound`, `survivor_decay_density_bound`, `survivor_decay_upperDensity_one` |
| Conditional implications for the frozen conjecture | `survivor_decay_implies_conjecture`, `constant_survivor_decay_implies_conjecture` |
| Disjoint-basin lower bound and minus specialization | `disjoint_basin_le_survival_product`, `disjoint_basin_blocks_survivor_decay`, `minus_basin_blocks_survivor_decay` |
| Raw time and parity obstruction | `fast_raw_hit_parity_obstruction` |
| Frequency indexing and lifts | `renewal_frequency_step`, `pairDistanceSum_transport`, `renewal_frequency_cross_mul`, `phaseNumerator_cast`, `abs_phaseNumerator` |
| Near-point separation, exact exception and sharpness of the window | `bad_phase_cross_mul`, `bad_phase_escape_step`, `bad_phase_escape_step_iff`, `consecutive_small_primitive_phases` |
| Triangle geometry and primitive floor | `renewal_frequency_triangle`, `triangle_phase_exact`, `bad_phase_common_corner`, `primitive_phase_floor` |
| Distance-sum lower bounds | `gridDistanceSum_le`, `gridDistanceSum_le_pairDistanceSum` |
| Renewal probability, count moment and lower tail | `renewalWeight_hasSum`, `norm_pairTotalsMean_le_renewalMean`, `renewal_half_count`, `renewal_count_lower_tail` |
| White visits and accumulated-distance tail | `whiteCount_le_pairDistanceSum`, `fourier_syrLaw_white_count`, `fourier_le_distance_tail` |
| Marked grid product and its limitation | `renewal_grid_product`, `primitive_fourier_grid_product`, `grid_product_lower_bound` |
| Pair-based contraction and propagation | `primitive_fourier_nine_bound`, `primitive_fourier_bound_step`, `primitive_fourier_uniform_bound`, `primitive_fourier_lt_one` |
| Exact modulus three and the propagated bound | `primitive_fourier_three_sq`, `primitive_fourier_sqrt_third` |
| Fiber medians at modulus nine and the $3/7$ bound | `fourier_le_shift_residual`, `primitive_fourier_nine_medians`, `primitive_fourier_three_sevenths` |

## Remaining obligations and Wave 5 priorities

1. **Formalize the white-visit estimate.** For some fixed small $\varepsilon>0$ and every $A>0$, bound the Laplace transform of $W_\varepsilon$ uniformly in primitive $\xi$ by $C_A m^{-A}$. For example, a uniform lower-tail estimate $\Pr(W_\varepsilon<L_A\log m)=O_A(m^{-A})$ with $2\varepsilon^2 L_A\ge A$ would suffice for $m\ge2$. The unmarked count's exponential lower tail leaves the correlation between a mark and its transported phase untreated. The local triangle results give building blocks for Tao's global decomposition, holding-time first passage, and repeated crossings. An even-level bound propagates to the intervening odd level by the one-step recurrence. Proposition 1.17 is a published theorem; these are obligations for its Lean formalization. [Tao, §§7.2–7.4 and Proposition 7.3](https://arxiv.org/html/1909.03562v7#S7)
2. **Choose a viable certification schedule.** For the tested raw budget, allow zero rate in the initial round, or change the initial budget or certificate. Prove common-cutoff rates on the *actual survivors* for later rounds whose cumulative retention tends to zero. The finite exhaustion of a fixed interval takes the depth limit with $X$ fixed. The theorem instead requires arbitrarily large $X$ at each fixed depth.
3. **Test a conditional transfer to a target.** Choose a specified raw event, such as future entry into the verified floor, and bound its probability on survivor paths with the information retained at the deadline. A successful transfer would have to account for the observed state, its valuations, and the certification event. Neither Tao's estimate on independent geometric waits nor an unconditioned residue histogram supplies that inequality. The 5 and 17 minus components provide a direct falsification test for a proposed transfer. [Wave 3A floor reduction](../../Collatz/Wave3/DensityAmplification.lean)

## Verification and reproduction

From the repository root, run

~~~sh
lake env lean Collatz/Wave4/DensityAndRenewal.lean
python3 -B scripts/wave4_4b.py --histograms
~~~

The Lean 4.36.0 run checks 46 public theorems with one trailing axiom report per theorem and zero warnings. The reported dependencies are drawn only from `propext`, `Classical.choice`, and `Quot.sound`. The frozen statement has SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. The experiment emits 252 JSON records, one per map, cutoff and stage, with exact removed/previous counts and histograms. TV values are rounded to six decimals. `null` identifies an empty sample for the given statistic. [Frozen statement](../../Collatz/Statement.lean) · [Experiment](../../scripts/wave4_4b.py)
