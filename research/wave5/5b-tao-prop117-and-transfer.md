# Wave 5B · Primitive Fourier decay and fixed-floor transfer

**KERNEL-VERIFIED — Tao Proposition 1.17.** For every real $A>0$ there is a $C_A>0$ such that, for every $k\ge1$ and every unit $\xi\bmod 3^k$, the Fourier coefficient of the Syracuse offset law satisfies $|\widehat{\mu_k}(\xi)|\le C_A k^{-A}$. The Lean proof derives the requisite white-visit inequality from the paired renewal law. The proof of the long-crossing estimate combines a binomial row probability with a sieve modulo powers of two. The formal statements are named `tao_prop_1_17` for natural exponents and `tao_prop_1_17_real` for real exponents. [Lean module](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3736) · [Tao v7, Proposition 1.17](https://arxiv.org/html/1909.03562v7#S1.Thmtheorem17.1)

**LEAN — Structural transfer.** A specified schedule of bounded orbit segments and exact backward targets gives a finite upper bound on the number of starts outside the basin of 1. The normalized bound tending to zero along arbitrarily large cutoffs suffices for upper natural density one. The implication to the frozen conjecture retains Wave 3's explicit Mazur predecessor hypothesis. [Wave 3 reduction](../../Collatz/Wave3/DensityAmplification.lean) · [Wave 5B transfer](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3680)

## The Fourier theorem contract

**SOURCE AND LEAN — Distribution and convention.** Starting from offset zero, take $k$ independent positive waits with $\Pr(a=t)=2^{-t}$ for $t\ge1$. At each step update $x$ to $2^{-a}(3x+1)$ modulo $3^k$. T4's `geometricOrbitMean_syrLaw` identifies the final law against every complex test function with $\mu_k=\mathrm{syrLaw}(k)$. The complex mass in the new declarations is its definitional cast. Changing the character sign conjugates its Fourier coefficient. For $k\ge1$, a unit frequency is exactly a residue with $3\nmid\xi$. Rounding a real exponent up to the next integer gives the stated real-exponent version. [T4](../../Collatz/Theory/FourierAndRenewal.lean) · [Tao, equation 1.29](https://arxiv.org/html/1909.03562v7#S1.E29)

**LEAN — Triangle geometry.** For a terminal modulus $N=3^k$, pair index $j$, and cumulative wait $B$, let $U$ be the centered numerator of $2\,9^j2^{-B}\xi\bmod N$. At $2j\le k$, $9^j\mid U$. A site with distance at most $\varepsilon<1/2$ has the unique signed integer label $L=2^BU/9^j$. A site belongs to the class with label $L$ exactly when

$$
  2^B\mid L,\qquad
  9^jL\equiv 9^j(2\xi)\pmod{3^k},\qquad
  9^j|L|\le 3^k\varepsilon 2^B.
$$

The first condition bounds the row by $v_2(L)$ for a nonzero label. The second specifies a leftmost column. The last is the sloping edge in logarithmic coordinates. Primitive frequencies give nonzero labels for $2j<k$. Nearby black sites with displacement $(a,b)\ge0$ have the same label when $(2^b+9^a)\varepsilon<1$. These statements concern the nonnegative lattice visited by the process. [`black_iff_unique_triangle`, `phase_triangle_shape`, and `triangle_separation_ne`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L1672)

**LEAN — Exiting the top.** Suppose the current site lies $s$ rows below its triangle top. Moving $a$ columns and $s+b$ rows lands on white when $2(j+a)\le k$, $9^a\le2^s$, $b>0$, and $(2^b+1)\varepsilon<1$. Indeed the site in the same final column on the top row still has the original label. A black site just above it would share the label and violate its top-row bound. At even conductor $k=2m$, the triangle height satisfies $2^s\le9^{m-j}\varepsilon$. [`triangle_first_passage_white` and `triangle_height_budget`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L1787)

**LEAN — Holding times.** A pair of total $u+2$ has mass $(u+1)2^{-u-2}$. The mark $u=1$ has probability $1/4$. A marked pair is white only if its transported phase is farther than the threshold. `whiteLaplace_first_mark` retains the actual pair index, cumulative wait including the mark, and remaining horizon. The no-mark term is $(3/4)^m$. The finite first-mark generating function yields $\Pr(J+V\ge R,\text{ mark reached})\le3(32/33)^R$, where $J$ counts pairs including the mark and $V$ is the accumulated wait. The law of the first marked passage over height $s$ has the uniform vertical tail $(R+1)2^{-R}+3(32/33)^R$ at height $s+2R+2$ when the initial height is at most $s$. A passage that falls outside the finite horizon contributes zero. [First-mark and marked-passage theorems](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L1045)

**LEAN — Endpoint mass.** For $m\ge1$, the probability that pair $m+1$ is marked and the preceding $m$ pairs have total excess $e$ over $2m$ equals
$$
 \frac14\binom{2m+e-1}{e}2^{-(2m+e)}
 \ \le\ \frac{1}{8\sqrt{2m+e}}.
$$
The binomial factor counts the possible positive waits. The local bound is uniform in the endpoint, with both index and height specified. `rawCrossing_mass` restricts the prefix height to be at most the barrier and sums the exact mass of the final pair. These are different finite observables. [`pairExcess_mass`, `rawCrossing_mass`, and `markedEndpoint_local_bound`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L438)

**LEAN — Geometric-scale reduction.** Fix $A\in\mathbb N$, $\varepsilon>0$, and a primitive frequency at level $2m$. At pair index $j$, remaining pair count $r=m-j$, and arbitrary incoming wait $B$, use the first $r-\lceil r/10\rceil$ pairs. A uniform Laplace bound $10^{-A}$ on this prefix for all sufficiently large $r$ suffices. Concatenation keeps the realized prefix wait in the state for the suffix. The suffix has at least $r/10$ pairs, so returning to the scale $r^{-A}$ costs at most $10^A$. Induction and Wave 4's white-count inequality give the even-conductor bound. The one-step Fourier recurrence handles odd conductors, since each projected frequency is still a unit. The conductor $k=1$ is handled separately. [`TenthBlockBound`, `whiteLaplace_power_of_blocks`, and `tao_prop_1_17_of_white_visits`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L692)

**LEAN — An explicit first contraction.** With $\varepsilon=1/512$ and $r\ge1000$, the probability of at least one white mark in the prefix above is at least $4^{-118}$. In a shallow triangle a string of marked pairs forces an exit. In a deep triangle a short overshoot followed by a mark has uniformly positive probability. This gives an independent proof of power decay at one absolute exponent $\alpha=\log_{10}(1/q)>0$, where $q=1-4^{-118}(1-e^{-2/512^2})$. [Single-mark bound and power-decay theorem](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3325)

**LEAN — Counting black sites above a deep triangle.** Let the top row be $T$, write the triangle label as $2^T v$ with $v$ odd, and fix a height $b>0$ above that row. A black site there whose column $i$ also contains the original triangle at row $T$ gives a signed witness $z$ with

$$
  9^i v\equiv z\,3^k\pmod{2^b},\qquad |z|\le(2^b+1)\delta .
$$

For $b\ge3$, the multiplicative order of 9 modulo $2^b$ is $2^{b-3}$. Within a period, each signed witness selects at most one column. When $(2^b+1)\delta<1$, the only possible signed witness is zero, which contradicts oddness. Over a window of $w$ columns the count is at most $80\delta w+2^b$. This proof uses the horizontal residues above a single common top. [Dyadic order, signed witness, and finite-window bound](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L1947)

**LEAN — From column counts to expected black marks.** Start $s$ rows below the top and put $N=s+b-4$. In the row $T+b$, a marked endpoint at pair index $i$ has a binomial weight with parameter $e=N+1-2i$. Restrict first to $|N+2-4i|\le D$. If $K$ of these columns are black at the scoring threshold $\varepsilon$, their expected count is at most $K/(8\sqrt{N+1})$. The contribution of all remaining indices is at most $N/(8D^2)$ by the binomial second moment. For $D=\lceil M\sqrt{N+1}\rceil$ and sufficiently large $s$, the whole central window has the original triangle at its top row. Apply the sieve with $\delta=8\varepsilon$. Given a per-row tolerance $\eta$, choose $M$, then $\varepsilon$, and only then choose the slab width. For any fixed width the additive $2^b$ term becomes negligible uniformly as $s$ grows. This order of choices is what permits an arbitrarily wide slab even after fixing a small phase threshold. [Row expectation and uniform deep-row theorem](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L2057)

**LEAN — Supplying marks before the deadline.** For every desired error and all sufficiently large $L$, a slab of width $80L+2$ above a sufficiently deep top contains more than $L$ marked landings with probability at least one minus that error. The deadline is $\lfloor7r/8\rfloor$. The proof bounds late raw crossing, a long wait for a mark, overshooting the slab, too few marks in a fresh block, and crossing the entire slab too rapidly. It applies to the actual finite renewal path from the incoming vertical position. [Finite and asymptotic slab supply](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3032)

**LEAN — Closing the estimate for every exponent.** Let $q=10^{-A}$. First select a per-row error and the associated scoring threshold $\varepsilon$. Then choose $M$ large enough that $e^{-2\varepsilon^2 M}$ is small and the mark-supply bound applies with $L=2M$. If a slab supplies more than $2M$ marks and the entire path has fewer than $M$ white marks, the slab must contain at least $M$ black marks. Its $160M+2$ rows have a uniformly small expected black count per row. Markov's inequality bounds the probability of this event without any independence assumption on the row counts. This gives a Laplace bound of $q/2$ at deep starts. At other starts, each of a fixed number of trials has a positive probability of a white visit. Multiplication of their Laplace costs, or earlier entry into a deep triangle, gives the block bound $q$. Iteration over the remaining pair count proves

$$
  \mathbb E\exp(-2\varepsilon_A^2 W_{\varepsilon_A})\le C_A m^{-A}.
$$

The threshold may depend on $A$. Both constants are uniform in the primitive frequency and conductor. The one-step recurrence then handles odd conductors. This is an alternative proof of the required estimate in Tao's §7 using his marked-pair setup. [Laplace, deep-triangle, and Fourier theorems](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3205) · [Tao, §7.4](https://arxiv.org/html/1909.03562v7#S7.SS4)

## Which distribution becomes uniform?

**LEAN — Counting $\ell^2$ against full additive Haar.** Split $k=h+d$ with $h\ge1$. For every $A\in\mathbb N$ the raw law satisfies

$$
  \sum_{x\bmod 3^k}\bigl(\mu_k(x)-3^{-k}\bigr)^2
  \le 3^{-d} + C_A^2 h^{-2A}.
$$

At most $3^h$ characters have conductor at most $3^h$ and their Fourier coefficients have modulus at most one. Each other character projects to a primitive character at a larger conductor. Plancherel gives the inequality. Taking $h=\lfloor k/2\rfloor$ gives faster-than-polynomial decay of the unweighted counting $\ell^2$ distance as $k$ grows. The distinction between the mass at a point and its density relative to Haar matters here as the group size grows. [`tao_prop_1_17_haar_l2`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3811)

**LEAN — Fine-scale energy.** Let $N=3^{k+1}$, $U$ be uniform on the three-element subgroup generated by $3^k$, and $E=\mu-\mu*U$. Then $N\sum_x|E(x)|^2$ is exactly the sum of the squared primitive Fourier coefficients. If their moduli are at most $D$, there are $2\cdot3^k$ terms. Consequently
$$
  \sum_x |E(x)|^2\le \tfrac23D^2,\qquad
  d_{\rm TV}(\mu,\mu*U)\le \tfrac12\sqrt{2\cdot3^k}\,D .
$$
The first norm uses unweighted counting measure on the masses. The second estimate has an exponential dimension factor and cannot on its own yield superpolynomial TV smoothing from $D=O_A(k^{-A})$. Adding an independent law $\nu$ replaces that factor in the TV bound by $\sqrt{N\sum_x|\nu(x)|^2}$ multiplying $D/2$. Tao's proof of the strong fine-scale TV statement uses a conditioned decomposition and entropy control in §6. [`tao_prop_1_17_last_digit` and `convolution_last_digit_tv`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3752) · [Tao, §6](https://arxiv.org/html/1909.03562v7#S6)

**LEAN — Global Haar obstruction.** At every positive conductor the bottom digit has masses $(0,1/3,2/3)$. Additive Haar has bottom masses $(1/3,1/3,1/3)$, and uniform measure on units has $(0,1/2,1/2)$. Projecting contracts TV. Thus the original Syracuse law stays at TV distance **at least $1/3$** from additive Haar and **at least $1/6$** from uniform on units. Both bounds are attained at modulus three. [`syr_bottom_digit` and `syr_haar_tv_floors`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L2464)

**LEAN — Total variation after an explicit shift.** At modulus $3^{k+1}$, independently add a uniform integer from $\{0,\ldots,3^k-1\}$ to the Syracuse offset. The resulting law has distance at most $\tfrac{\sqrt3}{2}C_A(k+1)^{-A}$ from full additive Haar. The shift fills exactly one representative of each class modulo $3^k$, so one further uniform top digit gives Haar exactly. Its collision energy satisfies $3^{k+1}\sum_x|\nu(x)|^2=3$. The convolution estimate therefore gives a dimension-independent TV bound. [`tao_prop_1_17_shifted_tv`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3954)

## What an adaptive schedule must prove

**LEAN — Exact misses.** Fix the entire rule for first passage before choosing $X$. Write $U_X$ for the starts in $[1,X]$ whose schedule fails. At a terminal verified floor it is empty. At a leg, include the declared exceptions and those remaining starts whose landing misses the bank and belongs to the downstream missed set. Every positive start outside the basin of 1 belongs to $U_X$. The exact sufficient estimate for this certification method is

$$
  \forall\eta>0\;\forall M\;\exists X\ge M,\qquad |U_X|\le\eta X.
$$

It equals the assertion that these certificates cover a fraction arbitrarily close to one at arbitrarily large cutoffs. It implies upper natural density one for the basin. Wave 3's explicit hypothesis of positive lower natural density for the predecessors of every positive target prime to three then implies the frozen conjecture. The formalization does not establish the estimate for ordinary raw orbits. [`dropSchedule_exact_upperDensity_one` and `firstPassage_exact_transfer`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3627)

**LEAN — Finite transfer.** Take a current window $[1,X]$, a smaller cutoff $Y$, an integer bank with paths to 1, and a raw-step budget depending on the start. Stop at the first exact bank hit or the first landing below the prescribed threshold and at most $Y$. Count failures as exceptions $E$. Bound by $K$ the number of retained sources stopping at any one smaller integer outside the bank. For $D(X)=\#\{1\le n\le X:n\notin\mathrm{Basin}(1)\}$, counting sources above each possible landing gives $D(X)\le E+K D(Y)$. A backward-bank hit composes with the witnessed forward iterate. The terminal input is the kernel-verified floor 32,767. [`firstVisitTime_spec`, `dropLeg_count`, and `dropSchedule_count`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3405)

**CONDITIONAL — A bound using only stage totals.** Fix the rules for shrinking cutoffs, budgets, thresholds, and banks. Let $L(X)=E_0+K_0E_1+K_0K_1E_2+\cdots$ until the floor. The formal inequality $|U_X|\le L(X)$ gives the alternative sufficient condition
$$
  \forall\eta>0\ \forall M\ \exists X\ge M:\quad L(X)\le\eta X.
$$
It uses simultaneous stage data from one finite schedule at each cutoff, includes actual hitting-time multiplicities, and allows depth to grow with $X$. For example one can use $Y=\max(B,\lfloor X^{3/4}\rfloor)$, a per-start power threshold, and $C\lceil\log_2 n\rceil$ raw steps per leg. A moving target and a growing clock remove the premises of the two Wave 4 first-stage obstructions for large starts. The normalized-loss inequality is still open for these rules. The finite bound proves upper natural density one under that inequality, and `firstPassage_transfer` gives the frozen conjecture under the additional Mazur premise. [Lean transfer](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3668) · [Wave 4 obstructions](../wave4/4b-density-and-renewal.md)

**LEAN — Why a diverging floor cannot simply be fixed.** For any $B\ge1$, consider the map sending $n\le B$ to 1 and every $n>B$ to $B+1$. For *every* diverging function $f$, every sufficiently large start is below $f(n)$ after one step. Only finitely many starts ever reach $[1,B]$, so their natural density is zero. This countermodel isolates the threshold quantifier even under eventual one-step bounds on all starts. Tao's actual result is for logarithmic density. For a *fixed set*, T3 already compares upper logarithmic with upper natural density. [`moving_threshold_fixed_floor_countermodel`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3696) · [T3 density comparisons](../../Collatz/Theory/KrasikovLagariasAndDensity.lean) · [Tao, Theorem 1.3](https://arxiv.org/html/1909.03562v7#S1)

**LEAN — Forward/backward meetings.** Given a finite survivor cohort $S$, let $R$ be the residue image of an exact backward bank, $h(r)$ the histogram of stopped raw endpoints, and $g(r)$ a model in count units. Subtract from $\sum_{r\in R}g(r)$ both $\sum_{r\in R}|g(r)-h(r)|$ and the number of endpoints lying above $R$ but outside the integer bank. The result is a lower bound on actual basin starts in $S$. T3's predecessor estimate supplies a power lower bound for the full backward population. Using $|S|\,\mu_k$ as the forward model would additionally require estimates on the survivor-conditioned histogram and on those false integer matches. An unconditional independent-wait Fourier bound alone controls neither quantity. [`residue_meeting_count`](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3446) · [T3 predecessor count](../../Collatz/Theory/KrasikovLagariasAndDensity.lean)

**RED-TEAM — Why the meeting estimate must use integer orbits.** Wave 5D shows that reflecting the offset law preserves its Fourier magnitude at each frequency. Multiplication by $d$ prime to three permutes the primitive frequencies. The primitive-frequency bound therefore also holds for the independent-wait offset laws of $3n-1$, $3n+7$, $3n+13$, and $3n+991$. The exact landing integer and membership in a backward bank can distinguish these maps. The six-map census measures those quantities. [Wave 5D signed transfer obstruction](5d-redteam.md)

## Six-map census

**KERNEL AUDIT.** Lean and Mathlib are pinned to v4.36.0. The single-file check exits successfully with zero warnings. Each of the 89 public theorems has an end-of-file `#print axioms` check. Their transitive dependencies use only `propext`, `Classical.choice`, and `Quot.sound`. The frozen statement's SHA-256 is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [Proof and axiom checks](../../Collatz/Wave5/TaoProp117AndTransfer.lean#L3966)

**COMPUTED — Reproduction.** Run the following from the repository root. The Python experiment uses arbitrary-precision integers and standard-library code. Its twelve JSON records cover the complete intervals through 10,000 and 100,000 for all six maps, both floors 32 and 32,767, and budget multipliers 4, 16, and 64. It replays small and regularly spaced starts without the record-low shortcut and checks each recorded cycle for closure. A trajectory reaching a known suffix inherits its classification. The reference search censors unfinished paths at 4,096 uncached steps or a state longer than 96 bits. [Experiment](../../scripts/wave5_5b.py)

```sh
lake env lean Collatz/Wave5/TaoProp117AndTransfer.lean
python3 -B scripts/wave5_5b.py
```

**COMPUTED.** At $X=100{,}000$, each drop leg from $y>32$ targets $\max(32,\lfloor y^{3/4}\rfloor)$ with $64\lceil\log_2 y\rceil$ raw steps. Only a witnessed path to 1 from the landing point certifies the start. The meeting bank is the inverse tree of 1 through raw depth 34 whose paths stay in $[1,100{,}000]$. The forward branch has $64\lceil\log_2 n\rceil$ raw steps. Permanent misses have a witnessed path to a cycle avoiding 1 without first visiting 1.

| Map | Reach floor | Drop certified | Bank size | Meeting certified | Permanent misses | Unresolved reference |
|---|---:|---:|---:|---:|---:|---:|
| $3n+1$ | 100,000 | 100,000 | 2,900 | 100,000 | 0 | 0 |
| $3n-1$ | 100,000 | 33,030 | 2,226 | 33,030 | 66,970 | 0 |
| $3n+7$ | 100,000 | 69,144 | 2,043 | 69,144 | 30,856 | 0 |
| $3n+13$ | 65,010 | 47,439 | 2,085 | 47,439 | 52,561 | 0 |
| $3n+991$ | 93,024 | 87,826 | 246 | 87,821 | 12,174 | 0 |
| $5n+1$ | 6,314 | 982 | 300 | 982 | 2,050 | 96,968 |

**COMPUTED.** The minus-map misses split exactly into 32,104 starts in the 5 basin and 34,866 in the 17 basin. The 991 misses split by cycle minimum as $991:100, 2689:301, 3001:9838, 4025:1253, 4961:262, 6481:420$. The drop schedule recovered all 87,826 actual root hitters there. The meeting schedule left another five root hitters beyond its forward time allowance. For $3n+7$, reaching the eventual cycle of 1 is insufficient because 1 itself is transient. At $5n+1$, the 96,968 unresolved trajectories carry no permanent-miss conclusion. [Script and exact counts](../../scripts/wave5_5b.py) · [Wave 4D control census](../wave4/4d-redteam.md)

**COMPUTED — Cost of endpoint concentration.** For $3n+1$, $B=32,C=16,X=100{,}000$, the descending window sizes are 100,000, 5,623, 649, 128, 38, and 32. The successive $(E,K)$ are $(4,304),(1,97),(1,68),(1,22),(0,2)$. They yield $L(X)=2{,}034{,}980$ while 1,381 starts actually time out. With $C=64$, all five exception counts vanish at this cutoff. These are exhaustive counts on one finite interval. The smaller floor exercises five stages of the general schedule. The named Lean wrapper `firstPassageSchedule` terminates at its first cutoff at most 32,767, and the script also runs that floor. [Experiment](../../scripts/wave5_5b.py)

**COMPUTED — Verified-floor run.** At $B=32{,}767$, $X=100{,}000$, and $C=16$, the ordinary map has a single stage with zero exceptions and maximum landing multiplicity 44. Every start under the minus and 991 maps also reaches this floor by its deadline. The root-certified counts there are 33,030 and 87,826, respectively, because the floor contains integers whose orbits cycle away from 1. A floor-entry statistic alone would give identical results for all three maps. [Experiment](../../scripts/wave5_5b.py)

## Wave 6 priorities

1. **OPEN — Fixed-floor transfer.** Bound the fraction of starts whose actual adaptive path times out before a certified floor or bank hit. The bound must hold for arbitrarily large common cutoffs and tend to zero. Recover the observed concentration at failed descendants, beginning with the five-stage $C=16$ experiment.
2. **OPEN — Integer meetings.** Prove a bound on both the stopped survivor histogram error and the number of false residue matches to a chosen backward bank. Check how the bound changes under reflection and under offset 991, where exact cycle-trapped starts persist.
3. **OPEN — Fine-scale TV.** Formalize the conditioned decomposition and collision-energy estimate from Tao §6 to obtain Proposition 1.14's multi-digit fine-scale total variation bound. [Tao, §6](https://arxiv.org/html/1909.03562v7#S6)
