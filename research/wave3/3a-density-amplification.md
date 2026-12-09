# Wave 3A · Fixed-target density and the least counterexample

**A least counterexample would force its basin density below the barrier tail. The available exponents allow that inequality.** Mazur’s September theorem makes upper natural density one for reaching 1 equivalent to the frozen Collatz conjecture. Valbuena’s October Proposition 24 reports a uniform lower bound $c/a$ for every positive target coprime to 3. Nashida’s uniform upper bound has exponent $0.00000350614$. At a candidate least bad start $m$, the upper bound divided by the guaranteed lower bound grows on the order of $m^{0.99999649}$. A matching uniform upper estimate $C/a$ for actual target densities is itself impossible under the reciprocal lower bound. [Mazur, Theorem 1.1 and Corollary 1.2](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf) · [Valbuena, §13, Proposition 24](https://raw.githubusercontent.com/x1xhlol/collatz-two-coordinate-obstruction/a7275d5a73814d3d9a400c6fe6577de9542b03a3/paper/tao-basin-densities.pdf) · [Nashida, pinned raw-map theorem](https://github.com/harappa/collatz-fixed-barrier-power-saving/blob/976fffb160744c56f1f26912f7bd23d195fe02d2/CollatzND/Core/Explicit.lean#L223)

## What the local kernel checks

Write $P(a)=\{n>0:\exists j, C^j(n)=a\}$ and $M(n)=\min_{j\ge0} C^j(n)$. The file uses the repository’s raw odd step $3n+1$, and includes time zero. The local lower and upper densities are Mathlib’s real liminf and limsup at infinity of the proportions in $[1,N]$. Every density omits zero, even for predicates such as $M(n)\le B$ which also hold at zero. The count bridge takes an eventual positive lower bound on $[1,X)$ in the published convention and uses $X=N+1$. [Wave 3A Lean module](../../Collatz/Wave3/DensityAmplification.lean) · [Frozen statement](../../Collatz/Statement.lean)

| Local theorems | Exact consequence |
|---|---|
| `basin_one_iff_reverseTree_reachable` | On positive starts, $P(1)$ agrees with Wave 1C’s inductively generated reverse tree. |
| `bad_orbit_hits_coprime_three`, `disjoint_upper_add_lower_le_one` | A bad start reaches an eligible target with basin disjoint from $P(1)$. Disjoint sets satisfy $\bar d(S)+\underline d(T)\le1$. |
| `mazur_reduction_conjecture_iff_upperDensity_one`, `positive_liminf_of_predecessor_counts` | Assuming positive lower predecessor density for each fixed eligible target, `Collatz.Conjecture` iff $\bar d(P(1))=1$. No common coefficient or density limit is required. |
| `floor_iff_basin`, `conjecture_iff_verified_floor`, `verified_floor_32767`, `conjecture_iff_floor_32767` | For $B\ge1$ verified through $B$, each positive start satisfies $M(n)\le B\iff n\in P(1)$. The specialization reuses Wave 2A’s private kernel theorem `belowBaseHits` through its original module and declaration name. |
| `leastBad_odd`, `leastBad_next_target`, `leastBad_basin_min`, `min_bad_component_density_race` | The globally least bad $m$ is odd. Its chosen target is $m$ when $3\nmid m$, and $(3m+1)/2$ otherwise. All of the target’s predecessors have $M(n)\ge m$. Inclusion gives the lower-versus-upper density inequality unconditionally under the existence of $m$. |
| `uniform_comparison_implies_conjecture`, `diagonal_count_implies_conjecture` | A strict comparison of valid basin and tail bounds for every candidate past a verified floor suffices. A stronger all-cutoff count bound also has a direct diagonal test described below. |
| `conjecture_iff_independent_pair_coalescence` | Under the fixed-target hypothesis, the conjecture is equivalent to arbitrarily small probabilities of nonmeeting along arbitrarily large cutoffs for two independent uniform starts. Each orbit may choose its own meeting time. |
| `mersenne_basin_subset`, `reciprocal_floor_unbounded` | $P(2^k-1)\subseteq P(3^k-1)$. A uniform reciprocal lower bound makes $a\,\underline d(P(a))$ unbounded even when restricted to $3\nmid a$. |
| `inverseSeed_factor`, `inverseSeed_valuation`, `inverseSeed_residue_permutation`, `inverseSeed_reaches` | The ladder is an exact 3-adic isometry of index differences. Every block of $3^q$ consecutive indices realizes every residue modulo $3^q$ exactly once. Every seed is odd and reaches its specified raw target, including an even target. |
| `inverseSeed_nonperiodic_in_two_blocks`, `inverseSeed_linear_height`, `inverse_seed_injective_above_cycle` | Two consecutive blocks suffice to select a nonreturning seed in any prescribed class. Its height is at most a fixed multiple of $a$ once the class precision and lower height are fixed. Any seed above a finite forward-closed set containing its successor has no positive return. |
| `seedWord_source_unique`, `inverse_seed_injective`, `inverse_seed_affine_weight` | A realized word has a unique source. Distinct words of possibly different lengths ending at a nonreturning seed have distinct sources. For source $x$, seed $R$, length $d$ and exponent sum $A$, $x\,3^d/2^A\le R$, including equality for the empty word. |
| `dyadic_basin_first_entry`, `fixed_floor_first_entry_positive` | Every upper-half entry $y$ of a verified floor with $3\nmid y$ receives positive lower density under the predecessor hypothesis. |

**Why the least start matters.** A forward orbit can have incoming branches outside that orbit. Taking its own minimum does not bound those branches. Take $m$ over *all* positive starts failing to reach 1, or take a whole component closed under predecessors as well. Reaching 1 is invariant in both directions along a raw path because $1\to4\to2\to1$. A predecessor of the chosen target and every one of its iterates therefore fail to reach 1. Each is at least $m$. Evenness would give the smaller bad successor $m/2$, proving oddness. No exclusion of $3\mid m$ is needed. This also explains how the basin proof handles an orbit that already visited 1 before a proposed meeting time.

## What the analytic bounds buy

### How much mass an inverse seed supplies

For $3\nmid a$, choose $e=2$ if $a\equiv1\pmod3$, and $e=1$ otherwise. Then $R_k=(2^{e+2k}a-1)/3$ and
$$
  3(R_{k+h}-R_k)=(3R_k+1)(4^h-1).
$$
The first factor on the right is a unit modulo 3. Odd-prime LTE gives $v_3(4^h-1)=1+v_3(h)$ for $h>0$. The Lean version handles $h=0$ with the library’s convention for valuation at zero. All the seeds have the same Syracuse successor, the **odd part of $a$**. At most one of them can be periodic, since a cycle has only one on-cycle predecessor of that successor. Choosing two blocks and skipping the periodic candidate gives $L<R\le 2^{2+2(L+1+2\cdot3^q)}a$ in any desired residue class modulo $3^q$. The proof never needs a bound on the height of a hypothetical cycle. If $R$ has no positive return, a common source hitting $R$ twice would give such a return between the two hitting times. Equal hitting times fix all valuations by forward determinism. [Local seed theorems](../../Collatz/Wave3/DensityAmplification.lean) · [Mazur, Lemmas 2.1–2.3 and 4.1](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf)

**September coefficient.** Mazur chooses one admissible nonreturning $R$ before sending the cutoff to infinity. Section 4 obtains total selected weight $U\ge3/(8\cdot3^h)$. Each word with source in $[X,32X)$ weighs at most $R/X$. Thus one eventual count coefficient is $3/(256R3^h)$, with the paper’s choice $h=132RC_*+1$. This is a certified lower estimate for the actual liminf. The paper explicitly leaves target-uniform constants outside its stated results. [Mazur, equations (4.3)–(4.6), Remark 4.3](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf)

**What can be extracted from that argument.** Equation 4.4 only needs $44RC_*/h^2\le1/3$, so $h=\lceil\sqrt{132RC_*}\rceil$ suffices. Its mixing class, precision, and minimum seed height are absolute. The local two-block result gives $R\le Da$ with absolute $D$, hence a lower bound of the form $c\,a^{-1}\exp(-C\sqrt a)$. More generally the companion’s equation 2.3 supplies $C_A h^{-A}$ for every fixed integer $A>0$. Substituting that estimate at the same error step gives $c_\varepsilon a^{-1}\exp(-C_\varepsilon a^\varepsilon)$ for each fixed $\varepsilon>0$. The constants vary with $\varepsilon$, and the onset cutoff still depends on the target. These are deductions from the estimates in the manuscripts and the checked seed selection. The local module checks the seed selection only. [September argument, §§3–4 and Appendix A](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf) · [Companion mixing estimate, equation (2.3)](https://www.proofatlas.ai/papers/positive-density-log-time-collatz/Mazur_Explicit_Positive_Density_Collatz_Convergence_in_Logarithmic_Time_v2.pdf)

**October improvement.** Lucas Valbuena’s Proposition 24 gives existence of the ordinary-map natural density and $d(P(a))\ge3/(128K_{\rm seed}a)$ for eligible targets, with one absolute $K_{\rm seed}$. In the shortcut proof, fixed-shift coalescence gives asymptotic independence of each fixed basin from periodic weights. First take the spatial cutoff to infinity at *fixed* precision $h$. The resulting inequality has the form $2/3\le(128R/9)d_a+44RC/h^2$. Now let $h\to\infty$ with the same seed. The ordinary-map transfer accounts for the intermediate even state skipped by a shortcut step. This order of limits removes the $3^h$ loss. The paper and pinned release provide an external Lean statement and replay record. [Proof and ordinary-map transfer, Theorem 22 and Proposition 24](https://raw.githubusercontent.com/x1xhlol/collatz-two-coordinate-obstruction/a7275d5a73814d3d9a400c6fe6577de9542b03a3/paper/tao-basin-densities.pdf) · [Release verification and scope](https://github.com/x1xhlol/collatz-two-coordinate-obstruction/blob/a7275d5a73814d3d9a400c6fe6577de9542b03a3/paper/basin-lean-claims.md)

**Why actual densities have no uniform reciprocal upper law.** For odd $k$, set $s=2^k-1$, $a=3^k-1$. Both are coprime to 3. At shortcut time $j\le k$ the state is $3^j2^{k-j}-1$, so every predecessor of $s$ reaches $a$ on the raw clock. The reciprocal lower floor gives
$$
    a\,\underline d(P(a))\ \ge\ c\,\frac{3^k-1}{2^k-1}\longrightarrow\infty.
$$
Even a uniform upper law $C a^{-\beta}$ fails for $\beta>\log_3 2\simeq0.63093$. This constrains worst-case targets. It leaves the distribution over typical targets open. [Local family and unboundedness proof](../../Collatz/Wave3/DensityAmplification.lean)

### What exponent would win

Let $T(B)=\bar d\{n:M(n)>B\}$, $L(a)=\underline d(P(a))$, and $a_0=\mathrm{nextCoprimeThree}(m)$. At the least bad $m$, the local theorem gives $L(a_0)\le T(m-1)$ and $m\le a_0\le(3m+1)/2$. Nashida’s Theorem 1.1 bounds the **count at every cutoff** by $K X B^{-c'}$. Its fixed-barrier failure estimate combines a binomial-entropy rate on a base window with natural-density recursion across larger windows. In r8, with $H(p)=-p\log p-(1-p)\log(1-p)$, the exponent is
$$
 c'=\frac{\log 2-H(1/2+1/(32\log_2 3))}{320\log 2}
     \simeq 3.50613977\times10^{-6}.
$$
The prefactor $K$ is ineffective. Even before multiplying by $K$, $32767^{-c'}\simeq0.99996355$. Combining this tail with the reciprocal lower floor gives compatible bounds $c/a_0\le L(a_0)\le T(m-1)\le K(m-1)^{-c'}$. The explicit exponents alone cannot contradict those inequalities at large $m$. A subsequent October preprint reports an exponent just beyond $0.050044$ via a stronger fixed-barrier input. That manuscript also leaves the reciprocal comparison open. [Nashida r8, proof structure and constants](https://github.com/harappa/collatz-fixed-barrier-power-saving/tree/976fffb160744c56f1f26912f7bd23d195fe02d2) · [October fixed-barrier manuscript, Corollary 2](https://rstation.ai/problems/collatz/papers/67)

The cutoff quantifier changes the threshold needed to rule out a counterexample.

- For a **limsup-only** estimate, a bound $T(m-1)<c/a_0$ at every candidate beyond the verified floor solves the problem. A uniform $o(1/B)$ tail gives this eventually. A computable crossover plus verification through it, or a separate exclusion below it, is still necessary. At exponent exactly one the constants decide the comparison.
- For an **all-cutoff** estimate $E(X,B)\le Xg(B)$, put $X=m, B=m-1$. The single start $m$ already contributes one. If $m g(m-1)<1$ at each candidate above the verified floor, integrality gives a contradiction directly. This argument dispenses with the predecessor density input. It cannot be run by substituting $X=m$ in a limsup.

The actual infinite-time tail has a simpler conjectural answer than an exponent fit. Under $3n+1$ convergence, $T(B)=0$ for every $B\ge1$. Under exhaustion of $3n-1$ by the known three cycles, the tail is $p_5+p_{17}$ for $1\le B<5$, $p_{17}$ for $5\le B<17$, and zero thereafter, where $p_i$ are the limiting cycle shares if they exist. If additional components exist their contribution is unknown. Thus infinite-time data from resolved orbits give little basis for inferring a finite “best exponent.” Finite-horizon failure probabilities measure a different event.

## Controls and finite counts

The experiment follows the raw map to a repeated state or to the first state exceeding a binary-length cap. Cycle detection gives both the complete target mask and the exact infinite-orbit minimum. A censored prefix proves its observed hits and bounds its minimum from above. For each target, the lower count includes all proved hits. The upper count includes every censored start still capable of hitting it. Each denominator below includes all starts. [Experiment](../../scripts/wave3_3a.py)

**Target counts for $1\le n\le10^6$**. Divide each entry by $10^6$ for the empirical density. All $3n\pm1$ rows resolved. Ranges give inclusive count bounds for $5n+1$ at 128 bits.

| Target $a$ | $3n+1$ | $3n-1$ | $5n+1$ |
|---:|---:|---:|---:|
| 1 | 1,000,000 | 327,679 | 4,324–991,002 |
| 5 | 937,711 | 323,351 | 18 |
| 7 | 190,546 | 323,351 | 4,265–986,678 |
| 11 | 443,738 | 133,172 | 452–986,678 |
| 13 | 474,695 | 128,726 | 7,327–994,005 |
| 17 | 459,496 | 348,970 | 1,671–988,349 |
| 19 | 178,369 | 197,019 | 841–987,519 |
| 23 | 434,193 | 45,680 | 8,185–986,678 |
| 31 | 93,325 | 32,882 | 4,644–986,678 |
| 61 | 412,318 | 348,970 | 1,985–986,678 |
| 127 | 29,144 | 29,340 | 2,145–986,678 |
| 251 | 341,921 | 20,907 | 1,711–986,678 |
| 509 | 2,309 | 4,181 | 10,586–986,678 |
| 1021 | 4,289 | 1,995 | 148–986,678 |

Target size alone explains little of the $3n+1$ variation. For all odd targets coprime to three in $[128,256)$, $[256,512)$, and $[512,1024)$, the median counts per million are 23,453, 14,345, and 6,419. In the last band the minimum and maximum are 525 and 406,426. Targets on the same forward path can have nested basins, which precludes adding their counts as independent lower bounds. [Reproducible target-grid experiment](../../scripts/wave3_3a.py)

**The sign control has a known least bad start.** In $3n-1$, starts 1 through 4 reach 1 and 5 lies on another cycle. The exact least bad start is 5. Its entire basin stays above 4, so the strict race already fails at $m=5$. Similarly, checking 1 through 16 shows that every start reaching the 17-cycle has minimum exactly 17. In the known basins, the three masses of the minimum occur precisely at 1, 5 and 17. The following counts establish exhaustion through the indicated cutoffs. The signed predecessor release supplies positive lower densities for the three disjoint cycle basins. Changing $+1$ to $-1$ gives $x3^d/2^A=R+\mathrm{offset}/2^A$, which reverses the plus-map seed bound. [Signed predecessor theorem and clock transfer](https://zenodo.org/records/23025918) · [Repository control cycles](../../Collatz/Wave1/AdversarialBarriers.lean)

| $X$ | Minus basin 1 | Minus basin 5 | Minus basin 17 | Minus $M>4$ | Minus $M>16$ | Minus $M>17$ |
|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | 3,244 | 3,213 | 3,543 | 6,756 | 3,543 | 0 |
| 100,000 | 33,030 | 32,104 | 34,866 | 66,970 | 34,866 | 0 |
| 1,000,000 | 327,679 | 323,351 | 348,970 | 672,321 | 348,970 | 0 |

For $5n+1$, 986,678 of the million starts crossed the cap. Exactly 4,324, 7,327 and 1,671 were certified in the cycles with minima 1, 13 and 17 during this run. The unresolved walks prevent exact eventual densities for most targets. Only the halving branch can land on a multiple of 5. The full basin of 5 therefore consists of $5\cdot2^j$ for $j\ge0$, giving the exact count 18. Moving from 128 to 512 bits preserved the reported intervals for $a=1,5,7,11,13,17$ through $X=100{,}000$. These capped traces leave eventual divergence unresolved.

## Density amplification and the Wave 4 test

Tao’s logarithmic-density theorem and the July natural-density theorems let the target threshold $f(n)$ tend to infinity. Even a theorem valid for *every* such $f$ permits several components with small fixed minima. On the three known minus-map basins, for example, $M(n)\le17$ identically. Each diverging threshold eventually exceeds 17 while a start in the 5-cycle basin still never reaches 1. Positive density in $P(1)$ also supplies no common success probability on the population left over after previous attempts. Once trajectories belong to different components, repeated transport preserves those labels. [Tao, Theorem 1.3](https://doi.org/10.1017/fmp.2022.8) · [Allikvere v2](https://doi.org/10.5281/zenodo.21499244) · [Mazur’s July natural-density endpoint](https://www.proofatlas.ai/formalizations/natural-density-log-time-collatz/)

**An exact macroscopic test.** Draw $U,V$ independently and uniformly from $[1,X]$. Let $q_X$ be the probability that their raw paths never meet, allowing different times. If $p_X$ of the starts reach 1, then $q_X\ge2p_X(1-p_X)$, from the two possible orders of good and bad. A bad start and Mazur’s theorem give positive lower bounds for both labels at all sufficiently large $X$. Thus $\liminf_X q_X=0$ would prove the conjecture. Conversely the conjecture gives $q_X=0$ for every positive $X$. The local proof needs only the one ordered rectangle $P(1)\times P(a_0)$. For the minus map, positive masses in the three distinct cycle basins force a positive nonmeeting probability. A fixed displacement $V=U+c$ or a sample drawn within one backward tree has a different joint distribution. [Local pair theorem](../../Collatz/Wave3/DensityAmplification.lean) · [Fixed-displacement coalescence preprint](https://arxiv.org/abs/2611.39424)

**Meeting before the floor is a stronger condition which fails even for the plus map.** Above a positive floor the only raw crossing to $y\le B$ comes from $2y>B$. If both paths enter, they meet before entry exactly when they have the same entry value. Let $H_B(y)$ be its count in a window wholly above $B$. When every start enters, the exact pre-entry pair numerator is $\sum_y H_B(y)^2$. For a verified floor and any unit $y$ in $(B/2,B]$, the forward closure of $[1,B]$ is bounded. Take $2^t y$ above that closure. A predecessor of this lift cannot already have visited the floor, and the lift first enters at $y$. Mazur then gives positive lower density to this entry class. At $B=32767$, **10,923** distinct entry values have this property. Two such classes already bound the pre-entry meeting probability away from one in expanding prefix samples, even if every orbit eventually reaches 1. [Local first-entry theorem](../../Collatz/Wave3/DensityAmplification.lean)

The experiment counted every ordered pair with replacement in $[100000,200000)$, exactly $10^{10}$ pairs. All starts reached each tested floor. Later coalescence separates the signs decisively in this window. Earlier collisions at the large verified floor have almost the same frequency.

| Meeting event | $3n+1$ pairs | $3n-1$ pairs |
|---|---:|---:|
| Before first entry at or below 32 | 1,915,018,046 | 1,448,102,332 |
| Before first entry at or below 512 | 111,133,328 | 118,786,120 |
| Before first entry at or below 2,048 | 28,113,312 | 29,708,440 |
| Before first entry at or below 32,767 | 1,676,822 | 1,697,196 |
| Eventually | 10,000,000,000 | 3,337,490,554 |

**Wave 4 target.** Bound first-passage mass that enters *any* independently certified path to 1, conditional on having missed all previously tested such paths. One concrete sufficient estimate uses nested survivor sets $S_0(X)=[1,X]\supseteq S_1(X)\supseteq\cdots$. Remove a start only upon witnessing a raw path to 1. Seek a fixed $0<\delta<1$ and, for every $r$, arbitrarily large common cutoffs $X$ at which $|S_{j+1}(X)|\le(1-\delta)|S_j(X)|$ for every $0\le j<r$. Then $1-p_X\le(1-\delta)^r$, giving the required upper density one. The new analytic obligation is the conditional estimate on survivors, including any paths that have yet to cross. A marginal density estimate on fresh starts at each stage cannot be iterated this way. On $3n-1$ the 5 and 17 components survive every round, violating the proposed bound for large $r$. A proof can allow the conditional rates to vary if the product of the survival factors still tends to zero. The two-sign experiment suggests measuring these conditional rates across increasing scales before trying to prove uniformity.

## Verification and reproduction

The required command checks the new module against Lean 4.36.0 and Mathlib v4.36.0. The frozen statement’s SHA-256 is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. All 30 public theorems have trailing axiom audits. Only propositional extensionality, classical choice, and quotient soundness appear in the output. The file contains no admitted steps. Mazur’s analytic positivity, Nashida’s barrier estimate and Valbuena’s reciprocal estimate have external certificates or audit records. Their verification records are external to this local run. The local reduction exposes positivity as a hypothesis, the race accepts explicit bound hypotheses, and the Mersenne obstruction exposes the reciprocal hypothesis. [Mazur, external theorem and checker](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html) · [Nashida, verification](https://github.com/harappa/collatz-fixed-barrier-power-saving/tree/976fffb160744c56f1f26912f7bd23d195fe02d2) · [Valbuena, external replay](https://github.com/x1xhlol/collatz-two-coordinate-obstruction/blob/a7275d5a73814d3d9a400c6fe6577de9542b03a3/paper/basin-lean-claims.md)

Run from the repository root. The default experiment emits integer numerators and full denominators for the target and tail tables. The last command generates the complete odd, coprime target grid used for the medians.

~~~sh
lake env lean Collatz/Wave3/DensityAmplification.lean
python3 -B scripts/wave3_3a.py
python3 -B scripts/wave3_3a.py --maps 5n+1 --bits 512 --sizes 10000 100000
python3 -B scripts/wave3_3a.py --maps 3n+1 3n-1 --pair-window 100000 100000 --barriers 32 512 2048 32767
python3 -B scripts/wave3_3a.py --maps 3n+1 --sizes 1000000 --targets $(python3 -c 'print(*(n for n in range(129,1024,2) if n % 3))')
~~~
