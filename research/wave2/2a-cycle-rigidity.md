# Wave 2A · How wide must a positive Collatz cycle be?

**Lean proves $2^{19}k^{20}\le(3W)^{19}$ for every nontrivial primitive positive cycle with $k$ odd states and odd-state span $W$.** Thus $W\ge(2/3)k^{20/19}$. Optimizing the same inequality on paper raises the uniform exponent from $20/19\approx1.05263158$ to $1.05266610$, and the limiting exponent to $1.0526808586\ldots$. This bound applies even to words with large discrepancy. It comes from looking at the *ends* of identical words, where the spacing is at least $2\cdot3^t$. In the other direction, the published two-logarithm estimate bounds the **minimum** by $152.471 k^{14.3}$. A sharper large-height theorem reduces the power to $5.116201$. A discrepancy estimate transfers either height bound to the span with a factor $2^\Delta$. The exponents leave room for high-complexity cycles.

The Lean module proves forward and two-sided packing on the frozen raw map, classifies every contracting floor-word return, including repeated traversals, and raises the unconditional odd-step cutoff from 16 to 305. A one-circuit with $k>1$ would require at least **10,590,737** odd updates and coprime odd and halving counts. An explicit integer height hypothesis closes the remaining cases in Lean. The published linear-form bound supplies that hypothesis on paper. Exact denominator theorems also cover structured words with arbitrarily many blocks. No unrestricted cycle exclusion follows. [Lean module](../../Collatz/Wave2/CycleRigidity.lean) · [Exact experiments](../../scripts/wave2_2a.py)

## Kernel-checked statements

Use the frozen raw step at an odd point, followed by individual halvings. Its odd-to-odd gaps are $a_i\ge1$. Set $A_0=0, A_j=\sum_{i<j}a_i, S=A_k$. The raw period is $k+S$. Take $W=x_{\max}-x_{\min}$ over the **odd** states alone. In a primitive period these $k$ states are distinct. The window of $t$ gaps can cross the period boundary or traverse several periods. [Frozen statement](../../Collatz/Statement.lean) · [Wave 1 affine and spacing identities](../../Collatz/Wave1/DiophantineCycles.lean)

| Lean declarations | Exact scope |
|---|---|
| `factor_complexity_span`, `primitive_cycle_factor_complexity` | Deduplicate the actual gap windows. With $s(u)=\sum u$, prove $k\le\sum_u(1+\lfloor W/2^{s(u)+1}\rfloor)$. The first version applies to any distinct odd starts in one interval. The second derives distinctness and the odd count from a least raw return. |
| `no_tight_repeated_window`, `anchored_discrepancy_bound`, `anchored_discrepancy_exclusion` | A repeated word requires $W\ge2^{s(u)+1}$. If the one-period integers $kA_i-iS$ have oscillation at most $b$, every $t$-window has $s(u)\ge\max(0,\lceil(tS-b)/k\rceil)$. If $2^{1+\max(0,\lceil(tS-b)/k\rceil)}>W$, all $k$ windows must differ. |
| `same_past_spacing`, `two_sided_spacing`, `optimal_split_factor_complexity`, `uniform_endpoint_packing`, `endpoint_factor_multiplicity` | A shared past of $h$ odd updates gives a factor $3^h$ at its endpoint. At a cut of a shared word this combines with the future dyadic factor. Each class may choose its own best cut, and taking the last cut gives multiplicity at most $1+\lfloor W/(2\cdot3^t)\rfloor$ for **each** $t$-word. |
| `cycle_span_power_twenty`, `cycle_entropy_span`, `cycle_geometric_weight_bound`, `cyclic_window_halves_sum`, `window_necklace_kraft`, `nat_list_amgm` | Prove the integer-power form of (1) on actual primitive cycles with an odd base, at every window length. The module also proves the explicit integer power bound with exponent $20/19$. The optimized real exponent follows on paper. |
| `floor_numerator_coprime`, `balanced_gap_gt_one`, `floor_word_no_cycle`, `floor_reduced_denominator`, `floor_return_trivial` | For all $k>1, \gcd(k,S)=1, 2^S>3^k$, the numerator of the floor word has gcd 1 with $D=2^S-3^k>1$. A raw return with exactly those offsets is impossible. For any contracting pair, including repetitions, an integer return at the floor phase forces $n=1,\ S=2k$. |
| `short_cycle_305` | Every positive raw return with 1 through 305 odd updates, including a return based at an even point, lies on $1,4,2$. Every seed from 2 through 32,767 descends below itself within 135 shortcut steps, and strong induction gives a visit to 1. Above this base, the power envelope puts $S/k$ strictly between the Farey neighbors $84/53$ and $401/253$. Their denominator sum is 306. |
| `oneCircuit_equation`, `oneCircuit_parameters`, `oneCircuit_iff_dvd`, `oneCircuit_lower_bounds`, `oneCircuit_excluded_of_height` | Exact raw reduction, exact compressed divisibility criterion, unconditional size and coprimality exclusions, and the remaining integer height premise. Details below. |
| `blockWeight_gcd`, `twoRun_cyclotomic_gcd`, `twoRun_denominator_factor`, `odd_two_mark_gcd`, `odd_two_mark_denominator`, `mask_certificate_dvd`, `five_seven_mask_coprime` | Exact factors surviving reduction for contiguous or separated exceptional blocks, a general cyclic coefficient certificate, and full coprimality of every mixed mask at five and seven blocks. |

### Floor words and one-circuits

For a contracting word the phase value is $N/D$, where $N=\sum_{j<k}3^{k-1-j}2^{A_j}$. For floor offsets define $F(i)$ by replacing $A_j$ with $\lfloor(jS+i)/k\rfloor$. Then $F(i+S)=3F(i)+D2^{\lfloor i/k\rfloor}$ and $F(i+k)=2F(i)$. Multiplication by $S$ permutes the residues modulo $k$, so any common divisor of $D,F(0)$ divides $F(1)$. Precisely one term doubles from intercept 0 to 1. Its difference is a product of powers of 2 and 3, both units modulo $D$. Finally $3^k+1\equiv2$ or $4\pmod 8$ while $8\mid2^S$. This formalizes the arithmetic exclusion. For arbitrary $g=\gcd(k,S)$ the word repeats its coprime base $g$ times. Both numerator and determinant acquire the same geometric factor. The kernel proves that the exact reduced denominator is $2^{S/g}-3^{k/g}$, and that every natural floor-word return has $n=1,\ S=2k$. The optimality of the floor word as a maximizer of the minimum is the separate Halbeisen–Hungerbühler result. [Halbeisen and Hungerbühler](https://user.math.uzh.ch/halbeisen/publications/pdf/collatz.pdf) · [Knight, *Collatz high cycles do not exist*](https://doi.org/10.1016/j.disc.2025.114812)

In shortcut notation a one-circuit is $1^k0^e$, $S=k+e$. Its odd gaps are $1,\ldots,1,1+e$, and the raw offsets are $0,\ldots,k-1$. Thus $N=3^k-2^k$, exactly as in the question **when based at the first odd update of the run**. Writing $n+1=2^k u$ gives
$$
 nD=3^k-2^k,\qquad Du=2^e-1,\qquad u\ge1.
$$
Under contraction an integer shortcut trace exists exactly when $D\mid2^e-1$. In particular $D<2^e$. For $k>1$ this implies $e<k$. If $g=\gcd(k,S)>1$, $D$ is a difference of $g$-th powers whose geometric factor is at least $2^{S(1-1/g)}\ge2^{S/2}>2^e$. Lean excludes every such pair. For $k\ge65$ the remaining gap forces the slope strictly between $16{,}483{,}927/10{,}400{,}200$ and $301{,}994/190{,}537$. Their cross determinant is one. The kernel checks the preceding finite range and proves $k\ge10{,}590{,}737$.

For full Steiner exclusion, the remaining Lean premise at $k\ge306$ is $3^k\le D(500k^{14})$. Combined with $nD=3^k-2^k$ it implies $n<500k^{14}$, while $n\ge2^k-1>500k^{14}$. The published estimate in the next section gives $D>3^k/(457.411 k^{13.3})$ for a hypothetical nontrivial integer cycle. This completes the argument on paper. The analytic estimate is external to the Lean module. For $k=1$, the single positive integer fixed odd state is 1 at $S=2$. Published exclusions for many circuits use additional analytic and computational inputs. [Simons and de Weger, §§1, 4–5](https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf)

### What survives in a block denominator

Write $a=2^s, b=3^r, E_j=(a^j-b^j)/(a-b)$ for equal-multiplier blocks, with $E_0=0$. A two-type word with additive numerators $C,C+\delta$ has $N=CE_m+\delta T$, where $T=\sum_{j\text{ marked}}a^j b^{m-1-j}$. Since $E_m\mid a^m-b^m$, the factor $E_m/\gcd(E_m,N)$ must divide every clearing denominator. The algebraic Lean statements also allow arbitrary coprime natural bases under their stated positivity conditions.

* For $r_0$ baseline blocks followed by $\ell$ marked blocks, $T=a^{r_0}E_\ell, m=r_0+\ell$. Lean proves $\gcd(E_i,E_j)=E_{\gcd(i,j)}$ by Euclidean subtraction and $E_{i+j}=b^jE_i+a^iE_j$. For $\gcd(E_m,\delta)=1$, the surviving factor is exactly $E_m/E_{\gcd(m,\ell)}$ **from $E_m$**. The rest of $D$ can contribute additional factors.
* For odd $m$ and two marked positions at arbitrary separation, or their complement, $\gcd(E_m,T)=1$. A common divisor would see $X^m=1$ and $X^h=-1$ at $X=a/b$, hence would divide 2, whereas $E_m$ is odd. Here $E_m/\gcd(E_m,\delta)$ survives even when the difference of block numerators is a nonunit.
* If a sum of cyclic rotations of a mask is constant except for excess $J$ at one position, Lean proves $\gcd(E_m,T)\mid J$. Finite kernel-replayed coefficient certificates give $J\in\{1,2\}$ for **all 30 mixed masks at $m=5$** and **all 126 at $m=7$**. Every such mask retains the entire $E_m$ when $\delta$ is coprime to it, a stronger bound on these families than a generic resultant magnitude. At $m=11, a=16, b=9$, blocks $(1,3),(2,2)$ have $C=5,\delta=2$. Marking positions $0,2,3,4$ gives $\gcd(E_{11},N)=23$. Extending the full-factor conclusion to all primes would be false.

These are genuine restrictions on equal-count partitions. Such a partition into $m$ blocks requires $m\mid\gcd(k,S)$. The unrestricted prime-mask resultant magnitude for every prime and every mask remains a paper result from Wave 1. [Wave 1 derivation](../wave1/1a-diophantine-cycles.md)

## Span, discrepancy, and logarithmic height

All logs denoted $\ln$ are natural. Put
$$
 a=\log_2 3,\quad \alpha=S/k,\quad \Lambda=S\ln2-k\ln3,\quad
 d_i=A_i-i\alpha,\quad \Delta=\max_i d_i-\min_i d_i .
$$
The oscillation $\Delta$ is rotation invariant. The anchored $R=\max_i|d_i|$ in the question satisfies $R\le\Delta\le2R$. At any phase, a length-$t$ gap sum lies in $[\alpha t-\Delta,\alpha t+\Delta]$. In particular global density alone supplies no constant-width interval for the window sum.

The exact product and its positive-log bound are
$$
 \Lambda=\sum_{i=0}^{k-1}\ln(1+1/(3x_i))<\frac{k}{3x_{\min}}.
$$
Simons–de Weger, Lemma 12, give $\Lambda>\exp[-13.3(0.46057+\ln k)]$ for a hypothetical nontrivial positive cycle, applying Rhin's explicit two-logarithm estimate to their $K=k,\ K+L=S$. Thus $D=3^k(e^\Lambda-1)>3^ke^{-6.125581}k^{-13.3}$, and $x_{\min}<C k^{14.3}$ with $C=e^{6.125581}/3=152.47013051\ldots$. The estimate bounds a *relative* power gap. Using only $D\ge1$ would discard the factor $3^k$. [Simons and de Weger, Lemma 12 and its hypotheses](https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf)

For the asymptotic frontier, Bondareva–Luchin–Salikhov, Theorem 1, give $|h_1\ln2+h_2\ln3+h|>H^{-4.116201}$ once $H=\max(|h_1|,|h_2|)\ge H_0$. Here $h=0$ and $H=S\le2k$ by the product identity and $x_i\ge1$. Thus for sufficiently large $k$,
$$
 \Lambda>(2k)^{-4.116201},\qquad x_{\min}< (2^{4.116201}/3)k^{5.116201}<5.781\,k^{5.116201}.
$$
The onset $H_0$ is unspecified here. We use the all-height cycle estimate above for the finite Steiner bridge. [Bondareva, Luchin and Salikhov, Theorem 1](https://m.mathnet.ru/links/79505d0269e906a6bf62eae1d2929560/cheb619.pdf#page=4)

The exact extremal ceiling from Wave 1 is $x_{\min}\le H_{\rm floor}/D$ with $H_{\rm floor}=\sum_{j<k}3^{k-1-j}2^{\lfloor jS/k\rfloor}$. Rotate to the largest $d_i$ and every prefix exponent is at most its floor. Dropping the floor gives $H_{\rm floor}/D\le1/(2^\alpha-3)<k/(3\Lambda)$, exhibiting directly how the real extremum and the linear-form bound combine.

At phase $i$ each term of the numerator differs from the geometric model $3^{k-1-j}2^{j\alpha}$ by a factor $2^{d_{i+j}-d_i}$. The geometric sum equals $D/(2^\alpha-3)$. Hence
$$
 \frac{2^{-\Delta}}{2^\alpha-3}\le x_i\le\frac{2^\Delta}{2^\alpha-3},\qquad
 W\le\frac{2^\Delta-2^{-\Delta}}{3(e^{\Lambda/k}-1)}
 < C(2^\Delta-2^{-\Delta})k^{14.3}\quad(\Delta>0).
$$
A sharper description of the ratio uses the partial product. For $0\le j\le k$, let $L_{i,j}$ be the sum of the $j$ positive logarithms on that segment. Then
$$
 \log_2(x_{i+j}/x_i)=d_i-d_{i+j}+
            (L_{i,j}-j\Lambda/k)/\ln2 .
$$
The last term has absolute value at most $\Lambda/\ln2$. Choosing the discrepancy extrema in cyclic order gives $2^{\Delta-\Lambda/\ln2}\le x_{\max}/x_{\min}\le2^{\Delta+\Lambda/\ln2}$. The factor $2^\Delta$ can dominate every fixed power of $k$.

### The exponent balance

**One-sided counting.** There are $\binom{s-1}{t-1}$ positive gap words with $t$ letters of total $s$. Write
$$
 F(z)=z\log_2 z-(z-1)\log_2(z-1)=z H_2(1/z),\quad F(1)=0 .
$$
At $z=a$, $F(a)=1.5056438879463$, $a-F(a)=0.0793186127749$, and $H=F(a)/a=0.9499555271883$. Consider a sequence with $W\le k^{\beta+o(1)}$, $\Delta=o(\log k)$ and $\alpha\to a$. At $t=\lfloor c\log_2 k\rfloor$, all realized weights satisfy $s=at+o(\log k)$. Summing the binomial count over the allowed weights gives $p(t)=|\mathcal F_t|\le k^{cF(a)+o(1)}$. The forward packing capacity is at most
$$
 k^{cF(a)+o(1)}+\tfrac12 k^{\beta-c(a-F(a))+o(1)} .
$$
Both powers are strictly below 1 precisely when $c>0$, $c<1/F(a)=0.6641676747\ldots$ and $c>(\beta-1)/(a-F(a))$. Such a $c$ exists for $\beta<a/F(a)=1.05268085860797\ldots$. Above this threshold the two upper estimates do not force a contradiction. At the threshold subpower terms matter. Factor counts on an individual word can be much smaller than their combinatorial upper bound.

**An unconditional exponent using the other end of the window.** Let $A_h(u)$ be its prefix sum. For two starts of the same word, the difference at cut $h$ is $3^h/2^{A_h(u)}$ times the starting difference. The starting difference is a multiple of $2^{s(u)+1}$. All cut states lie within the odd cycle span. The Lean theorem therefore permits the denominator
$$
 M(u)=\max_{0\le h\le t} 2^{1+s(u)-A_h(u)}3^h .
$$
In particular every class has multiplicity at most $B_t=1+\lfloor W/(2\cdot3^t)\rfloor$, even if its own dyadic spacing is small. A geometric weighting uses only the **exact mean**. Give each word $u$ weight $P(u)=p^t(1-p)^{s(u)-t}$ with $p=1/\alpha$. The weights over all positive-gap words of length $t$ sum to 1. The sum of the weights over all $k$ phases is at most $B_t$. Each of the $k$ gaps is counted exactly $t$ times among those phases. AM–GM thus gives the finite inequality
$$
 k\,2^{-tF(\alpha)}
 = k\left(\prod_{i=0}^{k-1}P(u_i)\right)^{1/k}
 \le \sum_i P(u_i)\le B_t . \tag{1}
$$
Lean proves the entire integer-power form of (1), including the finite geometric weight sum, conservation of window totals and integer AM–GM. The proof first permits any rational success probability $P/Q$ and then chooses $P=k$, $Q=S$. The script independently checks $k^k[k^k(S-k)^{S-k}]^t\le B_t^k(S^S)^t$ on the integer controls.

For $k>1$ one has $W\ge2$. Choose $t=\lfloor\log_3(W/2)\rfloor+1$. Then $B_t=1$, all windows must be distinct, and (1) yields
$$
 \boxed{\quad W\ge \tfrac23 k^{\,a/F(\alpha)} .\quad} \tag{2}
$$
The base certificate used in §1 gives $x_{\min}\ge32768$ on any nontrivial cycle. Thus $\alpha\le\log_2(3+1/32768)$ by the product bound in multiplicative form, giving exponent at least $1.05266610375\ldots$ for every such cycle. There is also an asymptotic estimate independent of that computation. At sorted distinct positive odd phases, $x_{(j)}\ge 2j-1$ for $1\le j\le k$. Consequently $\Lambda\le[1+\tfrac12\ln(2k-1)]/3$, by integral comparison. This gives $\alpha=a+O((\log k)/k)$ and $k^{a/F(\alpha)}=(1-o(1))k^{a/F(a)}$. The unconditional power bound excludes an entire thin-span regime even for large discrepancy.

**A completely kernel-checked exponent.** Choose the rational success probability $12/19$. The base test and Farey bound give $253S\le401k$. The verified calibration
$$
 19^{20\cdot401}\le3^{19\cdot253}\,12^{20\cdot253}\,7^{20(401-253)}
$$
extends to $19^{20S}\le3^{19k}(12^k7^{S-k})^{20}$ by monotonicity of the ratio $19/7$. Whenever $W<2\cdot3^t$, the finite geometric weight inequality and cancellation now give $k^{20}\le3^{19t}$. The least such $t$ satisfies $2\cdot3^t\le3W$. This proves $2^{19}k^{20}\le(3W)^{19}$ in Lean, including the endpoint choice and the verified finite base. The theorem takes actual raw counts and an odd base $n>1$ at a least positive return. Any nontrivial positive cycle admits such a phase.

**The logarithmic gain at bounded discrepancy.** Fix $\Delta\le D_0$, $W\ge2$, and take $t=\lceil\log_2 W/a\rceil$. Suppose $t\ge2D_0/(a-1)$ and $t(\alpha-a)\le1$. These conditions hold eventually in the bounded-discrepancy polynomial-height regime. Put $z_0=(1+a)/2$. For a possible sum $s$ we have $z=s/t\ge z_0$, and Stirling's factorial bounds give
$$
 \binom{s-1}{t-1}\le
 \frac{e^{1/12}}{\sqrt{2\pi z_0(z_0-1)t}}\,
 2^{tF(a)+F'(a)(D_0+1)},\qquad F'(a)=\log_2(a/(a-1)).
$$
Indeed $\binom{s-1}{t-1}=\binom{s}{t}/z$, and concavity gives the tangent bound for $F(z)$. At most $\lfloor2D_0\rfloor+1$ integer sums occur. Each forward class has capacity at most $1+2^{D_0-1}$. With
$$
 K(D_0)=
 \frac{(1+2^{D_0-1})(\lfloor2D_0\rfloor+1)e^{1/12}\sqrt a}
 {\sqrt{2\pi z_0(z_0-1)}}\;
 2^{F'(a)(D_0+1)+F(a)},
$$
we get $k\le K(D_0) W^H/\sqrt{\log_2 W}$. Since $W\ge2(k-1)\ge k$, this excludes
$$
 W<K(D_0)^{-1/H} k^{1/H}(\log_2 k)^{1/(2H)},\qquad 1/(2H)=0.5263404293\ldots .
$$
A pure $O(k^{1/H})$ span with uniformly bounded discrepancy is therefore impossible along an unbounded sequence of periods. This improvement uses bounded discrepancy for the binomial prefactor.

**Low complexity and circuit counts.** If $\Delta\le r\log_2 k+O(1)$, the published bound gives $W=O(k^{14.3+r})$. At $t=\lfloor\log_3(W/2)\rfloor+1$ the endpoint theorem requires $p(t)=k$. In particular any uniform subexponential complexity bound $p(t)\le2^{o(t)}$ at those lengths excludes an unbounded family. More generally $p(t)\le C_0 2^{h t}$ yields an exclusion if $h(14.3+r)<a$. A mechanical tail with $p(t)=O(t)$ is far inside this regime. For unrestricted entropy at $r=0$, the all-height power gap is $14.3-1.0526808586=13.2473191414$. At sufficiently large height the sharper result replaces $14.3+r$ by $5.116201+r$ throughout, leaving $5.116201-1.0526808586=4.0635201414$ powers even for bounded discrepancy. Even a hypothetical logarithmic lower bound with $\Lambda\gg k^{-1}$ supplies only $x_{\min}=O(k^2)$ by this argument.

There is an empirical-entropy refinement. Use the actual frequency of each gap as the product distribution in (1), giving $H_{\rm gap}$ in place of $F(\alpha)$. If only 1 and 2 occur this gives the limiting exponent $a/H_2(a-1)=1.6188448672\ldots$. For $m$ circuits there are exactly $m$ gaps greater than one, provided the word has an extra halving. With $v=m/k$,
$$
 H_{\rm gap}\le H_2(v)+vF((\alpha-1)/v).
$$
Condition on a gap exceeding one. Its positive excess then has mean $(\alpha-1)/v$, and the geometric law maximizes entropy at that mean by nonnegativity of relative entropy. Combining (1) with a polynomial span of exponent $B$ requires a limiting gap entropy of at least $a/B$. For $\Delta=o(\log k)$ the solution on the increasing branch of $H_2(v)+vF((a-1)/v)=a/14.3$ is $v=0.00670041847\ldots$. Thus $m=o(k)$ is incompatible with such an unbounded family, and even a limiting fraction below this root is too small. The sharper large-height estimate raises the limiting lower circuit fraction to $0.02419930058\ldots$ when $\Delta=o(\log k)$, using $a/5.116201=0.3097928523\ldots$. Both numerical roots are on the increasing branch of the entropy envelope. This conclusion is conditional on the excursion bound. It gives no bound for all $m$.

## Why no window length works on all near-cycles

There is an infinite family of positive rational counterexamples to the *global-span packing test*. It survives every window length, even with the best cut and with multiplicities checked class by class. The minimum tends to infinity, the largest gap is 3, and runs of shortcut odd inputs stay bounded. This shows precisely which gap in the proposed proof can occur on real rational orbits.

1. Let $S/k$ range over the upper continued-fraction convergents to $a=\log_2 3$. Then $\gcd(k,S)=1$ and $0<S-ak<1/k$. Put $d=\lceil\log_2 k\rceil,\ b=4d+1,\ m=\lfloor k/b\rfloor$. Make $m$ cells of $b$ gaps. Each starts with a marker 3, then encodes its own index in $d$ bits using pairs $(1,2)$ or $(2,1)$, then has $d$ filler pairs initially equal to $(1,2)$. Append fewer than $b$ alternating 1 and 2 gaps to reach length $k$.
2. Each base cell has sum $6d+3$. Upgrade filler ones to twos in the final $\lceil m/2\rceil$ cells to reach exact sum $S$. Before upgrading the mean tends to $1.5$. The available upgrades add asymptotically $k/8$, and $1.5<a<1.625$. Thus the prescribed total is attainable at every sufficiently large convergent. The first $\lfloor m/2\rfloor$ cells have exactly their original weight. A second version swaps a single low-cell filler pair. Its numerator differs by a single $2,3$-unit monomial. Since $D>1$ is coprime to 6, at least one of the two versions is nonintegral, without any factoring.
3. Among the gaps only cell markers equal 3. The distance to the next marker is at most $2b$, including wraparound through the tail. Every $3b$-window contains the next marker and its entire tag. The marker's position in the window and its tag identify the starting phase. All windows of length at least $3b$ are unique. Markers also separate the paired symbols, so there are at most two consecutive unit gaps and at most three consecutive odd shortcut inputs.
4. The positive rational state equations give $x_i\ge1/[3(e^\Lambda-1)]>k/3$ because $2^{1/k}\le1+1/k$. Along the initial low cells the trajectory grows by at least $2^G$ with $G=\lfloor m/2\rfloor[ba-(6d+3)]$, and $G/k\to(a-1.5)/2=0.04248125036\ldots$. Thus $W\ge x_0(2^G-1)$. The discrepancy falls by at least $G$ on this segment since $\alpha>a$. An excursion of linear size coexists with recognizable, distinct windows. Here the ordinary integer size requirement at the start of a consecutive odd run, $x+1\ge2^{\rm run}$, holds at every phase once $k$ is large.
5. For $t<3b$, every cut modulus is at most $2\cdot8^t\le2^{9b+1}$. Eventually $W\ge k2^{9b+1}$, so **one** occupied class already has global-span capacity at least $k$. For larger $t$ the $k$ individual classes each have capacity at least one. This handles *all* $t$. The construction concerns capacities using the full span. The local distance between two specified occurrences contains additional information.

At $(k,S)=(79{,}335,125{,}743)$ the script checks both versions directly. There are 1,149 cells of length 69 and 79,335 distinct length-207 windows. The certified lower bound for the span occupies 2,521 bits, while the sufficient short-window threshold occupies 639 bits. Every phase is at least 90,957, and both reduced denominators occupy 125,725 bits. A separate two-density construction using **only 1 and 2**, with every unit gap isolated, certifies the same all-length conclusion at this pair. Its span lower bound occupies 1,406 bits and every phase is at least 272,871. [Integer certificates and generators](../../scripts/wave2_2a.py)

## Experiments and a finer arithmetic test

The script constructs actual rational orbits, checks their affine recurrence on every tested small-word phase, and independently replays integer controls. For the large certificates a single expanding prefix bounds the true span below. The seeded tests below include uniform positive compositions, shuffles of a fixed multiset of ones and twos, and shuffles with different densities on the two halves. All comparisons use integers. After the first length with $k$ distinct windows, every longer length also has $k$ distinct windows. This makes the all-length aggregate and multiplicity tests finite.

| Orbit or word | $k,S$ | $\lfloor x_{\min}\rfloor$ | $\lfloor W\rfloor$ | First length with all windows distinct | Smallest forward / best-cut total while a class repeats |
|---|---:|---:|---:|---:|---:|
| $3n-1$ at 17 | 7,11 | 17 | 74 | 3 | 24 / 17 |
| $5n+1$ at 13 | 3,7 | 13 | 70 | 2 | 20 / 10 |
| $5n+1$ at 17 | 3,7 | 17 | 26 | 2 | 9 / 5 |
| $3n+1$ floor | 306,485 | 72,058 | 71,732 | 305 | 12 / 11 |
| Binary shuffle, seed 20261204 | 306,485 | 9,592 | 77,167,408 | 15 | 6,208 / 1,405 |
| Positive composition, same seed | 306,485 | 3,663 | 212,940,451 | 14 | 102,549 / 9,073 |
| Two-density shuffle, same seed | 306,485 | 13,937 | 968,694,087 | 19 | 1,264 / 367 |
| Positive composition, seed 2 | 306,485 | 2,786 | 82,725,124,624 | 18 | 1,088,123 / 40,629 |

For each control replace 3 in the past modulus by the actual odd multiplier $q$. The signed affine numerator changes with the offset. No spacing, multiplicity, or residue-interval test rejected an integer control. The rational floor word first fails the forward sum at $t=7$ and the optimized sum at $t=6$. The last composition in the table passes even the test that measures the actual distance between every pair of equal-word starts. There is also a **genuine positive integer** following all 306 of its gaps from a 487-bit starting value. Its endpoint is smaller by strictly between 1,021 and 1,022 parts per million. This is a near-return with an exact prescribed itinerary.

Counts below give the number of words passing a test at **every** length among 64 seeds per row. Forward/optimized refers to $2^{s(u)+1}$ versus $M(u)$. The pair test sorts the actual rational starting values of each class and checks adjacent differences against the forward spacing. The last column counts words satisfying the elementary odd-run size test at every phase.

| $k,S$ | Gaps | Aggregate forward / optimized | Each class forward / optimized | Actual pairs | Odd-run sizes |
|---|---|---:|---:|---:|---:|
| 41,65 | binary shuffle | 25 / 6 | 1 / 0 | 0 | 64 |
| 41,65 | positive composition | 64 / 56 | 64 / 53 | 14 | 45 |
| 41,65 | two densities | 34 / 18 | 5 / 1 | 0 | 64 |
| 306,485 | binary shuffle | 49 / 19 | 14 / 10 | 0 | 64 |
| 306,485 | positive composition | 64 / 62 | 64 / 62 | 30 | 55 |
| 306,485 | two densities | 64 / 57 | 43 / 40 | 0 | 64 |

**Using the residue itself.** For $qx+c$ with $c=\pm1$, a future of $t$ gaps and sum $s$ fixes $x\equiv q^{-t}(2^s-cN_f)\pmod {2^{s+1}}$ by odd endpoint parity. A past of $h$ gaps and sum $b$ fixes $x\equiv c2^{-b}N_p\pmod {q^h}$. The Chinese remainder theorem gives a residue $r$ modulo $M=2^{s+1}q^h$. For the closed real interval $[x_{\min},x_{\max}]$, put $L=\lceil x_{\min}\rceil,\ U=\lfloor x_{\max}\rfloor$. A necessary and sufficient condition for this *one residue* to contain an integer in the interval is $L+((r-L)\bmod M)\le U$. It tests even a singleton word class.

The positive composition at $(41,65)$ with seed 4 passes all five spacing tests and the run-size test. Its minimum has floor 167 and its span has floor 52,445. At total depth 7, all pure-forward tests at that depth still pass, but one past and six future gaps exclude phase 16. The $(306,485)$ seed-2 word first fails at total depth 15, using a pure future at phase 131. All integer control phases pass every split of total depth 0 through 20. Exact membership guarantees their success at every depth.

For a rational phase $x=P/d$ in lowest terms, $\gcd(d,2q)=1$. If $d>1$ and an integer $z$ lies in the interval and in the same congruence class, $0<|dz-P|\le dW$ while $M\mid dz-P$. Hence $M>dW$ always detects the ghost. This termination bound already contains the unknown denominator. It does not force a missing integer at any precision on a hypothetical actual cycle.

## What Wave 3 would have to prove

* **An upper bound at the same phase and scale as the lower bound.** Even when $\Delta=O(1)$ the sharper large-height estimate permits a $k^{5.116201}$ span. For unrestricted gap entropy, a span below the power in (2), or below the stated log-improved threshold under bounded discrepancy, would contradict packing. For low empirical entropy the needed exponent is less restrictive. A new coupling must apply to *integer* cycles, since the tagged words meet the large-minimum and local-run requirements.
* **An obstruction for different words.** Equal-word pairs disappear past the uniqueness length. A promising testable target is a theorem forcing some realized two-sided residue to miss the common real interval before that scale, or forcing an incompatible assignment of *distinct* integers across several occupied residues. The seed-4 example demonstrates an improvement from one ternary digit. A uniform proof must explain why the obstruction occurs without knowing $d>1$ in advance and must preserve the signed controls.
* **Block cancellation outside the certified masks.** Rotation certificates bound the exact common factor with $E_m$ and can expose the prime that survives. At eleven blocks an actual factor 23 cancels. To cover coprime $(k,S)$ a proof must also deal with unequal-count pieces or a different arithmetic decomposition. No equal-block partition or fixed list of primes resolves that case.

These results address periodic points. The frozen convergence conjecture also requires ruling out positive escaping orbits. [Wave 1 disproof dichotomy](../wave1/1d-adversarial-barriers.md)

## Verification

From the repository root, both commands exit 0.

~~~sh
lake env lean Collatz/Wave2/CycleRigidity.lean
python3 -B scripts/wave2_2a.py
~~~

Lean 4.36.0 checks all 48 public theorems. The module ends with one axiom audit per theorem. Their union is `propext`, `Classical.choice`, and `Quot.sound`. The two Wave 1 modules are its only direct imports. There are no placeholders, custom axioms or native decision procedures in this module. The logarithmic asymptotics, Stirling improvement, infinite tagged-word construction, and literature-based discharge of the one-circuit height premise are paper arguments. The script independently supplies the reported finite experiments. The three Track 2A files are separate from the root library import list.
