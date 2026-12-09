# Wave 6D · Modular symmetry, synchronized ghosts, and positive escape tests

**The frozen conjecture remains open.** The strongest formal obstruction is a pair of genuinely isomorphic modular laws for which the proposed extension of the integer almost-boundedness theorem fails. On the positive map itself, every prescribed number of binary zeroes from two onward can be inserted after the leading one by a forward orbit. The exact moment maximum survives through $2^{23}$. A targeted search below $2^{1024}$ found a 40-tile orbit and followed it to one. [Lean theorems](../../Collatz/Wave6/Wave6RedTeam.lean) · [Replays](../../scripts/wave6_6d.py)

The target is $\forall n>0,\ \exists k,\ \mathrm{iter}(k,n)=1$ for the ordinary step on naturals. Its negation requires a single positive start avoiding one at **every** ordinary time. Below, a shortcut applies $(3n+1)/2$ to odd inputs and $n/2$ to even inputs. Each odd shortcut contributes two ordinary steps. The circuit variable $m$, the moment time $m$, and the ternary conductor are local to their respective sections. [Frozen statement](../../Collatz/Statement.lean)

## 1. What survives unit scaling

**Kernel.** For $3\nmid d$, the maps $e_k(x)=dx$ are additive equivalences of $\mathbb Z/3^k$, commute with reduction, and satisfy $\mu_{k,d}(e_k x)=\mu_k(x)$. The proof uses Wave 5D's actual geometric-wait offset law. The resulting tower isomorphism transports any predicate invariant under such compatible equivalences. A true invariant cannot imply hitting one by a single implication for both signs, even on adjoining the predecessor-density premise of Wave 5D under its stated signed count input. The obstruction is the signed orbit through five. [Wave 5D](../wave5/5d-redteam.md) · [Tower and transfer](../../Collatz/Wave6/Wave6RedTeam.lean)

| Observable | Exact identity checked in Lean |
|---|---|
| TV and shifts | Simultaneously relabel both laws and send the lag $a$ to $da$. Reflection preserves self-shift TV even at the same lag. |
| Energy and entropies | Every sum of a function of the atom masses is unchanged. This gives collision energy, Shannon entropy, Rényi orders $0<s\ne1$, support entropy at zero and min-entropy at infinity. |
| Uniform smoothing | Every additive subgroup of a cyclic group is stable under unit scaling. Convolution commutes with transport, with a coset center sent to its scaled center. |
| Conditioning | Transport endpoint events, or fix any event in the chronological geometric wait word and relabel its endpoint. The unconditional marked law is identified with the repository law. Probabilistic conditional interpretations use positive event mass. |
| Tao §6 | The full fine-scale oscillation is identical at each pair of conductors. Conditional TV on each transported fiber and the total coarse mass of exceptional fibers agree. Every admissible exponent and numerical constant in Proposition 1.14 transfers. |

Specifically, for $n=m+h$ the kernel reindexes $\sum_x |\mu_n(x)-3^{-h}\mu_m(x\bmod 3^m)|$. Wave 6B supplies the ordinary estimate. The Wave 6D theorem gives equality of the expressions and an iff for fixed constants. A fixed numerical lag can carry residue labels that survive comparison. At lag one modulo nine, the ordinary self-shift TV is $7/9$ and the offset-five TV is $2/3$. [6B statement](../../Collatz/Wave6/TaoFineScaleAndMeetings.lean) · [Lag and fiber theorems](../../Collatz/Wave6/Wave6RedTeam.lean) · [Tao, Proposition 1.14](https://arxiv.org/abs/1909.03562)

**The integer Theorem 1.3 extension to all the specified offsets is false.** Take $d=2$ and $f(n)=\lfloor n/2\rfloor\to\infty$. Under the ordinary offset map, an even start reaches this threshold in one step. Every positive odd start stays odd and grows, so its minimum is its initial value. Lean proves that the set whose every iterate strictly exceeds the threshold has logarithmic density $1/2$. This also refutes the version with a strict small-value conclusion. For $d=-1$ and positive odd offsets, Gonçalves, Greenfeld and Madrid give an integer almost-boundedness theorem by additional dynamical analysis with $p=2,q=3$. Negative offsets must also respect the positive domain of their map. Their theorem and Tao's concern orbit minima and varying thresholds. Universal entry into a specified basin is a further condition. [Offset-two theorem](../../Collatz/Wave6/Wave6RedTeam.lean) · [Gonçalves–Greenfeld–Madrid, Definition 1.2 and Theorem 1.3](https://arxiv.org/pdf/2111.06170)

### Finite-level backward growth

Fix the original Krasikov–Lagarias untruncated LP at level $k\ge2$. Its critical exponent is **exactly the same** for the four targets in the question as a homogeneous residue certificate. Write $m\equiv2\pmod3$ for the positive labels. At $m=2,5,8\pmod9$ the main branch is $4m$ with factor $4^{-g}$. At residues 2 and 8 add a divided branch with factor $(3/4)^g$ and $(3/2)^g$ respectively. Its three level-$k$ lifts come from $(4m-2)/3$ or $(2m-1)/3$ modulo $3^{k-1}$. Take their minimum. Negating every index changes the two minus signs in the divided numerators to plus signs and permutes all three lifts. The script checks every row and lift at levels 2 through 11. [KL, equations (2.3)–(2.16)](https://websites.umich.edu/lagarias/doc/krasikov.pdf)

Here is an exact finite specification if greater precision than the table is needed. Let $M_\sigma(g)$ select one of the three lifts in each divided row, retaining the main term. Then
$$
g_k=\sup\{g\ge0:\min_\sigma\rho(M_\sigma(g))\ge1\}.
$$
Indeed the rowwise-minimum operator $T$ is continuous and homogeneous on the positive cone. Normalize its output to the simplex. The main permutation alone assures a nonzero sum and is a single cycle (4 has order $3^{k-1}$), so a Brouwer fixed vector for the normalized operator is strictly positive. Select minimizing rows there. Comparison on that vector gives the displayed minimum spectral radius and the LP feasibility criterion. At level two $g_2$ is the unique positive root of $64^{-g}+(3/32)^g+(3/16)^g=1$. To see this, normalize the minimum weight to one. In row order $2,5,8$ call the weights $A,B,C$ and put $a=4^{-g}$. Substitution gives $B\le a^3 B + [a^2(3/2)^g+a(3/4)^g]\min(A,B,C)$. Equality is attained at the root by $B=1,A=1/a,C=a+(3/2)^g$.

| KL level | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Certified lower endpoint of $g_k$ | .4365 | .6112 | .6891 | .7335 | .7608 | .7825 | .8031 | .8168 | .8295 | .8417 |
| Width of each enclosure | .0001 | .0001 | .0001 | .0001 | .0001 | .0001 | .0001 | .0001 | .0001 | .0001 |

**Independent arithmetic check.** At each lower endpoint the program constructs $v>0$ with $T(v)\ge v$. At the upper endpoint it constructs $w>0$ with $T(w)<w$ componentwise, which precludes a positive feasible vector by scaling it to first touch $w$. Feasibility propagates downward by raising all weights to a power $0<t<1$ and using $(a+b)^t\le a^t+b^t$. The three coefficient enclosures are checked by exact integer powers before use. The LP index concerns optimized inequalities. A literal fixed-depth tree has finitely many nodes and hence cutoff-growth exponent zero as $X\to\infty$. [Reproduce with the kl mode](../../scripts/wave6_6d.py)

**Passage to actual signed trees (paper argument).** For any exponent strictly below $g_k$, use a feasible higher exponent and the finite strictly retarded elimination trees of KL §§3–5. A negative sign on positive integers increases the divided child's height. On a subtree of vertices above $A$ its relative height costs grow by at most $1+1/(2A)$. This replaces $\alpha=\log_2 3$ by $\alpha-\varepsilon$ in the divided terms when $2^\varepsilon\ge1+1/(2A)$. The main $4x$ cost is unchanged. There is such a whole subtree in each tested basin. The vertices at most $A$ in the basin have a finite union of forward orbits, since they reach its finite cycle. Choose a doubling $r=2^j a$ above this union and the cycle. Its entire predecessor tree lies above $A$ and contains arbitrarily large anchors in every unit residue class by doubling. Nonperiodicity gives disjoint sibling subtrees. Hence the signed restricted counting functions satisfy the reflected, perturbed difference inequalities.

In the fixed finite elimination trees, the comparisons of distinct ancestor and descendant time labels have nonzero differences $b\alpha-c$ by irrationality (when $b=0$, there is a strictly positive dyadic cost). Thus the same splitting/deletion decisions apply for sufficiently small $\varepsilon$ and every terminal shift stays strictly negative. Lowering the exponent first strictly increases each discounted terminal contribution, giving enough slack by continuity for that one finite collection of trees. The retarded induction gives $\pi^-_a(X)\gg_{a,k,g}X^g$ for every $g<g_k$. This argument allows the anchor and constants to depend on $g$. Attainment of an optimal endpoint does not follow by taking a limit in the constants. [KL, Theorems 3.1–5.1](https://websites.umich.edu/lagarias/doc/krasikov.pdf)

There is also a simpler common **attained** grid exponent $\gamma=\log(2051/2000)/\log(6557/6250)=0.52511776\ldots$. Reflect 6B's nine weights modulo 27. Use the signed height $h(a)=a+2$. The main child satisfies $h(4a)\le4h(a)$, the expanded side has $h((4a+2)/3)=4h(a)/3$, and the contracting side satisfies $h((2a+1)/3)\le h(a)$. The corresponding grid delays are $29,6,1$. The script verifies all lifted rows modulo 81 with rational arithmetic. The new kernel theorem uses off-cycle anchors 4, 40 and 46 to prove that **each signed count is at least $X^\gamma/100$ for every $X\ge48$**. This matches the exponent and prefactor of 6B's ordinary-root theorem, whose cutoff starts at one. The stronger asymptotic result in El Jaouhari's external development gives exponent **one** for the signed basins with target-dependent positive prefactors, as well as reporting the positive-target result. Its external kernel run is separate from this file. [Signed three-basin theorem](../../Collatz/Wave6/Wave6RedTeam.lean) · [6B grid](../../Collatz/Wave6/TaoFineScaleAndMeetings.lean) · [El Jaouhari, signed theorem and external artifact](https://zenodo.org/records/23025918)

Exact distinct shortcut predecessors through a bounded number of steps differ despite these common exponents. The breadth-first search includes the root once and removes previously visited integers.

| Root | Depth 10 | Depth 20 | Depth 30 |
|---|---:|---:|---:|
| $+(1)$ | 44 | 855 | 15,066 |
| $-(1)$ | 42 | 733 | 13,026 |
| $-(5)$ | 70 | 1,318 | 23,663 |
| $-(17)$ | 100 | 2,009 | 35,703 |

## 2. Unequal quarters and the circuit ceiling

**Two nonintegral ghosts, every phase above $2^{792}$.** The script gives an exact compressed word. Use its certified convergent $S/K$ with $0<t=S\log 2-K\log 3<2^{-800}$. Put $A=2K-S$, $L=2S-3K$, $r=e^{-t}$ and $h=(3/4)^L$. A quarter of size $q$ is $(1,2)^{qA}2^{qL}$ in odd-gap notation. In each of two marked quarters exchange the first adjacent pair. If $b$ is the swap indicator, the quarter map is
$$
X\longmapsto r^q X+r^q(5+2b/9)+1-6h^q.
$$
This follows by summing the affine maps of the alternating pairs and the tail. Small full-word replays independently check the compression. With $Q=\sum q$, every cyclically rotated odd numerator contains $3^{QK-1}$ and the denominator is $2^{QS}-3^{QK}$. Thus all odd phases are at least $1/[3(e^{Qt}-1)]\ge(1-Qt)/(3Qt)>2^{792}$. All intervening even phases are at least their next odd endpoint. [6A quarter construction](../../scripts/wave6_6a.py) · [6D certified convergent and witnesses](../../scripts/wave6_6d.py)

Write $X_0$ for the first quarter entry, $u=(3X_0+1)/4$ for its first swapped endpoint, and $v$ for the comparison phase. The displacement is $D=3v+1-4u=3(v-X_0)$.

| Quarter sizes | Swapped quarters, zero based | Comparison | Result |
|---|---|---|---|
| $(1,2,1,2)$ | 0, 2 | Opposite quarter | Identical half maps force $v=X_0$, hence **exactly $D=0$**. The lap acts as $x\mapsto x+3\pmod5$. |
| $(14,1,1,39)$ | 0, 1 | Nearest quarter | Primitive lap, **$0<|D|<2^{-785}$**. The symmetric enclosure contains exactly one integer, zero. The lap acts as $x\mapsto x+4\pmod5$. |

For both words $r\equiv1$ and $h\equiv2\pmod5$. The nonzero lap translation rules out an integral fixed point. In the primitive row the ideal intercepts at $r=1,h=0$ sum to $220/9$. The first is $56/9=(14/55)(220/9)$. To enclose the canceled term, use $|r^q-1|<q2^{-800}$ and $h<2^{-800}$. Each intercept changes by less than $300\cdot2^{-800}$, the composed intercept by less than $2740\cdot2^{-800}$, and the ratio $(1-r^{14})/(1-r^{55})$ differs from $14/55$ by less than $110\cdot2^{-800}$ by dividing the two finite geometric sums. These errors give the displayed displacement bound. Equality would repeat the itinerary after $14K$ gaps. Its unique longest run of twos has length $39L+2$, which rules out a proper period. A rational with odd denominator has a unique parity itinerary, so equality of phases would give precisely that repetition.

In both rows the same **integer** pair passes the displacement-zero check, eight prescribed circuits and 18 incoming ternary digits at each endpoint. It is $u=255211775190703847597556947919364074151$, $v=340282366920938463463409263892485432201$. Both local trajectories replay exactly, with every tested valley below $982227630843128292664160211565768342988$. These are local representatives. The primitive row can be separated by a sufficiently precise signed displacement calculation. The repeated-half row remains blind at exact precision for its chosen opposite-quarter comparison. Neither pair closes the rational itinerary on integers. [6A earlier unequal-quarter controls](6a-high-circuit-exclusions.md) · [Lean half-lap and residue obstructions](../../Collatz/Wave6/Wave6RedTeam.lean)

### How far the scalar inequalities go

**84 is the first contiguous exclusion ceiling for the following specified calculation.** It uses Bařina's external floor $F=2^{71}$, directed Farey bounds, T6's prefactor-one bound, and the stated height envelope. Without a minimum-height or denominator input the two growth rates alone specify no $m_{\max}$. The literal hypothetical slope $2.4589$ is slightly stronger than Wave 5A's $\alpha=\delta^2-(\delta-1)/11=2.4589277195\ldots$, $\delta=\log_2 3$. Both give the same 84/85 crossover here. The latter has base $\sqrt\alpha=1.568096846\ldots$. [Wave 5A assumptions](../wave5/5a-unconditional-circuits.md) · [T6 lower bound](../theory/t6-smooth-parts-and-sunits.md) · [Bařina's floor](https://link.springer.com/article/10.1007/s11227-025-07337-0)

Let $N$ be the least valley, $K$ the total number of odd steps, and $S$ the shortcut length of a closed path. Then $K^{-48}\le\Lambda=S\log2-K\log3<m/N$ for $K\ge2$. Starting with $H=\log_2(N+1)$, form $h_0=H$, $h_1=\delta H$, and $h_j=\min(\delta h_{j-1},\alpha h_{j-2}+68)$ for $j\ge2$. Each rise at position $j$ is at most $h_j$, so $K\le B_m(H)=\sum_{j<m}h_j$. This retains the additive constant at its actual position in the path.

* For $m\le84$ and $N\ge F$, a directed Farey pair forces $K\ge K_0=4640282259296926456$. With the Wave 5A slope, $B_{84}(92)<4592134963755551079<K_0$, forcing $N\ge2^{92}$. The next Farey pair then gives $K\ge K_1=161520739670482129581002297$.
* T6 yields $H\le\log_2(1+84K^{48})$. At $K_1$ an upper bit bound is 4186 and $B_{84}(4186)<192871088019034432803<K_1$. The ratio $\log_2(1+84K^{48})/K$ decreases here by differentiation. Positive affine upper bounds and their minimum preserve this nonincrease after division by $K$. Thus the contradiction covers every larger $K$. The replay checks both Farey determinants, signed gap bounds, and all budget comparisons with rational enclosures. For neighboring fractions straddling $\delta$, a positive gap smaller than the upper parent's gap forces denominator at least the sum of the parents' denominators by their unimodular basis.
* At $m=85$ the triple $(N,K,S)=(2^{71}+3,4640282259296926456,7354673373747273033)$ passes the scalar constraints. The lower bound for $B_{85}(71)$ exceeds $5592267248042200684$ with the Wave 5A slope and $5589917647846739307$ with the literal slope. The same triple survives the additional overlapping bound $h_j\le\delta^2(\delta-(\delta-1)/11)h_{j-3}+164$. That three-circuit row requires separation at both positions. A triple of integers satisfying these constraints is a countermodel to this scalar inference, and supplies no cycle.

The same Farey and T6 comparisons give the following first consecutive cutoffs under different height inputs. The script verifies the upper exclusion and an adjacent scalar survivor for each row.

| Height information used with the published floor | Last excluded $m$ | First surviving $m$ |
|---|---:|---:|
| Elementary $h_{j+1}\le\delta h_j$ | 82 | 83 |
| Wave 5A S-unit pair, slope $\delta^2-(\delta-1)/(10^{21}+1)$ and intercept $3\delta-2$ | 82 | 83 |
| T7 pair $(5/2,10)$, alone or with the 6A T7-overlap triple | 83 | 84 |
| Wave 5A BFT pair, alone or with the stronger overlap triple | 84 | 85 |
| Hypothetical literal pair $(2.4589,68)$ | 84 | 85 |

For the elementary row the intermediate floor is $2^{107}$ at $m=82$. T7 reaches $2^{80}$ at $m=83$. The S-unit row cannot pass the elementary adjacent survivor. All rows use their own specified premises. The cutoff concerns this envelope and its inputs. Sharper finite determinant information, separate rise budgets and genuine arithmetic of adjacent cofactor pairs are independent information. T7's available pair has coefficient $5/2$ and additive constant 10. Wave 6A lists its distinct overlap row and the assumptions for the stronger base. [Wave 6A overlap estimates](6a-high-circuit-exclusions.md) · [T7 Padé separation](../theory/t7-pade-smooth-separation.md) · [Rational crossover check](../../scripts/wave6_6d.py)

## 3. Positive binary insertions and returns

**Kernel.** For every $s\ge2$ and every lower bound $M$, there are $r,L,u$ with $M\le L$, $u<2^L$, and
$$
 T^{s+r}(2^L+u)=2^{s+L}+u.
$$
In ordinary binary these are the same $L$ low bits, preceded first by 1 and finally by 1 and $s$ zeroes. This gives every even insertion length $2k$, with an arbitrarily long unchanged suffix. [Unbounded insertion and exact eight-step example](../../Collatz/Wave6/Wave6RedTeam.lean)

One explicit choice is $B=2^s$, $r=\lfloor\log_{3/2}(B^2)\rfloor$, $D=3^r-2^{s+r}$. Choose a sufficiently large multiple $L$ of the order of 2 modulo the positive odd $D$, and put
$$
 q=(B-1)(2^L-1)/D,\qquad x=B(2^r q-1),\qquad y=3^r q-1 .
$$
The first $s$ shortcuts halve. The next $r$ act on odd inputs $3^j2^{r-j}q-1$, $0\le j<r$. Subtraction gives $y-x=(B-1)2^L$. Since $2B/3<(3/2)^r/B<B$, the ratio $x/2^L$ tends to $(B-1)/((3/2)^r/B-1)$ strictly between one and two ($B\ge4$). This places the insertion exactly at the leading boundary. The Lean proof chooses $r$ via the neighboring powers at $B^2-1$, and proves the same integer inequalities without evaluating logarithms.

**All-one and alternating insertions (paper).** The same construction admits every even length $s$ for three different inserted words. For each row let $B=2^s$, take the largest $r$ with $\lambda=g(3/2)^r/B<1+W$, and define $D=g3^r-2^{s+r}$.

| Insert after the leading one | $C$ | $e$ | $g$ | $W=2^e C$ |
|---|---:|---:|---:|---:|
| $f^s$ | $B-1$ | 0 | 1 | $B-1$ |
| $t^s$ | $B-1$ | 1 | 1 | $2(B-1)$ |
| $(ft)^{s/2}$ | $(B-1)/3$ | 2 | 3 | $4(B-1)/3$ |

Take $L+e$ a sufficiently large multiple of the order of 2 modulo $D$ and put $q=C(2^{L+e}-1)/D$. The initial and final positive values are $x=2^{s+r}q-(C+1)$ and $y=g3^rq-1$. For the first two rows the auxiliary integer $-(C+1)=-B$ halves to $-1$ in $s$ steps. For the third row its first two shortcuts are an even step and then an odd step to $-2^{s-2}$, followed by $s-2$ halvings. Adding the positive multiple $2^{s+r}q$ preserves each of these parity decisions and delivers $g2^rq-1$, followed by $r$ odd shortcuts to $y$. The auxiliary negative values only specify residues for the positive trajectory. Since $W>2$ and $\lambda\ge(2/3)(1+W)$, the limiting ratio $x/2^L=W/(\lambda-1)+o(1)$ lies strictly between one and two. Now $y-x=W2^L$. The inserted bit payload $W-(B-1)$ equals respectively $0$, $B-1$ and $(B-1)/3$, precisely the three displayed words.

**All eleven labels for every even $s$.** Use ordinary binary normalization after each arithmetic update. The even and odd boundary tags already occur. In an odd sweep a passing trit $j$ and binary bit $b$ emit carry $\lfloor(3b+j)/2\rfloor$. In printed order, the blocks `ff`, `tt`, `ftt` force outgoing carries 0, 2, 1 for all incoming carries. Placing either binary bit immediately to their left realizes each of the six swap labels. Placing the blocks against the leading boundary realizes each of the three leading labels.

The mantissa of the odd input **plus one** advances by a factor $3/2$ at each step. The program partitions its possible initial normalized value in $[1,2]$ into 1,024 closed cells. Integer comparisons show that by times $0,\ldots,52$ every cell has visited the middle half of each interval specifying four digits after the leading one. At the heights available by increasing $L$, subtracting one preserves those four high digits, and the low arithmetic bit is distinct. For every row and even $s\ge18$, $r\ge53$ since $B(1+W)/g$ increases with $s$. For $s=2,4,\ldots,16$ the script also encloses the first 24 bits of the odd inputs for every admissible $L\ge512$ and propagates all three possible carries entering that known block. Every row at every one of those lengths attains all eleven tags. This tag coverage uses exact finite Python checks in addition to the kernel arithmetic theorem. [Coverage and normalization replay](../../scripts/wave6_6d.py)

For a compact full replay, take $s=2,r=6,L=70$. The positive trajectory goes from **1916901405308608627964** to **5458676267460842538236**. Its 426 local steps have tag histogram $(2,6,53,68,70,66,65,90,2,3,1)$ in repository order. This constructs a different example from $515\to2051$ and specifies how to generate longer insertions. The two-one insertion at $s=2,r=8,L=83$ takes 672 local steps, and the alternating insertion at $s=2,r=4,L=176$ takes 887. Both replays contain all eleven labels. [Wave 5C rules and witness](../wave5/5c-carry-rewriting-and-height.md)

**Finite-state consequence (paper).** Fix any finite deterministic digit automaton reading most-significant-first and any score read from its terminal state. From the initial state, repeated `f` reaches a cycle after $a$ reads, of period $p$. Choose arbitrarily large $s$ divisible by $2p$ with the fractional part of $2s\log_{3/2}2$ positive and arbitrarily close to zero. Such $s$ exist by irrational rotation. Then the limiting $x/2^L$ above is arbitrarily close to one from above. For large enough $L$ the input already begins with at least $a$ zeroes after the leading one. Insert $s$ zeroes there. The two prefixes finish in the same state and the remaining suffix is identical. The two terminal scores are therefore equal. Global weak decrease forces a tie at every edge of this all-label trace, defeating strictness on any designated tag. The same argument applies with a carried score if the inserted updates are extensive and processing the common suffix followed by the terminal readout is monotone in the entering score from that state. An arbitrary terminal function of an **unbounded** accumulator can encode any word score, as 6C explains. [6C machine and terminal-readout boundary](6c-stateful-rewriting-and-tiles.md)

**Non-monotone value ranks on unit-valued L0 returns (paper and replay).** For any $r\ge8$, let $s=2r$. Choose positive odd $t$ with
$$
 3^rt\equiv1+7\cdot2^s\pmod {2^{s+3}} .
$$
From $2^r t-1$ the shortcut parity word begins with $r$ ones, $s$ zeroes and three ones. In a normalized odd sweep, `L0` occurs precisely when the output bit length equals the input bit length. The leading carry zero produces binary 3 above the surviving low bits, and carries one and two produce 4 and 5. For these odd runs the bit length of the input is $\lceil\log_2(x+1)\rceil$, and $(3/2)^3<4$. Thus every three consecutive odd inputs have at least one mark. Its decoded value is the odd-update result, always 2 modulo 3.

Select the first and last marks in the growing block and a mark after the long fall. The value rises by a factor at least $(3/2)^{r-5}$ between the first two, then falls below the first by the last mark. For the latter comparison the post-fall value before its three odd steps is $(3^rt-1)/2^{2r}$, and three further steps multiply value-plus-one by at most $27/8$. Increasing $t$ by its modulus puts even the smallest of the three marks above any specified threshold. At $r=128$ the measured ratio of the high mark to the entry mark exceeds $10^{22}$. There may be several intervening returns. Transitivity suffices to refute strict decrease on **all consecutive** returns. Any single real polynomial in the decoded value is eventually increasing, decreasing or constant. So is any univariate piecewise-linear function with finitely many pieces. Each fails on this family. Ranks using additional ordered word features, infinitely many pieces, or a stopping-time coordinate have different hypotheses. [Positive bounces](../../scripts/wave6_6d.py) · [6C capped clock rank](6c-stateful-rewriting-and-tiles.md)

## 4. Escape and divergence hunt

### Exact all-time short-interval moments

Let $o_m(n)$ count odd inputs among the first $m$ shortcut steps, $W_m(H)=\sum_{1\le n\le H}2^{o_m(n)}$, and $R_m(H)=2^mW_m(H)/(H3^m)$. The following maximizes over **every integer $H$ in the indicated band and all $m\ge0$**, continuing through the root cycle.

| Inclusive height band | Winning $m$ | Winning $H$ | $W_m(H)$ | Exact maximum |
|---|---:|---:|---:|---:|
| $1$ through $2^{21}$ | 45 | 83 | 42,060,480,512 | $1479871596569275068841984/245207954643719196987369$ |
| $2^{21}+1$ through $2^{22}$ | 21 | 2,097,503 | 10,462,719,539 | $21941913206652928/21940622224352109$ |
| $2^{22}+1$ through $2^{23}$ | 21 | 4,194,655 | 20,923,072,742 | $43878863847030784/43877572864729965$ |

Thus **$R_{45}(83)=6.035169612337781\ldots$ remains the global maximum on this finite height domain**. The largest single-start tilt is $2^{313}/3^{186}$ at $n=1126015$, with 127 odd inputs. For each block of 2,048 endpoints the full prefix mass through its right edge and the leftmost denominator upper-bound every ratio in the block. Every block that could beat the incumbent is scanned endpoint by endpoint. Pilot maxima are attained lower bounds. Integer limbs accumulate $2^{o_m}$, and Python integers compare cross-products. The three seed bands first lie entirely in $\{1,2\}$ at times 348, 373, 415. Checking time 416 covers both phases for the full range. Each further two steps multiply all ratios by $8/9$. Independent brute-force controls cover every endpoint and time for caps 17, 83 and 257. [Moment implementation](../../scripts/wave6_6d.py) · [Wave 5D comparison](../wave5/5d-redteam.md)

### High-altitude cylinders

Every escape test starts above $2^{71}$ and uses **strict** first crossing below it. The 68 individually replayed starts comprise $2^b-1$ for $b=128,256,512,1024$, eight mixed CRT starts at each width, and eight greedy linked-tile paths at each cap. The CRT construction prescribes a near-all-odd dyadic future with spaced pauses and independently prescribes a positive integer Syracuse past modulo a power of three. It reconstructs that past step by step. For the tile family, an additional base-$2^{27}$ digit chooses the next legal source residue. The replay checks the 27 parity bits, the affine numerator, arrival modulo 243 and one common real parameter through nested windows. [Construction, exact first passages and root replays](../../scripts/wave6_6d.py)

| Start | First below own start, shortcut / raw | First below $2^{71}$, shortcut / raw | Value at first floor crossing | First 1, shortcut / raw |
|---|---:|---:|---:|---:|
| $2^{1024}-1$ | 4,066 / 6,631 | 8,771 / 13,703 | 1209628104055061137406 | 9,144 / 14,267 |
| 1,024-bit CRT variant 4 | 3,175 / 5,178 | 7,796 / 12,114 | 2154851008358892558175 | 8,089 / 12,547 |
| Greedy tile rank 31, cap $2^{1024}$ | 1 / 1 | 6,123 / 9,390 | 1619106504580439199592 | 6,406 / 9,807 |
| 40-tile tail-join witness | 1 / 1 | 6,220 / 9,544 | 1323618491330773644524 | 6,479 / 9,922 |

First **raw** step strictly below $2^{71}$ for each of the 68 starts, in the deterministic variant order shown. The replay also prints the full seed, shortcut time and landing value for every entry.

| Width or cap | Mersenne | CRT variants 0–7 | Greedy tile ranks 0, 1, 2, 3, 7, 15, 31, 63 |
|---:|---:|---|---|
| 128 | 973 | 1005, 884, 1137, 1070, 879, 979, 938, 1261 | 645, 728, 578, 840, 643, 438, 595, 627 |
| 256 | 2636 | 2423, 2079, 2441, 2981, 2046, 2676, 2586, 2397 | 1771, 1514, 1657, 1611, 1544, 1597, 1993, 1624 |
| 512 | 6431 | 6089, 5781, 5326, 6076, 5432, 6422, 5122, 5026 | 4304, 4181, 4263, 4074, 4189, 4250, 4107, 4361 |
| 1024 | 13703 | 11404, 11344, 11031, 10057, 12114, 11424, 11217, 11404 | 9047, 8945, 8405, 9265, 8687, 8807, 9390, 8607 |

The Mersenne start takes 1,024 consecutive odd shortcuts, the maximum initial odd run for a positive start below $2^{1024}$. At time $j\le1024$ its value plus one is $3^j2^{1024-j}$. Its all-time tilt peaks at $(4/3)^{1024}$, and the raw peak is 1,625 bits with $2^{600}\le\mathrm{peak}/n<2^{601}$. All 68 individually tested starts reached one. A linked tile starts with zero bits, which accounts for the short initial glide in the tile rows even when many successive tiles grow.

**Exhaustive tail of a fixed prefix.** Fix the first 35 tiles of greedy rank zero. The complete join finds **35,318** starts below $2^{1024}$ with at least 39 linked tiles and **one** with 40. That start fails tile 41. The 40 complete tiles account for 1,080 shortcut steps with 720 odd inputs. Its integer value is

```text
37782019475714219160157239106927280647720441707403259916920052717168005384045286724761056957123958283910570903852356887533019383773710668939414766805075069852099801876564573536442204448565669449515444968896172864129436395729466412908947074859076157364878462729138261794052030920488176492701904502788513088312
```

After 37 tiles the unknown start is $s_{37}+2^{999}t$ with $0\le t<2^{25}$. Its endpoint changes by $3^{18\cdot37}t$. Sort the distinct two-tile source residues times the inverse of this multiplier modulo $2^{54}$ and query the circular interval of length $2^{25}$ for each pair of preceding tiles. All matches receive an exact integer replay. Exhaustive direct digit lifting cross-checks the indexed list on the first 36-tile subprefix.

All 35,318 candidates fell strictly below $2^{71}$. The earliest raw crossing was 7,366 and the latest was 11,013 (shortcut 7,121, landing at 1703825518710499223447). Twelve-step batches are used only when $n\ge2^{83}$, because no intermediate shortcut can go below $n/2^{12}$, and an omitted raw odd intermediate is larger. Direct raw replays independently check the two extremizers. The SHA-256 of the sorted ASCII records `seed shortcut raw landing\n` is `86c8c5f5ff46a8473216ab840fc99986865c567b25475ab663d3b6974b1fdb1b`. The replay prints every exact crossing on request. Counts are exhaustive for that particular 35-tile prefix and height cap. [Tail join and all stopping times](../../scripts/wave6_6d.py)

## Reproduction and audit

Run from the repository root. The local Python interpreter below has NumPy and Numba. The `-B` switch keeps imported scripts from creating bytecode artifacts.

```sh
lake env lean Collatz/Wave6/Wave6RedTeam.lean
python3 -B scripts/wave6_6d.py barriers
python3 -B scripts/wave6_6d.py ghost
python3 -B scripts/wave6_6d.py escape
py=python3
"$py" -B scripts/wave6_6d.py kl
"$py" -B scripts/wave6_6d.py moments --bits 23
"$py" -B scripts/wave6_6d.py tile_tail --all-floor-rows
```

The new Lean file is pinned to Lean and Mathlib v4.36.0. All 40 public theorems have distinct matching EOF dependency checks. The full module passed with zero warnings, with dependencies confined to `propext`, `Classical.choice` and `Quot.sound`. The SHA-256 of the frozen statement is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. The signed general KL perturbation argument, all-one and alternating insertion families, all-label coverage, finite-state corollary, bounce exclusion, application to compressed ghosts, scalar numerical crossover, and orbit searches have the separate paper or computational evidence described above.

## Wave 7 Elimination Filter

| Proposed inference | Control it must survive |
|---|---|
| Modular mixing forces basin entry | Supply an integer meeting bound that distinguishes the signed 5- and 17-basins. Unit-invariant TV, entropy and energy agree. |
| Backward growth identifies the root | Account for the destination of actual forward orbits. The same power lower bound holds in three disjoint signed basins. |
| A pair of synchronized endpoints forces integrality | Test the exact zero-displacement ghost and the primitive $2^{-785}$ near miss. Require compatibility around the entire lap. |
| A better circuit base closes the scalar argument | Eliminate the explicit $m=85$ integer triple using information absent from the height and two-log inequalities. |
| A finite-state digit score or value-only return rank orients a tag | Run the all-label zero insertions and unbounded unit-valued bounces. Specify the extra state and the order on it. |
| High tilt or long tile survival witnesses escape | Control all future times for one start. The 1,024-odd burst and the 40-tile path both reached one. |
