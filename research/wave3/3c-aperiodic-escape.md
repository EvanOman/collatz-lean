# Wave 3C · Factor complexity, disjoint cubes and the lift of a tiled word

**An escaping orbit at critical odd density has $P_w(b)/b\to+\infty$.** At upper odd density $2/3$, its lower limiting slope is at least $17.654847577$. Every escaping orbit admits a single online packing of `111` and `110110110` of lower density at least **0.00431254805**. Adding `101101101` raises the guaranteed density to **0.01933109598** by a separate finite-state certificate. The first two results and the two-pattern packing are kernel-checked. [Lean module](../../Collatz/Wave3/AperiodicEscape.lean) · [Finite certificates and experiments](../../scripts/wave3_3c.py)

**The exact decorated Wave 2D word remains unresolved.** Its least lift jumps 9,369 times through 27,648 bits. Every positive seed below $2^{86}$ fails within six tiles, even with all 2,089 tiles available at every position. For an infinite path, a real window and five ternary digits give an exact local transition test. The remaining issue is whether one positive start survives those tests at every position. [Wave 2D construction](../wave2/2d-disproof-metabarriers.md) · [Wave 2B escape equivalences](../wave2/2b-escape-obstruction.md)

## What the complexity theorems say

Use shortcut time, with $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$ on odd inputs. Write $x_m=T^m(n)$, $o_m=\#\{i<m:x_i\text{ odd}\}$, $w_i=x_i\bmod2$, and $\theta=\log 2/\log 3$. Escape means $x_m\to\infty$. Wave 2B relates this definition to the frozen ordinary iteration. The threshold condition $E_\theta$ uses $\liminf o_m/m\ge\theta$. An *upper* bound on $\limsup o_m/m$ is the additional information used for complexity. [Wave 2B](../../Collatz/Wave2/EscapeObstruction.lean)

For each fixed $n>0$ that escapes, each $p\ge\theta$ bounding that limsup, and **every** $\varepsilon>0$, there is a $b_0(n,p,\varepsilon)$ such that for all $b\ge b_0$,
$$
 P_w(b)\ \ge\ \frac{\log2}{(p+\varepsilon)\log3-\log2}\,b .
$$
Here $P_w(b)$ counts the exact range of length-$b$ windows over *all* starting positions. For $p>\theta$, taking $\varepsilon\downarrow0$ gives the unslackened coefficient under the liminf. At $p=1$ it is $1.709511291$, at $p=2/3$ it is $17.654847577$. At $p=\theta$, any fixed positive slope is attained by choosing $\varepsilon=\log2/(C\log3)$. The extended-real liminf includes $+\infty$.

The proof uses two finite estimates. Distinctness of states on an escaping orbit lets the Wave 2B product bound give, for $m\ge1$,
$$
 \log x_m\le o_m\log3-m\log2+\log n+(\log5+\log m)/3 .
$$
Use half the density slack on $o_m/m$ and half on the logarithmic correction. This gives $\log x_m<s m$ eventually for $s=(p+\varepsilon)\log3-\log2>0$. Take $N=\lfloor b\log2/s\rfloor$. For all large $b$, each of $x_0,\ldots,x_N$ lies below $2^b$, including the finitely many states preceding the height estimate. Parity bijection separates their $b$-bit windows. Wave 2B's `factor_dictionary_size` therefore gives $P_w(b)\ge N+1$. This is the height-sensitive counting lemma underlying `factor_dictionary_growth`. [Wave 2B dictionary and product bounds](../../Collatz/Wave2/EscapeObstruction.lean)

A single length with $P_w(b)\le b$ excludes escape by Morse–Hedlund. Its eventual period and preperiod cover the factors at every length by a bounded dictionary, to which Wave 2B's additive-complexity obstruction applies. The density estimate also excludes an upper complexity bound $P_w(b)\le C b$ on **infinitely many lengths** if $C$ is strictly below the density-dependent coefficient. At critical density every $O(b)$ itinerary is excluded. This applies to primitive morphic words, automatic words and natural codings of finite interval exchanges. For the last class, the preimages of the finitely many partition boundaries over $b$ times cut the interval into $O(b)$ coding intervals. These class applications use their mathematical complexity bounds. Lean expresses the hypotheses as dictionary or cardinality bounds. Away from critical density a class known only to have some finite linear coefficient needs a bound on that coefficient. [One-sided Morse–Hedlund](../../Collatz/Theory/ContinuedFractionsAndWords.lean) · [Primitive and uniform morphic complexity](https://www.sciencedirect.com/science/article/abs/pii/S0304397522003541)

## Disjoint cubes and the cost of increasing the dictionary

Scan from left to right. When the unfinished piece first contains a dictionary word, select the occurrence ending at that bit, seal the piece, and restart. The sealed pieces are disjoint and concatenate with the unfinished piece to the actual prefix. Earliest finish gives a maximum disjoint packing because replacing the first member of any optimal packing by an earliest-finishing occurrence leaves all later members available.

For the two original cubes, the avoiding-prefix score $8o-5m$ is at most 8 by Wave 2D. The last bit of a sealed piece adds at most 3. With $r$ sealed pieces the entire prefix satisfies
$$
                  8o_m-5m\le 11r+8 .
$$
The resulting lower limiting rate on escape is $(8\theta-5)/11$. The requested $(8\theta-5)/17=0.00279047226\ldots$ follows as a weaker bound, with the strict decimal comparison also checked in Lean. The lower density concerns the union of the two patterns. A lower bound on *upper* odd density alone yields a packing rate along a subsequence. [Wave 2D avoiding-prefix inequality](../../Collatz/Wave2/DisproofAndMetaBarriers.lean) · [Wave 3C packing theorem](../../Collatz/Wave3/AperiodicEscape.lean)

Adding just the rotation `101101101` changes both the avoidance density and the forced rate. In the table $r$ is the maximum number of disjoint occurrences in the prefix.

| Pattern dictionary | Finite certificate | Largest avoiding density | Escaping lower rate |
|---|---|---:|---:|
| `111`, `(110)³` | $8o-5m\le 11r+8$ | $5/8$ | $(8\theta-5)/11$ |
| Also `(101)³` | $5o-3m\le 8r+6$ | $3/5$ | $(5\theta-3)/8$ |

The second certificate has 16 states. A state is the longest suffix of the unfinished piece that is a proper prefix of a dictionary word. The script checks both outgoing edges of every state against $5\,\mathrm{bit}-3\le8\,\mathrm{hit}+\phi(\mathrm{next})-\phi(\mathrm{state})$, with $\phi(\varnothing)=0$ and $\max\phi=6$. Summing gives the stated inequality for every length. The period `11010` attains $3/5$ and avoids **every** expanding cube. Indeed, a cube of root length $t\ge3$ forces agreement with its $t$-shift over $2t\ge5$ letters. Agreement on a full primitive period forces $5\mid t$, so the root has density $3/5<\theta$. At lengths one and two an expanding cube would contain `111`. Thus enlarging the dictionary even to all expanding cubes cannot lower the avoiding threshold further. [Transition certificate](../../scripts/wave3_3c.py)

There is an exact density-only trade-off for these two dictionaries on arbitrary binary words of limiting density $p$. Its minimum possible lower packing rate is
$$
 \max\left(0,\ (D p-U)/K,\ (3p-2)/3\right),
$$
where $(D,U,K)=(8,5,11)$ or $(5,3,8)$. For the last line, greedily taking triples from each ones-run packs at least $(o-2(m-o+1))/3$ occurrences of `111`. For attainment, the respective avoiding periods `11011010` and `11010` realize $(p,r/m)=(U/D,0)$. The block `110110111` returns the scanner to empty with exactly one hit and realizes $(7/9,1/9)$ when repeated. All zeros and all ones give the other endpoints. Mix adjacent endpoint words in successively longer runs of lengths proportional to the desired convex weights, e.g. lengths of order $k$ in stage $k$. At most one extra disjoint occurrence can straddle a join. Concatenating within-run packings gives the other inequality. There are $O(k)$ joins in $O(k^2)$ bits, and single stages have vanishing relative length. This establishes sharpness for unrestricted symbolic words. An arithmetic restriction on actual natural lifts could still strengthen it. For an itinerary with a specified upper density $p$, the same finite inequalities bound the **upper** packing density at $p$, while the complexity liminf is bounded using $p$.

## The decorated 27-bit word

Let $B=2^{27}=134217728$, $M=3^{18}=387420489$, $\lambda=M/B=(9/8)^9$. Every tile has length 27, weight 18, and affine map $x\mapsto(Mx+C_t)/B$ on its source residue $a_t\bmod B$. Wave 2D splits 2,089 distinct residues first by a Thue–Morse label and then by the decoration bit. The latter stream concatenates all binary words in length/lexicographic order. Each allowed tile starts with the synchronizing marker `000`. The original fifth-power avoidance proof uses those labels as well as the short-period checks on tiles. Arbitrary concatenations of the unrestricted union may themselves be periodic. Every concatenation still has density $2/3$, and Lean proves that *any* positive natural lift of aligned weight-18 tiles escapes. [Exact alphabet and labels](../../scripts/wave2_2d.py) · [Wave 2D marker proof](../wave2/2d-disproof-metabarriers.md)

At tile boundary $j$, let $r_j$ be the least lift and $x_j=T^{27j}(r_j)$. Extending by tile $t$ costs a radix-$B$ digit
$$
             k_t=[(a_t-x_j)M^{-j}]_B,\qquad r_{j+1}=r_j+B^j k_t .
$$
The original rule takes the minimum over its current class of 509–536 candidates. Exactly $\mathrm{popcount}(k_t)$ individual binary jumps occur. A zero digit is possible only if the current endpoint already matches one admissible source residue in that class. Small winning digits leave leading bits zero while each of their set bits contributes a jump. In the 1,024-tile run the median winning digit was 198,743, around 18 bits out of 27.

| Prefix | Binary jumps | Lift observations |
|---|---:|---|
| First 2,000 bits | 688 | Least lift has 1,986 bits |
| First 74 whole tiles (1,998 bits) | 688 | Boundary deficits from depth 200 have min/median/max 6/9/13 |
| First 1,024 whole tiles (27,648 bits) | 9,369 | All tile digits positive, boundary deficits 6/9/25 |

The 8/10/17 deficit figures in the prior discussion are for the **undecorated** minimization. The script reproduces the decorated 2,000-bit word using the original generator and checks its affine identity at every new boundary. The changing-root/gcd test uses $d=(M^j-B^j)/g,\ c=C/g,\ g=\gcd(M^j-B^j,C)$. A small $d r_s+c< B^j$ forces a jump after the earlier cutoff $s$. The values of $\log_2((d+c)/B^j)$ at 74, 256 and 1,024 tiles were +112.951, +392.155 and +1,570.764, respectively, so this certificate cannot explain the observed jumps from any positive earlier lift there. Repeated label blocks alone need not produce repeated actual tiles.

A close variant **provably has infinitely many jumps**. Keep both prescribed label streams and always choose the smallest strictly positive extension digit. Distinct source residues give distinct digits, and each class has at least two choices. Every tile now forces a jump, so the binary lower jump density is at least $1/27$. The marker proof still gives fifth-power freedom, and reading the decoration from a tile still gives $P_w(27h)\ge2^h$. This rule agrees bit for bit with the original over the checked 27,648 bits. Their possible divergence at a future zero digit is precisely why the conclusion cannot be transferred to the original. [Carry experiment](../../scripts/wave3_3c.py)

### Exhaustion over all tile choices

Across the full $2089^4=19{,}043{,}806{,}494{,}241$ ordered four-tile words, the least positive start is **6,727,960,232,916,673,336**. Its four source residues, in order, are `32760632`, `8785784`, `47203128` and `127285320`. Splitting into pairs gives $2089^2$ possible lifts on each side. For a left lift $\ell$ with endpoint $x$ and a right lift $r$, the extra digit is $[(r-x)M^{-2}]_{B^2}$. Sorting the transformed right lifts turns the minimum into an exact cyclic successor query. Traversing this ordered list up to the height cutoff enumerates all survivors, which are then run forward. [Search and replay](../../scripts/wave3_3c.py)

| Positive starts $n<2^{86}$ | Four tiles | Five tiles | Six tiles |
|---|---:|---:|---:|
| Surviving count | 4,542,716 | 67 | **0** |

The least five-tile start is **2,368,819,257,488,792,123,717,432**. The finite search ignores every label restriction, so it applies to either greedy rule and to arbitrary adversarial choices. Lean's `tiled_infinite_jumps_iff_finite_height` requires a quantifier beyond this search. For *each* height $H$, there must be a depth $J(H)$ by which every actual start $n\le H$ has failed some aligned tile. It permits the alphabet to depend on the tile index. The cutoff bears on all tile paths. For the single decorated prefix, the 1,986-bit least lift at depth 2,000 already exceeds this cutoff.

### A real window and a sharp local ternary test

The full alphabet has $C_{\min}=4147566280,\ C_{\max}=14836183480$. Set $a=C_{\min}/(M-B)$, $b=C_{\max}/(M-B)$. On an infinite actual path there is a real $\alpha$ with
$$
        a\le \alpha\lambda^j-x_j\le b \quad\text{for every }j .
$$
Indeed the closed intervals $[(x_j+a)/\lambda^j,(x_j+b)/\lambda^j]$ nest by the affine recursion. Their common point is unique since their lengths tend to zero. The window is approximately $[16.380415,58.594083]$. Admissible source residues modulo $B$ have minimum circular separation 64, greater than $b-a$. Thus $\alpha\lambda^j$ determines at most one admissible integer $x_j$, and hence one tile. The allowed intervals occupy about **0.000657025** of the circle of circumference $B$. Visits at different $j$ are highly dependent.

There is a converse using only five ternary digits per link. Suppose the real windows decode admissible positive integers $x_j$, with offsets $C_j$. Put $x'=(M x_j+C_j)/B\in\mathbb Z$. The two window inequalities give
$$
              |x'-x_{j+1}|\le\lambda(b-a)<122 .
$$
As $243\mid M$ and $\gcd(B,243)=1$, the check $B x_{j+1}\equiv C_j\pmod{243}$ forces $x'=x_{j+1}$. Every actual path satisfies the check. Lean proves this equivalence for the slightly wider window $[16,59]$ and all integer offsets in the stated range. Source membership identifies the offsets of actual tiles. Python checks this finite alphabet computation. Thus excluding every tiled positive lift is equivalently a real survivor-set question with the displayed *local* ternary condition. For the exact original word, one must additionally use its actual prescribed tile sequence.

Four ternary digits can accept a false transition even with both decoded states in admissible residue classes and the **narrower** real windows. Take $x_0=15{,}037{,}485{,}435{,}557{,}752$ and proposed $x_1=43{,}405{,}815{,}666{,}721{,}592$. The actual next state is 81 smaller. The script constructs an exact rational $\alpha$ fitting both windows and checks both modular tests. This proves sharpness among powers of three for this two-state test. An infinite compatible choice of $\alpha$ remains an open existence problem. [Real-window equivalence](../../Collatz/Wave3/AperiodicEscape.lean) · [Counterexample and exact window checks](../../scripts/wave3_3c.py)

## Conditional Syracuse laws on actual initial intervals

For an odd seed $y$, take $J$ odd-to-odd steps, $a_i=v_2(qy_{i-1}+d)$, $S_J=\sum a_i$, $r=y_J\bmod Q$. The script counts **every** odd $y\le H$ at $H=83,4095,65535$, $J=5,12,24$, and $Q=3^b$ for $1\le b\le5$ on $3n+1,3n-1,5n+1$. It also uses $Q=5^b,\ 1\le b\le3$, on the 5-map. Comparisons use exact rational probabilities, including the unobserved geometric tail. `joint --cells` exposes each residue bin at each observed total. The `--height`, `--epoch` and `--precision` options select another finite experiment with $1\le b\le J$.

Under independent $\Pr(a=t)=2^{-t}$, the positive compositions of a fixed total $s$ into $J$ parts are equiprobable. There are $\binom{s-1}{J-1}$. For $Q\mid q^J$, start the modular affine recursion at zero. After $J$ epochs it has forgotten the initial term. The code counts compositions by splitting the last part into the cases $a_J=1$ and $a_J>1$. The latter halves the residue of the composition with last part one smaller. The signed affine update preserves the different offsets of the plus and minus maps. For the 5-map modulo a power of 3, the reference has an independent uniform initial residue because each affine branch permutes the residues. The aligned 5-adic test removes that starting assumption. Complete dyadic fibers at small sizes independently reproduce the composition counts. [Syracuse and residue identities](../../Collatz/Theory/SyracuseAndCircuits.lean) · [Exact histogram code](../../scripts/wave3_3c.py)

The table uses $H=65{,}535,\ Q=243$. The conditional column averages $\operatorname{TV}(\hat\mu(r\mid s),\nu(r\mid s))$ under the **empirical** total distribution. It is a different statistic from the joint discrepancy.

| Map | $J$ | TV of $r$ | TV of $s$ | Mean conditional TV | Joint TV |
|---|---:|---:|---:|---:|---:|
| $3n+1$ | 5 | .034197 | .001447 | .043892 | .043788 |
| $3n-1$ | 5 | .033765 | .001445 | .043353 | .043519 |
| $5n+1$ | 5 | .025226 | .001051 | .102179 | .102256 |
| $3n+1$ | 24 | .425754 | .201121 | .616895 | .637446 |
| $3n-1$ | 24 | .480617 | .259996 | .561755 | .621913 |
| $5n+1$ | 24 | .060617 | .017581 | .226551 | .227920 |

At $H=83,J=24$, joint TV is .996136, .984752, .993456 respectively. On the aligned $5^3$ control at $H=65{,}535,J=24$, it is .112855. Resolving the totals exposes substantial discrepancies even when the endpoint marginal looks close. Sparse conditioning cells contribute to these numbers. These are finite fixed-epoch measurements. Tao's Fourier argument concerns an ensemble and is used for first passage, and the July 2026 work addresses descent to growing thresholds. Neither supplies pointwise control on a fixed initial interval at arbitrary time. [Tao, corrected manuscript](https://arxiv.org/abs/1909.03562v7) · [Allikvere, sum-conditioned manuscript](https://doi.org/10.5281/zenodo.21499244) · [Mazur, separate natural-density theorem](https://www.proofatlas.ai/formalizations/natural-density-log-time-collatz/)

### Which statistic controls the tilted moment?

For an arbitrary start $n=2^e y$ with $y$ odd, the $j$-th odd input appears at shortcut index $e+S_{j-1}(y)$, including $S_0=0$. Write $R_m(H)=2^m\sum_{n=1}^H2^{o_m(n)}/(H3^m)$. Its unnormalized mass satisfies
$$
 \sum_{n\le H} 2^{o_m(n)}
 =H+\sum_{j=1}^m2^{j-1}
      \sum_{n=1}^H{\bf1}\{e+S_{j-1}(y)<m\}.
$$
Partitioning each indicator by $(e,S_{j-1},r)$ is exact. After summing over $r$, its conditional distribution has disappeared. **Perfect conditional residue mixing at a given total would still leave the mass of low totals to be bounded.** The one-step test illustrates this exactly. Conditional on $S_1=s$, the endpoint modulo 3 of either 3-map equals $d2^{-s}$, so conditional residue TV is zero for every observed total. At $H=83$, TV of the total is still .029018 for the plus map and .050223 for the minus map. Residue information could help bound the *next* low-total tail if coupled to the height of the positive source and its arithmetic evolution.

For $m=45,H=83$, direct shortcut iteration and the Syracuse reconstruction agree on every map. The excess column is the contribution of the indicated $j$ to $R_m(H)-1$ relative to uniform $m$-bit words, maximized over $j$.

| Map | $R_{45}(83)$ | Largest excess at $j$ | Seeds with $o_{45}\ge j$ | Contribution |
|---|---:|---:|---:|---:|
| $3n+1$ | 6.03516961 | 32 | 6 | +1.76431559 |
| $3n-1$ | 13,673.0222 | 45 | 1 | +2,524.26566 |
| $5n+1$ | 0.496417225 | 26 | 25 | +0.04617799 |

The plus mass is exactly $42{,}060{,}480{,}512$, recovering Wave 2B's peak. At $H=1$, the minus orbit fixes 1 and $R_m(1)=(4/3)^m$. A sign-blind uniform bound fails this control. On a complete binary period $H=2^m$, every map gives $R_m(H)=1$. The comparatively small 5-map moment shares the binary normalization but has a different dynamical threshold $\log2/\log5$. [Wave 2B benchmark and conditional theorem](../wave2/2b-escape-obstruction.md) · [Three-map reconstruction](../../scripts/wave3_3c.py)

## The remaining arithmetic theorem and Wave 4

Excluding escape is equivalent to proving that every positive $n$ admits a finite $D_n$ with $3^{o_m(n)}\le D_n2^m$ for all $m$. Wave 2B proves that an unbounded multiplier for one $n$ is equivalent to escape from that $n$. Equivalently, each word of $E_\theta$ needs a strict jump beyond every cutoff. The factor and cube theorems exclude classes of words. Exponentially many factors and bounded powers can coexist with all their necessary inequalities. The positive-digit variant shows they can also coexist with a provably unbounded lift.

1. **Tile survivor set.** Exclude a positive decoded start in the real windows for all $j$, with consecutive states linked by $B x_{j+1}\equiv C_j\bmod243$. A quantitative route is a function $J(H)$ giving failure for every $x_0\le H$. The six-tile computation supplies $J=6$ below $2^{86}$. Bounding the covered fraction of the circle at one time cannot establish empty intersection over all times. First try propagation of the *linked* real intervals across one multiplication by $M/B$, retaining the initial integer height.
2. **Conditional short-interval tails.** For a valuation tuple of total $s$ and length $k$, let $C=\sum_{i=1}^k q^{k-i}2^{a_1+\cdots+a_{i-1}}$. Its odd sources occupy the single class $u=[q^{-k}(2^s-dC)]_{2^{s+1}}$. This follows by imposing an odd endpoint in $2^s y_k=q^k y_0+dC$. Back substitution recovers the odd intermediate states and the exact valuations. Its exact multiplicity on the positive interval is $\max(0,1+\lfloor(H-u)/2^{s+1}\rfloor)$. A short interval can miss most such classes. Bound the sum of these multiplicities over tuples passing the low-total cutoff and the signed endpoint tests. Wave 2B's sufficient target is $\sum_{n\le H}2^{o_m(n)}\le C_0 H^A(3/2)^m$ with common constants for every $H,m$. This would imply the full conjecture and a logarithmic stopping bound. It is a stronger route than excluding escape alone.
3. **Test what a proposed bound distinguishes.** A finite-height transfer must account for the exceptional six seeds at the plus-map peak and the all-odd fixed seed of the minus map. For the tiled test, the four-trit counterexample is a concrete regression case for any simplification of the local criterion. A theorem covering only typical words, typical starting integers, or an increasing target leaves the fixed positive seed unresolved.

## Lean registry and reproducibility

The namespace is `Collatz.Wave3.AperiodicEscape`. The 17 public theorems cover the following statements.

| Declarations | Kernel-checked content |
|---|---|
| `escaping_complexity_density_bound`, `escaping_complexity_liminf` | Eventual slackened slope at each $p\ge\theta$ and extended-real liminf at $p>\theta$. |
| `no_escape_of_subthreshold_complexity`, `no_escape_morse_hedlund` | Frequent smaller slopes exclude escape under the specified density cap. One Morse–Hedlund dictionary excludes escape at every density. |
| `critical_escape_superlinear_complexity`, `critical_escape_complexity_ratio_tendsto` | The every-$C$ assertion and convergence of the actual ratio to $+\infty$. |
| `shortCubeScan_spec`, `disjoint_cube_score`, `cube_density_of_lower_cuts` | A prefix partition with an actual requested cube in each sealed block, its finite score, and its lower density on general words. |
| `forced_cube_lower_density_sharp`, `forced_cube_lower_density`, `forced_cube_rate_numeric` | The $11$ and $17$ denominators on escaping natural orbits and the strict comparison with $279/100000$. |
| `distinct_extensions_force_jump`, `tiled_infinite_jumps_iff_finite_height`, `escapes_of_weight18_tiles` | A choice forcing a jump, the uniform finite-height criterion, and escape for every natural weight-18 tiled lift. |
| `tile_synchronization_mod_243`, `tile_path_iff_real_window` | Exact local repair and an infinite real-window equivalence for integer paths with bounded offsets. |

From the repository root, run

~~~sh
lake env lean Collatz/Wave3/AperiodicEscape.lean
python3 -B scripts/wave3_3c.py all
~~~

Both commands exited 0. Lean 4.36.0 checked each final `#print axioms`. Their union is `propext`, `Classical.choice` and `Quot.sound`. The module has zero proof placeholders and zero custom axioms. The three-pattern automaton, tile extrema, finite height counts and conditional histograms are reproducible Python checks. Symbolic sharpness and the word-class applications above are paper consequences. No unbounded exclusion for the original decorated word, or unconditional resolution of escape or of the frozen conjecture, follows. [Frozen statement](../../Collatz/Statement.lean) · [Lean proofs](../../Collatz/Wave3/AperiodicEscape.lean) · [Experiment](../../scripts/wave3_3c.py)

