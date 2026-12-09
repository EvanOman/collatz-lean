# Wave 8E · Reverse-constrained cycle forcing

The full-period rational construction cancels all three homogeneous $\Phi_{3p}$ factors that survived Wave 7E. At the same primitive shortcut period, **57,307,690,817,971,003,724,976**, the logarithmic cancellation is between **99.999902675905% and 99.999902707910%**. A separate period-three marker is what makes the improvement possible. The alternating-weight search gives a finite exclusion for the proposed residual record. No tested integer supplied a nontrivial return. [Lean certificates](../../Collatz/Wave8/CycleForcingTriplePulse.lean) · [Exact reproduction](../../scripts/wave8_8e.py) · [Wave 7E baseline](../wave7/7e-cycle-forcing-two-ended.md)

The integer map here is the shortcut $T(x)=x/2$ on even inputs and $(3x+1)/2$ on odd inputs. The verified floor is $F=2^{71}$. Every test includes outputs of even steps, and a first visit below $F$ eliminates that integer start from the nontrivial-cycle search. On a putative high cycle the product of the odd transition ratios gives $0<S/K-\log_2 3<\log_2(1+1/(3F))<2.037\times10^{-22}$. Hercher's lower bound of 92 local minima is a separate input. The frozen statement quantifies over every positive natural number. [Bařina](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Hercher](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) · [Corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf) · [Frozen target](../../Collatz/Statement.lean)

## 1. Two-ended integer forcing

The original signature is $(K,S)=(11571718688839,18340740190704)$ and $U=598175459583703669648434071$. At
$$R=265018359932733518646446239,$$
the 1,000-step prefix has 625 odd inputs, minimum $4404743204817999183359$ and endpoint $392703252108539078879963$. It remains above the floor through **step 1,034**, with 642 odd inputs. Its minimum so far, $2951929461439537719034$, is halved at step 1,035 to **1475964730719768859517**, the first state below $F$. The integer search stops there.

**Finding the start.** The seed for an inverse search was $63499922241527840277887$, an above-floor phase of a published high-glide trajectory. The script recovers that phase by evaluating a dyadic lift of the published number and subtracting the known affine contribution. It grows inverse shortcut levels from this one anchor, pruning on the floor and retaining the 8,192 smallest 3-units at each level. At depths 270–310 this yielded 15 odd starts under $U$. Nine passed an independent 1,000-step forward replay and one passed 1,034 steps. This is a bounded search family. The published seed supplies no assumption about the winning trajectory, which the kernel replays directly. [Oliveira e Silva's glide record in Roosendaal's table](http://www.ericr.nl/wondrous/glidrecs.html)

**Absolute ranks and gap lengths give different results.** An odd predecessor at reverse gap $g$ from $x$ is $(2^gx-1)/3$. Let $e_i=\lfloor iS/K\rfloor$. Absolute alignment at rank 64 imposes $\sum_{j=1}^{64}g_j=S-e_{K-64}=102$. For each of the nine forward admissions, a separate exhaustive search took every positive inverse gap consistent with integrality and the floor. It pruned a branch only when the minimum cost for the next eight odd inversions, computed modulo the corresponding power of three, plus one step per remaining odd exceeded the available length. Across 13,316,712 visited nodes there were **zero** absolute matches, including zero among the 683,800 visited for the winner. Already rank 64 rules out keeping that absolute alignment through ranks 65–74 on these starts.

For the gap-length experiment the first 64 odd gaps use unit-preserving branches with $g\ge2$. At the last 12 or 16 of these ranks the first two eligible gaps are independent choices. Before choosing a middle mask, the next gap $j$ is fixed to $e_{K-j+1}-e_{K-j}$. On ranks 65–74 this gives $(2,1,2,1,2,1,2,2,1,2)$. At each fixed gap the actual predecessor must be integral and above the floor.

| Forward screen | Independent rank-64 tails | Counts after each successive fixed gap |
|---|---:|---|
| 1,000 steps / 625 odds | 4,096 | 2,048, 670, 246, 105, 37, 11, 3 |
| 1,034 steps / 642 odds | 65,536 | 32,768, 10,912, 3,645, 1,207, 422, 154, 53, 11, 4, 2 |

**Middle joins.** For each survivor the script splices the two ends into the mechanical word and joins four lists of $2^{14}$ interior masks. The moduli are $23,563,1907,18661$. It re-evaluates the whole offset $N$ modulo their product, and the residual $(2^S-3^K)R-N$ at one digit beyond each measured valuation. The counts are masks in the first successful intermediate bucket, which was bucket zero in all five cases.

| Screen | Tail steps / odds | Hits | Middle mask | $v_2$ | $v_3$ | Matching reverse steps |
|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 214 / 71 | 8 | 39895242533397580 | 1,002 | 71 | 214 |
| 1,000 | 220 / 71 | 10 | 21093194502330870 | 1,002 | 71 | 220 |
| 1,000 | 220 / 71 | 10 | 44565484496151002 | 1,002 | 72 | 221 |
| 1,034 | 225 / 74 | 6 | 2179013766729066 | 1,034 | 74 | 225 |
| 1,034 | 227 / 74 | 7 | 5994541343263185 | 1,034 | 74 | 227 |

For the final two rows the distance to odd rank 64 is 209 or 211, so the ten fixed gaps are translated by 107 or 109 steps from their absolute baseline positions. The longest ending starts at $281911069047651339158189328352315605922198068751074528557881$. Its minimum over all 227 shortcut steps is $R$. Finite valuations rule out exact closure for each joined word.

**Height of the joined rational words.** Write $0<t=S\ln2-K\ln3\le h<1$ for the directed enclosure. As in Wave 7E, the exact sum of positive displacement excesses is at most $K$, retaining the original cap. At a cyclic odd origin let $\delta=\max_i(0,e'_i-iS/K)$ for the edited positions $e'_i$, and $f_a=\{aS/K\}$. Each unedited target of relative rank $j$ has relative exponent at least $jS/K-f_a-\delta$. The fractions $f_a$ permute the grid $0,1/K,\ldots,(K-1)/K$, since $S,K$ are coprime. For $J$ edited ranks this gives the uniform lower bound
$$
 2^{-\delta}\left(\sum_a2^{-f_a}-J\right)\frac{1-h}{3h}.
$$
Here $2^{jS/K}\ge3^j$ and $(e^t-1)^{-1}\ge(1-h)/h$. The program rounds $\delta$ up to a multiple of $1/256$ and rounds the exponential down on a $2^{-52}$ grid in each of 256 phase bins. For the 225- and 227-step endings the integer lower bounds are respectively **2394942063699064500555** and **2394942063699926410591**, both above $2^{71}=2361183241434822606848$. Preceding even phases are larger. Thus the later floor drop belongs to the tested integer orbit, while the rational orbit of the joined word stays above the floor. The script also checks the slope strip and at least 92 remaining local minima after the edits.

## 2. Alternating weights and the minimum obstruction

These are positive **$3n+d$ calibrations**. A digit is the affine offset of a full pair of width-$s$ blocks. For a low half $u$ of weight $k-1$ and a high half $v$ of weight $k+1$, chronological composition gives
$$
A=2^{2s},\quad B=3^{2k},\qquad C(u,v)=3^{k+1}C(u)+2^s C(v).
$$
Take $A-B=bd>0$. A pair boundary written as $(x+dc_i)/d$ returns to $x/d$ after $r>0$ pairs precisely when there are integral carries with $c_0=c_r=0$ and
$$
A c_{i+1}=B c_i+C_i-bx.
$$
In particular $C_0-Ac_1=bx$ on the very first edge. The search rotates to the least pair boundary before checking this equality. For a reduced start it also checks $\gcd(x,d)=1$. The equivalence follows by telescoping in one direction and the coprimality of $A,B$ in the other. The Lean declarations are `paired_digit` and `prescribed_paired_carry_iff`.

**Why the finite search is exhaustive.** Let $m$ be the least scaled integer anywhere on a cycle. It is odd, since a positive even state would be followed by a smaller one. Multiplication of the exact transition ratios over all $2r$ halves gives
$$
2^s m^k\le(3m+d)^k.
$$
The kernel proves this inequality in `minimum_bound`. For each $d\mid A-B$, the least eligible $s/k$ supplies the largest possible $m$. Integer binary search gives its upper endpoint. From each coprime odd $m$ in the resulting interval, the program follows the exact map until a state falls below $m$ or repeats. Every walk terminated. A repeat at $m$ gives its first-return period. Other repeats exclude $m$ as a periodic minimum. For every returned cycle with period $P$ and odd weight $W$, it tests every $2r\mid\gcd(P,W)$ and all $2s$ inequivalent cuts, with $s=P/(2r)$, $k=W/(2r)$. This checks rotations through the interior of either half.

| Search domain | Exact result |
|---|---:|
| Contracting signatures, $2\le s\le256$ | 20,626 |
| Pairs of a signature and a divisor giving $d<119$ | 83,938 |
| Largest possible $d=1$ minimum in the range | 6,724, below $F$ |
| Eligible coprime minima for $d>1$ in the width search | 598,645 |
| Returned primitive cycles / longest minimum test | 102 / 189 steps |
| Valid alternating cuts | 180, each with a single pair |
| Valid cuts in the original $18\le s\le28$ | 35, each with a single pair |
| All widths, $1<d<119$, odd coprime minima $m\le250,000$ | 4,329,827 starts, the same 102 cycles |
| Longest walk / largest primitive period in the extended scan | 240 / 106 |

Every eligible $d$ is odd and prime to three. The extended scan includes all such $d<119$. Its largest period is 106, so widths through 53 suffice for every recovered cycle. Thus a three-digit record with $1<d<119$ would need **both** $s\ge257$ and $m>250,000$. The width-limited $d=1$ exclusion uses the verified floor before any candidate traversal. The minimum cutoffs and observed termination make this a finite negative result, with no global assumption about $3n+d$ dynamics.

| $d$ | $(s,k,r)$ | Least aligned $x$ | Distinct pair digits | Primitive shortcut period |
|---:|---|---:|---:|---:|
| 7 | $(2,1,1)$ | 20 | 1 | 4 |
| 427 | $(30,15,2)$ | 781 | 2 | 120 |
| 16,187 | $(45,23,3)$ | 10,771 | 3 | 270 |

In the last row $b=76476875044619795045285$, the carries are $(0,6,51,0)$ and the successive half-boundaries are $(10771,104323,107893,39575,836308,7201)$. The kernel checks all six half-weights, all three pair digits, the prescribed first edge, the exact reduced start $10771/16187$, and every possible earlier shortcut return. The requested three-digit witness below 119 remains open outside the excluded ranges.

For the historical widths, Lean also proves the negative result directly. At the global minimum of a reduced cycle in a contracting eligible signature with $18\le s\le28$ and $d<119$, `historical_period_bound` gives a primitive period of at most **106**. Three pairs would require at least **108** steps. The proof checks finite bounds by denominator. For each coprime minimum below its bound, the certified walk either goes below that minimum or reaches a point with a return within 106 steps. A periodic orbit preserves its least period under forward shifts. For $d=1$ the floor contradicts its historical minimum cap of 146. This argument covers every positive pair count.

## 3. Which cyclotomic factors can a primitive word cancel?

Write $P(X)$ for the digit polynomial of a $3p$-block clock, with a shift acting by multiplication by $X$ modulo $X^{3p}-1$. Here $p$ is prime and $p\ne3$. Put $G_p=\Phi_p$ and $H_p=\Phi_{3p}$. For an isolated signed triple $X^a(u+vX^p+wX^{2p})$, let $\zeta$ be a primitive $3p$th root. Then $\zeta^p$ is a primitive cube root, so the remainder at $\zeta$ is $\zeta^a[(u-w)+(v-w)\zeta^p]$. Rational coefficients force $u=v=w$ for vanishing. This is exactly the condition that the triple is fixed by a $p$-block shift. A second difference $(1,-2,1)$ leaves $-3X^p$ at offset zero.

With chronological homogeneous weights and $0\le a<p$, the equal triple contributes
$$
 u A^a B^{p-1-a}(A^{2p}+A^pB^p+B^{2p})
 =u A^a B^{p-1-a}H_p(A,B)(A^2+AB+B^2).
$$
The common exponent of $B$ is $p-1-a$, as seen from the last pulse at $a+2p$. Upon integer specialization the exact remainder of the *inner* weighted amplitude is $(u-w)B^{2p}+(v-w)A^pB^p$ modulo $H_p(A,B)$. Accidental divisibility after specializing $A,B$ is possible. The single-triple converse applies to polynomial divisibility over $\mathbb Q$.

**The exact trade-off for arbitrary offsets.** $H_p\mid P$ precisely when $P$ is the sum of a $p$-periodic coefficient vector and a three-periodic vector. Indeed, their respective ideals in the cyclic coefficient ring are generated by $H_p\Phi_3$ and $H_p\Phi_p$. Bézout for $\Phi_3,\Phi_p$ gives the sum. The individual components can have a common multiple of their periods as the least period of the sum. And $H_p\mid P$ **and** $G_p\mid P$ precisely when $P$ has period dividing three. This last equivalence identifies exactly which symbolic cancellation loses the $p$ marker. All these equivalences and the homogeneous factorization are checked in the Lean namespace `Spectrum`.

**An attainable four-rank construction.** Use the original base $s=18340740190704$, $k=11571718688839$, $A=2^s$, $B=3^k$, and $r=3\cdot1009\cdot1013\cdot1019$. In block $j$ delay the mechanical odd at the following local rank by one slot when the indicated period divides $j$.

| Local odd rank $a$ | 1 | 3 | 5 | 8 |
|---|---:|---:|---:|---:|
| Clock period $t$ | 1009 | 1013 | 1019 | 3 |

Each rank has an available slot before its successor. Each delay increases the block digit by $u_t=3^{k-1-a}2^{\lfloor as/k\rfloor}$. On each short $3p$ clock the $p$ channel supplies the equal pulses at $0,p,2p$. The separate rank 8 preserves the factor three. All four marks can be read back independently from the chronological odd positions, even in blocks where they coincide. Since $\gcd(s,k)=1$, any repetition of the parity word would shift it by a whole number of blocks. Such a shift preserves all four markers precisely at multiples of $r$. This proves the full primitive period. The kernel proves $2^{77}+1$ as a uniform lower bound on the rational state, for every odd rotation and all preceding even phases.

**Which factors survive specialization.** Let $D_t=A^t-B^t$, $G_t=D_t/D_1$ for the four clocks, and let $C$ be the mechanical base digit. Summing the four periodic geometric series gives the origin
$$
 \frac{C}{D_1}+\sum_t\frac{u_t B^{t-1}}{D_t}.
$$
For distinct clocks $t,t'$, $\gcd(D_t,D_{t'})=D_1$ by the Euclidean algorithm and $\gcd(A,B)=1$. Modulo $D_1$, $G_t\equiv tB^{t-1}$. The primes $t$ do not divide $D_1$, as checked directly by modular powers. Hence the $G_t$ are pairwise coprime and coprime to $D_1$. The common numerator over $D_1\prod_tG_t$ is a unit modulo each $G_t$, since its one surviving term is a product of other $G$ factors and powers of two and three. In particular the reduced denominator $d$ satisfies
$$
 \prod_tG_t\mid d\mid D_1\prod_tG_t,\qquad d>1.
$$

For each $p$, $D_{3p}/D_3=G_pH_p\equiv p B^{3(p-1)}\pmod{D_3}$. The residues of $D_3$ modulo $1009,1013,1019$ are $848,815,661$, respectively, so $H_p$ is coprime to $D_3$. For another prime $t\ne p,3$, every common divisor of $D_{3p}$ and $D_t$ divides $D_1$. Finally $H_p\mid A^{2p}+A^pB^p+B^{2p}\equiv3B^{2p}\pmod{G_p}$. This proves $\gcd(H_p,d)=1$ individually for each of the three old surviving factors.

The four-clock clearing multiple is linked in Lean to the rotated numerator of the same parity schedule used in the primitivity and height proofs. For its actual reduced denominator, the kernel proves $d^{100000000}<D_r^{98}$, giving cancellation above **99.999902%**. The sharper enclosure uses $A^{t-1}<G_t<tA^{t-1}$, $A^{r-1}\le D_r<A^r$ and the two divisibilities above. Exact outward rounding gives
$$
55{,}755{,}850{,}179{,}740{,}160
\le \log_2 d \le
55{,}774{,}190{,}919{,}930{,}896.
$$
The percentage is $100(1-\log_2(d)/\log_2(D_r))$. Python checks the polynomial remainders first for the three target primes. At $(A,B)=(32,27)$ it independently compares the four rational components to a complete 3,003-block sum with clocks $3,7,11,13$, and checks all original short clocks individually. These bounded algebraic checks use freely chosen coefficients. A separate attainable $3n+d$ calibration uses $s=11$, $k=6$ and the small four clocks. It checks all 33,033 shortcut parities and verifies that the first return is at step 33,033 with a 343-bit reduced denominator. The actual high parity schedule, height and power comparison use the original astronomical base symbolically.

## Verification and evidence

Run both checks from the repository root.

```sh
python3 -B scripts/wave8_8e.py
lake env lean Collatz/Wave8/CycleForcingTriplePulse.lean
```

Both commands exited successfully. The specified single-file check under Lean and Mathlib 4.36.0 emitted zero warnings. All 20 public theorems have matching end-of-file axiom reports. Their dependency union is exactly `{propext, Classical.choice, Quot.sound}`. The audited file contains no proof placeholders, added axioms or native decision procedures. The proof-audit outcome for the encoded statements is `LEAN_CHECKED_EXACT_STATEMENT`.

The kernel obligations are the natural shortcut traces and first drop, the paired carry equivalence and control witnesses, the historical period bound, the cyclotomic identities and period criteria, and the primitive high-floor schedule with its denominator power bound. The broader search counts, exact residual valuations, absolute-rank exclusion on the nine starts, sharp all-phase bounds for the joined words and outward percentage enclosure use exact Python arithmetic and the arguments above. The denominator-one disproof gate requires an actual integer return with every phase above the verified floor. None of the finite traces or rational witnesses met it.

## Wave 9 cycle-forcing priorities

1. **Plant the absolute seam before the forward search.** At rank 64 require exactly 102 reverse steps, and plant ranks 65–74 at their actual mechanical coordinates. Use the resulting ternary restrictions when selecting high-glide anchors. Count survivors of both the absolute test and the 1,000-step floor screen before spending a middle join.
2. **Target alternating signatures using the global minimum.** For each reduced $1<d<119$, retain widths $s\ge257$ only when $d\mid4^s-9^k$ and $(3m+d)^k\ge2^s m^k$ is still possible at $m=250001$. Search the nearest contracting slopes first and keep all cyclic-cut checks. These filters remove the entire region already excluded here.
3. **Test the surviving $G_p$ arithmetically.** For a fixed $p$, replace its single pulse rank by two or more attainable ranks with signed amplitudes. Compute their weighted sum modulo $G_p$ before expanding the schedule. Preserve an independently readable $p$ marker and the all-phase floor. Full simultaneous *symbolic* cancellation would force period three, so a fixed-period improvement here must use specialization or a proper numerical factor.
