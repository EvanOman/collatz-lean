# Wave 8B · Harmonic bank meetings and quantitative Tao bounds

At one million starts, the ordinary map has four false bank matches at precision 14 and none at 15. The negative map retains three at 15. The +991 map already has none at 13, although it has the fewest exact hits at the reference depth. Precision 16 guarantees zero aliases for all three ten-odd-step experiments by a parity and height argument. Half the ordinary map’s survivor cohort meets the in-box inverse tree by depth 112. The +991 map needs 313 steps, and the exhausted negative tree never reaches half. [Lean proofs](../../Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean) · [Census](../../scripts/wave8_8b.py)

## What the stopped law certifies

Fix a finite cohort $S$, an integer endpoint $Y(n)$, a bank $B$, and $M=3^k$. Write $H(A)=\sum_{n\in A}1/n$, $R=B\bmod M$, and $P(R)=H(\{n\in S:Y(n)\bmod M\in R\})/H(S)$. The exact loss set $D_k$ contains starts in occupied fibers whose **integer quotient** is absent from $Q_B(r)=\{b\mathbin{\mathrm{div}}M:b\in B,\ b\bmod M=r\}$. For $H(S)>0$, the hit weight is exactly $H(S)P(R)-H(D_k)$. In particular, for $j\ge k$,

$$
H(S)[P_k(R_k)-P_j(R_j)]=H(D_k\setminus D_j).
$$

This charges each start separately when several starts land at the same endpoint. For any model mass $u=\mu_k(R)$, the lower bound on hit weight is

$$
H(S)\,[u-|u-P(R)|]-H(D_k).
$$

The one-sided form replaces the bracket by $\min(u,P(R))$. For $S=[1,X]$, $Y(n)=\mathrm{iter}(t(n),n)$, and bank entries that can continue to the target $f(n)$, dividing by $\log X$ gives a lower bound for the frozen moving-target log-density ratio. `stopped_bankEvent_eq` identifies $P(R)$ with the sum of Wave 7B’s residue-law masses on precisely $R$. The old Lean charge was full ℓ¹. Wave 7B’s reported value around 0.993 was **half** ℓ¹, on its **count-weighted** cohort. Below, TV also means half ℓ¹, and the old charge for these new weights is twice the reported TV. [Wave 7B inequality and conventions](../wave7/7b-tao-full-theorem13.md) · [New inequalities](../../Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean)

If $B\subset[0,M)$, a wrong level requires $Y\ge M$. If $B$ and $Y$ are odd and $M$ is odd, the difference $Y-b$ is an even positive multiple of $M$, so $Y\ge 2M$. For every positive integer $p$,

$$
H(D_k)\le \sum_{n\in S:Y(n)\ge 2M}1/n
\le (2M)^{-p}\sum_{n\in S}Y(n)^p/n.
$$

The unrestricted version uses $M$ for mixed parities. At one million, the observed bank maxima are 333,141, 332,715 and 324,139 in offset order +1, −1, +991. The moment theorem applies throughout $12\le k\le17$ without those measurements. Each nonroot odd bank entry $b$ has its first raw step $3b+d\le10^6$, so every such bank lies below $3^{12}$ at any depth. Every odd transition on the three maps sends $y$ to at most $\lfloor(3y+991)/2\rfloor$. Ten applications from one million stay below $2\cdot3^{16}=86,093,442$. This proves the zero wrong-level bound for any odd bank within the box and any start-dependent clock of at most ten odd moves. [Moment and clock theorems](../../Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean)

## Exhaustive measurements

For each offset $d$, the raw map halves even values and sends odd $y$ to $3y+d$. The bank contains every odd integer whose raw path to 1 stays in $[1,X]$ and takes at most $2u$ steps, $u=\lceil\log_2 X\rceil$. Strip each start’s initial twos. Discard starts that see the bank at odd observations 0 through 4. Survivors stop at the first bank hit in observations 5 through 10, or at observation 10. All precisions and all backward depths reuse these exact endpoints. The conditional law $P$ on these survivors has normalizer $H(S)$. For the controls, $\mu_k$ is the pushforward of `syrLaw(k)` by multiplication by $d$ modulo $3^k$. This is a comparison model for the stopped ensemble. Proposition 1.11 concerns its own first-passage ensemble. [Wave 7B protocol](../../scripts/wave7_7b.py) · [Wave 8B implementation](../../scripts/wave8_8b.py)

Each cutoff uses eight ternary precisions. The first three measurement columns give the scalar bank-event discrepancy and TV, in that order. TV is half the full ℓ¹ penalty. The last three give the unnormalized harmonic weight of wrong levels and the exact number of starts in parentheses. Each positive decimal is a certified upper endpoint rounded upward. A zero weight means the wrong-level set is empty.

**10,000 starting integers per map**

| $k$ | $+1$ discrepancy / TV | $-1$ discrepancy / TV | $+991$ discrepancy / TV | $+1$ wrong weight (count) | $-1$ wrong weight (count) | $+991$ wrong weight (count) |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 0.123864 / 0.534050 | 0.115628 / 0.696100 | 0.020905 / 0.511381 | 0.177225106 (355) | 1.276185543 (1,526) | 0.126016058 (292) |
| 9 | 0.216272 / 0.858788 | 0.059747 / 0.890794 | 0.039084 / 0.850455 | 0 (0) | 0.004108267 (17) | 0 (0) |
| 12 | 0.221495 / 0.984106 | 0.067039 / 0.985528 | 0.039810 / 0.981967 | 0 (0) | 0 (0) | 0 (0) |
| 13 | 0.221624 / 0.994118 | 0.067342 / 0.994363 | 0.039828 / 0.993090 | 0 (0) | 0 (0) | 0 (0) |
| 14 | 0.221666 / 0.997965 | 0.067470 / 0.998016 | 0.039833 / 0.997622 | 0 (0) | 0 (0) | 0 (0) |
| 15 | 0.221680 / 0.999335 | 0.067528 / 0.999321 | 0.039835 / 0.999206 | 0 (0) | 0 (0) | 0 (0) |
| 16 | 0.221685 / 0.999785 | 0.067554 / 0.999772 | 0.039836 / 0.999736 | 0 (0) | 0 (0) | 0 (0) |
| 17 | 0.221686 / 0.999929 | 0.067567 / 0.999925 | 0.039836 / 0.999912 | 0 (0) | 0 (0) | 0 (0) |

**100,000 starting integers per map**

| $k$ | $+1$ discrepancy / TV | $-1$ discrepancy / TV | $+991$ discrepancy / TV | $+1$ wrong weight (count) | $-1$ wrong weight (count) | $+991$ wrong weight (count) |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 0.019345 / 0.389671 | 0.147160 / 0.566653 | 0.000913 / 0.411121 | 2.077765580 (37,975) | 4.564708260 (44,459) | 0.679608063 (9,941) |
| 9 | 0.155324 / 0.714821 | 0.031426 / 0.778237 | 0.029708 / 0.752789 | 0.005723153 (309) | 0.016975052 (608) | 0.000458499 (27) |
| 12 | 0.180937 / 0.929306 | 0.053682 / 0.940838 | 0.032411 / 0.942847 | 0 (0) | 0.000191689 (9) | 0 (0) |
| 13 | 0.181593 / 0.964188 | 0.054355 / 0.968853 | 0.032475 / 0.970140 | 0 (0) | 0.000018085 (1) | 0 (0) |
| 14 | 0.181803 / 0.984123 | 0.054608 / 0.985479 | 0.032494 / 0.985983 | 0 (0) | 0 (0) | 0 (0) |
| 15 | 0.181872 / 0.993828 | 0.054708 / 0.994045 | 0.032501 / 0.994107 | 0 (0) | 0 (0) | 0 (0) |
| 16 | 0.181895 / 0.997829 | 0.054749 / 0.997836 | 0.032503 / 0.997794 | 0 (0) | 0 (0) | 0 (0) |
| 17 | 0.181903 / 0.999264 | 0.054766 / 0.999265 | 0.032503 / 0.999239 | 0 (0) | 0 (0) | 0 (0) |

**1,000,000 starting integers per map**

| $k$ | $+1$ discrepancy / TV | $-1$ discrepancy / TV | $+991$ discrepancy / TV | $+1$ wrong weight (count) | $-1$ wrong weight (count) | $+991$ wrong weight (count) |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 0.006177 / 0.296707 | 0.007634 / 0.463126 | 0.025949 / 0.335537 | 5.739786465 (825,299) | 8.459626381 (838,031) | 2.767301993 (234,018) |
| 9 | 0.068679 / 0.570211 | 0.020383 / 0.660060 | 0.027290 / 0.654450 | 0.391398737 (84,606) | 0.265642588 (60,884) | 0.017005238 (4,676) |
| 12 | 0.145378 / 0.829408 | 0.046963 / 0.860839 | 0.034326 / 0.874080 | 0.001081882 (513) | 0.000784084 (285) | 0.000005995 (4) |
| 13 | 0.148745 / 0.890641 | 0.049466 / 0.909036 | 0.034517 / 0.918184 | 0.000169739 (117) | 0.000147999 (67) | 0 (0) |
| 14 | 0.149891 / 0.935474 | 0.050330 / 0.944969 | 0.034581 / 0.950170 | 0.000005962 (4) | 0.000023309 (11) | 0 (0) |
| 15 | 0.150291 / 0.965851 | 0.050631 / 0.969937 | 0.034602 / 0.972323 | 0 (0) | 0.000004019 (3) | 0 (0) |
| 16 | 0.150423 / 0.984063 | 0.050739 / 0.985411 | 0.034609 / 0.986253 | 0 (0) | 0 (0) | 0 (0) |
| 17 | 0.150467 / 0.993459 | 0.050779 / 0.993782 | 0.034611 / 0.993991 | 0 (0) | 0 (0) | 0 (0) |

### Where the intermediate moduli pay off

At $X=10^6$, the four ordinary precision-14 aliases start at 664063, 671167, 673705 and 674975. Their endpoints are 9573319, 9675733, 9712331 and 9730631. The exact loss is their reciprocal sum, $34522210952428958/5790676343539324056925$. The three negative precision-15 aliases are 497665, 995330 and 995329. The first two end at $1+2\cdot3^{15}$ and the third at $1+4\cdot3^{15}$, giving the exact loss $3/995330+1/995329$. The +991 bank has the earliest alias-free precision among these three and the lowest hit probability. Small alias weight alone does not predict integer coverage.

This table shows what the moment proof can certify using only the first or second endpoint moment. The tail and moment columns are upper bounds on **unnormalized reciprocal weight**, rounded upward. Both moments use the parity threshold $2M$.

| $d$ | $k$ | $H(D_k)$ | $H(Y\ge 2M)$ | First moment / $2M$ | Second moment / $(2M)^2$ |
|---:|---:|---:|---:|---:|---:|
| +1 | 14 | 0.000005962 | 0.007134 | 0.070029 | 0.038556 |
| +1 | 15 | 0 | 0.000351 | 0.023343 | 0.004284 |
| +1 | 16 | 0 | 0 | 0.007781 | 0.000476 |
| −1 | 14 | 0.000023309 | 0.007159 | 0.069882 | 0.038557 |
| −1 | 15 | 0.000004019 | 0.000357 | 0.023294 | 0.004285 |
| −1 | 16 | 0 | 0 | 0.007765 | 0.000477 |
| +991 | 14 | 0 | 0.007179 | 0.073355 | 0.038788 |
| +991 | 15 | 0 | 0.000360 | 0.024452 | 0.004310 |
| +991 | 16 | 0 | 0 | 0.008151 | 0.000479 |

There is also an unconditional budget before computing any sample moments. Iterating the common upper bound $\lfloor(3y+991)/2\rfloor$ ten times puts all starts through 164,914 below the first possible wrong lift at precision 14, and all starts through 496,690 below it at 15. Thus the two wrong-level weights are at most $\sum_{164914<n\le10^6}1/n<1.803$ and $\sum_{496690<n\le10^6}1/n<0.700$, respectively, by integral comparison. The same calculation starting at one million gives a ceiling of 57,721,157 and excludes every alias at precision 16. The start-interval bounds and the zero at 16 hold for all three clocks in Lean. The sharper moment inputs and alias weights in the table come from the exhaustive run.

**Certified harmonic hit probabilities.** At precision 6, the symmetric event bound after charging $H(D_6)/H(S)$ certifies at least 0.138134 for +1 and 0.035535 for −1. Its nonnegative lower bound for +991 is zero. At precision 9 the corresponding lower bounds are 0.013129, 0.050803 and zero. At precision 17, the empirical hit probabilities are approximately 0.1504874, 0.0508036 and 0.0346118. The respective model masses are at most 0.000021305, 0.000025330 and 0.000001330. With no aliases and $P(R)>2\mu_k(R)$, the symmetric expression gives zero after clipping to a probability. The one-sided expression retains exactly $\mu_k(R)$. This identifies a failure of the fine-grid model even after removing the full-TV penalty. [Event bounds and exact fraction output](../../scripts/wave8_8b.py)

## Height and depth in the inverse tree

Starting at the stopped endpoint, follow the raw orbit until it first hits 1, first leaves the box, or repeats in the box. An exit at the endpoint itself is possible. An in-box path that reaches 1 has a simple first-hit prefix, so depth $X-1$ exhausts the tree. The Lean accounting identity partitions any start-weighted cohort into a hit by depth $D$, a deeper in-box root hit, an exit before the first hit, or a confined nonroot orbit. The certificate for the fourth case is a repeated state by time $X$. This also classifies an orbit which leaves the box and quickly returns to 1 as a height loss. [Finite-box proofs](../../Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean)

The table uses **counts of starts**. “Deeper” includes only in-box paths that subsequently hit 1. Hits, deeper paths, both exit columns and confined nonroot starts sum to the survivor count.

| $X$ | $d$ | Survivors | Hits at $2u$ | Deeper | Above cap at stop | Exit later | Confined nonroot | First depth for half |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | +1 | 7,865 | 1,724 | 4,299 | 689 | 1,153 | 0 | 87 |
| 10,000 | −1 | 8,682 | 902 | 475 | 663 | 1,577 | 5,065 | unattainable |
| 10,000 | +991 | 9,858 | 232 | 1,356 | 1,410 | 6,850 | 10 | unattainable |
| 100,000 | +1 | 88,569 | 13,868 | 51,535 | 6,815 | 16,351 | 0 | 97 |
| 100,000 | −1 | 92,526 | 7,635 | 9,392 | 6,821 | 16,939 | 51,739 | unattainable |
| 100,000 | +991 | 99,187 | 1,204 | 19,247 | 7,196 | 71,456 | 84 | unattainable |
| 1,000,000 | +1 | 939,300 | 102,038 | 606,844 | 68,062 | 162,356 | 0 | 112 |
| 1,000,000 | −1 | 959,882 | 57,002 | 159,683 | 68,070 | 160,917 | 514,210 | unattainable |
| 1,000,000 | +991 | 996,013 | 7,519 | 658,718 | 68,380 | 169,080 | 92,316 | 313 |

At one million, 342, 423, and 85 of the height losses nevertheless hit 1 within 40 further raw steps with the cap removed. Of the 514,210 confined negative endpoints counted with start multiplicity, 248,042 feed the 5-cycle and 266,168 feed the cycle through 17. With the same denominator in each row, the following percentages show how coverage changes with depth.

| $X$ | $d$ | $D=u$ | $2u$ | $3u$ | $4u$ | $6u$ | $8u$ | $16u$ | Exhaustion |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | +1 | 0.064% | 21.920% | 32.346% | 39.046% | 48.926% | 68.226% | 76.580% | 76.580% |
| 10,000 | −1 | 0.334% | 10.389% | 14.236% | 15.745% | 15.860% | 15.860% | 15.860% | 15.860% |
| 10,000 | +991 | 0.284% | 2.353% | 3.794% | 5.488% | 8.369% | 11.402% | 16.109% | 16.109% |
| 100,000 | +1 | 0.073% | 15.658% | 28.603% | 38.047% | 53.636% | 68.603% | 73.844% | 73.844% |
| 100,000 | −1 | 0.030% | 8.252% | 14.107% | 17.008% | 18.399% | 18.402% | 18.402% | 18.402% |
| 100,000 | +991 | 0.002% | 1.214% | 2.483% | 4.470% | 8.884% | 14.397% | 20.619% | 20.619% |
| 1,000,000 | +1 | 0.010% | 10.863% | 23.602% | 34.886% | 53.678% | 68.620% | 75.469% | 75.469% |
| 1,000,000 | −1 | 0.007% | 5.938% | 12.277% | 17.187% | 21.451% | 22.238% | 22.574% | 22.574% |
| 1,000,000 | +991 | 0.001% | 0.755% | 1.970% | 3.611% | 8.539% | 15.424% | 52.070% | 66.890% |

The map comparison also has unconditional Lean witnesses. On the same 32 odd starts in $[1,64]$ at raw depth 12, the ordinary bank contains 6, the negative bank 4, and the +991 bank 1. At every cap and depth the negative-map hit count plus the number of cohort starts landing in its 5/17 basins is at most the cohort size. For growing boxes, each $991\cdot2^j$, $0\le j\le J$, belongs to the ordinary bank once $X\ge\max(15064,991\cdot2^J)$ and $D\ge98+J$. All these starts permanently miss one on both controls. The ordinary orbit from 991 reaches one in 98 steps, the negative orbit visits 17, and the +991 map preserves divisibility by 991. This yields a $J+1$ lower bound on the size of the ordinary-only part of the bank. The net difference of total bank sizes at general $X,D$ remains open. [Signed bank proofs](../../Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean)

## Quantitative exceptions for the frozen orbit

Write $E_f=\{n:\forall t,\ \mathrm{iter}(t,n)>f(n)\}$ and $L_f(X)=H(E_f\cap[1,X])/\log X$. All iterates here use the frozen raw map. The Wave 7 replay contains a uniform *finite-prefix* Syracuse estimate in addition to the qualitative limit in Theorem 1.3. Lifting the odd estimate to all positive starts costs a factor of two. With

$$
c=\frac{1}{640000000\log 2}\simeq2.2542110\cdot 10^{-9},\qquad
K=2\,C_{\rm syrSum}(X_{\rm syrSum}),
$$

the kernel gives $L_B(X)\le K/(\log B)^c$ for every constant $B\ge2$ and $X\ge2$. Here $K$ is the specific positive real in the imported proof. Its dependency on the choice of a fine-scale mixing constant leaves its numerical value undetermined in this extraction. [Wave 7 finite-prefix estimate](../../Collatz/Wave7/TaoFullTheorem13.lean#L12122) · [Wave 8 prefix and exponent proofs](../../Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean) · [Tao’s quantitative Section 3](https://arxiv.org/html/1909.03562v7#S3)

Let $m=\lfloor\sqrt{\lfloor\log_2 X\rfloor}\rfloor$. Splitting the prefix at $2^m$ gives the following finite bounds, including all starts below that split.

| Moving target $f(n)$ | Cutoff | Upper bound on $L_f(X)$ |
|---|---:|---|
| $\lfloor\log_2 n\rfloor$ | $X\ge16$ | $(1+m\log 2)/\log X+K/(\log m)^c$ |
| $\lfloor\log_2(\lfloor\log_2 n\rfloor)\rfloor$ | $X\ge65536$ | $(1+m\log 2)/\log X+K/(\log\lfloor\log_2 m\rfloor)^c$ |

The two right sides tend to zero. Their respective orders are $O((\log X)^{-1/2}+(\log\log X)^{-c})$ and $O((\log X)^{-1/2}+(\log\log\log X)^{-c})$. The Lean statements are the displayed finite inequalities. The orders follow by comparing $m$ with $\sqrt{\log_2 X}$. The natural logarithm appears in the normalization, and the base-two integer logarithm appears in the target.

**A fully numerical band estimate.** Put $\alpha=1.001$, $x\ge2^{2000}$, and take either $y=x^\alpha$ or $y=x^{\alpha^2}$. Sample odd starts from $[y,y^\alpha]$ with probability proportional to their reciprocals, including both endpoints when eligible. Then

$$
\Pr\{\forall t,\ \mathrm{iter}(t,n)>\lfloor x\rfloor\}\le44\,x^{-1/(640000000\log 2)}.
$$

The proof takes the nonpassage estimate from Proposition 1.11 and sends a successful odd iterate to its actual raw time. It handles both bands and includes numerical values for the exponent, prefactor and cutoff. The right side first falls below one when $\log_2 x>640000000\log 44$, about $2.422$ billion. The band threshold depends on $x$. Each prefix threshold depends on the individual start. [Proposition 1.11](https://arxiv.org/html/1909.03562v7#S1.SS3) · [Raw crossing theorem](../../Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean)

**The density step.** For a set $E$, let $T_J(X)$ be its unnormalized harmonic mass on $(\lfloor X/J\rfloor,X]$ and let $a(X)=\#(E\cap[1,X])/X$. For positive $J,X$, Lean proves

$$
a(X)\le 1/J+T_J(X),\qquad T_J(X)\le J\,a(X).
$$

Consequently $E$ has full natural density zero exactly when $T_J(X)\to0$ for every fixed positive integer $J$. For example, take the union of $[N_j,2N_j]$ with $N_j=2^{2^j}$, $j\ge1$. Each block contributes at most two units of harmonic weight, and only $O(\log\log X)$ blocks begin by $X$. Its log-density ratio is $O(\log\log X/\log X)$, faster than either extracted rate, yet its counting proportion at $X=2N_j$ is at least one half. This example concerns general sets. For **Mazur’s reduction**, the sufficient density is *upper* natural density one of the **fixed root basin**. Under the repository’s positive-lower-density predecessor hypothesis, even logarithmic density one of that fixed basin already implies the conjecture, by $\overline d_{\log}\le\overline d$. Replacing $E_f$ by the complement of the fixed basin is the target-specific missing implication. The frozen conjecture remains open. [Conditional Lean reduction](../../Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean) · [Mazur, Corollary 1.2](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf) · [Wave 7D’s separation example](../wave7/7d-redteam.md)

## Reproduction and proof audit

```sh
lake env lean Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean
python3 -B scripts/wave8_8b.py
```

The default Python run prints nine cohort summaries and 72 measurements as JSON Lines. Add `--exact-weights` for the reduced numerator and denominator of every wrong-level weight, in hexadecimal. For an odd core $a$ with $m$ starts $a,2a,\ldots,2^{m-1}a$, their exact combined weight is $(2^m-1)/(2^{m-1}a)$. The code groups these fractions by the finest precision at which they alias and accumulates them using exact rational arithmetic. For the remaining empirical probabilities it rounds the group weights down on a $2^{80}$ grid and propagates the aggregate rounding error outwards. For the geometric model it uses Wave 7B’s $2^{60}$ grid and certified per-bin error. It computes TV via the overlap of the two normalized laws. Every discrepancy, TV, wrong-weight and hit-bound interval in the default run has width at most $10^{-9}$.

The script checks against the exact rational model at small moduli. It also tests the complete measurement procedure against a direct raw-step replay at $X=200$. An independent direct replay at $X=10000,k=6$ checked all three offsets, and raw replays confirmed the individual ordinary $k=14$ and negative $k=15$ witnesses above. The default census completed twice. The SHA-256 of its 81-line stdout is `262c2ad0c905b572d142715cbe4f5b22799a6dbfeef6409295d3a72e7934a525`. The numerical model enclosures and census results are external integer computations. Lean proves the identities, bounds and explicitly stated finite witnesses. [Census and numerical checks](../../scripts/wave8_8b.py)

**Kernel audit.** The exact command above uses Lean 4.36.0 and the repository’s Mathlib 4.36.0 pin, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All 36 public theorems have individual end-of-file dependency reports. The final command exited 0 with zero warnings, and the dependency audit returned only `propext`, `Classical.choice`, and `Quot.sound`. The source contains zero proof placeholders, custom axiom declarations or native decision shortcuts. The frozen statement file’s SHA-256 is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [Checked module](../../Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean) · [Frozen conjecture](../../Collatz/Statement.lean)

## Wave 9 priorities

1. Predict the **signed** discrepancy $P(R)-\mu_k(R)$ on survivor cohorts, with separate estimates for warm-up survival and first-hit stopping. Test on fresh cutoffs whether a coarse or intermediate precision gives a positive harmonic lower bound after subtracting quotient loss.
2. Bound positive-map in-box root depth and path-height escape on a growing sequence of boxes. Use the confined 5/17 basins and the slow +991 root tree as separate controls. Seek a bound for the fixed root basin on start-weighted endpoints.
3. Obtain a uniform estimate for fixed-target exceptions on terminal windows $(X/J,X]$, or reach a single verified finite target on a set of upper natural density one. The moving thresholds and the two first-passage bands leave both fixed-target obligations open.
