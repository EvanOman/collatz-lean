# Wave 7E · Two-ended cycle forcing

**No positive integer counterexample was found.** On the original 18-trillion-step signature, an integer start passed 650 forward shortcut steps, a mutated 64-odd ending and a four-prime middle join. It first dropped below the verified floor five steps later. On a larger signature a second construction admitted a 16,500-step forward screen. The prescribed-base search reduced the three-distinct-digit record from 151 to **119**, or **79** with two digits. At the same primitive period as Wave 6E, paired defects removed three entire homogeneous cyclotomic factors, raising logarithmic cancellation to **99.9998054478%–99.9998055439%**. [Lean certificates](../../Collatz/Wave7/CycleForcingTwoEnded.lean) · [Exact Python reproduction](../../scripts/wave7_7e.py) · [Wave 6E baseline](../wave6/6e-cycle-forcing-prefix-twists.md)

## Floor and clocks

Write $F=2^{71}$ and $T(x)=x/2$ for even $x$, $(3x+1)/2$ for odd $x$. A word of $S$ shortcut steps containing $K$ odd inputs takes $S+K$ ordinary steps. Multiplying the transition ratios on a nontrivial integer cycle gives $0<S/K-\log_2 3<\log_2(1+1/(3F))<2.037\cdot10^{-22}$. Bařina supplies the verified floor externally. The lower bound $m\ge92$ on the number of local minima uses Hercher's separate theorem. Visiting a positive state below $F$ excludes the proposed nontrivial return. The script stops at the first such state, including even states. The frozen conjecture still quantifies over **all** positive natural numbers. [Bařina](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Hercher](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) · [Corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf) · [Frozen statement](../../Collatz/Statement.lean)

## 1. Two independent ends and an exact middle test

For odd positions $e_i$ in chronological order, let $D=2^S-3^K$ and $N=\sum_i2^{e_i}3^{K-1-i}$. The cyclic rational start is $N/D$. It equals the tested integer $R$ precisely when $DR-N=0$.

A prefix $u$ of length $a$ fixes the least residue $R_u$ modulo $2^a$. A terminal word $v$ of length $b$ with $h$ odds and offset $C_v$ takes a natural $z$ to $R$ exactly when $2^bR=3^h z+C_v$. Thus the combined test for a specified $R$ with terminal input at least $L$ is

$$
 F\le R\le U,\qquad R\equiv R_u\pmod{2^a},\qquad
 2^bR\equiv C_v\pmod{3^h},\qquad 2^bR\ge C_v+3^hL .
$$

The inequality matters for natural predecessors. The witness is $z=(2^bR-C_v)/3^h$. The affine-to-trace theorem recovers the individual parity choices. Both moduli are coprime, so the two residues pick one class modulo $2^a3^h$ before the inequalities are applied. Whole-segment minimum checks separately certify all intermediate states.

For the original $(K,S)=(11571718688839,18340740190704)$ the search tested starts $y2^{71}-1$. It took 1,286 successive multipliers, including 857 eligible starts after divisibility by three was tested, to find $R=296052238360822362914422783$ under $U=598175459583703669648434071$. Its minimum through step 650 was 13412023632334240111444. For each terminal odd predecessor, the search chose the first $m\ge2$ such that $2^m x-1$ is 3 or 6 modulo 9, then replaced $x$ by $(2^m x-1)/3$. This always succeeds for a 3-unit, leaves a 3-unit and makes each predecessor larger. All even intermediate inverse states stay above the endpoint. The main tail has 183 bits and predecessor 1057054193446792833754646679475180544799245756458189. The old fixed 91-bit ending had excluded every start under $U$. Allowing its spacing to change removes that particular obstruction.

For the larger bases, the script builds directed integer enclosures for $\ln 2$ and $\ln 3$ on a $2^{-2400}$ grid using the positive atanh series with its geometric remainder. It selects a continued-fraction convergent within a strictly certified contracting interval. Multiplying both counts by $\operatorname{lcm}(22,562,1906,18660)$ supplies $P\mid D$ for $P=23\cdot563\cdot1907\cdot18661=460809938123$. The first such $K$ and $S$ have 1,106 and 1,107 bits. The third case multiplies both by $2^{980}$ to budget its later rank displacements. All three gaps satisfy $0<t=S\ln2-K\ln3<1$. The exact large integers are reproducible from the selection rule and printed in hexadecimal. The script checks the slope strip separately. All three final words also pass the 92-valley count. The mechanical base has $S-K$ isolated even bits, and moving $J$ odd ranks can destroy at most $2J$ cyclic even-to-odd transitions.

At each end the splice retains the prescribed integer parity bits and moves as many neighboring ranks as needed to restore strict order. The interior has 56 movable odd ranks, each allowed to shift right by one. Four lists of $2^{14}$ subsets are joined using intermediate residues modulo 18,661. Every returned mask forces $P\mid N$ as well as $P\mid D$. The counts below cover the first successful intermediate bucket. Each representative is re-evaluated from the entire mechanical word and its edits using modular Euclidean word composition. No numerator or determinant of astronomical bit length is expanded.

| Start | Screened steps / odds | Tail steps / odds | Joined $v_2(DR-N)$ | Joined $v_3(DR-N)$ | Reverse steps consistent | First step below $F$ |
|---|---:|---:|---:|---:|---:|---:|
| Main $R$ above | 650 / 401 | 183 / 64 | 650 | 64 | 183 | 655 |
| $2^{2049}-1$ | 2,049 / 2,049 | 198 / 64 | 2,050 | 64 | 198 | 17,224 |
| $2^{2051}-1$ | 16,500 / 9,252 | 200 / 64 | 16,501 | 64 | 200 | 17,226 |

The main four-prime witness has mask 55830653430915004 (8 hits in bucket 0). The 2,049-step screen gives mask 35522246686603148 (16 hits in bucket 44). The third join staggered the 56 ranks by cubic offsets before finding their next movable positions. Bucket 0 had 10 hits and returned mask 30131044989671487. Both large caps have 2,141 bits. The 16,500-step prefix ends at its minimum, 55391269333512066681936631335433558181070125319141224856351770305. The first below-floor states were 1257377215531335010448 on the main run and 1991429551659795492862 on both larger runs. The two larger integer trajectories merge at steps 10,176 and 10,178 respectively, which explains the equal drop values. A dyadic valuation measures forward matching bits. A ternary valuation counts matched odd ranks, so the table also gives the number of chronological reverse steps. In each case the next valuation digit is nonzero, already excluding integer closure for that joined word. Every exact above-floor return would have triggered the disproof gate.

**Height caps after editing.** Write $t_\ell\le t\le t_u$ for the positive directed bounds, $J$ for the number of edited ranks and $q$ for the largest right displacement. The script verifies $\sum_i 2^{\max(0,e_i-\lfloor iS/K\rfloor)}\le2K$ by summing only edit excesses. Termwise division by $3^K$ bounds $N/3^K$ above by $2K e^t/3$. Since $1/(1-e^{-t})\le(1+t)/t$, the old cap $\lfloor 2K(1+t_\ell)/(3t_\ell)\rfloor$ still applies. At any odd origin each of the $K-J$ unedited target ranks has relative exponent greater than $jS/K-q-1$. Their contributions alone give a rational floor of at least $\lfloor(K-J)(1-t_u)/(3\,2^{q+1}t_u)\rfloor$ using $e^t-1\le t/(1-t)$. Preceding even phases are larger. This bound exceeds $F$ in all three cases, including 4563716579817424046549 on the original signature. In the 16,500-step case the largest right displacement in the complete splice is 1,836 and the rational lower bound has 303 bits. Thus a high *rational* orbit and long integer traces can coexist with a later integer floor drop.

## 2. Prescribe the base factor on the first edge

These are integer **$3n+d$ controls**. Let $A=2^s$, $B=3^k$, $q=A-B>0$, $b\mid q$, $d=q/b$. For a cyclic equal-weight block word that clears $E_r$, write its reduced start as $x/d$ with $\gcd(x,d)=1$. Let $C_i$ be its digits. At its least aligned boundary, put $t=bx$ and write the other scaled boundaries as $x+dc_i$. The recurrence becomes $Ac_{i+1}=Bc_i+C_i-t$. A nonconstant excursion has $c_0=c_r=0$, $c_1>0$ and **$C_0-Ac_1=bx$**. This imposes the divisor on the first edge and gives $N=E_rt$, where $E_r=(A^r-B^r)/q$.

A cyclically rotated $t$ is a positive weighted average of digits. The extreme attainable digits place the $k$ ones first or last, so all boundary starts lie in the finite interval $[(3^k-2^k)/b,\,2^{s-k}(3^k-2^k)/b]$. The integer map determines the next digit uniquely. The graph search enumerates coprime starts in this interval, follows equal-weight edges, and stops on repetition, an invalid weight, or departure from the minimal-boundary range. It checks primitivity against every shortcut state, including rotations that cut a block. There is no limit on the number of blocks in this finite search.

| Distinct digits | $(s,k,r)$ | $b$ | $t$ | Aligned $x/d$ | Carries | Primitive shortcut period / odds |
|---|---|---:|---:|---:|---|---:|
| 4, Wave 6E reproduced | (18,10,4) | 1,345 | 372,565 | 277/151 | 0, 1, 7, 3, 0 | 72 / 40 |
| 3 | (25,14,3) | 241,777 | 61,894,912 | 256/119 | 0, 60, 9, 0 | 75 / 42 |
| 2 | (22,10,2) | 52,345 | 1,360,970 | 26/79 | 0, 3, 0 | 44 / 20 |

For residual 119 the digits are $(2075160832,76906660,18848191)$, the aligned numerators are $(256,7396,1327)$ and $E_3=1309266507366193$. For residual 79 the digits are $(13943882,1183823)$, the starts are $(26,263)$ and $E_2=4253353$. Both primitive scaled orbits have minimum 1. The reproduced residual-151 control has minimum 41.

The scan covers all 154 contracting signatures with $18\le s\le28$, all exact residuals $d<151$ dividing $A-B$, and the one historical $d=151$ comparison. There were 403 prescribed divisors, 2,900,121 coprime control starts and 3,227 rising first edges. The 154 denominator-one intervals were discarded before traversal. Their largest upper endpoint rounded down was 26,017. The output contains two alignments with at least three distinct digits including the historical record, plus 16 with two digits. These minima apply to primitive nonconstant equal-weight carry excursions that clear $E_r$ in the stated signature range.

## 3. Opposite defects in the same short period

Use the original $A=2^{18340740190704}$ and $B=3^{11571718688839}$, $D_n=A^n-B^n$, $M=D_3$, $p_j\in(1009,1013,1019)$ in that order, $h_j=3p_j$ and $r=3\cdot1009\cdot1013\cdot1019$. In channel $j=0,1,2$, odd rank $a=2j+1$ can move one bit to the right. Its plain position is respectively 1, 4 or 7, two slots before the next rank. Each move increases the digit by the attainable $u_j=2^{\lfloor as/k\rfloor}3^{k-1-a}$. The background uses that displacement at block indices congruent to $j+p_j$ modulo 3. Insert it at $j$ and delete it at $j+p_j$ modulo $3p_j$. The three ranks are distinct, so simultaneous displacements preserve their order.

For $p=p_j$ and $a=j$ (now a **block index**), the combined amplitude in the short-period numerator is

$$
 u_j A^a B^{3p-1-a}-u_j A^{a+p}B^{2p-1-a}
 =-u_j A^a B^{2p-1-a}(A^p-B^p).
$$

Writing $Q_p=A^{2p}+A^pB^p+B^{2p}$, the signed correction to the rational start is exactly $-u_j A^a B^{2p-1-a}/Q_p$. Each old factor $F_p=D_{3p}/M$ splits as $G_p H_p$ with $G_p=(A^p-B^p)/(A-B)=\Phi_p(A,B)$ and $H_p=Q_p/Q_1=\Phi_{3p}(A,B)$. This construction removes **all three $G_p$** from the old necessary product bound.

More generally, if $L>0$, $G\mid L$ and a numerator over $L$ is $J=T+W(v_1+v_2)$ with $G\mid T$ and $\gcd(W,G)=1$, then $L/\gcd(L,|J|)\mid L/G$ exactly when $G\mid v_1+v_2$. This is a statement about the **full multiplicity represented by $G$** in the clearing multiple. Remaining shared factors of $L/G$ can still divide the reduced denominator.

**Why the remaining factors survive.** Let $H=\prod H_p$. The period-three background clears over $M$, and the three signed terms clear over $MH$ since $M=(A-B)Q_1$. With $J$ the resulting integer numerator, reduce modulo $H_p$. The background and the other two terms vanish. The surviving term is $-u_j A^j B^{2p-1-j}(A-B)\prod_{p'\ne p}H_{p'}$. The $H_p$ are pairwise coprime since the larger $F_p$ are pairwise coprime by $\gcd(D_{3p},D_{3p'})=M$. Each $H_p$ is coprime to $A$, $B$, and $A-B$. For the last assertion evaluate the homogeneous polynomial at $A\equiv B\pmod{A-B}$ and use $\Phi_{3p}(1)=1$. The $u_j$ have only the primes 2 and 3. Consequently $\gcd(J,H)=1$ and

$$ d_{\rm new}=\frac{MH}{\gcd(M,J)},\qquad H\mid d_{\rm new}\mid MH. $$

In fact $\gcd(G_p,d_{\rm new})=1$ for each chosen $p$. Modulo $G_p$, $Q_p\equiv3B^{2p}$, a unit. The other channels are coprime by the distinct-period gcd. Any common divisor of $G_p$ and $M$ divides $\gcd(D_p,D_3)=A-B$, where $G_p\equiv p B^{p-1}$. The only possible common prime is therefore $p$ itself. For the three primes the pairs $(A,B)\bmod p$ are $(576,611)$, $(256,927)$ and $(871,166)$, excluding that last possibility.

The fixed-period logarithmic reduction relative to the actual Wave 6E denominator is exactly
$$
 \log_2(d_{\rm old}/d_{\rm new})
 =\sum_p\log_2 G_p+\log_2\gcd(M,J)-\log_2\gcd(M,J_{\rm old}),
$$
where $J_{\rm old}$ is the Wave 6E numerator over $M\prod F_p$. The base gcds in this symbolic identity remain unevaluated. Their possible contribution is included in the numerical enclosure.

| Quantity | Rigorous outward bounds |
|---|---:|
| Primitive shortcut period, both schedules | 57,307,690,817,971,003,724,976 |
| $\log_2 d_{\rm new}$ | 111,438,337,398,717,498 to 111,493,359,619,289,616 |
| $\log_2 d_{\rm old}-\log_2 d_{\rm new}$ | 55,664,146,478,786,640 to 55,774,190,919,930,900 |
| $100(1-\log_2 d_{\rm new}/\log_2 D_r)$ | 99.9998054478% to 99.9998055439% |

For $m=B/A$, $H_p/A^{2p-2}=(1+m^p+m^{2p})/(1+m+m^2)$ lies between $1/3$ and 1. Together with $A^{r-1}\le D_r<A^r$, this gives the intervals using integer arithmetic. The control calculation at $(A,B)=(32,27)$ evaluates all marked short-period terms directly and verifies the signed rational formula.

**Exact loss under a matched change of pulse spacing.** For a comparison with the base contribution held fixed, move only the deletion in each channel three blocks later, from $j+p$ to $j+p+3$. This is another attainable high-floor rational schedule with the same primitive period. Its signed pair contains $D_{p+3}$. Since $\gcd(3p,p+3)=1$, a common divisor of $F_p$ and $D_{p+3}$ must divide $D_1$ and hence divide $p$. The residues above exclude $p$. All $F_p$ therefore survive in $d_{\rm ctrl}$. Moving a deletion by three steps changes its short numerator by a smooth multiple of $D_3$. The difference of the two rational starts thus has denominator dividing $\prod F_p$. Furthermore $F_p\equiv pB^{3(p-1)}\pmod M$, and $M\bmod p$ is respectively 848, 815 and 661. Hence $\gcd(M,\prod F_p)=1$. Adding the start difference preserves the reduced denominator valuation at every prime dividing $M$. This gives the exact ratio

$$
 \frac{d_{\rm ctrl}}{d_{\rm new}}=\prod_p G_p,\qquad
 55{,}719{,}168{,}699{,}358{,}781.95606725404504674159
 \;<\;\log_2(d_{\rm ctrl}/d_{\rm new})\;<\;
 55{,}719{,}168{,}699{,}358{,}781.95606725404504674160 .
$$

For $V_p=G_p/(pA^{p-1})$, the arithmetic–geometric mean inequality gives $\ln V_p\ge-(p-1)t/2$. Summing $e^{-jt}\le1-jt+(jt)^2/2$ and using $\ln(1+y)\le y$ gives $\ln V_p\le-(p-1)t/2+(p-1)(2p-1)t^2/12$. Directed logarithms enclose the remaining fractional bits. The matched comparison isolates the change in spacing. The wider interval in the table compares directly against the different Wave 6E background.

**Primitivity and height.** In each channel there is exactly one pair of consecutive marked blocks per $3p$, starting at residue 0, 0 and 1 in the three respective channels. Every block period therefore preserves all three pair locations and is a multiple of $r$. An $e$-fold parity-word repetition would have $e\mid rs$ and $e\mid rk$ and hence $e\mid r$ because $\gcd(s,k)=1$. Its shift is then a whole number of blocks, where all three labels can be read back from their displaced odd ranks. Thus $e=1$. The displacement band $[0,1]$ lies within the Wave 6E uniform rank estimate. At every odd rotation, and throughout every preceding run of halvings, the numerator is at least $2^{77}D_r$. This is the same scheduled word whose actual origin numerator enters the denominator bound.

## Verification

Run from the repository root.

```sh
python3 -B scripts/wave7_7e.py
lake env lean Collatz/Wave7/CycleForcingTwoEnded.lean
```

Both commands exited successfully. The single-file Lean 4.36.0 / Mathlib 4.36.0 check emitted zero warnings. All 20 public theorems have matched EOF axiom reports. The union of their dependencies is exactly `{propext, Classical.choice, Quot.sound}`. The audited file contains no proof placeholders, custom axioms or native decision procedures. The proof audit outcome for the encoded statements is `LEAN_CHECKED_EXACT_STATEMENT`.

The kernel checks the natural-predecessor equivalence, finite integer traces, prescribed-base controls, signed cancellation criterion, period alignment, all-phase bound and the transfer of the actual chronological numerator into the reduced-denominator inequality. Its power comparison $d^{20000000}<D_r^{39}$ certifies cancellation above 99.999805%. The sharper two-sided interval and the exact matched-control denominator ratio use the factor-survival and valuation arguments above. Python checks the modular hypotheses, the short-period algebra on the bounded control, and the outward rounding. The search counts, directed large-signature caps, whole-word modular joins and residual valuations are exact Python computations. The choice $R\le2^{2140}$ encoded for both long witnesses lies inside their 2,141-bit caps. The Bařina floor is an external input to the conclusion that the three dropped starts cannot be counterexamples.

## Wave 8 cycle-forcing priorities

1. **Delay the forced mismatch at the original cap.** The main join exactly exhausted its 650-bit prefix and the free inverse branch exactly exhausted 64 odds. Screen new starts to 1,000 steps on the original signature. Constrain several subsequent reverse gaps against the unedited ranks *before* selecting a middle mask. Compare the number of independent tails with the number surviving those fixed continuation ranks.
2. **Break equal block weights in a controlled way.** The complete $18\le s\le28$ equal-weight graph has residual 119 with three digits and 79 with two. Alternate weights $k-1,k+1$ at fixed width, group them into a common-slope pair, and impose the prescribed divisor on the pair’s first carry. Test all sub-block alignments when claiming a primitive control.
3. **Target the surviving $\Phi_{3p}$.** The two signed pulses leave a proven factor $H_p$ for each channel. Design a second difference pattern and check its polynomial remainder modulo $\Phi_{3p}$ before constructing any astronomical word. Require a recoverable period marker and a surviving floor bound after the displacement changes.
