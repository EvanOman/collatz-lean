# Wave 9E · Absolute locks and signed cyclotomic cancellation

**No positive integer counterexample was found.** The longest rank-64-locked integer stayed above $2^{71}$ through shortcut step 2,074. The rational record has primitive period **6,017,307,535,886,955,391,122,480**, all phases above $2^{77}$, and **99.999998978006%–99.999998978312%** logarithmic determinant cancellation. Its reduced denominator still has over $6.14\times10^{16}$ bits. At the original Wave 8E period, a size bound explains why adding signed ranks at one firing phase per prime cannot reach 99.99995%. [Lean certificates](../../Collatz/Wave9/CycleForcingSevenNines.lean) · [Exact reproduction](../../scripts/wave9_9e.py) · [Wave 8E baseline](../wave8/8e-cycle-forcing-triple-pulse.md)

The integer map is the shortcut $T$, which sends an odd $x$ to $(3x+1)/2$ and an even $x$ to $x/2$. An integer disproof requires a positive return above the verified floor $F=2^{71}$, including every intermediate phase. For rational states with odd reduced denominator $d$, the numerator instead follows $(3x+d)/2$ on odd inputs. A long glide, a common factor of a determinant, and a return with $d>1$ each fall short of the frozen disproof obligation. [Frozen statement](../../Collatz/Statement.lean) · [Bařina’s verification](https://link.springer.com/article/10.1007/s11227-025-07337-0)

**Why the two odd-count thresholds differ.** Multiplying the odd transition ratios gives the necessary strip $0<S/K-\log_2 3<\log_2(1+1/(3F))<2.0367\times10^{-22}$. Its least denominator is **72,057,431,991**. The fractions $103768467013/65470613321$ and $10439860591/6586818670$ bound the entire strip and have cross determinant one. Their mediant $114208327604/72057431991$ enters the strip. The script checks the strict inequalities by directed rational logarithm bounds. Hercher’s separate Corollary 29 gives $K>137{,}500{,}000{,}000$ because $3\cdot2^{69}<F$. To combine these facts, take the mediant of the first mediant and the right neighbor as a closer upper neighbor. On the two sides of the first mediant, the sums of adjacent denominators are respectively $137528045312$ and greater than that value. Its first unreduced multiple also exceeds that value. Thus the combined bound is $K\ge137528045312$, where $217976794617/137528045312$ enters the strip. The 92-local-minimum bound is Hercher’s Theorem 23. [Hercher, Theorem 23 and Corollary 29](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf) · [Corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)

## 1. Fix the absolute reverse seam before screening the glide

For a fixed chronological word with $H$ steps, $J$ odds and affine offset $C$, a predecessor $z$ reaches $x$ along that word precisely on the lattice $2^H x=3^Jz+C$. If $z_0$ is the least nonnegative predecessor representative, the entire lattice is $(z,x)=(z_0+2^H n,x_0+3^J n)$ for a unique natural $n$. Oddness of the multiplier makes the affine equation enforce the parity word itself. Lean proves the bijection and instantiates both rows for the fully mechanical suffix.

| Absolute reverse rank | Actual steps | $z_0$ | $x_0$ |
|---:|---:|---:|---:|
| 64 | 102 | 4103251596383790225516620909049 | 2778618298795384501450487936323 |
| 74 | 118 | 16335989121552897997729537833007929 | 9967329064787666614978528545029785 |

On the original signature and cap $U=598175459583703669648434071$, the least fully mechanical endpoint already exceeds $U$. The compact experiment holds the rank-64 boundary and all ten earlier chronological gaps (inverse ranks 65–74) fixed, and lets 36 movable interior odds shift one slot. A balanced subset-sum search exhausts all $2^{36}$ masks. There are 104 distinct odd endpoints in $[F,U]$. Each has a safe incoming path and a 32-bit cylinder joined at $23,563,1907,18661$ before forward height selection. Of these, 101 pass step 32. Two tie for the latest first drop, step 252. The start $238195975646065900766710441$ reaches $1353072946922686233010$, and $385262999319743292392407315$ reaches $2188487611580887116455$. The program prints the mask, endpoint and exact crossing for all 104.

For longer glides we used Wave 7E’s enlarged near-resonant signature ($K$ has 1,106 bits, $S$ has 1,107, and its height cap has 2,141). Its last 74 mechanical gaps equal the originals. Inside the 74-odd lattice, select the least odd representative with $h$ prescribed initial ones by the Chinese remainder theorem. Compute both its 1,500- and 2,048-bit parity cylinders in quotient rings. Splice and clear the five denominator primes $5,23,563,1907,18661$ on each full word **before** screening the integer trajectories. The script bounds the summed right displacements to retain the honest start cap, checks at least 92 remaining circuits, and proves a rational lower bound above $F$ for these large joined words. Each integer replay stopped on its first crossing. [Enlarged signature construction](../../scripts/wave7_7e.py)

| Initial ones $h$ | Start bits | First step below $F$ | Exact value there |
|---:|---:|---:|---:|
| 64 | 180 | 684 | 1552454548835905355531 |
| 96 | 213 | 1,157 | 1336221821893937020447 |
| 128 | 244 | 1,196 | 1242381130096016752235 |
| 160 | 276 | 1,623 | 2157595004091357480079 |
| 192 | 308 | 1,822 | 2137453613086404013085 |
| 224 | 341 | **2,075** | **1753170749575835918366** |

Five of the six starts clear 1,000 steps, three clear 1,500, and one clears 2,048. The 341-bit start is `2753950267308602928261794759901037823977165357089333870039111603210139327697544093739732411574814507007`. Its 2,048-step prefix has 1,126 odd inputs, minimum $65595684689886319749319$, and endpoint $147590290552244219435969$. For the actual full joined word, $v_2((2^S-3^K)x-N)=2049$ and $v_3=75$. It matches 120 inverse steps in total. The join uses extra mask 1 and middle mask 56620890148752886. The finite valuations rule out exact closure of this word independently of the floor crossing.

## 2. Carry schedules with a high global minimum

**Every width from 257 through 4,700 is excluded** for the requested high-minimum sub-119 search, for both alternating and three-weight schedules. The descent calculation covers arbitrary block order and every positive repetition count with the same average weight. Its minima are the actual scaled $3n+d$ integer states over the entire cycle, including phases inside blocks.

For $R$ width-$s$ blocks averaging $k$ odd steps, multiplying the transition ratios at a global minimum $m$ gives $2^s m^k\le(3m+d)^k$. The determinant-one neighbors $1054/665<\log_2 3<3647/2301$ have numerator sum 4701. Hence every contracting $s/k$ with $s<4701$ satisfies $s/k\ge3647/2301$. The exact test $(3\cdot860564+1)^{2301}<2^{3647}\cdot860564^{2301}$ forces **$m<860564d$**. The test reverses at 860563. For $d=1$ this cuts the entire region before integer replay. Lean proves the uniform cap with arbitrary $R$.

For the prescribed carry recurrence, $d\mid 2^{as}-3^{ak}$ is necessary at arity $a$. At $m=250001$, **929** $(s,k,d)$ triples survive this divisibility and the minimum inequality for $a=2$, and **911** for $a=3$. Since $(3+115/250001)^{3000}<2\cdot3^{3000}$, only the smallest contracting width per $k$ can pass in this range. Reduced eligible $d$ are odd and coprime to three. Lean also checks one row admitted at both arities, $(s,k,d)=(1368,863,107)$. Its exact minimum cap is 250355. Each of the 355 integers from 250001 to 250355 has a smaller iterate within 73 steps.

The Python exclusion deliberately scans a larger interval than the eligible signatures require. Across all $1<d<119$ coprime to six it covers **976,292,960 odd minima** $250001\le m<860564d$, including nonreduced starts. At a parity prefix of length $j$, the endpoint is $(a m+c d)/2^j$. A whole residue class descends as soon as $(2^j-a)250001>115c$. The parity classes are generated for $m/d$ modulo $2^{22}$ and converted back by multiplication by the odd $d$. Of the depth-22 classes, 93,222 still require individual testing. Exact eight-step maps handle the remaining 43,397,818 starts. Every one has a witnessed state below its proposed minimum by step **406**. Such a descent excludes that minimum under every cut, so no rotation or number of distinct carry digits can escape this test. These generalized maps use their own proposed-minimum threshold; the Bařina pruning criterion applies specifically to $d=1$.

An attainable small three-weight control uses $d=2077469$, $s=7$, $k=3$, weights $(2,3,4)$ twice, and primitive period 42. At aligned $x=1701088$ the two superblock digits are $5895392,1661722$ and the carries are $(0,2,0)$. Both the first-edge equality and the nonzero intermediate carry are checked. At width 257 the program also replays a positive 771-step control with weights $(161,162,163)$, a 770-bit reduced denominator and a 778-bit global minimum. A second width-257 control returns at 2,313 with three distinct digits and a 2,313-bit denominator. This second example fails the prescribed first-edge divisor test, providing a check that rational closure alone cannot admit a carry record.

## 3. Signed numerical cancellation at fixed and extended periods

Set $s=18340740190704$, $k=11571718688839$, $A=2^s$, $B=3^k$, $D_t=A^t-B^t$, and $G_t=D_t/D_1$. Delaying mechanical odd rank $a$ one available slot adds $u_a=3^{k-1-a}2^{\lfloor as/k\rfloor}$ to its block digit. To realize a negative sign, keep that rank delayed in every block except those in which its clock fires. All chosen ranks have room, and their on/off patterns can be read at disjoint positions. The constant baseline includes the normally delayed ranks.

For a clock $t$ firing at block zero modulo $t$, write $V=\sum_{\rm on}u_a-\sum_{\rm off}u_a$. Its contribution to the rational origin is $VB^{t-1}/D_t$. Removing the common powers of two and three from $|V|$ preserves its gcd with every $D_t$. Evaluating the homogeneous cyclotomic modulo this small normalized amplitude computes the **entire** gcd. It suffices to evaluate $\Phi_n(A/B)$ modulo the amplitude because $B$ is invertible there. The division defining the polynomial is performed over the integers before specialization.

| Clock | Ranks on | Ranks off | Normalized amplitude bits | $\gcd(V,G_p)$ |
|---:|---|---|---:|---:|
| 1009 | 13, 47, 54 | 10, 30, 63 | 83 | 22,993,093 |
| 1013 | 3 | 292 | 454 | 2,027 |
| 1019 | 5 | 916 | 1,441 | 2,039 |

At the original 57,307,690,817,971,003,724,976-step period these remove a factor of **95,031,672,002,929** from the product of the three prime-clock denominator contributions. The remaining uncertainty in $D_1$ is larger than this 46–47-bit gain, so the full-denominator interval alone cannot resolve that gain. There is a uniform obstruction for any number of signed, one-slot rank edits at one firing phase per prime. Since $3^k<2^s$, $u_a\le A$, so $0<|V|\le kA$ for an active channel. A nonempty signed sum on distinct ranks has a unique term with the lowest two-adic valuation. At the isolated core, the other denominator factors are units and all other terms of the common numerator vanish. This gives $d\ge\prod_p G_p/\gcd(G_p,V_p)$. Using $G_p\ge A^{p-1}$ yields **at most 99.999902867930%** cancellation at the original period in this family. For multiple firing offsets, rotate each prime channel's signed support into a shortest cyclic interval of $L_p$ blocks. Up to factors coprime to $G_p$, the amplitude is then a sum of $L_p$ homogeneous terms of degree $L_p-1$, bounded by $L_pkA^{L_p}$. Its least changed absolute position still has a unique two-adic valuation, so the amplitude is nonzero. Using $L_p\le p$ in the small prefactor, the original period requires **$\sum L_p\ge1476$** to exceed 99.99995% and **$\sum L_p\ge2726$** to exceed 99.99999%. Widely separated offsets can satisfy this span condition with few pulses. Sufficiency remains open.

To extend the period, keep all three signed prime clocks and change the marker at rank 8 from 3 to $315=5\cdot7\cdot9$. Its period multiplies the old primitive period by 105. With $r=315\cdot1009\cdot1013\cdot1019$, any repetition first shifts whole blocks because $\gcd(s,k)=1$, and the independent markers then force a shift divisible by $r$. Unit displacements satisfy the Wave 6E all-rotation bound with $(2^{77}+1)3072\le k2^{46}$. All even phases before each odd phase are larger. The chronological numerator recurrence is $2^{g_i}N_{i+1}=3N_i+D_r$. Since $D_r$ is coprime to six, the numerator’s gcd with $D_r$ stays constant under both shortcut branches. Dividing by that odd gcd preserves parity and every return time. [All-rotation inequality](../../Collatz/Wave6/CycleForcingPrefixTwists.lean)

Write $H=95031672002929$. For the pairwise coprime clock lengths $t$, $\gcd(D_t,D_{t'})=D_1$ and $\gcd(G_t,D_1)=\gcd(t,D_1)=1$, as checked modulo the clock lengths. Thus $\prod_tG_t/H\mid d\mid D_1\prod_tG_t/H$. A concrete obstruction is $38723\mid d$. Modulo this prime, $A=35694$ and $B=28021$ are distinct with equal 1,019th powers, and 38,723 is coprime to the removed factor 2,039. For a genuinely mixed experiment retain the same marker and instead use clocks $t=hp$ for $(p,h)=(1009,5),(1013,9),(1019,7)$. Here $F_i=D_{hp}/D_h$ is coprime to $D_{315}$ and to the other channels since $p\nmid D_h$. The equal-sum search on disjoint triples finds these simultaneous specializations. Each row removes the displayed factors from both the prime and mixed components.

| $p,h$ | Ranks on | Ranks off | $\gcd(V,\Phi_p)$ | $\gcd(V,\Phi_{hp})$ | $\gcd(V,F_i)$ |
|---|---|---|---:|---:|---:|
| 1009, 5 | 3, 129, 157 | 80, 196, 266 | 22,993,093 | 10,091 | 232,023,301,463 |
| 1013, 9 | 23, 39, 41 | 5, 76, 102 | 2,027 | 36,469 | 73,922,663 |
| 1019, 7 | 25, 44, 75 | 6, 66, 88 | 2,039 | 85,597 | 174,532,283 |

The mixed word has the same primitive period and height proof. If $Q=\prod_i F_i/\gcd(F_i,V_i)$ then $Q\mid d\mid D_{315}Q$, because each $D_h$ divides $D_{315}$. For every row below the denominator is the reduced denominator of the rational start, and the percentage is $100(1-\log_2(d)/\log_2(D_r))$. The calculation uses $A^{t-1}\le G_t\le tA^{t-1}$, its version with $A^h,B^h$, and $A^{r-1}\le D_r<A^r$. Integer rounding is outward at both ends.

| Marker and prime channels | Lower and upper bounds on $\log_2 d$ | Cancellation interval |
|---|---|---|
| 3, signed $p$ | 55,755,850,179,740,113 to 55,774,190,919,930,850 | 99.999902675905%–99.999902707910% |
| 315, signed $p$ | 61,478,161,119,239,761 to 61,496,501,859,430,505 | **99.999998978006%–99.999998978312%** |
| 315, signed $hp$ | 390,180,906,817,036,804 to 395,958,239,977,108,595 | 99.999993419677%–99.999993515690% |

Increasing the marker from 3 to 315 raises the percentage and also increases the absolute reduced-denominator bit bound. The mixed clocks cost still more bits at that same extended period.

A direct signed $3n+d$ control independently reconstructs its origin from the component fractions and matches the prescribed parity at every step through its first return at 33,495, with a 668-bit reduced denominator.

## Verification and Wave 10

Run from the repository root.

```sh
python3 -B scripts/wave9_9e.py
lake env lean Collatz/Wave9/CycleForcingSevenNines.lean
```

Both commands exited 0. The single-file Lean 4.36.0 / Mathlib 4.36.0 check produced zero warnings and all 18 end-of-file axiom reports. Their union is exactly `{propext, Classical.choice, Quot.sound}`. A source scan found zero proof placeholders, custom axiom declarations or native decision shortcuts. The frozen statement retained SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. The audit outcome for the encoded statements is `LEAN_CHECKED_EXACT_STATEMENT`.

The integer lattice equivalences, recorded floor crossings, general minimum cap, selected eligible-row exclusion, three-weight carry control, single-phase amplitude bound, and prime-clock modular collisions have Lean certificates. For the 315-marker prime-clock record, Lean expresses the orbit as natural numerators at the fixed odd denominator $D_r$. Its all-time bound and minimal period apply to this actual shortcut iteration. The Lean denominator theorem is $d^{10^9}<D_r^{11}$, giving **strictly more than 99.9999989%** cancellation. The sharper two-sided percentages, exhaustive carry sweep, full-word prime joins, valuation counts and the mixed-clock experiment use exact Python arithmetic and the divisibility arguments above. The program computes the astronomical orbit symbolically. Small calibration orbits and all surviving integer starts are replayed step by step.

1. **Absolute locking.** Expand the compact 36-choice suffix family while retaining the original cap. Use a longer modular forward cylinder before the four-prime join only on exact cap admissions. Step 252 is the compact benchmark, and step 2,075 is the enlarged-signature benchmark.
2. **Carries.** Start the next width search at 4,701. For $1<d<119$, the descent enumeration already excludes every $250000<m<860564d$ independently of width. At the contracting next mediant $4701/2966$, the only eligible sub-119 divisors above one are $17$ for arity two and $7,17$ for arity three. Both pass the new denominator-specific minimum screen $m=860564d$.
3. **Fixed-period cancellation.** Distribute signed amplitudes at widely separated offsets on the three original prime clocks. To target 99.99999%, require a summed cyclic support span of at least 2,726 blocks while retaining an independently recoverable mark for each prime. Compare absolute denominator bits as well as cancellation percentage.
