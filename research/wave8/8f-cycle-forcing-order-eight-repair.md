# Wave 8F · Two physical pair offsets, outgoing locks and signed sphere decoding

The redesigned 200-circuit word retains Wave 7F’s degree-154 common factor. Both physical pair offsets survive in the order-eight component. Their difference reduces the component gcd test to a 26-bit modulus, giving **exactly 17**. Eight outgoing circuits at each anchor reach **76/76 incoming ternary digits on the original 169-circuit signature** with locally revised arcs, and **77/77** on a larger signature. Signed switches give bounded integers through **163 shortcut bits** in the tested search. An integer used for sphere decoding passes 154 bits and drops below the floor at ordinary tick 964.

The disproof test is a return of an odd positive integer to its start with every intervening ordinary state at least $2^{71}$. Each replay stops at the first strict crossing. The published floor and the associated lower bounds $m\ge92$ and $K\ge1.375\cdot10^{11}$ are external inputs to the interpretation. The frozen conjecture remains open. [Bařina](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Hercher and corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) · [Frozen statement](../../Collatz/Statement.lean) · [Wave 7F](../wave7/7f-cycle-forcing-modlocked-sphere.md)

## 1. The order-eight gcd is exactly 17

Write $k=2438425051595107335801557824$, $s=3864812267597295609689840565$, $a=3^k$, $b=2^s$, $A=a^2$, $B=b^2$, and $T=B^2+A^2$. A purely period-25 additive term repeated four times still vanishes at $B/A=i$. The construction puts a period-4 choice into **both physical offsets** and uses the period-25 change to couple the first rise to the first fall.

Let $I_j$ mark residues 1 and 2 modulo 4. Let $g_j$ mark residues 0, 1, 2, 3 and 19 modulo 25, and put $e_j=1-g_j$. Choose $t=k+q$ when $I_j=1$ and $t=k-q+d$ otherwise. The first rise/fall pair is $(r,f)=(t+g_j,1+g_j)$. The second is

$$
\big(2k-r,\ 2(s-k)+e_{j+1}-e_j-f\big).
$$

Thus $d$ shifts the length of the first circuit of the second type by redistributing rises within a fixed pair budget. The boundary change telescopes. The 200 maximal circuits have total rise $200k$, total shortcut length $200s$, positive falls, and least circuit period 200. In particular the new block has the same near-resonant determinant as Wave 7F.

For a pair with first rise $r$, second rise $h$ and intervening fall $f$, write

$$
P(r,h,f)=3^h(3^r-2^r)+2^{r+f}(3^h-2^h).
$$

The physical identity $P(t+1,h,2)=2P(t,h+1,1)-3^{t+h+1}$ makes the period-25 correction independent of the type. Put $P_t=P(t,2k-t,1)=A+2^t3^{2k-t}-2^{2k+1}$, $U=P_{k+q}$, $V=P_{k-q+d}$. Scaling the even valley by $2^{e_j}$ gives

$$
B Y_{j+1}=A Y_j+2[I_jU+(1-I_j)V]-A g_j.
$$

Here $e_0=0$, so the normalized starting cut is the physical valley. Let $F_{154}$, $\Phi_{25}$, and $N'_7(A,B,u,v)$ be the common factor, homogeneous cyclotomic polynomial and quotient numerator in Wave 7F. Decomposing the weights into $1+I_j$, $1+g_j$, and a constant gives the identities

$$
\begin{aligned}
D&=F_{154}(B-A)T\Phi_{25},\\
N&=F_{154}N',\\
N'&=N'_7(A,B,2(U-V),-A)+(4V-2U+A)T\Phi_{25},\\
N'&\equiv (2A^{21}B)U-(2A^{21}B)V\pmod T .
\end{aligned}
$$

The two coefficients are units modulo the odd integer $T$. If the two first-rise parameters have distance $n>0$, their offset difference, up to sign, is $2^{t_{\min}}3^{2k-t_{\max}}(3^n-2^n)$. Therefore

$$
\gcd(T,N')=\gcd(T,3^n-2^n).
$$

For distinct types with admissible positive rises, $n<2k$, so $0<3^n-2^n<A<T$. Coincident types remove the period-4 choice. The size obstruction therefore applies throughout this two-type construction. At fixed separation $n=16$, scan $q=16,17,\ldots$ with $d=2q-16$ for cancellation at 329009. The first solution is $q=164717,d=329418$, hence $t_{\min}=k+164701$. Now $3^{16}-2^{16}=42981185$ and $T\bmod42981185=35072717$. The Bézout combination $873861\cdot35072717-713072\cdot42981185=17$ and the two divisibilities by 17 settle the **whole** component. The reduced denominator is a multiple of $T/17$.

| Old residual prime $p$ | $N'\bmod p^2$ | $D'\bmod p^2$ | Cancels at $p$ |
|---:|---:|---:|:---:|
| 17 | 68 | 187 | yes |
| 151 | 13741 | 5587 | yes |
| 11551 | 72064019 | 123572598 | no |
| 12251 | 85537578 | 128770261 | no |
| 329009 | 68757945865 | 15384131831 | yes |

For the valley floor, rotate to any odd input. The first summand of its chronological numerator is $3^{200k-1}$. With $L=200(s\log2-k\log3)>0$, its rational height is at least $1/[3(e^L-1)]$. Directed rational logarithm bounds and $e^L-1\le u/(1-u)$ for $L\le u<1$ give a strict lower bound of **8827789022381274548854228** at every valley. Every state between consecutive valleys is at least their minimum. Two small materializations independently check the polynomial and chronological quotients, and the prime-square rows use the actual giant exponents.

## 2. Two cuts

The original arcs have $84+85$ or $100+100$ circuits. For a complete outgoing word of $t$ shortcut steps with offset $c$ and odd multiplier $a$, ending at the next *odd* valley fixes the starting residue to $(2^t-c)a^{-1}\pmod{2^{t+1}}$. Impose this at both anchors using 6, 7 or 8 actual circuits. For each pair of last-fall phases modulo 60, solve both complete transfer equations modulo 385. At the arrival, $2^H z+1\equiv0\pmod9$ supplies the shared ternary phase. Lift inside the permitted last-fall budget. Counting a branch means counting a distinct $(H_A,H_B\bmod60,x,y\bmod385)$ quadruple that admits both lifts in the tested height box.

On the original arcs the census spans $2^{71}\le y<C$ with $C=5296673413428764729312537490$. The lower endpoint at $x$ in the executable search is $2y$. Every allowable continuation class at $y$ already has a representative with $2y\le x<3y$, so extending the box to $y<x<3y$ gives the same branch count.

| Circuits | Outgoing circuits per anchor | Outgoing bits at $x,y$ | $y$ lifts at depth $\ge72$ | Joint branches at depth $\ge72$ |
|---:|---:|---:|---:|---:|
| 169 | 6 | 34, 65 | 11 | 66 |
| 169 | 7 | 44, 75 | 0 | 0 |
| 169 | 8 | 54, 85 | 0 | 0 |
| 200 | 6 | 35, 73 | 0 | 0 |
| 200 | 7 | 45, 83 | 0 | 0 |
| 200 | 8 | 55, 93 | 0 | 0 |

In the nonempty cell, eight $y$ lifts have exact depth 72, two have depth 73, and one has depth 74. Each admits six phase continuations. Taking the first feasible pair in each of the 66 branches, the $x$ anchors cross the floor at ordinary ticks 141–544 and the $y$ anchors at ticks 310–577. The depth-74 $y$ also has a depth-74 $x$, establishing the exact maximum of the minimum of the two depths on these original arcs. The witness is $x=8723620828374765000947513855$, $y=4361807180014921177812491519$, $H_A=92113393839881473105812177824$, $H_B=119849895098472397631433255660$. Its first floor crossings are tick 250 at 1447131171784941773948 and tick 329 at 1587803245282959728078 respectively.

For the large CRT progressions, write $H=H_0+60z$ and use the discrete logarithm in $1+9\mathbb Z_3$ to find $z\bmod3^{d-2}$. Partition the progression into 81 interleaved lanes. A lane increment has 3-adic valuation at least six. In the logarithmic series the coefficient of degree $j$ then has valuation at least $6j-v_3(j)-2$ after division by $\log(2^{60})$. Terms from $\lceil d/5\rceil$ on vanish modulo $3^{d-2}$. The remaining polynomial is advanced by forward differences using Python integers, and every reported exponent is checked independently by modular exponentiation. Small exhaustive comparisons cover both endpoints of the fall budget, the scalar-to-packed threshold and the final partial lane.

**Same signature, movable interior falls.** For an even circuit index $i\ge10$ on an arc, take one fall step from $i$ and add it to $i-1$. Only summand $i$ of the chronological offset doubles. Its increment is

$$
2^{S_{<i}}(3^{r_i}-2^{r_i})3^{K_{>i}}\pmod{385}.
$$

The toggles are disjoint, preserve the signature, and leave the first eight circuits and both terminal falls alone. Before lifting the terminal exponents, a subset-sum table certifies that every one of the 385 additive defects is repairable. Scanning even indices from 10, full coverage first occurs at indices 34 and 32 on the two 169-circuit arcs, and at 40 and 40 on the 200-circuit arcs. Each lookup stores an actual subset.

On the 169-circuit signature, imposing six outgoing circuits at **both** anchors now yields $x=4626085667899277789457136127$, $y=2313042829259390849035590911$. Both arrivals have **exact depth 76**, with $H_A=114508399515090426250130418054$ and $H_B=89506909883436945550723255494$. Both exponents are 54 modulo 60 and $(x,y)\equiv(87,351)\pmod{385}$. The two offset additions are 304 and 375. Their switch indices, counted from zero within each arc, are $(12,14,24,26)$ and $(14,18,20,22,24,28,30)$. Recomputing both full transfers on the modified arrays gives closure. The first ordinary floor crossings from $x$ and $y$ are respectively tick 251 at 2302215870589994729582 and tick 364 at 1920355146962209256032.

**Eight circuits on that same signature.** Read circuits seven and eight from these two bounded starts. They are $(2,2),(1,2)$ at $x$ and $(1,3),(1,1)$ at $y$. Fix those circuits and compensate in circuit nine, whose rise becomes 21 on the first arc and 22 on the second. The combined rise and fall totals of circuits seven through nine stay fixed. This is an adaptive choice of outgoing words. With the new words fixed **before the rerun**, the two outgoing constraints have 41 and 71 bits. Regenerating the two mod-385 coverage tables and lifting reproduces the same 76/76 anchors and first crossings. The required offset additions are now 357 and 199, realized by indices $(10,12,14,16,20,22)$ and $(10,14,16,18,20,24,26)$.

**Larger signature.** To give the last falls more room, replace the base pair by

$$
(k',s')=(960323097266207036440783078900790949,\;
1522076097743333607781100045449522888).
$$

Keep the first eight circuits at both anchors and redistribute each half's remaining rises with the inherited ratio $5/2$. At $m=200$ the return arc also moves one fall step from circuit eleven to circuit ten. Both changes occur after the protected prefix. Each half of $n$ circuits has rise $nk'$ and shortcut length $ns'\pm1$. The new directed cut cap is 10669341314742921849732136245016923333. Both exhibited pairs lie inside the *original* search box, with $y<5296673413428764729312537490$ and $2y\le x<3y$. Every fall is positive, and the script checks $7\sum r\ge12\sum f$ at the entrance to every circuit within its arc.

| Circuits | Anchor | Bounded integer | Incoming last fall | Exact ternary digits | First ordinary crossing | State |
|---:|:---:|---:|---:|---:|---:|---:|
| 169 | $x$ | 6048267429846337391394667007 | 34635474575718581372314753662132724446 | 77 | 337 | 1857697487402475597499 |
| 169 | $y$ | 3024133712090385789528366335 | 40342452728191714688115404983838557800 | 77 | 509 | 2122851031417216439939 |
| 200 | $x$ | 3520015031793667009748040703 | 45913258092277593301181447730424988913 | 76 | 280 | 1183779379221038887108 |
| 200 | $y$ | 1760007508415954226417188351 | 43286956699318147481193808252084935434 | 76 | 472 | 2166832716683262094879 |

In each row the next ternary digit fails. The checked outgoing word includes the odd valley immediately following its eighth circuit. The two modular transfers constrain the whole arcs, while the finite outgoing and incoming tests constrain their ends.

## 3. Signed height projection and affine spheres

With $K=60k,S=60s,p_j=\lfloor js/k\rfloor$, move an odd input by $\delta_j\in\{-1,0,1\}$ into an eligible adjacent site, preserving strict rank order. At most 44 odd ranks move. For either sign, its change to the dyadic prefix representative at precision $d$ is

$$
-(2^{p_j+\delta_j}-2^{p_j})3^{-j-1}\pmod {2^d}.
$$

In particular a left move contributes $+2^{p_j-1}3^{-j-1}$. There is no spacing condition between successive edited odd ranks. The realized list of odd positions must be strictly increasing.

Set $L=S\log2-K\log3$, $\lambda=\log(2)/k$ and $G_0=K/(2\log2)$. At cut zero the rational height of the full word is

$$
X=\frac{\sum_{j<K}e^{jL/K}e^{-\lambda(js\bmod k)}2^{\delta_j}}{3(e^L-1)}.
$$

Each of the 60 blocks visits every residue modulo $k$. One block has geometric sum $1/[2(1-e^{-\lambda})]$, between $1/(2\lambda)$ and $1/(2\lambda)+1/2$. A left move removes at most half a unit of untilted weight, and a right move adds at most one. For $0<\ell\le L\le u<1$ and budget $h$, the resulting two-sided enclosure is

$$
\frac{(G_0-h/2)(1-u)}{3u}\le X\le\frac{G_0+30+h}{3\ell(1-u)}.
$$

The executable obtains directed bounds for both logarithms using 200 rational terms of the atanh series and a geometric remainder. Rounding both endpoints down gives the following necessary, slightly enlarged integer interval at $h=44$.

```text
3105531192521262986938876367792943026032072394566930231
3105531192521262986938876440975910103507601931926457126
```

Its width is 73182967077475529537359526895. At each tested precision from 123 upward, an accepted residue has exactly one lift in this interval. Enforcing the next actual parity digit on that integer makes it possible to test later projections without enumerating all later masks.

All 79 eligible internal right moves are available, including the 22 omitted by the old spacing rule. The join first enumerates all 45 right switches through bit 123. The last two baseline odd sites at this cut are 122 and 123. No eligible edge straddles the cut. After the cut the second search allows either sign at every eligible rank through position 214. Left shifts of ranks below 78 are outside this enumeration. Counts below are distinct bounded integers satisfying the indicated number of initial parity bits, with at most 44 edits.

Across the entire 215-bit prefix there are 79 right and 78 left edges within the endpoints. Counting all disjoint swaps up to budget 44 gives **175109583702744151233175799629647023** distinct words before height filtering. For an eligible edge the matching polynomial satisfies $P_i=P_{i-1}+zP_{i-2}$, truncated above degree 44. An ineligible edge contributes only $P_{i-1}$. The ranked odd positions uniquely determine their chosen displacements. The following height counts use the restricted left-shift schedule described above.

| Bits checked | Right only | Right through bit 123, then either sign |
|---:|---:|---:|
| 123 | 241772 | 241772 |
| 135 | 1920 | 8518 |
| 150 | 4 | 101 |
| 151 | 4 | 83 |
| 215 | 0 | 0 |

The right-only branch reaches 152 bits. The mixed branch reaches 163 for $x=3105531192521262986938876406566349854642267375293013099$. Rank 102 has already moved to position 162. Rank 103 must be odd at position 163, and the actual bit there is even. This integer first crosses the floor at ordinary tick 907, reaching 1344358033266568703224.

**Affine decoding after the parity check.** For each of the 83 integers through bit 151, fix its prefix signs and complete a blind chart at each dimension 40 and 44 with eligible disjoint switches. The modulus at norm 41 is $M=128066994346319291041$ and the norm-45 modulus is $155251M$. The repeated mechanical baseline has zero offset modulo both. A move $(j,e)$ changes the full chronological numerator by

$$
(2^{p_j+e}-2^{p_j})3^{60k-1-j}.
$$

Each fixed sign consumes one unit of squared radius. The integer Fincke–Pohst search exhausts the remaining affine section, and a separate binary subset join checks every suffix result.

For a targeted chart take $x=3105531192521262986938876377753816871997690142942290299$ after checking 154 bits. The early right ranks are 5, 6, 10, 15, 23, 25, 30, 46, 47, 49, 54, 63, 64, 71, 75, 83, 88, 90 and 92. Rank 96 moves left. For each early $(j,e)$ choose a remote $(j',-e)$ with $j'\equiv j$ and $p_{j'}\equiv p_j+e$ modulo 7950307167000, the least common multiple of $p-1$ over the seven primes. A Euclidean floor sum counts eligible Beatty positions in an interval and permits a binary search for the first such index. The signed weights cancel pairwise. This choice supplies a known modular completion. Enumeration leaves every remote sign free.

| Squared norm | Fixed signs | Free signs | Complete mask | FP nodes | LLL swaps |
|---:|---:|---:|---:|---:|---:|
| 41 | 20 | 20 | $2^{40}-1$ | 20 | 370 |
| 45 | 20 | 24 | $2^{40}-1$ | 24 | 528 |

Each chart has one modular leaf. Both encode the same 40 displacements of the mechanical word. Its least period is 60 base blocks. The last four coordinates of the larger chart stay inactive. At this integer, shortcut bit 154 is the first mismatch with the chart. Ordinary tick 964 gives the first state below the floor, **1227814342645468349300**. The charts describe full modular words with 154 verified outgoing parity digits. The 215-bit projection on the measured family is empty.

The selected integer also lies inside Wave 7F's narrower right-only height interval. Its right moves include eight ranks the old schedule omitted, namely 6, 23, 30, 47, 64, 71, 83 and 88. It needs its first left shift at parity index 151. Thus the old 135-bit exclusion is broken even at its original height bounds.

The 83 blind charts at each norm had zero leaves. They visited 83 FP nodes in total at each norm, with 658 and 1573 LLL swaps respectively. All 101 integers passing 150 bits crossed the floor. The earliest crossing was at tick 759 from 3105531192521262986938876402206938039994923714037552635, giving 2119986195904098899599. The latest was at tick 1382 from 3105531192521262986938876368512878137154957056827237995, giving 2084956876727254586549.

## Verification

Run from the repository root with assertions enabled. The Python entry point accepts any subset of the three component names.

~~~sh
python3 -B scripts/wave8_8f.py block cuts sphere
lake env lean Collatz/Wave8/CycleForcingOrderEightRepair.lean
~~~

| Claim | Evidence |
|---|---|
| The actual primitive 200-circuit chronology has the stated quotient, exact component gcd and strict $2^{82}$ floor at every valley | Lean proves the physical pair identity, composes all pairs into the chronological offset, checks the period, bounds each rotated rational cut, and proves that the common divisors of $T$ and $N'$ are precisely the divisors of 17. The larger decimal floor and prime-square table come from Python. |
| Two-cut witnesses | Lean checks the complete outgoing shortcut words at both anchors, the following odd valley, the complete mod-385 transfers, the exact ternary depths including failure at the next digit, and the first ordinary crossings. The original-slice maximum uses the Python census for its upper bound. The interior coverage counts and least cover endpoints also come from Python. |
| Dyadic prefix and geometric interval | Lean proves an equivalence between the signed inverse sum modulo $2^d$ and following the actual length-$d$ word, the coprime residue permutation, the individual mechanical weight identity, the geometric-series bounds, and the two-sided height inequality. Python evaluates the directed logarithm enclosures and the endpoints. |
| Sphere witnesses | Lean certifies the displayed integers' height-window membership, the 154/155 and 163/164 parity tests, both first floor crossings, and membership and squared norms of the two displayed lattice points. Exhaustiveness of the stated prefix charts and uniqueness in each enumerated affine section come from the Python searches. |
| Exact search arithmetic | Python integers and rational fractions carry the CRT, logarithm, polynomial and orbit calculations. LLL reconstructs its transformation and recomputes the Gram determinants. Fincke–Pohst checks projections with integer square roots and exact divisions. An independent meet-in-the-middle search matches its leaves. |

The prescribed Lean command exited zero with **zero warnings** on Lean and Mathlib v4.36.0. All 27 public theorems have individual EOF axiom queries. Their union is `propext`, `Classical.choice`, and `Quot.sound`. The target and its local imports passed the source scan for proof placeholders, custom axioms and native decision shortcuts. The proof-audit outcome for the encoded statements is **LEAN_CHECKED_EXACT_STATEMENT**. The finite census and enumeration results have the separate computational scope given in the table.

The block, original two-cut census and sphere reruns all exited zero. The eight-circuit refinement on the original signature was also rerun directly after freezing its two outgoing words. The frozen conjecture has Git blob `8493dbac3eb4e830238916b64699c6b6aa5cbc23`. A floor crossing excludes an integer cycle using Bařina’s finite verification as external evidence. Every integer advanced to full candidate replay was discarded at its first crossing. [Lean declarations](../../Collatz/Wave8/CycleForcingOrderEightRepair.lean) · [Exact searches](../../scripts/wave8_8f.py)

## Wave 9 cycle-forcing priorities

1. **Algebra.** Try three physical pair types. For offsets $C_0,\ldots,C_3$ at the four phases, impose $C_0-C_1+C_2-C_3=0$ to preserve the $(A+B)$ cancellation. Compute both components $C_0-C_2$ and $C_1-C_3$ at $B/A=i$ before choosing rises or searching primes. Seek independent contrasts so a common rise shift can change the order-eight divisibility test.
2. **Two cuts.** Keep eight circuits locked at both anchors and enumerate all depth-77 phase classes on the original signature with internal fall reallocations. Then add a ninth circuit at one anchor at a time. Count the surviving $y$ arrivals before searching $x$.
3. **Sphere.** Admit left shifts among the first 78 odd ranks in the 123-bit join, enforcing the two neighboring occupancy constraints at the split. Retain the 150-bit height and next-parity gates. Report how many bounded starts clear 164 and 215 bits before assigning remote partners, and compare blind to conditioned modular completions.
