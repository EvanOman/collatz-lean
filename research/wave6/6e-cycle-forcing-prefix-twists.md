# Wave 6E · Early-prefix forcing and high-floor block twists

**No positive integer counterexample was found.** At the Wave 5E signature, 26 mutated 121-bit prefixes pass both the start window and all 121 forward floor checks. All 26 admit suffixes forcing the four-prime product 460,809,938,123. The last 91 unchanged parity bits nevertheless force the returning start above the height cap. Separately, a primitive three-period rational orbit stays above $2^{77}$ and cancels **99.9997082%–99.9997084%** of the determinant's logarithmic size. Its reduced denominator still has more than $10^{17}$ bits. [Lean declarations](../../Collatz/Wave6/CycleForcingPrefixTwists.lean) · [Exact search and certificates](../../scripts/wave6_6e.py) · [Wave 5E baseline](../wave5/5e-cycle-forcing-algebraic.md)

## Height and clock conventions

Let $F=2^{71}=2,361,183,241,434,822,606,848$. A positive nontrivial integer cycle cannot enter the verified range $[1,F)$. One odd shortcut update accounts for two ordinary steps, so $K$ odd inputs in $S$ shortcut steps give $S+K$ steps of the frozen map. Multiplying the odd-update factors gives $0<S/K-\log_2 3<\log_2(1+1/(3F))$. The additional $K\ge 1.375\cdot10^{11}$ bound uses Hercher's Corollary 29 with $3\cdot2^{69}<F$. His local-minimum count gives $m\ge92$. The elementary product strip alone admits $K=72,057,431,991$ with $S=114,208,327,604$, as the script checks with strict rational log bounds. The Lean pruning theorem takes the verified range as a hypothesis. [Frozen statement](../../Collatz/Statement.lean) · [Bařina's verification](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Hercher](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) · [Corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)

For chronological odd positions $e_0,\dots,e_{K-1}$ write $D=2^S-3^K$ and $N=\sum_i2^{e_i}3^{K-1-i}$. A contracting word gives the positive rational start $N/D$. Rotation gives each rational phase with the same raw odd denominator. At integers the disproof gate requires the whole exact orbit to stay above the floor and return. All small-height runs below are algebraic block-twist diagnostics or integer controls for $3n+d$. In the existing theorem `ghostCycle_of_word`, scaling by the positive determinant realizes all prescribed parities and returns the numerator to itself. [Wave 1 rational replay](../../Collatz/Wave1/AdversarialBarriers.lean)

## 1. Change the initial 121 bits before forcing the suffix

The four signatures have the same 77 baseline odd positions in their first 121 bits. Bit zero remains odd and edited positions stay strictly increasing. For a prefix with those edited positions its least dyadic start is
$$
 R= -\sum_{i=0}^{76}2^{e_i}3^{-i-1}\pmod{2^{121}},\qquad 0\le R<2^{121}.
$$
Every start in its parity class realizes that prefix. In all four experiments $U<2^{121}$, so there is at most one start per prefix in $[F,U]$. The replay checks the start and all 121 outputs, stopping at the first floor violation.

Three finite searches have different coverage.

- **Up to three changed ranks.** Exhaust every displacement in $[-3,1]$ of at most three of the 76 noninitial odd ranks, including moves into another changed rank's vacated position. There are 1, 88, 3,846 and 111,277 distinct valid words with exactly 0, 1, 2 and 3 changes. The minimum lift among the triples is 1,704,880,533,927,643,664,453,669,379,067. Even the smallest lift in each class exceeds the largest cap.
- **Independent unit moves.** An exact 18+18 interval join exhausts $2^{36}=68,719,476,736$ choices of the first 36 disjoint available right displacements. It includes the wrap modulo $2^{121}$.
- **Directed bounded-band mutations.** At each signature take the first 1,024 in-range lifts of a shorter unchanged prefix. Keep only full 121-bit traces with 77 odds and rank displacements in $[-6,1]$. The shorter lengths are 63, 69, 72 and 75 respectively. This is a sample of the wider band.

| $K$ | $S$ | $U$ | Unit-move hits | Directed hits | Distinct full-floor passes | First failing unchanged bit |
|---:|---:|---:|---:|---:|---:|---:|
| 137,528,045,312 | 217,976,794,617 | 102025111657705982067845 | 0 | 2 | 2 | 121–123 |
| 3,149,971,404,836 | 4,992,586,555,009 | 4966708546272993811007910 | 1 | 0 | 1 | 123 |
| 5,409,303,924,479 | 8,573,543,875,303 | 54698460952284373850910336 | 2 | 6 | 8 | 121–126 |
| 11,571,718,688,839 | 18,340,740,190,704 | 598175459583703669648434071 | 16 | 10 | 26 | 121–126 |

For $t=S\ln2-K\ln3$, rational enclosures $0<t_{\rm lo}<t<t_{\rm hi}<1$ come from 80 positive atanh terms and a geometric tail. From the initial origin every displacement is at most $+1$, so $U=\lfloor2K(1+t_{\rm lo})/(3t_{\rm lo})\rfloor$ is valid. For any rotated odd origin, keep just the untouched ranks among its $K$ terms. Each relative position exceeds $jS/K-2$, since the origin moved by at most one to the right. At most $77+56$ ranks changed. Thus every rational phase is at least $\lfloor (K-133)(1-t_{\rm hi})/(12t_{\rm hi})\rfloor$. The smallest such bound in the table is 12,753,138,944,857,078,479,268, above $F$. Along an even run the least state occurs at the next odd input.

### Whole-word modular forcing

All 78,498 primes through $10^6$ were checked by modular powering. The first and third signatures have no prime divisor of $D$ in that range. The second and fourth admit the following joins. The 14+14 join exhausts all $2^{28}$ later masks for its target. The four-tree uses four 14-bit leaves on a separate grid of 56 disjoint later moves. It requires the left pair to sum to zero modulo the largest prime and the right pair to the required complementary residue. Each prefix's first hit in each join is reconstructed from its changed odd ranks and rechecked modulo the full selected product.

| Signature | Determinant primes | Three-prime product | MITM masks / prefixes | Four-prime product | Tree masks / prefixes |
|---|---|---:|---:|---:|---:|
| Intermediate | 7, 191, 281, 28,591 | 375,697 | 703 / 1 | 10,741,552,927 | 209 / 1 |
| Wave 5E target | 23, 563, 1,907, 18,661 | 24,693,743 | 250 / 26 | 460,809,938,123 | 221 / 26 |

For example, at the main target $R=2403660112608852101192699$ has prefix minimum $1466582226763845606240575$. Its chronological parity mask, low bit first, is $2395244348125636002441270525421083355$. The 28-bit suffix mask 14382331 forces the original three primes. The 56-bit mask 48211648290011902 forces all four. The prefix ends at the odd value $4949715015327978921061943$ while bit 121 must be even. The script also evaluates $DR-N$ modulo $2^{250}$ and $3^{64}$ for each reconstructed representative. Neither grid changes the initial continuation or final 64 odd ranks, so the following endpoint tests cover every one of its masks.

### An obstruction at the returning endpoint

If a terminal word of length $b$ with $h$ odds takes $z$ to $x$, its offset $C$ gives $2^b x=3^h z+C$. This fixes $x\bmod 3^h$ regardless of the initial word. For the final $h$ odd ranks of the floor word the least residue is
$$
 L_h=\left[\sum_{j=0}^{h-1}3^j2^{-\lceil(j+1)S/K\rceil}\right]_{3^h}.
$$
The first $h$ with $L_h>U$ is respectively 49, 53, 55 and 57, fixing 78, 85, 88 and 91 terminal parity bits. At the main signature $L_{56}=165715053127409383955271334\le U$, whereas **$L_{57}=1212410319182130458382294376>U$**. This proves an exclusion for every capped candidate with that 91-bit ending, even if the entire preceding word changes. The same least residue exceeds the larger cap used in Attack 3. The 56-to-57 threshold is sharp for this terminal-residue test.

The 37 admissions across signatures have 32 distinct starts. Continuing each admissible integer $R$ under its own actual parities gives a first floor drop within 250 shortcut steps. The representative above first drops at step 182 to $1325895679774765462229$. Once the prefix and cap pin down $R$, changing even the last bit cannot make this integer periodic outside the trivial cycle.

## 2. Attainable excursions and simultaneous base cancellation

For blocks of length $s$ and weight $k$, put $A=2^s$, $B=3^k$, $q=A-B>0$ and $E_r=(A^r-B^r)/q$. For attainable offsets $C_i$, the concatenated numerator is $N=\sum_{i<r}A^iB^{r-1-i}C_i$. The exact centered carry equations are
$$
 N=E_rt\quad\Longleftrightarrow\quad c_0=c_r=0,\qquad A c_{i+1}=B c_i+C_i-t
$$
where the right side asserts the existence of integer carries. Full cancellation then requires $q\mid t$, with multiplicities intact even when $E_r$ and $q$ have a common prime. With $C_i=C+\delta_i$, the equivalent corrected-base condition is $q\mid C+t_\delta$.

**Integer calibration first.** The engine builds every attainable width-$s$ edge by its exact starting residue modulo $A$, joins three or five edges and independently replays every reported parity and the first return. The input supplies only $d,s,r$ and the boundary-start range 1 through 8,192. Individual block weights can differ in this calibration.

| $d$ in $3n+d$ | Block sizes | Primitive cycle minima recovered | $(S,K)$ |
|---:|---|---|---|
| 5 | $3\times9$ | 187, 347 | (27,17) |
| 13 | $3\times8$ | 131 | (24,15) |
| 29 | $5\times13$ | 3,811, 7,055 | (65,41) |

**Equal-slope algebraic diagnostics.** Anchor the least block-boundary value $y_0=t$ in units of $1/q$. Since $y_i=t+qc_i$ and $Ay_{i+1}=By_i+qC_i$, the next digit satisfies $C_i\equiv y_i\pmod A$ and is uniquely determined if attainable. At its least boundary a nonconstant primitive excursion has $c_1\ge1$, giving $t=C_0-Ac_1$. Also $t=N/E_r$ is a positive weighted average of the digits, so $t\ge\min C$. Together these bounds give the finite first-carry range $1\le c_1\le\lfloor(C_0-\min C)/A\rfloor$. A denominator-one start below the floor is discarded on sight. The output requires at least three distinct offsets and primitive chronological parity, and identifies cyclic block rotations. Different alignments of one shortcut orbit can still contribute different records. Dividing the common offset spacing by its prime factors shared with $E_r$ gives its largest unit divisor. The normalized width is checked against $A+B$.

- Across all 120 contracting $(s,k)$ with $4\le s\le20$ and $k\ge1$, 3,142,660 first-carry anchors gave **1,502 three-block, 38 four-block and 3 five-block** records. The search allowed up to 12 blocks. The 11-step, 6-odd slope from Wave 5E has no qualifying three-or-more-label excursion in this range.
- Requiring every block to begin odd and end even, a separate scan of all 40 contracting signatures with $21\le s\le23$ tested 2,847,493 anchors and gave 18 primitive three-block records. One has $(s,k)=(21,13)$ and offsets $(60775727,3723443,6078103)$. The common unit 4 gives normalized width 14,263,071. This example leaves the full base 502,829.
- A three-block example at $(s,k)=(16,8)$ has offsets $(488747,49604,23434)$ and carries $(0,7,1,0)$. It clears $E_3=4767995713$ and a further $\gcd(29995,58975)=35$ from the base, leaving denominator 1,685. The low-bit-first masks $(63649,12988,4982)$ form a primitive 48-bit word.
- The strongest simultaneous cancellation in these scans uses $(s,k,r)=(18,10,4)$. Its attainable offsets are $(634709,2148524,745654,195418)$ and its carries are $(0,1,7,3,0)$. Here $t=372565$, $E_4=23192145633376441$, and $\gcd(t,203095)=1345$. Thus $N/D=277/151$. The associated **integer control for $3n+151$** has minimum 41, 40 odds and primitive period 72. Its aligned starting numerators are 277, 428, 1334 and 730. The residual 151 is the smallest in the stated scans.

## 3. High-floor periodic defects

Each block has $(k,s)=(11571718688839,18340740190704)$. All variants share the 121-bit prefix read from
$R=178129629262943253195626535$. Its exact minimum over 122 integer states is $71332305761362956800323835$. At odd rank 130 the plain block opens a gap allowing displacement $-1\to+2$. The two other pulse types change ranks 137 and 143 by $0\to-1$ and $0\to+1$. The script gives every early displacement and checks ordering across the patches. The full displacement band is $[-7,2]$.

For $g=2$ or 3, use the first $g$ primes of $(1009,1013,1019)$, periods $h_j=gp_j$ and $r=g\prod p_j$. The $j$th pulse fires at block indices congruent to $j$ modulo $h_j$, starting with $j=0$. These labels are disjoint modulo $g$. Any repetition count of the full parity word divides $\gcd(rs,rk)=r$. Its period must therefore align to blocks. Each distinct pulse label then forces the block shift to be a multiple of its $h_j$, hence of their lcm $r$. The primitive shortcut period is $rs$.

**Height at every phase.** At a rotated odd origin, odd rank $i$ has relative exponent greater than $is/k-10$. Using this bound for all $rk$ terms and summing the geometric progression cancels $\exp(rt)-1$. The rational state exceeds $1/[3\cdot2^{10}(\exp(t/k)-1)]$, hence is at least **292077861124851540610012**, above $2^{77}$. This includes other phases by following any even run to its next odd input. At the chosen origin $e_i\le is/k+2$ gives $U=\lfloor4k/(3t_{\rm lo})\rfloor=1196350919167391910338616358$. The common dyadic lift passes $[F,U]$ and fails the next prescribed parity at offset 121.

**Two actual consecutive block starts bracket an integer.** With $m=B/A$, write the plain normalized affine map as $x\mapsto mx+c$ and the $j$th normalized offset change as $u_j$. Then
$$
 x_0=\frac{c}{1-m}+\sum_j\frac{u_j m^{h_j-1-j}}{1-m^{h_j}},\qquad x_1=mx_0+c+u_0.
$$
Euclidean word composition, power doubling and signed divisions use outward-rounded intervals in units of $2^{-384}$. Both endpoint floors are determined uniquely. In each row $x_0<I<x_1$, with $\lfloor x_0\rfloor=I-1$ and $\lfloor x_1\rfloor=I$. These adjacent block boundaries therefore bracket an integer above the floor.

| Defect periods | Primitive shortcut steps | $I$ between block starts | Bounds on $\log_2 d$ | Bounds on cancellation |
|---|---:|---:|---|---|
| 2,018 and 2,026 | 37,492,764,683,003,600,736 | 215746192280126753873044200 | 74096590370444160 to 74133271850825588 | 99.8022731%–99.8023710% |
| 3,027, 3,039 and 3,057 | 57,307,690,817,971,003,724,976 | 215746192280126746709816559 | 167157506098076256 to 167212528318648398 | 99.9997082%–99.9997084% |

**Why the actual reduced denominator $d$ is large.** Set $D_n=A^n-B^n$, $M=D_g$, $F_j=D_{h_j}/M$ and $L=M\prod_jF_j$. The geometric sums in $x_0$ show $d\mid L$. Since $A,B$ are coprime, the Euclidean algorithm on the exponents gives $\gcd(D_m,D_n)=D_{\gcd(m,n)}$, so the $F_j$ are pairwise coprime. In the numerator over $L$, reduction modulo $F_j$ kills the constant part and all pulses except $j$. The remaining term is its signed offset change times $A^jB^{h_j-1-j}\prod_{i\ne j}F_i$. The powers of 2 and 3 are units. Pulse zero has the extra factor 7 from its three-place displacement, and direct modular summation gives $F_0\equiv1\pmod7$ in both schedules. Thus $\prod_j F_j\mid d\mid L$.

Using $A^{h_j-g}\le F_j\le p_j A^{h_j-g}$ and $2^{rs-64}<D_r<2^{rs}$ gives the table's outward-rounded bounds for the actual ratio $\log_2\gcd(D_r,N)/\log_2D_r=1-\log_2d/\log_2D_r$. The lower bound on $D_r$ follows from $1-e^{-rt}\ge1-e^{-t}\ge t/(1+t)>2^{-64}$. No determinant, numerator, or reduced denominator of astronomical bit length was materialized.

For fixed $g=2$ or 3, increasing all the distinct defect primes makes the cancellation fraction tend to one. The log of the clearing denominator grows at most on the scale of $s\sum_j h_j$, whereas the log of the raw determinant grows on the scale of $sr$. The displacement band, admissible prefix and all-phase floor are uniform in these periods. The block-start integer brackets above were evaluated for the two displayed schedules.

## Proof audit and reproduction

The proof contract uses positive natural starts, ordinary `Collatz.iter` for an integer return, and the shortcut map for parity words. For a realized word, its affine equation gives the lift congruence. In the reverse direction divisibility constructs an integer endpoint and the existing parity replay theorem recovers every letter. A positive periodic raw start entering the verified floor reaches 1 and must itself be one of 1, 2 or 4. This argument also covers drops detected in shortcut time. The carry equivalence assumes coprime integer slopes and a nonzero odd-branch multiplier. It allows signed displacements and any finite block count. [Wave 5E affine and block machinery](../../Collatz/Wave5/CycleForcingAlgebraic.lean) · [Wave 6E declarations](../../Collatz/Wave6/CycleForcingPrefixTwists.lean)

| Claim | Verification and scope |
|---|---|
| Prefix admissibility and integer exclusion | Lean verifies the exact dyadic criterion, the two individual 121-bit witnesses, the main terminal obstruction and the first drop of each of the 32 distinct recorded starts. The finite search establishes that its 37 marked admissions give this list. Exclusion by a floor drop takes Bařina's verified range as an explicit premise. |
| Multi-prime hits and carries | Lean verifies the four-prime determinant congruence, the arbitrary-block carry equivalences and the four-block control witness. Python counts the constrained joins and verifies the selected numerator residues. Kernel first-return certificates also cover the named small control cycles. |
| High-floor compression | Lean certifies the contraction and its relative gap using 45 bounded squarings, the all-phase numerator floor and a symbolic reduced-denominator bound for the three-period block sum. For the concrete three-period schedule, `astronomical_grouped_identity` equates the block sum with the rotated numerator. For that same $N$, `astronomical_rotated_cancellation` proves $2^{77}D\le N$ and $(D/\gcd(D,N))^{1,000,000}<D^3$. The kernel also matches the first 77 scheduled odd positions to the admissible 121-bit prefix. The sharper two-sided percentages, the individual block-start intervals and the primitive-period argument use the exact arithmetic and derivations above. |

Run both checks from the repository root.

```sh
python3 -B scripts/wave6_6e.py
lake env lean Collatz/Wave6/CycleForcingPrefixTwists.lean
```

Both commands exited successfully. The Lean 4.36.0 / Mathlib 4.36.0 single-file check emitted zero warnings. All 30 public theorems have individually matched EOF axiom reports. Their union is `{propext, Classical.choice, Quot.sound}`. The file contains no proof placeholders, custom axioms or native decision procedures. The audit outcome for the encoded statements is `LEAN_CHECKED_EXACT_STATEMENT`.

## Wave 7 cycle-forcing priorities

1. **Mutate both ends at the main signature.** For each candidate lift, check its own orbit for an early floor drop before spending a join on it. Starting from a surviving $R$, construct admissible backward terminal words until 57 odd ranks are fixed. Keep a word only if $2^bR\equiv C\pmod{3^{57}}$, then extend the actual forward prefix through the first suffix move. Reuse the four-prime middle join only after both endpoint checks pass.
2. **Prescribe the base cancellation in the carry search.** For a factor $b\mid A-B$, require $t=C_0-Ac_1\equiv0\pmod b$ at the first edge. Reproduce the $(18,10)$ four-block record with $b=1345$, then target smaller residuals in the next contracting signatures and track primitive valley alignments separately. Use denominator-one records only at admissible heights.
3. **Change the factors of the pulse amplitudes.** With one smooth pulse per short period, every $F_j$ survives in the denominator. Try two attainable defects in the same short period whose *combined* contribution vanishes modulo a selected factor of $F_j$. Compare the reduction in actual denominator bits at fixed periods, retaining the all-phase floor and the two endpoint tests.
