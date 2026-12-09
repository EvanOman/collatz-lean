# Wave 5F · Exact lattice reduction and high-circuit gluing

**No positive integer counterexample was found.** An explicit primitive 200-circuit rational loop has every valley above $2^{82}$ and cancels at least $144s-2$ bits of a determinant of at most $200s$ bits. Modulus 11 proves it is fractional. Two heterogeneous high-floor families produce unique candidate integers above $2^{71}$. They survive 59 and 58 ternary digits respectively on the original words. An exhaustive redistribution of the two tail falls raises the best certified depths to 60 and 61 before the next digit eliminates them. At $(190537,301994)$, seven primitive words in one $2^{36}$-word family pass a 34-bit product test. All seven still have reduced denominators of 301,937 bits. [Frozen statement](../../Collatz/Statement.lean) · [Experiments](../../scripts/wave5_5f.py) · [Lean proofs](../../Collatz/Wave5/CycleForcingLatticeAndGluing.lean)

Hercher's published result excludes $m\le91$, with a 2026 corrigendum. Bařina's computation covers all positive integers below $2^{71}$, and the boundary itself reaches 1 by halving. A November 2026 manuscript claims $m\le168$ with supporting computations. Its claim is external to the verification here. The experiments include $m=169$ and $m=200$. [Hercher and corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) · [Bařina's paper](https://d-nb.info/1370796994/34) · [168-circuit manuscript](https://rstation.ai/problems/collatz/papers/247)

## Integer orbit criterion

On the shortcut clock the first halving is folded into each odd step. A word of length $S$ with odd input positions $0=p_0<\cdots<p_{K-1}<S$ takes $S+K$ ordinary steps. Write
$$
D=2^S-3^K,\qquad N=\sum_{j=0}^{K-1}3^{K-1-j}2^{p_j}.
$$
For $3n+d$ the affine constant is $dN$. In the $+1$ search an integer candidate must satisfy $D>0$, $D\mid N$, $x=N/D>1$ and $x$ odd. The raw replayer checks the actual branch, every intermediate $3x+1$, strict avoidance of 1, and the final return. The trivial $1,4,2,1$ is a rejection control.

Moving odd input $j$ one slot later adds exactly $3^{K-1-j}2^{p_j}$. Moving a whole intervening block $B$ one slot later adds $2^{|u|}N(B)3^{K(v)}$ for prefix $u$ and suffix $v$. In circuit coordinates, lengthening one fall and shortening the next delays the intermediate rise of length $r$. Its local numerator is $3^r-2^r$. Disjoint fixed-length, fixed-weight replacements make these increments additive. Two shifts of the same block can introduce a cross term. The Lean patch data enforce fixed counts and ordered positions by construction. For a word anchored at an odd bit, $D\mid N$ and $D<N$ are equivalent to a closed, strictly above-one raw orbit with that itinerary.

## Lattice and controls

The reducer stores prefix Gram determinants $d_0=1,d_1,\dots,d_n$ and scaled coefficients $L_{ij}=d_{j+1}\mu_{ij}$ with zero-based row indices. Size reduction rounds quotients of integers. The Lovász test at $i$ is $4(d_{i-1}d_{i+1}+L_{i,i-1}^2)\ge3d_i^2$. Every determinant division checks its remainder. The postcheck recomputes the Gram data from the output, checks all size and Lovász inequalities, and verifies $B'=UB$ with integral $U$ and equal nonzero squared covolumes. This certifies unimodularity. The implementation uses Python integers throughout. [De Weger, §3](https://ris.utwente.nl/ws/portalfiles/portal/6561317/Weger87solving.pdf)

For $\sum w_ix_i=T\pmod M$ use rows $(2e_i,0,Qw_i)$, $(-\mathbf1,1,-QT)$, and $(0,0,QM)$ with $Q=1+\lfloor\sqrt{t+1}\rfloor$. A binary solution gives $(2x-\mathbf1,1,0)$ with squared norm $t+1$. Decoding examines both signs and rechecks the original congruence. Integer projected-ball enumeration gives the two *independent* successive minima. Each displayed pair yields the exact length gap $\lambda_2/\lambda_1=\sqrt{\lambda_2^2/\lambda_1^2}$. Homogeneous vectors compete with the target. Classical low-density subset-sum results have distributional hypotheses. [Lagarias and Odlyzko](https://doi.org/10.1145/2455.2461)

Eight disjoint switches obscured each repeated control word. Every damaged base failed divisibility. LLL recovered the planted mask in all five rows, with full raw replay. Repetition increases the determinant while preserving the primitive period. The fifth fixture scales the $3n+13$ orbit by the odd integer $q=2^{255}+1$, giving a 263-bit start under $3n+13q$. The other four offsets retain their actual primitive starts.

| Offset | Start | Primitive raw period | Search $(K,S)$ | Determinant bits | $(\lambda_1^2,\lambda_2^2)$ |
|---:|---:|---:|---:|---:|---:|
| −1 | 17 | 18 | 168, 264 | 266 | 9, 3888 |
| 5 | 19 | 8 | 156, 260 | 260 | 9, 7001 |
| 13 | 211 | 13 | 160, 256 | 256 | 9, 498265 |
| 29 | 3811 | 106 | 164, 260 | 256 | 9, 3888 |
| $13q$ | $211q$ | 13 | 160, 256 | 256 | 9, 498265 |

For $d=-1$ the signed determinant and $dN$ are both negative. The $+1$ acceptance gate requires positive $D$.

| Planted modulus $M=2^b-27$ | $t$ | Recovered mask in coordinate order | $(\lambda_1^2,\lambda_2^2)$ |
|---:|---:|---|---:|
| $b=200$ | 10 | 0110111111 | 11, 342246037368 |
| $b=500$ | 10 | 1010111101 | 11, 7129082144657264102048045003 |
| $b=50000$ | 3 | 101 | 4, 85 |

The first two controls use pseudorandom weights. The 50,000-bit fixture has three structured weights and tests arithmetic range. The exact density throughout is $t/\log_2 M$ for the displayed defining integers. Millidensities below are $\lfloor1000t/\log_2 M\rfloor$, certified by comparing $M^j$ to $2^{1000t}$.

## Modular recovery and the entropy deficit

The dispersed parity base uses $p_j=\lfloor jS/K\rfloor$. Circuit bases distribute rises and falls by differences of floors and preserve the displayed circuit count under each edit. An exhaustive meet-in-the-middle pass retains every binary word at the selected modulus and checks the full gcd of each hit.

| $K$ | Coordinates | $t$ | $M$ | Millidensity | LLL / all hits | $(\lambda_1^2,\lambda_2^2)$ |
|---:|---|---:|---|---:|---:|---:|
| 58 | parity | 8 | $D$, 88 bits | 91 | 0 / 0 | 100, 25832 |
| 94 | parity | 8 | $D$, 143 bits | 56 | 0 / 0 | 580, 498340 |
| 94 | parity | 8 | $353617911534038093791$ | 117 | 0 / 0 | 580, 69385 |
| 94 | parity | 8 | $7^3$ | 949 | 0 / 0 | 12, 16 |
| 306 | 92 circuits | 8 | $D$, 476 bits | 16 | 0 / 0 | 14565509824420, 27759649357732 |
| 971 | 200 circuits | 6 | $D$, 1530 bits | 3 | 0 / 0 | 31127006788, 250142895362116 |
| 971 | 200 circuits | 6 | 167 | 812 | 2 / 2 | 7, 7 |
| 306 | parity | 8 | 929 | 811 | 0 / 0 | 17, 20 |
| 306 | parity | 12 | 929 | 1217 | 4 / 5 | 13, 13 |
| 306 | parity | 20 | 929 | 2028 | 2 / 1106 | 12, 12 |
| 15601 | 100 circuits | 26 | 1051459 | 1299 | 2 / 68 | 20, 24 |
| 15601 | 100 circuits | 26 | $25\cdot1051459$ | 1054 | 0 / 0 | 28, 28 |
| 47468 | 128 circuits | 18 | $7\cdot27239$ | 1026 | 0 / 1 | 19, 24 |
| 190537 | 169 circuits | 36 | $15661\cdot714517$ | 1078 | 0 / 6 | 32, 36 |
| 190537 | parity | 36 | $15661\cdot714517$ | 1078 | 0 / 6 | 32, 32 |

At $K=15601$, LLL found masks `0xde6e7b` and `0x2962367` modulo 1051459. Both have full gcd exactly 1051459. Modulo 5 the base numerator is 4, and only one weight is nonzero, also 4. Neither choice reaches residue zero despite $2^{26}>25\cdot1051459$. The product-lattice minimum 28 independently excludes a binary target of squared norm 27. The last three rows exhibit the opposite outcome, where congruences exist and basis-row decoding misses them.

For the two 36-switch lattices, distinct binary hits bound both minima by squared norm 37. Below 37 the residual must vanish and the marker must be even. Writing the vector as $(2y,2h,0)$ reduces the remaining search to $\sum y_i^2+h^2\le9$ and $\sum y_iw_i+h(\sum w_i-2T)\equiv0\pmod M$. The exact sparse enumeration covers signed coefficient patterns, including magnitudes 2 and 3. This certifies both reported gaps even though all six binary hits in each embedding were missed by LLL.

The 88-bit determinant at $(58,92)$ was also tested at its largest prime, 57082867, and its largest proper divisor. At $(94,149)$ the complete prime-certified factorization is $7^3\cdot30809\cdot1765553\cdot1009273943\cdot353617911534038093791$. The search tests the largest prime, largest proper divisor $D/7$, prime power, and $D$. At $(306,485)$ and $(971,1539)$ it also tests the largest proper divisors $D/929$ and $D/167$. Least prime factors are certified directly. Full prime factorizations of the giant determinants are unknown here.

**Giant-modulus tests.** A 200-circuit base begins with $(1100)^{199}$ and ends with one long rise and fall. Four marked odd inputs may move right. Cancelling the modular unit $2\cdot3^{K-8}$ gives weights $(729,1296,2304,4096)$. Their sum, 8425, is below each modulus. Thus $R=(-N_0/u)\bmod M$ must be the literal integer subset sum. The equivalent equality lattice was reduced with the large $R$ in its input, and all sixteen masks were checked. Every case had $(\lambda_1^2,\lambda_2^2)=(217,364)$ and $R>8425$. The interval alone excludes this local cube.

| $(K,S)$ | Least prime $p$ | Bits $(M,R)$ for $M=D/p$ | Bits $(M,R)$ for $M=D$ |
|---|---:|---:|---:|
| 15601, 24727 | 5 | 24709, 24709 | 24712, 24710 |
| 47468, 75235 | 7 | 75216, 75215 | 75219, 75218 |
| 190537, 301994 | 15661 | 301957, 301954 | 301971, 301970 |

For $W=\binom SK$, all labelled fixed-weight words before anchoring or taking rotations, the tilted binomial term gives $a^Kb^{S-K}W\le(a+b)^S$. At the limiting slope the exact enclosure is $0.9499555271<H_2(1/\log_2 3)<0.9499555272$. The script encloses $p=\log 2/\log 3$, bounds the logarithms at both rational endpoints, and uses monotonicity of $H_2$ above $1/2$. Lean proves $2^{1219}W<D$ at $(15601,24727)$. Direct integer computation sharpens the exponent to 1229.

| $(K,S)$ | $S-\operatorname{bitlength}(D)$ | $\lfloor S-\log_2 W\rfloor$ | $\lfloor\log_2(D/W)\rfloor$ |
|---|---:|---:|---:|
| 58, 92 | 4 | 8 | 3 |
| 94, 149 | 6 | 11 | 4 |
| 306, 485 | 9 | 29 | 19 |
| 971, 1539 | 9 | 82 | 72 |
| 15601, 24727 | 15 | 1245 | 1229 |
| 47468, 75235 | 16 | 3773 | 3756 |
| 190537, 301994 | 23 | 15122 | 15098 |

At the last convergent, proximity of the powers removes 23 leading bits while the word count loses over 15,122 bits. Many residues must be empty. Counting alone cannot identify zero as one of them. Both exact minima and modular obstructions depend on the word family. These measurements give no universal sharp LLL transition.

## Two-arc gluing and materialized valley heights

A circuit has $(A,B,C)=(3^k,2^{k+\ell},3^k-2^k)$ and satisfies $By=Ax+C$. For two arcs elimination gives $D=B_1B_2-A_1A_2$ and $N=A_2C_1+B_1C_2$. If $Dx=N$, then $A_2(A_1x+C_1)\equiv0\pmod{B_1}$. Coprimality gives the integral midpoint $(A_1x+C_1)/B_1$. A positive aggregate numerator and positive $D$ give positive endpoints. For realizable parity arcs the affine equations enforce the branches. Repeated splitting gives integrality at every internal cut.

Each half has $t$ switchable boundaries. The join matches $A_2C_1$ against $-B_1C_2\pmod{M}$ and preserves collisions. At each winning cut it joins the dyadic residue from its future with the ternary residue from its past, using both complete half-arcs for the materialized words. Every primitive match is replayed through all rational valleys with exact division. The $m=200$ run covers $2^{36}=68,719,476,736$ marked words.

| $m$ | $(K,S)$ | $t$ per half | $M$ | Hits | Largest gcd | Reduced denominator bits | Floor of winning minimum |
|---:|---|---:|---:|---:|---:|---:|---:|
| 92 | 306, 485 | 7 | 929 | 17 | 929 | 466 | 25440 |
| 100 | 485, 769 | 6 | 241 | 11 | 241 | 759 | 217 |
| 128 | 15601, 24727 | 14 | 26286475 | 10 | 26286475 | 24687 | 3225681 |
| 169 | 47468, 75235 | 11 | 190673 | 25 | 190673 | 75201 | 7330561 |
| 200 | 190537, 301994 | 18 | 11190050737 | 7 | 11190050737 | 301937 | 1126315050 |

These $(K,S)$ cannot reach the requested height. Put $u_i=(1-(2/3)^{k_i})/x_i$. Multiplication gives $3^K/2^S=\prod_i(1+u_i)^{-1}$, whence $D/2^S\le\sum_i u_i/(1+u_i)<m/\min x_i$. Even allowing $m\le K$ keeps the minimum below $2^{71}$ at all three specified large pairs. At the actual tested circuit counts of 128, 169 and 200 the respective strict integer ceilings are 7,035,123, 15,462,605 and 3,100,414,648.

## Above the height floor

Take $k=2438425051595107335801557824$ and $s=3864812267597295609689840565$. Rational intervals using 200 terms of $2\operatorname{atanh}((n-1)/(n+1))$ enclose $L=s\log2-k\log3$ strictly above zero. For any word at $(K,S)=(mk,ms)$ rotated to an odd input, the first numerator summand is $3^{K-1}$. This input is at least $1/[3(e^{mL}-1)]$. Substituting a certified upper bound $u<1$ for $mL$ gives the lower bound $(1-u)/(3u)>2^{82}$. Enormous powers are represented symbolically, enclosed with exact integers, or evaluated modulo the stated modulus.

| $m$ | $t$ per half | $M$ | Primitive / total matches | Integer lower bound on all odd inputs |
|---:|---:|---:|---:|---:|
| 92 | 11 | 151387 | 25 / 26 | 19190845700828857714900497 |
| 100 | 10 | 15251 | 53 / 54 | 17655578044762549097708457 |
| 128 | 10 | 49601 | 39 / 40 | 13793420347470741482584732 |
| 169 | 14 | 26585521 | 8 / 9 | 10447087600451212483851158 |
| 200 | 10 | 15251 | 55 / 56 | 8827789022381274548854228 |

These joins use equal rises and movable falls. Their midpoint tests use 80 dyadic and 50 ternary digits in each direction. A shared obstruction rules out integral closure throughout the equal-rise families. Every integer valley would satisfy $x_i\equiv-1\pmod{2^k}$ and hence would be at least $2^k-1$. But $mL=\sum_i\log(1+u_i)<m/\min_i x_i$ gives $\min_i x_i<1/L<2^{100}$.

### A second large-partial-quotient test

Interval endpoints for $\log_2 3$ agree through continued-fraction index 54, starting at index zero. The upper convergents at indices 13 and 45 both have next partial quotient 55. At the first, $(190537,301994)$, one has $\lfloor-\log_2(D/2^S)\rfloor=23$. At the second, $(31150961018190238869556,49373105075258054570781)$, the same number is 81. The larger index-53 pair used above saves 92 bits even with next partial quotient 1. The script certifies the exponents by bounding $1-e^{-L}$ between $L/(1+L)$ and $L$ using rational enclosures.

On the 169-fold multiple of the index-45 pair, the $2^{28}$-word equal-rise half-arc search found 13 matches modulo 26,585,521, including 12 primitive words. All odd states exceed 4,942,069,865,551,585,021,582, above $2^{71}$. The equal-rise upper bound again prevents integer closure. This comparison tests an exceptional continued-fraction digit directly. It improves the height floor while leaving a large residual integrality condition.

### Heterogeneous rises and a unique integer candidate

Varying the rises removes that immediate obstruction. Rises have a base of eight with the remaining odd steps distributed geometrically, using ratio $3/2$ at $m=169$ and $7/5$ at $m=200$. Two large tail falls absorb the total fall budget. Across every admissible mask, prefix displacement is at most one. The integer comparison $3^{12}>2^{19}$ bounds the prefix slope below by $2^{7K_i/12-F_i}$, where $K_i,F_i$ are prefix rises and falls. Checking these exponents proves that the starting valley is the minimum and each rational valley exceeds its own $2^{k_i}$.

The first four circuits determine the starting residue modulo a power of two. The last fall is chosen by lifting an exponent of 2 modulo $3^{58}$ to make one tall trial satisfy the arriving residue. These fixed boundary circuits are excluded from the editable positions. Already 31 incoming ternary digits with 43 dyadic digits at $m=169$, and 28 with 49 at $m=200$, give uniqueness. Each mixed CRT modulus exceeds the common strict upper bound $5296673413428764729312537490$ on the minimum, leaving a unique candidate below it. The last rise is long enough to demand the next ternary digits. Their failure excludes *every mask in each of these two families*, including all the product-modulus survivors.

| $m$ | Candidate minimum | First four rises, each followed by fall 2 | Dyadic digits | Ternary digits passed / first failed | Primitive modular hits / words |
|---:|---:|---|---:|---:|---:|
| 169 | 38685626227676764676873471 | 8, 8, 9, 9 | 43 | 59 / 60 | 9 / $2^{28}$ |
| 200 | 38685626228498017459846655 | 9, 9, 11, 11 | 49 | 58 / 59 | 76 / $2^{20}$ |

Redistributing the two tail falls gives an exhaustive refinement. Among the 77 and 91 allocations preserving the first 58 ternary digits, the same all-mask minimum certificate holds for 7 and 21 respectively. The best certified $m=169$ allocation passes 60 digits at last fall 219887960211551803301356740706. The best $m=200$ allocation passes 61 at last fall 272689722141127616182529188322. Both fail the next digit. The other allocations lack this minimum certificate and are outside this exclusion.

### A primitive word cancelling roughly 72 percent

Let $a=3^k$, $b=2^s$ and $f(i)=1$ for $i=2\pmod8$ or $i=1\pmod{50}$, zero elsewhere. Give circuit $i$ fall $(s-k)+f(i+1)-f(i)$. The classes are disjoint and the cyclic fall word has least period 200. With $D=b^{200}-a^{200}$ the numerator is
$$
(a-2^k)\left[\frac D{b-a}
 +b^2a^5\frac D{b^8-a^8}
 +ba^{48}\frac D{b^{50}-a^{50}}\right].
$$
The integer $F=D/\operatorname{lcm}(b^8-a^8,b^{50}-a^{50})$ divides all three terms. Coprimality of $a,b$ gives $\gcd(b^8-a^8,b^{50}-a^{50})=b^2-a^2$. With $r=a/b<1$, the ratio $F/b^{144}=(1-r^{200})(1-r^2)/[(1-r^8)(1-r^{50})]$ exceeds $1/4$. Thus $\log_2\gcd(D,N)>144s-2$ while $\log_2D<200s$.

For $(k,s)=(3,5)$ and $(41,65)$ the full gcd equals $F$ exactly. The bit-length triples $(D,\gcd,D/\gcd)$ are $(1000,719,282)$ and $(13000,9360,3641)$. At the giant exponents the certified cancellation exceeds 556532966534010567795337041358 bits. Yet $D\equiv0$ and $N\equiv3\pmod {11}$. This primitive high-floor rational orbit has a direct obstruction to integer closure. The common factor comes from the word construction, independently of LLL.

## Verification and evidence boundary

Run both commands from the repository root. The default Python entry point runs calibration before either search and prints the gluing masks, moduli, minima and residue checks. The script fixes the seeds for every sampled family. It uses standard-library integer and rational arithmetic. The optional arguments `controls`, `lattice` and `gluing` reproduce individual sections.

```sh
python3 -B scripts/wave5_5f.py
lake env lean Collatz/Wave5/CycleForcingLatticeAndGluing.lean
```

The proof audit used Lean and Mathlib v4.36.0. All 17 public theorems passed the specified Lean command without warnings. Its EOF checks cover every public theorem, with dependencies contained in `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders, custom axioms, or native decision shortcuts. The frozen statement has Git blob `8493dbac3eb4e830238916b64699c6b6aa5cbc23`. [Theorem file](../../Collatz/Wave5/CycleForcingLatticeAndGluing.lean)

| Claim | Evidence and scope |
|---|---|
| Perturbations and full integer closure | `swap_delta_exact`, `fall_shift_delta_exact`, `patch_numerator` and `cycle_iff_modular_knapsack`. The last theorem uses the existing affine-word equivalence and proves the return and the strict floor with the frozen raw iterator. [Affine-word definitions](../../Collatz/Wave1/AdelicSpectral.lean) |
| Midpoint integrality and word capacity | `two_arc_gluing_iff_cycle` constructs both positive integral gluing points for the stated affine coefficients. `word_capacity_bound` and `full_modulus_capacity_15601` give a uniform count bound and a concrete determinant comparison. |
| Calibration | `lattice_control_replays` certifies the five primitive raw periods and strict floors. Recovery of the hidden masks and exact lattice minima are reproducible Python results. |
| Rational witnesses | `marked_rational_cycle` certifies the 719-bit gcd case and its word. `marked_gcd_41` checks the 9360-bit case. `giant_power_gap`, `giant_marked_valleys`, `giant_marked_parity`, `marked_falls_primitive` and `giant_marked_nonintegral` give the giant power comparison, all-cut height and recurrence, actual parity word, primitivity, and mod-11 obstruction. For the same numerator and determinant, `giant_marked_common_factor` proves the existence of an integer common factor $F$ with $4F>(2^s)^{144}$. |
| Heterogeneous families | `heterogeneous_cut_failures` checks the exact four-circuit outgoing raw endpoints, bounded CRT uniqueness and the failing ternary digit for both candidates. The common upper bound for the whole family and the fixed-prefix and suffix argument are computed and derived above. |
| Search coverage | The reported hit counts are exhaustive only within the named switch families. Two independent small checks enumerated the 16,384 and 4,096 materialized words at $m=92,100$ by uncompressed odd summands, obtaining the same 17 and 11 matches. Projected-ball minima were also compared with membership in exhaustive ambient balls on 130 small full-rank lattices. |

The audit outcome for the formal results is **LEAN_CHECKED_EXACT_STATEMENT**. The frozen conjecture remains open. The searches cover selected cycles and do not address orbits that never repeat.

## Wave 6 cycle-forcing priorities

1. **Make two arriving circuits variable.** Use three tail falls so that two boundary residues can move independently while total length stays fixed. Start from the allocations passing 60 and 61 ternary digits, require the next digit at both arriving valleys, and maintain the minimum certificate. For the 70 allocations at each circuit count that lost the elementary minimum bound, test whether a different cut gives a useful CRT cap.
2. **Target the residual denominator of the primitive marked word.** Keep $F$ symbolic and express unequal-rise perturbations in the quotient by $F$. First measure which perturbations preserve the large cancellation and repair the specific obstruction modulo 11. Check the full new gcd and all-valley floor after every surviving edit.
3. **Decode beyond individual LLL basis rows.** On the stored 36-switch fixtures, enumerate the affine coset at exactly squared norm 37 with the marker fixed to 1. Recovery of all six independently enumerated masks in each family is a concrete acceptance test before increasing the dimension or modulus.
