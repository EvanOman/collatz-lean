# Wave 1A · Diophantine and valuation obstructions

**The unrestricted positive-cycle problem remains open.** This wave proves the exact cycle equation for the frozen map, excludes every nontrivial cycle with at most 16 odd steps in its displayed positive period, and excludes an infinite class with arbitrarily many rising runs. The latter exclusion uses cancellation between two kinds of blocks having the same counts of odd steps and halvings. For finite trajectories, two consecutive copies of a contracting word force descent or equality at the end of the first copy. A single contracting word can increase the endpoint.

The strongest stress test has 4,896 odd steps, 2,032 rising runs in the odd-only map, rational minimum above 71,976 and a 3,398-bit common divisor. A **4,357-bit denominator** survives reduction. Any proposal combining real minimality, many matched valuations and small exponents must explain this example. A second construction below gives positive rational cycles of arbitrarily large minimum that pass any prescribed finite set of prime-integrality tests and any prescribed finite odd-start binary prefix.

## What Lean proves

The frozen statement quantifies over every positive natural number and asks for an iterate equal to 1. Its $\mathrm{step}$ performs $3n+1$ and the subsequent halving as separate operations. Throughout, $k$ counts odd updates, $S$ counts individual halvings, and $k+S$ counts raw steps in a complete odd word. A *circuit* in the bounded-circuit literature counts a rise followed by a fall of the shortcut map. It can contain many odd steps. [Frozen statement](../../Collatz/Statement.lean) · [Wave 1A Lean source](../../Collatz/Wave1/DiophantineCycles.lean)

| Public declarations | Kernel-checked conclusion |
|---|---|
| `step_count`, `offsets_increasing`, `odd_cycle_offsets` | The counts add to the raw length. Actual odd updates have strictly increasing halving offsets. A nonempty period based at an odd point has first offset zero and all offsets below $S$. |
| `trajectory_equation`, `fundamental_cycle_equation` | For *every* raw prefix from $n$ to $y$, $2^S y=3^k n+\Sigma$. A raw return $y=n$ gives the cycle equation directly with natural-number arithmetic. |
| `odd_jump_iff` | For odd endpoints $n,m$, $3n+1=2^a m$ iff the raw iterate at $a+1$ is $m$ and all $a$ intervening states are even. |
| `trajectory_envelope`, `cycle_envelope` | If every odd input on a prefix is at least $B$, then $2^S y B^k\le n(3B+1)^k$. A positive cycle with an odd step also has $3^k<2^S$. |
| `short_cycle` | For every positive raw periodic point, if its displayed period contains $1\le k\le16$ odd steps, the point belongs to $\{1,2,4\}$. This includes even starting phases. |
| `mixed_blocks_no_cycle`, `mixed_blocks_iter_ne` | A mixed sequence of the two affine block types described below cannot close under the stated coprimality condition. The second theorem measures both blocks on the actual raw trajectory. |
| `repeated_contracting_le` | If consecutive length-$t$ raw prefixes have the same halving count and offset list and $3^k<2^S$, then $\mathrm{iter}(t,n)\le n$. |
| `same_word_spacing` | If two ordered starts share a raw word with $S$ halvings and their endpoints have the same parity, then $2^{S+1}$ divides the difference of the starts. |

The finite exclusion has two verifiable ingredients. Kernel reduction checks that every $1\le x<32$ hits 1 within 120 raw steps. If every odd state of a cycle is at least 32, its exponent must satisfy $3^k<2^S\le(97/32)^k$. For each $1\le k\le16$, the next power of two above $3^k$ already exceeds the upper endpoint. The general one-circuit theorem of Steiner is outside this formalization. Simons and de Weger obtain estimates depending on the number of local minima using linear forms in logarithms and Diophantine approximation. [Simons and de Weger, *Theoretical and computational bounds for m-cycles*](https://math.deweger.net/papers/%5B35%5DSidW-3n%2B1-ActaArith%5B2005%5D.pdf)

## Arbitrary words and their local arithmetic

Let $q=3$ or $5$, $c=\pm1$, and $w=(a_0,\ldots,a_{k-1})$ have $k\ge1$ and positive gaps. Write $A_j=\sum_{i<j}a_i$, $S=A_k$, and define
$$
 D=2^S-q^k,\qquad N(w)=\sum_{j=0}^{k-1}q^{k-1-j}2^{A_j}.
$$
Composition gives $2^S y=q^k x+cN(w)$. Let $N_i=N(\operatorname{rot}_i w)$. Then
$$
 2^{a_i} N_{i+1}=qN_i+D,\qquad x_i=\frac{cN_i}{D}.
$$
Every $N_i$ and $D$ is odd. Thus $q x_i+c=2^{a_i}x_{i+1}$ in the rationals with odd denominator, and the valuation at each step is *exactly* $a_i$. Every word has this rational cycle. Positivity is equivalent to $cD>0$. Given positivity, a genuine integer cycle exists precisely when $|D|\mid N_0$. All rotations have the same reduced denominator
$$
 d(w)=|D|/\gcd(|D|,N_0)
$$
because $2q$ is invertible modulo $|D|$. In particular the $k$ divisibility tests at rotated phases supply one test. This is the rational-cycle correspondence of Böhm–Sontacchi and Lagarias. [Lagarias, *The set of rational cycles for the 3x+1 problem*](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf)

* **At $2$ and $q$.** Both valuations of $D$ and $N$ are zero. At $q$ the final term gives $N\equiv2^{A_{k-1}}\pmod q$. The sum after deleting the first $r<k$ terms has exact 2-adic valuation $A_r$. The sum after deleting the last $h<k$ terms has exact $q$-adic valuation $h$. In each case the first remaining valuation is unique. The cycle gives $x_{i+1}\equiv c\,2^{-a_i}\pmod q$. This constrains the last jump and its sign but leaves the entire reduced denominator prime to $2q$.
* **At odd $p\mid D$.** Put $g=\gcd(k,S)$, $u=2^{S/g}$, $v=q^{k/g}$, and $h=\operatorname{ord}_p(u/v)$. Then $h\mid g$, and odd-prime LTE gives $v_p(D)=v_p(u^h-v^h)+v_p(g/h)$. Integrality asks for at least this much cancellation in $N$. At every rotation $2^{a_i}N_{i+1}\equiv qN_i\pmod{p^{v_p(D)}}$. Thus the *clipped* valuation $\min(v_p(N_i),v_p(D))$ is rotation invariant. The unclipped value can vary after it reaches the threshold.
* **Primitive divisors.** Zsigmondy's theorem supplies a primitive prime of $|u^g-v^g|$ for $g>1$ here. Its index-two exception requires $u+v$ to be a power of two, whereas this sum is odd and exceeds one. Its index-six exception requires bases 2 and 1, whereas both bases here exceed one. For coprime $(k,S)$ the index is one. Even at larger indices a new prime of $D$ can occur in $N$ as well. For the primitive $3n+1$ word $(1,1,1,5)$, $D=4^4-3^4=175,\ N=65$. The prime 5 has order four for $4/3\bmod5$, yet $v_5(N)=1$ and $v_5(D)=2$. The missing *second* factor of 5 is a certificate. A primitive prime can also match at its full power. The word $(1,9)$ gives $D=32^2-3^2=1015,\ N=5$, with $v_5(D)=v_5(N)=1$ and order two. [Zsigmondy, *Zur Theorie der Potenzreste*](https://zenodo.org/records/2131326)

## What minimality and sign actually buy

For a positive word the minimum odd state is $\min_i N_i/|D|$. Choosing phase zero at this minimum imposes every inequality $N_i\ge N_0$. For example, if $C_j$ is the numerator of the first $j$ gaps at that phase, they can be written
$$
 (2^{A_j}-q^j)N_0\ \le\ D\, C_j\qquad(1\le j\le k).
$$
This follows by iterating the rotation identity and also covers $D<0$. For every word with the correct sign some rotation satisfies all the inequalities.

Their sharp real ceiling at fixed $(k,S)$ can be calculated. Set $L=\sum_j q^{k-1-j}2^j$ and $H=\sum_j q^{k-1-j}2^{\lfloor jS/k\rfloor}$. Then
$$
 L\ \le\ \min_i N_i\ \le\ H .
$$
The lower bound uses $A_j\ge j$, with equality for the rotation whose last gap absorbs all excess halvings. For the upper bound start at a maximum of the periodic discrepancy $A_i-iS/k$. Every prefix at that rotation has $A^{(i)}_j\le\lfloor jS/k\rfloor$. The word with $A_j=\lfloor jS/k\rfloor$ attains the ceiling because every rotated prefix is at least that floor. This is the optimal rational minimum result of Halbeisen and Hungerbühler in odd-step coordinates. [Halbeisen and Hungerbühler, Lemma 5 and Corollary 1](https://user.math.uzh.ch/halbeisen/publications/pdf/collatz.pdf)

The real extremizer also admits an arithmetic exclusion. If $\gcd(k,S)=1$, $k>1$, rotate the floor word to the intercept $1/k$. Exactly one internal prefix exponent increases by one. The two numerators differ by a single $q^v2^u$. Their common gcd with $D$ must be 1. For $q=3,\ D>0,\ k>1$, $D=1$ is impossible since $S\ge3$ and $3^k+1\equiv2$ or $4\bmod8$. This excludes the balanced extremizer at every coprime pair. Knight proves the corresponding high-cycle exclusion. This argument also explains why almost attaining the real ceiling alone is a weak test for other words. [Knight, *Collatz high cycles do not exist*](https://doi.org/10.1016/j.disc.2025.114812)

| Map | Minimum | Gaps in cyclic order from that minimum | $D$ | $N_0$ |
|---|---:|---|---:|---:|
| $3n+1$ | 1 | 2 | 1 | 1 |
| $3n-1$ | 1 | 1 | −1 | 1 |
| $3n-1$ | 5 | 1, 2 | −1 | 5 |
| $3n-1$ | 17 | 1, 1, 1, 2, 1, 1, 4 | −139 | 2,363 |
| $5n+1$ | 1 | 1, 4 | 7 | 7 |
| $5n+1$ | 13 | 1, 1, 5 | 3 | 39 |
| $5n+1$ | 17 | 1, 3, 3 | 3 | 51 |

The sign of $D$ selects opposite sides of $\log_2 3$ for the two $3n\pm1$ maps. On changing $c$ alone the same word has the same $N_i,D,d(w)$, with all states negated. The three positive minus cycles therefore give three negative plus cycles, which the script replays. Changing $q$ changes the residues as well as the slope. The two nontrivial $5n+1$ examples use the *same* $(k,S)=(3,7)$ and different words. Their odd states are respectively $(13,33,83)$ and $(17,43,27)$. All these cycles meet every minimum and divisibility condition for their own map.

## A high-circuit class excluded by divisibility

Suppose $m\ge2$ consecutive blocks each have $r$ odd steps and $s$ halvings. Write $a=2^s,\ b=q^r$. Suppose their numerators take exactly two values $C,C+\delta$. The two types may occur in any order. Set
$$
 E=\sum_{j=0}^{m-1}a^j b^{m-1-j},\qquad
 T=\sum_{\text{second type at }j}a^j b^{m-1-j}.
$$
Then $D=(a-b)E,\ N=CE+\delta T$, and $0<T<E$. If $\gcd(E,\delta)=1$, divisibility $E\mid N$ would give $E\mid T$, impossible. This applies to a pair of blocks differing by a unit increase in exactly one internal prefix exponent since $\delta$ is then a product of powers of 2 and $q$. Repetition of one type alone gives $T=0$ or $E$ and must be allowed. A mixed pattern with unboundedly many rising runs is allowed by the hypotheses. The exclusion applies to both signs. Lean proves the abstract positive-addend statement and its specialization to raw $3n+1$ iterates. For a concrete trajectory, 1,963 follows the gaps $(1,2,2)$ to 1,657, then $(2,1,2)$ to 1,399. These two blocks have $(a,b)=(32,27)$, numerators 23 and 29, and $E=59$ coprime to their difference 6.

For prime $m$ there is also a *quantitative* bound. Write $P(X)=\sum_{\text{second type at }j}X^j,\ t=P(1)$. With $\gcd(E,\delta)=1$, set $g_0=\gcd(E,N)=\gcd(E,T)$. Reduction at $X=a/b\bmod g_0$ annihilates both $P$ and $\Phi_m=1+\cdots+X^{m-1}$. The integral Bézout identity for the resultant gives $g_0\mid R=|\operatorname{Res}(\Phi_m,P)|$. The nonconstant mask has both labels, so $P$ cannot be a multiple of the irreducible $\Phi_m$, hence $R>0$. For a primitive $m$-th root $\zeta$, orthogonality gives $\sum_{i=1}^{m-1}|P(\zeta^i)|^2=mt-t^2$. AM–GM therefore gives
$$
 g_0^2\le R^2\le\left(\frac{t(m-t)}{m-1}\right)^{m-1}.
$$
The factor $E/g_0$ survives in $d(w)$. The script checks the bound for every mixed mask of lengths 5, 7, 11 and 13 over each of the three models, and checks the elementary exclusion at lengths 6 and 8 as well, 10,708 masks per model. The resultant estimate is a paper proof here. Every equal-block partition satisfies $m\mid\gcd(k,S)$, so the whole method misses every coprime pair with $m>1$.

## Experiments and failure cases

Run `python3 -B scripts/wave1_1a.py` from the project root. The script uses exact arithmetic and standard-library Python. Displayed decimals are truncated only for readability. The default enumerates all primitive binary necklaces of lengths $S\le20$ with an odd event, converts to positive gap words, validates period counts against binomial multiplicities, transports all rotations, and replays every hit using the exact 2-adic valuation. There are 111,012 primitive necklaces and 272 tested $(k,S,q)$ envelopes. Proper powers represent traversals of a shorter cycle. [Reproducible experiment](../../scripts/wave1_1a.py)

| Positive model | Admissible primitive necklaces | $1<\gcd(N,D)<\lvert D\rvert$ | Pass every $p^{v_p(D)}$ with $p\le47$ | Integral hits |
|---|---:|---:|---:|---:|
| $3n+1$ | 94,912 | 11,531 | 31,536 | 1 |
| $3n-1$ | 16,100 | 1,444 | 6,060 | 3 |
| $5n+1$ | 30,518 | 7,368 | 12,277 | 3 |

A word whose denominator lacks those primes passes the finite sieve vacuously. For $3n+1$, among 115,161 tested (word, divisor prime) pairs, 11,773 matched at least one power of that prime and 11,472 matched its entire denominator valuation. The corresponding counts are 16,554 / 1,440 / 1,125 for $3n-1$ and 48,690 / 8,170 / 7,125 for $5n+1$. The integral hits are exactly the displayed control cycles **within this enumeration**.

| Upper convergent $S/k$ for $\log_2 3$ | Smallest possible rotated minimum $L/D$ | Seeded shuffle of the balanced gaps | Largest possible rotated minimum $H/D$ |
|---|---:|---:|---:|
| 8/5 | 16.2307 | 24.5384 | 24.5384 |
| 65/41 | 86.7389 | 410.9583 | 867.1395 |
| 485/306 | 977.7447 | 17,278.1000 | 72,058.0651 |

At $485/306$, the spike, sorted, seeded-shuffle and balanced words all have gcd 1. At their minimum rotations there are 37,029, 37,032, 37,035 and 37,004 binary carry units, respectively, out of 37,282 input one-bits. A unit is one elementary merge $2^u+2^u\to2^{u+1}$, counted by the input popcount sum minus the final popcount. The numbers of ones among the low 64 bits of the rational quotient are 64, 64, 31 and 34. Fixed-width residue densities depend on the chosen rotation and sign. For an odd residue $x$, negation makes these two popcounts sum to 65. Neither density supplies a test for termination of the full binary expansion.

There is an exact long-division test behind the bit counts. Write the positive ratio in lowest terms as $x=P/d$, and let $r_H\in[0,2^H)$ be its low $H$ bits. Once $2^H>P$, the carry $J_H=(d r_H-P)/2^H$ is an integer in $[0,d)$. It vanishes iff $d=1$. For $d>1$ it is a unit modulo $d$, with $2J_{H+1}\equiv J_H\pmod d$. Thus the carry has exact period $\operatorname{ord}_d(2)$. This recovers the reduced-denominator test. The prefix construction below explains why a fixed bit depth can hide nonintegrality.

**Large gcd at a large minimum.** Let $B,C$ be the two mechanical blocks at intercepts 0 and $1/k_0$ for a coprime upper slope $\alpha=S_0/k_0$. Take $B^h C^h$, and set $u=2^{S_0},v=3^{k_0}$. Both numerator and determinant contain $(u^h-v^h)/(u-v)$ by block composition. The discrepancy $A_i-i\alpha$ stays in a range of width at most one. Every rotated numerator is thus at least half the unfloored geometric sum and every state is at least $1/[2(2^\alpha-3)]$. At $(k_0,S_0,h)=(306,485,8)$ the primitive word uses only exponents 1 and 2 and its minimum is $71{,}976.2532\ldots$. On the shortcut map its 2,864 exponent-two gaps end 2,864 separate rising segments, giving 2,864 local minima in the usual circuit count. The two block numerators differ by a $2,3$-unit, so the mixed-block theorem excludes integrality regardless of the 3,398-bit gcd. The script independently checks primitivity via a unique ordered pair in the difference from a block-length rotation.

**What finitely many local tests miss.** Fix any finite set of primes and any odd integer residue modulo $2^H$. Use $L\ge2$ divisible by $p-1$ for all chosen $p\nmid6$. Take $k=L^j$ and $S=L\lceil k\log_2(3)/L\rceil+1$. Then $\gcd(k,S)=1$, $1<S-k\log_2 3<L+1$, and $D\equiv1\bmod p$ for the selected $p\nmid6$. At 2 and 3, $D$ is always a unit. To prescribe the binary residue, take a fixed finite genuine odd-step prefix from a positive representative accumulating at least $H$ halvings. Fill the rest of the $k$ gaps with a floor word of the required remaining length and sum. For all sufficiently large $j$, the resulting gaps are positive. The marked phase has the stipulated residue because its prefix affine equation with odd endpoint fixes the starting class modulo twice the prefix halving factor.

Here the cyclic discrepancy $A_i-iS/k$ has width $R=O(1)$. The initial prefix is fixed, and on the rest the deviation follows linear interpolation back to zero with floor error below one. Summing the geometric progression bounds **every** state between $2^{-R}/(2^{S/k}-3)$ and $2^R/(2^{S/k}-3)$. Both are of order $k$, so the minimum tends to infinity. These are provably nonintegral examples. If the tail has length $K$, choose $t=\lfloor K/4\rfloor$. There are at most $t+1$ distinct length-$t$ factors in the mechanical tail. As its intercept varies around the circle, the vector of the first $t$ cumulative floors changes only at the $t$ thresholds and the wrap. Two tail windows therefore coincide. The word is primitive since $\gcd(k,S)=1$, hence their rational states differ. Integer starts sharing this window would be at least $2^{1+\sum a_i}\ge2^{t+1}$ apart by `same_word_spacing`, contradicting the $O(k)$ span for large $j$.

For $L=12,\ (k,S)=(1728,2749)$, the script fixes the prefix $(4,1,1)$ from 165. The marked phase agrees with 165 modulo 128, $D\equiv1$ modulo 5, 7 and 13, and all states lie between 12.6045 and 132.4161. Positions 4 and 65 (zero-based) begin identical 431-gap windows. Integer spacing alone excludes this cycle without factoring $D$. This construction limits fixed-prime sieves even when coupled to arbitrary finite low bits and real minimum thresholds.

## Finite glides and the remaining obstruction

For any odd-step prefix the endpoint ratio is exactly $y/x=(3^k+N(w)/x)/2^S$. For consecutive identical blocks write $a=2^S,\ b=3^k,\ C=N(w)$ and $a y=b x+C,\ a z=b y+C$. Subtracting gives $a\mid y-x$ since $\gcd(a,b)=1$. When $a>b$, $C<ab\le a^2$. If $y>x$, then $a(y-x)=C-(a-b)x<a^2$, contradicting the divisibility. Equality is exactly the fixed point of that block. At one copy the trajectory $165\to167$ has $k=17,S=27$ and $3^{17}<2^{27}$, but visits 31 in between. This refutes only an endpoint assertion. The script checks 2,157 double-word trajectories with $S\le10$ and finds five equalities.

Arbitrarily long expanding prefixes are genuine. Starting at $2^{k+1}-1$ gives $k$ successive gaps of one and odd state $3^j2^{k+1-j}-1$ after $j\le k$ jumps. At $k=64$ the endpoint/start ratio exceeds $186{,}140{,}372{,}879$. Finite-word analysis would need an occurrence theorem forcing a suitable contracting or descending segment for every positive integer orbit. Neither square occurrence nor a fixed descent horizon follows from the cycle equation.

**The unresolved arithmetic statement** is that for every primitive $3n+1$ word with $D>0$, other than $(2)$, at least one $p^e\parallel D$ fails to divide $N$. This is equivalent to absence of nontrivial positive cycles. A concrete sufficient witness is two distinct phases sharing a window $u$ of total halving count $S_u$ whose states differ by less than $2^{S_u+1}$. More generally, if $W$ is the real span of a primitive integer cycle and $\mathcal F_t$ its distinct length-$t$ gap factors, integer spacing requires
$$
 k\le\sum_{u\in\mathcal F_t}\left(1+\left\lfloor W/2^{S_u+1}\right\rfloor\right).
$$
In each factor class the starting states occupy one residue class. This bound is hardest to exploit when many short factors are distinct or the real span is wide. Coprime $(k,S)$, nonmechanical words with high factor complexity and no effective spacing witness remain a concrete target.

Fixed-arity $S$-unit finiteness controls equations with a specified number of terms and a specified multiplicative group. Here $k$ is unbounded, the unknown cycle minimum multiplies both leading terms, and its prime factors are unrestricted. Even a height bound for fixed $k$ needs a uniform incompatibility to exclude all $k$. Likewise a bound on $S\log2-k\log3$ controls the real denominator relative to $3^k$. The common factor with the numerator still requires a separate estimate. No Mahler, Padé, or $p$-adic height estimate supplying that missing uniform conclusion was obtained here. The structured exclusions show where exact arithmetic helps. A general impossibility theorem for these methods would require a separate proof. [Evertse, Schlickewei and Schmidt, *Linear equations in variables which lie in a multiplicative group*](https://arxiv.org/abs/math/0409604)

- **Wave 2, Track 1B.** Give an adelic observable that distinguishes diagonal positive integers from the rational cycles with a prescribed binary prefix, arbitrarily high minimum and units at all preselected denominator primes. Identify what forces a prime outside that finite set, or a finite-time obstruction on the marked orbit.
- **Wave 2, Track 1C.** Try to force a repeated contracting word or a spacing violation on a hypothetical minimal counterexample. State the well-founded quantity that decreases when the gap sequence has enough distinct windows to defeat the factor count. Test it on the $2^{k+1}-1$ prefixes.
- **Wave 2, Track 1D.** Search coprime near-critical words outside the floor class for a large minimum, a large proper gcd and no spacing witness at practical window lengths. Report the smallest surviving reduced denominator and the first precision that distinguishes the candidate from an integer. Apply any claimed exclusion unchanged to both $5n+1$ cycles at $(3,7)$.

## Verification

Run both checks from the project root.

```sh
lake env lean Collatz/Wave1/DiophantineCycles.lean
python3 -B scripts/wave1_1a.py
```

The Lean check uses the pinned Lean 4.36.0 and imports only `Collatz.Statement`. All 13 public theorems have `#print axioms` output restricted to `propext`, `Classical.choice` and `Quot.sound`. The small finite checks use kernel `decide`. The signed controls, rational extremum and denominator calculations, resultant estimate and asymptotic word constructions are outside the Lean trust boundary. The two commands check separate evidence. Neither a bound on odd steps in a period nor absence of cycles would alone establish convergence of all positive trajectories.
