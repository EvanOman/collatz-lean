# Wave 1D — Adversarial obstructions to the Collatz conjecture

**No disproof was found.** Exhausting 401,428 primitive parity necklaces through compressed period 22 recovered the known positive integer cycle and all three expected negative controls. The two strongest exclusions for Wave 2 go in opposite directions. Every finite parity word occurs on arbitrarily large **convergent positive integers**. Every finite dyadic residue also contains a **periodic positive noninteger** strictly between 0 and 1. Both statements are kernel-checked. Even prescribing an ordinary real interval and finitely many additional local congruences leaves periodic nonintegers, as the construction below shows.

The frozen target says that for each positive natural $n$ there is a finite $j$ with $\mathrm{iter}(j,n)=1$. Its ordinary odd step is $3n+1$. In this report $T$ counts an odd step and its compulsory halving as one step. A circuit means a maximal cyclic run of odd steps, and a primitive word has least period equal to its length. The Lean theorem `neg_conjecture_iff_cycle_or_escape` proves the exact alternatives for the ordinary map. A disproof requires a positive cycle missing 1 throughout one period, or one positive natural whose orbit eventually exceeds *every* bound. For the forward implication, a repeated value on a bad orbit starts a cycle. Without repetitions a finite interval can be visited only finitely many times. [Frozen statement](../../Collatz/Statement.lean) · [Lean proofs](../../Collatz/Wave1/AdversarialBarriers.lean)

## Elimination filter for Wave 2

| Proposed inference | Counterexample or obstruction | What could still make the argument work |
|---|---|---|
| **1A/1B.** Negative average log slope, parity independence, or mixing forces every positive start into the cycle through 1. | The $3n-1$ twin has all those properties and positive cycles through 5 and 17, both disjoint from 1. | Identify a hypothesis that fails for the twin in the marked positive domain, and control every exceptional positive integer. |
| **1A.** A binary cycle word with the correct sign, valuation pattern, and $2^m$ close to $3^k$ produces an integer cycle. | Every contracting word already produces its exact rational orbit. At $(m,k)=(8,5)$ the primitive $211/13$ orbit has the required sign and small power gap. | Prove exact divisibility by the *entire* cycle denominator, or exclude it for every nontrivial word. |
| **1A/1B.** A real tolerance, finitely many congruences, and a minimum number of circuits separate integer cycles from ghosts. | Periodic nonintegers satisfy all three simultaneously, including arbitrary dyadic data and any admissible $3$-adic unit class. A 31-step certificate agrees with 5 modulo 512 and 81 and lies within $1/40{,}000$ of 5. | Tie local precision to a height bound for the *same* candidate, or use a global divisibility theorem. |
| **1B.** Lift a high-growth symbolic path by compactness, or declare divergence once a finite prefix is observed. | The all-odd tower lifts to $-1$. Every finite word has unboundedly many positive lifts reaching a power of two and then 1. | Show that the compatible least residues of the infinite path stay bounded, give a positive lift, and prove escape for that one orbit. |
| **1C.** Certify ordinary-size descent with a fixed time horizon, possibly different for each residue of a fixed modulus. | Any positive modulus $M$ has arbitrarily long strictly increasing compressed blocks entirely in class $-1\bmod M$. | Allow unbounded, input-dependent descent times or use a ranking with information beyond an ordering monotone on each residue. |
| **1C.** A fixed residue weight times an increasing function of size yields strict descent within bounded time. | The same block defeats **every** natural-valued potential nondecreasing on each residue, even allowing arbitrary jumps between classes. Ordinary iteration also defeats a globally nondecreasing potential. | Prove a decrease for a genuinely different well-founded ordering or across a nonuniform time window. |
| **1B/1C.** The reverse tree meeting every cylinder proves that it covers every positive integer. | The reverse basin of 1 already meets every finite parity cylinder in arbitrarily large integers. This density statement has an unconditional proof. | Prove membership of the particular positive integer under discussion, with termination or an exact covering argument. |

The fixed-horizon result concerns descent along the actual orbit. Finite automata that establish unbounded induction, per-word arithmetic estimates, and exact finite certificates for specific cycles all survive. A finite bound on **precision or time independent of the input** and a finite proof of a universal theorem have different quantifiers.

## The sign experiment

Write $T_{a,d}(x)=x/2$ on even inputs and $(ax+d)/2$ on odd inputs. Put $J(x)=-x$. Then $T_{3,+1}J=JT_{3,-1}$ on the integers and on $\mathbb Z_2$. The same identity holds for ordinary steps, as `signedIter_reflection` verifies for every iterate. Reflection interchanges the positive and negative integer domains.

| Information shared by the two signs | Exact scope |
|---|---|
| Integer and dyadic orbit graphs, branches, cycles, and inverse trees | Reflection preserves parity, transports every edge, and carries the tree rooted at $y$ to the tree rooted at $-y$. It is an isometry preserving Haar measure on $\mathbb Z_2$. |
| Binary parity language and finite-level distributions | Any chronological word of length $m$ is realized by exactly one class modulo $2^m$. The two classes for the same word are negatives. Haar assigns each word mass $2^{-m}$, also its density among positive integers. The coding functions satisfy $Q_-(x)=Q_+(-x)$. |
| Shift dynamics, mixing, entropy, and sign-invariant transfer estimates | Both parity codings give the one-sided binary shift. Their transfer operators are conjugate on spaces and reference measures transported by reflection. This includes spectra on such spaces. A signed observable on the positive cone need not transport. |
| Odd-to-odd valuation law and multiplicative drift | Under Haar measure conditioned on an odd input, $\Pr(\nu_2(3x\pm1)=j)=2^{-j}$ for $j\ge1$. Successive valuation blocks have the same finite laws. The mean valuation is 2, giving geometric multiplier $3/4$ per odd-to-odd step. The arithmetic mean of $3/2^{\nu_2}$ is **1**. For the compressed binary map the geometric multiplier per step is $\sqrt3/2$. These refer to branch slopes. The offsets change actual size ratios. |
| Affine slope, absolute cycle equation, and cancellation | A word with $k$ ones has slope $3^k/2^m$ for either sign. The additive coefficient changes sign. The reduced denominator, absolute fixed-point size and exact divisibility test are identical for the paired signed points. |

Reflection accounts for every invariant of the two **unmarked** conjugate systems. The table spells out the invariants used by the three tracks. In the two-member family with the positive cone and target 1 already marked, **one bit** distinguishes the maps, for example $T(1)=2$ for the plus sign and $T(1)=1$ for the minus sign. Equivalently, the signed offset relative to that cone distinguishes them. For a positive cycle with odd inputs $x_1,\ldots,x_k$ the exact product is $2^m/3^k=\prod_i(1+d/(3x_i))$. Its factors exceed 1 for $d=+1$ and lie below 1 for $d=-1$. Thus positivity selects opposite signs of $2^m-3^k$. Rational ghosts also satisfy this identity. Within the larger parameter family, the controls with $d>1$ show why even a favorable sign is insufficient. There is no intrinsic “minimal sufficient hypothesis for convergence” without fixing a proof language and proving a convergence theorem. An argument may encode the distinction indirectly. [Bernstein and Lagarias, *The 3x+1 conjugacy map*](https://websites.umich.edu/lagarias/doc/bernstein.pdf)

### Exact controls

Each row gives a compressed orbit, with the return to the first entry implicit. The Lean controls for $3n-1$, $5n+1$, and the four selected positive offsets certify the **least ordinary period and avoidance of 1 at all times** for the listed nontrivial seeds. The script independently follows the compressed updates. These are examples, with no claim of completeness for any parameter.

| Rule and seed | Compressed orbit | Ordinary period |
|---|---|---:|
| $3n-1$, 1 | $1$ | 2 |
| $3n-1$, 5 | $5,7,10$ | 5 |
| $3n-1$, 17 | $17,25,37,55,82,41,61,91,136,68,34$ | 18 |
| $3n+1$, $-1,-5,-17$ | Negate the corresponding preceding row term by term | 2, 5, 18 |
| $5n+1$, 1 | $1,3,8,4,2$ | 7 |
| $5n+1$, 13 | $13,33,83,208,104,52,26$ | 10 |
| $5n+1$, 17 | $17,43,108,54,27,68,34$ | 10 |
| $3n+5$, 19 | $19,31,49,76,38$ | 8 |
| $3n+7$, 5 | $5,11,20,10$ | 6 |
| $3n+11$, 13 | $13,25,43,70,35,58,29,49,79,124,62,31,52,26$ | 22 |
| $3n+13$, 211 | $211,323,491,743,1121,1688,844,422$ | 13 |

For $3n-1$ the gaps at seeds 5 and 17 are $2^3-3^2=-1$ and $2^{11}-3^7=-139$, with additive coefficients 5 and 2363 for the plus equation. Reversing the offset gives exactly the displayed positive seeds. For $5n+1$, both nontrivial seeds have $2^7-5^3=3$, dividing their respective coefficients 39 and 51. Its odd-to-odd geometric slope is $5/4$. Starting at 7, the first 10,001 compressed states were distinct, with every state after time zero above 7. At time 10,000 the value had 1,557 bits, after 4,976 odd steps. This finite trace supplies no divergence witness.

For the four positive offsets the seed is coprime to $d$, excluding a scaled cycle of a smaller offset. Dividing the entire orbit by $d$ produces a rational $3n+1$ orbit of the same period and reduced denominator $d$. Conversely, multiplying a rational cycle by its reduced denominator gives the primitive offset control. All phases have that denominator because it is coprime to 6. This explains why changing a small parameter produces exact integer examples. [Lagarias, *The set of rational cycles for the 3x+1 problem*, §§2–3](https://doi.org/10.4064/aa-56-1-33-53)

## Cycle search and rational near misses

Fix an odd integer $d$. Let $w$ be a **nonempty** chronological word of length $m$, with ones at $0\le i_1<\cdots<i_k<m$. On its branch,

$$
2^m T_{3,d}^{m}(x)=3^k x+dC,\qquad
C=\sum_{j=1}^{k}2^{i_j}3^{k-j},\qquad D=2^m-3^k.
$$

The unique rational fixed point of the composition is $x=dC/D$. Here $D$ is odd and nonzero, and for $k>0$ it is prime to 3. This fixed point actually follows the prescribed parities. For $y=p/q$ with $q$ odd, reduction of the affine equation modulo 2 forces the first numerator parity. Cancelling that first step and repeating forces the entire itinerary. A proper power of a word gives a repeated traversal of its shorter orbit. For $d=1$, $k>0$ and $D>0$, a positive integer cycle occurs exactly when $D\mid C$. The all-even word gives zero, and the empty word has no unique fixed point. `ghostCycle_of_word`, `ghostTrace_of_equation`, and `integralCycle_iff_dvd` formalize the standard contracting case and the exact divisibility test. `ghostForCounts` produces an actual positive rational orbit for every $k\ge1$ and $S$ with $3^k<2^S$, checking the length, odd count and unreduced denominator.

### Exhaustive and structured results

The default run emitted every primitive word up to cyclic rotation through $m=22$. It counted 348,615 positive rational cycles with 7,283,186 distinct positive phases. The positive integral representative was the word 01 at 2. The negative integral representatives were $-1,-10,-136$, rotations of the cycles through $-1,-5,-17$. The counts cover the stated word lengths regardless of seed size. Their purpose is to test arithmetic and rank the ghosts. Much stronger exclusions on small integer periods were already documented in 1990. [Search script](../../scripts/wave1_1d.py) · [Lagarias, introduction](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf)

| Extremum among nonintegral positive phases through $m=22$ | Phase | $(m,k,\text{circuits})$ | Chronological word |
|---|---|---|---|
| Smallest reduced denominator | $4/5$ | $(3,1,1)$ | 001 |
| Smallest denominator with at least five circuits | $88/29=3+1/29$ | $(17,9,5)$ | 00011101011011001 |
| Nearest in absolute distance to an integer at least 2 | $6{,}114{,}310/2{,}038{,}103=3+1/2{,}038{,}103$ | $(21,10,5)$ | 010000100110110111100 |
| Most circuits, then smallest denominator | $1{,}518{,}508/827{,}051$ | $(22,10,10)$ | 0010101001010101010101 |

At $(m,k)=(65,41)$ the script exhausted all one-, two-, and three-circuit compositions, respectively 1, 920, and 197,340 oriented cases. The smallest reduced denominators were 420,491,770,248,316,829, 14,499,716,215,459,201, and 24,704,292,946,849. At $(485,306)$ it exhausted the one-circuit case and 54,290 two-circuit compositions. All had denominator greater than 1. Orientations can repeat a necklace. Each composition count is checked against $\binom{k-1}{s-1}\binom{m-k-1}{s-1}$ for $s$ circuits, and each minimum is replayed.

The larger-period searches were structured samples. They included clustered and balanced words, local exchanges, fixed-seed shuffles at both powers of two bracketing $3^k$ for $k\in\{1,2,5,12,41,53,306,665\}$, and four run patterns each at $(24727,15601)$, $(50508,31867)$, $(125743,79335)$, and $(301994,190537)$. In the last case, $64507\cdot10^{-12}\le D/3^k<64508\cdot10^{-12}$, yet each of the four reduced denominators had 301,971 bits. Small **relative** gap gives no useful **absolute** integrality tolerance by itself. These samples leave other words of the same lengths open.

An infinite high-circuit near miss is explicit. For $t\ge1$, the word $0(10)^t$ has a phase immediately before its last halving equal to
$$
2-\frac{2\cdot3^t}{2\cdot4^t-3^t}.
$$
Indeed the two-letter branch $10$ acts as $(3x+1)/4$. The displayed phase tends to 2 from below, has reduced denominator $2\cdot4^t-3^t$, and has $t$ circuits in least period $2t+1$. Reduction follows because the denominator is coprime to 6 and the distance numerator has no other prime factors. Repetition would divide both the length and the number of ones, whose gcd is 1.

### Ghosts passing simultaneous local tests

**Paper theorem.** Fix an open real interval $I\subset(0,\infty)$, any finite parity prefix $u$, any unit class $c\bmod 3^b$ with $b\ge1$, any residue $c_0\bmod M$ with $\gcd(M,6)=1$, and a circuit threshold $s$. A nonintegral positive periodic rational lies in $I$, starts with $u$, has the two requested residues with invertible denominator, and has at least $s$ circuits in its **least** period. A prescribed dyadic residue is equivalent to prescribing its parity prefix. By the Chinese remainder theorem, $M$ can encode simultaneous tests at any finite collection of further primes. Every positive periodic rational here is a 3-adic unit. An odd update produces a unit, and each subsequent branch preserves it. The unrestricted real semigroup density theorem and the rational parity correspondence are established separately in the literature. The following argument supplies the simultaneous constraints. [Misiurewicz and Rodrigues, *Real 3x+1*](https://doi.org/10.1090/S0002-9939-04-07696-8) · [Lagarias, Theorem 2.1](https://doi.org/10.4064/aa-56-1-33-53)

1. Write $e(x)=x/2$, $o(x)=(3x+1)/2$, and choose a noninteger $z\in I$ with an open neighborhood inside $I$ disjoint from the integers. Let $U=u\,1(01)^s1$. Choose $j_0$ so $2^{j_0}c\equiv-1\bmod 3^b$. Such a $j_0$ exists because 2 generates the units modulo $3^b$. To see the order, cubing $a\equiv-1\bmod3$ adds exactly one factor of 3 to $a+1$, since $(a^2-a+1)/3\equiv1\bmod3$. Thus $\nu_3(2^{3^h}+1)=h+1$, and the order modulo $3^b$ is $2\cdot3^{b-1}$ by Euler's theorem and this valuation.
2. If $M=1$, take $v=U$. Otherwise $e,o$ permute $\mathbb Z/M$. Their commutator $eoe^{-1}o^{-1}$ translates by $-1/4$, yielding all translations. Finiteness lets positive words realize inverses. Hence the group contains $g(x)=2^{j_0}(2x-c_0)$, and one can append a word $\eta$ and a final odd symbol to obtain $v=U\eta1$ acting as $g$. Explicitly, take $\eta$ representing $o^{-1}gF_U^{-1}$, where $F_U$ is the composition for $U$. Over the reals write $F_v(x)=Ax+C_v$.
3. Form $w=v\,0^L1^k0^j$. Choose $k$ tending to infinity in multiples of the order of $o\bmod M$, and $j\equiv j_0$ modulo a common multiple of the orders of $2\bmod 3^b$ and $e\bmod M$. Omit the vacuous orders at $M=1$. We can have $R=(3/2)^k/2^j\to z$ with $j\to\infty$. Indeed $\log_2(3/2)$ is irrational by unique factorization, and its nonzero integer multiples give dense rotations modulo any positive integer period. Take $L>j+|v|$ tending to infinity in multiples of the order of $e\bmod M$.
4. The real composition for $w$ sends $x$ to $R2^{-L}(Ax+C_v)+R-2^{-j}$. Its slope tends to zero and its fixed point tends to $z$. For sufficiently large choices the fixed point is positive and nonintegral and has the genuine parity itinerary $w$ by the cycle equation. The unique longest cyclic zero run has length $L$, forcing $w$ primitive. The $s$ internal transitions in $U$ preserve the required circuit count.
5. If $y$ is the value just before $1^k$, then $2^j x+1=3^k(y+1)/2^k$. The cycle denominator is prime to 3, so $k\ge b$ enforces $x\equiv c\bmod3^b$. Modulo $M$ the whole word acts as $x\mapsto2x-c_0$. Its slope is 2 there, so $D=2^{|w|}-3^{\#1(w)}\equiv-2^{|w|}\bmod M$ is a unit. Its fixed point consequently has $x\equiv c_0\bmod M$.

Two exact witnesses make the precision issue visible.

- **Near 5 at three places.** The word 1000101011101111001011111110000 gives $p/q=8{,}800{,}274{,}323/1{,}760{,}063{,}159$. Here $5q-p=41{,}472=2^9\,3^4$. Thus $|p/q-5|<1/40{,}000$, with agreement modulo 512 and 81. The nonconstant word has prime length 31 and seven circuits. `ghostNearFive` verifies exact reduction, both congruences, the real bound, and the full return in Lean.
- **An additional prime.** The word $111101011010101\,0^{104}1^{154}0^{86}$ has least period 359, seven circuits, and a reduced denominator of 109 decimal digits. Exact replay puts the phase between 16.96 and 16.97 with residues $(7,2,3)$ modulo $(8,9,5)$, respectively. [Reproducible witnesses](../../scripts/wave1_1d.py)

For every fixed finite set of places the witness may change. Requiring the **same** rational to be integral at every prime would force its denominator to be 1. That quantifier change is the arithmetic content a local-to-global argument has to supply.

## Divergence attempts and the horizon obstruction

**Long climbs.** For $a\ge1$ and $0\le j\le m$,
$$
T^j(2^m a-1)=3^j2^{m-j}a-1.
$$
The first $m$ inputs are odd and each associated compressed step strictly increases the value. In particular $2^m-1$ reaches $3^m-1$ at time $m$. For independent choices of modulus $M$, horizon $B$, and lower bound $N$, choose $a=M(N+2)$ and $n=2^B a-1$. The formula keeps every iterate through time $B$ in $-1\bmod M$ and $n>N$. A rank nondecreasing on that residue cannot drop anywhere in that window. Intermediate ordinary odd updates give higher peaks, so a globally nondecreasing rank also fails for ordinary iteration with any fixed bound. Positivity of the rank plays no role. The order argument works for real-valued nondecreasing ranks as well. The Lean rank statements use natural values.

**Long climbs that return.** There are explicit starts whose apparently escaping behavior ends at 1. For $m\ge1$ take $H=3^{m-1}$ and
$$
n=2^m\frac{2^H+1}{3^m}-1.
$$
The quotient is integral by the cubing identity above. After $m$ increasing steps the value is $2^H$, then $H$ halvings reach 1. Examples are $n=151$ for $m=3$ and $n=26{,}512{,}143$ for $m=4$. `returningClimb_certificate` also connects these returns to the ordinary map.

**Every finite prefix can return.** Fix a word $w$ and force the endpoint at time $m$ to be $2^h$. When $k>0$, the last odd contribution gives $C\equiv2^{i_k}\pmod3$. Powers of 2 therefore reach $C\bmod3^k$ for arbitrarily large exponents $m+h$. Then
$$
n=\frac{2^{m+h}-C}{3^k}
$$
is an arbitrarily large positive integer. The affine equation forces the actual parity trace $w$, and $T^m(n)=2^h$. For $k=0$ use $n=2^{m+h}$. `returningEveryPrefix` proves the full statement for every word and every lower bound on $n$, with a return in the frozen ordinary iteration. The script separately constructed and replayed witnesses for all 510 words of lengths 1 through 8.

**An infinite symbolic escape candidate fails.** Put even steps only at times $1,3,9,\ldots$. The prescribed branch slopes have positive average log growth and the parity coding gives a 2-adic starting point. A positive natural lift would indeed diverge because $T^t(n)\ge3^{k_t}n/2^t$, where $k_t$ counts odd steps through the first $t$ inputs and $k_t/t\to1$. But if $L$ successive odd inputs begin at time $t$, any natural lift satisfies
$$
2^L\mid T^t(n)+1,\qquad
2^{t+L}\le3^t(n+1).
$$
The first relation follows from the odd-step identity for shifted height, and the second from $2(T(x)+1)\le3(x+1)$. Consequently $L\le t\log_2(3/2)+\log_2(n+1)$. When $L\ge t$, Bernoulli's inequality gives the simpler bound $t\le3n$. Between successive powers of 3 there are arbitrarily late odd runs of length at least their starting time. `noNatural_sparseEvenPowersThree` excludes every natural lift even if some of the designated even times are omitted. This rejects a specific infinite-trajectory construction independently of any stopping-time conjecture.

For a general compatible tower of least residues $r_m$, `naturalLift_iff_bounded` proves that an ordinary natural represents it iff the $r_m$ stay bounded in the ordinary order. Compatibility makes the representatives nondecreasing. A bounded sequence attains a maximum and then stabilizes, giving the common representative. Positivity additionally requires a nonzero residue somewhere. The all-ones residues $2^m-1$ are unbounded. Their dyadic limit is the negative fixed point $-1$. More complicated infinite words still have to meet the same bounded-lift requirement.

## The surviving corridor

- **An integer cycle disproof** can present a primitive contracting word with at least one odd step, different from the two rotations of 01, and $D\mid C$. The parameter must be $d=1$. Its resulting positive integral orbit is closed and misses 1. Conversely any nontrivial positive cycle supplies such a word. A positive proof taking this route has to exclude *all* those words and also rule out escape.
- **A divergence disproof** can present a single positive integer and prove escape beyond every threshold. A symbolic proof can instead construct its itinerary, prove its ordinary positive lift, and prove escape for that lift. These are separate obligations. The run-length bound rejects some high-growth codes early.
- **A positive proof** must account for the marked positive integer domain and target, up to logically equivalent reformulation. Exact arithmetic of the signed offset, a denominator-versus-height theorem, uniform control of exceptional *integer* orbits, or unbounded-time reverse-tree induction could each supply part of such a proof. None of the barriers requires a particular technique. For example, descent below the start at some input-dependent time for every $n>1$ would suffice by strong induction. If the conjecture holds, the actual first hitting time is itself a generally nonmonotone one-step rank outside 1.
- **A measure or transfer argument** must bridge its conclusion to every positive integer. Tao's almost-boundedness theorem has a logarithmic-density conclusion and does not close this obligation. [Tao, *Almost all orbits of the Collatz map attain almost bounded values*](https://arxiv.org/abs/1909.03562)

## Verification record

From the repository root, the following commands reproduce the proof check and bounded searches.

~~~sh
lake env lean Collatz/Wave1/AdversarialBarriers.lean
python3 -B scripts/wave1_1d.py
~~~

Lean 4.36.0 checked the declarations using only the direct import `Collatz.Statement`. All 33 public theorems have a final `#print axioms` entry. The union of reported axioms is `propext`, `Classical.choice`, and `Quot.sound`. Both commands exited 0. The frozen statement's SHA-256 was **9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f** before and after the investigation.

| Evidence | Scope |
|---|---|
| Lean kernel | Ordinary disproof dichotomy, ordinary/compressed step bridge, exact controls, arbitrary-modulus climbs, bounded-rank barriers, bounded natural lifts, odd-run obstruction, return examples, `returningEveryPrefix`, exact rational word realizations, prescribed counts, integral divisibility criterion, `ghostEveryResidue`, and `ghostNearFive`. |
| Mathematical proof in this report | Reflection and its invariants on the dyadic system, the general simultaneous real and finite-prime density theorem with arbitrarily many circuits, and the closed near-integer family. The full simultaneous-density theorem has no Lean declaration here. |
| Exact Python arithmetic | The finite ranges, extrema, long structured words, explicit mixed-congruence examples and capped trajectory of 7. These bounds carry no inference about unchecked periods or infinite trajectories. |

The cycle and escape alternatives for the standard positive map both remain unresolved. [Formal source](../../Collatz/Wave1/AdversarialBarriers.lean) · [Search implementation](../../scripts/wave1_1d.py)

