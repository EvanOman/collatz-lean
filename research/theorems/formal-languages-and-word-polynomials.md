# Stage-2 Certified Dossier #40 — First Descent as a Formal Language and the Two Collatz Word Polynomials (Continents 147–148)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 120A and Cross-Model Hostile Referee Certification Wave 136; errata `E1–E4` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) **remains open**. Nothing here proves or disproves it.
>
> **External dependency map (`[R]`):**
> - **Lean library inputs** (kernel-checked, sorry-free, end-of-file axiom audit, no external-review flag): [`Collatz/Theory/CobhamTheorem.lean`](../../Collatz/Theory/CobhamTheorem.lean) `conjecture_iff_kAutomatic_unconditional` (lines 1120–1124); [`Collatz/Wave14/DilationInvarianceAndAutomaticity.lean`](../../Collatz/Wave14/DilationInvarianceAndAutomaticity.lean) `kKernel`, `IsKAutomatic` (lines 40–45); [`Collatz/Wave14/Wave14RedTeam.lean`](../../Collatz/Wave14/Wave14RedTeam.lean) `collatzInd_eq_true_iff`, `conjecture_iff_collatzInd` (lines 836–844). They are used only for the remark that regularity of the basin would already be equivalent to the conjecture. No theorem below depends on them.
> - **Repository inputs** (orientation and audit vocabulary only):
>   - [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–2 and [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2, elimination filter through Test 171.
>   - Audit rows F0–F12 from the [Wave 60](../autopsies/wave60-meta-barrier-and-continents24-25.md), [Wave 82](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md), [Wave 99A](../autopsies/wave99a-theorem-m-inversion-and-f10.md), [Wave 110A](../autopsies/wave110a-c105-extremal-trees-and-c106-quadratic.md) and [Wave 115B](../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md) autopsies.
>   - The F-REC/F-LOC rows of [Dossier #21](./rotating-local-limit-and-fusion-graphs.md). That dossier is partly conditional on its inputs (D7) and (PT). Neither those inputs nor any of its theorems are used here (`E1`).
> - The Stage-1 record is the [Wave 120A autopsy](../autopsies/wave120a-c147-formal-languages-and-c148-word-polynomials.md) (Tests 174–175).
>
> **Scope boundary:** permanent theory, exact finite certificates and fast-kill controls.
> - **Part I (C147)** treats first descent, inverse levels and parity as formal languages.
>   - §147.1: no raw bounded-radius cellular automaton in base $2q$; exact one-sided dynamics $F_b$ (surjective, entropy $\log 2$); exact minimal delayed Mealy counts $\Theta((3l)^k)$ in bases 2 and 6 versus $\Theta(2^k)$ ternary MSB subsequential machines.
>   - §147.2: exact minimal-DFA laws (including the ternary LSB law $(q+s)2^{\max(0,h-4)}$), $2^{\Theta(k)}$ bounds and a complete census for $k\le14$. The graphs $\Gamma_\sigma^{(b)}$ (all $b\ge2$) and $\Gamma_\Phi$ are unconditionally non-context-free.
>   - §147.3: for every base $b\ge2$ and modulus $m\ge2$, $\sigma\bmod m$ is neither $b$-automatic nor $b$-regular, even with all failures left free, and its prefix automaticity is $2^{\Theta(N)}$ in both reading orders. The exact census gives $A_2=342$, $A_3=40878$ and $A_6=61391750$ at $N=14$.
> - **Part II (C148)** studies the dual word polynomials $R_w,P_w$.
>   - §148.1: exact Mahler measures, critical-circle angular equidistribution with explicit discrepancy, and point-evaluation bounds.
>   - §148.2: one convex chain gives both the 3-adic and the 2-adic Newton polygons; simultaneous $\mathbb Q_3$/$\mathbb Q_2$-irreducible critical families; an exact tie-corrected face law.
>   - §148.3: a deterministic factorization census through $S=16$, a nonzero simultaneous resultant false positive, and a bounded-discrepancy critical-line primitive family with both resultants zero, $D\nmid Q$, and rational cycle minima above any floor.
> - Both proposed exclusion tests stop at Gate 0. **[H] No positive engine survives against the frozen statement.**

[P] means an informal proof, [C] an exact finite certificate, [R] a localized repository statement and [H] an unresolved claim or proposed implication. A tag governs the following paragraph, proof, display or table until superseded. Logarithms without a subscript are natural. No result has Lean status. Erratum and note labels (`E1`–`E4`, `M1`–`M9`) refer to the Referee Certification Record at the end.

**[P] Abstract.** First descent modulo any fixed $m\ge2$ needs exponentially many states in the digit length, in every base and either digit order. A matrix of forced finite descents witnesses the obstruction even if the values on all failures are free. The unary descent graph and the equal-length parity graph are both outside the context-free languages. The one-sided base-six map has entropy $\log 2$, though the shortcut cannot be a single local step on raw digits. On the algebraic side, the dual Newton polygons share a chain with reciprocal root valuations and a calculable correction for ties in its random face count. Sublinear parity discrepancy yields circular root limits. Even on the exact critical line, bounded-discrepancy primitive words can make both resultants zero with exponentially large reduced denominator and rational minimum above any prescribed floor.

**[C]** The finite tests include minimal automata, exact factorization counts through period 16, and a primitive word where even two nonzero resultants together give a false positive for cycle divisibility. Every displayed numerical panel below is a literal certificate file, identified by SHA-256. The final base-six automaticity panel uses a separately regenerable exhaustive census.

**[H] Scope.** No proof or disproof of Collatz, no Lean contribution, and no asserted priority. The sharp exponent for prefix automaticity and optimal random angular discrepancy remain unresolved here. The residue census uses $m=2$ for the full comparison and includes smaller auxiliary panels. Theorems marked [P] have arguments here. [C] refers to exact computation, [R] to a specified existing input, and [H] to an unresolved step or proposed test. Statements within a marked proof inherit its tag.

## Target and conventions

**[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), definitions `step`, `iter`, `Conjecture`]** The frozen target is that every positive natural reaches 1 under even halving and odd $3n+1$. **[C]** The replay checks its SHA-256 against `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.

**[P]** Use $T_{q,d}(2u)=u$, $T_{q,d}(2u+1)=qu+(q+d)/2$, with $T=T_{3,1}$. Each shortcut odd step combines two standard steps. The skipped value is even, so no hit of 1 is lost. First strict descent $\sigma(n)=\inf\{s\ge1:T^s(n)<n\}$ uses shortcut time and $\inf\varnothing=\infty$. If all $n>1$ descend, strong induction gives the target. A least counterexample would therefore never descend. $I_k=T^{-k}(1)$ is an exact-time preimage level, which can include earlier hits.

Use chronological words $w$ of length $S$, with $K$ ones at $0\le i_1<\cdots<i_K<S$. Write $K_t$ for the count strictly before time $t$. For $K>0$ set
$$
R_w(z)=\sum_{j=1}^K3^{K-j}z^{i_j},\qquad
P_w(t)=\sum_{j=1}^K2^{i_j}t^{K-j},\qquad Q_q=\sum_{j=1}^Kq^{K-j}2^{i_j}.
$$
Then $Q=Q_3=R_w(2)=P_w(3)$. Induction gives $2^S T_{q,d}^S(n)=q^K n+dQ_q$ on the word, since each odd step multiplies the running offset by $q$ and adds $d2^i$. The parity bijection proved below implies that for $T$ a positive cycle realizing $w$ exists precisely if $D=2^S-3^K>0$ **and** $D\mid Q$. Indeed $x=Q/D$ satisfies the parity-class congruence $3^K x+Q\equiv0\bmod 2^S$ which has a unique solution class, and then returns to itself. Primitivity means no shorter repeating block. It forces least period $S$. Pure zeros only halve and give no positive cycle. Unless indicated, logs are natural.

## Gate 0. Two proposed exclusion tests

**[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–2 and [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2, elimination filter through Test 171]** The existing basin-automaticity and raw locality barriers constrain the interpretation of this work. The calculations address the two specified languages and word polynomials. No previous engine is being advanced as a new route.

**[P] Encoder.** A least failure $x>1$ yields arbitrarily long surviving digit and parity prefixes on its trajectory. A positive cycle based at its minimum also gives $Dx=Q$ and hence $D$ divides both resultants by the adjugate argument of §148.3. The first encoder includes escape, the second only cycles.

**[H] Proposed impossibility A.** For some fixed $\epsilon>0$, extract more than $b^{(1+\epsilon)L}$ distinct continuation functions at a cut after $L$ digits from a single failure. The elementary upper bound is $b^L$. Gap 1 is the passage from one survivor to that much branching. Gap 2 is forcing the passage to depend on integer carries and the exact offset $+1$.

**[H] Proposed impossibility B.** Obtain $\log\gcd(D,\mathcal R,\mathcal P)\le\log D-c S$ with $c>0$ on the relevant large primitive minimum words. The two gaps are nonvanishing and saving at the marked evaluation. Even $D>0$ does not guarantee either for general primitive words. Also a uniform linear saving requires $\log D\ge c S$ in its domain.

**[P] Disposition.** A single failure supplies no such collection by the encoding itself. In fact §147.3 gets large memory entirely on *finite* descents. Neither mere growth nor counting carries can detect the exceptional output. B loses the marked point and both determinants can vanish, including for bounded-discrepancy words. The examples refute the broad algebraic tests. They do not settle a theorem restricted to actual high minima. No proposed exclusion passes Gate 0. The remaining work is permanent theory, exact controls, and red-team checks.

### Five executable controls

**[P]** For the first three controls the parity bijection and digit construction use oddness, and the return equation is $(2^S-q^K)x=dQ_q$. On $3x-1$ the sign of $D$ flips while the digit trace count survives. On $3x+5$ the factor five can clear a rational denominator, which a norm ignoring the marked evaluation cannot track. On $5x+1$ even the exact unit offset does not suffice to select the multiplier. For the fourth control encode polynomials over $\mathbb F_2[z]$ by bit masks. Division by $z$ is a right shift after applying the odd numerator $(1+z)x+d$ or the even numerator $x$. Addition is XOR. The same induction gives $(z^S+(1+z)^K)x=d\sum(1+z)^{K-j}z^{i_j}$. Thus parity coding survives without ordinary carries. For the fifth, start at 7 and on the resulting ray use $d(x)=1$ if $3x+1\equiv2\bmod4$ and $7$ otherwise. Use one elsewhere. Every iterate stays odd and exceeds $3x/2$, so the number of changed inputs below $X$ is $O(\log X)$. The offset becomes a weighted sum with a distinct $d(x_i)$ at each odd position. Only a proof requiring the same offset throughout can rule out this substitution on that ground.

**[C]** The first rows give multiplier, offset, start, word, signed denominator, word value and gcd. Polynomial rows give mask, distinct eight-bit codes and cycle representatives from positive masks below 64. The sparse row gives steps, edits and final bit length. The two-edit row checks an additional planted cycle: offset $7$ at the two odd inputs $5$ and $11$ closes $5\to11\to20\to10\to5$ (`M3`). Final rows check all length-12 parity classes and affine identities. The digit and determinant panels below further test the proposed invariants.

[C] `controls.txt` · SHA-256 `d0fa9dbfa114de68763f2b1d79add92a21efd813114a65aef8a63f74ad642302`

```text
3 1 1 10 1 1 1
3 -1 5 110 -1 5 1
3 -1 17 11110111000 -139 2363 139
3 5 187 111111011101101001011110000 5077565 189900931 1015513
5 1 13 1110000 3 39 3
5 1 17 1100100 3 51 3
F2 13 256 [1, 13]
F2 31 256 [1, 31]
F2 35 256 [1, 7, 13, 35]
sparse 512 245 303
two edits 5 11 20 10
parity 3 1 4096
parity 3 -1 4096
parity 3 5 4096
parity 5 1 4096
```

## 147.1. What the digit system computes

**[P] No raw local rule.** Write $b=2q$, with $(q,d)=(3,1),(3,-1),(3,5),(5,1)$, and odd rule $(qn+d)/2$. For arbitrarily large $r$, the inputs $2b^r$ and $2b^r+1$ agree in every fixed neighborhood of digit $r$. Their output digits there are $1$ and $q$. This disproves a single bounded-radius step on raw digits, even with an end symbol and even without translation invariance. The proposed full-shift CA is therefore undefined. The next constructions distinguish spatial computation time from iterations of the arithmetical map.

**[P] Exact finite-string computation.** Digits $a_i$ start at the units, with zeros above the input. In one layer form $u_i=\lfloor a_i/2\rfloor+q(a_{i+1}\bmod2)$. These are digits of $\lfloor n/2\rfloor$, by splitting each digit into twice its quotient and its remainder. Send a token from the units carrying $p=a_0\bmod2$ and initial carry $c_0=(q+d)/2$. At cell $i$, if $p=0$ write $u_i$ and forward the even token. Otherwise write $(q u_i+c_i)\bmod b$ and forward $c_{i+1}=\lfloor(q u_i+c_i)/b\rfloor$. Freeze written cells. This nearest-neighbor algorithm uses a finite alphabet (subsequent carries at most $q$), terminating after one extra zero digit. Summation telescopes to the desired odd answer. If $c_0<q$, all subsequent carries are just $\lfloor u_i/2\rfloor$. Thus after broadcasting parity the branch layer is local in this case. For $d=5$ the initial carry is $4$, and an unbounded carry chain is possible, e.g. successive $u_i=5$ maintain carry $3$ after the first.

**[P] One-sided dynamics.** On infinite unit-first digit strings, identified with compatible residues modulo $b^j$, apply the same arithmetic to define $F_b$. An output prefix of length $j$ depends on at most $j+1$ digits. Congruences modulo $2^j$ and $q^j$ uniquely specify each prefix since the moduli are coprime. The map is continuous but does not commute with the digit shift. For instance the two inputs in the first paragraph become identical after dropping their units digits, while their images still differ above that cut. Each $y$ has even preimage $2y$ and precisely one extra preimage $(2y-d)/q$ if $2y\equiv d\pmod q$. Division here is unique by compatible residues, and the latter quotient is odd. There are no forbidden output blocks at any length. Among length $j+1$ windows giving a fixed $j$-prefix ($j\ge1$), the even branch contributes $q$ choices and the odd one contributes $q^2$ if allowed, by solving the congruences modulo $2b^j$. For finite nonnegative configurations require additionally $2y\ge d$ on the odd branch. Distinct finitely supported strings can have identical images (take $y=(q+d)/2$). The finite-difference pre-injectivity property fails. The shift-commuting full-shift theorem has no application.

For $k$ steps, count words of length $k$ for which $q^K\mid 2^k y-dQ_q(w)$, where $Q_q$ replaces $3$ by $q$ in $Q$. Each gives one preimage by division, with nonnegativity imposed for finite strings. Indeed modulo $2^k$ the equation determines precisely the required parity class by the parity bijection, whose proof below works for any odd multiplier and odd offset.

**[P] Entropy.** A time trace of the first $j\ge1$ digits at times $0,\ldots,n-1$ has exactly $q^j2^{j+n-1}$ possibilities. The two residues modulo $q^j$ and $2^{j+n-1}$ suffice since the parity selects each step, division by two is invertible modulo $q^j$, and at most one binary digit is lost per step. Conversely the trace gives the initial $q$-residue, the first $n-1$ parities, and the final residue modulo $2^j$. Inverting steps on the binary coordinate recovers one extra bit each time by oddness of $q$. Prefix covers suffice in the definition of topological entropy since they refine every open cover at some finite depth (otherwise a nested sequence of bad prefixes would have a limit point in an open member). Taking $n^{-1}$ times the log and passing to the limit gives exactly $\log 2$ for all four systems.

### Minimal streaming machines

**[P] Timing matters.** Here $T=T_{3,1}$. In bases $2,6$ the least-significant-first convention is an infinite zero extension for naturals, with $k$ initial blanks followed by one output digit per letter. This is a Mealy machine with an explicit latency symbol. Strict synchronous Mealy evaluation is impossible for $k>0$. Indeed $0$ and $b^k$ have identical first $k$ digits but their outputs differ modulo $b$ since $T^k(b^k)=(b/2)^k$. Positive witnesses can be obtained by adding $2b^{k+1}$ to both. In base $3$ no bounded latency suffices. At any prescribed ternary depth impose a common zero prefix and choose the binary classes by coprimality, one giving $k$ even steps and the other ending in an odd step. The outputs modulo three are $0$ and $2$.

A strict digit-for-digit machine on canonical strings also fails in all bases because lengths change. In bases $2,6$ even deterministic subsequential computation (words on transitions, bounded final output) fails MSB-first. Take $n=b^r$ and $n+2^k-1$ for $r>k$. They share all but boundedly many digits. Their images have ratio tending to $3^k$ (larger over smaller). A finite machine must already have emitted all but boundedly many digits at the common cut. The relative width of a common output cylinder tends to zero, so the limiting ratio would be a power of $b$ after passing to a subsequence with fixed length difference. This is impossible.

**[P] Exact minimal delayed count in bases $b=2,6$.** Write $l=b/2$ and $J_i(r)$ here for the number of odd steps among the first $i$ on $r$. Define
$$C_i=\#\{(J_i(r),T^i(r)):0\le r<2^i\}.$$
With the optimal delay $k$ the count is
$$\sum_{i=0}^{k-1} l^i C_i + l^k (3^{k+1}-1)/2=\Theta((3l)^k).$$
Indeed after reading $a<b^i$, $i\le k$, the residual on further high digits $x$ is
$$T^{k-i}(A x+c),\quad A=l^i3^{J_i(a)},\quad c=T^i(a).$$
Here $0\le c<A$ since $T^i(a-b^i)=c-A$ and negatives stay negative. Distinct pairs $(A,c)$ at fixed $i$ give distinct functions. The least limiting slope on residue classes modulo $2^{k-i}$ is $A/2^{k-i}$, attained by choosing all remaining steps even since $A$ is odd. Equality would give equal $A$ and, by evaluating on a minimizing class, equal $c$. Levels before $k$ have different blank counts. Writing $a=r+2^i u$ shows the intercepts for each fixed weight are disjoint copies translated by $3^{J_i(r)}u$, $0\le u<l^i$, giving the first sum.

After the delay, digit $d$ outputs $(Ad+c)\bmod b$ and replaces $c$ by $\lfloor(Ad+c)/b\rfloor$. Every weight from zero to $k$ occurs. For any such $A$, every intercept from zero to $A-1$ occurs by taking $s$ further digits of value $u$, since $\lfloor(Au+c)/b^s\rfloor$ sweeps this interval without skips when $b^s>A$. This gives the second sum and proves minimality by residual distinction. Use $C_i\le2^i$ for the asymptotic.

**[P] Ternary MSB exception.** For canonical positive strings use partial deterministic subsequential machines with domain exactly those strings, omitting the sink. The exact count is given by the following finite recurrence and is $\Theta(2^k)$. Put $M=2^k$. For $n=Mx+r$,
$$T^k(n)=3^{J_k(r)}x+T^k(r),\qquad 0\le T^k(r)<3^{J_k(r)}.$$
Divide the input by $M$ in base three with ordinary long division, suppressing leading quotient zeros. Keep the remainder and whether the quotient has started. At end append $T^k(r)$ written in exactly $J_k(r)$ trits if started, otherwise canonically. There are $M$ started states, $M-1$ positive unstarted states and a special initial state. These are reachable via $M+r$, $r$, and the empty input. Different started remainders require different states even after output redistribution. For a fixed continuation length $s$ with $3^s>M$, choose the continuation value to give remainder zero on one and nonzero on the other. The remaining output lengths $s+J_k(r')$ differ with sign reversing when the other remainder is targeted. Output already emitted can only give a constant difference.

For the exact recurrence, take at each noninitial state the longest common prefix of its final word and its transition words followed by the children's current prefixes, starting from the final word and iterating to stability. This computes the common prefix over all completions by induction on depth, since the finite candidate lengths decrease. Remove this prefix from the final word and from each transition word extended by its child's prefix, leaving the initial prefix empty. These normalized outputs telescope and realize the same mapping. Partition states by normalized final word and iteratively refine by the triples of transition outputs and child classes until stable. Equal classes give the same normalized function by induction. Conversely the normalized function determines each outgoing word as the common prefix on completions through that edge, and then determines the child function by stripping the word. Moreover any other machine reaching the same state at two prefixes would give the same functions after common prefixes are stripped. The initial state is unique by its domain. This proves the recurrence minimal.

**[C] Digit certificate.** The first lines count length-two targets by number of length-three preimages and check the finite token algorithm on every four-digit input for all controls shown. The next panel gives blank-emitting states, running states and totals. The last panel gives canonical ternary subsequential sizes.

[C] `digits.txt` · SHA-256 `166323ddc68437830e1ff7d5d4081dd0b66316d44b00dbfaa76c197d30478604`

```text
q,d,targets by fiber over next digit 3 1 [(3, 24), (12, 12)]
q,d,targets by fiber over next digit 3 -1 [(3, 24), (12, 12)]
q,d,targets by fiber over next digit 3 5 [(3, 24), (12, 12)]
q,d,targets by fiber over next digit 5 1 [(5, 80), (30, 20)]
k warm2 run2 total2 warm6 run6 total6
1 1 4 5 1 12 13
2 3 13 16 7 117 124
3 7 40 47 43 1080 1123
4 14 121 135 232 9801 10033
5 26 364 390 1204 88452 89656
6 47 1093 1140 6307 796797 803104
7 85 3280 3365 34009 7173360 7207369
8 154 9841 9995 184912 64566801 64751713
9 281 29524 29805 1018159 581120892 582139051
10 516 88573 89089 5643664 5230147077 5235790741
ternary MSB, k=1..10 3 6 10 20 38 74 141 276 538 1062
```

## 147.2. Finite horizons and infinite graphs

### [P] Minimal complete automata for descent, inverse levels and admissibility

Use canonical **positive** base-$b$ representations. A complete DFA rejects every malformed word including the empty word. M reads most significant digit first and L reads least significant digit first. Write $S_k=\{\sigma=k\}$, $U_k=\{\sigma\le k\}$ and $I_k=\{n:T^k(n)=1\}$, where $I_k$ may include earlier hits. Put $\alpha=\log_2 3$, $\rho=1/\alpha$, $c_j=\lceil\rho j\rceil$. Write $W_k$ for length-$k$ parity words whose first $j$ letters contain at least $c_j$ ones for every $j\le k$, and $A_k$ for numerals giving such a word. Let $K_j$ count the first $j$ parities that equal 1. All parity words are realizable. Indeed for $n=a+2^j r$, $0\le a<2^j$, induction by taking the same branches gives the same first $j$ parities and
$$T^j(n)=T^j(a)+3^{K_j}r.$$
Taking $r=0,1$ toggles the next parity, giving bijectivity by induction.

**Period and finite defects.** Replace actual first descent by the first $j$ with $3^{K_j}<2^j$. This gives a periodic Boolean function $f$ for each of $S_k,U_k$ and leaves $A_k$ unchanged. The formula $2^jT^j(n)=3^{K_j}n+Q_j$ has $0\le Q_j\le 3^j-2^j$ by induction (the largest update is $3Q_j+2^j$). Thus for $n>3^k$, all comparisons agree and the symmetric difference $E$ on positive inputs is computable by a finite scan.

Call $h$ active if $c_h=c_{h-1}+1$. The only possible first slope drops are active. At active $h$, writing $a=\lfloor\rho h\rfloor$, the word $1^a0^{h-a}$ first drops at $h$, and changing only the last digit to 1 prevents that drop. Hence $S_h$ in the slope model has least period $q=2^h$ by the toggling argument. A smaller period would give period $q/2$ by taking a gcd of periods. For $U_k,A_k$ use the last active $h\le k$ and the same witness. Here $h\ge k-1$ because $2\rho>1$ prevents consecutive inactive steps. For inactive $S_k$ the slope model is empty, leaving a finite language.

**Exact bounds by residuals.** A prefix determines its set of accepting continuations. Distinct such sets require different states. Conversely appending a digit acts on these sets by left quotient and the empty continuation tests acceptance. Thus counting distinct residuals gives matching upper and lower bounds. For an arbitrary $k$ the following finite formulas apply. Let $P(E)$ count distinct nonempty prefixes of the exception numerals in the chosen order. For nonconstant $f$ let $D$ denote the state count with no exceptions. Inserting $E$ changes the count by at most $P(E)+1$ since only those prefixes and the initial residual can change. In fact the M count is at least $D$ because each residue has arbitrarily large representatives. Exact counts including defects can always be obtained by retaining the unaffected residuals and toggling the finite sets of suffixes from $E$ on affected prefixes. For $f=0$ use the finite trie below.

* M has separate initial and dead states. Every ordinary residue can be continued to acceptance even after a zero digit, by taking a sufficiently long suffix. For $b=2,6$,
$$
D=2+\#\left\{\big(f(b^j r+d)\big)_{0\le j<h,\ 0\le d<b^j}:0\le r<q\right\}\le q+2.
$$
Longer suffixes erase the prefix modulo $q$. For $b=3$, $D=q+2$ because any two residues have nonzero translated difference $3^j(r-r')\bmod q$ and $3^j\ge q$ allows every suffix residue. No such difference is a period. A sole exception at 1 then adds exactly one M state in base 3, as all nonempty continuations of that prefix still identify residue 1 uniquely.
* L after $\ell$ digits with value $r$ has the key
$$
\left(\epsilon,\ y\mapsto f(r+b^\ell y)\right),
$$
where $\epsilon$ records acceptance at that prefix and $y$ runs over positive integers. Every nonempty continuation must itself be a canonical L numeral. These keys are exact, with the empty prefix included at $\ell=0$. For $b=2,6$ take $0\le\ell<h$, $0\le r<b^\ell$, and add all three saturated keys (constant zero with rejection, constant one with either flag). They occur at sufficiently long lengths by varying the last digit and the lower digits independently. Hence $D\le 3+2\sum_{\ell<h}\min(q,b^\ell)$. With defects, toggle the flag as needed and the positive arguments $y$ with $r+b^\ell y\in E$. The periodic part is still identified by arbitrarily large $y$. Lengths beyond both $h$ and the longest exception need only the three saturated keys.

**Ternary L law.** Put $s=\sum_{r<q}f(r)$. The exact defect-free count for all three nonconstant slope predicates is
$$
D=(q+s)\,2^{\max(0,h-4)}.
$$
All these states survive finite defects, and a sole deletion at 1 adds exactly one L state in base 3. Indeed $\ell$ can be arbitrarily large for each multiplier $m=3^\ell\bmod q$, each residue $r$ and either choice of zero or nonzero last digit. Thus all functions $f(r+my)$ occur, with both flags exactly when $f(r)=1$. Translation gives disjoint orbits of size $q$, each with $s$ additional flags. The empty prefix introduces no new key, and the deletion at 1 could change only its own flag and the initial function on positive arguments. The changed flag is already available. The initial function with one value changed is no longer periodic, giving exactly one new residual.

To count translation orbits, let $H$ be the set of multipliers in $\langle 3\rangle\bmod q$ for which some translation makes $x\mapsto mx+t$ preserve $f$. This is a subgroup, the translation being unique by least period. The number of orbits is $|\langle3\rangle|/|H|$. For $h\ge3$, $|\langle3\rangle|=2^{h-2}$ because $3^2-1$ has 2-adic order 3 and every subsequent squaring increases it by one. Every multiplier preserving $f$ up to translation preserves the slope set $S_h$. This set consists of the residues where flipping $q/2$ changes the value, on the side indicating a drop. The earlier decisions are identical on such pairs.

For $h\ge4$ all predicates are constant outside $x\equiv3\bmod4$ since the first two parities must both be odd to survive. For $h\ge5$ the four multipliers $m\equiv1\bmod q/4$ form the order-four subgroup by the same squaring computation. Taking $t=m-1$ fixes every $x\equiv3\bmod4$ and preserves its complement. If $h\ge7$ and $H$ were larger, it would contain an order-eight $m=1+u q/8$ with $u$ odd. Its affine lift has eighth power the identity by uniqueness, hence $q/8\mid t$ since $1+m+\cdots+m^7$ has 2-adic order 3 by factoring into $1+m$, $1+m^2$, $1+m^4$. The map preserves residues modulo 8, acting by a constant increment on each. A nonzero increment generates the shift by $q/2$, impossible in any class meeting $S_h$. Thus every member of $S_h$ must solve $ux+t/(q/8)=0\bmod8$. But both parity prefixes $110$ and $111$ extend to $S_h$ by adding ones to reach $a$ then zeros to length $h$, giving two distinct classes. For $h=5$ the slope set $S_5=\{11,23\}\bmod32$ follows from $11010,11100$. Multiplication by 3 fails to preserve their difference up to sign. For $h=4$ the slope set is the singleton $3\bmod16$, fixed by centering every odd dilation at 3. For $h=1,2$ centering at the unique drop residue also works. These exhaust small active indices and prove the asserted orbit factor.

**Exponential lower bounds even after all defects.** For either direction the state count is at least the complex rank of each matrix of membership on numbers $b^\ell r+d$ with $0\le d<b^\ell$ and arbitrarily large positive $r$. M must distinguish its different rows, L its different columns. Taking $r$ large erases all finite defects. For $b=6$ use $\ell=\lceil h/\log_2 6\rceil$. Put $H=2^{h-\ell}$. Pick $a_0<2^\ell$ so that $g(y)=f(a_0+2^\ell y)$ has least period $H$ using a top-bit witness. Take $d=a_0+2^\ell c$ for $0\le c<H$, possible since $3^\ell\ge H$. The entries are $g(3^\ell r+c)$. Taking all $H$ row residues yields $H$ distinct rows and $H$ distinct columns.

For $b=2$ and $h\ge6$, take $\ell=\lfloor(h-4)/2\rfloor$, $w=c_\ell$, $H=2^{h-\ell}$. At least $\binom{\ell}{w}/\ell$ prefixes of weight $w$ survive. Rotate each word to start just after a minimum of $\ell K_j-wj$. This gives a surviving prefix with at most $\ell$ preimages. The corresponding $d<2^\ell$ have carries
$$
y_d=T^\ell(d)=\frac{3^w}{2^\ell}\left(d+\frac{Q_\ell}{3^w}\right),\qquad 0\le Q_\ell/3^w\le\ell,
$$
since $2^{i_j}\le3^{j-1}$ by the slope condition before the $j$th one. A carry can occur at most $\ell+1$ times. Also $0\le y_d<3(2^\ell+\ell)\le H/2$. Keep one prefix per carry.

Once the prefix survives with this weight, every remaining slope comparison is determined by the parity trajectory from $y_d+3^w r$. Thus the matrix entries are $g(y_d+3^w r)$ for a common Boolean function $g$ of period $H$. This is its least period since one can append $a-w$ ones then zeros to length $h$ to force the first slope drop at $h$, or flip the last bit to prevent it. These extensions exist since $w\le a$ and $\ell-w<h-a$. As before the last flip is a shift by $H/2$ in the tail input.

Every odd Fourier coefficient of $g$ is nonzero. Indeed $X^{H/2}+1$ is irreducible over the rationals. After translating by 1 it is monic, reduces to a pure power modulo 2 and has constant 2. In any monic rational factorization the factors are integral (clear denominators to primitive polynomials, whose product stays primitive by reduction modulo each prime), hence two positive-degree factors would have even constants, a contradiction. Vanishing at a primitive $H$th root would therefore force the two halves of the coefficient vector of $g$ to agree. For a linear dependence among the columns take all row residues, permute by $3^w$, and sum against each odd character. Translation multiplies the sum by the corresponding phase. Thus the polynomial of the dependence, with exponents $y_d$, vanishes at all $H/2$ odd powers of a primitive root. Its degree is smaller, proving independence. This gives at least
$$
\frac{\binom{\ell}w}{\ell(\ell+1)}
    =2^{\mathcal H(\rho)h/2-O(\log h)}
$$
states, where $\mathcal H(x)=-x\log_2 x-(1-x)\log_2(1-x)$. Indeed for large $\ell$, at probability $w/\ell$ the binomial mass at $w$ is maximal by consecutive ratios, so lies between $1/(\ell+1)$ and 1, and $\mathcal H(w/\ell)=\mathcal H(\rho)+O(1/\ell)$. In particular both orders in every requested base have $2^{\Theta(k)}$ complexity for $U_k,A_k$ and along active $S_k$, since the defect bound also gives an exponential upper bound.

**Raw parity and finite levels.** For $W_k$ the exact count in either order is
$$
1+\sum_{\ell=0}^k(1+\min(\ell,c_k)-c_\ell).
$$
At a cut after $\ell$ letters the possible surviving weights run from $c_\ell$ through $\ell$ (put ones first). A suffix requires at least $\max_{0\le j\le k-\ell}(c_{\ell+j}-u_j)$ previous ones, where $u_j$ counts the ones among its first $j$ letters. All thresholds from $c_\ell$ to $c_k$ occur by using zeros then ones. Hence the comparison matrix has the displayed summand as both its number of distinct nonzero rows and its number of distinct nonzero columns. Different cuts have different remaining word lengths. Zero rows and columns give the common dead state. For $I_k$ the largest member is $2^k$ since $T(x)\ge x/2$. With $d=1+\lfloor\log_b 2^k\rfloor$ the count lies between $d+2$ (longest word and dead state) and $2+\sum_{j=1}^d\min(b^j,|I_k|)$ by the prefix trie. The exact formula for any finite language is one plus the number of distinct nonempty sets of completing suffixes among its prefixes. Equivalently intern identical tuples of the acceptance flag and child IDs from the leaves upward, using one common missing-child ID.

**[C] Complete census for horizons 1 through 14.** The program checks the first $2^k$ positive representatives for $k=1,\ldots,14$ and verifies that only $n=1$ at $k\ge2$ differs from slope first descent within the horizon. On each progression every affine difference $T^j(n)-n$ with slope below zero decreases, and nonnegative slopes cannot produce descent. For $n\equiv1\bmod4$ and $n>1$ descent occurs at 2. This certifies the infinite extensions. The computation uses exact tuple refinement in the two even bases, and checks the ternary subgroup size by testing generators for successive subgroup orders $2,4,\ldots$ via cyclic sequence matching. A match means that the multiplier preserves the predicate up to translation. The table reports M and L consecutively in bases 2, 3 and 6 for each numeral language, followed by $W_k$ in time and reverse order. All counts include rejection states when reachable.

[C] `dfa.txt` · SHA-256 `c99f6377b4ab68a6888815f9f1437462ba80e9ec56c4ea19680c017c029dad60`

```text
k | S(2M 2L 3M 3L 6M 6L) | U(same) | I(same) | A(same) | W(time reverse)
1 | 4 4 4 3 4 4 | 4 4 4 3 4 4 | 4 4 3 3 3 3 | 4 4 4 3 4 4 | 3 3
2 | 5 5 7 6 5 7 | 5 5 7 8 5 7 | 5 5 4 4 3 3 | 5 5 6 5 5 6 | 4 4
3 | 1 1 1 1 1 1 | 5 5 7 8 5 7 | 6 6 4 4 4 4 | 5 5 6 5 5 6 | 5 5
4 | 7 7 18 17 10 15 | 8 7 19 30 11 15 | 7 8 5 5 4 4 | 7 7 18 19 10 14 | 7 7
5 | 12 10 34 68 17 23 | 13 10 35 121 18 31 | 8 9 6 6 5 5 | 12 10 34 72 17 30 | 9 9
6 | 1 1 1 1 1 1 | 13 10 35 121 18 31 | 11 12 8 9 6 6 | 12 10 34 72 17 30 | 10 10
7 | 20 15 130 1048 44 67 | 24 15 131 1945 45 85 | 14 15 9 12 9 9 | 23 14 130 1128 44 86 | 13 13
8 | 39 22 258 4208 91 134 | 38 25 259 7889 92 155 | 17 18 12 15 11 11 | 37 24 258 4400 91 156 | 16 16
9 | 1 1 1 1 1 1 | 38 25 259 7889 92 155 | 20 21 16 20 13 14 | 37 24 258 4400 91 156 | 17 17
10 | 85 34 1026 66304 257 320 | 88 38 1027 126977 258 405 | 27 26 20 24 19 19 | 87 43 1026 69632 257 424 | 21 21
11 | 1 1 1 1 1 1 | 88 38 1027 126977 258 405 | 34 32 25 30 25 26 | 87 43 1026 69632 257 424 | 22 22
12 | 210 67 4098 1056256 846 934 | 209 75 4099 2039297 850 1121 | 38 38 31 42 31 33 | 208 82 4098 1106432 849 1182 | 27 27
13 | 526 109 8194 4237824 1994 1636 | 501 118 8195 8200705 1994 1991 | 42 42 41 58 37 39 | 500 129 8194 4382208 1993 1986 | 32 32
14 | 1 1 1 1 1 1 | 501 118 8195 8200705 1994 1991 | 49 50 49 76 47 51 | 500 129 8194 4382208 1993 1986 | 33 33
```

### The inverse tree and what its regularity would mean

**[R: [`Collatz/Theory/CobhamTheorem.lean`](../../Collatz/Theory/CobhamTheorem.lean), lines 1120–1124, `conjecture_iff_kAutomatic_unconditional`; [`Collatz/Wave14/DilationInvarianceAndAutomaticity.lean`](../../Collatz/Wave14/DilationInvarianceAndAutomaticity.lean), lines 40–45 (`kKernel`, `IsKAutomatic`); [`Collatz/Wave14/Wave14RedTeam.lean`](../../Collatz/Wave14/Wave14RedTeam.lean), lines 836–844 (`collatzInd_eq_true_iff`, `conjecture_iff_collatzInd`)]** For every $b\ge2$ the finite $b$-kernel condition on the indicator of positive starts reaching one under the frozen map is equivalent to the frozen conjecture. This is a Lean-checked input from the existing library, carries no external-review flag, and has an end-of-file `#print axioms` audit. The declarations, their hypotheses and the cited line numbers were inspected. No new kernel run is claimed here.

**[P] Consequence.** For this particular tree in each base the proposed equivalence is true, and either condition would imply that the complement in the positive integers is empty. Indeed a regular canonical language has a regular MSB-first presentation in either case. To reverse a DFA track the set of states from which the suffix read so far in reverse leads to acceptance, initializing with the accepting states and taking inverse images. Ignore leading zeros with a fresh nonaccepting initial state. For a kernel section $f(b^j n+r)$, feed $n$ then the padded $j$ digits for $r$. The suffix just replaces the accepting subset of a fixed finite machine. There are finitely many subsets, giving the cited hypothesis. Conversely the conjecture gives every canonical positive numeral. A finite union of progressions has a regular presentation by tracking residues and finitely many thresholds (track the value capped at the largest threshold), so its complement on canonical positive numerals does too. This last implication works also for singleton exceptions. The equivalence is special to the basin. For instance powers of $b$ have a regular numeral language and are neither finite nor eventually periodic by their unbounded gaps.

### [P] Two graph obstructions that hold before any global descent theorem

Use canonical positive numerals. A pair means either a synchronous convolution with the shorter tape padded to the length of the longer one, or the two strings separated by a single `#`. The results hold for either digit order and for either end chosen for padding. Write $\Phi(n)_i=T^i(n)\bmod 2$ starting at $i=0$. **Definitions (`E3`).** $\Gamma_\sigma^{(b)}$ is the graph $\{(n,1^{\sigma(n)}):n\ge2\}$ of first descent, written as the canonical base-$b$ numeral of $n$ paired with $\sigma(n)$ in unary. $\Gamma_\Phi$ is the *equal-length binary parity graph* $\{(n,\Phi(n)_0\cdots\Phi(n)_{L-1}):n\ge1\}$, where $L$ is the length of the canonical binary numeral of $n$. The infinite sequence $\Phi(n)$ is truncated to the input length, and the input base is two. Both $\Gamma_\sigma^{(b)}$ for **every** $b\ge2$ and $\Gamma_\Phi$ are non-context-free, hence nonregular. Indeed a DFA gives a grammar with one variable per state, one production $A\to aB$ per transition, and empty productions at accepting states.

**Proof of the grammar facts used below.** Give each terminal of a context-free grammar weight zero or one. For $v$ variables and maximum production length bounded by $B\ge2$, a derivation tree of weight $>B^v$ has a path to a positive leaf with at least $v+1$ branching nodes that each have two or more positive children. This follows by deleting zero-weight subtrees and suppressing nodes with a single surviving child. Choose a path maximizing that count. Among its last $v+1$ such nodes a variable repeats. The upper occurrence has weight at most $B^{v+1}$ by maximality. Iterating the intervening derivation adds a fixed weight $d$ with $1\le d\le B^{v+1}$ per copy, since at least one side branch was positive. In particular the attainable weights are ultimately periodic. Beyond $B^v$, membership persists on adding $\operatorname{lcm}(1,\ldots,B^{v+1})$, so each residue class eventually stabilizes.

The weights with **infinitely many distinct words** are also ultimately periodic. They are precisely the weights admitting a tree in which some variable occurs above itself with zero total weight and positive total terminal length in the intervening side branches. Such a pair permits arbitrary length growth at fixed weight. Conversely at fixed weight $k$ take arbitrarily long words and use the same branching argument with ordinary terminal length. At most $k$ of the branching nodes along a path have positive weight off the path. Removing these nodes from the ordered list leaves at most $k+1$ runs, one of arbitrarily large size, giving the required pair. The property is enforceable by a finite annotation of each variable. Record whether its yield has length zero and whether it has weight zero, the set of variable labels reachable below it (including itself) along paths with zero weight off the path, each label paired with a bit for positive length off the path, and a flag that the desired repeated pair has occurred. Propagate child entries across an edge only if all siblings have weight zero, updating the length bit by logical OR. Add the current label with bit zero. Set the flag if a child has it or the current label occurs with bit one. All tests use only the production and child annotations, so making copies of variables for the finitely many annotations and requiring the root flag gives another context-free grammar. Apply the first weight argument to this grammar.

**First descent.** Give a symbol weight one just when it supplies a unary output letter, counting only letters after the separator in the separated encoding (use disjoint input and output alphabets by marking the two phases). Phase markings and regular restrictions used here and below preserve context-freeness. Annotate each variable with the entry and exit states of the finite automaton scanning its yield, requiring matching intermediate states at every production and testing the initial and final states at the root. This also allows relabeling letters by their phase.

Put $\alpha=\log_2 3$. The weights with infinite fibers are exactly
$$
\{1\}\ \cup\ \{\lceil\alpha m\rceil:m\ge1\}.
$$
Indeed for fixed $k>1$ infinitely many inputs realizing $k$ give arbitrarily large inputs with the same length-$k$ parity word. Its last step must be even. With $m$ odd steps the slopes of the affine formulas at $k-1$ and $k$ are $3^m/2^{k-1}$ and $3^m/2^k$. Thus $2^{k-1}<3^m<2^k$ by the first-descent inequalities and impossibility of equality. Conversely fix $m\ge1$, $k=\lceil\alpha m\rceil$, and take $n=2^m r-1$ for arbitrarily large positive $r$ with $3^m r\equiv1\pmod{2^{k-m}}$. These exist since $3$ is odd. The first $m$ steps are odd and end at $3^m r-1$, followed by $k-m$ halvings. Every intermediate slope is greater than one and the last slope is smaller, giving first descent at $k$ for sufficiently large $r$. Even inputs supply $1$. This fiber set has irrational density $1/\alpha$ by direct counting and unique prime factorization. An ultimately periodic set has rational density, a contradiction.

**Parity graph.** Restrict by regular conditions to inputs $10^h1^a$ in most-significant-first order with $h\ge3$, $a\ge1$, and outputs $1^c0^d u$ in time order with $c,d\ge1$ and $u$ a single arbitrary bit. Reverse the relevant pattern if its tape is reversed. Then $n=2^a(2^h+1)-1$, and for $0\le i\le a$,
$$
T^i(n)=3^i 2^{a-i}(2^h+1)-1.
$$
The first $a$ parities are ones and the next is zero. Hence $c=a$, $d=h$ by length. The zero run required before $u$ occurs precisely when $2^h\mid 3^a-1$, equivalently $2^{h-2}\mid a$. For odd $a$ the valuation is one. For $a=2^s r$ with $r$ odd and $s\ge1$, taking the odd power does not change the valuation, $3^2-1=8$, and each further squaring adds one since $3^{2^s}\equiv1\pmod 8$.

Now give every terminal weight one and pump a word with $2^{h-2}>B^{v+1}$ and $a=2^{h-2}$, enlarging $h$ if necessary. Each copy adds fixed nonnegative amounts to $h$ and $a$, determined by the numbers of input zeros and ones. Their sum is positive by equal tape lengths and the fixed separator count, and at most $B^{v+1}$. Increasing $h$ violates $a\ge2^{h-2}$ eventually. Keeping $h$ fixed violates divisibility at the first increment. This proves the second assertion.

## 147.3. A two-sided exponential obstruction

**[P] Theorem.** For every fixed $m\ge2$ and base $b\ge2$, either reading direction needs $2^{\Theta(N)}$ states, even if all non-descending inputs are left unspecified. Write $\rho=\log 2/\log 3$, $\beta=\log_2 b$, $v=v_2(b)$ and $H(x)=-x\log_2 x-(1-x)\log_2(1-x)$. For the minimum DFAO size $A$ agreeing on canonical numerals below $b^N$,
$$
\log_2 A \ge
\begin{cases}
[H(\rho)-1+\rho(1-1/m)]\dfrac{v\beta}{v+\beta}N-O_{b,m}(\log N), &2\mid b,\\
\rho(1-1/m)\dfrac\beta2 N-O_{b,m}(\log N), &2\nmid b .
\end{cases}
$$
The bracket is positive since $1/2<\rho<2/3$ and $H(\rho)\ge H(2/3)>3/4$. An upper bound is $O_{b,m}(b^N/N)$. At every depth of a complete digit trie, merge identical output-labeled suffix trees, filling unused entries arbitrarily. At remaining depth $h$ the count is bounded by the smaller of $b^{N-h}$ and $(m+1)^{(b^{h+1}-1)/(b-1)}$. Sum the first bound for $b^h>cN$ and the second otherwise with $c>0$ sufficiently small. **[H]** The sharp leading exponent and even its existence as a limit are left open.

**[P] Proof of the lower bound.** Let $J_s=\lceil\rho s\rceil$, $e_s=J_s-J_{s-1}$. At every length $s$ the parity bits biject with residues modulo $2^s$. Indeed two lifts separated by $2^s$ of a fixed $s$-prefix have $s$th images separated by the odd integer $3^{K_s}$ by affine iteration. Induction gives the bijection and preservation of the first differing bit.

A prefix with $K_i\ge J_i$ throughout forces strict growth relative to the start at every positive time in it. At its first shortfall $s$, $3^{K_s}<2^s$ and
$$Q_s=\sum_{j\le K_s}3^{K_s-j}2^{i_j}\le s3^{K_s}<s2^s,$$
since $2^{i_j}\le3^{j-1}$ by earlier constraints. Thus on inputs larger than $s2^s$ the shortfall forces $\sigma=s$.

**Even bases.** Split the start into $b^\ell n+a$, $0\le a<2^t$, $t=v\ell$. Keep suffixes with parity counts staying above or on $J$ and ending at $J_t$. At least $\binom t{J_t}/t$ qualify. Rotate any word of that weight just after a minimum of $tK_i-iJ_t$, with at most $t$ preimages. For each,
$$
T^t(b^\ell n+a)=U n+c_a,\quad U=3^{J_t}(b/2^v)^\ell\ \text{odd},\quad
c_a=3^{J_t}2^{-t}(a+Q_t/3^{J_t}).
$$
Here $0\le Q_t/3^{J_t}\le t$, so each carry occurs at most $t+1$ times and all lie in $[0,3(2^t+t)]$. Their number is at least $2^{tH(\rho)-O(\log t)}$ since at parameter $J_t/t$ the binomial mass at $J_t$ is maximal (take consecutive ratios) and hence at least $1/(t+1)$.

Choose a residue $h\bmod m$ least frequent among the times $t+r+1$ with $0\le r<t$ and $e_{t+r+1}=1$. Call such $r$ good if that time is outside residue $h$. There are at least $(1-1/m)\rho t-O(1)$ good positions. Keep one suffix per carry and pigeonhole on all binary digits of $c_a$ outside the good positions, including the bounded number of high digits. The remaining family has size at least $2^{[H(\rho)-1+\rho(1-1/m)]t-O(\log t)}$. Any distinct two carries first differ at a good bit.

Take $s_*>2t$ with $e_{s_*}=1$ and $s_*\equiv h\bmod m$, within $O_m(1)$ of $2t$. Indeed $\rho$ is irrational by unique factorization, and $e_s=1$ on an open phase interval of length $\rho$ for $\{(s-1)\rho\}$. Positive multiples of $m\rho$ form arbitrarily fine finite nets modulo one. Two of the first $L+1$ phases differ by less than $2/L$ around the circle, and repeating their positive index difference traverses the circle with that small step in one direction. The same finite net works from every starting phase.

Prescribe a common parity target $e_{t+1},\ldots,e_{s_*-1},0$ for the tail, corresponding to residue $Y\bmod 2^{s_*-t}$. For each retained suffix solve $U n_a+c_a\equiv Y$ modulo this modulus, choosing the lift
$$ (s_*+1)2^{s_*-t}\le n_a<(s_*+2)2^{s_*-t} .$$
Then *all* crossed inputs $b^\ell n_a+a'$ exceed $s_*2^{s_*}$. On the diagonal first descent occurs at $s_*$. Off the diagonal the first differing bit $r$ flips the prescribed $1$ to $0$, giving first descent at $t+r+1$, outside residue $h$. Thus both rows and columns of the labeled matrix are pairwise distinct. A deterministic machine reading the high part first must distinguish the rows. Reading the low part first it must distinguish the columns, including all $\ell$ digits with internal padding. Each complete input is canonical. Their digit length is at most $\ell+t/\beta+O_{b,m}(\log t)$, giving the bound by taking $\ell$ just below $N/(1+v/\beta)$ with logarithmic slack.

**Odd bases.** Use good positions now at times $r+1$, $0\le r<t$, and $s_*>t$ within $O_m(1)$ of $t$. Take as suffixes all $a<2^t$ supported on good binary positions and $\ell=\lceil t/\beta\rceil$. Solve $b^\ell n_a+a\equiv Y\bmod 2^{s_*}$ with target $e_1,\ldots,e_{s_*-1},0$, lifting $n_a$ into $[(s_*+1)2^{s_*},(s_*+2)2^{s_*})$. In crossed entries the first differing bit again forces the early drop. The digit cost is $2t/\beta+O_{b,m}(\log t)$.

**[P] Corollary.** No completion on missing inputs is automatic. With a finite alphabet encoded by distinct integers (including a separate infinity symbol), the sequence is not $b$-regular either. If the integer module generated by its $b$-kernel (sequences $f(b^j n+r)$ for $0\le r<b^j$) were finitely generated, its rational span would have finite dimension. Finitely many coordinate evaluations separate that span by successively decreasing the kernel dimension. Only finitely many kernel elements are possible over a finite alphabet. They form a least-digit-first machine taking the section $g\mapsto(n\mapsto g(bn+d))$ on digit $d$ and outputting $g(0)$. This contradicts the column bound. $\square$

### Stronger pairwise separation

**[P] Lemma.** With $t$ baseline steps already followed (counts $J_i$), assume that a free integer parameter on the opposite side of a digit cut can prescribe any tail input modulo $2^L$, with the other tail input differing by a fixed nonzero quantity of valuation $r<L-C_m$. Assume also that all complete starts exceed $(t+L)2^{t+L}$. Then the two prefixes are distinguishable.

Indeed prescribe the next $r$ baseline parities, then zero, so that the other trajectory gets one. If $e_{t+r+1}=1$, the first drops on that step. Otherwise prescribe another zero and it drops then, since consecutive zeros in $e$ are impossible. In the latter case the other trajectory had one excess odd step and cannot drop at this next step. Its excess at the first trajectory's drop is zero or one. Extend its parities by zeros until the excess is exhausted (at most two more steps), follow the baseline to any subsequent active time of a residue different from the first drop, and change that one to zero. The bounded wait argument above gives a constant $C_m$ large enough. All choices are consistent since the first differing bit is fixed and either tail can be prescribed at higher bits after the earlier drop. Both labels are now forced.

**[P] Improved bounds.** For $b$ with odd part $u=b/2^v>1$ take $\ell$ low digits, $t=v\ell$, $L=\lfloor\ell\log_2 u\rfloor$. Choose $a_0<2^t$ realizing the baseline up to $t$ (zero when $t=0$). On the matrix
$$
b^\ell n+a_0+2^t c,\qquad 0\le c<2^L,
$$
the tail argument is $T^t(a_0)+3^{J_t}(u^\ell n+c)$. Take $n$ in a consecutive interval of length $2^L$ beginning at $(t+L+1)2^L$. Either variable can therefore play the free role, and distinct choices among the first $2^{L-C_m}$ on the other side meet the valuation requirement. Since the digit cost is $\ell+L/\beta+O_b(\log\ell)$, both orders satisfy
$$\log_2 A\ge \frac{(\beta-v)\beta}{2\beta-v}N-O_{b,m}(\log N).$$
For binary LSB first take the distinct critical carries of the earlier proof and $L=t+C_m+4$. Two such carries differ at valuation at most $t+2$ for large $t$. The high input is free as above. The resulting lower bound is $H(\rho)N/2-O_m(\log N)$ on the base-two logarithm. Here in the digit cost and estimates with $m$ fixed the constants may depend on $m$.

**[C] Finite diagonal tests.** For the original diagonal construction the checker groups carries on the complement of good bits, takes a largest class, solves the prescribed lifts, and checks first descent by direct iteration for every ordered pair in a sample of at most 128 members. The last two columns give the full class size and tested matrix order.

[C] `diagonal.txt` · SHA-256 `a2542b34b4461f04ca4d4cb21d188a305532f0bffdf7e561f73a8cc25a1a6f79`

```text
base m width t lowdigits end class sample
2 2 15 15 15 31 3 3
2 3 15 15 15 31 6 6
2 5 15 15 15 35 6 6
3 2 15 0 10 16 32 32
3 3 15 0 10 18 256 128
3 5 15 0 10 16 512 128
6 2 15 15 15 31 3 3
6 3 15 15 15 31 6 6
6 5 15 15 15 35 6 6
```

### An upper exponent strictly below unconstrained tabulation

**[P]** Both orders in fact satisfy, for $X=b^N$,
$$
\log_2 A\le \frac{\beta}{2-H(\rho)}N+O_b(\log N).
$$
This estimate is uniform even for the unreduced finite times, with an arbitrary single failure symbol. To prove it, truncate the slope test at $r$ binary steps, using a default label for survivors. This gives a function of $n\bmod 2^r$ by the parity bijection. The number of exceptional integers below $X$ where the actual output can differ is at most
$$
r2^r+2+(X/2^r+1)2^{rH(\rho)}.
$$
Indeed above $r2^r$ first shortfalls are exact and every survivor has at least $\rho r$ ones. Under independent Bernoulli letters of probability $\rho>1/2$ each such word has probability at least $2^{-rH(\rho)}$, giving the claimed count. A trie filled on *all* digit strings through length $N$ by their numerical values has at most $2^r$ distinct labeled continuation trees per layer for the truncated sequence. In MSB order the continuation value after $j$ more letters is $b^j p+d$ and in LSB order it is $p+b^\ell d$ for current length $\ell$. Both depend on the prefix only modulo $2^r$. Each exceptional integer affects at most $N+1$ padded strings, and hence at most $(N+1)^2$ tree nodes. Keeping those nodes separately and merging other identical trees still realizes the finite task. Take $r=\lfloor\log_2 X/(2-H(\rho))\rfloor$. This is an existence argument for a small table. It does not compute the exceptional labels beyond the certified ranges.

**[P] Binary LSB refinement.** Here $\log_2 A\le N H(\rho)+O(\log N)$. For each prefix length $\ell$, the first shortfall, when it exists, fixes the label for every completion above $\ell 2^\ell$. A direct levelwise bound must account for *short* completions as well. For a prefix value $a<2^\ell$ and first shortfall $j\le\ell$ the only exceptions need $a+2^\ell y\le j2^j$. Thus only the at most $j2^j+1$ small prefixes at this layer can require a correction for that $j$, and only prefixes with a surviving $(j-1)$-prefix need consideration. The latter restriction leaves at most $(2j+2)2^{(j-1)H(\rho)}$ such $a$, by reducing the small interval modulo $2^{j-1}$. Maintain these prefixes separately, and the at most $2^{\ell H(\rho)}$ full survivors separately. All other prefixes with a given $j$ have identical constant labeled trees. Sum over $j,\ell$ to obtain the bound.

### Exact prefix automaticity by complete continuation trees

[P] Fix the canonical MSB-first convention. A DFAO must agree on the single digit `0` and on all nonzero-leading words of lengths $1,\ldots,N$. Its output at the empty word and on all other words is free. Label $0,1$ by $\infty$, and each positive $n$ by its first-descent residue, retaining $\infty$ as a separate symbol for any failure. Write $V_d(p)$ for the ordered complete tree of height $d$ giving the labels of $p b^i+r$ at level $i$ in increasing order, $0\le r<b^i$, including the root. Define
$$
D_d(k)=\#\{V_d(p):1\le p<b^k\},\qquad
M_N=\sum_{d=0}^{N-1}(D_d(N-d)-D_d(N-d-1)).
$$
Then $M_N\le A_b\le M_N+1$. If every $n$ in $[2,b^N)$ descends,
$$
A_b=M_N+\mathbf1_{D_0(N)=D_0(N-1)}.
$$

[P] Indeed a positive prefix $p$ of length $l$ imposes its tree of height $N-l$. Compatible trees agree up to the smaller height, so one extends the other. At height $d$, all tree types available either directly or by truncation number $D_d(N-d)$, and exactly $D_d(N-d-1)$ extend to greater height. Thus $M_N$ counts the maximal trees. They are mutually incompatible and force distinct states. Conversely take those states, labeling each by its root. Give every positive-height state transitions to arbitrary maximal extensions of its child trees. Induction on requested suffix length verifies every imposed label. A separate initial state can take each nonzero digit to the corresponding tree and `0` to the tree of $1$. If a height-zero maximal tree exists, use it instead as the initial state, since its outgoing transitions are free. If none exists and every $n\ge2$ in range descends, the continuation `0` gives a finite label after every positive-height maximal prefix $p$ but $\infty$ initially. This proves exact minimality with unconstrained longer inputs.

[P] The general table algorithm interns the tuple of the root label and the ordered child identifiers. It counts first occurrences before successive powers of $b$. Hash collisions are resolved by exact equality. In the larger base-six parity replay, every positive even label is $1$ and $4j+1>1$ has label $0$ since it descends at step two. Also $16j+3$ descends at step four through $24j+5,36j+8,18j+4,9j+2$. Consequently for $p\ge2$ a depth-two tree is determined exactly by 13 bits, namely its root, the three odd child labels, and the nine grandchildren at offsets $3\bmod4$. The depth-one restriction has at most nine patterns. Even $p$ allows only two, odd $p$ at most eight, and their permitted lists overlap at $(1,0,0,0)$. The exceptional root $1$ adds one. Saturation checked in the replay permits counting the last depth-one range without further scans.

[P] Rank those 13-bit codes separately for each parity of $p$, using the forced labels modulo 16. For fixed parity the residues modulo four offer two choices, each forcing at least two grandchild bits. Even roots have at most one free child and odd roots have at most two plus the root. Thus $2\cdot 2^{7+1}$ and $2\cdot 2^{7+3}$ suffice. The six child ranks of a depth-three tree use alternating 9- and 11-bit fields since $6p+j$ has parity $j\bmod2$. Two root bits including $\infty$ give an injective 62-bit code. The depth-four dictionary stores a hash tag and representative prefix. Equal hashes trigger exact re-evaluation of the two trees. Simultaneous insertions use atomic compare-and-exchange with linear probing and no deletion. Each digit length completes before the next starts. Every repeated depth-four type marks all its occurrences. The replay checks that each depth-five root has at least one unmarked child, proving all such trees distinct. Truncation then separates every deeper pair as well.

[P] To evaluate labels, write $n=2^h q+r$. The first $h$ iterates are $u_i q+v_i$ with $(u_0,v_0)=(2^h,r)$, updating both components by halving on even $v_i$, and by $(3u_i/2,(3v_i+1)/2)$ otherwise. This follows since $u_i$ remains even until the final step. For $h=16$, no descent is possible while $u_i\ge2^h$ by the positive affine formula. At the first smaller coefficient, the replay checks descent already at $q=1$, hence for all $q\ge1$. Small inputs use direct iteration. For surviving values use 11-step blocks. The replay proves a common minimizing index for both coefficients on every block residue, so a block is skipped only when its exact minimum stays at least the original start. The final block is scanned directly. Coefficients and intercepts in a block of length $h$ are bounded by $3^h$ by comparison with iterating the all-odd affine branch. The 64-bit evaluation guard switches to checked unsigned 128-bit steps if needed. In the final block the quotient at entry is below the original start, so even the intermediate numerators are below $2\cdot 3^{11}(6^{14}+1)<2^{64}$. The replay checks that every finite descent fits 16 bits.

[P] The formula above applies for every modulus.

[C] `auto.txt` rows give $b,m$ followed by minima in order starting at $N=1$. The code $m=0$ denotes unreduced first-descent time. The shorter auxiliary rows for base six with $m=3,0$ end at $N=9$, the parity row at $N=13$, and all base-two and base-three rows at $N=14$.

[C] `auto.txt` · SHA-256 `e15122b2f854b242d003a48a9ff0a570c2b899f22580fc86d3f5527fd13998f9`

```text
2 2 1 3 4 5 7 7 12 19 32 45 75 117 198 342
2 3 1 2 4 5 8 11 20 28 45 75 118 181 327 535
2 0 1 3 5 6 13 19 37 64 101 166 270 454 839 1399
3 2 2 3 7 11 19 38 89 219 452 1030 2413 6381 16775 40878
3 3 2 3 6 14 28 55 119 277 666 1559 3547 8319 21209 57055
3 0 2 5 8 25 54 119 270 598 1405 3504 8619 21617 54385 136432
6 3 3 6 15 47 203 780 2376 9160 47970
6 0 4 9 35 109 400 1767 8226 36386 154274
6 2 3 5 12 35 150 403 1436 7811 45174 236429 944299 3005907 11508722
```

#### Completing the base-six parity computation

[C] For $d=3,4$, equal depth-$d$ trees require $p\equiv p'\pmod{16}$. The replay proves this separation as follows. At leaf offsets $i\equiv3\pmod4$, write $r=(6^d p+i)\bmod 2^{16}$. If the initial 16-step test detects descent, the label is determined by $r$, including on small starts by direct comparison. Otherwise leave that leaf unspecified. The resulting masks depend only on $p\bmod 2^{16-d}$. For every pair of these residues distinct modulo 16, the replay finds a coordinate where both masks specify opposite labels.

[P] Partition roots into sixteen classes modulo 16, independently at each of depths three and four. The separation check permits summing their distinct counts. Write $c_k=6^k-1-D_4(k)$. Within each class, retain the entire list of roots lying in a repeated depth-four type. If some child of every depth-five root is absent from these lists, its unique type distinguishes its parent from every other parent and $D_d(k)=6^k-1$ for $d\ge5$ in range. With $D_0,D_1$ saturated, telescoping the formula for $M_N$ yields
$$
A_6(\sigma\bmod2;14)=6^{10}+D_2(12)-D_2(11)+D_3(11)-D_3(10)-c_{10}+c_9.
$$

[C] `auto14.txt` gives the final entry. Here `dup4(k)` means $c_k$, and `marked` counts all roots belonging to repeated depth-four types. The depth-two count at $k=11$ is 554. The short replay verifies the SHA-256 digests of the sixteen exact census files, checks the mask separation, recovers the union of depth-two codes, re-evaluates every marked tree, checks child uniqueness, and reaggregates the counts. It cross-checks $D_3(10),c_9$ against the fresh length-13 census. Completeness of the shard counts relies on the separate exhaustive passes. To regenerate and compare any one shard $s=0,\ldots,15$, run `(ulimit -v 240000 && timeout 12s ./auto14.sh rebuild "$s")` in the verification directory. All sixteen passes were run separately under the individual caps. Their combined runtime exceeds the single replay budget.

[C] `auto14.txt` · SHA-256 `d26e18506dea80baa41ef8b85741d7573c73f12b99b92bd6442babaac51f8f29`

```text
b m N D2(12) D3(10) D3(11) dup4(9) dup4(10) marked A
6 2 14 554 3656610 4585296 28 3140 6274 61391750
```

## 148.1. Two circles, two means

**[P] Definitions and exact radii.** Write $R=z^{i_1}R^*$, $n_R=i_K-i_1$, $n_P=K-1$. Multiplicities count throughout. The geometric mean of the nonzero moduli for $K\ge2$ is $3^{(K-1)/n_R}$ for $R$ and $2^{n_R/(K-1)}$ for $P$, by the endpoint coefficient ratios. Only the span enters. Positive density alone does not prescribe that span. For $1^K0^{S-K}$ the two polynomials are $(z^K-3^K)/(z-3)$ and $(t^K-2^K)/(t-2)$, giving uniform limiting angles at radii $3$ and $2$ by equally spaced sums. Moving the zeros to the front gives $S-K$ additional zero roots for $R$. Even at critical density these disagree with a universal critical-circle limit.

For either core $f=\sum_{i=0}^n a_i z^i$, $a_0a_n>0$, $a_i\ge0$, $n>0$, every root lies between the positive solutions of
$$
\sum_{i>0} a_i r_-^i=a_0,\qquad \sum_{i<n}a_i r_+^{i-n}=a_n .
$$
This follows by monotonicity and the two endpoint triangle inequalities. Further $|\arg z|\ge\pi/n$ because at smaller angle all terms lie in an open half-plane through zero. This excludes the open disk centered at any $x>0$ of radius $x\sin(\min(\pi/n,\pi/2))$, by distance to the remaining sector. In particular take $x=2,3$ respectively. The factor $z^{i_1}$ poses no problem for those open disks. Binomials attain the sector boundary. A uniform positive disk at critical density cannot be guaranteed even for primitive words, as the resultant example below with a growing block length illustrates.

For $R^*$, the constant dominates at radius one since $\sum_{j\ge1}3^{-j}=1/2$. For $P$, the coefficient ratios give $2^{\min_j(i_{j+1}-i_j)}\le |z|\le 2^{\max_j(i_{j+1}-i_j)}$ by the coefficient proof in §148.3. With
$$M_x(f)=|a_n|\prod_\zeta \max(x,|\zeta|),\qquad M=M_1,$$
the exact unscaled answers are
$$
\log M(R)=(K-1)\log 3,\qquad\log M(P)=i_K\log 2.
$$
These also hold for $K=1$. In particular the first divided by $S$ differs from $p\log 3$ by exactly $(K/S-p-1/S)\log 3$. The circle average of $\log|f|$ at radius two is $\log M_2(f)$, not generally $\log M(f)$.

**[P] Quantitative concentration lemma.** For a core of degree $n>0$ and radius $x>0$ put
$$L=\log\frac{f(x)}{\sqrt{a_0 a_n x^n}},\qquad
\Lambda=\log\frac{M_x(f)}{\sqrt{a_0 a_n x^n}}.$$
Then
$$
\frac12\sum_\zeta|\log(|\zeta|/x)|=\Lambda\le L,\qquad
\#\{|\log(|\zeta|/x)|\ge u\}\le 2L/u\quad(u>0).
$$
For angular discrepancy $D$ (supremum absolute mass difference on arcs, against uniform probability), every integer $B\ge5$ gives
$$ D\le 16/B+8(B-1)L/(\pi n).$$

*Proof.* Factoring into linear factors gives the first equality by taking endpoint products. On the unit circle in turns $y$, the logarithm for each factor after removing its larger radius has mean zero and Fourier coefficients at $j>0$ equal to $-r^j e^{-2\pi ij\theta}/(2j)$ for root angle $\theta$ and $r=\exp(-|\log(|\zeta|/x)|)$. Indeed expand $\log(1-w)$ by integrating the geometric series and take real parts. The limit $r\uparrow1$ is valid in $L^1$ since $|1-r e^{2\pi i y}|^2=(1-r)^2+4r\sin^2(\pi y)$ gives an integrable logarithmic majorant near zero for $r\ge1/2$. Thus $\log M_x$ is the circle mean and the nonnegative function $\log f(x)-\log|f(xe^{2\pi i y})|$ has mean $L-\Lambda$. Bounding its Fourier coefficients by this mean and using $1-r^j\le j|\log r|$ gives $|\widehat\mu(j)|\le 2jL/n$ for angular probability $\mu$.

For clarity, let $G(y)$ be a periodic cumulative function of $\mu-dy$ with right limits. Its oscillation equals $D$ and its coefficients for $j\ne0$ are $\widehat\mu(j)/(2\pi ij)$ by integration on the intervals between jumps. Smooth with the nonnegative kernel $B^{-1}|\sum_{k=0}^{B-1} e^{2\pi iky}|^2$. Its integral is one, its coefficients are bounded by one and vanish at $|j|\ge B$, and its mass outside distance $\epsilon=2/B$ is at most $1/(2B\epsilon)=1/4$ by $|\sin(\pi y)|\ge2|y|$ on $[-1/2,1/2]$. Immediately to the right of a near maximum over length $2\epsilon$, $G$ drops by at most $2\epsilon$ because jumps are positive. Immediately left of a near minimum it is at most $2\epsilon$ above that value. Centering the kernel on these two intervals gives smoothed oscillation at least $D/2-4\epsilon$ by passage to the suprema. The finite Fourier sum bounds it above by $4(B-1)L/(\pi n)$. This proves the claim.

**[P] Typical and balanced words.** Set $p_S=K/S$, $V=\max_{0\le t\le S}|K_t-p_S t|$. At $x_R=3^{p_S}$ and $x_P=2^{1/p_S}$, the log of each summand divided respectively by $\log 3$ and $\log 2$ equals
$$K-1+(p_S i_j-j+1),\qquad (K-1)/p_S+(p_S i_j-j+1)/p_S.$$
Since $K_{i_j}=j-1$, endpoint normalization gives $L_R\le\log K+2V\log3$ and $L_P\le\log K+2V\log2/p_S$. Removing a power of $z$ cancels in this comparison. Also $i_1\le V/p_S$ and $S-i_K\le(V+1)/p_S$. Thus if $p_S\to p\in(0,1)$ and $V=o(S)$ the full empirical probabilities after division by $3^p,2^{1/p}$ tend weakly to uniform circle measure. Indeed the zero mass vanishes, the annular estimate puts all but vanishing mass in every fixed neighborhood, and uniform continuity there plus approximation by arc step functions gives the assertion for bounded continuous tests. Angular error is $O(\sqrt{(\log S+V)/S})$ by choosing $B$ of order $\sqrt{n/L}$, with another $O(V/S)$ for discarded zeros. For a fixed limiting circle add the deterministic shift in logarithmic radius. Mechanical words with counts $\lfloor p_S t+\gamma\rfloor$, $0\le\gamma<1$, including Christoffel choices, have $V\le1$. Their angular error is $O(\sqrt{\log S/S})$.

For a uniform word of weight $K$, $\Pr(V\ge u)\le4e^{-u^2/S}$ for $u>0$. Up to $\lfloor S/2\rfloor$, $Z_t=(K_t-p_S t)/(S-t)$ is a martingale starting at zero, by drawing from the remaining population. Its conditional increment range has width $1/(S-t-1)$, whose squared widths over $t<\lfloor S/2\rfloor$ sum to at most $2/S$ (`M1`). A centered variable of range width $d$ has log moment generating function at most $\lambda^2d^2/8$, since its second derivative is a tilted variance bounded by $d^2/4$ by comparison with the midpoint, with initial value and derivative zero. Therefore the exponential of $\lambda Z_t$ minus the accumulated log bound in the exponent has conditional expectation at most its previous value. Freeze at the first crossing $Z_t\ge u/S$, take expectations successively and optimize at $\lambda=2u$. This gives $e^{-u^2/S}$. Apply also to $-Z$ and the reversed word. Independent Bernoulli letters conditionally follow the same law and their density tends to $p$ by the same moment bound applied to their sum. Thus angular discrepancy is $O_{\mathbb P}(S^{-1/4})$, or $O(S^{-1/4}(\log S)^{1/4})$ almost surely, since taking $u=\sqrt{3S\log S}$ makes the tail sum finite and the probability of any violation after a given index tends to zero. Haar binary parity corresponds to $p=1/2$ by the bijection. **[H]** Optimal discrepancy rates are not established by these bounds.

**[P] Point evaluation and high minima.** For any degree-$n$ core,
$$
0\le\log(f(x)/M_x(f))\le\min(L,n\log 2).
$$
The second bound follows from the triangle inequality on each root factor. For $R$ at two and $P$ at three, put $E_j=i_j\log 2-(j-1)\log 3$. The two evaluations are identical and satisfy
$$
\log Q-\log M(R)=\log\sum_j e^{E_j},\qquad
\log Q-\log M(P)=\log\sum_j e^{E_j-E_K}.
$$
Thus the first difference lies between $\max E_j$ and $\max E_j+\log K$, and the second subtracts $E_K$. For $K/S\to\rho$ and sublinear $V$, all four logarithmic differences from the ordinary and evaluation-circle means are $o(S)$. For bounded $V$ and $K-\rho S=O(1)$ the ordinary differences are $\log K+O(1)$. Critical density alone does not suffice, as a long initial zero run shows.

If a positive cycle with $d>0,q=3$ has minimum $x$, then
$$
0<S\log 2-K\log 3=\sum_j\log(1+d/(3x_{i_j}))\le Kd/(3x).
$$
The prefix product and $x_t\ge x$ give $E_j\le(j-1)d/(3x)$, and the first term is zero. Thus $\log(Q/M(R))\le\log K+Kd/(3x)$. Also $Q=xD/d$ exactly. These are conditional inequalities, with no inferred high cycle. The $-1$ control has the opposite sign of $D$.

## 148.2. One chain for two local fields

**[P] Slope dictionary.** Suppose $K\ge1$. In the lower convex chain of $(j,i_j)$ for $1\le j\le K$, merge collinear edges. Label a face from $a$ to $b$ by
$$
(d,e)=(i_b-i_a,b-a).
$$
These are the same faces as the upper chain of $(i_j,j)$, since both test that intermediate $i_j$ lie on or above their interpolated positions. Reflecting the vertical coordinate of this upper chain gives the lower Newton polygon of $R_w$ at $3$. Reflecting the horizontal coordinate of $(j,i_j)$ gives the lower Newton polygon of $P_w$ at $2$, traversed in reverse. Thus each face contributes
$$
d\text{ roots of } R_w \text{ with }v_3=e/d,\qquad
e\text{ roots of } P_w \text{ with }v_2=d/e .
$$
Here $v_\ell(\ell)=1$, radius means $\ell^{-v_\ell}$, and multiplicities count. The extra $i_1$ roots of $R_w$ are zero. For $K=1$ there are no faces. In particular neither polynomial has cyclotomic factors, since roots of unity have valuation zero.

To prove the root rule, work in the respective algebraically closed valued field. For $f=\sum c_j X^j$ the function $L_f(u)=\min_{c_j\ne0}(v(c_j)+ju)$ adds on products. Indeed the coefficient at the sum of the *least* minimizing indices receives a unique term of minimal weighted valuation, hence no cancellation. A face of slope $-u$ produces a downward derivative jump equal to its horizontal length at $u$. Factoring into linear factors gives the same jump once per nonzero root of valuation $u$, proving the assertion. The largest and smallest nonzero-root valuations for $R_w$ are the first and last ratios $e/d$, respectively. For $P_w$ take their reciprocals in reverse order.

**[P] Minimum constraints and their scope.** Use a least-period positive shortcut cycle based at its minimum $x$ for odd rule $(3n+c)/2$, with $c=\pm1$. Exclude the fixed point $x=1$ for $c=-1$ and the $1,2$ cycle for $c=1$. Put $x_t=T^t(x)$ and let $k_t$ count ones before $t$. Then $i_1=0$, since an even minimum would decrease, and
$$
2^t x_t/x=\prod_{i_j<t}(3+c/x_{i_j}).
$$
In particular the last step is even, as an odd step from above $1$ increases. For $K\ge2$ the next odd position satisfies $2^{i_2}<3+c/x<4$ by strict minimality, hence $i_2=1$. The first ratio is **exactly one** for both signs, giving smallest nonzero $3$-adic radius $1/3$ and largest $2$-adic radius $1/2$.

Write $\rho=\log 2/\log 3$. For $c=-1$ every $0<t\le S$ satisfies $2^t<3^{k_t}$. Thus every chord from $(0,K-1)$ to $(i_j,K-j)$ for $j>1$ has slope strictly below $-\rho$. For $c=1$ every proper nonempty prefix has $k_t/t>\log 2/\log(3+1/x)$, while every suffix with a one satisfies $(K-k_t)/(S-t)<\rho$ by running the product from $x_t\ge x$ to $x$. At $t=S$ the full density lies in $[\log 2/\log(3+1/x),\rho)$. An initial chord still has slope below $-\rho$ whenever $(3+1/x)^{j-1}-3^{j-1}\le1$, since $2^{i_j}<(3+1/x)^{j-1}$ and $2^{i_j},3^{j-1}$ are integers.

An initial chord constraint does not bound every face in the same direction. For instance $(i_j)=(0,1,2,3,4,5,8)$ has all initial ratios above $\rho$ but last ratio $1/3$. This is a geometric example only. The $+5$ cycle in the certificate below actually has last ratio $3/5<\rho$. Independently of the slopes, $v_3(R_w(2))=0$ and $v_2(P_w(3))=i_1$ by a unique least term. Neither prime divides $2^S-3^K$.

**[P] Degree obstruction and simultaneous irreducibility.** A rational factor without a zero root must take from each face a horizontal multiplicity divisible by the denominator of its reduced root valuation. Indeed its own polygon has integer vertices and the same jump rule. For a single face with $\gcd(d,e)=1$, this proves irreducibility of $z^{-i_1} R_w$ over $\mathbb Q_3$ and of $P_w$ over $\mathbb Q_2$, and therefore over $\mathbb Q$. This includes the one-unit vertical-drop Eisenstein case. For any coprime $0<e<d$ use
$$
 S=d+1,\quad K=e+1,\qquad i_j=\lceil(j-1)d/e\rceil .
$$
The points lie on or above the endpoint chord, so both full polynomials are irreducible. The word is primitive. A proper repeating block of length $t$ with $h$ ones would force $i_{h+1}=t$ and $h/t=K/S>e/d$, contrary to that chord. For a critical family with positive $D$, let $e$ run over sufficiently large primes and $d=\lfloor(e+1)/\rho\rfloor$. Then $e<d<2e$, $S>K/\rho$ by irrationality, and $K/S\to\rho$. Irrationality follows from the incompatibility of positive powers of two and three.

**[P] Local contribution to the two resultants.** For $i_1=0$, both $v_3(\operatorname{Res}_z(z^S-3^K,R_w))$ and $v_2(\operatorname{Res}_t(2^S-t^K,P_w))$ are at least
$$
\sum_{(d,e)} \min(Se,Kd).
$$
Indeed both word polynomials are monic. Evaluate the opposite binomial at their roots, using $v(u-v)\ge\min(v(u),v(v))$ with equality for distinct valuations. Equality holds in both bounds when no face has $Se=Kd$, in particular giving $S(K-1)$ in the coprime family above. These large factors are units modulo $D$.

### 148.2 continued. The tie correction for random words

**[P] Exact expectation.** Let $F$ be the number of merged faces, so there are $F+1$ vertices and $\max(0,F-1)$ internal breaks for $K\ge1$. Take the uniform distribution on words of weight $K$. Write $n=K-1$, $M=S-K$, $N=n+2$. For nonnegative rational $u$ define
$$
 A_u(z,t)=\sum_{\substack{1\le l\le n\\ lu\in\mathbb Z}}
 \binom{lu+l-1}{l-1}\frac{z^l t^{lu}}{l}.
$$
Then
$$
\binom SK\,\mathbb EF=
 [z^nt^M]\frac{\sum_u(1-\exp(-A_u))}{(1-t)^2(1-z/(1-t))}.
$$
Only finitely many $u$ contribute. If $K/S\to p\in(0,1)$, the sharper asymptotic is
$$
 \mathbb EF= H_{K-1}-\Delta(p)+o(1),\qquad
 \Delta(p)=\sum_u(\lambda_u-1+e^{-\lambda_u}),\qquad
 \lambda_u=\sum_{l\ge1}\frac{\Pr(Y_l=lu)}{l},
$$
where $H_n=\sum_{l=1}^n1/l$ and $Y_l$ sums $l$ independent variables of law $\Pr(X=a)=p(1-p)^a$, $a\ge0$. The correction is finite and strictly positive. For independent Bernoulli letters of parameter $p$, putting $F=0$ for $K=0$, replace $H_{K-1}$ by $H_{\lfloor p S\rfloor}$. In both models $F=\log S+O_{\mathbb P}(\sqrt{\log S})$.

*Proof.* The zero counts before, between and after the ones form a uniform weak composition of $M$ into $N$ parts. Removing the two outside parts leaves $n$ exchangeable increments for the lower chain, after subtracting the linear trend of one position per gap.

Condition on the multiset of these increments, labelling even equal entries distinctly. In a uniform permutation of the labels written as cycles, the number of distinct cycle averages has the law of $F$. To see this, first perturb the labelled entries by arbitrarily small generic numbers so disjoint nonempty subsets have distinct averages. In each cycle rotate the list after the unique minimum of the cumulative sums centered by the cycle mean, counting the endpoints as one cut. Every internal point is then strictly above its chord. Sort the rotated cycles by increasing average and concatenate. This gives a bijection to linear orders, since the lower chain recovers the cuts and hence the cycles. Take perturbations small enough to preserve every strict comparison among subset averages. Upon removing them, the chords remain supporting, merging exactly the runs of equal averages. This proves the distributional claim, including ties.

A cycle of length $l$ and sum $lu$ contributes the weak-composition count $\binom{lu+l-1}{l-1}$ and permutation weight $1/l$. Indeed there are $(l-1)!$ cyclic orders per set of $l$ labels, with another divisor $m!$ for $m$ indistinguishable cycles of a given type when dividing the permutation count by $n!$. Thus allowing all cycles contributes $\exp(\sum_u A_u)=(1-z/(1-t))^{-1}$ through degree $n$ by the logarithm series. Forbidding average $u$ multiplies by $\exp(-A_u)$. Subtract, sum, and count the two free outside parts by $(1-t)^{-2}$ to get the formula.

The unmerged cycle count $C$ is a sum of independent Bernoulli variables with probabilities $1/j$ for $1\le j\le n$. Insert label $j$ uniformly either after one of the $j-1$ existing labels in cycle notation or as a singleton. Deletion inverts the procedure. Thus $\mathbb EC=H_n$, $\operatorname{Var}(C)\le H_n$. It remains to control $C-F$.

Realize the whole weak composition as independent geometric variables with parameter $p_N=N/(N+M)$ conditioned on sum $M$. The parameter stays in a compact subinterval of $(0,1)$. For their sums $Z_j$, uniformly
$$
 \sup_a \Pr(Z_j=a)\ll j^{-1/2},\qquad \Pr(Z_N=M)\gg N^{-1/2}.
$$
For the first bound, integrate the geometric generating function on $|z|=1$ against $z^{-a}$ with normalized angular measure to extract its coefficient. Its single-variable modulus is $(1+2(1-p_N)(1-\cos\theta)/p_N^2)^{-1/2}\le e^{-c\theta^2}$ for $|\theta|\le\pi$ and some uniform $c>0$, giving the bound by integration. For the second, $Z_N$ has mean $M$ and variance $N(1-p_N)/p_N^2=O(N)$ by differentiating that generating function. Chebyshev gives a mass $\gg N^{-1/2}$ at some point. The maximum lies within $O(1)$ of $M$ by the consecutive mass ratio $(1-p_N)(N+a)/(a+1)$, bounded above and below near $M$, giving the same order there.

For two disjoint cycles of lengths $l\le r$ the conditional probability of equal averages is
$$
 \ll \frac{\sqrt N}{\sqrt r\sqrt{N-l-r}}.
$$
Indeed sum over the first sum, which specifies the second sum and then the remaining sum, applying the two bounds above. Expected ordered pair counts before the equality test are $1/(lr)$ for $l+r\le n$ by choosing the disjoint label sets and cyclic orders. For $r\le N/4$, the contribution from $r>B$ is therefore $O(\sum_{r>B} H_r/r^{3/2})$. For $r>N/4$, fixing $l$ gives $\sum_r1/(r\sqrt{N-l-r})=O(N^{-1/2})$, hence total $O(H_n/\sqrt N)$. The error in computing $C-F$ using only cycles of length at most $B$ is bounded by these tied pairs involving a longer cycle.

Finally, for fixed $B$ and $u$, the number $J$ of cycles of length at most $B$ and average $u$ has $\mathbb E\binom Jm\to\lambda_{u,B}^m/m!$, with the defining sum for $\lambda$ truncated at $B$. Indeed a prescribed ordered list of lengths contributes the product of their inverse lengths times the probability of the corresponding block sums, divided by $m!$ for the unordered count. Fixed coordinates of the composition converge to independent geometric variables of parameter $p$, since a specified $h$-tuple of sum $v$ has probability
$$
 \binom{M-v+N-h-1}{N-h-1}\Big/\binom{M+N-1}{N-1}\ \longrightarrow\ p^h(1-p)^v
$$
by cancellation of factorials. The bound $H_B^m/m!$ permits summing inclusion-exclusion for $\Pr(J=0)$, giving $\mathbb E(J-1)_+\to\lambda_{u,B}-1+e^{-\lambda_{u,B}}$. Summing over $u$ is valid since the expected number with $u>A$ is at most $H_B M/(NA)$ by Markov's inequality and exchangeability, with only finitely many smaller slopes at fixed $B$. Now let $B\to\infty$ using the pair bound and monotonicity. The geometric mass bound ensures each $\lambda_u$ converges, and $u=0$ gives a positive correction. This proves the expectation and, by Chebyshev for $C$ and Markov for $C-F$, the typical-order assertion.

For independent letters, condition on $K$. The estimates hold along every sequence $K/S\to p$, hence uniformly on $|K/S-p|\le S^{-1/4}$ by contradiction. The remaining probability is $O(S^{-1/2})$ by Chebyshev and the conditional expectation is at most $H_S$. This proves the stated transfer.

**[C] Exact check, newton.py.** Totals count faces over words, without division by $\binom SK$. The code constructs both lower chains independently and compares their totals with the coefficient formula. For $u=a/b$ reduced, the coefficients $E_j$ of $\exp(-A_u)$ in $(z^bt^a)^j$ obey $E_0=1$ and $bjE_j=-\sum_{r=1}^j\binom{(a+b)r-1}{br-1}E_{j-r}$ by differentiation. The final lines test the coprime family and give $(d,e)$ in the $R_w$ orientation for three actual cycles.

[C] `newton.txt` · SHA-256 `9e21988b419bd03705c2bd3dd29eb01c1621d8d2e46a972a7a2343871364c037`

```text
S   sum_faces_over_words_by_K=1,...,S
1 0
2 0 1
3 0 3 1
4 0 6 5 1
5 0 10 13 7 1
6 0 15 27 23 9 1
7 0 21 48 55 35 11 1
8 0 28 78 113 98 50 13 1
9 0 36 118 208 224 159 67 15 1
10 0 45 170 350 459 408 237 87 17 1
11 0 55 235 556 855 906 675 341 109 19 1
12 0 66 315 842 1487 1842 1653 1063 470 134 21 1
13 0 78 411 1223 2435 3476 3609 2829 1583 625 161 23 1
14 0 91 525 1722 3819 6157 7331 6683 4561 2284 814 191 25 1
coprime pairs d<=32 323
offset minimum  S K  faces (dx,dy)
-1 5 3 2 [(1, 1)]
-1 17 11 7 [(3, 3), (4, 3)]
5 187 27 17 [(5, 5), (4, 3), (3, 2), (10, 6)]
```

## 148.3. Factorizations and resultants

### Factor census and collective annuli

[P] Count labelled binary words, retaining rotations separately. Exclude the zero polynomial throughout. A nonempty word of length $S$ is imprimitive exactly when its bits agree at distance $d$ on their overlap for some proper divisor $d$ of $S$, since the length-$d$ block then repeats. Remove the factor $z^{i_1}$ from $R$ and divide $P$ by $2^{i_1}$ to obtain two monic cores. Only the bits between the first and last ones affect these cores. For $K=1$ they are both $1$ and the raw $R$ is irreducible precisely for $i_1=1$.

[P] For $S\ge3$ and $K\ge2$ the **extreme triangle-inequality bounds** on nonzero $R$-root moduli over primitive words are the positive solutions $r_-,r_+$ of
$$
 \max_{2\le k<S}\sum_{j=1}^{k-1}3^{-j} r_-^{S-k+j}=1,\qquad
 \sum_{j=1}^{S-2}(3/r_+)^j=1.
$$
Indeed $|z|>1$ by strict domination by the core constant on the closed unit disk. In the constant-term comparison use $i_{j+1}-i_1\le S-K+j$, and in the leading-term comparison use $i_K-i_{K-j}\ge j$. Both sums have at most $S-2$ terms. Equality of the exponent bounds is possible with ones at $0,S-K+1,\ldots,S-1$ in the first comparison and a consecutive run of $S-1$ ones in the second. The first has one cyclic zero run of length $S-K$ and the second has a single zero, so both are primitive. These extrema concern the bounds, without asserting that all summands can align at a root. For $P$, the actual collective extremes are $2$ and $2^{S-1}$. To see the coefficient-ratio bound, for $f(x)=\sum_{j=0}^n a_jx^j$ with $a_j>0$, set $u=\max_{j<n}a_j/a_{j+1}$. The coefficients of $f(ux)$ are nondecreasing. Multiplying by $1-x$ leaves nonnegative coefficients through degree $n$ summing to the absolute leading coefficient in degree $n+1$, excluding $|x|>1$ by strict domination. Apply this also to the reciprocal polynomial for the lower bound. Here the ratios are $2^{i_{j+1}-i_j}$, and the words with ones at $(0,1)$ and $(0,S-1)$ achieve the stated extremes. Consequently neither core has a cyclotomic factor. The ordinary Mahler measures, by the product over roots, are exactly $3^{K-1}$ and $2^{i_K}$, respectively, including $K=1$.

[P] **Exact factorization certificate.** For a monic core $f$ let $C=f(0)$. Every monic rational factor $g$ is integral. Indeed clearing denominators and removing contents gives primitive factors whose product is primitive by reduction modulo each prime, so the leading coefficients must be units. All real roots are negative and conjugate pairs have positive product. For nonconstant $g$ of degree $d$ we thus have $c=g(0)>1$, $c\mid C$, and
$$
 |[x^j]g|\le c\binom dj
$$
by expanding in inverse roots, each of modulus less than one. For $S\le16$ and primitive words, $C\le 3^{14}$ in either core. A factor of degree at most half has $d\le7$, so its coefficients are uniquely recovered by centered residues modulo $\ell=536870923>2\cdot35\cdot3^{14}$.

[P] Trial division certifies primality. For a monic modular factor $h$ of degree $n$, reduce the columns $x^{\ell j}-x^j$ modulo $h$ for $1\le j<n$. If independent, all solutions of $v^\ell=v$ in the quotient are constants. Two distinct irreducible divisors would yield a nonconstant idempotent by Bézout on coprime primary factors. Hence $h$ is a power of one irreducible. The derivative gcd splits a proper power since $n<\ell$. If the columns are dependent, a nonconstant fixed vector $v$ is available. Try gcds with $(v+a)^{(\ell-1)/2}-1$ for $0\le a<128$, accepting only an actual proper split. The replay asserts success at each split, recursively checks the factors and verifies the modular product. No probabilistic irreducibility assumption enters.

[P] Enumerate increasing bit masks of the modular factors, including separate copies for multiplicities. For each subset of the remaining factors of at most half the current degree, center the product and test exact monic integer division, rejecting coefficient-bound violations in either factor. On success peel the divisor and delete its mask. A reducible divisor would have had an earlier proper submask giving a genuine divisor at that time, since it still divides the current quotient. Equally, a reducible final quotient has a divisor of at most half its degree represented by a still-available submask, an impossibility. This works even for repeated reductions. The unreconstructed last factor can coincide with an earlier factor only in the same degree, then also within the centered bound. Modular convolutions and descending reductions accumulate fewer than $32\ell^2<2^{64}$ per slot. Integer long division checks each quotient coefficient before multiplying. By binomial convolution the running coefficients are bounded by $2C\binom{15}{7}<2^{63}$.

[C] The first panel counts positive-weight primitive words and the subset with $K\ge2$. Rirr counts raw irreducible $R$ among all words in the first column of counts. CoreIr, Pirr, both, repR and repP restrict to $K\ge2$, respectively counting irreducible $R$ core, irreducible $P$, their intersection, and repeated factors in either specified core. The final sums use all positive-weight primitive words. The second panel counts words with $K\ge2$ by number of irreducible factors with multiplicity, omitting trailing zero counts. The last panel gives outward rounding at $B=2^{32}$ by integer bisection after clearing denominators. Divide the two $R$ columns by $B$, leaving the $P$ columns unscaled.

[C] `poly.txt` · SHA-256 `9a9fadc1eef528fafdb70e6ecc798a39e9c4234a2a535768e2515e0ae6185d88`

```text
 S   words  K>=2    Rirr  coreIr   Pirr   both  repR repP    sumM_R        sumM_P
 1       1     0       0       0      0      0     0    0           1             1
 2       2     0       1       0      0      0     0    0           2             3
 3       6     3       3       3      3      3     0    0          12            17
 4      12     8       6       8      8      8     0    0          52            65
 5      30    25      13      22     21     21     0    1         260           325
 6      54    48      25      44     42     42     0    2        1014          1149
 7     126   119      51      99     93     93     0    4        4732          5397
 8     240   232     104     200    189    188     0    7       18512         20485
 9     504   495     214     415    391    387     1   12       80064         86037
10     990   980     431     843    797    786     2   18      316030        337845
11    2046  2035     879    1728   1641   1615     3   31     1339052       1397077
12    4020  4008    1809    3529   3368   3319     4   44     5231820       5488405
13    8190  8177    3716    7254   6916   6835     6   74    21838180      22365525
14   16254 16240    7572   14819  14153  14029     8  108    86143694      88767189
15   32730 32715   15353   30174  28892  28707    10  160   352117860     357495125
16   65280 65264   31039   61213  58778  58494    14  222  1398322432    1426063445
 S : Omega(R_core)=1,2,... : Omega(P)=1,2,...
 3 : 3 : 3
 4 : 8 : 8
 5 : 22,3 : 21,4
 6 : 44,4 : 42,6
 7 : 99,18,2 : 93,24,2
 8 : 200,29,3 : 189,39,4
 9 : 415,71,8,1 : 391,93,11
10 : 843,120,12,5 : 797,163,19,1
11 : 1728,267,28,12 : 1641,342,48,4
12 : 3529,440,39 : 3368,579,61
13 : 7254,811,73,37,2 : 6916,1080,161,18,2
14 : 14819,1258,111,49,3 : 14153,1799,251,33,4
15 : 30174,2253,216,67,5 : 28892,3308,452,55,8
16 : 61213,3637,320,87,7 : 58778,5697,689,85,14,1
 S   floor(B*r-)   ceil(B*r+)    minP  maxP
 3    7439101573   12884901888       2     4
 4    6124575077   20848209197       2     8
 5    5502044687   23699029385       2    16
 6    5193615018   24836446938       2    32
 7    5010182932   25331050147       2    64
 8    4888746222   25558270325       2   128
 9    4802478315   25666263238       2   256
10    4738057242   25718665917       2   512
11    4685315803   25744413694       2  1024
12    4642238862   25757158955       2  2048
13    4607709641   25763495354       2  4096
14    4579416878   25766653430       2  8192
15    4555812790   25768229663       2 16384
16    4535822159   25769017008       2 32768
```

### 148.3 continued. Norms, cancellation and the lost evaluation point

**[P] Exact product.** Write $\mathcal R=\operatorname{Res}_z(z^S-3^K,R)$ and $\mathcal P=\operatorname{Res}_t(2^S-t^K,P)$. For either tuple $(A,B,q,f)=(S,K,3,R)$ or $(K,S,2,P)$ put $g=\gcd(A,B)$, $a=A/g$, $c=B/g$, $\alpha=q^{c/a}$. With $\mu_g$ the $g$th roots of unity, the corresponding resultant equals
$$
\epsilon\ \underbrace{N_{\mathbb Q(\alpha)/\mathbb Q}(f(\alpha))}_{X^a=q^c}
\prod_{1\ne\omega\in\mu_g}\ \prod_{\xi^a=q^c\omega} f(\xi),
\qquad
\epsilon_R=1,\quad \epsilon_P=(-1)^{K-1}.
$$
Indeed the monic product over $X^A=q^B$ is the determinant of multiplication by $f$ on the integer power basis modulo $X^A-q^B$. Evaluation at the distinct roots diagonalizes it (a degree below $A$ cannot vanish at all $A$ roots). The sign accounts for the leading coefficient of the second binomial convention. The polynomial $X^a-q^c$ is irreducible by the root valuation denominator $a$ as in §148.2. This proves the norm identification and shows that its factor is always nonzero by positivity at $\alpha$. In particular both resultants are nonzero when $g=1$. For arbitrary $g$ a complete rational zero test is Euclidean gcd with the binomial, since the last nonzero remainder has exactly the common roots by repeated division.

**[P] Primitive joint zeros, including near the critical line.** Let $A_0=1^k0^{s-k}$ and $B_0=0^{s-k}1^k$, $0<k<s$. Form $A_0 B_0 B_0 A_0$. The cyclic one-runs have lengths $k,k,2k$, so the unique longest run forces primitivity. The contributions from the two copies of each block cancel in $R$ when $z^s=-3^k$. Indeed relative to each previous position in the four-block order the block coefficient is multiplied by $z^s/3^k=-1$. Likewise $2^s/t^k=-1$ cancels both pairs in $P$. This includes $10010110$. Taking $k=\lfloor\rho s\rfloor$ and the roots at angles $\pi/s,\pi/k$ gives $D>0$ and roots tending to $2,3$ respectively. One can even keep bounded discrepancy. Use any pair of distinct length-$s$ balanced blocks of weight $k$ with $\gcd(s,k)=1$, e.g. adjacent rotations of a mechanical block. A proper repeat count divides $\gcd(4s,4k)=4$ and would give a half-period, impossible since the first and third blocks differ. The same cancellation applies and each block starts at zero discrepancy. Infinitely many prime $s$ suffice.

**[P] Sharp order away from zero.** Define $H_j=S(K-j)+K i_j$ and $H_-,H_+$ their minimum and maximum. In the notation above,
$$
q^{H_-}\mid\operatorname{Res},\qquad
|\operatorname{Res}|\le K^A q^{H_+}.
$$
Each summand evaluated at each binomial root has $q$-adic valuation $H_j/A$ and ordinary modulus $q^{H_j/A}$. Multiply the ultrametric and ordinary triangle bounds separately. If the minimum is unique the valuation is exact. The inequalities $j-1\le i_j\le S-K+j-1$ imply $K(K-1)\le H_-\le H_+\le S(K-1)+K(S-K)$. Thus at fixed positive limiting density $p<1$, $S^{-1}\log|\operatorname{Res}|=\Theta(S)$ on the nonvanishing subsequence. For $V=o(S)$ both $H_\pm=SK+o(S^2)$, so $S^{-2}\log_q|\operatorname{Res}|\to p$. There is no universal leading constant at fixed density. For $1^K0^{S-K}$ the geometric sums in §148.1 have modulus comparable to $3^{K-1}$ and $2^{(S/K)(K-1)}$ respectively on the binomial circles, by the positive limiting separation from radii $3$ and $2$. Thus the two normalized limits are $p$. Moving all zeros to the front adds $K(S-K)$ to each base-$q$ logarithm of the absolute product, giving $2p-p^2$.

**[P] What the determinant detects.** Put $G=\gcd(|D|,Q)$. Modulo $G$, evaluation at the marked point $2$ or $3$ gives a left null row of the multiplication matrix with first entry one. Multiplying by its adjugate shows that $G$ divides both determinants, even modulo a composite. One may remove the powers of 2 and 3, which are units modulo $D$. This necessary condition can sometimes exclude words. But the determinant takes the product over *all* roots and forgets which evaluation supplied a factor.

**[C] Simultaneous false positive.** For the primitive word $100000110111$ both nonzero resultants are divisible by $3367=D$, yet $G=37$. The two other short witnesses of lengths eight and thirteen in the second panel have coprime $(S,K)$ and give separate false positives with $G=1$. The control with minimum $187$ gives full divisibility on the $R$ side despite $G=D/5$. The examples disprove reverse implications without claiming that every such example passes additional minimum or large-floor conditions.

**[P] Certificate method.** The multiplication matrices use cyclic reduction $X^A=q^B$. Fraction-free determinant elimination replaces each remaining entry $m_{ij}$ by $(m_{kk}m_{ij}-m_{ik}m_{kj})/p$ with preceding pivot $p$ initially one. This follows by induction since each entry at stage $k$ is the determinant bordering the preceding $k$-row leading block by its row and column. Eliminating that invertible block leaves a two-by-two determinant for the next step, each scalar Schur complement being its bordered determinant divided by $p$. Row swaps among remaining rows only permute those borders. All divisions are checked.

For the last panel take $f(xX)$, then iterate $g(X)\mapsto g(\sqrt X)g(-\sqrt X)$ nine times. Roots square, and the ordinary Mahler measure squares, giving $M_x(f)^{512}$. For final coefficients $c_i$ and degree $n$, this measure lies between $\max_i |c_i|/\binom ni$ and $\sum_i|c_i|$, by expanding the root product and by the circle mean. Integer bit lengths give the displayed outward log bounds. The last three words use $K=\lfloor\rho S\rfloor$ and are the full upper mechanical words of slope $K/S$ (`M2`), not prefixes of the slope-$\rho$ word.

**[C] Determinants and point evaluations.** In the first panel a false positive means full $|D|$ divisibility by a nonzero resultant with $G<|D|$. The joint column requires this on both sides. The second panel gives $|D|$, $G$, and the two gcds with $|D|$, then the absolute determinants up to length thirteen.

[C] `examples.txt` · SHA-256 `2ec1847ae86df14ac45dc19005323665b35e47dab557a53a66770baeaba05c53`

```text
S primitive Rzero Pzero Rfalse Pfalse BOTHfalse
1 1 0 0 0 0 0
2 2 0 0 0 0 0
3 6 0 0 0 0 0
4 12 0 0 0 0 0
5 30 0 0 0 0 0
6 54 0 0 0 0 0
7 126 0 0 0 0 0
8 240 8 8 16 0 0
9 504 0 0 9 0 0
10 990 0 0 0 0 0
word Dabs g gR gP absResR absResP (magnitudes omitted above S=13)
10010110 175 7 175 175 0 0
100000110111 3367 37 3367 3367 7688894318885110877977612635581396140872 16804687550322717562503168
11110010 13 1 13 1 3406006066782033 444596224
1111001011010 1631 1 1 1631 127386101702169378492231266642687095937309040 123234875736966261496610816
11110111000 139 139 139 139 27303377923207042092942437495691 30908767192597135360
111111011101101001011110000 5077565 1015513 5077565 1015513 large large
word Q M1R M1P 512log2(M2R) 512log2(M3P) 512log2(Q)
10 1 1 1 (-1, 0) (-1, 0) (-1, 0)
110 5 3 2 (810, 812) (810, 812) (1187, 1189)
11110111000 2363 729 128 (4868, 4870) (4868, 4870) (5736, 5738)
111111011101101001011110000 189900931 43046721 4194304 (12983, 12985) (12983, 12985) (14079, 14081)
10010110 259 27 64 (3510, 3514) (3071, 3073) (4103, 4105)
1101011010101101010 826391 59049 131072 (8783, 8792) (8703, 8705) (10063, 10065)
110110110101101101011011010 548440271 43046721 33554432 (13228, 13248) (13029, 13043) (14862, 14864)
1101101101011011010110110110101101101011011010 490121922519007 22876792454961 17592186044416 (23025, 23065) (22777, 22799) (24984, 24986)
```

### A stronger test at arbitrarily high minima

**[P] Theorem.** For every prescribed floor $B$, there are primitive words with $S=\lceil K\log_2 3\rceil$, $D>0$, $K/S\to\rho$ and bounded discrepancy, based at the minimum of a positive rational cycle above $B$, for which both resultants vanish yet $D\nmid Q$. In fact their reduced denominators are exponentially large. They falsify the proposed resultant criterion. Their orbits lie outside the positive integer target.

*Proof.* Use the bounded-discrepancy variant of the §148.3 construction (`E2`). Here $A_0$ is **not** $1^k0^{s-k}$. It is the upper mechanical block of slope $k/s$, with letters $\lceil (n+1)k/s\rceil-\lceil nk/s\rceil$ for $0\le n<s$, and $B_0$ is $A_0$ rotated left by one place. The word is $A_0B_0B_0A_0$, of length $S=4s$, with coprime $(s,k)$, $k=\lfloor\rho s\rfloor$, $K=4k$. The blocks are distinct since $\gcd(s,k)=1$. The cancellation and primitivity arguments of §148.3 use only the common length and weight of the blocks, so they apply verbatim. With the unbalanced blocks $1^k0^{s-k}$ the discrepancy grows with $s$ and the bound $E_j\ge-2\log3$ below fails. Put $X=2^s$, $Y=3^k$, $a=Q(A_0)$, $b=Q(B_0)$. Then
$$
D=(X-Y)(X+Y)(X^2+Y^2),\qquad
Q=(X+Y)\big((X^2-XY+Y^2)a+XY b\big).
$$
This is block concatenation in the affine recurrence. Since $a,b$ arise from different parity classes of the same weight, they differ even modulo $X$ by the parity bijection. They are between zero and $3^s-2^s$. Reducing the parenthesis modulo $X^2+Y^2$ leaves $XY(b-a)$, with $XY$ a unit. Hence the reduced denominator of $Q/D$ is at least
$$
\frac{X^2+Y^2}{\gcd(X^2+Y^2,b-a)}>(4/3)^s.
$$

For a left rotation $w'$ moving bit $e$ of $w$ to the end, termwise comparison gives
$$
zR_{w'}=3^eR_w+e(z^S-3^K),\qquad
2P_{w'}=t^eP_w+e(2^S-t^K).
$$
Thus both joint zeros persist, as does the reduced denominator since $D$ is coprime to six. Evaluating the first identity gives $Q(w')/D=(3^e Q(w)/D+e)/2$. This is precisely the shortcut on rationals with odd denominator. The current numerator has parity $e$ since $Q(w)\equiv e\bmod2$. Rotation therefore visits a genuine rational cycle, of least period $S$ by primitivity.

We can take unbounded coprime $s,k$ with $0<\rho s-k<\rho/4$. The phase-net proof in §147.3 supplies positive indices with $\{\rho s\}$ tending to zero from above. Reduce $(s,\lfloor\rho s\rfloor)$ by its gcd. This divides the positive error by the same gcd. The reduced denominators must be unbounded because no fixed finite set of positive denominators can yield errors tending to zero for irrational $\rho$. Hence $0<S-K/\rho<1$, so $S=\lceil K\log_2 3\rceil$ exactly.

The joint zeros are exactly the $s$ roots of $z^s=-3^k$ (respectively $t^k=-2^s$): the referee found the rational gcd with the binomial to be exactly $z^s+3^k$ (respectively $t^k+2^s$) on every certified row with $s\le46$. Each block starts at discrepancy zero relative to $k/s$. Each mechanical block has absolute prefix discrepancy at most one, also after cyclic rotation by subtraction of two rounding errors. Thus after an arbitrary cut the whole word has discrepancy at most two. For every rotation $i_j\log2-(j-1)\log3\ge-2\log3$, since $k/s<\rho$. Consequently $Q\ge K3^{K-1}/9$ and $0<D<3^K$. Every cycle member exceeds $K/27$. Choose $K>27B$ and rotate to the minimum. This gives the obstruction even above $2^{71}$ on the exact critical line.

**[C]** The next panel uses the upper mechanical block and its one-place left rotation, as defined in the proof. The tabulated minima are small and not monotone in $s$. The floor $B$ is reached through the proved bound $x>K/27$, not through the table (`M9`). The checker verifies the exact block identity, primitivity, critical chamber, strict lower bounds, two polynomial divisors on the original word and the denominator on every rotation. The minimum is multiplied by one million and rounded down. The last column is the maximum absolute discrepancy before the minimum rotation, multiplied by $s$.

[C] `high.txt` · SHA-256 `c0e568ba2953251db3844daff8e4ddfc8d4febd5f22a5b9b48fb3227c4e4ecd0`

```text
s k floor(10^6*min) reduced-denominator-bits initial-discrepancy-numerator
5 3 3679977 11 4
8 5 20287825 21 7
27 17 89857216 75 26
35 22 49137403 103 34
43 27 38179489 127 42
46 29 234801334 134 45
111 70 386174608 330 110
157 99 323558297 466 156
257 162 194212833 770 256
```

## Adversarial audit and elimination filter

**[R: [Wave 60 autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, Theorem M and rows F0–F8; [Wave 82 autopsy](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md), Steering Lemma; [Wave 99A autopsy](../autopsies/wave99a-theorem-m-inversion-and-f10.md) §3; [Wave 110A autopsy](../autopsies/wave110a-c105-extremal-trees-and-c106-quadratic.md) §2; [Wave 115B autopsy](../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md), Theorem 13; [Dossier #21](./rotating-local-limit-and-fusion-graphs.md), rows F-REC and F-LOC]** These are the audit categories. They are used as **audit vocabulary only** (`E1`). No theorem, constant or hypothesis is imported from them. Dossier #21 is partly conditional on its inputs (D7) and (PT), and the companion Continent 105 material of the Wave 110A record contains items flagged for external review. None of that conditional material is used here, and the F11-NF row cited from Wave 110A §2 is used only as a label. **[P]** The logical test is soundness. An implication valid uniformly in a class with a countermodel cannot conclude a property false in that countermodel. The following is a scope audit, with no assertion that one countermodel realizes all rows at once.

- **F0, periodically linear maps.** Digit arithmetic applies to other odd multipliers and offsets. Their cycling controls prevent any inference of global attraction from that structure.
- **F1, closed local tests.** A finite parity cylinder always lifts. The two marked evaluations even have rigid 3- and 2-adic valuations. Neither fact checks divisibility outside those primes.
- **F2, sparse stability.** Editing at 5 and 11 suffices to close the four-step cycle in the panel. Any property insensitive to these edits cannot alone force a single basin.
- **F3, bounded offsets.** The odd escaping ray requires only 1 and 7. The constant-offset factorization fails at the precise step of pulling $d$ outside the sum.
- **F4, statistics.** The typical-angle and face estimates are distributional. They furnish no pointwise exclusion on exceptional words and no density-one theorem about the entire basin.
- **F5a, rational fixed points.** The word equation defines a rational fixed point without guaranteeing integrality. The 187 control exhibits the missing denominator.
- **F5b, nonuniform rank.** Degrees, transfer counts and determinant sizes grow with the word. There is no rank-uniform saving in the gcd estimate.
- **F6, equivalences.** Regularity of the inverse tree would already imply the target. The graph and memory lower bounds require no assertion about that regularity.
- **F7, termwise spectral tests.** Fourier coefficients here distinguish residual columns or bound angular discrepancy. Neither operation establishes cancellation in the single divisibility class.
- **F8, entropy and capacity.** Entropy $\log2$ occurs even in the multiplying-by-five control. It counts traces without implying a distribution of high integer lifts.
- **F9, lift blindness.** Exact carry states retain lifts at a finite cut. The proposed exclusion loses them when replacing the full continuation by its complexity. The residue of an offset does not fix its higher digits.
- **F10, inverse attachment.** $I_k$ uses exact preimages at its own depth. The number of states of that language does not assign arbitrarily high paths to a low target.
- **F11-NF, number fields.** The Newton and norm arguments use valuation and product identities. They provide no additional global integrality principle special to the positive rational integers.
- **F12-GGT, affine displacements.** No finite list of building-place lengths is used to infer an integral fixed point. Even the pair of global resultants can lose the identity of the root modulo $D$.
- **F-REC, shared records.** The two evaluations equal the very same $Q$. Their constraints cannot be multiplied as if independent. Likewise the two orders in the lower bound use a single crossed matrix.
- **F-LOC, local limits.** Neither finite digit neighborhoods nor typical local root statistics establish membership of a particular start in the basin.

### Referee decisions

**[P] Signs and boundaries.** The positivity condition on $D$ is essential. Negative-offset controls have negative $D$. A zero initial digit can produce a zero root, which must be removed for the slope and log-radius arguments. $K=1$ has constant cores and no angles to average. Consecutive ones give the geometric-series check, and long initial zero runs invalidate any span-free critical-circle claim. The stopping-time proofs allow $\infty$ explicitly. Shortcuts change the clock, preserving the reachability target alone.

**[P] Hypotheses and bridge replacement.** No Brownian limit, equality of complex and non-Archimedean moduli, or probabilistic primality test is needed. Keeping the marked evaluation repairs the determinant's false positives but restores the original divisibility question. The nonzero simultaneous false positive tests the determinant implication with no minimum assumption. The separate vanishing family passes both the critical-line and large-minimum conditions on rational cycles. Removing it by a new restriction would require a fresh necessity proof and a quantitative saving for all actual candidates. There is no gain claimed at $2^{71}$ or any other verification floor.

**[H] Remaining gaps.** Sharp constants in the exponential automaticity rates, the optimal angular error, and a domain-specific exclusion using integer carries and the global unit offset remain open in this sprint. There is no general regularity criterion proved here for arbitrary basins, nor any claim of closed-form prefix minima for arbitrary moduli. Neither cycle uniqueness nor exclusion of divergent orbits follows.

### Reproduction

**[C]** The Stage-1 bundle is replayed by its master script under `ulimit -v 240000` and `timeout 12s`. The master verifies source and output digests, checks the frozen statement, regenerates each numerical panel from code or the specified shard certificates, and compares a rebuilt manuscript byte for byte. The sixteen long-census rebuilds are independent of the short replay as detailed in §147.3. The programs use C11 with GCC integer extensions and Python integer or rational arithmetic. No symbolic factorization package, floating-point decision or Lean build is needed. As shipped, the shell scripts hard-code the bundle directory and an absolute checkout path for the frozen statement (`E4`). A relocated copy replays byte for byte once those paths are rewritten, with the source manifest checked on the unmodified copy.

## Referee Certification Record

**Verdict: `CERTIFIED WITH ERRATA`.** Cross-model hostile Stage-2 referee audit (Wave 136) of the Wave 120A Stage-1 manuscript and verification bundle. The audit found **0 fatal errors**, **4 repairable errata** (absorbed above) and **9 minor notes**. Every displayed numerical panel was recomputed by new code written from the mathematical definitions, with no reuse of Stage-1 code, and every job ran under `ulimit -v 240000` and `timeout 12s`.

**Replay and integrity.**
- All 65 bundle digests, all 16 shard digests and the frozen statement hash verify.
- The Stage-1 short replay passes in about 6 s and rebuilds the manuscript byte for byte.
- All 16 base-6 shard certificates were regenerated separately (each at most 4.3 s) and are byte-identical.
- A relocated copy passes after its hard-coded paths are rewritten (`E4`). No stale temporary directories remain.

**Independent recomputation.**
- **Prefix automaticity.** Direct exact tree interning reproduces the rows for base 2 ($m=2,3$ and unreduced), base 3 (all three) and base 6 ($m=3$ and unreduced) exactly. This gives $A_2=342$ and $A_3=40878$ at $N=14$. An exhaustive minimal-DFAO backtracking search equals the closed formula $M_N+\mathbf 1_{D_0(N)=D_0(N-1)}$ in all 26 small cases.
- **Base-6 parity census.** A sharded exact scan of every integer below $6^{14}$ (all of which descend) reproduces the whole row $N=1,\dots,14$, ending at **$A_6=61391750$**. It gives $D_1=10$, $D_2(11)=D_2(12)=554$, $D_3(10)=3656610$ and $D_3(11)=4585296$. All 60,466,175 depth-4 trees were hashed, and every hash collision was re-verified label by label. The scan gives $c_9=28$, $c_{10}=3140$, 6,274 marked roots, no depth-5 collision and mod-16 separation of every duplicate.
- **DFA census.** All 14 rows (364 entries) are identical, by explicit construction and Moore minimization. For ternary LSB with $k\ge12$ an independent rotation-class count was used, and it was cross-validated against explicit minimization for $k\le11$. The orbit factor $2^{\max(0,h-4)}$ holds in 37/37 cases, and the $W_k$ formula in 14/14.
- **§147.1 panels.**
  - The fibre panel and the token algorithm hold on all 13,888 four-digit inputs.
  - The entropy trace count $q^j2^{j+n-1}$ holds in 24/24 cases.
  - The delayed Mealy rows hold by direct enumeration for $k\le7$, by the warm-sum identity for $k\le10$, and by brute-force residual counts for small $k$.
  - The ternary MSB sizes hold by Choffrut residuals for $k\le5$.
- **Diagonal construction.** It was reimplemented from the proof. All 9 tabulated rows are reproduced, including class and sample sizes, and 7 further parameter sets in bases 2, 5, 6, 7, 10 and 12 pass.
- **§148 panels.** A different factorization method (multi-prime degree sieve plus Zassenhaus with exact recombination) reproduces every `poly.txt` entry. At $S=16$ this means 65,280 primitive words and 58,494 jointly irreducible. Further results:
  - Newton face totals hold for $S\le14$, with valuation-based faces equal to the chain on all 8,190 words with $S\le12$.
  - The generating function holds in all 105 cells.
  - All 323 coprime pairs are verified, with irreducibility on both sides.
  - Mahler and Graeffe bounds hold on 930 words.
  - The `examples.txt` counts and witnesses are reproduced. In particular $|\mathcal R|$ and $|\mathcal P|$ for `100000110111` were confirmed by a third, determinant-based method.
  - All 9 `high.txt` rows and their algebraic identities are confirmed.
- **Controls.** All 15 control rows are reproduced.

In total about 85,000 counted assertions, 65,536 exact factorizations and $7.8\times10^{10}$ exact first-descent evaluations, with 0 unexplained mismatches.

**Proof audit.** Every proof in §§147.1–147.3 and §§148.1–148.3 was re-derived line by line, including the theorems, lemmas, corollaries, edge cases, quantifiers and tags. No failing step was found. The improved separation lemma and the binary LSB refinement are compressed, but they close as written (`M6`).

**Absorbed errata.**
- `E1`: the F0–F12, F-REC and F-LOC audit rows were imported by bare locators from records that include conditional or externally flagged material (Dossier #21 inputs (D7) and (PT); flagged Continent 105 items alongside the cited Wave 110A §2). They are now linked and marked as audit vocabulary only.
- `E2`: the high-minima theorem reused the names $A_0,B_0$ from the unbalanced construction. The proof requires the balanced blocks, namely the upper mechanical block and its one-place left rotation; this is the convention that reproduces `high.txt`. The definition is now explicit.
- `E3`: $\Gamma_\sigma^{(b)}$ and $\Gamma_\Phi$ were used without explicit definitions. $\Gamma_\Phi$ is now defined as the equal-length binary parity graph.
- `E4`: absolute replay paths were removed. Relocation of the shipped replay is documented.

**Minor notes.**
- `M1`: the martingale increment width is $1/(S-t-1)$. The $2/S$ bound is unaffected.
- `M2`: the last three Mahler-panel words are full upper mechanical words, not prefixes.
- `M3`: the two-edit control row is now explained.
- `M4`: the outward Mahler intervals in `examples.txt` are loose by one or two units. The row `10` prints $(-1,0)$ for the exact value $0$.
- `M5`: the `Rirr` column depends on rotation, through the factor $z^{i_1}$.
- `M6`: the improved separation bounds rest on compressed arguments with implicit constants $C_m$. The main two-sided theorem does not use them.
- `M7`: referee coverage is limited in several places.
  - Ternary MSB sizes were brute-forced only for $k\le5$.
  - Mealy warm counts were enumerated directly only for $k\le7$.
  - The minimal-DFAO brute force covers 26 small cases.
  - The tie-corrected limit $\Delta(p)$ is checked only through the exact finite generating function ($S\le14$).
- `M8`: the `auto14.txt` header labels the depth-two column $D_2(12)$ while the text cites $k=11$. Both equal 554.
- `M9`: the joint zeros are exactly the roots of $z^s=-3^k$. The tabulated minima do not grow with $s$, and the floor is reached only through the proved bound $x>K/27$.

No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **[H] `Collatz.Conjecture` remains open; neither direction is established here.**
