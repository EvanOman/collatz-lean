# Stage-2 Certified Dossier #39 — Random Signs, Quenched Slopes and the Cost of Excluding Cycle Words (Continents 145–146)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 120B and Cross-Model Hostile Referee Certification Wave 135; errata `E1–E4` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) **remains open**. Nothing here proves or disproves it.
>
> **External dependency map (`[R]`):**
> - **(DP)** A. V. Doumas and V. G. Papanicolaou, *A randomized version of the Collatz 3x+1 problem*, [arXiv:1503.03658v1](https://arxiv.org/abs/1503.03658). The odd-clock map is (2.1) (p. 2) and the four-offset law is (2.5) (p. 3). The fair-sign open question \(P\{\limsup X_n=\infty\}=0\) is posed in Remark 1 (pp. 4–5). Locators were checked on source. The paper is cited for context only; no lemma is imported.
> - **(SdW)** J. Simons and B. de Weger, *Theoretical and computational bounds for m-cycles of the 3n+1 problem*, [Acta Arithmetica 117 (2005), 51–70](https://math.deweger.net/papers/%5B35%5DSidW-3n%2B1-ActaArith%5B2005%5D.pdf). It is cited for context on fixed-run cycle exclusion (m ≤ 68), and no lemma is imported. Its pinpoint locators were not machine-checked on the scanned file.
> - **Repository inputs** (unflagged, used for orientation and audit vocabulary only):
>   - [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3.
>   - [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2 (Tests 59, 64, 76, 84, 93, 94, 117, 138 and 153).
>   - The [Theorem M autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, the [Wave 99A autopsy](../autopsies/wave99a-theorem-m-inversion-and-f10.md) §§1–3 and the [Wave 90 autopsy](../autopsies/wave90-c53-proof-complexity-and-c54-prime-flow.md) §1.
>   - The F-REC/F-LOC rows of [Dossier #21](./rotating-local-limit-and-fusion-graphs.md) (`E1`). That dossier is partly conditional on its inputs (D7) and (PT); neither they nor any of its theorems are used here.
>   - The Stage-1 record is the [Wave 120B autopsy](../autopsies/wave120b-c145-random-environment-and-c146-cycle-proof-complexity.md) (Tests 172–173).
>
> **Scope boundary:** permanent theory and fast-kill controls.
> - **Part I (C145)** studies random-sign \(3x\pm1\) and random-multiplier \(3x+1/5x+1\) dynamics. Theorem A: one shared 2-adic residue attains the adversarial optimum, and uniform power contraction fails at every bias since \(9>8\). Corollary A2: a contracting clock must cross the shared prefix with probability \(\ge1-\rho^{1/(1+\theta)}\). Theorem B: the unique stationary law is \((\delta_1+p\delta_2)/(1+p)\), and 5, 17 form one transient class. Theorem C: fiberwise shift conjugacy, \(p_c=\log(4/3)/\log(5/3)\), \(L_{\rm odd}<L_{\rm cal}<L\), and a two-sided supremum tail of order \(z^{-q_*}\).
> - **Part II (C146)** treats cycle exclusion as communication, degree and proof complexity. Theorem E gives exact active-label formulas. Theorem F: at \(S=4r,\ K=A=2r\) the full-modulus rank is 2 while the proper divisor \(4^r-3^r\) has rank \(\ge2^r-1\). Theorem D gives linear cube and slice degree. The G-system PC/NS census holds through \(S\le18\). Theorem H gives linear SA/SOS degree on a compact unrotated flow encoding for infinitely many impossible coprime signatures, verified through \(S=11{,}972\). A minimum-start inequality kills that hard family.
> - Both proposed direct proof implications fail at Gate 0. **[H] No positive engine survives against the frozen statement.**

[P] means an informal proof, [C] an exact finite certificate, [R] a localized external statement and [H] an unresolved claim or proposed implication requiring more input. A tag governs the following paragraph, proof, display or table until superseded. Logarithms without a subscript are natural. No result has Lean status.

**[P] Abstract.** One shared binary residue attains the random-sign adversary's two-state optimum at each finite horizon. No interior sign bias gives uniform fixed-horizon power drift. A contracting stopping rule would have to cross the shared prefix with positive probability. The stationary law is supported on two integers. For random multipliers the quenched log moment depends on which clock samples the environment. Both clocks give the same almost-sure slope exponent and the same annealed integrability threshold. On the cycle side, communication is controlled by common labels. A proper divisor can have exponentially many such labels when the full modulus has two. A change of polynomial basis gives linear degree on the cube and a minority-weight bound on every nonempty slice. Finally, a robust fractional slice embedded in actual Collatz coefficients gives **linear** Sherali–Adams and sum-of-squares lower bounds for a compact unrotated formulation of infinitely many impossible signatures.

**[C] Computational scope.** All splits and all positive divisors of $|2^S-3^K|$ for $1\le K\le S\le18$ are covered for the raw communication and spectral tests. The degree census for refutations uses the full modulus and the explicit system G. Exact arithmetic also checks small pseudo-moment matrices and large coefficient embeddings.

**[H] Limits.** The integer random-sign hitting problem remains unresolved here. Neither the invariant law nor the Haar slope laws settle it. The hierarchy family is eliminated by an orbit minimum inequality. No exclusion of general positive Collatz cycles, no exclusion of divergent orbits, and no proof of `Collatz.Conjecture` results.

## 0. Contract and Gate 0

[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), `step`, `iter` and `Conjecture`] The frozen predicate is that each positive natural number reaches 1 in finitely many ordinary steps. [C] The SHA-256 checked by replay is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [P] One step halves an even input and sends an odd input to $(ax+b)/2$. At $a=3,b=1$, $t$ such steps use $t+O_t$ frozen steps, where $O_t$ counts odd inputs. Each skipped intermediate $3x+1$ exceeds one. The reachability events agree. All integer chains start positive unless explicitly extended. Logs without a subscript are natural. The sign model uses $a=3$, iid $b=1,-1$ with probabilities $p,1-p$. The multiplier model uses $b=1$, iid $a=5,3$ with probabilities $p,1-p$. Assume $0<p<1$ unless discussing endpoints.

[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3 and [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2, particularly Tests 84 and 94] The preflight separates the split congruence, absolute spectral norm, and compact Boolean flow from earlier direct-equation and stopping-indicator tests. This is a Stage 0–2 investigation. [P] means an informal proof, [C] an exact finite certificate, [R] a localized external statement, [H] an unresolved claim or proposed implication requiring more input. Bracketed status on a theorem covers its proof. No result here has Lean status.

### 0.1 Two proposed implications and their elimination tests

**[P] A · survival probe.** A positive start avoiding 1 gives surviving all-plus prefixes with probability at least $p^t$. A bound $C(n)e^{-ct}$ with $c>-\log p$ would contradict this by a diverging log margin $t(c+\log p)-\log C(n)$. [H] The two required inputs were a worst-input contraction and enough survival decay to pay for the specified sign sequence. [P] Theorem A kills the first for power drift. The minus-loop lower bound in §1.3 independently prevents this rate for biases with $(1-p)^2\ge p^3$. The stochastic argument is discarded as a deterministic proof route.

**[P] B · integral-match probe.** A least-period cycle avoiding 1 gives a primitive word, an exact positive lift and at least one accepted split cell. A separate counting engine bounding the primitive count by $e^{-g(S)}$, $g(S)\to\infty$, plus exclusions of the finite remainder would close the cycle half. [H] The gaps are (1) enforcing the oriented integral lift, (2) proving zero without first tabulating the accepting cells and (3) controlling all signatures. [P] Theorem F defeats the proposed rank scaling. Theorem H separates degree from arithmetic exclusion. Neither furnishes a counting margin. No gain at a verification floor, including $2^{71}$, is claimed.

### 0.2 Five executable comparisons

[C] `controls.py` uses the same accelerated convention. The integer columns are multiplier, offset, start, period, weight, signed $D$, $Q$, and denominator of $Q/D$. Polynomial rows give offset mask, distinct cyclic states and numerator mask. Ray rows give seed, changed offsets in 512 steps, terminal bit length and SHA-256 of its decimal digits.

```text
3 -1 5 3 2 -1 5 1
3 -1 17 11 7 -139 2363 1
3 5 187 27 17 5077565 189900931 5
5 1 13 7 3 3 39 1
5 1 17 7 3 3 51 1
F2 13 [2, 1, 7] 2
F2 31 [7, 11, 1, 14] 7
F2 35 [2, 1, 16, 8, 4] 2
F2 35 [7, 21, 14] 1
F2 35 [13, 26] 1
ray 27 257 305 53aaf2bd7c7adcb7cd0b4079404b6fd6dc66588ff50ebcc3660def291078d044
ray 1009 257 310 84918274a9651b0e6a36d03f2c4e25a03fd52ac3bfa2cdf8a0908ae0d33f9683
```

[P] The lines that fail are specific.

1. **Minus one.** The unsigned residue gate cannot see the change in the sign of $D$ needed for positivity. Recovery of a single limiting stationary core does not exclude the loops through 5 and 17.
2. **Plus five.** The lift needs $D\mid5Q$. At 187 the denominator left in $Q/D$ is exactly five. Replacing $5Q$ by $Q$ loses an actual orbit while leaving local unit tests away from five unchanged.
3. **Fivefold multiplier.** The shift proof still works. The real contraction sign reverses at this endpoint since $5>4$, and the observed cycles coexist with that Haar exponent.
4. **Carry-free arithmetic.** Interpret a mask as a polynomial in $z$, multiplication by 3 as multiplication by $1+z$, and addition as XOR. Divide by $z$ each step after applying the odd rule when needed. The program verifies $(z^S+(1+z)^K)x=bQ$ by carryless products. The parity and word identities survive. The real order, positivity and Archimedean product argument do not. These witnesses have periods greater than one. The two additional cycles at mask 35 avoid 1 entirely.
5. **Sparse steering.** On the selected ray use $d(x)=1$ at $3\bmod4$, $7$ at $1\bmod4$, and use the ordinary rule elsewhere. Every successor is odd and exceeds $3x/2$, so the prescription is consistent and changes $O(\log X)$ inputs below $X$. Both seeds define separate examples. The numerator now has position-dependent coefficients. For each fixed horizon only $O_t(\log X)$ starts below $X$ can first meet a change, since prior steps follow the ordinary map with at most two preimages per step and values $O_t(X)$. Local counts miss a whole divergent path.

[P] The control rule rejects the two proposed global arguments at this stage. The remaining sections establish results about the specified stochastic and algebraic objects only.

## 1. Random signs on positive integers

### 1.1 A worst environment attained with one common input

**[P] Theorem A.** Write $X_0=x$, let $O_t$ be the number of odd inputs before time $t$, and set $A_t=3^{O_t}2^{-t}$. Put $r=\max(p,1-p)$, $a=(3/2)^\theta,\ b=2^{-\theta}$. For every $\theta>0$, the exact shared-bit answer at infinity is
$$
 \lim_{L\to\infty}\sup_{x\ge L} E_x (X_t/x)^\theta
 =\max_{x\in\mathbb Z_2}E_x A_t^\theta
 =U_t,\qquad
 \binom{U_t}{W_t}=
 \begin{pmatrix}ar&a(1-r)\\ b&0\end{pmatrix}^{t}
 \binom11 .
$$
Here $U,W$ refer respectively to odd and even starting states. The ordinary real ratio is defined only on positive starts. For an exact formula at a **finite** cutoff see below.

*Proof.* An even input gets factor $b$ and the oracle may choose the better next state. An odd input gets $a$, with two consecutive children, hence probability at most $r$ of an odd child. The displayed recursion indeed has $U_t\ge W_t$, by induction since $ar$ alone need not exceed $b$ but $U_{t-1}\le 3^\theta W_{t-1}$ for $t\ge2$, and $a/b=3^\theta$. Explicitly, $bU_{t-1}\le aW_{t-1}\le U_t\le aU_{t-1}$ given the preceding bounds, starting with equality of the initial entries. This gives the oracle upper bound.

Choose $s=-1$ for $p\ge1/2$ and $s=1$ otherwise. On the signed representatives $s,2s$ the favored sign fixes $s$, the other moves it to $2s$, and halving returns it. All sign strings from $x\equiv s\bmod 2^t$ have exactly those parities through the first $t$ inputs. Indeed equal parity makes differences transform by $1/2$ or $3/2$, spending one bit. Thus one residue realizes the entire oracle, even on mutually incompatible histories of the signs. Starting at $2s$ gives the even optimum. Finally $X_t=A_t x+B_t$, with $|B_t|\le(3/2)^t-1$ by induction. For fixed $t$ the normalized error tends uniformly to zero, proving the equality. ∎

**[P] Exact finite-cutoff prescription.** For each $c\bmod 2^t$ let $x_c$ be its first positive representative at least $L$. For each padded sign string $e$ of length $t$ compute $A_e,B_e$ by the preceding affine recursion at residue $c$. Define
$$
 F_c(z)=\sum_e p^{\# +}(1-p)^{\# -}(A_e+B_e z)^\theta.
$$
For $\theta\ge1$ take the larger of $F_c(0)$ and $F_c(1/x_c)$. For $0<\theta<1$ also test the two consecutive points of $1/(x_c+2^t j)$, $j\ge0$, bracketing any interior stationary point of $F_c$. Take the largest answer over $c$. This is the exact supremum by convexity or concavity on the whole interval, where each affine base is positive by its endpoint values. The derivative is strictly decreasing in the concave case unless all intercepts vanish. The point zero represents a limit. A supremum attained only there is no finite maximum.

**[P] Corollary A1. The set of admissible biases is empty.** Strict contraction with positive state weights for the oracle requires and suffices that
$$
 ar+ab(1-r)<1 .
$$
Indeed the positive eigenvalue $\lambda=(ar+\sqrt{a^2r^2+4ab(1-r)})/2$ has a positive eigenvector $(1,b/\lambda)$, with $\lambda>b$ by the characteristic polynomial at $b$. Comparison with this vector also gives exponential growth rate $\lambda$. Necessity follows by applying any proposed weighted bound at both signed representatives or by eliminating the two weights. The left side is a convex mixture of powers with value one at zero and derivative $\log 3-(2-r)\log 2>0$, since $2-r\le3/2$ and $9>8$. Even the fair sign fails. A fixed horizon with $U_t<1$ would imply decay by iterating the nonnegative matrix, impossible.

**[P] Stronger stopping obstruction.** From $x_m=2^m+s$, for any stopping time $1\le\tau\le m$ observing no future signs,
$$
 X_j=2^{m-j}3^{O_j}+s_j,\quad s_j\in\{s,2s\}\quad(0\le j\le m).
$$
There is no consecutive even pair on this path before $m$. Thus $O_j\ge j/2$, giving uniformly exponentially small relative error in the display as $m$ grows. Every even input was preceded by an unfavorable odd toss. The expected number of these tosses before $\tau$ is $(1-r)E O_\tau$ by conditioning just before each toss. Consequently
$$
 E\log_2(X_\tau/x_m)\ \ge\
 \left(\frac{\log_2 3}{2-r}-1\right)E\tau-o(1).
$$
Convexity of the exponential rules out uniform power contraction even with this adaptive budget. Moreover if $x^{\alpha-o(1)}\le V(x)\le x^{\beta+o(1)}$ with $\alpha\ge0$ and $P^tV\le\rho V$ outside a finite set, then
$$
 \beta\ge\alpha\frac{\log_2 3}{2-r}+\frac{\log_2(1/\rho)}t .
$$
Iterate to $t\lfloor m/t\rfloor$ while every path is outside the set, use the log bound and Jensen, divide by $m$, and take the limit. In particular no $x^{\theta+o(1)}$ works. This argument says nothing adverse about a drift with an unbounded clock allowed to run beyond those bits or about a highly irregular potential.

**[P] Corollary A2. An unbounded clock must cross the prefix with positive probability.** For any sequence of possibly randomized nonanticipating clocks on $x_m$, if
$$
 E_{x_m}(X_\tau/x_m)^\theta\le\rho<1
$$
for all sufficiently large $m$, with $\tau$ almost surely finite, then
$$
 \liminf_{m\to\infty}\Pr_{x_m}(\tau>m)\ \ge\ 1-\rho^{1/(1+\theta)} .
$$
On the infinite signed-representative process itself **no** almost surely finite clock contracts the homogeneous power, even one of infinite mean.

*Proof.* Extend the representative parity history beyond the $m$ shared bits using the same underlying tosses. At successive odd return times the reciprocal slope multiplies independently by $2/3$ or $4/3$, with conditional mean factor $(4-2r)/3\le1$. Stop at $\tau\wedge m$, finishing the current odd-to-odd block if at an even state. The completed block count is a bounded stopping time for the block filtration, since by each block end one knows whether the clock has already stopped. Unused tosses can be included in that filtration. Summing expected increments times the indicators that the next block is used gives expected reciprocal slope at most one. Completing an outstanding halving only increases the reciprocal. Hence $E A_{\tau\wedge m}^{-1}\le1$. On the infinite representative process the same bound holds at any almost surely finite $\tau$ by nonnegativity and passage to the limit. Hölder applied to $A^{\theta/(1+\theta)} A^{-\theta/(1+\theta)}$ on an event $F$ gives
$$
 \Pr(F)^{1+\theta}\le \mathbb E[A^\theta 1_F]\,(\mathbb E A^{-1})^\theta .
$$
First take the whole space for the infinite process. For the integer start take $F=\{\tau\le m\}$ and $A=A_{\tau\wedge m}$. On this event $X_\tau/x_m=(1+o(1))A$ uniformly by the preceding shared-prefix formula. Substitution proves the asserted lower bound. ∎

[C] The first two power moments of the homogeneous maximum, scaled and rounded down, follow. All residues at every horizon one through ten were evaluated independently of the two-state recursion. A separate stopping recursion through horizon 64 takes the larger of one and the expected next reciprocal factor times the remaining envelope. It checks that the odd envelope stays one and the even envelope is two at positive horizons. At the critical bias of §2 both rational endpoints certify the same floors by monotonicity in $r$ in the recursion.

```text
p B10_1 B10_2 [floor 10^8]
1/10 3160891025 145228127067
1/4 1290317986 37450163041
1/2 312482070 2874013017
pc 441158453 5689299942
3/4 1290317986 37450163041
9/10 3160891025 145228127067
```

### 1.2 Communication and stationarity

**[P] Theorem B.** For $0<p<1$ on the positives the only recurrent class is $\{1,2\}$. It is closed, aperiodic and positive recurrent, and the unique stationary probability is
$$
 \pi_p=\frac{\delta_1+p\delta_2}{1+p}.
$$
All other states are transient. If zero is included it is a separate absorbing singleton, and all stationary probabilities are mixtures with $\delta_0$.

*Proof.* At each odd $x>1$ choose the even child and halve at least once more, reaching an odd $y\le(3x+1)/4$ after stripping powers of two. Thus $y-1\le3(x-1)/4$. Every positive start has a finite positive-probability path to 1. The core rows in order are $(1-p,p)$ and $(1,0)$. They give the formula by balance and finite mean returns (from 1 the mean is $1+p$, from 2 it is $1+1/p$). From any other state erase loops on a path to the core, so each visit has a fixed positive probability of no return. Iteration gives a geometric upper bound on the number of visits. A stationary probability cannot charge any such point, since the mass flowing into the closed core by time $j$ must be zero for every $j$. In particular there is **no stationary tail above 2**. ∎

**[P] Transient structure.** Multiples of three and powers of two outside the core form singleton classes individually. Once an odd input is used its output is prime to three, and pure halvings cannot cycle. Powers of two lead deterministically to the core. Every non-power of two can reach 5. Strip initial twos and induct on the remaining odd $x\ge3$, using the preceding down choice unless it gives 1. The exception is $3x=2^k+\sigma$, $\sigma=\pm1$. Its odd child is $2^{k-1}+\sigma$. For $k\ge7$ two successive down choices with exactly two halvings each land at $9\cdot 2^{k-5}+\sigma$, strictly between 1 and $x$. Here the choices at $2^\ell u+\sigma$ use offset $\sigma$ to give $3\cdot2^{\ell-2}u+\sigma$. The smaller exceptions are $3,5,11,21$. Use $3\to5$, $11\to17\to26\to13\to20\to10\to5$, and $21\to31\to46\to23\to34\to17$. State 5 needs no move. In particular 5 and 17 communicate since $5\to7\to11\to17$. Both minus cycles lie in **one transient class**, with a leak at $5\to8$. It is the only class outside the powers of two reachable from every non-power.

[P] An exact arithmetic parametrization of *all* classes, allowing repetitions in the list, is as follows. Enumerate $s\ge1$, masks $w$ of length $s$ and weight $k>0$, and independent labels $e_j=\pm1$ at the selected positions. Retain a list of $s$ numbers precisely when its first entry
$$
 \frac{\sum_{j=1}^k e_j2^{i_j}3^{k-j}}{2^s-3^k}
$$
is a positive integer. The remaining entries are the same quotient for the simultaneous cyclic shifts of mask and labels. The class of $n$ is $\{n\}$ union all lists containing $n$. Indeed reduction modulo 2 forces the first parity, and rotating the equation gives the next integer by the prescribed step, positive even with the minus offset. Iteration verifies the whole loop. Conversely two mutually accessible states lie on a closed walk by concatenation. This gives a union formula without choosing a stochastic parameter. The 5-class also equals the set of non-powers in the forward orbit under all choices from 5. [H] This parametrization does not settle whether that set exhausts all non-powers prime to three. No additional closed class is possible.

[C] The finite graph below deletes edges above each cap. The last column is the first positive non-power prime to three absent from the intersection of the forward and reverse searches from 5. Membership certifies communication in the infinite chain. Absence only constrains paths staying below the cap. Reverse neighbors of $y$ are $2y$ and, if $3\nmid y$, $\lfloor(2y+1)/3\rfloor$.

```text
cap forward reverse both first_missing_candidate
512 233 416 200 104
4096 1921 3400 1718 625
32768 15400 27290 13844 2812
262144 123490 218434 111122 16871
```

### 1.3 Hitting times and the two singular limits

[P] Put $\tau=\inf\{j\ge0:X_j=1\}$. For powers of two it is exactly $\log_2 n$. The positive return time from 1 is 1 or 2 with probabilities $1-p,p$. For fixed $n$, almost surely either the core is reached or $X_j\to\infty$, since every state outside the core receives only finitely many visits. This dichotomy alone gives no probability for the second event.

[P] There is a quantitative necessary growth condition on escape. On the odd clock let $Y_i$ be the states, $a_0=\min(p,1-p)$, $c=-\log_{4/3} a_0$. Start a fresh attempt after every up choice, beginning with the first odd state, and stop the attempts on hitting 1. From $y>1$, $\lceil\log_{4/3}(y-1)\rceil$ consecutive down choices suffice, with probability at least $a_0(y-1)^{-c}$. The expected sum of these conditional lower bounds over the starts is at most one, by conditioning on the history of each start and summing the disjoint success probabilities. On escape there are infinitely many attempts, hence for their initial values $y_j$, $\sum_j(y_j-1)^{-c}<\infty$ almost surely. In particular $\limsup_j\log y_j/\log j\ge1/c$. Further, the up probability is at least $a_0$, so the attempt count is at least linear in odd time almost surely on escape. To see this couple each choice by an independent uniform variable, using its lowest interval for up, and apply the elementary frequency bound of §2. The same limsup bound thus holds in odd time.

[P] For any $r'>0$, let $s_t(n,p)$ be the finite polynomial obtained by starting with $s_0=1_{n\ne1}$, setting $s_{t+1}(1)=0$, and otherwise averaging $s_t$ over the two children. Then
$$
 E_n\tau^{r'}=\sum_{t\ge0}((t+1)^{r'}-t^{r'})s_t(n,p),\qquad
 r_*(n,p)=\liminf_{j\to\infty}\frac{-\log_2 s_{2^j}(n,p)}j .
$$
The second formula is the supremal finite moment order, with empty supremum zero and $-\log0=\infty$. The first follows by summing nonnegative increments. Grouping the sum dyadically sandwiches convergence by that of $\sum_j 2^{jr'}s_{2^j}$ up to a one-index shift, proving the threshold formula by geometric comparison. At equality use the series. A fixed finite path avoiding 1 transfers any divergence of moments backwards by its positive probability. Hence all members of the 5-class share their threshold, which bounds the thresholds of all non-powers from above.

[P] The perpetually odd child increases strictly from every odd $x>1$, giving $s_t\ge a_0^t$ there. More sharply from 5, $s_{3j}\ge(1-p)^{2j}$ by the minus loop. Thus exponential moments diverge at rates $\lambda\ge-(2/3)\log(1-p)$ from 5, by summing the exponential increments. Every fixed positive power moment there grows at least on the scale $p^{-r'}$ as $p\downarrow0$, by taking $j=\lfloor1/p\rfloor$. The finite computation in `class.txt` gives separate lower bounds on hitting 1 and crossing 4096, competing up to time 96. Neither certifies the infinite tail.

[R: Doumas and Papanicolaou, [arXiv:1503.03658v1](https://arxiv.org/pdf/1503.03658), equation (2.1), Remark 1, pp. 4–5] The authors explicitly pose the fair two-sign unboundedness question on the odd clock. Their positive recurrence argument for the four offsets in (2.5) uses extra random bits. [P] The clocks agree on absorption, and unbounded ordinary paths must have unbounded odd states because only odd inputs can increase. [H] I have no proof here of all-start almost-sure absorption, a transition in that property, or numerical values of $r_*(5,p)$. Absence of a fixed-horizon drift settles none of them. Positive recurrence of the entire state space is false.

[P] The weak limits are actual total-variation limits. At $p\uparrow1$ the law tends to the uniform plus core, and at $p\downarrow0$ to $\delta_1$. In either case it is invariant for the limiting deterministic map by the core balance. There is no communication **out of** the core at any noise level, so no positive stationary weight to distribute among remote competing basins as in an irreducible finite small-noise selection argument. The surviving minus cycles at the second limit demonstrate the defect. The same formula at the first limit is logically compatible with a second plus cycle or an exceptional escaping orbit. Indeed the probability that the first $k$ sign choices are all plus is $p^k$, which tends to zero for fixed $p<1$ as $k$ grows. The limits in noise and time cannot be exchanged on that event.

## 2. Random multipliers and the two clocks

**[P] Theorem C.** Let $\omega$ prescribe the multiplier on each calendar step, ignoring it on evens. Let $b_j$ be input parity and $A_t=2^{-t}\prod_{j<t}\omega_j^{b_j}$ the ordinary positive slope. For each fixed environment, the map $H_\omega:x\mapsto\sum_{j\ge0}2^j b_j$ is a surjective isometry of $\mathbb Z_2$. With left shift $\sigma$ on both streams,
$$
 H_{\sigma\omega}(T_{\omega_0}x)=\sigma H_\omega(x).
$$
This is a conjugacy over the base shift. It is generally not a conjugacy by a single time-independent coordinate map. Such an injective coordinate simultaneously intertwining both steps with the shift would identify two distinct images of 1.

*Proof.* If the initial difference has valuation $j$, then for $j$ steps the parities match and the difference is multiplied by an odd unit divided by two. Next the parities differ. This proves isometry and a bijection of every finite residue space by equal cardinalities. Nested inverse prefixes give the unique inverse in $\mathbb Z_2$. Every parity prefix therefore has its fair independent probability under Haar (uniform residues), independently of the environment. Each step also preserves Haar directly since conditional on each parity its output is an odd-unit affine transformation of a uniform residual input. The same argument works for prescribed signs. ∎

[P] Write $\lambda_j=\log_2 j$. For **every** fixed calendar word of limiting five-frequency $p$, Haar-almost surely
$$
 \gamma=\lim t^{-1}\log_2 A_t=-1+\tfrac12((1-p)\lambda_3+p\lambda_5),
 \qquad p_c=\frac{\log(4/3)}{\log(5/3)} .
$$
For the elementary frequency fact used here, independent centered bounded variables have fourth moment of their sum $O(t^2)$ by expansion, since only repetitions contribute. The probability of a fixed positive error in the average is $O(t^{-2})$. The sum over the tail tends to zero, and taking all reciprocal integer tolerances gives almost-sure convergence. Apply this to the weighted parity deviations and also to the iid environment. Without the limiting frequency, the formula with empirical $p_t$ still has error $o(1)$, and the limit can fail.

[P] For real $q$ the calendar-quenched and annealed base-two log moments per step are respectively
$$
 L_{\rm cal}(q)=-q+(1-p)\log_2\frac{1+3^q}{2}+p\log_2\frac{1+5^q}{2},
 \qquad
 L(q)=-q+\log_2\frac{1+(1-p)3^q+p5^q}{2}.
$$
Indeed each conditional factor before division by $2^q$ is $(1+\omega_j^q)/2$, and independent averaging gives the other formula. Strict concavity of log gives $L_{\rm cal}<L$ at $0<p<1,\ q\ne0$.

**[P] Odd-indexed reading.** If the environment advances only on odd inputs, parity is still isometric by the same difference proof. Now the shifted environment is $\sigma^{b_0}\omega$, and one must keep its counter. For any prefix of $j$ steps, the residual state is uniform conditionally on the parity prefix, by the unit-affine formula on that residue. If $k$ odds occur in $t$ steps the multiplier product uses exactly the first $k$ letters. With $G=3^{1-p}5^p$,
$$
 L_{\rm odd}(q)=-q+\log_2\frac{1+G^q}{2}.
$$
Indeed $\log_2\prod_{i<k}\omega_i=k\log_2 G+o(t)$ uniformly in $k\le t$ by splitting off any fixed initial segment. Sum over the binomial parity count. Convexity of $u\mapsto\log(1+e^u)$ gives $L_{\rm odd}\le L_{\rm cal}$, strictly in the same interior cases. The almost-sure exponent and annealed curve do not change. Under iid sampling the unused letters of the calendar never affect the state, so the two annealed trajectory laws agree.

[P] All three curves start at zero with derivative $\gamma$ and are strictly convex, by differentiating the log sums (the second derivative is a positive multiple of a tilted variance). At one their values in the order odd, calendar, annealed are $\log_2((1+G)/4),\ p\log_2(3/2),\ \log_2(1+p/2)$. The annealed first moment grows exactly for $p>0$. For $0<p<p_c$ the real slopes in this Haar experiment decay exponentially while **both quenched means also grow**. Each curve has one positive zero in $(0,1)$, in reverse order of the curves. In particular the exact annealed critical order is specified uniquely by
$$
 1+(1-p)3^{q_*}+p5^{q_*}=2^{q_*+1},\qquad 0<q_*<1 .
$$
At $p=0$ the positive zero is 1. At or above $p_c$ every positive order grows. These are slope moments. They are not the stationary integer moments of §1.

[C] **(E2)** The critical bias is certified in the bracket below. The common decimal \(0.5631707946\ldots\) is a correct truncation of \(\log(4/3)/\log(5/3)\), and every computation at \(p_c\) uses the rational bracket rather than a rounded decimal. The following pairs are rigorous lower and upper numerators, first at denominator $10^{30}$ for $p_c$, then at $2^{24}$ for $q_*$.

```text
pc bounds / 10^30 563170794626324658154448752842 563170794626324658154448752843
roots / 2^24
1/10 11680970 11680971
1/4 6649267 6649268
1/2 1099802 1099803
```

[P] For $\log(a/b)$ use $u=(a-b)/(a+b)>0$ and integrate the geometric series for $2/(1-u^2)$. After 40 terms the remainder lies between zero and $2u^{81}/(81(1-u^2))$. Divide positive intervals outwards. For dyadic powers the verifier composes 24 interval square roots on a $2^{-100}$ grid by integer square root, rounding outwards at every multiplication. It bisects only on certified strict signs. This also distinguishes the logarithmic ratio from the decimal without floating-point comparison.

### 2.1 First passage, integrability and local fields

**[P] Annealed Haar first passage.** Set $Z_t=\log_2 A_t$. The increments are iid with values $-1,\lambda_3-1,\lambda_5-1$ of probabilities $1/2,(1-p)/2,p/2$. For fixed steps replace the last two probabilities by the environment-conditioned coin. At negative drift $Z_t\to-\infty$, at positive drift $Z_t\to+\infty$. At zero drift it crosses arbitrarily high and low levels almost surely. Indeed the exit from any finite band has geometric block tail by runs of even inputs. Summing centered increments up to the exit truncated at time $n$ gives zero mean. The stopped positions are bounded by the endpoints plus $B=\log_2(5/2)$, so the exit has mean zero. For endpoints $-u,v$, the probability of exiting above is between $u/(u+v+B)$ and $(u+B)/(u+B+v)$. Send one endpoint to infinity, then intersect countably many events. This annealed almost-sure conclusion holds for almost every environment with Haar probability one by integrating the exceptional set. A specially chosen zero-density perturbation of a critical environment need not obey a centered-walk argument.

[P] For negative drift let $W=\sup_t A_t$. With $z>1$,
$$
 (5z/2)^{-q_*}\le\Pr(W\ge z)\le z^{-q_*}.
$$
Stop the mean-one martingale $A_t^{q_*}$ on crossing $z$ or at $n$. Directly telescope the expected stopped increments. It stays bounded by $(5z/2)^{q_*}$, and on no crossing tends to zero. Passing to the limit gives the inequalities from the overshoot bound. The tail is therefore of order $z^{-q_*}$, exact in exponent but not in constant. Thus $EW^q<\infty$ exactly for $0<q<q_*$ among positive orders, by integrating $qz^{q-1}\Pr(W\ge z)$. Above criticality a negative root $-\eta$ exists uniquely by convexity and the even step. The same proof gives $(z/2)^\eta\le\Pr(\inf_t A_t\le z)\le z^\eta$ for $0<z<1$. At nonzero drift passage in the drift direction has exponential tails, since avoiding the boundary to time $t$ forces the endpoint to stay on the wrong side and a sufficiently small tilt of opposite sign has mean factor below one. At criticality the one-sided crossing time has infinite mean, since finite mean would allow summing expected stopped increments absolutely and give mean-zero exit at a strictly signed level.

[P] For an odd prime $\ell$, apply the valuation to the rational slope, without assuming a continuous parity function on $\mathbb Z_\ell$. Indeed both parities are dense there. The almost-sure local exponent $t^{-1}\log_\ell|A_t|_\ell$ is $-(1-p)/2$ at three, $-p/2$ at five and zero at other odd primes, by counting the relevant odd steps. At two it is 1. The marked affine products therefore have no coincident odd-adic phase transition at $p_c$. For finite $t$ the annealed valuation counts $i,j$ at three and five have mass
$\binom{t}{i,j,t-i-j}(1-p)^i p^j 2^{-t}$, directly by the three outcomes.

### 2.2 Exact finite experiments

[P] At each step propagate only undecided states, registering a descent at ratio $<1$ or an upper crossing at $\ge4$, whichever occurs first. For the integer experiments S and M the ratio is $X_j/7$ with initial value 7. For HS and HM it is $A_j$ under Haar, using signs and multipliers respectively. For the latter, from numerator $x$ at step $j-1$ use $x$ or $ax$ with equal probability and denominator $2^j$. Pad unused tosses through time 16. If $c_k$ counts padded histories with $k$ successes, each outcome has exact probability
$$
 D_0^{-1}\sum_{k=0}^{16}c_kp^k(1-p)^{16-k},
$$
with $D_0=1$ or $2^{16}$ for integer or Haar experiments. This follows by partitioning paths and also specifies the exact value at the nonrational critical input without substituting a rounded bias. [C] `random.txt` contains all coefficient rows, with outcomes 0, 1, 2 denoting lower, upper, undecided. Their sums at fixed $k$ are $D_0\binom{16}k$. The tabulated floors at $p_c$ bound $p$ and $1-p$ in opposite directions term by term. A finite crossing is not evidence of infinite integer escape.

```text
p S_down S_up M_down M_up HS_down HS_up HM_down HM_up [floor 10^8]
1/10 99010000 990000 72046341 27893953 91259765 8715820 88216615 11770956
1/4 94140625 5859375 38685607 60912704 91259765 8715820 84164265 15831063
1/2 81250000 18750000 8203125 91210937 91259765 8715820 78107440 21891725
pc 78342997 21657002 4757360 94752259 91259765 8715820 76635596 23363871
3/4 75390625 24609375 477600 99388504 91259765 8715820 72301094 27698788
9/10 84610000 15390000 10981 99982385 91259765 8715820 68784475 31215514
```

[C] For the two integer transition matrices at cap 32, `random.txt` gives each row by the ordered destinations of the $1-p,p$ branches. Overflow resets to 1. This is an explicit boundary convention. It leaves the sign stationary law exact. The multiplier matrix only describes a finite model. All short parity codes were also checked exhaustively, with word length seven and $2^{14}$ start/environment pairs per clock and model.

```text
bijection M time 7 16384
bijection M odd 7 16384
bijection S time 7 16384
bijection S odd 7 16384
path S 6 0 1 3 2 4 4 4 3 4 5 3 5 3 5 2 4 2 5 2 6 2 4 1 6 1 4 1 6 1 3 1 5
path M 6 0 1 3 2 2 4 3 3 2 3 2 5 1 4 1 4 1 3 1 4 1 3 1 6 1 2 1 5 1 2 1 5
```

[P] The path rows list the maximum and then the 32 distances to 1. Write $a_0=\min(p,1-p)$. With 1 made absorbing for the hitting experiment, survival per block of six steps is at most $1-a_0^6$. Equivalently on the non-target states $V=\sum_{j=0}^{5}P_{\rm kill}^j{\bf1}$ satisfies $P_{\rm kill}V\le V-a_0^6{\bf1}$. This finite drift does not bound the infinite kernel uniformly.

[P] For each cap matrix at $0<p<1$ the cofactor obtained by deleting row and column $i$ from $I-P$ is a polynomial of degree at most 31. When $i$ is reachable from 1 every state reaches it, so the complementary submatrix $R$ of $P$ has powers tending to zero geometrically by a finite path bound. Thus $\det(I-tR)\ne0$ for $0\le t\le1$ by the converging geometric inverse, and the cofactor is positive. Otherwise the remaining closed set reachable from 1 makes that cofactor zero by block triangularity. Rank is 31 by the nonzero minor and row sums. The adjugate has constant columns since the right kernel is spanned by ones. Its diagonal normalized by its sum is therefore the stationary row. [C] `cof` records forward differences at zero in the basis $\binom{p}{j}$, giving every entry after normalization, including at $p_c$. The verifier evaluates the minors by fraction-free elimination at integers 0 through 31. It checks stationary identities at 33 integers, enough for degree 32, in addition to rational grid checks. The determinant computation uses the pivot update $(p_{\rm piv}a_{ij}-a_{i1}a_{1j})/p_{\rm old}$ with initial divisor one. This is ordinary Schur elimination scaled by successive leading minors, as follows by factoring the current pivot out of the Schur complement. All divisions are checked.

## 3. Cycle congruences as communication problems

### 3.1 Which predicate is being decided?

[P] Use $1\le K\le S$, positions numbered from zero in time order, $D=2^S-3^K$, and
$Q=\sum_{j=1}^K2^{i_j}3^{K-j}$. With common odd offset $b$, iteration gives $2^SX_S=3^KX_0+bQ$, by appending a one via $Q\mapsto3Q+2^i$ or a zero via the identity. Thus the unique candidate is $X_0=bQ/D$. If integral and positive, it follows the word. Modulo two it has the prescribed first parity, and rotation gives
$$
 2Q(\operatorname{rot}w)=
 \begin{cases}Q(w)&w_0=0,\\3Q(w)+D&w_0=1.\end{cases}
$$
This follows by separating the first term and shifting the others. It proves the next lift is again integral and follows the map, and preserves zero residue modulo every $M\mid |D|$. For $b=-1$ one needs $D<0$. For $b=5$ the test is $|D|/\gcd(5,D)\mid Q$ and $D>0$. For a multiplier five replace every 3 by 5. A repeated word repeats its orbit because its shorter block map is affine of positive slope different from one, with the same unique fixed point as any iterate. A shorter period also repeats the parity word. Thus primitivity is needed for least period, and even the primitive plus word $10$ is trivial. The all-zero word has lift zero and is excluded.

[P] For the following communication problem the parties decide **only** divisibility. Put $A=S_1$, $B=S-A$. Use U for all inputs with the modulus fixed externally, $B_i$ for fixed local weights $i,K-i$, and T for the total-weight predicate extended by zero off the slice. A promise of total weight instead has worst-case deterministic cost the maximum of the $B_i$ costs, since either party can infer the block. Minimum rectangle covers on promised inputs likewise combine by reusing the same certificate indices across blocks. A separate primitive-word test need not have the rank below.

### 3.2 Exact complexity in terms of active labels

**[P] Theorem E.** For $M\mid |D|$, write
$$
 Q(u,v)=3^{|v|}Q(u)+2^A Q(v),
 \qquad L(u)=Q(u),\quad R(v)=-2^A3^{-|v|}Q(v)\pmod M .
$$
The identity follows by splitting the sum, and both bases are units. For T append $ |u| $ and $K-|v|$ to the respective labels. The matrix $F$ tests equality. Let $t$ be the number of common labels, and $a,b\in\{0,1\}$ indicate unmatched rows and columns. Ignore multiplicity within a type.

*Rank and fooling.* Each active type is a complete bipartite component. Its rows coincide and one representative pair per type gives an identity minor. Hence rank over every field, maximum size of a 1-fooling set (no two can share an accepting rectangle), and minimum accepting cover size all equal $t$.

*Deterministic bits.* Constants require zero. Otherwise the both-output cost is exactly
$$
 \left\lceil\log_2(2t+ab)\right\rceil .
$$
A deterministic transcript cuts out a rectangle by induction on messages. At a both-output leaf the answer is constant, since the two local answers must agree on a rectangle. There must be at least $t$ accepting and $\operatorname{rank}_{\mathbb R}(J-F)=t+ab$ rejecting leaves. Indeed the common minor $J-I$ is invertible for $t\ge2$, as its null vector would have every entry equal to the sum of entries. With both unmatched types subtract an unmatched row to expose $t$ pivots independent of that row. With at most one unmatched type the smaller side has just $t$ types. For $t=1$ verify the nonconstant cases directly. For the upper bound, let $d$ equal the display. Speak first from the side with fewer types. Assign $t$ prefixes of length $d-1$ to matched labels followed by one answer bit. If both sides have unmatched types there is room for one distinct depth-$d$ codeword requiring no reply. If only Bob outputs, the optimum is $\lceil\log_2(t+a)\rceil$. Alice sends her type. Conversely each leaf contributes a rank-one term to $[F\mid{\bf1}]$ by using its Alice indicator and Bob's answers on its Bob set, zero elsewhere, appending the indicator that this set contains a fixed column. The augmented rank is $t+a$.

*Certificate complexity.* The minimum zero-cover size is 1 when $t=0$, $a+b$ when $t=1$, and otherwise
$$
 h=\min\{j:\tbinom{j}{\lfloor j/2\rfloor}\ge t\}.
$$
For $t=1$ an unmatched row and column require separate rectangles when both occur. For $t\ge2$ matched representative row incidence sets in a zero-cover form an antichain since each ordered off-diagonal must be covered and both diagonals avoided. A random permutation-prefix chain meets at most one member and meets a size-$k$ set with probability $1/\binom jk$. This proves the bound. Use distinct middle-layer sets on rows, complementary sets on their columns, and all indices on unmatched rows and columns. Each index gives a rejecting rectangle, meaning a rectangle of zeros. Certificate bits are ceiling logarithms of the corresponding cover sizes, with the vacuous side assigned zero.

*Discrepancy.* Take signs $+1$ on hits and $-1$ elsewhere, and minimize the largest absolute signed rectangle mass over all probability laws. For $t\ge2$ the exact answer is
$$
 \frac{\lfloor t^2/4\rfloor}{2t(t-1)} .
$$
Put $k=\lfloor t/2\rfloor$ and let $P$ be total accepting mass. If $P\le1/2$ choose a random $k$-set of labels against its complement, including all unmatched types on both sides. Expected rejecting mass is at least $(1-P)k(t-k)/(t(t-1))$. If $P\ge1/2$ use the same random $k$-set on both sides without extras. Expected signed bias is at least $Pk/t-(1-P)k(k-1)/(t(t-1))$. Both yield the display. Attain it with half the mass uniformly on a representative diagonal and half uniformly on the off-diagonal. For subsets of sizes $i,j$ overlapping in $l$ the bias is $(tl-ij)/(2t(t-1))$. The positive numerator is at most $i(t-i)$ if $i\le j$, and complementing one subset reverses the sign. Constants give 1. For $t=1$ with one unmatched type the answer is $1/2$, with both $1/3$, by the covers just described and equal mass on the accepting cell and one cell of each present unmatched type opposite a matched type.

[P] For a product law with matched masses $r_i,c_i$ and unmatched masses $r_0,c_0$, the maximum positive bias is $\max_i r_i c_i$ (empty maximum zero). For fixed selected row mass $x$, column scores are $2r'_i-x$ for selected row masses $r'_i$ in each type. At most one score is positive. Therefore the negative magnitude is maximized by including all columns except possibly a single matched type. Optimizing the rows gives
$$
 \max_J\left[r_0y+\sum_i r_i(y-2c_i1_{i\in J})_+\right],\qquad
 y=c_0+\sum_{i\in J}c_i ,
$$
with $J$ all active labels or all but one. This includes the uniform law. Equivalently, for any rectangle on U or one block, let $u_i,v_i$ count labels on the full residue group, with totals $m,n$. For $\zeta=e^{2\pi i/M}$ the deviation of hits from $mn/M$ equals
$$
 M^{-1}\sum_{h\ne0}\left(\sum_i u_i\zeta^{hi}\right)
                       \left(\sum_i v_i\zeta^{-hi}\right).
$$
It is bounded in absolute value by $\sqrt{(\sum u_i^2-m^2/M)(\sum v_i^2-n^2/M)}$ by Cauchy and summing the geometric series. Apply per block for T. No cancellation assumption on the full conductor enters.

[P] Public randomness gives error at most $2^{-b'}$ in $b'+1$ bits by independent uniform hashes of all labels, with distinct unmatched markers and one reply. For lower bounds restrict to the $t$ representatives. A deterministic coin fixing correctly accepting $l$ diagonals in at most $2^c$ leaves accepts at least $l^2/2^c-l$ off-diagonals by summing squares of the leaf counts. Averaging and using $El\ge t(1-\epsilon)$, $El\le t$, gives $2^c\ge t(1-\epsilon)^2/(1+(t-1)\epsilon)$ for $t\ge1$. Thus the small-error dependence is sharp up to additive constants, taking the cheaper of exact communication and hashing.

### 3.3 An exponential separation at the very same signature

[P] Choose $r=\min(i,A-i)$ independent adjacent $10/01$ pairs in the low half, padding the rest by fixed letters. Pair $j$ updates the numerator to $3y+4^j$ or $3y+2\cdot4^j$. These translates differ by a unit, and a nonempty proper set cannot be invariant under translation by a unit. Padding preserves cardinality. Applying this on both sides with $s=\min(K-i,B-K+i)$ gives $t\ge[\min(M,r+1)+\min(M,s+1)-M]_+$.

**[P] Theorem F.** At $S=4r,\ K=A=2r,\ i=r,\ r\ge1$, the full fixed block has rank two, whereas the proper divisor $M=4^r-3^r$ gives rank at least $2^r-1$.

*Proof.* On a full-modulus hit multiply actual orbit ratios to obtain $2^S=\prod_{\rm odd}(3+1/x)=4^K$, forcing every odd state to be 1. The two alternating phases give rank two. A primitive requirement would remove both for $r>1$. For the divisor use $r$ independent pairs in each half. The numerators $\sum_{j=0}^{r-1}(1+b_j)4^j3^{r-1-j}$ lie in $[M,2M]$ by geometric summation. They differ over the integers by the lowest differing term modulo $4^{j+1}$. Only the two endpoints collide modulo $M$. Pairing with complementary choices in the other half gives $Q(u)+Q(v)=3M$, and $3^r\equiv4^r$ gives a hit. This proves the claim, also giving the divisor lower bound on both larger matrices. ∎

[P] On $S=6r,\ K=2r,\ A=3r,\ i=r$, the full block is identically zero since $2^S>4^K$. This disproves the proposed universal lower bound even with large balanced inputs. On the negative-$D$ side $K=S$ gives unrestricted rank two at any nondegenerate split since $Q$ increases strictly with each added one up to $3^S-2^S$. These examples distinguish integer injectivity, modular injectivity and intersection of the two label sets. Even when the modulus exceeds the number of inputs, labels can collide. Take $S=18,K=10,A=9,i=5$. Here $755\mid203095$, yet the weight-five masks 55 and 358 have numerators 251 and 1006 respectively, by the one-bit recurrence. Their difference is 755.

[C] In `comm.txt` each row contains $S,K,M,A,|D|$, entries for U and T, the least feasible $i$, then successive block entries through $\min(A,K)$. An entry encodes $t,2a+b,\#\text{hits}$ separated by colons. All splits, including empty halves, and all divisors were run. The summary gives counts and first maximum-rank witnesses, with $i=0$ a placeholder outside blocks. Interior means both local weights are strictly interior, and full+ requires positive $D$. The first line counts independent binary eliminations for U, T and blocks.

```text
# GF2 S<=9 1051 1051 2050
# group type count S K M A i rank flags ones
# full unrestricted 2280 11 7 139 5 0 16 3 19
# full total 2280 11 7 139 5 0 11 3 11
# full block 7125 11 7 139 5 4 5 1 5
# full interior 3060 11 7 139 5 4 5 1 5
# proper unrestricted 11207 18 8 593 9 0 252 3 521
# proper total 11207 18 10 151 9 0 208 3 324
# proper block 33835 18 10 755 9 5 124 0 130
# proper interior 14880 18 10 755 9 5 124 0 130
# full+ unrestricted 1347 16 10 6487 5 0 13 3 13
# full+ total 1347 2 1 1 1 0 2 0 2
# full+ block 4716 4 2 7 2 1 2 0 2
# full+ interior 2220 4 2 7 2 1 2 0 2
```

[P] Scanning $w=u+2^A v$ in increasing order completes each column before the next. Only the first edge of an active component finds both endpoints fresh. Thus these edges explicitly select a maximum fooling set and pivots over every field. For $M=1$ every feasible block is full. All counts and numerators fit unsigned 32-bit arithmetic since $Q\le3^{18}-2^{18}$. Independent elimination through $S=9$ uses the disjoint row supports by weight in T.

## 4. Degree, Walsh spectra and local marginals

[P] On a slice there are two different questions. An intrinsic degree minimizes over extensions, whereas a cube spectrum needs an actual extension. I report the zero extension and give a lower bound valid for every extension. The proof of the uniform linear bound below only uses adjacent swaps and two bases for functions on two points.

### 4.1 A uniform linear bound independent of the modulus

**[P] Lemma D (two bases).** Suppose a nonzero function on a binary $m$-cube is supported on
$\sum u_i b_i=a\bmod M$, with $M>1$ odd and every $u_i$ a unit. Over either field its degree is at least $\lceil m/2\rceil$.

*Proof.* Pass to an algebraic closure. Choose a root $\zeta\ne1$ of $X^M-1$, possible since the derivative has no common root. Put $h_i(b_i)=\zeta^{u_i b_i}$. Each pair $1,h_i$ is a basis on its two points. Products indexed by subsets form a basis by successive two-point interpolation. Ordinary polynomials of degree at most $e$ are spanned by products on sets of size at most $e$, by affine change of basis. Multiplying such a polynomial by $\prod_i h_i$ puts it in the span on sets of size at least $m-e$, since every untouched coordinate now carries $h_i$. Applied to this function, the result is the original function times the nonzero scalar $\zeta^a$. The two spans intersect trivially for $2e<m$. ∎

**[P] Theorem D.** For every $M>1$ coprime to six, the cube degrees over both fields are at least $\lceil\lfloor S/2\rfloor/3\rceil$. On **every nonempty** weight-$K$ fiber they are at least $\lceil(\min(K,S-K)-1)/4\rceil$ intrinsically. The elementary upper bounds are $S$ and $\min(K,S-K)$. This gives the order even at exponentially growing moduli. An empty slice has the zero function.

*Proof.* Pair off neighboring slots, leaving at most one unused. Choose a hit maximizing the number $m$ of mixed pairs, on the domain under consideration. On the cube the zero word ensures existence. Flip the orientations of the mixed pairs independently. Each move $10\to01$ adds a unit $2^i3^{K'-j}$ to $Q$, where $K'$ is this word's weight and $j$ its moved rank. Other ranks do not change. Lemma D gives degree at least $m/2$ for the restriction and hence for the original function, since substitutions are literals or constants. On the cube independently toggle one bit of every equal pair instead. Only the original point can hit by maximality, giving degree at least $\lfloor S/2\rfloor-m$. On the slice match disjoint pairs of types $00$ and $11$ as far as possible. Each matched quartet admits a switch to $01,10$ preserving weight. Again the restriction is a point mass. There are at least $(\min(K,S-K)-m-1)/2$ such switches. Taking the larger lower bound proves both claims. For the slice upper bound interpolate point masses by prescribing every minority position. ∎

### 4.2 Computing intrinsic degrees and spectra

[P] Index words from zero in order of increasing mask bit. Adding bit $b=2^i$ above all existing ones gives $Q(w+b)=3Q(w)+b$, with $Q(0)=0$. For any set $H$ of accepting masks, let $f=1_H$ on the full cube, extending a slice by zero. Boolean Möbius inversion gives the ANF coefficient at $A$ as $\sum_{w\subseteq A}f(w)\bmod2$ since applying the transform twice counts each proper submask an even number of times. For $W_A=\sum_{w\in H}(-1)^{|A\cap w|}$ the degree over $\mathbb R$ is $\max_{W_A\ne0}|A|$ because products of the $1-2x_i$ form a triangular basis with nonzero diagonal. The Walsh norm is $2^{-S}\sum|W_A|$. For nonempty $H$ it lies between 1 (evaluate at a hit) and $\sqrt{|H|}$ by Cauchy and $\sum W_A^2=2^S|H|$, the latter by cancellation of distinct-mask cross terms. In particular any nonzero single-slice zero extension has real degree $S$, from $W_{[S]}=(-1)^K|H|$. Its norm and degree are extension dependent.

[P] Accepted uniform sampling agrees with the reference through order $t$ iff each Walsh expectation at $|A|\le t$ agrees. Indeed every pattern indicator on that many coordinates is a product of factors $(1\pm\chi_i)/2$, and the converse follows by summing over patterns. For slice $K$, the unrestricted *slice* numerator at $|A|=r$ equals $\sum_j(-1)^j\binom{r}{j}\binom{S-r}{K-j}$ by intersection size, with denominator $\binom{S}{K}$. For the cube all nonconstant reference expectations vanish. In a nonempty cyclic fiber $M\mid D$ every coordinate has the same mean $K/S$ by rotation, so order one agrees. This alone says nothing about higher orders.

[P] The minimum degree of any extension of a function on the $k$-slice of $n$ bits can be computed integrally in all characteristics. Index monomials by ballot masks, positions $b_1<\cdots<b_j$ now numbered from **one**, $b_i\ge2i$, with $j\le d=\min(k,n-k)$. There are $\binom{n}{j}-\binom{n}{j-1}$ masks of size $j\le d$ by reflecting the initial segment through the first excess of ones over zeros on each bad mask. This gives a $(j-1)$-mask whose first excess of zeros is the inverse cut. Thus the count through $r\le d$ is $\binom{n}{r}$.

[P] Interpolate by recursion, starting with the singleton slices. When $k\le n/2$, let $P_0,P_1$ be interpolants for the functions with $x_n=0,1$ on the respective $(n-1)$-bit slices of weights $k,k-1$. Then
$$P=P_0+x_n(P_1-P_0^{<k}).$$
The discarded terms of degree $k$ vanish on the smaller slice and the new monomials are ballot since $n\ge2k$. When $k>n/2$, complement the inputs and interpolate on weight $n-k$, then substitute $1-x_i$ for each $x_i$. Submasks are ballot. This recursion terminates and works integrally, so the ballot monomials form a basis by the count. To see degree optimality, over $\mathbb Q$ all monomials of size $j<r$ lift to linear combinations of those of size $r$ by summing over their $r$-supersets and dividing by $\binom{k-j}{r-j}$. Thus the rank through $r$ is at most $\binom{n}{r}$. Reduction modulo any prime cannot increase rank, by the minors test. The ballot basis already attains this dimension through $r$ over every field. Hence the highest nonzero coefficient after reduction gives the exact intrinsic degree. A point indicator on the slice has degree $d$, since choosing one element from each of $d$ disjoint selected/unselected pairs embeds a $d$-cube on which it is a point, of degree $d$ in any field.

### 4.3 Degree and norm from free pair differences

[P] For any $M>1$ coprime to 6 set $d=\min(K,S-K)$. Whenever $d\ge M-1$, set $r=M-1$, $t=d-r$. Both intrinsic degrees lie between $t$ and $d$. The Walsh norm of **every** real extension is at least $2^{t/4}/M$. In fact, any $r\le d$ for which the first $r$ pair coefficients below have all residues as subset sums works.

[P] Take $d$ pairs chosen between $10$ and $01$, padded by the remaining fixed bits. On this subcube $Q=c+\sum_{j=0}^{d-1} u_j b_j$, with $u_j=2^{2j}3^{K-1-j}$ since moving a one from position $2j$ to $2j+1$ preserves its rank. Each is a unit modulo $M$. Each update $A\mapsto A\cup(A+u_j)$ grows a nonempty subset by at least one unless already full, since addition by a unit is transitive. Thus $M-1$ pinned choices suffice to realize every target residue for the remaining $t$ variables. As this residue varies the top coefficients of the indicators $f_a=1_{\sum_{j\ge r} u_j b_j\equiv a\bmod M}$ are obtained by taking successive unit differences of the point indicator at zero on the residue group, by the inclusion-exclusion formula for a multilinear coefficient. Each unit difference takes a nonconstant function to a nonzero function of sum zero, again nonconstant as $M$ is odd in characteristic two and nonzero in characteristic zero. Thus at least one coefficient is nonzero. Every pinning is a restriction by literals and constants of the same slice predicate, which cannot raise degree.

[P] Let $\zeta=e^{2\pi i/M}$. The Fourier norm of $\sum_a\zeta^{ha} f_a$ is a product of $t$ factors $|\cos(\pi h u_j/M)|+|\sin(\pi h u_j/M)|$ by writing this function as a product of one-bit phases. The average over $h\bmod M$ of the binary logarithm of each factor is at least $1/4$. Indeed $\frac12\log_2(1+|\sin(2\pi h u_j/M)|)\ge\frac12\sin^2(2\pi h u_j/M)$ by the concavity chord. The cosine of twice the angle averages to zero by geometric summation. Some $h$ therefore gives norm at least $2^{t/4}$. The triangle inequality gives the claimed bound since a restriction by literals and constants sends each character to a signed character.

[P] **A shorter pinning bound for growing $M$.** Take $\ell=1+\lceil\log_3 M\rceil$, $\rho=\sqrt{\cos(\pi/7)}$ and a positive integer $s$ with $(1+6\rho^s)^{\ell-1}<2$. Then $r=\min(M-1,s\ell)$ suffices when $d\ge r$, and is $O(\log M\log\log M)$ as $M$ grows, by taking $s$ least, since $(1+x)^y\le e^{xy}$. For each length-$\ell$ block of consecutive pair coefficients let $z_j$ be the centered representatives of $a u_j$ modulo $M$. The digits $(3 z_{j+1}-4 z_j)/M$ are integers between $-3$ and $3$ since $u_{j+1}/u_j=4/3$. They determine $a$ uniquely, since matching digits force the difference of the initial representatives to be divisible by $3^{\ell-1}\ge M$. Each nonzero digit forces a neighboring $|z|\ge M/7$ and each such position pays at most twice. Thus the block Fourier magnitude for independent fair choices $C(a)=\prod_j|\cos(\pi z_j/M)|$ is bounded by $\rho^{\#\text{nonzero digits}}$. Consequently $\sum_{a\ne0} C(a)^s\le(1+6\rho^s)^{\ell-1}-1<1$. For $s$ consecutive blocks, the product of their magnitudes is bounded by the average of their $s$th powers. Summing this over nonzero frequencies gives less than one, so every residue has positive probability by finite Fourier inversion (expand its indicator by the geometric sum).

[P] On the cube, choose the middle slice. Separately, fixing all but the first $j=\min(S,\lfloor\log_3 M\rfloor)$ bits to zero gives a singleton indicator, since $0<Q(w)\le3^j-2^j<M$ for any nonzero $j$-bit word (adding a one increases $Q$). For $M>1$ coprime to 6, combining these bounds gives cube degrees $\Omega(S/\log S)$ uniformly. (This is superseded by the linear bound of Theorem D. The pinning bound is retained for the slice and Walsh-norm statements.) If $\log M\ge cS/\log S$ the singleton bound suffices, and otherwise $r\le S/4$ for sufficiently small absolute $c>0$ and sufficiently large $S$. At any fixed such modulus, the slice degrees are $d-O_M(1)$ as $d\to\infty$. For $3\mid M$ only the all-zero word hits, by the last summand modulo 3.

[P] The fields can genuinely differ. For even $S\ge8$, $K=S-4$, $5\mid D$. Modulo 5 the prefix $R=1+2^{-\ell}Q$ starts at 1 and goes to $-R$ on a one, $(R+1)/2$ on a zero. For the four zeros $z_0<\cdots<z_3$ (numbered from zero), their contributions give acceptance iff $\sum_i2^i(-1)^{z_i-i}=0\bmod5$, since $K$ is even and $2^4\equiv1$. The mask of minus signs has value $0,5,10$ or $15$. Thus the positions of zeros at ranks 0 and 2 have equal parity, as do those at ranks 1 and 3. Over the reals choose exactly one zero from each of $(0,1),(2,3),(4,5),(6,7)$. The restriction is a product of two equality tests on disjoint pairs with nonzero quartic coefficient. So intrinsic real degree is 4. Over $\mathbb F_2$ put $y_i=1-w_i$. The test equals
$$1+\sum_{i\ {\rm odd}}y_i+\sum_{i<j\ {\rm both\ odd}} y_i y_j(1+\sum_{i<a<j} y_a).$$
Indeed expanding $(1+z_0+z_2)(1+z_1+z_3)$ in parity selects pairs with opposite rank parity, exactly those with an even number of intervening selected zeros. Fix a zero at 6 and choose one from each of $(0,1),(2,4),(3,5)$. The lexicographic truth vector $00001101$ has odd weight, proving intrinsic degree 3.

### 4.4 Exhaustive checks

[C] The data file `spectra.txt` uses `slice = -1` for the cube. Degrees of zero are coded −1. The Walsh norm numerator uses denominator $2^S$. The last column is the first marginal mismatch order, with −1 for empty and 0 for exact equality of distributions. `Kref` selects the modulus for the full and divisor families. `small` runs all slices and the cube at each of 5, 7, 11, 15 and 31 independently of divisibility. Examples follow.

```text
family S Kref M slice hits cubeF2 cubeR L1num intrinsicF2 intrinsicR fail
full 11 7 139 -1 19 11 11 7234 11 11 1
full 11 7 139 7 11 11 11 5544 4 4 2
small 18 -1 5 -1 52535 18 18 34798524 18 18 1
small 18 -1 5 14 792 16 18 4974912 3 4 2
small 18 -1 7 -1 37518 17 18 31886716 17 18 1
small 18 -1 7 14 440 17 18 4138792 4 4 1
small 18 -1 11 -1 23828 17 18 28239536 17 18 1
small 18 -1 11 14 280 17 18 3402296 4 4 1
small 18 -1 15 -1 1 18 18 262144 18 18 1
small 18 -1 15 14 0 -1 -1 0 -1 -1 -1
small 18 -1 31 -1 8426 17 18 18252572 17 18 1
small 18 -1 31 14 100 17 18 2075424 4 4 1
full 18 11 84997 -1 3 18 18 393216 18 18 1
full 18 11 84997 11 0 -1 -1 0 -1 -1 -1
full 18 12 269297 -1 4 16 18 262144 16 18 2
full 18 12 269297 12 3 18 18 393216 6 6 2
```

[C] On **every** nonempty proper slice fiber among the 916 divisor signatures, including full moduli, uniformity first fails at order two through length 18. This census is finite. The last four lines below cross-check Theorem F. The degree checks count nonempty cube and slice rows tested against Theorem D for eligible moduli.

```text
degree checks 817 988
group empty whole mixed
full 137 20 14
div 192 312 241
r Mfull t_full Mproper t_proper
1 7 2 1 1
2 175 2 7 3
3 3367 2 37 9
4 58975 2 175 25
```

[P] Exact checks use 32-bit signed arithmetic for $Q\le3^{18}-2^{18}$, transforms bounded by $2^{18}$ and binomials. Walsh comparison and norm and energy use signed 64-bit values (even the crude energy bound $2^{54}$ fits). Interpolation guards each addition/subtraction in widened arithmetic, excluding the most negative signed int, and evaluates the resulting ballot polynomial independently by subset zeta on every slice point using 64-bit sums (at most $2^{18}$ terms below $2^{31}$ in magnitude). Empty sets, point masses and $M=1$ shortcut this calculation by the above formulas, with coefficient $\binom{r}{K}\bmod 2$ on each $r$-mask for the whole slice. The dump mode disables these shortcuts.


[C] `walsh.txt` stores every spectrum losslessly as an integer sum of characters. Each row starts with the first six fields of `spectra.txt`. The remaining masks $w$ encode $W_A=\sum_w(-1)^{|A\cap w|}$ for **every** index $A$. An empty list is zero and `ALL` uses the whole indicated domain. For nontrivial rows with at least two hits and $M>1$, the verifier inverts the computed vector by the same sum/difference butterflies divided by two at each stage, checking exact divisibility and the full recovered list. Each butterfly is its own inverse up to the factor two. This representation also allows the expansion of an arbitrary row without testing divisibility again.

## 5. Refutation degree depends on the equations

### 5.1 Exact cube-gate results through length 18

[P] Fix an explicit Boolean presentation G for the raw weight-and-congruence question. Use Boolean equations $w_i^2=w_i$, the multilinear polynomial $1-f_{S,M}=0$ **on the whole cube**, every product of $K+1$ distinct ones-literals equal to zero, and every product of $S-K+1$ zeros-literals equal to zero. Omit impossible sizes. These last two families impose exact cardinality over both fields. Reducing an integer quotient equation modulo two alone would lose divisibility. Here the same Boolean truth function is interpolated before field reduction. No primitive or minimum constraint is included.

[P] Degree counts the maximum total degree before multilinear reduction. Polynomial calculus (PC) permits field-linear combinations and multiplication of a derived line by a variable. Products by $1-w_i$ cost the same. Static Nullstellensatz (NS) degree counts the maximum degree of an input times its multiplier in a certificate of 1. Equivalently this is the first degree at which the Macaulay matrix of monomial multiples spans 1, a precise degree convention for a one-shot Gröbner computation. Iterative degree-fall closure is PC here. A reduced Gröbner basis of the inconsistent ideal itself is always $\{1\}$, of degree zero. None of these is a presentation-independent search complexity.

**[P] The degree certificate.** Suppose the slice is empty. Put $f=f_{S,M}$, $l=\max(\deg f,S-K+1)$. PC and NS both require degree at least $l$. The gate alone is needed since the slice itself exists, and the lower-cardinality clauses are needed since zero hits. Both degrees are at most $S$. Indeed write $f=f_-+f_+$ supported on the weights below and above $K$, respectively. A degree-$j$ function supported above $K$ is a linear combination of ones-monomials of sizes $K+1,\ldots,j$, since its lower coefficients vanish by triangular evaluation. Complementing gives the corresponding statement for lower support. Thus both pieces can be derived statically through their own degrees, then added to $1-f$.

[P] If $l=S-1$, consider the coefficient
$$
 c=\sum_{|w|<K}(-1)^{S-|w|} f(w).
$$
It is the top coefficient of $f_-$ and minus that of $f_+$. If zero in the field, both pieces have degree at most $l$, giving equality. If nonzero and $\deg f=S-1$, NS needs $S$. Indeed at degree $S-1$ the gate multiplier is constant when $\deg f=S-1$, and equals one on testing any slice point. The remaining low and high parts would separately need degree at most $S-1$, impossible. The two nonzero cases used below have $\deg f=S-1$.

[P] In those latter cases, use coordinates $y$ equal to the word or its complement so the target weight $k=\min(K,S-K)\le S-3$. The low top coefficient $c'$ in the new coordinates is still nonzero by the preceding complementary relation. For each $i$, choose $A$ of size $k-1$ omitting $i$, and put
$$
 h_A=(\textstyle\sum_j y_j-k)\prod_{j\in A}y_j.
$$
On the low side this is minus the point indicator at $A$, with nonzero top coefficient. Scale $h_A$ by a scalar $b$ matching $c'$. Then $f-bh_A$ vanishes on the slice and its two pieces each have degree at most $S-1$. Derive it and hence $1-bh_A$. Multiply by $y_i$, at cost at most $k+1\le S-2$. The product $y_i h_A$ vanishes on and below the slice, so it is derivable by the high clauses. This derives every $y_i=0$. Multiplying out any required zeros-clause of length $S-k+1\le S-1$ now derives 1 by canceling its nonconstant terms. This argument needs $k\ge2$, as checked below. PC therefore saves one degree in these cases.

[C] `degree.py` checks the compressed spectra against independent split counts and counts hits by weight, imports the two unrestricted degrees checked by `spectrum.c`, and checks all conditions of the proof. For $M=|D|$ it finds only $l=S$ or $S-1$ on empty slices. `degree.txt` gives all individual minima. The summary keys are field characteristic and the PC and NS offsets from $S$. The final two data rows displayed here are the complete separation cases.

```text
# sat 34
# (2, 0, 0) 117
# (0, 0, 0) 128
# (2, -1, -1) 18
# (2, -1, 0) 2
# (0, -1, -1) 9
S K Dabs hits lowerHits lowerTop PC2 NS2 PCQ NSQ
5 3 5 0 5 -5 4 5 5 5
13 3 8165 0 1 -1 12 13 13 13
```

[P] To impose primitivity on G, add a point exclusion for each repeated weight-$K$ word, namely the product of all $S$ literals specifying that point, set equal to zero. If the raw fiber is empty the minima are unchanged, since new lines cost $S$. If the raw fiber is nonempty and consists only of repetitions then all four minima equal $S$. Some new line is necessary by satisfiability of the original system, and the degree-$S$ upper bound follows by subtracting the accepted slice point masses from $f$ before the high/low decomposition. If a primitive hit remains there is no refutation. The same rule can exclude the trivial period expressly.

[C] Every full-modulus hit was independently lifted and iterated in `primitive.py`, using offset one for positive $D$ and minus one for negative $D$. The least mask period equals the number of distinct visited states in each case. The file `primitive.txt` records the four minima with this additional family of equations, and the surviving primitive lifts. The only positive-sign primitive signature in this range is the trivial one.

```text
# offset empty repeated_only primitive_present
1 90 8 1
-1 47 22 3
# S K D least_lift primitive_words
1 1 -1 1 1
2 1 1 1 2
3 2 -1 5 3
11 7 -139 17 11
```

[P] If instead one works directly in a slice basis and supplies the already restricted indicator, emptiness makes the axiom $1=0$. This explains why a high degree in G cannot be used as an intrinsic lower bound. Another exact encoding uses a layered unit flow with states $(i,j,r)$ carrying position, weight and residue. The two outgoing edges preserve $r$ or send it to $3r+2^i\bmod M$, updating weight. Require a specified terminal state. Flow conservation is already exact as an LP. Follow positive flow to a target path and subtract its bottleneck, repeating until exhausted. In the empty case there is even a field-linear contradiction, summing conservation over vertices reachable from the source, after explicitly imposing zero on all edges out of unreachable vertices. For a purely equational version **explicitly** set edges out of unreachable vertices to zero by the forward reachability recurrence, since signed flow cancellation would otherwise be allowed. The LP uses $O(SKM)$ states and may be exponential in bit length. This works for every residue, including nonzero targets and proper divisors.

### 5.2 Real quotients and Boolean quotients

**[P] Exact LP test.** In the prefix-weight flow without the residue coordinate, forget integrality of the edges and of $x$. For $D>0$ the complete test is
$$
 [x_{\min},x_{\max}]\ \cap\
 [(3^K-2^K)/D,\ 2^{S-K}(3^K-2^K)/D]\ne\varnothing .
$$
Indeed every flow decomposes into paths as above. Moving a one right increases its summand, so the adjacent endpoints follow by placing all ones first or last and summing the geometric series. Convex mixtures fill the interval. If only $x$ remains integral require an integer in this intersection. For $Q=r+Mx$ subtract $r$ from the endpoints before dividing by $M$ in place of $D$. For $bQ=Dx$ use the ordered images under multiplication by $b/D$. With other allowed words, take their actual extremes. In particular $K=1,S\ge3$ already fails for $x\ge1$, since $2^{S-1}<2^S-3$. At $(7,4)$ the range is $[65,520]/47$, which contains 3 even though there is no cycle. Symmetric mixing gives $Ew_i=K/S$, but its $E Q$ need not have the desired quotient. A single fractional quotient on a true word survives all levels if kept real and in range. No amount of Boolean conditioning on word bits imposes its integrality.

[P] In a direct Boolean polynomial presentation one may write
$$
 Q(w)=\sum_{i=0}^{S-1} 2^i w_i\prod_{j>i}(1+2w_j)
$$
by counting subsequent ones. This has degree $S$ over the rationals on the whole cube. A hierarchy that omits it below its degree sees no quotient test at those levels. With an intrinsic slice representative its degree may change. For an explicit alternative with no such omission use the following linear, Boolean prefix-flow presentation. Its moment obstruction persists even when all linear equations are active at round one.

### 5.3 A compact encoding with a linear degree obstruction

**[P] Theorem H.** Infinitely many coprime signatures with
$(10/3)^K<2^S<4^K$ admit no positive cycle, yet a compact Boolean flow encoding of
$Q=Dx$ admits Sherali–Adams through level $\Omega(S)$ and SOS through degree $\Omega(S)$. This holds even with the initial position odd and the integer quotient fixed to a specific odd value at least three. The lower bound concerns unrotated words. A minimum-start inequality would change this result.

**[P] Encoding and conventions.** Use a unit flow on the layered directed graph of prefix lengths and weights, from $(0,0)$ to $(S,K)$. Each edge increases length by one and weight by zero or one. Impose Boolean edge variables, flow conservation and the layer sums defining the bits $w_i$. A rising edge at length $i$ with target weight $j$ contributes $2^i3^{K-j}$ times its variable to the linear form $Q$. Use Boolean binary digits for $x$ with
$$
 1\le x\le\left\lfloor 2^{S-K}(3^K-2^K)/D\right\rfloor .
$$
The bound follows by moving all ones to the right. Integral unit flows are paths by induction on layers, and §3.1 then recovers the actual orbit by rotation. Coprimality forces primitivity since a repetition count divides both parameters. At an odd step from a positive cycle avoiding 1 the multiplier is at most $(10/3)/2$, and even steps halve. Multiplying around the cycle gives the contradiction $2^S\le(10/3)^K$. A cycle containing 1 requires $S=2K$. This external argument uses the actual orbit.

SA level $t$ means nonnegative masses of all literal cylinders on at most $t$ bits, consistent by marginalization, testing linear equations and bounds against cylinders on at most $t-1$ bits. SOS degree $2d$ requires a normalized functional on multilinear polynomials through degree $2d$, nonnegative on squares of degree-$d$ polynomials, annihilating equations against all multipliers within the degree budget. Linear inequalities are tested against squares within that budget. Strictly positive literal probabilities will hold on the free smaller cube. Forced zeros and the kernel of the equations preclude strict positivity on the full flow space.

#### A robust fractional slice

**[P] Lemma H1.** Take $n=2d+1$, $d\ge1$, and signs $z_i\in\{-1,1\}$. Let
$g=c+\sum_i b_i z_i$ have $b_i>0$ and the sign of $g_0=\sum_i z_i$ everywhere. The impossible equation $g=0$ has SA feasible through level $d+1$ and infeasible at $d+2$. SOS is feasible through degree $2d$ and infeasible at $2d+2$.

*Proof.* Write $V_j$ for functions of multilinear degree at most $j$, and $k(z)$ for the plus count. Define
$$
 T_g(f)=\sum_z\frac{(-1)^{d+1+k(z)}}{g(z)} f(z).
$$
It annihilates $gV_{n-1}$ since the alternating sum vanishes on any monomial missing a variable.

First, $T_g$ is strictly positive on every cylinder fixing at most $d+1$ signs. Fix $r$ plus signs among the prescribed signs and leave $m$ coordinates free. On the free coordinates write $g=c'+2\sum_{i\in A}b_i$ with $A$ the plus set. The positive half has $|A|\ge h=d+1-r\ge0$. Represent $1/g$ there by $\int_0^\infty e^{-ug}\,du$. After removing the factor $e^{-uc'}$ the signed integrand equals
$$
 \sum_{j=h}^m(-1)^{j-h}e_j(e^{-2u b_1},\ldots,e^{-2u b_m}),
$$
where $e_j$ is elementary symmetric and indices are relabeled on the free coordinates. If $h\le m$ this is positive for $u>0$. Indeed it is $(-1)^h$ times the Taylor remainder at 1 after terms below order $h$ of $\prod_i(1-s e^{-2u b_i})$ expanded at $s=0$. Its derivative of order $h$ has strict sign $(-1)^h$ throughout $[0,1]$ by the product rule. For $h=0$ use the product itself. Empty halves contribute zero. Sign reversal with $g'(z)=-g(-z)$ handles the negative half because $n$ is odd. Thus $T_g(1)>0$, and division by this number gives the claimed SA moments. Conversely, at level $d+2$ conditioning on any $d+1$ plus signs gives an affine form strictly positive on the remaining box, impossible with positive conditioning mass. All such cylinders vanish. If all $(j+1)$-plus cylinders vanish, conditioning on $j\le d$ plus signs forces every remaining sign to have mean $-1$, giving strictly negative conditional mean of $g$. Descend to $j=0$ to contradict normalization.

For SOS consider $T_g(pq)$ on $V_d$. Its radical is exactly $gV_{d-1}$. Inclusion follows from annihilation. For the reverse, if $p$ is in the radical, the top Walsh coefficient of $(p/g)q$ vanishes for every $q\in V_d$. Taking monomials for $q$ gives vanishing of the coefficients of $p/g$ on all complementary sets, so $p/g\in V_d$. The top block of multiplication by $g$ from degree $d$ to $d+1$ is invertible. Indeed after diagonal scaling by $\prod_{i\in A} b_i$ on sets $A$, it is the ordinary inclusion matrix $U_d$ sending each set to the sum of its one-element extensions. Counting common neighbors gives
$$
 U_d^*U_d-U_{d-1}U_{d-1}^*=(n-2d)I=I.
$$
Both layers have equal size. Consequently $p/g\in V_{d-1}$. Along the straight segment from $g_0$ to $g$, all coefficients remain positive and every sign remains unchanged. Nullity stays constant since multiplication by a nowhere vanishing function is injective. By continuity no nonzero eigenvalue can change sign.

It remains to establish PSD at $g_0$. By symmetry the normalized functional on $z_A=\prod_{i\in A}z_i$ depends only on $j=|A|$, with value $\mu_j$. Annihilation gives $\mu_0=1$ and $(n-j)\mu_{j+1}=-j\mu_{j-1}$ for $0\le j<n$, interpreting the right side as zero at $j=0$. Hence $(-1)^j\mu_{2j}>0$ for $0\le j\le d$. For each $j\le d$ consider homogeneous coefficients $c_A$ summing to zero over the supersets of each $(j-1)$-set, with no restriction at degree zero. The same vanishing holds for every smaller set by summation. Pair a polynomial with such coefficients with another of degree $l\le j$ homogeneous in the Walsh basis. The pairing kernel $\mu_{j+l-2|A\cap B|}$ expands in $\binom{|A\cap B|}{h}$ for $0\le h\le l$. Each term of order $h<j$ vanishes on summing over $A$ since it counts common $h$-subsets. At $l=j$ only a diagonal term remains, with coefficient given by the $j$-th finite difference
$$
 \sum_{u=0}^j(-1)^u\binom ju\mu_{2u}\ge1 .
$$
Thus these spaces together give a positive definite subspace of dimension at least $\sum_{j=0}^d[\binom nj-\binom n{j-1}]=\binom nd$, exactly the rank left by the radical. This proves PSD. Boolean bounds follow by replacing a literal times a square by the square of the literal times the polynomial, within degree $2d$. Finally the multilinear representative of $1/g$ has degree at most $n$. The equation tested against it refutes at degree $n+1$. ∎

**[P] Corollary H2.** For rational data in H1 the minimum Nullstellensatz degree over $\mathbb Q$ is $n+1$ and polynomial calculus degree is $d+2$, counting the highest total degree of products and using ordinary Boolean equations $z_i^2=1$. These are degrees for the restricted system in the free signs.

*Proof.* The alternating functional excludes a static identity of degree at most $n$, and the inverse gives the upper bound. Multilinear reduction by $z_i^2=1$ never raises degree. Through degree $d+1$, every derived polynomial reduces to an element of $gV_d$. Indeed if $gq$, $q\in V_d$, has degree at most $d$, the invertible top block forces $q\in V_{d-1}$, allowing multiplication by another variable without leaving this space of consequences. The functional excludes 1. For the upper bound that same block gives a linear reduction $R:V_{d+1}\to V_d$, identity on $V_d$, with $f-Rf\in gV_d$. Modulo the subspace of $V_d$ derivable at degree $d+2$, the maps $M_i p=R(z_i p)$ are well-defined. They commute and square to the identity since replacing either first reduction before the second multiplication costs at most $d+2$. Explicitly both orders differ from $z_i z_j p$ by derivable polynomials of degree at most $d+2$. Also $g(M)=0$ since $gp$ is derivable. But the commuting projectors $\prod_i(I+z_i M_i)/2^n$ sum to the identity and each is killed by the nonzero scalar $g(z)$. Hence the quotient is zero. ∎

#### Embedding in Collatz coefficients

**[P] Proof of Theorem H.** Let $\lambda=\log_2 3$. There are arbitrarily large coprime approximations $p,N$ satisfying
$$
 |2\lambda-p/N|<1/N^2 .
$$
Indeed for any integer $M\ge1$, two of the $M+1$ fractional parts of $2j\lambda$, $0\le j\le M$, share one of $M$ equal subintervals. Subtracting gives a fraction of denominator $k\le M$ with error less than $1/(kM)$, still less than $1/N^2$ after reduction. The reduced denominators cannot stay bounded since $2\lambda$ is irrational by unique factorization.

Take any such $N\ge96$ and let $n=2d+1$ be the largest odd integer at most $N/32$. Put
$$
 m=2N,\quad K=5m+1,\quad S=9m+2,\quad B=S-K-m,\quad C=2^B3^K,\quad a=3C/2.
$$
Then $5S-9K=1$. The required inequalities follow from $512\cdot3^5>10^5$, $4>10/3$ and $S<2K$. Put a one at position zero and $K-m-1$ consecutive ones at the end. For $r=1,\ldots,N$, place ones of ranks $2r,2r+1$ at
$i_r=B+\lfloor 2r\lambda\rfloor$ and $i_r+2$.
Other positions are zero. Consecutive starts differ by at least three since $2\lambda>3$, and the last pair ends before the suffix beginning at $S-K+m+1=B+2m+1$ since $\lambda<5/3$. Each first one of a pair can move one step right, increasing $Q$ by
$$
 c_r=2^{i_r}3^{K-2r}= C\,2^{-\{2r\lambda\}}.
$$

The numbers $c_r/C$ hit every target in $[5/8,7/8]$ to within $3/(2N)$. Indeed the points $\{rp/N\}$ form the uniform grid on the circle, and each corresponding $\{2r\lambda\}$ is at circular distance less than $1/N$. Each inverse target under $t\mapsto2^{-t}$ lies at distance at least $1/8$ from the endpoints since this map is 1-Lipschitz on $[0,1]$. The nearest grid point is within $1/(2N)$, so there is no wrap and the Lipschitz bound proves the assertion.

For $h=1,\ldots,n$ choose indices for the paired targets
$$
 5/8+3h/N,\qquad 7/8-3h/N .
$$
These lie in the stated interval and are pairwise separated by at least $3/N$, since the gap between the two families is at least $1/16$. All indices are therefore distinct. Tie both corresponding moves to $z_h=+1$, leaving unused pairs fixed. Writing $b_h$ for the sum of the two increments yields
$$
 Q=Q_{\rm mid}+\tfrac12\sum_h b_h z_h,\qquad |b_h-a|<3C/N .
$$
Take $x$ the nearest odd integer to $Q_{\rm mid}/D$. Then
$$
 |2(Q-Dx)-a\textstyle\sum_h z_h|
 \le 2D+\sum_h|a-b_h|<a/2 ,
 \qquad
 4D/C<(8/3)(64/243)^m<1/4 .
$$
In particular $2(Q-Dx)$ has strict majority sign and both signs occur. Hence $x$ lies inside the admissible interval, and $x\ge3$ since the baseline contains an increment greater than $C/2>2D$.

Every edge indicator and every word bit pulls back to a literal or a constant. The paths rejoin after each movable pair, so even a repeated use of one sign adds no degree. The quotient bits are constants. Pulling H1 back gives feasible SA and SOS moments. Inconsistent products of literals vanish, repeated literals reduce, and a deterministic flow equation vanishes identically. The only remaining equation is a scalar multiple of $g=0$. The same degree-preserving substitution gives lower bounds $d+2$ for rational PC and $n+1$ for Nullstellensatz. Since $S=18N+2$ and $n>N/32-2$, these bounds are linear in $S$. Exact thresholds of H1 and H2 concern the substituted equations. They give only lower bounds on the unrestricted encoding. ∎

**[C] Small witnesses.** In time order take one positions $(0,1,3,5)$ at $S=7$, allowing the last three to move one place right. At $S=16$ take $(0,2,4,5,7,9,10,12,15)$, allowing $(2,5,7,10,12)$ to move. Each movable position has its own sign. Increments are listed in increasing order. The margin is the sum of the smallest $d+1$ increments less the sum of the largest $d$. It exceeds the absolute center of $2(Q-Dx)$. The following output from the bundle's `hierstudy/check.py` verifies all cylinder masses through level $d+1$, the annihilation identities and PSD by fraction-free elimination. The final four lines check the coefficient construction by integer arithmetic, including $2^{pN-1}<3^{2N^2}<2^{pN+1}$.

```text
S K D x n Qbase increments center margin cylinders dim PSD_rank
7 4 47 3 3 101 18,24,32 -6 10 19 4 3
16 9 45853 3 5 113213 7776,8748,9216,10368,12288 -296 3084 131 16 10
N p n S K x_bitlength
100 317 3 1802 1001 468
153 485 3 2756 1531 716
206 653 5 3710 2061 965
665 2108 19 11972 6651 3113
```

### 5.4 Scope and upper bounds

[P] In the Boolean prefix-flow system of Theorem H with $b_x$ quotient bits, put $h=S+b_x$. **(E3)** SA level $h+1$ and SOS degree $2h+2$ suffice. These are upper bounds, not tightness claims. For SA split into all assignments of word and quotient bits. On a positive cylinder the normalized edge means give a nonnegative flow consistent with those bits, hence the unique path, and every bound and equality holds. For SOS use the same cylinder polynomial $C$, of degree $h$, with pseudo-mass $L(C)=L(C^2)\ge0$. For an edge bit $e$, $L(Ce)=L((Ce)^2)\ge0$ within the budget. Testing linear constraints against $C$ or $C^2$ gives the same argument. At least one cylinder has positive mass by the partition of unity. If primitive words are required, include the exclusions of each repeated word as linear inequalities requiring at least one bit mismatch. These condition in the same way. True witnesses give point-mass feasibility at every level. For $Q=r+Mx$ the same upper bound applies, and taking $b_x=O(S)$ suffices for the natural quotient range since $Q<3^S$ and $0\le r<M$. This proves a worst-case order of $\Theta(S)$ for the compact representation, with the lower bound along the explicit subsequence. It gives no common exact last level for every signature. Even at one signature changing the residue-state information can change the first refutation level.

[P] More generally the majority construction transfers to any affine target $r+Mx$ for which the same fixed quotient is admissible and
$$
 |2(Q_{\rm mid}-r-Mx)|+\sum_h|a-b_h|<a .
$$
This is just the sufficient sign test in H1 by the triangle inequality. For $M\mid D$ in the family, choose the nearest integer quotient to $(Q_{\rm mid}-r)/M$ (or nearest odd if desired), with $0\le r<M$. The same bounds work since $M\le D$, and the sign change places the selected lift inside the natural range. Global satisfiability at that residue need not be false. Uniform pseudo-feasibility for arbitrary prescribed ranges fails already at the LP test. A strictly positive definite moment matrix on all variables is impossible in the presence of tested equality kernels. H1 gives positive definiteness on the quotient by the radical. A pseudo-law satisfying the equations is a different requirement from agreement with uniform local marginals.

[P] For $3x-1$ the unsigned modular gate is identical and loses the positive-lift orientation. For $3x+5$ the effective modulus changes exactly at moduli with a factor five, although the predicate can stay constant on a particular slice. For example at the control signature of 187 the gate $|D|\mid 5Q$ accepts while $|D|\mid Q$ rejects on that very word. Exact residue flow distinguishes the two at the terminal coordinate whenever the reachable target sets differ. H is a lower bound on refuting certain equations, not on comparing two predicates on a supplied word.

### 5.5 What a rotation cut changes

[P] With $m$ runs after rotating to an odd minimum, a word has the form $1^{k_1}0^{l_1}\cdots1^{k_m}0^{l_m}$ with positive lengths. There are at most $\binom{K-1}{m-1}\binom{S-K-1}{m-1}$ choices by compositions, polynomial in $S$ for fixed $m$. Each can be checked by integer arithmetic. In an encoding branching on run lengths each fully fixed case is a divisibility calculation. For example, with constant numerator $Q_0$, integer rounding on $Dx\le Q_0$ and $-Dx\le-Q_0$ for $D>0$ gives incompatible integer bounds when $D\nmid Q_0$. This is a local cutting-planes step, not a uniform short proof for the unbranched flow equations.

[R: Simons and de Weger, [Acta Arithmetica 117 (2005), 51–70](https://math.deweger.net/papers/%5B35%5DSidW-3n%2B1-ActaArith%5B2005%5D.pdf), §§1.2, 1.4, Theorem 3(a,b), Lemmas 14–18] The paper reviews Steiner's one-run argument and compares bounds from logarithmic forms, continued fractions and approximation lattices. It establishes fixed-$m$ finiteness and the stated exclusion for $1\le m\le68$ in that edition. The lattice part concerns Diophantine approximation. This citation supplies no generic LLL or cutting-planes complexity theorem.

[P] Even without bounding runs, a minimum $x\ge3$ gives $2^S\le(3+1/x)^K$. For H this immediately excludes the entire family. Requiring a minimum-start upper bound therefore destroys the hard instance. [R: [`docs/STATUS.md`](../../docs/STATUS.md) §1, Test 84 and the [Wave 90 autopsy](../autopsies/wave90-c53-proof-complexity-and-c54-prime-flow.md) §1] The repository likewise distinguishes a minimum-seeded transition encoding from an unrotated direct equation. No result of that earlier proof-complexity argument is used as a lemma. [H] Neither a uniform hierarchy threshold for every compact instance nor an encoding-independent hardness theorem for unrestricted cycle exclusion follows.

## 6. Theorem M and independent referee audit

[R: [Theorem M autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, [Wave 99A autopsy](../autopsies/wave99a-theorem-m-inversion-and-f10.md) §§1–3, [`docs/STATUS.md`](../../docs/STATUS.md) Tests 59, 64, 76, 93, 117, 138 and 153, and the F-REC/F-LOC rows of [Dossier #21](./rotating-local-limit-and-fusion-graphs.md)] These are the audit labels used here. **(E1)** They are audit vocabulary only. Dossier #21 is partly conditional on its inputs (D7) and (PT). No statement of this dossier uses those inputs or any Dossier #21 theorem. [P] The logical check is soundness. If all premises are shared with a control, a uniform implication must give its conclusion there. A control cycle refutes a uniform no-cycle inference. It need not refute a no-divergence inference.

- **[P] F0.** Periodically affine branches and parity coding include cycling examples. The coefficient 3 and a fixed offset are absent from a bare coding theorem.
- **[P] F1.** Each signed representative $s$ has arbitrarily large positive lifts modulo every power of two. The worst sign tree is attained in the limit from those lifts. A closed local condition cannot enforce the ordered orientation of the cycle.
- **[P] F2.** Fixed-horizon spatial laws ignore the logarithmic edits in §0.2. Their exceptional set contains the entire escaping ray.
- **[P] F3.** Both steering offsets are positive and $1\bmod6$. The step $Dx=Q$ needs the exact offset one at every odd input.
- **[P] F4.** A countable set of ordinary starts has Haar measure zero, since each point has mass at most $2^{-j}$ for every $j$. No transfer to all positive starts or to a density-one basin in the original graph is established.
- **[P] F5a.** The affine fixed point exists rationally for each word. The denominator five at the shifted control isolates the missing divisibility condition.
- **[P] F5b.** A fixed run bound costs polynomially many length choices. The number of free sign variables in H grows linearly, and fixed-dimensional estimates are never extended to these dimensions.
- **[P] F6.** Setting the input gate equal to a precomputed empty slice would prove zero by definition. G charges the unrestricted gate, and H builds its witnesses without a cycle oracle. Neither entails global emptiness.
- **[P] F7.** A norm or an unsigned count cannot force the full Fourier sum at one target to be zero. Theorem F exhibits exponential proper-divisor rank at a signature carrying just the trivial phases at full modulus.
- **[P] F8.** The independent input bits justify the slope calculation only for Haar. No assertion of independent multiplier, parity and output digits for a fixed positive integer enters the proof. In particular the fivefold endpoint changes real growth.
- **[P] F9.** Congruent labels need not have the same positive integer lift. Division by $D$ and the exact range for $x$ in §5 keep the lift explicit.
- **[P] F10.** Counts of predecessors do not assign them to a basin. The transient-class search retains the actual edges, and the unique stationary probability still leaves hitting from outside unresolved.
- **[P] F11-NF.** The minimum inequality in H uses positive integer spacing at a distinguished ordered embedding. A multiplicative norm over a number field would not imply $x\ge3$ there.
- **[P] F12-GGT.** Valuations at 2, 3 and 5 and the affine slope miss possible denominator primes of $D$. For instance the control $D=-139$ requires the numerator test at 139. Metric information about the slope does not impose that cancellation.
- **[P] F-REC.** Sibling sign branches use the same high bits of the initial integer. The matching lower bound in A constructs one common lift. The moment product in C uses only fresh fair parity bits after conditioning, and repeated literal substitutions in H never use independent copies.
- **[P] F-LOC.** A closed core in every capped sign chain and the block drift in §2.2 cannot be passed to an infinite-time uniform survival bound. Likewise finite levels of consistent marginals need not extend to a global distribution.

### 6.1 Evidence ceiling and elimination ledger

**[H] Audit outcome for the proposed deterministic bridge — INCOMPLETE.** The target is the positive-integer, all-start, finite-hitting assertion of §0. No stochastic replacement has been used as its conclusion. The following claim ledger records the proof dependencies and their limits.

1. **[P] A → A1.** Consecutive children give the upper bound. The signed core residues give simultaneous attainment. The positive drift contradiction uses $9>8$ strictly even at the balanced bias. Uniform power drift is eliminated.
2. **[P] B.** Down paths and balance settle recurrence classes and the stationary tail. [H] Quantitative escape control from every outside integer remains missing. This is the first open sign question, followed by the moment boundary and a simpler description of all transient classes.
3. **[P] C.** Parity isometry precedes the product calculations. Odd indexing, calendar indexing and an exceptional fixed environment are distinguished. The almost-sure assertion concerns slopes only. The first-passage argument uses bounded overshoot, with a separate centered proof at equality.
4. **[P] E–F and D.** Equality labels imply the rank and communication formulas. A full-modulus obstruction can vanish on every primitive cell even when the divisor test is costly. The two-basis argument uses a nonzero hit and a root different from one. Empty fibers and modulus one were separated.
5. **[P][C] G.** Field reduction follows Boolean interpolation. The static lower bound in the two separation cases uses the checked gate degree $S-1$. The one-shot matrix convention does not prescribe the behavior of arbitrary Gröbner software.
6. **[P][C] H1 → H2 → H.** Strict majority sign gives the alternating functional, the middle inclusion operator prevents a changing radical, and the embedding preserves degree. Conditioning on all word and quotient bits gives the opposite bound. The short arithmetic refutation of precisely these instances prevents promoting the lower bound to a global proof barrier.

[P] The live results are the shared-bit optimum, the clock-dependent moment curves, active-label communication formulas, intrinsic degree estimates, and the compact hierarchy separation. The killed implications are stationary selection implying deterministic convergence, full-modulus hardness from prefix uniqueness, and proof-system hardness independent of representation. [H] No candidate survives as a positive engine against the frozen statement.

### 6.2 Exact replay

[C] The Wave 120B verification bundle (`replay.sh`, `sources.sha256`, `outputs.sha256`, `comm.c`, `spectrum.c`, `certificates.py`, `check_bounds.py`, `classcheck.py`, `controls.py`, `degree.py`, `primitive.py`, `random_env.py`, `hierstudy/check.py` and the outputs) is described in the [Wave 120B autopsy](../autopsies/wave120b-c145-random-environment-and-c146-cycle-proof-complexity.md). It needs C11 `cc`, Python 3, GNU core utilities and read access to [`Collatz/Statement.lean`](../../Collatz/Statement.lean). **(E4)** As shipped, `replay.sh` changes to a fixed absolute bundle directory and reads the frozen statement through an absolute path. `certificates.py` expects the manuscript in the bundle's parent directory. To relocate, set the script's root to its own directory (`cd "$(dirname "$0")"`) and point the statement path at the local checkout. Then run, from the bundle directory,

```sh
(ulimit -v 240000 && timeout 12s ./replay.sh)
```

[C] The replay checks the frozen hash and source manifest, builds in a temporary subdirectory, recomputes all ten output files, compares their SHA-256 values, and reconstructs the numeric tables and entire manuscript byte-for-byte. `outputs.sha256` is reproduced below. `sources.sha256` covers the verifier and manuscript inputs separately. For an individual Walsh coefficient list run `(ulimit -v 240000 && timeout 12s ./spectrum 11 7 139)` from the bundle directory. Use weight −1 for the unrestricted cube. The dump gives every mask and unnormalized coefficient.

```text
7ec7b85ffb6e7db8315c5a0ebf62e631b30d3c5a5b661e5221b6234b56b428fd  class.txt
f62b6df429668fe25fee51928bd4b687bbfe72cd834e0f2aaa9aeb5204c01f4a  controls.txt
52525e39898ffe6bd768aa54b14a06433b9f0f228678b538f60538fb66e73904  random.txt
010336022990856d91af7e2fc109787d6f8cbeb9f789c8b3269a3074b4e10550  comm.txt
91c6901e249f3294d3cc925cc7947e448ac81fbfa936e638fc17d1cc1cf03997  spectra.txt
2e0fd829918f174a24841e239ed415ce2c63744d647192c13a16b9216a223800  degree.txt
44eb7df0198c6b12a80027ad304df4324f71e4cd20b2b8a3c98267bf987909b6  bounds.txt
e653e78d675cb7e3ead0fac4d8c557ec0c535ad7c0ff0cf01db1f7087331a20d  hierstudy/hier.txt
d1f5596338d850f18039ff61cd199fce5a173c134d2a0b94061e3df4aae153f3  walsh.txt
1e0e53f93bdb4a7098b2ad75a77a52bce0fc0f9500cddd5b7c42f8865934ba87  primitive.txt
```

[P] Replay checks finite predicates and integrity. It cannot mechanically validate the infinite proofs, establish priority, or supply an all-start hitting estimate. These are human mathematical arguments with explicit reliance on ordinary arithmetic, finite linear algebra and elementary analysis. The computations trust the displayed source, C integer bounds, Python arbitrary-precision arithmetic and the local toolchain.


## Referee Certification Record (Stage 2, Wave 135)

**Verdict:** `CERTIFIED WITH ERRATA`. There are 0 fatal errors, 4 absorbed errata (`E1–E4`) and 9 minor notes. Sixteen independent check families made 68,351 counted assertions with 0 failures. In addition, a byte-identical 13,487-row communication census and 2,867 regenerated spectral rows were checked. Every job ran under `ulimit -v 240000` and a 12-second timeout.

**Replay and integrity.**
- All 26 source digests, all 10 output digests and the frozen `Statement.lean` hash verify.
- The Stage-1 replay passes in place (4.4 s wall). It also passes relocated after the one-line root patch of `E4`, reproducing every output and the manuscript byte-for-byte.

**Independent recomputation.** All code was written from the definitions, and no Stage-1 code was reused.
- **Theorem A.** An exact residue DP over all residues modulo \(2^t\), \(t\le12\), \(\theta\in\{1,2,3\}\) and six biases. The maximum equals \(U_t\) and is attained at the shared residue, with \(W_t\) attained at \(2s\). The B10 table is 12/12, with both endpoints of \(p_c\). The stopping envelope holds through horizon 64.
- **Theorem B.** The exact cap-32 stationary law equals \((\delta_1+p\delta_2)/(1+p)\) at five biases. The down contraction holds to \(2\cdot10^5\), and the induction to 5 holds with exceptional landings for \(k\le399\). The class-graph table is 4/4 rows.
- **Gate-0 controls.** All integer and carry-free cycles reproduce. Both escaping rays match in change count, bit length and SHA-256 digest.
- **Theorem C.** The 30-digit \(p_c\) bracket, \(\gamma(p_c)=0\), the strict curve ordering at 35 points and the three \(q_*\) brackets are all reproduced.
- **§2.2.** All 12 raw count rows equal the Stage-1 rows, all 48 table floors match, and the path and bijection rows match.
- **Communication census.** All splits and all divisors for \(S\le18\) were computed by new C code. The output is byte-identical: 13,487 rows and 916 signatures. The summary table is 24/24.
- **Theorem E.** Brute force confirms optimal protocol depths for \(t\le5\) and cover sizes for \(t\le6\). An exact rational-simplex discrepancy computation covers \(t\le6\) with all unmatched configurations. Both product-law formulas hold, and rank equals the active-label count on 749 explicit matrices.
- **Theorem F.** Confirmed for \(r=1,\dots,6\). The proper-divisor ranks are 1, 3, 9, 25, 79 and 281.
- **Spectra.** All 2,867 rows match in hits, \(\mathbb F_2\) and real cube degree, \(L^1\) numerator and mismatch order. Intrinsic slice degrees match on all 2,039 rows with \(S\le11\) by span-membership elimination, a different method from ballot interpolation. Theorem D holds on all 817 cube and 988 slice rows. Every stored Walsh hit list equals the independent hit set.
- **System G.** Actual PC/NS minima were computed by brute-force linear algebra. They equal the census for every signature with \(S\le8\) over \(\mathbb F_2\) and \(S\le7\) in characteristic zero, including the separation \(S=5,K=3\). With the primitivity exclusions they match through \(S=7\).
- **Lemma H1 and Corollary H2.** For \(n=3,5,7\): cylinder positivity, an exact PSD moment matrix of rank \(\binom nd\), the inclusion identity, PC degree \(d+2\) and NS degree \(n+1\).
- **Theorem H.** Both small witnesses check out, with direct sign checks on every \(z\). All four large embeddings, up to \(S=11{,}972\), were rebuilt from the proof's construction, and every inequality of the proof was checked exactly. The primitive census is 90/8/1 and 47/22/3.

**Proof audit.** Every proof was re-derived line by line, with no failing step:
- Theorems A–C with Corollaries A1–A2, the stopping obstruction and the first-passage bounds;
- the transient-class induction and §1.3;
- Theorems D–F with Lemma D and the §4.2–4.3 basis, pinning and field arguments;
- the §5.1 degree certificate, including the PC derivation at \(S-1\);
- Lemma H1, Corollary H2 and Theorem H;
- the §5.4–5.5 bounds.

**Absorbed errata.**
- `E1`: the F-REC/F-LOC rows were imported under a bare internal label from a dossier with conditional inputs. They are now linked to Dossier #21 and marked as audit vocabulary only. All other internal locators are now repository-relative links.
- `E2`: a dangling sentence claimed that a "proposed decimal" differs from \(\log(4/3)/\log(5/3)\). It is replaced by the certified bracket. The decimal \(0.5631707946\ldots\) is a correct truncation.
- `E3`: "SA level \(h+1\) and SOS degree \(2h+2\) are exact" is corrected to "suffice (upper bounds)".
- `E4`: absolute replay paths were removed. Relocation of the shipped replay script is documented.

**Minor notes.**
- `M1`: the \(\Omega(S/\log S)\) cube remark is superseded by Theorem D.
- `M2`: the \(S=16\) increments are listed in increasing order.
- `M3`: the Simons–de Weger pinpoints were not machine-checked on the scanned PDF.
- `M4`: the supremum tail is exact in exponent only.
- `M5`: a precompiled binary sits outside the source manifest. The replay rebuilds it.
- `M6`: intrinsic degrees for \(12\le S\le18\) were replay-checked only.
- `M7`: the \(S=13,K=3\) separation rests on the re-derived proof and the replay.
- `M8`: the 817/988 degree-check counts span all three modulus families.
- `M9`: the Theorem E formulas were brute-forced for small \(t\) only.

No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **[H] `Collatz.Conjecture` remains open; neither direction is established here.**
