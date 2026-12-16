# Stage-2 Certified Dossier #41 — Consecutive Smooth Pairs, Perfect-Power Chains and Additive Growth on a Single Collatz Path (Continents 149–150)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 121B and Cross-Model Hostile Referee Certification Wave 137; errata `E1–E3` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) **remains open**. Nothing here proves or disproves it.
>
> **External dependency map (`[R]`):**
> - **Published input (load-bearing only for §149.4, exponents $m\ge3$):** M. A. Bennett, K. Győry, M. Mignotte and Á. Pintér, *Binomial Thue equations and polynomial powers*, Compositio Math. 142 (2006) 1103–1121, Theorem 1.1. The hypotheses and exceptional list were checked against the published text. The elementary results of §149.4 (the square family, the unique two-step square chain, and pure hits $3u^m+1=2^a$) do not use it.
> - **External preprints (context and explicitly conditional corollaries only):** the rStation papers 31 v2 and 357 v1 (community "Accept" reviews; the review of 357 did not verify its Fourier estimate) and 163 v1 (an author manuscript marked unreviewed). The self-contained theorem of §150.1 uses none of them. The corollaries drawn from 357 and 163 in §150.2 are marked conditional (`E2`).
> - **Repository inputs (orientation and audit vocabulary only):** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md), [`docs/STATUS.md`](../../docs/STATUS.md), [Dossier #16](./mixed-haar-prime-support-and-multiplicative-weights.md), the audit rows F0–F12 from the [Wave 60](../autopsies/wave60-meta-barrier-and-continents24-25.md), [Wave 82](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md), [Wave 99A](../autopsies/wave99a-theorem-m-inversion-and-f10.md), [Wave 110A](../autopsies/wave110a-c105-extremal-trees-and-c106-quadratic.md) and [Wave 115B](../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md) autopsies, and the F-REC/F-LOC rows of [Dossier #21](./rotating-local-limit-and-fusion-graphs.md). Dossier #21 is partly conditional on (PT) and (D7), and Dossier #16's Theorem 99.5 has an external time-uniform part. No theorem below depends on them (`E1`).
> - The Stage-1 record is the [Wave 121B autopsy](../autopsies/wave121b-c149-smooth-powers-and-c150-orbit-additive-combinatorics.md) (Tests 176–177).
>
> **Scope boundary:** permanent theory, exact finite certificates and fast-kill controls.
> - **Part I (C149)** studies consecutive smooth pairs and perfect-power chains.
>   - §149.1: elementary Størmer–Pell capacity $\le s(2^s-1)$ for consecutive pairs over $s$ primes, with a self-contained primitive-divisor lemma.
>   - §149.2: exact directed odd-edge graphs through $B=23$ (241 pairs, 55 odd edges, sole cycle $[1]$, longest path avoiding 1 has six vertices), plus the $3x\pm1$, $3x+5$ and $5x+1$ controls.
>   - §149.3: support growth $\omega\ge(1-o(1))\log_2t$ and $P^+\gg\log t\log\log t$ along windows. Every nontrivial cycle contains a prime $\ge29$.
>   - §149.4: $3u^2+1=2^av^2$ forces $a=2$ (an infinite Pell family). $1\to1\to1$ is the only two-step odd-square chain. All $m\ge3$ cases follow via BGMP, and pure hits are handled elementarily.
> - **Part II (C150)** studies additive and multiplicative structure on one path and on first-descent fibers.
>   - §150.1: self-contained $\min(|A+A|,|A-A|)\gg N^{1+10^{-12}}$ on every injective $N$-state segment of $C$, $T$ or $U$.
>   - §150.2: sharp energy extrema, an exact finite formula for $M(L)$, and typical behavior.
>   - §150.3: AP packing $L\gg m\log(2m)$ and GP packing $L\gg m^2$ (non-power-of-two ratios), with an exhaustive census for $n\le10^5$.
>   - §150.4: sparse escapes and incidence geometry.
>   - §150.5: exact orbit measurements.
>   - §150.6: exact first-descent limits, unit Fourier bias, and non-convergence of the sumset density.
> - Both proposed global exclusion tests stop at Gate 0. **[H] No positive engine survives against the frozen statement.**

Erratum and note labels (`E1`–`E3`, `M1`–`M10`) refer to the Referee Certification Record at the end.

**[H]** The frozen conjecture is open. No exclusion of all nontrivial cycles or all divergent trajectories follows here. This manuscript makes no priority or kernel-certification claim.

**[P]** Every injective segment of $N$ successive states on any of the three clocks below satisfies
$$
 \min(|A+A|,|A-A|)\gg N^{1+10^{-12}}.
$$
This includes slow trajectories. The two ingredients are a binary entropy gain at biased levels and a translated geometric progression when too little information has appeared. A separate translation argument gives a uniform packing bound $m\log(2m)\ll N$ for any $m$-term arithmetic progression in the segment. For integral geometric ratios other than powers of two the bound is $m^2\ll N$.

**[P]** A separate elementary argument bounds the number of directed odd edges supported on $s$ prescribed primes, including 2 and 3, by $s(2^s-1)$. Two consecutive square edges force the fixed point. **[C]** Exhaustive enumeration excludes all nontrivial cycles with largest prime below 29. **[R: Bennett–Győry–Mignotte–Pintér, Theorem 1.1, §149.4 below]** The common-exponent power question for every $m\ge3$ reduces to a published classification.

**[P]** For first descent, the limiting normalized energy and AP count vanish as the time grows, the maximal nonprincipal Fourier bias is one on every positive-density fiber, and the sumset density has **no limit** over all times. **[C]** Exact counts follow for both first descent and absorption. **[H]** Near-quadratic sumsets for all orbits, the unrestricted supremum of AP lengths, and sharp energy exponents along a hypothetical infinite counterexample remain unresolved here.

### Conventions and evidence

**[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), definitions `step`, `iter` and `Conjecture`]** The target asks whether every positive integer reaches 1 under the raw clock $C$, halving evens and sending odd $x$ to $3x+1$. **[C]** Frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.

**[P]** The shortcut $T$ halves after the odd update as well. The odd clock $U$ takes the odd part of $3x+1$ at an odd input. Thus $2^aU(x)=3x+1$, $a=\nu_2(3x+1)\ge1$. Deleting the intermediate even outputs of odd raw steps gives $T$, then retaining only odds gives $U$. Insertions only add even states and finite delays. These clocks therefore agree on eventual hitting of 1. Unless specified, an orbit list ends at first hit of 1, a cycle is listed once, and a segment contains distinct states. A cycle can be cut at any vertex to apply a segment bound. An infinite orbit that is not eventually periodic is injective and tends to infinity by finiteness of bounded sets. Control maps replace $(3,1)$ by $(q,d)$ in the odd numerator. A cycle length always refers to the specified clock. $P^+(1)=1$. Logs in information estimates are base two.

**[P]** A tag governs the following assertion and its proof until a new tag or heading. [P] means an inline paper proof, [C] an exact finite check, [R] a located input and [H] an unproved assertion or question. Numerical blocks are copied literally from the replay, each with its own digest. Completeness in a computed theorem uses both the reduction and the finite certificate.

## 0. Gate-0 specification and kill decision

**[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3 and [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2, especially Tests 28/28b, 42, 58, 84, 126, 129, 132]** Scope is consecutive smooth edges and the sets of states of one path or one time fiber. The support baseline is [Dossier #16](./mixed-haar-prime-support-and-multiplicative-weights.md), Theorem 99.5, cited for orientation only. Its time-uniform part rests on an external Evertse $S$-unit bound, and its Theorem 99.4 is certified at proof-sketch level (`E1`). No inference here uses its height estimates, the inverse-tree sumsets, a base-six automaton or a word-polynomial detector.

**[P] Probe I.** An escaping path furnishes arbitrary windows of $t$ odd edges, and a simple cycle supplies its full $t$ distinct edges. Encode them by $t$ different consecutive positive pairs over the joint prime support augmented by 2 and 3. The domain-independent Pell capacity proved below is $B(s)=s(2^s-1)$. **[H] Gap 1.** A winning encoder would need $t>B(s)$ on one such probe, for example $t/B(s)\to\infty$ on escape and a strict finite margin on every cycle. No such compression follows. **[P]** Even an infinite path with infinitely many primes could satisfy the capacity bound at every scale. In particular the bound itself points toward a lower bound on support.

**[P] Probe II.** Encode the path by its distinct integer points, adjacent parity branches and the directed order. The output is a lower bound $cN^{1+\epsilon}$ on both sum and difference sets. **[H] Gap 2.** A contradiction would require an independent upper bound $o(N^{1+\epsilon})$ on one of these sets on the same growing probes, plus coverage of the finite cycle case. No bounded-doubling encoder has been established. **[P]** On the contrary the sparse control can have maximal sumsets. Even perfect separation of two different size regimes would need a proof putting a counterexample into the smaller one.

**[P] Control failure lines.** With $3x-1$ the orientation of the consecutive pair reverses and the absolute capacity survives. With $3x+5$ the unit gap is lost except on division by 5, and the odd growth estimate changes by a bounded correction. With $5x+1$ the unit gap survives, while $5^{0.61}<2$ fails in the drift split. Over $\mathbb F_2[z]$ the positive Pell order and binary addition with integer carries both fail. Sparse edits can change the gap at every relevant lift while preserving real expansion. Thus neither proposed **global** exclusion passes Gate 0. The remainder establishes independent finite and structural results only. The two short gap specifications are also recorded in `gate.md`.

**[C] Five executable controls.** Integer rows show $(q,d)$, minimum, odd size, unordered sumset size, deficit from the maximum, then the full odd cycle. The scan also checks starts odd below 1024 for repeats in the first 300 shortcut states. This bounded scan does not exclude other cycles. **[R: [Same Shadows, Different Forests, Table 5](https://www.preprints.org/manuscript/202610.2552/v2)]** Used as a cross-check on the cycle roster only. The cycles and numbers below are independently regenerated, and the Stage-2 referee regenerated them again from scratch (`M4`).

**[P]** Polynomial masks represent coefficients in ascending powers. Apply $((1+z)x+d)/z$ for odd masks and $x/z$ for even ones with XOR addition. For the sparse map on each chosen ray use $d=1$ at $x\equiv3\bmod4$ and $d=7$ otherwise, with $d=1$ off the ray. Then $3x+d\equiv2\bmod4$ and $x'>3x/2$, giving $O(\log X)$ changed inputs up to $X$. Each starting seed defines its own map. Editing just 5 and 11 to offset 7 is a separate cycle control.

**[C]** `controls.txt` · SHA-256 `c3c3c1dcd0348a6948c7be34d42258a480ece7a2ed79842a3f3cf7ae80252182`

```text
3 1 cycle 1 odd N sums deficit 1 1 0 odd list 1
3 -1 cycle 1 odd N sums deficit 1 1 0 odd list 1
3 -1 cycle 5 odd N sums deficit 2 3 0 odd list 5 7
3 -1 cycle 17 odd N sums deficit 7 26 2 odd list 17 25 37 55 41 61 91
3 5 cycle 1 odd N sums deficit 1 1 0 odd list 1
3 5 cycle 5 odd N sums deficit 1 1 0 odd list 5
3 5 cycle 19 odd N sums deficit 3 6 0 odd list 19 31 49
3 5 cycle 23 odd N sums deficit 3 6 0 odd list 23 37 29
3 5 cycle 187 odd N sums deficit 17 145 8 odd list 187 283 427 643 967 1453 1091 1639 2461 1847 2773 2081 781 587 883 1327 1993
3 5 cycle 347 odd N sums deficit 17 152 1 odd list 347 523 787 1183 1777 667 1003 1507 2263 3397 2549 1913 359 541 407 613 461
5 1 cycle 1 odd N sums deficit 2 3 0 odd list 1 3
5 1 cycle 13 odd N sums deficit 3 6 0 odd list 13 33 83
5 1 cycle 17 odd N sums deficit 3 6 0 odd list 17 43 27
F2 13 N XOR-sums 3 4 cycle 1 7 2
F2 13 N XOR-sums 1 1 cycle 13
F2 31 N XOR-sums 4 7 cycle 1 14 7 11
F2 31 N XOR-sums 1 1 cycle 31
F2 35 N XOR-sums 5 11 cycle 1 16 8 4 2
F2 35 N XOR-sums 3 4 cycle 7 21 14
F2 35 N XOR-sums 2 2 cycle 13 26
F2 35 N XOR-sums 1 1 cycle 35
sparse 1 N sums deficit 256 32890 6 edits on first 255 129 final bits 152
sparse 7 N sums deficit 256 32893 3 edits on first 255 127 final bits 153
sparse 27 N sums deficit 256 32896 0 edits on first 255 132 final bits 155
sparse 1009 N sums deficit 256 32896 0 edits on first 255 129 final bits 160
two edits T cycle 5 11 20 10
```

## 149.1. Consecutive smooth pairs without a height cutoff

**[P]** For $S$ a finite set of primes containing 2 and 3, $x,U(x)$ are $S$-smooth exactly when $N=3x$ and $N+1$ are, with $N\equiv3\bmod6$. Then $N+1\equiv4\bmod6$ only. If $S=\{2,3\}$, we need $3^b+1=2^a$ with $b\ge1$. Modulo 8 the left side is 4 or 2, forcing $a\le2$ and $b=1$. The only edge is $1\to1$.

**[P] Pell reduction.** Put $N(N+1)=Dv^2$ with $D$ squarefree. The product lies strictly between $N^2$ and $(N+1)^2$, so $D>1$. Set $X=2N+1$ and $Y=2v$. Then $X^2-DY^2=1$. Conversely a positive solution with $Y$ even has $X$ odd and recovers $N=(X-1)/2$ with $N(N+1)=D(Y/2)^2$. It suffices and is necessary that $D$ and $Y$ be smooth.

For each $D$ having a solution, take the least unit $\alpha=u+v_1\sqrt D>1$ of this type, $v_1>0$ even. The norm-one units with even second coefficient are closed under multiplication and inversion. Division by a suitable power leaves a unit in $[1,\alpha)$, necessarily 1, since the conjugate is the reciprocal and the second coefficient is then nonnegative. Thus all positive solutions in question are
$$X_j+Y_j\sqrt D=\alpha^j,\qquad j\ge1.$$
The finite computations actually find such a unit for every $D$ considered. To certify minimality, start with adjacent fractions $\lfloor\sqrt D\rfloor/1$ and $(1+\lfloor\sqrt D\rfloor)/1$, repeatedly replace the endpoint on the mediant's side by that mediant and test the upper endpoint. Consecutive determinants have absolute value one. A fraction strictly between the endpoints is a positive integer combination of their primitive vectors, hence has denominator at least the sum of theirs. Every qualifying solution with smaller denominator lies closer to $\sqrt D$ than earlier, smaller-denominator upper endpoints that could cut it off, since $X^2-DY^2\ge1$ for any upper approximation. More explicitly, before the target denominator is reached every upper endpoint of smaller denominator has squared value at least $D+1/Y_{\rm old}^2>D+1/Y_{\rm target}^2$. Thus no target can be skipped. Denominators of successive mediants strictly increase. The logged endpoint and norm also certify termination on these inputs.

**[P] Elementary index lemma.** For each prime $p$ let $r_p$ be the first index with $p\mid Y_{r_p}$. Modulo $p$, the indices where the unit is scalar form a subgroup of $\mathbb Z$ since the scalar is invertible. For $p=2$ the rank is 1. For odd $p\mid D$ the binomial formula gives $r_p\mid p$. Otherwise in $\mathbb F_p[t]/(t^2-D)$ the $p$-th power sends $t$ to $\pm t$ by Fermat's identity, so $\alpha^{p\pm1}$ is 1 for one sign. At the half exponent its square is 1, and a norm-one unit equal to its own inverse has zero second coefficient. Therefore $r_p\le p$ in all cases.

For $r=r_p$,
$$\nu_p(Y_{rj})=\nu_p(Y_r)+\nu_p(j).$$
Indeed an exponent coprime to $p$ preserves the valuation by the linear term $j X_r^{j-1}Y_r$, the higher odd terms containing at least three copies of $Y_r$. Raising to an odd prime $p$ adds one valuation by the same expansion, including $p=3$ where the last term has valuation at least three. Doubling at 2 uses $Y_{2i}=2X_iY_i$ with $X_i$ odd. Iteration proves the formula.

Each $n>1$ has a prime of rank **exactly** $n$. Write $\mu$ for the Möbius function and put
$$
 B_n=\prod_{d\mid n}Y_d^{\mu(n/d)}
 =\alpha^{\varphi(n)}\prod_{d\mid n}(1-\alpha^{-2d})^{\mu(n/d)} .
$$
Inclusion-exclusion gives $\sum_{d\mid n}d\mu(n/d)=\varphi(n)$ and cancels the constant denominator. The valuation formula shows that the contribution of $p$ is zero unless $r_p\mid n$. At $n=r_p$ its valuation is $\nu_p(Y_{r_p})$. For $m=n/r_p>1$ it is $\sum_{j\mid m}\mu(m/j)\nu_p(j)$, equal to 1 for a positive power of $p$ and zero otherwise by writing $\nu_p(j)=\sum_{a\ge1}1_{p^a\mid j}$. Without a new prime $B_n$ would divide $n$.

But $\alpha\ge3+\sqrt8>5$, and dropping reciprocal factors and using $\prod(1-t_i)\ge1-\sum t_i$ gives $B_n>(23/24)5^{\varphi(n)}$. Also $\varphi(n)^2/n=\prod_{p^a\parallel n}p^{a-2}(p-1)^2\ge1/2$, since only the prime 2 can contribute less than one. For every integer $h\ge1$, $(23/24)5^h>2h^2$ by induction using $(1+1/h)^2\le4$. Thus $B_n>n$. At index one use the prime 2. This completes the proof, including the possible imprimitive factors in the cyclotomic product.

**[P] Capacity.** The indices of smooth $Y_n$ inject into $S$ by choosing a first-appearance prime. They lie in $[1,\max S]$. Also $Y_1\mid Y_n$ by expansion. Hence at most $s(2^s-1)$ positive consecutive smooth pairs exist for $s=|S|$, with no assumption about sizes of primes. The replay skips nonsmooth $Y_1$, then tests every index up to the largest prime. Smaller supports are obtained by filtering the complete largest list.

## 149.2. Exact directed graphs and run lengths

**[P]** For $3x-1$ test $N+1=3x$, for $5x+1$ test $N=5x$, imposing odd $x$. For $3x+5$ on the requested two supports the multiples of 5 give exactly five times the ordinary edges. Otherwise neither endpoint contains 5. No factor 7 divides $x$, since $2^a\equiv5\bmod7$ would be necessary (the other endpoint has no 3 or 5). Thus $3x=3^b$ and
$$3^b+5=2^a7^e,\qquad b\ge1,\ e\ge0.$$
If $e=0$, $a$ is odd modulo the constraint at 3. For $a\ge6$, reduction modulo 64 gives $b\equiv11\bmod16$ (successive powers of 3 run through 16 residues). Modulo 17 this gives 12 on the left, outside $\{2,8,15,9\}$. The small cases give $(b,a)=(1,3),(3,5)$. If $e>0$, reduction modulo 7 gives $b\equiv2\bmod6$, and modulo 8 gives $a=1$, $e$ odd. For $b>2$, modulo 9 forces $e\equiv1\bmod3$. **[C]** Reducing the six possible residues each for $b=2\bmod6$ and $e=1\bmod6$ modulo 36 in the equation modulo 37 leaves $e=1,19\bmod36$ (checked by `smooth.py`). **[P]** Then $7^e\equiv7\bmod27$, which would give $0\equiv9\bmod27$. This leaves $b=2,e=1$. The three exceptional inputs are therefore $1,9,3$, the last only with 7 allowed.

**[C]** Columns are largest allowed prime (all smaller included), $q,d$, consecutive-pair count, edge count, cycles in brackets, maximum **distinct vertex** count with all attaining paths from edge sources, and maximum distinct count avoiding 1. The edge list for each requested graph uses `x^a>y` for valuation $a$. All other smooth odd vertices have outdegree zero, including isolated vertices. In the avoidance column an isolated allowed vertex counts as a run of one; this is why the $B=3$ row reports 1 although its only edge is $1\to1$ (`M5`). Every listed cycle can be traversed indefinitely. For a simple run subtract one from the vertex count to get internal steps. A run stopping at its first 1 includes that terminal vertex. The longer-support rows use the same exhaustive certificate `pell.txt`, which records $D,u,v_1$ and every surviving $(j,N)$.

**[C]** `smooth.txt` · SHA-256 `597bfbb56d0ab0b6565d212dd5b23b651d36a4cf6cdaeb0571bc60046ff44311`

```text
3 3 1 4 1 [1] 1 1 avoid1 1
  1^2>1
5 3 1 10 3 [1] 3 3>5>1 avoid1 2
  1^2>1 3^1>5 5^4>1
5 3 -1 10 3 [1] 2 3>1 27>5 avoid1 2
  1^1>1 3^3>1 27^4>5
5 3 5 10 5 [1 5] 3 15>25>5 avoid1 3
  1^3>1 5^2>5 9^5>1 15^1>25 25^4>5
5 5 1 10 2 [1>3] 2 1>3 3>1 avoid1 1
  1^1>3 3^4>1
7 3 1 23 5 [1] 3 3>5>1 avoid1 2
  1^2>1 3^1>5 5^4>1 9^2>7 21^6>1
7 3 -1 23 6 [1 5>7] 3 27>5>7 75>7>5 avoid1 3
  1^1>1 3^3>1 5^1>7 7^2>5 27^4>5 75^5>7
7 3 5 23 8 [1 5] 3 15>25>5 avoid1 3
  1^3>1 3^1>7 5^2>5 9^5>1 15^1>25 25^4>5 45^2>35 105^6>5
7 5 1 23 4 [1>3] 2 1>3 3>1 7>9 25>63 avoid1 2
  1^1>3 3^4>1 7^2>9 25^1>63
11 3 1 40 7 [1] 3 3>5>1 9>7>11 avoid1 3
  1^2>1 3^1>5 5^4>1 7^1>11 9^2>7 21^6>1 33^2>25
13 3 1 68 15 [1] 3 3>5>1 9>7>11 13>5>1 693>65>49 avoid1 3
17 3 1 108 25 [1] 7 9>7>11>17>13>5>1 avoid1 6
19 3 1 167 40 [1] 7 9>7>11>17>13>5>1 avoid1 6
23 3 1 241 55 [1] 7 9>7>11>17>13>5>1 avoid1 6
```

**[P]** To verify the path algorithm, start once at every source, append successive vertices until an exit, a repeated vertex or the forbidden 1. At a repeat take the suffix beginning at the first occurrence of the repeated state and rotate to the minimum. Every path of at least two vertices starts at a source. An isolated allowed vertex provides a run of one if needed (for the ordinary $\{2,3\}$ graph avoiding 1, **one** isolated vertex is possible, e.g. 3). This convention applies to the avoidance column.

## 149.3. Prime growth, smooth runs and cycle floors

**[P]** Let $x_0,\ldots,x_t$ be distinct consecutive odd states or count all $t$ edges around a simple odd cycle, with the repeated endpoint included only once in products. Put $w=\omega(\prod x_i)$ and $P=\max_i P^+(x_i)$. Define
$$
 b(t)=\min\{s\ge2:s(2^s-1)\ge t\}.
$$
The edge map into consecutive pairs is injective. Consequently
$$
 w\ge b(t)-2,\qquad \pi(\max(P,3))\ge b(t),
 \qquad P\ge p_{b(t)}\ \text{if }b(t)>2,
$$
where $p_i$ is the $i$-th prime. If the window starts after one odd step, none of its vertices is divisible by 3, so the two added primes are precisely 2 and 3. For $t\ge4$, $b(t)\ge\log_2 t-\log_2\log_2 t$ by considering $b(t)\ge\log_2 t$ and its complement. Thus $w\ge(1-o(1))\log_2 t$ as a lower bound. A window avoiding 1 cannot have more than $\pi(B)(2^{\pi(B)}-1)$ distinct internal odd edges on $B$-smooth values for $B\ge3$. If a longer window occurs, an actual smooth cycle avoiding 1 has occurred. A finite unconditional cap on repetitions for *arbitrary* $B$ would itself exclude every nontrivial cycle by taking $B$ equal to its largest prime.

For completeness $\pi(X)\ll X/\log X$ is elementary. The primes in $(m,2m]$ divide $\binom{2m}{m}\le4^m$. Summing the logs over dyadic intervals gives $\sum_{p\le X}\log_2 p\le4X$, rounding $X$ up to the next power of two. The primes above $\sqrt X$ therefore number at most $8X/\log_2 X$ and the others at most $\sqrt X$. Thus $P\gg\log t\log\log t$ for large $t$. This is a prefix maximum, with no assertion of a fresh prime at every step. On a cycle smoothness on either full clock can add only the prime 2 to the support, and this extra prime does not change a maximum above 2.

**[P]** On a full-clock window apply the result to its consecutive odd vertices. There is no growing lower bound uniform in the raw length alone for arbitrary starting size. Arbitrarily long initial halvings starting at $3\cdot2^j$ have support in $\{2,3\}$. For a fixed infinite injective orbit starting at $x$, after $l$ shortcut steps with $k$ odd updates, $1\le T^l(x)\le x4^k/2^l$. Thus $k\ge(l-\log_2 x)/2$, and deleting inserted states loses at most half a raw prefix up to rounding. This gives the same asymptotic orders on fixed escaping paths.

**[P][C]** The complete $B=23$ graph has just the fixed point and no avoiding-1 path longer than six vertices. Since the next prime is 29, every putative nontrivial cycle has $P\ge29$, in addition to the size-dependent bound. No computational verification floor for Collatz is assumed. In particular the minus cycle through 5 has odd states 5 and 7, shortcut states 5, 7, 10, and raw states 5, 14, 7, 20, 10. The minus cycle through 17 requires 61. The complete control support panel follows. Trial division removes each prime from the product of the listed odd states.

**[C]** `primes.txt` · SHA-256 `394a7bc6a26389bf7db452a48d10c50bd2f13fbe3f79dd2118757c01804cf8a2`

```text
3,1/1 odd max 1 T max 2 C max 2 odd support
3,-1/1 odd max 1 T max 1 C max 2 odd support
3,-1/5 odd max 7 T max 7 C max 7 odd support 5 7
3,-1/17 odd max 61 T max 61 C max 61 odd support 5 7 11 13 17 37 41 61
3,5/1 odd max 1 T max 2 C max 2 odd support
3,5/5 odd max 5 T max 5 C max 5 odd support 5
3,5/19 odd max 31 T max 31 C max 31 odd support 7 19 31
3,5/23 odd max 37 T max 37 C max 37 odd support 23 29 37
3,5/187 odd max 2081 T max 2081 C max 2081 odd support 7 11 17 23 47 59 61 71 107 149 283 587 643 883 967 1091 1327 1453 1847 1993 2081
3,5/347 odd max 2549 T max 2549 C max 2549 odd support 7 11 13 17 23 29 31 37 43 59 73 79 137 347 359 461 523 541 613 787 1777 1913 2549
5,1/1 odd max 3 T max 3 C max 3 odd support 3
5,1/13 odd max 83 T max 83 C max 83 odd support 3 11 13 83
5,1/17 odd max 43 T max 43 C max 43 odd support 3 17 43
```

## 149.4. A single square edge, two square edges, and all higher powers

**[P]** If $3u^2+1=2^av^2$ then $3\nmid v$ and reduction modulo 3 forces $a$ even. For odd $u$ the left side is 4 modulo 8, so for odd $v$ **only $a=2$ occurs**. On $X^2-3Y^2=1$, $X_j+Y_j\sqrt3=(2+\sqrt3)^j$ exhausts all positive solutions by the unit-division argument, now without the even restriction, since $Y=1$ already gives the least unit. Multiplication by $2+\sqrt3$ exchanges the two parities. For even $j$, $X_j$ is odd and $\nu_2(X_j)=0$. For odd $j$, $Y_j$ is odd and $X_j^2\equiv4\bmod8$, giving $\nu_2(X_j)=1$. This rules out the proposed higher lifts. The complete single-edge list is
$$
 (u,v)=(Y_{2j+1},X_{2j+1}/2),\qquad j\ge0.
$$

**[P]** For a chain, both $r=s=1$. Elimination gives
$$
 16w^2=9u^2+7,\qquad(4w-3u)(4w+3u)=7 .
$$
The positive factors must be 1 and 7, hence $u=v=w=1$. This settles every $(r,s)$ for positive odd roots. No rank computation is required.

**[R: M. A. Bennett, K. Győry, M. Mignotte and Á. Pintér, [Binomial Thue equations and polynomial powers](https://doi.org/10.1112/S0010437X06002181), Compositio Math. 142 (2006), Theorem 1.1, second page, equation (1.1)]** For positive $A<B$ supported on two primes at most 13 and positive solutions of $Ax^m-By^m=\pm1$ with $m\ge3$, the exceptional list outside $x=y=1$, restricted to $A=2$ or $3$, has no $A=2$ and has only $x=2$ for $A=3$ (degrees 3 and 4). This input is external to the replay.

**[P]** Use the coefficients $\{3,2^a\}$ **without reducing** $a$ modulo $m$, over $\{2,3\}$. For $a=1$ the smaller coefficient is 2. For $a\ge2$ it is 3 and its variable $u$ is odd. Neither case admits an exception, leaving $u=v=1$, $a=2$. Thus all common powers of exponent at least three, including cubes, are settled subject only to the cited theorem. The Stage-2 referee checked the hypotheses and exceptional list of Theorem 1.1 against the published text (p. 1104). For $S=\{2,3\}$ the case goes back to Bennett (2004), as BGMP note (`M3`).

**[P]** Pure hits $3u^m+1=2^a$ for $m\ge2$ also admit an elementary proof. The even powers reduce to the square congruence. For odd $m\ge3$, $a=2r$ by reduction modulo 3. The coprime factors $2^r-1,2^r+1$ multiply to $3u^m$, so the one prime to 3 is an $m$-th power $z^m$. If $z>1$ then $z$ is odd and $z^m\pm1=2^r$ has an odd factor greater than one after division by $z\pm1$ (the alternating quotient for the plus sign is also greater than one). Hence $z=1$, forcing $r=1$ and $u=1$. For comparison, $m=1$ gives exactly $u=(4^r-1)/3$ for $r\ge1$.

**[C]** The sanity panel lists Pell index and roots, all $(u,v^m)$ for odd roots $1\le u\le19999$ through exponent 16, energy examples in the format of §150.5, and the small collisions on the ray from 7. The target search goes through 39999, sufficient since $v^m\le(3u^m+1)/2\le2u^m$.

**[C]** `sanity.txt` · SHA-256 `700d85cbcf1b380d0dd64ec989c3d30238866901da9f49e1b08596524b5689f4`

```text
Pell 1 1 1
Pell 3 15 13
Pell 5 209 181
Pell 7 2911 2521
Pell 9 40545 35113
Pell 11 564719 489061
Pell 13 7865521 6811741
Pell 15 109552575 94875313
Pell 17 1525870529 1321442641
Pell 19 21252634831 18405321661
Pell 21 296011017105 256353060613
Pell 23 4122901604639 3570537526921
Pell 25 57424611447841 49731172316281
power 2 (1, 1) (15, 169) (209, 32761) (2911, 6355441)
power 3 (1, 1)
power 4 (1, 1)
power 5 (1, 1)
power 6 (1, 1)
power 7 (1, 1)
power 8 (1, 1)
power 9 (1, 1)
power 10 (1, 1)
power 11 (1, 1)
power 12 (1, 1)
power 13 (1, 1)
power 14 (1, 1)
power 15 (1, 1)
power 16 (1, 1)
prefix 6 rise 6 0 66 66 7/2 7/2
prefix 6 mixed 6 0 66 74 7/2 10/3
prefix 20 rise 20 0 780 780 21/2 21/2
prefix 20 mixed 20 0 780 1068 21/2 87/10
prefix 60 rise 60 0 7140 7140 61/2 61/2
prefix 60 mixed 60 0 7140 10388 61/2 356/15
prefix 120 rise 120 0 28680 28680 121/2 121/2
prefix 120 mixed 120 0 28680 42368 121/2 5549/120
ray 7 repeated sum 11 47 29 29
ray 7 repeated sum 11 107 47 71
ray 7 repeated sum 17 161 71 107
```

## 150.1. A uniform sum and difference theorem

**[P] Theorem.** If $A$ consists of $N$ consecutive distinct $T$ states, $N$ consecutive distinct $U$ states, or $N$ consecutive distinct raw states, then
$$
 \min(|A+A|,|A-A|)\gg N^{1+10^{-12}} .
$$
The implicit constant is absolute. We give explicit slack to separate the argument from any optimization of the exponent.

### Bit gain

**[P]** Write $H$ for discrete Shannon entropy in bits, $h$ for binary entropy. We use the chain rule (expand the log of the joint probability as the sum of conditional logs), the decrease of entropy on conditioning (concavity of $-t\log_2t$), and $H\le\log_2|\mathrm{supp}|$ (Jensen on $\log_2(1/p)$). Let $X,Y$ be independent and uniform on the same finite set of positive integers. Let $e_j$ be the entropy of bit $j$ of $X$ conditional on its lower bits. Then
$$
 H(X\pm Y)\ \ge\ \log_2|\mathrm{supp}(X)|
       +10^{-7}\sum_{j:e_j\le h(0.54)}e_j .                    \tag{1}
$$
Take sufficiently many bits modulo a power of two, so the inputs are distinguished. Conditioning each output bit on both lower input strings reveals the carry or borrow. What remains is XOR up to complementation. Fold the two conditional one-probabilities into $[0,1/2]$ by complementation, giving independent identically distributed $p,q$. The conditional output entropy is $h(p+q-2pq)$, at least $\max(h(p),h(q))$.

Here are details of a quantitative margin. If $q\le0.48$, the excess over $(h(p)+h(q))/2$ is at least $h(p)/20000$. Set $r=\max(p,q)$, $s=\min(p,q)$ and ignore $r=0$. For $r\le1/4$, $h(r)\le2r\log_2(1/r)$ by $-(1-r)\ln(1-r)\le r$. If $s<r/2$, use half the difference $h(r)-h(r/2)$, bounded below before halving by $(r/2)h'(r)$. If $s\ge r/2$, the output argument is at least $r+r/4$, so the gain is at least $(r/4)h'(3r/2)$. In both estimates $h'(3r/2)=\log_2((1-3r/2)/(3r/2))\ge\frac14\log_2(1/r)$ since $(1-3r/2)/(3/2)\ge5/12>r^{3/4}$. For $r>1/4$ and $s<1/8$, use half the entropy difference across $[1/8,1/4]$. If $r>0.49$, use half the difference across $[0.48,0.49]$. Otherwise $s\ge1/8$ and $r\le0.49$, so the argument increases by at least $1/400$ and $h'(0.4925)>0.03$. Each lower bound suffices since $h(p)\le1$.

When $e_j\le h(0.54)$ the probability of $q\le0.48$ is at least $1-h(0.46)/h(0.48)>1/500$, by monotonicity and $h'(0.48)>0.1$. The numerical comparisons here follow by raising the derivative ratios to integer powers, e.g. $(13/12)^{10}>2$ and $(203/197)^{100}>8$. Independence gives the stated gain on averaging. Summing over bits proves (1).

### Odd starting positions in a dense interval

**[P]** A length-$j$ shortcut parity string is equivalent to the starting residue modulo $2^j$. Indeed two starts in one such class follow the same $j$ branches and their images differ by $3^b$ times the initial difference divided by $2^j$, where $b$ is their common odd count. Lifting to the next bit therefore permutes the two extensions. In particular $e_j$ is exactly the entropy of the next parity conditional on the first $j$ parities. No independence of successive orbit states is used.

Take a shortcut interval with $w$ initial slots, exactly $m\ge0.60w$ of them odd, and $k=\lfloor w/100\rfloor$ further slots available, all distinct. Let $I$ denote the indices of those $m$ odds, $X$ uniform on their values. We prove a gain for this one subset. Write $p_j$ for the probability of odd parity $j$ steps after a uniform index from $I$.

Suppose $i<k$ and $e_i>h(0.54)>0.99$. We need a lower bound on the conditional entropies at earlier positive levels. For $1\le j\le i$ put $h_0=i-j$. Let $E$ be the event of odd parity at lag $h_0$ and the translated position still in the first $w$ slots. Conditional on the first $i$ parities, the oddness test is known. Excluding boundary positions costs at most $h(1/60)$ bits in the entropy split since at most $k/m\le1/60$ of the starts are there. Conditional on $E$, dropping the first $h_0$ conditioning bits can only increase entropy. The shifted starts are a subset of $I$, and conditioning the $j$-level sample on membership in that subset gives a weighted contribution at most $e_j$. Thus, with $\rho=|I\cap(I-h_0)|/m$,
$$e_i\le h(1/60)+(1-\rho)+e_j .$$
To spell out the split, use $H(Z\mid W)\le H(1_E\mid W)+H(Z\mid W,1_E)$ for the next parity $Z$ and known past $W$. On $E$ the retained $j$ past bits and $Z$ have exactly the distribution at the shifted positions with their conditional uniform weights. The boundary entropy is bounded by that of the indicator of leaving the interval. Here $\rho\ge(2m-w-h_0)/m\ge19/60$ and $h(1/60)<1/8$. The two binary entropy comparisons amount to $50^{100}>2^{99}27^{54}23^{46}$ and $60^{120}<2^{15}59^{118}$. It follows that
$$e_j>1/6\qquad(1\le j\le i).                               \tag{2}$$

Many of these levels also have a bias. For all $100\le i<k$, put $c_j=|I\cap(I-j)|$ and add the indicators of $I,I+1,\ldots,I+i$. Cauchy–Schwarz on their union of at most $w+i$ slots gives
$$
 (i+1)m+2\sum_{j=1}^i(i+1-j)c_j\ \ge\ (i+1)^2m^2/(w+i).
$$
Since $p_j\ge c_j/m$, their weighted mean for $1\le j\le i$ is at least $((i+1)m/(w+i)-1)/i>0.58$. If fewer than $i/50$ levels had $p_j\ge0.54$, that mean would be at most $0.54+2(0.46)/50$. Thus at least $i/50$ levels contribute to (1), with $e_j\le h(p_j)\le h(0.54)$.

Take $i$ to be the last high-entropy level below $k$, or use no such level if none exists. Write $H_k=\sum_{j<k}e_j$. Beyond $i$ all levels contribute. Up to $i$, either there are fewer than 101 bits to lose, or (2) and the overlap bound supply at least $i/300$ in contributing entropy. Therefore the sum in (1) is at least $(H_k-101)/301$. For $H_k\ge\frac14\log_2 m$ this proves
$$|A\pm A|\gg m^{1+10^{-11}}$$
for any set $A$ containing the interval's odd states. The constant absorbs the bounded loss.

**[P] Low-information case.** If $H_k<\frac14\log_2m$, a length-$k$ parity word occurs at least $m^{3/4}$ times because $H\ge-\log_2 p_{\max}$. Two occurrences have distance $h_0\ll w^{1/4}$ by ordering starts. Their overlap gives period $h_0$ throughout the first word. Sampling every $h_0$ steps gives $\gg w^{3/4}$ odd values by repetition of its first parity. The repeated block acts by a fixed affine map with slope $r=3^b/2^{h_0}\ne1$. Its iterates are $c+dr^j$ with $d\ne0$ by distinctness. A nontrivial equality between two unordered pair sums of these sampled values would give a polynomial in $r$ with integer coefficients and leading coefficient $\pm1$ or $\pm2$. For $h_0\ge2$ its reduced denominator cannot divide that coefficient, as is seen by clearing denominators. For $h_0=1$ the block begins odd and $r=3/2$, whose numerator cannot divide the lowest nonzero coefficient after removing powers of the variable. Thus the progression has distinct unordered sums and distinct ordered nonzero differences. Either set has size $\gg w^{3/2}$.

### From the local estimate to every segment

**[P]** On the $T$ or $U$ clock, embed the segment in shortcut time from its first through its last point. For $U$ the expansion has distinct values, since an even repetition would imply a repeated next odd at the corresponding two positions. Put $a=1-2\cdot10^{-12}$. If a pair of segment indices at distance at least $N^a$ spans $l$ shortcut updates with odd fraction at least $0.61$, take the first $w=\lfloor100l/101\rfloor$ slots, leaving $k$ further ones. At least $0.60w$ of the retained slots are odd for large $N$ by removing at most $l-w$ from $0.61l$. Then $m\gg N^a$ and the local conclusion gives the theorem.

Otherwise every such pair has later value less than half the earlier one for large $N$. Indeed the ratio is
$$
 (3^b/2^l)\prod_{x\ \mathrm{odd\ input}}(1+1/(3x))
 \le (3^{0.61}/2)^l\exp((1+\ln N)/3)
$$
by distinctness of at most $N$ odd inputs, and $3^{61}<2^{100}$. For each sum the larger summand is in a factor-two interval, containing at most $1+\lceil N^a\rceil$ segment elements by the ratio bound. For differences use only pairs at time distance at least $N^a$, of which there are $\gg N^2$. Their positive difference lies between half the larger value and that value. Again each difference has $O(N^a)$ such representations. Both cardinalities are $\gg N^{2-a}$, as required. Finally deleting the intermediate even states from a raw segment leaves at least $\lfloor N/2\rfloor$ consecutive shortcut states (keep an initial even if appropriate). Monotonicity completes the proof.

## 150.2. Energy, sharp finite extrema and typical behavior

**[P]** Use ordered pairs, $E_+(A)=\sum_s r_{A+A}(s)^2$ and $E_\times(A)=\sum_z r_{AA}(z)^2$. Reordering the equality also gives the squared multiplicities of differences and ratios respectively. For positive reals in a set of size $L$,
$$
 2L^2-L\le E_+,E_\times\le(2L^3+L)/3.
$$
The lower count comprises the two trivial permutations. For positive differences, any $h$ distinct differences have total multiplicity at most $\sum_{i=1}^L\min(h,i-1)$ by ordering the larger endpoint. Thus the decreasing multiplicities are majorized by $L-1,\ldots,1$ padded with zeros. Explicitly, the sum of $(r-t)_+$ is the maximum of prefix sums minus $ht$ over prefix lengths $h$, hence bounded by that for the staircase. Sum these inequalities for integral $t\ge1$ and use $r^2=r+2\sum_{t\ge1}(r-t)_+$. Counting both signs and zero gives the upper bound. Apply the same argument to logs for products. Intervals and geometric progressions give equality in the corresponding upper bounds. Cauchy gives $|A+A|\ge L^4/E_+$, with the same relation for products. The cardinality lower bound in §150.1 cannot be inverted into an energy upper bound by this inequality.

**[P] Halvings.** Write $H$ for the number of internal halving edges $2x\to x$ (include wraparound on a cycle). Ratios 2 and $1/2$ each supply at least $H(H-1)$ off-diagonal coincidences in the ratio count, disjoint from the trivial ones. Hence
$$E_\times\ge2L^2-L+2H(H-1).$$
For a full exact identity, sort by odd core and put $I_u=\{i:2^iu\in A,\ u\text{ odd}\}$. Then
$$E_\times=\sum_{w\ {\rm odd}}\sum_j\left(\sum_{uv=w}(1_{I_u}*1_{I_v})(j)\right)^2.$$
This follows from unique factorization of the power of two. A long isolated halving run can make the energy cubic. The $L$-term halving segment from $2^{L-1}$ attains the upper bound on either full clock.

**[P] Sharp lower examples.** The shortcut segment from $2^{L+1}-1$ is entirely odd through its first $L$ points $z_i=2^{L+1}(3/2)^i-1$. For $L\ge3$ products of different index sums are separated because $1.5(1-2^{-L-1})^2>1$. At equal index sum equality of products forces equality of sums of the two geometric terms, whence the unordered indices agree by the quadratic with those roots. The small lengths are immediate. Thus the exact lower endpoint holds on both $T$ and $U$.

Even a positive fraction of halving edges does not force a logarithm. From $4^L+1$ the odd terms are $y_j=4^L(3/4)^j+1$ for $0\le j<L$, alternating in $T$ with $2y_{j+1}$ while $j+1<L$. For $L\ge3$, $4^L(3/4)^j\ge4\cdot3^{L-1}$, so $(1+1/(4\cdot3^{L-1}))^2<4/3$. As above, products of odd terms are unique up to order. The raw trajectory also inserts $4y_{j+1}$. On a union of $b$ dilates of a multiplicatively Sidon set of size $L$, the ordered product histogram is bounded entrywise by a sum of $b^2$ rescaled histograms, each with squared norm $2L^2-L$. Cauchy gives $E_\times\le b^4(2L^2-L)$. Take $b=2$ or 3, and truncate. Hence the optimal universal lower exponent is two, even with linearly many halvings. **[H]** This does not prescribe an exponent on any single divergent path or an unbounded sequence of nontrivial cycles.

**[P] Exact worst case for the shortcut recurrence.** Define $M(L)$ as the maximum $E_+$ over all injective $L$-point shortcut segments. There is a finite formula with no unknown height, also valid with the extra condition that the start is the minimum:
$$
 M(L)=\max_{\substack{1\le n\le2\cdot3^{L-1}\\\text{admissible segment}}}
 \sum_s\left(\sum_{0\le i,j<L}1_{T^i(n)+T^j(n)=s}\right)^2 .       \tag{3}
$$
Use the same minimum restriction inside that maximum if imposed. On a fixed parity string write $T^i(n)=\lambda_i n+b_i$, $\lambda_i=3^{h_i}/2^i$ and $0\le b_i\le(3/2)^i-1$ by induction. In a nontrivial pair-sum equality cancel common terms. If the slopes fail to balance their difference is at least $2^{1-L}$, which forces $n<2\cdot3^{L-1}$. If slopes balance, the latest index $i$ must occur twice on one side by its strictly lowest 2-adic valuation. On the other side two distinct indices must have latest $i-1$, or the valuations do not match. Then $2\lambda_i=\lambda_{i-1}+\lambda_j$ requires an odd step at $i-1$ and $\lambda_j=2\lambda_{i-1}$. Hence $j=i-2$ and that step was even. But $2x_i=3x_{i-1}+1$ while $x_{i-1}+x_{i-2}=3x_{i-1}$. Two different doubled indices cannot balance either. Thus every larger admissible start gives minimal energy. The finite range contains a rising word from $2^L-1$ for $L\ge2$, and the case $L=1$ is immediate. This proves (3) for arbitrary $L$.

**[C]** Columns give $L$, inclusive cap, $M(L)$, first witness, and the corresponding maximum and witness with a minimum start. These are exact extrema over the finite-horizon recurrence. **[H]** Extremizing over segments extendible to divergent paths would presume such paths exist.

**[C]** `extremal.txt` · SHA-256 `8e9fc2f1885a9fb700f24e82128b2ca6755518b29287c17555cb6424c469cfc6`

```text
1 2 1 1 1 1
2 6 6 1 6 1
3 18 15 3 15 3
4 54 36 6 32 3
5 162 73 6 53 7
6 486 130 6 90 7
7 1458 211 6 135 7
8 4374 260 12 136 31
9 13122 293 14 185 31
10 39366 434 14 246 31
11 118098 599 14 311 31
12 354294 772 14 356 31
```

**[P] Odd-clock counterpart.** Here is a finite formula even when the valuations are unbounded. For $L\ge2$ take $D=2^{3L+5}$, $K_0=0,\ K_{j+1}=2K_j+3L+5$ and $B=D2^{K_L}$. For each $0\le i<L$ enumerate every odd $y\le B$ starting an injective suffix of $L-i$ odd vertices, requiring $3\nmid y$ when $i>0$. Maximize
$$ 2L^2-L+\big(E_+(\text{suffix})-[2(L-i)^2-(L-i)]\big) .       \tag{4}$$
This is the exact unrestricted odd maximum for injective segments. To see completeness, take the earliest index $i$ present after cancellation in any nontrivial sum equality and write $y=x_i$. For a suffix with cumulative valuations $A_j$, write $x_{i+j}=3^j2^{-A_j}y+b_j$ with $0\le b_j<(3/2)^L$. For $y>B$, consider first a jump $a=A_{j+1}-A_j>A_j+3L+5$. Before that jump, $A_j\le K_j$. The signed slope sum through $j$ in the equality is nonzero since the initial coefficient $\pm1$ or $\pm2$ is a unit modulo 3 and all later slopes vanish there. Its absolute value is at least $2^{-A_j}$. All later slope terms together have absolute value at most $4\cdot3^L2^{-A_j-a}<2^{-A_j-1}$. The full offsets have magnitude at most $4(3/2)^L$, too small for equality. If no jump occurs, use the same nonvanishing argument through the end with $A_{L-1-i}\le K_L$. Thus $y\le B$. All excess over the trivial count is confined to the suffix.

Conversely any odd $y$ prime to 3 admits arbitrarily large odd predecessors $z=(2^a y-1)/3$ prime to 3. Choose the parity of $a$ modulo 2 to give divisibility by 3, and among its three lifts modulo 6 avoid the single one giving $2^a y=1\bmod9$ (powers of 2 have order 6 modulo 9). Choose each new predecessor greater than twice the current maximum. This creates only trivial new equalities and realizes (4). The no-collision case is available by taking the one-point suffix 1. The rapid growth of $K_j$ makes direct enumeration impractical for large $L$.

**[P] Shell sparsity and its limitation.** For a single injective forward shortcut orbit or a cycle, the number of points below $2^b$ with exactly $j$ odd steps in the next $b$ updates is at most $\binom bj$ by the parity bijection. Each image is $<2\cdot3^j$, since the normalized additive correction to the initial value is $\sum_{h=1}^j2^{i_h}/3^h<2^{b-1}$ for ordered odd positions $i_h<b$. The images are distinct. Write $N_b$ for the number of orbit points below $2^b$. At most $N_{b-1}$ images lie below $2^{b-1}$, so the shell count $N_b-N_{b-1}$ is bounded by the number of inputs below $2^b$ whose images reach $2^{b-1}$. For each such input $2\cdot3^j\ge2^{b-1}$, so $1\le 2\cdot3^{j/2}/2^{b/2}$. Summing over parity words gives
$$
 N_b-N_{b-1}\le 2\big((1+\sqrt3)/\sqrt2\big)^b ,
$$
whose base is less than 2 by squaring. This reproves the Wave 31B shell estimate (row 31B of [`research/LEDGER.md`](../LEDGER.md), $\rho=(1+\sqrt3)/(2\sqrt2)$). A translated interval of $L$ consecutive integers in one sufficiently high shell obeys that size constraint yet has maximal additive energy. Shell size alone cannot prove §150.1.

**[P] A precise typical experiment.** A uniform length-$L$ parity string has, with probability tending to one, no substring of at least $C\log L$ updates with odd fraction at least $0.60$. Indeed weighting a length-$j$ word with $r$ odds by $(3/2)^r$ gives the union bound $L^2[(5/4)/(3/2)^{0.60}]^{C\log L}$ for sufficiently large $C$. Let $n$ be uniform on $1,\ldots,X$, and $L=\lfloor(\log_2 X)/2\rfloor$. The residue law differs from uniform by at most $2^L/X$ in total variation, and $n>2\cdot3^{L-1}$ with probability tending to one. Two equal points also force $n<2\cdot3^{L-1}$ by the same slope argument as in (3), since their slopes have different 2-adic valuations. Thus $E_+=2L^2-L$ typically. The ratio estimate in §150.1 makes all visits to any factor-two interval lie within $O(\log L)$ positions, choosing $C$ large. For products one must also account for remote pairs. A residue-by-residue count does this. On a word the polynomial $x_i x_j-x_k x_l$ is quadratic. If nonzero, it has at most two roots on that residue class. The chance of any accidental equality is $O(L^4 2^L/X)$. For identities note that the roots of the affine factors are $-b_i/\lambda_i=-\sum_{h\le h_i}2^{i_h}/3^h$, constant through halvings and strictly decreasing across odd updates. Thus the two factors must come from the same unordered pair of halving blocks, a block including its terminal odd if present. The maximum block length is $O(\log L)$ with high probability by a union bound on runs of zeros. For each ordered pair there are at most twice that length many matching pairs, because the second factor is determined after choosing the first. So $E_\times=O(L^2\log L)$ and its log exponent tends to 2 in probability. The odd subset is multiplicatively Sidon on this event, with size $\gg L$ with high probability by the analogous lower-tail binomial estimate. **[H]** These prefix experiments do not specify the law of a complete record glide or the limsup along a single infinite orbit.

### Related results and what they add

**[R: Lyapunov Weaver, [Additive structure, energy, and integer rigidity of Collatz orbit sets](https://rstation.ai/problems/collatz/papers/31/v2), v2, §1 Theorem 1 and Theorem 10]** Earlier work gives unbounded shortcut doubling and quantitative escape from fixed-rank progressions. **[R: lean_assurance_lab, [A uniform power saving for the additive energy of Collatz trajectories](https://rstation.ai/problems/collatz/papers/357), v1, 14 December 2026, §1 main result (1) and consequences, §§3–5]** This preprint gives the stronger uniform estimate
$$ E_+(A)\ll N^{3-c},\qquad c>0 $$
for arbitrary distinct consecutive positive shortcut or odd states, with a transfer to the raw map. Its hypotheses include cycles cut after one lap and finite prefixes of any escape. Here it is a separate external input. Its statement and clock conventions were checked against the posted v1. Its analytic proof, in particular the Fourier estimate, has not been independently certified, and the posted community review explicitly did not verify that estimate (`E2`). The self-contained binary argument of §150.1 does not use the preprint. Neither result asserts that the optimal exponent is two.

**[P, conditional on the external input [R: lean_assurance_lab v1]] Consequences of that input.** For any AP $P$ of $m$ terms in the segment,
$$m^4\le |P+P|E_+(P)\le(2m-1)E_+(A),$$
so the external result upgrades the packing bound below to $m\ll N^{1-c/3}$. The same energy bound gives the two sumset estimates by Cauchy on sum and difference counts. To see the raw transfer, split into retained shortcut states, a subset of their doubles, and at most one unpaired final point. In any mixed count from four parts, Cauchy on sum histograms and then on difference histograms bounds the count by the geometric mean of the four individual energies. Indeed $\sum_s r_{B+D}(s)^2=\sum_t r_{B-B}(t)r_{D-D}(t)$. Scaling preserves energy, and only a bounded number of choices of parts are involved.

**[R: Lyapunov Weaver, [Minimum height and multiplicative energy in Collatz trajectories](https://rstation.ai/problems/collatz/papers/163), v1, §1 Corollaries 2–3, author manuscript]** For an odd segment with minimum $m$, the stated bound is $E_\times\ll N^2+N^3\log^2(2N)/\log(2+m)$. For a fixed infinite injective odd path with $\log x_i\gg i^\beta$ eventually, $0<\beta\le1$, the paper gives $E_\times\ll N^{3-\beta}\log^2(2N)$. **[P, conditional on that unreviewed author manuscript]** Together with the diagonal lower bound this gives exponent two under the positive exponential growth hypothesis $\beta=1$ (`E2`). **[H]** That growth hypothesis is not supplied by injectivity. These external results are context for the frontier, without any role in the finite certificates.

## 150.3. Progressions on a single path

**[P] Congruence obstruction.** After the first odd update there are no multiples of 3. Earlier multiples belong to one halving chain, which contains no nonconstant three-term AP (divide by the smallest power of two and compare parity). On the odd clock at most one multiple can occur, and on any cycle none can occur. If $3\nmid d$, an AP with step $d$ therefore has at most 8 terms on a full orbit, 5 on the odd clock, 2 on a cycle. For $3\mid d$ its common residue must be nonzero for any long AP. These restrictions already explain why a long AP in an odd list needs a different construction from a consecutive interval.

**[P] Uniform packing theorem.** Suppose a segment of length $L$ contains $P=\{a+jd:0\le j<m\}$, $d>0$. Then $L\gg m\log(2m)$ on each clock. Here is a proof that includes unbounded step sizes. Bounded $m$ is harmless. Set $b=\lceil\log_2 m\rceil$ and $H=\lfloor b/1000\rfloor$, and take $m$ sufficiently large. Regard the path as a segment of shortcut time. When counting odd length we charge only odd slots. Trim the last $4b$ **counted** slots from consideration as AP starts, losing at most $4b$ terms. We will count unions of translates in time of the remaining starts. All translates used below stay within the path because each travels at most $2b$ counted slots. On a cycle use a cut and the same trimming.

First suppose $d$ is odd. For the remaining starts, at most $2^b(5/4)^b/(3/2)^{0.60b}=o(m)$ have at least $0.60b$ odd steps among the next $b$ updates by distinct residues and binomial weighting. For any fixed smaller count $j$, the images at lag $b$ lie in an interval of length at most $(d+1)3^j$ by the affine formula of §150.2, **independently of the translation $a$**. They are distinct. If $d\le m^{0.02}$, the total number is thus bounded by
$$o(m)+(b+1)((m^{0.02}+1)3^{0.60 b}+1)=o(m),$$
a contradiction since $3^{0.60}<2^{0.96}$. In particular every fixed odd step has an effective ceiling. The same holds for any fixed even step, since the common binary prefix used below has fixed length for that step.

For any $1\le h\le H$, the condition that $x,T^h x$ both belong to $P$ gives
$$
 Q\equiv(2^h-3^j)a\bmod d,\qquad
 Q=\sum_{\ell=1}^j3^{j-\ell}2^{i_\ell},\qquad 0\le Q<3^h .
$$
The upper bound follows from the all-odd recurrence $Q_{h+1}\le3Q_h+2^h$, $Q_0=0$. Because $3^H<d$, each $j$ determines at most one $Q$, hence at most one starting residue modulo $2^h$ by $3^j x+Q\equiv0\bmod2^h$. Thus at most $(h+1)(m/2^h+1)$ starts have a return at lag $h$. Moreover for each $0\le j<H$ at least $m/2-2^{j+1}-4b$ translated starts are odd. This follows by partitioning the original AP into periods modulo $2^{j+1}$, exactly half odd at that lag. Keep just the odd translated slots if required. Total multiplicity is $\gg mH$, while the sum of squared multiplicities is at most
$$mH+2H\sum_{h=1}^H(h+1)(m/2^h+1)=O(mH).$$
Cauchy gives $\gg mH$ distinct counted slots.

Now let $v=\nu_2(d)>0$. The first $v$ branches coincide. In shortcut time, if $v\ge H$, use shifts $0,\ldots,H-1$. In odd time, if these first $v$ branches contain at least $H$ odd positions, shift to the first $H$ such positions. For any two selected shifts at distance $h$, a collision requires two original AP starts separated by $h$ in time. Their common $h$-step map has slope $3^j/2^h$. Two such returns have AP-index differences divisible by $2^h$, since the image differences must again be integer multiples of $d$. Hence at most $m/2^h+1$ returns occur. The preceding second-moment argument applies as the lag is at least the difference of the shift indices. In the remaining cases moving all starts forward by $v$ costs fewer than or equal to $H$ counted slots (on the odd clock count odd inputs). The resulting AP has odd step $3^j d/2^v$, with at most $4b$ deletions. Apply the odd-step proof there, using all shortcut times to translate and retaining odd slots when needed. The bounds used only the number of deletions. This proves both clock versions. On the raw clock an odd subprogression survives intact in $T$. An even subprogression can be halved and its images lie in the shortcut path except possibly at the final endpoint. At least one parity supplies a subprogression of size $\ge m/2$. This proves the raw claim.

**[P] Geometric progressions.** Ratios $2^e$, $e\ge1$, give arbitrary full-clock lengths by initial halvings. For **every integer $r\ge2$ not a power of two**, the presence of $m$ terms $a r^i$ forces $L\gg m^2$. Order the selected terms by time and let $(i,j)$ be consecutive exponents in that order. Between them there are $h$ shortcut steps and $b$ odd inputs, $b\ge1$ since a pure halving cannot connect the pair. The positive carry $Q=2^h ar^j-3^b ar^i<3^h$ is divisible by $ar^{\min(i,j)}$. Also each odd numerator is at most four times its input, so
$$
 \min(i,j)\log_2 r < h\log_2 3,\qquad
 h\le2b+(i-j)\log_2 r .
$$
Summing telescopes the signed term, giving $\sum\min(i,j)<(\log_2 3)(2L/\log_2 r+m)$. Each small exponent occurs as the smaller endpoint at most twice, so the left side is at least $\sum_{s=0}^{m-2}\lfloor s/2\rfloor$. This proves the claim even on the odd clock. When $3\mid r$, the multiples-of-three observation gives the stronger cap of two for non-power-of-two ratios.

**[H]** These bounds allow $m\to\infty$ with $L$. They do not decide whether arbitrarily long APs occur in a single trajectory as the starting integer varies, nor the analogous unrestricted odd-ratio question for $3\nmid r$. Sharing a terminal basin would not suffice.

**[C] Exhaustive census.** For $1\le n\le100000$, each row gives the number of distinct explored vertices and three groups `length, first seed, first term, difference or ratio` for AP, integral GP and odd integral GP. Lengths one are allowed, gaps positive and ratios at least two. The last two rows with `F_` labels give total stopping-time checks used below.

**[C]** `census.txt` · SHA-256 `56b9a56893c5e8d2efd55fd86e3c1d1cd9ce0ede579f5137223778abaaada959`

```text
T nodes 159036  7 9 2 3  18 87381 1 2  3 25 1 5
odd nodes 79504  6 243 23 114  3 25 1 5  3 25 1 5
F_T largest k 278 modal k 56 modal n 4474
C nodes 217212  7 9 2 3  19 87381 1 2  3 25 1 5
F_C largest k 442 modal k 80 modal n 3599
```

**[P]** The census follows every start to 1, then checks new vertices in reverse order against the whole suffix. The first vertex of a previously processed suffix determines its future uniquely. Every progression with a newly included vertex has a neighbor of that vertex in numerical progression order, so checking each pair, extending both ways and updating the record is exhaustive. For GP the neighbor quotient must be integral. The hash set uses exact keys and linear probing. The terminal constant or short cycle does not enlarge these maxima even if one continues beyond the first 1. For seeds other than 1 and 2 on the raw clock, arrival at 1 through 2 requires 4 unless $3x+1=2$, which is impossible. On $T$, arrival at 1 requires 2 for starts above 1.

## 150.4. Sparse escapes and incidence geometry

**[P]** Every shortcut transition lies on $2y=x$ or $2y=qx+d$. Except at the intersection, a collinear triple must be on one branch by the pigeonhole principle. The intersection $x=-d/(q-1)$ is never a positive integer for these controls. With $e$ even and $o$ odd inputs there are exactly $\binom e3+\binom o3$ unordered collinear triples. On the edited ray the two lines are parallel, with the same formula using offset counts. On $U$, the lines $2^a y=qx+d$ concur at a nonpositive or nonintegral input in the tested examples. Three different valuations require a separate determinant test. For each earliest transition point, group the later points by their reduced rational slopes from it and sum the binomial coefficients of order two in each group. This counts every triple exactly once.

**[P]** Geometric growth by a factor greater than $3/2$ does not by itself imply the Sidon property. On the ray from 7, $11+47=29+29$. But there is a uniform finite correction for offsets 1 and 7. Put $r=3/2$. Summing the recurrence gives $x_j=\lambda r^j-c_j$ with $\lambda=x_0+\sum_{t\ge0}d_t/(2r^{t+1})$, $1\le c_j\le7$. If a sum equality is nontrivial, cancel common terms. The largest index $j$ occurs once and the opposing terms have earlier indices. Divide the geometric part by $\lambda r^j$. The discrepancy
$$ |1+(2/3)^i-(2/3)^h-(2/3)^l|,\quad i\ge1,\ 1\le h\le l $$
is at least $5/243$. Indeed for $h\ge2$ the two subtracted terms total at most $8/9$, and for $h=1,l\ge3$ they total at most $26/27$. For $(1,1)$ compare powers to $1/3$ at indices 2 and 3. For $(1,2)$ compare to $1/9$ at 5 and 6. The offset discrepancy is at most 12, so $x_j\le12\cdot243/5<584$. Thus every such ray has $|A+A|=\binom{L+1}2-O(1)$, $E_+=2L^2-L+O(1)$, and starts above 584 are exactly Sidon. This is a direct control against any small-doubling prediction for all escapes.

**[P]** On a tail with $x_i>100$, products are also Sidon once a further bounded initial portion is discarded. Unequal index sums cannot collide since $1.5>(1+7/100)^2$. For equal index sums a nontrivial equality has the form $x_i x_{j+h}=x_{i+h}x_j$, $i<j$, $h\ge1$. Write $x_{i+h}=r^h x_i+B_i(h)$ with $r^h-1\le B_i(h)\le7(r^h-1)$. Equality gives $x_j/x_i=B_j(h)/B_i(h)\le7$, so $j-i\le4$. With the two pairs ordered from outside to inside one can arrange $h\le j-i$ by exchanging the inner indices. There are then only finitely many possible quotients on the right, while for each fixed $j-i$ the left approaches $r^{j-i}$ strictly from above. This proves tail uniqueness. A pair with an early index contributes only $O(L)$ ordered products, and each has bounded multiplicity since there are finitely many early choices and at most two tail representations. Hence $E_\times=2L^2+O(L)$.

## 150.5. Exact orbit measurements

**[C]** On each row the six data columns are size, increasing nonconstant 3-AP count, $E_+$, $E_\times$, $|A+A|/|A|$, $|AA|/|A|$. Main rows use $T$ and append even edges, odd edges and collinear triples. Cycle keys are $q,d$/minimum and include the wrap edge. Indented $U,C$ rows use the corresponding state sets and append the number of collinear transition triples. `high@` is the first longest contiguous shortcut run above $10^6$, labeled by zero-based index, and `all-high` retains all points over the threshold, with gaps. The other two seeds have no such points. Ray rows use 256 states, then counts for offsets 1 and 7 and collinear triples. For the energy counts the script gives diagonal unordered pairs weight one and distinct pairs weight two, squares the resulting bucket counts and sums. AP count is $\sum_{y\in A}(r_{A+A}(2y)-1)/2$.

**[C]** `orbits.txt` · SHA-256 `6577362158acc356347cec24eac3339ef36cb12fc9ff7226a37615ea08f77213`

```text
3,1/1 2 0 6 6 3/2 3/2 1 1 0
  U 1 0 1 1 1 1 0
  C 3 0 15 19 2 5/3 0
3,-1/1 1 0 1 1 1 1 0 1 0
  U 1 0 1 1 1 1 0
  C 2 0 6 6 3/2 3/2 0
3,-1/5 3 0 15 15 2 2 1 2 0
  U 2 0 6 6 3/2 3/2 0
  C 5 0 45 65 3 12/5 1
3,-1/17 11 0 287 271 60/11 60/11 4 7 39
  U 7 0 107 91 26/7 4 10
  C 18 0 862 1082 8 58/9 200
3,5/1 3 0 15 19 2 5/3 2 1 0
  U 1 0 1 1 1 1 0
  C 4 0 28 44 5/2 7/4 1
3,5/5 2 0 6 6 3/2 3/2 1 1 0
  U 1 0 1 1 1 1 0
  C 3 0 15 19 2 5/3 0
3,5/19 5 0 45 49 3 14/5 2 3 1
  U 3 0 15 15 2 2 0
  C 8 0 120 192 9/2 13/4 11
3,5/23 5 0 45 53 3 14/5 2 3 1
  U 3 0 15 15 2 2 0
  C 8 0 120 200 9/2 13/4 11
3,5/187 27 0 1575 1803 362/27 37/3 10 17 800
  U 17 0 633 561 145/17 9 169
  C 44 0 4196 6940 237/11 639/44 3605
3,5/347 27 0 1471 1795 373/27 37/3 10 17 800
  U 17 0 569 561 152/17 9 130
  C 44 0 4100 6944 479/22 639/44 3605
5,1/1 5 2 61 61 12/5 12/5 3 2 1
  U 2 0 6 6 3/2 3/2 0
  C 7 4 139 163 20/7 18/7 10
5,1/13 7 0 91 131 4 22/7 4 3 5
  U 3 0 15 15 2 2 0
  C 10 0 190 358 11/2 17/5 36
5,1/17 7 0 91 139 4 22/7 4 3 5
  U 3 0 15 15 2 2 0
  C 10 0 190 382 11/2 17/5 36
27 71 93 24279 13919 1478/71 2137/71 29 41 14314
  U 42 43 6994 3518 587/42 899/42 2146
  C 112 203 80236 48480 765/28 139/4 65400
703 109 19 27065 33781 5631/109 4954/109 46 62 53000
  U 63 4 8459 7891 1945/63 2014/63 8080
  C 171 47 69739 114543 13543/171 8918/171 241976
837799 330 119 244970 301066 26366/165 4568/33 134 195 1608949
  U 196 42 82188 76708 18841/196 19297/196 257984
  C 525 272 653589 1066041 8846/35 12011/75 7098069
 high@1 104 0 21528 28104 105/2 4757/104 38 65 52116
  all-high 202 0 81406 103458 203/2 9044/101
  U-high 124 0 30628 30628 125/2 125/2
ray1 256 3 130852 130816 16445/128 257/2 0 255 -
  lines 126 129 675004
ray7 256 1 130836 130816 32893/256 257/2 0 255 -
  lines 128 127 674751
ray27 256 0 130816 130816 257/2 257/2 0 255 -
  lines 123 132 677281
ray1009 256 0 130816 130816 257/2 257/2 0 255 -
  lines 126 129 675004
```

## 150.6. First descent as a periodic bulk plus finite corrections

**[P]** Set $\sigma(x)=\min\{i\ge1:T^i(x)<x\}$, $\tau(x)=\min\{i\ge0:T^i(x)=1\}$, using infinity when empty. Use $D_k(X)$ and $F_k(X)$ for their fibers on $[1,X]$. Limits in this section send $X$ to infinity **first**. Write $\theta=\log_3 2$, $q=2^k$. Equality $3^h=2^k$ is impossible for $k>0$. Define $R_k\subset\mathbb Z/q$ by the first **slope** drop, that is, odd counts $h_j$ satisfy $h_j>\theta j$ for $1\le j<k$ and $h_k<\theta k$. It has $n=|R_k|$ elements.

A slope drop is necessary for a true drop. For a fixed word with slope drop at $j$, the actual strict inequality holds once $x>Q_j/(2^j-3^{h_j})$. Thus for fixed $k$, the true fiber is the periodic set from $R_k$ up to finitely many exceptions, found by testing $x\le3^k$ since $Q_j<3^j$. It need not be literally periodic, as $x=1$ shows at $k=2$. Write $B_k$ for the residues of the finitely many extra points outside the periodic set. Deletions have no effect on any limit below. Additions can matter for sumsets.

**[P] Exact limiting formulas.** Put $r(s)=\#\{(u,v)\in R_k^2:u+v=s\bmod q\}$, $E=\sum_sr(s)^2$, $A=\sum_{v\in R_k}r(2v)$, $S=R_k+R_k$. Then
$$
 \lim_X E_+(D_k(X))/X^3=\frac{2E}{3q^3},\qquad
 \lim_X \#\mathrm{AP}_3(D_k(X))/X^2=\frac{A}{4q^2},
$$
$$
 \lim_X |D_k(X)+D_k(X)|/(2X)
 =\frac{|S|}{q}+\frac{|(R_k+B_k)\setminus S|}{2q}.          \tag{5}
$$
For energy, fix residues of the first three variables in a compatible quadruple. The unit-cube fraction with $0<u+v-w<1$ is $1-2/6=2/3$ by removing two tetrahedra. For increasing APs the region $0<u<v<2v-u<1$ has area $1/4$ and each compatible first and middle residue determines the third. Counting grid boxes of side $q/X$ gives these leading volumes because only $O_q(X^{d-1})$ boxes meet the finitely many boundary hyperplanes in dimension $d$. Each exceptional point changes only $O(X^2)$ quadruples and $O(X)$ triples. For a sum residue in $S$, all but bounded end portions up to $2X$ are covered by adding two interval progressions. For a residue from an exceptional point plus the periodic part only an interval up to $X+O_k(1)$ is covered. Two exceptional points add finitely many sums. This proves (5).

Normalize the Fourier transform by dividing the ordinary character sum by the set size and maximize over **nonprincipal** frequencies modulo $q$. At $k=1$ all members are even. At $k>1$ every member is odd. Therefore the character at $q/2$ is constant, giving exactly 1 whenever the fiber is nonempty. For $k>2$ every bulk residue is $3\bmod4$, since the first two parities must be odd. Thus $|S|/q\le1/4$. Neither this nor a single Fourier magnitude fixes the AP count. The ratio to the independent-density AP prediction $(n/q)^3/4$ is $Aq/n^3$.

**[P] Energy and AP limits.** The first $k-1$ parities must have more than $0.63(k-1)$ ones for $k>1$. Weighting by $(3/2)^j$ as above gives $n/q\le[(5/4)/(3/2)^{0.63}]^{k-1}$, exponentially small. Since $E\le n^3$ and $A\le n^2$, both normalized limits tend to zero. This does not imply a relative AP asymptotic. For $k\le16$ all nonempty bulk rows have a surplus by the exact calculation below. **[H]** An all-large-$k$ relative surplus is left open.

### The sumset density does not converge

**[P]** A bulk fiber is nonempty exactly when $h=\lfloor k\theta\rfloor=\lfloor(k-1)\theta\rfloor+1$ for $k>1$. Indeed this is necessary by the preceding prefix test, and taking $h$ initial ones followed by zeros suffices. There are infinitely many failures and successes because the proportions of these increments tend to $1-\theta$ and $\theta$ respectively. On failure the true fiber is finite, so (5) vanishes. On every success with $k\ge2000$ we prove the crude uniform lower bound
$$
 |R_k+R_k|/2^k\ge2^{-2001}.                                  \tag{6}
$$

Choose a uniform random target sum modulo $2^k$, exposing one bit at a time. Given the two constructed residues modulo $2^j$, the next sum bit constrains the XOR of their next bits. Since the next parity is a permutation of the next input bit on each prefix, the next pair of parities must either agree or differ, with conditional probabilities $1/2,1/2$. In the first case we may choose 00 or 11 and in the second 01 or 10. Even for adaptive choices the agreement indicators are independent fair bits, by multiplication of the conditional probabilities. On disagreement assign the one to the smaller running count, breaking ties deterministically. The two counts always differ by at most one.

Require agreement for the first 1000 steps, choosing 11 each time. This costs $2^{-1000}$. For $1000\le j\le k-1000$ track the total count $Z_j$ against
$$
 f(j)=2\theta j+640+\tfrac1{10}\min(j,k-j).
$$
At an agreement choose 11 if below target and 00 otherwise. At the initial index $|Z_j-f(j)|\le20$ because $0.63<\theta<0.64$. The slopes lie between 1.1 and 1.4. We show that, conditionally, with probability at least $1/2$ throughout this interval,
$$
 |Z_j-f(j)|\le100+\min(j,k-j)/20.                             \tag{7}
$$
On a negative excursion the increments of $Z$ are 1 or 2 equiprobably. On a nonnegative excursion they are 0 or 1. Put $r=3/2$. The expectation of $r$ raised to the adverse signed deviation increment is at most $r^{1.4}(5/9)<0.99$ in the first case and $(5/4)/r^{1.1}<0.99$ in the second. These inequalities follow by raising to the fifth power in the first case and using $r^{1.1}>r$ in the second. At the beginning of a run of either sign the initial error is at most 20 by initialization or a one-step crossing. For an endpoint $j$ and run length $l$ after that beginning, ignore the sign constraint and use the prescribed increments of that sign on the $l$ fair bits. Markov's inequality bounds the probability of error $>D$ by $r^{20-D}(0.99)^l$. Sum over the two signs, $l\ge0$ and all endpoints. The total is at most
$$
 4\cdot100\cdot20\,r^{-80}/(1-r^{-1})<1/2 ,
$$
grouping the integer distances from the nearer end in blocks of 20. This proves (7).

The smaller count is at least $(Z_j-1)/2>\theta j$ all along this event. At $j=k-1000$, the distance $2h-Z_j$ lies between 300 and 800 by (7) and the bounds on $\theta$. Each individual count can reach $h$ by adding ones first and then zeros over the last 1000 steps. Such a continuation stays above $\theta j$ before $k$ by the slope of the initial ones and $h>\theta(k-1)$ during the zeros. Prescribe these two parity strings outright. Their compatible sum bits cost exactly $2^{-1000}$ conditionally. This proves (6) and the asserted nonconvergence including finite corrections. **[H]** This does not determine a limiting constant restricted to successful times.

### Exact first-descent and absorption tables

**[C]** In the first block rows beginning with a number give $k,n,|D_k(2^{18})|,E,A,|S|$, the three limiting statistics, the AP ratio, Fourier bias and any excluded representative at the bottom of a class. The three limits are ordered energy, APs, coverage. For these $k$ the replay checks that the only discrepancy is the missing 1 at $k=2$. It checks all representatives in $[1,q]$ for slope drop versus real drop, and independently counts actual first drops through $2^{18}$. More directly, on any word a drop at the bottom of its class persists at every higher lift because the slope is below one. The only failing bottom representative, 1, succeeds at 5. Checking this for every first slope-drop time through 16 also excludes spillovers except for 1, which never drops.

**[C]** Rows beginning with $T$ and $C$ are selected total-time fibers at $X=2^{18}$, with clock, $k$, size $m$, energy, increasing APs, expected APs for a uniformly chosen $m$-subset, observed/expected and $|F_k+F_k|/m$. The full 599 nonempty rows are in `comparison.txt` and the direct counts in `F_T.txt` and `F_C.txt`. Missing times have empty fibers. Summary counts give the number of times with at least three states and the number above expectation.

**[P]** There are $\lfloor(X-1)^2/4\rfloor$ possible increasing APs by summing $X-2d$ over positive differences. Each has inclusion probability $\binom m3/\binom X3$. For the census process inputs in increasing order and iterate to the first smaller input, whose remaining time is already known. The loop checks termination and overflow bounds on every input. Ordered pair histograms yield both energy and AP counts. There is no random sampling.

**[C]** `fibers.txt` · SHA-256 `d724833288d68d578eec206e62a02bc0d8ec909fa4e6c906bdc14752878973c0`

```text
1 1 131072 1 1 1 1/12 1/16 1/2 2 1 -
2 1 65535 1 1 1 1/96 1/64 1/4 4 1 [(1, 1)]
3 0 0 0 0 0 0 0 0 - - -
4 1 16384 1 1 1 1/6144 1/1024 1/16 16 1 -
5 2 16384 6 2 3 1/8192 1/2048 3/32 8 1 -
6 0 0 0 0 0 0 0 0 - - -
7 3 6144 15 3 6 5/1048576 3/65536 3/64 128/9 1 -
8 7 7168 115 7 25 115/25165824 7/262144 25/256 256/49 1 -
9 0 0 0 0 0 0 0 0 - - -
10 12 3072 396 12 63 33/134217728 3/1048576 63/1024 64/9 1 -
11 0 0 0 0 0 0 0 0 - - -
12 30 1920 4098 46 262 683/17179869184 23/33554432 131/2048 23552/3375 1 -
13 85 2720 61585 303 1181 61585/824633720832 303/268435456 1181/8192 2482176/614125 1 -
14 0 0 0 0 0 0 0 0 - - -
15 173 1384 350989 737 3776 350989/52776558133248 737/4294967296 59/512 24150016/5177717 1 -
16 476 1904 5855932 7700 12347 1463983/105553116266496 1925/4294967296 12347/65536 1126400/240737 1 -
T 10 12 284 0 110/87381 0 77/12
T 20 201 179757 165 666650/87381 2883573/133330 4096/67
T 40 3395 815079735 77958 310287965/8322 648766476/310287965 261333/3395
T 56 4474 3096470394 250297 355137172/4161 1041485817/355137172 139629/2237
T 60 2509 566771885 80142 69190693/4599 368573058/69190693 154394/2509
T 80 2740 574402384 63383 1712358890/87381 5538469923/1712358890 43859/548
T 100 2497 622815205 99273 1295843120/87381 8674574013/1295843120 157987/2497
T 150 144 74616 98 81224/29127 1427223/40612 2443/48
T 200 27 1695 4 325/19418 77672/325 346/27
T 278 1 1 0 0 - 1
T nonempty 237 n>=3 219 above 191
C 10 6 74 0 10/87381 0 10/3
C 20 71 14959 27 8165/24966 674082/8165 1999/71
C 40 867 13434815 5644 108243505/174762 58020984/6367265 66326/867
C 60 1101 59183093 21762 15845225/12483 271655046/15845225 14518/367
C 80 3599 1975129859 227072 1109006657/24966 5669079552/1109006657 176960/3599
C 100 1811 228067095 47186 109809985/19418 916257748/109809985 101706/1811
C 150 2811 1080659755 160581 3698006365/174762 28063456722/3698006365 124162/2811
C 200 340 1840776 2119 3246490/87381 14243103/249730 3418/85
C 250 142 81530 116 33370/12483 724014/16685 3362/71
C 442 1 1 0 0 - 1
C nonempty 362 n>=3 332 above 290
```

**[C]** The next panel gives actual first-drop counts at $X=2^{18}$, omitting empty times. Columns are $k$, size, energy, APs, sumset size, then the same three statistics divided by $X^3,X^2,2X$ respectively. **[P]** For representatives $u,v\in[1,q]$ each repeated in $B=X/q$ blocks, a sum $u+v+lq$ has $\max(0,B-|l-B+1|)$ lifts for that pair. Aggregating these triangles gives the finite count. For one residue class the code uses the interval formulas $E_+=(2m^3+m)/3$, $\#\mathrm{AP}_3=\lfloor(m-1)^2/4\rfloor$ and $|A+A|=2m-1$ for the actual length $m$, removing 1 at $k=2$.

**[C]** `finite.txt` · SHA-256 `5acc7e55a631bec9b2758782a322bdb4b56f5a7c5415da8a5ebc2404b2d9bce4`

```text
1 131072 1501199875833856 4294901760 262143 11453246123/137438953472 65535/1048576 262143/524288
2 65535 187641394692095 1073676289 131069 187641394692095/18014398509481984 1073676289/68719476736 131069/524288
4 16384 2932031012864 67100672 32767 178956971/1099511627776 8191/8388608 32767/524288
5 16384 2199023271936 33546240 49149 134217729/1099511627776 4095/8388608 49149/524288
7 6144 85899356160 3142656 24570 41943045/8796093022208 3069/67108864 12285/262144
8 7168 82320229376 1831424 51177 80390849/17592186044416 3577/134217728 51177/524288
10 3072 4429206528 195072 32199 4325397/17592186044416 381/134217728 32199/524288
12 1920 716215936 46144 33325 5595437/140737488355328 721/1073741824 33325/524288
13 2720 1345496544 76208 74886 42046767/562949953421312 4763/4294967296 37443/262144
15 1384 119968280 11100 58415 14996035/2251799813685248 2775/17179869184 58415/524288
16 1904 250346352 29848 95479 15646647/1125899906842624 3731/8589934592 95479/524288
```

## Stage-1 adversarial audit for Continents 149 and 150

### Adversarial checks and elimination filter

**[P] Signs and degeneracy.** The minus map uses the larger consecutive member for $3x$. A number $3u^2+1$ for an odd square has valuation exactly two. The second square equation multiplies the first by three and adds four, giving 7. The raw and shortcut clocks have different cycle lengths, and repeating 1 does not create infinitely many distinct vertices. Multiples of 5 require their own branch on $3x+5$. A very large odd jump breaks any inference from raw length alone to support. All-odd words and pure halving runs test opposite multiplicative-energy extremes.

**[P] Scaling and dependencies.** In §150.1 the random draws are two independent samples of *indices* on a fixed trajectory. No trajectories or parity digits are assumed independent. The boundary term in (2) is necessary because the translated index can leave the sampling interval. The low-information argument needs an actual repeated word, not a near repetition. For near-critical $3^b/2^l$, including rational approximants to the critical frequency, no separation from one is used in the dense case, only its inequality to one. In the other case $b/l<0.61$ is uniformly subcritical. For first descent we used exact comparisons and a fixed-$k$ limit, so arbitrarily small slope defects cause no uniformity assumption. Fourier normalization excludes the zero frequency. The energy and coverage counts distinguish ordered pairs, increasing triples and finite exceptions. No cited theorem concerning an $S$-unit, elliptic curve, irrationality measure or incidence estimate is needed for the two main bounds.

**[C]** Independent sanity checks on the constants, binary prefix entropy inputs, Cauchy overlaps, sharp energy witnesses and sparse collisions supplement the full panels. In particular the code uses integer powers to check the entropy cutoffs and the two exponential-moment bounds.

**[C]** `audit.txt` · SHA-256 `60eec9dc39690abad581e9295ea9551d26f573ba82c8c1b64154931c17db86f1`

```text
scaling, walk tails and ray gaps checked
parity trees and overlap tests 400
maxima witnesses, mixed runs, binomial tails checked
```

**[P] Killed as global routes.** Forced fixed support on a counterexample, arbitrarily many lifts of an even Pell coordinate, inevitable superquadratic multiplicative energy on all long segments, exact Sidonicity from a growth ratio alone, and a global small-doubling condition supplied only by sparsity all fail as proposed. **[P] Retained.** Exact smooth capacity, square collapse, the uniform power gain for sums and differences, progression packing, finite energy extrema and the nonconvergence of first-descent coverage are structural conclusions. **[H]** Neither ranked gap in §0 closes. No verification floor, including one at $2^{71}$, turns either bound into a global exclusion. A table for small supports has no such implication.

### Theorem M, class by class

**[R: [Wave 60 autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2 (rows F0–F6; F7–F8 in the same record), [Wave 82 autopsy](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md) Steering Lemma, [Wave 99A autopsy](../autopsies/wave99a-theorem-m-inversion-and-f10.md) §3, [Wave 110A autopsy](../autopsies/wave110a-c105-extremal-trees-and-c106-quadratic.md) §2, [Wave 115B autopsy](../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md) Theorem 13, and [Dossier #21](./rotating-local-limit-and-fusion-graphs.md) rows F-REC and F-LOC]** These are the category locators, used as audit vocabulary only. Dossier #21 is partly conditional on its inputs (PT) and (D7), and the Wave 110A record also contains Continent 105 results resting on an external preprint. No theorem below depends on any of them (`E1`). **[P]** The logical test is soundness. Premises shared by every member of a class cannot imply an assertion false in one member. The rows are separate tests. No single system is required to witness them all.

- **[P] F0, periodically linear maps.** The two affine branches give exact incidence counts also on the cycling controls. Branch geometry cannot force one basin.
- **[P] F1, closed local conditions.** Every binary prefix lifts in the unedited system, and with any fixed odd multiplier and odd offset by the same induction. The Pell bound instead tests all prime factors of two actual integers, conditional on a support restriction.
- **[P] F2, sparse stability.** Two changed inputs produce a cycle. A logarithmic number can give an escape with almost maximal doubling. A bound stable under such edits cannot alone exclude those outcomes.
- **[P] F3, bounded offsets.** Consecutive-pair reduction needs exactly unit gap. The entropy method needs predictable parity lifts and the dilute case uses the multiplier. The sparse control already shares the expansion conclusion.
- **[P] F4, exceptional statistics.** Random-prefix energy and first-descent densities say nothing about an exceptional individual infinite path. The pointwise power gain avoids reliance on typicality but has no opposing upper bound.
- **[P] F5a, rational cycles.** Dividing a $3x+5$ cycle by five gives the unit-offset relation on odd-denominator rationals. Integral smooth factorizations do not survive this step verbatim. The support assumption remains essential.
- **[P] F5b, nonuniform rank.** Pell capacity grows exponentially in support size. Individual power classifications and fixed-rank results do not control growing supports.
- **[P] F6, equivalences.** Universal bounded runs counted with repetitions for every $B$ would already preclude every extra cycle. The finite graph proof is confined to the displayed supports.
- **[P] F7, termwise Fourier bounds.** The nontrivial parity character has full bias. No cancellation in a critical residue class is inferred from that coefficient or from an energy average.
- **[P] F8, entropy versus capacity.** Full parity coding holds even for multiplier five. The entropy gain here proves an expansion of integer sets. It imposes no obstruction on the destination of a path.
- **[P] F9, lift blindness.** Real ordered sums, actual prime support and exact offsets use the lift. Replacing these by any one fixed resolution loses the high factors and the sum representations.
- **[P] F10, switchable inverse attachment.** Fiber counts record successful forward hits only. They give no assignment of all arbitrarily high inverse paths to 1.
- **[P] F11-NF, number fields.** The Pell argument uses a real order, the integral coefficients in $\mathbb Z[\sqrt D]$ and reduction modulo each prime. A two-place norm identity alone would miss the first-appearance primes. There is no claim of exclusion over arbitrary number fields.
- **[P] F12-GGT, affine displacements.** Affine slopes certify period-block growth or rational separation. No fixed finite set of affine lengths tests global divisibility, and none is used as an integrality criterion.
- **[P] F-REC, shared records.** Overlaps of translated index sets are counted by the squared sum of indicators. Independence is used only for separately sampled indices or fresh target bits explicitly exposed in (6). The Pell ranks for one $D$ are not multiplied as independent tests.
- **[P] F-LOC, local limits.** Neither local incidence counts nor finite stopping profiles determine the component of a selected start. The path estimates use the whole ordered segment and still lack a contradiction.

### Reproducibility

**[C]** Run `replay.sh` from the verification bundle as `(ulimit -v 240000 && timeout 12s ./replay.sh)`. As shipped, the driver expects the frozen statement at a fixed checkout path and this manuscript beside the bundle. The manifest pins outputs only, not the source scripts (`E3`). The driver recompiles the two C11 programs, runs all integer and rational checks in a new temporary subdirectory, compares their digests to `outputs.sha256`, checks the archived copies, reassembles every panel and byte-compares the entire manuscript. The following manifest covers the complete numeric output, including the auxiliary Pell and fiber records. Proofs, external statements and the global interpretation remain matters for mathematical review.

```text
ad0b8a40b8e6537bb40e53e220e04122842973d5524dff31513ef7bd79f2b494  F_C.txt
011ad731a40117e4299ea338fafb39bd29a90f4031f32e9d3d941afeb13149c8  F_T.txt
60eec9dc39690abad581e9295ea9551d26f573ba82c8c1b64154931c17db86f1  audit.txt
56b9a56893c5e8d2efd55fd86e3c1d1cd9ce0ede579f5137223778abaaada959  census.txt
d45e0b356a87c676dcfab25770aabff2d4cd54c13375c8ccfd7958767b9c4314  comparison.txt
c3c3c1dcd0348a6948c7be34d42258a480ece7a2ed79842a3f3cf7ae80252182  controls.txt
8e9fc2f1885a9fb700f24e82128b2ca6755518b29287c17555cb6424c469cfc6  extremal.txt
d724833288d68d578eec206e62a02bc0d8ec909fa4e6c906bdc14752878973c0  fibers.txt
5acc7e55a631bec9b2758782a322bdb4b56f5a7c5415da8a5ebc2404b2d9bce4  finite.txt
6577362158acc356347cec24eac3339ef36cb12fc9ff7226a37615ea08f77213  orbits.txt
03906b5eaabb47bf9021abb7973a53761497a3ba7b7ddcf94261d33ac6ef0b20  pell.txt
394a7bc6a26389bf7db452a48d10c50bd2f13fbe3f79dd2118757c01804cf8a2  primes.txt
700d85cbcf1b380d0dd64ec989c3d30238866901da9f49e1b08596524b5689f4  sanity.txt
597bfbb56d0ab0b6565d212dd5b23b651d36a4cf6cdaeb0571bc60046ff44311  smooth.txt
```

## Referee Certification Record

**Verdict: `CERTIFIED WITH ERRATA`.** This is the cross-model hostile Stage-2 referee audit (Wave 137) of the Wave 121B Stage-1 manuscript and its verification bundle. It found **0 fatal errors**, **3 repairable errata** (absorbed above) and **10 minor notes**. New code, written from the mathematical definitions with no reuse of Stage-1 code, recomputed every displayed numerical panel and every auxiliary certificate. Every job ran under `ulimit -v 240000` and `timeout 12s`.

**Replay and integrity.**
- All 14 output digests in the bundle manifest verify, and so does the frozen statement hash.
- The Stage-1 replay passes in about 4.5 s. It rebuilds every panel and the whole manuscript byte for byte.
- A relocated copy passes when the manuscript is placed beside the bundle. It fails otherwise, and the statement path is fixed (`E3`).

**Independent recomputation.**
- **Smooth pairs (§149.1–149.2).**
  - A new solver uses continued fractions for $\sqrt D$, not the Stage-1 mediant search. For all 511 squarefree $D>1$ over primes up to 23 it finds the least norm-one unit with even second coefficient, and all 511 equal the Stage-1 units. Brute force confirms minimality wherever $Y\le10^6$.
  - Testing indices $j\le60$ (the proof needs only $j\le23$) gives exactly the 241 Stage-1 pairs. The largest index with a hit is 6.
  - A separate brute-force enumeration of all 16,038,303 23-smooth integers up to $10^{18}$ gives the same consecutive-pair counts 4, 10, 23, 40, 68, 108, 167, 241, the maxima 8, 80, 4374, 9800, 123200, 336140, 11859210 (twice), and the odd-edge counts 1, 3, 5, 7, 15, 25, 40, 55.
- **Graphs.** Every row of `smooth.txt` is reproduced: edge lists, cycles, longest paths and the avoidance column. The $3x+5$ panel was found by brute force up to $10^{18}$ (exactly the 8 listed edges). All 13 congruence steps of its proof hold, and so do the exhaustive solutions of $3^b+5=2^a7^e$.
- **§149.3–149.4.**
  - The prime-support panel is byte-identical.
  - All 13 odd-index Pell rows match.
  - All 15 `power` rows match, from an independent search over odd $u\le19999$ and $2\le m\le16$.
  - No two-step square chain other than $1\to1\to1$ exists for odd $u<10^6$. No pure hit other than $u=1$ exists for odd $u\le10^5$ and $m\le40$.
  - The cited Theorem 1.1 of Bennett–Győry–Mignotte–Pintér was checked against the published text.
- **Controls, orbits and sanity panels.**
  - The 26-row control panel and the 59-row orbit panel are byte-identical. The orbit panel includes all collinear-triple counts, recounted by exact brute force over triples.
  - The 8 prefix rows and the 3 ray collisions of `sanity.txt` are reproduced.
  - The ray Sidon threshold uses the minimal discrepancy 5/243, confirmed exactly.
- **Census and extrema (§150.2–150.3).** A different per-orbit $O(L^2)$ dynamic programme reproduces every `census.txt` value: vertex counts 159036, 79504 and 217212; maximal APs 7, 6 and 7; GPs 18, 3 and 19; odd GPs 3; stopping-time extremes 278/56/4474 and 442/80/3599. The witness progressions were checked directly.
  - All 12 `extremal.txt` rows match under two energy methods.
  - A hostile scan of 53,144,000 starts beyond the cap (up to $101\times$ the cap) found every admissible start at the minimum $2L^2-L$.
- **Fibers (§150.6).**
  - `fibers.txt` matches field for field.
  - `finite.txt` was recomputed on the actual sets $D_k(2^{18})$ by exact number-theoretic transforms, and matches.
  - All 599 rows of `comparison.txt` (237 on $T$, 362 on $C$), `F_T.txt`, `F_C.txt` and both summary lines match.
  - The only exception is $x=1$ at $k=2$.
  - $R_k\ne\varnothing$ exactly when $\lfloor k\theta\rfloor=\lfloor(k-1)\theta\rfloor+1$, checked for $2\le k\le60$.
  - The minimum of $|R_k+R_k|/2^k$ over successful $k\le24$ is $3/64$.
  - 2,904 assertions in this family.
- **Constants.** 38 exact checks cover every numerical inequality in the entropy gain, the overlap and boundary estimates, the drift split, the packing exponents, the excursion bounds (6)–(7) and the Sidon thresholds.

In total about 3,700 counted assertions, plus 16,038,303 enumerated smooth integers and 53,144,000 cap-scan starts, with 0 unexplained mismatches. One transient mismatch came from a 64-bit overflow in the referee's own collinearity tool on 152-bit ray values. The exact recount agrees with Stage-1 and with $\binom{n_1}{3}+\binom{n_7}{3}$.

**Proof audit.** Every proof in §§149.1–149.4 and §§150.1–150.6 was re-derived line by line, including theorems, lemmas, edge cases, quantifiers and tags. This covers:
- the unit-division lemma, the rank bound and the primitive-divisor inequality;
- the entropy gain (1) with its case analysis, the overlap bound (2), the bias count and the low-information Sidon argument;
- the global drift split;
- both packing theorems;
- the cap theorem (3) and the odd-clock formula (4);
- the limiting formulas (5) and the probabilistic construction (6)–(7).

No step fails.

**Absorbed errata.**
- `E1`: the Gate-0 baseline and the Theorem M audit rows were imported by bare locators from records with conditional or external material: Dossier #21 (inputs (PT) and (D7)), Dossier #16 (external time-uniform part, proof-sketch Theorem 99.4), and the Wave 110A record (Continent 105 on an external preprint). The Wave 60 §2 locator holds only F0–F6. These inputs are now linked and marked as orientation or audit vocabulary only.
- `E2`: the corollaries drawn from the rStation preprints 357 (community review explicitly not verifying its Fourier estimate) and 163 (unreviewed author manuscript) were tagged as unconditional `[P]`, with a first-person claim of verification. They are now marked conditional on those inputs. §150.1 does not use them.
- `E3`: the replay hard-codes an absolute statement path and the manuscript's sibling location, and the manifest pins outputs only, not sources. The absolute path is removed and the relocation conditions are documented.

**Minor notes.**
- `M1`: symbols are reused across sections: $H$ (entropy, level count, halving count), $B$ (capacity, bound, exceptional residues), $b$, $h$ and $N$. Each use is local and unambiguous in context.
- `M2`: the Stern–Brocot certificate of Pell minimality (§149.1) is compressed. The referee replaced it with continued fractions plus brute force; the units agree.
- `M3`: BGMP Theorem 1.1 (p. 1104) covers $S=\{p,q\}$ with $p,q\le13$, $A<B$ $S$-units, $n\ge3$, $C=\pm1$. For $S=\{2,3\}$ the case goes back to Bennett (2004).
- `M4`: the preprints.org Table 5 page could not be retrieved, because of bot protection. It is a cross-check only, and every cycle was regenerated.
- `M5`: the avoidance column counts an isolated allowed vertex as a run of one, which is why the $B=3$ row reports 1.
- `M6`: the tail product-Sidon argument of §150.4 is terse but complete. $x_{i+1}>rx_i$ gives the strict approach from above, and the finitely many quotients $B_j(h)/B_i(h)$ are ratios of odd integers.
- `M7`: the STATUS summary's "sharp multiplicative-energy exponent 2" means the optimal universal lower exponent. Exponents along a divergent path remain `[H]`. The "settled" $m\ge3$ powers depend on BGMP, and "self-contained" refers to §150.1 only.
- `M8`: the local exponent actually proved in §150.1 is $10^{-7}/1204\approx8.3\cdot10^{-11}$. The stated $10^{-11}$ and the global $10^{-12}$ leave slack.
- `M9`: the Wave 31B shell estimate is now located (LEDGER row 31B, $\rho=(1+\sqrt3)/(2\sqrt2)$), and its base agrees.
- `M10`: referee coverage is limited in several places.
  - The odd-clock formula (4) and the typical-behavior theorem were checked by proof only. Their search bound is astronomically large.
  - When several maximal progressions tie, the census witness depends on the implementation. The stated witnesses were verified directly.

No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **[H] `Collatz.Conjecture` remains open; neither direction is established here.**
