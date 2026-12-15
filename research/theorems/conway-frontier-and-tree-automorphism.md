# Stage-2 Certified Permanent-Theory Dossier #28 — The Conway–Collatz Undecidability Frontier for Residue-Class Affine Maps and the Parity Isometry $\Phi\in\mathrm{Aut}(\mathcal T_2)$: Slope-Height Thresholds, Haar RCWA Decidability, Fixed Points, Cycle Doubling, Hausdorff Dimension and Non-Branching

> **Epistemic status:** **STAGE-2 CERTIFIED WITH ERRATA ABSORBED.** An independent hostile cross-model referee audited every statement line by line.
>
> - **Replay.** The complete Stage-1 replay passed in place and on a relocated copy under `ulimit -v 240000` and `timeout 12s` per job, in about 4 s. It reproduced all 32 outputs byte for byte, both manifests (47 entries) and the frozen statement digest.
> - **Independent recomputation.** Referee code written from the definitions in this text recomputed every finite claim that fits the 12-second cap, with **0 mismatches** in more than 100,000 exact checks (§IV.2). The recomputed claims are:
>   - all eight fixed-count rows, the cycle censuses, signatures and maximal cycle lengths through depth 20;
>   - the doubling rule on 9,169 cycles;
>   - the fixed tree of $3x+1$ to depth 300, the two families of Theorem L, the rational classification of Theorem K and the two rays of ff 35;
>   - every finite group order $g_n,h_n$ for $n\le10$ in all eight laws, by a different algorithm;
>   - the derived series (integer laws through depth 10, carry-free laws through depth 9) and the three dimension intervals of Theorem P;
>   - a finite shadow of the character of Theorem Q;
>   - independent compilers or constructions for Theorems A, C, F and J, and stress tests of the planarity lemma behind Theorem D.
> - **What changed.** No theorem, constant, interval or table changed. The eight errata (§IV.1) concern external citations and attribution, a dead link, stale internal references and host-independent reproduction.
>
> **Markers:** [P] paper proof given here; [C] bounded exact computation; [R] attributed input; [H] open question or unproved inference. A tag governs its paragraph, including displays, or a whole labeled proof until the next tag. A proof using identified inputs is tagged [P][R]. An implication proved from [H] does not certify [H]. Stage-2 additions are marked "(Stage 2)".
>
> **Dependency map ([R]):**
> - **(Ch)** H. W. Lenstra Jr., [*The Chebotarev Density Theorem*](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf), §2 and Theorem 3.1 (lecture notes): infinitely many unramified primes with a prescribed Frobenius class. This is the **only proof input from outside**, used in Theorem E.
> - **Attribution and context, not proof inputs:**
>   - J. H. Conway, *Unpredictable iterations* (1972) and *FRACTRAN* (1987).
>   - Kurtz–Simon (TAMC 2007).
>   - Dudenhefner (FSCD 2022).
>   - Michel–Margenstern (2010).
>   - Lagarias, *overview* §8.
>   - Bernstein–Lagarias, *The 3x+1 conjugacy map*, Canad. J. Math. 48 (1996): (1.6), (4.2), Lemma 3.1, Theorem 3.1, Corollary 3.1a, Theorem 4.1 and the §2 Fixed Point Conjecture. Every formula used is re-proved inline.
>   - Rozier, INTEGERS 19 (2019) #A8.
>   - Dimension comparisons in §122.7: Grigorchuk $5/8$; Basilica $2/3$; Gupta–Sidki $4/9$; Hanoi towers.
>   - Full bibliographic data are given where each is cited.
> - **Internal, Stage-2 certified:**
>   - Dossier #4, [`rcwa-haar-entropy-classification.md`](rcwa-haar-entropy-classification.md), §4 Theorems C, R, R′ with Amendment A4: context for §121.5.
>   - Dossier #16, [`mixed-haar-prime-support-and-multiplicative-weights.md`](mixed-haar-prime-support-and-multiplicative-weights.md), Theorems 99.1–99.3: §121.6.
> - **Internal, other:**
>   - The Lean compiler `conway_universal_collatz_reach_one` ([`../wave19/19d-conway-fractran-and-glides.md`](../wave19/19d-conway-fractran-and-glides.md)): context.
>   - Test 68 ([`../autopsies/wave74-superroot-control-kill-and-c36.md`](../autopsies/wave74-superroot-control-kill-and-c36.md)): **corrected** in §122.2.
> - **Background only:**
>   - [`../../docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and [`../../docs/STATUS.md`](../../docs/STATUS.md) (Tests 150–151).
>   - The frozen statement `Collatz.Conjecture` in [`../../Collatz/Statement.lean`](../../Collatz/Statement.lean) (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).
>   - The Stage-1 report, [`../autopsies/wave114a-c121-conway-frontier-and-c122-tree-automorphism.md`](../autopsies/wave114a-c121-conway-frontier-and-c122-tree-automorphism.md).
> - Everything else is proved inline.
>
> **Scope boundary:**
> - Part I delimits decision problems for *families* of residue-class affine tables: single-start reachability (HIT) and all-start reachability (ALL). A uniform hardness reduction contains no reduction to the fixed $3x+1$ table, and decidability of a family asserts no answer for any instance.
> - Part II studies the parity coding map $\Phi$ as a tree automorphism. $\Phi$ is a change of coordinates, not the time evolution: $\sigma\Phi=\Phi T$. Small fixed sets, large closed groups or stably doubling cycles do not constrain the basin of 1 (Gate 0).

**[H] `Collatz.Conjecture` remains OPEN.** [P] The frozen question asks whether every positive natural number reaches 1 under halving and the uncompressed odd step. This dossier gives no proof of convergence, makes no kernel claims and excludes neither a divergent orbit nor a nontrivial cycle.

[C] The SHA-256 of `Collatz/Statement.lean` is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.

## 0. Findings and scope

[P] The reference assertion in `Collatz/Statement.lean` is that every positive natural eventually visits 1 under even halving and odd $3x+1$. Replacing the odd step by $(3x+1)/2$ preserves this assertion because the skipped value is even and greater than 1. Everywhere below an orbit includes time zero. [C] The replay checks SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` for the frozen statement. No Lean work is used.

| Result | Evidence and limit |
|---|---|
| Affine maps on positive integers | [P] Maximum reduced numerator or denominator 3 suffices for a universal machine and $\Pi^0_2$-complete all-start reach-1. Height 2 is decidable. |
| Homogeneous maps with slope support $\{2,3\}$ | [P][R] Height 4 is necessary and sufficient for undecidable point reachability. The lower bound is a planarity obstruction. A separate elementary compiler uses unrestricted heights. Universal reach of 1 from **all positive integers** is always false here. |
| Exact halving on evens | [P] An exact compiler for finite control with a dyadic register, an all-start reduction to negative product drift, lower bounds on simulation time, and a joint-Haar dimension obstruction. [H] General single-start universality and totality hardness remain unresolved here. |
| General Haar RCWA | [P] Decidability for watched slope primes and for invertible maps. Even a contracting table with every positive integer in the basin of 1 can have undecidable intersection of a point basin with a supplied progression. Non-diagonal adic inputs admit unlimited counter simulation. |
| Self-coding for $3x+1$ | [P] At least $(5/2-o(1))n\log_2 n$ fixed residues, yet $2^{o(n)}$ in total. Hausdorff dimension zero. Exact integer classification and a rational subfamily classification. [H] The full fixed-point conjecture remains unresolved. |
| Parity permutations | [P][C] Exact signatures, order growth for the four integer laws, exact splitting recursion and cycle censuses. The two signs of 3 are already distinguishable at depth 2. |
| Closed groups | [P][C] Positive, strictly subunit Hausdorff dimensions given by effective convergent series, weak branching, infinite derived length, and exact derived orders through depth 10. Nonbranching for multiplier 3 and the four carry-free laws. [H] The branch question for 5 remains. |

[P] (Stage 2, M1) The theorem letters used are A–L, N, P and Q. There is no Theorem O, and "Theorem M" names only the transfer-audit table in Part III, following the project convention. Tags scope their entire paragraph or labeled proof unless locally superseded. [P] means a paper argument, [C] a bounded deterministic calculation, [R] an inspected source, [H] an unresolved question here. A [P][C] dependency includes the stated finite computation. No claim of priority is intended.

[R] The route checks are against [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and [`docs/STATUS.md`](../../docs/STATUS.md) sections 1–2; this dossier is registered there as Tests 150–151 (Stage 2, E7). Further inputs: the Lean compiler `conway_universal_collatz_reach_one` ([`../wave19/19d-conway-fractran-and-glides.md`](../wave19/19d-conway-fractran-and-glides.md)); Test 68 ([`../autopsies/wave74-superroot-control-kill-and-c36.md`](../autopsies/wave74-superroot-control-kill-and-c36.md)); Dossier #4 §4, Tests 77–78 ([`rcwa-haar-entropy-classification.md`](rcwa-haar-entropy-classification.md)); and Dossier #16 Theorems 99.1–99.3, Test 126 ([`mixed-haar-prime-support-and-multiplicative-weights.md`](mixed-haar-prime-support-and-multiplicative-weights.md)). Both dossiers are Stage-2 certified. The new issues are the reduced slope alphabet and the dynamics of the **coding map itself**. No stochastic model, torus extension, tag encoding of ordinary Collatz, or circuit-size improvement is used.

---

## Part I · Continent 121 (Test 150) — What a slope restriction buys

### 121.1 Decision problems and source machines

[P] A table has one rule $x\mapsto (a x+b)/d$ per class modulo $m$, $a,d>0$, $(a,d)=1$, integral and positive on the entire positive class. Thus $d\mid m$. Height means $\max_r\max(a_r,d_r)$. Homogeneous means all $b=0$. Denote by HIT a supplied start reaching 1 and by ALL every positive start reaching 1. The table is part of either instance. A fixed universal table concerns HIT with the start varying. A fixed truth value of ALL cannot itself be complete. Designated-input totality quantifies over a specified computable encoding. These last two universal quantifiers need separate proofs.

[R] S. A. Kurtz and J. Simon, *The undecidability of the generalized Collatz problem*, TAMC 2007, LNCS 4484, pp. 542–553 (DOI 10.1007/978-3-540-72504-6_49), distinguish the all-start problem from a restricted family of starts. The [preprint of December 2006](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf) states the question as Problem 1.3 and the theorems as 1.4–1.5, but leaves its main section empty. Its Theorem 1.6, quantified over all starts $2^k$, is Conway's theorem restated (Stage 2, E3). Their unrestricted result supplies historical context only. In particular the general affine formulation does not assume zero offsets. [Dudenhefner, FSCD 2022, §1, Remark 1 and Theorem 21](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf) warns that instruction conventions matter: literal Minsky two-register machines have a decidable halting problem (Stage 2, E2). The reductions below use explicit label jumps on both outcomes.

[R] (Stage 2, E4) **Attribution.** Universality of single-start reachability for homogeneous residue-class maps $x\mapsto (a_r/d_r)x$ is due to J. H. Conway: *Unpredictable iterations*, Proc. 1972 Number Theory Conference, Univ. Colorado, Boulder, 1972, pp. 49–52, and *FRACTRAN: a simple universal programming language for arithmetic*, in *Open Problems in Communication and Computation*, Springer, 1987, pp. 4–26 (DOI 10.1007/978-1-4612-4808-8_2). Both are reprinted in J. C. Lagarias (ed.), *The Ultimate Challenge: The 3x+1 Problem*, AMS, 2010 (DOI 10.1090/mbk/078). The same volume contains P. Michel and M. Margenstern, *Generalized 3x+1 functions and the theory of computation*, pp. 105–128, a survey of the frontier. These works are attribution and context, not proof inputs. Every reduction below is proved inline. What is new here is the restriction of slope alphabets and heights, and the decidable side of each threshold. The all-start clause of Theorem A follows the Kurtz–Simon pattern of a robust trial-bound machine (Stage 2, M9).

**[P] Source lemma.** Use nonnegative registers, increment, branch on zero with decrement on the positive outcome, goto, and halt. For two registers, point halting is c.e.-complete even with a fixed interpreter. Termination from **every label and both arbitrary register values** is $\Pi^0_2$-complete.

[P] Proof. For completeness, a Turing tape is two stacks and a finite control symbol. Store each stack as a base-$b$ integer with nonzero digit codes, top least significant, and zero for empty. Pushing multiplies by $b$ and adds a digit. Popping divides with remainder by counting modulo $b$ in the control. Both use a cleared transfer register, a loop decrementing the source to zero, then a reverse transfer. Empty reads supply blanks. This simulates any effective predicate, including an interpreter on encoded inputs. Halting on input is c.e.-hard by searching witnesses for an arbitrary decidable $R(e,j)$. Totality on inputs is $\Pi^0_2$-hard by the same search for $R(e,i,j)$ for each $i$. The upper bounds follow by bounded simulation.

[P] To ensure robustness for arbitrary initial configurations, first allow finitely many registers. Keep an input $i$ and a trial bound $b$. At the head of a trial clear scratch, copy $i,b$ by transfer and restoration, initialize the simulated program on the copied input, and run at most the copied bound of low-level instructions. Test halt also at the endpoint. On timeout increment the retained bound and restart. No simulated instruction touches the retained pair or writes the clock except for a guarded countdown. From any internal label, clearing, copying and restoring loops finish because each drains a distinct source and the straight-line increments are finite. An arbitrary simulation label reaches halt or the trial head in finite time, since a clock tick precedes each further instruction. Thus a corrupted first trial can at worst choose a different finite input and bound. Totality gives termination thereafter. Conversely a missing witness gives an infinite run from a clean head.

[P] Compile finitely many registers $r_i$ into $A=\prod p_i^{r_i}$ with scratch $B$. At instruction boundaries clear $B$ and replace zero $A$ by 1 (test with restoration). Multiplication by a fixed prime drains $A$ into $B$ in groups of $p_i$ outputs, then transfers back. Division drains $A$ counting modulo $p_i$, putting one in $B$ per complete group. A zero remainder copies back the quotient, otherwise restore by multiplication and adding the remainder. All interior loops terminate from arbitrary values by the same draining argument. Stray prime factors at a boundary are inert. This proves robustness for two registers and also gives the fixed interpreter, with ordinary computable input encoding. Unconditional jumps can be left as such. A final drain of both counters is allowed. This proof does not rely on identifying ordinary halting with mortality.

### 121.2 Three slopes and all positive starts

**[P] Theorem A.** The alphabet $2,3/2,1/3$ suffices for c.e.-complete HIT and $\Pi^0_2$-complete ALL.

[P] Proof. Let $N$ be the number of final labels including auxiliaries. Use the unique coordinates
$$
 x=N(t-1)+i,\qquad 1\le i\le N,\quad t\ge1.
$$
At a machine label interpret the registers as $v_2(t),v_3(t)$. A change $t\mapsto(a t+c)/d$ with destination $j$ has numerator offset $Nc+d(j-N)-a(i-N)$ in the rule on $x$. The table modulo $6N$ sees $i,t\bmod6$. There is no decoding of the cofactor to recover the label.

| Operation | Word, applied left to right, $A=2,B=3/2,C=1/3$ |
|---|---|
| [P] add 1 to register 2 or 3 | $A$ or $AB$ |
| [P] subtract 1 from register 2 or 3 | $BC$ or $C$ |
| [P] no change | $ABC$ |

[P] The initial label tests divisibility before choosing a word. Use private continuation labels for each word. All divisions are exact along its intended path. At an intermediate label use the ceiling of the prescribed product to cover arbitrary entries. This is an affine correction on each residue and never produces zero. Every auxiliary drains to a machine or cleanup label after a bounded number of steps. Reserve label 1 exclusively for cleanup. Here $BC$ with floor at $B$ and ceiling at $C$ gives $t\mapsto\lceil t/2\rceil$, so even the unused cofactor disappears. The terminal machine state is replaced by entry into cleanup. Thus no nonhalting faithful path can touch 1, and mortality makes every start visit it. The source lemma proves both degrees. The three exponent vectors have rank two and sum zero. Three is minimal **for a multiplicative word dictionary containing both coordinate vectors and their inverses**, since two vectors cannot positively span the plane.

**[P] Theorem B.** With all slopes powers of one fixed prime $p$, including negative powers and arbitrary compatible offsets, HIT and ALL are decidable. In particular height 3 is optimal for the affine problem.

[P] Proof. Write the log-slope increment of each class as an integer $e$. For each residue compute a partial summary of the first moment the cumulative exponent becomes negative, giving its time and exact affine map. Before that moment the current residue is determined by the starting residue because a change by $m$ propagates as $m p^h$ with $h\ge0$. To construct a summary, take the first step. If its height is nonnegative, call the summary at the new residue, adding its strictly negative final height, and repeat until negative. Abandon the attempt if a required summary is still missing. Iterate from the empty set to saturation. There are finitely many entries and at most $1+\max(0,e)$ calls per attempt. Each successful entry is exact by composition. Any actual finite first passage is discovered by induction on its duration, since the constituent passages are shorter. One may evaluate each affine expression at the least positive representative to get the next residue. This works even when a coefficient has a large denominator after the final drop.

[P] If all entries exist, summary maps are contractions $x\mapsto \alpha x+\beta$ with $\alpha\le1/p$. Above a computable threshold they strictly decrease, and a sufficiently large initial interval is invariant at summary times. Check its finitely many starts by iteration, including the interior of each summary. If any entry is missing, ALL fails because for every lift by $km,\ k>0$, the distance from the least representative's trajectory is always at least $km$. For HIT follow known summaries, detecting repetition or a missing entry. From a missing entry, take its initial step and all successful calls up to the first missing call. This gives a deterministic edge between missing residues of net height $\ge0$, with a finite recorded itinerary. The ensuing finite graph eventually cycles. At a repeated residue the return has slope $\ge1$ and maps the full positive progression into itself. Its value at the minimum is at least that minimum, so iterates are nondecreasing. All intermediate phases are increasing affine functions of the entry. Thus if a first circuit misses 1, later ones cannot hit. This also decides a different fixed target by checking each phase of a return. A constant progression is tested once, and a strictly increasing progression is iterated up to the target.

### 121.3 Homogeneous coding and the obstruction to ALL

**[P][R: attribution] Theorem C.** With only primes 2 and 3, homogeneous tables already give universal HIT and $\Pi^0_2$-complete designated totality. They never satisfy ALL. (Stage 2, E4: homogeneous universality as such is Conway's. The content of C is that slope support $\{2,3\}$ suffices once the label is read through an outside prime of the modulus.)

[P] Proof. Choose $P=5^h$, $L=4\cdot5^{h-1}$ large enough to number labels $0,\ldots,s-1<L$, with 0 the drained halt. The order of 2 modulo $P$ is $L$, since $2^4-1=15$ and each fifth power raises its 5-adic valuation by one by the binomial formula. Fermat's theorem or counting units gives $3^L=1\bmod P$. Encode
$$
 E(i,u,v)=2^{Lu+i}3^{Lv}.
$$
The label is read as $2^i\bmod P$. For a branch changing the registers by $a,b\in\{-1,0,1\}$ and jumping to $j$, multiply by $2^{La+j-i}3^{Lb}$. The tests are $2^{L+i}\mid x$ and $3^L\mid x$. A common modulus $P2^{L+s-1}3^L$ suffices. Use identity for unknown tags or failed divisibility by $2^i$, and require exact divisibility by the reduced denominator in every case. Drain both registers before label 0. This proves each step and the converse by induction, including the unique code 1. Yet the factor prime to 6 never changes, so e.g. every start divisible by 5 misses 1. The same obstruction applies to *any* fixed finite homogeneous prime support using an outside prime.

[P] For a fixed height and fixed modulus there are only finitely many homogeneous tables, so a bounded-modulus family cannot give a many-one complete **index set of such tables alone**. This observation does not decide a fixed table's variable-start problem. A homogeneous universal point table here must have $6\mid m$, since otherwise one exponent cannot decrease. In the latter case it is monotone, bounded by its target exponent on candidate paths. For each value up to this bound the other exponent is a one-counter walk with eventually periodic decisions, decidable by detecting a cycle of residue states above the threshold and accelerating its net displacement. If $m$ has no outside prime, in the deep interior both exponents saturate the tests and the step is constant. The strip argument below then also gives decidability at any height. Thus $m\ge30$ for this form of universality. [H] The smallest fixed universal modulus is not determined here. Modulus for one coding scheme, minimum height, and minimum modulus over all encodings are distinct optimizations.

**[P] All starts with a halting set.** In C, if a target may be a supplied union of residue classes, all-start reach of that set is $\Pi^0_2$-complete. Include the malformed tags, inputs with $v_2(x)<i$ at tag $i$, and the terminal tag. On every other input the two counters $\lfloor(v_2(x)-i)/L\rfloor,\lfloor v_3(x)/L\rfloor$ follow the exact machine. The remainder digits stay fixed, the new tag follows by multiplication modulo $P$, and the divisibility tests are exact. Every nonterminal configuration has a clean representative. The source lemma applies. This separates the use of a terminal **label** from the impossible all-start singleton target.

### 121.4 The homogeneous height threshold

**[P] Theorem D.** Homogeneous HIT at height at most 3 is decidable, for arbitrary modulus.

[P] Proof. Fix the prime-to-6 cofactor, rejecting a different target cofactor immediately. Write the varying exponents as $(u,v)$ in the first quadrant. At height 3 the nonzero moves are
$$
 \pm(1,0),\quad \pm(0,1),\quad \pm(1,-1).
$$
Write $m=2^i3^j M$, $(M,6)=1$. When $u,v\ge B$ with $B>\max(i,j)$, the vector field is doubly periodic. A square period $P\ge5$ can be any sufficiently large common multiple of the unit orders modulo $M$. In each side strip the decision for fixed small coordinate is periodic in the other above $B$, by CRT, increasing $P$ to include the orders of 3 modulo $2^i$ and 2 modulo $3^j$.

[P] Extend the interior field periodically to the plane. Its finite torus graph is functional and drawn on a triangular grid. Directed simple cycles of nonzero displacement are embedded circles, and distinct cycles are disjoint. A backtrack or a loop has displacement zero. Thus all nonzero displacements are parallel. Indeed on the torus the signed intersection of two closed polygonal walks of windings $(r,s),(r',s')$ is $rs'-sr'$. One elementary derivation is to replace diagonals by grid sides, then commute adjacent horizontal and vertical steps by sweeping a square. Signed crossings with a generic small perturbation of the second walk do not change, since crossings of a square boundary cancel. Cancellation of opposite steps reduces to coordinate circles for which the formula is immediate. Disjoint compact curves have zero intersection. This is the one place where height 3 matters.

[P] Here are algorithmic details of the reduction to strips. Include the target in the bounded corner by enlarging $B$. In the interior, follow at most $P^2$ transient steps and then a periodic path, stopping at the first exit. For each phase of a cycle, coordinates on successive repetitions are linear in the repetition number, so the first exit or its absence is computable. With no exit the target is missed. On a strip write a point as (side, bounded coordinate, large coordinate $t$). Take one step, accelerating the interior portion until the next strip visit. For all sufficiently large $t$ this gives a finite set of cases.

* [P] The initial step, transient and one full circuit have bounded displacement. If the smaller coordinate drops below $B$ then, the strip map adds a constant to $t$. If that coordinate has negative net drift it also drops within boundedly many circuits, since its initial value is bounded.
* [P] Otherwise only negative drift in the large coordinate can cause an exit. In that case the first exit at each eligible phase uses a ceiling of $(t+c)/b$, where $-b<0$ is this drift. Refine by $t\bmod b$ and compare the finitely many phases. Zero transverse drift gives a bounded landing. Positive transverse drift $a$ gives an opposite-strip landing $t'=(a/b)t+c'$, rational constants known exactly. All assertions are effective by comparing these affine formulas and increasing the cutoff. With no eligible exit declare failure.

[P] If there are opposite-strip crossings, the displacement direction has opposite signs. Parallelism gives the same ratio in a given direction and its reciprocal on return. Weight the two large coordinates by positive integers so the weighted coordinate $w$ has **unit** slope at either crossing. With no crossings use unit weights. Thus far from the corner the map is a bounded landing, failure, or an integer translation in $w$, selected by a finite state and $w$ modulo a common period (include the weights). Repeat states with equal residue give a translation cycle. Nonnegative net change repeats forever above the cutoff, and negative net change can be accelerated to the first cutoff crossing. Record visits to the finite low region and detect repeats. This terminates and decides HIT. The same proof with wider boundary strips handles arbitrary finite jumps whenever the interior displacements are parallel, in particular a constant interior. ∎

**[P][R] Theorem E.** Allowing also $4,1/4$ suffices. In fact only axis moves $\pm(1,0),\pm(2,0),\pm(0,1)$ and identity are needed. The minimum homogeneous height on these two primes is 4.

[P] Proof, address space. Choose an odd prime $\ell>3$ as large as needed. There exist distinct primes $p,q>3$, both 1 modulo $\ell$, with
$$
 2^{(p-1)/\ell}\ne1,\quad3^{(p-1)/\ell}=1\pmod p,
 \qquad 3^{(q-1)/\ell}\ne1,\quad2^{(q-1)/\ell}=1\pmod q .
$$
[R] The only prime-existence input is [Lenstra, *The Chebotarev Density Theorem*, §2 and Theorem 3.1](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf). It supplies infinitely many unramified rational primes with a prescribed conjugacy class in a finite Galois extension, with Frobenius acting by the residue power.

[P] Apply it to the splitting field of $(X^\ell-2)(X^\ell-3)$. Over $\mathbb Q(\zeta_\ell)$ its group embeds in $\mathbb F_\ell^2$ by the two root twists. A proper subgroup would annihilate a nonzero linear form, placing $2^{i/\ell}3^{j/\ell}$ in the cyclotomic field for a nonzero pair modulo $\ell$. Taking norms and 2- and 3-valuations would give $\ell\mid(\ell-1)i,(\ell-1)j$, impossible. Choose the two axis twists. Conjugation preserves their zero and nonzero coordinates, and Frobenius fixes the roots of unity, so the stated tests follow by reduction away from $2,3,\ell$. Searching by trial division therefore terminates. Raising $x=2^u3^v$ to the indicated powers and using two length-$\ell$ lookup tables gives exactly $(u,v)\bmod\ell$.

[P] Proof, routing. Encode label $s$ and counters $U,V$ at
$$
 (u,v)=(x_s+\ell U,y_s+\ell V).
$$
The following layout describes the whole compiler. All coordinates are integers inside the fundamental square unless a winding is explicitly requested. Take widely separated central columns $x_s$ with dedicated input columns $c_s=x_s-4$, and distinct central rows $y_s$ spaced by at least five. For each directed branch $e:s\to j$ with increments $a,b$, reserve a private column $B_e$ to the left of all these pairs if $a=-1$, to their right otherwise. Reserve a private row $R_e$ below all $y_s-1$ in numerical value if $b=1$, above all $y_s+1$ otherwise. All reserved columns, including column 0, are at least three apart cyclically. Finitely many rows and columns suffice, so increase $\ell$ in advance. Regard increasing coordinates as positive.

1. [P] At the label choose the branch by the exact threshold tests $2^{\ell+x_s}\mid x,\ 3^{\ell+y_s}\mid x$ as needed. Move vertically one unit to one of $y_s\pm1$, different for the two outcomes. Move horizontally to $B_e$ without winding.
2. [P] Move vertically to $R_e+\ell b$, then horizontally to $c_j+\ell a$ on the translated row. Each long segment has absolute length less than $\ell$ by the choices of side. Move vertically from the landing row to $y_j$ within its translated square and horizontally along the short entry to the target.
3. [P] All horizontal runs skip **every** reserved column strictly between their endpoints by a two-unit jump. The spacing makes this possible. Horizontal rows are private except for identical merged entry tails. Vertical runs on an input column always move toward its label row, so even arrivals from opposite sides agree wherever they share a vertex. Each private column has only one run, and choice columns have just the two unit exits. Thus the instruction at each used address is single-valued after the zero test. Projecting modulo $\ell$ cannot create a second visit within a winding segment. Negative windings occur only for a positive counter, so no move leaves the quadrant.
4. [P] After a drained halt route once more with zero increments to input column 0 and row 0, omitting the final short entry. No other path visits the origin. Use identity there and on unused or nondecodable addresses. Require divisibility for any division, defaulting to identity if necessary on malformed inputs. A period $pq\,2^{\ell+\max x_s}3^{\ell+\max y_s}$ covers all tests.

[P] Each program edge costs a bounded number of steps depending only on the program. Induction gives exact simulation and reach-1 equivalence. In particular the additional prime factors used to **read** the address never appear in a slope. This also explains why the triangular-grid lower bound need not survive a single extra jump length.

[C] `machines.py` transfers $U$ into $V$ by decrement/increment pairs, takes a zero branch, drains $V$, then takes the halt branch. On $0\le U<10,\ 0\le V<6$ it checks all $3U+V+2$ source transitions per input, 1,080 in total. The three encodings use respectively modulus 66 (11 labels), modulus 25,920 with $L=4$, and the grid $(\ell,p,q)=(101,529847,64439)$ with 896 used addresses and 183,810 microsteps including exits. The affine test also starts from each integer 1 through 1,000. For $(3,1)$ as **register values**, the affine checkpoints are
$$
255,124,387,190,585,289,882,884,290,92,26,4,1 .
$$
In the direct example the largest tag is 3 and only tag 1 needs the 2-decrement test, so $5\cdot2^6\cdot3^4$ suffices. The tests are on integer encodings, with the branch chosen from the modulus. No claim about arbitrary programs is inferred from the test. (Stage 2, M3) The executable grid rule implements only the decodable used addresses. On inputs carrying an outside-prime cofactor it may meet an unused address or an impossible division, where the paper rule is the identity. Such inputs never reach 1, and no fault occurs on cofactor-free inputs.

[P] The general implementation in `compiler.py` exposes `compile_machine(instructions, homogeneous=False)`. Rows are numbered from 1 and label 0 requests termination. An instruction names the register by its prime. For example the transfer machine is `[('-2',2,3), ('+3',1), ('-3',3,0)]`. A decrement takes its second destination on zero. The result is a modulus, a lazy function of a residue returning the triple (numerator, offset, denominator), and an encoder of (label, first counter, second counter). In homogeneous mode this version inserts two drain labels even if the source already drains. They are separate from the terminal tag.

[C] The additional driver in `compiler.py` checks each of the two modes on all 729 ordered pairs of legal instructions over two nonterminal labels and halt, including arbitrary jumps and both zero outcomes. Both initial labels and both counters in {0,1,2} give 13,122 exact one-instruction checks per mode, with cleanup checked on each transition to halt. This exercises nonhalting programs without treating a step cutoff as a termination decision.

### 121.5 Pure halving

[P] In §§121.5–6 the even rule is always $x/2$ and every odd slot modulo $2D$ uses $(a_i x+b_i)/2$ with $a_i$ positive odd and $b_i$ odd, subject to positivity.

**[P] Theorem F (programming normal form).** Suppose a finite controller reads $u\bmod M$, $u\ge0$, and updates state and register by
$$
 (s,u)\longmapsto(j,(a u+c)/2^e),\quad e\ge1,\quad a>0\text{ odd}.
$$
All branch outputs must be integral and nonnegative, and the table is finite. There is a pure-halving table with exactly these odd numerators that simulates it at consecutive odd visits, preserving HIT to $(0,0)$ and ALL. It works with constant $a=3$.

[P] Proof. With $S$ states let $L=2S,\ i_s=2s+1,\ x=L u+i_s$. Use modulus $LM$, refining $M$ by powers of 2 if convenient. On this slot take
$$
 b=Lc+2^e i_j-a i_s,\qquad T(x)=2^{e-1}(L u'+i_j).
$$
The remaining $e-1$ steps are compulsory halvings. No other odd point intervenes, every odd number decodes, and every positive even start reaches its odd part. To implement a halt state, use state 0 with $u'=\lfloor a u/2^e\rfloor,\ 2^e>a$, realized by finitely many choices of $c$. Conversely for general odd alphabets containing 1 the pure-halving table is itself a one-state program in $u=x-1$ with update $(a u+a+b-2)/2$, including the even rule $a=1,b=0$.

[P] Consequently the general pure-halving problems with and without the product restriction $\prod_{\rm odd}a_i<4^D$ are many-one equivalent for both HIT and ALL, where $2D$ is the modulus. Pad by dummy states of numerator 1 sending $u$ to $\lfloor u/2\rfloor$ at state 0. The old product is unchanged as $D$ grows. If the old ALL is true, every dummy lands in its basin, and an old counterexample remains a counterexample. The reverse reduction is inclusion. This is global product drift, not necessarily the frequency-weighted drift of a non-Haar component.

[C] `halving/test.py` checks constant numerator 3, modulus 24, offsets in increasing odd order
$$
1,-7,5,-17,7,-21,-11,-7,-7,-5,7,-9.
$$
State 0 contracts by $\lfloor3u/4\rfloor$. State 1 goes to 2 on odd $u$ and 0 on even $u$, with $\lceil3u/2\rceil$. State 2 uses the state-0 update, going to 1 on odd $u$, otherwise 2. All 12,288 macros for $0\le u<4096$ pass. The actual orbit from state 1, value 17 is
$$
105,161,238,119,174,87,127,182,91,134,67,98,49,74,37,50,25,38,19,26,13,14,7,2,1 .
$$
It fails joint Haar. [H] Neither this program nor the normal form establishes universal computation with one such register.

**[P] Theorem G (pointwise delay).** Put $Q=\max(2,\max a_i)$ and $B=\max|b_i|$, counting the even branch. If $T^k x=(u x+v)/w$, $w>0$, integers $u,v,w$, then
$$
 |wA-2^k u|x\ \le\ wBk Q^{k-1}+2^k|v|,\qquad A=\prod_{j<k}a_j .
$$
[P] Proof. In $2^kT^k x=A x+C$, each offset term is bounded by $B Q^{k-1}$. Cross multiply. Since $A$ is odd, $k>v_2(w)$ makes the left coefficient at least one. In particular every exact positive-delay transition with fixed coefficients and odd denominator costs $\Omega(\log x)$ as $x$ grows. This applies to returning to $x$ itself. No injective configuration simulation of **all** two-counter programs with bounded positive delay exists, even with arbitrary codes and data-dependent choices within the bound. The two-label increment then decrement loop already gives infinitely many distinct periodic codes. Equivalently a given length $k$ has at most $D2^k$ possible periodic points, one per starting class modulo $D2^k$, since no composite has slope one. This argument also excludes a bounded-delay input-independent model with infinitely many bounded-period configurations. It leaves history tapes, noninjective observations and unbounded return times outside its scope.

[R] Dossier #4 (§4 of [`rcwa-haar-entropy-classification.md`](rcwa-haar-entropy-classification.md), Stage-2 certified), Theorems C, R and R′, already treats the fixed-$3$ multiplier cone and branch-determined periodic control. Its A4 amendment is important. [P] For mixed odd slopes too, repeating a fixed length-$k$ word $N$ times forces $2^{kN}\mid (2^k-A)x-C$, by iteration around the rational fixed point. Thus an eventually periodic branch itinerary forces eventual periodicity of the values. Control labels alone need not determine that itinerary.

### 121.6 Joint Haar and the size of an encoding

[P] Write $D=2^v m_0$, $m_0$ odd and $\mathcal G=\mathbb Z_2\times\mathbb Z/m_0$. Each edge $i\bmod 2D$ maps by $i+2Du\mapsto T(i)+D a_i u$ onto a whole cell modulo $D$, bijectively in the free dyadic coordinate. Every cell has exactly one incoming even edge. Hence product Haar is preserved exactly when the odd-slot map $i\mapsto T(i)\bmod D$ is a permutation. Each output then has exactly two preimages on $\mathcal G$. This need not hold on the positive integers.

[R] These are Dossier #16 Theorem 99.1 and the setup for Theorems 99.2–99.3 in [`mixed-haar-prime-support-and-multiplicative-weights.md`](mixed-haar-prime-support-and-multiplicative-weights.md) (Stage-2 certified). In particular 99.2 embeds any joint table on $h\mathbb Z$ for odd $h\ge3$, preserving its odd product and increasing $D$ to $hD$. Its example at $D=3$ embeds the 5 law. [P] The complement is invariant since the scaled slots already fill the scaled cells and even halving preserves divisibility by $h$. Thus this operation can preserve a designated hit with target scaled, but **always destroys ALL**. A disconnected cell graph already precludes any one target being reached from all starts.

**[P] Theorem H.** In a joint table the set avoiding $E$ consecutive even steps forever has exact Hausdorff dimension $\log_2\lambda_E$ in the product space with cylinders modulo $D2^n$ of diameter $2^{-n}$, where $\sum_{j=1}^E\lambda_E^{-j}=1$. For $E=1$ take $\lambda_1=1$. Positive integer survivors through $X$ number $O_{D,E}(X^{\log_2\lambda_E})$.

[P] Proof. Reverse uniqueness (Dossier 16 Theorem 99.3(1)) follows by recovering one of the two inverse edges from the parity and terminal cell, and lifting successively. Every pair consisting of $n$ bits and a terminal cell specifies one class modulo $D2^n$. If $w_n$ counts words avoiding $0^E$, there are exactly $D w_n$ classes at the finite test. Splitting at the first 1 gives $w_n=\sum_{j=1}^E w_{n-j}$ for $n\ge E$, with $w_n=2^n$ for $n<E$. Dividing by $\lambda_E^n$ bounds the ratio above and below by positive constants by convex averaging. Covering gives the dimension upper bound, and $2^n\asymp X$ the integer bound. For the reverse inequality concatenate independent words $0^{j-1}1$ with probabilities $\lambda_E^{-j}$. Each prefix has mass at most $\lambda_E^{E-1-n}$. Lift the length-$n$ distributions by choosing a representative with fixed terminal cell per word. A subsequence converges on all cylinders by diagonal extraction, defining a measure supported on survivors. Each input cylinder determines the prefix, so the same mass bound holds there. Summing over covers proves the lower bound. No integer lower bound follows.

[P] Any positive-density set of codes forbidding a fixed block forever contradicts the same count with disjoint blocks. Compiler F forces bounded odd gaps on all odd starts, so cannot be joint. Directly, the odd-source Haar mass mapping into $2^E\mathcal G$ must be $2^{-E-1}$ since even sources supply half. This also explains the all-even cycles in every nonempty closed finite congruence set of 99.3(3). For an arbitrary progression, a finite occurrence on the positive-mass dyadic ball and compatible odd register lifts by CRT to the progression. Thus arbitrarily long even runs occur in the closed set, so a class repeats. [R] The sharper sparsity conclusion of 99.3(4) for injective first returns requires a **negative component**. [H] These obstructions leave sufficiently sparse encodings open.

[C] `halving/blocks.py` checks six joint tables for $1\le n\le11,\ 1\le E\le5$, including the $D=3$ example. It verifies all pairs are distinct and gives $w_{11}=1,233,927,1490,1793$ respectively.

### 121.7 General residue-wise affine Haar maps

[P] Here the space is $Z_m=\prod_{p\mid m}\mathbb Z_p$, $m\ge2$. Call $a_*=\prod_{p\mid m}p^{v_p(a)}$ the watched part of a reduced numerator. On an $m$-class the image is a coset of measure $d/(ma_*)$, because the free variable is multiplied by $ma/d$. The branch contributes constant density $a_*/d$ there. Thus Haar preservation forces $a_*\le d$ on each branch.

**[P] Theorem I.** HIT and ALL are decidable if all numerator primes are watched, or if the map is invertible modulo null sets. For homogeneous Haar tables HIT is decidable without either condition.

[P] Proof. With all primes watched, slopes are at most one. A slope-one branch translates onto an entire residue and exhausts its density. A cycle of such residues has a return translation by a nonnegative multiple of $m$, by positivity at the least representative. All phases have slope one, and large starts on the cycle rule out ALL. HIT there is a finite set of arithmetic progression tests. Outside such cycles, within $m$ steps there is either entry or a strict contraction. Thus $T^m x\le\rho x+C$ for nonentering runs, with computable $\rho<1,C$ by enumerating words with at least one contraction. The trapping argument in B applies.

[P] For invertibility, overlaps of image cosets of positive measure are impossible, so $a_*=d$ and reducedness gives $d=a_*=1$. Residues are permuted. Return on each progression is increasing affine with integer slope at least one and sends its minimum at least to itself. This gives the same decision procedure and rules out ALL. Reversible computation alone cannot deliver universality via globally invertible Haar tables here. In the homogeneous case write $x=w u$ with $w$ its watched part. Then $w'=w a_*/d\le w$ and $u'=u a/a_*\ge u$. Until hitting a target $y$ one need only search $w\le w_0,u\le y$.

**[P] Theorem J (a quantifier boundary).** There is an affine Haar table with every slope strictly below one and every positive integer reaching 1, yet deciding whether a supplied progression contains a point eventually hitting a fixed **different** integer is c.e.-complete. With a program parameter, every designated input progression having such a point is $\Pi^0_2$-complete. On specified non-diagonal points of $Z_m$ the same construction simulates indefinitely with a clopen halt target.

[P] Proof. Include root label 1, drained halt $H\ne1$ and working labels, for $N$ labels with $7\nmid N$, padding if necessary. Let $e_1=0,\ e_i=1$ otherwise. Write $x=N(t-e_i)+i,\ t\ge e_i$. Choose $L=5^a>100N,\ P=216L,\ m=NP$. On operating labels with $L\mid t$ run one step, choosing by $z=t/L\bmod6$,
$$
 t'=\alpha(t/L),\qquad \alpha\in\{1,2,3,1/2,1/3\},
$$
with the intended new label. Other branches, including $H$, are fillers. The external prime 7 marks a filler permanently.

[P] For each output label partition its coordinate into 36 cells $7w\bmod36,\ e_j\le w\le e_j+35$. In units $1/(6L)$ of density each needs $6L$. Each simulation class $t\bmod6L$ maps with stride $h=6\alpha\mid36$, so spends $h$ units in each covered cell. At most $108N$ units in any cell are spent. Split all unused classes into individual slots $t\bmod P$ and assign each to one residual unit using
$$
 j,\quad t'=7(36\lfloor(t-e_i)/P\rfloor+w).
$$
The stride $252$ has watched part 36, so this spends one unit. Total residual demand equals available slots by integration. First send every minimal representative $t\le252$ to $(j,w)=(1,0)$, possible since $6L-108N>253N$. Assign remaining slots lexicographically. These maps are affine on the source residues, and conditional uniformity on the cosets proves Haar. Simulation slopes are $\alpha/L$, fillers $7/(6L)$. Each step decreases $t$ unless at the root, by the assignment at small representatives and $252(k+1)<Pk$ for $k\ge1$. At $t=0$ only the root is legal. (Stage 2, M10) At the root label every class is a filler, and its small representatives are sent to $t'=0$. Hence $t$ strictly decreases at every step unless $x=1$, which is fixed, and every positive integer reaches 1.

[P] Put $t=L^k2^u3^v$ in the start label. While there is fuel the valuations follow the machine. The point $y=H$ means $t=1$ there. With drained halt it is reached exactly when the machine halts after $k$ instructions, since any filler introduces divisibility by 7 permanently. For general $t$ in the progression $v_2(t)=u$ in the start label, first clear the second counter in the simulated program. Before a filler, the interpreted input is always $u$. A hit implies halting and a halting computation supplies a suitable $k$ with $v=0$. Use the interpreter from the source lemma, with designated $u$'s its computable input codes. The upper bounds are direct existential search and universal-existential search.

[P] Finally choose the 5-component of $t$ zero and every other component $2^u3^v$. This is a computable tuple, with $L\mid t$ perpetually and the intended valuations at 2 and 3 until $H$. A hit on the **label** is exactly halting. The set of such starts is Haar-null. No positive diagonal integer has that infinite fuel.

[C] `haar/check.py` checks $N=5,L=625$, the transfer-and-drain example with operating labels 2–4 and halt 5. All 675,000 classes give density one on the refined $5\cdot1296$ cells. The script checks descent at minimum representatives and slope bounds, then 1,260 finite-fuel seeds with exactly 60 hits of 5 at $k=3u+v+2$. The arbitrary-input version adds a clear instruction, whereas this example retains both input registers.

[R] [Lagarias, *The 3x+1 problem: an overview*, §8, Research Problem (arXiv:2111.02635, p. 21)](https://arxiv.org/pdf/2111.02635) asks about an ergodic relatively-prime-type universal function with an undecidable integer pair iteration problem. [P] J uses neither that target quantifier nor that class restriction. A supplied integer pair for its strictly contracting table is decidable by ordinary bounded orbit search. The non-diagonal extension also cannot substitute for an integer start.

#### Conway–Collatz frontier

| Table family | Single specified positive start | All positive starts reach 1 |
|---|---|---|
| [P] Affine, one prime in slopes | decidable | decidable |
| [P] Affine, $2,3/2,1/3$ | c.e.-complete | $\Pi^0_2$-complete |
| [P] Homogeneous, height $\le3$ | decidable | always false |
| [P][R] Homogeneous, support 2 and 3, height 4 | c.e.-complete | always false, designated totality complete |
| [P] Pure halving, odd numerator 1 | decidable by contraction | decidable |
| [H] Pure halving, odd numerator 3, or 1 and 3 | open here | open here |
| [P][H] Arbitrary odd numerators | negative product leaves degree unchanged, degree unresolved | same |
| [P][H] Joint Haar, either product sign | bounded odd gaps force sparse codes, universality unresolved | disconnected implies false, connected unresolved |
| [P][H] General Haar on $Z_m$ | I gives decidable subclasses, J separates progression search, remaining class unresolved | undecidability unresolved beyond I |

[P] These reductions give no decision about the reference assertion.

---

## Part II · Continent 122 (Test 151) — The coding automorphism

### 122.1 Orientations, sections, portraits

[P] Put $\pi=2,\ A=a$ on $\mathbb Z_2$, with $a,d$ odd and $a=3,5$ in the applications. On $\mathbb F_2[[z]]$ put $\pi=z,\ A=1+z$, and read $d$ as a bit polynomial with constant term one. Use the conditional rule $T(x)=x/\pi$ at bit zero, $(Ax+d)/\pi$ at bit one. Bits are written least significant first. Let $\Phi(x)$ have digits $T^i(x)\bmod\pi$, and write $\Psi=\Phi^{-1}$. The identification between boundaries is by digits alone. In particular $\tau$ always adds one **with binary carries**.

[P] If inputs first differ at $m$, their first $m$ branches agree, the difference loses exactly one valuation per step, and their next bits differ. Thus all finite reductions are bijective and the inverse limit is an isometry onto the boundary. With $\sigma$ deleting the first digit,
$$
 T=\Psi\sigma\Phi,\qquad
 \Psi(w)=-d\sum_{j\ge1}\pi^{i_j}A^{-j},
$$
where $i_j$ enumerates the one positions starting with $j=1$. This follows by composing $y\mapsto\pi y$ and $y\mapsto(\pi y-d)/A$, with the tail converging to zero. [R] [Bernstein–Lagarias, *The 3x+1 conjugacy map*, Canad. J. Math. 48 (1996)](https://websites.umich.edu/~lagarias/doc/bernstein.pdf) call our inverse their $\Phi$. The series is their (1.6) in §1, and (4.2) in §4 for the $ax+b$ case (Stage 2, E1). Inversion preserves cycle sets, orders and signs.

[P] For a word $w$ of length $m$ use its canonical truncation. The portrait of a tree automorphism $g$ is the digit $[g(w)]_m$, since the appended bit was zero. The two images of siblings always differ in this bit. Let $b_i=[\Phi(w)]_i,\ k=\sum_{i<m}b_i$. Exact portraits are
$$
 p_\Phi(w)=\left[\frac{A^k w+d\sum_{i<m} b_i\pi^i A^{\sum_{i<j<m}b_j}}{\pi^m}\right]_0,\qquad
 p_\Psi(w)=\left[-d\sum_{i_j<m}\pi^{i_j}A^{-j}\right]_m .
$$
[P] The first formula expands $T^m(w)$. For a nonrecursive version take the unique length-$m$ word $b$ satisfying $-d\sum\pi^{i_j(b)}A^{-j}\equiv w\bmod\pi^m$, equivalently sum the digit over all $b$ satisfying that congruence. In the carry-free law the inverse digit is the sum modulo 2 of $[d z^{i_j}(1+z)^{-j}]_m$ with coefficients $\binom{j+h-1}{h}\bmod2$ at degree $h$ of the inverse power.

[P] The section is defined by $g(w+\pi^m y)=g(w)_{<m}+\pi^m g|_w(y)$. The same expansion gives
$$
 \Phi|_w(y)=\Phi(A^k y+T^m(w)),\quad
 \Psi|_w(y)=\frac{\Psi(w)-\Psi(w)_{<m}}{\pi^m}+A^{-\operatorname{pop}(w)}\Psi(y).
$$
For the eight laws here, taking all-one words distinguishes infinitely many inverse sections by their slopes after $\Psi$, since $A$ has infinite multiplicative order. Finite-state invertible transducers have finite-state inverses by exchanging input and output labels at each state. Thus neither map is finite-state, including in characteristic two.

### 122.2 Signatures and level transitivity

[P] Denote $s_j(g)=\sum_{|w|=j}p_g(w)\bmod2$. From $p_{gh}(w)=p_h(w)+p_g(h w)$ these are characters. A swap at depth $j$ exchanges $2^{n-j-1}$ pairs on level $n$, so the sign there is $(-1)^{s_{n-1}}$ for $n\ge1$. Both inverse maps have the same sequence. Single-vertex swaps generate the finite group by successively correcting levels, all swaps at a fixed depth are conjugate, and these characters separate the corresponding generators. Thus the abelianization is exactly one binary coordinate per level. Passing to the limit gives the continuous abelianization and Frattini quotient since it has exponent two.

[P] For integers let $c=(a+d)/2,\ b=(a-1)/2,\ t=\tau,\ M(x)=ax$. With parentheses indicating sections and $\epsilon$ the root swap, using rightmost-first composition,
$$
 t=(1,t)\epsilon,\quad M=(M,t^bM),\quad \Phi=(\Phi,\Phi t^c M).
$$
Here $1$ in a group denotes identity. Hence $s_j(t)=1,\ s_0(M)=0,\ s_{j\ge1}(M)=b\bmod2$. For the parity map $s_0=0,\ s_1=c,\ s_{j\ge2}=c+b$ modulo 2. For the function field let $U(x)=(1+z)x,\ f(x)=x+1$ with polynomial addition. Then $U=(U,fU),\ f=(1,1)\epsilon,\ \Phi=(\Phi,\Phi B)$, $B(x)=Ux+(1+z+d)/z$. A translation by a power series has constant portrait at each depth, so contributes only its root digit. Therefore $s_1=1+[d]_1,\ s_2=1,\ s_{j\ge3}=0$.

| [P] map | $s_0,s_1,s_2,s_3,\ldots$ | signs eventually |
|---|---|---|
| $3,+1$ and $3,+5$ | $0,0,1,1,\ldots$ | odd from level 3 |
| $3,-1$ | $0,1,0,0,\ldots$ | even from 3 |
| $5,+1$ | $0,1,1,1,\ldots$ | odd from 2 |
| ff 1 and 13 | $0,1,1,0,0,\ldots$ | even from 4 |
| ff 31 and 35 | $0,0,1,0,0,\ldots$ | even from 4 |

[P] A cycle lifts to one cycle iff the sum of the child flips along it is one, otherwise it splits in two. Induction gives the all-ones criterion for level transitivity. This is equivalent to Haar ergodicity because invariant functions projected to each finite level are then constant, and cylinder functions approximate in $L^2$. A split level supplies a nontrivial invariant clopen set. Here transitivity fails already at level 1 and at every deeper level.

[P] In fact none of the eight maps is level-transitive on any single invariant ball. For integers its section has signatures those of $\Phi$ plus $C=T^m(w)$ at the root and $C+bk$ thereafter. For $a=3$ entries 1 and 2 differ, for $a=5,d=1$ entries 0 and 1 differ. For ff the tail is zero since $U$ and translations have eventually zero signatures. This argument permits ergodic unions of several balls.

[P] The conjugate odometer has action $\widetilde t(y)=\Phi(\Psi(y)+_{\rm binary}1)$. Set $q=p_\Phi,\ h(w)=1$ iff $w$ is all ones, including the empty word, and $v=\Psi(w)$ truncated to its length. Then
$$
 p_{\widetilde t}(w)=q(v)+h(v)+q(tv),\qquad
 p_{\Phi t\Phi^{-1}t^{-1}}(w)=h(t^{-1}w)+p_{\widetilde t}(t^{-1}w).
$$
[P] These follow from the product rule, and the commutator has zero total on every level. An automorphism commuting with $t$ is a translation by evaluation at 0 and density. Our nonidentity maps fix 0, so these commutators are nonidentity.

**[P][R] Correction to Test 68.** The Test 68 record ([`../autopsies/wave74-superroot-control-kill-and-c36.md`](../autopsies/wave74-superroot-control-kill-and-c36.md)) says input negation preserves all tree invariants. The equality $\Phi_{3,-1}=\Phi_{3,1}\circ(-\mathrm{id})$ holds by negating every shortcut iterate. It is right composition. Modulo 4 the positive sign gives identity, the negative sign the transposition of 1 and 3. Conjugacy of the coding maps is impossible. The shortcut maps themselves are sign-conjugate. For $3,+5$ the input-only identity uses multiplication by $1/5$. Here even the level-4 cycle counts differ. The signs already separate all other requested laws from $3,+1$. The Wave 74 correlation numerator $2^S\mathbb E(-1)^{x_S+\Phi(x)_S}$ is 2 at $S=1$ for the standard map, whereas a sign deduction using $2^S\equiv0\bmod4$ only starts at $S=2$.

### 122.3 Fixed points and finite precision

[P] Write $F_n=\#\operatorname{Fix}(\Phi_n),\ F_0=1$. The exact tree keeps $w$ iff $\Psi(w)\equiv w\bmod\pi^m$. Both children survive or neither does, according as $p_\Phi(w)=0$ or 1. The infinite fixed set is its path set. Since $\Phi(\pi x)=\pi\Phi(x)$, the odd (unit) fixed count at depth $n$ is $F_n-F_{n-1}$. Absence of a unit at one level excludes all longer unit words.

[C] The full fixed counts are below. Each row gives $n=1,\ldots,20$ in order, followed by total cycles and base-two log maximum length at 20. The archive's `c-*` files include the counts at each length.

| Law | [C] $F_n$ | $C(20)$ | $\log_2 L_{\max}(20)$ |
|---|---|---:|---:|
| 3,1 | 2 4 6 10 16 22 30 44 58 68 80 96 122 144 162 182 200 212 228 254 | 9775 | 16 |
| 3,−1 | 2 repeated | 7010 | 15 |
| 3,5 | 2 4 6 then 8 forever | 4883 | 15 |
| 5,1 | 2 repeated | 763 | 17 |
| ff 1 | 2 repeated | 11602 | 11 |
| ff 13 | 2 repeated | 7110 | 10 |
| ff 31 | 2 4 6 10 then 12 forever | 11490 | 10 |
| ff 35 | 2 4 6 8 10 12 16 22 32 40 50 58 66 76 84 88 94 104 118 132 | 17228 | 10 |

[P][C] The eventual assertions in the table, including the constant rows, follow from the first equality of consecutive counts by the unit test. For those six laws the only infinite fixed point is 0. For ff 35 no nonzero polynomial is fixed. A finite parity word forces the iterate to vanish since only zero has all future bits zero. An odd preimage of zero requires $1+z\mid d$, impossible by evaluation at 1. [H] The full ff 35 fixed path set remains undetermined.

**[P][C] Two rational rays in ff 35.** In bit-polynomial notation both $181/5$ and $2869/5$ are fixed, with denominator $5=1+z^2$. Track the numerators for $T$ and $\sigma$ together, denominator unchanged. For an odd numerator $x$ the updates are $((1+z)x+35\cdot5)/z$ and $(x+5)/z$, respectively, and otherwise both divide by $z$. The paired states for 181 are
$$
 (181,181),(184,88),(92,44),(46,22),(23,11),(75,7),(57,1),(114,2),
$$
then back to $(57,1)$. For 2869 they are
$$
 (2869,2869),(3832,1432),(1916,716),(958,358),(479,179),(359,91),
 (387,47),(277,21),(456,8),(228,4),(114,2),(57,1)
$$
then back to $(114,2)$. Coordinate parities agree throughout. This proves both claims at infinite precision. Their $z$-shifts are distinct fixed points too.

[P] In fact $F_n^{\rm ff35}\gg n\log n$. The two unit words agree on their first seven digits and differ on digit 7. Follow the first word up to length $j=7+2i$, where its $T$-state and shift state coincide with the respective states at time 7. If $Y$ is a proposed suffix, the extension test there is
$$
 \Psi(Y)=T^j(x)+U^{k_j}(Y-\sigma^j x)\pmod{z^L},\qquad x=181/5,
$$
where $k_j$ is the number of ones before time $j$. This follows by changing the suffix in the affine branch iterate. Here $k_j=k_7+i$. For $i$ a multiple of $2^{\lceil\log_2 L\rceil}$, $U^i=1\bmod z^L$, so one may substitute the second word's suffix from digit 7 for the next $L$ bits. Pad on the low side by $n-j-L$ zeros. For $1\le L\le n/2$ and large $n$, this supplies $\gg n/L$ choices of $i$. The initial zero run and first disagreement with the first unit word recover $j,L$ uniquely. Summation proves the claim. This substitution guarantees finite precision only. [C] At $n=256$ the replay checks all 569 distinct splices in the indicated ranges directly against the parity map.

#### 122.3a Arithmetic fixed points for the standard law

**[P] Theorem K.** The fixed integers are exactly $0,-2^j$ for $j\ge0$. Among reduced rationals with denominator a power of 3 the additional ones are exactly $2^j/3$. There is no fixed rational with reduced denominator $3^e19^f$, $e\ge0,\ f\ge1$.

[P] Proof. Positive integers have finite binary support and cannot iterate to zero. For $x=-q<0$ put $y_i=-T^i x,\ z_i=-\sigma^i x=\lceil q/2^i\rceil$, both positive and of equal parity if fixed. Their difference $E$ starts at zero, updates to $E/2$ at even steps and $(3E+2(z_i-1))/2$ at odd steps. For odd $q>1$ it becomes and remains positive. Yet an all-odd tail requires $T^i x=-1$, by the inverse series, and $z_i=1$ eventually. This excludes all odd negative integers except $-1$, which works. Scaling accounts for the others. Also $T(1/3)=1,\ \Phi(1)=-1/3$, so $\Phi(1/3)=1/3$.

[P] For a reduced nonintegral rational $x=p/q$ with odd $q>1$, iterated digit shifts eventually enter $(-1,0)$ with unchanged denominator. Indeed $\sigma^j x=(x-x_{<j})/2^j$ and the values lie on the $1/q$ lattice. There the shifts are purely periodic, represented by multiplication by $2^{-1}\bmod q$ on negative numerator representatives. The period is $\ell=\operatorname{ord}_q2$. At a fixed point this parity tail gives a $T$-cycle by inversion, with $K>0$ odd steps. Its denominator is precisely the part $b$ of $q$ prime to 3. Odd steps remove a factor 3 while possible, and no other odd prime factor can be lost since 3 is a unit there. Hence
$$
 b\mid 2^\ell-3^K,\qquad b\mid 3^K-1.
$$
If $2^{\ell/2}=-1\bmod q$ then half-period shifts exchange $y$ and $-1-y$, complementing each bit, so $K=\ell/2$.

[P] For $q=3^e,\ e\ge1$, the order is $2\cdot3^{e-1}$ by binomial lifting of $4-1$. Its half-power is $-1$, since a square root of unity modulo an odd prime power is $\pm1$. The cycle is integral and positive by the composed equation with positive offset and $2^\ell>3^K$. Multiplying the step ratios gives $\prod_{\rm odd}(3+1/y)=4^K$, so every odd $y=1$. Hence $\ell=2,\ q=3$. Remove all factors of 2 from the numerator. A negative odd $p/3$ has first iterate a nonpositive integer, which cannot reach this positive cycle. For positive odd $p$, the last positive digit shift before entering $(-1,0)$ must be $1/3$ (it lies below 1 and is odd). At that time the parity tail forces $T^j x=\Psi(1/3)=1/3$, which is impossible for $j\ge1$ since $T x$ was integral. Thus $x=1/3$ after scaling.

[P] Finally $\operatorname{ord}_{19}2=18,\ 3^9=-1\bmod19$ by powering. The order at $19^f$ is 18 times a power of 19 by reduction of unit groups. Both prime-power orders when present have exactly one factor 2. Their least common multiple has half-power $-1$ on both components, making $K$ an odd multiple of 9. This contradicts $19\mid3^K-1$.

[R][P] [Rozier, INTEGERS 19 (2019) #A8, §3.6 (p. 14), Table 3 and Conjecture 4 (p. 15)](https://www.ipgp.fr/~rozier/pub/Parity.pdf) distinguishes the examples from their conjectural exhaustiveness. Conjecture 4 concerns odd cycles. The odd fixed points $-1,1/3$ are the subject of the Fixed Point Conjecture of Bernstein–Lagarias, §2 (Stage 2, E1). Besides the fixed families there are two-cycles $\{1,-1/3\}$ and $\{-1/5,5/7\}$ and their doubles at all scales. [C] The rational replay sums each eventually periodic inverse series exactly by a geometric progression. [H] We have no classification of all rational periodic points or all irrational fixed points.

#### 122.3b A lower bound from two different prefixes

**[P] Theorem L.** For the standard law,
$$
 \liminf_{n\to\infty}\frac{F_n}{n\log_2 n}\ge\frac52 .
$$
[P] Proof. Let $H=\lfloor\log_2 n\rfloor,\ 3\le L\le H$. Use $t$ initial zeroes, $m\ge1$ ones, then an even $L$-bit word $w$, with $t=n-m-L\ge0$. Since $T^m(2^m-1)=3^m-1$, the extension test is
$$
 3^m\equiv (\Psi(w)+1)/(w+1)\pmod{2^L}.
$$
The quotient is 1 modulo 8 by even scaling and identity modulo 4. The powers of 3 are exactly the units 1 or 3 modulo 8, of order $2^{L-2}$, by repeated squaring from $3^2-1=8$. Each $w$ therefore supplies one exponent class. There are at least $2^{L-1}\lfloor(n-L)/2^{L-2}\rfloor$ words for this $L$, distinct across all choices by the initial runs. Summing gives $(2-o(1))n\log_2 n$.

[P] Alternatively after the zeroes use the first $m=2r>H$ digits of $1/3$, then $w\equiv3\bmod4$ of length $L$. It differs at the first bit after the prefix since $\sigma^{2r}(1/3)=-2/3$. There are $r+1$ ones in the prefix and $T^{2r}(1/3)=2$, giving the extension test
$$
 3^r\equiv(\Psi(w)-2)/(3w+2)\pmod{2^L}.
$$
Here $\Psi(w)=w\bmod8$ on these two residue classes, so the quotient is 3 modulo 8. Count at least
$2^{L-2}\lfloor(\lfloor(n-L)/2\rfloor-\lfloor H/2\rfloor)/2^{L-2}\rfloor$
for each $L$ when $n$ is sufficiently large. The first mismatch identifies $m$. Only two ones precede the first zero following the initial one, with more than $H$ bits after those ones, so the two families are disjoint. This adds $(1/2-o(1))n\log_2 n$. Many such finite words may die at the next level.

#### 122.3c Subexponential growth by a finite entropy argument

**[P] Theorem N.** For the standard map
$$
 \log_2 F_n=O\left(n\,\frac{\log\log\log n}{\log\log n}\right).
$$
In particular the upper box and Hausdorff dimensions of its fixed set are zero. The proof works also for the other three integer laws. It does not need any independence assumption about actual Collatz iterates.

[P] Proof. Use base-two Shannon entropy throughout. Take a uniform fixed word $W$ at depth $n$, padded with zeros, and put $h_n=(\log_2 F_n)/n$. At time $j$ put
$$
 X=\sigma^j W,\quad S=a^{\operatorname{pop}(W_{<j})},\quad C=\Psi(X)-S X .
$$
Let $\mu$ be the mixture over a uniform $0\le j<n$, and write $X_L,S_L,C_L$ for their reductions modulo $2^L$. The update from bit $\epsilon$ sends $S$ to $a^\epsilon S$ and $C$ to $(a^\epsilon C+\epsilon(a S+d))/2$, by the inverse formula. Thus for $j\le n-L$ both $S_L,C_L$ are determined by the preceding $j$ digits, since $C=0\bmod 2^n$ initially. Conditional entropy is concave by revealing the mixture index. The chain rule therefore gives
$$
 H_\mu(X_L\mid S_L,C_L)\ge Lh_n-2L^2/n. \tag{1}
$$
Indeed each one-bit entropy conditional on all preceding bits occurs $L$ times in the sliding blocks except for the two ends, costing at most $2L^2$ before division by $n$.

[P] For $3\le L\le\log_2 n$ set $V=\langle a\bmod 2^L\rangle,\ |V|=2^{L-2}$ for both 3 and 5 (binomial squaring). Define the multiplicity
$$
 M(x,s)=\#\{y\bmod 2^L:\Psi(y)-sy=\Psi(x)-sx\bmod2^L\}.
$$
For any fixed $x$, a different $y$ with $v_2(y-x)=j$ specifies a single congruence for $s\bmod 2^{L-j}$. Its probability under uniform $V$ is at most $4/2^{L-j}$, and there are $2^{L-1-j}$ choices of $y$. Thus the mean of $M$ under **any** law of $x$ crossed with uniform $V$ is at most $1+2L$.

[P] The actual pair need not have this product law. Set $E=\{X_L\ne0\},\ p=\mu(E)$. For fixed $W$, at times with digit 1 the slope advances through $V$ in cyclic order. Each such time can be the first 1 of at most $L$ sampled windows, with the same initial slope. Hence $\mu(S_L=s,E)\le L(1/|V|+1/n)$. For $p>0$ the relative entropy of the conditional slope law against uniform is at most $\log_2(2L/p)$.

[P] Given $S_L,C_L$, the possible $X_L$'s are contained in the counted fiber. Under $E$ compare their joint pair law $P$ of $(X_L,S_L)$ to $R=P_X\times\mathrm{Unif}(V)$. Jensen applied to $M\,R/P$ gives $\mathbb E_P\log_2 M\le D(P\|R)+\log_2(1+2L)$. Expand relative entropy as conditional-law mutual information plus the slope divergence just bounded. Since $E$ is a function of $X_L$, weighting the conditional mutual information by $p$ costs at most $I_\mu(X_L;S_L)$. On the complement $X_L=0$. Revealing $E$ costs at most one bit. In all cases
$$
 H_\mu(X_L\mid S_L,C_L)\le I_\mu(X_L;S_L)+O(\log L). \tag{2}
$$
This is the step that pays for dependence.

[P] Write $A_L=H_\mu(X_L)$, and take $M'=KL$ for an integer $K\ge2$. Revealing the starting slope modulo $2^L$ costs at most $L$ bits. Given it and the preceding blocks, the slope at each new block is determined. Dropping all other conditioning then gives
$$
 A_{M'}\le L+K\{H_\mu(X_L\mid S_L)+1+M'L/n\}. \tag{3}
$$
Indeed the distribution after $iL$ more updates differs from the uniform-time mixture in total variation by at most $iL/n$ by overlapping time intervals. For two joint laws at distance $\delta$, split off their common mass $1-\delta$. Conditional entropy for an alphabet of size $2^L$ differs by at most $1+\delta L$, by conditioning on which piece was drawn.

[P] Combining (1)–(3) yields
$$
 h_n\le A_L/L-A_{KL}/(KL)+1/K+O(\log L/L+KL/n).
$$
Use $K=\lceil\log_2\log_2 n\rceil$ for large $n$, taking $L=3K^i$ while $KL\le\log_2 n$. The first differences telescope to at most 1. The sum of $\log L/L$ is bounded uniformly by geometric summation, and the last errors sum to $O(\log n/n)$. Divide by the number of scales, of order $\log\log n/\log\log\log n$. This proves the estimate. The depth-$n$ cylinders of the $F_n$ words cover the fixed set and have diameter $2^{-n}$. In the function field the slope group of $1+z\bmod z^L$ has order only $2^{\lceil\log_2 L\rceil}$ by Frobenius, so the bounded-index estimate above fails.

[C] `audit.py` checks the two prefix congruence classes for $3\le L\le12$, and all shell-averaged multiplicities for $3\le L\le9$ at $a=3,5,d=1$. These finite checks are independent of the limiting proof.

**[P][C] A complementary explicit bound.** For the standard map $F_n\le2^{14}\cdot32\cdot15^{n/12}$. This has a numerical constant at finite $n$. At a fixed prefix with $k$ ones and at least 15 further bits, all continuations $x\bmod 2^{15}$ must have the same $\Psi(x)-3^k x=c\bmod 2^{15}$, by the section formula. For each $k\bmod8192,c\bmod32768$ list the distinct low-12-bit $w$'s and group by $u=w\bmod512$. Charge the sum of $h_{k+\operatorname{pop}(w)}$ in each group, optionally replacing it for $u\ne0$ by the smaller $2h_{k+\operatorname{pop}(u)}$. The C certificate verifies the total is at most $15h_k$ for positive periodic weights with $h_0=32$. Taking $\lambda=15^{1/12}$, the option stops at depth 9 since $\lambda^3<2$. Thus the sum of child weights discounted by $\lambda^{-\text{depth}}$ is at most the parent weight. Induction on remaining length, bounding lengths below 15 by $2^{14}$, proves the assertion.

[C] `fixed/weight.c` constructs weights downwards with 12 padded entries $2^{27}$. The sole self-cost $w=0$ is tagged by $2^{60}$ and removed before dividing the remaining cost by 14 instead of 15, rounding up and taking the maximum over $c$ and 1. Other indices are already computed. The largest weight is 250539759 and the first 12 are at most 32, so periodic wrap can only reduce costs. The tag exceeds $4096\cdot2^{30}$, and all totals fit unsigned 64 bits. The inverse recurrence uses $3^{-1}=(32768+1)/3$ modulo 32768.

[H] Zero dimension proves neither countability nor the Fixed Point Conjecture of Bernstein–Lagarias (§2: the only odd fixed points are $-1$ and $1/3$). The lower bound concerns extendibility only up to a specified finite depth. A polynomial upper bound or an asymptotic equivalent for $F_n$ has not been obtained.

### 122.4 Cycles and orders

[P] Start with the root singleton. For each current cycle $B$ let $e(B)=\sum_{w\in B}p_\Psi(w)\bmod2$. If zero, start with either child and transport the high bit by successive addition of $p_\Psi(w)$, obtaining two cycles. If one, transport twice for a single cycle. This gives the actual vertex decomposition since inverse cycles are traversed backwards. If $N_{n,j}$ counts length $2^j$ cycles, and $D_{n,j}$ the ones with $e=1$, then
$$
 N_{n+1,j}=2(N_{n,j}-D_{n,j})+D_{n,j-1},\quad
 C(n)=\sum_j N_{n,j},\quad
 \#\operatorname{Fix}(\Phi_n^{2^r})=\sum_{j\le r}2^j N_{n,j}.
$$
Negative indices give zero. This also gives the inverse-limit periodic loci by retaining the cycles of length dividing the period at every level. The largest length equals the permutation order.

**[P] Doubling rule.** If a cycle of length $l$ doubles, whether its new cycle doubles again is the sum of $s_1(\Phi|_w)$ over its old vertices. Indeed the doubled cycle visits both children of each vertex. By the section formula the integer test is
$$
 1+c l+b\sum_{w\in B}\operatorname{pop}(w)\pmod2.
$$
The 1 comes from summing the root translations when a doubling occurs. One may use $\Phi$ since the two inverse cycles have the same vertices and lifting behavior. If $B$ was already obtained by doubling, its total popcount modulo 2 is $l/2\bmod2$. Thus for $a=3$, two successive doublings whose intermediate cycle has length at least 4 force all subsequent doublings. For $a=5$, one doubling from an even length suffices. [R] This recovers the relevant cases of [Bernstein–Lagarias](https://websites.umich.edu/~lagarias/doc/bernstein.pdf). Their Lemma 3.1 shows that cycle lengths double or stay. Their Theorem 3.1, with the remark after it, gives the small-length exception at $x=3$. Their Corollary 3.1a gives order $2^{n-4}$ for $n\ge6$, and Theorem 4.1 treats the $ax+b$ case. Corollary 5.1 is their technical parity formula (Stage 2, E1).

[P][C] When the maximum at depth $n+2$ is four times that at $n$, a maximizing cycle has doubled twice. No lift can grow faster. Hence these values are exact for all indicated $n$, including the base of each run.

| integer parameters | base $n$ | observed successive maximum lengths | all subsequent $L_{\max}(n)$ |
|---|---:|---|---|
| 3,1 | 6 | 4,8,16 | $2^{n-4}$ |
| 3,−1 | 10 | 32,64,128 | $2^{n-5}$ |
| 3,5 | 10 | 32,64,128 | $2^{n-5}$ |
| 5,1 | 4 | 2,4,8 | $2^{n-3}$ |

[P] For ff the corresponding test is $l(1+[d]_1)+\sum_{w\in B}\operatorname{pop}(w)$ modulo 2. Translation contributes nothing at depth 1. Thus three consecutive doublings starting at even length are impossible. In particular $L_{\max}(n)\le2^{2n/3+2}$ and $C(n)\ge2^{n/3-2}$. The character in §122.6 proves unbounded order for ff.

[P][C] For $5,+1$ no infinite periodic point can have least period greater than 2, since any level first exhibiting length 4 starts permanent doubling. A section of $\Psi^2$ is of the form $c'+s'\Psi(b'+s\Psi(x))$, where $s,s'$ are powers of $5^{-1}$. Modulo 32, none of the 256 choices $s\equiv1\bmod4,\ b'\bmod32$ makes the inner composite affine, tested against the line through inputs 0 and 1. Thus in each five further bits at least one descendant fails the fixed-square test. In particular $B_n=\#\operatorname{Fix}(\Phi_n^2)\le 32\cdot31^{n/5}$. Since all longer cycles forever double,
$$
 C(n)\le 1+\sum_{j<n} B_j=O(31^{n/5}).
$$
Each split adds one cycle. The same uniform five-level hole gives dimension at most $\log_2(31)/5$ for the periodic locus.

[P] For all other laws, §122.6 gives for each fixed $r$ a depth $m(r)$ at which no section of $\Phi^{2^r}$ can be identity. At most $2^{m(r)}-1$ descendants of each node at this additional depth pass the test. Thus each such fixed locus has dimension strictly below one. Taking $m(r)=4\cdot2^r$ as justified there and $2^r$ between $(\log_2 n)/16$ and $(\log_2 n)/8$ gives $C(n)=O(2^n/\log n)$. Indeed the fraction on cycles at most $2^r$ is bounded by $(1-2^{-m})^{\lfloor n/m\rfloor}\le\exp(-2^{-m}\lfloor n/m\rfloor)$, and longer cycles contribute at most $2^{n-r}$ cycles. It also yields $L_{\max}(n)\gg n$ for ff. In all cases $C(n)\ge n+1$ by the distinct initial zero-run strata.

[H] The recursion is exact at arbitrary finite depth. An asymptotic equivalent or exact exponential rate of total cycle counts and a sharp ff order law are unresolved here. The record cycle alone does not determine typical lengths.

### 122.5 The group, its dimension and its rigid stabilizers

[P] Write $G=\overline{\langle t,\Phi\rangle}$, and $g_n=\log_2|G_n|$. The ambient log order is $2^n-1$ by the free portrait coordinates. The image of $G$ in the signature quotient has rank two, so its index is infinite. At level $n$ the exact log index is $2^n-1-g_n$. We use the filtration metric with level-$n$ balls having scale $2^{-(2^n-1)}$, hence the ambient dimension is one. For any closed subgroup the dimension is $\liminf g_n/(2^n-1)$. Indeed the cosets of a level stabilizer cover at this scale, and each has Haar mass $2^{-g_n}$, giving the opposite inequality by the mass bound on all sufficiently small balls. We will obtain a limit with an effective error.

[P] Define $H=\overline{\langle t,\Phi,M\rangle}$ for integers and $H=\overline{\langle t,\Phi,U,f\rangle}$ for ff. Put $h_n=\log_2|H_n|$, $h_0=0$. A section-closed group is called self-similar. Weak branching here means level transitivity and a nonidentity element supported inside every vertex subtree. Branching requires in addition that the product of the rigid stabilizers at each level have finite index.

**[P][C] Theorem P.** For each law, the following gives an exact real by a convergent series with computable remainder. With $d_j=1+2h_j-h_{j+1}$,
$$
 \boxed{\displaystyle \delta=\dim_H G=\dim_H H
  =1-\sum_{j=0}^{\infty}\frac{d_j}{2^{j+1}},\qquad
 0\le\frac{h_n+1}{2^n}-\delta\le\frac{2L(n+1)}{2^n}.} \tag{4}
$$
Use $L=2$ for multiplier 3 or ff, $L=4$ for multiplier 5. Each $h_j$ is a finite group order computable from the displayed recursions, or by the elimination procedure in §122.7. This gives arbitrary-precision two-sided rational approximations, without a guess about eventual recurrences. Moreover $g_n=\delta 2^n+O(n)$. All eight groups are weakly branch and have infinite derived length.

| [C] case | $h_1,\ldots,h_{10}$ | [P][C] certified interval for $1024\delta$ |
|---|---|---|
| 3, each offset | 1 3 7 13 25 47 90 176 348 690 | [647,691] |
| 5,1 | 1 3 5 8 14 24 43 81 155 303 | [216,304] |
| ff, each offset | 1 3 7 15 29 57 113 223 443 882 | [839,883] |

[P] For fixed integer $a$, $\Phi_{a,d}(x)=\Phi_{a,1}(x/d)$. For $a=3$ the closure of powers of 3 consists of the classes 1 and 3 modulo 8, which excludes 5 and $-1$. Thus this identity alone does not identify the hulls. For ff, multiplication by $d$ need not be a power of $U$ either. [H] Equality of rows through depth 10 alone is insufficient to identify the dimensions inside any row.

#### Proof of Theorem P

**[P] Step 1. Section groups.** The recursions in §122.2 imply $H$ is self-similar. In ff, $f$ and its $U$-conjugates supply translations by $(1+z)^j$, which span the polynomials by triangularity. Hence $B$ belongs to $H$. All groups used here contain the binary odometer and so are level-transitive. For any such group $K$, the projections of its first-level stabilizer onto the two section groups are the same group $J$ containing $t$. Indeed $t^2=(t,t)$, and conjugation $t^{-1}(x,y)t=(y,t^{-1}xt)$ interchanges the roles. The stabilizer is generated topologically by $t^2$, the generators adjusted on the left by $t^{-1}$ if necessary to fix the root, and their $t$-conjugates. This follows by moving each residual root permutation to the left, using the two coset representatives $1,t$.

[P] For integer $G$, these projections contain $\Phi,\Phi t^cM,t$ so give $H$, and those for $H$ again give $H$. For ff, $G$ first projects to $J=\overline{\langle t,\Phi,B\rangle}$. In the next projection $B$ contributes $C$ and $t^{-e} f C$, where $B(x)=Ux+\beta,\ e=\beta_0,\ C(x)=Ux+\sigma\beta$. This follows by applying $t^{-e}B$ to both input bits. Hence $f$ is in the projection, as are $B,t,\Phi$. Conjugating $f$ by $B^i$ gives the same polynomial translations as conjugating by $U^i$. Removing the translation from $B$ now supplies $U$. Thus $J$ projects to $H$, and $H$ projects to itself.

**[P] Step 2. A layer estimate.** Let $K$ contain $t$ and $N\triangleleft K$ move a vertex modulo $L=2^k$. Then
$$
 \log_2 |K_n/N_n|\le 2Ln . \tag{5}
$$
At the layer of flips at depth $j$, fixing every vertex of that depth, the possible vectors $V_j(K)$ form a binary subspace invariant under cyclic shift by $t$. Encode them in $\mathbb F_2[X]/(X^{2^j}-1)$ using the vertex number as exponent. The only such subspaces are ideals $(1+X)^r$, since $X^{2^j}-1=(1+X)^{2^j}$. Conjugation transports the flip vector by permutation. In particular every binary tree permutation preserves this entire flag. To see this, a finite 2-group on a nonzero binary vector space fixes a nonzero vector by counting orbits modulo 2. Induct on the quotient for a full invariant flag, which must be the unique flag for the cyclic shift.

[P] By conjugating by a power of $t\in K$ and using normality of $N$, take $R$ moving the residue 0 modulo $L$. If $j<k$, or $\dim V_j(K)\le 2L$, the layer bound is automatic. Otherwise choose $s=L\lceil r/L\rceil$ and a lift of the vector $(1+X)^s$ in $K$. Its support lies over 0 modulo $L$. Commuting with $R$ gives in $V_j(N)$ the sum of this vector and its image, supported over disjoint residues. Its $(1+X)$-valuation is at most $s+L-1$. Indeed test against the binary function
$$
 \mathbf 1_{i=0\bmod L}\binom i s\bmod2.
$$
The pairing is 1 since the first vector has coefficient 1 at degree $s$ in the expansion about 1 and the second has disjoint support. The indicator is the sum of $\binom i h\bmod2$ for $0\le h<L$ by the binary product expansion of $(1+X)^i$, and multiplying by $\binom i s$ adds disjoint bit indices, giving $\binom i{s+h}$. Thus one coefficient through $s+L-1$ is nonzero. The resulting ideal has codimension less than $2L$ inside $V_j(K)$. Summing layers proves (5).

**[P] Step 3. Rigid elements in $H$.** Denote by $N$ the set of $y\in H$ with $(1,y)\in H$. This is normal in $H$ by surjectivity of the second projection. For integers compare two elements with first section $\Phi t^cM$, namely $t^{-1}\Phi t$ and $\Phi(t^2)^cM$. Their second sections are $t^{-1}\Phi t$ and $\Phi t^cM t^{c+b}M$, since $(t^2)^c$ contributes $t^c$ on both sides. The first has trivial root action. The second root action is $b\bmod2$, odd for all three laws with $a=3$. For $a=5,d=1$ reduce modulo 4, where $M=1,\ \Phi(x)=-x$. The first gives $-x-2$, the second $-x-(2c+b)=-x-8$, different modulo 4. Thus the quotient of the two elements supplies the required $L$. For ff a product of $t$ with the pure root flip $f$ supplies a rigid copy of $t$ and $L=2$.

[P] The stabilizer at height $j+1$ projects onto $H_j$ in either coordinate, with kernel in the other containing $N_j$. By (5), $0\le d_j\le2Lj$. Dividing $h_{j+1}+1=2(h_j+1)-d_j$ by $2^{j+1}$ proves (4) for $H$ and the displayed remainder by summing the geometric tail. The table proves strict positivity. In particular the dimensions of the layers tend to infinity, since $h_{j+1}-h_j=\delta2^j+O(j)$.

**[P] Step 4. Weak branching of $H$.** Every nontrivial normal subgroup of $H$ has trivial centralizer even in the full tree group. Indeed by (5)'s layer proof its layer dimensions tend to infinity. A putative nonidentity centralizer moves some residue, and for a high enough layer the ideal of that subgroup contains a nonzero vector supported over that residue alone, by taking the next multiple of the residue modulus and shifting. The centralizer cannot fix this vector. In particular any nontrivial normal subgroup is nonabelian.

[P] For a vertex $v$, the section group of its stabilizer in $H$ is $H$ by iterating Step 1. Suppose the rigid elements at $v$ have nontrivial section group $P_v$. It is normal in $H$. It has nonidentity elements fixing level 1 by the layer estimate and, conjugating by $t$, one with nontrivial left section. Commute it with a left-supported element $(y,1)$ of $H$ whose $y$ fails to commute with that left section. Such $y$ exists by the centralizer statement applied to the left rigid group from Step 3. The commutator lies in $P_v$, is left-supported and nonidentity. Induction and level transitivity give weak branching.

**[P] Step 5. Descending from the section group.** We justify why the two section coordinates cannot be locked together. Suppose $K$ contains $t$ and projects as in Step 1 onto a weakly branch $J$. If the right rigid kernel were trivial, both kernels would be trivial by interchange and the stabilizer would be the graph of an automorphism $\alpha$ of $J$, with
$$
 \alpha(t)=t,\qquad \alpha^2(x)=t^{-1}xt .
$$
Let $L_0,L_1$ be the two rigid subgroups of $J$. Their images under $\alpha$ commute, are nontrivial and are normal in the common index-two group $P=\alpha(\operatorname{St}_J(1))$ containing $t^2$.

[P] These images have disjoint moved sets on the boundary. If elements $a,b$ from the two images both move a point, choose a deep cylinder $U_0$ about it disjoint from both its images. There are noncommuting elements $r,s$ of $P$ supported in $U_0$. Indeed a rigid group in any cylinder is nonabelian by taking an element moving a smaller cylinder and commuting it with a nonidentity element supported there. Its commutator subgroup lies in $P$, is nontrivial, and the same construction inside arbitrarily small subcylinders supplies noncommuting elements of $P$. Now $[[a,r],s]$ is nonidentity supported in $U_0$ and lies in the first image, using $[x,y]=xyx^{-1}y^{-1}$. It cannot commute with $b$, a contradiction. Each moved set is open and invariant by $t^2$, hence a union of whole parity halves since $t^2$ is minimal on each half. Thus $\alpha$ maps the two rigid groups into the two rigid groups in some permutation. Applying twice maps each into itself, contrary to conjugation by $t$. This proves nontriviality of the kernel.

[P] A nontrivial normal subgroup of a weakly branch $J$ containing $t$ has rigid elements at all depths. Use the same double commutator inside a cylinder moved off itself by one member, then inside arbitrarily small subcylinders, and translate by $t$. Thus $K$ is weakly branch too. By (5) applied to its rigid kernel in $J$, $\log_2|K_{n+1}|=1+2\log_2|J_n|+O(n)$. Apply once for integers and twice for ff. This proves (4) for $G$, including the asserted asymptotic. The same weak-branching conclusion holds before closure. Use the generated subgroups throughout Steps 1–5. Their section projections are algebraically onto by the indicated generators, the finite layer images are unchanged, and the normal-subgroup arguments do not require closedness. Every nonidentity closed normal subgroup of $G$ now has trivial centralizer by the layer argument of Step 4. Induction on closed derived groups proves infinite derived length, and (5) gives the same dimension at every fixed derived depth. ∎

### 122.6 An exponent character, and the branch distinction

**[P] Theorem Q.** For the three integer laws with $a=3$ and all four ff laws, there is a continuous homomorphism $H\to\mathbb Z_2$ sending $\Phi$ to 1 and the other displayed generators to 0. It takes the same value on every section. In particular $\Phi$ has infinite order, and neither $G$ nor $H$ is branch. These assertions about nonbranching concern the closed groups and also exclude finite index for the corresponding rigid products in the dense generated groups.

[P] Proof. First work on **words**, with no assumption that the character respects relations. Read letters in order of action. Let $k$ be the signed exponent of $\Phi$ already read, and let $K$ be its final value. In $\mathbb F_2[q,q^{-1}]$ accumulate $q^k$ for each occurrence of $t^{\pm1}$ into $X$, and of $M^{\pm1}$ (or $U^{\pm1}$) into $Y$. In ff also count $f$ into $Z$. Use $W=X$ for integers, $W=X+Z$ in ff. Write $u=q-1,\ P_K=(q^K-1)/(q-1)$, including negative $K$. Use subscripts 0,1 for the corresponding statistics of the two section words obtained by the recursions. The exponent $K$ itself is unchanged in either section, letter by letter. In ff express polynomial translations using conjugates of $f$ by $U$. Such an expression has even total $U$-count and $f$-count modulo two equal to its constant digit.

[P] For a word fixing the first bit the identities are
$$
 Y_0+Y_1=P_K,\qquad W=u(Y_0-Y).
 \tag{6}
$$
For $a=3$ one also has
$$
 X_0+X_1=X+Y+cP_K.
 \tag{7}
$$
In ff, with $e=[(1+z+d)/z]_0$,
$$
 X_0+X_1=X,\qquad Z_0+Z_1=Y+eP_K.
 \tag{8}
$$
[P] To check (6), each multiplier contributes to both sections and each $\Phi$-letter to the multiplier count on just the odd branch, at the lower of its two successive heights (for the inverse the extra affine letters act **after** $\Phi^{-1}$). The sum of the lower-height monomials telescopes to $P_K$. Along the path starting with digit 0, telescope the current digit times $q^k$. Root-flipping letters contribute $W$. Changes of height contribute $u$ times exactly the surplus odd-branch count $Y_0-Y$. Both endpoints vanish. In (7), a $t$ contributes once, a multiplier contributes $b=1$ times and the odd correction contributes $c$ times. The inverse signs coincide in characteristic two. In (8) the two sections of $U$ differ by $f$, and the root flip itself has trivial sections. This proves the identities.

[P] Claim by induction on $r$ that at depth $Dr$, where $D=3$ in the integer case and $D=4$ in ff, every word acting trivially there has all its statistics $X,Y$ (also $Z$ in ff) divisible by $u^r$. The case zero is empty. Work modulo $u^{r+1}$ in the induction step. At depth $Dr+1$, the sections satisfy the induction hypothesis. Equation (6) gives $W=0$ in this quotient. At depth $Dr+2$, both sections have $W_i=0$, hence (7) or (8) gives $X+Y+\eta P_K=0$, with $\eta=c$ or $e$. In the integer case $X=0$, giving $Y=cP_K$. At depth $3r+3$ this holds in both sections with the same $K$, so $P_K=Y_0+Y_1=0$ and all statistics vanish.

[P] For ff, at depth $4r+3$, summing the two section identities $X_i+Y_i+eP_K=0$ gives $X=P_K$ by (6),(8), hence $Y=(1+e)P_K$. At depth $4r+4$ both sections now give $P_K=Y_0+Y_1=0$, so $X,Y,Z$ vanish modulo $u^{r+1}$. This completes the induction.

[P] If $K\ne0$, the $u$-valuation of $P_K$ is $2^{v_2(K)}-1$, by Frobenius followed by the odd binomial coefficient. Thus a relation trivial at depth $4r$ forces $2^{v_2(K)}>r$ for nonzero $K$, since $P_K\equiv0\bmod u^r$ at the completed induction step. This proves continuity and independence of the word, extending by completion. Equality on sections extends by continuity. Every rigid element below the root has an identity section, so every product of such elements has character zero. The image of $G$ is all of $\mathbb Z_2$. This proves the claimed infinite indices. It also shows that for every $r\ge0$ all sections of $\Phi^{2^r}$ are nonidentity by depth $4\cdot2^r$. ∎

[P] The same statistics show the distinction between the standard two-generator group and its self-similar hull. For $a=3$, $Y$ extends continuously to a crossed homomorphism into $\mathbb F_2[[u]]$ by the same divisibility induction (concatenating words shifts the second contribution by $q^K$). It vanishes on $G$ but takes value 1 on $M$. Since the section projections of $G$ contain $M$, $G$ is not self-similar. More generally none of the eight $G$'s is self-similar, since otherwise all iterated section projections would lie in $G$, whereas [C] $h_n>g_n$ for some $n\le 4$ in every case.

[H] When $a=5$, $b=2$ and (7) loses its $Y$ term. The argument for the exponent character stops there. Weak branching and infinite order for that law have independent proofs. Finite-state generation by some alternative generating set is a different question from finite-state behavior of the given generator.

### 122.7 Exact finite group orders and derived series

[C] Below each line gives $\log_2|G_n^{(i)}|$ for $n=1,\ldots,10$, starting with $i=0$ on the first line of its block. Subsequent omitted lines are zero. Equal finite blocks are reported once. The index is $2^{2^n-1-g_n}$ and successive abelian quotient log orders are differences of adjacent rows.

```text
3,+1 and 3,+5
 1 2 6 10 22 43 86 170 342 683
 0 0 3 7 18 38 81 165 336 677
 0 0 0 3 11 30 70 153 321 660
 0 0 0 0 0 12 44 120 280 612
 0 0 0 0 0 0 8 56 200 516
 0 0 0 0 0 0 0 0 80 336
 0 0 0 0 0 0 0 0 0 64
a=3 d=-1 G
 1 3 6 12 22 43 86 172 342 683
 0 1 3 8 18 39 81 166 336 677
 0 0 0 2 11 31 71 155 324 664
 0 0 0 0 2 14 50 128 292 626
 0 0 0 0 0 0 20 82 230 550
 0 0 0 0 0 0 0 16 112 400
 0 0 0 0 0 0 0 0 0 160
a=5 d=1 G
 1 3 4 7 13 22 41 79 153 300
 0 1 2 4 9 18 36 73 147 294
 0 0 0 0 3 11 27 62 134 280
 0 0 0 0 0 0 6 30 94 230
 0 0 0 0 0 0 0 0 12 108
ff 1 and 13
 1 3 4 11 25 49 99 204 420 859
 0 1 2 8 21 45 95 200 416 855
 0 0 0 4 15 39 88 193 409 846
 0 0 0 0 4 24 71 173 383 815
 0 0 0 0 0 4 36 124 324 740
 0 0 0 0 0 0 0 56 224 608
 0 0 0 0 0 0 0 0 64 376
 0 0 0 0 0 0 0 0 0 64
ff 31 and 35
 1 2 6 11 23 51 103 211 430 866
 0 0 3 7 19 46 98 206 425 861
 0 0 0 3 11 35 86 193 409 845
 0 0 0 0 0 8 48 148 356 780
 0 0 0 0 0 0 8 80 264 664
 0 0 0 0 0 0 0 8 128 464
 0 0 0 0 0 0 0 0 0 208
```

[P] Verification principle for `group.cpp`. At the first depth $j$ where a flip vector is nonzero, index it by $2^j$ plus its least nonzero coefficient in the variable $1+X$. In increasing order these indices give a central series with one binary factor at a time. Indeed the layer flag in Step 2 is invariant under the full group, and each one-dimensional factor has trivial conjugation action. Squaring or taking a commutator with any ambient element goes strictly deeper. The transform in the code adds the upper half of every binary block into the lower, computing coefficients $\sum_i v_i\binom i h\bmod2$ by the bit-subset rule. In finding $j$ it suffices to examine the first $2^j$ inputs once a depth bound $j$ has been found, by compatibility.

[P] For a list of normal generators in the ambient $G_n$ or $H_n$, keep one group element per occupied index. Cancel an existing leading index by left multiplication by its stored inverse. On encountering a new index insert the element and process its square and commutators with the ambient generators. This recursion terminates by strict depth increase and finite insertion count. On the final flip layer a duplicate leading index can be discarded immediately. The stored vectors there span a shift-invariant ideal, since commutation with the odometer multiplies by $1+X$ up to a unit and supplies every subsequent index. Even if this chain is still being inserted, it finishes on return.

[P] For correctness induct backwards on the index. The deeper entries generate a normal subgroup by induction. Modulo it the next entry has square one and commutes with the ambient generators by the completed reductions. Thus it gives precisely one more bit of order if present, distinguished by its leading index. Every stored element belongs to the intended normal closure, and all input generators reduce to it. This proves equality. Projecting to height $n$ counts occupied indices below $2^n$.

[P] Each next derived group is computed as the ambient normal closure of commutators of the retained normal seeds with the current basis. Indeed in the quotient all seeds centralize the current normal subgroup, and so do all their conjugates. Their normal closure is therefore abelian. The reverse containment follows from normality of the derived subgroup. Finite projection commutes with derived closure. [C] `checksmall.py` independently enumerates the actual groups at depth 4 and closes the successive commutator subgroups by multiplication and conjugation.

[R][P] As a scale comparison, the closure of the first Grigorchuk group has dimension $5/8$ in the same binary normalization. This is due to R. I. Grigorchuk (*Just infinite branch groups*, in *New Horizons in Pro-p Groups*, Birkhäuser, 2000). It is re-proved as [Theorem 3 of the Appendix by Arzhantseva and Šunić](https://www.unige.ch/~laharpe/articles/8AHKSGeomDed2007.pdf) to Arzhantseva–de la Harpe–Kahrobaei, Geom. Dedicata 124 (2007) (Stage 2, E5). The intervals in (4) already place all three integer multiplier-3 examples and all four ff examples strictly above it, and the multiplier-5 example below it. A suggestive rational approximation to (4) does not prove a closed rational value. A comparison with actions on a different arity would first require specifying their ambient filtration.


[R][P] For the binary Basilica group the value is $2/3$ by [Di Domenico et al., *p-Basilica groups*, Mediterr. J. Math. 19 (2022) 275, Theorem C at $p=2$](https://link.springer.com/article/10.1007/s00009-022-02187-z), who credit the case $p=2$ to Bartholdi (Israel J. Math. 154, 2006) (Stage 2, M4). It lies inside our multiplier-3 interval, outside the other two. The Gupta–Sidki order formula, due to Sidki (J. Algebra 110, 1987) and stated in Fernández-Alcober and Zugadi-Reizabal, *GGS-groups: order of congruence quotients and Hausdorff dimension*, Trans. Amer. Math. Soc. 366 (2014), §1 (Stage 2, E6), gives $\log_3|G_n|=2\cdot3^{n-2}+1$ for $n\ge2$, hence dimension $4/9$ in the ternary cyclic-label Sylow group by division by $(3^n-1)/2$. The three-peg Hanoi action ([D'Angeli–Donno–Nagnibeda, §3.1](https://www.unige.ch/~tatiana/Publ/DangeliDonnoNagnibeda.pdf); originally Grigorchuk–Šunić) also lives on a ternary tree, with transpositions. These are different normalization and generation problems. Our layer proof uses both the binary shift and the binary one-dimensional factors.

---

## Part III · Controls, elimination filter and replay

### Gate 0. The candidate global implications

[P] For a positive integer counterexample the parity word $w=\Phi(x)$ avoids every tail equal to $\Phi(1)$, since deleting $j$ digits gives $\Phi(T^j x)$. Its inverse must be a positive integer with finite binary expansion. The proposed obstruction would have to rule out this *joint* event. A word fixed under the coding map would instead obey $\Psi(w)=w$. There is no implication from avoiding a specified **shift** tail to being a fixed or short-period point of the **coding** map. Indeed even in the commuting identity $\sigma\Phi=\Phi T$, the map $\Phi$ occurs as a change of coordinates. It is not the time evolution. So the fixed-count upper bound has no winning margin against the one required witness. The coding and group theorems are permanent structural results, not a positive engine for the conjecture.

[P] Similarly, restricting a family of programs can delimit a decision problem, but even decidability does not assert that a given instance has answer yes. Conversely a uniform hardness reduction contains no reduction to the fixed reference table. The following controls test the two proposed shortcuts, namely a conclusion from simple computation or from parity-tree geometry. No universal statement about standard-map termination survives.

| Control | [C] Executable witness | [P] Arithmetic test | [P] Tree test and failure of a global inference |
|---|---|---|---|
| $3x-1$ | cycles of shortcut lengths 3 and 11 from 5 and 17 | one-slot joint, negative product drift, odd slope 3 | only zero fixed globally, positive group dimension, sign differs at depth 2. Neither small fixed sets nor the group-size regime exclude positive cycles |
| $3x+5$ | 27-cycle from 187 missing 1 | identical multiplier and product, joint | identical whole signature and identical group orders through 10 [C], but different level-4 cycle count. A signature-only exclusion is false |
| $5x+1$ | disjoint 7-cycles from 13 and 17 | one-slot joint with positive drift, Dossier #16 embeds it in a globally negative table | single-doubling stability from even lengths and no fixed unit, still several integer cycles. No unproved escaping start is used |
| Conditional ff | 13 has $1,7,2$, 31 has $1,14,7,11$, 35 has periods 2,3,5 | carry-free analog, outside the integer RCWA reduction | exact isometry and weak branching persist. Bounded-index slopes in N fail. All three offsets are also fixed points under their own laws, since $(1+z)d+d=zd$. Thus having a cycle through 1 does not imply all starts hit 1 |
| Sparse bounded offsets | 512 strict odd steps from $2^{50}+1$, final bit length 350 | keep the even law and use only offsets 1 and 7 on a ray | an actual isometric extension fails. Any fixed set of small input trajectories to bounded time can be preserved while moving the ray farther out. No assertion of a global portrait for the edited law is made |

[P] For the sparse control take $x_0=2^{50}+1$, and on successive odd $x$ use offset 7 for $x=1\bmod4$, 1 otherwise. The next value is odd and strictly greater than $3x/2$. This recursively defines an unambiguous integer table with the ordinary rule everywhere else, with $O(\log X)$ edited arrows up to $X$. At the first edit, unchanged arbitrarily close dyadic inputs in the same residue modulo 4 have even successor, while the edited one has odd successor. Thus even two-bit compatibility fails. The same construction works above any prescribed finite collection of visited states. This is an edit control, not a finite-modulus joint table.

### Theorem M audit

[R] Row meanings follow [the Wave 60 meta-barrier record, §2](../autopsies/wave60-meta-barrier-and-continents24-25.md), the additions in [`docs/STATUS.md`](../../docs/STATUS.md) Tests 59, 64, 76 and 93, the shared-record and local-limit checks in [the Wave 113A record, §III.3](../autopsies/wave113a-c117-thin-sequences-and-c118-complexity.md), and the number-field extension in Tests 133 and 138. These rows audit proposed transfers, not the validity of an independent exact finite computation.

| Row | [P] Applicability and limiting step |
|---|---|
| F0 · periodic affine uniformity | A gives hardness already at height 3. D shows the same height with offsets forbidden behaves differently. Neither covers pure-halving by a universal machine. |
| F1 · closed local conditions | Sign conjugacy of $T$ does not give conjugacy of $\Phi$. The latter distinction survives, yet clopen data do not test positive integral support. |
| F2 · stability under edits | The sparse ray preserves any prescribed finite observation away from the edits. Exact compatibility at every input is fragile. |
| F3 · uniform bounded offsets | Even 1 and 7 allow the displayed escape. G bounds time for affine returns and never claims termination from bounded offsets. |
| F4 · statistical exceptions | Haar-null or dimension-zero sets may contain specified integers. No estimate here establishes density one of the actual basin. [R] [The Wave 99A record, §1](../autopsies/wave99a-theorem-m-inversion-and-f10.md) distinguishes the latter stronger hypothesis. |
| F5a · rational identities | The inverse series exists for every periodic word. K uses positivity, denominator support and the integer product bound only under the extra fixed-point equation. |
| F5b · growing rank | Finite orders through 10 and cycle counts through 20 are scoped. Uniform conclusions use (4)–(6), the doubling rule or (1)–(3), never extrapolation at fixed rank. |
| F6 · circular encoding | Avoidance of the specified shift tail is the original reachability question on recoded starts. There is no reduction to short $\Phi$-cycles. |
| F7 · termwise Fourier bounds | The signature is one binary sum per depth. No bound on individual fibers is inferred from cancellation. The multiplicity estimate in N averages over an auxiliary slope and charges the dependence explicitly. |
| F8 · entropy and capacity | Counting fair parity words controls Haar cylinders. It does not make a positive integer trajectory typical. N uses the finite-index slope law only on fixed words. |
| F9 · integer lifts | A lifted offset $d(5)=65\equiv1\bmod64$ would give $5\to40\to20\to10\to5$. Exact offsets, including sign, are retained in every compiler. This example is separate from the bounded 1,7 control. |
| F10 · inverse attachments | Cell balancing and group orders forget which high predecessor meets which low integer. J tracks a specific endpoint by a marker, with an extra quantifier over starts. |
| F-REC · repeated records | N uses one trajectory and a random observation time. The reference product law enters only through a relative entropy bound. No independence between related prefixes is assumed. |
| F-LOC · local limits | A growing prefix count includes dead nodes. The upper cover controls dimension, not cardinality. The lower bound L does not produce new infinite paths. |
| F11-NF · number fields | A local digit isometry alone transfers to other completions. The positive-order argument in K, the two integer valuations of the code, and the cyclic dyadic slope estimate in N have separate hypotheses. No global norm-drift inference is drawn. |

### Elimination filter and open gaps

| Proposed implication | Verdict | Decisive reason |
|---|---|---|
| Two slope primes preclude a universal interpreter | [P] refuted | A and C |
| Strict homogeneous height 3 can route two unbounded counters to an undecidable hit | [P] refuted | D reduces crossing returns to one weighted coordinate |
| Homogeneous universal HIT gives ALL hardness for 1 | [P] refuted | outside cofactor invariant |
| Negative product alone simplifies unrestricted pure halving | [P] no degree reduction | F preserves both decision problems |
| Bounded positive delay permits faithful universal configuration simulation | [P] refuted | G, periodic inputs |
| Global reversibility on $Z_m$ supplies an interpreter | [P] refuted for these RCWA tables | I |
| A contracting integer simulator with arbitrary finite fuel proves single-start universality | [P] refuted | J has a decidable single orbit |
| All tree invariants are sign-blind | [P] refuted | depth-2 transposition |
| Two generators can fill the binary automorphism group or have finite index | [P] refuted | the infinite signature quotient |
| Small fixed set, large group or indefinitely doubling cycles force the standard basin | [P] no valid bridge | different time evolutions and the five controls |
| Minimum universal modulus, minimum unrestricted affine alphabet size | [H] incomplete | height is optimized, general encodings remain |
| Pure halving, including constant 3, and general noninvertible Haar with outside primes | [H] incomplete | require unrestricted integer simulation or a decision algorithm, not an orbit with chosen fuel |
| Cardinality of the standard infinite fixed set and full rational periodic classification | [H] incomplete | N gives dimension zero and K covers only specified denominators |
| Full cycle-count asymptotics, sharp ff order, ff 35 path classification, multiplier-5 branch status | [H] incomplete | exact finite recursion and bounds above leave these gaps |

[P] The research program’s asymmetric proof obligations would be (i) a necessary probe forced by a positive off-basin integer, (ii) an obstruction to that probe using both carries and constant offset, and (iii) a pointwise margin surviving the controls. None is supplied by replacing the probe with a short coding cycle. [H] The canonical Collatz conjecture remains open.

### Reproduction and audit scope

[C] The Stage-1 bundle is described in [the Stage-1 record](../autopsies/wave114a-c121-conway-frontier-and-c122-tree-automorphism.md). Its driver runs under `ulimit -v 240000` with `timeout 12s` per job. It checks an input manifest and the frozen statement digest, builds the C/C++ sources in a fresh temporary directory, and compares every fresh output against a list of output hashes. A second manifest covers the sources, the driver, the output hashes and the archived outputs. The manuscript digest is kept outside the bundle to avoid a self-hash. No external package, network access, floating-point assertion or repository write is needed. The driver names its bundle directory explicitly, so a relocated replay substitutes that path (Stage 2, M8).

[C] The census computes every shortcut parity word, verifies bijectivity and power-of-two lengths through depth 20, and cross-checks by inverse recurrence through depth 12. The cycle files have columns $n,C(n),\log_2 L_{\max},C(n)\bmod2$, then $N_{n,0},N_{n,1},\ldots$. Group files use the layout in §122.7, with `h-*` for the hull and `g-*` for the two-generator group. In file names $a=0$ indicates the conditional function field. The audit also checks the sibling-bit distinction and finite conjugacy identity, and explicitly follows all five control families. The count of each cycle in the replay uses distinct vertices before the first return.

[P] The paper dependencies are the source lemma → A,C,E,J, the displacement argument → D, the slot count → H, the section formulas → K,L,N and the doubling rule, the layer lemma and finite hull computations → P, and the word identities → Q. The tree and simulation parts have no dependency on one another's unproved hypotheses. [H] **Audit outcome for the full requested classification is INCOMPLETE.** The stated open rows are not assumptions of the positive results. The evidence ceiling elsewhere is paper mathematics with the cited dependencies and reproducible finite tests, without a kernel proof.

---

## Part IV · Stage-2 referee record

### IV.1. Errata absorbed

| ID | Class | Location | Correction |
|---|---|---|---|
| E1 | Repairable | §§122.1, 122.3a, 122.3c, 122.4 | Bernstein–Lagarias locators are corrected. The inverse series is (1.6) in §1, with (4.2) in §4 for $ax+b$; Appendix B contains no series. The order $2^{n-4}$ for $n\ge6$ is Corollary 3.1a. Doubling or staying is Lemma 3.1, and the small-length exception is the remark after Theorem 3.1. The unattributed "two-odd-fixed-point conjecture" is their §2 Fixed Point Conjecture. |
| E2 | Repairable | §121.1 | The Dudenhefner warning is located at §1, Remark 1 and Theorem 21, not §2 and Theorem 6. |
| E3 | Repairable | §121.1 | Kurtz–Simon is now cited in its published TAMC 2007 version. The linked file is an unfinished 2006 preprint whose main section is empty, and its Theorem 1.6 is Conway's theorem quantified over all starts $2^k$. |
| E4 | Repairable | §121.1, Theorem C | The missing attribution is added: homogeneous universality is due to Conway (1972, *FRACTRAN* 1987), with the Michel–Margenstern survey. These are context, not proof inputs. Theorem C is tagged [P][R: attribution], and its new content (slope support $\{2,3\}$) is stated. |
| E5 | Repairable | §122.7 | The Grigorchuk value $5/8$ is attributed to Grigorchuk (2000), with the re-proof as Theorem 3 of the Arzhantseva–Šunić appendix. It is not attributed to the host paper. |
| E6 | Repairable | §122.7 | The unreachable Gupta–Sidki link is replaced by Sidki (1987) and Fernández-Alcober–Zugadi-Reizabal (2014). |
| E7 | Repairable | §0, §§121.5–121.6, Part III | The scope baseline is updated: this dossier is registered as Tests 150–151. Internal references now use repository-relative links, and Dossiers #4 and #16 are marked Stage-2 certified. |
| E8 | Repairable | Part III, reproduction | Host-specific reproduction instructions are replaced by a host-independent description of the bounded replay. |
| M1 | Minor | Lettering | There is no Theorem O, and "Theorem M" names the transfer-audit table. Summaries saying "K–Q" mean K, L, N, P and Q. |
| M2 | Minor | Theorem D | The strip reduction and weighted coordinate form a compressed sketch. It is correct in outline, and a full write-up needs no new input. The key planarity lemma was stress-tested (§IV.2). |
| M3 | Minor | Theorem E, [C] | The executable grid rule is partial on cofactor-bearing (malformed) inputs, where the paper rule is the identity. No fault occurs on cofactor-free inputs, and the [C] claim concerns those only. |
| M4 | Minor | Citations | Pagination is clarified for Lagarias (arXiv p. 21 is §8) and Rozier (§3.6 on p. 14; Table 3 and Conjecture 4 on p. 15, for odd cycles). For Basilica at $p=2$ the credit to Bartholdi is recorded. For the Hanoi towers, Grigorchuk–Šunić is the primary source. |
| M5 | Minor | Theorem L | The bound is conservative: $F_{300}/(300\log_2300)\approx35$. No sharper growth claim is made. |
| M6 | Minor | §122.6 | For multiplier 5 the order of $\Phi$ modulo the normal closure of $t,M$ in $H_n$ is 4 for $5\le n\le10$. This is consistent with leaving the branch question [H], and is suggestive only. |
| M7 | Minor | [C] scope | Three finite claims were replayed bit-exactly but not recomputed independently within the cap: the depth-10 derived rows of the two carry-free blocks (independent through depth 9), the 569 splices for ff 35 at $n=256$, and the weight certificate behind $F_n\le2^{14}\cdot32\cdot15^{n/12}$ (checked numerically for $n\le300$). No other result depends on them. |
| M8 | Minor | Replay | The Stage-1 driver names its bundle directory, so a relocated replay substitutes that path. |
| M9 | Minor | Theorem A | The all-start clause follows the Kurtz–Simon pattern. The new content is the three-slope alphabet and its minimality for multiplicative dictionaries. |
| M10 | Minor | Theorem J | One sentence is added: every class at the root label is a filler, so $t$ strictly decreases unless $x=1$. |
| M11 | Minor | §122.3a | First person is removed. |
| M12 | Minor | Theorem P | No dimension value beyond the certified intervals is asserted. A closed form for $\delta$ is not claimed. |

[P] (Stage 2) Items re-derived with no change needed:
- **Source lemma.** The robust trial-bound machine and the prime-power two-register compilation.
- **Theorem A.** The dictionary (the three vectors sum to zero), the offset $Nc+d(j-N)-a(i-N)$, the ceiling auxiliaries and cleanup $\lceil t/2\rceil$.
- **Theorem B.** Saturation, at most $1+\max(0,e)$ calls, the lift bound $x_s\ge1+km$ and monotone circuits.
- **Theorem C.** $\operatorname{ord}_{5^h}2=4\cdot5^{h-1}$ and $m\ge30$.
- **Theorem D.** The height-3 move set $\{0,\pm(1,0),\pm(0,1),\pm(1,-1)\}$, the torus intersection form, and weighted coordinates $b\,u$ and $a\,v$ with unit slope.
- **Theorem E.** Kummer independence by norms, the Frobenius conditions, winding segments shorter than $\ell$, column spacing at least 3, and the modulus.
- **Theorem F.** $b=Lc+2^ei_j-ai_s$ is odd, with image $2^{e-1}(Lu'+i_j)$.
- **Theorem G.** The inequality and its corollaries.
- **Theorem H.** The recursion, the mass bound $\lambda^{E-1-n}$ and the odd-source mass $2^{-E-1}$.
- **Theorem I.** $a_*\le d$, and $a_*=d=1$ when invertible.
- **Theorem J.** $6L-108N>253N$, $252(k+1)<Pk$, and the stride $252$ with watched part 36.
- **Theorem K.** $E_1=q-1$, $b\mid2^\ell-3^K$, $b\mid3^K-1$, $\prod(3+1/y)=4^K$, $\operatorname{ord}_{19}2=18$ and $3^9\equiv-1\pmod{19}$.
- **Theorem L.** $T^m(2^m-1)=3^m-1$, both quotient classes modulo 8, $\sigma^{2r}(1/3)=-2/3$ and $T^{2r}(1/3)=2$.
- **Theorem N.** (1)–(3), including the cyclic-slope bound, the Jensen step, the total-variation estimate $1+\delta L$ and the number of scales.
- **§122.4.** The doubling rule and its consequences.
- **Theorem P.** Steps 1–5, including the shift-invariant ideals, the Lucas test function, codimension $<2L$, $d_j\le2Lj$, the tail $2L(n+1)/2^n$ and $\alpha^2(x)=t^{-1}xt$.
- **Theorem Q.** $v_u(P_K)=2^{v_2(K)}-1$ for $K\ne0$, continuity, and vanishing on rigid stabilizers.

### IV.2. Stage-2 verification record

[C] The referee code was written from the definitions in this text, without reusing Stage-1 programs. Each job ran under `ulimit -v 240000` and `timeout 12s`. All arithmetic was exact: integers, rationals and $\mathbb F_2$-polynomials. The group orders used a layered polycyclic sequence with pivots at the lowest moved vertex and full square, commutator and generator closure; its correctness argument is downward induction on layers. Derived subgroups used $[N,N]=\langle\langle[x,b]:x\in\text{normal seeds of }N,\ b\in\text{basis of }N\rangle\rangle_G$.

| Block | Independent recomputation | Result |
|---|---|---|
| §§122.2–122.4 census | $\Phi_n$ on $\mathbb Z/2^{20}$ and $\mathbb F_2[z]/z^{20}$ for all eight laws: bijectivity, $F_n$, $C(n)$, $L_{\max}(n)$, signatures $s_0,\dots,s_{16}$ | all table entries equal; depth-2 identity vs $(1\,3)$; level-4 cycle counts 13 vs 11 |
| Doubling rule | every doubled cycle at levels $\le14$, eight laws | 9,169 tested, 0 failures; popcount of doubled cycles 0 failures |
| 5,+1 | 256 inner composites modulo 32; $B_n$ and $C(n)$ bounds | 0 affine; bounds hold for $n\le20$ |
| Theorem K | exact eventually periodic inverse series, $\lvert p\rvert\le1500$, eleven denominators $3^e19^f$ | exactly $0,-2^j,2^j/3$; both 2-cycles confirmed |
| Theorem L | affine-state fixed tree to depth 300; explicit families at $n=40,64$ | $462\ge448$ and $102\ge90$ at $n=64$; disjoint; all members fixed |
| ff 35 | paired states for $181/5$, $2869/5$; direct fixedness to depth 160; $F_n$ to 120 | equal; $F_{120}=12274$ |
| Theorem N | fiber means for $3\le L\le8$, four integer laws | $\le1+2L$ (tight $2L-1$ for $3x+1$) |
| §122.7 orders | $g_n,h_n$, $n\le10$, eight laws | 160/160 equal |
| §122.7 derived series | integer blocks through depth 10, carry-free blocks through depth 9, partner laws included | all entries equal |
| Theorem P | $d_j$ and the three intervals; rigid element modulo $2^{14}$ | $[647,691]$, $[216,304]$, $[839,883]$; $L=2,4,2$ confirmed |
| Theorem Q shadow | order of $\Phi$ modulo the normal closure of the other generators in $H_n$ | $a=3$: $1,1,2,2,4,4,4,4,8,8$; ff: $1,1,1,2,2,2,4,4,4,4$; both meet the predicted floors |
| Theorem A | own $\{2,3/2,1/3\}$ compiler, mortal and non-mortal machines | 504/504 HIT agreements; 3000/3000 vs 937 provable non-hits |
| Theorem C | own compiler with $P=25$, $L=20$ | 100/100 agreements |
| Theorem D lemma | 5,600 biased random torus fields with height-3 moves; height-4 axis moves for contrast | never two winding classes at height 3; 32 non-parallel fields with $\pm2$ jumps |
| Theorem E | address primes at $\ell=101$ and existence for seven smaller $\ell$; decoding; grid artifact through an independent validator and interpreter | all conditions hold; 40/40 clean codes agree |
| Theorems F, H | offsets, orbit, 12,288 macros; $w_{11}$ and class counts | all equal |
| Theorem J | own construction with $N=5$, $L=625$, $m=675000$ | exact Haar at resolution 6480; all slopes $<1$; all tested integers reach 1; hits of $H$ exactly at $k=3u+v+2$ |

[C] In total there were more than 100,000 exact checks and 0 mismatches. The Stage-1 replay separately reproduced all 32 outputs and both manifests. External inputs were checked in their primary texts where reachable: Lenstra (Ch), Bernstein–Lagarias, Rozier, Lagarias, the Arzhantseva–Šunić appendix and D'Angeli–Donno–Nagnibeda. The Kurtz–Simon preprint was read in full; its published TAMC version was identified bibliographically but not read. Conway (1972) was checked through Lagarias's annotated bibliography and overview, §3, not first-hand. Internal inputs were checked against the published dossiers for scope and hypotheses. Dossier #16's sparsity clause 99.3(4) needs a negative component, as §121.6 states.

**[H] `Collatz.Conjecture` remains OPEN.** Nothing in this dossier excludes a divergent orbit or a nontrivial cycle.
