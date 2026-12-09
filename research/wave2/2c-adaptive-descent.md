# Track 2C · Adaptive joining and sign-sensitive coalescence

**The first odd run can identify a successful join, but its length alone cannot bound the search.** For every exact first-run length $K\ge1$, arbitrarily large members of the Wave 1 mixed barrier join a smaller seed within $2K$ shortcuts. On another infinite family, both trajectories take a positive number of steps and meet before the larger seed drops. In the opposite direction, even the fixed stratum $v_2(n+1)=3$ contains arbitrarily large seeds defeating **every** smaller seed and **both** independent clocks up to any prescribed budget. The latter theorem holds in the standard clock as well.

Two separate reductions reach the frozen conjecture. Convergence on $20\bmod27$ suffices. Alternatively, constructing smaller joins on 910 of 36,864 joint residue classes suffices. A mixed binary–ternary rewrite system gives a third equivalent formulation, and a six-rule subsystem separates the two signs of $3n\pm1$ by a finite-dimensional matrix. The full positive conjecture remains open.

## 1. Lean-checked adaptive families

Write $T(n)=n/2$ on even inputs and $(3n+1)/2$ on odd inputs. Unless a clock is explicitly called standard, depths below count applications of $T$. The standard map takes two steps for one odd shortcut. Let $n=2^K m-1>1$ with $m$ odd, and put $X=3^K m$. All the first $K$ inputs are odd, $T^K(n)=X-1$ is even, and $T^{K+1}(n)=(X-1)/2$.

**The first valley is decided exactly.** Let $e=v_2(X-1)$, so the valley $u=(X-1)/2^e$ is odd. The first climb is increasing and the next $e$ steps are halvings. Thus every iterate through time $K+e$ is at least $n$ exactly when $2^e n+1\le X$. Theorems `block_endpoint` and `block_residual_iff` also hold for shorter prescribed halving blocks. The CRT theorem `mixed_cylinder_independent` realizes *any* odd value of $X\bmod 2^h$ at arbitrarily large seeds, with an independently prescribed $3^d\mid n$. Choosing $X\equiv1\pmod{2^K}$ gives `adaptive_join_family` for every $K\ge1$. Its time-$2K$ endpoint is positive and strictly smaller.

For a quantitative description, take the least $E$ with $2^{K+E}>3^K$. For $m\ge2^E$, `first_valley_threshold` proves that a first-block drop occurs exactly when $e\ge E$. As a counting consequence, inside the stratum of exact $K$ with $3^d\mid n$, the relative natural density of these successes is $2^{1-E}$. Indeed $m$ ranges over the odd residues subject to one independent ternary congruence, and exactly one odd residue modulo $2^E$ solves $3^K m\equiv1\pmod{2^E}$. The threshold is kernel-checked. The density follows here by counting residue classes.

**A join can beat a drop.** For every even $\ell\ge2$, take the first $K$ satisfying $2^{K+\ell}\le3^K$. Then $\ell\le K$ and
$$
1\le \frac{3^K}{2^{K+\ell}}<\frac32.
$$
Choose the CRT class $3^K\mid n$, $X\equiv1\pmod{2^\ell}$. For sufficiently large representatives, $y=(X-1)/2^\ell\ge n$ and $u=(2y-1)/3<n$. Since $K>0$ and $\ell$ is even, $y\equiv2\pmod3$, so $u$ is an odd positive integer and $T(u)=y=T^{K+\ell}(n)$. Every iterate of $n$ up to the meeting is at least $n$. The theorem `adaptive_join_before_drop` quantifies over every even $\ell$ and every lower bound on $n$. Wave 1's fixed ternary progression supplies a different unequal-clock identity. This construction works at unbounded mixed-barrier orders, with larger-side clock at most $2K$.

| $\ell$ | $K$ | Larger seed $n$ | Smaller seed $u$ | Meeting value $y$ |
|---:|---:|---:|---:|---:|
| 2 | 4 | 2,511 | 2,119 | 3,179 |
| 4 | 7 | 3,002,751 | 2,137,701 | 3,206,552 |
| 6 | 11 | 10,557,429,759 | 9,512,415,617 | 14,268,623,426 |

## 2. Lean-checked second-run obstruction

For $L\ge1$, precisely one halving after the first climb and precisely $L$ odd inputs after it are equivalent to
$$
v_2(X+1)=L+1,\qquad\text{equivalently}\qquad
X\equiv 2^{L+1}-1\pmod{2^{L+2}}.
$$
This follows from $((X-1)/2)+1=(X+1)/2$, with the exact powers of two checked by `second_run_iff` and `twoExact_iff_mod`. For each **fixed** $K\ge2$, `second_run_family` realizes every $L\ge1$ inside the mixed barrier, at arbitrarily large $n$, without a strict drop through time $K+1+L$. This condition specifies the run shape. By itself it says nothing about an incoming trajectory.

**Even arbitrary smaller-seed joins can fail at fixed $K$.** For every $H,N$, `no_standard_horizon_at_three` gives
$$
 n>N,\qquad n\equiv7\pmod{16},\qquad 3^{H+4}\mid n,\qquad
 \forall s,t\le H,\quad \operatorname{iter}(s,m)=\operatorname{iter}(t,n)\ \Longrightarrow\ m\ge n
$$
for every natural $m$. Here $\mathrm{iter}$ is iteration of the frozen standard map. The shortcut theorem `no_uniform_horizon_at_three` works with $3^{H+3}\mid n$. Thus any proposed budget $f(v_2(n+1))$ fails at the single value $f(3)$. The second run and the ternary valuation grow across the witnesses.

The proof uses the word $OOOE O^r$. At target time $t=r+4$ its shifted numerator is
$$
  2^t(T^t(n)+1)=3^r(27n+35).
$$
For a competing word of length $t$ from $z$, write $w=3^{\#O}$ and $b=3^r$. The shifted numerator lies between $w(z+1)$ and $w(z+1)+27b$. Ternary divisibility gives $w\mid n$, so a tie forces $z\ge27b(n/w)$ and $w\le35b$. For a competing clock $d$ steps shorter, pad its seed to $z=2^d m$. The maximal word growth excludes $d\ge3$ if $m<n$. For $d=0$ the slope forces $m\ge n$. For $d=1$ a smaller seed would require $2m=n$. For $d=2$ it would require $3n\le4m<3n+3$, impossible at $n\equiv3\pmod4$. A longer competing path splits into an initial $d$ steps and a terminal $t$-word. The block bound and shifted inequalities force any putatively smaller seed to start with $d$ halvings, reducing to the equal-clock case. The first three target times use Wave 1's original barrier. The final conversion aligns an ordinary endpoint with a shortcut endpoint on both trajectories.

## 3. Lean-checked reflection and modular reductions

For $Q=2^k$, a positive-sign cylinder with base $r$ has endpoint $T_+^k(r)+Aq$ at $r+Qq$, where $A=3^{\#O}$. `same_block_iff` characterizes uniform collisions by equal slope and equal intercept. More generally, `reflected_sum` gives $T_+^k(r)+T_-^k(u)=Aa$ whenever $r+u=Qa$. Reflection therefore sends a pair $x<y$ to $Q-y<Q-x$. The test for eliminating a survivor inspects the *larger* member, so reflection changes which orbit must stay above its start.

| Map | First effective same-block depth | Smaller and larger residues | Common endpoint on block $q$ | Evidence for minimality |
|---|---:|---|---|---|
| $3n+1$ | 6 | 14, 15 | $20+81q$ | Lean |
| $5n+1$ | 13 | 1,635, 1,637 | $3,123+15,625q$ | Exact enumeration. Lean proves the uniform witness, its first meeting, and survival. |
| $3n-1$ | 29 | 282,858,839, 282,858,841 | $612,355,633+3^{19}q$ | Lean |

At depth 3, positive residues 4 and 5 meet at $3q+2$. The positive larger seed already drops. Their negative reflections 3 and 4 meet at $3q+1$ and the larger reflected seed is even. At depth 6, positive seed 15 follows $15,23,35,53,80,40,20$ and survives on every lift. The reflected negative pair is 49 and 50. Their endpoints agree, and 50 drops immediately to 25. These examples explain the direction of the effect. The absence of *every* effective negative collision through depth 28 needs an additional argument.

`minus_surviving_collision_gap` proves $5(y-x)\le k+2$ whenever a uniform minus collision from $x<y$ at depth $k$ has a surviving lift of $y$. At depth 28 this leaves six possible initial gaps. During the search, let the two endpoint lines be $X+Aq,Y+Bq$, let $P$ be the elapsed dyadic period, and let $R$ be the remaining budget. A surviving tie requires $P\le A$ and
$$5PBX\le 5PAY+RAB+2PB.$$
The gap inequality is invariant under adding the same block index to both lines. The proof propagates it backward through the two possible parity lifts. The kernel checker prunes pairs that violate it and tests both lifts of every remaining unequal pair. Together with the explicit depth-29 cylinder this proves exact minimality. The Python replay takes 5,582 calls including immediately pruned nodes. Wave 1's independent scan checks 3,524,586 surviving words and 5,131,120 candidate pairs.

**Depth-12 reduction by smaller joins.** The pure sieve leaves 226 of 4,096 dyadic classes. The verified refinement of the 16 Wave 1 classes leaves 182 of their 256 lifts after checking additional drops and adjacent affine collisions. A ternary refinement removes $n\equiv2\pmod3$ via the smaller predecessor $(2n-1)/3$ and $n\equiv4\pmod9$ via the three-step predecessor $(8n-5)/9$. The five ternary residues left are $0,1,3,6,7\pmod9$. By `conjecture_iff_joint12`, unrestricted smaller joins on the remaining **910 of 36,864 classes (2.469%)** are equivalent to the conjecture. Lean checks the lists, cardinality, and CRT indexing. The count describes the obligations of this particular sieve.

**Single-progression convergence reduction.** `hits_one_or_twenty` proves that every positive shortcut orbit reaches 1 or $20\bmod27$. Consequently every orbit avoiding 1 visits $20\bmod27$, and the standard conjecture is equivalent to convergence for all $n\equiv20\pmod{27}$. The separate theorem `strongly_sufficient_two_mod_nine` gives a strongly sufficient set in the full sense of Monks et al. Every positive shortcut orbit visits $2\bmod9$, and so does every infinite backward path that stays coprime to three. For the backward direction, order the remaining unit residues from low to high as $1,5,7,8,4$. Every backward edge avoiding 2 lowers this residue rank except a self-edge at 8, which strictly lowers the positive integer. This lexicographic decrease rules out an infinite avoiding path. [Monks et al., *Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph*, Theorems 5.7 and 6.4 and Corollary 5.8](https://arxiv.org/pdf/1204.3904)

The Lean proof gives a direct integer rank. Multiples of three halve until they reach an odd input, whose next value is a unit modulo three. Residue 13 goes to 20. Residue 26 can follow odd steps growing in that same class, but each consumes a factor of two from $n+1$ before an even step takes it to 13. On all other unit-to-unit transitions outside the target and these two residues, $c(n\bmod27)n$ strictly decreases for $n>1$. The coefficients on residue groups are $7$ on $\{1,7,10,16,19,25\}$, $4$ on $\{2,5,11,14,23\}$, $3$ on $\{4,22\}$ and $2$ on $\{8,17\}$. Lean checks intercept and slope inequalities on the 54 parity/residue classes. The progression theorem concerns an orbit's later visits. The dyadic sieve concerns its **least** possible nonconverging start. In particular $20\bmod27$ is already a class with a smaller predecessor. Intersecting the two residual sets would lose the induction argument.

## 4. Lean-checked rewriting and a sign-sensitive matrix

Use words $LwR$ with an implicit leading value 1. Read left to right. The symbols $f,t$ append a binary 0 or 1. Digit $j$ in radix $a$ appends $j$ via $x\mapsto ax+j$. For the control map $(an+b)/2$ on odd inputs, there are three rule forms.

- At the right boundary, erase $f$ or replace $t$ by radix-$a$ digit $(a+b)/2$.
- Internally, swap binary digit $i$ and radix-$a$ digit $j$ to radix-$a$ digit $\lfloor(ai+j)/2\rfloor$ followed by binary digit $(ai+j)\bmod2$.
- At the left boundary, replace radix-$a$ digit $j$ by the binary suffix of $a+j$, omitting its leading 1.

For $a=3,b=1$ these are the 11 rules of Yolcu, Aaronson and Heule. Lean stores the digits least-significant first and encodes the two boundaries by list positions. `mixed_termination_iff_conjecture` proves equivalence between the frozen conjecture and **strong normalization of every well-formed mixed numeral under every rule schedule**. Conversion preserves value and strictly decreases a separate natural weight. A dynamic rule advances the shortcut map, every positive integer has a numeral, and every numeral of value greater than one has a successor. These facts give both implications. The domain of the Lean theorem is words with one implicit left and one implicit right boundary. [Yolcu, Aaronson and Heule, *An Automated Approach to the Collatz Conjecture*, §3.2](https://arxiv.org/pdf/2105.14697)

**Retain six rules.** Keep both dynamic rules, the two swaps $f1\to0t$ and $t1\to2f$, and the two leading rules $L0\to Lt$ and $L2\to Lft$. For the plus sign define $W(\varnothing)=0$. In alphabet order $(f,t,0,1,2)$, the score vectors for the first and subsequent digits are
$$\alpha=(1,4,5,10,3),\qquad \beta=(1,1,0,10,0).$$
These are homogeneous dimension-three natural matrices. Start at column $(0,1,1)$ and apply the digit update $(S,I,C)\mapsto(S+(\alpha_d-\beta_d)I+\beta_d C,0,C)$. The first coordinate strictly decreases for every permitted context in the positive subsystem. In the minus subsystem, the only changed rule is $tR\to1R$. The numeral for 5 admits the following seven-rewrite loop between fixed boundaries.
$$ ft\to f1\to0t\to01\to t1\to2f\to2\to ft. $$
Thus the separation holds independently of search bounds. Lean proves `matrix_product_correct`, `six_plus_terminates`, and `six_minus_fails`.

**Where orientations fail.** A strictly descending scalar accumulator with inflationary $f$ and monotone $t$ cannot orient both $tR\to2R$ and $L2\to Lft$. Together they would force $t(f(z))<t(z)$ while $z\le f(z)$. This is `scalar_two_rule_obstruction`. The three-coordinate proof evades this scalar constraint. Its failure on the full system is also localized. Restoring $f2\to1f$ increases $W$ by 10 in every position. Restoring $t0\to1t$ increases it by 7 at the left or 10 internally. The omitted $t2\to2t$ ties, and $f0\to0f$ ties internally and increases by 5 at the left. The remaining leading rule $L1\to Lff$ actually decreases $W$ by 8. Prior work gives multistage proofs for positive-sign subsystems with a rule removed. The six-rule comparison here uses the same structural restriction on both signs. [Yolcu et al., §4.3](https://arxiv.org/pdf/2105.14697)

## 5. Computational evidence and limits of the searches

The Python experiment checks every local redex on every mixed word with at most four digits. Its order tests use symbolic context inequalities. The scalar search ranges over strictly increasing linear and quadratic digit polynomials with the coefficient restrictions specified in the script. The matrix search enumerates a four-parameter family of first-position weights.

| Map | Local redexes checked | Scalar polynomials ranking all conversions / 3,840 | Scalars ranking six / full | Matrices ranking six / 825 | Matrices ranking full |
|---|---:|---:|---:|---:|---:|
| $3n+1$ | 1,296 | 28 | 0 / 0 | 62 | 0 |
| $3n-1$ | 1,296 | 28 | 0 / 0 | 0 | 0 |
| $5n+1$ | 4,420 | 5 | 0 / 0 | 0 | 0 |

For $5n+1$ the rules use binary and quinary digits, with right-boundary replacement $tR\to3R$. Its six-rule test retains the same left-hand-side patterns, with the radix-appropriate right-hand sides. The full control systems replay genuine loops at 5 and 17 for $3n-1$, and 13 and 17 for $5n+1$. The bounded searches alone give no conclusion about arbitrary matrix dimensions or all polynomial orders for the positive system.

For a numerical potential, let $K(n)=v_2((a-2)n+b)$ for $n>1$ and use $V_c(n)=\operatorname{bitlength}(n)+cK(n)$. We tested $2\le n\le4096$, $c=0,\ldots,6$, allowing a root hit or strict potential decrease within $2(K(n)+1)$ steps. Every candidate failed on each map. At $c=2$ the numbers of failing seeds were 853, 857 and 1,181 respectively. All three have a counterexample at 6. These are counterexamples to the specified rank and budget.

The two-sided inverse search also tested fixed **both** valuations $v_2(n+1)=v_3(n)=3$. It selected 54 representatives at each horizon, by taking 81 successive lifts of the prescribed second-run dyadic residue inside $27\mid n$ and removing multiples of 81. At horizons 12, 24 and 36 respectively, 54, 52 and 53 representatives defeated all smaller seeds. For horizon 36 one such seed is **21,460,838,068,071**. The search follows every integral inverse branch that could reach a smaller seed and checks its pruning against direct enumeration on small inputs. Lean independently certifies both exact valuations and every pair of clocks through 36 for this particular seed in `fixed_valuations_thirty_six`. The other reported sample counts are computational. The uniform impossibility theorem above allows $v_3(n)$ to grow.

## 6. Wave 3 obligations

1. **Test the joint valuation budget.** For fixed $v_2(n+1)=v_3(n)=3$, decide whether the minimum possible joining horizon is unbounded. The current proof uses $3^s\mid n$ to make the incoming affine coefficient divide $n$. That is the specific inference to replace for incoming clocks $s>3$.
2. **Construct a global induction witness.** On each of the 910 remaining joint classes, find a smaller positive seed and two finite meeting times. An alternative is to prove convergence on the single progression $20\bmod27$. A return map on that progression still needs a well-founded decrease. First arrival alone only gives the reduction.
3. **Extend the matrix certificate past the offending swaps.** A candidate for the full positive system must handle repeated $f2\to1f$ and $t0\to1t$ in arbitrary well-formed contexts. The accepted integer rank, the two scalar-rule contradiction, and the negative loop provide three direct checks of a proposed extension.

## Reproduction

From the project root run the two commands below. The optional Python flag also repeats the independent Wave 1 depth-28 exhaustive search. The Lean module includes a kernel proof of that exclusion using the gap bound.

```sh
lake env lean Collatz/Wave2/AdaptiveDescent.lean
python3 -B scripts/wave2_2c.py --verify-minus-minimum
```

All 49 public theorems have a `#print axioms` audit. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. The finite decisions use kernel reduction. The target is the original positive-natural `Collatz.Conjecture`, with frozen statement SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [Lean module](../../Collatz/Wave2/AdaptiveDescent.lean) · [Reproduction script](../../scripts/wave2_2c.py)
