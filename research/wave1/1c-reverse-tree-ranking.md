# Wave 1C · Reverse trees, coalescence, and well-founded descent

For the ordinary Collatz map, it suffices to join each positive start greater than one to the trajectory of a smaller positive integer. **The required search depth is unbounded even if one can choose any smaller integer and run the two trajectories for different times.** For each horizon $K\ge1$, the simultaneous congruences $2^K\mid n+1$ and $3^K\mid n$ give an entire progression on which every such attempt fails through $K$ shortcut steps on each side. At $K=8$ one example is $1{,}043{,}199$. The proof below gives a logarithmic worst-case lower bound.

A kernel-checked sieve leaves 19 of the 256 residue classes at depth eight. Three of those classes join their smaller neighbors, leaving **16 classes** on which an unrestricted joining theorem would imply the frozen conjecture. The experiment at depth 22 leaves 75,969 of 4,194,304 classes with the same type of merge. The outstanding obligation is to produce a terminating witness construction on the residual inputs. `Collatz.Conjecture` remains open.

## Maps, clocks, and the induction obligation

The frozen `Collatz.step` sends an odd $n$ to $3n+1$ and an even $n$ to $n/2$. The experiment uses $F_{a,b}(n)=(an+b)/2$ on odd inputs and $n/2$ on even inputs, with $(a,b)=(3,1),(3,-1),(5,1)$. A shortcut segment of length $j$ with $s$ odd inputs takes $j+s$ ordinary steps. For example, $3\to5\to8\to4\to2$ first drops at shortcut step 4 and ordinary step 6. All numerical depths and glides below use the shortcut clock. A glide ends at the first strict drop below the start. Root depth ends at the first visit to 1.

For the ordinary reverse tree, start with 1, include $2y$ whenever $y$ is included, and include $(y-1)/3$ when $y\equiv4\pmod6$ and $y>4$. Removing the return edge $4\to1$ in the reverse graph leaves one directed path from the root to each included vertex. Reversing that path is exactly a finite forward orbit to 1. In the odd-only Syracuse tree, the odd predecessors of an odd $y$ are $(2^e y-1)/3$ for $e\ge1$ with $2^e y\equiv1\pmod3$. For $y\equiv1,2\pmod3$, respectively, the admissible exponents are even, odd. Multiples of three have no odd predecessor. Infinitely many children at the other vertices give no membership test for an arbitrary proposed vertex.

If every $n>1$ drops, choose a smaller positive iterate, use strong induction on its value, and concatenate the two finite segments. In the other direction, hitting 1 supplies a strict drop for each $n>1$. The analogous induction works for an equality $F^t(n)=F^s(m)$ with $0<m<n$. Since 1 is periodic, the tail of a rooted orbit still hits 1 even when the meeting occurs after its first root visit. A hypothetical least positive integer outside the rooted component would therefore have neither a strict drop nor any join to a smaller seed. It could feed a foreign cycle or have an orbit of pairwise distinct terms. Ruling out cycles alone leaves the second case.

## Why an arbitrary fixed joining horizon fails

Here is a proof for all three maps. Fix $K\ge1$, write $b=\pm1$, $a\in\{3,5\}$, and take $n>1$ satisfying

$$
   a^K\mid n,\qquad 2^K\mid (a-2)n+b .
$$

Then for every $0\le s,t\le K$, every positive $m$ with $F^s(m)=F^t(n)$ satisfies $m\ge n$. This quantifies over **all** smaller seeds, including choices made using other moduli or the entire input.

1. Put $L=a/2$ and $h=1/(a-2)$. On the odd branch, $(a-2)F(n)+b=L((a-2)n+b)$. The dyadic congruence forces $t$ consecutive odd inputs, giving $F^t(n)=L^t n+bz_0$, where $z_0=h(L^t-1)$.
2. Trace the actual $s$-step path backwards from $F^t(n)$ to $m$. In parallel, start at the rational $z_0$ and use the same even/odd choices with the **plus-sign** formal inverse maps $E(z)=2z$ and $O(z)=(2z-1)/a$. After $i$ inverse steps containing $o_i$ odd inverses, the actual vertex equals $\lambda_i n+bz_i$, where $\lambda_i=L^t2^i/a^{o_i}$. This identity follows one letter at a time and allows either sign of the actual map.
3. Every $z_i\ge0$. Until $i=t$, induction gives $z_i\ge h(L^{t-i}-1)$ because $E(z)\ge O(z)$ for $z\ge0$. If the path continues, $\lambda_i n=2^{i-t}a^t n/a^{o_i}$ is an integer for $i\ge t$ by $a^K\mid n$, hence so is $z_i$. From a nonnegative integer, doubling preserves nonnegativity, and the only potentially negative odd inverse is $O(0)=-1/a$, excluded by integrality.
4. Apply the forward plus-sign letters from $z_s$ back to $z_0$. In the coordinate $z+h$, an odd letter multiplies by $L$, and an even letter divides by two and adds $h/2$. Thus $L^t h=z_0+h\ge(a^{o_s}/2^s)(z_s+h)$, so $0\le z_s\le h(\lambda_s-1)$ and $\lambda_s\ge1$. For positive sign, $m=\lambda_s n+z_s\ge n$. For negative sign, $m\ge n+(\lambda_s-1)(n-h)\ge n$.

The Chinese remainder theorem gives one progression modulo $(2a)^K$. Its least positive member $n_K$ satisfies $a^K\le n_K<(2a)^K$. In particular the hard inputs occupy at least $(2a)^{-K}$ of the integers at horizon $K$. Let $J(n)$ be the least possible $\max(s,t)$ in a join to a smaller seed, or infinity if there is none. Then $J(n_K)>K>\log_{2a}n_K$. This excludes even a universal $o(\log n)$ depth budget. It is compatible with a finite, input-dependent search. The congruence classes are nested, but every positive integer has finite $a$-adic valuation. The construction changes the witness as the budget grows.

The obstruction has a constructive counterpart. For $3n+1$, take $n=4374q+273$ and $m=4096q+255<n$. Eight odd shortcuts from $m$ reach $16F(n)$, followed by four halvings. Thus $F^{12}(m)=F(n)$. Every $n$ in this class is a multiple of three, so all direct ancestors of $n$ itself are doublings. Moving the meeting point forward by just one step makes the certificate possible. Since $4374=2\cdot2187$, the class contains members with arbitrarily long initial odd runs by the Chinese remainder theorem. As a reference point for a different covering criterion, Monks proves that every nonconstant arithmetic progression contains a seed whose orbit meets a given orbit. For induction one also needs control of the seed's size. [Monks, *The sufficiency of arithmetic progressions for the 3x+1 Conjecture*](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf)

## Exact dyadic sieve

Let $Q=2^k$. The pure survivor set $U_k$ contains a residue $r$ with $0\le r<Q$ precisely when **some** positive $n>1$ in that class has $F^j(n)\ge n$ for every $1\le j\le k$. Thus outside $U_k$ **every** $n>1$ drops by $k$. Survival of an entire class is a stronger assertion. Let $G_k$ denote the classes whose first $k$ parity letters have $a^{s_j}>2^j$ at every nonempty prefix, where $s_j$ counts its odd letters.

The first $k$ parity letters biject with the classes modulo $Q$. A lift by $2^{j-1}$ preserves the first $j-1$ letters and toggles the next, since the odd multiplier in the image difference is a power of $a$. For a fixed prefix the iterate is affine, $F^j(n)=(a^{s_j}n+bB_j)/2^j$, with $B_j\ge0$. In particular

$$
   F^k(Qt+r)=a^{s_k}t+F^k(r).
$$

Every class in $G_k$ has arbitrarily large surviving lifts. For $b=-1$ every contractive prefix drops every lift, so $U_k=G_k$. For $b=+1$, a prefix that drops the *least lift above one* has negative difference slope and drops all larger lifts. If that least lift survives, it witnesses membership in $U_k$. The code checks the additive offset directly, including at the first eligible lifts of 0 and 1. This avoids any dependence on Terras's coefficient stopping time conjecture. At depth 22 the two positive-sign $5n+1$ exceptions to coefficient-only counting are exactly 13 and 17. Both are minima of nonroot cycles. [Terras, *A stopping time problem on the positive integers*](https://doi.org/10.4064/aa-30-3-241-252) · [Rozier and Terracol, *Paradoxical behavior in Collatz sequences*](https://arxiv.org/abs/2502.00948)

The second set $C_k\subseteq U_k$ keeps $r$ only if no $0\le r'<r$ shares its pair $(s_k,F^k(r))$. Equal pairs give $F^k(Qt+r)=F^k(Qt+r')$ for every block index $t$. Conversely, equality for all $t$ forces both affine coefficients to agree. The class 0 cannot collide with a positive endpoint. This rule includes all earlier same-block equal-clock affine merges that persist through $k$. It counts a smaller-seed certificate separately from an actual drop. For example $F_+^3(8q+5)=F_+^3(8q+4)=3q+2$, although the class 5 already drops on its own.

Each entry below is a count with denominator $2^k$. The full residue lists at any enumerated depth are available through `--show-residues`.

| $k$ | $2^k$ | $3n+1\;U_k$ | $3n+1\;C_k$ | $3n-1\;U_k$ | $3n-1\;C_k$ | $5n+1\;U_k$ | $5n+1\;C_k$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 4 | 1 | 1 | 1 | 1 | 2 | 2 |
| 3 | 8 | 2 | 2 | 2 | 2 | 3 | 3 |
| 4 | 16 | 3 | 3 | 3 | 3 | 6 | 6 |
| 5 | 32 | 4 | 4 | 4 | 4 | 10 | 10 |
| 6 | 64 | 8 | 7 | 8 | 8 | 20 | 20 |
| 7 | 128 | 13 | 11 | 13 | 13 | 37 | 37 |
| 8 | 256 | 19 | 16 | 19 | 19 | 72 | 72 |
| 9 | 512 | 38 | 31 | 38 | 38 | 142 | 142 |
| 10 | 1,024 | 64 | 52 | 64 | 64 | 268 | 268 |
| 11 | 2,048 | 128 | 103 | 128 | 128 | 534 | 534 |
| 12 | 4,096 | 226 | 182 | 226 | 226 | 1,010 | 1,010 |
| 13 | 8,192 | 367 | 297 | 367 | 367 | 2,018 | 2,017 |
| 14 | 16,384 | 734 | 593 | 734 | 734 | 3,832 | 3,831 |
| 15 | 32,768 | 1,295 | 1,049 | 1,295 | 1,295 | 7,662 | 7,658 |
| 16 | 65,536 | 2,114 | 1,720 | 2,114 | 2,114 | 15,322 | 15,296 |
| 17 | 131,072 | 4,228 | 3,439 | 4,228 | 4,228 | 29,927 | 29,882 |
| 18 | 262,144 | 7,495 | 6,104 | 7,495 | 7,495 | 59,852 | 59,711 |
| 19 | 524,288 | 14,990 | 12,194 | 14,990 | 14,990 | 116,458 | 116,223 |
| 20 | 1,048,576 | 27,328 | 22,244 | 27,328 | 27,328 | 232,914 | 232,317 |
| 21 | 2,097,152 | 46,611 | 38,019 | 46,611 | 46,611 | 452,881 | 451,848 |
| 22 | 4,194,304 | 93,222 | 75,969 | 93,222 | 93,222 | 905,760 | 903,331 |

At $k=4$ the three pure sets in table order are $\{7,11,15\},\ \{1,5,9\},\ \{1,5,7,9,13,15\}$. For both signs of 3 the pure counts agree through the table. The identity $F_-(-x)=-F_+(x)$ explains their parity correspondence. For $0<r<Q$, the reflected endpoint is $F_-^k(Q-r)=3^{s_k}-F_+^k(r)$. Thus collision groups correspond, but reflection reverses the size order determining which seed is removed. Under the minus sign $F_-^3(8q+3)=F_-^3(8q+4)=3q+1$, and the larger seed is already even.

For another coalescence test, enumerate inverse words of length at most eight directly from $n$. A word of length $d$ with $o$ odd inverses has endpoint $(2^d n-bc)/a^o$. Divisibility picks out one class modulo $a^o$. Integrality at the endpoint implies integrality at each earlier stage because 2 is a unit modulo $a$. Test words with $2^d<a^o$ and certify the comparison at the least member above one on each class modulo $a^8$. The single-step version already removes $2n\equiv b\pmod a$ via $m=(2n-b)/a$. The eight-step rule leaves $3564/6561, 3565/6561, 210000/390625$ respectively. Combining each independent mask with $C_{22}$ gives the following exact counts of **unflagged joint classes**.

| Map | Joint classes left | Fraction left |
|---|---:|---:|
| $3n+1$ | 270,753,516 / 27,518,828,544 | 0.98388% |
| $3n-1$ | 332,336,430 / 27,518,828,544 | 1.20767% |
| $5n+1$ | 189,699,510,000 / 1,638,400,000,000 | 11.57834% |

The factors multiply by coprimality. Retesting a refined joint class can remove additional classes when a small exceptional seed has been excluded. Longer, unequal-clock, or cross-block joins can remove others. Oliveira e Silva describes the computational-verification tradition and credits Roosendaal for improving it. Bařina's 2025 paper reports finite verification through the $2^{71}$ threshold. [Oliveira e Silva's verification account](https://sweet.ua.pt/tos/3x%2B1.html) · [Bařina, *Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0)

At depth 7 under $5n+1$, for example, $n\equiv13\pmod{128}$ survives because it contains 13. Intersecting with $n\equiv0\pmod5$ removes 13. Every remaining seed in that joint class satisfies $F^7(n)=(125n+39)/128<n$, although both separate masks retain the class.

**First effective same-block mergers.** Under $3n+1$ the first occurs at $k=6$, where 15 and 14 have endpoint 20 and four odd inputs. Under $5n+1$ the first occurs at $k=13$, where 1637 and 1635 have endpoint 3123 and six odd inputs. The apparent equality $C_k=U_k$ for $3n-1$ in the table eventually fails. Its first elimination occurs at $k=29$. With $r=282858841$ and $r'=282858839$, both endpoint functions are $3^{19}q+612355633$ on starts $2^{29}q+r$ and $2^{29}q+r'$. The larger seed survives all 29 steps on the entire class.

The optional depth-28 scan certifies the minimality of 29 for this particular merge rule. For two negative-sign words with the same odd count $s$, write their affine numerators as $3^s r-B$ and $3^s(r-d)-B'$. A tie requires $1\le d\le\min(r,\lfloor B/3^s\rfloor)$. The program exhausts 3,524,586 surviving words and all 5,131,120 such candidate pairs at depth 28, with zero ties. An earlier tie would extend to a tie at 28 by choosing the common upper bits to append all odd steps. Those steps preserve coefficient survival, which exactly characterizes $U_k$ for this sign. The result gives a finite-depth distinction among the maps even though their local collisions have similar formulas.

## Growth of the surviving sets

The coefficient counts admit an exact recurrence at any depth without enumerating residues. Start with $c_{0,0}=1$, treat missing entries as zero, and set

$$
c_{j,s}=\mathbf 1_{\{a^s>2^j\}}\big(c_{j-1,s}+c_{j-1,s-1}\big).
$$

Then $\sum_s c_{k,s}$ counts exactly the words in $G_k$. It counts paths constrained at **every** prefix. The following asymptotics refer to the true, offset-inclusive $U_k$ and do not presume that $U_k=G_k$ for positive sign at arbitrary depths.

**Both signs of 3.** Put $p=\log 2/\log 3$ and $H(p)=-p\log p-(1-p)\log(1-p)$. Then

$$
\lim_{k\to\infty}\lvert U_k\rvert^{1/k}=e^{H(p)}=1.9318131064\ldots,\qquad
\lim_{k\to\infty}(\lvert U_k\rvert/2^k)^{1/k}=0.9659065532\ldots.
$$

For the lower bound, take $s=\lceil pk\rceil$. Of every $k$ cyclic rotations of a word with $s$ ones, at least one has all partial sums of “number of ones minus $pj$” positive. Start after the minimum cumulative sum, using the positive total and irrationality of $p$. Hence $\lvert U_k\rvert\ge\lvert G_k\rvert\ge\binom{k}{s}/k$. For the upper bound, at most $k$ classes can have a witness $n\le k$. For any witness $n>k$, every visited input before the horizon is at least $n$. The multiplier at an odd input is at most $(3+1/k)/2$, so terminal survival forces at least $k\log 2/\log(3+1/k)=pk-O(1)$ odd inputs. Count the binomial upper tail using $p>1/2$ and apply Stirling's formula to both bounds. Thus the number of obligations grows exponentially while their fraction tends to zero. Terras and Everett obtained density-one results for finite stopping. Garner studied coefficient stopping and its connection to cycles. [Terras (1976)](https://doi.org/10.4064/aa-30-3-241-252) · [Everett (1977)](https://doi.org/10.1016/0001-8708(77)90087-1) · [Garner (1981)](https://doi.org/10.1090/S0002-9939-1981-0603593-2)

**Positive sign with multiplier 5.** The pure survivor fraction tends to approximately **0.17602578456212**. To see why this limiting fraction is meaningful, use independent fair parity letters to count residues and put $S_j=s_j\log 5-j\log2$. Write $g_j=\Pr(S_i>0\text{ for }1\le i\le j)$. Then $g_k\le\lvert U_k\rvert/2^k$. Fix $h$. For any word that has a contractive prefix by $h$, sufficiently large lifts at that prefix actually drop. There are only finitely many words of length $h$, hence at most a fixed finite number of exceptional *integers* across all those words. For $k\ge h$ this gives $\lvert U_k\rvert/2^k\le g_h+O_h(2^{-k})$. Taking first $k$ then $h$ to infinity proves equality of the two limits.

The exact integer recurrence gives $g_{4000}=0.17602578456212269513083637935\ldots$. A rigorous tail estimate uses $\rho=(2^{1/6}+(2/5)^{1/6})/2<0.99042$ (the sixth powers of 1.122463 and 0.858375 give rational upper checks on the two roots). Markov's inequality bounds $\Pr(S_j\le0)$ by $\mathbb E[e^{-S_j/6}]=\rho^j$. Summing for $j>4000$ gives an error below $2\cdot10^{-15}$. This establishes a positive limiting *fraction of cylinders at growing resolution*. Inferring a density of divergent positive-integer orbits from that fraction would interchange two limits.

## Rooted components and glide records

The reverse BFS expands all positive parents of each vertex, without a cap on intermediate magnitudes. It counts only distinct vertices at their first depth. The independent forward pass tracks the first visit to 1, a repeated state, or exhaustion of the 1,000-step budget. The two passes agree for every seed through radius 32. Numbers below use $1\le n\le10{,}000$.

| Map | In rooted tree by depth 32 | All BFS vertices at depth ≤32 | Reached 1 by 1,000 | Repeated in another cycle | Unresolved at 1,000 |
|---|---:|---:|---:|---:|---:|
| $3n+1$ | 2,528 (25.28%) | 26,762 | 10,000 | 0 | 0 |
| $3n-1$ | 1,595 (15.95%) | 23,127 | 3,244 | 6,756 | 0 |
| $5n+1$ | 202 (2.02%) | 1,465 | 256 | 470 | 9,274 |

| Map | Smallest odd start attaining largest observed root depth | Smallest odd start attaining largest observed finite glide | Strict drops / proved never / censored, among 9,999 starts |
|---|---|---|---|
| $3n+1$ | 6,171 → 165 steps | 703 → 81 steps | 9,999 / 0 / 0 |
| $3n-1$ | 8,165 → 135 | 5,697 → 78 | 9,997 / 2 / 0 |
| $5n+1$ | 9,065 → 134 | 6,125 → 261 | 8,240 / 3 / 1,756 |

The ordinary positive-sign 3 map has just four strict odd glide records in this interval, $(3,4),(7,7),(27,59),(703,81)$ in shortcut time. The largest glide and deepest rooted seed differ because a trajectory can fall below its start long before it reaches 1. For an asymptotic reverse-tree result, Krasikov and Lagarias proved that at least $x^{0.84}$ positive integers up to $x$ have 1 in their orbit for sufficiently large $x$. That lower bound allows an exceptional component. [Krasikov and Lagarias, *Bounds for the 3x+1 Problem using Difference Inequalities*](https://arxiv.org/abs/math/0205002)

Under $3n-1$, 1 is fixed in the shortcut map. The other two observed components have cycles

- $5\to7\to10\to5$, with 3,213 seeds in the sample.
- $17\to25\to37\to55\to82\to41\to61\to91\to136\to68\to34\to17$, with 3,543 seeds.

Each cycle is closed under the deterministic forward map, so reversing a path from 1 cannot reach 5 or 17. Most members of both basins nevertheless drop below themselves. The two cycle minima already suffice to invalidate universal descent. Under $5n+1$, the observed nonroot cycles have minima 13 and 17, with 383 and 87 sampled seeds. Seed 5 enters the cycle of 13 without ever dropping below 5. This is a third way for a specific seed to fail strict descent, even though it is transient. The 9,274 unresolved root searches are right-censored.

## Rankings, transducers, and the Wave 2 obligations

A rank into any well-founded order would close the problem if every positive $n>1$ had a joining trajectory from some positive start of strictly smaller rank. The theorem `conjecture_of_wellFounded_joins` in the Lean file states exactly that interface. Taking rank to be the distance to 1 presupposes that the distance exists. A rank depending only on the last $B$ bits cannot strictly decrease on every nonroot shortcut step. For example, take $n\equiv-1\pmod{2^{B+1}}$, and both $n$ and its strictly larger successor are $-1\bmod 2^B$. The same example defeats a one-step rank strictly increasing with magnitude inside that class, including $\log n$ plus a periodic correction modulo $2^B$. A bounded time budget for descent in *numerical* size, even after arbitrary joins, is ruled out by the earlier theorem. A concrete candidate is $(v_2(n+1),n)$ in lexicographic order. The first coordinate drops by one on each odd shortcut because $F(n)+1=3(n+1)/2$. But $2^{u+1}-2\to2^u-1$ resets that coordinate from zero to $u$. An adaptive proof using this counter must pay for those resets with progress on a larger block.

There is concrete evidence of what a more expressive automaton can prove. Stérin and Woods simulate Collatz with a grid computing binary rows and ternary columns. Stérin's six-tile construction also reads blocks in base 6. Yolcu, Aaronson, and Heule prove that termination of a mixed binary–ternary rewrite system is equivalent to Collatz and prove termination for restricted systems. Their impossibility theorem for natural matrix interpretations applies to Zantema's unary encoding, including dependency pairs. Conway's undecidability theorem takes a generalized map and starting number as input. None of these results settles termination of the fixed mixed-base system. [Stérin and Woods](https://arxiv.org/abs/2007.06979) · [Stérin, *Six Tiles*](https://mural.maynoothuniversity.ie/id/eprint/19476/) · [Yolcu, Aaronson, and Heule](https://arxiv.org/abs/2105.14697) · [Conway, *Unpredictable Iterations*](https://gwern.net/doc/cs/computable/1972-conway.pdf)

A constructive way to discriminate signs would assign a well-founded rank to all starts for the positive map and identify exactly which inequality fails on a complete negative-sign cycle. A successful argument must also force rank progress on an infinite injective orbit. Neither the 16-class reduction nor the counting argument provides such an invariant. Monks et al. give a narrower domain on which to look for a return rank, since every nontrivial cycle and divergent orbit must encounter $20\bmod27$. [Monks et al., *Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph*](https://arxiv.org/abs/1204.3904)

- **1A.** For an input with $v_3(n)\ge K$ and $v_2(n+1)\ge K$, use a valuation or cycle-equation bound to produce a smaller joining seed with an explicit *input-dependent* horizon. Give the witness and the inequality certifying its size. If the argument assumes eventual periodicity, identify the missing step for an injective orbit.
- **1B.** Separate the embedded positive integers from the exceptional inverse limit. The congruence witnesses tend to $-1$ in the 2-adics and to 0 in the 3-adics. The two $3n\pm1$ sieves share the exponential survivor rate even though 5 and 17 never approach the negative-sign root. Identify an arithmetic consequence of the operator estimate that rules out an individual positive exceptional path for the plus sign.
- **1D.** Test a proposed return rank on the mixed-modulus progression above, the minus cycles at 5 and 17, and the $5n+1$ transient 5. An effective counterexample would be either a valid return block that increases the proposed rank in every permitted comparison or an infinite symbolic path for which the claimed integer-realizability argument fails.
- **1C.** A specific next target is an adaptive joining rule on the 16 remaining classes. For each rule prove positivity, a genuine meeting, and strict decrease of a single well-founded rank. The `273+4374q` family is a test of expressiveness. The mixed-congruence obstruction is a test of whether the proposed stopping argument can handle unbounded clocks.

## Kernel verification and replay

The only project import of `Collatz/Wave1/ReverseTree.lean` is `Collatz.Statement`. The theorem names below are in `Collatz.Wave1.ReverseTree`.

| Lean declaration | Kernel-checked conclusion |
|---|---|
| `conjecture_iff_finite_stopping` | The frozen conjecture is equivalent to $\forall n>1,\ \exists k,\ \mathrm{iter}(k,n)<n$. |
| `reachable_iff_hits_one` | For every natural, membership in the inductive reverse tree is equivalent to hitting 1. This includes 0, which satisfies neither side. |
| `shortIter_standard` | Each $j$-step shortcut endpoint is a frozen-map endpoint within $2j$ ordinary steps. |
| `classify_sound`, `depth_eight_exact` | Positive and negative verdicts of the affine checker are sound on every member of a cylinder. For every $n>1$, a drop by eight shortcuts is equivalent to $n\bmod256$ lying outside the explicit list of 19. |
| `conjecture_iff_survivors8`, `survivor_merges`, `conjecture_iff_residual8` | The 19-class strict-drop reduction and the 16-class arbitrary-join reduction. The pairs $(63,62),(207,206),(223,222)$ merge in 8, 6, 7 shortcuts for every translate by $256q$. |
| `conjecture_of_wellFounded_joins`, `conjecture_iff_joins_smaller` | The general rank criterion and its numerical-order equivalence. |
| `all_odd_prefix`, `no_uniform_short_horizon` | Arbitrarily long shortcut prefixes avoid strict descent. |
| `mixed_merge`, `mixed_joins_smaller` | The unequal-clock $273+4374q$ family above has a smaller positive join. |
| `mixed_barrier`, `no_uniform_join_horizon`, `no_uniform_standard_join_horizon` | If $2^t\mid n+1$ and $3^s\mid n$ then $F^s(m)=F^t(n)$ implies $n\le m$. For every fixed horizon there is a start defeating all smaller starts in each clock, including the frozen ordinary map. |

The final 16 residues are **27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255**. The kernel checks all 256 depth-eight verdicts by finite `decide` and lifts them to all natural inputs by the affine soundness theorem. In the standard-clock obstruction proof, the two incoming paths can meet at the even state inside an odd shortcut. Aligning both at its half costs at most one extra shortcut in the comparison. The proof builds increasingly divisible seeds by $n\mapsto(n+1)^3-1$ from 3. The sharper size estimate for the least CRT representative, the sign generalization, and the asymptotics above are paper proofs. The depth-22 tables and record searches are independent integer computations.

```sh
lake env lean Collatz/Wave1/ReverseTree.lean
python3 -B scripts/wave1_1c.py
python3 -B scripts/wave1_1c.py --max-k 8 --show-residues 4 8 --check-first-minus-merge
```

Lean 4.36.0 accepted the file. All 17 main declarations have `#print axioms` output, and every dependency listed is among `propext`, `Classical.choice`, and `Quot.sound`. The source has no proof placeholders, project axioms, or native-decision shortcuts. The frozen statement's SHA-256 was `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` before and after the work. The Python checks replay the small sieves against independent orbit evaluations, compare the parity-word recurrence with enumerated counts, and verify both sides of the bounded-horizon obstruction on explicit witnesses through $K=12$. The negative-sign first-merger scan uses the same program and is enabled by the last command.
