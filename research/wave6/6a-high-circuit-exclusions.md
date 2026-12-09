# Wave 6A · Closed circuit exclusions and three-circuit growth

**Every nontrivial closed Collatz path has at least 47 maximal circuits.** The theorem `forty_six_circuit_exclusion` takes just a nonempty closed circuit path and $m\le46$, and concludes that its starting valley is 1. The previous unconditional Lean exclusion reached 33. The same development improves the odd-step floor for every circuit count and derives explicit upper ceilings through 400 circuits. [Exclusion theorem and audit](../../Collatz/Wave6/HighCircuitExclusions.lean) · [Wave 5A](../wave5/5a-unconditional-circuits.md)

The circuit count $m$ is the number of maximal odd runs, $K$ the total number of odd shortcut steps and $S$ the total number of shortcut steps. A closed path may start at any valley and may repeat a shorter return. Write $H(x)=\log_2(x+1)$, $\delta=\log_2 3$, and $\Lambda=S\log 2-K\log 3$, where the two logs in the last expression are natural. The frozen conjecture asks for a visit to 1 by every positive raw orbit. A bound on closed paths leaves both longer cycles and nonperiodic escape open. [Frozen statement](../../Collatz/Statement.lean) · [Circuit definitions](../../Collatz/Theory/SyracuseAndCircuits.lean) · [Wave 6A proofs](../../Collatz/Wave6/HighCircuitExclusions.lean)

## Unconditional exclusions and odd-step floors

Every positive integer below $2^{28}=268{,}435{,}456$ reaches 1 in the raw map. Consequently every valley of a nontrivial closed circuit path is at least $2^{28}$. Wave 5A's floor was $4{,}718{,}592$. The all-length odd-step bound rises from $8{,}286$ to **$47{,}468$**. [Descent and odd-step proofs](../../Collatz/Wave6/HighCircuitExclusions.lean) · [Wave 5A baseline](../wave5/5a-unconditional-circuits.md)

| Hypothetical nontrivial closed path | Lower bound on $K$ |
|---|---:|
| Any number of circuits | 47,468 |
| $m\le 2{,}933$ | 79,335 |
| $m\le 997$ | 190,537 |
| $m\le 49$ | 10,781,274 |

The descent certificate starts from Wave 5A's verified $2^{22}$ band. Following 17 parity choices splits the next band into arithmetic progressions. A progression whose image has smaller intercept and no larger slope descends pointwise. For the 4,228 remaining progressions, the checker packs 2,016 starting values per progression into separate 54-bit fields of a natural number. A guard checks both high bits before every shortcut update. The packed trajectory stops when all fields are below $2^{22}$. Sixty-four certificate subtrees cover the finite computation. An independent replay counted 937,211 packed updates, with a maximum of 407 in one progression. A theorem about each field links every accepted update to the raw map, and strong induction completes the descent. [Packing, soundness and hitting theorem](../../Collatz/Wave6/HighCircuitExclusions.lean)

For a rise of length $k$, the normalized additive gain is $1-(2/3)^k\le(2k+1)/9$, with equality at $k=1,2$. Telescoping gives **$9F\Lambda\le 2K+m$** at a common floor $F$. Combining this with $m\le S-K$ puts $S/K$ strictly between $50{,}508/31{,}867$ and $24{,}727/15{,}601$. Their determinant is one, so every denominator is at least the sum $47{,}468$. At $m\le997$ the directed gap comparison additionally discounts fourteen high positions. [Weighted inequality and Farey proofs](../../Collatz/Wave6/HighCircuitExclusions.lean)

**How the proof crosses 33.** Rotate to a valley below a chosen threshold and partition the closed path at each subsequent low valley. Each excursion consists of one low position followed by $t$ high positions. A bound $B+tE$ on its odd-step cost gives the convenient global upper bound $mB+hE$, where $h$ is the total number of high positions. Starting below $2^{40}$, the pair-rise tables give $40+6{,}000t$ through $t=31$. For $m\le49$, at most 31 high positions would give $K\le187{,}960<190{,}537$. With at least 32 high positions, the logarithmic gap is smaller than
$$
 \frac{49-32}{2^{28}}+\frac{32}{2^{40}}
 <301994\log 2-190537\log 3.
$$
The directed determinant then gives $K\ge10{,}781{,}274$. A rotation whose valleys all exceed the threshold satisfies the same gap bound directly. [Excursion and directed-gap proofs](../../Collatz/Wave6/HighCircuitExclusions.lean)

At $m\le45$, take the second threshold $2^{49}$. Grouped pair checks at starting bit bounds $24{,}527$, $39{,}398$, $63{,}259$, $101{,}543$ and $171{,}000$ extend the inherited rise tables. From below $2^{49}$ the first 42 circuits cost at most $7{,}951{,}345$ odd steps. The corresponding excursion estimate forces at least 42 high positions. The three remaining reciprocal contributions at $2^{28}$ and the 42 at $2^{49}$ put $\Lambda$ below the gap at denominator $10{,}781{,}274$. Its next directed denominator is **$64{,}497{,}107$**. An entire 45-circuit path starting below $2^{49}$ costs at most $31{,}198{,}345$, so every valley must exceed the threshold. The final determinant and rotation exclude that floor. The packed descent and excursion estimates drive the small-$m$ improvement. T6 gives the independent denominator ceilings below. [Open budgets and final contradiction](../../Collatz/Wave6/HighCircuitExclusions.lean)

**The 46th circuit.** Lowering the second threshold to $2^{36}$ permits one more step. When $x<2^{36}$ and the first rise is at most 23, its next valley is below $2^{49}$. A larger first rise leaves only $x=2^{24}q-1$ with $1\le q\le4096$. For each such start the kernel checks three circuits by their exact factorizations. They use at most 43 odd steps in total and their endpoint is below $2^{55}$. The inherited 84-bit suffix budget then covers 40 further circuits.

The resulting excursion allowance is $36+250{,}000t$ for $t\le42$. At most 42 high positions would cost $10{,}501{,}656$ odd steps, below the established $10{,}781{,}274$. With 43 high positions, the reciprocal sum is at most $3/2^{28}+43/2^{36}=1.1801603250\ldots\times10^{-8}$, below the directed gap $1.2206982780\ldots\times10^{-8}$. Thus $K\ge64{,}497{,}107$, while a complete 46-circuit path from below $2^{49}$ has $K\le49{,}279{,}345$. At the forced 49-bit floor a determinant gives $K>4.1\times10^{12}$ and the 49-circuit refined rotation gives $K<4{,}068{,}750{,}422{,}964$. This closes the contradiction. [Three-edge certificate, rise budgets and 46-circuit theorem](../../Collatz/Wave6/HighCircuitExclusions.lean)

**Two incoming circuits.** For two consecutive circuits ending below $2^{29}$, a last rise at most 1,023 and a sum of falls below 180,000 imply a penultimate rise below 15,800. The check uses 666 modular cells and exact centered Euclidean comparisons. The separate Python replay also gives a penultimate rise at most 4,095 when the last rise is at most 127 and the sum of falls is below 200,000. [Lean theorem](../../Collatz/Wave6/HighCircuitExclusions.lean) · [Backward replay](../../scripts/wave6_6a.py)

## T6 rotation ceilings

For every nonempty closed path with $K\ge2$ and every positive common valley floor $N$, the kernel statement is **$N<mK^{48}$**. Indeed $K^{-48}\le\Lambda<m/N$. Thus $N=mK^{48}$ already contradicts a return. At $K=10^{12}$ and $m=150$ the threshold is exactly $150\cdot10^{576}$. With $N$ fixed this gives a lower bound on $K$. The upper ceiling comes from rotating the path to make the floor exponential in $K$. At these denominators T5's finite determinant certificate supplies the much larger gap $10^{-110}$. T6's role is to put *all* possible denominators in the range where the finite certificate applies. [T6 prefactor-one theorem](../../Collatz/Theory/SmoothPartsAndSUnits.lean) · [T5 finite certificate](../../Collatz/Theory/EffectiveIrrationality.lean)

Let $W_m=\lceil\sum_{i=0}^{m-1}(65/41)^i\rceil$. Rotation gives $N=2^{\lfloor K/W_m\rfloor}-1$. For $b\ge68$, one integer comparison $m[W_m(b+1)]^{48}<2^b$ eliminates every $K\ge bW_m$. The ratio of adjacent polynomial values is at most $(70/69)^{48}\le2$. In the finite range the comparison becomes $m10^{110}<2^{b_f}$. The table gives the **first bin** for each of these two specified comparisons. The replay checks the preceding failing bin. These are sufficient ceilings using the $65/41$ chain weight. [Rotation theorem](../../Collatz/Wave4/CycleArcStability.lean) · [Exact numerical theorems](../../Collatz/Wave6/HighCircuitExclusions.lean) · [Integer replay](../../scripts/wave6_6a.py)

| Maximum $m$ | T6 bin $b$ | Strict T6 ceiling, rounded up | Finite bin $b_f$ | Refined strict ceiling, rounded up |
|---:|---:|---:|---:|---:|
| 100 | 3,806 | $6.699\times10^{23}$ | 373 | $6.565\times10^{22}$ |
| 150 | 5,427 | $9.696\times10^{33}$ | 373 | $6.664\times10^{32}$ |
| 200 | 7,041 | $1.277\times10^{44}$ | 374 | $6.782\times10^{42}$ |
| 300 | 10,259 | $1.917\times10^{64}$ | 374 | $6.988\times10^{62}$ |
| 400 | 13,469 | $2.593\times10^{84}$ | 375 | $7.218\times10^{82}$ |

The refined ceiling at $m=100$ is exactly $65{,}649{,}502{,}473{,}973{,}674{,}069{,}333$, over fifteen million times below Wave 5A's $10^{30}$. A tighter slope, a stronger determinant on a shorter denominator interval, or a better rise budget can lower these values further. [Wave 5A baseline](../wave5/5a-unconditional-circuits.md)

## Three consecutive circuits

For $r\ge1$, suppose every block of exactly $r$ consecutive circuits satisfies $H(x_r)\le\alpha H(x_0)+C$ with $\alpha>1$, $C\ge0$. Set $b=\alpha^{1/r}$. For every open path of $m$ circuits with $x_0>0$, including $m=0$, `affine_block_chain` gives
$$
 H(x_m)\le D H(x_0)b^m,\qquad K\le DmH(x_0)b^m,\qquad
 D=\delta^{r-1}\left(1+\frac C{\alpha-1}\right).
$$
Adding $C/(\alpha-1)$ to the height absorbs the block cost. At most $r-1$ remaining edges use the one-edge slope $\delta$. Applying the resulting height bound to each prefix pays for every rise. [Block and prefix proof](../../Collatz/Wave6/HighCircuitExclusions.lean)

**The two-fall threshold.** For a triple $x\to y\to z\to w$ and $\alpha>1$, it suffices that
$$
 \delta^2\ell_1+\delta\ell_2\ \ge\ (\delta^3-\alpha)H(x).
$$
The conclusion $H(w)<\alpha H(x)$ is strict even at equality. For $y,z\ge11$, the two rounding losses in natural log units total less than $(\delta^2+\delta)/11<\log(3/2)$, which the final fall absorbs. The remaining small odd valleys satisfy $w\le x$ by exact finite dynamics. The displayed line is the exact crossing of the elementary affine envelope. Below it, particular trajectories can still satisfy the height target. [Three-circuit large-fall theorem](../../Collatz/Wave6/HighCircuitExclusions.lean)

**Cofactors.** Write $k_i,\ell_i$ for the positive rises and falls, $d_i$ for the three start cofactors, $A=2^{\ell_1+k_2}$, $B=2^{\ell_2+k_3}$, $D=2^{\ell_1}-1$, $E=2^{\ell_2}-1$. The two coupled equations and their eliminated consequence are
$$
 A d_2=3^{k_1}d_1+D,\qquad B d_3=3^{k_2}d_2+E,\qquad
 ABd_3=3^{k_1+k_2}d_1+3^{k_2}D+AE.
$$
For a converse, require positive cofactors, both coupled equations, $x+1=2^{k_1}d_1$, $2^{\ell_3}w+1=3^{k_3}d_3$, and odd $w$. The two internal valleys are then $2^{k_2}d_2-1$ and $2^{k_3}d_3-1$. The eliminated equation also recovers the middle cofactor. Reducing modulo $A$ gives $A\mid3^{k_2}(3^{k_1}d_1+D)$. Since $A$ is a power of two, cancel $3^{k_2}$ and set $d_2=(3^{k_1}d_1+D)/A$. Cancelling $A$ in the outer equation recovers the second coupled equation. Thus only the two outer cofactors are needed in the converse. T6's homogeneous two-log bound does not control an arbitrary outer cofactor ratio and this moving sum of shifts. [Forward identities and converse](../../Collatz/Wave6/HighCircuitExclusions.lean)

**A smaller per-circuit base.** Suppose an adjacent pair with first fall $\ell$, starting height $H$, and cofactor heights $u,v$ obeys $H\le A_0+F\ell$ or $H\le L\max(u,v)$, with $A_0\ge0$, $L\ge1$, $F\le L$. Apply this disjunction to **both** $x,y$ and $y,z$. With $s=(\delta-1)/L$, the triple satisfies
$$
 H(w)\le \delta^2(\delta-s)H(x)+\delta^2(1+sA_0).
$$
The one-edge loss retains *which* cofactor pays. A pair either saves $sH(x)$ on its first edge up to $1+sA_0$, or saves $sH(x)$ on its second edge. If both windows save on their second edge, their combined slope is at most $\delta^3-2\delta s\le\delta^2(\delta-s)$. The rougher procedure of appending a single edge to a pair bound discards this information. [Overlap theorem](../../Collatz/Wave6/HighCircuitExclusions.lean)

| Input separation row $(A_0,F,L)$ | Per-circuit base from overlap | Additive bound per triple | Status |
|---|---:|---:|---|
| $(1208,8,11)$ | $1.56703433609\ldots$ | 164 | Kernel-checked implication. Wave 5A supplies a paper derivation of the premise. |
| $(10749,47,50)$ | $1.58105311596\ldots$ | 319 | Wave 6A checks the transfer assuming the row at both positions. T7 supplies the moving-shift theorem and its circuit bridge in a separately checked file. |

For the strong row the kernel compares powers directly, $\alpha_3^2<\alpha_2^3$, where $\alpha_2=\delta^2-(\delta-1)/11$ and $\alpha_3=\delta^2(\delta-(\delta-1)/11)$. Thus the base is strictly below the pair's $1.56809684635\ldots$. T7's available row has different constants and its pair base is $\sqrt{5/2}=1.58113883008\ldots$. The named weak-row specialization rounds the base upward to the rational $1.581054$ and keeps additive constant 319. The reported T7 result and the weak-row transfer compose mathematically. The new module states the two pointwise windows explicitly. A kernel-checked unconditional base below 1.5681 with an explicit uniform additive constant for unrestricted triples remains open in this development. [T7 theorem and verification](../theory/t7-pade-smooth-separation.md) · [Wave 5A strong row](../wave5/5a-unconditional-circuits.md) · [Bennett, Filaseta and Trifonov, Theorem 2.4](https://people.math.sc.edu/filaseta/papers/BFTpaper0207.pdf#page=8)

At three circuits, Wave 4A's asymptotic coefficient $\delta$ corresponds to a per-circuit base $\delta^{1/3}=1.16593139\ldots$. Its exceptional-set argument gives no effective last exception or computable additive constant. The explicit constants 164 and 319 make the two overlap estimates eligible for affine block chaining as soon as their respective windows are supplied. [Wave 4A asymptotic argument](../wave4/4a-cycle-arc-stability.md) · [Wave 6A block chaining](../../Collatz/Wave6/HighCircuitExclusions.lean)

## Synchronized endpoint strips

The exact replay tests quarter sizes $(1,1,1,1),(1,2,3,4),(2,1,1,1),(1,2,1,2)$. Each has the leading swap, and the second swap has five placements in addition to the one-swap control. For quarter size $q_i$, let $r=3^{K_0}/2^{S_0}$, $L=2S_0-3K_0$, and let $J_i$ be the edited pair indices. The affine quarter map has slope $r^{q_i}$ and intercept
$$
 1+5r^{q_i}-6(3/4)^{q_iL}+
 (2/9)r^{q_i}\sum_{j\in J_i}(8/9)^j .
$$
Writing $B_p,B_n$ for the affine intercepts at a quarter boundary of total size $p$ and at the full size $n$, the tested displacement is
$$
 D=3v+1-4u=3\left(B_p-B_n\frac{1+r+\cdots+r^{p-1}}{1+r+\cdots+r^{n-1}}\right).
$$
Small fixtures independently expand their whole gap words. For the large fixtures, outward rational intervals handle the cancellation in the periodic fixed point. [Script](../../scripts/wave6_6a.py)

All **24 nearest-quarter strips** exclude every integer displacement. Each of the **48 one-sided ablations** retains an exhibited integer witness pair with the local eight-circuit words, 18 entering ternary digits and the tested endpoint caps. For sizes $(1,2,3,4)$ and the second edit at pair 13 of quarter index 2, $11.385581\le D\le11.385582$. Two pairs share $u=36{,}897{,}217{,}390{,}995{,}745{,}447$ and attain displacements $-34{,}019{,}347{,}423{,}472{,}298$ and $4{,}979{,}675{,}937{,}199{,}446$, respectively. Two identical halves in the $(1,2,1,2)$ word force the *opposite*-quarter displacement to equal zero. The integer pair $u=27{,}719{,}447{,}226{,}784{,}328{,}359$, $v=36{,}959{,}262{,}969{,}045{,}771{,}145$ passes that simultaneous strip. [Exact fixtures](../../scripts/wave6_6a.py)

All **324 signed controls** on the actual $3n-1$ cycles of 5 and 17 retain their endpoints. The checked displacements are $-114,-42,-6$, using $3v-1-4u$. The positive strips compare selected, widely separated phases in specific words. Wave 5D's 128-circuit ghost can choose a new integer at each outer rotation and shadow an entire local arc simultaneously. Neither experiment establishes compatibility around an entire period. [Signed and unequal-quarter replay](../../scripts/wave6_6a.py) · [Wave 5D, §3](../wave5/5d-redteam.md)

## Verification

The standalone check for this module and the three integer replays are

```sh
lake env lean Collatz/Wave6/HighCircuitExclusions.lean
python3 -B scripts/wave6_6a.py
python3 -B scripts/wave6_6a.py backward
python3 -B scripts/wave6_6a.py descent
```

Lean and Mathlib v4.36.0 checked the final file in **214.99 seconds elapsed on one pinned core** (197.47 seconds user, 17.41 seconds system, 10.96 GiB peak resident memory). The command exited 0 with **zero warnings and zero errors**. All **27 public theorems** have individual EOF dependency reports. Each lists exactly `propext`, `Classical.choice` and `Quot.sound`. A separate source scan checked for proof placeholders, new axiom declarations and native decision shortcuts. The checked Lean source has SHA-256 `69c73616f2e5c49017bd6f339f65986045393b8451f6d5201d7f2e66c5fa8e1c`. All three replay modes exited 0.

The Lean file imports T6 and Wave 5A. A local elaborator references Wave 5A's file-private certificate statements by their defining module and name. The kernel checks those references through their original proofs. Renaming a private declaration in a future Wave 5A revision would require updating the reference. [Standalone module](../../Collatz/Wave6/HighCircuitExclusions.lean) · [Replay code](../../scripts/wave6_6a.py)

## Wave 7 priorities

1. **Try 47 circuits with the existing $2^{28}$ floor.** At the $2^{36}$ threshold, 44 high positions suffice since $3/2^{28}+44/2^{36}$ is still below the $10{,}781{,}274$ gap. Extend the grouped pair table at incoming bit bound 287,000. Test whether this pays for a 44-circuit excursion from below $2^{36}$ at $36+250{,}000t$, and for a full 47-circuit path from below $2^{49}$ using fewer than 64,497,107 odd steps. The final 49-bit contradiction already covers all $m\le49$.
2. **Certify the strong adjacent Padé row.** Target the exact $(1208,8,11)$ disjunction at one unrestricted pair. The checked overlap and block theorems would then yield the $1.56703434$ per-circuit bound for arbitrary finite paths. The common-factor estimates for the Padé rows are the missing arithmetic input. [Wave 5A derivation](../wave5/5a-unconditional-circuits.md) · [T7's existing integer rows](../theory/t7-pade-smooth-separation.md)
3. **Test a third synchronized boundary on the repeated-half ghost.** Keep the integer witnesses for both half-strip ablations and the signed cycles of 5 and 17 as controls. Require one common tuple to realize all tested phases, including a boundary that breaks the identical-half symmetry. [Current fixtures](../../scripts/wave6_6a.py) · [Wave 5D synchronized model](../wave5/5d-redteam.md)
