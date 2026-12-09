# Wave 3B · Two-sided residues, adjacent rises, and finite cycle exclusions

**A nontrivial closed path of one through five maximal circuits would need more than 290,018,006,858,822,128,380,673,693,491 odd steps.** The Lean proof combines the repository's 305-step cutoff, height bounds at every valley, its certified continued-fraction bracket and a rational certificate for a linear form in $\log 2,\log 3$. The finite cutoff has no external verification-floor or transcendence-bound hypothesis. Hercher's published result covers all odd-step counts through 91 circuits. The contribution here is a proof in this kernel and a reusable bound on the denominator of a candidate slope. [Lean module](../../Collatz/Wave3/TwoSidedCycles.lean) · [Hercher, theorem and corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)

**The CRT test rejects all three Wave 2 ghosts.** Across their full odd-state intervals the earliest mixed rejections take 1,183 gaps for Wave 2D and 2,118 for either tagged word. At the marked minimum, upper bounds derived solely from the odd and halving counts give depths 18 and 21. Using the measured minimum itself gives 12 and 14. Every tested valley, including those of the 2D ghost, satisfies every rise-sum ceiling valid for all odd integer starts at or below that valley, for two through five consecutive rises. The script exhibits integer comparison starts. [Exact replay](../../scripts/wave3_3b.py)

## What precision decides

Use $k$ for the number of odd-to-odd gaps, $S$ for their sum and $m$ for the number of maximal rise/fall pairs. An odd phase at the junction of a past word $p$ of length $h$, sum $b$, and a future word $f$ of length $t$, sum $s$, satisfies

$$
3^t x\equiv 2^s-N_f\pmod {2^{s+1}},\qquad
2^b x\equiv N_p\pmod {3^h}.
$$

Here $N_w$ is the ordered affine offset. The odd future endpoint supplies the extra bit. The ternary component equals the positive suffix sum in the theory module. The canonical CRT representative $R$ depends only on the two words. This works on open trajectories, including empty pasts or futures. For $M=2^{s+1}3^h$, the exact test in an integer band $[L,U]$ is

$$
\exists z\in[L,U]\cap\mathbb Z,\ z\equiv R\pmod M
\quad\Longleftrightarrow\quad L+((R-L)\bmod M)\le U .
$$

Signed subtraction is essential when $R<L$. For $3\to5\to1$ the residue at 5 is 5 modulo 96. The first lift at or above 6 is 101. The equivalence decides intersection with the residue class. Additional endpoint or positivity requirements on inverse trajectories may further restrict the class. [Open trajectory and interval proofs](../../Collatz/Wave3/TwoSidedCycles.lean)

**There are two different uniformity questions.**

* For a nonintegral reduced rational $P/d$ in a band of real width $W$, $M>dW$ excludes every matching integer in that band. A matching integer would make $P-dz$ a multiple of $M$ of absolute value less than $M$. Conversely, $U-L+1\ge M$ makes every residue pass. The generic sufficient scale can be approached in width one. Put $d=M+1$, $P=dz+M$. Then $P/d\in(z,z+1)$ is reduced and passes with witness $z$. This is an arithmetic example without a closing condition.
* For a **specified contracting positive gap word**, there is a denominator-independent stopping depth. Take one complete future and a past consisting of its last $\lceil3k/8\rceil$ gaps. Any integer in the cycle's odd-state interval matching that residue must satisfy $Dz=N_w$, where $D=2^S-3^k$. This decides every nonintegral word within $k+\lceil3k/8\rceil$ gaps, even without factoring $D$, computing its gcd with $N_w$, or assuming nonintegrality. Indeed every rotation $v$ obeys $2^k(N_v+2^S)\le2^S3^k$, and $3^k\le 2^k3^{\lceil3k/8\rceil}$. With $v$ maximizing $N_v$, both $Dz$ and $N_w$ are below the modulus. The matching congruence forces equality. For an integral cycle its actual phase is a witness at every depth. This theorem gives a uniform cost **as a function of the word length**. [Short-past theorem and proofs](../../Collatz/Wave3/TwoSidedCycles.lean)

There is also a **linear lower bound on worst-case full-band depth**, on paper. Wave 2A's infinite tagged family has gaps at most 3, at most three consecutive odd shortcut inputs, minimum $>k/3$, and $\log_2 W\ge(\gamma-o(1))k$, with $\gamma=(\log_2 3-1.5)/2>0$. At least one of the two variants is nonintegral at each sufficiently large upper convergent. A window of $n=t+h$ gaps has $M\le2\cdot8^n$. The full band contains at least $\lfloor W\rfloor$ integers. Therefore the first possible rejection requires $n\ge(\gamma/3-o(1))k$. Together with the Lean upper bound, this gives worst-case depth $\Theta(k)$ for the full-band test. The same family survives all fixed-$r$ height-only rise-sum ceilings at sufficiently large $k$. Every $r$-sum is at most $3r$, and the integer $2^{2r+1}-1$ has initial rise $2r+1$ and at least $r-1$ further odd steps in its next $r-1$ circuits. Once this integer is below the ghost minimum it witnesses compatibility at every valley. The argument even allows $r$ growing while $2^{2r+1}-1\le k/3$. The family construction is a Wave 2 paper argument. The new finite examples are exact Python computations. [Wave 2A construction](../wave2/2a-cycle-rigidity.md)

## Exact depths and controls

Phases are zero-indexed in the original Wave 2 orientations. The full band is $[\lceil\min x_i\rceil,\lfloor\max x_i\rfloor]$. Here “first” minimizes $(t+h,i,t)$ lexicographically among the permitted splits. Requiring $t,h>0$ tests genuinely two-sided windows. Different splits of the same total depth can tie. The columns $s,h$ give the exact modulus $2^{s+1}3^h$. The past sum $b$ fixes the inverse coefficient in its ternary component.

| Word and allowed split | Total gaps | Phase $i$ | Future gaps $t$ | Past gaps $h$ | Future sum $s$ | Past sum $b$ |
|---|---:|---:|---:|---:|---:|---:|
| 2D, mixed | 1,183 | 14,172 | 1,175 | 8 | 2,288 | 13 |
| 2D, future only | 1,183 | 14,164 | 1,183 | 0 | 2,301 | 0 |
| 2D, past only | 1,452 | 1 | 0 | 1,452 | 0 | 2,771 |
| Both 2A variants, mixed | 2,118 | 39,634 | 2,113 | 5 | 3,744 | 7 |
| Both 2A variants, future only | 2,119 | 39,632 | 2,119 | 0 | 3,753 | 0 |
| 2A base, past only | 2,367 | 83 | 0 | 2,367 | 0 | 3,601 |
| 2A swap, past only | 2,367 | 47 | 0 | 2,367 | 0 | 3,600 |

The 2D mask is $\mathtt{0x1db1e3}$, seed 21, with $(k,S)=(15601,24727)$. Its reduced denominator has 24,687 bits and the number of integers in its odd-state band has 2,302 bits. The tagged words have $(k,S)=(79335,125743)$, denominator bit length 125,725 and band-cardinality bit length 3,753. All 2D windows are distinct by 36 gaps, and all tagged windows by 207. Thus full-band CRT works on singleton classes, but in these cases its first rejection occurs **after** uniqueness. The mixed split saves one gap on the tagged words and ties the pure future on 2D. [Wave 2D fixture](../wave2/2d-disproof-metabarriers.md) · [Wave 2A fixtures](../wave2/2a-cycle-rigidity.md)

At the marked minimum, using the measured diagnostic band $[1,\lfloor x_{\min}\rfloor]$, the 2D word has phase 0 and upper endpoint 185,491. Its first mixed miss is $(t,h,s,b)=(3,9,4,18)$. Both tagged words have minimum phase 59,963 and upper endpoint 1,815,091, with first mixed miss $(2,12,2,25)$. Pure pasts tie these depths at $h=12,14$, respectively. The measured cap uses information from the complete rational word.

A separate minimum-height bound uses only the counts. Choose the first bit height $B$ such that $(3\cdot 2^B+1)^K<2^{S+BK}$. Eliahou then forces the minimum of any integer cycle with those counts into $[1,2^B-1]$. We identify the minimum rotation by comparing its phase numerators. Its numerical height and reduced denominator are unnecessary to compute the cap or the winning word residue. Both first rejections now use positive past and future lengths, well before the known uniqueness lengths. Lean independently checks the local exclusion for each literal gap pattern and its counts. These two theorems exclude every closed integer path with those counts and that pattern at its minimum. Python identifies the rotations in the large fixtures and proves minimality of the reported search depths by exhaustion.

| Word | Count-derived upper endpoint | First depth | Phase | $(t,h,s,b)$ | First positive lift | Modulus |
|---|---:|---:|---:|---|---:|---:|
| 2D | 536,870,911 | 18 | 0 | (2, 16, 3, 29) | 558,494,843 | 688,747,536 |
| Both tagged variants | 8,589,934,591 | 21 | 59,963 | (4, 17, 6, 35) | 11,638,757,191 | 16,529,940,864 |

For example, the 2D mixed word forces its smallest positive integer representative above the largest allowed minimum by 21,623,932. This is a certificate for the marked rotation, independent of evaluating the ghost against its own measured upper endpoint. [Count-derived caps and word-only replay](../../scripts/wave3_3b.py)

The search prunes a window only after an integer upper bound proves that its residue must have a representative. A range maximum with the certified upward slope $24727/15601>\log_2 3$ identifies every split that could have $M>U-L+1$. The remaining checks use exact modular inverses. Each winning residue is recomputed from the past and future affine offsets alone. Twelve exhaustive small-word searches cross-check minimality, tie ordering, fixed phases, and wraparound. The large minimal depths have computational status. [Search and checks](../../scripts/wave3_3b.py)

| Integral control | Odd-state band | Odd gaps | Phase/split tests passed through $t+h=40$ |
|---|---|---|---:|
| $3n-1$ at 5 | $[5,7]$ | 1, 2 | 1,722 |
| $3n-1$ at 17 | $[17,91]$ | 1, 1, 1, 2, 1, 1, 4 | 6,027 |
| $5n+1$ at 13 | $[13,83]$ | 1, 1, 5 | 2,583 |
| $5n+1$ at 17 | $[17,43]$ | 1, 3, 3 | 2,583 |

For each control the code checks the residue against the actual integer phase, including the additive sign and the correct odd multiplier in the past modulus. The controls concern the CRT algorithm. The Lean height checker uses the positive $3n+1$ shortcut. [Control replay](../../scripts/wave3_3b.py)

## Bounded-height multi-rise certificates

For $x<2^B$ the relevant words start odd. An inverse search at precision $j$ maintains the starting class $a+2^j q$ and current image $b+cq$ with $c$ odd. The next parity bit selects exactly one parity of $q$. The new least representative is either $a$ or $a+2^j$. A whole branch can be dropped once that least representative reaches the height cap. The checker admits at most $2r-2$ parity changes, equivalently at most $2r-1$ runs. Lean proves that its answer is equivalent to testing **every** eligible word, and that its chosen representative actually follows the word.

Stop an $r$-circuit segment at its last peak, before its final fall. The word has at most $2r-1$ runs and length at least $\sum k_i+r-1$. If $\sum k_i>M-r$, its first $M$ bits contradict the passing certificate. This proof allows open paths and supplies a first-$r$ theorem for a longer path. It derives parity directly from the maximal circuits' endpoint equations. The same circuits have the Syracuse exponents specified by the existing `CircuitPath.syr_exponents`. [Height engine](../../Collatz/Wave3/TwoSidedCycles.lean) · [Syracuse interface](../../Collatz/Theory/SyracuseAndCircuits.lean)

In each group the entries correspond to $r=2,3,4,5$. Lean checks success at $M$ and failure at $M-1$ for all 16 rows. Monotonicity makes $M$ the *smallest* passing precision for this parity criterion. A second Lean computation enumerates actual maximal circuits from every odd start below $2^B$, using the exact 2-adic valuations of the starting valley plus one and of the peak. Each maximum in the last column has both a universal upper bound and an attaining `CircuitPath` in Lean. Python independently reproduces all 16 precisions and maxima.

| $B$ | Smallest passing $M$ | Certified ceilings $M-r$ | Actual maximum rise sums |
|---:|---|---|---|
| 6 | 12, 16, 21, 23 | 10, 13, 17, 18 | 8, 11, 15, 16 |
| 8 | 15, 18, 22, 26 | 13, 15, 18, 21 | 10, 12, 16, 17 |
| 10 | 17, 22, 25, 29 | 15, 19, 21, 24 | 11, 15, 16, 20 |
| 12 | 23, 27, 30, 32 | 21, 24, 26, 27 | 18, 21, 22, 23 |

For example, $M=16$ already suffices for the three-rise row at $B=6$. Earlier falls can consume several bits, which explains why the cap $M-r$ can exceed the true maximum. [Original three-rise example](https://github.com/Chris-Reichelt/collatz-m130-k23-records/tree/805ba3ef5342cab52f725ab7944cf4a8d321fac4/lean) · [Direct parity replay](../../scripts/wave3_3b.py)

On the 2D ghost the maxima over all 6,557 valleys were $31,40,44,55$. On each tagged word the maxima over all 45,259 valleys were $5,7,9,11$. For **each** tested window the script finds an actual odd integer no higher than its rational starting valley whose rise sum is at least as large. Consequently a ceiling valid for every odd integer start at or below that height must also admit the ghost sum. Conditioning also on a past residue, final height, or a minimum height for intermediate states would be a different test. [Integer comparison witnesses](../../scripts/wave3_3b.py)

## The finite odd-count cutoff

Write $K=\sum k_i$ and $\Lambda=S\log2-K\log3$. Given a closed pair of maximal circuits outside the cycle of 1, the raw-to-circuit count identity and Wave 2 give $K\ge306$. At either valley $x$, the integer rise chain with upper slope 2 gives $2^K\le(x+1)^3$. Hence $x+1\ge2^{102}$ at both valleys, so $N=2^{101}$ is a common floor. The circuit ratio then gives $0<\Lambda<2/2^{101}=G$.

Take $p=459667665405124146032685965339$, $q=290018006858822128380673693491$, and $e=q\log3-p\log2$. Lean checks $e>0$ and $q(G+e)\le\log2$. The logarithmic enclosures use a rational sum and a proved Taylor remainder, with 224 terms at $1/2$ and 388 at $2/3$. Both logarithms are enclosed between adjacent multiples of $10^{-64}$. If $K\le q$, the integer determinant satisfies

$$
0<(qS-pK)\log2=q\Lambda+Ke<q(G+e)\le\log2 .
$$

A positive integer determinant is at least one. This proves the inclusive cutoff. The denominator argument needs neither primality nor coprimality of the candidate counts. The module also takes arbitrary positive linear-form lower bounds $F(K)$ as an explicit hypothesis for later tails. No external Laurent or Bugeaud–Laurent theorem supplies an axiom here. [Cutoff, Taylor checks and linear-form interface](../../Collatz/Wave3/TwoSidedCycles.lean)

The five-circuit extension rotates the closed list to apply the same integer chain at **every** valley. At upper slope $8/5$, the geometric weight for at most five circuits is at most 16. Thus $16B\le K$ implies $2^B\le v+1$ at every valley $v$. First use $K\ge306$, giving floor $2^{19}-1=524287$. If $K<15601$, the certified best-approximation row $1054/665$ forces a multiplicative gap incompatible with the reciprocal window for each $m=1,\ldots,5$. The kernel checks the integer comparisons for all five positive circuit counts. Hence $K\ge15601$, and a second application of the height bound gives a common floor of at least $2^{103}$. Since $5/2^{103}\le G$, the same determinant argument proves the stated cutoff for all five circuit counts. This conclusion applies with any starting valley and also to a repeated traversal whose displayed list has length at most five. [Five-circuit theorem](../../Collatz/Wave3/TwoSidedCycles.lean) · [Best-approximation theorem](../../Collatz/Theory/ContinuedFractionsAndWords.lean)

## What would change the dependence on the number of circuits?

For any nonempty closed path with valley floor $N>0$, the kernel gives
$$
\delta<S/K\le\log_2(3+1/N),\qquad
0<\Lambda<m\log(1+1/N)\le m/N,\qquad \delta=\log_2 3 .
$$
On an open path starting at $x$, $K\log2\le\log(x+1)\sum_{j<m}\delta^j$. A sharper one-step estimate keeps the full fall $\ell$ and an error of at most $1/y$ at the arriving valley $y$. Applying a certified multi-rise row retains the total fall across that window. This gives a direct conversion from parity precision to the next height bound. [Real log and window-update theorems](../../Collatz/Wave3/TwoSidedCycles.lean)

The one-step exponent is sharp, and there is a concrete restriction on adjacent extremizers. For every odd $k$, $x=2^k-1$ has an actual one-fall circuit to $y=(3^k-1)/2$. Here $\log(2y+1)=\delta\log(x+1)$ exactly. But $3^k\equiv3\bmod8$, so $y\equiv1\bmod4$ and the next rise is exactly one. This rules out successive large rises of this exact extremal form. It gives no frequency bound for near-extremal windows on a closed path. [Equality and successor theorems](../../Collatz/Wave3/TwoSidedCycles.lean)

**A sufficient structural inequality is now explicit in Lean.** If the cycle splits into arcs of at most $g$ circuits, each beginning at a valley at most $T$, then
$$
K\log2\le m\log(T+1)\,\delta^g .
$$
A uniform maximum distance $g=O(\log m)$ between such valleys would replace the geometric factor by a polynomial in $m$. A bound $g=o(m)$ would give a subexponential geometric factor. In both cases the dependence of $T$ on $m$ and the cycle minimum must also be controlled. Counting several low valleys alone permits them all to cluster. [Arc inequality](../../Collatz/Wave3/TwoSidedCycles.lean)

At the last block entering a low valley $y$, $2^\ell y+1=3^k a$. A 3-adic estimate bounds $k$ via $v_3(2^\ell y+1)$, with the height of $y$ entering the cost. The real two-log bound constrains the scalar $\Lambda$. Ali's manuscript uses both estimates on separate parts of the calculation and saves a last step per arc. If there is only one low valley, the remaining arc can still have length $m-1$. Daley's finite height ladders shorten the effective length of specific chains. Neither conclusion bounds the largest spacing of low valleys uniformly in $m$. The local residue formula supplies the endpoint congruence without the global distribution estimate. Subexponential chaining for unrestricted cycles remains open. [Ali, arc splitting and backward termination](https://github.com/Abd0r/collatz-m-cycles-launch-gate/blob/ecdc2950075b7fd415601faf3f5713fe6462df6d/paper/main.tex) · [Daley, prefix ladders and interval certificates](https://github.com/Chris-Reichelt/collatz-m130-k23-records/blob/805ba3ef5342cab52f725ab7944cf4a8d321fac4/paper/paper.tex) · [Literature audit and status of later records](../literature/01-recent-advances-2019-2026.md)

## Lean theorem inventory

All names below are in `Collatz.Wave3.TwoSidedCycles`. The checked contracts cover natural shortcut paths and signed integer band arithmetic. The finite low-circuit conclusion uses the project's frozen raw map through `CircuitPath.iter_eq` and the equality of the two odd-input counts.

| Scope | Public theorems |
|---|---|
| Word residues on open paths and their scaled affine versions | `scaled_future_residue`, `futureResidue_spec`, `scaled_past_residue`, `pastResidue_spec`, `scaled_twoSided_crt`, `twoSided_crt_residue` |
| Interval existence, automatic passes and generic rational separation | `firstLift_le_of_mem`, `firstLift_iff`, `twoSided_crt_interval_necessity`, `firstLift_le_of_width`, `rational_band_exclusion`, `rational_interval_exclusion`, `rational_precision_witness` |
| Complete-word decisions and numerator bounds | `syrOffset_lt_envelope`, `fullWord_forces_integral`, `fullWord_below_phase`, `syrOffset_positive_envelope`, `three_eighths_envelope`, `cyclic_suffix_affine`, `shortPast_fullFuture_forces_integral` |
| Count-derived minimum caps and literal ghost-window exclusions | `count_window_exclusion`, `ghost_15601_minimum_excluded`, `ghost_79335_minimum_excluded` |
| Least lifts, path soundness, prefixes and precision monotonicity | `parity_least_lift`, `riseHeightCheck_iff`, `multiRise_of_least_lifts`, `multiRise_height_bound`, `multiRise_take_bound`, `riseHeightCheck_mono` |
| Attained maxima of actual open paths | `exact_rise_maxima_6`, `exact_rise_maxima_8`, `exact_rise_maxima_10`, `exact_rise_maxima_12` |
| Finite parity certificates | `height_ladder_six`, `height_ladder_eight`, `height_ladder_ten`, `height_ladder_twelve` |
| Real path inequalities, exact open extremizers and their successors | `eliahou_log_ratio`, `circuit_log_gap`, `hercher_doubled_log`, `hercher_strict_log`, `valley_log_update`, `multiRise_log_height`, `hercher_log_chain`, `checkpoint_chain_bound`, `oddRise_saturates_hercher`, `oddRise_successor_rise_one` |
| Odd-count exclusions and analytic interfaces | `denominator_exclusion`, `circuit_short_305`, `two_circuit_lower_bound`, `two_circuit_exclusion`, `linearForm_chain_filter`, `circuit_cf_height_filter`, `five_circuit_valley_floor`, `five_circuit_lower_bound`, `five_circuit_exclusion` |

## Wave 4 priorities

1. Condition the height-limited inverse search on the **same arriving ternary residue** and the endpoint height. The 6,557-valley ghost is a discriminating test because all its one-dimensional rise-sum comparisons already have integer witnesses.
2. Test a bound on the **longest** arc between low valleys. First quantify how close a block must be to equality in the doubled Hercher inequality to force a short successor rise. Then test whether near-extremizers can repeat at positive frequency on closed paths. The arc theorem specifies how much control on $g$ would change the asymptotics.
3. For the fixed-$m$ tail, instantiate `LinearFormBound` with a proved effective lower bound and replay the remaining denominator intervals. For the next finite case $m=6$, test whether keeping the individual reciprocal heights $\sum_i 1/t_i$ suffices to pass the $485/306$ approximation before applying the continued-fraction argument again. The headline late-2026 numerical records remain external to this module.

## Reproduction

```sh
lake env lean Collatz/Wave3/TwoSidedCycles.lean
python3 -B scripts/wave3_3b.py
```

Lean 4.36.0 and Mathlib v4.36.0 check 56 public theorems. The file ends with one `#print axioms` per theorem. Their union consists of `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders, custom axioms, or native evaluation axioms. The global ghost depths and the infinite-family lower bound have computational and paper status, respectively. The Python replay uses integer arithmetic, the original Wave 2 generators or their stated tagged construction, and the four integral controls. The root module and ledger are outside this track's file scope. [Proof](../../Collatz/Wave3/TwoSidedCycles.lean) · [Replay](../../scripts/wave3_3b.py)
