# Wave 4C · Relative termination and linked real windows

**Ten rules including `f2 → 1f` and all eight rules from Wave 3 now have a kernel-checked joint termination proof.** The remaining rule in that proof is `t2 → 2t`. A published arctic interpretation pays for `L0 → Lt`, and a four-dimensional natural interpretation handles the other steps. On any infinite trace from a fixed word, the count of `f2` alone grows at least on the square-root scale. A four-letter score raises the proved combined lower frequency of `f0,t0,t2` from $1/19$ to **$82/391$**.

**The real survivor set for the 2,089-tile alphabet has Hausdorff dimension exactly zero.** For any fixed starting integer the synchronized real tree is a chain, and its intervals shrink geometrically. The finite tree over *all lifts* still has exactly $2089^j$ admissible residues per depth-$j$ period. The computation excludes every positive seed below $2^{104}$ by tile seven. Existence at unrestricted height and termination of the full rewrite system remain open. [Lean module](../../Collatz/Wave4/RewritingAndTiles.lean) · [Reproducible experiments](../../scripts/wave4_4c.py)

## 1. Signed controls and the exact relative target

Words below read most significant digit first, with the leading one and the two markers implicit. The Lean datatype stores the reverse order and includes the empty suffix of the integer one. Its rules apply at their actual boundaries. All termination statements here concern arbitrary schedules on this word language. [Wave 2 equivalence](../../Collatz/Wave2/AdaptiveDescent.lean)

For $3n-1$, take one arithmetic step and convert the result fully to binary before the next arithmetic step. The shortcut orbits are $5,7,10,5$ and $17,25,37,55,82,41,61,91,136,68,34,17$. The 5-loop in the prompt has the same histogram under a different ordering of independent steps. These are the complete counts for the indicated schedules.

| Rule | 5-loop | 17-loop |
|---|---:|---:|
| `fR → R` | 1 | 4 |
| `tR → 1R` | 2 | 7 |
| `f0 → 0f` | 0 | 5 |
| `f1 → 0t` | 1 | 7 |
| `f2 → 1f` | 0 | 3 |
| `t0 → 1t` | 0 | 4 |
| `t1 → 2f` | 1 | 5 |
| `t2 → 2t` | 0 | 3 |
| `L0 → Lt` | 1 | 3 |
| `L1 → Lff` | 0 | 2 |
| `L2 → Lft` | 1 | 2 |
| **Steps** | **7** | **45** |

`signed_loops` checks the source integers, every transition, closure and both histograms. For any integer score weak on the positive system and strict on `f2`, the sum of the seven *actual signed odd-step increases* $M(w1)-M(wt)$ on the 17-loop is at least **three**. At least one of those seven instances violates weak orientation of `tR → 1R`. This is `minus_odd_net_increase`. Separately, `control_margin_budget` bounds the sum of the seven differences $M(w1)-M(w2)$ below by the sum of any certified positive-system margins around the loop. Unit margins on the three marked swaps total **12**, and unit margins on both dynamic rules total **11**. The diagnostic requires a separation between the signed systems. It places no equality requirement on the positive odd-rule inequality.

`conjecture_of_relative_rank` composes any weak full rank in a well-founded partial order with a well-founded complementary relation. The module specializes this to strict `f2`, strict `{f0,t0,t2}`, and even strict **`tR` alone**. For the last specialization every other step decreases the natural conversion budget in §3. The hypotheses on the weak full rank are open. [Proof and finite controls](../../Collatz/Wave4/RewritingAndTiles.lean)

## 2. Kernel-checked subsystem certificates

| Retained rules | Certificate | What it adds |
|---|---|---|
| Ten, omit `f1` | Single 3D homogeneous natural matrix | Includes `f2`, both arithmetic rules and every leading rule |
| Ten, omit `L0` | Single 4D homogeneous natural matrix | Includes all six internal swaps and both arithmetic rules |
| Nine, omit only `f0,t2` | 5D additive matrix followed by the conversion weight | Retains the entire Wave 3 eight-rule subsystem and adds `t0` |
| Ten, omit only `t2` | 2D arctic interpretation followed by the 4D `L0` matrix | Retains the preceding nine and adds `f0` |

The single-stage witnesses were synthesized by LP and checked with exact arithmetic. For reproducibility, read each cost row in alphabet order `f,t,0,1,2`. A digit of color $q'$ updates $(S,q)$ to $(K_d S+c_{q,d},q')$. The first-position flag and color are one-hot coordinates.

* **Omit `f1`.** $K=(1,2,2,1,2)$, all colors 0, initial state 1. The cost rows are `(1,4,9,1,3)`, `(1,8,9,3,7)`.
* **Omit `L0`.** All multipliers are 2, colors `(0,0,1,0,0)`, initial state 2. The rows are `(7,27,6,13,26)`, `(1,14,0,0,13)`, `(1,31,0,10,30)`.
* **Omit `f0,t2`.** All multipliers are 1, colors `(0,1,1,2,0)`, initial state 3. The rows are `(3,7,8,9,6)`, `(0,1,8,5,0)`, `(0,4,8,6,3)`, `(0,8,8,6,7)`. Every odd arithmetic step drops the score by at least one. The retained rules are weak, and the secondary conversion weight is strict on every retained non-odd step.

Yolcu, Aaronson and Heule already proved termination for every single-rule deletion. Their Example 5 two-coordinate affine natural witness for omitting `f1` is independently kernel-replayed by `yah_ten_strict`. For the deletion of `t2` we use the first arctic stage of their T-08 proof. On well-formed digit words its only possible increase is one unit on `t2`, and it drops by at least one on `L0`. Pairing that stage with the independent `L0` certificate gives `t2_deletion_terminates`. The synthesis, local Lean checks and full-trace budgets are the contributions here. [Yolcu–Aaronson–Heule, §4.3 and Example 5](https://www.cs.cmu.edu/~mheule/publications/collatz.pdf#page=11) · [Authors’ T-08 certificate](https://github.com/emreyolcu/rewriting-collatz/blob/main/proofs/collatz-T-08.log)

## 3. Quantitative conditions on every infinite positive-system trace

Let $N$ count **all local rewrites**, $o,e$ the odd and even arithmetic rules, $\ell$ all leading conversions, $b$ the combined number of `f0,t0,t2`, and $c$ the combined number of `f0,t2`. Subscripts 0 and $N$ denote endpoints. Each following bound or identity is a finite, kernel-checked statement. Existential tags from `rewrite_iff_tagged` cover every full trace.

| Theorem | Finite budget |
|---|---|
| `fourgram_frequency` | $1312N+P^{(4)}_N\le P^{(4)}_0+6256b$, with a nonnegative four-letter score |
| `trigram_frequency` | $2N+P_N\le P_0+13b$, with nonnegative padded-trigram score $P$ |
| `commuting_swap_trace_budget` | $o+S_N\le S_0+6c$, with the nine-rule matrix score $S$ |
| `arctic_trace_budget` | $\#L0+A_N\le A_0+\#t2$, with the arctic score $A$ |
| `odd_boundary_budget` | $2(N+C_N)\le 2C_0+o(2m_0+o+3)$ |
| `even_boundary_budget` | $o+D_N\le 3^eD_0$ |
| `binary_supply_exact` | $e+o+\mathrm{bin}_N=\mathrm{bin}_0+\#L0+2(\#L1+\#L2)$ |

Here $m=\#\mathrm{bin}+2\#\mathrm{ter}$. In the conversion budget $C$, each binary digit costs one and each ternary digit costs three plus the mass of the more-significant suffix. Every non-odd step decreases $C$; an odd step increases $C$ by $m+1$ and increases $m$ by one. For a numeral of value $n$, $D=\lfloor\log_2(n+1)\rfloor+2v_2(n+1)$. An odd update lowers $D$ by at least one, since it multiplies $n+1$ by $3/2$. An even update raises $D$ by at most a factor of three.

Three exact inventory relations explain the individual `f2` improvement. Let $z$ count ternary digits 0 or 1, and let $h$ indicate a leading `t` or ternary 2. Then
$$
 z_N+\#t1+\#L0+\#L1=z_0+\#f2,\qquad
 h_N+\#L2+\#(\text{leading-position }t0)=h_0+\#L0 .
$$
Combining these with the binary supply equality gives $o\le\mathrm{bin}_0+2+3(z_0+\#f2)$. For `f1` the inventory of ternary *zeros* gives $z'_N+\#t0+\#L0=z'_0+\#f1$. A five-state leading-prefix score $G\in\{0,1,2\}$ gives $\#L1+\#L2+G_N\le G_0+2\#L0$. This gives $o\le \mathrm{bin}_0+2G_0+5\#L0$, and the arctic estimate transfers it to `t2`.

For a fixed starting word, let $c_r(N)$ be the count of rule $r$ in the first $N$ rewrites of an infinite trace. The finite Lean budgets imply
$$
 \liminf_{N\to\infty}\frac{c_{f2}(N)}{\sqrt N}\ \ge\ \frac{\sqrt2}{3},
 \qquad
 \liminf_{N\to\infty}\frac{c_r(N)}{\sqrt N}\ \ge\ \frac{\sqrt2}{5}
 \quad(r=f1,L0,t2).
$$
For example, `f2_quadratic_budget` bounds $2(N+C_N)$ above by $2C_0+U(2m_0+U+3)$, with $U=\mathrm{bin}_0+2+3(z_0+c_{f2}(N))$. The square-root estimates follow by division and passage to the lower limit. Wave 3’s exponential-in-count estimate alone gave only logarithmic growth for `f2`. The odd-boundary count satisfies $\liminf o/\sqrt N\ge\sqrt2$. Thus $\liminf \ell/\sqrt N\ge1/\sqrt2$, and the even-boundary budget gives $\liminf e/\log N\ge1/(2\log 3)$ for natural logarithms. The four-letter budget independently gives $\liminf b/N\ge82/391$. Positive individual limiting frequencies for `f2` or `t2` remain open. [Finite budgets and inventories](../../Collatz/Wave4/RewritingAndTiles.lean) · [Wave 3 estimate](../../Collatz/Wave3/Wave3RedTeam.lean)

## 4. Exact obstructions and bounded searches

**Four-rule Farkas cycle.** For any $m$, rewrite all disjoint pairs and rotate by one letter between phases:

$$
 (f2)^m\longrightarrow(1f)^m\sim(f1)^m\longrightarrow(0t)^m\sim(t0)^m
 \longrightarrow(1t)^m\sim(t1)^m\longrightarrow(2f)^m\sim(f2)^m .
$$

Each arrow comprises $m$ actual swaps. Each $\sim$ compares scores across a rotation. If a single rotation changes the score by at most $K$ in the required direction, weak orientation of `f1,t0,t1` and unit strict orientation of `f2` imply $m\le4K$. Lean proves this for every natural-valued score satisfying that rotation bound. It specializes to additive bounded finite-width factor weights. For cyclic factor counts, all rows cancel *exactly*, for every width. Adding boundary corrections of bounded magnitude preserves the bounded-rotation property.

The four rule names are inclusion-minimal for this obstruction. Deleting `f1`, `t0` or `t1` respectively permits the letter weights `(0,1,0,0,1)`, `(0,1,0,1,2)` or `(0,0,0,0,1)`, in alphabet order `ft012`. Removing the strictly marked rule leaves the zero weak rank. The cycle gives an upper bound of $1/4$ on a combined marked-frequency lower bound proved by any fixed-width additive factor score, because only one of its four phases is marked. For the triple target there is an even smaller obstruction in this class. Rewriting every pair in $(f0)^m$ (or $(t2)^m$) gives a single rotation of the starting word. Strictness on that one commuting rule would force $m\le K$ for arbitrary $m$. Neither obstruction uses a boundary step. Thus the proposed list containing `tR` is already larger than necessary in this template.

**Exact linear programs.** For marker-padded width two and three, 246 and 5,921 local context inequalities give the respective optimal lower frequencies $1/18$ and $2/13$ in the nonnegative factor-weight template. The script verifies both primal witnesses and dual bounds over the rationals. The width-three dual has 39 transitions with multiplicity across 30 distinct rows and zero net change in every factor coordinate. It contains 9 odd updates, 6 even updates, 6 `f2`, 4 `t2`, 3 `f1`, 3 of each leading conversion and 2 `f0`. Its $6/39=2/13$ ratio explains the ceiling in this template. The circulation is a local relaxation. It does not exhibit a positive-system orbit.

For the more focused test, split `f2` into all **36** combinations of its immediate left and right neighbors, including the appropriate boundary markers. Keep all eleven rules weak and require unit decrease only on one such combination. For nonnegative padded-factor weights, all 36 LPs at width two and all 36 at width three are infeasible. Each dual is checked exactly. For a quadratic template with 25 scattered-pair and 36 anchored-adjacency weights, exact LP rules out all three relative targets. Its `f2` core uses only `tR,f1,f2,t1,t2,L0,L2` and 21 irredundant inequalities. The script exposes their coefficients and the nonnegative Farkas ray. This is inclusion-minimal for the extracted core; no claim of global minimum cardinality is needed.

In that quadratic model let $P_{xy}$ denote a scattered-pair weight and $A_{xy}$ an adjacent-pair weight. The positive combination of the 21 core inequalities reads

$$
 -6P_{1f}-3P_{2f}-P_{2t}-P_{01}-3P_{0f}-4A_{ff}\ \ge\ 8 .
$$

All six weights are nonnegative. The three-letter dual from the preceding paragraph has a separate Lean check in `padded_trigram_ties` and `padded_trigram_frequency_ceiling`, allowing signed factor weights.

At width four, the exact computation checks **146,796** context rows. It returns **$82/391$** (about 20.97%) as the optimal combined-frequency lower bound in this template. The 666 positive primal weights have common denominator 6,256. Lean checks the primal trace inequality in `fourgram_step_budget` and `fourgram_frequency`. Optimality at width four is exact computational evidence. A 240-row nonnegative dual cancels every factor coordinate exactly. In rule order as in §1, the aggregate dual masses times 391 are $(43,70,29,42,69,15,15,38,27,27,16)$. This dual gives a tied context for **each** rule whenever all rules are weakly oriented by a signed padded four-letter score. Every entry in this conclusion follows by exact rational replay.

**Natural and arctic searches.** The first-position natural template exhausts $\{1,2,3,4\}^5$ multipliers. For the full weak problem, 10 vectors survive the slope filter, and all three requested strict targets fail for every such vector. Deleting `f1` instead gives 43 feasible choices among 137 slope-compatible vectors. At multiplier 2 the `L0` search tests all 52 color partitions, and dimension four is the smallest successful member of that family. The seven-dimensional distinct-color checks also exhaust the slope-compatible single and paired deletions from `f0,t0,t2` with the bounds in the script. Restrictions on transitions, multipliers and costs are part of these results.

For max-plus matrices with entries in $\{-\infty,0,1\}$, with finite top-left entry for every one of the seven letters, the CNF includes all matrix-product thresholds. A 1,000-conflict cap per decision yields the following. UNSAT is the solver outcome; these runs do not include Lean-checked SAT refutations.

| Required strict set, all rules weak | UNSAT dimensions | Undecided at the cap |
|---|---|---|
| `f2` | 2, 3 | 4–8 |
| `f0,t0,t2` | 2–8 | None |
| Both arithmetic rules | 2–4 | 5–8 |

**Published dimension-free result.** Nashida's 2026 preprint proves that a coefficientwise EWZ natural interpretation with every letter's top-left entry at least one, weak on all eleven rules of standard `collatz-T`, can remove no rule in any dimension. Its arctic counterpart assumes finite top-left entries and allows bottom-to-bottom ties under strict comparison. The author's repository states the kernel coverage and the computer-assisted status of the transformation experiments, including the dependency-pair barriers and width-two/three tilings. We did not import or independently recheck that formalization. Standard coefficientwise orientation quantifies over arbitrary inputs and symbol contexts. The typed natural scores in this track evaluate reachable states with fixed boundary markers. The four-swap Farkas witness applies specifically to scores with bounded rotation discrepancy. General finite-dimensional matrix products impose nonlinear constraints. [Nashida, revision 5, results and verification scope](https://github.com/harappa/collatz-arctic-interpretation-barriers#the-main-statements)

### Dependency pairs and the left boundary

The script constructs the unary dependency pairs in both reading directions. With the left marker outermost there are 14 pairs. The binary-token calls have a strict argument projection, including the pair from `f2`. The remaining marker calls are the three left-boundary rules. With the right marker outermost there are nine pairs and the ternary-token calls have the same strict projection. The two surviving right-marker calls represent the arithmetic updates; conversion can still run inside their arguments. Dropping the isolated `f2` *pair* does not remove the internal `f2` *rewrite*.

The exact graph of consecutive leading conversions has five edges. From `L0` the next lead can be `L1` or `L2`. From `L1` it must be `L0`. From `L2` it can be `L0` or `L1`. These statements apply when a next lead exists. After `L1`, for example, the word starts with `ff`; until the next leading conversion its possible prefixes are `0`, `ff`, `f0` and `f1`, together with the full words `f` and the empty word. All three prefix predicates depend on at most two letters. Enumerating the left and right contexts truncated at two letters proves closure under every nonleading step. Actual finite derivations realize every allowed edge. The script prints the witnesses. Each three consecutive leading events must include `L0`. [Exact construction and witnesses](../../scripts/wave4_4c.py)

### All schedules on the signed 17-component

Generating every mixed spelling of each of the eleven shortcut values yields one strongly connected graph of **164 words and 300 edges**, including 52 signed odd edges. Assign each edge the integer weight $15\mathbf1_{f2}-1$. The script constructs a vertex potential whose differences equal those weights on **every** edge. Thus every closed walk uses `f2` exactly once per 15 rewrites on average. Removing its `f2` edges leaves a DAG whose longest path has 25 edges.

On every directed cycle a weak-positive, strict-`f2` score must increase on some signed odd edge. Restricted to odd edges, the unique minimum feedback set consists of the three edges out of `ffft,1ft,f2t`, each of value 17. The algorithm branches on an odd edge of an actual remaining cycle and exhausts all cuts of size at most three. Consequently **at least three distinct signed odd edges must increase**. A larger set of violations can hit the cycles at other words. This finite graph and the minimum-cut computation are independently replayable Python evidence; §1 gives a separate kernel proof on one specific loop. [Signed component checker](../../scripts/wave4_4c.py)

## 5. Linked real intervals and integer survivors

Write $B=2^{27}=134217728$, $M=3^{18}=387420489$, and $r=M/B$. Each admissible source residue $x\bmod B$ selects a unique tile offset $C$. Put $a=4147566280/(M-B)$, $b=14836183480/(M-B)$. One linked propagation step tests the whole parent interval and the child window, retaining $By\equiv C\pmod{243}$. Wave 3's synchronization theorem identifies the only possible $y=(Mx+C)/B$. If the next source residue is inadmissible, that branch stops. Otherwise the complete child interval is nested in its parent. [Wave 3 synchronization theorem](../../Collatz/Wave3/AperiodicEscape.lean)

After $j$ tiles the intersection of *all* real constraints through that endpoint is exactly

$$
 \left[\frac{x_j+a}{r^j},\frac{x_j+b}{r^j}\right],
 \qquad |I|=\frac{10688617200}{253202761}\left(\frac{B}{M}\right)^j .
$$

For a prescribed starting integer the branching factor is zero or one. Over all integer lifts, each ordered $j$-tile word has one starting residue modulo $B^j$. Thus the per-period count is exactly $2089^j$ at every depth, and each parent residue has 2,089 extensions in the *next, larger period*. The 16-depth exact-rational replay explicitly enumerates candidate centers, checks mod 243 and intersects real windows. The code also reconstructs a positive lift for its chosen 16-tile word.

**Why the infinite dimension is known.** An integer seed fixes its entire surviving chain. Two real shadows of that seed differ by at most $43r^{-j}$ for every $j$; hence they coincide. The infinite real survivor set injects into the naturals and has Hausdorff dimension zero, even if nonempty. The alphabet's circular separation of 64 gives separation at least 21 between distinct surviving real shadows in the wider windows. The period count, nesting, uniqueness, conditional gap, countability and dimension are Lean theorems. The alphabet's cardinality, exact offsets and minimum circular gap are Python checks. The result applies to the unrestricted alphabet union and hence to the prescribed decorated subfamily. [Lean window and counting proofs](../../Collatz/Wave4/RewritingAndTiles.lean) · [Alphabet construction](../../scripts/wave2_2d.py)

The disjoint depth-$j$ intervals occupy fraction $(b-a)(2089/M)^j$ of a full source period, $j\ge1$. Each translated period has the same intervals, since shifting $x_0$ by $B^j$ shifts $x_j$ by $M^j$. This is a finite-depth length density on the real line. The integer survivors in any block of $B^j$ consecutive sources are at most $2089^j$, giving $O(H^{\log_B2089})$ in intervals of length $H$, with exponent approximately 0.408467. That counting exponent and the zero real Hausdorff dimension answer different questions.

### Exact height enumeration

At depth $j$, the first $j$ source states are admissible and $x_j$ is the terminal center. Its eligibility as another source is tested at depth $j+1$.

The table includes the unrestricted alphabet at both heights. The cutoffs are strict. The widths are rounded; the formula above is exact.

| Tiles | Positive starts below $2^{100}$ | Positive starts below $2^{104}$ | Sharp width |
|---:|---:|---:|---:|
| 1 | 19,730,047,165,429,377,702,821,888 | 315,680,754,646,870,043,245,150,208 | 14.6245 |
| 2 | 307,083,640,460,535,660,544 | 4,913,338,247,368,570,568,704 | 5.0665 |
| 3 | 4,779,530,502,275,072 | 76,472,488,036,401,152 | 1.75523 |
| 4 | 74,389,994,453 | 1,190,237,956,391 | 0.608082 |
| 5 | 1,157,588 | 18,521,653 | 0.210664 |
| 6 | 17 | 282 | 0.0729822 |
| 7 | 0 | 0 | 0.0252839 |
| 8 | 0 | 0 | 0.00875934 |
| 9 | 0 | 0 | 0.00303458 |
| 10 | 0 | 0 | 0.0010513 |
| 11 | 0 | 0 | 0.000364211 |
| 12 | 0 | 0 | 0.000126177 |
| 13 | 0 | 0 | 4.37127e-05 |
| 14 | 0 | 0 | 1.51438e-05 |
| 15 | 0 | 0 | 5.24641e-06 |
| 16 | 0 | 0 | 1.81756e-06 |

Lean’s `six_tile_replay` checks the six 27-bit words, all 18-odd counts, affine offsets, source residues and final endpoint on the shortcut map. The least six-tile seed is **33,792,662,557,024,021,425,765,030,872**. Its residues are `67967960, 96183000, 59812408, 43377528, 127718616, 97882840`; replaying all 162 shortcut steps gives endpoint **19,546,032,824,739,813,327,366,654,498,446**. That endpoint fails the next source test. The $2^{104}$ computation counts 1,190,237,956,391 four-tile candidates with a sorted modular join. It uses a 54-bit phase index to count fifth-tile eligibility and explicitly checks sixth-tile candidates by arbitrary-precision recurrence and mod 243. A separate join reproduces the $2^{100}$ counts. On the six witness tiles, both joins also agree with direct enumeration through depth seven at heights $2^{100}$ and $2^{108}$. The full-alphabet cutoff in the table is $2^{104}$. A run at the earlier $2^{86}$ bound recovers the published depth-four to depth-six counts of 4,542,716, then 67, then zero. Global minimality of the six-tile witness follows from complete enumeration below the stated cutoff, which exceeds the witness. The enumeration is computational evidence. [Enumerator and replay](../../scripts/wave4_4c.py)

## 6. Wave 5 priorities

1. **Test an unbounded, sign-sensitive interpretation on typed words.** A candidate natural-valued weak full rank that strictly orients `f2` must have unbounded rotation discrepancy. Before a larger search, run its two odd outputs on all 52 signed boundary instances and check that the increasing signed edges cut the 17-component. The three-edge minimum and the 45-step budget are inexpensive necessary tests. The `L0` and `t2` deletions also give alternative single-rule relative targets.
2. **Use the carry context at the leading boundary.** The leading graph reduces the gap between successive `L0` steps to at most two other leads. An `L2` followed by `L1` requires an `f2` firing at the leading binary digit. Try a rank on these return segments that retains how far the next ternary carry travels. The four-swap circulation and the signed control component are explicit tests for any proposed rank.
3. **Prove an integer-height bound for a fixed surviving prefix.** Every finite tile sequence has arbitrarily large positive lifts and its entire last real window is compatible. To obtain global exclusion it suffices to show the least admissible positive start at depth $j$ tends to infinity. The verified six-tile witness and the depth-seven exclusion below $2^{104}$ give benchmarks. A proof must control the new radix-$B$ digits along one fixed lift, or otherwise produce a failure depth for every height. Zero Hausdorff dimension leaves even a single exceptional integer possible.

## Reproduction and verification

Run from the repository root. The public theorem declarations live in `Collatz.Wave4.RewritingAndTiles` and its subnamespaces. Local rewrite counts and shortcut-map iterates use separate clocks throughout the report.

```sh
lake env lean Collatz/Wave4/RewritingAndTiles.lean
python3 -B scripts/wave4_4c.py core
python3 -B scripts/wave4_4c.py context --width 4
python3 -B scripts/wave4_4c.py quadratic --details
```

The following commands use NumPy, SciPy and Numba already present in a local environment. The LP routines use distribution GLPK, and the arctic experiment uses CaDiCaL from the Lean toolchain if needed. No package installation is required on this machine.

```sh
py=python3
"$py" -B scripts/wave4_4c.py all --bits 86
"$py" -B scripts/wave4_4c.py height --bits 100
"$py" -B scripts/wave4_4c.py height --bits 104 --bucket-bits 14
```

`--details` prints explicit local rows for the frequency LP and the quadratic Farkas core. `dp` and `control` replay the dependency-pair calculation and the full signed component. `tiles --depth 16` prints all exact interval lengths and counts per period. `join-audit` compares both optimized joins against direct word enumeration. Finite-search claims about the 2,089 specific alphabet entries and the large height cutoff are independently reproducible computational results. The universal window, counting and rewrite statements are proved in the Lean module.

The complete-file Lean command exited **0 with no warnings**. All **57 public theorems** have a matching `#print axioms` result. Their combined dependencies are `propext`, `Classical.choice` and `Quot.sound`. The module contains zero proof placeholders, custom axiom declarations or `native_decide` proofs. The frozen statement's SHA-256 remains `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.
