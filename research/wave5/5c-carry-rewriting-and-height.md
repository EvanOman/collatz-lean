# Wave 5C · Carry-sensitive rewriting and integer height

**[Lean]** All eleven rules have a tied instance under any Wave 3D reset-color score that weakly decreases on the full positive system, in every dimension. The same obstruction holds for arbitrary two-state transitions with monotone, extensive score updates. A different construction gives a terminating fragment containing all eleven labels. It keeps every non-`L0` step and restores `L0` on every spelling of a multiple of three. [Lean module](../../Collatz/Wave5/CarryRewritingAndHeight.lean)

**[Lean]** A repeated block of linked tiles forces a positive gap between two integer centers. At entry, the gap is a multiple of one dyadic period. Each tile crossed exchanges a factor of $2^{27}$ for $3^{18}$ in this gap. This gives exponential lower bounds for positive starts of low-complexity prefixes and of fixed two-tile Thue–Morse prefixes. The integer **3024181670282637796159146197779288** survives seven tiles and fails the eighth. **[Computed]** Exhaustion below $2^{115}$ makes it the global least positive seven-tile start. [Height and witness proofs](../../Collatz/Wave5/CarryRewritingAndHeight.lean)

**[Open]** The frozen conjecture still asks whether *every* positive natural eventually reaches one under the ordinary Collatz map. Full-system relative termination and divergence of the minimum height for the unrestricted 2,089-tile alphabet both remain open. The computations below use the shortcut map only where explicitly stated. [Frozen statement](../../Collatz/Statement.lean)

## 1. Which single firings still matter?

**[Lean]** Words have implicit leading one and boundary markers. Every finite digit list is valid, including the empty list for one. Lean stores the least significant digit first. In the displayed, most-significant-first convention, tag 3 is `f1 → 0t` and tag 4 is `f2 → 1f`. The other two target tags are 7 for `t2 → 2t` and 8 for `L0 → Lt`. For each separately, the conjecture is equivalent to the following statement about the *actual* labels of *every* infinite derivation $p_i\to p_{i+1}$.

$$
\exists N\;\forall i\ge N,\quad \mathrm{tag}(i)\ne k.
$$

**[Lean]** The cutoff can depend on the derivation. In one direction, `mixed_termination_iff_conjecture` excludes an infinite derivation. In the reverse direction, its eventual suffix would lie inside the well-founded deletion. Tags 3, 7 and 8 use the Wave 4C deletion certificates. Tag 4 uses the Wave 3D ten-rule certificate via inclusion of the tagged complement. [Four equivalences](../../Collatz/Wave5/CarryRewritingAndHeight.lean) · [Wave 3D certificate](../../Collatz/Wave3/Wave3RedTeam.lean) · [Wave 4C certificates](../../Collatz/Wave4/RewritingAndTiles.lean)

**[Lean]** For any such tag, one can count only its firings at values coprime to three. A step ending at a multiple of three also starts at a multiple of three and strictly decreases the old conversion weight. The positive odd update lands at value $2\bmod 3$, conversions preserve value, and an even update preserves divisibility by three in both directions. Once a derivation has entered the unit residues, the guarded system runs on the terminating deletion. This proves `restore_multiples_terminates` and `conjecture_iff_finite_unit_firing`. For `L0`, the words printed as `0` followed by $n$ copies of `f` have values $3\cdot2^n$ and realize the restored rule at unbounded lengths. The one-digit pair already proves strict inclusion of rewrite relations. [Guarded termination](../../Collatz/Wave5/CarryRewritingAndHeight.lean)

## 2. Return lengths and the sign of the next carry

**[Lean]** A finite labelled derivation can be cut at its first `L0` or its endpoint. On any infinite derivation the increasing sequence $t_0,t_1,\ldots$ in `l0_return_schedule` enumerates exactly the `L0` firings. The intervening step count $t_{j+1}-t_j-1$ is at most the fall in the natural `L0`-deletion score from the word *after* the first firing to the word *before* the next. More sharply, if an unmarked block starts at word length $ℓ$, takes $N$ local steps, and ends with conversion budget $C_{\rm end}$, then
$$
2(N+C_{\rm end})\le 7ℓ^2+31ℓ+28.
$$
The proof bounds the number of odd boundary updates by $ℓ+4$ using the leading-conversion balance, then applies the Wave 4C odd-step budget. The quadratic order occurs on genuine successive returns. A word of length $m+n+3$ has an `L0` firing, exactly $mn+5$ intervening non-`L0` steps, and another `L0` firing. The independent crossings of $m$ ternary zeros and $n$ binary zeros account for $mn$ steps. [Return theorems and explicit derivation](../../Collatz/Wave5/CarryRewritingAndHeight.lean)

**[Lean]** Let a ternary digit $j\in\{0,1,2\}$ cross a contiguous block of $k$ binary digits with unsigned payload $U$, read least significant first. Each crossed bit $b$ replaces the incoming carry $j$ by $\lfloor(3b+j)/2\rfloor$ and emits $(3b+j)\bmod 2$. The entire sweep is a contextual conversion path. Its outgoing carry and emitted payload are the quotient and remainder of $3U+j$ by $2^k$. When this sweep reaches the leading boundary, it exposes `L0` exactly if $3U+j<2^k$. For the positive and signed odd rules, the initial carries are 2 and 1. After any prefix of $s\le k$ crossings their outgoing carries differ precisely if
$$
 s\le v_2(3U+2).
$$
Thus there are $\min(k,v_2(3U+2))$ **nonempty** prefixes with different outgoing carries. The number of differing emitted bits is $\min(k,1+v_2(3U+2))$, since the coalescing column can still emit different bits. The return theorem covers arbitrary interleavings. The sweep theorem tracks a particular trit through an actual contiguous binary block. [Carry path and cutoff](../../Collatz/Wave5/CarryRewritingAndHeight.lean)

## 3. A finite obstruction for every rule

**[Lean]** The positive shortcut trajectory $27,41,62,31,47,71,107$, normalized after each arithmetic update, takes 30 local rewrites. It uses every label. The printed binary suffix of 27 is `tftt`, and that of 107 is `tftftt`. Inserting `ft` after the first `t` produces the latter word. Consider a digit machine with transition $q\mapsto\delta(q,d)$, output $a\mapsto F_{q,d}(a)$ on a partial order, and fixed initial state and score. Assume each update is monotone and extensive, meaning $a\le F_{q,d}(a)$. If `t` and `tft` reach the same state, the insertion can only raise the final score. Weak decrease along the positive derivation gives the reverse inequality, forcing equality at every one of its 30 edges. Every strict target therefore fails at an actual occurrence. Reset-color machines always merge these states. The argument permits arbitrary nonlinear updates and arbitrary state cardinality under the stated merger. [Positive trace and reset-color consequence](../../Collatz/Wave5/CarryRewritingAndHeight.lean)

**[Lean]** A second positive trace takes 52 shortcut steps and 308 local rewrites from 515 to 2051. Its binary suffix changes from seven `f`s followed by `tt` to nine `f`s followed by `tt`. In tag order 0 through 10 its histogram is $(18,34,26,36,50,22,25,63,14,11,9)$. A machine that reaches the same state after seven and nine `f`s again ties every edge. This covers suffix memory of at most seven letters. It also covers *every* two-state transition function, since its seventh and ninth iterates on a single input agree. The score itself may be unbounded. These hypotheses concern the stated output coordinate and score-independent state transition. [Seven-zero and two-state obstructions](../../Collatz/Wave5/CarryRewritingAndHeight.lean)

**[Lean / prior computation]** On the 45-step signed loop from 17, a weak positive integer score strict on `f2` must gain at least three **net units** over its seven signed odd steps. The analogous charges for `f1,t2,L0` are 7, 3, 3. The separate minimum of three **distinct increasing edges** applies to the full 164-word signed component for strict `f2`. Its minimum odd-edge feedback set is unique, with sources `1ft,f2t,ffft`. The 45-step loop alone guarantees at least one increasing signed edge. [Tagwise margin proof](../../Collatz/Wave5/CarryRewritingAndHeight.lean) · [Signed loop](../../Collatz/Wave4/RewritingAndTiles.lean) · [Component search](../../scripts/wave4_4c.py)

**[Computed]** Four candidate scores were tested on the actual signed loop, all 52 signed odd contexts, both positive traces, the $4mn$ crossing family, and the `101`-prefix family. $I$ counts binary-before-ternary pairs. $H$ adds to $I$ the adjacent-carry disagreement length for each ternary digit's preceding binary run and $v_2(\operatorname{value}(w)+1)$. The comparison trit is $j-1$ for $j>0$, and 1 for $j=0$. The return lookahead score adds to $H$ the number of changed output bits on the next odd update after binary normalization and removal of trailing even steps, taking zero on reaching one. The non-reset machine stores the decoded prefix modulo seven, from state one and score zero. Each digit adds the entering state and digit to the score, doubling the previous score on binary digits. [Executable controls](../../scripts/wave5_5c.py)

| Candidate | Seven signed odd score changes | Increasing contexts out of 52 | Positive increases at the 45 tested redexes | Grid drop at $m=n=4$ / increasing local steps | `101` endpoint minus start, $j=4$ |
|---|---|---:|---:|---:|---:|
| $I$ | 3, 3, 4, 4, 4, 4, 5 | 48 | 7 | 256 / 0 | 0 |
| $H$ | 4, 4, 7, 3, 5, 6, 7 | 42 | 10 | 258 / 5 | −8 |
| Return lookahead | 4, 6, 4, 4, 6, 4, 8 | 42 | 10 | 258 / 5 | −7 |
| Mod-seven machine | −12, −20, −28, −49, −33, −35, −74 | 0 | 29 | −4,772,779 / 201 | 601,869 |

**[Computed]** On the three cyclic signed returns from one post-`L0` word to the next, the lookahead lengths go $2,1,3,2$ and the return score changes by $+1,0,-1$. On the 13 complete positive returns in the 515 trace, the score rises three times, including a rise of two with both carry lengths equal to one. The next carry length alone therefore misses information relevant to this return score. [Return tests](../../scripts/wave5_5c.py)

**[Computed]** Each candidate fails weak orientation on at least one positive rule. For $H$, `fR → R` on the one-letter word raises the score from 0 to 1. Its drop across the full grid hides increasing internal edges. The mod-seven machine distinguishes `t` from `tft`, but already raises the score from 2 to 3 on the positive odd step `tR → 2R`. The increasing signed edges for both $I$ and $H$ cut every cycle in the signed component. The script prints tagwise strict failures and the first weak failure for each tag on words through length four. On the normalized 27 trace the five positive odd updates change 1, 2, 1, 1, 1 emitted bits relative to a signed update. Their actual leading tags are `L2,L0,L2,L1,L0`. The mod-three guard excludes all three signed-loop `L0`s, retains every swap in the crossing grid, and excludes 3, 6, 13, 26 `L0`s from the normalized `101` tests at $j=4,8,16,32$. [Candidate and fragment tests](../../scripts/wave5_5c.py)

## 4. Height from a repeated tile block

**[Lean]** Write $B=2^{27}$, $M=3^{18}$, $r=M/B$, and let $x_i$ be the integer center after $i$ tiles. The admissible word begins with three zeros followed by seven one-runs of lengths one to four, separated by single zeros, with 18 ones in total. After appending two zeros it contains no fifth power of period one through five. Both run-parity classes are allowed at every position. For $J$ tiles there are $J$ eligible sources and $J+1$ sharp windows, including the terminal center. The real width at $J$ is $(h-l)r^{-J}$, where $[l,h]=[4147566280,14836183480]/253202761$. The terminal center becomes an eligible source only when testing the next tile. [Lean survivor predicate](../../Collatz/Wave5/CarryRewritingAndHeight.lean) · [Wave 2D alphabet](../../scripts/wave2_2d.py) · [Wave 4C windows](../../Collatz/Wave4/RewritingAndTiles.lean)

**[Lean]** The binary divisibility, the mod-243 condition, and the real windows give $Bx_{i+1}=Mx_i+c_i$. On actual shortcut itineraries the same equality follows directly from the weight-18 affine numerator. A positive start makes the centers strictly increasing. Suppose two length-$k$ blocks at positions $a<b$ have identical offsets, with $b+k\le J$. There is a **single positive integer** $q$ such that at every cut $0\le t\le k$,
$$
 x_{b+t}-x_{a+t}=q M^t B^{k-t}.
$$
To see this, compose the affine numerator over the common block. Subtracting cancels the translation, and coprimality of $B,M$ gives $B^k\mid x_b-x_a$. Each further shared tile multiplies the separation by $M/B$. The common real shadow also gives $B^b x_b\le M^b(x_0+59)$. Since $x_a>0$, the initial height satisfies
$$
 x_0+59 > B^k/r^b.
$$
In particular the ternary and dyadic factors describe the same difference at different cuts. Multiplying a second independent $M^k$ into the entrance-height estimate would count the same constraint twice. [Mixed spacing and repeated-block height](../../Collatz/Wave5/CarryRewritingAndHeight.lean)

**[Lean]** Among the length-$k$ factors starting at $0,\ldots,p$, assume at most $p$ distinct factors occur, where $p+k\le J$. The pigeonhole principle gives a collision early enough to imply $B^{p+k}<M^p(x_0+59)$. Two specializations give explicit rates.

- At depth $2k+1$, at most $k+1$ distinct factors in the first $k+2$ positions imply $2^{25k}<3(x_0+59)$. This applies uniformly to a fixed tile subshift with factor complexity at most $k+1$, including any fixed two-tile Sturmian coding.
- For a fixed Thue–Morse coding by two tile offsets, write $m=2^d$. The middle quarters of its length-$4m$ substitution prefix coincide at positions $m,2m$. The kernel proves $2^{23m}<x_0+59$ at that finite depth. Allowing a free choice of a different tile at every occurrence of a letter changes the hypothesis.

**[Scope]** The first inequality quantifies finite dictionaries at one scale. The second instantiates an explicit aperiodic coding without an assumption about the global factor dictionary. [Factor-count and substitution proofs](../../Collatz/Wave5/CarryRewritingAndHeight.lean) · [Earlier shortcut-bit dictionary and delayed-square bounds](../../Collatz/Wave2/EscapeObstruction.lean)

**[Scope / open]** With arbitrary choices among 2,089 tiles, an early repeated long factor is not ensured. The bound can be small when $b/k\ge \log_r B\approx17.65$. Every finite parity word has a dyadic lift, and the complete terminal interval survives the preceding windows along a legal lift. The spacing $B^J$ between representatives gives no comparable lower bound on the *least* representative. The effective two-log theorem controls homogeneous powers. At these tile weights $J\log M-J\log B$ is already explicitly positive. The unknown arithmetic quantity is the inhomogeneous accumulated offset modulo $B^J$. [Finite lifts and synchronization](../../Collatz/Wave3/AperiodicEscape.lean) · [Two-log lower bound](../../Collatz/Theory/EffectiveIrrationality.lean)

## 5. The seven-tile minimum

**[Computed]** Exhausting all 4,096 pages for $0<n<2^{115}$ found **591,054** six-tile starts, **13** seven-tile starts, and **zero** eight-tile starts. The four-worker scan took 679.81 seconds. Its minimum is the 112-bit integer **3024181670282637796159146197779288**. Since the search covered every smaller positive integer, the minimum is global, including among starts below $2^{128}$. A separate search of 32 pages below $2^{120}$ found two seven-tile starts, including 897101739057018578658165534084842296. That partial scan supplies another existence test. [Exact search and replay](../../scripts/wave5_5c.py)

**[Lean]** `seven_tile_witness` checks the minimum's membership in the requested height interval, all seven parity words against the alphabet grammar, each source's binary condition, each successor's five trits, and one real parameter shared by all eight sharp windows. The parameter is the lower endpoint of the last window. At shortcut time 189 the orbit reaches **5049132771045877129825439700488770565**. Its residue modulo $B$ is 61297669, which is 5 modulo 16. `seven_seed_fails_eighth` checks the failure on the actual next parity word. Minimality and the other population counts use the Python join. [Kernel witness](../../Collatz/Wave5/CarryRewritingAndHeight.lean)

**[Computed]** The following replay reads the first shortcut decision in the least significant bit of each mask.

| Tile | Source modulo $B$ | Affine offset | Chronological parity mask |
|---:|---:|---:|---:|
| 1 | 65012568 | 9501291496 | `0x7b7bb58` |
| 2 | 116646712 | 4810439944 | `0x6af77b8` |
| 3 | 68543288 | 5469863176 | `0x7b577b8` |
| 4 | 30900056 | 8749570024 | `0x7bd6f58` |
| 5 | 11687896 | 7331355496 | `0x776eed8` |
| 6 | 129094872 | 5994968680 | `0x7abbbd8` |
| 7 | 7563224 | 6658329448 | `0x6ddded8` |

**[Search derivation]** For six offsets in chronological order, form the six residues
$$
 U_i=-c_i B^i M^{-i-1}\pmod{B^6},\qquad 0\le i<6.
$$
The start is their sum modulo $B^6$ by the affine block identity. Each six-tile word has one representative below $B^6$, so a strict cutoff below that period can be tested on this representative. Split the six terms into a left triple and a negated right triple. Discard 106 low bits of each individual unsigned residue. Each triple's estimated 56-bit key omits a carry of at most two. A circular window from $-3$ through $\lceil H/2^{106}\rceil+3$ around the right key includes every possible match below $H$. Each right triple belongs to exactly one page. Duplicating the sorted pair keys handles wraparound at the page boundary. [Join implementation](../../scripts/wave5_5c.py)

**[Search derivation]** Recompute candidates with arbitrary-precision integers. Let $F$ be the sum of the six *untruncated* terms, this time computed with inverses modulo $B^7$. The start is $F\bmod B^6$. The affine identity gives
$$
 x_6\equiv -M^6\lfloor F/B^6\rfloor\pmod B.
$$
The seventh tile exists exactly when that residue occurs in the alphabet. The replay also checks each shortcut bit, each exact affine equality, the mod-243 condition, and containment of exact rational windows. Three independent controls construct the start one radix-$B$ digit at a time. Enumerating all $6^7$, $7^7$, and $7^7$ words on the three restricted alphabets reproduced the join's respective six/seven counts of 1/0, 1/1, and 2/1. The third control contains the global minimum. [Search and controls](../../scripts/wave5_5c.py)

## Verification

**[Audit]** Lean and Mathlib are pinned to v4.36.0. The full file check covers all 41 public theorems with zero warnings. Each theorem has its own EOF axiom inspection. Their combined dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The frozen statement's SHA-256 is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. The exhaustive search has a separate computational trust boundary. The proof of witness membership is independent of the join and uses kernel reduction. [Lean module](../../Collatz/Wave5/CarryRewritingAndHeight.lean) · [Python experiments](../../scripts/wave5_5c.py)

```sh
lake env lean Collatz/Wave5/CarryRewritingAndHeight.lean
python3 -B scripts/wave5_5c.py rewriting
python3 -B scripts/wave5_5c.py replay
py=python3
"$py" -B scripts/wave5_5c.py audit
"$py" -B scripts/wave5_5c.py tiles --bits 115 --first-page 0 --pages 4096 --jobs 4
```

## Wave 6 priorities

1. **[Open · rewriting]** Synthesize a rank on unit-residue `L0` returns. Retain the incoming trit, the remaining binary payload and the carry cutoff. Require the candidate to separate both pairs `t,tft` and seven/nine leading `f`s. Test its signed rises on the full 17-component and its local orientation on every edge of the crossing grids before searching larger dimensions.
2. **[Open · height]** Bound the least representative of the inhomogeneous offset sum for prefixes with high factor complexity. Use the exact mixed spacing to discard repeated blocks, then test a multiscale modular join on the remaining prefixes. A lower bound that holds for one early repetition leaves the repetition-poor prefixes as the main unresolved case.
3. **[Open · computation]** Extend the certified grammar replay to a checkable exhaustion certificate for the lower interval, and search above $2^{115}$ for the first eight-tile start. The 13 depth-seven starts below that cutoff all fail tile eight.
