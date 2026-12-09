# Wave 5D · Fourier separation, rewrite barriers, and the disproof hunt

**The frozen conjecture remains open.** The strongest rewrite obstruction came from the positive map itself. A trace from 27 to 890 uses all eleven rules and returns to a binary word with the original word as its most-significant prefix. This excludes every Wave 3 reset-color interpretation for **every** single-rule relative target, in all dimensions. On the arithmetic side, a 128-bit integer survives seven linked tiles. A different, nonintegral rational cycle passes 128-circuit synchronized comparisons with 128 ternary digits and relative error at most \(2^{-128}\). The denominator searches found no positive integer countercycle. [Lean proofs](../../Collatz/Wave5/Wave5RedTeam.lean) · [Exact searches](../../scripts/wave5_5d.py)

The target quantifies over every positive natural starting value and asks for a finite **raw** iterate equal to 1. A countercycle must avoid 1 at every phase. A divergent orbit must leave every finite set, which would also preclude a visit to 1. The circuit, parity-word, and moment calculations use the shortcut clock, which combines an odd raw step with its forced division by two. [Frozen statement](../../Collatz/Statement.lean) · [Shortcut equivalence](../../Collatz/Wave1/AdelicSpectral.lean)

## 1. What Fourier decay can distinguish

**Lean-checked.** Write \(\mu_k=\mathrm{syrLaw}(k)\) and let \(\mu_{k,d}\) be the pushforward under multiplication by the integer \(d\) modulo \(3^k\). The identification with the offset law is part of the proof. Starting at zero, the same geometric waits in the update \(x\mapsto 2^{-a}(3x+d)\) give the original random variable multiplied by \(d\). The finite characteristic functions satisfy, at every frequency,
\[
\widehat\mu_{k,d}(\xi)=\widehat\mu_k(d\xi),\qquad
\widehat\mu_{k,-1}(\xi)=\overline{\widehat\mu_k(\xi)}.
\]
The reflected law has identical absolute value **at the same frequency**. For \((d,3)=1\), multiplication by \(d\) is a permutation and preserves primitive frequencies. Any uniform primitive-frequency bound transfers in both directions with the same constants, including \(C_A k^{-A}\). The covariance itself includes nonunits and level zero. Tao's decay concerns \(k\ge1\) and \(3\nmid\xi\). The general modular geometric-wait identity also makes sense for even offsets, whereas the integer odd-to-odd controls tested here have odd offsets. [Tao, Proposition 1.17](https://arxiv.org/html/1909.03562v7#S1.Thmtheorem17.1) · [Fourier definitions and geometric law](../../Collatz/Theory/FourierAndRenewal.lean)

**Exact countercheck.** Pointwise equality at all frequencies implies equal circular autocorrelations at lag one, by Fourier inversion. The following rational computations therefore disprove that equality for every listed positive offset. The \(d=5\) case and the autocorrelation implication are also kernel-checked. The sign control has the original autocorrelation at both levels.

| Modulus | Original lag-one autocorrelation | Offset | Offset autocorrelation |
|---:|---:|---|---:|
| 9 | 8/147 | 5, 13 | 40/441 |
| 9 | 8/147 | 7, 29 | 34/441 |
| 27 | 5756452/363592341 | 991 | 51543868/2545146387 |

**The precise logical separation.** Fix any predicate \(P\) of the *entire pointwise Fourier magnitude profile*. Given \(P\) for the ordinary law and the signed predecessor-count theorem, `no_sign_uniform_transfer` disproves a transfer uniform over the two signs from \(P\) and positive lower predecessor densities at every positive target prime to three to universal hitting of 1. Lean identifies the positive member with the frozen conjecture. On the negative member the 5-cycle avoids 1, and the basins of 1 and 5 are disjoint, as are those of 1 and 17. Positive lower density for the 5-basin forces the upper density of the root basin strictly below one and blocks a vanishing certified survivor product. Any successful transfer for the positive map needs a premise or argument that distinguishes the signs. This quantifier over uniform transfers gives no independence result for the fixed proposition in Lean. [Wave 4B survivor theorem](../../Collatz/Wave4/DensityAndRenewal.lean) · [Signed control cycles](../../Collatz/Wave3/Wave3RedTeam.lean)

**External mathematical inputs.** Tao supplies the superpolynomial bound. El Jaouhari supplies the signed predecessor theorem for **all** positive targets prime to three, including 1, 5 and 17. The local file proves the bridge from eventual counts on \([0,X)\) to the repository's lower natural density on \([1,X]\). It retains the count as an explicit hypothesis. The signed proof uses a separate Lean project pinned to 4.30.0-rc2. Mazur's ordinary-map theorem supplies the positive root-basin density used in the next observation. Neither external development was imported or replayed by this file. [Signed theorem and attribution](https://zenodo.org/records/23025918) · [Signed declaration](https://github.com/neljaouh/ConjectureA/blob/main/ThreeXMinusOne/PositiveDensity.lean) · [Count convention](https://github.com/neljaouh/ConjectureA/blob/main/ThreeXMinusOne/Count.lean) · [Ordinary predecessor theorem](https://proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/)

For every odd \(d>1\), the cycle through \(d,4d,2d\) avoids 1. Multiplying every ordinary root-basin start by \(d\) gives a subset of its offset-cycle basin that never visits 1. Lean proves this subset construction yields positive lower density for the difference of the two basins given positive lower density for the ordinary root. This handles 5, 7, 13, 29 and 991 uniformly. Density of a specified *coprime-to-\(d\)* primitive cycle basin is a stronger claim. For example the orbit of 1 for offset 7 visits 5, which is why the theorem takes a set difference. [Scaling identity and offset controls](../../Collatz/Wave4/Wave4RedTeam.lean)

## 2. A positive 130-step obstruction for all eleven rewrite targets

**Lean-checked.** The binary-normalized trace uses 22 shortcut steps from 27 through 41, 62, 31, 47, 71, 107, 161, 242, 121, 182, 91, 137, 206, 103, 155, 233, 350, 175, 263, 395, 593 to 890. With the implicit leading one, the stored numerals printed most-significant-first are `tftt` and `tfttttftf`. The second appends five low digits to the first. Lean checks every source and target of the 130 local commands and the occurrence of every tag. Thus every weakly decreasing partially ordered score satisfying \(M(27)\le M(890)\) ties at least one actual instance of **each** tag. Here \(M(n)\) denotes the score of the binary spelling used in the trace.

A reset-color update has score \(K_d s+c_{q,d}\), with \(K_d\ge1\) and \(c_{q,d}\ge0\). Each of the five binary extensions can only increase its score. This proves `no_reset_color_relative_rule` for all eleven tags, including `t2 → 2t`, `L0 → Lt`, and the repository's `f1 → 0t`. The right side `1f` belongs to `f2`. The same trace tests any nonlinear or stateful score with that endpoint inequality. A successful relative rank in a partial order must strictly drop between the two displayed binary spellings. The ten-rule deletion certificates remain consistent with this full-system obstruction. [Rule constructors](../../Collatz/Wave2/AdaptiveDescent.lean) · [Deletion certificates](../../Collatz/Wave4/RewritingAndTiles.lean)

**Bounded lookahead, with arbitrary nonlinear readout.** For any \(k\), `localView` records the multiset of pairs (previous at most \(k\) digits, current digit) in stored order and the terminal history. This determines all contiguous factor counts through width \(k+1\), including both boundary contexts. At every width there is a single legal `t2` step with identical views. Padding the four-by-four crossing by \(k\) copies of its ternary block on both sides makes the two endpoint views identical as well. Each crossing block followed by its collar returns to the same history. Exchanging the order of two such blocks preserves every count. The 16 swaps include `f1,f2,t0,t1`. Under weak orientation, an arbitrary function of the view must tie an occurrence of each. This eliminates signed quadratic polynomials, higher-degree polynomials and arbitrary functions of these bounded-width counts as full strict scores. Ordered state transitions and scattered-pair features can retain information outside the view.

**Scalar quadratics are also eliminated in Lean.** Give each digit the natural-coefficient update \(x\mapsto A_dx^2+B_dx+C_d\). If both binary digit maps have a nonconstant term, each is inflationary on the naturals and the prefix-return obstruction applies. If either is constant, that outer digit erases strictness on an instance of every conversion. Thus all nine single-conversion targets fail in this template, including the three requested alternatives.

**Other quadratic candidates.** The unpadded repeated crossing forces a drop of at least \(4mn\) on words of length \(4(m+n)\) whenever a natural-valued score is weak on conversions and strict on `f2`. Quadratic growth can meet that magnitude requirement. For an integer score strictly orienting all eleven rules, the signed 45-step loop forces
\[
45\le\sum_{c\in\mathrm{loop17}} [M(\mathrm{target}_{-}(c))-M(\mathrm{target}_{+}(c))].
\]
Only the seven odd-boundary outputs can contribute. These are three independent tests of a quadratic matrix candidate: the 27-to-890 endpoint order, the crossing margin, and the signed-output sum. A general degree lower bound for unrestricted matrix interpretations, or a universal lookahead lower bound for arbitrary state machines, remains open. [Crossing family](../../Collatz/Wave4/Wave4RedTeam.lean) · [Signed loop](../../Collatz/Wave4/RewritingAndTiles.lean)

## 3. Where the elementary first-fall estimate loses its conclusion

Let \(H(x)=\log_2(x+1)\), \(\delta=\log_2 3\), and write \((k_i,\ell_i)\) for maximal consecutive odd and even runs of the shortcut map. At an intermediate valley \(y\ge5\), the two-circuit upper bound is \(H(z)<\delta^2H(x)-\delta\ell_1\). Indeed \(y<(x+1)^\delta/2^{\ell_1}\) and \(z+1\le((y+1)^\delta+1)/2<y^\delta\). For the last inequality, divide by \(y^\delta\) and use \(1<\delta<2\), \((1+1/y)^2+1/y<2\). Each subsequent circuit has \(H(\mathrm{next})<\delta H(\mathrm{current})\). For \(r=2,3\), this comparison certifies exponent \(\alpha\) at exactly the threshold
\[
\ell_1/H(x)\ \ge\ \delta-\alpha/\delta^{r-1}.
\]
“At exactly” describes the algebraic upper bound as a function of the available data. Actual trajectories can satisfy much stronger inequalities. For two circuits and target \(\delta^2\), the breakpoint is zero. [Height identities](../../Collatz/Wave4/CycleArcStability.lean)

**Exact integer witnesses.** For \(256\le H(x)<256+1/1024\), the adjacent integers below straddle the breakpoint. Each row uses the shape \((224-\ell_1,\ell_1),(5,1)^{r-1}\). The script constructs the least representative \(x\ge 2^{256}\) of the corresponding odd-terminal dyadic cylinder and independently replays the maximal runs. The construction and shape specify each integer uniquely.

| Circuits | Target | First fall, fails / passes the certificate | Actual endpoint exponent in the two cases |
|---:|---:|---:|---|
| 2 | 9/4 | 42 / 43 | [1.259,1.260), [1.253,1.254) |
| 3 | \(\delta^2\) | 149 / 150 | [0.604,0.605), [0.598,0.599) |
| 3 | 9/4 | 176 / 177 | [0.437,0.438), [0.431,0.432) |

For example the two-circuit witness with \(\ell_1=42\) starts at **115792091544215187388634302854884980536926359558239021817808436344092390064127**. All interval decisions use rational log enclosures or integer exponentiation. Combining only the first-fall comparison and Wave 4D's small-fall application of Bennett–Filaseta–Trifonov leaves
\[
7\le\ell_1< (\delta-(9/4)/\delta)H(x)\simeq 0.16537056 H(x).
\]
Unbounded falls occur inside this window even at first cofactor one: \(x=2^{2^t}-1\) gives \(\ell_1=v_2(3^{2^t}-1)=t+2\) by repeated difference of squares. The script checks \(t=6,10,14\). This identifies the gap between these two estimates. No example establishes that Diophantine methods are necessary or that the true \(9/4\) bound fails. [Wave 4D small-fall inputs](../wave4/4d-redteam.md)

### A synchronized rational ghost at every rotation

**Exact compressed construction and paper bound.** Choose the upper convergent \(S_0/K_0\) printed by `circuits`. The program uses rational intervals for both logarithms to check \(0<\tau=20(S_0\log2-K_0\log3)\) and a lower bound \(1/[3(\exp\tau-1)]>2^{773}\). Write \(A=2K_0-S_0, B=S_0-K_0\). Take 20 copies of the gap word \((1,2)^A2^{B-A}\) and exchange its first two gaps. The determinant and the original numerator vanish modulo five. The swap changes the numerator by \(2\cdot3^{20K_0-2}\), so the reduced denominator is divisible by five. Each rotated odd numerator contains a \(3^{20K_0-1}\) summand, giving the certified minimum. The compressed word includes only unit falls, rises at most three, and just one rise of length three.

Fix an arc of 128 circuits at any rotation. Its binary shape, including the terminal odd bit, prescribes one residue modulo at most \(2^{386}\). Its arriving ghost residue modulo \(3^{128}\) is determined by the previous 128 odd gaps. The binary and ternary congruences have joint period \(P\le2^{386}3^{128}\), of bit length 589. Choose the closest representative **below** the ghost's starting valley \(g_0\). Then \(0\le g_0-x_0<P<2^{-128}g_0\). Every common affine step has positive slope and nonnegative intercept, so along this *one integer trajectory*
\[
 (1-2^{-128})g_j\le x_j\le g_j \qquad(0\le j\le128).
\]
Lean checks this propagation in `synchronous_relative_caps`. The congruence propagates to every endpoint since two is invertible modulo \(3^{128}\). All overlapping subwindows of the chosen arc therefore have simultaneous integer witnesses from the same trajectory. As a second check, Python replayed all 638 distinct past/arc patterns from the constant and alternating sections and their junctions. Its explicit representatives occupy 647–723 bits across the nodes; the much closer relative representatives above follow from the CRT period bound.

A new outer rotation may select a new integer. Requiring one integer to shadow the entire periodic parity word indefinitely is stronger. Requiring the exact global minimum as a lower bound and the exact current valley as an upper bound rejects this ghost immediately at its minimizing rotation: the interval then contains only a noninteger. These distinctions specify which synchronized test the witness defeats.

## 4. Exact searches for an integer counterexample

### Minimum denominators

For each \(50\le k\le62\), take the least \(S\) such that \(D=2^S-3^k>0\). A positive rational return has reduced odd denominator \(d\mid D\). At a least phase \(p/d\), the product over odd steps gives \(2^S p^k\le(3p+d)^k\). Factor \(D\), certify the large prime factors by Lucas's criterion, enumerate its divisors in order, and exhaust all possible least numerators at each excluded divisor. At the first attained denominator, an exactly replayed cycle suffices for the upper bound. The primitive column requires least shortcut period exactly \(S\). Repetition changes the answer in four rows.

| \(k\) | \(S\) | Minimum \(d\), repetitions allowed | Minimum \(d\), primitive |
|---:|---:|---:|---:|
| 50 | 80 | 13 | 251 |
| 51 | 81 | 5 | 355 |
| 52 | 83 | 8423 | 8423 |
| 53 | 85 | 963226723 | 963226723 |
| 54 | 86 | 1333 | 1333 |
| 55 | 88 | 13 | 194207 |
| 56 | 89 | 95622386615329600236050591 | same |
| 57 | 91 | 1699 | 1699 |
| 58 | 92 | 3787 | 3787 |
| 59 | 94 | 50579 | 50579 |
| 60 | 96 | 13 | 3493 |
| 61 | 97 | 31282850202880064644204601069 | same |
| 62 | 99 | 3787790879 | 3787790879 |

**Computational scope.** All thirteen minima cover every parity word at the indicated pair. For \(k=53,62\) only attainment is claimed at the winning divisor. For \(k=56,61\), \(D\) is prime and the exhaustive \(d=1\) tests are empty, so every word has denominator \(D\). Coprimality of \(S,k\) gives \(\binom Sk/S\) distinct primitive cycles in these two cases. A separate direct enumeration of all parity words for the small pairs \(2\le k\le9\) agreed with the bounded numerator search.

### Clustered search at the large convergent

At \((k,S)=(190537,301994)\), start with the lower mechanical word and replace 21 disjoint 48-step windows. Inside each window put all its odd inputs in one run and choose its offset from \(\{0,4,8,12\}\). Every member has a run of at least 29 odd inputs. Equal length and weight make the 21 changes to the affine numerator additive. The meet-in-the-middle tables have \(4^{10}\) and \(4^{11}\) entries and preserve colliding indices.

| Test | Marked words remaining |
|---|---:|
| All choices | 4,398,046,511,104 |
| Numerator divisible by 15,661 | 280,842,590 |
| Also divisible by 714,517 | 391 |
| Numerator divisible by the full determinant | 0 |

Every finalist had full gcd 11,190,050,737 and a reduced denominator of 301,937 bits. The program rebuilt a finalist from its choices and replayed its entire parity word. This eliminates the specified family at denominator one. Other patterns at this pair remain candidates.

### All-time moments and extreme tilts

**Exact finite-height result, uniform in time.** Let \(o_m(n)\) count odd inputs in the first \(m\) shortcut steps from \(n\). The sweep forms every prefix mass \(W_m(H)=\sum_{n=1}^H 2^{o_m(n)}\) and compares \(R_m(H)=2^mW_m(H)/(H3^m)\) by cross-multiplication.

| Heights | Maximizing \((m,H)\) | Exact \(W_m(H)\) | Maximum \(R_m(H)\), rounded |
|---|---:|---:|---:|
| \(1\le H\le 2{,}097{,}152\) | (45, 83) | 42,060,480,512 | 6.035169612337781 |
| \(524{,}288<H\le2{,}097{,}152\) | (37, 873609) | 2,893,140,511,232 | 1.010824691595335 |

The first maximum equals \(1479871596569275068841984/245207954643719196987369\). Every tested start belongs to \(\{1,2\}\) by time 348. At times 348 and later, every two steps multiply each scaled weight by \(8/9\). Checking time 349 covers the other phase, hence every later time at every tested height. The largest individual tilt in the full prefix occurs at seed 1,126,015, time 186, with 127 odd inputs, giving \(2^{313}/3^{186}\approx300493.6265\).

All 262 seeds in six further neighborhoods reached 1 by time 4,806. The centers \(2^{256}-1\) and \(2^{512}-1\) maximize their respective 65-seed neighborhoods at times 256 and 512. The largest tilt over the six neighborhoods instead came from the least positive seed in the parity cylinder with alternating odd/even run lengths \((192,1,64,5,192,1,80)\). Its maximum was **after** the prescribed 535 steps, at time 550 with 539 odd inputs, giving base-two log tilt 217.270625. This positive seed reached 1. A finite burst, including one with an 839-bit visited state in the tested neighborhood, supplies no divergent orbit.

### A seven-tile positive integer

**Lean-checked replay.** The seed **278598949942534787244281217916627928376** is between \(2^{104}\) and \(2^{128}\). Its seven successive source residues modulo \(2^{27}\) are
\[
4539704,\ 47760328,\ 118375736,\ 10299960,\ 131089208,\ 81948536,\ 92868984.
\]
Lean checks the original 189 shortcut parities against seven words satisfying the Wave 2D alphabet predicate, including its boundary-padded fifth-power exclusions. The endpoint is **465145034756577541771949628917009834704661**. Its low three bits already preclude tile eight. Lean also checks that the seed reaches 1 at raw step 1,255. Python independently checks every parity step, the mod-243 conditions, and a single rational real-window parameter at all eight endpoints. [Alphabet construction](../../scripts/wave2_2d.py) · [Window nesting and aligned word count](../../Collatz/Wave4/RewritingAndTiles.lean)

**Search scope.** With \(B=2^{27}, M=3^{18}\), adding \(tB^4\) to a four-tile source adds \(tM^4\) to its endpoint. A sorted index of the \(2089^2\) two-tile suffixes finds the eligible lifts \(0\le t<2^{20}\), followed by a seventh-tile check. On 128 distinct initial tile pairs the search covered **558,581,888** four-tile prefixes below the height cutoff, with **141,496** six-tile and **2** seven-tile seeds. The displayed seed was the smaller of the two. A second enumeration scanned all \(2^{20}\) lifts of its own four-tile residue, recovering 19, 1 and 1 survivors at depths five, six and seven. Global minimality remains open.

The first legal seventh lift of the known *least six-tile seed* uses lift digit **37,978**, the minimum over all 2,089 options. Its seed is **222019636730212124110158204100258543105993450233600984** and it too fails tile eight. Exact raw replay finds its first visit to 1 at step 1,700. Across a full source period the exact depth-seven density is \(2089^7/2^{189}\), by the parity-word bijection. This density and the partial height-bounded search count different populations. [Wave 4C six-tile benchmark](../wave4/4c-rewriting-and-tiles.md)

## Verification and reproduction

The only Lean verification command was `lake env lean Collatz/Wave5/Wave5RedTeam.lean`. Lean 4.36.0 with the pinned Mathlib 4.36.0 accepted the file with zero warnings. All 24 public theorems have EOF dependency prints. Their combined axiom set is \(\{\texttt{propext},\texttt{Classical.choice},\texttt{Quot.sound}\}\). The frozen statement matches the positive hitting formulation by `plus_member_iff_conjecture`. The formal claims above have audit outcome `LEAN_CHECKED_EXACT_STATEMENT` at their stated hypotheses. The minimum searches, large join counts, all-time sweep and compressed ghost enumeration are exact Python computations. The analytic inputs come from the cited sources. The relative CRT shadow bound combines the compressed computation with the argument in §3.

Run each mode from the repository root. The six standard modes use the Python standard library. The optional indexed tile search uses NumPy and Numba, already installed in the indicated interpreter. The ordinary `tiles` mode independently replays the witness and exhausts its four-tile cylinder.

```sh
python3 -B scripts/wave5_5d.py spectral
python3 -B scripts/wave5_5d.py circuits
python3 -B scripts/wave5_5d.py cycles
python3 -B scripts/wave5_5d.py moments
python3 -B scripts/wave5_5d.py tilts
python3 -B scripts/wave5_5d.py tiles
python3 -B scripts/wave5_5d.py tile_join_search
```

## Wave 6 Elimination Filter

| Proposed mechanism | Eliminate when | Evidence needed to survive |
|---|---|---|
| Fourier decay → root hitting | It applies unchanged to the signed map | Exhibit the positive-map input and the step where it excludes the signed 5-basin. |
| Relative rewrite rank | Its score weakly increases from the binary spelling of 27 to that of 890 | Give the strict endpoint drop and check every occurrence of the marked rule. |
| Quadratic or local score | Its only data are bounded-width factor counts and terminal history, or it fails a crossing or signed margin | Show which ordered state distinguishes the exhibited words and verify the required numerical margins. |
| Uniform two-circuit \(9/4\) bound | It uses just bounded first falls and the large-fall envelope | Close the remaining \(\ell_1/H(x)\) window with a quantified cofactor or equivalent estimate. |
| Finite synchronized ghost test | The 128-circuit CRT shadow meets all of its endpoint tests | Specify a global integer, a height-dependent width, or another compatibility requirement that the constructed shadow violates. |
| Integral cycle | A promising word only passes small CRT factors | Exhibit \(D\mid N\), verify the full positive orbit, and show every phase avoids 1. |
| Escape or linked tiles | The witness ends at tile eight or merely attains a large finite tilt | Fix one positive seed and prove that all future iterates avoid 1. |
