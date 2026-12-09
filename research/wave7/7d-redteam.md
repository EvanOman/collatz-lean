# Wave 7D · Density controls, scalar circuit limits, and the escape hunt

**The two density properties and exact finite-level mixing coexist with a nonroot cycle.** On the ordinary Collatz map, the strongest numerical escape witness found here survives 79 linked tiles below $2^{2047}$. It first crosses below $2^{71}$ at ordinary step 20,189 and reaches one at step 20,601. The all-time moment record remains at $(m,H)=(45,83)$ through $H=2^{24}$. The frozen conjecture remains open. Its negation requires one positive ordinary start avoiding one at every time. [Frozen statement](../../Collatz/Statement.lean) · [Lean barriers](../../Collatz/Wave7/Wave7RedTeam.lean) · [Exact replays](../../scripts/wave7_7d.py)

## 1. Almost boundedness and every positive predecessor density

Define $T(n)=(n+7(n\bmod2))/2$ on positive integers. The cycle $3\to5\to6\to3$ avoids one. The following four statements about **this same map** are kernel-checked in `toy_separation`, `toy_basin_lower`, and `ternary_mixing`. [Formalization](../../Collatz/Wave7/Wave7RedTeam.lean)

| Control | Verified statement | Reason |
|---|---|---|
| Full Tao quantifier | For every real-valued $f(n)\to+\infty$, starts eventually visiting a value $\le f(n)$ have logarithmic density one. | $T$ preserves positivity and strictly decreases above seven. The exceptional set is finite for each $f$. |
| Predecessor basins | Every positive $a$, including multiples of three, has predecessor lower natural density at least $1/(16a)$. | For $0\le w<2^k$, the distinct positive starts $2^k(8a)-7w$ all visit $8a$, then $a$. Interpolation between consecutive dyadic cutoffs gives the stated constant. |
| Parity | For every $a,b,k$, starts $a+3^b j$, $0\le j<2^k$, realize every chronological $k$-bit parity word exactly once. | The integer word $w$ with the earliest bit least significant satisfies $2^k T^k(n)=n+7w$. Multiplication by seven is invertible modulo $2^k$. |
| Ternary mixing | From that same uniformly sampled block in any starting class, each endpoint class modulo $Q=3^b$ occurs $\lfloor2^k/Q\rfloor$ or $\lceil2^k/Q\rceil$ times. Its mass tends to $1/Q$ for each fixed conductor. | For endpoint $y$, the word lies in the unique class $7w+a\equiv2^ky\pmod Q$. Counting that class in $[0,2^k)$ gives the exact remainder term and error at most $2^{-k}$ per atom. |

The archived signed theorem gives a second control. Gonçalves–Greenfeld–Madrid Theorem 1.3 applies with $(p,q,r(1))=(2,3,-1)$ and with positive odd offsets. The shortcut formulation retains the raw minima here since the skipped odd-step intermediates exceed their sources. Their definition requires a positive-domain map, a restriction relevant to arbitrary negative offsets. El Jaouhari states the signed predecessor count for every positive target coprime to three. In `minus_conditional` these are named external hypotheses. The positive raw orbit $5\to14\to7\to20\to10\to5$ itself is an unconditional control. The toy needs neither external hypothesis. `no_uniform_density_transfer` refutes the map-uniform implication and identifies its ordinary-map conclusion with the frozen statement. The toy mixing experiment specifies a conditional endpoint law. Wave 6D separately compares the actual Syracuse offset laws under reflection. [GGM, Definition 1.2 and Theorem 1.3](https://arxiv.org/pdf/2111.06170#page=3) · [El Jaouhari’s signed archive](https://zenodo.org/records/23025918) · [Tao’s original quantifier](https://arxiv.org/abs/1909.03562) · [Wave 6D](../wave6/6d-redteam.md)

### Height-matched backward banks

For a finite bank and stopped endpoints let $Y$ be the maximum of **both** heights. The least matched modulus satisfies $Y<3^k\le3Y$ for $Y\ge1$. Each bank member then occupies a distinct residue. If $|B|\le A Y^\alpha$ with $0\le\alpha<1$, Lean proves
$$
\frac{|B|}{3^k}\le A(3^k)^{\alpha-1}\longrightarrow0.
$$
At $\alpha=0.84$ the upper envelope is $A3^{-0.16k}$, a factor of $3^{-0.16}$ per extra ternary digit. If $|B|\asymp Y^{0.84}$ and the modulus is minimal, coverage is $\Theta(Y^{-0.16})$. Height matching alone permits constant coverage. The $3^k$ odd integers $2i+1$, $0\le i<3^k$, lie below $3^{k+1}$ and occupy exactly one third of its residues. Krasikov–Lagarias give a **lower** exponent for full predecessor counts. It cannot supply a sublinear cardinality upper bound for these banks. [Coverage theorems](../../Collatz/Wave7/Wave7RedTeam.lean) · [Krasikov–Lagarias](https://websites.umich.edu/lagarias/doc/krasikov.pdf) · [Wave 7B meeting theorem and protocol](7b-tao-full-theorem13.md)

These are independent invocations of 7B's census for both adversarial offsets. The bank consists of odd starts whose raw path to 1 stays in $[1,X]$ and uses at most $2\lceil\log_2X\rceil$ steps. After four warm-up odd steps, survivors stop at the first bank hit in the next six or at the sixth endpoint. Start multiplicity is preserved. All matched alias counts were zero. The last column shows why residue coverage alone cannot estimate meeting probability for a stopped orbit. [Census code](../../scripts/wave7_7d.py)

| $X$ | $d$ | $Y$ | $k$ | Exact coverage $\#B/3^k$ | Aliases at 729 | Exact hits / survivors |
|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | −1 | 472,393 | 12 | 120 / 531,441 | 1,526 | 902 / 8,682 |
| 10,000 | +991 | 589,499 | 13 | 10 / 1,594,323 | 292 | 232 / 9,858 |
| 100,000 | −1 | 5,668,705 | 15 | 506 / 14,348,907 | 44,459 | 7,635 / 92,526 |
| 100,000 | +991 | 5,785,811 | 15 | 56 / 14,348,907 | 9,941 | 1,204 / 99,187 |
| 1,000,000 | −1 | 57,631,825 | 17 | 2,178 / 129,140,163 | 838,031 | 57,002 / 959,882 |
| 1,000,000 | +991 | 57,630,833 | 17 | 215 / 129,140,163 | 234,018 | 7,519 / 996,013 |

**The actual protocol also has vanishing coverage without the $0.84$ assumption.** Here is an unconditional upper bound of $O(X^{-0.01})$ for each signed census as $X\to\infty$. Write $u=\log_2X$. On a first-hit raw path of length $L$ with $o$ odd sources, every odd source is at least three and its next value is at least $5n/2$. Multiplication along the path gives $n5^o\le2^L\le4X^2$ and $n\le2^{L-o}$. The $L-o$ even raw steps count exactly the shortcuts, since each raw odd step is paired with its next even step. These path inequalities and the binomial inequality below are formalized individually. The passage from parity words to the census asymptotic here is a paper proof.

Discard the at most $X^{0.99}$ small starts. For each remaining bank member the first $k=25\lfloor0.99u/25\rfloor$ shortcuts exist and contain at most $11k/25$ odd bits for all sufficiently large $X$. Indeed $o\le(1.01u+2)/\log_2 5$, and $5^{1089}>2^{2525}$ gives strict slack in that comparison. Each $k$-bit word selects one dyadic class. Inductively, adding $2^k$ to a start preserves its first $k$ bits and changes its endpoint by $3^o$, which is odd and flips the next bit. This applies to both signed shortcuts since the offset cancels when the words agree.

For $k=25e$ the number $A_k$ of words of weight at most $11e$ obeys $A_k^{99}\le2^{2450e}$. Weight each word of weight $j$ by $11^j14^{k-j}$. The whole cube has weight $25^k$ and the selected words each have weight at least $(11^{11}14^{14})^e$. The exact scalar check is $25^{2475}<2^{2450}11^{1089}14^{1386}$. Thus the large starts number at most $(X/2^k+1)2^{98k/99}=O(X^{0.99})$. Finally take the largest $n\le X$ with $n\equiv-d\pmod{2048}$. For large $X$, its first raw successor exceeds $X$, and its next ten odd observations $x_j=(3/2)^j(n+d)-d$ all exceed $X$. Each is odd since $2^{11}\mid n+d$. This start survives warm-up and places $x_{10}\gg X$ in the stopped cohort. Hence $Y\gg X$, and division by $3^k>Y$ at the matched conductor gives the claimed limit. The parity word length and the matched conductor are independent indices. Positive density of an unrestricted basin is compatible with this loss in its depth-capped bank. [Raw costs and binomial bound](../../Collatz/Wave7/Wave7RedTeam.lean) · [Integer checks](../../scripts/wave7_7d.py)

## 2. Sensitivity of the circuit ceiling

Take the external floor $F=2^{71}$, $H=\log_2(N+1)$, $\delta=\log_2 3$, and the ordinary circuit counts $m,K,S$. The sensitivity calculation uses $C K^{-\mu}\le\Lambda=S\log 2-K\log 3<m/N$. From $h_0=H$, use $h_j=\delta h_{j-1}$, also taking the minimum with $a h_{j-r}+b$ for $j\ge r$. The budget is $K\le B_m(H)=\sum_{j<m} h_j$. Fixing the block length and intercept matters. A per-circuit base alone gives no numerical cutoff. The following entries are exact **last contiguous scalar exclusions**. In each case the following integer $m$ has an explicit scalar survivor. [Wave 6D calculation](../wave6/6d-redteam.md) · [Bařina’s floor](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Replay](../../scripts/wave7_7d.py)

With $C=1$ every entry is identical for $\mu=48,30,20,18,14.3,10,2.01,2$. In fact the two endpoint checks bracket every real exponent in $[2,48]$. Thus even an effective hypothetical $K^{-2-\varepsilon}$, for $0<\varepsilon\le46$ at that prefactor, leaves the BFT wall at **84/85**. Exponent 14.3 is a sensitivity input here. No Roth-type estimate for the ratio of these logarithms is assumed as mathematics.

| Per-circuit $\beta$, block slope $a=\beta^r$ | Pair $r=2,b=68$ | Triple $r=3,b=68$ | Triple $b=164$ | Triple $b=319$ |
|---|---:|---:|---:|---:|
| 1.581 | 83 | 83 | 83 | 83 |
| 1.567 | 84 | 84 | 84 | 84 |
| 1.50 | 92 | 93 | 92 | 92 |
| 1.30 | 139 | 140 | 139 | 138 |

| Specified height row | Last excluded | First survivor |
|---|---:|---:|
| Wave 6D literal BFT pair, $a=2.4589,b=68$ | 84 | 85 |
| T8 effective pair, $a=2.4704,b=9$ | 84 | 85 |
| Idealized Subspace slope $a=\delta,b=68,r=2$ | 158 | 159 |
| Same idealized slope and intercept, $r=3$ | 233 | 234 |
| Same idealized slope and intercept, $r=6$ | 419 | 420 |

T8's effective exponent 18 has prefactor one for $K\ge2$. Its alternate $10^{-69}K^{-17}$ also gives 84/85 with its effective pair. T8’s PNT row has a noneffective additive constant. Wave 4A's fixed-$r$ limiting block exponent $\delta$ likewise provides no effective intercept at the limiting slope. The supplied $b=68$ illustrates what an effective estimate of that precise shape would buy. Wave 7A's adjacent cofactor, rotated excursion and verified finite-descent arguments add information outside this scalar model. [T8 bounds and prefactors](../theory/t8-chebyshev-and-sharp-pade.md) · [Wave 4A Subspace argument](../wave4/4a-cycle-arc-stability.md) · [Wave 7A](7a-fifty-plus-circuits.md)

**How the endpoints were certified.** From $N\ge2^h$, walk neighboring Farey parents straddling $\delta$ until the first upper mediant has positive gap below $m/2^h$. An admissible point must have positive coefficients on both parents. A nonpositive upper coefficient gives a nonpositive gap for a positive denominator, and a nonpositive lower coefficient gives at least the upper parent's excluded gap. Hence the mediant denominator $K_0$ is minimal. The program bounds natural logarithms by rational atanh series, checks each determinant and sign, and rounds the budget outward. If $B_m(h+1)<K_0$, the next height bin is compulsory. Otherwise bound $N<(m/C)K^\mu$. With $p=\lceil\mu\rceil$ and $c$ the bit length of $1+\lceil m/C\rceil K_0^p$, the shell $2^jK_0\le K<2^{j+1}K_0$ has $H\le c+(j+1)p\le 2^j(c+p)$ for $c\ge p$. The budget grows at most proportionally under dilation of its initial height, because every additive intercept is nonnegative. Thus $B_m(c+p)<K_0$ rules out every shell. These exclusions omit the count constraints and strengthen at every smaller $m$. The adjacent survivor is checked separately against the actual gap, budget and both count constraints.

All adjacent survivors in the tables except $r=6$ use $(N,K,S)=(2^{71}+3,4640282259296926456,7354673373747273033)$. The $r=6$ row uses $(2^{71}+3,397560349370386783,630118245525664765)$. A triple passes necessary scalar tests. Constructing an integral closed orbit needs more information. [Full per-row certificates](../../scripts/wave7_7d.py)

### Every fixed base leaves eventual integer countermodels

For every fixed $F$, $\beta>1$, $C,D,\mu>0$, Lean proves that **every sufficiently large $m$** has integers $N>F$, $m\le K$, $K+m\le S$ satisfying
$$
 C K^{-\mu}\le S\log2-K\log3 < m/N,\qquad K\le DmH(N)\beta^m.
$$
Take $N=F+1$, $K=4m$, $S=\lceil K\log_2 3\rceil+1$. The gap lies in $[\log2,2\log2)$, the polynomial lower bound tends to zero, and $m/N$ eventually exceeds $2\log2$. This construction includes $\beta=1.01,\mu=2.01$. Even a linear budget can leave these witnesses when its coefficient is at least four. An improved growth class alone supplies no cycle exclusion. [Exact signed-gap theorem](../../Collatz/Wave7/Wave7RedTeam.lean)

For the two reduced inequalities there is a sharper explicit onset. Set $q=\lfloor(CN)^{1/\mu}\rfloor+1$, $K=mq$, $S=2K$, $N=F+1$. Every $m\ge1$ with $\beta^m\ge q/(D H(N))$ works. Conversely every reduced witness satisfies $CN<m(DmH(N)\beta^m)^\mu$. These are kernel theorems for arbitrary height function $H$. They expose a false uniform reading of the proposed $m\gg\log_\beta H(F)$ scale. For fixed constants let $F_j=2^{2^j}$ and $m=j^2$. The ratio $m/\log_\beta H(F_j)$ diverges. Yet $N/H(N)^\mu$ is increasing for large $N$, and at $F_j$ it outgrows $D^\mu m^{1+\mu}\beta^{\mu m}/C$. No $N\ge F_j$ passes. For fixed constants the displayed sufficient onset for the reduced model grows on the order of $\log F$, whereas $\log H(F)$ grows on the order of $\log\log F$. [Sufficient and necessary inequalities](../../Collatz/Wave7/Wave7RedTeam.lean)

## 3. Finite rewriting guards and increasing tile keys

For **each** finite set $A$ of covered coefficients, including arbitrary even ones, and **each** finite allowance $h$, Lean constructs an odd $c\equiv3\pmod4$ with $3\nmid c$ such that every $2^a c$ is outside all $2^j b$, $b\in A$. At each of those values it supplies an actual tag-8 firing outside Wave 6C's combined guards. Both spellings tie in every Wave 6C return rank of width $W$ and horizon at most $h+\lfloor\log_2(2^ac)\rfloor$. In particular both miss the strict-on-capture test that defines the Wave 7C adaptive rank. [Ray theorem](../../Collatz/Wave7/Wave7RedTeam.lean) · [Wave 7C rank](7c-nonmonotone-rewriting-and-nine-tiles.md)

Take $c=2^s-1$ with $s=2(h+\max(A\cup\{0\})+1)+3$. After the $a$ halvings, $s$ successive odd shortcuts take $c$ to $3^s-1$. No shortcut can reduce its input below half, which exhausts the adaptive clock before one is seen. The leading ternary conversion has a suffix of binary ones followed in printed order by $a$ zeros. Odd-core divisibility excludes intersections even when the proposed coefficient contains powers of two. For ordinary fixed clocks, one core chosen from $A$ alone suffices for every horizon $h$ at every exponent $a\ge h$. Conversely, `permanent_rank_tie_iff` proves that equality at **one fixed conversion edge** for every horizon and width is equivalent to its value avoiding one forever under the frozen raw iteration. Arbitrary scoring functions need not tie on this conversion. The result concerns the defined truncated return ranks.

For the linked alphabet put $B=2^{27}$, $M=3^{18}$, $P=B^k$. A certificate on increasing keys $K_i=x_i\bmod P$ has $qK_b+d\equiv qK_a\pmod P$, $1\le q\le Q$, $0\le d\le P/2$. The exact least denominator on an increasing prefix is $\lceil P/(2\Delta)\rceil$ for endpoint spread $\Delta>0$. At **one tile per block**, the globally longest certificate-free prefix on the actual 2,089 symbols is exactly the largest number of sorted legal residues in an interval of width $\lfloor(B/2-1)/Q\rfloor$. Every selected sequence has a positive start by dyadic parity lifting. An exhaustive sliding-window count gives the following sharp results. Each maximizing sequence and the immediately following trigger were replayed on actual integers. [7C height criterion](7c-nonmonotone-rewriting-and-nine-tiles.md) · [Extremal replays](../../scripts/wave7_7d.py)

| $Q$ | 1 | 8 | 64 | 128 | 256 | 1,024 | 4,096 | 65,536 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum number of increasing certificate-free keys | 1,070 | 150 | 28 | 19 | 13 | 5 | 4 | 2 |

For $Q=64$ take sorted alphabet indices 2010 through 2037 inclusive, indexed from zero. The first and last free keys are 129884984 and 130929528. The next key 130958200 gives the first certificate at index 28 with $q=63,d=66605120$. On the deepest search witness, three increasing length-77 block keys need $q=571562378$, and two increasing length-78 keys need $q=298148779628627753$. With $d=P-q\Delta$, 7C's bound $x_0\ge\lceil(P-d)B^b/(qM^b)\rceil-59$ retains respectively 879,979 and 653,560 millionths of the actual seed after rounding down the ratio. Large denominators can coexist with substantial height bounds on a large seed. No measured deadline here is uniform over growing block length.

## 4. Exact all-time moments and deep first passages

Write $o_m(n)$ for the number of odd sources in the first $m$ shortcut steps of the standard map, $W_m(H)=\sum_{n=1}^H2^{o_m(n)}$, and $R_m(H)=2^mW_m(H)/(3^mH)$. The following are maxima over **every integer endpoint** in each band and **every** $m\ge0$, computed with integer limbs and cross-products.

| Inclusive $H$ band | $m$ | Winning $H$ | $W_m(H)$ | Exact maximum | Last seed enters $\{1,2\}$ |
|---|---:|---:|---:|---|---:|
| $1$–$2^{21}$ | 45 | 83 | 42,060,480,512 | 1479871596569275068841984 / 245207954643719196987369 | 348 |
| $2^{21}+1$–$2^{22}$ | 21 | 2,097,503 | 10,462,719,539 | 21941913206652928 / 21940622224352109 | 373 |
| $2^{22}+1$–$2^{23}$ | 21 | 4,194,655 | 20,923,072,742 | 43878863847030784 / 43877572864729965 | 415 |
| $2^{23}+1$–$2^{24}$ | 23 | 9,263,615 | 103,978,395,459 | 96914888886059008 / 96900684836608845 | 440 |

Thus **$R_{45}(83)=6.035169612337781\ldots$** still wins on the enlarged finite height range. A block with left endpoint $l$ and right endpoint $r$ is skipped only if $2^mW_m(r)/(3^m l)$ cannot exceed the incumbent. Blocks that survive this upper bound are scanned at every endpoint. The limb kernel checks for signed overflow before the orbit update. A block has at most 2,048 terms per limb of size at most $2^{31}$ each. Full root entry at time 440 and inspection through time 441 suffice because each later two-step increment multiplies every ratio by $8/9$. Independent direct controls check small caps, and a full parity period has mass $3^m$, giving a separate exact replay of each reported winning mass. [Moment code](../../scripts/wave7_7d.py) · [Wave 6D comparison](../wave6/6d-redteam.md)

### 79 tiles below the 2,048-bit cap

The 32-list integer join produced **28 distinct starts**, each with exactly **79** linked tiles and an observed failure on tile 80. Their bit lengths are 2,046–2,047. Each tile has 27 shortcuts and 18 odd sources, so the prescribed burst accounts for 2,133 shortcuts or 3,555 raw steps. For each seed, the replay verifies every parity bit, affine equality $Bx_{i+1}=Mx_i+c_i$, congruence modulo 243, and nesting of the sharp rational shadow windows. Each first passage was then measured using the raw map, with the strict floor crossing separately replayed by shortcut batches. [Join and forward replay](../../scripts/wave7_7d.py)

For a prescribed 79-tile word, use the least residue of $\sum_{j<79}-B^jc_jM^{-j-1}$ modulo $B^{79}$. The join varies the first 64 positions in 32 pairs and fixes the final 15 tiles. It merges selected pairs by matching 91 leading bits in stages. The 32 discarded remainders sum to less than $32\cdot2^{27\cdot79-91}=2^{2047}$. Each reported candidate passes the full integer reconstruction. The search samples the available tile words, so a larger depth or larger first-passage time below the cap remains possible.

| Search, eight greedy starts per cap | Exact depth | Raw first below $2^{71}$ | Raw first at one |
|---|---:|---:|---:|
| $2^{1024}$ | 38 | 8,405–9,390 | 9,045–9,807 |
| $2^{1350}$ | 50 | 11,189–12,184 | 11,728–12,883 |
| $2^{1620}$ | 60 | 13,627–15,897 | 14,190–16,300 |
| $2^{2048}$ | 76 | 17,764–19,396 | 18,365–19,917 |
| 32-list join, 28 starts below $2^{2047}$ | 79 | 16,513–20,189 | 17,065–20,601 |

The last floor crossing belongs to sorted join index **14**. Its 256-byte unsigned big-endian seed has SHA-256 `750ab376b16297172d0014b6b03758b0bbcf9bb112397a5c74ff6c727aa7b531`. It lands at **1,893,115,126,138,408,107,445** at shortcut/raw times **13,143 / 20,189** and first reaches one at **13,423 / 20,601**. Lean verifies the original sharp-window predicate at 79, its failure at 80, the precise landing, and the inequalities at every earlier ordinary time for both first passages. The script prints the complete seed and both passages for every join result. [Individual kernel certificate](../../Collatz/Wave7/Wave7RedTeam.lean)

Varying the bit cap confounds burst length with starting height. A second experiment fixes all 40 starts at **2,047 bits**, eight per depth, and forces the next tile to fail.

| Exact prefix length | 40 | 50 | 60 | 70 | 75 |
|---|---:|---:|---:|---:|---:|
| Raw first floor, minimum | 15,761 | 15,939 | 16,746 | 16,961 | 17,863 |
| Raw first floor, maximum | 16,746 | 18,266 | 18,129 | 18,765 | 19,964 |
| Raw first one, minimum | 16,323 | 16,628 | 17,406 | 17,494 | 18,466 |
| Raw first one, maximum | 17,406 | 18,825 | 18,825 | 19,244 | 20,477 |

At matched height, some 60-tile trajectories cross earlier than a 50-tile trajectory. The observed maxima even decrease from depth 50 to 60. The experiment resolves individual first passages. Worst-case superlinear delay, global maximum depth, and divergence remain open.

## Reproduction and proof audit

Run from the repository root. The moment interpreter shown already has NumPy and Numba.

```sh
lake env lean Collatz/Wave7/Wave7RedTeam.lean
python3 -B scripts/wave7_7d.py banks
python3 -B scripts/wave7_7d.py scalar
python3 -B scripts/wave7_7d.py tiles
python3 -B scripts/wave7_7d.py moments --bits 24
```

The specified Lean v4.36.0 command with Mathlib v4.36.0 exited successfully with zero warnings. All 24 public theorems have individual EOF dependency reports. Their union is exactly `propext`, `Classical.choice`, and `Quot.sound`. The source contains zero forbidden proof declarations or shortcuts. The checked Lean file has SHA-256 `977490b599a15c0fc2ca4d36de2e2a1507f7713145bbfd7fd2a1599f230a75d8`. The full moment sweep, census and scalar cutoff table are exact external computations. The frozen file has SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [Lean source with dependency checks](../../Collatz/Wave7/Wave7RedTeam.lean) · [Executable computations](../../scripts/wave7_7d.py)

## Wave 8 Elimination Filter

| Proposed route | What would justify pursuing it |
|---|---|
| Deduce hitting one from almost boundedness, positive basin densities and mixing | Supply a positive-map integer property that fails on the verified toy or signed cycle. |
| Match a height-bounded bank by residues | Bound the stopped orbit's mass on the **integer bank**. The two measured banks have vanishing ambient coverage. |
| Tighten only the polynomial two-log exponent | Beat the adjacent integral scalar witness with another necessary condition. The BFT ceiling stays 84. |
| Chain a fixed-base circuit budget indefinitely | Couple valleys, cofactors or the actual parity itinerary strongly enough to exclude the eventual scalar witnesses. |
| Add a finite list of dyadic rewriting permissions | Recognize an unbounded collection of odd cores with control beyond the saturated return clock. |
| Force small denominators from increasing keys | Beat the legal extremal windows and quantify the resulting height at growing block length. |
| Infer escape from a moment peak or a long linked prefix | Establish an all-time obstruction to hitting one. The 79-tile witnesses enter the root basin. |
