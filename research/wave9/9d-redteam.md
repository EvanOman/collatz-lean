# Wave 9D · Joint Tao + Krasikov–Lagarias countermodels, stalled banks, scalar overlap, moving-prime ghosts and an 8192-bit flight

**No Wave 9 pillar reaches the frozen conjecture, and the conjunction of Tao's Theorem 1.3 with the Krasikov–Lagarias exponent $21/25$ cannot do so on its own.** Two explicit maps satisfy both statements in exactly the form proved for the frozen map and have a second cycle that never meets one. Each of the other three pillars meets a kernel-checked barrier of the same kind: a bound that the method cannot cross without an ingredient equivalent to the conjecture. The escape search found no counterexample. [Frozen target](../../Collatz/Statement.lean) · [Wave 9D proofs](../../Collatz/Wave9/Wave9RedTeam.lean) · [Replay script](../../scripts/wave9_9d.py) · [Exact C helper](../../scripts/wave9_9d_moments.c)

| Pillar attacked | Result | Status |
|---|---|---|
| 9B: Tao 1.3 + KL $0.84$ | Two maps satisfy both and have a cycle avoiding one | Lean |
| 9B: iterated banks | Any number of stages leaves the bad mass; total claimed contraction is at most $\log(1/\rho)$ for every $\rho<4/7$ on the toy | Lean |
| 9A: $r$ overlapping circuits | Scalar base cannot drop below $\sqrt{\delta\cdot\delta J/(J+\delta-1)}$, which exceeds $1.2589$ for every exponent $J\ge1$ | Lean |
| 9A: denominator-sensitive cuts | A new ghost above $2^{792}$ has residues at every prime $5$ to $43$ at every cut; its first detecting prime is $47$ | Lean |
| 9C: bounded-lookahead guards | Every depth, table and allowance leaves a blocked odd-core ray | Lean |
| Moment peak | $R_{45}(83)$ is still the maximum through $H=2^{26}$ | External sweep, checked three ways |
| Escape hunt | 175 starts below $2^{8192}$ with 200 to 304 linked tiles; all return to one | Exact replay; the longest flight is Lean-certified |

## 1. Tao 1.3 and KL $0.84$ together do not single out the root

Write $\mathrm{Tao}(T)$ for "for every $f\to\infty$, the starts whose $T$-orbit goes below $f(n)$ have logarithmic density one" and $\mathrm{KL}_\gamma(T,F)$ for "for every $a\in F$ there is $c_a>0$ with $\#\{n\le X: T^k n=a\}\ge c_aX^\gamma$ for all $X\ge a$". With $T$ the frozen step these are literally the Wave 7B theorem and the T9 theorem on $F=\{a:3\nmid a\}$. [Predicates and frozen instance](../../Collatz/Wave9/Wave9RedTeam.lean#L16)

**Toy map $T(n)=(n+7(n\bmod2))/2$.** It satisfies $\mathrm{Tao}$, and it satisfies $\mathrm{KL}$ with exponent **one** at *every* positive target: $X\le16a\cdot\#\{n\le X:T^kn=a\}$ for all $X\ge a$. It keeps the exact parity bijection and the ternary mixing limit from Wave 7D. It has three attractors, $1\to4\to2\to1$, $3\to5\to6\to3$ and the fixed point $7$, and the starts that never reach one have density exactly $4/7$. Hence `no_joint_transfer`: no argument that uses only positivity, $\mathrm{Tao}$ and $\mathrm{KL}_{21/25}$ on the T9 family can conclude that every start reaches one. [Linear count](../../Collatz/Wave9/Wave9RedTeam.lean#L94) · [Toy package](../../Collatz/Wave9/Wave9RedTeam.lean#L137) · [No transfer](../../Collatz/Wave9/Wave9RedTeam.lean#L153)

The toy has no expanding branch, so its Tao statement is easy. The second model removes that objection.

**Twin map.** Put a copy of the frozen map on the odd numbers $2m-1$ and another on the even numbers $2m$:

$$
\mathrm{Twin}(n)=\begin{cases}n/2&n\equiv0\\3n+4&n\equiv1\\3n+2&n\equiv2\\(n-1)/2&n\equiv3\end{cases}\pmod 4 .
$$

Lean proves $\mathrm{Twin}^k(2m)=2\,\mathrm{step}^k(m)$ and $\mathrm{Twin}^k(2m-1)=2\,\mathrm{step}^k(m)-1$, and from the two frozen theorems:

- $\mathrm{Tao}(\mathrm{Twin})$, by transferring logarithmic density through both embeddings;
- $\mathrm{KL}_{21/25}(\mathrm{Twin},F)$ on the full family $F=\{a:a\bmod6\in\{1,2,3,4\}\}$, which contains the root one;
- two disjoint cycles $1\to7\to3\to1$ and $2\to8\to4\to2$; no even start ever reaches one;
- the frozen conjecture is **equivalent** to "every odd start of Twin reaches one".

So a generalized Collatz map with genuine tripling dynamics satisfies both statements while half of all starts avoid the root. The missing ingredient is a statement that joins every start to the root's component, and for Twin's odd half that statement is the conjecture itself. [Residue form](../../Collatz/Wave9/Wave9RedTeam.lean#L165) · [Tao transfer](../../Collatz/Wave9/Wave9RedTeam.lean#L235) · [KL transfer](../../Collatz/Wave9/Wave9RedTeam.lean#L344) · [Twin package](../../Collatz/Wave9/Wave9RedTeam.lean#L383)

**Not done.** Tao 1.3 for $3n-1$ and the transfer of T9's level-11 certificate to actual $3n-1$, $3n+5$ or $3n+7$ trees are not formalized here. For $3n+5$ the multiples of five are an invariant copy of the frozen map, which is the Twin phenomenon again; its other component needs the full argument.

### Iterated banks stall at the bad mass

Let stage $j$ remove the survivors whose stopped endpoint lies in a root-certified bank $B_j$. For any map, any set `Bad` disjoint from the root basin, any banks, clocks and number of stages $J$:

$$
H(S_0\cap\mathrm{Bad})\le H(S_J)\le H(S_0)\prod_{j<J}(1-q_j),\qquad
\sum_{j<J}q_j\le\log\frac{H(S_0)}{H(S_0\cap\mathrm{Bad})},
$$

whenever $q_j\in[0,1]$ are valid stage contractions. Taking $q_j=\min(1,\max(0,p_j-\varepsilon_j-w_j))$ from the 9B survivor product gives $\sum_j(\varepsilon_j+w_j)\ge\sum_jp_j-\log(H(S_0)/H(\mathrm{Bad}))$: a model that predicts a fixed positive mass at every stage accumulates discrepancy linearly in $J$. On the toy, for every $\rho<4/7$ and every large cutoff, every scheme keeps survivor share at least $\rho$ and total contraction at most $\log(1/\rho)$. One stage with bank $\{1\}$ and the first-hit clock attains the limit $4/7$. [Survival](../../Collatz/Wave9/Wave9RedTeam.lean#L424) · [Stage budget](../../Collatz/Wave9/Wave9RedTeam.lean#L440) · [Toy stall](../../Collatz/Wave9/Wave9RedTeam.lean#L521) · [Attained](../../Collatz/Wave9/Wave9RedTeam.lean#L545)

Exact replay with bank $\{1\}$ and clock $j$ at stage $j$ (the limit $4/7=0.571429$ is approached slowly from below):

| Cutoff $X$ | Stages until nothing more is removed | Final survivor share = bad share | $\sum_j q_j$ | $\log(H(S_0)/H(\mathrm{Bad}))$ |
|---:|---:|---:|---:|---:|
| $10^3$ | 15 | 0.473584 | 0.720870 | 0.747426 |
| $10^4$ | 19 | 0.496563 | 0.682026 | 0.700045 |
| $10^5$ | 22 | 0.510825 | 0.658213 | 0.671727 |

## 2. Overlapping circuits and denominator-sensitive cuts

### The exact scalar base for any number of overlapping circuits

Every overlap argument so far uses two scalar inequalities per circuit, with rise $k_i$, cofactor height $c_i$, fall $f_i$, valley height $H_i=k_i+c_i$ and $\delta=\log_23$:

$$
H_{i+1}+(\delta-1)c_i+(f_i-1)\le\delta H_i,\qquad
\delta k_i+c_i\le A+J\max(f_i,c_i,c_{i+1}).
$$

`extremal_chain` exhibits, for every $J\ge1$, sequences satisfying both with $A=0$ and $f_i=1$: cofactors vanish at even positions and equal $\frac{\delta}{J+\delta-1}H_i$ at odd positions. One large cofactor pays for **both** adjacent windows. Heights then grow by exactly

$$
\beta_\infty(J)^2=\delta\cdot\frac{\delta J}{J+\delta-1}
$$

every two circuits. `sustained_cap` gives the matching upper bound for the two-alternative system by the Lyapunov function $\max(\beta h_n,h_{n+1})$. So carrying the first cofactor through four, or any fixed number $r$, of circuits cannot push the scalar base below $\beta_\infty(J)$, and $\beta_\infty(J)^2\ge\delta$ for **every** exponent $J\ge1$. The Wave 7D scalar envelope obstruction therefore applies at every $r$. [Scalar system](../../Collatz/Wave9/Wave9RedTeam.lean#L588) · [Extremal chain](../../Collatz/Wave9/Wave9RedTeam.lean#L609) · [Lyapunov cap](../../Collatz/Wave9/Wave9RedTeam.lean#L690) · [Obstruction at the sustained base](../../Collatz/Wave9/Wave9RedTeam.lean#L747)

Exact enumeration of all $2^{r-1}$ window alternatives, rounded to four decimals (the same at both ends of $1.584962<\delta<1.584963$):

| Exponent | $r=2$ | $r=3$ | $r=4$ | $r=5$ | $r=8$ | $r=14$ | Limit $\beta_\infty$ (Lean enclosure) |
|---|---:|---:|---:|---:|---:|---:|---|
| $J=14$ (effective) | 1.5639 | 1.5635 | 1.5584 | 1.5592 | 1.5556 | 1.5544 | $(1.552852,\ 1.552854)$ |
| $J=9$ (PNT) | 1.5521 | 1.5520 | 1.5440 | 1.5455 | 1.5399 | 1.5382 | $(1.535836,\ 1.535838)$ |

The four-circuit bases lie in $[1.558381,1.558383]$ and $[1.543958,1.543960]$, in agreement with Wave 9A's outward-rounded 1.558383 and 1.543960. The bases are not monotone in $r$: odd $r$ gives $\delta\beta_\infty^{r-1}$, even $r$ gives $\delta b\,\beta_\infty^{r-2}$ with $b=\delta-(\delta-1)/J$. [Enumeration](../../scripts/wave9_9d.py)

This is a statement about the scalar system. It does not say that genuine circuits attain it; integrality of the cofactors is not modelled.

### A ghost whose detecting prime has moved

Wave 9A detects the Wave 8D ghost at the prime 5, which divides its denominator $2^S-3^K$. The replay confirms that 5 is the **only** prime up to 43 that does so, so that ghost already has residues at $7,11,\dots,43$, including $19,23,29,31$.

The new ghost uses $(K,S)=3(K_{467},S_{467})+2(K_{468},S_{468})$ from the continued fraction of $\log_23$, a 243-digit pair with $0<S\log2-K\log3<2^{-800}$, and the same word shape $(2,1)(1,2)^{2K-S-1}2^{2S-3K}$. `moving_prime_ghost` proves:

- the literal gap word has length $K$, sum $S$ and returns to its rational entry;
- the entry and every rotated phase exceed $2^{792}$;
- with $M=5\cdot7\cdots43=2{,}180{,}460{,}221{,}945{,}005$, **every** gap prefix has a residue modulo $M$, wherever the cuts are placed;
- the entry is not an integer, and the proof uses the prime 47.

Interior displacements $3v_i+1-4u$ at the first three cuts are nonzero at each of $19,23,29,31$, with residues $(1,11,15,29)$, $(6,17,1,11)$, $(18,14,13,26)$. A test at any fixed list of primes below 47 passes this ghost, and 9A's mod-5 test does not see it. [Ghost theorem](../../Collatz/Wave9/Wave9RedTeam.lean#L1557) · [Search and residues](../../scripts/wave9_9d.py)

**What does remove every ghost.** Three general theorems, for any gap word with rational fixed point $x$:

1. `fixed_point_rep`: $x$ has a residue at every modulus prime to $2(2^S-3^K)$, and `every_prefix_rep` carries it to every cut.
2. `integral_iff_dvd`: $x$ is an integer exactly when $2^S-3^K$ divides the word's offset. Only primes of the denominator can witness nonintegrality, so a decisive cut test is denominator-sensitive by necessity and its prime moves with $(K,S)$.
3. `coupled_cycle_integral`: suppose that at **every** cut of the full cycle there is an integer within one of the rational phase carrying that phase's residue at one modulus $m\ge3+2^d$ for all gaps $d$ (any $m\ge7$ for gaps one and two). Then the cycle is integral. Each coupled cut forces the exact relation $2^dY=3X+1$.

Item 3 is the coupled real-displacement and modular-lift condition, and it is exactly integrality. It needs all $K$ cuts, here more than $10^{242}$. [Residues elsewhere](../../Collatz/Wave9/Wave9RedTeam.lean#L1159) · [Integrality criterion](../../Collatz/Wave9/Wave9RedTeam.lean#L1172) · [One coupled cut](../../Collatz/Wave9/Wave9RedTeam.lean#L1207) · [Full coupled cycle](../../Collatz/Wave9/Wave9RedTeam.lean#L1245)

**Open.** A coupled test at a bounded number $c$ of consecutive cuts asks one of the two integers next to the entry to lie in a fixed class modulo $m\,2^{\sigma}$. I did not construct a high ghost that passes such a test, and did not prove that none exists.

## 3. Bounded-lookahead guards always leave a ray

Call a value guard $P$ *bounded with lookahead $L$ over a table $A$* if every accepted odd core outside $A$ has a strictly smaller odd core among its next $L$ cores. For every allowance $h$, depth $L$ and finite table $A$, `bounded_lookahead_ray` gives one odd core

$$
c=2^{\,2(h+L+\max A)+7}-1
$$

with $c\equiv3\pmod4$, $3\nmid c$, larger than every table entry, and no smaller core among its next $L$ cores. Every such guard rejects $c$. On each dyadic translate $2^ac$ some leading-zero firing is blocked in the Wave 8C system and stays blocked when the guard is added. The proof checks the four conditions of Wave 8C's blocked-firing criterion: with $s$ the exponent above, the next $s-2$ cores are all at least $c$, and the orbit needs more than $h+\log_2c$ shortcuts to reach one. [Barrier](../../Collatz/Wave9/Wave9RedTeam.lean#L849)

The Wave 9C descent test (first drop within $D$ cores, recursively, down to the anchors 1, 487, 731) is such a guard with $L=D$. So every delay leaves an explicit residual ray, consistent with their residual 703 at delay 34. The guard is restated in this file because the 9C module is still changing. [Restated guard](../../Collatz/Wave9/Wave9RedTeam.lean#L956) · [Instance](../../Collatz/Wave9/Wave9RedTeam.lean#L984) · [Residual ray at every delay](../../Collatz/Wave9/Wave9RedTeam.lean#L1004)

With no bound on the lookahead the same test accepts every odd core above one **if and only if** the frozen conjecture holds (`unbounded_lookahead_iff`). A guard of this type either has a residual ray or already decides full descent. Guards bounded by excursion height instead of step count are rejected by the same cores on paper, since the cores rise to about $c^{1.585}$; that variant is not formalized. [Dichotomy](../../Collatz/Wave9/Wave9RedTeam.lean#L1070)

## 4. Moment peak and escape hunt

### $R_{45}(83)$ is still the maximum through $H=2^{26}$

With $o_m(n)$ the number of odd sources in the first $m$ shortcuts, $W_m(H)=\sum_{n\le H}2^{o_m(n)}$ and $R_m(H)=2^mW_m(H)/(3^mH)$:

| Inclusive $H$ band | Winning $m$ | Winning $H$ | $W_m(H)$ | Ratio | Last entry into $\{1,2\}$ | First seed at that time |
|---|---:|---:|---:|---:|---:|---:|
| $1$–$2^{21}$ | 45 | 83 | 42,060,480,512 | **6.035169…** | 348 | 1,723,519 |
| $2^{21}+1$–$2^{22}$ | 21 | 2,097,503 | 10,462,719,539 | 1.000058… | 373 | 3,732,423 |
| $2^{22}+1$–$2^{23}$ | 21 | 4,194,655 | 20,923,072,742 | 1.000029… | 415 | 6,649,279 |
| $2^{23}+1$–$2^{24}$ | 23 | 9,263,615 | 103,978,395,459 | 1.000146… | 440 | 15,733,191 |
| $2^{24}+1$–$2^{25}$ | 23 | 17,652,223 | 198,121,574,286 | 1.000076… | 441 | 31,466,382 |
| $2^{25}+1$–$2^{26}$ | **199** | 58,915,199 | 8,583,803,174,884,093,410,835,448,720,351,780,854,038,528 | **1.322183…** | 591 | 63,728,127 |

The first five rows reproduce Wave 8D exactly. The new band is different in kind: its winner sits at $m=199$ and is a heavy-tail event. Twelve starts with at least 137 odd sources carry 75% of the mass, all in the merging family of 19,638,399, 29,457,599, 39,276,798/9 and 58,915,198/9. The band maximum jumped from $1.00008$ to $1.32$, still far below $6.035$. Lean checks the comparison of the two reported ratios; the masses themselves are external. [Ratio comparison](../../Collatz/Wave9/Wave9RedTeam.lean#L1593)

**How it was checked.** The C helper uses 64-bit orbits with an overflow guard, fixed-capacity multi-limb masses with checked carries and integer cross products, and no floating point. Two full sweeps agreed: block width 4096 with sub-blocks of 64 and no period skip, and width 1024 with sub-blocks of 32 and the period skip $W_m(H+2^m)=W_m(H)+3^m$. An independent per-seed recursion reproduced all six entry times and seeds. Every winning mass was recomputed by the helper's direct per-start count and by Python (NumPy integer arrays for $m=199$). The helper matches a brute-force Fraction sweep in Python at caps 2, 17, 83, 257 and 4096. Checking through $m=592$ covers both tail parities.

### 175 flights below $2^{8192}$ with 200 to 304 linked tiles

| Family | Starts | Initial odd shortcuts | Linked tiles | Raw glide | First time below $2^{71}$ | First hit of one |
|---|---:|---:|---:|---:|---:|---:|
| Greedy least lifts | 8 | 0 | 303–304 | 1 | 73,441–78,829 | 73,987–79,391 |
| One tile repeated | 7 | 0 | 303 | 1 | 73,905–77,319 | 74,480–77,752 |
| CRT | 32 | 64 | 299 | 16,560–17,803 | 73,021–78,188 | 73,353–78,740 |
| CRT | 32 | 380 | 287 | 17,689–18,837 | 74,934–79,807 | 75,377–80,428 |
| CRT | 32 | 2,080 | 224 | 24,405–27,130 | 82,141–87,120 | 82,571–87,485 |
| CRT | 32 | 2,720 | 201 | 27,127–28,986 | 83,395–89,560 | 84,184–89,933 |
| CRT | 32 | 2,777 | 200 | 27,579–29,653 | 84,183–88,795 | 84,541–89,636 |

The repeated-tile family is the dyadic shadow of the negative rational $-c/(3^{18}-2^{27})$. The CRT families prescribe an odd run, a legal tile itinerary and a ternary predecessor past. Every replay checks each parity, each affine tile identity, the five trits and the nested real windows, and every first passage is confirmed by a second stepping rule (odd-to-odd jumps). All 175 starts return to one.

**Record, certified in Lean.** CRT variant 20 with 2,720 odd shortcuts has exactly 8,192 bits. Its first 2,720 shortcuts are odd, exactly 201 sharp-window tiles follow and the 202nd fails. It first drops below $2^{71}$ at raw step **89,560**, landing at 1,397,952,523,832,383,271,393, and first reaches one at raw step **89,933**, about twice the Wave 8D record of 45,359. Lean checks every earlier raw value against both thresholds. The start is `Escape.start`; its big-endian SHA-256 is `cacf11822fde86709e1e2506785bc38a91cb12752238e7bae33307c8dcc32358`. The longest glide is 29,653 and the largest peak is about $2^{1935}$ times its start. [Floor passage](../../Collatz/Wave9/Wave9RedTeam.lean#L1683) · [Hit of one](../../Collatz/Wave9/Wave9RedTeam.lean#L1691) · [Odd run and tile count](../../Collatz/Wave9/Wave9RedTeam.lean#L1764)

## Verification and reproduction

```sh
lake env lean Collatz/Wave9/Wave9RedTeam.lean
python3 -B scripts/wave9_9d.py escape            # add --lean for the certificate data
python3 -B scripts/wave9_9d.py ghost
python3 -B scripts/wave9_9d.py overlap
python3 -B scripts/wave9_9d.py banks
python3 -B scripts/wave9_9d.py moments --bits 26
```

The Lean command exits 0 in about 55 seconds with **zero warnings** under Lean and Mathlib v4.36.0. All **39 public theorems** have EOF dependency reports; each is a subset of `propext`, `Classical.choice`, `Quot.sound`. The source contains no `sorry`, `admit`, custom `axiom` or `native_decide`. The module's SHA-256 is `df01e17b3fcf27ef498cb5712e625870e36426295288edec118635c0ada58696`. The frozen file still has SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.

The `moments` command recompiles the helper, reruns both sweeps and all cross-checks; `--outputs` reuses saved helper output. The NumPy recount of the $m=199$ winner needs an interpreter with NumPy; without it the script says so and relies on the helper's direct count. Exhaustiveness of the sweep, the 174 other flights, the ghost search and the bank replay are external computations.

## Wave 10 elimination filter

| Route | Evidence required to advance |
|---|---|
| Combine Tao 1.3 with KL $0.84$ | State an ingredient that fails on Toy and on Twin. Both satisfy the two statements; Twin's odd half is the conjecture. |
| Add bank stages | Bound the bad mass first. With bad share $\rho$, all stages together contract by at most $\log(1/\rho)$. |
| Longer circuit overlap | Use information outside the loss and window inequalities. Their scalar base is exactly $\beta_\infty(J)>1.2589$ for every exponent. |
| Cut tests at fixed primes | Name the prime as a function of $(K,S)$. A fixed list is passed by a ghost whose denominator avoids it. |
| Coupled lifts | Either use all $K$ cuts, which is integrality, or exhibit a bounded set of cuts and prove no high ghost passes it. |
| Finite-lookahead return guards | Show how the lookahead grows with the core. Depth $L$ misses $2^s-1$ for $s>L+1$; unbounded depth is the conjecture. |
| Extrapolate the moment maximum | Control heavy-tail events at large $m$. One merging family lifted a band maximum from $1.00008$ to $1.32$. |
| Claim escape from a long prefix | Exhibit an invariant excluding one at every future time. All 175 starts return. |

## Open gaps

1. Tao 1.3 and the T9 transfer are not formalized for $3n-1$ or any $3n+d$ with a nontrivial coprime cycle.
2. No high ghost passing a coupled test at a bounded number of cuts was built, and no impossibility was proved.
3. The scalar chain omits integrality and oddness of cofactors; whether genuine circuit paths approach $\beta_\infty$ is unknown.
4. The lookahead barrier uses step-count lookahead and a restatement of the 9C guard, not their module.
5. The moment sweep stops at $2^{26}$ and its exhaustiveness is not kernel-checked.
6. The flights are targeted constructions and say nothing about typical starts.
