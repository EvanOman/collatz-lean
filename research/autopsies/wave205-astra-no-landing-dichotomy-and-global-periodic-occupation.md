# Wave 205-Astra (`Tests 514–515`, Candidate Dossier `#210`): Sharp No-Landing Exponent Dichotomy ($F_d(B) = o(1/B) \iff$ Finitely Many Cycles), Variational Basin Certificates & Global Periodic Occupation ($\mathcal{P}_d \cap [y, y+L) \ll_d L^{0.94336}$, $\sum |\Lambda_C|^{0.94336} < \infty$, $m \gg \log K \log\log K$)

**Combined Breakout Verdict: `[P][C][R][H]` — Major Unconditional Global Periodic Occupation, Cycle Budget & No-Landing Dichotomy Theorems (`0` Independent Replay Errors Across All Controls).**

- **Part I — Wave 205-Astra-A (`Test 514` — Sharp No-Landing Tail Exponent, Sparse Ray Lower Bound & Variational Basin Certificates):**
  1. **Cramér–Lundberg Mirage Refuted (`[R]`):** Proves $\kappa^*(3) = 1$ governs upward excursions ($\sup W_n$), NOT downward no-landing tails ($\inf X W_n$).
  2. **Sharp Dichotomy & Finite-Range Reduction (`[P]`):** For every fixed unedited odd offset, $F_d(B) = o(B^{-1}) \iff F_d(B) = 0$ eventually $\iff H(x) \to 0 \iff$ every orbit enters a finite collection of cycles; reduces $\min(1, c_{\mathrm{sup}})$ to failed binary starts $E_m$ in the finite height window $w \in [B/2, B^{21}]$.
  3. **Sparse Ray Floor & Variational Certificates (`[P][C]`):** Proves $F_V(B) \gg_V B^{-31/32}$ on every fixed `28b/c/d` polynomial ray (ruling out $B^{-(1-\varepsilon)}$ for $\varepsilon < 1/32$ on those controls!), proves first-landing spikes $\nu_y(y) \gg (\log y)/y$ on unedited maps, derives an exact one-sided rational variational certificate for basin density, and exhibits an explicit effective lower bound on $p$ (`11.41 s` exact replay, `0` errors).
- **Part II — Wave 205-Astra-B (`Test 515` — Global Periodic Occupation, Cycle Gap Budget, Multiscale Evertse–Ferretti Circuit Obstruction & Low-Complexity Exclusion):**
  1. **Unconditional Global Periodic Occupation & Cycle Budget (`[P]`):** Across ALL periods simultaneously (allowing arbitrary intervening excursions!), proves $\sup_y \#(\mathcal{P}_d \cap [y, y+L)) \ll_d L^{0.94336}$ and $\sum_C |S_C \ln 2 - K_C \ln 3|^{0.94336} < \infty$ (improving Wave 32's gap exponent globally without any finite period ceiling!).
  2. **Two-Octave Stationary Exponent, Low-Complexity Exclusion & Multiscale Circuit Lower Bound (`[P]`):** Proves two-octave stationary population exponent $\le 0.419268$; proves via Evertse–Ferretti's quantitative Subspace Theorem that $m \gg \log K \log\log K$ uniformly over all rotations from $x \le K^P$; proves $m = o(K)$ or zero-entropy shortcut limit forces $x_{\mathrm{med}}/x_{\min}$ to grow faster than every fixed power of $K$; and proves conditionally under $|S\ln 2 - K\ln 3| \gg_\epsilon K^{-1-\epsilon}$ that cumulative primitive cycles through $N$ are $\le N^{0.94336 + o(1)}$ (`3.21 s` exact replay, `0` errors).
- **Lean Budget:** `0` LOC Lean (high-priority Stage-2 refereeing & selective Lean candidates).

---

## Part I: Wave 205-Astra-A (`Test 514`) — What Escapes the Inverse Tree of 1?

# Wave 205-Astra-A · What escapes the inverse tree of 1?

**[H] Answer for the unedited map.** Neither $F_1(B)\ll_\varepsilon B^{-1+\varepsilon}$ for every $\varepsilon>0$ nor $F_1(B)=O(1/B)$ is established or refuted here. The martingale argument proposed for both estimates is invalid. Here $F_d(B)$ denotes the natural density of starts whose odd orbit under $U_d(x)=\operatorname{oddpart}(3x+d)$ never reaches $[1,B]$, including time zero. Here the subscript denotes the offset.

**[P] Sharp structural conclusions.**

* The supremal exponent for a fixed unedited map need not belong to the proposed interval. It is **infinite** if there is a finite attracting set. Otherwise it is at most one. For $3x+1$, $F_1(B)=o(1/B)$ is equivalent to $H(x)\to0$ at infinity and to the existence of such a finite set. None of these conclusions alone identifies the cycles.
* Each fixed 28b, 28c and 28d control has **$F_V(B)\gg_V B^{-31/32}$** at every sufficiently large floor. Even one geometric escaping ray with logarithmically many edits can violate $O(1/B)$. In the unedited maps there are large families of first-landing atoms at least a logarithmic factor above $1/B$.
* The unedited exponent up to one is determined by a single family of short binary words at heights through $B^{21}$ and the fraction whose **actual continuation** never lands. This separates a finite combinatorial cost from the missing arithmetic estimate.
* An exact variational formula, (18), gives one-sided finite rational certificates for the true density of any specified cycle basin. It needs no classification of undecided starts. Its cutoff is too large for practical use.
* A positive current on the full inverse frontier gives exactly the basin density at **every** depth. A second identity subtracts permanent last exits from the stationary loss outside the floor. The latter explains how a positive escape current can coexist with a vanishing no-landing tail.
* An effective but extremely small lower bound is $p\ge c_*=2^{-3^{R_*^4}-4}$, with $R_*=2^{10\cdot2^{6\cdot2^{1500}}}$. For an established floor $B_0$, $1-p=F_1(B_0)\le\min(1-c_*,R_*^{40}B_0^{-1/50})$. The power term is vacuous at ordinary verification heights.

**[P] Conventions and evidence.** Natural densities use all positive integers after stripping initial twos. A unit is prime to 3. An integer hits 1 in the raw iteration exactly when its odd orbit hits 1, since the omitted steps just strip powers of two. The map called true below is $U_1$. Its all-start share reaching 1 is $p$. Write $V$ for the odd map, $\nu(C)$ for the share of a component (or union), $\nu_B(y)$ for the first odd landing mass at $y\le B$, and $N_B$ for the set missing the floor. Components are defined by eventual meeting at possibly different times. The unedited offsets here are $-1,1,5$. In the sparse class the base is $+1$, $1\le d(x)\le47$, $d(x)\equiv1\bmod6$, with $O(X^{1/32})$ edits through $X$. Letters are exact 2-adic valuations. Write $\alpha_0=\frac12\ln(4/3)$, $\lambda=\log_2 3$, $\delta_0=1-H_2(1/\lambda)$ with $H_2$ binary entropy in bits.

**[P]** denotes an informal proof, **[C]** an exact finite check, **[R]** a rejected inference, **[H]** an unresolved assertion. Tags govern the following argument or table. Appendices A–B give the analytic inputs, including existence of the density limits. The identification of the large controllers uses the precise Wave 204 hypotheses listed in §4. No Lean builds or external numerical verification floors are assumed. Prior work includes Wave 204-Astra-B §§2–9, the protected-tree dossier, Test 99 and C361. The [fixed-barrier argument](https://rstation.ai/problems/collatz/papers/67) and [eight-copy refinement](https://rstation.ai/problems/collatz/papers/110) report gains beyond the binary window, the latter stating $\delta_0+1/251$ in its abstract. Those manuscript claims are context only. The elementary exponent below is not a record claim.

## 1. The martingale runs in the other direction

**[P]** For independent $G_i$ with $\Pr(G=e)=2^{-e}$, put $W_n=\prod_{i\le n}3\,2^{-G_i}$. Then
$$
 \mathbb E W_1^s=\frac{3^s}{2^{s+1}-1}\quad(s>-1).
$$
At one this equals one. The logarithmic mean is $\ln(3/4)<0$, so $W_n\to0$ almost surely. Stop the nonnegative martingale at the first $W_n>u$, $u\ge1$. Before crossing it is bounded by $u$, and at crossing by $3u/2$. Apply bounded convergence to the stopped process to get
$$
 \frac{2}{3u}\le\Pr(\sup_n W_n>u)\le\frac1u,\qquad
 \Pr(\inf_n XW_n>B)=0\quad(0<B<X).
$$
**[R]** The first formula concerns an upper maximum. The proposed survival event is the second. Also $\mathbb E W_1^{-1}=\infty$. The forward martingale is the multiplicative height itself. For the deterministic discounted push $P$ of §5, $P(1/x)(y)=\rho_1(y)/y$ on the true map, where $\rho_1$ on $0,1,2\bmod3$ is $0,1,2$. Hence even one step violates a pointwise superharmonic majorization by $1/y$. Averages over ternary cells cannot be substituted for selected trajectories.

## 2. The exponent is a property of permanent minima

**[P]** Put $m(x)=\min_{j\ge0}V^jx$ on odds. Since $F_V(B)\to0$ by §3,
$$
 F_V(B)=\sum_{\substack{y>B,\ y\ {\rm odd}\\m(y)=y}}\nu_y(y).        \tag{1}
$$
Indeed the event of minimum $y$ is exactly the first landing at $y$ through floor $y$ if $m(y)=y$, and empty otherwise. Truncate at $L$ with exact remainder $F_V(L)$. Nonunit atoms have zero mass since no odd image is a nonunit. The contribution of a cycle need not equal its whole basin share even when the cycle lies above $B$. A transient predecessor may start below the floor.

For an unedited map, for every $L>B$,
$$
 F_d(B)\ \ge\ \frac{c_*}{L}\#\{y\le L:\ y\text{ odd unit},\ m(y)>B\}.       \tag{2}
$$
Use disjoint first arrivals and A.3. A useful additive strengthening holds for a union $T$ of disjoint cycles and disjoint forward infinite simple tails, all staying above $B$, with no common vertices. Discard a possible initial nonunit on each tail. Then
$$
 F_d(B)\ge \frac{c_*}{200}\sum_{y\in T}\frac1y .                      \tag{3}
$$
For each $y$ there are exactly two unit parents among $(2^e y-d)/3$, $4\le e\le9$, since the powers of 2 run through all units modulo 9 and the required residues are $d+3,d+6$. They are odd and lie in $[2y,200y]$. At most one is in $T$. First landing at the other through $200y$ guarantees first entry into $T$ at $y$ **provided no earlier vertex was in $T$**, which follows from forward closure and the outside parent. These events are disjoint even at different floors. Sum finite subsets and pass to the supremum. In particular, a true escape comparable to $j^a$ forces $F_d(B)\gg B^{-1+1/a}$, and an $O(1/B)$ bound forces uniformly bounded occupancy per octave on any tail that stays above its lower endpoint.

**[P] Critical scale.** Write $c_{\rm sup}=\sup\{c\ge0:F_d(B)=O(B^{-c})\}$. If all orbits enter a finite collection of cycles, $F_d$ has finite support and $c_{\rm sup}=\infty$. Otherwise either there are infinitely many cycles or some trajectory escapes (a nonrepeating positive integer trajectory tends to infinity). In the first case apply (2) at unbounded cycle minima $y$ with $L=y,B=y-1$. In the second take the successor of the last visit $\le B$ from one fixed escaping start. This unit is at most $(3B+5)/2$ and its whole tail stays above $B$. Hence
$$
 F_d(B)=o(B^{-1})\quad\Longleftrightarrow\quad
 F_d(B)=0\ \text{eventually}\quad\Longleftrightarrow\quad
 \text{all orbits enter finitely many cycles}.                      \tag{4}
$$
Outside this case $\delta_0\le c_{\rm sup}\le1$. Big-O at a supremum is a separate question. This dichotomy does not rely on the existence of a counterexample.

**[P] Fixed offsets.** The dichotomy (4) extends to every fixed positive odd offset. For $3\nmid d$ replace the bound 5 on the translation in the comparison and stage proofs by $d$, enlarge the seed to $128(d+1)CB/y$ in the lower bound for $2^e$, and take the resulting atom constant depending on $d$. The count of integral inverses is unchanged and all constructed vertices stay positive. For $d=3^a d'$ with $3\nmid d'$, after $a$ odd steps the trajectory is divisible by $3^a$ by induction and on that stratum the rule is $3^a U_{d'}$. In fact $F_d(B)=F_{d'}(B/3^a)$. For a fixed word of $a$ gaps of total $s$, the original odds form one class modulo $2^{s+1}$ by successive halving congruences. The output divided by $3^a$ progresses by 2 and all earlier heights grow without bound along that class. Its conditional limit is therefore the same miss probability. Sum over words by truncation, since their relative masses $2^{-s}$ sum to one, and strip initial twos. Thus the possible infinite exponent does not depend on a choice of scale. No assertion on signed maps leaving the positive integers is intended.

**[P] The least exception.** In the true map a least counterexample $b$ is odd. Its successor is a unit at most $2b$, and every term from $b$ misses $b-1$. Thus $1-p\ge c_* /(2b)$, while $F_1(B)=1-p$ for $1\le B<b$. An upper estimate $CB_0^{-c}$ yields only $b\ge c_* B_0^c/(2C)$. At $c<1$ that is asymptotically weaker than $b>B_0$. At $c=1$ constants decide. A sufficiently small **uniform** constant, evaluated at $B=b-1$, is needed. For $c>1$ an effective onset and constants would bound $b$, leaving a finite check. A noneffective asymptotic alone says nothing about the size of the last exceptional cycle.

## 3. A finite range of heights for the remaining obstruction

**[P] Stage.** On all integers use the shortcut $T(2x)=x$, $T(x)=(3x+d)/2$ for odd $x$. For $2^m=w\le z<2w$, stop at the first $\ell\le m$ at which the coefficient $3^j/2^\ell$ is at most $1/2$, $j$ the odd count. Write $E_m$ for the starts where this fails. A failure begins odd, and for $m\ge3$ its first valuation is at most 2. The parity words occur once each, since lifts differing by $2^\ell$ have opposite next parity after $\ell$ common steps. In particular
$$
 |E_m|\le \#\{j\text{ counted with multiplicity }\tbinom mj: j>(m-1)/\lambda\}
 \ll w^{1-\delta_0}.
$$
For the bound, weight the binomial sum by $(u/(1-u))^{j-u(m-1)}$ with $u=1/\lambda$. At a first drop the final slope divided by any preceding slope is at most one, so the additive error is at most $|d|\ell/2$. A success ends below $3z/4$ for large $z$. Concatenated stage endpoints are global coefficient minima.

**[P] Theorem.** Set
$$
 A(B)=\max_{\substack{w=2^m\\B/2\le w\le B^{21}}}
 \frac1w\#\{z\in E_m:\ m(z)>B\},
$$
where $m(z)$ in the condition means the orbit minimum. For every $\eta>0$ and all sufficiently large $B$,
$$
 \frac{c_*}{8}A(B)\ \le\ F_d(B)\
 \ll_\eta B^\eta\big(A(B)+B^{-21\delta_0}\big).                     \tag{5}
$$
In particular $\min(1,c_{\rm sup})=\min(1,\liminf_{B\to\infty}-\log A(B)/\log B)$, with infinite value inside the minimum when $A=0$ interpreted pointwise. The check $21\delta_0>1$ follows by evaluating entropy at $6309/10000<1/\lambda$.

For the lower bound the odd successor of each counted failure is a unit $\le4w$. At most two such failures have the same successor by the valuation bound. Apply (2). For the upper bound start in $I_t$ with $t\le B^\xi$ for small fixed $\xi>0$. A miss has a first failed stage at $z>B$, because successful stages decrease and an even landing suffices by halving. Before failure the elapsed time is at most $L=16(2+\max(t,0))^2$, and the total additive error at that record is at most $5L/2=o(B)$ uniformly. For fixed elapsed time and odd count the slope is at least $z/(4\cdot2^t)$, so at most $O(L2^t/z)$ integer sources reach $z$. Summing clock pairs costs $O(L^2)$. Sum $1/z$ over the failed starts that really miss. The displayed range costs $O(A(B)\log B)$, the remaining geometric tail $O(B^{-21\delta_0})$. Use (B3) with arbitrary power to remove the height restriction. Taking $6\xi<\eta$ proves (5).

**[P] Sparse extension of the baseline.** Mark an additional failure at a stage start if an edit occurs before finishing the unedited stage. At time $\ell$ before a drop the slope exceeds $1/2$ and the additive error is $O((3/2)^m)$. All visited states are $O(3^m)$. For each clock pair and edited value there are $O((3/2)^m)$ possible starts by the affine formula. Thus these failures number $O(m^2(3/2)^m3^{m/32})=O(w^{1-\delta_0})$. Charge **all** failures by the preceding argument, using the sparse version of (B2). This proves $F_V(B)\ll_c B^{-c}$ for every $c<\delta_0$, including the vanishing used in (1). The same count on a single simple path proves summability of its reciprocal series. Indeed from each state in $[w,2w)$ run stages until failure or reaching $\le\sqrt w$. There are $O(w^{1-\delta_0}+\sqrt w)$ possible terminal states and each accounts for $O(\log^2w)$ positions on that path. A repeated shortcut state would repeat the subsequent odd state.

**[H] Finite sufficient test.** Replace the horizon $m$ by $\max(m,\lceil B^\tau\rceil)$ and drop the permanent condition in the upper bound. The same proof works with $t\le B^\tau$, $L=O(B^{2\tau})$ for $0<\tau<1/2$. The part above $B^{21}$ still uses the short horizon. Consequently it would suffice to prove that for each $\sigma,\epsilon>0$ only $O_{\sigma,\epsilon}(w^\epsilon)$ starts per octave avoid the half-slope drop for $\lfloor w^\sigma\rfloor$ steps. Take $\sigma=\tau/21$ and then $\tau,\epsilon$ arbitrarily small. No such count is proved. Unlike the exact criterion (5), this test involves no infinite continuation.

## 4. First-landing spikes and the sparse controls

### 4.1. A sharp count for bounded reverse paths

**[P]** A reverse path from $y$ has $v_0=y$, $v_j=(2^{e_j}v_{j-1}-d)/3$. Write $s_j=\sum_{i\le j}e_i$, $W_j=3^j2^{-s_j}$, $B_j=\frac13\sum_{i=1}^j W_i$. Then $y=W_jv_j+dB_j$. For $Y=3^n$ count odd $y\in[Y,3Y)$ admitting $n$ such steps with $y<v_j\le Cy$ throughout. For each fixed $C>1$ the count is $O_C(Y^{1-\delta_0})$. Conversely for every $\epsilon>0$ some fixed $C$ gives at least $Y^{1-\delta_0-\epsilon}$ such $y$ for infinitely many $n$. Every one satisfies
$$
 \nu_y(y)\ge \frac{(n-1)c_*}{Cy}.                                  \tag{6}
$$

Indeed $W_n=(y/v_n)\prod_{i=1}^n(1+d/(3v_i))^{-1}$, so $s_n=n\lambda+O_C(1)$. For each composition of the total the congruence $y\equiv dB_n\bmod3^n$ allows just one odd representative in the interval. The binomial composition count gives the upper bound. For the lower bound take $n=1+tL$, $L$ a large fixed integer, first gap $2L+5$, and then $t$ blocks of $L$ positive gaps. In block $i$ take any composition of $\lceil iL\lambda\rceil-\lceil(i-1)L\lambda\rceil$. At block boundaries the excess $s_j-j\lambda$ is between $2L+3$ and $2L+5$. Inside a block it changes by at most $2L$, hence $2^{-5L-10}\le W_j\le1/4$. The representative just constructed has integral odd inverses throughout by prefix reduction, and lies at the base of such a path with $C=2^{5L+11}$ since $B_j\le n/12$. With $s_n$ fixed, $v_n$ ranges over $O_L(n)$ integers per $y$. Each determines its word, so multiplicity costs only $O_L(n)$. There are at least $\binom{\lfloor L\lambda\rfloor-1}{L-1}^t$ words. Stirling's formula gives limiting exponent $H_2(1/\lambda)$ as $L\to\infty$. Finally the $v_j$ for $1\le j<n$ are units and distinct by their first landing times. First arrivals at any of them through $Cy$ yield $Z_y=y$. This proves (6). **[R]** These are large atoms on the true map even if all orbits eventually reach 1. A lower bound for $F_d(y-1)$ from such an atom needs $m(y)=y$.

### 4.2. The polynomial rays

**[P] Ray lemma.** Suppose a map changes only arrows along a distinct ray of odd units $r_j$ with $c G_j\le r_j\le C G_j$, $G_j=(1+j/J)^{32}$ for fixed $c,C,J>0$. Take $L=\lceil 3CB/c\rceil$. There are $\gg B^{1/32}$ distinct ray targets with $2B/c\le G_j\le3B/c$. First true landing through $L$ at any of them forces an edited miss of $B$. An earlier ray hit would itself have height above $L$, so its entire edited future stays above $B$ by monotonicity of $G_j$. Therefore
$$
 F_V(B)\gg_V B^{-31/32},\qquad
 \nu(C_R)\ge c_*\,\sup_{L\ge1}\frac{\#\{j:r_j\le L\}}{L}.              \tag{7}
$$
The second assertion uses only that a true ray hit implies edited entry to the escaping component. It concerns a total share, whereas the first concerns the tail inside that component.

**[P][C] Controller hypotheses.** The four specifications are those of Wave 204 §6.1. For clarity the checks needed here are given below. Let $W_j=3^j2^{-\sum_{i<j}a_i}$ along the edited path. The bounds are $2^{-l}G_j\le W_j\le 2^uG_j$.

| Rule | $r_0$ | $J$ | $(l,u)$ | largest allowed $d$ | cap on $a$ |
|---|---:|---:|---:|---:|---:|
| 28b | $12\cdot2^{80}+1$ | 128 | $(0,1)$ | 47 | 2 |
| 28c P2 | $2^{161}-1$ | 512 | $(1,21)$ | 37 | 2 |
| 28c P3 | $2^{161}-1$ | 512 | $(1,21)$ | 37 | 3 |
| 28d | $2^{2048}+3$ | $2^{30}$ | $(110,1560)$ | 37 | 7 |

**[P]** Since $r_j/W_j=r_0+\sum_{i<j} d_i/(3W_i)$, this proves the growth estimates. For distinctness use Wave 41’s theorem <code>distToInt_mul_log2_three_ge_pow_nine</code>, namely $\|h\lambda\|\ge(2-\lambda)h^{-9}$ for positive integers $h$ (§1 of Wave 204). A repetition at distance $h$ forces $W_{i+h}<W_i$, hence $h<(2^{(l+u)/32}-1)(J+i)$. The same identity gives
$$
 \ln(4/3)\le h^9\ln(W_i/W_{i+h})
 \le d_{\max}2^l h^{10}/(3r_0G_i)<1/4 .
$$
For the last inequality use $h<J+i$ in the first three rows and $h<2^{64}(J+i)$ in the fourth. The integer comparisons are in the replay. This contradiction gives a static sparse map. The only imported Diophantine estimate in the report is used here.

**[P][C]** In 28b take successive differences of $\lfloor\log_2(3^j/G_j)\rfloor$ as letters. They are 1 or 2 since $3(128/129)^{32}>2$. Round the next scaled value strictly upwards to $5$ or $7\bmod12$ respectively. This gives offsets at most 47 and the displayed bounds. In 28c the actions add $6v$ to the true successor, $0\le v<2^{3-a}$. At returns to $3\bmod4$ boost below $W_j/G_j=512$ by 112 or 121, returning to the same class, or take the first contracting return in the certified table. The next letter can be selected as needed in a boost since the four outputs at 1 cover odd residues modulo 8 and two at 2 cover odd residues modulo 4. The replay covers all lifts modulo $4\cdot2^s$ for the indicated total $s$, since the remaining modulus after a letter is divided by $2^a$. The P2 and P3 tables have 26,020 and 69 witnesses. They give $2^s>3^k$ with length $k\le17$, or $3s\ge5k$ with $k\le7,s\le12$, respectively. The boost multiplier $27/16$ beats $(515/512)^{32}$. Contraction prefixes have multiplier at least $(3/4)^{17}$ or $81/4096$ (use the cap up to four steps, the total thereafter). Either times 512 exceeds $(529/512)^{32}$. Thus boundary ratios stay between 1 and 1024 and the prefix bound follows from $(3/2)^{17}1024<2^{21}$.

**[P][C]** In 28d the additional action is $+18$ at letter 1. For each odd residue modulo $2^{18}$ a chosen action at $a\le7$ has precisely the lifts of its output modulo $2^{18-a}$. The finite recursion retains the larger of stopping value and the maximum over actions of reward plus worst successor value, for 20 steps. Start with zero at anchors $3\bmod4$ and minus infinity elsewhere, deleting nonpositive anchors alternately under rewards $100a-159$ and $158-100a$ until stable. All lifts are checked. There are 65,096 anchors including 3. The certified return scores are at least 5 and 644 respectively. Expand below the controller's log-ratio threshold in $\{512,1536\}$ and contract otherwise. Since $1.58<\lambda<1.59$ and $\log_2 G$ changes by less than one per return, expansion increases the log ratio by between 5 and 12 and contraction decreases it by between $1/20$ and 110. The boundary stays in $[0,1548]$, giving the prefix bounds shown. In both fed controls the bits concatenate binary words by length then lexicographically, with leading zeros. In 28d the index is $\lfloor j/2^{20}\rfloor$ at a return. The offset change 36 preserves the actual first valuation and is divisible by 9. Inverting the edited edge with the true inverse shifts the reconstructed input by 12, leaving the preceding inverse integral too. Thus the actual first letter and all true inverse tests through length two ($F_1,B_2$) pass globally.

**[P]** The 28b/c/d basin of 1 still has positive mass. From each $y\equiv1\bmod3$ take the two even $e$ in $[8,18]$ with $2^e y\equiv4\bmod9$. Both parents are $1\bmod12$ and avoid the rays by their valuation or residue (the 28b seed has true valuation 2). At depth $j$ the $2^j$ vertices are distinct and below $2^{18j}$. To see why this suffices without a uniform edited atom assumption, take first hits through $L=2^{18j}$ of these targets in the true map. Their mass is $\ge c_*2^j/L$. A hit of any ray vertex above $L$ on the way would spoil the transfer. The protected version of the inverse count is justified in §4.4 below.

### 4.3. Even logarithmic support does not give a uniform endpoint

**[P]** For $d=1$ prescribe $s_i=1+\lceil i\lambda\rceil$ for $1\le i\le n$. Then $1/4<W_i<1/2$, $B_i<n/6$ for $i\le n$, and any sufficiently large odd $y\equiv B_n\bmod3^n$ has $y<v_i\le5y$. These roots are $5\bmod6$ because $e_1=3$. Making such a $y\asymp3^n$ the first vertex of a strictly growing edited ray with letter 1 already disproves a uniform upper bound $O(1/r_0)$ on component shares, by (6) and the true-hit argument. The rays can all have at most two vertices per octave.

One fixed ray works for the no-landing endpoint. Start at 11 and allow as successors all $z\equiv5\bmod6$ with $3x/2<z<3x/2+24$. These four choices give $1\le2z-3x\le47$, congruent to 1 modulo 6. The reachable set after each step is a contiguous progression of mesh 6 because adjacent input intervals shift by 9 and overlap. Its diameter satisfies $D'\ge3D/2+12$. Concatenate blocks of lengths $4n$, $n=1,2,4,\ldots$. At the end of each block the diameter is at least $24((3/2)^{4n}-1)>2\cdot3^n$, so we can select the prescribed root congruence. Choose a witnessing path for each block. The resulting vertices increase geometrically and the chosen roots satisfy $\log y\asymp n$. For each, true first landing at $y$ through $y$ forces an edited miss at $y-1$ even in case of earlier interception. Hence $\limsup B F_V(B)/\log B>0$ with just $O(\log X)$ edits. This also locates the problem with a purported uniform first-landing upper bound of order $1/B$.

### 4.4. Protection at a sparse set

**[P]** We supply the needed variant of A.3. For fixed $0<\theta<1$, take the number of blocks per doubling there to be $J'\ge100$ so large that $(1-\theta)(J'/10-3)>7$. All constants may now depend on $J'$. Increase $C$ for the finitely many initial blocks and choose $N$ sufficiently large for the summable histogram errors. The same estimates hold with $s_i\ge J'(b_i-b_0)$ and $s_i\le 2J'b_i$. For any $y\le L$ the chosen one-step seed $M$ is between $40CL$ and $C'L$ for fixed $C'$. For any set $Y$ of odd unit targets through $L$ and marks $D$ above $L$ with $O(X^{1/32})$ elements through $X$, the resulting lower bound for first hits avoiding all marks is
$$
 \frac{1}{L}\left(c'|Y|-C''\sum_{v\in D}(L/v)^\theta\right).              \tag{8}
$$
Indeed a mark on a constructed history determines its unique target, seed and depth up to that mark by the first-hit condition. For a mark in a block of size $b$, discard restrictions through the rest of that block. Its prefix weight relative to the seed is $\le 2M/v$ by the offset bound. Suffix sums cost at most $\sum_{j=0}^{3b}3^j$, and the next histogram test costs at most $2^{2b}$. This applies also to a terminal block of length at most $3b$, with terminal test 1. Thus the removed weight at that stage is $\ll(M/v)2^{7b}$. For $b\ge2b_0$ one has $v\gg L2^{(J'/10-3)b}$ by the earlier complete blocks. For initial blocks absorb the bounded factor into the constant, and charge a seed mark by a constant. These charges are $\ll(L/v)^\theta$. Telescope the histogram comparisons after removing marked histories at each stage. The error bound applies unchanged to every subfamily since its nonnegative histogram is dominated by the old one. Marks in the fixed initial segment up to $N$ cost a fixed constant each, and vertices there have $v\ll L$ with fixed implied constant. The harmonic sum over terminal depths now gives (8) by the proof of A.3, using the two bounds on $M/L$. The avoidance event has a density by (B1)–(B2) since its only extra defects are sparse.

For $O(X^{1/32})$ marks take $\theta>1/32$. The charge in parentheses is $O(L^{1/32})$ by dyadic summation. Since $1/18>1/32$, the binary trees in §4.2 suffice. The same argument applies to any fixed root admitting such an unedited tree, adjusting $L$ by a constant factor. Consequently (7) is compatible with $0<\nu(C_R)<1$.

## 5. Three ways to measure the frontier

### 5.1. A signed source that also works for negative offsets

**[P]** Work on positive odds. Let $a(x)=v_2(3x+d(x))$, $p_x=3x/(3x+d(x))$, $\ell_x=1-p_x$. Let $T_0$ push along $V$ with unit weight, and $P$ with weight $p_x$. Thus $Pf(y)=\sum_{Vx=y}p_x f(x)$. For a base offset $d$ set
$$
 r(x)=1/x,\quad f_j(x)=\rho_j(d^{-1}x),\quad j(x)=1+\lfloor\log_3 x\rfloor,
 \quad w(x)=f_{j(x)}(x)/x,\qquad Q=T_0 w-w,\quad q=Pw-w .
$$
Here $\rho_j(v)=3^j\Pr(B_j\equiv v\bmod3^j)$ uses the independent inverse gaps of Appendix A, $\rho_0=1$, and $d^{-1}$ is a ternary inverse. We have $\|f_j\|_\infty\le2^j$ since the permitted inverse exponents have one parity and $\sum_{e\ {\rm odd}}3\cdot2^{-e}=2$, with a smaller sum for even exponents. The base offset for sparse maps is 1. Both $Q$ and $q$ belong to $\ell^1$. For any indicator $f$ constant along arrows except at $O(X^{1/32})$ inputs through $X$,
$$
 \boxed{\alpha_0\,\nu(f)=\sum_x Q(x)f(x)+
                  \sum_x w(x)(f(x)-f(Vx)).}                       \tag{9}
$$
In particular $\alpha_0\nu(C)=\sum_C Q$ for any component union. This expression needs no sign assumption on $d$. Using a positive-discount interpretation for $3x-1$ would give the wrong sign.

**[P] Summability and an effective cutoff.** Write $i(x)=j(x)-1$, $\Delta_k=f_k-f_{k-1}$. On a true arrow to $y$ compare $p_x w(x)$ with $f_{i(y)}(x)/(x+d/3)$. The latter terms sum to $w(y)$ by the one-step ternary recurrence, except for the formal parent $-1$ at $d=5,y=1,e=1$, which must be deleted. Indeed $p_x/x=3/(2^e y)$. For $y>3^K$, $K\ge R_*^2$, this exception is absent and $i(x)\ge i(y)-1$. The residual differences use only $k\ge K+1$, with $x$ on shell $i\ge k-1$ and $y<3^k$. For $k-1\le i\le3k$ the sum of $|\Delta_k(x)|/x$ per shell is at most $8 k^{-8}$ by whole periods and (A2). For $i>3k$ the condition $2^{a(x)}\ge 2\cdot3^{i-k}$ selects at most $3^k+1$ inputs per shell by a single congruence, and $|\Delta_k|\le2^{k+1}$. Since $p_x\le3/2$, summing both ranges gives
$$
 \sum_{y>3^K}|q(y)|\le100 K^{-6}\quad\text{for constant offsets}.   \tag{10}
$$
Also $w(x)\le2x^{-\kappa}$ with $\kappa=1-\log_3 2>1/3$, and $|\ell_x|\ll1/x$, so $Q-q=T_0(\ell w)$ is summable. On the same tail for true arrows $x>3^{K-1}$, this additional cost is at most $100\cdot3^{-\kappa(K-1)}$. Each edit changes either source by $\ll w(x)$ in norm, summable by $\kappa>1/32$. Every finite target has a finite incoming sum because there are boundedly many parents per exponent, growing geometrically.

**[P] Normalization.** Sum the right side of (9) through $X$. The surviving terms are $w(x)f(Vx)(\mathbf1_{Vx\le X}-\mathbf1_{x\le X})$. Replacing $f(Vx)$ by $f(x)$ and edited arrows by true arrows costs $o(1)$ by absolute summability on defects and edits. For fixed letter $e$ the oriented interval is $(X,(2^eX-d)/3]$, negative for $e=1$. On that progression and in any fixed ternary cell, the proportion with label 1 tends to $\nu(f)$. Indeed the image runs through one odd cell to one higher ternary precision, and the labels coincide except at negligible defects. For the labels used here these defects are finite or sparse. (B1) and octave summation give the cumulative comparison, hence comparison on any fixed ratio interval. Replacing the variable density in $w$ by $f_m$ for fixed large $m$ costs $O_e(\sum_{k>m}\|\Delta_k\|_1)$ by covering the finitely many shells with periods, since $k\le i+1$. Partial summation and the mean one of $f_m$ give $\nu(f)2^{-e-1}\ln(2^e/3)$.

For the tail in $e$, on shell $i$ first replace by $f_{\lfloor i/2\rfloor}$. Over the union of all crossing classes the cost is $O(i^{-7})$ per sufficiently large shell by (A2). The retained density costs $O(2^{-e}+3^{-i/2})$ per shell and letter by counting the dyadic progression in each ternary cell. There are $O(e+1)$ crossing shells per letter and $O(i+1)$ possible letters per shell. All crossing inputs are $\gg X$. Thus the discarded tail costs $O(\sum_{e>E}(e+1)2^{-e})+o(1)$. Sum the fixed-letter limits to get $\alpha_0\nu(f)$. The assertion about defects in (9) is needed only for the finite and sparse cases.

**[P] Exact rational height cuts.** To specify the normalization of the flux, define
$$
 \Phi_{M,n}(C)=\sum_{x\in C}\frac{p_x f_n(x)}x
                   (\mathbf1_{Vx\le M}-\mathbf1_{x\le M}).         \tag{11}
$$
The signs mean inward less outward. On a constant-offset map this is the finite rational sum
$$
 \sum_{\substack{y\le M\\y\in C}}
 \frac{ f_{n+1}(y)-p_y f_n(y)}{y}
 -\mathbf1_{d=5,\,1\in C}\tfrac32 f_n(-1).
$$
Membership in a finite cutoff may of course be undecided. All parents of a member belong to the same component. The subtraction removes exactly the negative formal parent. For $M=3^K$, $n=K\ge R_*^2$ one has the numerical enclosure
$$
 |\Phi_{3^K,K}(C)-\alpha_0\nu(C)|\le 1000 K^{-6}.                 \tag{12}
$$
Indeed the undiscounted cut with $w$ is the partial sum of $Q$. Use (10) and the loss tail to replace it by the discounted cut. On the outward crossing $i=K-1$ except possibly $x=3^K$, where both profiles vanish. On the inward crossing at $x>M$ the replacement uses $\Delta_k$ for $k\ge K+1$, $i\ge k-1$, $y\le3^K<3^k$. The estimates for (10) apply again. This proves (12). For sparse perturbations the limit still holds with an additional error $O_V(M^{1/32-\kappa})$ from crossing edits, using $f_K\le 2^K$ and $x\gg M$. This is a convergent enclosure only when cut membership is known or unresolved terms are enclosed separately. It gives no small certified error at precision 7.

### 5.2. The positive current on a complete inverse frontier

**[P]** Fix a cycle $\Gamma$, let $L_n$ be all odd starts at exact first distance $n$ from it, $L_0=\Gamma$, and $\mathcal T=\bigcup_n L_n$. For transient $y$ let $A_y$ consist of odd starts ever hitting $y$ and put $h(y)=\alpha_0\nu(A_y)$. Then for every $n\ge1$
$$
 \boxed{\sum_{y\in L_n}h(y)=\alpha_0\nu(\mathcal T),\qquad
        \sum_{y\in L_{n+1}}w(y)=\sum_{x\in\bigcup_{j=0}^n L_j}Q(x)
                 \longrightarrow\alpha_0\nu(\mathcal T).}           \tag{13}
$$
Indeed $T_0w=w+Q$ implies inductively that $w$ has finite mass on every layer. The second equality follows by cancellation, since a cycle maps into itself. For transient $y$, (9) gives $h(y)=w(y)+\sum_{A_y}Q$. The $A_y$ at level $n$ partition the part of $\mathcal T$ at depth at least $n$. Sum this equality using absolute summability of $Q$ and the second equality at $n-1$. This proves the first equality without presupposing countable additivity of natural density on transient subtrees. The same argument gives $h(y)=\sum_{Vx=y}h(x)$ for transient $y$. The current at the cycle is the sum over all **external** parents. In particular it is their total arrival mass, without a factor proportional to the duration of repeated circulation.

### 5.3. Discounted loss and a permanent last exit

**[P]** In this subsection use positive offsets ($+1,+5$ or the sparse class). Put $H_m=P^m r$ and $p_\infty(x)=\prod_{i\ge0}p_{V^i x}$. Then
$$
 H=\lim_m H_m=w+\sum_{i\ge0}P^i q,\qquad PH=H,\qquad
 \sum_x\ell_x|H_m(x)-H(x)|\to0 .                                  \tag{14}
$$
For completeness, set $E_j=\mathbf1_{x\ge3^j}\Delta_{j+1}(x)/x$, so $w=r+\sum_{j\ge0}E_j$. Put $q_0=Pr-r-E_0$ and $q_{j+1}=PE_j-E_{j+1}$. The uncut differences on true arrows map exactly to the next difference, except at $y=1$ for $d=5$. For the cut comparison this exception is outside $y\ge3^{j+1}$. Inputs $x<3^j$ cannot map that high for $j\ge1$, and the case $j=0$ has no such input. The remaining true error has $x\ge3^j$, $y<3^{j+1}$ and is summable in $j$ by the same two shell ranges as (10) at $k=j+1$. The initial packet is supported at the phantom correction for unedited maps. Edits cost $O_V(2^j3^{-31j/32})$ for $j\ge0$, plus a summable initial reciprocal weight. Thus $\sum\|q_j\|_1<\infty$ and $q=\sum q_j$, using $\sum_j|E_j(x)|\ll x^{-\kappa}$ to interchange at each target.

By induction $H_{m+1}-H_m=E_m+\sum_{j=0}^m P^{m-j}q_j$. A unit source visits $y$ with total discounted weight at most $1/\ell_y$ by paying at every departure. The total loss from a unit source is at most one by telescoping, and $\sum_m\sum_x\ell_x|E_m(x)|\ll\sum_m(2/3)^m$. These bounds give (14), including the stationary equation by absolute convergence of the pushed source series. Thus the source representation is valid even with a nontrivial escape term.

For component unions $C$ put $S_C=\sum_C\ell_x H(x)$ and $\mu_C=\sum_C q(x)p_\infty(x)$. By telescoping each source,
$$
 S_C+\mu_C=\sum_C(\ell_x w(x)+q(x))=\alpha_0\nu(C).
$$
On cycles $p_\infty=0$ throughout the basin. On an escaping component $H(y_j)\to\mu_C$ along any representative escaping path. Indeed each source in that component visits all sufficiently late $y_j$ exactly once with weight tending to its surviving product, and $w(y_j)\to0$. Apply dominated convergence to $q$. Thus $\mu_C\ge0$. It is positive if the escape has positive share, since otherwise some $H(z)>0$ by the split, and $H(Vx)\ge p_x H(x)$ would propagate it to infinity with a positive product by the reciprocal bound in §3. Conversely a zero share forces both terms zero.

**[P] New cancellation at the floor.** With $\mu=\sum_C\mu_C$ over all components define the current of permanent last exits by
$$
 J_B=\sum_{\substack{x\le B\\Vx\in N_B}}p_x H(x).
$$
Then
$$
 \boxed{\alpha_0 F_V(B)=S_{N_B}+\mu-J_B,\qquad J_B\longrightarrow\mu .} \tag{15}
$$
To prove it set $I=\{x\le B: Vx\in N_B\}$. Since $N_B$ is forward closed, each path from outside either never enters or crosses once from $I$. Write $D(z)$ for the product up to and including that crossing, zero if none. In the source expansion of loss on $N_B$, a source inside contributes $1-p_\infty(z)$, one outside contributes $D(z)-p_\infty(z)$, since every escape eventually stays above $B$ and all other products vanish. The source expansion of $J_B$ has the same $D(z)$ for outside sources, zero inside. Subtract to obtain
$$
 S_{N_B}+\mu-J_B=\sum_{N_B}(\ell w+q)-\sum_{I}p_x w(x).
$$
This equals (9) for $f=\mathbf1_{N_B}$ by $Q=q+T_0(\ell w)$. The limit follows by summability of loss and §3. In particular replacing $J_B$ by zero on a positive-density escape gives a spurious positive limiting tail.

For any transient $y$, the same calculation on the backward closed $A_y$ gives
$$
 h(y)=H(y)+\sum_{x\in A_y\setminus\{y\}}\ell_x H(x).             \tag{16}
$$
Each source there pays its loss until reaching $y$, then contributes its remaining weight to $H(y)$. Other sources do not enter. The $w$ terms combine by $\sum_{A_y}Q=\sum_{A_y}(q+\ell w)-\ell_yw(y)$. Equations (13) and (16) identify the loss missing from the bare sum of stationary weights across the frontier.

### 5.4. An analytic distinction between finitely many cycles and a unique cycle

**[P]** For the true map and unedited $+5$,
$$
 H(x)\to0\ (x\to\infty)\quad\Longleftrightarrow\quad F_d(B)=o(1/B).       \tag{17}
$$
First, $H(y)\ge c_*/y$ for **every odd unit**. Use the seed of A.3 with floor $y$. At all sufficiently large depths the retained inverse mass is at least $1/2$ after the seed. Multiplying by the seed weight $3/2^e$ and dividing by $y$ gives $H(y)\ge3/(2(3M+d))\ge c_*/y$. The identity used here follows from $p_x/x=3/(2^e Vx)$ on actual arrows. It also gives $H(y)\gg_C n/y$ at the roots in (6). At a common large depth $N$, take the A.3 families of first hits through $Cy$ to $v_j$ at depth $N-j$, then append the $j$ arrows to $y$. Each contributes $\gg c_* /(Cy)$ after multiplication by the intervening discount, which is bounded below since $v_i>y\ge3^n$. The sources are disjoint by the first hit through $Cy$. Thus a uniform $H(y)=O(1/y)$ is false.

Every true escaping component has positive share by A.3 applied to a unit in it. It therefore has positive limiting $H$. If there are infinitely many cycles, choose a minimum-$H$ vertex $y$ on each, its cycle predecessor $t$, and the outside unit parent $u$ from (3). Then
$$
 (1-p_t)H(y)\ge p_u H(u)\ge c_*/(600y),
 \qquad 1-p_t=d/(2^{a(t)}y).
$$
This gives a uniform positive lower bound along an unbounded sequence. Conversely if all paths enter finitely many cycles, all large $y$ are transient. In (14) each fixed source visits only finitely many distinct vertices and contributes at most its absolute weight to any transient target. Dominated convergence gives $H(y)\to0$. Apply (4).

For the true map $H_m(y)=\rho_m(y)/y$ exactly. The growing tests in Wave 204 are
$$
 D_m=\sum_{\substack{x\le m,\ x\ {\rm odd}\\
            U_1^j x=1\ {\rm for\ some}\ 0\le j\le m}}
                \frac{\rho_m(x)}{x(3x+1)}.
$$
Loss-norm convergence (14) and dominated convergence on the limiting loss give
$$
 \lim D_m=\alpha_0p=\sum_{y\in L_n}h(y)\quad(n\ge1,\ \Gamma=\{1\}).
$$
**[P] Precise remaining conditions.** The deficit is the sum of all off-tree losses plus $\mu$, divided by $\alpha_0$. Hence on the true map $p=1$ iff $H$ vanishes at infinity **and** 1 is the only cycle. A strictly positive stationary loss on every unit, plus zero off-tree loss, already suffices because every exception has a unit successor. In particular upper logarithmic density one suffices by partial summation from natural density and the least-exception argument. Neither (17) alone nor total conservation tests uniqueness. For example the entire $3x+5$ stratum divisible by 5 is exactly a rescaled true map with $\nu(C_5)=p/5$ and $H_{+5}(5x)=H_{+1}(x)/5$. Divisibility by 5 is preserved in both directions and the discounts agree. The other five displayed cycles have positive shares regardless of what happens on that stratum.

**[R] Scope of the obstruction.** No argument using only properties shared by the positive-density escaping controls can force $p=1$. This includes their fixed-depth spatial transfer limits, the scalar and component conservation equations, the first valuation and two-step inverse tests together. For fixed depth, replacing edited arrows costs zero limiting spatial mean: expand at the first changed arrow with base incoming density at most $2^n$ at fixed depth $n$. On inputs $\le X$ the cost in the summed density is $O_n(X^{1/32})$, and above $X$ use the continuing multiplier at most $X/x$ to get the same bound. This also gives summable errors on $X=2\cdot3^n$ using $O(2^n X^{1/32})$, since in the expansion the remaining factors are at most $(3/2)^i$ after $i$ further edges and the incoming bound is $2^{n-1-i}$. The full transfer operator on individual integers does encode the map, so an impossibility claim about **every** transfer invariant would be unjustified. The missing information in the common properties is global exclusion of other recurrent or escaping mass, and for pointwise conclusions, exclusion of invisible components.

## 6. A one-sided certificate with no unknown basin labels

**[P] Theorem.** Let $\Gamma$ be any known cycle. Kill mass on departure from $\Gamma$, with no other discount. In formulas $Ku(y)=\sum_{Vx=y,\,x\notin\Gamma}u(x)$. For nonnegative $u$ equal to $w$ off a finite set put
$$
 \mathcal D_\Gamma(u)=\sum_{y\in\Gamma}u(y)-\sum_y(u(y)-Ku(y))_+ .
$$
For every tripling map in the scope of (9),
$$
 \boxed{\alpha_0\nu(\mathcal T)=
   \sup_{\substack{u\ge0,\ u-w\ {\rm finitely\ supported}\\
                   u\ {\rm rational\ valued}}}\mathcal D_\Gamma(u).}       \tag{18}
$$
This uses the actual inverse arrows and a penalty over **all** vertices. It requires no decision about membership outside the cycle. On the constant-offset maps each trial can be certified from below to any prescribed rational tolerance. In particular on the true map with $\Gamma=\{1\}$ the supremum is also the limit of $D_m$.

**[P] Proof.** Put $b=Kw-w=Q-T_0(\mathbf1_\Gamma w)\in\ell^1$. For any such $u$, summing $Ku-u$ over the basin gives $\alpha_0\nu(\mathcal T)-\sum_\Gamma u$ by (9) and absolute summation of the finite change. This proves the lower-certificate inequality, also for nonnegative $u$ with $u-w\in\ell^1$.

For sharpness let $u_N=N^{-1}\sum_{i=0}^{N-1}K^i w$. This is well defined, since $K^i w-w=\sum_{j<i}K^j b$ is summable for fixed $i$. The mass of $K^i w$ on $\Gamma$ is exactly $w(L_i)$, which tends to $\alpha_0\nu(\mathcal T)$ by (13). It remains to prove
$$
 \left\|\left(N^{-1}\sum_{i<N}K^i b\right)_-\right\|_1\longrightarrow0 .
$$
On the basin each point mass is eventually killed, so dominated convergence applies to the summable source. In another component $C$, choose any $z\in C$. The averages of two point masses in $C$ differ in $\ell^1$ by $o(1)$, since their deterministic paths meet after possibly different finite delays, leaving only boundedly many unmatched terms. Therefore the averaged signed source there differs in norm by $o(1)$ from the average of $b(C)\mathbf1_{\{z\}}$, by domination by $2|b(x)|$ termwise. But $b(C)=Q(C)=\alpha_0\nu(C)\ge0$. Sum over components by domination by $\sum_C\|b|_C\|_1$. This argument is why unsynchronized arrival times, including escape along a common tail, cause no residual negative penalty. Finally $\mathcal D_\Gamma$ changes by at most $3\|u-v\|_1$ for summable differences since $K$ is an $\ell^1$ contraction. Each $w(y)$ is rational by the finite geometric recurrence in §7.2. Restore $w$ outside a large finite set and approximate the remaining entries by nonnegative rationals. This proves (18).

**[P] Finite evaluation.** In a constant-offset map choose $J\ge R_*^2$ with $3^J$ above $\Gamma$, all changed inputs and all their images. The penalty omitted beyond $3^J$ is at most $200J^{-6}$ by (10) and the stated bound on $Q-q$. At each $y\le3^J$ sum only parents $x\le T$ with $T$ above all modifications. This overcharges the penalty, hence gives a lower certificate after subtracting the tail allowance. The individual incoming error is at most $20T^{-1/3}$, since the possible positive parents grow by at least $3/2$ from exponent to exponent and $w(x)\le2x^{-1/3}$. The constant follows from $2/(1-(2/3)^{1/3})<20$. The total gap is at most $200J^{-6}+20\cdot3^J T^{-1/3}$, so finite rational computations suffice in principle. Enumerating trials and tolerances and taking running maxima gives increasing lower approximations. For conversion to shares use upper rational bounds for $\alpha_0$, e.g. the alternating series at $1/3$, and take the maximum with zero. The cutoff in this proof is enormous. No practical convergence time or unconditional matching upper algorithm follows. If the union of cyclic basins has density one, an upper algorithm follows conditionally by enumerating all other cycles and subtracting finite sums of their lower bounds from one. Total variation convergence on component labels in Appendix B ensures the complement estimates then converge.

**[P] What must still be won.** For the true map it suffices to exhibit trials whose mass at 1 minus their negative penalty approaches $\alpha_0$. This is necessary as well. Setting $u$ to zero outside a finite set cannot work since then $\sum_y(u-Ku)=\sum_\Gamma u$. The prescribed nonzero tail supplies the inward current. The same duality applied to the other control cycles gives only their separate shares. For positive offsets there is also a monotone stationary frontier for which this proof gives no effective evaluation
$$
 \sum_{y\in L_n}H(y)=\alpha_0\nu(\mathcal T)-
           \sum_{j>n}\sum_{x\in L_j}\ell_x H(x)\ \uparrow\ \alpha_0\nu(\mathcal T)
 \qquad(n\ge1),
$$
by summing (16) and using (13). This identifies the exact loss behind the frontier. The rational diagonal $D_m$ has no such monotonicity.

## 7. What determines the control shares?

### 7.1. Rigorous intervals and exact comparison thresholds

**[P][C]** For a listed cycle with minimum $a$ let $n_a$ be the number of odd units through 65,536 reaching it. Set
$$
 b_a=c_*\max(1/a,n_a/65536).
$$
Every minimum in this table is a unit. By A.3, using either the root alone or the entire verified target set, and by (13),
$$
 b_a\ \le\ \nu(C_a)=\alpha_0^{-1}\sum_{y\in L_1(a)} h(y)
 \ \le\ D-\sum_{\substack{a'\in G\\a'\ne a}} b_{a'} .              \tag{19}
$$
Here $G=\{1,5,17\}$ and $D=1$ for minus one. For the true map take $G=\{1\}$ and $D=1$. For plus five take $G=\{1,19,23,187,347\}$ and $D=4/5$. The remaining share $\nu(C_5)=p/5$ lies in $[c_*/5,1/5]$. No exhaustion of all cycles is assumed. The first inequality uses the larger of the two bounds, since the hitting events need not be disjoint across floors. The second uses disjoint inverse trees and the invariant multiples-of-five stratum. These are unconditional numerical intervals, too wide to order the limiting shares.

**[C]** The basin totals and parent counts use precisely $2^{22}$ all-start inputs. The last column lists the two most frequent external parents and the number of starts whose **last odd state before first cycle entry** was that parent. Starts already on the cycle after stripping twos have no external parent. The $n_a$ column alone uses the smaller unit census.

| Offset | $a$ | $n_a$ | All starts in basin | Two largest parent counts |
|---|---:|---:|---:|---|
| $+1$ | 1 | 21845 | 4194304 | 5=3934630, 341=158157 |
| $-1$ | 1 | 7336 | 1375171 | 43=791333, 11=560789 |
| $-1$ | 5 | 7022 | 1359129 | 19=829827, 1195=219294 |
| $-1$ | 17 | 7487 | 1460004 | 163=803835, 23=192446 |
| $+5$ | 1 | 3102 | 590036 | 41=461112, 169=106894 |
| $+5$ | 5 | 4369 | 838860 | 25=786721, 1705=31812 |
| $+5$ | 19 | 10887 | 2085957 | 11=1901107, 329=64228 |
| $+5$ | 23 | 2021 | 388841 | 121=213789, 97=51024 |
| $+5$ | 187 | 682 | 135939 | 4369=58865, 497=14625 |
| $+5$ | 347 | 784 | 154671 | 443=68049, 1441=18335 |

**[P][C]** This decomposition explains the *observed* differences. With $+5$, the one branch $11\to19$ alone accounts for 1,901,107 starts, more than triple the entire 1-basin sample. Even though $1$ has a short cycle, the positive external parents there are $(2^{2j+1}-5)/3$ with $j\ge2$, beginning at 9 (a nonunit with no incoming odd edges) and 41. The formal branch at $e=1$ is negative, and $e=3$ recirculates. The 19 and 23 cycles have the identical discounted return factor $27/32$, yet their external traffic differs by more than a factor of five in this sample. Likewise the two long cycles have equal return factor $3^{17}/2^{27}$. If $I_y$ is the external discounted input at cycle vertex $y$, the stationary recurrence is $H(y)=I_y+p_t H(t)$ for the cycle predecessor $t$. Iterating one turn divides the appropriately discounted external sum by $1-\prod_{\Gamma}p_t$. Summing around the cycle gives $\sum_\Gamma\ell_yH(y)=\sum_\Gamma I_y$. Recirculation supplies no extra share. The total share includes the transient loss in (16).

For $-1$, the largest branch of 17 trails that of 5 by 25,992. The rest of the 17 sample leads by 126,867, a net 100,875. Against 1, the first two branches trail by 355,841 while the residual counts lead by 440,674. Ranking by the strongest single branch would fail. All three return products exceed one ($3/2,9/8,2187/2048$). In fact $P^m r$ diverges at each cycle vertex by restricting to its cyclic inverse alone. This is why (13) uses the undiscounted current there.

**[H]** To infer the limiting $+5$ ranking from the branch 11 alone it would suffice to prove $h(11)>\sum_{L_1(1)}h$. For minus one, for example, put $R_a=\sum_{L_1(a)\setminus\{u_a\}}h$ with the displayed leading parent $u_a$. The exact threshold for 17 beating 5 is $R_{17}-R_5>h(19)-h(163)$. Neither comparison is certified by the counts. Nor is there a variable tending to infinity in the list of fixed control minima from which to infer a critical exponent. At floor 187 the $+5$ census gives 154,656 misses, even though 154,671 starts reach the 347-cycle. This checks the distinction in (1).

### 7.2. Computed height flux and stationary approximants

**[C]** In the order $m=1,\ldots,8$, the exact floors of $10^9D_m$ are
$$
 250000000,\ 285714285,\ 248017303,\ 231906843,\
 255822291,\ 247629622,\ 224125261,\ 202008903.
$$
**[R]** $D_1=1/4>\alpha_0$ already excludes using these as lower bounds for $\alpha_0 p$. A lower bound along an unbounded subsequence tending to $\alpha_0$ would suffice by (14). No finite value alone does.

**[C]** Replace 1 in the hit test by each listed minimum and use the actual signed loss $\ell_x H_8(x)$ through $x\le8$. In table order the floors after multiplying by $10^9$ are $(-18667399871,-94047688,0)$ for minus one and $(25344459,38728833,5300231,0,0,0)$ for plus five. The zeros illustrate the short horizon. The plus-five rule has a positive discount, so (14) proves convergence of the analogous diagonals as both cutoffs grow. The proof gives no such convergence for minus one.

**[C]** At height $M=131072$, input precision 7, columns I, O, net are independent rounded-down grid calculations in units $10^{-9}$ for (11). They have absolute error below two such units for unedited rows. $H_8$ entries are exact floors in the same units. Thin rows instead use a truncated $H_6$ and the error bounds below. The thin row labelled 0 is the escaping component, evaluated at 11 for the last column.

| Map | Root | I | O | Net | $H_m$ at root |
|---|---:|---:|---:|---:|---:|
| $+1$ | 1 | 245255449 | 101468837 | 143786611 | 774576661 |
| $-1$ | 1 | 81475903 | 34094699 | 47381204 | 37334799740 |
| $-1$ | 5 | 77693377 | 31511964 | 46181412 | 832874589 |
| $-1$ | 17 | 85988047 | 35767507 | 50220539 | 134642958 |
| $+5$ | 1 | 33961959 | 14128942 | 19833016 | 40551135 |
| $+5$ | 5 | 49047887 | 20327168 | 28720718 | 154915332 |
| $+5$ | 19 | 121781213 | 50739187 | 71042026 | 207862643 |
| $+5$ | 23 | 23186583 | 9611334 | 13575249 | 70970288 |
| $+5$ | 187 | 8183149 | 3162066 | 5021082 | 3059921 |
| $+5$ | 347 | 9030412 | 3400317 | 5630095 | 3219297 |
| thin | 1 | 32240881 | 13878235 | 18362645 | 503708198 |
| thin | 7 | 164026816 | 68164321 | 95862494 | 210303023 |
| thin | 19 | 48918110 | 19412888 | 29505222 | 116101377 |
| thin | 0 | 0 | 13391 | −13392 | 0 |

**[P][C] Error accounting.** The code solves $f_{k+1}(y)=(3/2)\mathbf1_{2y\equiv d\ (3)}f_k((2y-d)/3)+f_{k+1}(2y)/2$ around the full doubling orbit, with nonunits zero. Each table is stored with a common integer denominator. It checks the mean and projection to the preceding table. For $+5$ the missing negative parent removes $(3/2)f_{k-1}(-1)$ from the formal value at 1 at step $k$, propagated at factor $3/8$ thereafter. This is checked against direct inverse sums through exponent 22 at depth two with the geometric tail included. In (11) the incoming weight is the full push to all cut targets less the internal edges. Every positive summand uses a grid $2^{-80}$ and at most four grid units of error, with fewer than $10^7$ terms. Floors of net and separate flows may disagree by one in the displayed units. Direct crossing sums through exponent 20 are checked with an upper remainder $60\cdot2^7/2^{20}$ before display scaling, using $\sum_{y\le M}1/y<20$.

For thin-map corrections the code enumerates changed inputs through $T=2^{42}$. The set $S$ in §8 satisfies $S(X)\le128X^{1/32}$ by the ray bound $1+2\log_2 X$ and the tree bound $2X^{1/32}$. True preimages plus the ray give at most $8192 X^{1/32}$ edits through $X$ by summing over exponents. Hence the omitted edited reciprocal tail is at most $20000T^{-31/32}$ by dyadic summation. In (11) the two arrows together cost at most $2\cdot2^7$ times this quantity. In $H_6$ use the exact expansion $\sum_{i=0}^5P^i(P-A)A^{5-i}r$ for the difference from the true push $A^6r$. Omitted terms cost at most $2\sum_{i=0}^5 2^{5-i}$ times the reciprocal tail, as all forward discounts are at most one. Evaluated continuations stay below $100T$, below the second tree generation. Thus all thin entries have error below $10^{-5}$ in unscaled units. This loose bound includes the final rounding. The thin escape's **limiting** $H$ is zero by (14) and zero share.

For the four high rays, no orbit in the entire $2^{22}$ census reaches even their proved lower heights. At the cut, only omitted incoming terms could change the true row. For an input $>2^{80}$ the actual ray stays above the cut, and for each $y\le M$ the sum of $1/x$ from true parents above $2^{80}$ is $\le2/2^{80}$ by geometric growth. For $H_8$ use the same changed-edge expansion as in the thin case. To bound the reciprocal tail over ray inputs, use
$$
 \sum_{j\ge0}1/r_j\le 2^l(1+J/31)/r_0 .
$$
This follows by integral comparison with $1/G_j$. The expansion costs at most $2(2^8-1)$ times that bound per output, less than $10^{-17}$ in all four rows. The net cut changes by less than $10^{-15}$. This agreement at finite resolution coexists with the strictly positive ray mass in (7).

## 8. Control matrix and audit boundary

**[P] The thin example.** Start the ray at 11 and take $(3x+d)/2$ with $d$ the least positive residue of $22-3x\bmod24$. It stays $11\bmod12$ and grows at least geometrically. For generation $j$ attach two true parents to each vertex in generation $j-1$, starting at 11. Use the two smallest $e$ with $2^e y\equiv7\bmod9$ and $2^{32j}\le(2^e y-1)/3<2^{32j+13}$. There is one class modulo 6 and the interval of exponents has length greater than 12. The scale gap gives $e\ge2$, so the children are $1\bmod4$, $5\bmod6$, off the ray. Children are distinct by determinism. Let $S$ be the tree and ray. Outside $S$, divert any true arrow into $S$ by taking $d$ the least positive residue of $4-3x\bmod24$. Its image after two halvings is $1\bmod6$ and stays outside $S$. Keep the other true arrows. Exactly $S$ escapes along the specified ray, with count $\asymp X^{1/32}$ even after adjoining even starts by geometric summation. This construction also creates the fixed point 7 and the cycle $19\to29\to25\to19$. The safe trees of §4.2 work at 1, 7 and 19 since these roots are $1\bmod3$ outside $S$ and the children never enter $S$. Thus all three shares are positive. This control does **not** exhibit a density-one basin alongside escape. It exhibits zero loss and zero current on one escaping component.

**[P][C]** The finite miss column uses floor 347 and $2^{22}$ positive starts. For the quintuple map the cutoff is the first odd value $\ge2^{60}$, and the count records misses before termination or that cutoff. For the other integer rows the classifications are exact for those starts.

| Control | Finite misses | What remains valid and where the proposed inference fails |
|---|---:|---|
| $3x+1$ | 0 | (1)–(19) as applicable. Neither a finite census nor (15) excludes all other components. |
| $3x-1$ | 0 | The atom, tail and signed frontier proofs work. Negative loss and cyclic amplification invalidate (14) as a positive split. |
| $3x+5$ | 0 | Positive split holds after the real inverse correction. Six positive basins and an invariant stratum preclude uniqueness. |
| $5x+1$ | 3964710 | $5/(2^2-1)>1$ and $\ln(5/4)>0$. The contracting stage distribution fails. All-start net cut at precision 4 is $-111617374$ in displayed units. |
| 28b | 0 | (7) rules out every $c>31/32$. The first true valuation can change. |
| 28c P2 and P3 | 0 each | (7) still holds despite correct first letters. Second inverse tests fail. |
| 28d | 0 | Both local tests hold and (7) still applies. The offset can vary at letter 1. |
| Thin escape | 164 | Incoming diversions invalidate the ray-only argument. Exactly 295 starts in the escaping component. |
| Mod-768 | 4186249 | Every image is $5\bmod6$ and all later letters equal 1. Every trajectory escapes, $F(B)=1$ for fixed $B$. |
| Carry-free polynomial rule | Inapplicable | The polynomial shortcut over $\mathbb F_2[t]$ has bijective parity coding but lacks the ordered integer height estimates. |

**[C]** Quintuple returns at 1, 13, 17 number 11,239, 18,502 and 4,266. The remaining 4,160,297 reach the cutoff first. This supplies no proof of actual divergence. The thin cyclic counts are 524,262, 2,811,276 and 858,471. The first 4,096 ray edges give the following exact local failures. A forward test compares the next one or two actual letters with true iteration from the same input. A backward test reconstructs one or two parents from the observed endpoint and letters using offset 1.

| Ray | Halvings | Edits | Forward 1 | Forward 2 | Backward 1 | Backward 2 |
|---|---:|---:|---:|---:|---:|---:|
| 28b | 6330 | 2752 | 1410 | 3232 | 0 | 2151 |
| 28c P2 | 6381 | 2382 | 0 | 2368 | 0 | 2067 |
| 28c P3 | 6381 | 2252 | 0 | 2161 | 0 | 1960 |
| 28d | 5982 | 1653 | 0 | 1653 | 0 | 0 |

**[P][C]** Mod-768 has letter counts $(256,80,32,16)$ at $(1,3,5,7)$ among its 384 odd classes. The first two odd states decide its minimum and the second is at least $3x/128$. Only a bounded set of initial odds can hit a fixed floor. The precision-zero all-start net cut is $143759794$ in displayed units, close to the true finite current despite universal escape. The future letter constraint prevents transfer of the higher profiles. The carry-free rule divides by $t$ after replacing odd $x$ by $(1+t)x+b$, and divides evens by $t$ directly. With binary polynomial encoding the tested offsets $13,31,35$ admit nonfixed periods $3$, $4$, and $2,3,5$ respectively. Each realizes all 4096 twelve-bit parity words.

**[R] Audit outcome for the proposed martingale proof — INVALID_PROOF.** The target is the density of deterministic trajectories staying above $B$ forever, uniformly as the floor grows. The random-walk event used in its place has probability zero. Even after repairing that direction, (6) rules out a uniform $O(1/y)$ landing envelope. The sparse extension is refuted by (7). These defects concern the proof and its extension. The unedited endpoint remains unresolved.

| Claim | Evidence | Status |
|---|---|---|
| Upper excursion probability and zero lower-floor survival | Stopped martingale, §1 | [P] |
| Density and explicit constants | A.1–A.2 give the B comparison, B gives existence, A.3 gives the atom | [P] |
| Binary stage to true miss exponent | (5), short-clock counting and (B3) | [P] |
| Uniform near-one power for the named polynomial controls | (7) and the finite policy certificate | [R] |
| Component and last-exit identities | (9), absolutely summable source expansion, (13)–(16) | [P] |
| One-sided variational formula | Signed source, averaging at unequal delays and finite rational approximation, §6 | [P] |
| Exact finite ranks and branch traffic | Exhaustive arithmetic below the stated cutoffs | [C] |
| Limiting ranks, near-one true exponent, endpoint, $p=1$ | Need control of actual continuations or of complementary frontier mass | [H] |

**[C] Replay.** Run `bash replay.sh` in the verification directory. It applies `ulimit -v 240000` and `timeout 12s` to the checks, uses C11 with `gcc -O2 -Wall -Wextra -Werror -std=c11` and `-lm`, compares both transcripts and the report tables, and enforces a total below 20 seconds. The completed replay returned **0 errors**. The source checks include 98,256 parity words, 16,380 inverse words and 198 sweeps, 3,888 bounded-path constructions per offset, 252 edges of the geometric example, and 1,440 truncated source identities retaining the final residual product. For (18) the replay separately tests 13 finite graphs through 4096, with overflow sent to an absorbing state. It injects integer boundary weights $s$ and checks the penalty inequality with $Ku+s$ in place of $Ku$ against the known injected mass of each basin. Iteration from zero attains equality in these finite examples. Another 222 tests compare delayed point sources on an infinite simple tail over finite averaging windows. These are algebra checks and use no assumption that an integer trajectory actually escapes. The program treats finite data as tests of the algebra and examples. The infinite estimates require the mathematical arguments, and the named ray certificates additionally use the stated Wave 41 bound. No claim of a Lean proof or of a solution to the full conjecture is made.

## Appendix A. An effective positive constant without an effective onset for natural density

**[P]** For the unedited rules $d=-1,1,5$ put
$$
 W_* = 2^{1500},\qquad S_* = 2^{6W_*},\qquad R_* = 2^{10 S_*},\qquad
 c_* = 2^{-3^{R_*^4}-4}.
$$
Every odd $3$-unit $y\le B$ has first-landing probability at least $c_*/B$. In particular $p\ge c_*$. The constant is numerical but much too small for a useful decimal estimate. The only qualitative density input needed here is existence of the first-landing limits. The argument makes the paired-gap Fourier and protected inverse-tree methods effective. It uses the first-landing condition to sum harmonic mass over many disjoint depths.

### A.1. Primitive frequencies

**[P]** Take independent gaps $G_i$ with masses $2^{-e}$ for $e\ge1$. Write $A_i=G_1+\cdots+G_i$ and
$$
 B_n=\sum_{i=1}^n3^{i-1}2^{-A_i},\qquad W_n=3^n2^{-A_n}.
$$
These quantities also denote functions of a finite word. Powers of two are inverted when working modulo a power of three. For $3\nmid \xi$ we claim
$$
 \left|\mathbb E\exp(2\pi i\, (\xi B_k\bmod 3^k)/3^k)\right|
 \le (R_*/k)^{35}.                                           \tag{A1}
$$
Condition on all disjoint pair sums. The two-letter splits are independent and uniform given these sums. At a pair start with remaining conductor exponent $r=k-2j$, the effective frequency $t$ is the balanced representative of $\xi 2^{-A_{2j}}\bmod 3^r$. It is a unit. Mark the pair if $|t|>\eta 3^r$ and its sum is 3, with $\eta=2^{-500}$. Then the two splits give phases differing by $t\cdot4^{-1}$ modulo $3^r$ in the numerator. The normalized circular distance is at least $\eta/4$ by multiplication by four. The conditional characteristic function therefore has modulus at most the product of factors $\exp(-\eta^2/8)$ per mark, since $|\cos(\pi u)|\le e^{-2\|u\|^2}$ by the sine chord bound. Other factors have modulus at most one.

Starting anew with conductor exponent $r\ge R_*/2$ and any unit $t$, consider first $s=v_2(t)\ge S_*$. Necessarily $s<1.6r$. Let $T_i$ be the sum of the next $i$ pairs, $T_0=0$, and $a=\lfloor 9r/20\rfloor$. Except on a set of probability $\le 2^{-200}$, $T_a>s+W_*$ by Chebyshev, using mean $4a$, variance $4a$, and gap at least $r/10$. Regard the individual gaps as successive waiting times for heads in fair independent coin tosses. In the times $s+1,\ldots,s+W_*$, split off disjoint blocks of five tosses. Every pattern $11011$ gives a pair start $T_i$ at its first or second head followed by a pair of sum 3, regardless of the parity of the number of earlier heads. The number of such patterns is binomial with mean $\lfloor W_*/5\rfloor/32$ and variance at most the mean. It exceeds $W_*/500$ except with probability $\le 2^{-200}$.

We bound how many starts there can have small frequency. Fix $1\le b\le W_*$ and $n=s+b$. The probabilities $\Pr(T_i=n)=2^{-n}\binom{n-1}{2i-1}$, $i\ge1$, are each at most $1/\sqrt n$ by the central binomial bound $\binom{2m}m\le4^m/\sqrt{m+1}$ (induct on $m$). Their sum outside $|4i-n-1|\le 2^{200}\sqrt n$ is at most $2^{-400}$ by Chebyshev applied to twice a $\mathrm{Bin}(n-1,1/2)$ variable. Inside this interval $i\le3s/10$, so $9^i\le 2^s$. A small balanced frequency $t_i$ at such an $i<a$ with $T_i=n$ requires
$$
 2^b t_i=t/2^s+u3^{r-2i},\qquad |u|\le \eta 2^b+1.
$$
Here $|t|/3^r\le 1/2$. To remove the additive 1 for small $b$, use the sharper central bound $i\le 27s/100$, valid since $s\ge 2^{6W_*}$. Thus $9^i/2^s\le 2^{-s/10}\le\eta$, giving $|u|\le\eta(2^b+1)$. The integer $u$ is odd and $u\equiv-(t/2^s)9^i3^{-r}\pmod{2^b}$. There are no candidates for $b\le3$. For $b>3$, the order of 9 modulo $2^b$ is $2^{b-3}$ by repeated squaring, starting with $v_2(9-1)=3$. In each period the admissible proportion is at most $32\eta$ by counting odd integers in the indicated range. On the central interval the number is therefore at most $32\eta(2^{200}\sqrt n+2)+2^b$. Multiplying by $1/\sqrt n$ and adding the binomial tail gives at most $2^{-280}$ expected small-frequency starts per row $n$. By Markov, at most $W_*/1000$ such starts occur in the slab except with probability $\le 2^{-260}$. With the preceding two tests this leaves at least $W_*/1000$ marks. The expected product on the first $a$ pairs is at most $2^{-190}$, since $\eta^2 W_*/8000>2^{480}$.

If $s<S_*$, force $S_*+2$ consecutive pair sums equal to 3. As long as the frequency stays small and is divisible by 8, its next balanced representative is exactly $t/8$, with conductor exponent reduced by two. If it is small and not divisible by 8 the next representative has relative magnitude at least $(1-9\eta)/8>\eta$. Thus a mark occurs on this event, whose probability is $4^{-(S_*+2)}$. The expected product on this trial is at most $1-2^{-3S_*}$ using $1-e^{-\eta^2/8}\ge\eta^2/16$.

Now start with $k\ge R_*$. Perform at most $2^{5S_*}$ shallow trials, stopping at the first deep start and applying the deep estimate once there. The entire procedure fits within $\lfloor15k/32\rfloor$ pairs since shallow trials use fewer than $k/100$ pairs and a deep block at most $9k/20$. All trial starts have exponent at least $k/2$. Conditioning successively, the expected product on paths remaining shallow through all trials is at most $(1-2^{-3S_*})^{2^{5S_*}}$. The paths stopping for a deep block contribute at most $2^{-190}$ in total by conditioning at the stopping time. Hence the expected product on the full $\lfloor15k/32\rfloor$ pairs is at most $2^{-150}$. The remaining exponent is at least $k/16$. Induct on the expected product over all complete pairs, uniformly in the starting unit. Conditional on sums in the first block, the remaining frequency is a unit and future sums are independent. This proves (A1) since $16^{35}<2^{150}$. For $k<R_*$ use the trivial bound.

### A.2. Effective summable increments

**[P]** Let $\rho_k(v)=3^k\Pr(B_k\equiv v\bmod 3^k)$ with $\rho_0=1$ and normalized counting norms. Then
$$
 \|\rho_k-\rho_{k-1}\|_1\le k^{-8}\quad(k\ge R_*^2),\qquad
 \|\rho_q-\rho_k\|_1\le k^{-7}\quad(q\ge k\ge R_*^2).          \tag{A2}
$$
For any $a$ the probability of a clock outside $[9a/5,3a]$ is at most $2e^{-a/200}$ by the generating function $z/(2-z)$ at $9/10,11/10$. Take $b=\lfloor k/12\rfloor$, $a=k-b$. Discard those bad head clocks and $B_a>k^{10}$ at total cost at most $2e^{-a/200}+k^{-9}/3$, since $\mathbb E B_a=a/3$. For each retained head clock $s$, let $h_s$ be the subprobability density of its head offset modulo $3^k$. The integers $2^s B_a$ are distinct at fixed $s$ and $a$. Indeed in the expansion the term $3^{a-1}$ is last, and the valuation after subtracting it recovers the last gap for $a>1$, allowing induction. These integers lie in $[0,2^s k^{10}]$ and each word has probability $2^{-s}$. Consequently $\|h_s\|_\infty\le k^{10}+3^k2^{-s}\le k^{10}+1$ as $s\ge9a/5>1.6k$. In particular $\|h_s\|_2\le2k^5$.

At this clock convolve with the independent law of $3^a2^{-s}B_b$. The difference from the one-digit projection retains only primitive frequencies. On each such frequency the multiplier has modulus at most $(R_*/b)^{35}\le k^{-16}$ by (A1). Thus Parseval bounds the $L^1$ difference by $2k^{-11}$ per clock. The projection of the full law is exactly $\rho_{k-1}$ by truncation. Adding at most $3k$ clocks and twice the discarded mass proves the first inequality. Summing gives the second.

### A.3. A protected tree with an explicit seed

**[P]** Use lengths $b_i=b_0 2^{\lfloor i/100\rfloor}$, $b_0=2^{22}$, $s_i=\sum_{h<i}b_h$, and $C=2^{10b_0}$. Then $100(b_i-b_0)\le s_i\le200 b_i$. Retain a block of length $b$ when its clock lies in $[9b/5,3b]$, so its multiplier is at most $2^{-b/5}$. We also allow a terminal block of any length $r\in[b_i,3b_i]$ after $i$ completed blocks, with the same clock restriction relative to $r$. Every prefix of every such history has $B_n\le C$ and $W_n\le C$. Indeed within a block even a partial multiplier is at most $2^{3 b_i}$, and the sum of offsets is bounded by the geometric sum $\sum_{l\le3b_i}(3/2)^l/3\le 2^{3b_i}$. Earlier blocks supply $2^{-s_i/5}$, and $\sum_i2^{3 b_i-s_i/5}\le\sum_{j\ge0}100\cdot2^{20b_0-17b_0 2^j}<C$.

For a root $M$, reverse a word by $x\mapsto(2^e x-d)/3$. The endpoint is $x=(M-dB_n)/W_n$. The single congruence $M\equiv dB_n\bmod3^n$ ensures all prefixes integral by reduction, and odd starts remain odd. On residue classes these formulae make sense by lifting the input modulus by $n$ ternary digits over the desired endpoint modulus. Put $f_j(x)=\rho_j(d^{-1}x)$ and let
$$
 Z_i(M)=\sum_{\text{retained integral histories of length }s_i}W_{s_i} f_{b_i}(x).
$$
For each word the normalized mean of its weighted pullback is $2^{-A_n}$ times the endpoint mean, since on its one admissible initial class modulo $3^n$ the child class is uniform. Thus $Z_i$ has mean at least $1-\sum_h 2e^{-b_h/200}>.99$.

Set $N=2000 S_*$, so $b_N=b_0R_*^2$, and $Q=s_N+b_N\le R_*^3$. Choose a class modulo $3^Q$ with $Z_N\ge.99$. Find $M=(2^e y-d)/3$ in this class starting at $e\ge\lceil\log_2(128 C B/y)\rceil$. One parity gives integrality. The next $3^Q$ exponents of that parity sweep all classes, because $v_3(4^h-1)=1+v_3(h)$ by cubing and the geometric sum for powers prime to three. Hence
$$
 40 C B\le M\le 2^{2\cdot3^Q+10b_0+8}B\le 2^{3^{R_*^4}}B.
$$
Every integral prefix now lies above $B$, since $(M-dB_n)/W_n\ge (M-5C)/C>B$. Each inverse is genuine, as each preceding target is odd.

For $i\ge N$ and $q\le3 b_i$ the normalized histogram of the retained endpoints with weights $W_{s_i}$ is everywhere at most $2^{11 b_0} b_i$ modulo $3^q$. To see this, group by total clock, at most $3s_i+1$ choices. Within each group $W=W_{s_i}$ is fixed and $3^q W\le1$ by the bound on $s_i$. Distinct endpoints lie in an interval of length $5C/W$ and determinism recovers the word from the endpoint. Thus a single residue takes normalized weight at most $5C+1$ per group.

Appending a retained block of length $r$ and weighting its new endpoint by $f_h$ gives a function on the old endpoints, modulo $3^{r+h}$. Without the retention condition this function is $f_{r+h}$ by splitting the word for $B_{r+h}$, and retention costs at most $2e^{-r/200}$ in normalized $L^1$ by the mean calculation. If $b_i\le r\le r+h\le3b_i$, its difference from $f_{b_i}$ therefore has norm at most $2 b_i^{-7}$ by (A2). The histogram bound gives
$$
 |Z_{i+1}-Z_i|\le 2^{11 b_0+1}b_i^{-6}
$$
by taking $(r,h)=(b_i,b_{i+1})$. For every $n\ge s_N+b_N$ choose $i$ with $s_i+b_i\le n<s_{i+1}+b_{i+1}$. Taking $(r,h)=(n-s_i,0)$ compares the terminal sum of weights at depth $n$ to $Z_i$ with the same error. These errors sum over $i\ge N$ to less than $.01$. Thus every such $n$ has total retained weight at least $1/2$.

Each endpoint $x$ contributes $1/x\ge W_n/(2M)$ and satisfies $x\le 2M2^{3n}$. Distinct depths give disjoint sets, since the first landing at $y$ is exactly at depth $n+1$. Through depth $L$ the harmonic mass is at least $(L-s_N-b_N+1)/(4M)$. For a set of all-start density $u$ the harmonic mass through $X$ is $(u+o(1))\ln X$ by partial summation. Taking $X=2M2^{3L}$ gives $u\ge1/(12M\ln2)\ge c_*/B$, as claimed.

## Appendix B. From words to integer density, with a numerical tail bound

**[P] Scope.** Here is an elementary version of the comparison argument behind Wave 204, included to specify constants and avoid an ineffective onset. In this appendix $F$ is any zero-one function on positive odds, invariant above $B$ under the unedited rule apart from $O(X^{1/32})$ possible defects through $X$, with a fixed implied constant. Throughout, $\lambda=\log_2 3$, $\gamma=2-\lambda$, $I_t=[2^t,2^{t+1})$, and
$$
 f(t)=2^{1-t}\sum_{x\in I_t,\ x\ {\rm odd}}F(x).
$$
It is bounded by 4. Write $f_{K,r}$ for the analogous sum restricted to $x\equiv r\bmod3^K$ and multiplied by $3^K$.

**[P] Comparison.** For fixed $K$, uniformly in $r$ and $B\le 2^{t/2}$,
$$
 f_{K,r}(t)=f(t)+O_{A,K}(t^{-A})\qquad(A>0).                 \tag{B1}
$$
For $K=1$, no defects above $B$, $t\ge R_*^4$, the error is at most $t^{-8}$.

Here are details addressing the dependence between clock and residue. In (A1) the proof bounds the **expectation of the conditional modulus** given the pair sums (and any leftover gap). The same bound holds with conductor $3^{b+j}$ for $B_b$, $0\le j\le K$, if the induction stops at exponent below $\max(R_*,32(K+1))$. Use this threshold in place of the numerator constant in (A1). Every earlier step fits within the available pairs since it leaves at least a sixteenth of the exponent. At a missing last pair, use the trivial bound in the base case. The exponent 35 may be made arbitrarily large for (B1). Explicitly, for desired exponent $D\ge35$ multiply the exponents $500,1500,200$ defining $\eta,W_*$ and the central window in A.1 by $l=\lceil D/35\rceil$, with $S_*,R_*$ recomputed. The pattern and clock errors are then $\le2^{-200l}$, the small-frequency expectation $\le2^{-280l}$, the deep estimate $\le2^{-190l}$ and the full contraction $\le2^{-150l}<16^{-D}$. The shallow estimate uses $S_*\gg 1500l$ as before.

For length $b$ let $h_s$ be the subdensity of $B_b$ on $\mathbb Z/3^{b+K}$ at clock $s$, with normalization $3^{b+K}$. Write $\bar h_s$ for projection to $b$ digits, lifted back. Then $\sum_s\|h_s-\bar h_s\|_1=O_{A,K}(b^{-A})$. Indeed split off the last $\lfloor b/12\rfloor$ gaps as in A.2. For the explicit case discard head clocks outside the same window and head offsets $>b^{12}$, costing $2e^{-\lceil11b/12\rceil/200}+b^{-11}/3$ in mass. Each remaining head clock has density bounded by $b^{12}+1$ by the same injectivity proof, hence norm at most $2b^6$ in $L^2$. For **each fixed tail clock** $u$ the unnormalized multiplier $\mathbb E[\mathbf1_{A_{\rm tail}=u}\chi(B_{\rm tail})]$ on frequencies of conductor above $3^b$ is bounded by the conditional-modulus estimate, since fixing that clock restricts the conditioning data. For $K=1$ and $b\ge R_*^3$ this is at most $b^{-20}$. Restrict the total to $s\le3b$ at cost $\le2e^{-b/200}$. Parseval and summation over at most $(3b)^2$ clock pairs, charging discarded mass twice, give at most $b^{-10}$. For arbitrary $A$ increase the cutoff power and then $D$ so both errors are $O(b^{-A})$.

Take $X=2^t$, $b=\lfloor t/100\rfloor$. A word in reverse gap order at clock $s\le3b$ sends an odd start in the prescribed cell to an odd $v$ satisfying
$$
 v\equiv d B_b+W_b r\pmod{3^{b+K}},\qquad
 v\in W_b[X,2X)+dB_b .
$$
The converse follows by prefix integrality as in A.3. All intermediate values exceed $B$ for sufficiently large $t$, since the final scale is at least $2^{t-3b}$ and every prefix offset is bounded by $5\cdot2^b$ in absolute value. Removing the real translation changes at most $12\cdot2^b+2$ endpoints per word. There are at most $2^{3b}$ such words by the binary prefix code $10^{e-1}$. The discarded clocks have relative mass at most $2e^{-b/200}+O_K(2^{3b-t})$ by counting odd residue classes for the first $3b+1$ parity bits including the terminal bit, each code fixing one residue modulo $2^{3b+1}$ (conditional on oddness the first gap begins at the first odd bit). A defect before the terminal state costs in total $O_K(b2^{3b+(t+3b+4)/32-t})$ by at most two inverse branches per shortcut.

The resulting sum over odd $v\in W_b I_t$ at each $s$ has weight
$2h_s(d^{-1}(v-W_b r))/(W_b X)$ times $F(v)$. Replacing $h_s$ by $\bar h_s$ costs at most twice the summed norm error, by covering with whole odd periods of length $2\cdot3^{b+K}$. The projected value is independent of $r$. Averaging over $r$ proves (B1). For the explicit case the total difference is bounded by $4b^{-10}+10^3(2^{5b-t}+e^{-b/200})<t^{-8}$.

**[P] Renewal.** For fixed $e$, the inputs with valuation $e$ form one odd progression modulo $2^{e+1}$, and the outputs fill one odd cell modulo 3 at scale $t+\lambda-e$ translated by $d/2^e$. Counting endpoints and using (B1) there for $e\le t/4$, then charging larger valuations by one congruence, gives for $B\le2^{t/4}$
$$
 f(t)=\mathbb E f(t+\lambda-G)+O_A(t^{-A}).                 \tag{B2}
$$
For unedited labels and $t\ge R_*^5$, the absolute error is at most $(3t/4)^{-8}+100(t+1)2^{-t/4}<t^{-7}$.

For fixed $B$ the limit exists. Iterate (B2) $\lfloor t/4\rfloor$ times from $t$ and $t+j$, $j$ a fixed integer. The probability of total gap above $.7t$ is $\le(11/9)^{\lfloor t/4\rfloor}(11/10)^{-.7t}$. Below this total the scales stay above $.2t$ for sufficiently large $t$. The clock law at length $m$ is $2^{-s}\binom{s-1}{m-1}$, unimodal by the ratio of consecutive terms with maximum $O(m^{-1/2})$ by the central binomial bound. Its TV distance to a unit shift equals that maximum. Thus $f(t+j)-f(t)\to0$, and (B2) gives the same for a shift by $\lambda$ by truncating the gap tail. Integer combinations of $1,\lambda$ are dense by the pigeonhole principle and irrationality. Counting changed endpoints gives $|f(t+v)-f(t)|\ll |v|+2^{-t}$ for $|v|\le1$. Hence convergence of differences is uniform on bounded shifts by a finite net. The oriented integral $\mathbb E\int_{t+\lambda-G}^t f(v)\,dv$ has integrable derivative at infinity by (B2), by integrating on a finite interval and cancelling translates. Its difference from $\gamma f(t)$ tends to zero by the shift result and integrability of $G$. This proves convergence. Summing octaves, then stripping powers of two, gives the same all-start density. All estimates are uniform over the labels for fixed floor and defect bound. For component unions this gives TV convergence by the uniform Cauchy criterion (approximate all later measures by a single late finite support). In particular densities sum over components. This also justifies the existence input of A.3 independently of that lemma.

For $T\ge R_*^5$, $B\le2^{T/4}$, the unedited quantitative version is
$$
 \lim f\le\sup_{t\le T} f(t)+64T^{-6}.                       \tag{B3}
$$
Indeed $g(t)=\max(0,(T/2)^{-6}-t^{-6})$ for $t>T/2$ and zero otherwise satisfies $g(t)-\mathbb E g(t+\lambda-G)\ge t^{-7}$ for $t\ge T$. The tangent to the concave part gives $6\gamma t^{-7}$ before clipping. The excess over the tangent below $T/2$ is bounded in expectation by $6t^{-7}\mathbb E[G\,;\,G>t/2]<t^{-7}$, and $6\gamma>2$. Stop the resulting submartingale $f-g$ when the argument falls below $T$. It is bounded and the negative mean increment implies almost sure stopping by the law of large numbers. The same proof gives $O_A(T^{-A})$ using (B2) to two more powers, with $t^{-A}$ in place of $t^{-6}$ and a sufficiently large multiplier.

**[P] Explicit finite-height accounting.** Use the half-slope stages of §3 with $T=B^{1/300}$, $B\ge R_*^{2000}$. In each rank $m$ the failures number at most $2\cdot2^{24m/25}$ since $3^5<2^8$, hence the required odd count exceeds $5(m-1)/8$, and $H_2(5/8)<24/25$ (integer comparison in the replay). On an octave with $t\le T$, a miss requires $t\ge\log_2 B-1$. There are at most $4(T+2)$ successful stages of length $\le T+1$ by the factor $3/4$. Put $L=16T^2$. For a failure $z$ the two elapsed clocks have at most $(L+1)^2$ choices, the slope is at least $z/(4\cdot2^t)$ and the absolute error at this record is at most $5L/2$. Thus the start count per pair is $\le 30 L2^t/z$. Summing $1/z$ over all failures above $B$ costs at most $200 B^{-1/25}$ by a geometric series. With the factor $2^{1-t}$ the bound is $\le 2^{30}T^6 B^{-1/25}$ (or use $2^{32}$ with the looser $(L+1)^2\le4L^2$). Equation (B3) gives
$$
 \boxed{F_d(B)\le \min(1,R_*^{40}B^{-1/50})\qquad(d=-1,1,5).} \tag{B4}
$$
Below the stated threshold the second entry is at least one. The elementary explicit bound trades exponent for specified constants. It does not improve the asymptotic exponent.

---

## Part II: Wave 205-Astra-B (`Test 515`) — Periodic States, Separated Blocks and Cycle Occupation

# Wave 205-Astra-B · Periodic states, separated blocks and cycle occupation

**Outcome.** [P] Put $\beta=0.94336$. For any fixed odd $d$ the positive periodic points of the shortcut tripling map with offset $d$, **over all periods together**, satisfy
$$
 \sup_y \#\bigl(\mathcal P_d\cap[y,y+L)\bigr)\ll_d L^\beta\qquad(L\ge1).
 \tag{A}
$$
This counts isolated visits, even if between two visits the orbit rises far above the interval. The proof gives a strictly smaller exponent than the one printed. In particular
$$
 \sum_C |S_C\ln2-K_C\ln3|^\beta <\infty.                       \tag{B}
$$
The sum is over primitive positive cycles up to rotation for one fixed map. Thus as $u\downarrow0$ a signature of absolute log gap $u$ permits $o(u^{-\beta})$ cycles. This improves the **gap exponent** in Wave 32 without a finite period ceiling. It does not give an effective numerical constant.

[P] Near-total occupation has a different restriction. In a band of two octaves the entire stationary population has exponent at most $0.419268$ in the bottom height. A quantitative version tolerates excursions of arbitrary height. At polynomial heights it forces a positive fraction of the period out of narrow bands. Along a sequence with vanishing circuit fraction or converging to a zero-entropy shortcut process, **every polynomial-height region has vanishing mass**. In this class the median divided by the minimum grows faster than every fixed power of the period.

[R] The $145K^{39/20}$ benchmark counts marked odd words. A primitive cycle contributes $K$ of them. Its stated period range ends at $10^{105}$. [H] No unconditional sublinear bound in $K$ for the unrestricted number of primitive cycles, and no absence or finiteness theorem for all cycles, is obtained. Under $|S\ln2-K\ln3|\gg_\epsilon K^{-1-\epsilon}$ for every $\epsilon>0$, the cumulative number of primitive cycles through $N$ is at most $N^{.94336+o(1)}$.

**Reading convention.** [P] denotes a proof, including a proved implication from identified inputs. [C] denotes exact finite computation. [R] marks a failed inference or a specified obstruction. [H] marks an unproved hypothesis or unresolved question. The proofs give the reductions here in full, taking the explicitly stated classical Subspace and linear-form theorems as inputs. The recent preprint input is tabulated separately. No Lean changes, kernel replay or priority claim are made.

## 1. Objects, signatures and the counting baseline

[P] Let $q=3$ or $5$, and $d$ be a fixed odd integer prime to $q$. Use the shortcut $T(x)=x/2$ on even inputs and $(qx+d)/2$ on odd inputs. Only positive cycles are counted. The successive odd inputs satisfy
$$
 2^{a_i}x_{i+1}=qx_i+d,\quad a_i\ge1,\quad K=\#\{x_i\},\quad S=\sum a_i.
$$
Use least period unless explicitly repeating. Write $M=\min x_i$, $B=\max x_i$, $m=\#\{i:a_i>1\}$. The shortcut word is the circular concatenation of $10^{a_i-1}$, of length $S$. For $3x+1$ the standard period is $K+S$. Every positive standard cycle contains an odd input since a string of halvings decreases. Removing or inserting the deterministic halvings gives the odd cycle correspondence. The predicate `NoNontrivialCollatzCycles` in `Collatz/Wave45/ExponentialModulusCoveringAndCriticalCurrentTest31.lean` requires that every positive return of `Collatz.iter` start at $1,2$ or $4$. The only allowed odd orbit is $(1)$. This predicate leaves divergence open.

For $A_i=\sum_{j<i}a_j$ put
$$
 Q(w)=\sum_{i<K}q^{K-1-i}2^{A_i},\quad D_0=2^S-q^K,\quad
 \Lambda=S\ln2-K\ln q.
$$
Iteration and multiplication, respectively, give
$$
 D_0x_j=dQ(\operatorname{rot}^j w),\qquad
 \Lambda=\sum_j\ln(1+d/(qx_j)).
 \tag{1}
$$
The same iteration over an open block gives $2^{A_t}x_{j+t}=q^t x_j+dQ_t$. In (1) both signs equal the sign of $d$. For $d>0$, $M\le dK/(q\Lambda)$. For either sign
$$
 M\le \frac{|d|K\max(2^S,q^K)}{q|D_0|}.
 \tag{2}
$$
Indeed $1-e^{-|\Lambda|}$ is one minus a product of numbers in $(0,1]$, each with deficit at most $|d|/(qM)$. For fixed $K$ there are finitely many words since $2^S\le(q+|d|)^K$. All asymptotics on individual cycles are along distinct cycles with $K\to\infty$. Then $M\to\infty$ by determinism. Fixed offsets divisible by 3 in (A) reduce to unit offsets by scaling out the full 3-part. Every periodic odd state is divisible by this power by iterating the odd equation backwards, and each intervening even state is a power of two times an odd state.

**[P] Exact baseline.** `CompBin` in Wave 26 consists of weight-$K$ binary words of length $S$ starting with 1. `ZeroResidueCompBin` in Wave 31 imposes $D_0\mid Q$ at $q=3,d=1$. For $D_0>0$ this gives precisely marked odd roots. In fact
$$
 2^{a_j} Q_{j+1}=q Q_j+D_0.                                    \tag{3}
$$
As $D_0$ is odd and prime to $q$, divisibility propagates, all quotients are odd and positive, and the valuations are exact. Conversely (1) supplies divisibility. The same proof with $D_0\mid dQ$ works at a compatible sign, using the quotients $dQ/D_0$. A repeated state fixes the entire future, so the word repeats at its least odd period. Let $C_d(k,s)$ count primitive cycles up to rotation at fixed $q$. Then the marked odd count is exactly
$$
 Z_d(K,S)=\sum_{r\mid\gcd(K,S)} (K/r) C_d(K/r,S/r).             \tag{4}
$$
For all marked shortcut roots replace $K/r$ by $S/r$. In particular a repeated trivial orbit contributes one odd root.

In `Collatz/Wave32/TernaryBlockSeparationAndSubquadraticCycles.lean`, `subquadratic_zero_fiber_cycle_count` assumes $190537\le K\le10^{105}$ and $S=\lceil K\log_2 3\rceil$. It gives $Z_1<(11/5)K\Lambda^{-19/20}$ and $Z_1<145K^{39/20}$, hence $C_1<145K^{19/20}$ there. The separate `periodic_gap_sum_pow_one_twentieth` gives $\sum\Lambda_c<(11/5)u^{1/20}$ for any finite family of disjoint nontrivial primitive cycles with gaps at most $u$, at all heights. The ratio theorems give $B/M>2.23$ globally and $>2.8$ through $K=10^{3500}$. We retain these effective statements. An asymptotic result with unknown onset cannot supersede a numerical bound on a finite interval.

## 2. An interval theorem without a band hypothesis

[P] All logs in exponents and entropy are base two. Put $\lambda=\log_2 3$, $p=1/\lambda$, $h=H_2(p)$, $a=\lambda^{-1}\log_2(p/(1-p))$, $c=2/(\lambda^2\ln2)$. Here $H_2$ is binary Shannon entropy. We prove (A) for $q=3$. The conceptual antecedents are the separated-block argument of Wave 204-Astra-A, Part I §§2–3, and the interval compression problem in [Weaver, paper 28, v3](https://rstation.ai/problems/collatz/papers/28/v3). That manuscript already gives a strict saving below $h$ for genuine tripling. The argument below is independent and quantifies the power for injective periodic populations and all the fixed tripling controls.

The external input is the [rational Subspace Theorem, Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf). For a fixed independent system of rational forms at each of $\infty,2,3$, integer vectors with product of local absolute values at most $\|z\|_\infty^{-\epsilon}$ lie in finitely many proper rational subspaces, for every fixed $\epsilon>0$. Only dimension two is needed in §§2 and 4. The real forms will be a coordinate and the difference, and the finite forms the coordinates.

### 2.1 Choosing a scale without assuming neutral drift

Let $R(n)$ be the largest population in $2^n$ consecutive integers and $\rho=\limsup n^{-1}\log_2 R(n)$, ignoring the empty case. Suppose $\rho\ge\beta$ and pass to a realizing subsequence. For a shortcut word $u$ of length $t$ let $k_t$ count ones, $k_i$ count ones before position $i$, and
$$
 F(u)=d\sum_{i<t}u_i2^i3^{k_t-k_{i+1}},\quad
 T^t x=2^{b_t}(x+E_t),\quad
 b_t=\lambda k_t-t,\quad E_t=F(u)/3^{k_t}.
$$
For every fixed $\epsilon\in(0,1)$ discard starts where $b_t$ first falls below $-\epsilon n$ by time $2n$. At that first crossing $|E_t|\ll_d n2^{\epsilon n}$ since each earlier summand has size at most $|d|2^{-b_i}$. For fixed $(t,k_t)$ the images lie in an interval of length $\le 2^{(1-\epsilon)n}+O_d(n)$, irrespective of its location. The shortcut permutes its periodic points. Thus at most $O(n^2)R(\lceil(1-\epsilon)n\rceil+2)$ starts are discarded, exponentially negligible. Taking $\epsilon\downarrow0$ by a diagonal subsequence leaves $2^{\rho n+o(n)}$ rows with
$$
 b_t\ge-o(n),\quad |E_t|\le2^{o(n)}\quad(0\le t\le2n).
 \tag{5}
$$
This step controls **differences**, even at a location far larger than $2^n$. It is the reason no assumption on peaks is needed.

The first $n$ parities distinguish these rows. Matching a parity divides a difference by two and possibly multiplies it by three, so matching $n$ requires congruence modulo $2^n$. Fix $k_n$ in a largest class. Write $w=b_n/n$ for its limiting value. Then $w\ge0$ and $\rho\le h-aw$ by the binomial bound $\binom{l}{k}\le 2^{lH_2(k/l)}$ and the tangent at $p$. Thus $w<0.014$.

Cut the first $n$ letters into $I,J$ at the first time $t$ when $t+\lambda k_t\ge\lambda k_n$. Fix $t,k_t$ in a largest class. All such choices cost polynomial factors. Use limiting proportions $i=t/n$, $j=1-i$, $v=b_t/n$, passing to subsequences throughout. The bounded overshoot gives
$$
 i+v=j+w=(1+v+w)/2,\qquad i,j>0,\quad v\ge0.
$$
Indeed $i\ge(1+w)/(1+\lambda)$ and $i\le(1+w)/2$. Take a following block $G$ of length $gn$ with $g$ slightly above this common value and below 1, rounding to integers. Fix its weight as well. Since the drift at its end is at least $-o(n)$ the number of its possible words is $\le 2^{(hg+aw)n+o(n)}$. Also $H_2''(z)\le-4/\ln2$. Applying the quadratic tangent separately to $I,J$ gives
$$
 \rho\le h-aw-c\{v^2/i+(w-v)^2/j\}
       \le h-aw-c(2v-w)^2.                                      \tag{6}
$$

### 2.2 Separated scores with unequal heights

Count ordered row pairs agreeing internally on $G$. There are at least $2^{(2\rho-hg-aw)n+o(n)}$ by Cauchy–Schwarz. Group by their two state differences at the ends of $I,J$. Write $B_1=2^{|I|},B_2=2^{|J|}, A_1=3^{k_I}, A_2=3^{k_J}$. For two such pairs let $X,Y,Z$ be the differences of their state differences at times $0,t,n$. We have $2^{|G|}\mid Z$, and by (5)
$$
 |X|\le 2^{n+O(1)},\quad |Z|\le 2^{(1+w)n+o(n)},\qquad
 |B_1B_2Z-A_1A_2X|\le 2^{(1+w)n+o(n)}.                        \tag{7}
$$

If their $J$ score differences agree, $B_2Z=A_2Y$, so $A_2 2^{|G|}\mid Z$. Its exponent $j+w-v+g$ exceeds $1+w$ because $g>i+v$. Hence $Z=Y=0$.

If their $I$ score differences agree, $B_1Y=A_1X$, hence $B_1\mid X$. Put $U=A_1A_2 X$, $V=B_1B_2 Z$. A nonzero $U$ or $V$ is larger than the error in (7) by an exponential factor, using $i>0,g>w$. They vanish together or their ratio tends to 1. The real factors are bounded by $2^{(2+w)n+o(n)}$ and $2^{(1+w)n+o(n)}$. The finite factors save exponents $i+1+g$ at 2 and $1+w$ at 3. The product is at most $2^{(j+w-g)n+o(n)}$. The strict margin and height $2^{O(n)}$ give finitely many lines. On an infinite surviving line $U=V$, but then $2^{n+|G|}A_1A_2\mid U$, larger than its bound. Thus $X=Y=Z=0$ for large $n$.

Each score difference therefore identifies its group. Conversely a group gives one $J$ difference and at most $2^{o(n)}$ different $I$ differences. Indeed the initial pair difference is fixed up to $2^{o(n)}$ by the middle one and (5). This avoids paying the entire middle height as a multiplicity. If $r_L(f)$ counts ordered pairs of fixed-weight words on block $L$ with score difference $f$, let $\mathcal E_L=\sum_f r_L(f)^2$. For each group multiply the two sums of $r_L$ over its possible differences. Their product bounds the group size by injectivity of $IJ$. Summing and applying Cauchy, first within and then across the disjoint classes, gives
$$
 2^{(2\rho-hg-aw)n+o(n)}\le 2^{o(n)}\sqrt{\mathcal E_I\mathcal E_J}. \tag{8}
$$

### 2.3 Binary energy for unrestricted words

For length $l$ and weight $k$ normalize the score by $3^{-k}$ modulo $2^l$. Its bit at position $s$ is the parity letter there plus a function of earlier letters modulo two. This follows directly from the summands $du_s 2^s3^{-k_{s+1}}$, since the coefficient is odd when $u_s=1$. For four independent Bernoulli($z$) words, equality of signed sums modulo $2^l$ prescribes at each step the XOR of the four new letters given all the previous ones. Its conditional probability is at most $(1+(2z-1)^4)/2$. Normalize each random word by its **own** weight before restricting to the fixed-weight slice. On that slice integer score equality implies modular equality. Each quadruple has probability $z^{4k}(1-z)^{4(l-k)}$, giving
$$
 \tfrac14\log_2\mathcal E_L\le l f(z)-A(z)(\lambda k-l),
$$
$$
 A(z)=\lambda^{-1}\log_2(z/(1-z)),\quad
 f(z)=-p\log_2 z-(1-p)\log_2(1-z)+\tfrac14\log_2((1+(2z-1)^4)/2).
$$
This binary residue-tree bound needs no uniform strip or independent orbit digits. Independence belongs only to the counting experiment.

Choose $z=653/1000$ on $I$, $r=605/1000$ on $J$. In (8) let $g$ decrease to the common cut value. Substitution gives $\rho\le C+V_0 v+W_0 w$, where
$$
\begin{aligned}
 C&=h/4+(f(z)+f(r))/2,\\
 V_0&=h/4+(f(r)-f(z))/2-A(z)+A(r),\\
 W_0&=h/4+a/2+(f(z)-f(r))/2-A(r).
\end{aligned}
$$
[C] The floors to nine decimals of $(h,a,c,C,V_0,W_0)$ are $(.949955527,.488077132,1.148594021,.941160081,.049092995,.094422444)$. In particular $W_0+V_0/2<a/4$. Add a quarter of (6), discard the nonpositive multiple of $w$, and complete the square in $2v-w$. Then
$$
 \rho\le \frac45\left(C+h/4+V_0^2/(4c)\right)<0.943339<\beta.
$$
[P] This contradicts $\rho\ge\beta$. In fact the same argument whenever $\rho\ge0.94334$ works since $w<0.014$ still holds. Rounding interval lengths up to a power of two proves (A) with exponent $0.94334$ as well. Henceforth the small slack in $\beta$ is useful.

## 3. Global counting and scattered occupation

[P] For each fixed tripling offset, a dyadic sum using the stronger exponent $0.94334$ in (A) gives $\sum_{x\in\mathcal P_d} x^{-\beta}<\infty$. The absolute log contribution of an odd state is at most $C_d/x$ by (1), enlarging the constant at finitely many small inputs. Concavity gives $(\sum u_i)^\beta\le\sum u_i^\beta$ for nonnegative $u_i$. Distinct cycles are disjoint within a fixed map. This proves (B), also for the union of the target and the four fixed tripling controls by adding four bounds with map labels. In particular $\Lambda\to0$ on distinct cycles. Eventually $S=\lceil K\lambda\rceil$ for $d>0$ and $\lfloor K\lambda\rfloor$ for $d<0$.

For any nonempty subset of $J$ odd states of a given cycle in $[X,2^D X]$,
$$
 J\le \min\{K,\ O_d((1+(2^D-1)X)^\beta),\
 |\Lambda| (3\cdot2^D X+|d|)/|d|\}.                             \tag{9}
$$
The last bound uses $|\ln(1+d/(3x))|\ge |d|/(3x+|d|)$. Any $J$ consecutive **ordered by size** span at least $\gg_d J^{1/\beta}$ in inclusive length. In particular the lower median is $\gg_d K^{3125/2948}$. The interval estimate applies to any translate and any selection of cycles, even at different signatures. A count of paths staying in a band for $l$ steps misses up to $l$ starts per outside position. That elementary union bound becomes useless at a fixed positive outside fraction and $l\asymp\log X$.

**[P] A second, scale-free estimate.** For any $q$ above let $g=\gcd(S,K)$. Then
$$
 J\le g\left(1+\left\lfloor (K/g)(D+|\Lambda|/\ln2)\right\rfloor\right).
 \tag{10}
$$
Modulo 1 the logs of the odd states are a translate of $jS/K$ plus a cumulative log correction minus $j\Lambda/(K\ln2)$. The range of the latter error is at most $|\Lambda|/\ln2$ since on any interval both terms move in the same direction by at most this amount. Count the $K/g$ equally spaced points with multiplicity $g$. For tripling $g/K\to0$ by irrationality. Thus for $D<1$ the occupation fraction is at most $D+o(1)$ uniformly in location. In particular $x_{\rm med}/M\ge\sqrt2-o(1)$. This estimate needs no polynomial height.

### 3.1 A small-gap budget for all signatures

Return to tripling for the rest of §3. For $u\downarrow0$, (B) implies
$$
 \#\{C:|\Lambda_C|\ge u\}=o(u^{-\beta}),\qquad
 \sum_{|\Lambda_C|\le u}|\Lambda_C|=o(u^{1-\beta}).              \tag{11}
$$
For the first statement remove finitely many terms so the remaining $\beta$-mass is arbitrarily small. For the second bound each term by $u^{1-\beta}|\Lambda_C|^\beta$ and use the vanishing tail in (B). Hence $C_d(K,S)=o(|\Lambda|^{-\beta})$ as $|\Lambda|\to0$, counting exactly the possible least minima. The repeated-word identity (4) even gives
$$
 Z_d(K,S)=o(K|\Lambda|^{-\beta})
$$
in this limit, since each contributing cycle has gap $\Lambda/r$, contributes $K/r\le K r^{-\beta}$ and occurs just once. At fixed gap bounded away from zero there are only finitely many primitive cycles across **all** signatures. Small $|D_0|/2^S$ means a small gap and gives more headroom, not less.

Write $\mathrm{LF}(\mu)$ for $|S\ln2-K\ln3|\gg K^{-\mu}$ for positive $K$ and integral $S$. Then
$$
 M\ll_d K^{1+\mu},\quad
 \#\{C:K_C\le N\}=o(N^{\mu\beta}),\qquad
 \sum_{K\le N,S} Z_d(K,S)=o(N^{1+\mu\beta}).                    \tag{12}
$$
The first follows from (1) or (2), the second from (11), the last because a primitive cycle contributes $K_C\lfloor N/K_C\rfloor\le N$ including repetitions. No factor for a union over slopes was lost.

**[P] Distinct periods are scarcer.** Their number up to $N$ is
$$
 O_d\!\left(N^{\max\{\beta/(1+\beta),\,\mu\beta/(1+(1+\mu)\beta)\}}\right). \tag{13}
$$
Gaps above $u$ cost $O(u^{-\beta})$. Scale $(K,S)$ to $(K/N,(S\ln2-K\ln3)/u)$. This lattice has determinant $\ln2/(Nu)$. If a shortest nonzero vector in sup norm has length $l$ and the unit box contains nonzero points then $l\le1$. The vector is primitive in the lattice, so by Bézout it extends to a basis. Parallel lattice lines along it are spaced by the determinant divided by its Euclidean length. Hence $O(1+Nu\,l)$ lines meet the box, with $O(1/l)$ points per line. For small $u$ the vector has nonzero first coordinate, so $ul\gg(Nl)^{-\mu}$. The cost is $O(Nu+(N^\mu u)^{1/(1+\mu)})$. Take $u=N^{-t}$ with $t=\max\{1/(1+\beta),\mu/(1+(1+\mu)\beta)\}$. This proves (13) and includes multiples of the same excellent approximation.

### 3.2 Which exponent is supported?

[P] The Wave 41 declaration `distToInt_mul_log2_three_ge_pow_nine` supplies $|\Lambda|\ge\ln(4/3)K^{-9}$. [Siefken, Proposition 31 quoting Rhin](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf#page=27) states the eventual **linear-form** exponent $7.616$. [Bondareva, Luchin and Salikhov, Theorem 1, p. 18](https://m.mathnet.ru/links/79505d0269e906a6bf62eae1d2929560/cheb619.pdf#page=4) gives $|h_1\ln2+h_2\ln3+h|>H^{-4.116201}$ for large $H=\max(|h_1|,|h_2|)$. Set $(h_1,h_2,h)=(S,-K,0)$, with $S\asymp K$ for small gaps. This suffices also for $6.616$. [Chudnovsky, preprint, Theorem 11.1](https://arxiv.org/pdf/2610.28079#page=36) states a **rational approximation** exponent at most 3 for ratios of logarithms of multiplicatively independent positive rationals. The bases here are independent by factorization. Its consequence is $\mathrm{LF}(2+\epsilon)$ for every $\epsilon>0$. We separate this input from the published bound.

[R] Subtract one only when converting an exponent on $|\lambda-S/K|$ to a linear-form exponent. Roth's algebraic-irrational hypothesis cannot be supplied here. In fact Gelfond–Schneider would make $2^\lambda$ transcendental if $\lambda$ were algebraic irrational. Ordinary ABC on $3^K+D_0=2^S$ yields at best from $\operatorname{rad}(6D_0)\le6|D_0|$ a lower bound of order $\exp(-o(K))$ for the relative gap, not the asserted inverse power. Density-one statements about denominators do not control a possible exceptional set of periods.

[P][C] The middle column is the exponent in the cumulative **unmarked** bound (12), rounded up when necessary. Add one for (12)'s summed marked count. The final column bounds the exponent for distinct periods only.

| Input for $\mu$ | All cycles | Distinct periods |
|---|---:|---:|
| 9, Wave 41 | 8.49024 | .813741 |
| 7.616, Rhin | 7.184630 | .787099 |
| 6.616, weaker consequence of the published estimate | 6.241270 | .762560 |
| 4.116201, published | 3.883060 | .666458 |
| $2+\epsilon$, preprint input | $1.88672+o(1)$ | $.492606+o(1)$ |
| $1+\epsilon$, [H] for every $\epsilon>0$ | $.94336+o(1)$ | $.485428+o(1)$ |

For the last row the **marked** cumulative bound is $N^{1.94336+o(1)}$, and the primitive count is $o(N)$. The exponent saving also holds on any restricted family satisfying the same gap lower bound. No such infinite-range lower bound is inferred from the finite continued-fraction window in Wave 32.

## 4. A stationary bound with excursions

[P] Consider a uniform start on a disjoint union of primitive odd cycles for one fixed tripling map with $3\nmid d$. Let $R$ be the number of odd vertices, let $X\to\infty$, and use $1\le D<3$. Assume the fraction outside $[X,2^DX]$ is at most $\delta<1/12$. Define
$$
 \begin{aligned}
 e&=\min(D-1,1),\quad z=(e-(\lambda-1))_+,\quad \tau=(D-2)_+,\\
 b(D)&=\tfrac14\big[(e-2z)\log_2 10+z\log_2 33\big],\quad u=\delta/(1-6\delta),\\
 B(D,\delta)&=\frac{b(D)+\frac72[H_2(u)+8u+\tau]}{1-12\delta}.
 \end{aligned}
$$
Then
$$
 \boxed{\displaystyle\limsup \frac{\lambda\log_2 R}{\log_2 X}\le B(D,\delta).} \tag{14}
$$
There is no height cap on the outside positions. In particular $b(2)=.664522839\ldots$ versus $3238/4608$ for Wave 204's full-alphabet window estimate. The improvement uses the equality in law of two adjacent blocks of the same length.

### 4.1 Encoding omissions

Take $n=\lceil\log_3 X\rceil+6$, $l=\lceil(1/4+\eta)n\rceil$ for fixed $0<\eta<1/12$. The past has $n$ steps. Its final $3l$ steps form $P=P_1P_2P_3$ in pieces of length $l$. Follow with $G$ of length $3l$, and set $T=n+3l$. Require the six times $0,n-3l,n-2l,n-l,n,T$ to be inside the band. Call this event $E$ and put $b_*=\Pr(E^c)\le6\delta$ by stationarity. Work on $E$.

For $\theta=\log_2(x_0/X)+\epsilon_X$ let $B_t=\lfloor\theta+t\lambda\rfloor$, $u_t=B_t-\sum_{j<t}a_j$, $v_t=\{\theta+t\lambda\}$. Choose $\epsilon_X=o(1)$ dominating the absolute cumulative base-two log correction. Indeed on $E$ we have $X\le x_0\le |d|K3^{K-1}2^S\le |d|K3^{K-1}(3+|d|)^K$ by (1) and $|D_0|\ge1$. Thus $K\gg_d\log X$ and $T$ covers at most a bounded number of laps. The corrections have one sign, and (B) gives $|\Lambda|=o(1)$ uniformly on these cycles. Then at every inside position
$$
 0\le v_t+u_t\le D+2\epsilon_X .
$$
Split $\theta$ at the floor changes and all layer-availability changes for every $0\le t\le T$. There are $O_D(n)$ cells, counting boundary points separately. Within one cell $b_t'=B_{t+1}-B_t\in\{1,2\}$ is fixed and $u_{t+1}\le u_t+b_t'-1$.

Let $C$ record the cell, the outside mask, all outside layers, and which inside positions use layer 2. At most $(\tau+o(1))T$ positions can use that layer. Here and below, irrational rotations visit any arc of length $s$ in $(s+o(1))N$ of $N$ steps uniformly in initial phase. For a fixed nonconstant Fourier mode this follows from the bounded geometric sum. Approximating arc indicators above and below by continuous functions and then trigonometric polynomials gives the assertion, including varying endpoints by a fixed fine grid.

An outside run of $r\ge1$ positions is bracketed by two inside positions. Guess its first bracketing layer in three ways. The $r+1$ intervening positive valuations sum to at most $2(r+1)+2$ by telescoping. There are at most $2^{2r+4}$ lists by marking partial sums. This costs at most $8r$ bits in total. The expected fraction of outside positions given $E$ is at most $u$. Subadditivity and concavity of binary entropy give
$$
 H(C\mid E)\le T[H_2(u)+8u+\tau]+o(n).                         \tag{15}
$$
Write $s_t=\min(1,\max(0,u_t))$ for the clipped layer. Given $C$, these bits recover the entire layer sequence. Clipping preserves $s_{t+1}\le s_t+b_t'-1$. The first $n$ transitions determine the row since their valuation sum is at least $n\lambda-3$, and starts are in an interval of length $<8X$. The corresponding shortcut prefix determines the residue modulo two to that total power. The extra six steps suffice.

### 4.2 Three observations of one difference

Unless indicated, entropies now use the conditional law on $E$. Draw a row $U$ with that law. Given $C$ and its $G$ layers including both endpoints, draw a second row $U'$ independently with the same conditional law. Write $W$ for their signed clipped-bit differences on the $n$ past positions, excluding time $n$ where the layers agree. Denote the restrictions to $P_i$ by $W_i$.

**Claim.** Given $C$, any one $W_i$ determines $W$ for sufficiently large $X$. To prove it put $y_t=2^{2-u_t}x_t$. At the six anchor times these are integers of size $O(X)$. They may be dyadic rationals elsewhere. They satisfy
$$
 2^{b_t'}y_{t+1}=3y_t+d\,2^{2-u_t}.
$$
For each coupled pair the forcing difference is zero at frozen positions and elsewhere is $0$ or $\pm2d$, determined by the signed bit. Compare two pairs having the same $W_i$. Their difference of differences $w_t$ has zero forcing on that piece $[t,e')$ and on $G$, and bounded forcing everywhere else. Normalized multipliers on every interval lie between $1/2$ and 2 by the floor identity. Thus $3^l\mid w_{e'}$, $2^{B_T-B_n}\mid w_n$ by clearing powers at integer anchors. With $a_0=n-e'$ form
$$
 U_0=3^{a_0}w_{e'},\qquad V_0=2^{B_n-B_{e'}}w_n.
$$
The size is $O(3^{a_0+n})$, the difference $O(n3^{a_0})$ by telescoping, the divisibilities at least $3^{a_0+l}$ and $2^{B_T-B_{e'}}\asymp3^{a_0+3l}$ respectively. The Subspace product is $O(n3^{n-4l})$. As in §2.2 a single zero forces both zero. On any surviving line the ratio tends to one and equality violates the product of the two coprime moduli. Therefore $w_n=0$.

For the **backward** argument it suffices that each pair difference is dyadic, so reduction modulo 3 is defined. Starting with equal pair differences at $n$, the equation modulo 3 determines the preceding forcing difference uniquely because $0,2d,-2d$ are distinct modulo 3. Division then recovers the preceding difference exactly. Induction recovers $W$. This proof uses no integrality assertion at an excursion and no decoder for arbitrary sums of bits.

### 4.3 Entropy cancellation

Let $P,G$ denote the respective full layer blocks including terminal layers. Given $C,U,W$, the second past and the layer at $n$ are known, hence so is $U'$. Consequently
$$
 \begin{aligned}
 H(U\mid C)-H(G\mid C)
 &=H(U'\mid U,C)=H(W\mid U,C)\\
 &\le H(W\mid C)-H(P\mid C)+H(P\mid W,C).
 \end{aligned}                                                   \tag{16}
$$
The inequality is data processing because $P$ is a function of $U,C$. Under fixed $C$, each layer block and its valuation word determine each other up to the at most three choices of initial layer. Before conditioning, the two valuation words have identical laws by the cyclic permutation. For any block variable $V$, its unconditional entropy lies between the weighted average of its entropies on $E,E^c$ and that average plus one bit. The bad part costs at most $b_*\log_2 R$. Thus, returning to the good law,
$$
 H(G\mid C)-H(P\mid C)\le H(C\mid E)+
 \frac{b_*}{1-b_*}\log_2 R+O(1).
$$
Here conditioning on $C$ is charged once, by dropping it on the upper side. Also $H(U\mid C)=\log_2((1-b_*)R)-H(C\mid E)$.

For a fixed $C$ let $r_i(f)$ count possible first clipped strings on piece $i$ that admit a second with signed pattern $f$, ignoring the terminal layer. Then $H(P\mid W,C)$ is at most the sum of the three expected $\log_2 r_i(W_i)$ plus $O(1)$ for the terminal layer. Since $H(W_i\mid C)=H(W\mid C)$, the two $W$ terms on the right of (16) together are bounded by
$$
 \tfrac13\sum_{i=1}^3 \mathbb E_C\log_2\sum_f r_i(f)^3+O(1).
$$
Indeed $H(F)+\mathbb E\log_2 a_F\le\log_2\sum_f a_f$ by concavity of the log.

There are $(e+o(1))l$ potential free sites per piece where $v_t\le e+o(1)$. A forbidden transition $0\to1$ occurs on a nonwrap, $b_t'=1$. There are $(z+o(1))l$ adjacent pairs with both sites available and this restriction, since $v_{t+1}=v_t+\lambda-1$ there. These pairs are disjoint because $\lambda-1>1/2$. Ignore other restrictions. Frozen coordinates are constants and can only decrease the counts within each selected group. A single free site has multiplicities $2,1,1$ for its signed differences and hence cube sum 10. An allowed pair has strings $00,10,11$, with multiplicities 3 at zero and 1 at six other differences, hence cube sum 33. Products multiply these sums. Boundary cuts cost $O(1)$ sites. We obtain
$$
 \log_2\sum_f r_i(f)^3\le 4l\,b(D)+o(n).
$$
Combining (15)–(16), the coefficient left on $\log_2 R$ is $1-b_* /(1-b_*)\ge1-12\delta$. Divide by $n$ and let $\eta\downarrow0$. Since $T/n\to7/4$ in this limit, this proves (14). For zero outside fraction the loss above width 2 is just the price of freezing the third layer. No assertion of optimality is needed.

### 4.4 Consequences for whole cycles and their union

[P] If $X\le K^{P+o(1)}$, then $B(D,\delta)<\lambda/P$ forbids occupation $\ge1-\delta$ eventually. For the bottom band take $P=1+\mu$. For cycles confined to a strip of width $D$, let $\theta_D=B(D,0)/\lambda$. For $N\le K<2N$ and a common map, bin the minimum in a fixed fine logarithmic mesh. All members of a bin lie in a common strip enlarged by one mesh width. There are $O(\log N)$ bins by (12), and $X\ll N^{1+\mu}$ throughout. The minimum height tends to infinity uniformly since bounded minima give finitely many cycles. Apply (14) to each union, then shrink the mesh, using continuity. This gives
$$
 \sum_{\substack{C:\ N\le K_C<2N\\ B_C/M_C\le 2^D}} K_C
       \le N^{(1+\mu)\theta_D+o(1)}.                              \tag{17}
$$
Divide by $N$ for unmarked cycles. If $(1+\mu)\theta_D<1$ there are only finitely many. The same argument allows an outside fraction $\delta$ for bottom bands, replacing $\theta_D$ by $B(D,\delta)/\lambda$. It also works for bands elsewhere with a specified polynomial ceiling on $X$.

[C] For example $\theta_{1.5}<.261988$, $\theta_{1.65}<.324177$, $\theta_2<.419268$. The published input gives at most $N^{.340383+o(1)}$ primitive cycles of width at most $1.5$ in this period interval. The preprint input gives finiteness through width $1.65$ and at most $N^{.257802+o(1)}$ cycles through width 2. In fact a positive proportion must escape in the strict cases below.

[P][C] Let $D_*$ solve $B(D_*,0)=\lambda/(1+\mu)$. Every infinite sequence satisfies $\liminf B/M\ge 2^{D_*}$. In the last two rows use the indicated limiting exponent by taking $\epsilon\downarrow0$. The decimal widths and ratios are rounded down. Each last-column entry gives a band width and a fraction that must lie outside **every** such band with bottom $X\le K^{1+\mu+o(1)}$ eventually. This includes the bottom band. A bounded $X$ is immediate by distinctness.

| Linear-form input | $D_*$ | Ratio floor | Width and escaped fraction |
|---|---:|---:|---:|
| Wave 41, 9 | 1.190848 | 2.282 | 1.18, .00005 |
| Rhin, 7.616 | 1.221504 | 2.331 | — |
| 6.616 | 1.250588 | 2.379 | 1.24, .00005 |
| Published, 4.116201 | 1.373027 | 2.590 | 1.35, .0001 |
| Preprint, $2+\epsilon$ | 1.683704 | 3.212 | 1.65, .0001 |
| [H] $1+\epsilon$ | 2.036559 | 4.102 | 2.03, .0001 |

For these five tests the upper bounds on $B(D,\delta)$ are respectively $.153733,.203592,.298988,.522395,.778418$. This controls a positive proportion of the orbit.

## 5. Which entropy, and which circuit count?

### 5.1 Height quantiles force block entropy

[P] The invariant probability of an individual finite cycle has Kolmogorov–Sinai entropy **zero**. Every coded block is a function of a start with only $S$ choices. For the shortcut code let $H_t$ denote the Shannon entropy of a $t$-bit block at a uniform cyclic start and $N_r$ the number of shortcut states below $2^r$. Then for all $r,t\ge1$
$$
 \frac{N_r}{S}\log_2 N_r\le H_r\le\lceil r/t\rceil H_t,\qquad
 H_t\le H_2(K/S)+(t-1)
 \left[\frac KS H_2(m/K)+\frac{S-K}S H_2(m/(S-K))\right].          \tag{18}
$$
Take zero terms by continuity. The first inequality conditions on the small inputs and uses parity injectivity. The second uses stationarity and subadditivity. For the third, condition each new bit just on its predecessor. Each direction of change occurs $m$ times cyclically when both symbols occur. The constant-word convention in (18) uses zero changes. For a primitive cycle the shortcut states are distinct, since any repeated state would give an earlier odd return.

For positive tripling offset let a fraction $f>0$ of odd vertices lie below $K^{P+o(1)}$, with fixed $P$. The same asymptotic lower fraction holds for shortcut vertices after a fixed enlargement of the ceiling. Indeed the sum of increments of $\min(\log_2 y,\log_2 Y)$ around the shortcut lap is zero. Inputs above $2Y$ contribute zero, since their images are still above $Y$. All remaining inputs contribute at least $-1$ apiece and at least $\lambda-1$ on odd inputs with $3y+d\le2Y$. Hence $\#\{y\le 2Y\}\ge\lambda\#\{x_i:3x_i+d\le2Y\}$ for $Y$ large. For $d<0$ the same argument loses $o(1)$ in the sum by (B).

In any subsequential limit of the cyclic shortcut measures with this lower fraction, take $r=P\log_2 K+o(\log K)$ large enough for that ceiling. For each fixed $t$, (18) and $S/K\to\lambda$ give the entropy-rate bound
$$
 h_{\rm lim}=\inf_t H_t^{\rm lim}/t\ \ge f/P,\qquad
 H_2(s)+(\lambda-1)H_2(s/(\lambda-1))\ge\lambda f/P              \tag{19}
$$
for any associated limit $s$ of $m/K$. The first equality follows by subadditivity for the stationary limit. For a direct odd-word version, if $N$ odd vertices are below $2^r$, the entropy of $r$ valuations is at least $(N/K)\log_2 N$ because their first $r$ shortcut bits are determined. The shortcut statement avoids any continuity assumption for entropy on an infinite alphabet.

[C] Conservative lower bounds for $\liminf m/K$ from (19) use $P=1+\mu$. The left side increases up to $s=(\lambda-1)/\lambda$, by differentiation.

| $\mu$ | $f=1$ | $f=1/2$ |
|---|---:|---:|
| 9 | .0103 | .0044 |
| 6.616 | .0145 | .0062 |
| 4.116201 | .0241 | .0100 |
| 2, limiting | .0494 | .0197 |
| 1, limiting | .0889 | .0334 |

[P] Thus $m=o(K)$, or convergence to a zero-entropy shortcut process, forces $\#\{i:x_i\le K^P\}=o(K)$ for **each fixed** $P$. Otherwise extract a positive fraction subsequence and a converging subsequence of all finite binary block distributions by compactness. This contradicts (19). Every fixed positive quantile, including the median, then exceeds every power of $K$, even after division by $M$ by (12). Equivalently, a bounded median-to-minimum ratio forces the bounds in the $f=1/2$ column. A bounded peak ratio forces the $f=1$ column. A polynomial ceiling on the minimum alone supplies neither fraction.

### 5.2 An unconditional multiscale circuit obstruction

[P] For $3x+1$, **uniformly over all rotations** beginning at a shortcut state $x\le K^P$ for fixed $P$, consider the disjoint shortcut intervals
$$
 [t,4t),\qquad t=4^j,\qquad 4P\log_2 K+10\le t,\quad 4t\le K.
$$
Except for $O(\sqrt{\log K})$ scale indices, each such interval contains $\gg\log\log K$ one-runs, counting a partial boundary run. The exceptional indices may be taken common to all the indicated rotations and all cycles in a dyadic period class (using common cutoffs). In particular
$$
                       m\gg\log K\log\log K.                     \tag{20}
$$
The total order in (20) is also available from [Weaver's periodic-dictionary estimate](https://rstation.ai/problems/collatz/papers/15/v2). We give the scale argument for the cycle case, where total reciprocal mass makes removal of vanishing subsums unnecessary.

**Quantitative input.** Use [Evertse–Ferretti, Corollary 1.3 and (1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=5) over $\mathbb Q$ at $\infty,2,3$. In dimension $s\ge2$ take independent coordinate or total-sum forms at each place. For fixed exponents $\alpha_{iv}\le0$ summing to $-s-\epsilon$, $0<\epsilon\le1$, require $|L_{iv}(z)|_v/\|z\|_v\le H^{\alpha_{iv}}$ for a primitive integer vector of height $H=\|z\|_\infty$. Outside a subspace defined by nonempty vanishing subsums, either $H<s^{s/\epsilon}$ or $H$ belongs to at most
$10^6 4^s s^{12}\epsilon^{-2}\ln(6s/\epsilon)$ intervals $[H_i,H_i^\omega)$ with $\omega=2s\epsilon^{-1}\ln(6s)$. The locations need not be known.

**Encoding.** For clarity take $d=1$. Write $y=T^t x$, $Y=T^{4t}x$, $L=3t$, and $k$ for the ones in the interval. Since $T(z)+1\le(3/2)(z+1)$, $\log_2 y\le L/2$ for large $K$. There is at least one 1, else $Y<1$. For each maximal interval $[a,b)$ of ones relative to this block, with prefix counts $k_a,k_b$, take the two coordinates
$$
          2^a3^{k-k_a},\qquad -2^b3^{k-k_b}.
$$
Together with the root $A=3^k y$ their sum is $2^L Y$ by telescoping within runs. The nonroot terms have distinct binary valuations, so no subsum among them vanishes. Each magnitude divided by $A$ is at most $\exp(|\Lambda|)$ divided by the actual shortcut state at the corresponding boundary, by the open product identity. Boundaries are distinct times on less than a lap. The reciprocal sum of all shortcut states tends to zero by (A), so all these magnitudes together are $o(A)$. No root subsum vanishes either.

Remove the common gcd $g$, supported on 2 and 3. As $g$ divides both the root and the sum, $g\le yY$ by taking the 2-part from the former and the 3-part from the latter. Thus the primitive height $H=A/g$ satisfies
$$
 L/2-O(1)\le\log_2 H\le (\lambda+1/2)L .
$$
Use coordinates except at 2, where the sum replaces the root. The unnormalized product is at most $y2^{-L}$ since the nonroots are signed units away from 2 and 3, and the root contributes $y3^k 3^{-k} |y|_3\,|2^L Y|_2$. Primitive scaling leaves this unchanged by the product formula. After local norm division the product is at most $H^{-s-1/5}$ for large $L$.

**Uniformity in dimension.** For a nonroot after division the two nonnegative exponents $v_2(z_i)\ln2/\ln H$, $v_3(z_i)\ln3/\ln H$ lie in $[0,1]$ and are oppositely ordered. Their negatives are the finite local log ratios and their sum minus one is the real ratio in log base $H$. Round the two arrays down to multiples of $1/(100s)$, use their negatives at the primes and the rounded sum plus $2/(100s)$ minus one, capped at zero, at infinity. This dominates each actual exponent, with total excess at most $4/(100s)$ per nonroot. The root's real exponent is zero. Round its two finite log ratios up on the same grid. They lie in $[-2,0]$ since the sum has magnitude at most $2H$ for large cycles. Total excess is less than $1/10$. Scale all bounds towards zero to sum to $-s-1/10$. There are $\exp(O(s))$ possible systems, since each ordered array has at most $\binom{101s}{s}$ choices and the root costs a polynomial factor.

For at most $r$ runs we have $s\le2r+1$. The small-height range in the input covers $O(\log(r+2))$ possible indices $j$, and each exceptional interval covers $O(\log(r+2))$ indices by $\log H\asymp4^j$. Summing over systems and dimensions covers at most $\exp(O(r))$ indices **independently of the starting rotation**. Choose $r=\lfloor c_0\log\log K\rfloor$ with a sufficiently small absolute $c_0>0$. This proves the scale assertion. Starting at the minimum, allowed by (12), gives $\gg\log K$ disjoint intervals. Counting a partial run costs at most one extra per cut, proving (20).

## 6. Why an exact lap does not supply another small factor

[P][R] At a fixed signature, distinct odd roots, whether from one cycle or two, satisfy
$$
 D_0(x-y)=d(Q_x-Q_y).
$$
Equation (3) transports the congruence at every prime power dividing $D_0$ by a unit. Thus testing all rotations for $D_0\mid dQ$ has exactly the information content of one rotation. The dependence is exact.

There is a quantitative obstruction to using the two full-lap coordinates in the argument of §2. Put $z=x-y\ne0$, $U=3^K z,V=2^S z$, and let $z_*$ be the positive part of $|z|$ prime to 6. The exact Subspace product with real forms $U,V-U$ and finite coordinates is
$$
       |U||V-U||U V|_2|U V|_3=\frac{|D_0|}{2^S}\,z_*^2.         \tag{21}
$$
For distinct long cycles or rotations at a common tripling signature this is $\gg K^{-\mu}$ under $\mathrm{LF}(\mu)$, since $|1-e^{-\Lambda}|\asymp|\Lambda|$ near zero. The height is at least exponential in $K$. Even dividing out $z$ entirely leaves the lower bound. Comparing a point with itself after a lap gives the zero vector. Thus this particular pair argument cannot buy the fixed negative power of height required by the theorem. In contrast, two **short** blocks on the same or different cycles do give that power in (7). Their total useful precision has to exceed the starting interval scale with a fixed margin. Duplicating a block one lap away is outside this calculation. No impossibility claim is made about every higher-dimensional use of periodicity.

[P] The reduced denominator for the unit-offset rational root has magnitude
$$
           b(w)=|D_0|/\gcd(D_0,Q).
$$
It is the same at every rotation. An integer $qx+d$ root requires and, at compatible sign, is implied by $b(w)\mid d$. In particular, the two $K=17$ roots below have $b=5$, and both $K=41$ roots have $b=29$. Their offsets exactly pay the residual denominators. Neither $b\mid1$ nor a single new prime-power test is produced by rotating. Estimates (A), (14), (19) and (20) are asymptotic or conditioned on their stated hypotheses. They do not individually certify or reject small cycles at an unknown cutoff.

[R] Bounded range by itself does not show that a rational denominator is asymptotic to $3^K$. For a word with bounded prefix discrepancy $A_i-i\lambda=O(1)$ and $S-K\lambda=O(1)$, subtracting prefixes around a rotation gives $Q_j\asymp K3^K$, hence bounded range. Cancellation in $D_0$ is separate. Clearing the common denominator changes the offset to $b$ and changes the integer height by the same factor. Neither the fixed-offset constants nor the small-height entropy budget are uniform in this operation. The transfer families of Wave 203-Astra-A §6 can be chosen with exponentially large denominators. That existential assertion is different from a universal denominator estimate.

## 7. Exact control matrix

**[C] Integer cycles.** Each row starts at its actual minimum. $L$ is the lower median. $J_{1/2},J_1,J_{3/2},J_2$ maximize the number of odd points in a **closed** band of that width over all bottoms. A maximizing bottom can be taken at a state by increasing it to the first included state. $F/R$ gives the count in $[M,4M]$ and the number of those starts staying there for the next $2\lceil\log_q M\rceil$ odd edges. $P_4$ counts different circular four-bit shortcut factors, allowing repeated laps.

| $q,d$ | $M$ | $K,S$ | $m$ | $L$ | $B$ | $J_{1/2},J_1,J_{3/2},J_2$ | $F/R$ | $P_4$ |
|---|---:|---|---:|---:|---:|---|---|---:|
| 3,1 | 1 | 1,2 | 1 | 1 | 1 | 1,1,1,1 | 1/1 | 2 |
| 3,−1 | 1 | 1,1 | 0 | 1 | 1 | 1,1,1,1 | 1/1 | 1 |
| 3,−1 | 5 | 2,3 | 1 | 5 | 7 | 2,2,2,2 | 2/2 | 3 |
| 3,−1 | 17 | 7,11 | 2 | 41 | 91 | 2,4,5,6 | 6/0 | 9 |
| 3,5 | 1 | 1,3 | 1 | 1 | 1 | 1,1,1,1 | 1/1 | 3 |
| 3,5 | 19 | 3,5 | 1 | 31 | 49 | 1,2,3,3 | 3/3 | 5 |
| 3,5 | 23 | 3,5 | 2 | 29 | 37 | 2,3,3,3 | 3/3 | 5 |
| 3,5 | 187 | 17,27 | 6 | 1091 | 2773 | 4,7,10,12 | 5/0 | 16 |
| 3,5 | 347 | 17,27 | 7 | 787 | 3397 | 4,8,9,11 | 11/0 | 14 |
| 3,7 | 5 | 2,4 | 1 | 5 | 11 | 1,1,2,2 | 2/2 | 4 |
| 3,29 | 1 | 1,5 | 1 | 1 | 1 | 1,1,1,1 | 1/1 | 5 |
| 3,29 | 11 | 9,17 | 5 | 53 | 121 | 4,6,7,8 | 2/0 | 14 |
| 3,29 | 3811 | 41,65 | 13 | 118435 | 2277097 | 5,8,11,13 | 5/0 | 16 |
| 3,29 | 7055 | 41,65 | 16 | 68227 | 1051393 | 6,11,14,18 | 10/0 | 16 |
| 5,1 | 1 | 2,5 | 1 | 1 | 3 | 1,1,1,2 | 2/2 | 5 |
| 5,1 | 13 | 3,7 | 1 | 33 | 83 | 1,1,2,2 | 2/0 | 7 |
| 5,1 | 17 | 3,7 | 2 | 27 | 43 | 1,2,3,3 | 3/3 | 6 |

[R][C] The odd range at 187 is **$2773/187$**. Its first six states are $187,283,427,643,967,1453$. The $3x+7$ starts 3811 and 7055 first hit 5 in 12 and 34 odd steps respectively and then alternate between 5 and 11. The $11/0$ entry at 347 refutes replacing visits by long survivors. For $q=5$, $1/\log_2 5<1/2$, so the high-weight binomial upper tail of §2.1 cannot run in that direction. Exact cycle identities, (10) and the finite coding inequalities remain available.

[C] An independent scan of every odd minimum allowed by (2), stopping on an earlier return or a smaller state, gives exactly the following primitive counts. The parenthesized numbers count marked odd roots. Both signatures are coprime.

| $(K,S)$ | $3x+1$ | $3x-1$ | $3x+5$ | $3x+7$ | $3x+29$ |
|---|---:|---:|---:|---:|---:|
| 17,27 | 0 | 0 | 2 (34) | 0 | 0 |
| 41,65 | 0 | 0 | 0 | 0 | 2 (82) |

At the first signature $D_0=5077565$ and the two numerators are $189900931,352383011$. At the second $D_0=420491770248316829$ and they are $55258418497115015011,102295497900064663055$. The mechanical floor words have $\gcd(Q,D_0)=1$ at all four requested small signatures. Independent full enumeration of all odd-marked words through $S=12$ agrees with (4) on all six integer maps, including repetitions and scaled cycles such as the fixed point 5 for $3x+5$.

### 7.1 Large-period profiles

[C] These arithmetic profiles test necessary conditions only. Use the floor parameter $X_0=2^{71}=2361183241434822606848$ from [Bařina's verification](https://doi.org/10.1007/s11227-025-07337-0) as an external input, not a computation repeated here. The columns are floors of $K/(3\Lambda)$, $K/(4\Lambda)$ and $97\cdot91/(162\Lambda)$. The first is a minimum ceiling. The latter two test a **verified convergence floor** using [Hercher, Theorem 27 and Corollary 17](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf), the last under $m\le91$. They cannot be used with an arbitrary orbit minimum in place of the verified floor.

[P] The elementary [Simons–de Weger circuit calculation](https://www.impan.pl/shop/publication/transaction/download/product/82263?download.pdf=) also gives $\Lambda<m/M$ for $d=1$. Indeed a run of $k$ ones followed by $l\ge1$ zeros from $y$ to $y'$ satisfies $3^k(y+1)=2^k(2^l y'+1)$. Multiplying gives $e^\Lambda=\prod (1+1/y)/(1+1/(2^l y'))$. Also $2^k\mid y+1$, so $k\le\log_2(y+1)$ and $y'+1\le(3/2)^k(y+1)$. Iteration gives $K\le\log_2(M+1)(\lambda^m-1)/(\lambda-1)$.

| $K$ | $S$ | Minimum | Verified floor | Floor if $m\le91$ |
|---:|---:|---:|---:|---:|
| 17 | 27 | 146 | 110 | 1412 |
| 41 | 65 | 1192 | 894 | 4753 |
| 306 | 485 | 99780 | 74835 | 53302 |
| 15601 | 24727 | 285817586 | 214363189 | 2994717 |
| 665 | 1055 | 319 | 239 | 78 |
| 35437 | 56167 | 24919 | 18689 | 114 |
| 190537 | 301994 | 984572810980 | 738429608235 | 844671580 |
| 397573379 | 630138897 | 1252079477257659530 | 939059607943244647 | 514794581398 |
| 72057431991 | 114208327604 | 4358487209795430953242 | 3268865407346573214932 | 9887269274851 |
| 137528045312 | 217976794617 | 51012555828807148352152 | 38259416871605361264114 | 60632458675414 |
| 11571718688839 | 18340740190704 | 299087729791847977584654083 | 224315797343885983188490562 | 4224935622121200 |

[C] The first eight rows fail the minimum test at $2^{71}$. The last three clear the first two displayed necessary tests and fail the $m\le91$ test. Passing a test does not assert feasibility. Of the first four fractions $S/K$, $27/17=(8+19)/(5+12)$ is intermediate. The other three are principal upper convergents. The integer check uses interval continued fractions.

### 7.2 Rational and polynomial controls

[C] The paired words use the exact tiles of Waves 202-Astra-A §2 and 203-Astra-A §6. Concatenation satisfies $Q(uv)=3^{|v|}Q(u)+2^{\sum u}Q(v)$, and padding a last letter changes no local numerator. The first two cases use $P_2$ followed by zero or two $E_0$ tiles. At 306 and 15601 the switch indices starting at zero are respectively $\{2,3,5,7,8,9\}$ and $\{0,3,7\}$. The replay contains all digits and padding rules. It tests exact valuation and least return after clearing each denominator. At the common tile cut $Q_Y=5Q_X$. After moving the first eight letters at the first two signatures the identity becomes $8Q_{Y'}=5Q_{X'}-3D_0$.

| $K$ | $\gcd(Q_X,D_0),\gcd(Q_Y,D_0)$ | Reduced denominator bits $X,Y$ | Floors of odd ranges $X,Y$ | Mechanical $\lfloor Q/D_0\rfloor$ |
|---:|---|---|---|---:|
| 17 | 1,5 | 23,20 | 17,16 | 108 |
| 41 | 1,1 | 59,59 | 31,18 | 867 |
| 306 | 929,929 | 466,466 | 303,71 | 72058 |
| 15601 | 1,5 | 24712,24709 | 2052,480 | 206178386 |

[P][C] In $\mathbb F_2[t]$ write masks with bit $i$ for the coefficient of $t^i$. Use carry-free multiplication and remove all powers of $t$ after $(1+t)x+b$. Above $\deg b$ degree cannot increase, and from at most $\deg b$ it cannot cross upwards. A cycle wholly above would have all valuations one, forcing $x=b$ by subtracting the fixed solution and using $t^K\ne(1+t)^K$. Exhaustive odd-mask enumeration therefore gives the complete least odd period lists for offsets $1,13,31,35$ as $(1),(1,2),(1,3),(1,1,1,2)$. For mask 5, $q=1+t^2$, $b=1$, $K=2^j$, $S=2K$, Frobenius gives $t^S-q^K=1$. The primitive word $(1^{K-1},K+1)$ works at every such $K$, checked through 256. The polynomial rotation identity follows by the same expansion, but no ordered real logarithm or pair of rational-place norms is available. Also $Q(1)=1$ for both multipliers while mask 5 vanishes at 1, precluding that polynomial factor transfer.

[R][C] A variable offset can pass two local forward letters and the first inverse while changing the score. At 7 the genuine next state is 11 and offset 25 gives 23. Both initial pairs of valuations are $11$, $3\mid 2\cdot23-1$, yet the two-step numerators are $3+2$ and $75+2$. This breaks the common forcing and the fixed normalized residue code. As a separate seam check the genuine open path $235\to233$ with $(17,27)$ gives $D_0\cdot235=Q+2\cdot2^{27}$.

## 8. Next target for `NoNontrivialCollatzCycles`

[P] Use the **least positive member of the entire basin** of each nontrivial cycle, denoted $z$, instead of assuming that its least periodic member has no smaller incoming branches. This distinction is measurable in the controls. The basin here consists of integers eventually entering that particular cycle. Distinct cycles give different $z$.

Put $n=\lfloor\log_2 z\rfloor+1$, $t=24n$. Define $\mathcal A_n$ using only finite open computations on odd $z\in[2^{n-1},2^n)$. Keep $z$ if

1. its first $t+1$ shortcut states are distinct and at least $z$,
2. none is in $\bigcup_{1\le y<z}\{T^j y:0\le j\le t\}$,
3. the first $t$ parities have $k$ ones with $3^k\ge 2^{t-1}$.

Every nontrivial $3x+1$ cycle supplies a member. The least basin element is odd, since an even one immediately decreases. Descent or a smaller incoming branch contradicts minimality. Wave 17D's `raw_floor_6174023680` gives $n\ge33$, Wave 20C's `seventy_three_anchored_to_frozen_iter` gives $K\ge190537$, and Wave 34's `primitive_nontrivial_frozen_cycle_min_le_K_pow_ten` gives $3z\le 3M\le K^{10}$. Hence $24n<K$ since $24(1+10\log_2 K)<K$ at the lower endpoint and the difference increases thereafter. An earlier repetition would already exhibit the eventual period, impossible. Finally $T^t z\ge z$ and the total log correction is at most $t/(3z)<\ln2$, giving condition 3.

**[H] A quantitative intermediate target** is $|\mathcal A_n|\ll 2^{.19n}$. This would imply $O(N^{.972079})$ primitive cycles up to $N$ by summing to $n\le 5.116201\log_2 N+O(1)$. The exact break-even exponent in this reduction is $1/5.116201$. For absence it suffices to prove emptiness from some effective scale and exhaust the prefix starting at $n=33$. This test is stronger than a cycle-only exclusion and may be difficult even on escaping paths. It imposes neither a return nor a denominator division.

**[P] Where the required saving must come from.** There are at most $2^{ht+O(1)}$ weight-eligible words by the tangent estimate. Each has an odd-source candidate only if the canonical residue $-3^{-k}F(u)\bmod 2^t$ belongs to the specified $n$-bit interval. For such hits all three tests are exact finite predicates. A uniform fraction on the order of $2^{n-t+o(n)}$ after the smaller-branch deletions would give a negative exponent since $24(1-h)-1>.20106$. This is only a scaling calculation. The critical clock multiplier in the uniform model is $1/(1-h)=19.98222668\ldots$.

[R] The XOR calculation bounds balanced fourth moments. It gives no comparable bound on this one specified short interval. The second condition is the additional arithmetic to exploit. For $3x+1$, whenever an observed state $v$ has $2v\equiv1\bmod 3$, the odd inverse $(2v-1)/3$ is an actual positive predecessor. At greater depths the same test must retain the *size* and the exact additive term along the whole inverse branch. Replacing 1 by $d$ changes the branch and all its size comparisons. More precisely, for each observed $v$ and each length-$j$ inverse word $w$ ($0\le j\le t$) of weight $l$, delete the start if
$$
  F(w)\equiv 2^j v\pmod {3^l},\qquad 0<2^jv-F(w)<3^l z.
$$
[P] This is exact. The quotient is a positive integer $y<z$. Reducing the affine equation modulo $2^j$ puts $y$ in the unique parity cylinder of $w$, so $T^j y=v$. Conversely every smaller merger produces these tests. The next calculation is a joint count of small binary representatives avoiding these **located** ternary congruences at every observed phase. Marginal residue mixing alone cannot establish this. No estimate at the required scale is known here.

[C] Finite probes find the starts $123,171,2531,5859$ feeding $187,347,3811,7055$ respectively. Each has no smaller merger within the tested clock and does not descend there. Each repeats within that clock, so it fails the distinctness condition. Infinite basin minimality remains untested for these witnesses. Over all odd inputs of bit lengths 2 through 11 none of the five tripling maps passed condition 1. For $5x+1$, 353 passed condition 1 and 142 passed all three with 5 in the weight test. The scale comparison with $h$ fails for that map. The small screen does not test the required tail.

## 9. Verification and evidence boundary

[C] Run `bash replay.sh` beside the five Python sources and their reference outputs. The replay uses only integers and exact fractions, a 240000 KiB virtual-memory cap, a 12-second timeout per Python process and a strict total check below 20 seconds. The complete run returned **PASS, 0 errors** in under five seconds on the verification host. No network or Lean process is needed.

| Evidence | Exact predicate checked |
|---|---|
| `bounds.py` | Outward log intervals for (6)–(8), (12)–(14), (17), (19), root brackets, gap profiles and continued fractions. Reduce to $1\le x\le2$ and use $2\sum_{j<76}u^{2j+1}/(2j+1)$ with $u=(x-1)/(x+1)$. At scale $2^{220}$ the omitted tail is below one unit. Recurrence rounding contributes below $9/8$ per term and final divisions below one each, covered by 200 units. |
| `atlas.py` | Least returns, all odd blocks and rotations, signs, denominators, (2), (4), (10), median and band maxima, parity lifting and (18) through a lap, cutoff counts and run coordinates. It checks (21) on 3972 pairs including the analogous quintupling identity. Of 10280 tripling shortcut blocks containing ones, 10000 pass strict root dominance. The proof uses it only asymptotically. |
| `energy.py` | All words of lengths 1–10 on the six integer maps, both Bernoulli tilts, modular and integer energies, 15 signed product languages and 240 phase samples. Finite Cauchy checks keep actual ambiguity multiplicities in 6188 cells, including 670 ordered off-diagonal pairs. |
| `other.py` | Paired rational roots, every cleared edge, floor words, complete linear polynomial census, quadratic Frobenius witnesses and both seam controls. |
| `screen.py` | Short inverse and forward tests, repeated starts and distinct-prefix counts. The inverse formula agrees with direct enumeration on 2402 hits for $1\le j\le7$, $1\le y<64$, $1\le v<128$ over all six integer maps. |

[P] The finite entropy checks use $2^{NH} = N^N/\prod_i n_i^{n_i}$ for a histogram of total $N$, so comparisons reduce to integers. The interval prefactor 2 in the finite sample is only a diagnostic. In particular the replay does **not** supply the Subspace onset, an all-height numerical prefactor, a proof of an external Diophantine theorem, a fresh convergence verification to $2^{71}$, or evidence that any nontrivial positive $3x+1$ cycle exists.

**Audit outcome.** `NO_SUBSTANTIVE_GAP_FOUND` for the stated informal implications relative to the named inputs. The independent checks addressed the counting convention, height uniformity, the two different entropy limits, phase conditioning, subspace exceptions and real control cycles. The open step is a genuinely pointwise positive-representative estimate. The global and stationary estimates are compatible with a sparse family of high-excursion cycles.
