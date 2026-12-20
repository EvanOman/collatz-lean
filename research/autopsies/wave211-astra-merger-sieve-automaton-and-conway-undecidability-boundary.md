# Wave 211-Astra — Condition 2 Merger Sieve Automaton ($\mu_3(\mathcal{M}_{<1/R}) = \Theta(R^{-2})$, Flat-Band Entropy `0.78695` Smashing `0.90479`, & Growing-Depth Unrestricted Barrier, `Test 546`) + Conway–Kurtz–Simon Undecidability Boundary for Standard-Parity Periodic-Offset Maps ($M_* = 4$ Universal Escape, $M_* = 8$ Mean-Valuation-2 Escape & Non-Density Contracting Basins, `Test 547`)

> **Wave Status:** **`[P][C][R]` Sharp Condition-2 & Conway-Boundary Resolutions (Candidate Dossier #226 — Elimination Filter Tests 546–547)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11/Python & markdown synthesis per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `211-Astra-A` (`6.33 s`, `0` errors across `702` census rows & exact entropy certificates) + `211-Astra-B` (`5.59 s`, `0` errors across `330,925` table evaluations & two million-step orbits) under `ulimit -v 240000` and `timeout 12s`.

---

## Part I — Wave 211-Astra-A (`Test 546`): Condition 2 Merger / Coalescence Sieve Automaton on Minimal Basin Elements $\mathcal{A}_n(t)$, $3$-Adic Downward-Ancestor Measure & Growing-Depth Barrier

# Merger avoidance on open Collatz paths

## Results

**[P]** For the shortcut map, the Haar probability that a unit admits an inverse path of multiplier below $1/R$ is strictly less than one even at $R=1$. It is $\Theta(R^{-2})$ as $R$ increases. The transition in the number of inverse odd steps occurs at $(\log_2 3-4/3)^{-1}\log_2 R$. The proof controls overlaps between paths of different lengths.

**[P][C]** In a fixed band $[z,32z]$, testing six inverse odd steps at every shortcut state gives a word entropy in $[0.786949740431,0.786949748277]$ bits per step. Without any inverse test the same band already costs at most $0.816456397002$. The tighter figure gives an effective upper exponent for the number of genuine starts in this band at every clock $t\ge n$. A constant residue matrix alone misses both effects. The exact strip calculation also tracks an irrational rotation.

**[P]** At the binary horizon, let $p=1/\log_2 3$ and $h=H_2(p)$. The limsup exponent of genuine non-descending starts is still $h$ after checking **every phase against every inverse path with at most $\lfloor pn\rfloor$ odd steps**, with no bound on the intervening halvings. The same lower result holds through $n+\lfloor n^{4/5}\rfloor$ forward steps. The proof uses the earlier two-horizon non-descent bound as a stated input. There is a separate obstruction even to unbounded-depth symbolic sieves. With one common initial ternary coordinate and the positive integer lift left free, $2^{ht-o(t)}$ words pass all depths in the limiting affine order, with maximum log rise $o(t)$.

**[R]** These obstructions leave different information available. The first stops near the binary horizon. The second loses the prescribed octave. Neither supplies a lower bound at all linear clocks for genuine starts. Conversely the fixed-band saving gives no new unrestricted exponent below the rectangular moment floor. A bound for component minima alone does not imply the proposed no-landing estimate.

**[C][H]** The census has 702 rows with both finite clocks and five bands. The unbounded earlier-source clock is settled throughout for every requested map except $5x+1$. For that map the replay gives rigorous upper bounds, exact zeros where forced, and an explicit late-return condition for the remaining cells. Positive survival to a high crossing does not settle future returns.

**[P]** Tags apply to the following argument or table. [P] records a proof, with prior inputs identified where used. [C] records replayed finite arithmetic. [R] identifies a failure or a limit on an inference. [H] marks an open question. Logarithms have base two unless marked otherwise.

## 1. Two clocks and two kinds of minimum

**[P]** Set $T(x)=x/2$ on even inputs and $(3x+1)/2$ on odd inputs. Put $I_n=[2^{n-1},2^n)\cap\mathbb N$, $v_i=T^i z$, $\lambda=\log 3$, $k_s=\sum_{i<s}(v_i\bmod2)$, $b_s=\lambda k_s-s$. We use
$$
 B_n(t)=\{z\in I_n:\min_{0\le i\le t}v_i\ge z\},\qquad
 A_n(t;J)=\{z\in B_n(t):v_i\ne T^j y\ (1\le y<z,\ 0\le i\le t,\ 0\le j\le J)\}.
$$
Write $A_n(t)=A_n(t;\infty)$. A superscript $[L]$ on $A$ instead limits the **number of odd inputs** on the earlier path to $L$, with arbitrary total length. A subscript “flat” adds $\max_{i\le t}v_i\le Rz$. Every survivor is odd for $t\ge1$. The earlier least-basin and multi-horizon reports (206 and 207, both Part II §1) use $J=t$, distinctness and an endpoint weight test. These definitions must be kept separate. The census here uses precisely the two displayed conditions and gives the equal-clock variant alongside them.

**[P]** With $J=\infty$ the only state that needs testing is $v_t$. A meeting at $v_i$ can be extended by $t-i$ steps on both sides. Thus $z$ must be the least positive source of $v_t$, including the zero-step source. This extension can exceed a finite budget. For any deterministic map, intersection of forward paths is an equivalence relation. A component minimum is in $A_n(t)$ for every $t$, even when its orbit eventually repeats. Conversely membership for every $t$ characterizes that minimum. The cycle minimum has this property precisely when it equals the component minimum. The ordinary $3x+1$ step skips no odd state under shortcut compression, and a meeting at a skipped even value gives a shortcut meeting after halving. Component minima are unchanged.

**[C][R]** For $3x+5$, $123\mapsto187$ and 187 is the minimum on a 27-step shortcut cycle. Therefore 187 fails even at $i=0$ under the unbounded earlier clock. A distinctness requirement would also remove the least source itself after its first repeat.

**[P]** Use the rate $\gamma_D(C)=\limsup_n n^{-1}\log\max(1,|D_n(\lfloor Cn\rfloor)|)$ and $\gamma_D(\infty)=\inf_{C>0}\gamma_D(C)$. This last operation need not commute with taking the infinite-time intersection. A bound $\gamma_A(\infty)<\beta$, $\beta>0$, bounds the number of components with minimum below $X$ by $O(X^\beta)$ by taking one sufficiently large fixed clock and summing octaves. This includes components of cycles with cycle minimum below $X$.

**[R]** A miss of $[1,B]$ is a statement about the future of the particular start. An earlier source may visit the floor before joining that future. For example the map $1\mapsto 2\mapsto 3\mapsto\cdots$ has one least source and natural miss density one for every fixed floor. This refutes a deduction from component counting alone. The actual tripling density arguments in 206 Part II §3, 207 Part II §§7–8 and the divergent-growth report 210 §§2–3 count forward failures. None substitutes least sources in that step.

## 2. Complete inverse dictionary

**[P]** For a binary word $u$ of length $s$ and weight $k$, with earlier one counts $k_i$, put
$$
 F(u)=\sum_{u_i=1}2^i3^{k-k_{i+1}},\qquad E(u)=F(u)/3^k
       =\tfrac13\sum_{u_i=1}2^{-b_i}.
$$
Direct substitution gives $2^s v_s=3^k z+F(u)$ and $E(uv)=E(u)+2^s3^{-k}E(v)$. Each word selects the single binary class $-E(u)\bmod 2^s$. At each stage the two input lifts differing by $2^s$ have outputs differing by the odd number $3^k$, proving bijectivity by induction. At fixed length and weight the score therefore identifies the word. Also $F(u)/2^s\le(3/2)^k-1$ by putting the ones last.

**[P]** Every incoming word $w$ of length $j$ and weight $\ell$ lands at $m$ precisely on the cylinder
$$
 m\equiv 2^{-j}F(w)\pmod{3^\ell},\qquad
 y=(2^j m-F(w))/3^\ell .
 \tag{1}
$$
For deletion by a positive actual input require $0<2^jm-F(w)<3^\ell z$. Reduction modulo $2^j$ proves the required parity itinerary. Inverting a single even step doubles a positive integer, and an allowed odd inverse has $m\equiv2\bmod3$, hence $(2m-1)/3\ge1$. Equal sources fail the strict upper inequality. In particular the known prefix never deletes itself. A different clock producing $z$ is also harmless.

**[P]** More generally *all* identities $T^s x=T^j y$ are parametrized by $(u,w)$ on $x\equiv-E(u)\bmod 2^s$ with (1) at $m=T^s x$. The ternary test is
$$
 2^j3^k x\equiv 2^sF(w)-2^jF(u)\pmod{3^\ell}.
$$
It gives no class unless the right side is divisible by $3^{\min(k,\ell)}$. Otherwise there is one class modulo $3^{(\ell-k)_+}$, combined by CRT with the binary class. The exact affine rule is
$$
 y=cx+e,\qquad c=2^{j-s}3^{k-\ell},\quad e=cE(u)-E(w).
 \tag{2}
$$
Intersect with $cx+e>0$ and $(c-1/R)x+e<0$. A uniform identity on all sufficiently large lifts needs $c<1/R$ or $c=1/R$ and $e<0$. This covers arbitrary forward lengths, ties and even starting points. For $m=x$ the strict multiplier list has $1\le\ell\le L$, $\ell\le j<\lambda\ell-\log R$. Even ancestors are redundant for existence since removing their initial halvings yields a smaller ancestor. Keeping them makes the list exhaustive. At fixed $\ell$ the equivalent gap description of a word starting odd is $(a_1,\ldots,a_\ell)$ with $a_i\ge1$, $\sum a_i=j$, coding successive blocks $10^{a_i-1}$. The last block need not end at an odd output.

**[C]** `haar.c` enumerates all strict contractions, including initial zeros, through $\ell=14$, for all $R=2^d$, $0\le d\le9$. At exact weight $\ell$ their number is $\binom{\lfloor\lambda\ell\rfloor-d+1}{\ell+1}$, interpreted as zero if no length qualifies. Two consecutive lifts in (1) are checked by direct forward iteration for each word. The classification (2) handles even the infinite families with no forward clock bound.

**[P][R]** If $3x+1=2^a x'$ with $x'$ odd, then $x'\equiv(-1)^a\bmod3$. There is **no** multiple-of-three exception. For $a\ge3$ take $e=1$ for odd $a$, $e=2$ otherwise. The smaller odd source $(2^e x'-1)/3$ is positive and strictly below $x/4$, since $a-e\ge2$. The identity applies at $x'$ only when that state is inside the tested horizon. In particular $x<4z$ suffices for deletion at this output. A subsegment with $x<2z$ and $x'\ge z$ cannot even have $a\ge3$ for $z>1$. A shortcut band imposes a bound also on the intermediate peak. For example
$$
 15\to23\to35\to53\to80\to40\to20,\qquad 13\to20 .
$$
At 23 the odd inverse gives 15 itself. At 20 the same mod-three test gives a strict deletion. Both phases lie inside $[15,8\cdot15]$.

## 3. The Haar law

**[P]** Let $M_L(R)$ be the union of the cylinders in (1) with $1\le\ell\le L$, $2^j/3^\ell<1/R$. This is a statement about the real **multiplier** of a ternary inverse, with no ordering imposed on $\mathbb Z_3$. The affine fixed-point exceptions to distinctness have Haar mass zero, and at positive integer targets strict contraction already makes the inverse smaller. Excluding a designated source depends on its path and requires the comparison in (1). All cylinders lie in the units. Write $\mu$ for Haar probability on $\mathbb Z_3$ and $\mu^\times=\tfrac32\mu$ on subsets of the units.

**[P][C]** An independent recursion stores the minimum multiplier including the empty path. Start at $d_0=1$ and take
$$
 d_l(m)=\min\left(1,\ \min_{\substack{a\ge1,\ 2^a<3^l\\2^am\equiv1\pmod3}}
       \frac{2^a}3 d_{l-1}\left((2^am-1)/3\right)\right).
$$
Read $a-1$ inverse doublings followed by an odd inverse. A longer first gap cannot improve one. The replay compares the two constructions pointwise at all $3^{14}$ targets. The entries below are the numerators of $\mu$ over $3^L$, or of $\mu^\times$ over $2\cdot3^{L-1}$. `haar.tsv` also gives $64,128,256,512$.

|$L$|1|2|4|8|16|32|
|---:|---:|---:|---:|---:|---:|---:|
|1|1|0|0|0|0|0|
|2|4|1|0|0|0|0|
|3|12|3|0|0|0|0|
|4|37|11|1|0|0|0|
|5|111|33|3|0|0|0|
|6|335|104|13|1|0|0|
|7|1013|329|53|9|1|0|
|8|3039|987|159|27|3|0|
|9|9145|3020|523|102|16|1|
|10|27435|9060|1569|306|48|3|
|11|82429|27440|4913|1015|179|18|
|12|247889|83585|15752|3538|724|108|
|13|743667|250755|47256|10614|2172|324|
|14|2233499|757515|146015|33975|7370|1243|

### 3.1 First crossings and the strict deficit

**[P]** Read an inverse path from the target. Stop at the first $j$ with $B_j=\lambda\ell_j-j>D=\log R$, where $\ell_j$ counts inverse odd steps. Only an odd inverse can cross. These reversed words are prefix-free, with overshoot at most $c=\lambda-1$. Their cylinders give exactly the union in question. Write $M_\infty=\bigcup_L M_L$. Under fair bits $2^{B_j}$ is a nonnegative martingale since the two factors are $1/2$ and $3/2$. Stopping at the crossing or a finite cutoff gives crossing probability at most $1/R$. Each crossing cylinder has mass $3^{-\ell}=2^{-j-B_j}<2^{-j}/R$. Therefore
$$
 \mu(M_\infty(R))\le R^{-2}.
$$
At $R=1$ the first odd bit contributes $1/3$. After an initial even bit the conditional crossing probability is at most $1/2$ by the same argument. This contributes at most $1/4$. Thus $\mu^\times(M_\infty(R))\le7/8$ for every $R\ge1$. A sufficiently long all-odd path gives positive mass for each finite $R$.

**[P][C]** A tighter enclosure starts from the exact depth-14 union and adds only first crossings with more than 14 ones through clock 512, counting raw words by a two-child recursion on the weight of uncrossed prefixes. For later clocks the fair-bit estimate $\Pr(B_j>D)\le ((1+\sqrt3)/(2\sqrt2))^j<.97^j$ follows by applying Markov to $2^{B_j/2}$. The extra Haar mass is at most $.97^{513}/(.03R)$. The rational bounds in `limits.tsv` give, in particular,
$$
 \frac{2233499}{3188646}\le\mu^\times(M_\infty(1))\le0.713391808378,\qquad
 \frac{252505}{1062882}\le\mu^\times(M_\infty(2))\le0.250500334989.
$$

### 3.2 A matching lower bound despite overlaps

**[P]** Give inverse bits probability $3/4$ of being odd. A particular first-crossing word $W$ with clock $j$ and weight $k$ has probability $\nu(W)=3^k/4^j$. Write $B(W)=\lambda k-j$. Then
$$
 \mu(C_W)=3^{-k}=\nu(W)2^{-2B(W)},\qquad D<B(W)\le D+c ,
 \tag{3}
$$
where $C_W$ is its terminal cylinder. The crossing occurs almost surely. Indeed $\mathbb E_\nu 2^{-B_j/2}=((1+\sqrt3)/(2\sqrt2))^j<.97^j$. The chance of still being below $D$ is at most $2^{D/2}.97^j$.

**[P]** Now write words in forward order, with $b_i(W)$ the drift of the first $i$ forward bits. Call a crossing good if $b_i(W)\ge\delta i-32$ for every $i$, with $\delta=1/32$. Good crossings have $\nu$-mass at least $1/2$ uniformly in $D$. To see this, the expected number of visits of the unrestricted tilted walk to any interval of length one is at most 50. After first entry a return $m$ steps later requires displacement at most one, of probability at most $\sqrt2\cdot.97^m$. Sum the geometric series, conditioning on the first entry time. For any specified last $i$ inverse bits of drift $b$, the preceding position must belong to $(D-b,D+c-b]$. Sum over all preceding times using independence and the visit bound. Dropping the first-crossing condition only increases this sum. Thus the probability of any bad suffix is bounded by
$$
 50\sum_{i\ge1}\Pr_\nu(B_i<\delta i-32)
 \le 50\cdot2^{-16}\sum_{i\ge1}(.97\,2^{1/64})^i < 1/2 .
$$

**[P]** Let $X$ count good crossing cylinders containing a Haar target. Equation (3) gives $\mathbb E X\gg R^{-2}$. For the second moment order intersecting pairs by weight $k\ge l$, fixing the shorter-weight word $W'$ of length $q$ and weight $l$. The intersection has measure $3^{-k}$. In the larger word $W$ remove a prefix of length $r$ just before the first of its last $l$ ones. The suffix $U$ has length $s$ and weight $l$. Put $d=s-q$. Compatibility modulo $3^l$ gives
$$
 F(U)\equiv 2^d F(W')\pmod{3^l},\qquad
 d=b_r(W)+B(W')-B(W)\ge\delta r-33 .
$$
Negative powers here are modular inverses. Goodness implies
$$
 \frac{F(U)}{3^l}\le \frac{2^{b_r(W)+32-\delta r}}{3}
                 \sum_{i\ge0}2^{-\delta i}\ll 2^{d-\delta r}.
$$
Thus there are $O(2^{d-\delta r})$ possible scores and hence suffixes for fixed $r,d,W'$. The additive one in the class count is absorbed since $d-\delta r\ge-33$. For each such suffix its tilted mass is $\nu(W')4^{-d}$. The possible prefixes of length $r$ have total mass at most one. Summing first over $d\ge\delta r-33$, then $r\ge0$, costs at most
$$
 O\left(\nu(W')\sum_{r\ge0}2^{-\delta r}
                    \sum_{d\ge\delta r-33}2^{-d}\right)=O(\nu(W')).
$$
Apply (3) and sum over $W'$, allowing both orders. This proves $\mathbb E X^2\ll R^{-2}$. Cauchy–Schwarz, first on finite truncations and then by monotone limits, yields
$$
 \boxed{\mu(M_\infty(R))\asymp R^{-2}.} \tag{4}
$$

**[P][C]** The transition scale for odd depth is
$$
 \kappa=(\lambda-4/3)^{-1}\in(3.97410,3.97411).
$$
For fixed $0<\epsilon<\kappa$ and $D\to\infty$, depths $L\le(\kappa-\epsilon)D$ give $\mu(M_L)=O_\epsilon(R^{-2-\eta})$ for some $\eta>0$. Depths $L\ge(\kappa+\epsilon)D$ leave at most $O_\epsilon(R^{-2-\eta})$ outside the truncation **within** $M_\infty$. Indeed at first crossing $j=\lambda k-D+O(1)$, so $k-3j/4=(3/4)(D-k/\kappa)+O(1)$. Outside that depth window its magnitude is at least a fixed positive fraction of $j$ since $j\le\lambda k$ and $j>D/c$. For tilted Bernoulli bits the probability is exponentially small in $j$ by weighting a binomial slice at its own frequency $u$, which costs $2^{-j[u\log(4u/3)+(1-u)\log(4(1-u))]}$. The bracket has its unique minimum zero at $3/4$ by differentiation. Sum over weights and clocks and use (3). In particular even the full Haar event at height $2^{wn}$ has size $\asymp2^{-2wn}$.

**[R]** This last estimate is for a Haar target. The actual target has a ternary history forced by earlier parity bits. Even the first odd step forces $2\bmod3$. No independent-trials product for the visited states follows.

## 4. Two word counts on a bounded strip

### 4.1 The uniform cylinder test

**[P]** Let $M=3^L$, $G=\{r:d_L(r)\ge 1/R\}$, and
$$
 e_0(r)=2^{-1}r,\qquad e_1(r)=2^{-1}(3r+1)\pmod M,\qquad
 P(q)_{rx}=1_G(r)1_G(x)\sum_{i:e_i(r)=x}q^i .
$$
Counting time zero, the exact number of uniform-test pairs of length $t\ge1$ and weight $u$ is $[q^u]\mathbf1^\top P(q)^t\mathbf1$. Every pair is a single class modulo $2^t3^L$. A visit outside $G$ in the band forces a genuine strict deletion. The converse fails because a particular $v_s$ may be much lower than the upper endpoint. This test ignores the band between observations.

**[P][C]** The table gives the unweighted spectral radius at $q=1$ and the log rate $H_{\rm unif}$ for $u/t\to p$ (shrinking frequency windows after the time limit). Decimals in this table have absolute error below $10^{-6}$. “Empty” means no sufficiently long words in a neighborhood of $p$. `pressure.tsv` gives directed bounds and rational tilts for all 30 matrices.

|$R$|$L$|$\rho(1)$|$H_{\rm unif}$|
|---:|---:|---:|---:|
|2|1|2|0.949956|
|2|2–6|1.272020|Empty|
|4|1–3|2|0.949956|
|4|4–5|1.888166|0.699419|
|4|6|1.877684|0.634510|
|8|1–5|2|0.949956|
|8|6|1.975633|0.885892|
|16, 32|1–6|2|0.949956|

**[P]** For $R=2,L\ge2$, two consecutive ones force $-1\bmod9$, a forbidden class. Otherwise the exact rate in these cases is
$$
 H_{\rm unif}=\inf_{q>0}\{\log\rho(P(q))-p\log q\}. \tag{5}
$$
Here is the justification, including reducibility. The replay finds exactly one strongly connected component with an internal odd edge. Other cyclic components use only the deterministic even map and have radius one. The identified component has radius above one at $q=1$ and at the positive tilts bracketing the minimum. Total weighted counts have exponential rate the log spectral radius by finite matrix powers. The upper estimate follows by weighting. Convexity in $\log q$ follows from Hölder on the weighted sums. The certified interior bracket below places the minimum in a differentiable region, since the positive Perron root of the one irreducible block is simple. At the minimum the pressure derivative is $p$. Give each length-$t$ path probability proportional to $q^u$. Shifting $\log q$ slightly up and down bounds the two tails $|u/t-p|>\epsilon$ exponentially by the derivative test. Removing these tails and dividing by the weight gives the reverse estimate as $\epsilon\downarrow0$. A statement about a particular exact integer weight still uses the coefficient formula.

**[C]** For each tilt the verifier constructs a positive integer vector $v$ by normalized power iteration, adding the identity for the untilted iteration. The minimum and maximum of $(P(q)v)_i/v_i$ on the block bracket the root by iteration. No convergence assumption on the vector is needed. Write $f(q)=\log\rho(P(q))-p\log q$. Test five prices $(b+40i)/10^5$, $-2\le i\le2$, with $b=170951,575076,980662,252785$ respectively for the unrestricted, first restricted $R=4$, last $R=4$, and restricted $R=8$ rows. Both inner neighbors exceed the center. On the left half the outer left secant extended inward gives a lower bound, with extrapolation factor at most one because log increments decrease. On the right the corresponding factor is at most two, verified by cubing the intermediate numerator. The central value is an upper bound. The output includes the root at the central rational tilt.

### 4.2 The actual height constraint

**[P]** Define $H_L(R)$ by counting length-$t$ parity words, with a starting residue allowed, realized by arbitrarily large positive starts in $[z,Rz]$ along the path, avoiding every smaller source of odd depth at most $L$. Take the log count divided by $t$ and let $t$ increase. A fixed $3^L$ choices of starting residue cannot affect this rate. Depth zero just enforces the band. This is a word-language rate with free lift size. We give its exact limit formula, numerical enclosures and the implication for a prescribed octave separately.

**[P]** For any fixed word and arbitrarily large lifts the height ratio is $2^{b_s}(1+E(u)/z)$ at prefix $u$. For a candidate inverse $w$ the exact test compares
$$
 y=2^{b_s+j-\lambda\ell}(z+E(u))-E(w)
$$
with $z$, after checking (1). Thus the limiting constraints at each state are
$$
 d_L(r_s)2^{b_s}\ge1,\qquad b_s\le D,\qquad D=\log R. \tag{6}
$$
At equality in the first test also reject a compatible tie if $E(w)>E(u)$. Ties with an inverse word require $s=j,k_s=\ell$ by unique factorization. They occur only before clock $\lambda L+1$ on a non-descending word. The upper tie cannot occur at positive time in the stated dyadic bands for a word beginning odd. The empty prefix uses the exact time-zero test. No arbitrarily long gaps were silently dropped. Indeed $m\le 3^\ell2^{-j}y+(3/2)^\ell-1$ rules out all $2^j>2\cdot3^\ell$ at large $z$ when $m\ge z>y$. Of the remaining finitely many choices with $2^j>3^\ell$, each is eventually impossible too.

**[R]** A finite stationary graph cannot recognize the full bounded-drift language whenever it has arbitrarily long paths. Pumping a cycle would repeat a word of nonzero drift, since $3^k=2^s$ has no solution at positive length. The true residue update is deterministic but its deletion threshold moves. Even without mergers the width $D=1$ fails by step two for $z>1$. After the forced first odd step, another rise exceeds $2z$ and a halving drops below $z$.

**[P]** For $D=2,3,4,5$ use phase $x=(-s)\bmod\lambda$ in $[0,\lambda)$. Possible heights are $x+i\lambda$, $0\le i\le3$. Keep level-residue pairs satisfying (6). At bit $a$ move to phase $x'=(x-1)\bmod\lambda$, level $i+a-1_{x<1}$, residue $e_a(r)$. Drop invalid ends. Write $M_x$ for this rectangular counting matrix. Start after the finitely many possible ties. For generic phases let $f_m(x)$ count valid continuations of length $m$ from each allowed state. Thus $f_0=\mathbf1$ and $f_{m+1}(x)=M_x f_m(x')$. Define
$$
 l_m(x)=\min_{f_m>0}\frac{f_{m+1}(x)}{f_m(x)},\qquad
 u_m(x)=\max_{f_m>0}\frac{f_{m+1}(x)}{f_m(x)} .
$$
Use ordinary integration over phase, ignoring finitely many discontinuities at each $m$. The exact answer for $0\le L\le6$ is
$$
 \boxed{H_L(2^D)=\lim_{m\to\infty}\frac1\lambda\int_0^\lambda\log l_m(x)\,dx
              =\lim_{m\to\infty}\frac1\lambda\int_0^\lambda\log u_m(x)\,dx.} \tag{7}
$$

**[P][C]** At $m=60$ the replay verifies identical nonempty supports for $f_{60}$ and $f_{61}$ on every open cell. This equality propagates by the recurrence at every future generic phase. At time 24 an explicit initial word with starting residue zero reaches the support, after exact integer tie checks. `strip.tsv` gives these words. For the prefix check the lift is $3^L2^{100}$ plus a multiple of $3^L$ selected modulo $2^{24}$. All nonzero coefficient gaps for this finite test are at least $1/(2^{24}3^6)$ and all additive errors are smaller than the corresponding margin by the score bound. All phases from time 24 on avoid the discontinuities by irrationality.

**[P]** For fixed $m\ge60$ multiply $l_m f_m\le M_x f_m(x')\le u_m f_m$ along successive phases. Since nonzero entries of $f_m$ are between one and $2^m$, this bounds the log growth of $f_{t+m}$ by the time averages up to $O(m/t)$. The averages equal the normalized integrals in the limit. Indeed every nonconstant Fourier mode has vanishing average by the geometric series for an irrational rotation, and upper and lower continuous approximations of step functions give the claim by trigonometric approximation.

**[P][C]** To see the bounds close, at phase $(-100)\bmod\lambda$ the replay checks that the 30-step paths from every live state have **the same nonempty set** of live endpoints. Here live means $f_{60}>0$. This persists on an open interval since the relevant comparisons are strict. Visits have bounded gaps by compactness and density of every rotation orbit. Each one-step ratio at the next precision is a weighted average of the preceding ratios at the next phase. Across one of the indicated 30-step products the weights of a row are proportional to $a_j f_m(x-30)_j$ on a common support, with $1\le a_j\le2^{30}$. Every row dominates $2^{-30}$ times the same normalized vector there. The spread of ratios is thus multiplied by at most $1-2^{-30}$ on that block and never increases on the intervening steps. Use disjoint visits. The initial positive ratios have a uniform positive lower bound over the finite partition. Hence the log spread tends uniformly to zero. The integrated lower and upper bounds are monotone by the averaging rule and phase invariance. This proves (7), with no extrapolation of a finite-time fit.

**[C]** The table gives directed upper endpoints. The small increases in some upper endpoints reflect rounding. The exact rates are nonincreasing in depth. The gap to the lower endpoint is less than $1.1\cdot10^{-8}$ in every cell.

|$L$|$R=4$|$R=8$|$R=16$|$R=32$|
|---:|---:|---:|---:|---:|
|0|0.261859508217|0.616225651894|0.750328387454|0.816456397002|
|1|0.261859508280|0.546118774427|0.723846812783|0.800636574218|
|2|0.261859508280|0.546118774476|0.723846812860|0.800636574416|
|3|0.261859508280|0.531703057883|0.719359444941|0.798706472151|
|4|0.261859508343|0.523046595030|0.708024692656|0.794069740814|
|5|0.261859508406|0.523046595093|0.698201302800|0.790141540587|
|6|0.261859508406|0.523046595141|0.697519430601|0.786949748277|

**[P][C]** For the $m=60$ bound partition at $a\bmod\lambda$, $-2L\le a\le61+D$ integral. Indeed thresholds are zero, $D$ or $\ell\lambda-j$, and the level change occurs at one. At offset $t$ a threshold yields phase $t-j$, $t+D$, $t$ or $t+1$ modulo $\lambda$ (no transition is needed out of the last state). The midpoint calculation uses $\lfloor10^{12}\lambda\rfloor$. Each endpoint uses fewer than 50 copies of $\lambda$ and each width error is below $100\cdot10^{-12}$. Consecutive approximate cuts differ by over $10^{-6}$, including across zero. All midpoint comparisons have slack over $10^{-8}$ against errors below $10^{-9}$, also for the two additional phases used for entry and common support. Counts are at most $2^{61}$ and cross products fit in 128 bits. `cert.py` charges the width errors in both directions.

**[P]** For prescribed starts in $I_n$, uniformly for $t\ge n$, we have
$$
 \limsup_{n\to\infty}\frac1n\log\max(1,|A^{[L]}_{n,\mathrm{flat}}(t;2^D)|)
 \le H_L(2^D)\qquad(2\le D\le5,\ 0\le L\le6).
 \tag{8}
$$
The same applies with unlimited inverse depth on the left. Indeed follow only $s\le n-\lceil3\log n\rceil$ steps. On a non-descending path the log correction is at most $s/(3z\ln2)$ by multiplying the step ratios. The additive error in a bounded band is $O_D(n)$. Each nonzero gap between the inverse coefficient and one is at least $2^{-s}3^{-L}$, so (6) and the tie test are necessary for large $n$. The prefix fixes a binary residue with only polynomially many lifts in $I_n$. Alternatively use $t$ letters for $t<n-3\log n$ and charge the remaining $2^{n-t}$ factor. For sufficiently long equal-clock tests the required bounded inverse words fit too.

**[P]** The same argument gives a matching rate for the finite-depth integer count just before the binary horizon. If $t\to\infty$ and $t\le n-\lceil3\log n\rceil$, then
$$
 \log |A^{[L]}_{n,\mathrm{flat}}(t;2^D)|=n-t+H_L(2^D)t+o(t).
$$
Indeed each accepted pair has $\asymp_L 2^{n-t}$ lifts in $I_n$. The symbolic band itself implies $0\le E\le t/3$, so all lifts meet the exact height and inverse comparisons by the same gap bound in the other direction. For the upper wall use $|2^{b_s}-2^D|\ge2^{-s}$ when unequal. Distinct pairs select disjoint progressions.

**[R]** It is already the *geometric band* that puts all these rates below $0.904794619$. The depth-six improvement at $R=32$ takes the rate below $0.80$, while $R=4$ was below $0.50$ even at depth zero. At $R=8$ the six-step result remains above $0.50$. Counting $Cn$ letters at entropy $H$ would give $CH$ in units of $n$ before any other restriction. Unique lifting gives at most one start per word for $t\ge n$, never a factor $2^{n-t}$ there. Exact equality between (7) and the integer exponent in (8), or vanishing of the word entropy as $L\to\infty$ at larger fixed widths, is not established.

## 5. Escape from a fixed band

**[P]** Put $a=p\log(p/(1-p))$. A fixed length $s$ and weight $k$ cost at most
$$
 \binom sk\le 2^{hs-a(\lambda k-s)}. \tag{9}
$$
This follows by weighting each word at bias $p$. A climb to $2^{wn}z$ by any clock through $n$ costs at least $awn-o(n)$ against the one-block entropy budget **at that cut**, with the lift or continuation cost accounted for separately. If the path can subsequently fall, the linear tangent charges telescope. One cannot retain the charge and count the fall at zero drift. The exact slice cost is $sH_2(k/s)$.

**[P]** A path with $\ell$ earlier odd inputs from $y<z$ reaches at most $(3/2)^\ell(y+1)-1$ by using no extra halvings. Hence a rise $wn$ requires $\ell>wn/(\lambda-1)$ for any merger there. The Haar transition of §3 is higher still. In particular a sublinear buffer in log height can defeat all fixed depths without any nonzero scaled drift.

**[P]** For a fixed $L$ the initial climb need not exact an exponential payment. Take $3^L\mid z$ and an initial $L+1$ ones. For $i$ in that run, $v_i=(3/2)^i(z+1)-1$. A smaller source reaching it in $j\le i$ steps is impossible by the maximal growth envelope. If $j>i$, the fixed depth and the height bound limit $j$ to a fixed constant for all large $z$. An incoming word of weight $l$ must have $3^l>2^{j-i}3^i$ by comparing leading terms. Equality of coefficients is impossible for $j>i$. The number
$$
 b=\frac{F(w)-2^{j-i}(3^i-2^i)}{3^l}
$$
is integral by the divisibility of $z$, and nonnegative since the subtracted term is below $3^l$. Starting the formal word at $-b$ gives $(3/2)^i-1$. Its first $j-i$ steps have integral output and follow the genuine signed itinerary by the binary residue test. A negative integer stays negative. From a nonpositive input the last $i$ formal steps attain at most $(3/2)^i-1$, with equality only from zero using all ones by monotonicity. Thus $b=0$, the first $j-i$ bits are zero, and $l=i$, a contradiction.

**[P]** After the run take blocks of length $\lfloor\sqrt n\rfloor$ with weight $\lceil p\,\mathrm{length}\rceil$, cyclically rotated after a minimum drift so every prefix has nonnegative drift relative to its block start. The final partial block follows the same rule. At most a factor equal to the block length is lost under rotation. The path remains too high for any earlier word of depth $L$, yet has scaled drift uniformly $o(1)$ for $O(n)$ clocks. The word count at length $t=Cn+O(1)$ is $2^{ht-o(t)}$ by the binomial estimate from the modal term. Every fixed finite word here has arbitrarily large CRT lifts.

**[R]** Thus at the level of a limiting drift profile, fixed-depth deletions do not remove the identically zero profile from the scalar game of 207 Part II §5. The same construction keeps the exponential alphabet sizes on fixed macroscopic subintervals. The floor $h-(1-h)h^2>0.9047946$ in §6.2 of that report concerns uniform conditional rectangular moments. Keeping those same costs and adding only fixed-band tests leaves their flat case available as a relaxation. This argument does not construct a family satisfying every integer difference constraint in a new joint game.

## 6. A linear-depth obstruction on the genuine octave

**[P] Theorem.** Put $t_n=n+\lfloor n^{4/5}\rfloor$, $L_n=\lfloor pn\rfloor$. Then
$$
 \boxed{\limsup_n n^{-1}\log\max(1,|A_n^{[L_n]}(t_n)|)=h.} \tag{10}
$$
The result follows also for forward clock $n$ by monotonicity and the same upper bound. It permits arbitrary inverse clock lengths at the stated odd depth. It extends the sublinear-depth binary-horizon obstruction in 206 Part II §4.1. The proof uses the following earlier theorem from its §2, equation (1). In an interval of length $2^n$, the starts having $b_i\ge-o(n)$ uniformly through $2n$ number at most $2^{(0.940692+o(1))n}$. Only a strict gap below $h$ is needed. This is the sole long-clock input to (10), with the ineffectivity of the earlier separation theorem.

### 6.1 A family of terminal states

**[P]** Let $N=n-1$, $m=\lfloor n^{9/10}\rfloor$, $A=\lfloor n^{21/25}\rfloor$, and $c=\lambda-1$. Here $A$ is an integer length. Prescribe $A$ initial ones. Over the next $m$ letters prescribe slope $32A/m$ for the drift. Over the remaining $N-A-m$ prescribe slope $(m-cA-32A)/(N-A-m)$, eventually positive. On each of the last two pieces split into blocks of length $\lfloor\sqrt n\rfloor$ and a possible remainder. For a block of length $s$ and prescribed slope $v$ use all arrangements of $\lceil (1+v)s/\lambda\rceil$ ones. The drift differs from this piecewise linear model by $O(\sqrt n)=o(A)$ everywhere. In particular after time $A$ it never falls by more than $o(A)$ relative to any earlier cut after $A$. The total weight $K$ is fixed and $B=\lambda K-N=m+o(A)$.

**[P]** The number of words is $2^{D_n+o(A)}$, where
$$
 D_n=h(N-A)-a(B-cA).
$$
Indeed the entropy Taylor expansion about $p$ has the stated linear term, and total quadratic loss $O(A^2/m+m^2/n)=o(A)$. Rounding and binomial losses cost $O(\sqrt n\log n)$, including the two remainders. The lower binomial bound follows by taking the modal term at its own frequency and using probability at least $1/(s+1)$. Each length-$N$ word has one lift $z\in I_n$. Its terminal $v=T^N z$ has $\log v=n+B+O(1)$ and at most $O(n)$ constructed preimages since $v=2^B(z+E)$ with $0\le E\le N/3$. Thus there are $2^{D_n+o(A)}$ terminals.

### 6.2 Two exclusions, including uncontrolled extra letters

**[P]** We discard only $2^{D_n-\Omega(A)}$ terminals to ensure both assertions below.

1. There is no incoming path from $y<2^n$ to $v$ in $j\le n-4A$ steps.
2. For every $1\le i\le5A$ there is no incoming path from $y<2^n$ to $T^i v$ with $\ell\le pn$ odd inputs, irrespective of $j$.

**[P]** Write $i=0$ for the first test. The extension after $N$ is the genuine deterministic extension, with drift at the new endpoint $B_i\ge B-i$. The endpoint has log size $n+B_i+O(1)$ since its heights stay exponentially large. For either test the incoming additive part is negligible. In the first $\ell\le j\le n$, in the second $\ell\le pn$, and $(3/2)^n<2^{.59 n}$. Hence
$$
 \lambda\ell-j\ge B_i-O(1),\qquad j=O(n). \tag{11}
$$
For $i=0,\ell\ge K-A$, each incoming word permits $O(1+2^{n+B-\lambda\ell})=O(2^{\lambda A})$ terminals by its residue class (1). Equation (9) bounds the total exponent by
$$
 h(n-4A)-a B+\lambda A+O(\log n)< D_n-\Omega(A).
$$
Indeed $4h-\lambda-h>1$. This is why it is important to charge the possible lifts.

**[P]** In the remaining cases cut the constructed extended word immediately before the first of its last $\ell$ ones. Write $r$ for the cut, $U$ for the suffix and $s=N+i-r$. We have $r\ge A$ for the first test. For the second $r\ge K-\ell\ge (m-1+o(A))/\lambda>m/2$, so $b_r\ge14A$ for large $n$ by the prescribed initial ramp. Also $r<N$ since (11) forces $\ell>5A$ for large $n$. The common terminal imposes
$$
 F(U)\equiv2^{s-j}F(w)\pmod{3^\ell},\qquad
 s-j\ge b_r-O(1).
 \tag{12}
$$
The latter follows by subtracting $\lambda\ell-s=B_i-b_r$ from (11). The suffix drift relative to its start never goes below $-i-o(A)$, so $F(U)/3^\ell\le2^{i+o(A)}$. Each incoming word leaves at most $2^{i+o(A)}$ suffixes by score uniqueness. This already includes every possible extension. One must not assume any distribution of the extra bits.

**[P]** The part between the initial ones and the cut costs at most $h(r-A)-a(b_r-cA)$ by (9). The incoming word costs at most $hj-aB_i+O(1)$. Adding the suffix choices and subtracting $D_n$ gives at most
$$
 -(h+a)b_r+(h+a+1)i+o(A).
$$
At $i=0$ use $b_r\ge cA-o(A)$. At $1\le i\le5A$ use $b_r\ge14A$. Both save a fixed multiple of $A$. All clocks, weights and cuts cost only polynomial factors. This proves both exclusions.

### 6.3 Passing to an earlier least source

**[P]** For each remaining terminal take the least positive $y$ reaching it within $4n$ steps, and its first such arrival $j$. We have $y<2^n$, $j>n-4A$, and the path through arrival stays at least $y$ by minimality. A fixed source accounts for at most $4n+1$ terminals. Discard $y<2^{n/2}$ at negligible cost. For $j\ge2n$ the multiplicative log correction through $2n$ is $O(n2^{-n/2})$, so the earlier two-horizon bound discards another negligible set. There remain $2^{D_n+o(A)}$ distinct sources with $n-4A<j<2n$.

**[P]** Up to arrival any merger with a smaller source at odd depth $\ell\le pn$ would have clock $q\le n+1$ since its additive part is at most $(3/2)^{pn}=o(y)$ and it reaches at least $y$. Continuing to the terminal gives a smaller source in $q+j<4n$ steps, impossible. After arrival, for the next $5A$ steps, the second exclusion rules out even sources below $2^n$, including a descent by the zero-step test. Thus the source passes through $n+\lfloor n^{4/5}\rfloor$. Its own bit length $n'\le n$ requires no longer clock or greater depth. Pigeonhole by $n'$ and use $D_n/n\to h$. The upper bound uses only the first $n'$ letters, whose weight is at least $pn'-o(1)$ by non-descent and the additive log correction. Equation (9) and binary uniqueness finish (10).

**[R]** A bound of $\lfloor pn\rfloor$ on odd inputs does not include every inverse path of length $n$. The missing arrivals can carry more than $pn$ odd letters. The argument does not settle even the full equal-clock exponent at $n$. Its extension length is sublinear, so it also does not identify the exponent at fixed $C>1$.

## 7. What even all inverse depths leave in the word language

**[P] Theorem.** For each large $t$ one can fix a single $r\in\mathbb Z_3$ and find $2^{ht-o(t)}$ distinct length-$t$ words with nonnegative drift and maximum drift $o(t)$, passing the following simultaneous test. At each prefix use its ternary endpoint from $r$. No compatible inverse word of any finite length has a smaller source in the affine order of (2) at $R=1$ as the real lift tends to infinity. Consequently for **any finite depth function** $L(t)$ all these words admit arbitrarily large genuine integer lifts with initial residue $r\bmod3^{L(t)}$ passing the exact depth test. The common coordinate may depend on $t$. The upper word rate is $h$ by (9).

**[P]** Use the words of §6.1 without fixing an integer lift. Choose a word uniformly, then choose a terminal ternary coordinate Haar-uniform in its cylinder of weight $K$. For any fixed coordinate at most $1+N/3$ constructed words are compatible, by $E\le N/3$ and score uniqueness. Write $\mathcal U$ for the constructed list. The resulting terminal distribution has density at most $(1+N/3)3^K/|\mathcal U|$ relative to Haar.

**[P]** Call an incoming word competitive if its drift is at least $B$. The probability of a compatible competitive word of length $j\le n-4A$ is exponentially small in $A$. For $\ell\ge K-A$ bound each cylinder by the displayed density times $3^{-\ell}$ and count by (9). This gives the first estimate of §6.2 divided by $|\mathcal U|$, up to polynomial factors. For $\ell<K-A$, the shared coordinate forces (12) just as for integers. Use exactly the $i=0$ suffix count of §6.2, with the inequality $\lambda\ell-j\ge B$ in place of (11). No a priori bound on the initial ternary coordinate was used.

**[P]** For $j\ge N+40A$ sum over all weights. By the density bound the total probability is at most
$$
 \frac{O(n)}{|\mathcal U|}\sum_{j\ge N+40A}
     (j+1)2^{hj-aB+N-j},
$$
since $3^{K-\ell}\le2^{N-j}$. This is $2^{-\Omega(A)}$ by $40(1-h)>2$ and the value of $D_n$. This also treats infinitely many clocks. Retain the terminal set $S$ with neither exception. It has Haar measure at least $|\mathcal U|3^{-K}/O(n)$.

**[P]** On $S$ choose an incoming word $W$ with largest drift and, on ties, largest $E$. There is a competitor by construction and the candidate set is finite by the exclusions. This minimizes the inverse affine function $2^{-B(W)}X-E(W)$ of the terminal height $X$ for sufficiently large $X$ against each fixed alternative. For any prefix a smaller compatible source would remain smaller on appending the unchanged suffix, contradicting the choice. Compatibility on concatenation follows from (1), including the loss of exactly one ternary digit per inverse odd step. This proves the all-depth test and non-descent by comparison with the empty inverse.

**[P]** For each selected word of weight $\ell$ pull its assigned terminal subset back to the initial ternary coordinate. This multiplies its Haar measure by $3^\ell$ because the forward affine map is a translation times $3^\ell$ and a unit. Since $j>n-4A$ and $\lambda\ell\ge j+B$, we have $3^\ell\ge3^K2^{-4A}$. Integrating the number of words over the initial coordinate therefore gives at least $|\mathcal U|2^{-4A}/O(n)$. Some common coordinate attains at least that much. Truncating all selected words at $n-4A$ loses at most $(45A+1)2^{45A}$ in multiplicity. To cover any desired $t$ take $n=t+\lceil 6t^{21/25}\rceil$ and truncate to $t$ instead, again losing only $2^{O(A)}$.

**[P]** The resulting family has rate $h$. The words with a prefix of drift at least $\epsilon t$ have a strictly smaller rate for each fixed $\epsilon>0$. Indeed the entropy tangent at $p$ has a quadratic remainder bounded above by $-c_0(u-p)^2$ on $[0,1]$ for some $c_0>0$ by the second derivative. At the high cut this saves $\gg\epsilon^2t$ on the first slice, and the two linear charges sum to a nonpositive quantity by final non-descent. Sum over polynomially many cuts and counts. Letting $\epsilon$ decrease sufficiently slowly leaves a full-rate family with maximum drift $o(t)$. The same argument on the first $n$ letters applies along a realizing subsequence of (10), since the extra forward clock is $o(n)$.

**[P]** Finally prescribe the binary word and the common coordinate modulo $3^{L(t)}$ by CRT. The residue tests are then exact. For each fixed $t$ and depth, all sufficiently large lifts obey the affine comparisons simultaneously. Indeed by the additive bound in §2 there are only finitely many potentially relevant lengths once the lift is large, and in an affine tie equality is allowed. This proves the finite-depth integer realization claim.

**[R]** Quantifiers matter. The argument gives arbitrarily large lifts for every prescribed finite depth. It does not give one integer lift that works for all depths, a lift in $I_n$ for a prescribed $t=Cn$, or a common short translated interval containing all those lifts. The same distinction prevents multiplying (4) over an orbit or combining a symbolic rate with a presumed independent CRT saving.

### 7.1 Consequences for the long clock

**[P]** The earlier divergent-growth theorem (210 §2.2) bounds the number of starts in an interval of length $2^n$ with $b_s\ge-\epsilon n$ through a sufficiently large fixed multiple of $n$ by $O(2^{\gamma n})$ for some $\gamma<0.927806$. Every non-descending start in $I_n$ has this drift property by the log correction bound. Hence the presently available implication is
$$
 \gamma_A(\infty)\le\gamma_B(\infty)<0.927806<0.930581898 .
$$
The population estimate of 210 §3 separately gives $c_{\rm sup}\ge0.07219$ for the natural no-landing density. Both improvements over 207 are inherited forward estimates. The new count (8) is stronger only on the fixed band.

**[R][H]** The escape mechanism is a rise to an unbounded height ratio with vanishing scaled drift. The fixed-depth tests can be passed in a short initial segment, the full symbolic tests retain the entire one-block rate, and the genuine binary horizon tolerates linear odd depth. The residual problem is to use the **same small integer lift** jointly with long forward and inverse words. Neither $\gamma_A(\infty)=\gamma_B(\infty)$ nor a strict inequality, nor an unrestricted value below $0.904794619$, follows here.

## 8. Census and controls

**[C]** `counts.tsv` contains every $10\le n\le22$, $1\le C\le6$, $t=Cn$, and nine maps including the two versions of 28c. For each of `B`, `A_cap`, `A_extended` and `A_unbounded` the unsuffixed field is the count with no ceiling. The suffixes give cumulative counts for $R=2,4,8,16,32$. Ratios are exact fractions, `NA` means an empty denominator and `?` indicates an unresolved count. The cap is $J=t$. The extended column is the unbounded result except for the high-crossing convention below. The following are the unrestricted and flat counts for $3x+1$ at 22 bits. All five band columns use the unbounded source clock.

|$C$|$B$|$A$ capped|$A$ unbounded|2|4|8|16|32|
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|46611|12994|12606|0|19|395|3091|7299|
|2|9939|2625|2612|0|0|0|33|275|
|3|2778|696|695|0|0|0|1|10|
|4|910|232|232|0|0|0|0|0|
|5|298|81|81|0|0|0|0|0|
|6|129|33|33|0|0|0|0|0|

**[C]** A comparison at $n=22$, with cells giving the extended numerator over $B$. The $5x+1$ row therefore gives **upper bounds** for the requested unbounded ratios.

|Map|1|2|3|4|5|6|
|---|---:|---:|---:|---:|---:|---:|
|3+1|12606/46611|2612/9939|695/2778|232/910|81/298|33/129|
|3-1|12538/46611|2576/9978|727/2816|264/946|87/288|28/103|
|3+5|12595/46611|2467/9856|680/2793|235/907|82/296|31/103|
|5+1|188716/452879|165700/408435|157600/391176|153633/382559|151457/377870|150279/375381|
|768|174763/699051|174763/699051|174763/699051|174763/699051|174763/699051|174763/699051|

**[C][R]** `trends.tsv` compares consecutive defined ratios by integer cross multiplication and records undefined pairs. For $3x+1$ the unbounded $C=1$ series goes from $11/31$ to $12606/46611$ with seven rises and five falls. At $C=2$ there are six of each. At $C=6$ four adjacent comparisons are undefined. These data reject monotone decay on the tested range. They do not distinguish asymptotic exponential decay with a prefactor from convergence to a positive constant. In particular a near-quarter fraction at one scale is not an independent per-window loss.

**[C][R]** As a finite diagnostic, fit $\log(A/B)=b-cn$ by least squares on the positive, defined ratios, first for $10\le n\le22$ and then for $16\le n\le22$. For $m$ included points and $s=\sum n$, the slope parameter is $\log\prod (A/B)^{s-mn}$ divided by $m\sum n^2-s^2$. The file stores directed bounds in millionths. For the genuine unbounded ratios the signs reverse at $C=2,3,4$. At $C=2$ the two enclosures are $[-877,-876]$ and $[7246,7247]$ in those units. At $C=1$ both are positive, $[19141,19142]$ and $[17450,17451]$. This is a window-sensitivity check. The nested clocks supply no independent sampling model.

### 8.1 Exact source ordering

**[P][C]** Index odd sources in increasing order. For each encountered state retain the minimum earlier-source clock. Query before updating and use a temporary mark to detect repetition on the current path. The running minimum over the prefix records every deletion, including time zero. After descent below the original source, the remainder is covered at an earlier clock by that smaller state or its odd part. The intervening even values are too small to be queried by a later non-descending start. The same reasoning omits even sources. Repeated suffixes add nothing to this index. On the requested octaves the code asserts that no repeat stops a tested path before descent or the designated high cutoff. There is no weight test.

**[C]** For the three tripling maps in table order the longest indexed paths have 224, 238 and 314 states. All scans finish by descent or repetition, including all smaller sources. The respective maxima are $429277584788$, $3293075932912$ and $12631213164658$. For the sparse controls the lower bounds on every edited input from 210 §5.1 are $12\cdot2^{80}+1$, $(2^{161}-1)/2$ for both 28c versions, and $(2^{2048}+3)/2^{110}$ for 28d. Each exceeds $2^{39}$, which exceeds the genuine peak. Thus even the entire earlier-source sets coincide with the genuine ones on this census. Equality here measures separation of scales, not validity of a constant-offset transfer on the edited rays.

**[P][C]** Mod-768 uses the residue table of 206 Part II §5.3, reproduced and checked in `census.py`. The odd gap rule is $x=r+6\cdot2^a k\mapsto Y+18k$ with offset $2^aY-3r$. All 384 odd classes are covered exactly once, with odd images $5\bmod6$. On that set the gap is one, the map is injective and strictly increases along paths, and the images are precisely classes 11 and 17 modulo 18. Thus each such path traces back uniquely in that set to a root $5+18k$. The first two source classes $1+12k,3+12k$ both map to that root. A smaller odd input than $1+12k$ cannot have an image as large as the root. For gap one this follows by the four classes, and for larger gaps the image is at most $17+18k/4<5+18k$ for $k\ge1$. By injectivity on $5\bmod6$ no smaller image can join the root's path, since the root has no predecessor in that set. Even vertices between odd images introduce no new components. Hence $1\bmod12$ gives precisely the component minima. For the tested octaves all gaps above one descend by step seven, using offset at most 1939. Classes $1,3,5,11\bmod12$ survive the forward test and all except 1 have a smaller one-step source at time zero or one. The ratio tends to $1/4$. Every flat count here is zero since $(3/2)^{10}>32$.

### 8.2 The high-crossing control

**[P][C]** For $5x+1$ the extended index stops each earlier path immediately before its first crossing of $2^{235}$, or uses the whole path if it closes without crossing. Assign a bucket by hashing the first crossing value. The known small cycles share a special bucket. An earlier descent permits inheritance of the label by determinism. Crossing labels are computed by twelve-step jumps below $2^{219}$ and single steps otherwise. No jump can skip the first crossing since $T^j(x)\le(5/2)^j(x+1)$ and $(5/2)^{12}<65535$. The earliest crossing is at clock 538. The lower bound is preserved by inheritance. A meeting before either crossing forces a common label. Bucket collisions only increase work, since equality tests use all four 64-bit limbs.

**[P][C]** All query paths through 132 steps stay below $2^{136}$ up to descent, checked at runtime. In the earlier-source scan larger states can therefore be skipped, using jumps only from at least $2^{148}$ and below $2^{219}$ so that no queried value or crossing is skipped. An indexed intersection after clock 132 permits stopping since its remaining suffix is already covered for the extended count and is irrelevant to every capped count. All schedules are compared with a direct scan, including even inputs and unpruned paths, at 10 bits for this map and through 11 bits for the other base maps.

**[R][H]** Any additional deletion requires an earlier source that reaches $2^{235}$ and later returns below $2^{136}$ to a queried state. It takes at least 100 more steps in the shortcut clock, so the extended count also bounds the unrestricted count from above and includes every deletion through clock 637. More precisely, subtract from each extended cell exactly those remaining starts whose tested prefix meets the post-crossing path of at least one smaller source. No eventual nonreturn certificate is known here. This affects all 78 unbanded $5x+1$ numerators. A zero extended cell is already an exact zero. The replay does not label positive extended counts as exact unbounded ones.

### 8.3 Other control checks

**[P][C][R]** Replacing $+1$ by a fixed odd $d$ multiplies $F,E$ by $d$. For $d=-1,5$ the ternary multiplier test is conjugate by multiplication by $d$, a unit of $\mathbb Z_3$. The finite positivity and affine tie checks still use the actual offset. Cycles through 5 and 17 for $3x-1$, 187 for $3x+5$, and 13 and 17 for $5x+1$ close in the replay. For multiplier five the typical binary drift changes sign and (3) no longer uses a probability vector with masses $1/4,3/4$. For an edited odd offset a given bit need not determine the ternary update. In the carry-free control the odd rule uses the bitwise exclusive-or of $x,2x,d$ before stripping powers of two. Starting at 1 the odd periods for masks 13, 31 and 35 are 2, 3 and 1. Ordered positive affine estimates do not carry over to polynomial arithmetic. None of these control tests separates the genuine map as a convergence theorem.

## 9. Reproduction and scope

**[C]** Run `bash replay.sh` beside the sources, with this report one directory above. The replay limits virtual memory to 240000 KiB per process, sets a 12-second timeout per compiler and verifier and a 14-second outer timeout. The C11 programs use `gcc -O2 -Wall -Wextra -Werror -std=c11` and `-lm`. Counts and decisions use integers or rational bounds. Six tab-separated files are regenerated and checked by digest. The audit also checks the displayed numeric tables, the strict comparisons and the manuscript's local-path hygiene. The replay checks finite computations, not the asymptotic proofs.

**[P]** For the log bounds, normalize a positive rational to $[1,2)$, round down at 160 fractional bits, and square 60 times, extracting and removing each leading factor two. Each downward rounding changes the log by at most $2^{-158}$, including division by two. Undoing the doublings gives total error below $2^{-156}$ plus the final omitted $2^{-60}$. The code checks that adding two final units still fits inside the reported upper decimal endpoint. Negative logs use reciprocation. Matrix powers only propose test vectors. All final radius inequalities are integer comparisons.

**[P]** The earlier inputs used here are the least-basin report 206 Part II §§1–5 for the two-horizon bound, terminal method and controls, the adaptive collision report 207 Part II §§5–8 for the scope of the rectangular floor and density transfer, and the divergent-growth report 210 §§2–3 and 5.1 for the stronger forward bound and sparse-ray floors. The new terminal argument isolates the cost of unequal weights and protects a short uncontrolled extension. No formal proof of the conjecture, an infinite survivor, or a new density exponent is claimed.

---

## Part II — Wave 211-Astra-B (`Test 547`): Conway–Kurtz–Simon Undecidability Boundary for Standard-Parity Periodic-Offset Maps $T_d \in \mathcal{F}_M$ & Survival-vs-Break Audit

# Periodic offsets in the tripling map

## Findings

**[P] Periodic parity and escape coexist at modulus four.** Set $d(1)=7,\ d(3)=1$. Both $4q+1$ and $4q+3$ go to $6q+5$. Every odd input stays odd and grows by a factor greater than $3/2$. Every positive integer escapes. The offset is positive and always $1\bmod 6$. The uniform shortcut log-slope is negative. The odd-return log-slope is positive.

**[P] Four is the exact minimum for eventually periodic escaping parity.** In fact the possible moduli are exactly the multiples of four. With mean valuation two on spatially uniform odd inputs the minimum for this same phenomenon is eight. A *full branch word* includes the offsets. Its eventual periodicity precludes escape at every modulus.

**[P] Aperiodic escape also occurs.** One positive table modulo 336, with every offset prime to three and mean valuation two, sends every positive start to infinity. Of seven specified starts at least four have parity that is not eventually periodic. The certificate is simultaneous and does not single out which four. A generalized table modulo four gives a single specified aperiodic escape.

**[P] Loss of natural density is a separate phenomenon.** A table modulo eight with offsets $1,43,13,7$ fixes 1 in odd time, has valuation exactly two everywhere and contracts at infinity. Two other cycle basins lack natural density. Thus even boundedness of every orbit does not imply the proposed density asymptotic.

**[P] A qualitative obstruction survives at every fixed modulus.** For each $M$ there is $\delta_M>0$ such that every simple run confined to $[1,B]$ has length $O_{M,d}(B^{1-\delta_M})$. The same bound holds for the total population of cycles wholly below $B$. This rules out linear ceilings. It gives no uniform numerical exponent independent of $M$.

**[R] Audit outcome for the proposed universal transfer — INVALID_PROOF.** The failure occurs already in the step from equal parity to equal affine data. Several proposed conclusions are themselves refuted. Failure of this argument alone does not refute a width or polynomial bound. The evidence is mathematical proof and bounded exact calculation, with no proof-assistant claim.

**[H] Unresolved here.** These results do not exhibit infinitely many cycles in one fixed standard-parity table, decide universality for that family, decide arbitrary escape for the small constant-offset systems, or settle unrestricted logarithmic octave duration or the full $1.08054$ ceiling exclusion. The original $3x+1$ conjecture remains open.

### Reading the evidence

[P] Each marker governs its paragraph, proof or table entry. A marked table heading governs the data rows below it. [P] gives a self-contained proof, including proofs of implications with specified antecedents. [C] gives finite integer or rational results reproduced by `replay.sh`. [R] identifies a counterexample, a control comparison or a limit on inference. [H] states an open obligation. Earlier results are identified as comparisons, not silently incorporated into a proof.

## 1. Contract and clocks

[P] Work on positive integers with a fixed table of odd integer offsets, with either sign unless otherwise specified. For each active odd residue require $3r_*+d(r)\ge2$ at its least positive odd representative $r_*$. This is necessary and sufficient for positivity because the numerator increases on that class. If zero belongs to the domain, set $T(0)=0$. Allowing a positive start to reach zero adds an absorbing tail for such a path. In what follows
$$
 T(2u)=u,\qquad T(x)=(3x+d(x\bmod M))/2\quad(x\ {\rm odd}),
 \qquad V(x)=(3x+d(x\bmod M))/2^{g(x)},\quad g=v_2(3x+d).
$$
The shortcut word records the parities of successive inputs to $T$. An odd return of gap $g$ contributes $10^{g-1}$. The raw positive conjecture in `Collatz/Statement.lean` instead takes $3x+1$ on odds. Its omitted intermediate values are even and exceed 1. None of the offset examples change that statement. Simple means pairwise distinct states. On an infinite positive orbit this is equivalent to tending to infinity, by determinism and finiteness of bounded sets.

[P] Write $\lambda=\log_2 3,\ \theta=1/\lambda,\ L=\operatorname{lcm}(M,2)$. A uniform spatial law means limiting uniform input residues at every fixed precision, restricted to odds for $V$. On a finite horizon it can equivalently be calculated by splitting arithmetic progressions. Three quantities must be distinguished.

| Quantity | Definition and consequence |
|---|---|
| [P] One-step spatial log-slope | For $T$, always $\lambda/2-1<0$ because $3<4$. For $V$, $\lambda-\mathbb E_{\rm odd}g$. |
| [P] Long-run slope on a residue class of the dynamics | On a closed irreducible shortcut class with stationary odd fraction $p$, it is $p\lambda-1$. The stationary distribution need not be spatially uniform. |
| [P] Growth of an integer path | The log change equals the log-slope plus $\log_2(1+d/(3x))$ at each odd input. This correction is $O_d(1/x)$, including signed tables by enlarging the constant for small inputs. |

[R] The modulus-768 construction of Wave 45 is already an odd-return map of the standard-parity family. Its table uses $x=r+6\cdot 2^g t,\ d=2^g y_0-3r$, so $3x+d=2^g(y_0+18t)$ with odd last factor. Insert exactly $g-1$ even shortcuts after the odd shortcut. The modulus and all offsets stay fixed. The exponent on a return is a valuation, not a change of the odd multiplier. The earlier smaller examples are recorded in `research/autopsies/wave79-flp-kill-and-c41-phase-boundary.md` and the branch distinction in `research/theorems/rcwa-haar-entropy-classification.md`, §4.

[C] The eight rows in `finite.py` cover the 384 odd residues exactly once, with positive $d\equiv1\bmod6$, $d\le1939$, total gap 768, all outputs $5\bmod6$ and gap 1 on that image. [P] Every subsequent return expands by more than $3/2$. The spatial mean of two describes only the initial distribution.

## 2. The parity boundary

### 2.1 Fixed branches, progressions and periodic observations

[P] Label an even input by 0 and an odd input by its actual offset. A word of length $k$, with $j$ odd labels, has one composite
$$
 F(x)=(3^j x+C)/2^k,\qquad
 C=\sum_{i<k,\ i\ {\rm odd\ step}}2^i d_i3^{\#\{\text{odd steps after }i\}} .
$$
This follows by appending each letter. Put $D=2^k-3^j\ne0$ for $k>0$. Then $DF(x)-C=(3^j/2^k)(Dx-C)$. If the word repeats $h$ times, integrality forces $2^{kh}\mid Dx-C$. Infinite repetition fixes the entry state. This proves the equivalence of eventual full-label periodicity and eventual state periodicity. It also proves start separation modulo $2^k$ and end separation modulo $3^j$ for any two realizations of the same full word.

[P] No infinite progression with one common affine branch word of positive length can be mapped back inside itself. Subtract its values at adjacent members and divide by the progression step. The result $3^j/2^k$ would have to be integral. More strongly, even allowing different words, a progression of step $A$ with $v_2(A)\ge v_2(L)$ cannot return inside itself at any fixed time $k>0$. Compare two sufficiently large members separated by $2^{k-1}\operatorname{lcm}(A,L)$. Their input residues agree through step $k-1$, by successive division by two with an odd numerator multiplier. The output difference has valuation $v_2(A)-1$. This rules out every subprogression of a single full $L$-class. It leaves coarser progressions, including all odds in the first example.

[P] If $4\nmid M$, then $L=2m$ with $m$ odd. Given a starting color $x\bmod m$ and the parity word, the offsets and colors are determined by updating the color by the chosen numerator times $2^{-1}\bmod m$. Iterating an eventually periodic input in a finite deterministic system makes the labels eventually periodic. The fixed-word proof now applies. Conversely every multiple of four admits the introductory table, read through reduction modulo four. This is an exact criterion for the existence of a table with eventually periodic escaping parity. For a positive escaping orbit with an eventual parity period of length $k$ and weight $j$, one necessarily has $3^j>2^k$, since bounded forcing and a smaller multiplier bound the subsequence of period starts by a convergent geometric sum. Equality is impossible.

[P] The failure of the proposed divisibility test is visible at length two. Both 1 and 3 start with $11$, despite differing modulo four. The expanding invariant set of odds uses two different offsets. No one affine loop acts on that set.

### 2.2 The exact mean-two boundary for periodic parity

[P] At modulus four the parity following an odd input is a function of its class. If it is always odd, $g=1$ everywhere. If always even, every odd return has slope at most $3/4$, hence all trajectories are bounded. Otherwise the two offsets agree modulo four. For odd inputs whose difference has valuation one the offset difference is divisible by four. At higher valuation the offsets agree exactly. Therefore equal current parity drops the difference valuation by exactly one, as it does on the even branch. Equal parity forever forces equality of states. Comparing two phases one period apart excludes periodic-parity escape in this last case. Along with §2.1 this excludes every smaller modulus than eight under negative odd-return drift.

[P] At modulus eight set $d=(1,5,1,1)$ in increasing odd order. On $8u+3,8u+7$ the outputs are $12u+7,12u+11$. The progression $3\bmod4$ is invariant with gap 1. On classes $1,3,5,7$ the spatial conditional mean gaps are $2,1,4,1$. In the third class the numerator is $8(3u+2)$ with the inner factor uniform modulo all powers of two, so its additional valuation has mean $\sum_{i\ge1}2^{-i}=1$. This gives mean two. It also makes eight minimal under the same drift restriction for uniform exponential growth on a nonempty finite union of progressions. Below eight, the moduli with $4\nmid M$ are covered by the fair-parity argument below. At four the equal-offset-modulo-four case is fair as well.

[P] For $L=2m$, at each color the first $n$ parity bits are in bijection with the $2^n$ lifts modulo $m2^n$. Indeed equal words give the same labels and the difference is divisible by $2^n$. The converse follows by propagation. For the equal-offset-modulo-four case the valuation argument gives the same bijection without colors. Under spatial input the fraction of paths with odd proportion $\ge\theta$ tends to zero by the variance $1/(4n)$. A fixed progression has positive density. A uniform bound $T^n x\ge c a^n x$, $a>1,c>0$, on that progression forces slope at least $c a^n$ on each realized length-$n$ subprogression by letting $x$ increase there. This is impossible.

[R] These are minima for specified certificates. Constant-offset divergence with nonperiodic parity is not excluded by this reasoning. No lower bound for that harder problem follows from an enumeration of congruence traps.

### 2.3 An explicit table with aperiodic escape and mean two

[P] The construction uses different ways to place one even step among two odd steps. All seven encodings have the same register at every third shortcut. For $j=1,\ldots,7$ put $i_j=6(j-1)+1,\ t_j=i_j+4$. Write $x=42u+i$, $0<i<42$ odd. All decisions use $i$ and $u\bmod8$, hence modulus 336. To send a tag $i$ to $i'$ in $e$ shortcuts with $u'=(3u+c)/2^e$, take
$$
 d=42c+2^e i'-3i .
$$
Whenever $u'$ is integral this gives exactly gap $e$, since the destination tag is odd.

* [P] At $i_j$ write $u=8q+r$, $0\le r<8$. Let $b_j(r)$ be the binary dot product of the three-bit representations of $j,r$ modulo two. Take $e=1+b_j(r)$, $w=15+e$, $c=2^e w-3r$, destination $t_j$. Then $u'=3\cdot2^{3-e}q+w$.
* [P] At $t_j$, for $u\equiv0\bmod4$ take gap 2 and $w=16$. For odd $u$ take gap 1 and $w=17$. In either case use $c=2^{\rm gap}30-3w$, destination $i_j$. The previous line always enters one of these cases and the new register is $9q+30$.
* [P] At $t_j,\ u\equiv2\bmod4$ force gap 2. At the seven remaining odd tags force gap 3. To force gap $a$, take the least positive representative of $2^a-3x\bmod 2^{a+1}$ and add $2^{a+1}$ if divisible by three. This depends only on the table residue.

[P] The active formulas have $c\ge9$, so all offsets are positive, odd and nonzero modulo three. Each initial tag has mean gap $3/2$ since a nonzero binary linear form is balanced. Each intermediate tag has mean $3/2$ by counting its odd and even registers. The other tags have gap 3, giving mean two.

[P] Start at $1,7,13,19,25,31,37$ with register zero. Every three steps the common register undergoes
$$
 u\longmapsto 9\lfloor u/8\rfloor+30>9u/8.
$$
All seven paths escape exponentially, including the intermediate phases. The parity blocks are $110$ or $101$, revealing $b_j(r)$. If $r=u\bmod8$ were eventually periodic, two registers one period apart would have equal remainders forever. Their difference would be multiplied by $9/8$ indefinitely, impossible for a nonzero integer. The masks with eventually periodic dot products form a subspace of the three-dimensional binary vector space, by taking common multiples of periods. It is proper because the coordinate masks would recover $r$. At most three nonzero masks belong to it. Thus at least four starts have aperiodic parity. This argument works for any common initial register.

[P] In fact every positive integer escapes. Strip initial powers of two. From a multiple-of-three tag a forced step leads to a unit tag since $3\nmid d$. Every unit tag is of type $i_j$ or $t_j$. An exceptional $t_j$ with $u\equiv2\bmod4$ has $x\ge89$, and its forced gap-two offset is at most 15. Its next odd state is a strictly smaller unit. Thus these exceptions cannot continue indefinitely. Every other intermediate tag leads to a starting tag, where the displayed growth applies.

[C] `constructions.py` obtains 56 odd slots for each gap $1,2,3$, offsets between 1 and 3049 and tests the composed register identity on all seven masks and $0\le u<1024$. The formula by residue proves all lifts. [R] Aperiodicity alone does not exclude automaticity.

## 3. The generalized family and three different ternary tests

### 3.1 Minima that depend on whether translations are legal

[P] Here $G_M$ has one branch $(3^a x+b)/2^c$ per residue, $a,c$ nonnegative integers, $b$ integral, and all positive inputs have positive integral outputs. Negative spatial drift is exactly $3^{\sum a}<2^{\sum c}$. Integrality on adjacent members of a class implies $2^c\mid M$. Consequently odd moduli have no negative drift. A spatial law for this family below samples **all** positive inputs after $n$ applications of the displayed map. For $F_M$ the ternary test uses **odd** inputs and $n$ odd returns.

[P] Write $\mu_n$ for the resulting law modulo $3^n$. The fine-scale test used here, following the formulation in `research/wave6/6b-tao-finescale-and-meetings.md`, is
$$
 \sup_{n\ge m}\|\mu_n-\operatorname{lift}_{m,n}\mu_m\|_1
 \ll_A m^{-A}\qquad(A>0).
$$
The lift keeps the coarse masses and divides each equally among descendants. This test, exact equality to the original Syracuse laws, and decay of just the primitive Fourier modes at the top level are different. Haar means uniform at every ternary precision. It passes the lift test exactly. It differs from the Syracuse law already modulo three, where no genuine odd output is zero. Compare [Tao, Proposition 1.14](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/almost-all-orbits-of-the-collatz-map-attain-almost-bounded-values/1008CC2DF91AF87F66D190C5E01C907F).

| Conventions | Least modulus for negative drift and divergence | Adding the fine-scale lift test |
|---|---|---|
| [P] $a,c\ge0$, slopes may omit 3 | 2 | 2 |
| [P] At least one $a>0$, escape by an invariant translation class | 4 | 4 |
| [P] At least one $a>0$, arbitrary divergence | [H] 2 or 4 | [H] 2 or 4 for the lift test, [P] exactly 4 for exact Haar |
| [P] Every $c\ge1$, allowing $a=0$ | [H] 2 or 4 | [H] No existence or exact threshold established here |

[P] At two use $T(2u)=u,\ T(2u+1)=2u+5$. The odd class translates by four. The product of slopes is $1/2$. Condition on input modulo $2^{n+1}$. The itinerary is fixed and the slope in the free quotient is a power of two, hence a unit at three. Every ternary precision is exactly uniform. The minimum uses the stipulated $M\ge2$.

[P] At four use $4u+r\mapsto 3u+j_r$ for $r=0,1,2$, with $j=(3,1,2)$, and $x\mapsto x+4$ on $r=3$. The product is $27/64$. Start with independent uniform ternary digits conditional on each dyadic class. Inductively the three nontranslation classes have equal weights and uniform free dyadic tails. Combining their outputs gives uniform ternary digits, since the three equally weighted $j_r$ cover the first trit and $u$ supplies the rest. In each row multiplication by three preserves uniform dyadic tails, independently of ternary digits. The translation class preserves its conditional uniformity and receives equal dyadic shares from the combined output. This proves Haar at all times. At two, using three and a translation would give product at least $3/2$. With three and negative product at two there must instead be one tripling and one nontripling branch, both with $c=1$. At the first ternary digit a mass of at least $1/2$ is on one residue. This excludes exact Haar, not general fine-scale mixing.

[P] For the two-branch case just described let $b_0$ be the additive numerator on the contracting class, $b_1$ the other. Translation $y=x-b_0$ makes the contracting class even and the rules $y/2,(3y+b_0+b_1)/2$. Indeed integrality forces the input parity to equal the parity of its additive numerator. An escaping tail eventually has $y>0$. Conversely a constant positive-offset escaping example would itself be a generalized example. If neither exponent $a$ is positive and both $c=1$, repeated uniform contraction bounds every path. This is why the exponent census does not rule out modulus two.

[P] If all denominators must consume bits, the introductory $F_4$ already works for escape alone. A second example has explicitly nonperiodic parity with every denominator equal to two. At modulus six set
$$
 T(x)=
 \begin{cases}
  3\lceil x/2\rceil &3\mid x,\\
  \lceil x/2\rceil&3\nmid x .
 \end{cases}
$$
The product is $9/64$. From 3 every value is a multiple of three and grows by at least $3/2$. There parity determines the branch and every denominator is two. A repeated period would force a fixed value by the calculation of §2.1, a contradiction.

[P] Allowing one translation gives a smaller explicit aperiodic example. In residue order modulo four use $3x/2,(3x+1)/2,x-1,(x+1)/4$. The product is $9/16$. From 4 stay in classes $0,1,2$. A class-2 step followed by its compulsory odd step gives $(3x-2)/2$, at least $5x/4$ for $x\ge4$. The other entries grow by at least $3/2$. This proves divergence. On this set the current and next parity distinguish all three classes. Periodic parity would repeat a fixed composite with odd numerator multiplier and at least one denominator bit per period. The fixed-word argument still applies.

[C] The complete counts of labelled exponent arrays at $M=2,3,4$ with negative product are $5,0,1735$. Of these $3,0,771$ have all $c>0$, and $0,0,590$ use both a positive $a$ and some $(a,c)=(0,0)$. `extra.py` bounds $c$ at every modulus below 768 and enumerates all arrays at the critical small moduli using the product bound. `constructions.py` checks the four tables, their positive lifts and the Haar examples at precision 27 through depth six. [R] The exponent enumeration is not an enumeration of unbounded additive constants.

### 3.2 Why robust exponential growth precludes the lift property

[P] For $F_M$, let $S_n$ count consumed shortcut steps in $n$ odd returns. If for arbitrarily large $n$ a fixed positive mass has $S_n\le(\lambda-\epsilon)n$, the lift test fails. For fixed $s=S_n$, the input modulo $L2^s$ fixes all labels and the final odd condition. A lift changes the endpoint by a multiple of $3^n$. Summing over $s$ gives at most $2L\,2^{(\lambda-\epsilon)n}$ possible ternary cells for that mass. Each cell under a lift from $m=\lfloor\epsilon n/(2\lambda)\rfloor$ has mass at most $3^{m-n}$. Their lifted mass tends to zero. This even contradicts convergence without a rate.

[P] For $G_M$ take a suffix of $l$ steps and denote its total exponents by $A,C$. If $A\ge k,\ C\le c_0 l$, its endpoint modulo $3^k$ is one of at most $2M2^{c_0 l}$ possibilities by the same lift calculation. A recurrent class of positive spatial mass with mean exponents $\bar a,\bar c$ and $\lambda\bar a>\bar c$ violates the test. To justify the frequency step, conditional on the current residue write $x=r+Mu$. Each step reads $u\bmod 2^c$ and leaves a uniform dyadic quotient because the remaining multiplier is odd. This gives a finite rational transition matrix. In a closed irreducible class a stationary probability exists by averaging iterates and taking a convergent subsequence. Every coordinate is positive by reachability. The only real column vectors fixed by the matrix are constant by propagation of a maximum. Thus the stationary probability is unique and rational by linear elimination. For any centered row statistic $f$, solve $(I-P)h=f$, possible by this rank calculation. Its sum along a path equals a bounded endpoint term plus a sum of bounded increments $h(X_{i+1})-(Ph)(X_i)$ with zero conditional means. Cross terms have expectation zero, giving variance $O(l)$ for the increment sum. Chebyshev's inequality gives convergence in probability from any initial class state.

[P] Now $l=\lfloor n/(2\max(1,\bar a))\rfloor,\ k=\lfloor(\bar a-\eta)l\rfloor,\ c_0=\bar c+\eta$ work for small $\eta>0$. Start in the closed class, an event of fixed positive probability, and apply the preceding estimate to the last $l$ steps. Project the claimed lift law to $k$ digits, with $m=\lfloor\sqrt k\rfloor$. Its mass on that support tends to zero. This proves the contradiction. A zero-drift class has rational means and $\lambda$ is irrational by unique factorization. Thus both means vanish and every row there is a translation. For $F_M$ a closed class of positive shortcut drift similarly has odd frequency $p>\theta$. It contains odd states and starting there, by time $\lfloor(\lambda-\epsilon)n\rfloor$ there are at least $n+1$ odd visits with probability tending to one for small enough $\epsilon$. This supplies the first obstruction.

[R] The argument cannot see a single path of spatial mass zero. It does not turn an almost-everywhere law into a theorem about every integer. The clock-conditioned inverse-count minorant used in the natural-density argument of Test 511 is stronger still. It retains near-total mass on $9n/5\le S_n\le3n$. In the next example that entire window is eventually empty.

### 3.3 Exact primitive Fourier cancellation can coexist with universal escape

[P] Here is a standard-parity table modulo 432. For $\rho=x\bmod27$ define $f$ by the first nine entries below, with the last rule for every remaining residue.
$$
\begin{array}{c|rrrrrrrrr}
 \rho&2&5&8&10&14&1&4&0&3\\ \hline
 f&2&2&2&5&8&10&14&2&2
\end{array}
\qquad f(\rho)=\begin{cases}1&\rho<18,\\4&\rho\ge18.\end{cases}
$$
Set $g=1$ on $2,5,8,0$, $g=3$ on $10,14,4,3$, and $g=2$ elsewhere. Use $(h,m)=(f(\rho),27)$ except on $\rho=2+3j,\ j=0,1,2$, where $(h,m)=(2+27j,81)$. Take the least positive solution of
$$
 d\equiv2^g-3x\bmod 2^{g+1},\qquad d\equiv2^g h-3x\bmod m .
$$
The two moduli are coprime, and $3x\bmod81$ uses only $\rho$. This is a periodic positive odd table. It enforces exactly the specified valuation and color transition.

[C] All 216 slots have $1\le d\le427,\ d\equiv1\bmod6$, with total valuation 432. The third color is uniformly split among $2,5,8$ on the 27 initial colors. After four steps the residues modulo 81 are $2,29,56$ equally often. Exact support sizes at levels four through eight are $3,3,6,12,24$.

[P] All subsequent colors are 2 with gap 1. Thus all paths escape and $S_n\le n+6$ for $n\ge3$. Conditional on the initial color, every step preserves the uniform odd dyadic distribution. Partition by $x\bmod2^{g+1}$ and vary the remaining quotient. The output runs through the odds at each dyadic precision because its free slope after removing the parity bit is odd. Thus the three choices at time four have identical dyadic distributions. Couple them with the same future dyadic path. Their differences modulo $3^n$ at time $n\ge4$ are $27j(3/2)^{n-4}$, giving a uniform top trit. Summing the three cube roots of unity gives
$$
 \widehat\mu_n(\xi)=0\qquad(3\nmid \xi,\ n\ge4).
$$
[R] This is not full fine-scale mixing by §3.2. Even the level-four marginal modulo 27 fails to equal the level-three law. A test of top coefficients without consistency misses the failure. Exact equality to the original Syracuse laws together with escape remains [H] unresolved here for periodic $F_M$.

## 4. Cycles and the cost of slow growth

### 4.1 The finite graph and the uniform power saving

[P] On residues modulo $L$, draw the two arrows from $r$ to $T(r)$ and $T(r)+L/2$ modulo $L$, using a positive representative. A specified path of $n$ arrows from its first vertex fixes one progression modulo $L2^n$. Indeed if $x=r+Lq$, the next class reads exactly the parity of $q$. The remaining quotient changes by an odd multiple of the next free integer. Induction proves bijectivity at every depth. In particular each path has probability $2^{-n}$ from its first vertex under spatial input. Every path in an interval of length less than $L2^n$ specifies at most one start.

[P] Decompose the graph into maximal mutually reachable sets. A trajectory visits each such set in at most one run, since a return would give mutual reachability. In a nonclosed set every vertex has a route out of length at most $L$, so at most $2^L-1$ out of $2^L$ length-$L$ paths survive from any vertex. Iteration gives $O((2-\epsilon)^n)$ internal paths for some $\epsilon>0$.

[P] In a closed set use $P$ assigning probability $1/2$ to each edge. Its stationary odd frequency $p$ is rational by §3.2, hence $\Delta=|p-\theta|>0$. For $f(r)={\bf1}_{r\ {\rm odd}}-p$ use the same $h$ as there. The increments $Z$ of the centered sum have $|Z|\le K=1+2\max|h|$. Conditional on the past, convexity on $[-K,K]$ gives $\mathbb E e^{tZ}\le\cosh(tK)\le e^{t^2 K^2/2}$, the second inequality by comparing Taylor coefficients. Iterating and taking $t=\Delta/(4K^2)$ in Markov's inequality, then repeating with the opposite sign, bounds the probability of an odd fraction differing from $p$ by at least $\Delta/2$ by $2e^{-n\Delta^2/(32K^2)}$ for large $n$. The bounded endpoint costs at most $n\Delta/4$. Thus these exceptional paths also number $O((2-\epsilon)^n)$.

[P] Take $n=\lceil\log_2(2B)\rceil$. A simple segment of $R$ states inside one set and below $B$ has
$$
 \lambda\#\{\text{odd inputs in }R-1\text{ steps}\}-(R-1)=O_d(\log(2B)).
$$
Indeed log heights telescope, and the sum of reciprocal errors is bounded by a constant times the harmonic sum over distinct integers below $B$. In a closed set the average odd fraction of its consecutive $n$-step windows is therefore $\theta+O_d(n/R)$ for $R\ge2n$, since trimming the two ends affects at most $2n$ positions in a shifted sample. If $R$ exceeds a sufficiently large constant times $n$, at least a $\Delta/4$ fraction of windows must differ from $p$ by at least $\Delta/2$. Otherwise the average would be closer than $3\Delta/4$ to $p$, whereas it can be made within $\Delta/8$ of $\theta$. All starts are distinct. The exceptional path count bounds $R$ in a closed set. In a nonclosed set use all internal paths. Summing over the finitely many sets gives the claimed power saving. For cycles wholly below $B$, pool the vertices of all laps in each set and use circular windows, even on short laps. Each position then occurs exactly $n$ times over the windows, the log endpoints cancel, and the reciprocal sum is still over distinct integers. This proves the same bound for the pooled count. There are only finitely many labelled graphs at fixed $L$, so the smallest positive saving can be chosen in terms of $M$ alone.

[P] If odd states on an escaping orbit satisfy $x_j\ll (j+1)^p$, all shortcut states through the first $J$ returns are $O_d((J+1)^p)$ since intermediate evens decrease. Thus $J\ll (J+1)^{p(1-\delta_M)}$, precluding every $p<1/(1-\delta_M)$. In particular no periodic table in this family permits a linear ceiling. [R] Rational stationary frequencies can lie extremely close to the neutral irrational number. This proof supplies no universal numerical margin of the requested size.

### 4.2 A finiteness test and a family with many cycles

[P] Give each graph edge weight $\lambda{\bf1}_{\rm odd}-1$. Every simple directed circuit has nonzero total weight since $3^j\ne2^k$ for $k>0$. In a mutually reachable set where all simple circuits have the same sign, the least absolute average of those finitely many circuits is positive. Removing successive loops decomposes every closed walk into such circuits. On an integer cycle of large minimum the correction per step is uniformly smaller than half this least average. The log change cannot then telescope to zero. Thus only finitely many integer cycles can occur there, as distinct cycles cannot share a small integer. The sign test is finite using $3^j$ versus $2^k$. Infinitely many cycles would require a set admitting both signs, unbounded periods and superlinear peaks in period by §4.1.

[P] Arbitrarily many disjoint cycles are possible already at $M=2$ if the table may depend on the requested count $N$. Choose
$$
 d=\operatorname{lcm}_{2\le s\le N+1}(2^s-3),\qquad x_s=d/(2^s-3).
$$
These are odd and $3\nmid d$. Since $3x_s+d=2^s x_s$, the distinct $x_s$ are odd fixed points, each with a distinct shortcut cycle of length $s$. [C] For 100 cycles the common offset has 4,879 bits. [R] This changes $d$ with $N$. In contrast, allowing an identity branch in $G_2$ gives infinitely many fixed odd points in **one** table by fixing odds and halving evens. The same substitution of identity for translation on the fourth row of the Haar example gives a $G_4$ example using both primes and negative drift.

### 4.3 A mixed example with a sharp period gap

[P] A more selective counting obstruction uses 41 colors. Let $M=328$, $j=x\bmod41$ on odds and $a_j=1+{\bf1}_{j<24}$. Call $x\equiv1\bmod 2^{a_j+1}$ a success. A success advances to $j+1\bmod41$ in gap $a_j$. All other rows stay at $j$ in gap 1. On these latter rows use the positive representative of $2b_j-3x\bmod164$ where $b_j$ is the odd representative of $j\bmod41$ between 1 and 81. On the success rows build one reference lap. Start at $z_0=39769713$ and choose the least integer $z_{j+1}>3z_j/2^{a_j}$ of color $j+1\bmod41$ with $z_{j+1}\equiv1\bmod 2^{a_{(j+1)\bmod41}+1}$. Use $d_j=2^{a_j}z_{j+1}-3z_j$ on every success of color $j$. Congruences guarantee the same valuation and output color on all lifts.

[C] The least-choice recursion closes at $z_{41}=z_0$, with $d_{40}=3$, maximum offset on successes 1281. All 164 odd slots pass, and the 65 distinct shortcut states range from 40,245 to 59,654,674. [P] At a gap-one scheduled phase, the success and stall each read one free bit and return a free odd dyadic tail. A success of gap two consumes exactly two bits. Thus any finite arrangement of successful laps and inserted stalls at a gap-one phase is realized by successive lifting. The graph supports contracting laps and expanding stalls in the same mutually reachable set. Equivalently take the common starting phase and follow arbitrarily long repetitions of both patterns in succession, alternating more times than there are graph components. One component contains both kinds of long closed subwalks.

[P] On any positive cycle let $m$ be the number of complete revolutions by successful steps and $F$ the number of stalls. Then $K=41m+F$ odd steps and $S=65m+F$ shortcuts. Positive offsets require $2^S>3^K$ by multiplication around the lap. If $F=0$ the fixed affine return on 41 successes has only one periodic point, since its slope is positive and different from one. If $F\ge1$, then
$$
 (2^{65}/3^{41})^m>(3/2)^F,\qquad
 (2^{65}/3^{41})^{35}<3/2
$$
where the second comparison is $2^{2276}<3^{1436}$. Hence $m>35F$ and $S\ge2341$. There is exactly one cycle through period 2340.

[P] In fact $F/K=1-(S/K-1)41/24<1/1272$ by $3^{53}>2^{84}$. In circular windows of $k=\lceil\log_2(2B)\rceil$ odd steps from cycles wholly below $B$, at least $1-1024/1272>1/6$ have at most $k/1024$ stalls by averaging. A start color, the stall positions and one bit distinguishing the odd residue modulo four at each stall specify all gaps and offsets. This uses the stall formula even when testing success used three low bits. The full word fixes the start modulo at least $2^k$. The number of these windows is bounded by
$$
 41\sum_{f\le k/1024}\binom{k}{f}2^f
 \le41\,2^{10k/1024}(513/512)^k <41\,2^{k/64}.
$$
The first inequality after the sum weights terms by $2^{-10f}$. The second uses $(513/512)^{1024}<64$. Every gap is at most two, giving $O(B^{1/64})$ shortcut vertices. [C] `extra.py` and `finite.py` check the finite inequalities and constructions. [H] The count above all heights is not determined.

## 5. What the original orbit arguments can observe

### 5.1 Width and the word-separation step of Test 503

[P] For $4\nmid M$, any segment of distinct odd states in $[X,2X]$ lasts $O_M(\log X)$ odd steps for a fixed table. Take $r=\lceil\log_2(2X)\rceil+1$. With starting color modulo $L/2$ fixed, a gap word of length $r$ determines the full labels and therefore at most one possible starting state. For an arbitrary start in the segment, write $\phi=\log_2(x/X)$. Its cumulative gaps satisfy, for $1\le h\le r$,
$$
 S_h\in[\phi+h\lambda-1-\epsilon,\ \phi+h\lambda+\epsilon],\qquad
 \epsilon=O_d(r/X).
$$
This follows by summing the log recurrence. Varying $0\le\phi\le1$ produces $O(r)$ cells of constant integer candidate lists, including boundary points. Two choices require a phase within $\epsilon$ of an integer. For $1\le l\le r/2$, comparison of $3^l$ to the nearest power $2^b$ in log scale gives $\|l\lambda\|\gg3^{-l}$, by the integer difference and the mean value theorem. This exceeds $2\epsilon$ for large $X$ because $\lambda/2<1$. At most two indices in a cell can be ambiguous. Thus there are $O(r)$ words. Count windows and add back the final $r$ positions.

[P] At $M=4$ the valuation-preserving case of §2.2 gives the same start separation. In the other cases all odd returns have either gap 1 or gap at least 2, giving bounded duration for large $X$ by geometric increase or decrease. Thus width holds through modulus seven. More generally, within each mutually reachable set of the graph in §4.1, suppose two paths with the same initial and final vertices and the same input parities must coincide. Then each gap word permits at most $L^2$ paths there. Apply the same proof within each run. This sufficient condition can be tested in the graph of pairs of vertices by looking for a synchronized walk from the diagonal back to the diagonal via an unequal pair, matching input parities at each step.

[C] At modulus eight use $d(7)=13$ and 1 elsewhere. From 382409 there are 17 distinct odd states in $[245305,484001]$, with gaps `2121221212212122`. Starts at positions 0 and 5 are 382409 and 363001, both $1\bmod8$. The next eleven gaps agree but the endpoints 258427 and 245305 differ by $13122<2\cdot3^{11}$. [P] On the edited class both $3x+1$ and $3x+13$ have valuation 1, so the first valuation agrees globally with the original rule. [R] This defeats even the full initial residue coloring in the repeated-gap proof. One finite segment does not refute an asymptotic big-O statement.

### 5.2 Minimal starts, first landings and collisions

[P] In the octave $[2^{n-1},2^n)$ let $\mathcal B_n(t)$ require odd $z$, distinct $T^s z\ge z$ for $0\le s\le t$, and $\lambda k_t-t\ge-1$ with $k_t$ odd inputs. The extra test for $\mathcal A_n(t)$ forbids meeting any $0<y<z$ at possibly unequal clocks at most $t$. At modulus four use $d=(7,5)$. The odd images are $6q+5,6q+7$, disjoint, increasing along each orbit and all odd. Hence $\mathcal B_n(t)$ contains every odd start at every horizon. Odd $z\equiv3\bmod6$ have no odd predecessor. Injectivity on odds excludes any merger with a smaller odd source, since cancelling the shorter tail would make $z$ either a forward image or an ancestor of a smaller source. Stripping initial even steps of a smaller source cannot create a meeting at an odd target before it becomes odd. Thus even $|\mathcal A_n(t)|\gg2^n$.

[P] The minimum of a positive trajectory in this example is its odd part. For fixed $B$ only $O(B\log(2X))$ starts through $X$ land at or below $B$. The limiting no-landing fraction is 1 for every $B$, so $c_{\rm sup}=0$ with the convention $\sup\{c\ge0:F(B)=O(B^{-c})\}$. For the threshold $f(x)=\sqrt x$ the exceptional set that **does** land has size $O(\sqrt X\log(2X))$, also logarithmic density zero by summing over dyadic intervals. Every individual component has density zero here. Backward uniqueness and geometric increase give $O(\log(2X))$ odd members and adjoining powers of two gives $O(\log^2(2X))$ members total.

[R] Tracking every residue does restore affine cancellation, but may use exponentially many possibilities. In the $d=(7,5)$ example all odd starts have the same parity word at length $n$, yet the full labels separate the $2^{n-1}$ odd residues modulo $2^n$. The resulting entropy cost is real. The minimal-start bound, the uniform finite-time survival saving and a positive lower bound for $c_{\rm sup}$ are false across the family. The polynomial-ceiling argument of Test 540 is a **different** use of collisions on confined rows. Exponential escape satisfies its conclusion. The counterexample does not refute that conclusion.


### 5.3 A positive transfer using one bit at a time

[P] **Precise implication for the counting argument of Test 527.** Assume the two-dimensional rational Subspace Theorem in the following form. For any fixed $\epsilon>0$, integer pairs $U,V$, not both zero, with
$$
 |U|\,|U-V|\,|UV|_2\,|UV|_3\le\max(|U|,|V|)^{-\epsilon}
$$
lie in finitely many rational lines. Here $|p|_p=1/p$. This is the coordinate-basis case at 2 and 3 and the independent forms $U,U-V$ at infinity of [Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2). The following proof is of the implication from this named theorem. It does not rely on the large numerical moment tables of Tests 527 or 540.

[P] Under this input, if $4\nmid M$, then
$$
 |\mathcal B_n(t)|\ll_{M,d} 2^{0.948n}\qquad(t\ge24n).
$$
In particular this gives the requested strict improvement below $0.949955$ at moduli two and three. Combined with §5.2 it locates the first failure of that **weaker exponent target** at four. It does not give the quoted optimal table entries or a density transfer.

[P] **Preparation.** Use the first $24n$ shortcuts. All log exponents in this proof are in units of $n$ bits, with $o(1)$ rounding errors. Define $b(s)=(\lambda k_{sn}-sn)/n$ by interpolation, where $k_i$ counts odd inputs before clock $i$. All heights are at least $2^{n-1}$, so $b\ge-o(1)$ by the log identity. Retain a largest class of starts with identical counts at a mesh of spacing $\lceil\sqrt n\rceil$ steps, at a cost $2^{o(n)}$. Along a subsequence realizing the upper counting exponent $\rho$, the profiles converge uniformly to one nonnegative function, also denoted $b$, with $b(0)=0$ and secant slopes in $[-1,\lambda-1]$. For example, first extract converging values at countably many rational points, then use the common Lipschitz bound. Freeze exact counts and colors at finitely many additional cuts at polynomial cost.

[P] A block of length $l n$ and weight $k$ satisfies $2^{ln}Y=3^k X+F$, with $F$ the actual offset sum in §2.1. At fixed initial color, its word specifies $F$. Between times $s,t$ the additive error in homogeneous propagation is at most exponent $b(t)-\min_{[s,t]}b$ by summing bounded letters multiplied by suffix slopes. Balanced combinations of a bounded number of rows at $s$ have size exponent at most $1+b(s)$. Rounding times to integer clocks is understood throughout.

[P] **Two observations.** Suppose balanced differences $X,Z$ at two times distance $l_0$ apart, with drifts $b_0,z$, have binary divisibility exponents $l,g$ and homogeneous propagation error of exponent at most $z-H$. Use $U=3^{\Delta k}X,\ V=2^{l_0n}Z$. Their size exponents are at most $1+l_0+z$, the difference at most $l_0+z-H$. The divisibilities save at least $l+l_0+g$ at two and $l_0+z-b_0$ at three. The product exponent is at most $1-l-g+b_0+z-H$. If this is negative, $l>b_0-H,\ g>z-H,\ l+g>1+b_0$, both differences vanish for large $n$. Indeed each nonzero entry dominates the error exponentially, so both vanish together or the ratio tends to one. Sizes are $2^{O(n)}$, hence the assumed theorem forces a surviving line to have $U=V$. A nonzero common multiple would have size exponent at least $2l_0+z-b_0+g$, too large when $l_0\ge l$, as in every use below. The same argument replaces the two size-budget occurrences of 1 by $1-\epsilon$ if initial spreads are that much smaller.

[P] **Block placement.** Choose data intervals $I=[0,x), J=[r,e)$ with $y=1-x,\ e=r+y,\ r\ge x$. Write $v=b(x), u=b(r)=\min_{[x,r]}b,\ m=\min_{[r,e]}b,\ w=b(e), D=w-m,\ \delta=u-m$. Balance
$$
 x+u=y+D=g_0=(1+u+D)/2.
$$
Initially set $r=x$. A unique cut exists since $2x+b(x)$ strictly increases and $1+b(1)-\min_{[x,1]}b$ does not increase, with opposite endpoint inequalities. For any balanced cut, $g_0\le\lambda\min(x,y)$ and $g_0\ge\max(x,y)$, so $x,y<0.62,\ g_0<0.80$. Choose guard length $g>g_0$ arbitrarily close. Beginning at $e$, test a guard and move to a minimum on it if its end drift falls by more than $w/4$ from its start. Four failures contradict nonnegativity. The accepted guard starts at $s$, with $z=b(s)=\min_{[e,s]}b$, and ends at height at least $z-w/4$.

[P] **Projection.** Two data words determine a row up to $2^{o(n)}$ choices. Indeed subdivide the initial interval into $O(2^{\epsilon n})$ parts of size $2^{(1-\epsilon)n}$. Agreement on $I,J$ gives differences divisible to precisions $x,y$ at $0,r$. The forcing on $I$ cancels and propagation to $r$ costs exponent zero since its gap minimum is $u$. Apply the preceding two-observation argument with budget $1-\epsilon,\ b_0=0,z=H=u$. Let $\epsilon\downarrow0$.

[P] Take ordered pairs of rows agreeing internally on the guard. Group pairs by their two state differences at $r,s$. On each piece use the pair's score difference $f=F_2-F_1$, with label
$$
 \left(f\bmod 2^{ln},\ \left\lfloor f/2^{n(l+\tau)}\right\rfloor\right),
 \quad (l,\tau)=(x,v-u)\ \text{or}\ (y,w-z).
$$
One label on either piece occurs in at most $2^{o(n)}$ groups. Compare two pairs with that label, denoting differences of differences at $0,r,s$ by $X,Y,Z$. The common guard gives $2^{gn}\mid Z$. The binary label gives divisibility of $X$ or $Y$ by the data precision since the numerator multiplier is odd and counts agree. For $I$, the second bin bounds the error at $x$ by exponent $v-u$, hence at $r$ by zero and at $s$ by $z-\min(m,z)\le D$. Use $b_0=0,H=\min(m,z),l=x$ and $g>y+D$. This gives $X=Z=0$ and $Y$ of exponent at most zero. For $J$ the error at $e$ has exponent $w-z$ and at $s$ exponent zero. Use $b_0=u,H=z,l=y,\ g>x+u$, with $y>u$ since $x+u<1$. This gives $Y=Z=0$.

[P] Conversely a group fixes the initial difference to within exponent zero by backward propagation from $r$ using the prefix minimum zero. It fixes the difference at $r$ exactly. This gives at most $2^{o(n)}$ first bins. Inverting over the two gaps leaves uncertainties $v-u,w-z$ in the respective end differences. For each fixed input difference the affine formula now gives at most $2^{o(n)}$ second bins. For each piece let $E$ be the sum of squares of the numbers of word pairs with each **binary** label on the common weight slice. The number of pairs agreeing on the guard is at most $2^{o(n)}\sqrt{E_I E_J}$. Indeed in each group multiply the two sums of word-pair counts over its possible labels, using row identification. Sum by Cauchy–Schwarz. Squaring the sums costs at most the number of labels per group and the multiplicity across groups just bounded. Dropping the second bin after squaring increases the estimate.

[P] **The one-bit bound.** Put $q=5/8,\ C=-\theta\log_2 q-(1-\theta)\log_2(1-q),\ A=\theta\log_2(q/(1-q))$. A length-$l$ piece with drift change $b'$ has at most $2^{n(Cl-Ab'+o(1))}$ words by assigning independent bits of bias $q$. For four independent words, compute $3^{-k}F$ in binary, where $k$ is the word's own weight. Modulo $2^{i+1}$ its digit at $i$ is the fresh parity bit plus a known carry modulo two. Indeed the new contribution is $2^i d_i/3^{k_{i+1}}$ if odd, with $d_i$ odd and determined from the color and prefix. Later terms vanish. On the final common weight slice equality of pair differences of normalized scores is equivalent to equality of the binary labels. Use just the initial color for the unrestricted experiment, ignoring any conditions at later cuts. Every bit string extends the colors by division modulo the odd part. Without imposing the slice during exposure, each new four-word comparison succeeds with probability at most $e_*=(1+(2q-1)^4)/2=257/512$, by taking the expectation of the parity sign of four bits. Thus
$$
 \log_2 E/(4n)\le Cl-Ab'+l\log_2(e_*)/4+o(1).
$$
This step does not require the next several bits to have the same score distribution as a constant-offset map.

[P] By Cauchy–Schwarz the common-guard pair count is at least the square of the row count divided by the number of guards. The guard exponent is at most $Cg+Aw/4$. Combining the last two displays and letting $g\downarrow g_0$ gives
$$
 \rho\le F_*+c(u+D)-A(v+D-\delta)+Aw/8
 \le F_*+c\delta-(7A/8-c)(m+D),
$$
where $F_*=5C/4+\log_2(e_*)/4,\ c=C/4$, using $v\ge u$. [C] `moment.py` proves $C<0.951,\ 0.45<A<0.48,\ F_*<0.941$ by integer powers. Hence if $\delta\le D/4$ or $\delta\le1/40$, the right side is less than $0.948$.

[P] **Restart.** Otherwise take $r'$ attaining $m$ on $J$, and solve
$$
 2x'+m=1+b(r'+1-x')-\min_{[r',r'+1-x']}b.
$$
The right side can increase by at most the increase of $x'$, since removing a final segment increases the minimum and the endpoint can rise by at most the length removed. Endpoint signs give a unique solution. If $r'\le1$, testing at $x'=r'$ gives left side at least that of the original contiguous cut and right side at most its right side, by $r'$ being no earlier than that cut. Thus $x'\le r'$, also true for $r'\ge1$. Between $x$ and $r'$ the minimum is $m$. If $x'<x$, subtraction gives $2(x-x')\le D-\delta$. On the added interval the height is at least $u-(\lambda-1)(D-\delta)/2\ge m$ because $\delta>D/4$ and $\lambda<1.59$. So the new cut qualifies, with $u'=m<u-1/40$. Initially $u<0.59\cdot0.62$, so fewer than 24 such drops are possible. Every new end advances by at most $0.62$, and $1+24(0.62)+4(0.80)<24$. This proves the asserted implication with strict slack before rounding.

[P] **Confined runs under the same antecedent.** The proof used only a common initial spread at most $2^n$ and drift $\ge-o(n)$ through $24n$ steps. Thus it counts all distinct starts in $[1,2^n]$ having that drift property, with the same bound for any fixed sublinear allowance. For a simple run below $2^n$, split into blocks of $n^2$ consecutive states. In a full block, begin at its first state and move within the next $24n$ steps to a state at least $48\sqrt n$ bits lower in log height if possible. There can be at most $\sqrt n/48$ moves, so for large $n$ a whole final test fits. At the resulting start the next $24n$ drift values are bounded below by $-48\sqrt n-O_d(\log n)$. Indeed the reciprocal sum over $24n$ distinct positive integers is $O(\log n)$. There is one such distinct start per block. The strict slack absorbs the polynomial loss, so confinement is $O_{M,d}(B^{0.948})$ when $4\nmid M$. This excludes ceilings with $p<1/0.948$ in those cases under the same named input.

[R] The one-bit bound does not import the multi-bit constants. For example at $M=3$, let $d_1=1,d_2=5,d_0=1$. The normalized score of word $11$ from color 2 is $5/3+2d_{1}/9$, since $(3\cdot2+5)/2\equiv1\bmod3$. It is not automatically the constant multiple $5(1/3+2/9)$ at sufficiently high binary precision. Also the density argument after a first landing needs uniform control over further scales. A finite-horizon $\mathcal B$ estimate alone does not prove it.


### 5.4 Circuit counts, automatic words and what must be labeled

[P] The circuit count in Tests 532–533 is $m(x_0;X)=\#\{0\le i<X:\omega_i=1,\omega_{i+1}=0\}$ in shortcut time. In the first example from 1, $m=0$, a single period-one piece suffices, and the number $P(N,n)$ of length-$n$ factors wholly in the first $N$ symbols is 1 for every $N\ge n\ge1$. This is a constant automatic word in every base. Both the $1/7$ lower bound on divergent paths and the superlinear factor conclusion fail, even for positive units. The mean-two example from 3 does the same.

[P] For all $F_M$, repeating an entire affine template implies the divisibility in §2.1. When $4\nmid M$, any given parity factor admits at most $m=L/2$ label factors. Moreover a parity piece of period $b$ induces, at complete block boundaries, iteration of a function on $m$ colors. The full label string can be partitioned into at most $m+2$ pieces of period at most $mb$, by separating initial blocks before the color loop and a final fragment. At $M=4$ in the equal-offset-modulo-four case an odd input's next parity determines its residue, so at most two label factors lie over a given parity factor, and losing the last letter suffices to transport periods.

[P] **Transfer implication.** If the full-label analogues of the two complexity lower bounds hold, these finite multiplicities give the parity bounds in the indicated cases. For periods $b\le X^\eta$ absorb $m$ by using $(1+\eta)/2<1$ in the premise. A binary word with $m(x_0;X)$ downward transitions consists of at most $2m(x_0;X)+2$ constant runs. A sequence produced by a finite automaton on base-$k$ indices has $O(n)$ factors. Pad with leading zeros using an initial state and take $k^l\in[n,kn)$. An aligned block of length $k^l$ is determined by the state after the common higher digits. A factor crosses at most two such blocks and has $k^l$ possible offsets. This proves the automaticity consequence of the factor premise.

[R] In Test 533 the determinant reduction shifts a repeated template by $C/(3^j-2^k)$ and uses bounded coefficient height. This formula is still valid for a **full** template by §2.1. For a parity-only template, $C$ may change every time. Even the all-ones example requires this variation. The finite-word argument for factor complexity also uses that each low integer is determined by a long enough factor and that an inverse affine map is assigned to each factor. Both steps work after enriching the alphabet. Appendix A supplies the complete factor argument under the rational Subspace Theorem. [H] The determinant argument for the quantitative $1/7$ rate on variable labels and the separate **cycle** complexity question are not resolved here.

## 6. Density and harmonic first entries

### 6.1 A contracting map without natural component densities

[P] Use $M=8,\ d=(1,43,13,7)$. Write $x=2n+1$. All gaps are two and
$$
 V(2n+1)=2F(n)+1,\qquad F(4j+r)=3j+(0,6,3,3)_r .
$$
The values of $4F(n)-3n$ are $0,21,6,3$. For $a=3/4$,
$$
 0\le F^k(n)-a^kn\le21(1-a^k)<21 .
$$
Thus every orbit reaches a fixed finite set, and every trajectory has bounded minimum independent of its starting height. In particular almost-boundedness holds here.

[C] For the integer intervals $I_L=\{L,\ldots,L+21\}$, direct iteration gives
$$
 F^{13}(I_{625})=\{21\},\qquad F^{20}(I_{1561})=\{9\},
 \qquad F(21)=21,\quad F(9)=12,\ F(12)=9,\ F(0)=0 .
$$
[P] On each band $a^kn\in[L,L+1)$ the $k$-th iterate belongs to $I_L$. Consequently the odd basin of 43 fills all the first bands and none of the second, with the reverse for the cycle $19,25$. Each band has length a fixed positive fraction of its upper endpoint. If $A(Y)=pY+o(Y)$, subtraction at the endpoints forces the same limiting fraction $p$ on both sequences of bands. This is impossible. For all-start counts subtract $A(Y/2)$ from $A(Y)$ to count odd starts, since every even start first halves. Hence the two components also lack all-start natural density. In particular no estimate $p_CY+O(Y(\log Y)^{-c})$, $c>0$, can hold generally.

[R] The density failure is stronger than an example with $p_C=0$, but concerns different components from the root 1. The positive mass assertion for every component and logarithmic almost-boundedness already fail at four by §5.2. [H] Eight is an upper bound for failure of existence of component densities. The least modulus for that failure is not determined here.

### 6.2 The precise sign identity

[P] For an odd cycle $\Gamma$, let $L_n$ be the set of odd inputs whose first entrance to the **whole** cycle under $V$ occurs at odd time $n$. For a nonnegative weight $v$, put $\Phi_v(n)=\sum_{x\in L_n}v(x)/x$. Define the actual positive inverse operator
$$
 Kv(y)=\sum_{Vx=y}3\,2^{-g(x)}v(x).
$$
For $n\ge1$, all parents of $L_n$ belong to $L_{n+1}$. On a retained edge $2^e y=3x+d_x$,
$$
 \frac{v(x)}x=\frac{3\,2^{-e}v(x)}{y}+
 \frac{d_xv(x)}{x(3x+d_x)} .
$$
Sum the identity when finite, or move the negative terms to the other side before summing. If $Kv=v$ on the actual parents' targets and the layers are finite in weight, one gets increase for positive offsets, decrease for negative offsets, strict exactly when a child has positive mass in the one-sign cases. For mixed signs it is the signed sum that matters. The same row argument works for any affine return of positive slope $a_x$ and intercept $b_x$ by replacing $3\,2^{-e}$ by $a_x$ and the defect by $b_xv(x)/(xy)$. An arbitrary generalized table need not even admit an odd-return clock.

[R] Test 541 uses the canonical pointwise limit of the constant-offset ternary operator, not the test $v=1$ and not an arbitrary choice of harmonic weights. A formal congruence row need not equal the retained row. Even the constant $d=7$ at $M=2$ has cycle $5,11$, with 1 in its first transient layer, and the formal parent at $y=1,e=2$ is $-1$. A proof using the formal row must subtract $3v(-1)/4$ there. This is an obstruction to the uncorrected formula, not proof of a sign reversal for that canonical weight.

[P] **Strictness fails for the adapted weight.** At $M=8$ use $d=(1,19,13,7)$. All gaps are two and every image is $1\bmod6$. The odd fixed point 7 has $L_1=\{3,5,9\}$, $L_2=\varnothing$. Indeed the four rows at inputs $1,3,5,7$ give $1,7,7,7$, and adding eight to an input adds six to the image. All three children have no parents. Thus every actual nonnegative harmonic weight is zero on $L_1$, as are all positive-depth iterates of $K$ applied to 1 there. Both frontiers are zero. If instead a frozen weight with $v(5)>0$ is used, the frontier strictly drops from time one to two. No assertion about the value of an unchecked ternary limit is required.

[P] **Strictness can fail even with arbitrarily deep layers.** At $M=5$ in residue order $0,\ldots,4$ use $d=(25,1,19,1,13)$. All offsets are $1\bmod6$. Every class other than 1 maps to multiples of five and stays there. For a target $y\equiv1\bmod5$, a parent must also be in class 1 with $2^e\equiv4\bmod5$, hence $e\equiv2\bmod4$. Consequently
$$
 K1(y)\le\sum_{k\ge0}3\,2^{-2-4k}=4/5 ,
 \qquad K^n1(y)\le(4/5)^n.
$$
The odd fixed point 1 has a tree of arbitrary depth. Given $y\equiv1\bmod 5,\ y\equiv1\bmod3$, choose arbitrarily large $e\equiv2\bmod4$ with $2^e y\equiv4\bmod9$. Powers of $2^4$ cycle through $1,7,4\bmod9$, precisely the units $1\bmod3$. The parent $(2^e y-1)/3$ has the same two colors and can be made strictly larger. This constructs the layers by induction. The actual limiting potential vanishes on all of them. The same restriction to exponents gives, for $y\ge 11$, a reciprocal parent sum at most $(4/5)/(1-1/44)$ times $1/y$. The first nonroot parents of 1 have $e\ge6$, hence are at least 21 and have summable reciprocals. Thus the whole odd basin has summable reciprocals by a geometric series, also after adjoining powers of two. This implies zero natural density by bounding the tail count through $X$ by $X$ times the reciprocal tail.

[P] If multiples of three are allowed, the same strictness obstruction occurs already at $M=3,\ d=(3,1,3)$ in residue order. Only class 1 can feed itself. For any target in it a parent must satisfy $2^e y\equiv4\bmod9$. Allowed $e$'s form one even class modulo six, so the row mass is at most $(3/4)/(1-2^{-6})=16/21$. There are arbitrarily deep parents as before, by choosing a sufficiently large compatible exponent. [R] None of these counterexamples changes the signed assertion on the three constant rules $+1,+5,-1$ in the original comparison.

## 7. Computability and a reproducible register comparison

[R] **Quantifier check.** The comparison problem in [Kurtz and Simon, Theorems 1.4–1.6](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf) takes a finite description of a residue-wise affine function as input. The all-start target is $\forall x>0\,\exists t,\ T^t x=1$. The cited $\Pi^0_2$ classification for general tables is distinct from the question on powers of two attributed to Conway, from the single-input halting problem, and from any one fixed table's single truth value. [P] For the effective families here, all-start reachability is in $\Pi^0_2$ by bounded simulation and single-start reachability is computably enumerable. These are upper bounds only.

### 7.1 Two data registers and a finite program counter

[P] In the conventional register model the instructions are increment, zero-test with decrement on the positive branch, jump and halt. Two unbounded registers suffice. Encode a tape as two stacks with one scanned symbol in finite control. Push and pop are multiplication and addition or division with remainder by a fixed base with nonzero digit codes. A temporary register permits these operations by draining one count at a time, keeping a remainder in the finite state, and transferring back. Thus finitely many registers simulate a tape. Encode finitely many counts $r_i$ in the first register as $\prod p_i^{r_i}$. The second initially empty register supports multiplication by each fixed prime by repeated transfer. For a test and decrement, drain the first register into the second in groups of $p_i$ keeping the remainder. Restore the quotient if divisible and the original otherwise. This simulates every instruction and returns the scratch register to zero.

[P] One such counter is decidable for halting. Away from zero the control follows a deterministic finite graph with weights $0,\pm1$. It halts, hits zero, or repeats a control. A nonnegative net increment around a completed positive loop repeats forever. A negative one eventually hits zero. At zero only the label matters, so repetition of a zero configuration decides nontermination. Minimality refers to this instruction model, not to arbitrary arithmetic primitives or the number of primes needed to store a label.

[P] A FRACTRAN encoding uses $x=p_i2^A3^B$ with distinct label primes $p_i>3$. To increment counter prime $q$, use $q p_j/p_i$. To test and decrement use $p_j/(q p_i)$ before $p_k/p_i$ for the zero destination. A jump uses $p_j/p_i$. Split self-transitions with private labels so cancellation cannot remove the source test. Take the first integral product in list order. Exactly the current label is active on encoded inputs. Halt can drop the label, with no applicable fraction thereafter. This is a uniform compiler, including for an interpreter. Outside the encoding the behavior requires a separate argument for any all-start claim.

[P] A concrete program on labels $5,7,11,13$ transfers the first count into the second, then erases the second and drops the label. Its ordered fractions are
$$
 7/10,\quad 11/5,\quad 15/7,\quad 13/33,\quad 1/11,\quad 11/13.
$$
With identity when none applies, the denominator least common multiple 30030 is a working modulus. Starting at $5\cdot2^A3^B$ it reaches 1 in $4A+2B+2$ steps. There are $2A$ transfer steps, one exit, $2(A+B)$ erase steps and a final exit. [C] The row multiplicities in order are $3003,3003,3432,624,1248,1440$, with the remaining rows identity. Their slope product exceeds 1 by exact rational comparison. All four labels at $0\le A,B<15$ and complete transfers at $0\le A,B<10$ pass.

[R] The example program itself terminates on its intended initial configurations. It demonstrates the compiler, not a claim of universality for that six-fraction list. General affine constructions with slopes $2,3/2,1/3$ in `research/theorems/conway-frontier-and-tree-automorphism.md`, §121.2, also lie outside the one-direction exponent restrictions here. Using both primes does not imply the two slope alphabets coincide.

### 7.2 A lower bound on simulation delay

[P] In $F_M$, after $k>0$ steps the composite in §2.1 has $|C|\le D_0 k3^{k-1}$, where $D_0=\max|d|$. A return to $x>0$ therefore requires
$$
 x\le |2^k-3^j|x=|C|\le D_0 k3^{k-1}.
$$
Thus the delay for an exact return grows at least logarithmically in the code. An injective simulation of the program consisting of increment followed by decrement and a jump back, on every initial count, with uniformly bounded positive delay at each instruction is impossible. That program has infinitely many distinct returning configurations. This obstruction is stronger than forbidding one fixed macro word. The same proof works for finite $G_M$ tables with every $c>0$ by bounding the numerator error exponentially using the maximum of the finitely many numerators and denominators. With $c=0$ identity branches, the return argument can fail.

[P] An exact simulation that **does** fit in $F_M$ takes finite labels $s$, a single register $u\ge0$ with residue tests modulo $m$, and updates $u'=(3u+c)/2^e,\ e\ge1$ with nonnegative integral output. Encode $x=2S u+2s+1$ for $S$ labels indexed from zero. Taking $d=2Sc+2^e(2s'+1)-3(2s+1)$ on the corresponding slot modulo $2Sm$ realizes the next label at the next odd visit, covering every odd start. This is the algebra behind §2.3. [R] It does not implement arbitrary counter instructions. [H] Neither the bounded-delay exclusion nor this compiler decides arbitrary simulation with unbounded time overhead, or $\Pi^0_2$-hardness for $F_M$ or $G_M$.

## 8. Transfer and elimination ledger

| Target and quantifiers | Standard parity, finite offsets | Generalized affine tables |
|---|---|---|
| [P] Width on distinct **odd** states of one octave | [P] Through $M=7$ and the path condition in §5.1. [R] The repeated-gap argument fails at eight. [H] Unrestricted asymptotic bound. | [R] Odd translation by four gives linearly many distinct odd states in an octave already at two, or at four with both primes. |
| [R] Quantitative natural density for every component | [R] False by the two bands at eight. Strictly positive mass fails at four even when the density exists. | [R] Includes the same example. |
| [R] Almost-bounded minima in logarithmic density | [R] False at four and at eight under mean-two drift. | [R] False at two on the odd translation progression. Exact spatial Haar does not repair it. |
| [P] $\mathcal B$ exponent strictly below $0.949955$ through a linear clock | [P] §5.3 proves the implication from the stated rational theorem for $4\nmid M$. [R] Linear-size $\mathcal A,\mathcal B$ at four. | [R] Contains the same failure. The score $\lambda k-t$ is specific to the shortcut slopes. |
| [R] $c_{\rm sup}>\delta_0=1-H_2(\theta)$ and finite-time floor saving | [R] Zero exponent at four. [H] A matching full density transfer on all odd-color systems is not proved here. | [R] Positive-density odd translation also gives zero exponent. |
| [P] Polynomial ceilings on simple paths | [P] A map-dependent exponent strictly above one is excluded by §4.1. [H] Uniform $1.08054$ exclusion. | [R] Linear ceiling at two, or four with both primes. |
| [R] $1/7$ circuit and short-period piece lower bounds, superlinear factors and exclusion of automatic parity | [R] All fail for divergent parity at four. [P] Full-label periodicity is impossible on an escaping orbit. With the rational Subspace Theorem, four is minimal for failure of the factor and automaticity conclusions. [H] Separate cycle asymptotics. | [R] Translation gives the same parity failures. |
| [P] Harmonic inverse tree on entire cycles | [P] Signed edge identity with actual weights survives. [R] Strictness and automatic identification with a canonical ternary potential fail, `6.1–6.2. | [P] The retained-edge formula generalizes to actual affine return branches. [R] No uniform canonical ternary operator follows. |

[R] The proposed implication, “same parity means same offsets,” fails on $1,3$ at modulus four. The implication from spatial negative drift to pathwise descent fails even with every offset $1\bmod6$. The implication from top Fourier decay to the lift law fails at 432. The implication from failure of any one proof to falsity of its target is invalid. In particular the logarithmic width and the precise polynomial bound should remain separate questions.

[R] **Control comparison.** The sparse rules in Tests 28b, 28c and 28d edit an orbit-dependent set. The second preserves every original first valuation and the third restricts both ends of an edge. A nonempty periodic edit of an odd residue has positive spatial density, unlike an edit supported on a set of size $O(X^{1/32})$ through $X$. Thus the sparse transfer argument cannot simply be reused. Even global first-valuation agreement does not repair the repeated-word proof, as §5.1 shows. The constant rules $3x-1,3x+5$ retain word separation. The graph argument does not distinguish the signs. For $5x+1$ it uses a different neutral frequency. The carry-free binary polynomial comparison retains parity coding without the positive-integer height argument. None of these comparisons singles out $+1$ as a proof of convergence.

## 9. Reproduction, checks and limitations

[C] Run `bash replay.sh` in the supplied directory. The shell enforces a 240000 KiB virtual-memory ceiling, a 14-second outer timeout and individual 12-second timeouts. It builds with `gcc -O2 -Wall -Wextra -Werror -std=c11 search.c -lm` and a private output name, compares the complete census byte for byte and runs the exact checkers. The report and repository sources are not inputs to the arithmetic checks.

### 9.1 Scope of the finite search

[P] There are $h=M/\gcd(M,2)$ odd slots in the order $1,3,\ldots,2h-1$ reduced modulo $M$. The allowed signed values are the eight odds from $-7$ through 7. Only the first slot needs a restriction, $d\ge-1$. This gives $5\cdot8^{h-1}$ positive-output tables. The positive three-unit subalphabet is $1,5,7$. The exhaustive portion uses all tables for $h\le6$. Larger $h$ receive 8192 deterministic draws each, alternating the two alphabets, with the integer generator and seed in `search.c`. Tables can recur and odd $M$ and $2M$ can describe the same map. Counts are evaluations, not counts of inequivalent maps.

[C] Every $M=2,\ldots,24$ is in `census.tsv`. The first eight fields are modulus, evaluated tables, sum of cycle counts, maximum cycle count, number of positive-unit tables, maximum on that subset, longest period, and count reaching the height cutoff. The two following $h$-tuples are the first maximizing tables overall and among positive units. The cycle count includes exactly the cycles with **all shortcut states in** $[1,512]$. During each walk the first previously marked vertex closes a new cycle only when marked by that walk. A separate checker walks from putative minima for both displayed maximizers at every modulus.

| [C] $M$ | Tables | Max cycles | Unit max | Longest | Cutoff hits |
|---:|---:|---:|---:|---:|---:|
| 4 | 40 | 5 | 4 | 14 | 32 |
| 6 | 320 | 7 | 4 | 16 | 0 |
| 8 | 2560 | 8 | 7 | 73 | 841 |
| 10 | 20480 | 8 | 5 | 31 | 0 |
| 12 | 163840 | 8 | 5 | 46 | 25241 |
| 16 | 8192 | 8 | 8 | 39 | 1076 |
| 18 | 8192 | 7 | 5 | 38 | 0 |
| 24 | 8192 | 8 | 8 | 38 | 870 |

[C] The sweep evaluates 208045 tables exhaustively and 122880 by sampling. The modulus-24 positive example $(1,7,5,7,1,1,5,5,1,5,5,5)$ has the following pairs of minimum and period inside the box,
$$
 (1,2),(5,2),(7,2),(11,5),(19,5),(23,5),(43,13),(83,8).
$$
The separate glide check starts at $1,3,5,7$, stops on return at or below the start, and tests for reaching $2^{60}$ within 256 steps. There are 28407 hits. [P] Before each update $x<2^{60}$, so the signed intermediate $3x+d$ fits 64 bits. The capped cycle walk computes at most $3\cdot512+7$ before halving. [R] No hit is counted as a proof of divergence.

### 9.2 Million-step checks

[P] For modulus $2^b$ and a block of $k$ steps, write $x=2^{k+b-1}u+r$. The lower representative and $x$ follow identical classes through the last input, by induction on the difference. If $r$ yields endpoint $z$ and $w$ odd letters, the exact endpoint is $z+3^w2^{b-1}u$. `run.py` uses $k=16$, verifies a second lift for each encountered row and uses arbitrary-precision integers. No truncation of the growing state is used.

| [C] Offsets and start | Odd steps in $10^6$ | Final bits | Modulo 1000000007 | Modulo 1000000009 |
|---|---:|---:|---:|---:|
| $(1,5,1,1),\ 3$ | 1000000 | 584966 | 497210326 | 673487111 |
| $(1,1,7,5,5,5,5,7),\ 7$ | 763301 | 209808 | 964943018 | 588194784 |

[C] For the second row the graph on colors modulo eight, using the two lifts $r,r+8$ modulo sixteen, is strongly connected. The stationary vector is $(2,2,4,29,1,19,10,5)/72$, so the odd fraction is $55/72$ and $3^{55}>2^{72}$. [R] This is a candidate only. The stationary law of a random input need not describe the integer 7.

### 9.3 Verification boundary

[C] `finite.py` checks the maximizing witnesses, graph lifting, the repeated word, contraction bands, comparison cycles, the carry-free low-bit bijection through ten bits, and the modulus-768 partition. `constructions.py` checks all rows of the two ternary and parity constructions, exact pushforwards, generalized examples and register comparisons. `extra.py` checks the long cycle, sign obstructions, 128 steps of the sparse width control, the exponent census and the constant table with 100 cycles. `moment.py` uses rational powers for the score inequalities. `interfaces.py` checks fresh-bit score congruences, colors, lifts, repeated templates and the density-band scales. The numerical tests include $3x-1$ at 5 and 17, $3x+5$ at 187 and $5x+1$ at 13 and 17.

[R] The finite checker verifies these predicates. Infinite-time conclusions use the displayed inductions, congruence arguments, counting inequalities and, in §5.3 and Appendix A, an explicitly stated outside theorem as antecedent. A successful replay does not mechanically certify those proofs. No claims of a new undecidability threshold, a negative answer to general cycle finiteness or a solution of the original conjecture follow from it.

## Appendix A. Superlinear complexity of the complete label sequence

[P] **Precise implication.** Assume the rational Subspace Theorem for the three places $S=\{\infty,2,3\}$ in every fixed dimension $d\ge2$. For any fixed rational basis of linear forms at each place, nonzero integer vectors for which the product of all local absolute values of the forms is at most $\|\mathbf x\|_\infty^{-\epsilon}$ lie in finitely many proper rational subspaces, for every fixed $\epsilon>0$. This is [Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2). Under this input, for every simple integer orbit of every $F_M$, the number of distinct length-$n$ **full-label** factors in the first $N$ steps, divided by $n$, tends to infinity whenever $n\to\infty,\ N/n\to\infty$. The proof adapts the finite-word method in [Finite descent and superlinear factor complexity in rational Collatz dynamics](https://rstation.ai/problems/collatz/papers/173) and Test 533 to a finite alphabet of actual offsets. The cited finite-descent statement itself concerns the fixed offset.

[P] **Extracting a high segment.** Suppose the ratio is bounded by $A$ on a subsequence. By §2.1 at most $An$ factor starts have state below $2^n$. Keep the prefix through the last possible start. Begin a segment on crossing $2^n$ upwards, and stop it immediately before falling below $2^{n/2}$ or at the end. Repeat. There are boundedly many segments since each launch from below $2^{n/2}$ costs $\gg n$ low states by $T(x)+D_0\le(3/2)(x+D_0)$ for $D_0=\max|d|$. The fixed initial state is eventually below the lower threshold. Outside these segments all starts are low. One segment has length $T_n$ with $T_n/n\to\infty$, initial state $y=2^{n+O(1)}$ and all states at least $2^{n/2}$.

[P] **A bounded list of inverse maps.** In its finite word write $p(k)$ for the factor count. Form the directed graph on $k$-factors with edges the $(k+1)$-factors. At most one vertex lacks an exit. The number of branching vertices is at most $p(k+1)-p(k)+1$, by counting excess outdegree. Summation gives a $k\in[n/2,n)$ with bounded branching, and $p(k)\le An+n-k$ by extending to the right. Mark branches and the terminal factor, a total of $b=O_A(1)$. Read one letter on each edge until the final vertex. Between marks the word is determined by the first edge, since an unmarked loop could never exit to a mark. Thus there is an initial piece and a bounded dictionary of arcs of length $O_A(n)$. Here the outdegree bound is the size of the full alphabet, not necessarily two.

[P] Pass to a subsequence fixing the incidence pattern and the limits of arc lengths divided by $n$. Long arcs have length at least $a n$ for some $a>0$. The maximum short length $l$ is $o(n)$. In any run of short arcs, discard an initial simple path of at most $b$ arcs. The remainder, if any, is periodic with period at most $bl$. In fact the first repeat among $b+1$ successive marks gives equal $k$-words at distance at most $bl$, hence a periodic interval from the earlier occurrence through the later word. Slide the window of marks. The resulting intervals overlap in at least $k-(b+1)l$ letters, eventually more than the sum of the two periods. On such an overlap, testing a full set of residues for each period shows the periodic extensions agree. A last repeat with no further full window still covers the remaining $O(bl)$ letters. The entry phase comes from one of boundedly many simple loops. At the exit a prefix of length at least $k-2bl$ of the periodic continuation is contained in the terminal marked word, so the exit phase is also from a bounded list.

[P] For any piece $W$, its formal inverse is $I_W(z)=g_W+\ell_W z$ with $\ell_W=2^{|W|}3^{-\#\mathrm{odd}(W)}$. The phase point of a period is its unique affine fixed point, with odd denominator and numerator and denominator of bit length $O_d(bl)=o(n)$ by §2.1. No assertion that this rational point follows the residue tests is needed. A periodic piece beginning at time $O_J(n)$ from $y$ has length $O_J(n)$. Its entry state has bit length $O_J(n)$ and is too large to equal the phase point. The repeated-template divisibility bounds the length of complete periods, and a remainder costs at most $bl$.

[P] Discard into $W_*$ the initial path and any short run before the first long arc. Group each long arc with the following short run. For each fixed $J$, eventually at least $J$ groups exist, with the first $J$ and $W_*$ of total length $O_J(n)$, by the preceding bound and induction, since the available length divided by $n$ tends to infinity. Each group has form $UV$, where $U$ has bounded dictionary size and $V$ is the periodic remainder. For its entry and exit phase points $P,Q$ we have $I_V(Q)=P$, taking both zero for empty $V$. Thus
$$
 I_{UV}(z)=R+\ell_{UV}(z-Q),\qquad R=g_U+\ell_U P .
$$
The pairs $R,Q$ belong to a bounded list of rationals of bit length $O(n)$ independent of $J$.

[P] **An identity with one large term.** Let $t_j$ begin group $j$, numbering from zero, $M_j=2^{t_j}3^{-k_{t_j}}$ counting from $y$, and $x_t$ denote local states. Clear all phase denominators by one positive integer $\delta=2^{o(n)}$. Form a fixed-length list $Y$ of elements of $\mathbb Z[1/6]$ containing $Y_0=\delta(y-g_{W_*})$ and all $\delta R,\delta Q$. Iterating the inverse identities yields
$$
 Y_0-\sum_{j<J}M_j\delta R_j+\sum_{j<J}M_{j+1}\delta Q_j
 =\delta M_J x_{t_J}. \tag{A}
$$
On the first $O_J(n)$ steps every inverse prefix slope is at most $2^{n/2+o(n)}$, by telescoping log heights with total error $O_J(n2^{-n/2})$. A prefix-scaled inverse intercept is a sum of these slopes times bounded letters $-d_i/3$. Therefore $Y_0$ has real magnitude $2^{n+o(n)}$, all other individual terms on the left at most $2^{n/2+o(n)}$. Every list entry has numerator and denominator at most $2^{Cn}$ for a fixed $C$ independent of $J$.

[P] **Arithmetic details.** The assumed theorem applies to $S$-integer vectors with primitive integer height on the right. Passing to the primitive vector divides by a scalar whose product of norms over $S$ is at least one, by prime factorization. Extract a diagonal subsequence fixing each group index in the dictionary, each limit of prime exponents of $M_j$ divided by $n$, and the real rates $\alpha_i=\lim \log_2|Y_i|/n$ for nonzero entries. Arrange each entry to be identically zero or always nonzero and discard zero entries. For every monomial in the $M_j$ with integer exponents, stabilize whether it equals each fixed positive $S$-unit. There are countably many such tests.

[P] Quotient these positive unit sequences by eventual constant ratios. The resulting group is torsion free, since a positive rational has at most one positive root of any specified order. Distinct classes are rationally independent on every infinite restriction. To see this, take a shortest relation on an infinite restriction. Two terms contradict stabilization. For at least three terms use all but the last as coordinates. At each place replace a coordinate of greatest absolute value by the relation's partial sum, passing to a common subsequence of choices. These are bases because all coefficients are nonzero. The original product is one. The new product is at most a constant divided by the product of the local maxima, since the partial sum is a fixed multiple of the last unit. For a vector of $S$-units that denominator equals primitive height by prime factorization. Bounded height would give a constant ratio on a subsequence. Otherwise the assumed theorem yields a shorter relation, also impossible.

[P] Hence finite rational sums of representatives, multiplying up to constant factors, form an algebra of eventually evaluable sequences with fraction field $F$. Each nonzero sum has real rate the maximum of its monomial rates. If cancellation lost a fixed positive rate on a subsequence, replace a largest coordinate just at infinity by the sum. The product becomes exponentially small and the primitive height is at most $2^{O(n)}$ for any fixed finite list. The theorem contradicts the independence just proved. The one-term case is immediate. Rates extend to $F$ by subtraction.

[P] Choose a smallest sublist $Z_b=Y_{i_b}$, $1\le b\le r$, spanning the list over $F$, minimizing size also over infinite restrictions. Thus it is independent on all further restrictions. Among bases from the list maximize the rate of the determinant of the chosen columns expressed in a fixed reference basis minus $\sum_b\alpha_{i_b}$. In the representations $Y_i=\sum_b c_{ib}Z_b$, replacing basis entry $b$ by $Y_i$ proves
$$
 \operatorname{rate}(c_{ib})+\alpha_{i_b}\le\alpha_i\quad(c_{ib}\ne0).
$$
Clear the coefficients by a common nonzero algebra element $D$. On multiplying (A) by $D$, write the left side as $\sum B_bZ_b$. In some column $b_*$ the part from $DY_0$ has a monomial of rate $\operatorname{rate}(D)+1-\alpha_{i_{b_*}}$ by the real triangle inequality. Every monomial from all other terms in that column has rate at least $1/2$ lower by the coefficient bound. Thus one greatest monomial survives independently of the cutoff $J$, ordering first by real rate and breaking ties by a translation-invariant order. Such an order comes from a lexicographic order in the rational vector space obtained by allowing division of this torsion-free group by positive integers.

[P] For fixed $J$ choose a free basis $\gamma$ of the finitely generated group of classes used in the $B_b$ together with $M_1$, taking unit representatives. For completeness, a finitely generated subgroup spans a finite-dimensional rational space and after clearing denominators embeds in $\mathbb Z^d$. A subgroup of $\mathbb Z^d$ is free by projecting to its first coordinate, lifting a generator of that image and inducting on the kernel. The rank here is positive by $t_1\ge an$. Write $B_b$ as Laurent polynomials with constant rational coefficients. In a large fixed integer cube $E$, at least half of its shifts $s\in E$ satisfy $s+\operatorname{supp} B_b\subset E$ for every $b$, by deleting a fixed-width boundary. Use coordinates $Z_b\gamma^e$, $e\in E$. At 2, for each such shift replace the coordinate $(b_*,s+e_*)$ of the greatest monomial by the form evaluating to $\gamma^s\sum B_b Z_b$. Their replaced minor is triangular with nonzero diagonal in the chosen order. Keep the other coordinates unchanged.

[P] The initial product is at most $2^{Cnr|E|}$ after enlarging $C$ by an absolute factor for the $S$-integer heights. Each replacement costs a ratio at most $2^{-t_J+C_1 n+O_J(1)}$ by (A), integrality of the state, and the heights of $D,Z_{b_*}$ and the fixed greatest monomial. The constant $C_1$ is independent of $J$ since its new representative differs only by a constant unit. Take $J$ with $Ja>C_1+2Cr+2$, then the cube. The product is exponentially small with primitive height at most $2^{O_{J,E}(n)}$. The assumed theorem forces a rational relation on an infinite restriction. Grouping by $b$ contradicts independence over $F$, since distinct monomials in a column are distinct classes. This proves the implication.

[P] By §5.4 the full-label bound descends to parity when $4\nmid M$. Thus, with the stated classical theorem, the first failure of the parity factor and nonautomaticity conclusions is exactly four. The seven starts of §2.3 give a further consequence. Fix an integer base $k\ge2$. At most three of the nonzero masks can have $k$-automatic parity. Otherwise three independent masks would be automatic, since a binary plane contains only three nonzero masks. Their synchronized output would be automatic by taking the product automaton, with only $O(n)$ joint factors. Each aligned triple of joint outputs gives three independent dot products, hence $u\bmod8$. This determines the full labels of the three shortcuts of any one starting mask. Indeed the first offset depends on $u\bmod8$, the second on the known gap and intermediate tag, and the remaining shortcut is even. Thus each length-$n$ label factor is obtained from a joint factor of length at most $n+4$ and a choice of three starting phases, contradicting the full-label result. The four excluded masks need not be the same across bases.

[R] This appendix proves no quantitative $1/7$ rate for variable labels.
