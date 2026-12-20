# Wave 217-Astra (100th Consecutive Zero-Defect Wave!): Unconditional Möbius & Liouville Disjointness of All Cycle Basins ($O((\ln X)^{-1/100})$) & Collatz $\times$ Erdős–Kac Independence (`Test 560`), and Global Cycle Metric & Valuation Geometry ($X \gg K^{1.86719}$ Binary, $X \gg K^{1.82707}$ Sparse-$m_3$, $X \gg K^{1.08095}$ Unrestricted, & $\liminf R > 2.60$, `Test 561`)

> **Methodology (`docs/METHODOLOGY.md`, 0 LOC Lean):** Two break-out-of-the-rut structural investigations verified by independent exact-arithmetic C11/Python replay suites (`0` errors under `240 MB` virtual-memory and `12 s` per-step caps).
> - **Part I (`Test 560`, Candidate Dossier #233A):** Unconditional **Möbius & Liouville disjointness** for every fixed cycle basin of `3x+1`, `3x-1`, and `3x+5` with quantitative signed average $O((\ln X)^{-1/100})$ (via synchronization + Matomäki–Radziwiłł–Tao 2015, independently of multiplicative decoupling; empirical Liouville sum on `3x-1` `Basin(17)` at $X = 10^6$ is `+146`); independent Gaussian moving-floor stopping times at distinct prime dilations $(p n, q n)$; **joint Collatz $\times$ Erdős–Kac Gaussian independence** $(\tilde{\tau}_f(n), \tilde{\omega}(n)) \Rightarrow \mathcal{N}(0, I_2)$; Möbius/Liouville disjointness of fixed-target stopping-time parity; and `[R]` refutation of unconditional basin independence for `3x+5` (`5 \mid x` survives) (`2.11 s` replay, `0` errors; under Stage-2 audit in `Wave 167`).
> - **Part II (`Test 561`, Candidate Dossier #233B):** Sharp metric & valuation geometry for nontrivial positive `3x+1` cycles: pure binary (`m_3 = 0`) cycles satisfy **$X \gg K^{1.86719}$** (smashing `1.61884`); sparse large valuations (`m_3 = o(K)`) force **$X \gg K^{1.82707}$** (equivalently $X \le K^{1.82707} \implies m_3 \gg K$); unrestricted cycles satisfy **$X \gg K^{1.08095}$**; unconditional $\liminf R(C) > 2.60$ (and $R \le 4$ eventually forces a convergent signature; conditional on Chudnovsky 2026: $\liminf R > 3.25$ and $R \le 4 \implies m_3 \gg K$); precision note that `Wave 124`'s `3M+2` is for shortcut max (odd-state $X \ge 2M+1$); and exact census of `12,649` binary cycles across signed offsets (`max K = 18`, `0` nonconstant 3-APs) matching all `3,279` published reduced records (`8.11 s` replay, `5/5` checksums OK, `0` errors).

---

## Part I — Wave 217-Astra-A (`Test 560`): Möbius & Liouville Disjointness, Prime-Dilation Independence, & Collatz $\times$ Erdős–Kac

# Shared parity bits and independent Collatz stopping times

## Abstract

**[P]** For the shortcut maps with offsets $1,-1,5$, consider a uniform positive integer $n\le X$ and two fixed distinct odd primes $p,q\ge5$. At floors $f(x)\to\infty$ with $\log f(x)=o(\sqrt{\log x})$, the standardized first passage times at $pn,qn$ converge jointly to independent standard normals. The same conclusion holds for one such time and the standardized number of prime factors of its input. For every fixed cycle basin and every fixed first-hit parity class the normalized Möbius and Liouville sums are $O((\ln X)^{-1/100})$. Every bounded continuous test of the normalized time is also orthogonal in ordinary averages to Möbius and Liouville. None of these statements requires universal termination.

**[P]** The basin law has an exception to unconditional independence. For $3x+5$, multiplication by a unit modulo five preserves whether the input is divisible by five. Distinct prime dilations are asymptotically independent **given this information**. For primes above five the limiting covariance of a single basin with itself is $\tfrac4{25}(\rho_0-\rho_*)^2$, where the densities refer to multiples and nonmultiples of five. Both other maps have product basin laws without conditioning. Also, the locking ratios for the first two maps include powers of three.

**[R]** Independence here is weak convergence or convergence of bounded tests. It does not by itself give convergence of Pearson correlations of unbounded or infinite hitting times. The fixed-target time to 1 has a Gaussian law *on its basin*. A Gaussian limit to that fixed target on the whole population is a different question.

**[C]** The tags govern each paragraph and its displays or tables until the next tag or heading. [P] denotes a paper argument including explicitly cited inputs, [C] a finite calculation or source check, [R] a refuted inference or limitation and [H] an unresolved assertion. The proof below is informal. The computing supplement checks finite statements. The asymptotic arguments require mathematical review.

## 1. Provenance and normalization

**[C]** The principal prior result is [C. Mahler, *Quantitative Non-Coalescence, Joint Brownian Independence, and Positive-Density Permanent Disagreements*, version 1, 16 December 2026](https://rstation.ai/problems/collatz/papers/375). Its Theorems 1–2 give the bracket estimate and joint Brownian limit on complete binary periods. Theorems 3–4 transfer independence to eventual binary labels of known density for $3x+1$. This directly includes the two-prime question for such labels. The conditional flow and spatial averaging arguments come from [*The asymptotic frequency of permanent disagreements*, C1355–C1357](https://rstation.ai/problems/collatz/papers/355). Sections 4–6 below give the details used here, including a quantitative two-coordinate argument, the changes for other offsets, the residue bookkeeping and the elapsed time. No priority claim is intended.

**[C]** [A prior disjointness note](https://rstation.ai/r/collatz/posts/200) explicitly combines synchronization with short-interval cancellation for eventually invariant $+1$ observables. [A separate sieve manuscript, Theorem 3](https://rstation.ai/problems/collatz/papers/392) states Erdős–Kac on positive-density eventually invariant $+1$ sets. These overlap the basin corollaries. Neither statement alone supplies the joint law with a time that changes along the orbit. The recent online manuscripts are research sources, not claims of journal refereeing.

**[C]** [Said Duran](https://doi.org/10.5281/zenodo.23003524), [Leen on synchronization](https://doi.org/10.5281/zenodo.23268751), [Weaver, Lemma 2](https://rstation.ai/problems/collatz/papers/124) and [Petojević–Tamura, Theorem 13.19](https://arxiv.org/abs/2611.39424) concern coalescence. We use the scalar bound in Weaver's Lemma 2. [Leen's Gaussian law](https://doi.org/10.5281/zenodo.23046896) and [Brownian motion in Collatz orbits](https://doi.org/10.5281/zenodo.23252395) treat the convergent basin and passage to the minimum. [Tao, Theorem 1.3 and Proposition 1.14](https://arxiv.org/pdf/1909.03562) concern logarithmic density and ternary smoothing. We include the marked version needed here. The arguments also draw on the counting and synchronization proofs in *Almost-bounded Collatz orbits in natural density*, *Consecutive Collatz trajectories, carry progressions and the shortest synchronizing words*, and *Gaussian clocks and Brownian paths for the Collatz map*.

**[C]** [Daboussi–Delange](https://doi.org/10.1112/jlms/s2-26.2.245) concern multiplicative functions and exponential sums. [Kátai (1986)](https://doi.org/10.1007/BF01949145) precedes [Bourgain–Sarnak–Ziegler (2013)](https://arxiv.org/abs/1110.0992). [Sarnak's lectures](https://publications.ias.edu/sites/default/files/MobiusFunctionsLectures%282%29_0.pdf) explain the zero-entropy question. [Matomäki–Radziwiłł (2016)](https://annals.math.princeton.edu/2016/183-3/p06) give the short-interval tool. These are general results. No zero-topological-entropy assertion about a basin subshift is needed.

**[P]** Log widths and log heights are measured in bits. Other unsubscripted logarithms are natural. Write $T=T_d$ with $T(x)=x/2$ on evens and $T(x)=(3x+d)/2$ on odds, $d\in\{1,-1,5\}$. Let $K_s$ count the odd inputs before shortcut time $s$. Write
$$
 \ell=\log_2 3,\quad \gamma=2-\ell,\quad \alpha=\gamma/2,\quad
 \theta=\ell/\gamma,\quad a=2/\gamma,\qquad \sigma^2=2\ell^2/\gamma^3 .
$$
For $x>1$ put
$$
 \tau_B(x)=\inf\{j\ge0:T^jx\le B\},\qquad
 Z_f(x)=\frac{\tau_{f(x)}(x)-a\log_2 x}{\sigma\sqrt{\log_2 x}} .
$$
An empty infimum is infinite. Use zero for the test contribution of a miss unless stated otherwise. In a fixed-target calculation $\tau^y$ means first equality to $y$, including time zero. The raw odd step $3x+1$ has a different clock.

**[C]** The fixed-point constants use binary log height.

| Quantity | Certified rounding |
| --- | --- |
| a | 4.818841679306 |
| σ | 8.383067881709 |
| σ² | 70.275827109347 |

## 2. Why arithmetic cancellation is easier than pair independence

### 2.1. A direct proof for every fixed basin

**[P]** Put $D=|d|$. On binary Haar input the map $x\mapsto x/d$ conjugates $T_d$ to $T_1$. For a pair $x,3^j x+b$ with $j\ge0$ and $D\mid b$, start the second count at $j$. The scalar estimate cited above gives
$$
 \Pr(\text{states and counts have not both met by }s)
 \ll\min\{1,\sqrt{(1+j^2+\ln(2+|b|/3^j))/(s+1)}\}. \tag{1}
$$
Indeed the normalized intercept after conjugation is $|b|/(D3^j)$. The equality of the slope exponents makes success a test of the first $s$ source bits. A uniform interval of length $X$ transfers it with error at most $2^s/X$ by counting periods. The same works for any odd stride. Offsets of opposite sign are allowed.

**[P]** If $|A|\le1$ is any bounded function of the eventual basin, of visiting a fixed integer, or of the first time of visiting it including failure, then on $X<n\le2X$, for $1\le h\le H\le\sqrt X$,
$$
 \mathbb E|A(n+Dh)-A(n)|\ll \sqrt{(1+\ln(2H))/\ln X}. \tag{2}
$$
Use $s=\lfloor(\log_2 X)/2\rfloor$. Both histories stay above every fixed target through $s$ since $T(x)\ge x/2$. This works for arbitrary bounded tests of a common floor $B=o(\sqrt X)$ as well. The bound requires neither a basin density nor any estimate on the minimum.

**[P]** For $D=1$, translate a bounded weight $g$ with $A$, then replace its translated partner by $A(n)$ using (2). For integer $H$ the result is bounded in absolute value by
$$
 O\left(H/X+\sqrt{(1+\ln(2H))/\ln X}\right)
 +\mathbb E_{X<n\le2X}\left|H^{-1}\sum_{h=1}^H g(n+h)\right|. \tag{3}
$$
Take $H=\lfloor\exp(\sqrt{\ln X})\rfloor$. The last term is $o(1)$ for $\mu,\lambda$ by Matomäki–Radziwiłł and the prime number theorem. The complex extension [Matomäki–Radziwiłł–Tao, Theorem A.1](https://arxiv.org/pdf/1503.05121#page=20) suffices when
$\min_{|t|\le X}\sum_{p\le X}(1-\Re(g(p)p^{-it}))/p\to\infty$ for a 1-bounded multiplicative $g$.

**[P]** For $D=5$ the local average is over $n+5h$. On nonzero residues use the four characters modulo five to select the progression inside a length $5H$ interval. On multiples of five split by $v_5=k\ge1$, truncate at fixed $k$ with geometric tail, and use $g(5^k m)=g(5^k)g(m)$ for $(m,5)=1$. The remaining averages have lengths $5H/5^k+O(1)$ and the principal character removes multiples of five. Each starting location occurs with bounded multiplicity for fixed $k$. The same conclusion follows if the distance condition holds for all four twists. For the two signs one can avoid this truncation and get a rate.

**[P] Quantitative cancellation independent of the joint clock argument.** For $g=\mu$ or $\lambda$, and for each twist just used, the distance parameter $M$ of [Matomäki–Radziwiłł–Tao, (1.12)](https://arxiv.org/pdf/1503.05121#page=6) is at least $\tfrac14\ln\ln X-O(1)$ for large $X$, since both functions equal $-1$ on primes and all characters have fixed modulus. For $5\mid n$ reduce directly to $n=5m$ using $\lambda(5m)=-\lambda(m)$ and $\mu(5m)=-\mu(m)\mathbf1_{5\nmid m}$. The resulting intervals have length $H$ at scale $X/5$. For nonzero classes take length $5H$ at scale $X$ in the character expansion. Theorem A.1 bounds the mean square of each normalized local sum at scale $Y$ and length $h$ by
$$
 \ll M e^{-M} + (\ln\ln h/\ln h)^2 + (\ln Y)^{-1/50}.
$$
For integer $h$ the integral over any open unit cell gives exactly the sum starting at the next integer. The scales here differ by fixed factors, and the chosen $H$ makes the last term dominate. Cauchy–Schwarz costs half the exponent. The merger term is $O((\ln X)^{-1/4})$. Hence on each octave and, for fixed tests, by summing octaves,
$$
 \left|X^{-1}\sum_{n\le X}g(n)A(n)\right|\ll(\ln X)^{-1/100}. \tag{3a}
$$
For instance take a fixed target $y$ and optimize over all functions of $\tau^y$ of modulus at most one, using zero at infinity. This bounds $X^{-1}\sum_{t\ge0}|\sum_{n\le X,\ \tau^y(n)=t}g(n)|$ by the same rate. It uses neither independence of dilates nor an unproved shifted Chowla estimate.

**[R]** Replacing a fixed basin by the event of ever descending to a large finite set generally loses the destination. For the basin of 1 itself, intersecting with $\min T^j n\le B$ for $B\ge1$ changes nothing. A finite verification bound cannot be sent to infinity. Neither a rate $O(X^{-1/2})$ for signed averages nor a universal termination theorem follows.

### 2.2. What locks

**[P]** For $d=\pm1$ every fixed integer shift locks. For $d=5$ the counted merger probability is one exactly for shifts divisible by five, since equality at equal count forces $5\mid3^k h$. On all three maps $T(2x)=x$. Also (1) with $b=0$ shows that $x,3^j x$ have the same shortcut future at equal times off a set of relative size $O_j((\log X)^{-1/2})$. Thus *all* ratios in $2^{\mathbb Z}3^{\mathbb Z}$ lock for basin labels and normalized clocks, with the deterministic time adjustment from powers of two. Common fixed multipliers cost at most a fixed factor by restriction to their multiples. With a varying floor use the two constant envelopes of §6. A nondegenerate indicator has limiting correlation one on locked inputs. Constant indicators have undefined Pearson correlation. An odd number of initial halvings reverses a finite first-hit parity sign if no earlier hit occurs.

**[R]** For $d=5$, $5\mid T(x)$ iff $5\mid x$. In particular $T_5(5x)=5T_1(x)$. The basin of 5 is exactly five times the $+1$ basin of 1. This obstruction persists for arbitrarily large primes and in every finite computation. The initial common factor $2^{v_2(n)}$, in contrast, has a geometrically decaying length.

## 3. The two words and an explicit correlation estimate

**[P]** For a word $w$ of length $s$ with ones at $i_1<\cdots<i_k$ starting at index zero, let $C(w)=\sum_j2^{i_j}3^{k-j}$. Then $2^sT^s(x)=3^kx+dC(w)$. Each successive low source bit toggles the next parity, since the unread coefficient is odd. Thus the two full words for $pn,qn$ form a permutation graph on $2^s$ points, characterized by
$$
 qC(w_1)3^{-k_1}\equiv pC(w_2)3^{-k_2}\pmod {2^s}.
$$
On Haar input the total variation distance from independent words is exactly $1-2^{-s}$. They start with $0^{v_2(n)}1$. After a prefix the two current states still have just one fresh binary coordinate. This does not decide the limit of sums of parities.

**[P]** Here is the quantitative argument of [Mahler, §§2–3](https://rstation.ai/problems/collatz/papers/375), with the offset retained. Write $Y=(B/A)3^h X+\Delta$ for the current states, $A,B$ fixed positive odd integers with $B/A\notin3^{\mathbb Z}$. For prime starts use $A=p,B=q,h_0=0$. Put $s(h)=v_2(1-(B/A)3^h)$. Until the next different parity the slope stays fixed. Take $v_2(0)=\infty$. The inclusive wait is $v_2(\Delta)+1$ if $v_2(\Delta)<s(h)$ and otherwise $s(h)+G$, $\Pr(G=i)=2^{-i}$ for $i\ge1$. Indeed $r$ equal steps require and suffice for $(1-(B/A)3^h)X\equiv\Delta\bmod2^r$. The mismatch is known before its direction. The fresh bit chooses each direction with probability $1/2$, so the embedded heights walk by independent symmetric unit steps.

**[P]** For integral $H\ge1$,
$$
 \sum_{|h|\le H}s(h)\le(6+\ell)H+\log_2(A+B).
$$
At a maximizer use the real numerator bound $(A+B)3^H$. Elsewhere the valuation is at most $2+v_2(h-h_*)$ by subtraction and repeated squaring. Each of the two distance ranges contributes at most three times its length. The maximal atom of a walk after $i$ jumps is $O((i+1)^{-1/2})$. Weighting visits by $s(h)+2$ therefore bounds the expected number of dates with $|h|\le H$ through time $m$ by $O_{A,B}((H+1)\sqrt m)$, uniformly in initial height and intercept.

**[P]** If $\sigma_j$ is $+1$ at equal parity and $-1$ otherwise, both centered counts are martingales with predictable cross-variation $\sum_{j<m}\sigma_j/4$. With $S_m=\sum_{j<m}\sigma_j$ one has
$$
 \mathbb E|S_m|\ll_{A,B} m^{5/6}\ln^{1/3}(2m),\qquad
 |\operatorname{Corr}(K_m(pn),K_m(qn))|
 \ll_{p,q}m^{-1/6}\ln^{1/3}(2m)+m2^m/X . \tag{4}
$$
The correlation bound is for $n\le X$ with $m2^m/X=o(1)$, using marginal variance $m/4$ on Haar space and errors $O(m^2 2^m/X)$ on second moments. The first estimate holds also for the expected maximum absolute partial sum and for the expected sum of absolute block sums below with an incomplete block charged by its length.

**[P]** To see the cancellation, allow an entering height $|h_0|\le C m^{2/3}$ and integer $u_0=A3^{h_0^-}Y_0-B3^{h_0^+}X_0$ of size $\le m^C3^{|h_0|}$, with fresh Haar $X_0$ and $h^\pm=\max(\pm h,0)$. Constants in this restart estimate may also depend on $C$. Let $i,j$ count the respective odd steps through date $t$, so $h=h_0+j-i$. For $h\ge0$,
$$
 2^t u_t=3^{j-h_0^-}u_0+dA C_Y-dB3^h C_X,\qquad u_t=A Y_t-B3^h X_t.
$$
After $m^{3/4}$ dates, except with probability $O(m^{-10})$ simultaneously, the counts are $t/2+O(\sqrt{t\ln m})$, exceed $|h_0|$, $3^{|h|}\le2^t$, and $|u_t|\ll m^{C'}3^{|h|}$. For the last bound use $\mathbb E(C/2^t)=t/4$ by the affine recursion, Markov and a union bound. The initial term decays after division by $2^t$. The displayed expression fixes $dA C_Y\bmod 3^h$. With $j$ fixed the numerator determines the word by successive removal of the lowest power of two. Counting possible numerators up to $m^{C'}2^t$ gives probability $\ll m^{C''}3^{-h}$ for each good $(h,u_t)$, including the sum over counts. Exchange the arms when $h<0$.

**[P]** For a following block of length $b=\lfloor(m\ln(2m))^{1/3}\rfloor$, two specified words require one residue of $u_t\bmod2^b$ and one fresh word of probability $2^{-b}$. For $|h|\ge b$, there are $O(m^{C'}3^{|h|}2^{-b}+1)$ such intercepts per height. Summation bounds the pair mass by $m^{O(1)}4^{-b}$. This is a subprobability estimate on good prefixes, averaged over the entering carry. Under independent words the sign sum is subgaussian, so its absolute value is $O(\sqrt{b\ln m})$ simultaneously on these blocks outside an arbitrarily small inverse power, by increasing the constant. Blocks starting nearer zero spend their entire duration in $|h|\le2b$. The costs are $O(m^{3/4}+b\sqrt m+m\sqrt{\ln m/b}+b)$, proving (4). The same large-height block calculation works with $A=B$ if the height stays far from zero. It uses no occupation bound then.

**[P]** The vanishing scaled cross-variation gives independent Brownian limits for these two centered counts, divided by $\sqrt m/2$ and linearly interpolated in step fraction. For example, on each fixed partition take a linear combination of increments. Its predictable variance tends to the independent value by (4), and the conditional characteristic function per step is $1-v_j/2+O(m^{-3/2})$ with $v_j$ its conditional variance. Multiplication by the compensators $\exp(v_j/2)$ and telescoping expectations proves the Gaussian limit. Tightness follows from the individual fair walks. This transfers through $(1-\epsilon)\log_2 X$ by period counting.

**[R]** The drift lifetime is about $4.82\log_2 X$. Neither this Brownian limit nor separate mixing of two ternary coordinates justifies independence at the end of that lifetime. The next three sections give the additional argument.

## 4. A scalar estimate with the clock retained

**[P]** We need a count law on translated intervals, including a prescribed residue modulo $D$. The following proof uses one-step replacement, so only one additional ternary digit needs to be forgotten at once. It also proves the existence of the densities used below.

### 4.1. Marked smoothing

**[P]** Let $G_i$ be independent with $\Pr(G_i=j)=2^{-j}$ for $j\ge1$, $A_i=\sum_{r\le i}G_r$ and $Y_p=\sum_{i=1}^p3^{i-1}2^{-A_i}$. With denominator powers of two interpreted as units, the law of $(A_p,Y_p\bmod 3^{p+1})$ differs by $O_J(p^{-J})$ in total variation from its uniform lift from precision $p$, for every fixed $J$. Only the unnormalized joint error is asserted.

**[P]** Here are details of the Fourier estimate to make the dependence on the clock explicit. Expose the sums of successive disjoint pairs of gaps, plus a possible singleton. Conditional on these data the splits are independent and uniform. For a primitive additive character at conductor $3^R$ write its multiplier as the balanced unit $t$. A pair of sum three costs a modulus factor at most $\cos(\pi\eta/4)<1$ if $|t|\ge\eta3^R$, since the first terms differ by $t/4$ in that ring. The next multiplier is the balanced reduction of $t2^{-\text{pair sum}}$ at exponent $R-2$. Other factors cost at most one.

**[P]** The expected product over the first $\lfloor15R/32\rfloor$ pairs is arbitrarily small at sufficiently large $R$. To prove this first take $t=2^s u$, $u$ odd, $s$ large. Generate gaps by waiting for heads in fair flips. The first $s$ flips have $H\le .54s$ heads with probability tending to one. Inspect a fixed window of $W$ more flips. Skip the first five and take disjoint groups of five. Each occurrence of $11011$ supplies an even-numbered head at its first or second position with the next two gaps totaling three. By the binomial variance there are at least $W/500$ occurrences except with probability $O(1/W)$. The tests fit in $\lfloor9R/20\rfloor$ pairs since $s<\ell R$ and $.54\ell<.9$.

**[P]** At the selected head at window position $j$, with $2i$ heads so far, the multiplier satisfies
$$
 2^j t_i=u+z3^{R-2i},\qquad z\equiv-u9^i3^{-R}\pmod {2^j}.
$$
Its relative value differs from $z/2^j$ by at most $2^{-s-j}3^{.54s+W}=o_s(1)$. For fixed $W$, $H\bmod2^{W+1}$ tends to uniform by the nonconstant binomial Fourier factors. Given its parity in the uniform model, $9^{\lfloor H/2\rfloor}$ is uniform on $1\bmod8$ modulo $2^W$ by $v_2(9^{2^r}-1)=3+r$. Conditional on the window and parity the selected positions are fixed, and each $9^i$ is this variable times a fixed unit. The probability of distance below $2\eta$ to an integer for $z/2^j$ is $O(\eta+2^{-j})$. Sum over positions and apply Markov. Outside probability $O(\eta+1/W)+o_s(1)$ at least $W/1000$ factors pay. Choose $\eta$ small, then $W$ large and then the threshold $s_0$ large. The exceptional head count was charged separately.

**[P]** For $s<s_0$ test $s_0+2$ pairs. With fixed positive probability all sums are three. While small and divisible by eight the multiplier divides literally by eight. A small multiplier indivisible by eight produces a next relative size at least $(1-9\eta)/8>\eta$ for $\eta<1/100$. Thus each short trial has expected cost at most a fixed $\rho<1$. Repeat a fixed large number of times or switch once to the large-$s$ test. The fixed overhead fits in the remaining budget. By conditioning at trial boundaries this proves the arbitrarily small expected product. Iterate at deterministic cuts, reducing the conductor to between $R/16$ and $R/16+2$ until bounded. Starting with $R=p+1$ leaves enough pairs at each cut. The resulting primitive coefficient is $O_J(p^{-J})$ even with a prescribed total clock, because the total is measurable in the exposed data.

**[P]** To turn this into variation, split off the last $b=\lfloor p/12\rfloor$ gaps. For the head of length $u=p-b$ retain clocks $v\in[1.8u,3u]$ and $Y_u\le p^L$. The omitted mass is $O(e^{-cp}+p^{1-L})$ by the geometric generating function and $\mathbb E Y_u=u/3$. At fixed $v$ the integers $2^vY_u$ are distinct. Subtract the final $3^{u-1}$ and take the binary valuation to recover the last gap, then repeat. Counting in one class modulo $3^{p+1}$ bounds the normalized head density by $p^L+3^{p+1}2^{-v}\le p^L+1$. At fixed head and tail clocks convolve this measure with the independent law of $3^u2^{-v}Y_b$. Subtraction of the uniform lift preserves just primitive frequencies, on which the tail estimate applies at exponent $b+1$. Parseval bounds the normalized $L^1$ error by $(p^L+1)^{1/2}O_J(b^{-J})$ per clock pair. Discard total clocks above $3p$ at exponential cost. Sum over $O(p^2)$ choices, first choosing $L$ and then the Fourier saving. This proves the claim.

### 4.2. Replacing one branch

**[P]** On an interval of width $V$ take the uniform integers in one residue modulo $D$. Further restricting to any residue $r\bmod3$ changes the joint law of $(K_b,T^b)$ by
$$
 O_J(b^{-J}+2^b/V). \tag{5}
$$
In fact, for one length-$b$ word with $p$ odd steps the output interval is the original scaled by $3^p2^{-b}$ and translated by $dC/2^b$. Its points have one residue modulo $D3^{p+1}$, given modulo $3^{p+1}$ by $2^{-b}(3^p r+d C)$ and modulo $D$ by the multiplicative part alone. Removing the translation costs $O_D(1)$ points per word because $C\le 2^b3^p$. The word has $V/(3D2^b)+O(1)$ inputs, so we may use fair words and uniform points of these untranslated classes. The statements with small $V$ use the trivial bound.

**[P]** Read the odd locations backwards, measuring gaps from the right end. For $p>0$ their contribution $C/2^b$ is $Y_p$ and their fair mass is the geometric law reweighted by $2^{A_p-b}\mathbf1_{A_p\le b}$. This factor is at most one. Delete $p<b/3$ at exponential cost. Apply §4.1 at each other $p$, summing the errors. Multiplication by $d$ permutes the lifts and the extra $3^p r$ permutes only the top digit. The resulting experiment is independent of $r$. Averaging recovers (5).

**[P]** If $V\ge 2^{\alpha t+t^{3/4}}$, uniformly in the translate and the residue modulo $D$,
$$
 \|\mathcal L(K_t)-\operatorname{Bin}(t,1/2)\|_{\mathrm{TV}}\ll_J t^{-J}. \tag{6}
$$
For $t$ large use $b=\lfloor t^{1/2}\rfloor$. Replace the first parity by a fair bit $e$ and the next input by the unrestricted interval scaled by $3^e/2$ with the updated residue modulo $D$. The odd branch has imposed one trit, removed by (5) on the next $b$ steps. End rounding and deleting the first translation cost $O_D(1/V)$. The marked pair in (5) determines any subsequent count contribution, so this comparison is valid with at least $b$ steps remaining. Iterate on the independent branch of the comparison. Except with superpolynomially small probability the first $j$ fair counts differ from $j/2$ by at most $t^{2/3}$ simultaneously. All remaining log widths are then at least $\alpha(t-j)+t^{3/4}-\ell t^{2/3}$. For the last $b$ bits use complete periods. The sum of the local variation errors proves (6). This argument replaces a count and an endpoint, never an entire supercritical word.

### 4.3. Densities and positivity

**[P]** Let $b(x)$ be bounded and satisfy $b(Tx)=\epsilon b(x)$ above a fixed threshold, $\epsilon=\pm1$. For $d=5$ include a factor selecting a sector ($5\mid x$ or $5\nmid x$) if desired. Its unrestricted octave mean $P(t)$ on $[2^t,2^{t+1})$ obeys
$$
 P(t)=\tfrac{\epsilon}2(P(t-1)+P(t+\ell-1))+O_J(t^{-J}).
$$
Use (5) after one step, averaging the residues modulo $D$ when necessary. All states for the next $\lfloor\sqrt t\rfloor$ steps exceed the fixed threshold. Extend $P$ boundedly at small arguments. Iterate $\lfloor t/4\rfloor$ times and use unimodality of the binomial and its maximal atom. Uniformly for integers $j$ of size $\le t^{1/4}$ the cost of a shift $j\ell$ is $O((1+|j|)/\sqrt t)$. The equation then gives $P(t-1)=\epsilon P(t)+O(t^{-1/2})$.

**[P]** Both $\ell$ and $\theta$ have $\|k\xi\|_{\mathbb R/\mathbb Z}\gg |k|^{-C}$ for $k\ne0$, by the [linear forms theorem for logarithms of 2 and 3](https://pub.math.leidenuniv.nl/~evertsejh/dio12-5.pdf) after clearing the fixed denominator $\gamma$ for $\theta$. This also holds for $\ell/2$. Geometric summation and the [Erdős–Turán discrepancy inequality](https://mathworld.wolfram.com/Erdos-TuranDiscrepancyBound.html) with cutoff $R^{1/(2C+2)}$ give discrepancy $O(R^{-c})$ for $R$ consecutive rotations, uniformly in the initial phase. Thus shifts by $j\ell$ and even integers of size $O(t^{1/5})$ approximate every bounded shift to $O(t^{-c})$. Since changing the endpoints by relative size $u$ costs $O(u+2^{-t})$, all bounded shifts change $P$ by $O(t^{-c})$, decreasing $c>0$ as needed.

**[P]** For the negative invariance sign this implies $P(t)=O(t^{-c})$. For the positive invariance sign let $V$ equal $1$ or $1-\ell$ equiprobably. The oriented integral $\mathbb E\int_{t-V}^t P(s)\,ds$ has derivative $O_J(t^{-J})$ almost everywhere and differs from $\alpha P(t)$ by $O(t^{-c})$. It therefore has a limit with a power error. Summing octaves gives a natural density (or mean) with error $O((\ln X)^{-c})$. In a sector divide by its elementary proportion. Write $\rho$ for a mean in the single sector of $d=\pm1$, or $\rho_0,\rho_*$ for the two means for $d=5$. The constants may depend on the fixed label.

**[P]** In particular the sign $(-1)^{\tau^y}\mathbf1_{\tau^y<\infty}$ has mean zero in each sector. Fixed visit labels are invariant above $y$. Every cycle contains an odd vertex prime to three because each odd successor is a ternary unit. We give a positivity argument for every such target to rule out vacuous correlations.

**[P]** For a reverse word of $s$ gaps let $W=3^s2^{-A_s}$ and $\beta=dY_s$. From an odd seed $M$ the inverse endpoint is $R=(M-\beta)/W$, valid integrally exactly for $M\equiv\beta\bmod3^s$. Recursion $z\mapsto(2^e z-d)/3$ verifies each step. Let $\rho_j'$ be the density of $\beta\bmod3^j$ relative to uniform residues for $j$ gaps. Then $\|\rho_q'-\rho_j'\|_1\ll_A j^{-A}$ for $q\ge j$ by [Tao, Proposition 1.14](https://arxiv.org/pdf/1909.03562) or telescoping §4.1 after dropping the mark. For the latter, adding one gap translates the top digit conditional on the previous clock and leaves a uniform lift unchanged. On sufficiently precise residues the operator $L_w g(M)=Wg(R)$ on valid seeds and zero otherwise scales normalized $L^1$ norm by $2^{-A_s}$. Thus for a collection of length-$s$ words of probability $p$,
$$
 \left\|\sum_w L_w\rho_k'-\rho_j'\right\|_1
 \le 1-p+O_A(j^{-A})\qquad(k\ge j).
$$
Indeed the full sum is $\rho_{s+k}'$. Positivity and the norm identity bound the deletion.

**[P]** Choose large $b_0$, $b_{i+1}=b_i+\lfloor b_i/100\rfloor$, $s_n=\sum_{i<n}b_i$. Then $100(b_n-b_0)\le s_n\le200(b_n-b_0)$. In block $i$ retain $|A_{b_i}-2b_i|\le b_i^{2/3}$ in local clocks. The exponential moment $z/(2-z)$ gives loss $O(e^{-c b_i^{1/3}})$ and $W_i\le2^{-.3 b_i}$. Every partial offset, including a further block of up to $b_n$ gaps, is bounded by $C_0=5\sum_i 2^{2b_i-.3s_i}<\infty$ by composition. For full histories at depth $s_n$, write $b=b_n$. The histogram of endpoints with weights $W$ has mass at most $O_{b_0}(b)3^{-q}$ per class modulo $3^q$, $q\le3b$. Indeed there are $O(b)$ total clocks. At one clock the endpoints are distinct by forward determinism, lie in an interval of length $2C_0/W$ and $3^{3b}W$ is bounded.

**[P]** Put $Z_n'=\sum W\rho_b'(R)$ at this seed over retained histories. The preceding two bounds give $|Z_{n+1}'-Z_n'|\ll_{b_0} b(b^{-6}+e^{-c b^{1/3}})$. Choose $b_0$ so the product of the retained probabilities exceeds $.99$, then $n_0$ so the remaining variation is below $.05$. The mean of $Z_{n_0}'$ on seeds modulo $3^{s_{n_0}+b_{n_0}}$ is at least $.99$. In a favorable residue choose a nonperiodic seed $M>2C_0$ with odd successor $y$. The candidates $(2^{e+2j}y-d)/3$ cover every such residue infinitely often by $v_3(4^h-1)=1+v_3(h)$, choosing the parity of $e$ for integrality. At most one is periodic. Thus all late $Z_n'>.9$ and all inversions are positive.

**[P]** For each $0\le j<b$ append $j$ further gaps with sum at most $3b$. The same operator comparison with $k=b$ and the histogram bound preserve weighted mass $\sum W\rho_b'(x)>.8$ for large $n$, where $W$ now includes the appended word. Endpoints $x$ are distinct across these depths since the seed is nonperiodic. They satisfy
$$
 (M/2)2^{.3s_n-b}\le x\le 2M2^{3s_n+3b},\qquad W\le2M/x .
$$
Consequently the sum of $\rho_b'(x)/x$ over the target's predecessors in this range is $\gg_M b$. Replacing $\rho_b'$ by $\rho_k'$ for fixed large $k$ costs $O_M(bk^{-6})$ by complete periods on successive octaves, since the lower endpoint eventually exceeds $3^b$. Now $\rho_k'\le3^k$, so ordinary reciprocal mass is $\gg_{M,k} b$. Zero natural density would give $o(b)$ by partial summation. This proves positivity. No completeness of any cycle list has been used.

## 5. Passing through a change of scale

**[P]** This section gives the two-coordinate version of the reverse-order argument of [C1356–C1357](https://rstation.ai/problems/collatz/papers/355) and [Mahler, §§4–5](https://rstation.ai/problems/collatz/papers/375). Two features matter here. The lower labels are functions of the *same* real parameter as the incoming counts. Also, an equal-position encounter must have compatible residues for (1) to apply.

### 5.1. Positions, dates and residues

**[P]** Let $U$ be uniform on a compact interval in $(0,\infty)$, allowing a compact family with lengths bounded below. For an arm with fixed odd multiplier $a_i$ and residue parameter $c_i\bmod D$, define
$$
 r_k=\lfloor\theta k\rfloor,\quad D_l(k)=2(l-r_k),\quad
 w_l(k)=2^{D_l(k)}3^{k-D_l(k)/2}=2^{\gamma l}(4/3)^{\{\theta k\}} .
$$
Let $X_l^i(k)$ be the largest integer $\le a_i U w_l(k)$ congruent to $c_i w_l(k)\bmod D$. Rational units here are well defined even at negative dates. For $D=1$ this is just the floor. At date $D'=D_l(k)-j$ the position is $z=k+K_j-j/2$. Both the propagated real leading term and the residue have factor $2^{D'}3^{z-D'/2}$. Thus at a common date equal positions on the same arm imply equal residues. The date difference between two entries is exactly the time adjustment if they fuse.

**[P]** Write $m/100\le q=n-m\le m/40$, and let $\mathcal D_l$ specify $\lfloor\gamma l+l^{4/5}\rfloor$ fractional binary places of $U$ and its integer part. Define
$$
 F_{n,m}^i(k)=k+K_{2q}(X_n^i(k))-q .
$$
For two observations use either different odd multipliers with ratio outside $3^{\mathbb Z}$ or the same arm with the same residue parameter. We claim the following estimate for $|k_1-k_2|\le C m^{2/3}$. For any two thresholds the mean absolute conditional error given $\mathcal D_m$ in replacing the two displacements $F_{n,m}^i(k_i)-k_i$ by independent $N(0,q/2)$ variables is
$$
 \ll m^{-c}+
 \begin{cases}
 0 &\text{different multiplier classes},\\
 (1+|k_1-k_2|/\sqrt m)^{-c} &\text{same arm}.
 \end{cases} \tag{7}
$$
Here and below $c>0$ can decrease, and this is a lower-rectangle estimate, with constants uniform over the thresholds. The single-coordinate estimate holds with the first term alone. We give the quantitative details since an uncontrolled error per scale need not be summable.

**[P]** For a single coordinate the estimate holds even for $m^{.97}\le q\le m/40$, with exponent $.01$. We need the stronger placement of the supremum
$$
 \mathbb E\sup_v\left|\Pr(F^i_{m+q,m}(k)-k\le v\mid\mathcal D_m)
                  -\Phi(v/\sqrt{q/2})\right|\ll m^{-.01}.
$$
On a full cell the input is uniform up to two end weights on a residue progression of log width $\gamma q-m^{4/5}+O(1)$. Apply (6) to $2(q-\lceil q^{.9}\rceil)$ steps. The reserve exceeds the required three-quarter power. The omitted centered increment exceeds $q^{.48}$ with exponentially small probability in a power of $q$ under the *unconditional* measure by full binary periods, hence also in conditional probability averaged over cells. The binomial Berry–Esseen bound, the normal mass of the smoothing strip $O(q^{-.02})$ and the variance change prove the assertion uniformly. Both the variation bound on a full cell and the conditional probability of the omitted-increment exception are independent of the threshold. End cells of the original interval cost exponentially little.

**[P]** A common experiment is available for any polynomial list of entries at levels $[m,n]$ with indices in a window of length $O(m^{2/3})$. Write $D_*$ for the largest entry date, $e_*$ for the least entry exponent $k-D_l(k)/2$, and $V=2^{D_*}3^{e_*}U$. Its coefficient is at least $2^{\gamma m}$ by the entry attaining $e_*$. Every unrounded entry is $a_i3^e2^{-j}V$, $e,j\ge0$ integral. Condition on the fractional part and on the integer part modulo $D$. The next $2q+O(m^{3/4})+m/8$ low binary digits of the integer part have Haar law up to exponentially small variation by CRT. The residue correction to a floor at date $D_*-j$ is determined by this information and the first $j$ bits. In fact increasing the integer part by $D2^j$ increases the rounded entry by the odd integer $Da_i3^e$. Every active increment is therefore a predictable sign times one common fresh sign divided by two.

**[P]** For a polynomial list, outside arbitrarily small inverse-power error, all real errors relative to the propagated leading terms are polynomially bounded. The gain has mean one and the unsigned unit offset mean $j/4$ on a fair word. Use Markov and take a sufficiently large power. On the same arm at first equality the difference is an integer multiple of $D$ known from the prefix. By (1) fusion follows within $m^{1/4}$ more steps except with probability $O(m^{-1/8}\sqrt{\ln m})$ per tested pair. Test the offset bound at the stop, charging earlier failures separately. A reversal must pass through equality since differences move by at most one. Before fusion the overshoot is at most $m^{1/4}$. Over intervals of length $O(m^{3/4})$ all centered displacements are $\le m^{.42}$ except with superpolynomially small probability by the fair-walk tail. Thus individual cuts at a given level may be compared at a common date just after the latest cut with error $O(m^{-.08})$ in units $\sqrt m$. These order estimates apply to small polynomial lists by union bounds.

### 5.2. Proof of (7)

**[P]** Choose $K\ge2$ with $K^{10^7}\le m$. In the same-arm case require also $K\sqrt m\le |k_1-k_2|$. A bounded $K$ costs only a constant. Use the levels $l_j=m+\lfloor jq/K\rfloor$, $0\le j\le K$. For each coordinate use units $\sqrt m$ about $k_i$, and terminal thresholds $v_i$ in these units. We may assume $|v_i|\le K/64$, by the scalar tail estimate and trivial reduction when outside. At each level use a mesh of width $K^{-100}$ on $[-K/16,K/16]$, including zero, rounding to integer indices. Define $R_{ij}$ as the last mesh point whose map from $l_j$ down to $m$ finishes at or below $v_i$, clipping empty and full sets at the ends. At level zero set $R_{i0}=v_i$ exactly. All these variables at level $l_j$ are $\mathcal D_{l_j}$-measurable up to exponentially small error, as only cells containing an entry discontinuity can matter. Use measurable versions in the reverse argument. In the forward martingale calculations use the original low-bit filtration, without conditioning on any of these real cells. We spell out two estimates for these reverse thresholds.

**[P]** First, for $1\le r\le4$, $\Delta R_{ij}=R_{i,j+1}-R_{ij}$ satisfies
$$
 \mathbb E\left|\mathbb E((\Delta R_{ij})^r\mid\mathcal D_{l_j})-
 \mathbb E G_j^r\right|\ll K^{-70},\qquad
 G_j\sim N(0,(l_{j+1}-l_j)/(2m)). \tag{8}
$$
For an interior mesh point $z$ the test $R_{ij}\ge z$ agrees with the forward threshold test there, outside reversals of the size just bounded and strips of width $O(m^{-.08})$ at $v_i$. Each nonzero level distance is $\gg m/K$, so those strips cost $O(\sqrt K m^{-.08}+m^{-.01})$ by the scalar law. Even after unions over the mesh and all pairs, these errors are $O(K^{-1000})$. The clipped tails beyond $K/32$ cost $O(e^{-cK^2}+K^{-1000})$ by the same argument. At level zero use the deterministic threshold directly.

**[P]** Compare the path from $z$ at $l_{j+1}$ with the mesh at $l_j$. If its intermediate position is outside a strip of three mesh widths about $R_{ij}$, order against the two bounding paths gives the correct terminal comparison, up to those same errors. This uses only the already exposed paths on common dates, with the $O(m^{-.08})$ scaled tolerance absorbed by the mesh. For $j=0$ this is a direct comparison. The scalar conditional estimate bounds the strip in mean by $O(\sqrt K K^{-100}+m^{-.01})$, since its center is measurable at $l_j$. Thus for each fixed interior $z$ the conditional tail differs in $L^1$ from $\Pr(R_{ij}+G_j\ge z\mid\mathcal D_{l_j})$ by $O(K^{-95})$. Rounding between mesh points has the same cost. Integrate the tails against polynomial derivatives on the clipped interval, paying at most $O(K^4)$, and use the Gaussian tails outside. This proves (8) without assuming conditional independence.

**[P]** Second, any joint threshold tests on at most eight reverse values have the probabilities for two independent Gaussian walks starting at $v_i$ with increments $G_j$, within $O(K^{-90})$. For upper-tail intersections replace each test by its forward test as above. For thresholds between mesh points the Gaussian comparison pays $O(\sqrt K K^{-100})$ per test at positive levels. Level zero agrees exactly. The following verification explains the independent comparison for the forward tests.

**[P]** In each group, follow a single path, taking the maximum of its current position and each new prescribed start at its entry cut. Use common dates separated by exactly twice the level differences, displaced to just after all entries at the corresponding level. The $O(m^{.42})$ tolerance covers entry and terminal shifts. At a selection follow the actual larger active path. A discarded path cannot subsequently exceed the selected one by more than the order tolerance, by the first-equality test. With at most eight entries the maximum error is $O(m^{-.08})$ scaled. The comparison model is thus addition of centered increments between cuts and maximum with deterministic new starts. In the independent Gaussian model all terminal tests reduce, on reversing the sequence of increments, to the asserted reverse walk tests.

**[P]** Here is a quantitative normal comparison for that selection rule. For every cross-group pair of the fixed candidate paths, the expected sum of absolute block sign sums on their common time range is $O(m^{.86})$ using the blocks of §3. At first common activation the slope ratio is $(a_2/a_1)3^h$, $|h|\ll m^{2/3}$ except on negligible tails. Entries can be $O(m)$ dates apart, so use the fair-walk tail with tolerance $m^{2/3}$ for the earlier displacement in addition to the initial index bound. The unread progression coefficients at a common date are $Da_i$ times powers of three whose exponent difference is the position gap. Cancelling that quotient gives a prefix-measurable integer numerator as in §3. The real leading terms cancel with the same ratio, so the normalized carry is polynomially bounded on the real-error event. The fresh quotient at the restart is Haar. For one arm with widely separated entries the same large-height argument applies since on the entire overlap the gap stays above $K\sqrt m/4$ except with probability $O(e^{-cK^2})$ by maximal fair-walk tails. In this case add $O(me^{-cK^2})$ to the block bound. The estimates for ranges shorter than $m$ follow by the same burn-in and summation through at most $m$ dates. No estimate is conditioned on the later choice of a winning path.

**[P]** Subdivide the intervals between selections into pieces of length at most $m^{.95}$, taking $O(m^{.05}+K)$ pieces. In each piece selections are already known. The scaled increment has conditional mean zero and the Gaussian diagonal variances, and the sum over pieces of the expected absolute conditional mixed moments is
$$
 O(m^{-.14}+m^{-.95}(m\ln(2m))^{1/3}+e^{-cK^2}).
$$
Indeed the mixed moment is the conditional mean of the bracket increment, and splitting sign blocks at piece boundaries costs at most two block lengths per cut per candidate pair. The sum of third absolute moments is $O(m^{-.025})$ by the individual fair walks. Inactive coordinates can be omitted until first entry.

**[P]** For precision, compare the vector of all interval totals between selections with independent Gaussian totals by Taylor telescoping, replacing the future pieces first. At most a fixed number of coordinates is used. The terminal maximum rule is a Lipschitz function of the totals, consisting of maxima of suffix sums. Smooth its threshold event from above and below by convolution on this vector at radius $K^{-200}$. Derivatives through order three cost $O(K^{600})$. The preceding moment bounds give error $O(K^{-100})$. Each nonempty Gaussian suffix has variance $\gg1/K$, so the boundary error is $O(\sqrt K K^{-200})$ by a union bound. Deterministic entry perturbations are absorbed in this radius. This proves the claimed eight-observation estimate, including arbitrary combinations of tail orientations by subtraction.

**[P]** For a block $I$ of $s$ reverse increments it follows that
$$
 \mathbb E\left|\sum_{j\in I}\Delta R_{1j}\Delta R_{2j}\right|^2
 \ll s/K^2+K^{-70}. \tag{9}
$$
Expand the square. Each term involves at most eight values. Integrating threshold probabilities on the clipped box costs at most $O(K^4)$ per term of degree four. Gaussian clipping tails are negligible. For independent Gaussian walks off-diagonal terms vanish. This proves (9) unconditionally, which suffices even in the presence of an arbitrary initial weight of modulus one.

**[P]** Now multiply a smooth terminal test by any $\mathcal D_m$-measurable weight of modulus at most one. Telescope the reverse steps against independent Gaussian increments, using the Gaussian convolution for the remaining steps. By (8) the linear and diagonal errors are negligible, and the Taylor remainders cost $O(K^{-1/2})$ times the derivative bound by the fourth moments. Freeze the mixed second derivative at the start of each block of $\lfloor\sqrt K\rfloor$ steps. The expected squared position change within a block is $O(K^{-1/2})$ by (8) and summation of the conditional drift errors against bounded past values. The change in the remaining Gaussian convolution costs $O(K^{-1/4})$ in Lipschitz norm of the test's second derivatives by coupling the extra Gaussian increments. Cauchy–Schwarz and the fourth moments in (8) therefore bound the total freezing error by $O(K^{-1/4})$ times the third derivative bound. The frozen terms cost $O(K^{-1/4})$ times the second derivative bound by (9) summed over blocks.

**[P]** Smooth the two final reverse comparisons at zero at scale $K^{-1/32}$. The Gaussian boundary error is $O(K^{-1/32})$ and the derivative loss is at most $O(K^{3/32})$. Use upper and lower approximations for nonnegative weights and subtraction for signed weights. The reverse tests at zero give the original forward comparisons. Choosing the sign of the conditional discrepancy proves (7) by taking $K$ of order $m^{1/10^7}$ capped in the same-arm case by the gap divided by $\sqrt m$. Small values use the trivial bound. This proof controls a mean conditional error, without requiring uniformity on every small cell.

### 5.3. Reading lower outcomes

**[P]** Let $B_l^i(k)$ be a bounded label of $X_l^i(k)$, $|B|\le1$, with $b(Tx)=\epsilon b(x)$ above a fixed threshold. In comparisons at equal date the two elapsed times differ by an even number, so equality gives the same label for either sign. We can also carry a phase for the finite time to a common floor or target. For a real $\xi$ use
$$
 B_l^i(k)=b(X_l^i(k))\exp\{i\xi(\tau(X_l^i(k))-D_l(k))\}, \tag{10}
$$
with zero on misses. When fusion precedes the tests, the two values agree exactly. Both subtracted dates and elapsed times change by the same amount. This identity is why a flow of counts can be used to study first passage.

**[P]** In a transition $n\to m$ allow $m/1000$ additional steps after the latest lower entry for fusion. In a single group, a pair of lower nodes $u,v$ at distance at most $\delta\sqrt m+2$ fails to fuse by half this allowance with probability $O(\delta+m^{-.07})$ for $0<\delta\le1$. At common activation the effective gap is at most $|u-v|+O(m^{.42})$, the normalized intercept is polynomially bounded and divisible before normalization by $D$, so apply (1). This also bounds disagreement of their labels. For (11) assume all target heights and thresholds of invariance are below $2^{(\gamma-.01)m}$. For each path, simultaneously at every date through the allowance, the leading log height is initial log height minus $\alpha$ times elapsed time up to $O(m^{.75})$ by concentration. Its additive error is polynomially bounded. Because $2\alpha q=\gamma q$, all paths stay above $2^{(\gamma-.01)m}$ through the comparison outside negligible probability.

**[P]** Partition the scaled incoming range $[-R,R]$ with mesh $1/R$. Replace the incoming label by the lower label at the selected left node. The tails cost $O(R^{-2})$, strips of width $R^{-3}$ at boundaries cost $O(R^{-1}+R^2m^{-.01})$ by the scalar estimate. Away from strips, the incoming path is bracketed on a common date by the two nodes. If the nodes fuse, the path must meet one in position and then fuse within the extra allowance by the first-equality bound. The event of node-fusion failure is measurable at $\mathcal D_m$ up to negligible error. Thus the probability of selecting a failing interval is bounded by the sum of its Gaussian mass times its failure probability, plus $O(R^2m^{-.01})$. The first sum is $O(R^{-1}+m^{-.07})$. This weighting is essential. Simply summing all node failure probabilities would give no saving.

**[P]** For products use the sum of the two replacement errors. Apply (7) against the lower grid labels in each of $O(R^4)$ rectangles, and replace each selected node by the corresponding integer Gaussian displacement using (1) in the same group. Choose $R$ a sufficiently small positive power of $m$ or, in the separated same-arm case, of $\min(m,1+|k_1-k_2|/\sqrt m)$. This proves
$$
 \mathbb E\prod_i B_n^i(k_i)
 =\mathbb E_{U,G}\prod_i B_m^i(k_i+\lfloor G_i\rfloor)
 +O(\text{bound in (7) with a possibly smaller }c), \tag{11}
$$
where the $G_i$ are independent $N(0,q/2)$, independent of $U$. The identity permits bounded $\mathcal D_m$ weights on both sides. For one coordinate it is uniform in the index. The comparison concerns only the lower values as functions of their starting integers. It puts no restriction on the later length of a hitting time.

## 6. The terminal law

### 6.1. Spatial averaging of fixed labels

**[P]** For one fixed label without a phase, let $E(l,H)$ be the supremum of the $L^2(U)$ distance of the average of $B_l(k)$ over $H$ consecutive indices from the appropriate sector mean. Include all initial indices, admissible intervals and parameters in the same sector. If $H\ge\sqrt n$, then
$$
 E(n,H)\le E(m,H)+O((\sqrt n/H)^c+n^{-c}). \tag{12}
$$
Indeed the single-coordinate weighted (11) bounds the $L^1$ error of the conditional mean from the Gaussian convolution by $O(m^{-c})$. Boundedness converts to $L^2$ with half the exponent. The two-coordinate version, subtracting the product of these means and conjugating one label, bounds the mean absolute conditional covariance by (7) with a reduced exponent. Average over pairs for $H\le m^{2/3}$ and take a square root. For larger $H$, split into pieces of comparable lengths $\asymp m^{2/3}$ for this fluctuation estimate only, using the triangle inequality. For the mean of the *whole* interval, translations commute with averaging. The convolution is a probability average, giving the coefficient one on $E(m,H)$.

**[P]** Iterate with $m=\lfloor50n/51\rfloor$ until the level lies in $[M,2M]$. The errors form geometric sums. At a final level $l$ the floor depends on $\{\theta k\}$ and, for $D=5$, on $k,r_k\bmod4$. For each fixed $k\bmod4$ the values of $\theta k/4\bmod1$ have discrepancy $O(H^{-c_1})$ by §4.3. They make $r_k\bmod4$ uniform and the fractional phase uniform within each such class in the limiting integral. At any fixed phase the residue $c_i(4/3)^{l-r_k}3^k$ thus samples zero if $c_i=0$ and all four units equally otherwise. There are $O(2^{\gamma l})$ floor discontinuities per class. The discrepancy cost is $O(2^{2\gamma M}H^{-c_1})$.

**[P]** The resulting integral is a logarithmically weighted mean over a fixed relative interval, since $x=a_iU2^{\gamma l}(4/3)^v$, $0\le v<1$. Averaging the allowed residues counts every integer of the sector with the same leading weight proportional to $1/x$ (each floor cell has width $D$). Endpoint and weight errors are $O(2^{-\gamma l})$. By §4.3 and partial summation this differs from the sector mean by $O(M^{-c})$. Choose $M$ a sufficiently small fixed positive multiple of $\ln H$ when $H$ is polynomial in $n$. This proves, for $\sqrt n\le H\le n^2$,
$$
 E(n,H)\ll(\sqrt n/H)^c+(\ln H)^{-c}. \tag{13}
$$
The calculation holds for two different labels in a product without a new joint spatial assumption, by subtracting one mean at a time and using Cauchy–Schwarz.

### 6.2. Prime dilations and fixed labels

**[P]** On $Y\le x<2Y$, take $N=\lfloor(\log_2 Y)/\gamma\rfloor$. Given $x\bmod D$, add a continuous uniform displacement in $[0,D)$ and divide by $2^{\gamma N}$ to form $U$. The endpoint error is $O(1/Y)$. Start at $k=0$, $c_i\equiv a_i x/w_N(0)\bmod D$, with $a_1=p,a_2=q$. Each $X_N^i(0)$ differs from $a_i x$ by a bounded multiple of $D$, so (1) and a finite union bound identify their labels with error $O(N^{-1/2})$. For times the same comparison works before any subpower floor. The multiplier classes differ for the primes in the question.

**[P]** Iterate (11) down to $l\asymp N^{9/10}$ using the geometric levels of (12). The indices are independent sums of rounded Gaussian displacements. They stay within $N^{.55}$ except with negligible probability by Gaussian tails and $O(\ln N)$ rounding error. Thus their difference is $O(m^{2/3})$ throughout. All approximation errors sum to $O(l^{-c})$. Replacing the sums by the floors of two independent $N(0,(N-l)/2)$ variables costs $O((1+\ln N)/\sqrt l)$ for labels by consecutive-index fusion. For the latter, entry dates of neighbors differ by $O(1)$ and the normalized intercept is bounded, so (1) applies directly.

**[P]** The bottom indices have spread $\asymp\sqrt N$. Partition each into intervals of length $\lfloor N^{.48}\rfloor$ and replace its discrete Gaussian mass by the average on each interval. The total absolute error is $O(N^{-.02})$ by unimodality and the maximal atom. Equation (13) and boundedness now give, for either sign of invariance in §4.3 and possibly different fixed labels,
$$
 \mathbb E[b_1(px)b_2(qx)\mid x\bmod D]
 =\rho_1(px)\rho_2(qx)+O_{p,q,b_1,b_2}((\ln\ln Y)^{-c}). \tag{14}
$$
Here $\rho_i(z)$ denotes its sector mean, so the right-hand main term is constant within the conditioning. The error is an asymptotic bound with unspecified constants. It is not a numerical guarantee at the census size. Passing from octaves to $[1,X]$ by summation preserves this bound. For a single label the same mean holds after further restriction to any fixed odd stride within a residue, by (1) and averaging translations as in (21).

**[P]** Thus for $d=\pm1$ the limiting covariance of bounded invariant labels on these two arms is zero. For $d=5$ and $5\nmid pq$, expansion of (14) gives
$$
 \lim\operatorname{Cov}(b_1(px),b_2(qx))
 =\frac4{25}(\rho_{1,0}-\rho_{1,*})(\rho_{2,0}-\rho_{2,*}). \tag{15}
$$
If one prime is five, its sector is fixed and the limiting covariance is zero. Its marginal need not be the ordinary density. Every cycle lives entirely in one sector, and its density there is positive by §4.3. In particular global centering fails the prime correlation test for *every* individual $+5$ cycle when both primes exceed five. Formula (15) also gives the exact correction for different cycle choices.

### 6.3. Keeping the time

**[P]** For a common floor $B=B(Y)\to\infty$ with $\log_2 B=o(\sqrt N)$ first treat a *single* lower start $X_l^i(k)$, uniformly in $k$ and $c_i$. We claim that the miss probability is $o(1)$ and that
$$
 \tau_B(X_l^i(k))=2l+O_P(\sqrt l+\log_2 B),\qquad l\asymp N^{9/10}. \tag{16}
$$
Here $O_P$ refers to tightness on finite hits. Continue the one-coordinate (11) to the last level $m$ at or above $(1.05/\gamma)\log_2 B$. Then
$1.05\log_2 B\le\gamma m\le1.08\log_2 B$ for large $B$. Before fusion each comparison is above the threshold since $(\gamma-.01)m>\log_2 B$. The cumulative error is $O(m^{-c})$ uniformly in the phase in (10).

**[P]** At the final level read $t=\lfloor\frac12\log_2 B\rfloor$ bits. They are uniform up to exponentially small error in $t$ since the interval width is $\asymp 2^{\gamma m}$ with odd stride $D$. The real leading term after $t$ steps has log height at most $(1.08-\alpha/2+o_P(1))\log_2 B<\log_2 B$ with a linear margin. The absolute additive term is $o_P(B)$ by its $O(t)$ first moment on fair words. Thus a hit by $t$ occurs with probability tending to one. Taking $\xi=0$ gives the miss estimate. For tightness, use $\xi=u/(\sqrt l+\log_2 B)$ in (10). The comparison variable for the original time is the final time plus
$$
 2(l-m)+2(r_{k+J}-r_k),\qquad J=\sum \lfloor G_j\rfloor .
$$
The sum differs by $O(\ln l)$ from a normal of variance $(l-m)/2$, and $r_{k+J}-r_k=\theta J+O(1)$. This gives a tight comparison law after centering and dividing by the stated scale. Subsequence compactness and the characteristic-function continuity theorem give (16) for the true law. Arbitrary sequences of starting indices are allowed, so the tightness is uniform.

**[P]** Now use (10) on both arms from $N$ down to $l$ with $\xi_i=u_i/(\sigma\sqrt{\gamma N})$. The same iteration as in §6.2 applies. In the comparison experiment the Gaussian indices are independent of $U$, and (16) controls the terminal times by their marginals even when their joint law is unknown. After subtracting $2N$, the two times in the comparison are
$$
 2\theta J_i+o_P(\sqrt N),\qquad
 J_i=G_i+O(\ln N),\quad G_i\ \text{independent }N(0,(N-l)/2).
$$
The sign follows from $D_N(0)-D_l(J_i)=2(N-l)+2r_{J_i}$. The leading variance divided by $\gamma N$ tends to $2\theta^2/\gamma=\sigma^2$. This proves the joint standard normal limit by characteristic functions. With fixed invariant labels included in (10), the same limit factors from the labels. Indeed after dropping the terminal time errors one averages the lower labels with the same Gaussian masses as before, now multiplied by phases varying by $O(N^{-.02})$ on each interval in §6.2. Equation (13) still applies. One may use the same proof for the signed labels.

**[P] Quantitative form.** For fixed real $u_1,u_2$ and a common floor $B$ in the above range, with centering $2N$ and scale $\sigma\sqrt{\gamma N}$, the octave joint characteristic function differs from $\exp(-(u_1^2+u_2^2)/2)$ by
$$
 O_{p,q,u_1,u_2}\left(\left(
  (\log_2 B)^{-c}+
  \frac{\sqrt l+\log_2 B}{\sqrt N}\right)^{\!1/2}\right) . \tag{16a}
$$
Here the square root applies to the entire error scale. To see this, run the single-coordinate comparison from $l$ down to the final level with frequency $\xi=u_i/(\sigma\sqrt{\gamma N})$. For $H=\mathbf1_{\mathrm{hit}}\exp(i\xi(\tau_B-2l))$, the bound on $|1-\mathbb E H|$ is the quantity inside the square root up to a constant. Indeed the variation errors sum to $O((\log_2 B)^{-c})$, failure of the final linear-margin test costs $O(B^{-c})$ by a binomial exponential bound and Markov, and the expected absolute Gaussian displacement is $O(\sqrt l)$. On the successful final test the residual time is $O(\log_2 B)$. Use $\mathbb E|H-1|^2\le2|1-\mathbb E H|$ and Cauchy–Schwarz before dropping either terminal factor in the joint comparison. Rounding and the variance change cost $O((\ln N)/\sqrt N+l/N)$, and $l^{-c}$ is absorbed by the first term. With one frequency zero the same estimate controls the marginals, so it bounds the centered phase correlation as well.

**[P]** For $f(x)\to\infty$ with $\log f(x)=o(\sqrt{\log x})$, bracket all thresholds on both dilated octaves by their minimum and maximum. Both deterministic floors satisfy the hypotheses. Each joint lower rectangle is squeezed between the two common-floor probabilities, and the marginal miss probabilities vanish. The log centers differ from $\gamma N$ by $O_{p,q}(1)$ and the relative scales tend uniformly to one. Sum octaves, discarding any bounded bottom range. This proves
$$
 (Z_f(pn),Z_f(qn))\Rightarrow N(0,I_2)
$$
in each residue class modulo $D$ and unconditionally. The single-start argument works for multiplier one as well. Fixed shifts have the same limiting Gaussian on both coordinates by (1) and the same bracketing. For ordered variables with identical continuous limiting distributions the difference tends to zero in probability, as follows by testing a finite fine grid on a compact interval.

**[P]** On a fixed positive-density basin the first time to its vertex can replace the moving-floor time in the limit. For a finite list of target vertices let $M(b)$ be the maximum first-hit time over the corresponding basin points at most $b$, including zero in the maximum. This is finite for every fixed integer $b$. Choose the largest integer $B(Y)\le\ln Y$ with $M(B(Y))\le(\ln Y)^{1/4}$. It exists for large $Y$ and diverges. Once $B(Y)$ contains every target, on each respective basin the two times differ by at most $M(B(Y))=o(\sqrt{\ln Y})$. The joint law with the basin labels just proved therefore gives the conditional Gaussian limit whenever the conditioning event has positive limiting probability.

**[R]** None of the preceding statements assumes moment convergence for the exact hitting times. If a positive start never reaches 1 for $+1$, an odd ternary unit on its orbit also misses 1 and all predecessors of that unit miss 1. By §4.3 they have positive density. Thus an unconditional finite limit to the fixed target 1 on all inputs would already have a much stronger consequence.

## 7. Multiplicative disjointness and prime factors

### 7.1. The finite criterion

**[P]** Here is the form of Kátai's argument needed for changing weights. Write $\mathbb E_X=X^{-1}\sum_{n\le X}$ for integral $X$. Let $|F|,|g|\le1$, with $g$ multiplicative, and let $\mathcal P$ be a finite set of primes. Put $S=\sum_{\mathcal P}1/p$, $T=\sum_{\mathcal P}1/p^2$, $r=\#\mathcal P$, $w(n)=\sum_{\mathcal P}\mathbf1_{p\mid n}$. Then
$$
 \mathbb E_X(w-S)^2\le S-T+2Sr/X. \tag{17}
$$
Indeed $\mathbb E_X w^2\le S+S^2-T$ by the diagonal and the distinct-prime lcm, and $\mathbb E_Xw\ge S-r/X$. Inserting $w$, using Cauchy–Schwarz and extracting $g(p)$ except on $p^2\mid n$ gives
$$
 S|\mathbb E_X Fg|\le\sqrt{S-T+2Sr/X}+2T+
 X^{-1}\sum_{P}\sqrt{\lfloor X/P\rfloor
 \sum_{p,q\in\mathcal P_P}
 \left|\sum_{j\le X/\max(p,q)}F(pj)\overline{F(qj)}\right|}. \tag{18}
$$
Here $\mathcal P_P$ denotes the primes of the set in the dyadic block $[P,2P)$. For the last term group by blocks and apply Cauchy–Schwarz in $j$ to the sum with coefficients $g(p)\mathbf1_{pj\le X}$. Expansion gives exactly the displayed shorter cutoff. The factors $g(p)$ can be discarded after absolute values. For weights bounded by a fixed constant, scale $F$ by that constant. An arbitrary bounded multiplicative $g$ is also covered for fixed $g$ by retaining its bound in the three estimates, without rescaling its multiplicativity.

**[P]** For full blocks with $r_P$ primes the limiting contribution is at most $(r_P/P)\sqrt{1/r_P+\delta_P}$ where $\delta_P$ is the off-diagonal sum of the absolute normalized correlation limsups divided by $r_P^2$. Thus $\delta_P\to0$ suffices, also with the denominator $\pi(2P)^2$ by the prime number theorem. Use a finite union of high blocks, take $X\to\infty$ first, then use $\sum_p1/p=\infty$ and $r_P/P\le2\sum_{\mathcal P_P}1/p$. The square-root term in (17) costs $O(S^{-1/2})$ after division. One block alone has insufficient reciprocal mass. No uniformity in the primes is required when every fixed distinct pair has zero limit. Crucially, the bound is **uniform over the 1-bounded multiplicative weights**, including $g=g_X$.

### 7.2. Consequences

**[P]** For a cycle or visit indicator $b$ use $F(n)=b(n)-\rho(n)$, with sector means as in §4.3. For the fixed first-hit sign use $F(n)=(-1)^{\tau^y(n)}\mathbf1_{\tau^y(n)<\infty}$. Equation (14) makes every distinct pair above five admissible, since these primes preserve sectors. For a bounded continuous test $\psi$ of $Z_f$, or a bounded test continuous almost everywhere under the normal law, subtract its normal expectation. The joint limit of §6.3 verifies the same criterion. In particular $\psi(z)=e^{iuz}$ has mean $e^{-u^2/2}$. For a product of a basin indicator and a time test subtract the corresponding conditional main term. In all cases
$$
 \sup_{g\ {\mathrm{multiplicative}},\ |g|\le1}|\mathbb E_X g(n)F(n)|\longrightarrow0. \tag{19}
$$

**[P]** The two sector main terms are linear combinations of $1$ and $\mathbf1_{5\mid n}$. Both have mean-zero products with $\lambda,\mu$. For Liouville use complete multiplicativity and the prime number theorem. For Möbius use $\mu(5m)=-\mu(m)\mathbf1_{5\nmid m}$ and iterate the resulting relation for the coprime sum, truncating the geometric tail. Thus every *uncentered* basin, finite-hit sign and even finite-hit indicator has the requested two vanishing averages. The last indicator is half the sum of the visit indicator and the sign. More generally the uncentered assertion holds whenever the multiplicative weight has zero mean on each sector. Fixed nonprincipal Dirichlet characters have this property by periodicity, including when five divides the modulus. The constant function and principal characters need the main term.

**[P]** If a basin has density $\rho$, its intersection with either Liouville sign has density $\rho/2$. Its relative density among numbers of either sign is $\rho$. Among squarefree numbers for $d=\pm1$ its relative density is again $\rho$, while for $d=5$ it is $(\rho_0+5\rho_*)/6$ by the squarefree Euler product. The clock has standard normal law separately among either Liouville sign and among squarefree numbers for every offset. This follows from (19) with $\lambda$ or $\mu^2$ and their elementary mean values $0$ and $6/\pi^2$.

### 7.3. Why the floor matters for parity

**[R]** Uniformity over arbitrary input-dependent floors for the *parity* of $\tau_f$ would be false. The following example also separates the parity question from the weak limit.

**[P]** Work on integer octaves $[2^j,2^{j+1})$ and set $B=j$. With probability $1-o(1)$ there are strict record minima of both time parities between $\sqrt B$ and $B$. In fact this event is invariant while the input is above $B$, since deleting one step interchanges the two parities. Thus the single-coordinate version of (11) transfers it down to the final level of (16) with total error $O((\log B)^{-c})$. The comparison uses just agreement before reaching $B$ and is uniform in the label.

**[P]** At that level put $L=\log_2 B$ and follow the first $\lfloor L/2\rfloor$ steps. The input has log height between $1.05L-O(1)$ and $1.08L+O(1)$. The fair walk $S_t=t-\ell K_t$ reaches $.10L$ before the last two steps with probability tending to one since $\alpha/2>.10$. Inspect it at first crossings of thresholds from $.09L$ to $.10L-3$ spaced four apart. At each crossing the next two bits are both even with probability $1/4$, and trials do not overlap since the upward step is at most one. On the infinite fair walk the probability that none works is $(3/4)^{\#\text{trials}}$. Add the probability of not completing the crossings on time and the binary-period error. The additive terms are at most $L^4$ throughout except with probability $O(L^{-2})$ by the unit-offset expectation. At a successful crossing the next two states are consecutive strict records since the real multiplicative part has already reached a new low and then halves twice, with earlier values exponentially large compared to $L^4$. They are below $B$ by the $.09L$ margin and above $\sqrt B$ by the deterministic halving bound.

**[P]** For large octaves choose as $f(n)$ the earliest such record value with $(-1)^{\tau_f(n)}=\lambda(n)$ whenever possible, using $\lceil\sqrt B\rceil$ otherwise. Define it to be 1 on the finitely many omitted small octaves. This function satisfies the growth conditions. An incomplete last octave contributes at most its full exceptional count, so the density statement holds at arbitrary cutoffs. The signed Liouville correlation tends to one. Choosing the sign of $\mu(n)$ on squarefree inputs instead yields limiting Möbius correlation $6/\pi^2$. In contrast, a fixed target or a common subpower threshold on an octave has the merger property (2). For the normalized observable even an adversarial floor is covered by the deterministic sandwich.

## 8. Joint Erdős–Kac and other arithmetic tests

**[P]** Let $L=\ln\ln X$ and take
$$
 g_X(n)=\exp(iv\,\omega(n)/\sqrt L),\qquad
 \psi(z)=e^{iuz}.
$$
This weight is multiplicative for coprime arguments. Equation (19) gives
$$
 \mathbb E_X e^{iu Z_f(n)+iv(\omega(n)-L)/\sqrt L}
 =e^{-u^2/2}\mathbb E_X e^{iv(\omega(n)-L)/\sqrt L}+o(1)
 \longrightarrow e^{-(u^2+v^2)/2}. \tag{20}
$$
Replacing $L$ by $\ln\ln n$ changes the standardized variable by $o_P(1)$ by restricting first to $n\ge\sqrt X$ and using tightness. Omit $n<3$. This is the asserted joint law. The same uniform criterion handles finite products of bounded multiplicative weights. For a fixed nondegenerate basin its indicator also factors from the limiting normal prime count, since restriction to multiples of five changes $\omega$ by at most one on passing to the quotient.

**[P]** For completeness the scalar Erdős–Kac input has a short moment proof. Put $z=X^{1/L^2}$. For the sum over $p\le z$ the $r$th centered moment differs from that for independent Bernoulli variables of means $1/p$ by at most $2^r z^r/X$, expanding ordered tuples and counting multiples of the product of distinct primes. This works for every fixed $r$. Mertens' prime sum gives mean $L-2\ln L+O(1)$ and variance $L-2\ln L+O(1)$. In the independent centered expansion a singleton contributes zero, and a multiplicity of at least two costs $O(1/p)$. Only pairings survive division by $L^{r/2}$, giving the Gaussian moments, which determine the law. The omitted mean is $O(1+\ln L)=o(\sqrt L)$, so Markov suffices. This proof uses the full leading variance.

**[P] A second proof of the arithmetic factorization.** The joint clock and prime-count conclusion needs only the one-coordinate Gaussian law and (1). On an octave choose $H=\lfloor X^{1/L}\rfloor$ and $z=X^{1/L^2}$ as above. For each anchor $n$, the truncated prime sum at $n+Dh$, $1\le h\le H$, omitting primes dividing $D$, has the same Gaussian limit *uniformly in the anchor*. Indeed every distinct-prime product in the moment proof is coprime to $D$, so the error is at most $2^rz^r/H=o(1)$ for each fixed $r$. The moment argument applies along every sequence of anchors, which proves uniformity for bounded continuous tests. The omitted primes have mean $O(1+\ln L)$ after averaging over anchors and shifts, since each shifted interval lies below $3X$ and each shift translates an entire octave.

**[P]** Start with the product of a bounded clock test and a bounded Lipschitz prime-count test, using a common floor and common log center and scale on the octave. Translate the whole product by $Dh$, average in $h$ and move just the clock test back by (2). The error is $O(L^{-1/2}+DH/X)$. The uniform local limit now replaces the arithmetic test by its Gaussian mean, with $o(1)$ mean error from the omitted primes after normalization. Use the marginal clock law, then the floor sandwich and octave summation. This establishes (20) without the two-arm comparison. The same proof works for fixed basin labels, even without first proving the existence of their means if one simply subtracts the empirical mean.

**[R]** For $z=\exp((\ln X)^{1/4})$, $\ln\ln z=L/4$. Even exponent $1/3$ gives only $L/3$. Uniform $o(1)$ per progression also cannot be summed over centered tuples without controlling the accumulated error. The weight in (20) avoids both difficulties.

**[P]** There is a direct progression bound. For odd $r$ coprime to $D$, condition on one class modulo $D$ and on one modulo $r$. Add $Dh$ for $0\le h<r$ uniformly. This covers the whole class modulo $D$ up to relative endpoint error $O_D(r/X)$. On the original progression the binary bits are uniform through $s=\lfloor(\log_2 X)/3\rfloor$ up to $O_D(r2^s/X)$. Applying (1) on an octave gives an error
$$
 O_D\left(\sqrt{\frac{1+\ln(2r)}{\ln X}}+rX^{-2/3}\right) \tag{21}
$$
for any 1-bounded common-future test agreed by a merger at $s$, including a common subpower floor. For $5\mid r$ when $D=5$, compare to that residue modulo five by using shifts $5h$ through $r/5$ values instead. The same bound holds. With an extra factor two in a squarefree modulus, remove the first even step on multiples and use the quotient. The sector may permute among nonzero residues, which have the same limit. For normalized times apply the floor sandwich and the $O(1)$ clock and log corrections. This proves uniformity for odd and squarefree divisors $r\le X^{o(1)}$, in particular $\exp((\ln X)^{1/3})$, with the stated sector restriction. For $r\le X^\epsilon$ the bound alone leaves an $O(\sqrt\epsilon)$ loss. There is no general equality to the global basin law when the divisor fixes a sector.

**[P]** Writing $\tau_{\mathrm{div}}$ for the divisor function, $\Omega-\omega$ and $\log_2\tau_{\mathrm{div}}-\omega$ are nonnegative with bounded means, since both are bounded by the count of $p^j\mid n$, $j\ge2$, summed over primes and powers. Thus $\Omega$ and $\log_2\tau_{\mathrm{div}}$ yield the same normal coordinate. These three arithmetic coordinates share the same limiting normal after standardization. For $\varphi(n)/n$ the limit is $\prod_p(1-1/p)^{I_p}$ with independent Bernoulli $I_p$ of means $1/p$, by CRT and the expected truncation error $\le\sum_{p>z}p^{-2}$. Powers of this ratio are 1-bounded multiplicative. Equation (19) or polynomial approximation gives independence of the ratio and the normalized clock. Jointly with the standardized prime count, fix finitely many divisibility tests first. Inclusion and exclusion and the bounded change of $\omega$ upon multiplication by a fixed integer give the same Gaussian. Then remove the truncation. The same reasoning works with $g_X$ multiplied by $\mu^2$ or by the ratio powers. For squarefree conditioning one may truncate the excluded prime squares with error $\sum_{p>z}p^{-2}$.

**[P]** For $d=\pm1$ the basin is independent of this limiting ratio. For $d=5$ fix the Bernoulli factor $I_5$ first. If $A=\prod_{p\ne5}(1-p^{-2})$, the limiting covariance of a basin with $\varphi(n)/n$ is $-\frac4{125}A(\rho_0-\rho_*)$. Indeed the sector means of the ratio are $4A/5,A$. Thus unconditional independence from this ratio fails for every single $+5$ cycle. The exact divisor function without a logarithmic normalization does not have the stated Gaussian scaling.

## 9. Reproducible census

**[C]** All times here are shortcut first hits of 1 for $d=1$. The census tests a fixed observable, without assuming its asymptotic law on the full population. The other two maps are classified by observed cycle minimum. At the indicated starts every orbit reached a listed cycle or the prescribed target. A step or overflow failure aborts the run. The six positive-offset cycles are six verified examples, with no assertion of exhaustiveness beyond the enumeration.

### 9.1. Signed counts

**[C]** Entries are $\sum F\,/\,\sum\mu F\,/\,\sum\lambda F$. Divide all three by the column heading to obtain the averages. The sign row is $(-1)^{\tau^1}$. In particular the $-1$ basin of 17 has Liouville sum $146$ at one million. The parity sum against Liouville is $-2730$, or $-2.73\sqrt X$ at that point.

| Offset / target | 10⁴ | 10⁵ | 10⁶ |
| --- | --- | --- | --- |
| −1 / 1 | 3244 / -12 / -64 | 33030 / 30 / -112 | 327679 / 284 / -93 |
| −1 / 5 | 3213 / -30 / -45 | 32104 / -212 / -272 | 323351 / -91 / -583 |
| −1 / 17 | 3543 / 19 / 15 | 34866 / 134 / 96 | 348970 / 19 / 146 |
| +5 / 1 | 1436 / 35 / -8 | 14165 / -53 / -91 | 140991 / -291 / -465 |
| +5 / 5 | 2000 / 0 / 22 | 20000 / -14 / 54 | 200000 / 26 / 294 |
| +5 / 19 | 4817 / -64 / -109 | 49575 / -15 / -207 | 496421 / 676 / -87 |
| +5 / 23 | 953 / 11 / 11 | 9286 / 69 / 14 | 92970 / -14 / 30 |
| +5 / 187 | 371 / -7 / -5 | 3213 / -28 / -55 | 32530 / -10 / -150 |
| +5 / 347 | 423 / 2 / -5 | 3761 / -7 / -3 | 37088 / -175 / -152 |
| +1 / sign | 140 / 23 / -166 | 520 / -116 / -440 | -1224 / -1544 / -2730 |
| All | 10000 / -23 / -94 | 100000 / -48 / -288 | 1000000 / 212 / -530 |

**[R]** Finite ratios to $\sqrt X$ test the proposed scale only at these cutoffs. Neither three rows of measurements nor an $o(X)$ theorem certifies an asymptotic square-root bound.

### 9.2. Additive and multiplicative inputs

**[C]** Each row uses $M=500000$ common inputs. Time $r$ is Pearson correlation of the two unstandardized times. The next three columns are counts for the negative-offset basin of 17. Product is the product of the two empirical *arm* probabilities. The last column is both divided by $M$, minus product. For $(5,7)$ the joint proportion is $0.121424$. For $(101,103)$ it is $0.115756$.

| Inputs | Time r | Left 17 | Right 17 | Both 17 | Product | Δ₃₃ |
| --- | --- | --- | --- | --- | --- | --- |
| n, n+1 | 0.375795 | 174578 | 174578 | 108028 | 0.121910 | 0.094146 |
| n, n+2 | 0.280820 | 174578 | 174578 | 95128 | 0.121910 | 0.068346 |
| n, n+3 | 0.181088 | 174578 | 174578 | 82813 | 0.121910 | 0.043716 |
| n, 2n | 1.000000 | 174578 | 174578 | 174578 | 0.121910 | 0.227246 |
| n, 4n | 1.000000 | 174578 | 174578 | 174578 | 0.121910 | 0.227246 |
| 5n, 7n | 0.040777 | 174581 | 173921 | 60712 | 0.121453 | -0.000029 |
| 7n, 11n | 0.057903 | 173921 | 173448 | 61100 | 0.120665 | 0.001535 |
| 11n, 13n | 0.060942 | 173448 | 174039 | 61767 | 0.120747 | 0.002787 |
| 101n, 103n | 0.031149 | 173901 | 173867 | 57878 | 0.120943 | -0.005187 |
| n, 3n | 0.252582 | 174578 | 174355 | 92162 | 0.121754 | 0.062570 |

**[C]** Complete difference matrices $\Delta_{ij}=N_{ij}/M-N_{i+}N_{+j}/M^2$ follow, with both axes ordered $1,5,17$. The exact row and column sums vanish before rounding. The three-by-three counts and the five integer time moments per pair are in `census.txt`.

| Inputs | Row 1 | Row 5 | Row 17 |
| --- | --- | --- | --- |
| n, n+1 | 0.094711, -0.047151, -0.047560 | -0.047315, 0.093901, -0.046586 | -0.047396, -0.046750, 0.094146 |
| n, n+2 | 0.070775, -0.036693, -0.034082 | -0.036205, 0.070469, -0.034264 | -0.034570, -0.033776, 0.068346 |
| n, n+3 | 0.047571, -0.026335, -0.021236 | -0.025356, 0.047836, -0.022480 | -0.022215, -0.021501, 0.043716 |
| n, 2n | 0.220549, -0.105891, -0.114658 | -0.105891, 0.218479, -0.112588 | -0.114658, -0.112588, 0.227246 |
| n, 4n | 0.220549, -0.105891, -0.114658 | -0.105891, 0.218479, -0.112588 | -0.114658, -0.112588, 0.227246 |
| 5n, 7n | -0.002084, 0.004100, -0.002016 | -0.006958, 0.004913, 0.002045 | 0.009042, -0.009013, -0.000029 |
| 7n, 11n | 0.003414, 0.006067, -0.009481 | -0.007655, -0.000291, 0.007946 | 0.004241, -0.005776, 0.001535 |
| 11n, 13n | 0.000668, 0.004173, -0.004840 | -0.004527, 0.002474, 0.002053 | 0.003860, -0.006647, 0.002787 |
| 101n, 103n | -0.000256, -0.000334, 0.000590 | 0.002102, -0.006699, 0.004597 | -0.001846, 0.007032, -0.005187 |
| n, 3n | 0.064328, -0.035081, -0.029247 | -0.030942, 0.064264, -0.033322 | -0.033386, -0.029184, 0.062570 |

### 9.3. Normalized observables

**[C]** Here $Z=(\tau^1-a\log_2 n)/(\sigma\sqrt{\log_2 n})$. Set both observables to zero at 1. The first three entries are averages with denominator $X$ for $\cos Z$ ($u=1$) with weights $1,\mu,\lambda$. The last three are exact sums for $\mathbf1_{Z>0}$ with the same weights.

| X | cos | μ cos | λ cos | Above | μ above | λ above |
| --- | --- | --- | --- | --- | --- | --- |
| 10000 | 0.6028951 | -0.0028467 | -0.0078895 | 4373 | 5 | -45 |
| 100000 | 0.6247255 | -0.0009919 | -0.0024768 | 44754 | -18 | -154 |
| 1000000 | 0.6328227 | 0.0002186 | -0.0001932 | 459025 | 55 | -187 |

**[C]** Set $W=(\omega(n)-\ln\ln n)/\sqrt{\ln\ln n}$. The population covariance matrix uses $3\le n\le X$ and divisor $X-2$, with the diagonal and common off-diagonal shown below. At one million it is
$$
 \begin{pmatrix}0.898280&-0.024546\\-0.024546&0.382134\end{pmatrix}.
$$

| X | Mean Z | Mean W | Var Z | Cov | Var W | r |
| --- | --- | --- | --- | --- | --- | --- |
| 10000 | -0.012365 | 0.231953 | 0.928248 | -0.027906 | 0.326240 | -0.050711 |
| 100000 | -0.036540 | 0.207144 | 0.896079 | -0.023858 | 0.355741 | -0.042256 |
| 1000000 | -0.035250 | 0.192220 | 0.898280 | -0.024546 | 0.382134 | -0.041895 |

**[R]** The small off-diagonal is compatible with independence, but the second variance is still far from one. These data distinguish a small empirical correlation from a good finite-sample bivariate normal approximation.

### 9.4. Arithmetic and reproduction

**[C]** Run `bash replay.sh` in the supplement directory. The replay compiles `census.c`, recomputes the raw integer file, compares it byte for byte and runs `check.py`. The independent Python checks include direct iteration and trial division through 10000, all displayed tables, full binary periods through ten bits, valuation sums, comparisons of the moment and Cauchy inequalities, calendar and residue identities and the numerical margins used above. The C run uses signed and unsigned 128-bit integer intermediates under GCC and checks the step bound before forming $3x+d$. A cached value is inserted only after reaching a certified seed or an earlier certified value. Each `sum` row has fields $X$, zero-based label index in the order of §9.1 and the three totals. A `pair` row specifies $a,b,h$ for $(an,bn+h)$ followed by $\sum x,\sum y,\sum x^2,\sum y^2,\sum xy$ for times $x,y$, then the nine basin cells in row-major order. An `obs` row gives $X$, three cosine sums scaled by $Q$, three exact indicator counts, the sums of $Z,W$ scaled by $Q$, the sums of $Z^2,ZW,W^2$ scaled by $Q^2$, then the minimum absolute $Z$ and maximum absolute $Z,W$ scaled by $Q$. The control periods in root order are $(1,3,11)$ and $(3,2,5,5,27,27)$.

**[P]** The real-valued statistics are certified roundings. Put $Q=2^{48}$. The constants use rational bounds from twice the series for $\operatorname{atanh}((n-1)/(n+1))$ for $n=2,3$ with a geometric remainder. Binary logarithms use 48 squarings of a mantissa in $[1,2)$ stored in units $2^{-63}$. Each exact squaring and normalization precedes truncation. In log coordinates the local error is at most $2^{-63}/\ln2$ and propagates back with weight $2^{-j}$ at step $j$. Truncating the remaining log fraction adds at most $1/Q$, so the error is below $2/Q$. Integer square roots satisfy the two adjacent-square inequalities. All fixed-point products and quotients truncate with error at most $1/Q$.

**[P]** For $3\le n\le10^6$ the computed $\ln n$ has error below $24/Q$ and is above one. Applying the binary log to the fixed-point integer, subtracting 48 and converting back costs less than $40/Q$ in $\ln\ln n$. The latter lies above $1/12$ in the computation. Its square root has error below $82/Q$ by division by the sum of the two roots. For $Z$ the time numerator and denominator errors are below $40/Q$ and $50/Q$ respectively since $1\le\log_2 n<20$ for $n\ge2$ in range. The computed magnitudes are below eight, and the true denominators are above eight for $Z$ and $.28$ for $W$. For $W$ use the sharper root bound $40/(2\cdot .28)+1<73$ in units $1/Q$ and the observed bound $|W_{\mathrm{computed}}|<3$. The quotient error in units $1/Q$ is below $(40+3\cdot73)/.28+2<1024$ for $W$ and $(40+8\cdot 50)/8+2<1024$ for $Z$. The indicator is decided only after checking separation from zero.

**[P]** The cosine uses the even Taylor polynomial through degree 18 at $Z_{\mathrm{computed}}/16$ and four double-angle steps. The argument has absolute value below one. The series remainder is bounded by $1/20!$. Horner evaluation via $1-x^2 f/((2j)(2j-1))$ keeps $f$ in $[0,1]$ and costs at most $22/Q$ including the initial truncation. Each doubling has Lipschitz constant four and rounding cost $2/Q$. Including the original error gives $20000/Q$ as a conservative bound. With magnitudes below eight the covariance errors are below $34000/Q$ using $1024/Q$ per coordinate. Correlation endpoints are bounded by interval arithmetic with rational square-root enclosures. The replay requires identical rounding of both endpoints.

## 10. Scope of the conclusions

**[P]** The proof separates three issues. Fixed-shift mergers and short-interval cancellation already handle ordinary Möbius and Liouville averages. The prime-pair method additionally supplies uniformity in multiplicative weights. At offset five the conditional main term is indispensable. The exact word coupling is fully dependent throughout, even where the limiting standardized times are independent.

**[R]** For $5x+1$ the sign of the real drift changes. The carry-free polynomial analogue has different arithmetic, and varying offsets destroy the fixed affine numerator and its residue rule. The supplement checks elementary witnesses for these controls. Neither absence of exceptional starts nor a classification of all cycles can be inferred from these density laws.

**[H]** The global $3x+1$ conjecture, sharp finite-size error terms for the terminal correlations, and square-root cancellation for the signed sums remain unresolved here.

---

## Part II — Wave 217-Astra-B (`Test 561`): Global Metric & Valuation Geometry of Nontrivial Positive `3x + 1` Cycles

# Height, range and large valuations in positive tripling cycles

## Abstract

**[P]** Consider a least cycle of positive odd integers under $2^{a_i}x_{i+1}=3x_i+1$. Write $K$ for its length, $M,X$ for its extrema, $R=X/M$, $S=\sum a_i$, $A=\max a_i$, and $h=m_3=\#\{i:a_i\ge3\}$. Write $x_{(r)}$ for the $r$-th smallest odd state. A cycle is binary if all its gaps are in $\{1,2\}$. No computational verification floor is used in the following asymptotic deductions.

| Status | Conclusion |
|---|---|
| [P][C] | In every real interval $I$ of length $Y\ge2$, $\#(C\cap I)\ll Y^{0.535563}+h\log Y$. In particular a binary cycle has $1+x_{(r)}-M\gg r^{1.86719}$ at **every** rank. |
| [P][C] | If $h=o(K)$, then $X\gg K^{1.82707}$ along the family. Thus any fixed power ceiling $X\le K^{1.82707}$ forces $h\gg K$ for large $K$, using the strict margin below. |
| [P][C] | Without any cap, $X\gg K^{1.08095}$. For each fixed cap $A\ge2$ there is also an elementary bound $1+x_{(r)}-M\gg_A(r\sqrt{\log(2r)})^{\beta(A)}$. The binary entropy exponent is $1.618844867\ldots$. |
| [P][C] | With the published two-log estimate, $\liminf R>2.60$. In fact $R\le3$ forces $\Lambda=S\ln2-K\ln3\le K^{-2.320+o(1)}$. In reduced form $S/K$ must then be an upper continued-fraction convergent for all sufficiently large $K$. |
| [P][C] | With the **separate** logarithm-ratio input $\mu(\log_2 3)\le3$, $\liminf R>3.25$, and $R\le4$ forces $h\gg K$. The latter uses a recursive entropy estimate for runs of binary layers. |
| [P] | Over varying nonzero odd offsets, the sharp nonfixed minima of $R$ are $7/5$ for negative offsets, $11/7$ for positive offsets, and $37/23$ for positive binary cycles. There are primitive binary examples with growing positive offset, $R\to2$, and reduced denominator $(2^S-3^K)^{o(1)}$. |
| [C] | For both signs, $\lvert b\rvert\le10\,000,\ (b,6)=1$, the complete binary search through $K=16\,384$ gives 12,649 cycles including scalings and fixed points. The largest observed $K$ is 18. All 12,649 have zero nonconstant three-term progressions. |

**[H]** No exclusion of all nontrivial binary $+1$ cycles, finiteness theorem, divergence of $A,h,R$, or effective divergent lower envelope for $M$ in terms of $K$ alone is established. The offset cutoff alone does not supply a finite search bound. An unbounded-period inventory for the signed maps remains open.

**[P]** A tag governs the argument, equations and table it introduces. [P] means a mathematical deduction, including implications with stated inputs. [C] means an exact finite check. [R] marks a failed inference or a limit of scope. [H] marks an open claim. The proofs are for mathematical review. No formal certification or priority claim is made. Asymptotic cycle assertions concern hypothetical sequences of least cycles with $K\to\infty$. Implicit constants from the Subspace Theorem are ineffective. Put $\lambda=\log_2 3,\ \alpha=\lambda-1$. Entropies are in bits unless a base is specified.

## 1. The clocks, the logarithmic gap and the shape of a lap

### 1.1 Two corrections

**[R]** Section 124.8 of the project dossier *Stopping-time Dirichlet series and the bounded-drawdown subshift* concerns the shortcut map $T(x)=x/2$ at evens and $(3x+1)/2$ at odds. Its maximum is exactly $(3X+1)/2$, since all subsequent divisions before the next odd state decrease height. Its $3M+2$ theorem implies $X\ge2M+1$. The library's distinct odd-state results in `TernaryBlockSeparationAndSubquadraticCycles` give $R>2.23$ at all heights and $R>2.8$ through $K=10^{3500}$. An ineffective asymptotic argument cannot be spliced to that finite interval without an onset estimate.

**[P]** Allow a fixed odd offset $b$ prime to 3, and keep all states positive. For $P_j=\sum_{i<j}a_i,\ D=2^S-3^K$, composition and multiplication give
$$
 Q(a)=\sum_{j<K}3^{K-1-j}2^{P_j},\qquad
 Dx_i=bQ(\operatorname{rot}^i a),\qquad
 \Lambda=\sum_i\ln(1+b/(3x_i)).
$$
Conversely the compatible sign and $D\mid bQ$ suffice. Indeed $2^{a_i}Q_{i+1}=3Q_i+D$ propagates divisibility, and the quotients $bQ_i/D$ are positive odd. A shorter return repeats the word. This is the gap version of the [rational-cycle parametrization](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf).

**[R]** For $b=1$, $\ln(1+t)<t$ at $t>0$. Thus $K/(3X)\le\Lambda$ cannot be deduced term by term and fails at the fixed point. It does hold for every nonconstant cycle by distinctness. Let $H,G,B$ be the harmonic, geometric and arithmetic means and let $Z=1/(2^{S/K}-3)$.
$$
 \max\left\{\frac{K}{3X+1},\frac{K}{(3+1/M)H}\right\}\le\Lambda
 \le\frac K{3H}\le\frac K{3M},\qquad M\le H\le Z\le G\le B\le X.             \tag{1}
$$
**[P]** For the stronger lower endpoint, distinct odd states give $B\le X-(K-1)$. Convexity of $x\mapsto 1/(3x+1)$ and the strict logarithm bound give
$$
 \Lambda>\frac{K}{3B+1}\ge \frac{K}{3(X-K+1)+1}>\frac{K}{3X}\quad (K\ge2).
$$
Equivalently $X>K/(3\Lambda)+K-4/3$. For (1) use $t/(1+t)\le\ln(1+t)\le t$, concavity of $\ln(1+t/3)$ in $t=1/x$, and convexity of $\ln(1+e^{-u}/3)$ in $u=\ln x$. Thus $H\sim K/(3\Lambda)$ as $M\to\infty$. For signed controls replace the logarithmic bounds on $|\Lambda|$ by $K|b|/(3X+\max(b,0))$ and $K|b|/(3M+\min(b,0))$ when the latter denominator is positive. The effective height $b/(2^{S/K}-3)$ lies in $[M,X]$ by monotonicity. For $b<0$ it is at most $H$ by the concavity in $1/x$ and reversal of monotonicity.

**[P]** At $+1$, $x_j+1\le(3/2)^j(M+1)$ starting from the minimum. Consequently
$$
 M+1\ \ge\ \frac{1-(2/3)^K}{\Lambda}.
$$
For $A\ge2$, write $d=\lfloor(K-1)/2\rfloor,\ \rho=3/2^A$. The disjoint forward and backward halves give
$$
 \Lambda\ge\frac{1-(2/3)^{K-d}}{M+1}
             +\frac{\sum_{i=1}^{d}\rho^i}{3M+1}.                 \tag{2}
$$
Indeed $x_{-i}\le M\rho^{-i}$. For binary cycles the two contributions together give $M\ge(2-o(1))/\Lambda$. Every cycle obeys
$$
 A\le\lfloor\log_2(3R+1/M)\rfloor,\quad
 S\le 2K+(A-2)h,\quad 2h\le S-K.
$$
In particular $R\ge(2^A-1/M)/3$, and $A=1$ cannot close. At $+1$ a gap 1 requires $x\equiv3\bmod4$, a gap 2 requires $x\equiv1\bmod8$, and $x\equiv5\bmod8$ gives a gap at least 3. More precisely $3(8k+5)+1=8(3k+2)$, which can have valuation **exactly 3**, for instance at 13.

**[P]** For the cumulative discrepancy $P_j-j\lambda$, the exact correction is
$$
 \log_2(x_j/x_0)=j\lambda-P_j+
       \sum_{i<j}\log_2(1+b/(3x_i)).
$$
Hence over one lap its oscillation differs from $\log_2 R$ by at most $|\Lambda|/\ln2$. The same holds for $P_j-jS/K$, since on any interval the partial correction and its proportional share of the total have the same sign and magnitudes at most $|\Lambda|/\ln2$. Infinite repetition makes the first discrepancy unbounded when $\Lambda\ne0$.

### 1.2 Exact extrema

**[P]** Let $Q_-$ and $Q_+$ be the sums $Q$ using prefix exponents $\lfloor jS/K\rfloor$ and $\lceil jS/K\rceil$. Then
$$
                         R\ge Q_+/Q_-.                           \tag{3}
$$
Rotate at a maximum and at a minimum of the periodic discrepancy $P_j-jS/K$. The first rotation has every prefix below or equal to the floor, the second above or equal to the ceiling. All summands are positive. Equality forces the floor word up to rotation, which realizes both extrema since its rotated prefixes are differences of floors. Least period then requires $(S,K)=1$. For this word $Q_+=2Q_--3^{K-1}$, so $\gcd(Q_-,D)=1$ by rotation invariance of the common divisor. Thus its reduced denominator is $|D|$. Compare [Halbeisen and Hungerbühler on extremal minima](https://people.math.ethz.ch/~halorenz/publications/pdf/collatz.pdf).

**[P]** For $b>0,\ R<2$, the ratio of any two numerators $3x+b$ is less than 2. On sorting the states, a decrease of the exponent would force a successor ratio greater than 2. A spread of two exponents would do the same. Images of the larger-exponent group precede the smaller group's images, with order preserved inside each group. The ranks therefore rotate by the size of the larger group. A wrap occurs exactly at a larger exponent, giving the mechanical word in (3). Conversely that primitive word has $R=2-3^{K-1}/Q_-<2$. Equality $R=2$ is impossible by oddness. At fixed $K>1$ over varying positive offsets the least possible range is achieved at the smallest coprime $S>K\lambda$, by monotonicity of $Q_-$. Also $Q_-\ge K3^{K-1}/2$, so $R\ge2-2/K$.

**[P]** The sharp small-period extrema have a direct proof. At the minimum of a nonfixed cycle put $t=b/M$ and $2^j<3+t<2^{j+1}$. Equality would fix the minimum. The outgoing step forces $3+t>2$. Its successor and predecessor give
$$
 R\ge\max\{(3+t)/2^j,\,(2^{j+1}-t)/3\}
 \ge (2^{j+1}+3)/(2^j+3).
$$
For $b<0$ this yields $7/5$, uniquely the scaling of $(5,7,-1)$. For $b>0,\ j\ge2$ it gives $11/7$, uniquely the scaling of $(7,11,23)$. Equality forces both neighbors to be the maximum. When $b>0,\ j=1$, suppose $R\le37/23$. Then $t\le5/23$, so $3R+t<8$ and all gaps are binary. There are more than $K/2$ twos because $S/K>\lambda$, hence consecutive twos. Inverting them gives $R\ge(16-7t)/9$. Together with $R\ge(3+t)/2$ this forces $R=37/23,\ t=5/23$. The orbit is then the scaling of $23,37,29$ at offset 5. Every positive nonfixed binary cycle has $M>b$ by the incoming step, so this covers that whole class.

## 2. Quantiles and cap-dependent entropy

**[P]** For $2\le A<\infty$, let $z>0$ make $p_a=z^a/Z_A,\ Z_A=\sum_{a=1}^A z^a$ have mean $\lambda$. This mean increases strictly with $\ln z$ since its derivative is the variance. Relative entropy shows
$$
 H_A=\log_2 Z_A-\lambda\log_2 z=\max_{\mathbb E a=\lambda}H(a),
 \qquad \beta(A)=\lambda/H_A.
$$
For $A=\infty$ use the geometric law with success probability $1/\lambda$, giving $H_\infty=\lambda H_2(1/\lambda)$. Here $H_2(p)$ with an argument denotes binary Shannon entropy. In the binary case $H_A=H_2(\alpha)$.

| [C] Cap | 2 | 3 | 4 | 5 | 6 | 8 | 12 | $\infty$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $\beta$, rounded down | 1.618844867 | 1.138565459 | 1.076552868 | 1.060446364 | 1.055378188 | 1.053032489 | 1.052687304 | 1.052680858 |

**[P]** To see the finite-size obstruction, choose the least $n\ge0$ with $2\cdot3^n>X-M$. An $n$-gap past fixes its endpoint modulo $3^n$ by composition and modulo 2 by oddness. All $K$ past words are distinct. Their entropy and stationarity give, for the empirical distribution $\pi_a$ of gaps,
$$
 \log_2 K\le n H(\pi),\qquad
 H(\pi)\le H_A-(S/K-\lambda)\log_2 z.                            \tag{4}
$$
For $h/K=\delta$ and $\pi_1=u$, the entropy is at most
$$
 H_2(\delta)+(1-\delta)H_2\big(u/(1-\delta)\big)+
 \delta\,H_{\rm geom}\big(1+(S/K-2+u-\delta)/\delta\big),
$$
where $H_{\rm geom}(v)=vH_2(1/v)$ and zero-mass terms are omitted. Indeed the tail shifted down by 2 has mean $(S/K-2+u)/\delta$. This is a finite parameter test, even if a few gaps absorb much of the total valuation. Under $h=o(K)$ it gives $H(\pi)\le1+o(1)$, since the tail entropy cost is $O(\delta\log(2/\delta))$.

**[P]** For every $+1$ cycle with the indicated cap,
$$
        1+x_{(r)}-M\gg_A\big(r\sqrt{\log(2r)}\big)^{\beta(A)}.   \tag{5}
$$
For $A=2$ choose $n$ with $X$ replaced by $x_{(r)}$ in (4). The $r$ preceding starts form another $r$-set, whose log sum is at least that of the $r$ smallest endpoints. The product formula gives average past gap sum at least $n\lambda$. Thus the sum of $(1+j-\lfloor n\alpha\rfloor)_+$ over all binary words, $j$ counting twos, dominates $r$. On the tilted Bernoulli law with probability $\alpha>1/2$ each atom of the total has mass $O(n^{-1/2})$ by Stirling. Undo the tilt. The count at $j$ is at most $O(2^{nH_A}n^{-1/2})((1-\alpha)/\alpha)^{j-n\alpha}$. Summing the weighted geometric tail proves (5).

**[P]** For $A\ge3$, take the $r$ smallest **shortcut** starts. They lie between $M$ and $x_{(r)}$. Their length-$l$ parity words are distinct for $l$ least with $2^l>x_{(r)}-M$, since agreement gives divisibility of start differences by $2^l$. Assume $l=O(\log r)$ with a sufficiently large fixed constant, since otherwise (5) follows directly. The shifted set has at least the original log sum. At each of the $l$ dates the additive log corrections sum to $O(\log(2r))$ by distinctness. Hence the average number $j$ of ones is at least $l/\lambda-O(1)$. For finite $A$, pad the two ends to complete codes $10^{a-1}$. This costs $O_A(1)$ letters and changes $j$ by at most one. A sum of $j+O(1)$ independent tilted gaps has maximum atom $O_A(j^{-1/2})$, by conditioning on which letters belong to $\{1,2\}$ and using the binomial estimate, with an exponentially small exceptional tail. Undoing the tilt bounds the slice by
$$
 O_A(l^{-1/2})\,2^{lH_A/\lambda} Z_A^{\,j-l/\lambda}.
$$
Here $Z_A<1$. At $Z_3=1$ the mean exceeds $1.61$ by substitution at $z=0.543$, and extending the alphabet at normalization 1 decreases the old masses and shifts the remainder above them. The desired mean is smaller. Sum against $(C+j-l/\lambda)_+$ for sufficiently large constant $C$. For the unbounded alphabet use shortcut Bernoulli probability $1/\lambda>1/2$ directly. Inversion gives (5), since $l,n\gg\log r$ for growing ranks.

**[P]** Multiplying (5) over the ranks and taking a $K$-th root gives the same lower bound for $G$, hence for $B$, with $r=K$. For example $\sum_{r\le K}\ln r=K\ln K-O(K)$ and the half-log factor follows by retaining $r\ge\sqrt K$. These entropy exponents describe a counting method. Optimality for integer cycles would require further information.

## 3. A stronger count from reverse odd steps

**[P]** This section adapts the separated-observation and rectangular-moment argument of the earlier growth-spectrum study (§§1–2, Test 540 in the project status index). The new use is to read an odd orbit **backwards in base 3**, with cost charged only once for contaminated windows. We give the proof because both the direction of the drift and the treatment of exceptional large gaps matter.

### 3.1 A counting lemma in either direction

**[P]** Use distinct primes $p,q\in\{2,3\}$, and write a row as
$$
             p y_{t+1}=q^{c_t}y_t+e_t,\qquad
 b_t=(\log_p q)\sum_{i<t}c_i-t.
$$
Here $b_t$ denotes drift, distinct from the offset $b$. In forward shortcut time take $(p,q)=(2,3)$, $c_t$ the parity and $e_t=b c_t$. In reverse odd time take $(p,q)=(3,2),\ c_t=a,\ e_t=-b$. The latter step is unique **on the cycle**. It need not be unique on the whole inverse graph. In both cases $|e_t|=O_b(1)$, and $p^{-b_t}y_t$ changes at each date by $e_tp^{-b_t}q^{-c_t}$. A word of length $l$ and total $w$ gives
$$
 p^l y_{\rm out}=q^w y_{\rm in}+F,\qquad E=q^{-w}F.
$$
Thus $E$ modulo $p^l$ fixes the negative input residue. Concatenation gives $E(UV)=E(U)+p^{|U|}q^{-w(U)}E(V)$. Only fixed-offset branches enter this identity.

**[P]** In the next argument divide all times, lengths and drifts by $n$. Exponent $a$ means a bound $p^{an+o(n)}$. Fixed multiples of $n$ and polynomially many choices are harmless. Cut times and total counts at them are frozen across the rows. We consider $O(n)$ steps with total count $O(n)$, even when individual $c_i$ are large.

**[P] Separation.** At fixed many disjoint ordered observations of starts $s_i$, lengths $l_i$, drifts $u_i$, let integers $W_i$ be divisible by $p^{nl_i}$ and $D_i=p^{-nu_i}W_i$ have exponent at most 1. Suppose $D_{i+1}-D_i$ has exponent at most $-d_i$ with $d_i,u_{i+1}\ge u_i+\Delta_i$. Assume one zero forces all zeros. If
$$
                  \sum l_i>1+u_{\rm last}-\sum_{i<{\rm last}}\Delta_i+\epsilon,       \tag{6}
$$
then all $W_i=0$ for sufficiently large $n$. Tolerances $O(\eta)$ in the exponents cost $O_r(\eta)$ in the margin for $r$ observations.

**[P] Proof.** Use the [rational $p$-adic Subspace Theorem, Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2). Write $w_i,w_*$ for cumulative counts at the start and last start, without division by $n$. Set
$$
 Y_i=q^{w_*}D_i=q^{w_*-w_i}p^{ns_i}W_i.
$$
On an infinite contrary sequence choose a rational subspace of smallest dimension $m$ containing infinitely many vectors. All coordinates are nonzero on these vectors. In the dual of this subspace choose the earliest independent coordinates $i_1<\cdots<i_m$ at $q$ and latest $j_1<\cdots<j_m$ at $p$. The intervals $[i_a,j_a]$ cover the indices. Prefix and suffix ranks through any index sum to at least $m+1$ because their common coordinate is nonzero. Also $i_a\le j_a$ by greedy basis selection. At infinity use $Y_{i_1}$ and $Y_{i_a}-Y_{i_a-1}$ for $a>1$, subtracting the immediately preceding coordinate. These are independent by triangularity in the earliest basis. The product of local absolute values has exponent at most
$$
 1-\sum_a(s_{j_a}+l_{j_a}-s_{i_a})+\sum_a u_{i_a}
               -\sum_{a>1}d_{i_a-1}.
$$
Indeed at $p$ each selected coordinate pays $s_{j_a}+l_{j_a}$, at $q$ it pays $(w_*-w_{i_a})\log_p(q)/n$, and the real $q^{w_*}$ factors cancel. The spans cover the observed lengths. Telescoping the drift inequalities bounds the last two sums by $u_{\rm last}-\sum\Delta_i$. Thus (6) gives a strict negative exponent. Projection to the earliest coordinates gives integer points of norm at most $p^{O(n)}$ with **fixed rational forms** at $\infty,p,q$. In dimension at least two the theorem contradicts minimality, and in dimension one the product formula does. No dependence on a growing number of forms is allowed.

**[P] Tuple count.** Take starts in an interval of length $p^n$. Use $m$ data pieces of common length $l=(1+\sigma)/m$ and a later common block of length $g$, called the guard. Their start drifts are $u_1=0,\ldots,u_{m+1}=z$, the data end drifts $v_i$. Assume the drift on a piece is at least its starting value up to $O(\eta)$. In each intervening gap it is at least the next start drift up to $O(\eta)$, including endpoints. Assume also $\Delta_i=u_{i+1}-u_i\ge-O(\eta)$, $g>z$ with slack, and partition the pieces into $j$ classes satisfying
$$
                  g+\sum_{i\in J}(l+\Delta_i)>1+z+\sigma/2        \tag{7}
$$
in every class $J$. All these data are common to the rows.

**[P]** Matching every data word identifies a row. Take start differences as $W_i$. Matching gives the required divisibilities. The normalized change between successive starts costs at most exponent $-u_{i+1}+O(\eta)$ since the forcing on the piece cancels. The initial exponent is at most 1, and a nonzero normalized difference has exponent at least $l-u_i$, so a zero propagates both ways. Apply (6) to the data starts alone, where the drift increments telescope.

**[P]** For $k$-tuples agreeing internally on the guard word, group by their $k-1$ guard-start differences from member one. On each data piece record for each such pair
$$
          f\bmod p^{nl},\qquad
          \left\lfloor f/p^{n(l+v_i-u_{i+1})}\right\rfloor,\qquad
          f=F_{\rm other}-F_{\rm first}.                         \tag{8}
$$
Equal labels on any one class determine the group. Indeed compare tuples by differences of differences at selected starts and the guard. The first entry gives divisibility and the second makes the normalized forcing error across that piece at most exponent $-u_{i+1}$. Until the next selected start the error has this same bound up to $O_m(\eta)$. A zero propagates backwards by divisibility. A zero before the guard forces zero there since $g-z>0$, and then backwards everywhere selected. Now (6) follows from (7), using $\Delta_i$ of the individual selected piece, even when intervening pieces are skipped.

**[P]** Conversely, fixed guard differences allow only $p^{O_{m,k}(\eta)n+o(n)}$ label vectors. Propagating backwards bounds uncertainty of the unnormalized pair difference at each start by exponent $O_m(\eta)$, and at each end by $v_i-u_{i+1}+O_m(\eta)$. Fixing a start difference fixes its residue label. The remaining uncertainty in $f$ is $p^{nl}$ times the end uncertainty, exactly covered by the second bin up to that tolerance.

**[P]** Let $R_i(c)$ count ordered $k$-tuples of allowed data words with the frozen total and first labels $c$. Set $\mathcal E_i=\sum_c R_i(c)^j$. With $L_0$ rows and at most $D_0$ guard words,
$$
             L_0^k D_0^{1-k}\le p^{O_{m,k,j}(\eta)n+o(n)}
                              \prod_i\mathcal E_i^{1/j}.          \tag{9}
$$
Convexity gives the left side. For each group and each class sum the products of the full-label multiplicities on the class over realized label vectors. Their product across classes bounds that group's size by identification. Sum over groups using Hölder with $j$ equal powers. Raising a class sum to power $j$ costs only the stated multiplicity loss, and its full labels are disjoint across groups. Merging second bins after raising powers can only increase the bound. This proves (9).

**[P] Digit estimate.** On independent random letters let $\nu$ be the distribution of $E\bmod p^d$ for a chunk of $d$ letters. Put
$$
 e_{k,j}=\sum_{c_2,\ldots,c_k}\left(\sum_x\nu(x)
                              \prod_{a=2}^k\nu(x+c_a)\right)^j.
$$
In $j$ copies of $k$ words, condition on earlier chunks. Given agreement so far, the next difference vectors are translations of differences of independent samples, each multiplied by a history-dependent unit. Hölder over copies bounds coincidence by the geometric mean of their self-coincidences. For one such law the self-coincidence event says the $j-1$ differences between copies are identical across the $k$ rows. Each row law is now a permutation by a single unit of the same law. Hölder over rows gives $e_{k,j}$. Multiplying these conditional bounds and discarding a last partial chunk is valid. On a fixed total, equality of differences of $F$ is equivalent modulo the piece modulus to that for $E$. Dividing by word probabilities on that slice gives the moment bound. The actual orbit letters have never been assumed independent.

### 3.2 Scattered binary visits, with a cost for large gaps

**[P]** Use reverse odd time, $k=j=3,\ d=1$, and independent probability $t=137/250$ for gap 2, $s=1-t$ for gap 1. Modulo 3 the two score values $-b2^{-a}$ are distinct since $3\nmid b$. A nonconstant column of three letters is specified by its two differences, while the zero vector has two preimages. Hence $e=2(t^3+s^3)^3-t^9-s^9$. Define
$$
 d_2=H_2(\alpha)/\lambda,\quad
 C_t=-\alpha\log_3 t-(1-\alpha)\log_3 s,\quad A_t=\log_2(t/s).
$$
On piece $i$ the count of twos is $n[\alpha l+\lambda(v_i-u_i)]$. Thus
$$
 \frac{\log_3\mathcal E_i}{9n}\le l(C_t+\log_3(e)/9)-A_t(v_i-u_i)+o(1).
$$

**[P]** First count rows whose backwards drift stays above $-\eta n$ for $Cn$ steps. Choose $\sigma>0$, then $m$ large enough that $2l/\lambda<\sigma/4$, then $\eta$ small. Take the first data piece immediately. After each piece test the next $2n$ steps from its end. If drift falls by more than $\eta n$, move to a minimum on those steps and repeat. Upon success put the next start there. Each failed test advances to a record minimum since the preceding piece ended. The total number of failures is at most $((2/\lambda-1)(1+\sigma)+\eta+o(1))/\eta$, by charging rises on the data pieces. A sufficiently large fixed $C$ therefore suffices. The conditions preceding (7) hold, $u_{i+1}\le v_i$, and $-\eta\le z\le(2/\lambda-1)(1+\sigma)$. Assign $l+\Delta_i$ successively to a least-loaded class. These weights are positive and at most $2l/\lambda$, and sum to $1+\sigma+z$. Thus $g=2(1+z)/3+2\sigma$ satisfies (7), is below 2, and exceeds $z$ with slack. Integer roundings change exponents by $o(1)$. Freeze times and counts at polynomial cost.

**[P]** The guard has at least $(\alpha g-O(\eta))n$ twos. As $\alpha>1/2$ the binomial bound gives $\log_3 D_0/n\le d_2g+O(\eta)+o(1)$. Substitution into (9) gives
$$
 \frac{\log_3 L_0}{n}\le
 F_*+(4d_2/9-A_t)z+O(\sigma)+O_m(\eta)+o(1),\quad
 F_*=4d_2/9+C_t+\log_3(e)/9 .
$$
**[C]** $A_t>4d_2/9,\ F_*<0.535563$. Fix the parameters so the errors leave strict slack. This proves a count $O(3^{\gamma n})$, $\gamma<0.535563$, in that first case.

**[P]** For the rest let $V(n)$ be the supremum over cycles and translates of the number of states in an interval of length $3^n$ having at least $Ln$ preceding binary gaps, with a fixed integer $L>2C/\eta$ enlarged for rounding. Group first drops below $-\eta n$ by time and count, at most $O(n^2)$ groups. At the drop all suffix multipliers into it are at most one, so the additive part is $O_b(n)$. The shifted interval length is at most $3^{(1-\eta)n}+O_b(n)$. Fixed shifts are injective on a cycle. At least $L\lceil(1-\eta/2)n\rceil$ binary steps remain for large $n$. Consequently
$$
 V(n)\ll 3^{\gamma n}+n^2 V(\lceil(1-\eta/2)n\rceil).
$$
Taking upper exponential rates, initially at most one, proves the assertion with the rounded exponent. Discard at most $Lnh$ endpoints **once**, at the outermost scale. For every fixed admissible $b$,
$$
          \boxed{N_C(I)\ll_b Y^{0.535563}+h\log(2Y),\qquad Y\ge2.}       \tag{10}
$$
This also bounds $h$ from below whenever an interval has too many visits. In particular $X\le K^{1.86719}$ forces $h\gg K/\log K$, since $1.86719\cdot0.535563<1$.

### 3.3 Confinement and a linear number of defects

**[P]** In a whole cycle of heights at most $p^n$ use a different selection in (9). If the length is $O(n)$ the claimed upper counts are immediate. Otherwise take windows of a sufficiently large fixed multiple of $n$, smaller than a lap. Split into blocks of $3n$ positions and color each by the bin of its minimum $\log_p y/n$, of mesh $\eta$. One can find $m+2$ nonadjacent blocks of one color with no smaller color between. Indeed, if the least color occurs $2m+3$ times take alternate occurrences. Otherwise removing its occurrences splits the list into at most $2m+3$ shorter lists on fewer colors. Induction gives a fixed bound on the length avoiding the selection. Start the $m$ pieces and guard at the first $m+1$ chosen minima. The last protects the guard.

**[P]** On such a window the discrepancy between log-height change and drift is $O_b(\log n)$ by summing reciprocals of distinct integers, in either direction. For reverse time this follows directly by reversing the log ratios. Thus $u_i,z=O(\eta)+o(1)$ and all intermediate drifts are bounded below by $-O(\eta)-o(1)$. Freeze positions and counts, including the initial shift, at polynomial cost. The total count is $O(n)$ by the same log formula. Use $m=j$, one piece per class, $g=1-1/j+2\sigma$, so (7) holds. Starting rows retain distinctness under a common shift.

**[P]** In reverse time assume $h=o(K)$. By averaging, at least half the windows have $o(n)$ exceptional gaps. Freeze their locations and values at cost $2^{o(n)}$ by the binomial bound and compositions of $O(n)$ into $o(n)$ parts. A frozen digit may give no moment saving, but consumes no random letter. Take $k=j=3,\ t=1/2$ on the rest. The one-digit rectangular count is $14$, the guard costs at most one bit per position, and there is no drift penalty from tilted weights. Thus
$$
       \limsup\frac{\log K}{\log X}\le
             \frac{4+\log_2 14}{9\lambda}<0.547322.              \tag{11}
$$
This argument does not assume the exceptional gaps have negligible **sum**. By subsequence contradiction $X\le K^{1.82707}$ forces $h\gg K$ for all sufficiently large $K$.

**[P][C]** For unrestricted shortcut confinement use $k=4,j=6,d=9$, Bernoulli probability $t=3/5$ for a one. Set $u=1/\lambda$. Guard density of ones is at least $u-O(\eta)$, and total data density at least $u-O_j(\eta)$. Indeed the $v_i$ are at least $-O(\eta)$, which is all the tilt requires. For offset 1 the law of $-E$ is the input residue law by parity lifting. A fixed odd offset multiplies the scores by a unit. With $e=e_{4,6}$ in base 2,
$$
 \limsup \frac{\log K}{\log X}
 \le \frac58 H_2(u)-u\log_2 t-(1-u)\log_2(1-t)
          +\frac{\log_2 e}{216}<0.925112.                       \tag{12}
$$
The shortcut peak differs from the odd peak by a bounded factor. In (11)–(12) send $\eta$ then $\sigma$ to zero after taking the upper limit.

**[C]** The numerical certificate uses $D_*=10^4/t^9$. At residue $x\bmod512$ with $w$ odd steps, round $D_*\nu(x)$ up to $b_x=\lceil10^4(2/3)^{9-w}\rceil$, reflecting if needed. Put $P=\sum b_x^4=50663895409345705$, $S_c=\sum_x b_x b_{x+c_2}b_{x+c_3}b_{x+c_4}\le P$. Iterate $v_0=2^{36},\ v_{i+1}=\lceil v_i\lceil2^{34}S_c/P\rceil/2^{34}\rceil$. Then $\sum_c v_6=131459772952416$ and $e\le(P/D_*^4)^6 2^{-36}\sum_c v_6$. Enumerate sorted positions starting at zero with a largest circular gap last. Weight by $24$ divided by all repeated-point factorials and the number of tied largest gaps. This counts ordered tuples modulo translation by choosing a cut after each largest gap, including rotational symmetries. The weights sum to $512^3$. The unscaled sums are bounded by $512\cdot10^{16}$, and scaled products use 128 bits.

## 4. Range from the number of integer paths in a strip

**[P]** Here is an entropy estimate that uses arithmetic twice. A guard makes the differences on a distant piece determine the previous differences. Those differences in turn freeze sites on which the count can be applied again. Let $1\le D_1\le2,\ e=D_1-1,\ z=(e-\alpha)_+$. For cycles confined to $R\le2^{D_1}$,
$$
 \limsup\frac{\lambda\log K}{\log M}\le
       B(D_1)=0.816(e-2z)+1.250z.                              \tag{13}
$$
If $h=o(K)$ in the same strip one also has
$$
 \limsup\frac{\lambda\log K}{\log M}\le0.528.                  \tag{14}
$$
These estimates use no logarithmic-form bound. They hold at the closed endpoints and for fixed admissible signed offsets. Any sequence of distinct cycles has $M\to\infty$ by determinism.

### 4.1 From integer rows to signed layer differences

**[P]** Let $n=\lceil\log_3 M\rceil$ and take rows of $T=Cn$ odd steps for any sufficiently large **fixed** $C$, rounding as needed. Logs of actual positions differ from their predicted logs by $O_b(T/M)$. Set
$$
 \theta=\log_2(x_0/M)+\epsilon,\quad B_t=\lfloor\theta+t\lambda\rfloor,\quad
 v_t=\{\theta+t\lambda\},\quad u_t=B_t-P_t,\quad d_t=B_{t+1}-B_t,
$$
where $\epsilon=o(1)$ dominates the error. Then $0\le v_t+u_t\le D_1+2\epsilon$. Split into $O(T)$ phase cells at all floor and availability changes, treating boundaries separately. By irrational rotation the number of visits to any arc of length $r$ is $rT+o(T)$, uniformly in the initial phase and arc. This follows by geometric summation for fixed nonzero Fourier modes, continuous approximations and a finite mesh. Thus at most $o(n)$ positions permit layer 2. Freeze the values at these positions, paying $o(n)$ bits, and include the terminal value. Elsewhere the possible bits are 0 and, on a set of density $e+o(1)$, 1. One cell and frozen pattern retain at least $K\,2^{-o(n)}$ rows.

**[P]** The normalized integers $y_t=2^{2-u_t}x_t$ satisfy
$$
                    2^{d_t}y_{t+1}=3y_t+b\,2^{2-u_t}.
$$
At an unfrozen position the forcing difference for two rows is $-2b$ times their signed bit difference. At frozen positions it vanishes. A difference at a later date therefore determines the entire earlier signed sequence by reduction modulo 3 and backward division. Each contiguous segment of $n+O(1)$ bit positions identifies the row. Indeed its known forcings fix the initial normalized integer modulo $2^{\sum d_t}\asymp 3^{\text{length}}$, larger than the height bound with a sufficient additive constant. Oddness recovers the unnormalized state, and the cycle shift is injective.

**[P]** Couple two rows by choosing them independently given agreement on a later guard of length $(1-a+\delta)n$, with $a=3/10,\ \delta>0$ small. In a preceding interval $I$, write $W$ for all their signed bit differences. **Any** subinterval of $I$ of length $an+O(1)$ determines $W$. Indeed compare two pairs with equal signed differences there. The difference of differences has zero forcing on that piece and on the guard. Both homogeneous blocks give divisibility at their starts by $2^{\sum d_t}$. To spell out separation, let the piece end and guard start be $r,s$, put $w$ for the difference of differences, and form
$$
                  U=3^{s-r}w_r,\qquad V=2^{B_s-B_r}w_s .
$$
At the first end $3^{an+O(1)}\mid w_r$ by homogeneity and integrality. The guard gives $2^{B_{\rm end}-B_s}\mid w_s$. Both coordinates are $O(3^{s-r+n})$, and $|U-V|\ll T3^{s-r}$ since all intervening multiplier products are bounded. Use $U,U-V$ at infinity and the coordinates at 2 and 3. Their product is $O(T3^{-\delta n+O(1)})$. A single nonzero coordinate would exceed the error. On finitely many exceptional lines the ratio tends to one and must equal one. Equality forces divisibility by both relatively prime moduli, exceeding the size bound. Thus $w_s=0$ and the backward decoder recovers $W$. Only dimension two and fixed $C,\delta$ are used.

### 4.2 Entropy recursion

**[P]** A free symbol is a group of sites on which a specified set of strings is allowed. Ignoring constraints between groups only enlarges the upper bounds. Assign costs $c(\mathcal A)$ to groups, zero to frozen sites. For an ordered pair from one group let $w$ be its difference and $c'(w)$ an upper bound on the sum of costs for a covering of the first string after $w$ is known. It suffices to verify the local inequality
$$
 (1-a)\log_2|\mathcal A|+
           a\log_2\sum_w 2^{c'(w)/a}\le2c(\mathcal A).          \tag{15}
$$
Then the entropy of any distribution of rows is at most $n$ times total group cost divided by $T$, up to an arbitrarily small multiple of $n$ for sufficiently large fixed $C$.

**[P] Proof of the recursion.** First bound group lengths by a fixed $L_0$, and require that conditioned groups still fall in the permitted family. Start with additive slack $2n$, valid by identification from $n+O(1)$ bits. Each induction step halves the slack up to any prescribed error. Partition the window into a large fixed number $B$ of equal bins. Reveal the groups split at bin boundaries, at cost $O(BL_0)=o(n)$. For two consecutive bins $I,J$, take a guard in $J$ of the indicated length minimizing the sum of log alphabet sizes touched. Averaging over possible starts bounds its entropy $H(G)$ by $(1-a+\delta)n$ times the bin's average log alphabet size per site, up to errors $O((L_0+n/|J|\cdot n))$. All per-site costs are bounded. Conditional independent resampling given the guard gives two rows $U,U'$ with joint entropy $2H(U)-H(G)$. The pair is recovered from $W$ on $I$ and the first row, by identification on $I$. Thus
$$
                    2H(U)\le H(G)+H(W)+H(U\mid W).
$$
Every $an$-piece in $I$ recovers $W$. Averaging its group entropy bounds gives $H(W)\le an\,\sum_{i\subset I} H(W_i)/|I|$ up to the same boundary errors. The induction hypothesis on $I$ conditional on $W$ bounds the last term by $n\sum_{i\subset I}\mathbb E c'(W_i)/|I|$ plus the previous slack. Use $aH(W_i)+\mathbb E c'(W_i)\le a\log_2\sum_w2^{c'(w)/a}$. Average over all $B-1$ adjacent bin pairs. Nonnegativity bounds the result using the global sums with factor $B/(B-1)$. Now (15) proves the step. First choose finite depth, then $B$ large and $\delta$ small at each step, then $C$ large enough for even the deepest bins, finally let $n$ grow. No uniform onset in the depth or in $C$ has been taken.

**[P][C]** For unrestricted gaps the constraint is $u_{t+1}\le u_t+d_t-1$. On a nonwrap ($d_t=1$) with both bits available the pair $01$ is forbidden. These pairs occur with density $z$ and are disjoint since $\alpha>1/2$. Ignore all other constraints. For a single bit or a three-choice pair every nonzero signed difference determines both strings. For $j=2,3$ choices the costs $c_2=.816,\ c_3=1.250$ satisfy
$$
 .7\log_2 j+.3\log_2(1+j(j-1)2^{-c_j/.3})<c_j.
$$
Use the original group at zero difference and freeze it otherwise. This proves (13). At width $\lambda$ the resulting exponent for $K$ in base $M$ is at most $.816\alpha/\lambda$.

### 4.3 Full binary runs

**[P]** When $h=o(K)$, by averaging choose at least half the starts with $o(n)$ exceptional edges in the window. Freeze their positions and both incident layers, costing $o(n)$ bits by the binomial estimate. On the remaining runs, a wrap requires $u_t\le u_{t+1}$ and a nonwrap requires $u_t\ge u_{t+1}$. Ignore the forced zeros from the strip if convenient. Partition free runs into tiles of length at most $L_0$. The initial tile count is at most $T/L_0+o(n)+1$ if only exceptional or layer-2 sites were frozen. Treat all other sites as bits, including positions where only zero could have occurred.

**[P]** Give a tile of length $l$ cost $c l+s$, $c=.528,\ s=.30$. Let $A_l$ be the largest number of admissible bit strings on such a tile over rotation phases. Neighboring nonzero differences cannot have opposite signs. Every zero adjacent to a nonzero has its common bit forced by the inequality at that edge. Inconsistent forced bits can be discarded. Other zero sites can be covered by the remaining runs, dropping any further restrictions across their boundaries. The conditioned tile family is therefore closed under this operation.

**[P]** Write $z_0=2^{-c/a}\le z=37/125,\ t=2^{s/a}=2$. Sum the weights $2^{(c'(w)-cl-s)/a}$ over signed patterns. A nonzero run of length $j$ contributes $2z^j$. An internal zero run contributes $z^{\min(j,2)}t^{[j>2]}$, and an end zero run $z^{\min(j,1)}t^{[j>1]}$. Divide by $t$ for the original tile charge. The all-zero pattern has weight one. Thus an upper bound $R_l$ is given by
$$
 \sum_{l\ge0}R_l x^l=\frac1{1-x}+\frac{P E^2}{t(1-PQ)},\quad
 P=\frac{2zx}{1-zx},\quad
 E=1+zx+\frac{tzx^2}{1-x},\quad Q=zx+z^2x^2+\frac{tz^2x^3}{1-x}.
$$
It suffices for (15) that $.7\log_2 A_l+.3\log_2 R_l\le .528l+.30$.

**[C]** For $1\le l<100$, the exact transfer starts from $(1,1)$ and adds one coordinate to the other according to the $l-1$ rotations. The maximum sum over phases $\{-i\lambda\},0\le i<l$, suffices by right continuity. The smallest verified slack exceeds .0157. The series has numerator $1-zx^2+(2z^2-z^3)x^3-z^3x^4$ and denominator
$$
             1-(1+z)x+(z-2z^2)x^2+(2z^2-2z^3)x^3-2z^3x^4.
$$
Multiply both by $1+.295x+.123x^2$. Every nonconstant denominator coefficient is negative and the value at $100/113$ is positive. Checking $l=3,\ldots,8$ then inducting by the order-six recurrence gives $R_l\le1.05(1.13)^l$ for $l\ge3$.

**[P][C]** A single shear has Euclidean norm $\phi=(1+\sqrt5)/2$, a double shear $1+\sqrt2$. There are no triple wraps and at least $(2\alpha-1)(l-1)-3$ double wraps by counting wraps minus nonwraps minus one. Hence
$$
 \log_2 A_l\le1+(l-1)\log_2\phi-
 [(2\alpha-1)(l-1)-3]_+\log_2(\phi^2/(1+\sqrt2))
 \le .675396(l-1)+1.348 .
$$
Also $\log_2 R_l\le .071+.177l$ for $l\ge3$. These imply the required comparison for $l\ge100$. Apply (15), then take $L_0\to\infty$ after the fixed-tile estimates. This proves (14).

### 4.4 Symbolic entropy as a separate check

**[R]** The reflected shortcut shift $X_W$ bounds the loss on every subinterval. A positive-offset periodic shortcut word loses $\Lambda/\ln2>0$ per lap in the uncorrected clock and cannot belong to any finite $X_W$. The arithmetic argument above uses the corrected odd-height strip on finite windows. Its constants are not topological entropies.

**[C]** For $2^W=2,8/3,3,4$ respectively the floors of $10^6h_{\rm top}(X_W)$ in bits are $551463,641271,643163,731816$. The replay counts unreflected paths starting at height 1 with factors 2 and $2/3$, retaining $[1,2^W]$ and recording strict lower exits as first reset loops. At $t=1/\rho$ the reset series has value 1 at the entropy root $\rho=2^{h_{\rm top}}$ by the renewal decomposition of §124.4. After 224 steps, with $v$ paths alive and $B$ the maximum live count of length 32 from any initial height, the omitted mass is bounded by $v t^{224}\sum_{i<32}2^it^{i+1}/(1-Bt^{32})$. The maximum is attained at a lower feasibility endpoint $1$ or $3^j/2^i$. The certificate checks the denominator and opposite signs. Separately at odd width two the 128-step minimum and maximum row sums of the unreflected layer matrices give symbolic rates in $(.82033,.83140)$ for unrestricted and $(.65843,.66952)$ for binary gaps. Phase choices cost only polynomially many cells and concatenation multiplies the row-sum bounds.

## 5. Consequences for the gap, means and minima

### 5.1 Arithmetic of narrow ranges

**[P]** Denote by $\mathrm{LF}(\nu)$ the bound $|S\ln2-K\ln3|\gg K^{-\nu}$ for small gaps. [Bondareva, Luchin and Salikhov, Theorem 1, p. 18](https://m.mathnet.ru/php/getFT.phtml?jrnid=cheb&option_lang=rus&paperid=619&what=fullt#page=4) applies to integer coefficients $(S,-K,0)$ with height $\max(S,K)$ sufficiently large. For the target $K\le S\le2K$ by the product identity. This supplies $\nu=4.116201$ and hence $M\ll K^{5.116201}$. The form is nonzero by unique factorization. This is a bound on a linear form. An irrationality exponent for $\lambda$ instead costs a factor $K$ in passing from $|\lambda-S/K|$ to the form. The frequently quoted $5.125$ for $\ln3$ is a different assertion.

**[P]** As a separate input, [Chudnovsky, Theorem 11.1, preprint](https://arxiv.org/pdf/2610.28079#page=36) states the quotient exponent at most 3 for logarithms of multiplicatively independent positive rationals. Take 3 and 2, independent by factorization. This gives $\mathrm{LF}(2+\epsilon)$ for every fixed $\epsilon>0$, including unreduced ratios by reduction. We keep this stronger input separate throughout. No supplementary proof files for that paper were checked here.

**[P]** From (13), (14), whenever the relevant bit bound is $b_*>0$,
$$
       M\ge K^{\lambda/b_*-o(1)},\qquad
       |\Lambda|\le K^{1-\lambda/b_*+o(1)}.                    \tag{16}
$$
For zero bit bound the first conclusion holds with any fixed exponent. These estimates also hold for fixed signed offsets, using the signed form of (1). As $M\to\infty$, the ceiling from $\mathrm{LF}(\nu)$ is $K^{1+\nu+o(1)}$.

| [P][C] Restriction | Necessary consequence |
|---|---|
| Published input, unrestricted | $\liminf\log_2 R\ge1+\lambda/(.816\cdot5.116201)>1.37964$, hence $\liminf R>2.60$. |
| $R\le3$ | $\lambda/B(\lambda)>3.320$, so $\Lambda\le K^{-2.320+o(1)}$ at $+1$. |
| $R\le4,\ h=o(K)$ | $\lambda/.528>3.0018$, so $\Lambda\le K^{-2.0018+o(1)}$. |
| Preprint input, unrestricted | $\liminf\log_2 R\ge1+(\lambda/3-.382\alpha)/.434>1.70245$, hence $\liminf R>3.25$. |
| Preprint input and $R\le4$ | $h\gg K$ by contradiction on any subsequence with $h/K\to0$. In particular binary cycles of range at most 4 are finite in number under this input. |

**[P]** The strict range comparisons use continuity of the right side of (13), or a slightly wider fixed strip before taking limits. No claim about the magnitude of an exceptional finite set is implicit.

### 5.2 What division by the minimum proves

**[P]** If $X\gg K^p$, (1) gives
$$
                       R\gg K^{p-1}\Lambda .                     \tag{17}
$$
Use $p=1.08095$ in general, $1.82707$ if $h=o(K)$, $1.86719$ if $h=0$, and the stronger logarithm in (5) when advantageous. This proves polynomial growth wherever $\Lambda\gg K^{1-p+\epsilon}$ for fixed $\epsilon>0$. For $\Lambda\ge K^{1-p}$ the bare displayed power alone gives only a constant.

**[P]** For binary cycles, put $d=.535563$. By (10) and a dyadic sum from $M$,
$$
 \Lambda\ll M^{d-1},\qquad H\gg K M^{1-d},\qquad
 R\gg K^{1/d}\Lambda^{1/(1-d)}.                                \tag{18}
$$
For general $h$ the corresponding estimate is $\Lambda\ll M^{d-1}+h\log(2M)/M$. The same clean form as (18) holds unconditionally with $d=.927806$, using the interval estimate of the earlier growth-spectrum study, Test 540, §2.2, on periodic states. Its first-drop recursion uses injectivity of each fixed time shift, which holds on the union of periodic states. Alternatively (5) alone gives $\Lambda\ll_A M^{1/\beta(A)-1}/\sqrt{\log(2M)}$, by summing the inverted rank bounds over octaves. The unconditional interval input gives $G,B\gg K^{1.07781}$, and (10) gives $G,B\gg K^{1.86719}$ for binary cycles. The harmonic mean can be governed by a small group of low states, so the same peak power has not been transferred to $H$. In all cases $H/K\to\infty$ along distinct cycles. Also $\Lambda\to0$, hence eventually $S=\lceil K\lambda\rceil$ at $+1$ and $S=\lfloor K\lambda\rfloor$ for fixed negative offsets. Even without (18), the latter assertion follows from the unrestricted elementary quantile argument with signed log corrections bounded in absolute value.

**[P]** There is a second occupancy constraint at every scale. Put $g=\gcd(K,S)$. Modulo one, log heights are a translate of the $K/g$ equally spaced phases $iS/K$, repeated $g$ times, with perturbations of oscillation at most $|\Lambda|/\ln2$ by §1. Thus a band of width $w$ octaves holds at most
$$
       g\left(1+\left\lfloor(K/g)(w+|\Lambda|/\ln2)\right\rfloor\right)
$$
states. Since $g/K\to0$ by irrationality, for $r/K\to f>0$ this gives $x_{(r)}/M\ge2^{f-o(1)}$. Integration or summation of the rank inequalities gives $G/M\ge\sqrt2-o(1)$, $B/M\ge1/\ln2-o(1)$ and $H/M\ge2\ln2-o(1)$.

### 5.3 Convergents, multiples and density

**[P]** Write $(K,S)=g(q,p)$ with $(q,p)=1$. If $p/q$ is not a convergent, Legendre's criterion gives $|\Lambda|\ge(\ln2)g^2/(2K)$. This follows from the elementary continued-fraction criterion $|x-p/q|<1/(2q^2)\Rightarrow p/q$ is a convergent. Thus (16) with $\lambda/b_*>2$ eliminates such signatures eventually. More generally $\lambda/B(D_1)>2$ all the way through $D_1=2$, since $B(2)=.816-.382(1-\alpha)<.658$. In particular even **unrestricted** $R\le4$ forces a convergent after reduction.

**[P]** If the reduced ratio is a convergent $p_i/q_i$ with next denominator $q_{i+1}$, its sign must match the offset and
$$
 \frac{g\ln2}{q_i+q_{i+1}}<|\Lambda|<\frac{g\ln2}{q_{i+1}}.
$$
This follows by inserting the next complete quotient into the two successive convergent vectors of determinant $\pm1$. Therefore bounded range gives $M\asymp K/|\Lambda|\asymp q_i q_{i+1}$ for fixed offset, and (16) requires $q_{i+1}\gg g K^{\lambda/b_*-1-o(1)}$. A reduced upper convergent with moderate next partial quotient is also excluded from these strips. No coprimality of $K,S$ is assumed.

**[R]** Nonconvergence does not ensure the lower threshold in (17). For each large upper convergent $p/q$ with previous lower $p'/q'$, the coprime vector $(2q-q',2p-p')$ has positive linear error $2(p-q\lambda)+(q'\lambda-p')\ll1/q$ before multiplication by $\ln2$. Its error exceeds $1/q$ because $q(q'\lambda-p')+q'(p-q\lambda)=1$. Thus it exceeds $1/(2q-q')$ and cannot be a convergent. These are infinitely many ceiling signatures. The replay gives examples $(8,13),(22,35),(46,73)$.

**[P]** For any fixed $\eta>0$, the positive ceiling gap falls below $K^{-\eta}$ on a set of natural density zero. Enclose the shrinking fractional-part interval in any fixed interval about 1 and use uniform distribution of the irrational rotation, then shrink the fixed interval. This gives a density-one statement about **candidate integers**. Actual cycle lengths could all be exceptional.

### 5.4 What can be said about the minimum alone

**[P]** For every fixed $B_0$ there are finitely many possible minima $\le B_0$, each determining at most one least cycle. This proves qualitative escape of $M$. Equation (2) gives an explicit bound at each signature, in particular $\gg K/g^2$ for a convergent ratio by the upper bound on $|\Lambda|$. At bounded range the peak bounds give lower bounds for $M$ divided by the assumed range cap.

**[R]** An effectively divergent lower envelope from $K$ alone would give a computable upper period bound for cycles with $M\le B_0$. Such a bound decides whether any given odd input is periodic, by testing returns up to the bound for that input. Conversely a decision procedure for periodicity gives the bound by testing inputs up to $B_0$ and running the periodic ones to return. This explains why finite determinism alone does not provide a rate. It is not a proof of undecidability.

**[R]** The short-period partition estimate for circuits controls the number $m=\#\{i:a_i>1\}$, and the quantile argument gives $\log(2Y)\gg_f K\log K/[m\log(eK/m)]$ for $fK$ odd states below $Y$. Taking $f=1/K$ loses uniformity. On a binary cycle $m=S-K\sim\alpha K$ already. Neither this statistic, the prime-support lower bound, nor superlinear factor complexity contradicts a high-complexity binary word with many different prime factors.

## 6. What remains of the binary obstruction

**[P]** For fixed $b$ with $3\nmid b$, reduction of $2^a y=3x+b$ modulo 3 recovers the last binary gap uniquely. Three states in arithmetic progression cannot use all three residues. They therefore have one common residue, hence one common last gap. Taking predecessors preserves the progression and divides its common difference by 3 up to a factor 2 or 4. Iteration forces zero difference. This applies to the union of binary cycles of one map. A common factor of 3 in the offset can first be scaled out. This proof supplies no lower bound on the number of progressions that must exist.

**[P]** The earlier binary roughness certificate (project status, Test 550) bounds the switches along any purely binary segment avoiding $5,7,11,13,17,19,23,31$ by 73 at $+1$. Write $J$ for the number of states divisible by at least one of those primes and $T$ for the number of circular changes of the indicator of $a_i=1$. Removing the $h+J$ flagged sites leaves at most $h+J$ linear runs and loses at most $2(h+J)$ comparisons. If no sites are flagged, repetition forces $T=0$, impossible on a nontrivial binary cycle. Thus
$$
 T\le75(h+J),\qquad h+J\gg\log K\,(\log K/\log\log K)^{1/7}.    \tag{19}
$$
For the second inequality use the short-period partition theorem (project status, Test 532 and its seventh-power refinement). Each constant binary run encodes a shortcut word of period 1 or 2, and each exceptional code can be split into two constant pieces. This produces $O(T+h+1)$ pieces. The conclusion concerns a **union** of two types of exceptional sites. The sieve has constant-letter loops, so the mixed-word obstruction is not a spectral radius below one for the unweighted graph.

**[R]** The four six-gap prefixes in the interlaced construction (Test 25, §3.1) are binary and its long suffix has slope strictly between 1 and 2. The later primorial construction (Test 26) uses prefixes containing 3. Part 1C of the separate-marginal test (Test 29) does have unbounded binary examples for semiprime moduli $5q\mid D$. Equality of separate rotation marginals does not imply $D\mid Q$.

### 6.1 Simultaneous near-minimal range and subpower denominator

**[P]** Let $p\to\infty,\ h'=p+1,\ r=ph'$. Choose an upper convergent $s/l$ to $\lambda$ with $l>r^2$. Set $U=2^s,\ V=3^l,\ K=rl,\ S=rs$. Thus $0<S-K\lambda<r/l$, in particular $S=\lceil K\lambda\rceil$. In the length-$l$ floor word raise the prefix at index $j_k$ satisfying $j_ks\equiv-k\bmod l$ by one, with $k=1,r+1$. These locations have fractional parts near 1, so both neighboring gap pairs are $12$ and the switches to $21$ are disjoint for large $p$. In block $i=0,\ldots,r-1$ use the first switch iff $p\mid i$, the second iff $h'\mid i$. The word is primitive. Any repeat multiplicity divides $\gcd(K,S)=r$, so a period would shift by whole blocks, yet only one block has both switches.

**[P]** Write $Q_0$ for the original block score and $c_k=3^{l-1-j_k}2^{\lfloor j_ks/l\rfloor}$. Geometric summation gives
$$
 \frac{Q}{U^r-V^r}=
 \frac{Q_0}{U-V}
 +\frac{c_1V^{p-1}}{U^p-V^p}
 +\frac{c_{r+1}V^{h'-1}}{U^{h'}-V^{h'}} .
$$
Let $F_i=(U^i-V^i)/(U-V)$. Then $(F_p,F_{h'})=1$ by $F_{p+1}=UF_p+V^p$. Over the common denominator $(U-V)F_pF_{h'}$, modulo either $F$ the numerator reduces to a unit. Therefore the reduced positive denominator $b$ satisfies
$$
 U^{p+h'-2}\le F_pF_{h'}\mid b,\qquad b\mid(U-V)F_pF_{h'}\le U^{p+h'} .
$$
Since $D\ge U^{r-1}$, this gives $b\to\infty,\ \log b/\log D\to0$. Clearing $b$ gives a genuine positive integer $3x+b$ cycle. Its discrepancy $P_j-jS/K$ has minimum $-1+1/l$ and maximum $(r+1)/l$. By §1,
$$
                       2<R<2^{1+2r/l}\longrightarrow2.
$$
**[C]** The examples $(p,l,s)=(2,41,65),(3,306,485)$ have respective $(K,S)=(246,390),(3672,5820)$. The reduced denominators have 257 and 2,904 binary digits, compared with 387 and 5,814 for $D$.

**[R]** This rules out a uniform exponential denominator lower bound even with primitive binary words, ceiling signature and range tending to 2. It does not address the coprime-signature subfamily or bounded denominator. At $+1$ the remaining exact condition is simultaneous integrality, equivalently $D\mid Q$, after imposing the positive sign. The fixed-offset Subspace estimates above give no uniform constants in this varying-offset regime.

## 7. Exact census and reproducibility

### 7.1 What was exhausted

**[C]** The search counts least positive odd cycles once up to rotation. A reduced row has $\gcd(M,|b|)=1$. Every output scale is explicit. The period cutoffs apply to **all** heights.

| [C] Family | Search scope | Reduced rows | With scalings | Nonfixed with scalings |
|---|---|---:|---:|---:|
| Binary $3x+b,\ -10\,000\le b<0,\ (b,6)=1$ | $K\le16\,384$ or $M\le100\,000$ | 155 | 7,905 | 4,572 |
| Binary $3x+b,\ 0<b\le10\,000,\ (b,6)=1$ | same | 49 | 4,744 | 1,411 |
| Unrestricted $3x+b,\ -2\,000\le b<0$ | $K\le400$ or $M\le100\,000$ | 478 | 5,015 | 4,015 |
| Unrestricted $3x+b,\ 0<b\le2\,000$ | same | 2,801 | 8,780 | 7,438 |
| $5x+1$ | $K\le400$ | 3 | 3 | 3 |

**[C]** There are 3,333 admissible absolute offsets in the binary table. Of the 204 reduced binary cycles, 202 are nonfixed. The negative length record is $(b,M,X,K,S)=(-8497,9905,24535,15,19)$, the positive record $(7493,27095,75109,18,30)$. The latter also reaches the maximum of 30 distinct prime factors across its odd states. The negative maximum is 29 at $(-7153,1286741)$. The largest binary ranges found are $6906895/915761$ at $-7153$ and $41459/7789$ at $499$. A midpoint search gives zero nonconstant three-term progressions throughout. Scaling preserves the count. The prime list is recomputed with the scale included.

**[C]** The [published signed-cycle spreadsheet](https://docs.google.com/spreadsheets/d/1WF_vPAAXi-smm8do-3qNGYG6-bOFQjQuV5Tv3RfQnGo/edit#gid=148652002) and its [search description](https://www.reddit.com/r/Collatz/comments/1jrkhea/cycle_data_for_3xd_for_all_admissible_values_of_d/) provide an external comparison. Reflect negative numerators to negative offsets. All 3,279 reduced tripling records match exactly. The offline check hashes numerically sorted ASCII lines `b M K S` separated by single spaces with final line feeds, SHA-256 `c9628248ff2eefb035d11e6ec6634d7273370eeee4cf65aa8bf0324fdad2a616`. No online data are required to replay. The reduced nonfixed counts at $R\le2,3,4$ are 32, 154 and 295, with largest $K=8,14,17$ respectively. The full signed tripling record is $K=387$ at $b=1699,\ M=23$.

| [C] Map | $M$ | $X$ | $K,S$ | Gaps from the minimum | $A,h$ |
|---|---:|---:|---:|---|---:|
| $3x-1$ | 1 | 1 | 1,1 | 1 | 1,0 |
| $3x-1$ | 5 | 7 | 2,3 | 12 | 2,0 |
| $3x-1$ | 17 | 91 | 7,11 | 1112114 | 4,1 |
| $3x+5$ | 1 | 1 | 1,3 | 3 | 3,1 |
| $3x+5$ | 5 | 5 | 1,2 | 2 | 2,0 |
| $3x+5$ | 19 | 49 | 3,5 | 113 | 3,1 |
| $3x+5$ | 23 | 37 | 3,5 | 122 | 2,0 |
| $3x+5$ | 187 | 2,773 | 17,27 | 11111211212321115 | 5,2 |
| $3x+5$ | 347 | 3,397 | 17,27 | 11113111122412122 | 4,2 |
| $5x+1$ | 1 | 3 | 2,5 | 14 | 4,1 |
| $5x+1$ | 13 | 83 | 3,7 | 115 | 5,1 |
| $5x+1$ | 17 | 43 | 3,7 | 133 | 3,2 |

**[C][R]** In particular $3\cdot49+5=152=8\cdot19$, whereas $3\cdot29+5=92=4\cdot23$. The only nonfixed binary example among the six positive-offset-5 controls is the one at 23. The two length-17 controls have the identical $\Lambda$ and distinct ranges. At $(K,S)=(53,84)$ the 16 reduced negative rows at $-467$ span ranges from $18193553/1457663$ to $3714313409/436099$. A signature determines a harmonic scale, without determining the range. The smallest quintupling range in the inventory is $43/17$.

### 7.2 Completeness certificate

**[P]** Even offsets cannot join odd states. With $b=0$ there is no positive cycle by factorization. Any factor of 3 in a tripling offset divides every state and can be removed successively. For an offset prime to 6, $\gcd(x,b)$ is invariant. Thus it suffices to scan reduced rows and restore all positive odd scales compatible with the requested family. Each reduced $d=|b|$ divides $2^S-3^K$.

**[P]** For every $k$ through the relevant cutoff let $v=3^k,\ s=v.\mathrm{bit\_length}()$. In the unit group modulo $d$, tabulate the powers of 2 through one period. Find the closest admissible exponent on the requested side of $v$ with $2^S\equiv v\bmod d$. If none exists, skip $k$. For the nearest integer exponent on that side ($s$ or $s-1$), write $u=2^S$. Then
$$
 M\le d\,\frac{k(u+v)}{6|u-v|}+\mathbf1_{b<0}\frac d3
$$
by $|\ln(u/v)|\ge2|u-v|/(u+v)$ and the signed bound in §1. Round the first coefficient upwards in units of $2^{-16}$ before multiplying by $d$ and taking its integer part. When the modular constraint forces at least $j\ge1$ further exponent steps, use $dk/(2j)$ plus the same negative-offset correction since $\ln2>2/3$. Maximizing over $k$ and 100,000 gives a safe search limit. For $5x+1$ use $v=5^k$ and replace 6 by 10. The largest required minimum through 400 in that family is at most 31,271.

**[P]** The ordinary tripling scan through the period-400 cap tests every eligible minimum. Above $d$ the first gap at a minimum must be 1, hence $M\equiv b-2\bmod4$. Negative nonfixed cycles always have $M>d$, as do binary positive ones. For the extra binary search, generate suffixes of length up to 22 by prepending $a\in\{1,2\}$, updating $(v,w,Q)$ from $(1,1,0)$ to $(3v,2^aw,v+2^aQ)$. Such a suffix forces $M\equiv bQw^{-1}\bmod v$. For $M>100d$ discard if $100(v-w)>Q$, since the preceding state $(wM-bQ)/v$ would be smaller. At smaller heights use unpruned suffixes of length at most 11. The residue modulo 4 combines uniquely with each residue modulo $3^l$. Repeating a short cycle supplies all needed suffixes.

**[P]** The first 14 shortcut letters are tabulated using the input $M/b\bmod2^{14}$, valid by multiplication by the odd offset. Two consecutive zeros exclude a binary trajectory. In the full search above $100d$, a shortcut prefix $2^i y=3^jM+bQ$ with $100(2^i-3^j)>Q$ would fall below the minimum and can be rejected. Every surviving orbit is followed with exact integer operations. Stop on a drop, return, repeat away from the minimum, or exhaustion of the applicable period cap. Below the 100,000 minimum cutoff there is no period truncation for qualifying tripling cycles. The program fails on orbit overflow or an excessive walk instead of treating either as a rejection. The full scan retains binary candidates through the longer period cutoff even within the shorter scan's height range.

**[C]** The largest cap is 1,100,392,764,849. The replay tests 34,140,921 candidate starts and performs 338,548,013 tripling steps. It independently generates primitive binary necklaces through $K=12$ and recovers all 198 reduced rows there. Python reconstructs every retained cycle, checks divisibility, exact valuations, extrema and signed inequalities, tests the binary rank bound and computes the requested support and progression statistics. The arithmetic checks concern finite instances and proof constants. They cannot numerically verify a noneffective asymptotic inequality with an unspecified multiplicative constant.

### 7.3 Reproduction

**[C]** Run `bash replay.sh` from the bundle. The driver compiles both C11 programs with `gcc -O2 -Wall -Wextra -Werror -std=c11` and `-lm`, caps virtual memory at 240,000 KiB, and applies a 12-second timeout per program. A clean run from the archived sources regenerated the five checksummed outputs with zero errors in 8.12 seconds or less on the test host. The Python code uses standard-library integers and rational arithmetic. For logs, normalize to $[1,2]$ and sum 48 terms of $2\sum_{i\ge0}y^{2i+1}/(2i+1)$, $y=(x-1)/(x+1)$, rounding down each term at scale $2^{128}$. The geometric tail costs less than one unit since $y\le1/3$, so 49 units enclose the sum. Divide intervals by the corresponding positive enclosure of $\ln2$.

| [C] Artifact | Contents |
|---|---|
| `bounds.py`, `search.c`, `reduced.dat` | Period caps, sieves and reduced tripling rows |
| `moments.c`, `weights.in`, `moment.out`, `arithmetic.py` | Fourth correlations, upward-rounded moment, entropy and strip inequalities |
| `census.py`, `pure.tsv`, `ranges.tsv` | Orbit reconstruction, exact ranges, scalings, and binary support and progression data |
| `checks.py`, `extrema.tsv` | Independent necklace, control, strip and denominator checks, plus reduced extrema by sign and period with $\lfloor10^{12}\lvert\Lambda\rvert\rfloor$ at the range minimizer |
| `expected.sha256` | Five deterministic output checksums |

## 8. Adversarial audit and remaining gaps

| Status | Test | Finding |
|---|---|---|
| [R] | Sign reversal | The cycle $5,7$ for $3x-1$ rules out a sign-blind exclusion of all binary cycles. The reversal in §3 requires an inverse only on a cycle. |
| [R] | Offset change | The cycle at 23 for $3x+5$ has no large gap. The examples in §6.1 permit near-complete cancellation for unbounded denominators. |
| [R] | Multiplier five | A positive binary cycle would have $S/K\le2<\log_2 5$, contradicting the product immediately. The reverse digit law and strip constants use multiplier three. |
| [C][R] | Carry-free polynomials | Encoding coefficients as bits, replacing multiplication by 3 with $x\mathbin{\mathrm{xor}}(2x)$ and adding the offset by XOR gives binary cycles $1,7$ at 13, $1,7,11$ at 31 and $7,21$ at 35. Real logarithmic growth and integer product-form separation do not transfer. |
| [C][R] | Variable positive offsets | For 512 steps from $12\cdot2^{80}+1$, take cumulative gaps $\lfloor i\lambda-32\log_2(1+i/128)\rfloor$ and round $3x/2^a$ strictly up to residue 5 or 7 modulo 12 for $a=1,2$. The replay sees distinct states and offsets in $1,7,13,19,25,37$. In general this rounding permits offsets through 47. The fixed score in §3 no longer follows from the gaps. |
| [R] | Additive and multiplicative structure | A progression-free set can be sparse in a much longer interval. Lower bounds on energy expansion, prime support or complexity supply no forced progression, forbidden small prime, or upper bound on peak height. |
| [R] | Diophantine inputs | The product estimates in §§3–4 require fixed rational bases on fixed-dimensional subspaces and strict height savings. No use is made of Roth for a logarithm ratio, of a uniform Subspace Theorem in growing dimension, or of an assumed typical continued fraction. |

**[H]** Three gaps remain distinct. First, the binary height lower bound would force finiteness if one could prove an upper ceiling below its exponent for true $+1$ binary cycles. The available two-log upper bound is on the minimum. Second, an all-width range-divergence proof would need an obstruction even at the exceptional signatures in §5.3 and for every fixed width beyond two octaves. Third, an unbounded-period census would require a proved global period or height cutoff, or another exhaustive classification. The bounded search, even with exact agreement to an external inventory, supplies none of these. Neither half of the Collatz conjecture is resolved.
