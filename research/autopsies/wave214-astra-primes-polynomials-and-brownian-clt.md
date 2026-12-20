# Wave 214-Astra: Almost-Bounded Collatz Orbits on Primes, Polynomials $P(n)$, & Short Intervals (`Test 554`), and Full-Lifetime Brownian Invariance Principle & Quantitative / Basin-Conditioned / Prime / Polynomial Stopping-Time CLT (`Test 555`)

> **Methodology (`docs/METHODOLOGY.md`, 0 LOC Lean):** Two break-out-of-the-rut natural-density & stochastic-limit investigations verified by independent exact-arithmetic C11/Python replay suites (`0` errors under `240 MB` virtual-memory and `12 s` per-step caps).
> - **Part I (`Test 554`, Candidate Dossier #230A):** Natural density `1` for every diverging floor $f(x) \to \infty$ along **primes ($p \le X$), fixed $k$-almost primes, sums of two squares, and $y$-smooth integers ($y \ge X^\epsilon$)** with **full integer exception rate $O(B^{-0.07219})$** within $K\log_2(2x)$ shortcuts (via an elementary $O((1+|b|^{1/10})/\sqrt{s+1})$ counted binary merger bound on shared-future residue clusters + short-translation correlation control); natural density `1` with exception rate $O_P(B^{-c_P})$ ($c_P > 0$) along **every fixed nonconstant eventually positive integer polynomial $P(n)$** (via a Subspace-powered clock-sensitive ternary estimate with more trits than geometric gaps); and short-interval thresholds $H \gg X/(\log X)^{1/(2\beta)}$ ($\beta = 4.116201$) for absolute floors and $B X/H$ for arbitrary $H \le X$ (`6.44 s` replay, `0` errors).
> - **Part II (`Test 555`, Candidate Dossier #230B):** Full-lifetime Brownian functional invariance principle $W_x(s) \Rightarrow B(s)$ in $C[0, S]$ for every $0 < S < 1/\mu = 4.81884$ ($4.82\times$ past the binary horizon) in ordinary counting measure and conditioned on every fixed cycle basin; optimal Berry–Esseen-rate quantitative Kolmogorov error $O((\log(X/B))^{-1/2} + B^{-0.07219})$ for all three clocks (shortcut $T$, raw $C$, odd Syracuse $U$; certified variances `70.2758`, `186.9289`, `27.9749`); joint & basin-conditioned CLT for true total stopping times (`Basin(1)` for `3x+1`, `1, 5, 17` separately for `3x-1`); qualitative transfer of the moving-floor LLN/CLT to **all primes $p \le X$** and **every eventually positive nonconstant integer polynomial $P(n)$**; and large-deviations bounds + certified `5.221416` shortcut steps/bit lower bound vs Lagarias–Weiss root `28.888744`/bit (`41.677648`/nat-log) (`6.65 s` replay across `1,992,192` records, `0` errors).

---

## Part I — Wave 214-Astra-A (`Test 554`): Almost-Bounded Collatz Orbits on Sparse Sets and in Translated Intervals

# Almost-bounded Collatz orbits on sparse sets and in translated intervals

## [P] Results and scope

**[P]** The prime transfer can keep **every exponent strictly below the available integer exponent**. The useful object is a set of binary residues with the same odd count and the same image. For each fixed high quotient the entire set has one future. Sieve several of its members at once and average over the quotient. The main issue is the arithmetic correlation of these members. A short translation of just one of two samples from the set controls that correlation.

**[P]** The polynomial result needs a different argument. The last sampled value is one of many potential affine images. Counted mergers reduce the number of futures one must test. To release the information revealed by these mergers, §4 proves a clock-sensitive ternary estimate with **more trits than geometric gaps**. It uses the rational Subspace Theorem. A single comparison then suffices.

**[P]** Throughout, $\log=\log_2$, $\ln=\log_e$, $\lambda=\log 3$ and $\mu=1-\lambda/2$. The raw map $C$ halves even inputs and takes odd inputs to $3x+1$. The shortcut $T$ includes the compulsory halving on an odd step. Define
$$
 M_r(x)=\min_{0\le i\le\lfloor r\rfloor}T^ix,\qquad
 M(x)=\inf_{r\ge0} M_r(x).
$$
The deleted intermediate values exceed the preceding odd input. Thus $M=\operatorname{Col}_{\min}$, and a shortcut witness through $r$ takes at most $2r$ raw steps. We use positive integer starts, including time zero. Unless stated otherwise $B\ge1$. A finite minimum on a segment beginning later will be specified separately.

**[P]** Tags govern the following statement, argument, list or table until another tag intervenes. **[P]** means a paper deduction, with inputs identified. **[C]** means a finite exact check. **[R]** marks a refutation or a limitation of an argument. **[H]** identifies a question left open. No computer check here certifies an asymptotic theorem.

| Status | Population | Upper bound for the fraction missing the stated floor |
|---|---|---|
| [P] | Primes, fixed $k$-almost primes, distinct sums of two squares up to $X$ | $\ll B^{-0.07219}$ at floor $B$, within $K\log(2x)$ shortcuts |
| [P] | $y$-smooth integers up to $X$, $y\ge X^\epsilon$, fixed $\epsilon>0$ | Same, with an $\epsilon$-dependent constant |
| [P] | $P(n)$ for an eventually positive integer polynomial of fixed degree $D\ge1$ | $\ll_P B^{-c_P}$ at floor $B$ within $K_P\log(2n)$, for some $c_P>0$ |
| [P] | Every $(X,X+H]$, $X\ge H\gg X/(\log X)^{1/(2\beta)}$, $\beta=4.116201$ | $\ll B^{-0.07219}$ at floor $B$ within $K\log(2X)$ |
| [P] | Every translate, $1\le H\le X$ | $\ll B^{-0.07219}$ at floor $B X/H$ within $K\log(2H)$ |
| [H] | Every translate of length $X^\theta$, fixed $0<\theta<1$ | The arbitrary diverging **absolute** floor is unresolved here |
| [H] | General $3^n+c$ or $2^n+c$ | No general arbitrary-floor result here |

**[P]** For the absolute-floor rows the proportion reaching $f(x)$ tends to one for **every** $f(x)\to\infty$, however slowly. Indeed, fix $B$, discard the finitely many small arguments with $f(x)<B$, take an upper limit, then send $B$ to infinity. For polynomials one can also use $f(n)$ directly. For the relative-floor row use $f(x)X/H$ when $H\to\infty$. No monotonicity is needed. All implied constants are independent of the floor. The stronger exponents and the polynomial proof use ineffective inputs. Here $A\ll B$ means $A\le C B$ with a constant independent of the varying parameters. For a real interval of length $H$ we normalize by $H$, which differs from its integer count by at most one.

**[R]** None of this establishes convergence to 1 for all starts, or even density one at the fixed floor 1. The distinction is important on the control maps.

### [P] Dependencies and context

**[P]** I use the integer theorem from *Almost-bounded Collatz orbits in natural density*, §§3–4 and 6–7, including its nested-interval repair. The only stronger-than-elementary local count used from it is specified in §1. The appendix includes the stronger argument so that no separate manuscript is needed to check (3). The polynomial proof builds on §§117.1–117.4 of *Collatz Trajectories on Thin Sequences, and the Circuit and Online Complexity of Parity Coding*. The two external estimates flagged there are replaced below for the cases needed here. The elementary merger argument follows §§1–2 of *Coalescence of Shifted Orbits and the Entire Dynamics of the Canonical Extensions*.

**[P]** [Tao, Theorem 1.3 and §7](https://arxiv.org/pdf/1909.03562) treats logarithmic density and the Fourier problem for Syracuse offsets. [Petojević and Tamura, Corollaries 12.44 and 13.35](https://arxiv.org/pdf/2611.39424#page=65) already give qualitative prime transfer and Hölder bounds for invariant sets, including primes and sums of two squares. Their prime exponent in Corollary 13.35 is $1/3$ on the integer density. The issue addressed in §3 is a uniform finite-deadline bound with arbitrarily small loss in the exponent. [Synchronization of growing Collatz blocks, Lemma 2](https://rstation.ai/problems/collatz/papers/124) and [The asymptotic frequency of permanent disagreements, C1355](https://rstation.ai/problems/collatz/papers/355) explain the relevant pair and lift estimates. [Collatz first passage in translated intervals](https://rstation.ai/problems/collatz/papers/191/v2) concerns thresholds tied to the interval length. No priority claim is made.

## 1. [P] Words, clocks and the integer input

**[P]** For $s$ shortcut steps let $w_j=T^jx\bmod2$, $k_i=\sum_{j<i}w_j$, $k=k_s$. Then
$$
 2^sT^sx=3^kx+F(w),\qquad F(w)=\sum_{j<s}w_j2^j3^{k-k_{j+1}}.
 \tag{1}
$$
For positive starts and also for the signed extension, each word corresponds to exactly one residue $-3^{-k}F(w)\bmod 2^s$. Indeed lifting by $2^s$ changes the image by the odd integer $3^k$, so the next bit splits the two lifts. Write $b_i=\lambda k_i-i$, $E_i=T^ix-2^{b_i}x$. At a new minimum of $b_i$, each additive $1/2$ is propagated by a multiplier at most one. Hence $0\le E_i\le i/2$ there. At arbitrary times $0\le E_s\le(3/2)^s-1$, and also $E_s<3^k$ by (1).

**[R]** A full word of length $r$ requires modulus $2^r$ for exact coding. This is a statement about full words. An absolute height test also depends on the quotient, and its least modulus on a finite interval need not be $2^r$. There is no such single modulus asserted by the integer proof. Its effective comparison at log height $t$ reads $b=\lfloor t/100\rfloor$ odd gaps through halving clock $3b$, using $2^{3b+1}$, or $3\cdot2^{3b+1}$ for an entering trit. Its output congruence is modulo $3^{b+1}$ on odd endpoints. The next test is on the actual endpoint with the elapsed budget removed. The local elementary failure test uses $2^m$ on a width $2^m$. The longer protected search in the enhanced count is a deterministic counting argument, with no assertion of complete periods at that length.

**[C]** The fair-word mean loss is $0.20751874<\mu<0.20751876$ bits per shortcut, with $4.8188<1/\mu<4.819$. A word meant to realize the mean loss $\log(X/B)$ has modulus about $(X/B)^{1/\mu}$. The factor for $s$ steps at half weight is $(3/4)^{s/2}$.

**[P]** Here is the input used below. Set
$$
 c_* = 1-0.927805018,\qquad c_{\rm el}=1-H_2(1/\lambda)
$$
with $H_2$ binary entropy. For every $c<c_*$, $c>0$, some $K,A$ give
$$
 \#\{x\le X:M_{K\log(2X)}(x)>B\}\le A X B^{-c},\qquad 1\le B\le X .
 \tag{2}
$$
The elementary range $c<c_{\rm el}$ has an effective proof in the cited integer analysis. The local input for the enhanced version is that for every $d<c_*$ there exist fixed $\epsilon>0,C_1\ge1,A_1$ such that, in **any** interval of length $2^m$,
$$
 \#\{y:b_i(y)\ge-\epsilon m\text{ for }0\le i\le\lceil C_1m\rceil\}
       \le A_1\,2^{(1-d)m}.
 \tag{3}
$$
The interval version uses differences of rows, whose initial magnitudes are bounded by the width independently of the location. In the separated-observation proof the starting translate cancels in every balanced difference. The data words have total length $(1+\sigma)m$. After each word the search uses a protected length $H_{i+1}m$ inside $H_i m$, where $H_i=2+(J+1)H_{i+1}$, $H_{\rm last}=2$ and $J=\lceil 2/\epsilon\rceil+3$. This nesting is essential for the higher moment count. For $d<c_{\rm el}$, take $C_1=1$ and use the binomial upper tail at weight $(1-\epsilon)m/\lambda$ on a complete period. This gives (3) directly. Section 6 derives (2) from (3) and a local comparison, including the translated version.

**[C]** The accompanying arithmetic certificate rechecks the numerical part of the enhanced input. For $q=157/250$, $m=11$, $D_0=2^{17}/q^{11}$ let $b_x=\lceil D_0 q^{k_m(x)}(1-q)^{m-k_m(x)}\rceil$ on the cyclic group of size 2048. With $P_3=\sum b_x^3$, $S_{ab}=\sum b_x b_{x+a} b_{x+b}$, put $d_{ab}=\lceil2^{32}S_{ab}/P_3\rceil$, $t_0=2^{38}$, $t_{i+1}=\lceil t_i d_{ab}/2^{32}\rceil$. The result is
$$
 P_3=17975924924906859,\quad \sum_{a,b}t_4=555773465815258.
$$
For $e^+=(P_3/D_0^3)^4 2^{-38}\sum t_4$, $u=1/\lambda$, the upper cost
$$
 H_2(u)/2-u\log q-(1-u)\log(1-q)+(\log e^+)/132
 <0.927805017263827
$$
has negative drift coefficient $H_2(u)/2-u\log(q/(1-q))<0$. Also $0.050044472811669<c_{\rm el}<0.050044472811670$. The finite calculation is a check of constants, with the higher moment inequality itself taken from the stated input.

**[R]** Plain inclusion gives an exceptional prime fraction $O(\ln X\, B^{-c})$, enough for $(\ln p)^{13.86}$ on dyadic octaves with $c=0.07219$. It says nothing useful for all slowly growing floors. [Brun–Titchmarsh](https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem) bounds the total in a reduced class for $q<X$ by $2X/(\varphi(q)\ln(X/q))$. For $q=2^s\le\sqrt X$ this is at most $8X/(q\ln X)$ for $s\ge1$. It does not impose upper density on every subset of that class. The usual [Bombieri–Vinogradov bound](https://people.math.harvard.edu/~landesman/assets/analytic-number-theory-notes.pdf#page=102) up to $\sqrt X/(\ln X)^A$ with suitable $A$ sums a maximum discrepancy per modulus. Summing over all selected residues can lose their number. A Selberg square has coefficients of both signs after expansion. One-sided upper bounds on the divisor counts of the unknown bad set cannot simply be substituted. Section 3 needs none of these prime-distribution estimates at growing modulus.

## 2. [P] A binary merger bound with elementary constants

**[P]** Use uniform binary digits, equivalently counting complete periods of any finite test. A counted merger means equality of state and of accumulated odd count, including any initial count. Once equal they remain equal. For two arms $x,3^m x+b$, the second with $m$ extra counts, let $D$ be the first counted merger. We need only
$$
 \Pr(D>s)\ll (1+|b|^{1/10})/\sqrt{s+1}\qquad(m=0,1).
 \tag{4}
$$
Here $x$ is binary Haar and $b$ is an integer. At any cut orient the larger-count arm second, and take $b\ge0$ at level zero by interchange. The lower-count arm has an odd coefficient on the unread quotient, hence a fresh Haar lift. By substitution the alternatives with equal probabilities are
$$
\begin{array}{c|cc}
 b\ {\rm even}&(m,b/2)&(m,(3b+1-3^m)/2)\\
 b\ {\rm odd},\ m>0 &(m+1,(3b+1)/2)&(m-1,(b-3^{m-1})/2)\\
 b\ {\rm odd},\ m=0 &(1,(3b+1)/2)&(1,(1-3b)/2).
\end{array}
$$
Fold negative intercepts at zero. Put $Z=|b|/3^m$. The update satisfies $Z'\le LZ+1$ with $L=1/2,3/2$ according to the lower arm bit (both may be $1/2$ in the last row). For $0<a<1$, $\mathbb E(L^a\mid{\rm past})\le\rho_a=(2^{-a}+(3/2)^a)/2<1$.

**[P]** At positive level $m$, $j$ common steps require $b+(3^m-1)x=0\bmod 2^j$. The expected time to and including a mismatch is at most $2+v_2(3^m-1)\ll1+v_2(m)$, by repeated squaring. At mismatches the level makes fair nearest-neighbor jumps. Starting at 1 and killing at 0, its mass at $h>0$ after $i$ jumps is at most $C h(i+1)^{-3/2}\exp(-c h^2/(i+1))$ by reflection, subtracting the two binomial probabilities started at $1,-1$ and using their ratio. Summing with $1+v_2(h)$ costs $O((i+1)^{-1/2})$ since $\sum_{h\le u}(1+v_2(h))\le2u$. Thus an excursion from level 1 has expected length truncated at $n$ of order at most $\sqrt n$, uniformly in the intercept. The same holds for an epoch from zero consisting of one step and any ensuing excursion.

**[P]** For such a duration $T_0\ge1$, iterate $Z_{T_0}\le Z_0\prod_{i<T_0}L_i+R_{T_0}$ with $R$ started at zero and updated by $LR+1$. The product to the $1/10$ power has expectation at most $\rho_{1/10}$ by stopping the nonnegative supermartingale after the first step and applying Fatou. At deterministic times $\mathbb E R_i^{1/2}\ll1$. On $2^j\le T_0<2^{j+1}$, Hölder bounds the contribution to $\mathbb E R_{T_0}^{1/10}$ by $O(2^{j/5}2^{-2j/5})$ using the truncated length estimate. Thus the expected next $Z^{1/10}$ at zero is bounded by $\rho_{1/10} Z_0^{1/10}+O(1)$.

**[P]** Outside a fixed finite set at zero the drift is at most $-1$, bounding the expected epochs to that set by the starting potential. From even $b>0$ one can halve. From odd $b>1$ choose $(1,(1-3b)/2)$, halve the intercept while even and take the down step. The resulting magnitude is at most $(3b+1)/4<b$. From 1 the path goes through $(1,2),(1,1),(0,0)$. From the finite set a bounded number of epochs therefore has a common positive absorption probability. The expected return cost on failure, weighted by its probability, is bounded by the drift estimate over that bounded trial. Summing the geometric series gives $O(1+Z_0^{1/10})$ expected epochs. Allow an initial excursion if $m=1$. Summing their conditional truncated lengths and dividing by $s$ proves (4).

**[R]** Counted merger is a binary event because equal counts cancel the unread quotient. Equality of states alone need not have this property. A different offset can also obstruct merger. For $3x+5$ equal counts and equal states for a shift $h$ imply $5\mid3^k h$ by (1) with $5F$, hence $5\mid h$.

## 3. [P] A sieve on sets with a common future

### 3.1 [P] The transfer inequality

**[P]** On $[X,2X)$, $X=2^L$, let $s=\lfloor L/4\rfloor,\ R=2^s,\ Q=X/R$. Write $x=Rq+r$, $Q\le q<2Q,\ 0\le r<R$. Extend $T(0)=0$ just for coding. Partition the residues into classes $A$ by the pair
$$
 (k_s(r),T^s r).
$$
Then $T^s x=3^{k_s(r)}q+T^sr$ is constant for fixed $q,A$. Let $S$ be one of the following sets, with its indicated order of density $\delta$ on this octave.

| [P] Set $S$ | $\delta$ |
|---|---|
| primes | $1/\ln X$ |
| $\Omega(x)=k$ or $1\le\Omega(x)\le k$, fixed $k\ge1$, factors with multiplicity | $(1+\ln\ln X)^{k-1}/\ln X$ |
| distinct integers representable as two squares, allowing zero | $1/\sqrt{\ln X}$ |

**[P]** For every fixed integer $m\ge2$, under uniform counting of $x$,
$$
 W(q,A)=\frac{1}{\delta |A|}\sum_{a\in A}1_S(Rq+a),\qquad
 \mathbb E W^m\ll_{k,m}1 .                                               \tag{5}
$$
Consequently for **every** subset $E$ of the possible time-$s$ states,
$$
 \frac{\#\{x\in S\cap[X,2X): T^s x\in E\}}{|S\cap[X,2X)|}
 \ll_{k,m}\left(\frac{\#\{X\le x<2X:T^sx\in E\}}{X}\right)^{1-1/m}.
 \tag{6}
$$
Indeed the event is constant on each $q,A$ and its weighted expectation is bounded by Hölder. This is an averaged comparison for arbitrary endpoint sets. No pointwise prime multiplicity is assumed.

**[P]** The denominators are $\gg X\delta$. For primes use the prime number theorem. For the almost primes take $k-1$ distinct small primes $\le X^{1/(2k)}$ with product $a$, then a prime in $[X/a,2X/a)$. The latter is uniquely the largest. The reciprocal sum of such $a$ is $\gg_k(1+\ln\ln X)^{k-1}$ by Mertens, with repeated choices negligible by $\sum p^{-2}<\infty$. For two squares use [Landau's theorem, as reviewed by Moree](https://arxiv.org/abs/2409.03428). We use the ordinary reciprocal-prime formula and its fixed-modulus version $\sum_{p\le z,\ p\equiv3\bmod4}1/p=\tfrac12\ln\ln z+O(1)$, for example [Williams, §3](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).

### 3.2 [P] Removing the singular factors

**[P]** Choose $r$ uniformly, then sample $r'$ uniformly from $A(r)$. Their joint mass at $a,b$ is $1_{A(a)=A(b)}/(R|A(a)|)$. Thus the total variation distance from the pair $(r+h,r')$, on the ordinary integer grid, is exactly the fraction of $a$ for which $a+h$ is outside the range or changes class. For $1\le h\le s$ this is
$$
 \le h/R+O((1+h^{1/10})/\sqrt s)=O(s^{-2/5})                         \tag{7}
$$
by (4). Equality of classes inside the range is precisely counted merger by $s$.

**[P]** For any fixed $D>0$, put $V(d)=\prod_{p\mid d}(1+D/p)$ for $d\ne0$. Then
$$
 \mathbb E[1_{r\ne r'}V(r-r')]\ll_D 1 .                                \tag{8}
$$
To see this, keep only primes $\le s^2$, defining the truncated product $V_0$ also at zero with every such prime included. For $0<|d|\le R$ the omitted factor is at most $\exp(Ds/s^2)$. The supremum of $V_0$ is $O_D((1+\ln s)^D)$ by Mertens. Average (7) over $1\le h\le s$. For any integer $d$, expanding the truncated product and counting a congruence in $h$ gives
$$
 \frac1s\sum_{h=1}^s V_0(d+h)
 \le\prod_{p\le s^2}(1+D/p^2)+s^{-1}\prod_{p\le s^2}(1+D/p)\ll_D1.
$$
The error from (7) times the supremum is bounded. This proves (8), including the case of small $s$ by increasing constants.

**[P]** In expanding (5) take $m$ independent uniform members of the same random class, selected with class probability $|A|/R$. Each pair has the law above. Repetitions have probability at most $\binom m2\#\{A\}/R$. For $k_s\le .55s$ there are $O(s3^{.55s})$ classes since $T^s r<2\cdot3^{k_s}$. The remaining classes are bounded by the number of such residues, $O(R e^{-.005s})$ by the fair binomial tail. Thus repetitions cost exponentially little even after multiplication by $\delta^{-m}$. On distinct tuples let $\Delta=\prod_{i<j}|a_i-a_j|$. By Hölder across pairs, (8) implies a bounded mean of $\prod_{p\mid\Delta}(1+D/p)$ on these tuples. Indeed raising one factor to a fixed power only increases the constant $D$ needed in (8).

### 3.3 [P] The sieve calculation in the high quotient

**[P]** Fix a distinct tuple. Put $D_s=Q^{1/20}$, $z=D_s^{1/(100m(k+1))}$, taking $k=1$ outside the almost-prime case. Use primes $2m<p\le z$ not dividing $\Delta$. For ordinary prime factors, the forbidden event is that some $Rq+a_i$ is divisible by $p$. It has density $g(p)=m/p$ since $p\nmid R$. For sums of two squares use only $p\equiv3\bmod4$ and forbid valuation exactly one, giving $m(p-1)$ classes modulo $p^2$, density $g(p)=m(p-1)/p^2$. Such a prime dividing a sum of two squares divides both summands' bases, since $-1$ is a nonsquare. These exclusions suffice for an upper bound.

**[P]** For $\Omega\le k$, each form exceeds $z^k$ and has at most $k-1$ distinct sieving primes among its divisors. Enumerate the squarefree product $d$ of the exceptional primes across the tuple, $\omega(d)\le m(k-1)$, imposing membership in one of $m^{\omega(d)}$ progressions modulo $d$. Sieve the remaining primes. Otherwise take $d=1$. In the new progression index, every remaining modulus has its original density by coprimality. The interval has count $N=Q/d+O(1)$.

**[P]** Here is the upper-bound sieve including rounding. For remaining squarefree products $e\le D_s$ extend $g$ multiplicatively and put $h(e)=\prod_{p\mid e}g(p)/(1-g(p))$, $G=\sum h(e)$. Determine weights by
$$
 \sum_{e:\,l\mid e}\lambda_e g(e)=\mu_{\rm Mob}(l)h(l)/G .
$$
Inversion gives $\lambda_1=1$ and $|\lambda_e|\le h(e)/g(e)\le 2^{\omega(e)}\le e$. The square of the sum of $\lambda_e$ over products of violated primes majorizes the sifted indicator. The main quadratic form is
$$
 \sum_{e,f}\lambda_e\lambda_f g([e,f])
 =\sum_l h(l)^{-1}\left(\sum_{l\mid e}\lambda_e g(e)\right)^2=1/G
$$
since $1/g((e,f))=\sum_{l\mid(e,f)}1/h(l)$. Per pair the progression count differs from its mean by at most $[e,f]^2$, covering also the prime-square sieve. Thus the sifted count is at most $N/G+O(D_s^8)$. This expansion uses exact main terms for **all** progression indices.

**[P]** The full product $\prod(1-g(p))^{-1}$ gives the sum of all $h$. Under the corresponding probability the expected natural logarithm of the product of included primes is $\sum g(p)\ln p\le 2m\ln z$ for large $z$ by Mertens. Markov leaves at least half the weight up to $D_s$. The omitted primes dividing $d$ cost at most $2^{m(k-1)}$, those dividing $\Delta$ at most $\prod_{p\mid\Delta}(1+2m/p)$. Mertens therefore gives
$$
 G^{-1}\ll_{m,k}(\ln X)^{-m\alpha}\prod_{p\mid\Delta}(1+2m/p),
 \quad\alpha=1\ \text{or}\ 1/2
$$
respectively for the ordinary and two-square sieves. The sum of $m^{\omega(d)}/d$ costs $O_{m,k}((1+\ln\ln X)^{m(k-1)})$ by expanding powers of $\sum_{p\le z}m/p$. There are $O_{m,k}(D_s^{1/100})$ progressions in all since $d\le z^{m(k-1)}$. The total error $O_{m,k}(Q^{8.01/20})$ is absorbed by $Q\delta^m$. After division by $Q$, the joint probability is $O_{m,k}(\delta^m\prod_{p\mid\Delta}(1+2m/p))$. Averaging proves (5). No zero-free region for varying characters or assumption about exceptional zeros enters.

**[P]** The same conclusion holds with $\omega=k$ counting distinct prime factors. Remove first the integers supported on at most $k$ primes $\le z$, at most $O_k(z^k(1+\log X)^k)$ even allowing prime powers. This is negligible for every exponent here. All others have at most $k-1$ distinct sieving primes. The denominator construction above still works.

### 3.4 [P] Deadlines and consequences

**[P]** For $B\le X^{1/2}$ every input in the octave stays above $B$ through $s$ since $T^i x\ge x/2^i$. Take $E$ in (6) to be the states missing $B$ for the remaining $r-s$ steps with $r\ge K\log(4X)$. By (2) the integer fraction is $O(B^{-c})$. Thus the sample fraction is $O_m(B^{-c(1-1/m)})$. For $B>X^{1/2}$ inclusion costs $O(\ln X\,B^{-c})$, absorbed by any fixed strict exponent loss. Floors at or above $2X$ give zero. The upper sample counts on each octave follow from (5) or its first moment. Summing complete dyadic octaves up to the next power of two costs a constant factor for these populations, by the lower bound on a full octave below the cutoff. Increasing $K$ makes the deadline $K\log(2x)$ at each start.

**[C]** One may take $c=.072194,\ m=20000$ since $c(1-1/m)>.07219$. The same reasoning with $c=.0500444,\ m=200000$ gives $>.050044$ using the elementary integer exponent. The large moment orders are for a numerical comparison. They give no practical onset.

**[P]** Smooth numbers have a different simple range. Write $\Psi(X,y)$ for their count, including 1. For fixed $u\ge1$, $\Psi(X,X^{1/u})\sim \rho(u)X$ with $\rho(u)>0$ by [Dickman's theorem, reviewed by Granville](https://math.utoledo.edu/~codenth/Spring_13/3200/NT-books/Smooth_Numbers-Computational_Number_Theory_and_Beyond-Granville.pdf#page=2). Inclusion proves the full integer tail for $y\ge X^\epsilon$. For general $y$ it gives $\ll\min(1,X B^{-c}/\Psi(X,y))$. When $2\le y<3$ the starts are powers of two and reach 1 deterministically. For fixed $y\ge3$ let $j=\pi(y)$. Counting exponent vectors gives $\Psi(X,y)\asymp_y(1+\log X)^j$ by boxes inside and outside the defining simplex. Those with $v_2(x)<g$ number $O_y((1+g)(1+\log X)^{j-1})$. Hence for $g\to\infty,\ g=o(\log X)$ almost all these starts at least drop by $2^g$ by initial halvings.

**[H]** A general arbitrary-floor theorem in the vanishing-density smooth range is not proved here.

## 4. [P] Forgetting an entering ternary progression

### 4.1 [P] Primitive frequencies with a shortened word

**[P]** Let $G_i$ be independent with $\Pr(G_i=e)=2^{-e}$, $e\ge1$, $A_i=\sum_{j\le i}G_j$ and $Y_b=\sum_{j=1}^b3^{j-1}2^{-A_j}$. In ternary rings the powers of two are inverted. Write $\chi_r(u)=\exp(2\pi i (u\bmod3^r)/3^r)$. For every $P>0$, uniformly for $.84r\le b\le r,\ 3\nmid t$,
$$
 \mathbb E\left|\mathbb E(\chi_r(tY_b)\mid\mathcal D)\right|
       \ll_P r^{-P},                                                    \tag{9}
$$
where $\mathcal D$ consists of adjacent pair sums and any last singleton. In particular the joint coefficient marked by $1_{A_b=w}$ has this bound. This extends the marked estimate needed at $r=b,b+1$ in the integer argument.

**[P]** Conditional on pair sums, splits are independent and uniform. At pair start $i$ with $2i$ heads already read put $a=A_{2i}$, $R_i=r-2i$, and let $t_i$ be the balanced representative of $2^{-a}t\bmod3^{R_i}$. The second term in the pair is fixed. For pair sum 3 the first term has two phases whose difference is $t_i/4$ in that ring. If $|t_i|/3^{R_i}\ge1/8$, multiplication by four shows that the circular distance is at least $1/32$. Thus the product of conditional moduli is bounded by a product with factor $\rho=\cos(\pi/32)<1$ at every such marked pair and 1 elsewhere. We will also use the same argument with threshold $1/100$ and factor $\cos(\pi/400)$, so use the weaker of these bounds throughout. It suffices to use the first $N=\lfloor .42r\rfloor$ pairs.

**[P]** Realize the gaps by fair coin flips until successive heads. At a fresh pair start write $s=v_2(t_i)$, $t_i=2^s u$, $u$ odd, $R=R_i$. Then $s<\lambda R$. A trial reads through the first even-numbered head strictly past flip $s+W$ from that start, where for large $s$ we take $W=\lfloor(\log s)/5\rfloor$. The remaining flips after a trial are fresh. Trials can be continued virtually past $N$ pairs, using the same modulus rule until no pair fits in the conductor and factors 1 thereafter. Only completed trials within the first $N$ will be charged to the original product.

**[P]** For all large $s$, the expected factor product over a full trial is $\ll s^{-\delta_0}$ for an absolute $\delta_0>0$. Here are details of the randomization responsible for this saving.

1. Let $H$ be the number of heads in the first $s$ flips. Outside probability $O(e^{-c s})$, $H\le .55s$. In the next $W$ flips skip the first five and use disjoint groups of five. Each occurrence of $11011$ supplies an even-numbered head at its first or second position followed by a pair with sum 3. The selected position $j$ in the window depends only on $H\bmod 2$ and the window flips. If $2l$ heads have occurred at that position since trial start, $2l\le .55s+W$. The selected pair fits since $R>s/\lambda$.
2. At this position the new balanced frequency $t'$ obeys
$$
 2^j t'=u+z3^{R-2l},\qquad z\equiv-u\,9^l3^{-R}\pmod{2^j}.
$$
Its normalized phase differs modulo 1 from $z/2^j$ by at most $2^{-s-j-1}3^{.55s+W}\le2^{-.1s}$ for large $s$. This uses the balanced old representative, even if intermediate reductions have changed representatives.
3. Replace $H\bmod 2^{W+1}$ by uniform. The variation error is $O(2^{W+1}\exp(-c s/4^{W+1}))$, by Fourier inversion of the binomial law, since the nonconstant multipliers have modulus at most $\cos(\pi/2^{W+1})^s$. First charge the event $H>.55s$ in the actual experiment. The comparison product defined just by the selected $z/2^j$ is bounded and uses only the stated low bits. It does not require conditioning the idealized uniform variable on that event.
4. Given parity and window, $9^{\lfloor H/2\rfloor}\bmod2^W$ is now uniform on $1\bmod8$, by $v_2(9^{2^a}-1)=3+a$. For each selected $j$, $9^l$ is this variable times a fixed odd unit. Exposing bits in order, the fresh bit at position $j-1$ moves $z/2^j$ by $1/2$. With conditional probability at least $1/2$ its distance from zero is at least $1/4$, giving a mark in the actual comparison. Each selected position costs a fixed factor $<1$ in expected product. The number of patterns is binomial with success probability $1/32$ on $\lfloor(W-5)/5\rfloor$ trials. Averaging gives $O(e^{-c'W})$. Using individual flips to locate a subset of marks is valid after the pointwise product bound from conditioning on sums.

**[P]** For bounded $s$ enlarge $W$ to at least $3(s+2)$. With probability $4^{-(s+2)}$ the first $s+2$ pair sums are all 3. While the relative frequency is below $1/100$ and divisible by 8, its next representative is its literal quotient by 8, with modulus divided by 9. If it is small and not divisible by 8, the next relative magnitude is at least $(1-9/100)/8>1/100$. Hence a mark occurs. Every actual trial start has $R\ge .16r$, so these finitely many cases fit for large $r$. Together the bounds give expected products $\le\rho_0<1$ at $s<\sqrt r$, and $\le r^{-\delta_1}$ at $s\ge\sqrt r$ for some $\delta_1>0$.

**[P]** Call the two types short and long. If at least $C_P\ln r$ short trials or $C_P$ long trials complete by $N$, their product contribution in expectation is $O_P(r^{-P})$ for sufficiently large fixed $C_P$. To avoid conditioning on fitting, divide each full trial product by its predictable upper bound. The running product is a nonnegative supermartingale. Stop at the first count threshold or when the trial first reaches or exceeds $N$ pairs. This takes at most $N$ trials. On the event of enough completed trials, the threshold trial fits and the original product is at most the stopped product times the accumulated bounds. On the complementary event include at most one unfinished trial in the following coverage calculation.

**[P]** Except on an event of probability $O_P(r^{-P})$, the first $2N$ heads take between $1.63r$ and $3r$ flips by exponential binomial tails, and gaps through the first $10r$ heads are at most $O(\log^2 r)$. Every started trial begins by flip $3r$ and tests at most $\lambda r+O(\log r)$ flips before waiting for the next even head. The gap bound thus covers its overshoot. If neither count threshold was attained by completed trials, all short trials together and all window and overshoot costs use $o(r)$ flips. For the bounded list of long trial starts $i_1,\ldots,i_j$, it follows that
$$
                       \sum_{\nu=1}^j s_\nu>1.61r .                    \tag{10}
$$

**[P]** This is impossible for large $r$. Use integer coordinates
$$
 Z_\nu=2^{a_\nu}t_{i_\nu},\qquad a_\nu=A_{2i_\nu},\quad R_\nu=r-2i_\nu .
$$
They are nonzero, $Z_\nu\equiv t\bmod3^{R_\nu}$, $|Z_\nu|\le2^{a_\nu}3^{R_\nu}$, $v_2(Z_\nu)=a_\nu+s_\nu$. At infinity and 2 use coordinate forms. At 3 use $Z_1$ and $Z_\nu-Z_{\nu-1}$ for $\nu>1$, saving $3^{-R_\nu}$ for each difference. The product of all absolute values is at most
$$
                         3^{R_1}2^{-\sum s_\nu}\le2^{-(1.61-\lambda)r}.
$$
The height is at most $2^{5r}$. For fixed $j\ge2$, the [rational $S$-adic Subspace Theorem, Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2) places these vectors in finitely many proper rational subspaces. All forms are fixed. But successive valuations increase by at least the preceding long window $W\to\infty$, since the next start follows its full trial. No fixed nonzero rational relation can then hold, by the unique term of smallest binary valuation. For $j=1$, $s_1<\lambda r$ already suffices. There are only boundedly many dimensions to consider. This proves (9).

### 4.2 [P] From Fourier decay to the extra trits

**[P]** For $p<r\le1.015p$, let $h_w$ be the density of the subprobability $(Y_p\bmod3^r,A_p=w)$ relative to uniform measure on the ring. Write $P_{r-1}$ for averaging over the three lifts of every class modulo $3^{r-1}$. For any $A>0$,
$$
                    \sum_w\|h_w-P_{r-1}h_w\|_1\ll_A p^{-A}.             \tag{11}
$$
Split off the first $a=\lfloor .85r\rfloor$ gaps. Keep head clocks $v\in[1.9a,3a]$ and real $Y_a\le r^J$, losing $O(e^{-cr}+r^{1-J})$ since $\mathbb E Y_a=a/3$. At fixed $v$ the integers $2^vY_a$ are distinct. Subtract $3^{a-1}$, read the last gap from the binary valuation, divide and repeat, with the clock fixing the first gap. The retained density has supremum at most $r^J+3^r2^{-v}\le r^J+1$, because each word has mass $2^{-v}$. Its normalized $L^2$ norm is at most $(r^J+1)^{1/2}$.

**[P]** At fixed head and tail clocks the law is a convolution with the law of $3^a2^{-v}Y_{p-a}$ marked by its own clock. The difference in (11) retains exactly the frequencies prime to 3. Their tail conductor exponent is $r-a$, and $(p-a)/(r-a)>.90$ since $r\le1.015p$. Apply (9) to the tail, then Parseval and $\|g\|_1\le\|g\|_2$. Up to total clock $3p$ there are $O(p^2)$ clock pairs. The remaining mass is exponentially small. Choose $J>A+3$ and then the power in (9) larger than $A+J+5$. This proves (11). Summing (11) at successive conductors gives arbitrary inverse powers for replacing all lifts above $3^p$ by uniform ones. Only the joint marked law is being estimated. At clock $w=p$ the normalized conditional law is a point mass.

### 4.3 [P] Interval comparison

**[P]** Let $I$ have width $V$ and positive endpoints. Start uniformly on $I\cap(a+3^d\mathbb Z)$, $0\le d\le l/200$, with $2^l3^d/V$ small. The joint law of $(k_l,T^l x)$ differs from the unrestricted uniform-start law on $I$ by
$$
                       O_A(l^{-A}+2^l3^d/V)                            \tag{12}
$$
in total variation, uniformly in the translate and entering class.

**[P]** Each word of length $l$ and weight $p$ has $V/(2^l3^d)+O(1)$ starts by CRT. The image fills one progression of modulus $3^{p+d}$ in $3^p2^{-l} I+2^{-l}F$, with residue $2^{-l}(F+3^p a)$. Removing the real translation moves only $O(1)$ progression points since $2^{-l}F<3^p$. The total rounding cost is $O(2^l3^d/V)$. Discard $p<l/3$ at exponential cost. On reversing a fair word from its end to its $p$-th one, the distances to successive ones give the geometric gaps. The remaining leading zeros give weight $2^{w-l}1_{w\le l}$ on the joint law at $w=A_p$. The residue is $Y_p+3^p2^{-l}a$. The precision $p+d\le1.015p$ permits (11), summed over counts and clocks with the stated weights at most 1. Uniform lifting above $3^p$ removes dependence on $a$. Choosing an integer uniformly on the resulting progression is a probability kernel, which cannot increase variation. Averaging over entering classes with their actual sizes yields (12).

**[R]** Dropping $d$ extra trits before proving (11) would lose the selected progression information. Mixing only modulo $3^p$ does not imply (12).

## 5. [P] Polynomial inputs

### 5.1 [P] Local images

**[P]** Write $S_p(w)$ for the number of squares modulo $p^w$, and $U_p(j)$ for the number of unit squares at precision $j\ge1$. Exactly
$$
 S_p(w)=1+\sum_{0\le 2i<w}U_p(w-2i),\quad
 U_2(j)=
 \begin{cases}1&j\le2,\\2^{j-3}&j\ge3,\end{cases}
 \qquad U_3(j)=3^{j-1}.
$$
The 1 counts zero. At $2^j$, $j\ge3$, the odd image is $1\bmod8$ with four roots per value, since the kernel of squaring is $\pm1\bmod2^{j-1}$. At $3^j$ the unit image is $1\bmod3$ with two roots. Thus the exact image size at $2^w3^b$ is $S_2(w)S_3(b)$. As both precisions grow the local proportions tend to $1/6$ and $3/8$, with product $1/16$. For a nonzero square of valuation $2i$ the root count is $p^i$ times the unit kernel size at $w-2i$, and zero has $p^{\lfloor w/2\rfloor}$ roots. These are counts of residues and their multiplicities, not a uniform image distribution.

**[P]** For power $k$ replace $2i$ by $ki$, divide the unit group size by $(k,2)(k,2^{j-2})$ at $2^j,\ j\ge3$, and by $(k,2\cdot3^{j-1})$ at $3^j$. At $2,4$ the unit kernel has size $(k,\varphi(2^j))$. This follows from the sign and powers of 5 at 2, and the cyclic units generated by 2 at 3, by successive squaring or cubing. Multiply unit root counts by $p^{(k-1)i}$ for nonzero images of valuation $ki$. The zero class has $p^{w-\lceil w/k\rceil}$ roots.

**[R]** A list of $Y$ parameters has total variation at least $1-Y/2^t$ from the fair law of full length-$t$ words. Even the initial low bits of odd squares are biased. The proof below uses real rescaling to obtain new tests of shorter pieces. It never assumes that parity words on polynomial starts are jointly fair.

### 5.2 [P] Two parameter estimates

**[P]** Take $Y=2^L\le n<2Y$, $P\in\mathbb Z[x]$ of degree $D\ge1$ with positive leading coefficient. All arguments below are for sufficiently large $Y$, so $P(n)\asymp_P Y^D$, $P'(n)\asymp_P Y^{D-1}$.

**[P]** First, for a nonzero polynomial $F$ of degree $e\ge1$, the fraction of residues modulo $2^h$ satisfying $2^h\mid F(n)$ is $O_F(2^{-h/e})$. For large $h$ put $v=\lceil(h-v_2(\operatorname{lc}F))/e\rceil$. If there were $e+1$ such arguments distinct modulo $2^v$, Lagrange interpolation would express the leading coefficient as a sum of terms each of valuation at least $h-e(v-1)>v_2(\operatorname{lc}F)$. For constant nonzero $F$ the event eventually vanishes. Outside $2^h\mid P'(n)$, every value modulo $2^t,\ t\ge2h$, has at most $2^{2h}$ preimages. In one class modulo $2^h$ the difference valuation is exactly $v_2(n-n')+v_2(P'(n))$ by Taylor expansion, forcing agreement modulo $2^{t-h}$. Thus a fair-word test of probability $p_0$ at $t\le L$ costs
$$
                    O_P(2^{-h/D}+2^{2h}p_0).                            \tag{13}
$$

**[P]** Second, put $\nu=2^{-D-12}$. For $Y^{-D+1/16}\le\alpha\le Y^{-1/16}$, $2^b\le Q_0\le Y^\nu$, $Q_0$ integral, each arc of length $1/Q_0$ receives $O_P(1/Q_0)$ of the values $\{\alpha P(n)/2^b\}$. To check this let $1\le h\le Q_0$ and $\gamma=D!h\alpha\operatorname{lc}(P)/2^b$. Eventually $Y^{-D+1/32}\le\gamma\le Y^{-1/32}$. For $D=1$ geometric summation gives a normalized bound $O(Y^{-1/32})$. Otherwise approximate by $a/q$ reduced, $q\le R=\lfloor Y^{D-1/64}\rfloor$, $|q\gamma-a|\le1/R$. The numerator cannot be zero and $q\gg Y^{1/32}$.

**[P]** For the normalized exponential sum $S_h$, squaring and grouping by differences $D-1$ times, using Cauchy–Schwarz before each new difference, bounds $|S_h|^{2^{D-1}}$ by a constant times
$$
 Y^{-1}+Y^{-D}\!\!\sum_{1\le u_1,\ldots,u_{D-1}\le 2Y}
        \min(Y,\|\gamma u_1\cdots u_{D-1}\|^{-1}).
$$
Zero differences contribute the first term. Each intersection of translated intervals is an interval, and the last phase is linear, giving the summand. Products have $O_{D,\epsilon}(Y^\epsilon)$ representations by the divisor bound, obtained by absorbing each prime-power multiplicity $\binom{r+D-2}{D-2}$ into an arbitrarily small power of the prime power with fixed constants at small primes. In each block of $\lfloor q/2\rfloor$ consecutive products the fractional parts are separated by $1/(2q)$, by the approximation to $\gamma$. Thus each block costs $O(Y+q\ln(2q))$, and the bound is $\ll_{D,\epsilon}Y^\epsilon(1/q+1/Y+q/Y^D)\ll Y^{-1/128}$ after absorbing the log and choosing $\epsilon$ small. Therefore $Q_0\max |S_h|=o(1)$. The translated Fejér kernel $Q_0^{-1}|\sum_{j<Q_0}e^{2\pi ijx}|^2$ is at least $4Q_0/\pi^2$ on the desired centered arc, with average over the sample $1+o(1)$. This proves the assertion.

### 5.3 [P] Controlling all plausible continuations

**[P]** For binary Haar $z$, fixed $0\le v<1$, consider arms
$$
             3^jz+\lfloor3^j v\rfloor+e,\qquad
             0\le j\le J,\quad |e|\le M ,
 \tag{14}
$$
with initial counts $j$, $M\ge1$ integral. A partition by counted merger at step $s$ depends only on $z\bmod 2^s$. At equality the coefficient on the unread quotient is the same, and classes cannot split. If $N_s$ is their number, then
$$
                  \mathbb E N_s\ll 1+\frac{(J+1)(M+1)}{\sqrt{s+1}} .
 \tag{15}
$$
Indeed list the arms by level and then by consecutive shifts. Within each level adjacent arms use (4) with $m=0,b=1$. Across levels the new arm is three times the old plus an integer of size at most $4M+2$, so (4) applies with $m=1$. The first arm in either comparison is Haar. One plus the number of failed adjacent meetings bounds the number of classes.

**[P]** We give quantitative details to ensure the union over candidates remains harmless even for very slow floors. Set
$$
 t_0=\lfloor L/2\rfloor,\quad t_*=\lfloor(D-1/2)L/\mu\rfloor,\quad
 n_0=\left\lceil 2(D-1/2)/(\mu\nu)\right\rceil .
$$
Partition $[t_0,t_*]$ into $n_0$ blocks of lengths differing by at most one. Each length $b\asymp_D L$ is eventually at most $\nu L/2$. Put $a_i=4^{i-n_0}/1000$ for $0\le i\le n_0$, and $\kappa=a_0/(16D)$. First take $2\le B\le Y^\delta$ with $\delta>0$ sufficiently small depending only on $D$. Write $U=\log(2B)$. At successive cuts $t$, starting with $t_0$, outside probability $O_P(B^{-\kappa})$, we claim
$$
             |k_t-t/2|\le C_i\sqrt{LU},\qquad E_t\le B^{a_i}.           \tag{16}
$$
The constants are fixed before shrinking $\delta$. Bounded floors can always be included by enlarging the final constant.

**[P]** For a fair word of any length $b$,
$$
 \Pr\{\max_{l\le b}|k_l-l/2|>u\}\le2e^{-2u^2/b},\qquad
 \mathbb E E_b^{1/2}\le 2^{-1/2}\sum_{j\ge0}\rho_{1/2}^j<\infty.
$$
For the first inequality stop the exponential martingale for the centered fair walk and use $\cosh(v/2)\le e^{v^2/8}$. For the second sum the propagated additives using subadditivity and independence of subsequent letters. Apply (13) with $h=\lceil a_0\log B/8\rceil$, then Markov and the walk bound. This proves (16) initially.

**[P]** At a cut with (16), take $k_0=\lfloor t/2-C_i\sqrt{LU}\rfloor,\ J=\lceil2C_i\sqrt{LU}\rceil+2,\ M=\lceil B^{a_i}\rceil+1$ and
$$
 \alpha=3^{k_0}2^{-t},\qquad \alpha P(n)=z+v,\quad z\in\mathbb Z,\quad 0\le v<1 .
$$
The actual state is in (14). Its integer shift is $\lfloor\{3^jv\}+E_t\rfloor$. For sufficiently small $\delta$, $k_0\ge0$, $\log\alpha=-\mu t+O_D(\sqrt{LU})$ lies in the range of §5.2, and $2^b3^J\le Y^\nu$. Indeed $\mu/2>1/16$, $D-\mu t_*/L\ge1/2$ and $b\le\nu L/2$. The pair $(z\bmod2^b,\lfloor3^Jv\rfloor)$ specifies one arc of length $1/(2^b3^J)$. It is dominated by a fixed multiple of the product of the two uniform laws. All floors in (14) are determined by the fractional cell. This domination is used on a union over all arms, before selecting the true arm.

**[P]** Here are the bounds for that union in the comparison law.

* At dyadic cuts $s=1,2,4,\ldots<b$, select one representative per class and run to $\min(2s,b)$. Conditional on exposed bits each representative has a fresh Haar lift, since the coefficient of the unread quotient is odd. The probability that any centered increment in this segment exceeds $A\sqrt{s(U+\ln(b/s))}$ in absolute value is
$$
 \ll_D (1+C_i)(M+1)\sqrt{U b/s}\ e^{-2A^2U}(s/b)^{2A^2}
$$
by (15) and the maximum inequality. This is summable over cuts with total $O_{D,C_i}(B^{-1})$ for a fixed sufficiently large $A$. The first step costs at most 1. The thresholds sum to $O_A(\sqrt{bU})$ by geometric summation. An arm that merged earlier shares subsequent increments, so the bound applies to every arm. It gives the next count claim by increasing $C_i$.
* At $s=\lfloor b/2\rfloor$ measure residuals relative to $3^{j+k_s}2^{-s}(z+v)$ for each arm, with $k_s$ the increment on that arm. Uniformly over the actual $v$ in its cell, the magnitude is at most $E_s+(M+1)3^{k_s}2^{-s}$. The half moment of this upper bound is $O(\sqrt{M+1})$ by the fair-word estimates. With probability $1-O_D(B^{-1})$ all are $\le (LB)^{12}$, by summing over $O_D((1+C_i)\sqrt{LU}(M+1))$ arms. In a merged class the residual itself is identical. In the remaining segment of length $b-s$ the multiplier exceeds $2^{-\mu(b-s)/2}$ with exponentially small probability for each representative. By reducing $\delta$, the product of the latter bound and $(LB)^{12}$ is $o(1)$, and the exponential exception times (15) is $O_D(B^{-1})$. Finally the new additive term exceeds $B^{a_{i+1}}/2$ for any representative with probability
$$
       \ll_{D,C_i}(M+1)\sqrt U\,B^{-a_{i+1}/2}
            \ll_D B^{-\kappa}.
$$
This follows by conditional half moments, (15) and $a_{i+1}=4a_i$. For the selected true arm the residual at the next cut is exactly the additive term from the original start.

**[P]** There are finitely many cuts depending only on $D$, so these bounds prove (16). For clarity the choices of $\delta$ require only finitely many strict inequalities. First choose the walk constants recursively, then take $\delta$ so small that the count-induced changes in log scale and $\lambda J$ are each below $\nu L/4$, and $12\delta L$ is smaller than half the guaranteed contraction in each second half-block. Also take $\delta<.01$ with $1.001\delta$ strictly below each binary exponential tail rate measured per $L$, to absorb the number of representatives and the factor $\sqrt U$. The $O(\log L)$ terms are then negligible. There is no dependence of these choices on $B$ or $Y$.

### 5.4 [P] Exiting to a full interval

**[P]** At $t_*$, if $B>L^{100}$, enumerate the $O_D(L)$ possible counts satisfying (16) and $O(B^{.001})$ integer shifts. For each such count $k$, $\alpha_k=3^k2^{-t_*}$ gives $Z=\alpha_k Y^D$ between $Y^{.49}$ and $Y^{.51}$ for small $\delta$ and large $Y$. The integer $\lfloor\alpha_k P(n)\rfloor+e$ lies in a fixed multiple of this range of size $O_P(Z)$, with at most $O_P(1+Y/Z)$ preimages per value by the derivative. Thus (2) at $c=.05$ bounds the missed fraction by $O_P(L B^{.001-.05})$ plus the error in (16). This is $O_P(B^{-\kappa})$.

**[P]** For $B\le L^{100}$ we cannot afford the factor $L$. Use (14) again at $t_*$. Now $J=o(L)$, $M\ll1+B^{.001}$, and $Z=\alpha Y^D=2^{L/2+o(L)}$. The whole pair $(z,\lfloor3^Jv\rfloor)$ is dominated by a fixed multiple of independent uniform variables on the integers of $[c_1Z,c_2Z]$ and the $3^J$ cells, for fixed positive $c_1<c_2$ chosen with slack. Each cell has at most $1+O_P(Y/(Z3^J))$ preimages by the derivative, and $Z3^J=o(Y)$.

**[P]** Expose the fractional cell and $s=\lfloor L/100000\rfloor$ low bits of $z$. Uniform interval residues cost at most twice Haar, so the expected number of representatives is $O_D((M+1)\sqrt U)$. Given the exposed data, the remaining quotient ranges over consecutive integers uniformly. For **each** representative its endpoint is uniform on a progression of step $3^d,\ d=j+k_s\le J+s$, in an interval of width comparable to $Z3^d/2^s$. Both endpoints are comparable to that width since the original perturbation is $O(3^J+M)$ and the new translation is $O((3/2)^s)$. Width and location are between $Y^{.49}$ and $Y^{.51}$ for large $Y$.

**[P]** Take $l=\lfloor L/100\rfloor$. Then $d\le l/200$ eventually and $2^l3^d/V$ is exponentially small. By (12) with $A=10$, the probability of missing $B$ from step $l$ of this progression onward is bounded by $O_P(B^{-.05}+L^{-10})$ with a sufficiently large common $O_P(L)$ budget. Indeed all unrestricted starts in the comparison interval stay above $B$ through $l$ by the halving bound, and (2) applies on the whole comparable interval. The continuation after $l$ depends only on that endpoint. Sum over the representatives, conditional on the exposed data, and average. The result is
$$
 O_P\left(B^{-\kappa}+(1+B^{.001})\sqrt U\,(B^{-.05}+L^{-10})\right)
 =O_P(B^{-\kappa}).
$$
The use of representatives never conditions the integer law on the true choice of arm.

**[P]** For $Y^\delta<B\ll_P Y^D$, monotonicity at $Y^\delta$ gives the desired power with $c_P=\delta\kappa/D$. Larger floors than the maximum give zero. Summing parameter octaves proves the result up to any cutoff, after increasing the deadline constant and handling finitely many exceptional initial parameters. This includes squares and every fixed positive power. The exponent is deliberately small.

## 6. [P] Translated intervals and the absolute floor

### 6.1 [P] A relative tail uniform in the translate

**[P]** Write $a=X/H\ge1,\ t=\log H,\ I_t=(a2^t,(a+1)2^t]$. For floor $aB$ let $f_r(t)$ be the number of misses through $r$ in $I_t$, divided by $2^t$. Uniformly in $a$, for $0<c<c_*$,
$$
                f_r(t)\ll_c B^{-c},\qquad r\ge K_c(t+1).                \tag{17}
$$
For $B\ge2H$ there are no misses. For $a=1$ this proves the octave form of (2), with the same proof for half-open endpoints in the other direction. Summing the octaves gives (2).

**[P]** First suppose $t\le B^\xi$ with $0<3\xi<d-c$, $c<d<c_*$, and $B$ large. At a stage start write $Q_1=2^{b_i}$ for the global slope, $W=Q_1H$ for the transported width and $m=\lfloor\log W\rfloor$. Begin with $W=H$. While $W>B/4$, test for the first local drift below $-\epsilon m$ through $\lceil C_1m\rceil$ steps with (3). Each success is a new global slope record, and the new width has log at most $(1-\epsilon/2)\log W$ for large $m$. Thus through a first failure or exit the clock is bounded by $D_1=K_1(t+1)$ for fixed sufficiently large $K_1$, by geometric summation. For a survivor the exit is impossible. At a record with $W\le B/4$ the height is at most $(a+1)W+D_1/2\le aB$, since $D_1=o(B)$.

**[P]** At the first failed start $y$, fix $(i,k_i)$. Its range is contained in $Q_1 I_t+[0,D_1/2]$, of length $W+D_1/2\ll W$. By (3) and a bounded number of width-$2^m$ intervals there are $O(W^{1-d})$ such $y$. For each, the preimages lie in $[(y-D_1/2)/Q_1,y/Q_1]$, with $O(D_1H/W)$ integers since $Q_1\le1$. The clock pairs number $O(D_1^2)$. This gives $f_r(t)\ll D_1^3 B^{-d}\ll B^{-c}$ in the stated range. This count uses the width to choose the rank, even when $a$ is enormous.

**[P]** For larger $t$, (12) gives the shortcut recursion, for any $A>0$,
$$
 f_r(t)=\tfrac12 f_{r-1}(t-1)+\tfrac12 f_{r-1}(t+\lambda-1)+O_A(t^{-A})
 \tag{18}
$$
whenever $t$ is large, $\log B\le t/2$, $r\ge t/10$. The even image is the unrestricted half-scale interval. The odd image is one class $2\bmod3$ in $(3/2)I_t+1/2$. Removing the translation costs $O(2^{-t})$. Apply (12) with $d=1,\ l=\lfloor t/100\rfloor$ to this image. Every state in the comparison stays above $aB$ through these $l$ steps since $2^{t-l}>B$. Only its endpoint is needed for the residual test at budget $r-1-l$. The class density $1/3$ cancels the factor 3 in the scale, leaving weight $1/2$. This argument can also be made with the odd-gap recursion of the integer proof. Equation (18) gives a direct shortcut version.

**[P]** Iterate for $n=\lfloor t/4\rfloor$ steps at $t>B^\xi$ and high $B$. All intermediate log widths exceed $.7t$ and all budgets suffice for (18). The comparison log width is $t'=t-n+\lambda K_n$, $K_n$ a fair binomial. Outside exponentially small probability $.48n\le K_n\le .52n$ and $.9t\le t'\le .98t$. With $K_c$ large, $r-n\ge K_c(t'+1)$ there. The error per iteration of the whole block is $O_A(t^{1-A})$, including the exceptional binomial tail. Take a supremum over admissible budgets and sum the errors geometrically backwards from the last width above $B^\xi$, obtaining $O_A(B^{-\xi(A-1)})$. Choose $\xi(A-1)>c$. This proves (17), with bounded floors absorbed in the constant. There is no clock reset.

**[P]** For $H=X^\theta$, this gives a floor $X^{1-\theta}g(X)$ for every $g\to\infty$, with exceptional fraction $O(g^{-c})$. It also gives relative descent for $H=\exp((\ln X)^\alpha)$ or $H=(\ln X)^A$ whenever $H\to\infty$. The corresponding absolute floor is still $(X/H)g$.

### 6.2 [P] Averaging the possible clocks

**[P]** One can do better near a full octave. Let $R=\lfloor\sqrt t\rfloor$, choose a reduced $p/q$ with $1\le q\le R,\ |q\lambda-p|\le1/R$, and write $\Delta=\log(1+1/a)\asymp 1/a$. For **any** such denominator with $q\gg a$ we obtain
$$
 \frac1H\#\{X<x\le X+H:M_{K\log(2X)}(x)>B\}\ll_c B^{-c}
       \qquad (0<c<c_*).                                                \tag{19}
$$
Constants can depend on the lower comparison constant in $q\gg a$. In particular [Bondareva, Luchin and Salikhov, Theorem 1](https://m.mathnet.ru/links/79505d0269e906a6bf62eae1d2929560/cheb619.pdf#page=4) gives $\|q\lambda\|\gg q^{-\beta}$, $\beta=4.116201$, by taking the constant coefficient zero and dividing by $\ln2$. Finitely many small denominators are absorbed by irrationality. Dirichlet approximation gives a $q\gg R^{1/\beta}$, so the sufficient condition is $H\gg X/(\log X)^{1/(2\beta)}$, since then $t\sim\log X$. The weaker exponent $1/18$ follows from $\|q\lambda\|\ge (2-\lambda)q^{-9}$ in the integer proof. The denominator criterion can be stronger than either bound at particular scales.

**[P]** To prove (19), use $c<c'<c_*$ and first $B\le t^D$ for an arbitrary fixed large $D$. Apply (18) with its floor parameter set to $B/a$, i.e. actual floor $B$. The same proof works if $B/a<1$. Iterate $m$ steps, then average the resulting bounds over the $R$ integers $m_0=\lfloor t/4\rfloor\le m<m_0+R$. The comparison uses intervals
$$
    (X2^{\lambda k-m},(X+H)2^{\lambda k-m}],\qquad
    \text{weight }R^{-1}2^{-m}\binom mk ,
 \tag{20}
$$
and conditional counts divided by $H2^{\lambda k-m}$, with total recursion error $O_A(t^{1-A})$. All intermediate widths have log at least $.7t$ for large $t$. The remaining deadline uniformly covers (2) on every output octave by increasing $K$, since $m=O(t)$ and the largest output is $\le 2X(3/2)^m$. Use the shortest common remaining budget $r-m_0-R$ to upper bound every survival indicator.

**[P]** Put $u_0=\log X-\mu m_0$. In the unit log strip $[j,j+1)$, for intervals meeting that strip the weight in (20) is
$$
             \ll R^{-2}\exp(-c_1(j-u_0)^2/R^2).
$$
Indeed $2^{-m}\binom mk\ll m^{-1/2}\exp(-c_2(k-m/2)^2/m)$ by the central bound and successive ratios, and $\log X+\lambda k-m=u_0+\lambda(k-m/2)-\mu(m-m_0)$. For a **fixed point** in the strip, $k$ runs over an interval of length $O(R)$. Each $k$ allows at most two $m$'s, and $\lambda k\bmod1$ must be in a specified arc of length $\Delta$. In each block of $q$ consecutive $k$'s the points, after translation, differ by at most $1/R$ from a permuted $1/q$-grid. Thus at most
$$
               O((1+R/q)(1+q\Delta))=O(R/a)
$$
pairs cover the point. The inverse transported width is $O(a2^{-j})$. Multiplying gives per-integer weight $O(2^{-j}R^{-1}\exp(-c_1(j-u_0)^2/R^2))$. By (2), at most $O(2^jB^{-c'})$ common-budget misses occur in this strip, with zero if the floor exceeds its top. Sum the Gaussian over $j$, at cost $O(R)$. This gives $O(B^{-c'}+t^{1-A})$.

**[P]** For $B>t^D$, inclusion costs $O(a B^{-c'})$ by (2). Since $a\ll q\le\sqrt t$, choose $D(c'-c)>1/2$ and then $A>1+Dc$. The two estimates prove (19). More generally the proof in the polynomial-floor range gives $O((1+a/q)B^{-c'}+t^{1-A})$ without $q\gg a$.

**[C]** The exponent $1/(2\beta)$ lies strictly between $0.12147$ and $0.12148$.

### 6.3 [R] What the width condition does and does not show

**[R]** At fixed $(m,k)$ the unshifted image in (20) has the **same relative width** $H/X$ as the original. A large number of words does not give that many distinct centers. Precisely, in any one output octave, $O(R)$ possible intervals in (20) meet the octave, since the possible $k$'s span $O(R)$ and each allows $O(1)$ integers $m$. Their union occupies at most $O(RH/X)$ of its length. The integer rounding adds $O(R2^{-j})$ of strip $j$, negligible here. A test supported on this union collects the full comparison mass even if every octave fraction tends to zero when $H=o(X/\sqrt{\log H})$. This is a support obstruction to a deduction from **only** an arbitrary octave cardinality bound at this comparison step. It is not an example of a Collatz exceptional set. The interval carrying the actual affine translation at the end of width exhaustion can no longer be replaced for free.

**[H]** The exact least sufficient width for absolute almost-boundedness is unknown in this analysis. Neither the modulus bound nor the support obstruction proves failure of the desired statement at any $X^\theta$. Uniform control for every translate of that length would require further information about the particular survival sets. Even if every orbit reaches 1, there would be no positive lower width threshold for the unlimited-time question.

**[P]** For **almost every location** there is no such restriction. For any integer $1\le H\le X$, average the missed fraction over integer left endpoints in $[X,2X)$ with common deadline $K\log(6X)$. Each missed integer up to $3X$ occurs at most $H$ times. The mean is $O(B^{-c})$, and the proportion of intervals with fraction $>\eta$ is $O(B^{-c}/\eta)$. This also gives convergence in probability for every diverging floor, including for singletons. It has a different quantifier from (19).

## 7. [P] Exponential families

**[P]** For fixed integer $c$, $3^n+c$ has an elementary local law. For $1\le n\le N$, put $b=\lfloor(1-\epsilon)\log N\rfloor$, $0<\epsilon<1$. The order of 3 modulo $2^b$ is $2^{b-2}$ for $b\ge3$ by $v_2(3^{2^j}-1)=j+2$ for $j\ge1$. Its powers fill the two classes $1,3\bmod8$. Translation by $c$ preserves the bound of four times uniform residue density on complete periods, and the remainder costs $O(2^b/N)$. Thus $k_b=b/2+o_{\Pr}(b)$ by the binary bijection and binomial concentration. For $n\ge\sqrt N$ the additive term is negligible, hence
$$
                T^b(3^n+c)/(3^n+c)=N^{-(1-\epsilon)\mu+o_{\Pr}(1)}.
$$
In particular every fixed saving $n^{-\eta}$, $0<\eta<\mu$, holds as an upper bound on this ratio for density one of indices by choosing $\epsilon$ small. But even maximal halving cannot give a fixed power of the starting height within $b$ steps on this range of indices.

**[P]** Extend the shortcut to signed integers by the same formulas. For $0\le j\le n$,
$$
                  T^j(2^n+c)=3^{k_j(c)}2^{n-j}+T^jc .                 \tag{21}
$$
This follows by matching low bits, with no assumption about the orbit of $c$. In particular $2^n$ reaches 1, and $T^{2j}(2^n+1)=1+3^j2^{n-2j}$ through $2j\le n$. The latter gives the deterministic upper exponent $\lambda/2+o(1)$ in terms of the starting value. More generally if $c$ has an eventually periodic signed trajectory of odd frequency $\alpha$ with $\lambda\alpha<1$, (21) gives an upper bound $O_c(1+3^{\alpha n})$ at step $n$.

**[P]** For $2^n-1$, the signed anchor $-1$ is fixed, so $T^j(2^n-1)=3^j2^{n-j}-1$ through $j=n$. It reaches $3^n-1$ after exactly $n$ shortcuts, or $2n$ raw steps, with peak ratio to the start tending to infinity. The local $3^n+c$ estimate applies after this run. It still leaves a value exponentially larger than the original start on the typical set. The high excursion does not imply a large all-time minimum.

**[H]** These calculations do not prove density-one almost-boundedness for the general exponential families or for Mersenne starts.

## 8. [C] Census and verification

**[C]** The following are exact finite counts. The common cutoff is $10^6$ for integers, primes, semiprimes with multiplicity, 100-smooth integers and distinct positive sums of two squares. Squares and cubes use $1\le n\le20000$. Each short interval is $(10^{12},10^{12}+H]$. For $3x+1$ every tested minimum was 1. Let $\tau$ be the number of **raw** steps to first hit 1, with $\tau(1)=0$. The sum divided by the sample size gives the exact mean. Maxima list the first witness in increasing order. The last column counts starts whose first strict drop takes more than ten raw steps, excluding the nondropping 1.

| [C] Sample | Size | $\tau\le50$ | $\sum\tau$ | Max $\tau$ | Witness | Drop $>10$ |
|---|---:|---:|---:|---:|---:|---:|
| All | 1000000 | 39408 | 131434424 | 524 | 837799 | 125000 |
| Primes | 78498 | 2210 | 10708130 | 431 | 875681 | 19657 |
| Squares | 20000 | 221 | 3551309 | 623 | 324360100 | 0 |
| Cubes | 20000 | 29 | 5251143 | 737 | 2938955004224 | 2500 |
| Two squares | 216341 | 12247 | 26949936 | 506 | 939497 | 0 |
| Semiprimes | 210035 | 6082 | 28529226 | 524 | 837799 | 42048 |
| 100-smooth | 72271 | 6034 | 8689944 | 423 | 753207 | 6135 |
| $H=100$ | 100 | 0 | 23057 | 358 | 1000000000056 | 12 |
| $H=10000$ | 10000 | 0 | 2624861 | 663 | 1000000003049 | 1250 |
| $H=10^6$ | 1000000 | 0 | 258437089 | 981 | 1000000338604 | 125000 |

**[C]** Control basins are labelled by the smallest member of the eventual cycle. Divide each tuple by its row size for exact proportions. A second square row uses the same height ceiling as the prime and integer rows.

| [C] Sample | Size | $3x-1$ roots $1,5,17$ | $3x+5$ roots $1,5,19,23,187,347$ |
|---|---:|---|---|
| All | 1000000 | (327679, 323351, 348970) | (140991, 200000, 496421, 92970, 32530, 37088) |
| Primes | 78498 | (25476, 25618, 27404) | (13822, 1, 48606, 9093, 3294, 3682) |
| Squares through $10^6$ | 1000 | (325, 363, 312) | (157, 200, 502, 82, 29, 30) |
| Squares through $20000^2$ | 20000 | (6568, 6558, 6874) | (2778, 4000, 9942, 1773, 715, 792) |
| Cubes | 20000 | (6518, 6411, 7071) | (2742, 4000, 9970, 1867, 621, 800) |
| Two squares | 216341 | (70377, 70234, 75730) | (30113, 46450, 105185, 19655, 6974, 7964) |
| $H=10^6$ | 1000000 | (181437, 514122, 304441) | (207563, 200000, 444493, 25038, 21048, 101858) |

**[C]** On $3x-1$ the three observed raw periods are $2,5,18$ and no tested trajectory dipped below its eventual cycle minimum. On $3x+5$ the six periods are $4,3,8,8,44,44$. In the all-integer row 463891 starts dipped below their cycle minimum. Exactly 69618 had all-time minimum above 100. For primes these counts are 45494 and 6976, and for the 20000 squares they are 9217 and 1507. Thus a basin label and the actual minimum are different statistics.

**[P]** Divisibility by 5 is preserved in both directions by each step of $3x+5$, and the orbit from $5x$ is five times the ordinary orbit of $x$. Consequently the only prime reaching the cycle rooted at 5 is 5 itself. An assertion that every multiple of 5 joins it would require convergence of every ordinary start. The finite census verifies that equivalence on its samples.

**[R]** The $3x-1$ prime and square tuples are **not exactly equal in proportion** to the all-integer tuple at these cutoffs. Cross-multiplication suffices. This does not identify a causal effect of quadratic residues or establish different limiting densities. In particular $348970/10^6$ is a sample fraction, not a proved natural density.

### [C] Reproduction and finite checks

**[C]** Run `bash replay.sh` in the companion directory. The driver uses a 240000 KiB virtual-memory limit and a twelve-second timeout per compilation, executable and Python invocation. It builds both C11 sources at optimization level 2 with all requested warnings fatal, recomputes the two data files, runs the exact checks and compares the recomputed files with the retained ones. C arithmetic checks the raw multiplication bound before use, with a 128-bit unsigned intermediate. Every orbit must reach a separately verified cycle root before the cap of 10000 raw steps. No capped trajectory is assigned an outcome.

**[C]** The data file `census.tsv` uses whitespace-separated records. Period records give offset, root and raw period. Sample records give offset, sample, size, sum of actual minima, count above 100, count hitting the cycle root by 50, counts of first drops at 1 and 2 and observed after 10 on the path to the root, sum and maximum of root hitting times, first maximizing input, number dipping below the root, then the six basin counts padded with zeros. For controls a first drop after first arrival at the root is not sought. The complete file also includes both short subintervals, almost primes and smooth controls.

**[C]** The rectangle program groups ordered triples by cyclic gaps. Choose the smallest gap preceded by a strictly larger gap, giving a unique rotation for nonconstant triples since three does not divide 2048. The all-equal case has weight 1, exactly two equal has weight 3 and all distinct have weight 6, after allowing a common translation. It checks all $2048^2$ ordered shift pairs by multiplicity and $\sum S_{ab}=(\sum b_x)^3$. Each inner sum fits in 64 bits since $2048(2^{17})^3=2^{62}$. Directed rounding uses wider intermediates.

**[C]** The Python checks enclose logarithms by reducing to $1\le x\le2$, taking $u=(x-1)/(x+1)$ and summing $2u^j/j$ over odd $j\le103$ rounded down in units $2^{-132}$. The tail is below one unit and adding 53 units covers rounding. Other checks include exact geometric clocks and image classes, coalescing pairs, binary frequency lifts and valuation products, the sieve quadratic form with both ordinary and squared moduli, interval and grid counting, local power images, signed exponential identities, all cycle periods and maximizing witnesses, and independent control counts for two subsamples.

**[C]** The additional controls exercise the cycles of $5x+1$ at 13 and 17, binary parity coding for polynomials with carry-free addition and odd rule $((1+t)x+b)/t$ for bit masks $b=13,31,35$, and the four offsets $1,43,13,7$ on odd classes $1,3,5,7\bmod8$, respectively, forcing valuation two.

**[R]** For $5x+1$ the fair loss $1-\log(5)/2$ is negative. Carry-free parity coding supplies no ordinary real interval estimate or coprime integer sieve. The four-offset example lacks the fixed additive term in (1). Sign symmetry preserves many density estimates and permits nontrivial cycles. These controls test the scope of the deductions. They do not provide a criterion for reaching one.

**[H]** The principal unresolved requirements are uniform absolute floors on polynomially short intervals, unrestricted thin smooth samples and the late trajectories of exponential starts. The calculation does not settle the Collatz conjecture.

## Appendix [P] The translated local estimate behind the exponent

**[P]** To make the numerical result checkable independently of the earlier manuscript, here is the argument for (3), specialized to triples and fourth moments. Use the Subspace Theorem in §4.1. In this appendix a row is a trajectory starting in the specified interval of length $2^n$. Divide times and drifts by $n$. Say a quantity has exponent at most $u$ if its magnitude is $\le 2^{nu+o(n)}$. All numbers of cuts and the overall time bound in units of $n$ are fixed before $n$ grows. Rounding lengths down costs $O(1/n)$ in scaled quantities.

### [P] Separation of observations

**[P]** At finitely many fixed cuts, restrict to rows with the same counts at each cut. At an observation starting at $s_i$ with drift $u_i$, let $W_i$ be a fixed balanced integer combination of states (coefficients summing to zero), and $D_i=2^{-nu_i}W_i$. The same combination of the initial values has exponent at most 1 regardless of the translate. Between any two cuts, the normalized change has exponent at most minus the smallest scaled drift on that segment among participating rows. Indeed an odd step at time $j$ adds $2^{-b_j}/3$ to the normalized state, and an even step adds nothing.

**[P]** Suppose the disjoint observations have lengths $l_i$, $1\le i\le r$, $2^{nl_i}\mid W_i$, and any zero forces all zeros. Suppose $D_1$ has exponent at most 1, the $D_i$ have at most exponential size and $D_{i+1}-D_i$ has exponent at most $-d_i$. If
$$
 \min(d_i,u_{i+1})\ge u_i+\Delta_i-\zeta,\qquad
       \sum l_i>1+u_r-\sum_{i<r}\Delta_i+2r\zeta                         \tag{22}
$$
with fixed positive slack in the length inequality, then all $W_i$ vanish for large $n$.

**[P]** Otherwise take a sequence with no zeros. Write $K_i$ for the odd count at the cut and $K=K_r$. The vector of integers $Y_i=3^K D_i=3^{K-K_i}2^{ns_i}W_i$ lies along a subsequence in a minimal-dimensional rational subspace, of dimension $h$. None of its coordinate functionals vanish identically. Select a basis of coordinate functionals greedily from the left at indices $i_1<\cdots<i_h$, and from the right at $j_1<\cdots<j_h$. The index intervals $[i_b,j_b]$ cover every observation. Indeed the ranks of the prefix and suffix through any index sum to at least $h+1$ because of their shared nonzero functional, and the greedy prefix basis realizes each prefix rank, likewise for suffixes. In particular the left basis reaches its $b$-th independent coordinate no later than the right basis in increasing order.

**[P]** Project to the left basis. At 3 use its coordinates, at 2 the right basis, at infinity $Y_1$ and $Y_{i_b}-Y_{i_b-1}$ for $b>1$. These last forms are triangular in the left basis. The three systems are fixed rational forms, and their product of absolute values has exponent at most
$$
  1-\sum_b(s_{j_b}+l_{j_b}-s_{i_b})+\sum_b u_{i_b}-\sum_{b>1} d_{i_b-1}.
$$
Indeed at 3 we save $\lambda(K-K_{i_b})/n$ and at 2 we save $s_{j_b}+l_{j_b}$. The spans cover all the lengths, and telescoping (22) between successive left indices and from the last to $r$ bounds the last two sums together by $u_r-\sum_{i<r}\Delta_i+2r\zeta$. This gives a strictly negative exponent. The projected height is $2^{O(n)}$ at most. In dimension one the product formula contradicts the bound, up to fixed factors. In higher dimension the Subspace Theorem contradicts minimality. This proves (22).

### [P] Choosing protected blocks

**[P]** Choose $0<\sigma<1/10$, $M$ large with $l=(1+\sigma)/M,\ \lambda l<\sigma/4$, and finally $\eta>0$ sufficiently small compared with $l,\sigma/M^2$. Use $H_{M+1}=2,\ H_i=2+(J+1)H_{i+1}$, $J=\lceil2/\eta\rceil+3$. Require drift at least $-\eta$ through time $H_1$. At the start of data block $i$ the next $H_i$ units must stay at least at the starting drift $u_i$ minus $\eta$, true initially. Read length $l$, reaching drift $v_i$. From that end inspect $H_{i+1}$ units. If they drop more than $\eta$ below the current test start, advance to a minimum of the inspected interval and test again. Every advance is a new minimum since the data end. All first $J$ tests fit and $J$ failures would drop more than the available $(\lambda-1)l+\eta$. Hence the accepted next start has the required protection, and $u_i-\eta\le u_{i+1}\le v_i$. Between the data end and that start all drifts are at least $u_{i+1}$.

**[P]** At $z=u_{M+1}$ take a final observation, the guard, of length $g=3(1+z)/4+2\sigma$. Since $-\eta\le z\le(\lambda-1)(1+\sigma)$, we have $z<g<2$ with slack. Fix the selected cuts and all endpoint counts including the guard's. This partitions rows into $n^{O_M(1)}$ classes. Write $\Delta_i=u_{i+1}-u_i$. Distribute the weights $l+\Delta_i$ into four sets by always adding to a lightest set. Each weight is positive and at most $\lambda l+O(1/n)$, so each total is within $\sigma/3$ of the mean $(1+\sigma+z)/4+O(M/n)$. For every set $A$,
$$
                     g+\sum_{i\in A}(l+\Delta_i)>1+z+\sigma/2.           \tag{23}
$$

### [P] Counting triples

**[P]** A row is determined by all its data words. For two rows sharing them, their differences at data starts have the required binary divisibility by (1). The normalized forcing cancels on each shared block and the gap changes have exponent at most $-u_{i+1}$. A nonzero data difference after normalization has magnitude at least $2^{n(l-u_i)+O(1)}$. Hence a zero propagates in both directions since $l>\eta$. Apply (22) to the data observations with the telescoping $\Delta_i$ and total length $1+\sigma$.

**[P]** Form ordered triples agreeing internally on the guard word. Group them by the two guard-start differences from their first member. On block $i$ record for each corresponding pair of words $H,H_1$ the label
$$
 \left(f\bmod2^{nl},\ \left\lfloor f\,2^{-nl-n(v_i-u_{i+1})}\right\rfloor\right),
                     \qquad f=F(H)-F(H_1).
$$
For any one of the four sets in (23), its labels fix the group. Indeed compare two triples with matching labels there and take the difference of their corresponding differences. Equation (1) and equality of weights give the binary divisibilities at the selected starts, and internal guard agreement gives the guard divisibility. The second entry bounds the discrepancy of normalized forcing on the block by exponent $-u_{i+1}$. To the next selected start, or the guard, the gap and intervening blocks cost exponent at most $-u_{i+1}+O(M\eta)$. The next observed drift is at least $u_i+\Delta_i-O(M\eta)$. A zero propagates backwards because $l-u_i>-u_{i+1}+O(M\eta)$. Any earlier zero forces a guard zero since its nonzero normalized magnitude would have exponent at least $g-z>0$ whereas the accumulated error has exponent at most $O(M\eta)$. The first selected difference has exponent at most 1 by the initial width and the drift bound. Equations (22) and (23) now apply.

**[P]** Conversely a fixed group permits at most $2^{O_M(\eta)n+o(n)}$ full labels. From a common guard difference, propagate backwards by the normalized change estimate. At the start of block $i$ the unnormalized uncertainty has exponent $O(M\eta)$ since remaining drifts never fall below $u_i-O(M\eta)$. At its end the uncertainty has exponent $v_i-u_{i+1}+O(M\eta)$. The integer starting difference determines the residue label by (1), and once fixed, the end uncertainty times $2^{nl}$ divided by the second bin width costs at most $2^{O(M\eta)n+o(n)}$ bins.

**[P]** Let $L$ be the number of retained rows and $D_g$ the number of guard words. For each data block let $R_i(c)$ count triples of words of the prescribed weight with residue difference vector $c$. Put $E_i=\sum_c R_i(c)^4$. Convexity gives at least $L^3 D_g^{-2}$ common-guard triples, repetitions allowed. For each group and each set $A$, sum over its realized labels the products of the corresponding block counts with both entries fixed. Multiplying the four sums upper bounds the group's triple count by row determination. Apply Hölder across the groups, with exponent four for each set. Taking a fourth power of a label sum costs at most its multiplicity cubed times the sum of fourth powers. The sets of possible labels for different groups are disjoint in each $A$. Dropping the real bins after taking fourth powers increases the bound by positivity. Thus
$$
               L^3 D_g^{-2}\le 2^{O_M(\eta)n+o(n)}\prod_i E_i^{1/4}.       \tag{24}
$$

### [P] The finite moment inequality

**[P]** On an independent Bernoulli-$q$ word of length 11 let $\nu$ be the law of $F(H)3^{-\mathrm{wt}(H)}\bmod 2^{11}$. It is the reflection of the input residue law. Define the cyclic energy
$$
 e=\sum_{a,b}\left(\sum_x\nu(x)\nu(x+a)\nu(x+b)\right)^4 .
$$
On the prescribed weight slice one can normalize the residue labels by the same odd unit for every word. For four independent triples, discard the weight conditions after requiring equality of the normalized vector labels. For normalized score $V$, concatenation gives $V(HJ)=V(H)+2^{|H|}3^{-\mathrm{wt}(H)}V(J)$. Conditional on all prefixes the next eleven bits of each word therefore contribute independent samples of $\nu$ times individual odd units, with fixed translations including carries.

**[P]** Given agreement below, the chance of continued agreement across the four triples is at most the geometric mean of the four fourth-power sums of their vector laws by Hölder. For one triple that fourth-power sum is the probability its vector agrees in four independent copies. This is equivalent to the three differences from the first copy being identical across the three rows. Each row law is a unit permutation of the same law of three differences. Hölder across the three rows bounds this probability by the unscaled one $e$. Thus each full chunk costs at most $e$, with no assumption on dependencies between actual orbit segments.

**[P]** Put $h=H_2(u)$, $u=1/\lambda$, $C_q=-u\log q-(1-u)\log(1-q)$ and $A_q=u\log(q/(1-q))$. Divide the probability bound by the common probability of each twelve-word choice on its prescribed slice. Since $\lambda\,\mathrm{wt}(H)-nl=n(v_i-u_i)$,
$$
 \frac{\log E_i}{12n}\le l(C_q+\log(e)/132)-A_q(v_i-u_i)+o(1).
$$
Weighting the guard words at $u$ gives $\log D_g/n\le hg+O(\eta)+o(1)$, since the guard drift is at least $-\eta$. Use $\sum(v_i-u_i)\ge z$ in (24). The result is
$$
 \frac{\log L}{n}\le h/2+C_q+\log(e)/132+(h/2-A_q)z
                      +O(\sigma)+O_M(\eta)+o(1).
$$
The first error has constant independent of $M$. Directed rounding in §1 gives $e\le e^+$ by positivity. Since $z\ge-\eta$ and the coefficient of $z$ is negative, the strict numerical margin gives (3) by first choosing $\sigma$, then $M$, then $\eta$, then taking $n$ large. The polynomial number of cut classes costs $o(1)$ in the exponent and bounded $n$ are absorbed into $A_1$. Every initial comparison used balanced differences, so the constant is uniform in the translate.

---

## Part II — Wave 214-Astra-B (`Test 555`): Gaussian Clocks and Brownian Paths for the Collatz Map

# Gaussian clocks and Brownian paths for the Collatz map

## [P] Abstract

For the shortcut map, put $\log=\log_2$, $\lambda=\log 3$, $\gamma=2-\lambda$ and $\mu=\gamma/2$. On every compact time interval strictly before $1/\mu$, the centered log-height process converges in ordinary counting measure to Brownian motion with variance rate $\lambda^2/4$. Its terminal fluctuation determines the first-passage clock. For a common floor $B$ and $x$ uniform up to $X$, the Kolmogorov error with centering and variance based on $\log(X/B)$ is
$$
 O\big((\log(X/B))^{-1/2}+B^{-0.07219}\big).
$$
Here the implicit constant is independent of $X$ and $B$ for $1\le B\le X/2$. The first term comes from charging the local comparison error only in the range of unresolved deadlines. Moving floors require two envelopes. Within each fixed cycle basin, the true hitting time has the same Gaussian limit. The proofs distinguish the clock and endpoint of a stretch from its individual parity bits.

**[P]** A separate argument transfers the moving-floor limit to prime inputs and to values of a fixed eventually positive nonconstant integer polynomial, sampled by its argument. It combines mergers with an orthogonal decomposition of functions of independent blocks and estimates for short exponential sums in frequency space. The proof of this transfer is given in §6. It relies on the rational Subspace Theorem. It gives no prime basin density.

**[H]** An exact integer large-deviation spectrum and the extreme-value conjecture remain open here.

**[C]** The model root is **28.88874396488766 shortcut steps per bit**, or **41.67764765565440 per natural logarithm**. The unconditional lower bound certified here for finite shortcut times is **5.22141633145554 per bit**. Stronger computational lower bounds are reported in the literature.

**[C] Evidence key.** [P] marks a paper proof or the stated application of a classical theorem. [C] marks a source check or finite computation. [R] marks an invalid inference or limitation. [H] marks a heuristic or unresolved assertion. A tag governs its following paragraphs, equations and tables up to the next tag or heading. All assertions concern positive integer starts. These are informal arguments. The finite checks do not certify the asymptotic claims.

## 1. [C] Provenance and scope

* **[C]** [Lagarias and Weiss (1992)](https://doi.org/10.1214/aoap/1177005779) analyze stochastic models, including extremes. [Borovkov and Pfeifer](https://doi.org/10.1137/S0040585X97978245) treat a probabilistic surrogate. [Kontorovich and Lagarias, §§2, 4 and 6](https://arxiv.org/pdf/0910.1944) separate the models from integer results and describe the initial-trajectory Brownian laws of Sinai and [Kontorovich–Sinai, §3](https://www.maths.tcd.ie/EMIS/journals/em/docs/boletim/vol332/v33-2-a5-2002.pdf). The classical order of limits for initial segments does not supply the growing simultaneous horizon used here. [Krasikov and Lagarias](https://arxiv.org/abs/math/0205002) obtain a power lower bound for the predecessor count, which alone gives no positive fraction.
* **[C]** [Tao, Theorem 1.3](https://arxiv.org/pdf/1909.03562) treats arbitrary diverging thresholds in logarithmic density. His Remarks 1.4 and 1.16 and the Fourier argument are particularly relevant. [Inselmann, Theorem 1.1](https://arxiv.org/pdf/2402.03276) already gives simultaneous approximation on the scale $o(\log x)$ in natural-density probability through the drift lifetime. [Allikvere](https://doi.org/10.5281/zenodo.21499244) and [Mazur's natural-density release](https://www.proofatlas.ai/formalizations/natural-density-log-time-collatz/) address arbitrary diverging floors. The latter states a $436\ln x$ raw deadline. [Mazur's positive-density release](https://www.proofatlas.ai/formalizations/positive-density-log-time-collatz/) gives a positive lower proportion reaching 1 within a logarithmic time.
* **[C]** In particular, [Leen, *A Gaussian law for Collatz total stopping times*, Theorem 1.1](https://doi.org/10.5281/zenodo.23046896) states the natural-density Gaussian law on the convergent basin. [Leen, *Brownian motion in Collatz orbits*, Theorem 1, Proposition 7.7 and §10](https://doi.org/10.5281/zenodo.23252395) treats a functional limit to the orbit minimum, independence of the minimum, the log-height process and moderate deviations. The time to the minimum is finite even for a start that never reaches 1. The [three-clock formalization project](https://github.com/Stargazer07817/CLT) also lists joint limit laws. These are prior statements, not hypotheses used to obtain our limits. No priority claim is made.
* **[C]** The counting argument below develops the marked affine comparison, reverse minorant and nested observation argument of *Almost-bounded Collatz orbits in natural density*. The merger argument builds on *Almost-bounded Collatz orbits on sparse sets and in translated intervals*. For related prime transfer see [Petojević–Tamura, §§12–13](https://arxiv.org/pdf/2611.39424). The lower-bound method is due to [Leen, *Extremal stopping-time coefficients for the Collatz map*, §§4–6](https://doi.org/10.5281/zenodo.23268829). Citations to recent manuscripts identify overlap. They do not certify their full proofs or attached software.

## 2. [P] The three clocks and the main results

Let $d\in\{1,-1,5\}$. On evens $T_d$ and $C_d$ halve. On odds they give $(3x+d)/2$ and $3x+d$, respectively. Put $U_d(x)=\operatorname{oddpart}(3x+d)$ on odds. Suppress $d$ when clear. A hit includes time zero and an empty infimum is $+\infty$. The odd clock starts at the odd part of the input, with no charge for stripping initial twos. On the raw and shortcut clocks the threshold is tested at every step. Deleting the raw intermediate value preserves the minimum. Within a gap from odd to odd, once a threshold has been crossed from above, the terminal odd is at or below it.

**[P] Theorem A.** Write $L_x=\log x$, omit $x=1$ from any formula dividing by $\sqrt{L_x}$, and interpolate log heights linearly between integer times. Under the uniform law on $1\le x\le X$, for each $0<S<1/\mu$,
$$
 W_x(s)=\frac{\log T^{sL_x}x-(1-\mu s)L_x}{(\lambda/2)\sqrt{L_x}}
 \ \Longrightarrow\ B(s)\quad\text{in }C[0,S].
$$
Here the nonintegral iterate denotes interpolation of the logarithm only. The same limit holds in each fixed cycle basin. In the floor-indexed formulation the functions have jumps and are not elements of $C$ as written. They have the same limit in $D$ and are uniformly within $O(L_x^{-1/2})$ of the interpolants since all single-step log changes are bounded. The endpoint $1/\mu$ is excluded for the unrestricted height process. Nonnegative log height there would contradict a centered nondegenerate normal limit.

**[P] Theorem B.** For clocks $J=T,C,U$, respectively, put
$$
 (a_T,a_C,a_U)=\frac{1}{\gamma}(2,3,1),\qquad
 \sigma_J=\sqrt{2/\gamma^3}\,(\lambda,\,1+\lambda,\,1)_J .
$$
For $B\ge1$, $x$ uniform through $X$, $z=\log(X/B)\ge1$, and the time $\tau_B^J$ to reach a value at most $B$,
$$
 \sup_r\left|\Pr(\tau_B^J\le r)-\Phi\left(\frac{r-a_J z}{\sigma_J\sqrt z}\right)\right|
 \ll z^{-1/2}+B^{-d_0}. \tag{1}
$$
One may take $d_0=.07219$ for $+1$ and any fixed $0<d_0<1-H_2(1/\lambda)$ for the three offsets. The stronger exponent uses an ineffective size threshold. Here $H_2(p)=-p\log p-(1-p)\log(1-p)$. All bounds are absolute for fixed parameters. An atom at infinity is allowed in the error.

**[P]** For $L=\log X$, $b=\inf_{\sqrt X\le n\le X}f(n)$ and $h=\sup_{\sqrt X\le n\le X}\log f(n)$, the requested $x$-centered and $x$-scaled Kolmogorov error is
$$
 \ll b^{-d_0}+(1+h)/\sqrt L. \tag{2}
$$
This holds for large $X$ whenever $f(n)\to\infty$ and $\log f(n)=o(\sqrt{\log n})$, including arbitrarily slow growth. Thus the intrinsic exponent here is $1/2$. The integer lattice precludes improving the $z^{-1/2}$ term uniformly for common deterministic centering and scale with negligible floor error. A bounded central interval of the normalized variable then has positive mass on $O(\sqrt z)$ points, forcing a jump. Formula (2) uses no monotonicity. A single value $f(X)$ cannot bound all earlier thresholds by monotonicity for an arbitrary function.

**[P] Theorem C.** Every fixed cycle of each offset has a positive natural basin density. On conditioning on its basin, the first hit of any specified vertex of the cycle for the chosen map has LLN $\tau^J/L_x\to a_J$ in probability and CLT $(\tau^J-a_J L_x)/(\sigma_J\sqrt{L_x})\Rightarrow N(0,1)$, with an odd vertex for $U$. Changing the target within a fixed cycle changes a finite hitting time by at most its period. This includes 1 for $+1$ and 1, 5, 17 separately for $-1$. The clocks normalized in this way have the same limiting random variable jointly, namely $\sqrt\mu\,B(1/\mu)$ in Theorem A's sign convention. The joint assertion also holds for the moving floors of (2) without conditioning.

**[P] Theorem D.** For $+1$, the moving-floor LLN and CLT hold on all primes up to $X$ with uniform prime counting, and on $P(n)$ for $1\le n\le Y$ uniformly, where $P$ is any fixed nonconstant integer polynomial with positive leading coefficient. Finitely many nonpositive values are omitted. Center and scale using the actual input. This gives the square sample as a special case. This assertion is qualitative.

### [P] Clock identities

For independent geometric gaps $\Pr(G=e)=2^{-e}$, $e\ge1$, put $A_n=\sum_{i=1}^nG_i$, $D_n=A_n-\lambda n$. The gap generating function $z/(2-z)$ gives mean 2 and variance 2. The loss, shortcut duration and raw duration in a gap are $G-\lambda,G,G+1$ in the linear model. The covariance matrix is twice the matrix of ones. For log-height increments in place of losses, negate the first row and column off the diagonal. The actual log correction on an odd input $y$ is $\log(1+d/(3y))$. Its accumulated effect at a high level is controlled below.

For the clock $G+j$, $j=0,1$, drift per time is $\rho_j=\gamma/(2+j)$. The centered height per renewal is $\lambda-G+\rho_j(G+j)$, giving variance rate $2(1-\rho_j)^2/(2+j)$. For $j=0$ this is $\lambda^2/4$. Dividing the rate by $\rho_j^3$ gives $2(\lambda+j)^2/\gamma^3$. For unit odd duration the height rate is 2 and the passage variance is $2/\gamma^3$. The covariance is essential. Multiplying shortcut SD by $3/2$ gives a wrong raw SD. The limiting standardized law is normal. A Brownian first-passage time at a finite positive drift and level has an inverse-Gaussian law.

## 3. [P] Marked counting and the path coupling

### 3.1 [P] The observable that survives a replacement

Use odd starts in $I_t=[2^t,2^{t+1})$, with the uniform probability law when nonempty. Normalization by $2^{1-t}$ instead costs $O(2^{-t})$ for $t\ge1$. In reversed word order put
$$
 Y_b=\sum_{i=1}^b3^{i-1}2^{-A_i},\quad Q=3^b2^{-A_b},
 \quad h_w(z)=3^{b+1}\Pr(Y_b=z\bmod3^{b+1},A_b=w).
$$
Denominators are inverted modulo powers of three. Write $P_b$ for averaging on the three lifts modulo $3^b$. Appendix A proves, for every $A>0$,
$$
 \sum_w\|h_w-P_b h_w\|_{L^1(\mathrm{uniform})}\ll_A b^{-A}. \tag{3}
$$
In particular the small quantity is a *joint* error. Conditional on $w=b$ all letters are 1.

**[P]** With $1\le b\le t/10$, restricting the input to any one cell $a\bmod3$ changes the law of the pair (actual clock through $b$ odd steps, terminal odd value) by $O_A(b^{-A}+2^{5b-t})$ in total variation. Indeed, a binary parity word of length $l$ singles out one residue modulo $2^l$. The lifts separated by $2^l$ have images separated by the odd number $3^{k_l}$, where $k_l$ is their count of odd updates, so the next bit splits exactly. CRT adds the cell independently. Starting odd, the next $3b$ bits therefore give the geometric law through clock $3b$ up to $O(2^{3b-t})$. The omitted tail is exponentially small by the generating function. The same argument works with any fixed cell modulo three because the binary and ternary periods are coprime.

For a reversed composition of clock $w\le3b$ the possible terminal odds are exactly
$$
 v\in QI_t+dY_b,\qquad v\equiv dY_b+Qa\pmod {3^{b+1}} .
$$
Reducing modulo successive powers gives all integral inverse steps $(2^e v-d)/3$, with odd predecessors. Equivalently the real input computed from the full affine formula is positive in $I_t$, and forward iteration agrees at each step. Remove the translation at total normalized cost $O(2^{4b-t})$ since $Y_b\le2^b$ and there are at most $2^{3b}$ compositions. Now each odd endpoint at clock $w$ has cell weight
$$
 \frac{2}{Q2^t}h_w\big(d^{-1}(v-Qa)\big).
$$
Cover $QI_t$ by complete odd periods of length $2\cdot3^{b+1}$ to charge the absolute replacement cost to a constant times (3). The smoothed weight is independent of $a$. Averaging over $a$ proves the comparison, including for tests of every subsequent iterate.

**[P]** Revealing the first gap $e$ gives an octave at $t+\lambda-e$, translated by $d2^{-e}$, restricted by $2^e v\equiv d\bmod3$. Its mass is $2^{-e}+O(2^{-t})$. Drop $e>t/4$ at cost $O(2^{-t/4})$. Use the preceding comparison on the following $b\le t/20$ odd steps. Thus, up to $O_A(b^{-A}+2^{-t/5})$ in variation, one may draw an independent $G$, then a fresh unrestricted odd start at $t+\lambda-G$, **provided the visible data are $G$, the sum of the next $b$ gaps, and their endpoint**. Define arbitrary dummy values on discarded empty octaves. All bounds include normalization and the bounded translation at the first gap.

### 3.2 [P] Overlapping windows

Take $t\to\infty$, $h=t^{1/3}$, $b=\lfloor t^{1/6}\rfloor$. In the independent experiment put $s_i=t-D_i$, $N=\inf\{i:s_i\le h\}$. Stop also at $\lceil10t\rceil$ for the construction. The latter truncation costs exponentially little since $10\gamma>1$. With probability $1-O_A(t^{-A})$ for every $A$, entry has $s_N\ge h/2$, no exposed gap exceeds $h/4$, and every length-$b$ window of independent gaps involved has sum at most $3b$. These follow by union bounds and exponential moments.

Construct hybrid $i$ with the independent prefix of length $i$ and, given it, a uniform odd start at $s_i$ followed by the true orbit. To pass to hybrid $i+1$, condition on the prefix, couple the visible triples of §3.1 maximally, and sample the underlying data conditionally on the triples. This is disintegration on countable sets. At a stopped prefix keep the hybrid unchanged. The new marginal is exactly the next hybrid, including its conditional fresh law. The old residual need not be fresh after additionally conditioning on earlier successes. No such conditioning is used. Summing the unconditional failure probabilities through $10t+1$ steps is $O_A(t^{-A})$ for any requested $A$ by increasing the local exponent. Simultaneously the next $b$ true gaps at every fresh start sum to at most $3b$, except with the same order of error, by the binary-period argument.

Two successive hybrids on success agree in both cumulative clock and state at every index $j\ge i+1+b$. For $j\le N+b$ compare the original to hybrid $(j-b)_+$. Their clocks and states at $j$ agree, and there are at most $b$ unexposed true gaps in that hybrid before $j$. Extending the independent sequence beyond $N$ if necessary yields
$$
 \max_{j\le N+b}|A_j^{\rm true}-A_j|\le 3b,\qquad
 \log U^j x=s_j+O(b)\quad(0\le j\le N+b). \tag{4}
$$
For the second assertion the fresh height starts in $[s_i,s_i+1)$ in log coordinates. Each odd step raises the log by at most two and the total possible loss is at most $3b$. Between two odd states the same estimates apply. In particular the early segment stays above $2^{h/3}$ for large $t$. At $N+b$ the true orbit and the final hybrid agree exactly. This construction does not identify all individual gaps. A word of $n>(1/2+\epsilon)t$ independent gaps typically has mass $2^{-2n+o(t)}$, whereas at most $O(2^t)$ true words are available.

### 3.3 [P] Random time change

Donsker's theorem gives $(A_{\lfloor vt\rfloor}-2vt)/\sqrt{2t}\Rightarrow B_0(v)$ on bounded intervals, with interpolation. The uniform LLN gives $N/t\to1/\gamma$ and $s_N=o(\sqrt t)$. Consequently
$$
 \frac{N-t/\gamma}{\sqrt{2t/\gamma^3}}\Rightarrow -\sqrt\gamma\, B_0(1/\gamma).
$$
Indeed $\gamma N=t-s_N-(A_N-2N)$, and stochastic equicontinuity permits evaluating at the random index. In shortcut time, if $j$ is the last completed gap by $st$, then $j/t=s/2+o_P(1)$ uniformly for $s\le S$. The maximal unresolved gap is $O(b+\max_{i\le10t}G_i)=o_P(\sqrt t)$ by (4). Thus
$$
 \log T^{\lfloor st\rfloor}x-t+\mu st
 =-\tfrac{\lambda}{2}(A_j-2j)+o_P(\sqrt t).
$$
The assertion is uniform since the event $A_N^{\rm true}>St$ has probability tending to one. Hence $B(s)=-\sqrt2\, B_0(s/2)$, and the endpoint clock variable above is $\sqrt\mu\,B(1/\mu)$. The independent clock at $N$ is $t-s_N+\lambda N$ for $T$, $t-s_N+(\lambda+1)N$ for $C$, and $N$ for $U$. Section 4 controls what remains. This derivation uses the same noise twice. An independent random time change would give the wrong answer.

**[P]** For a fixed preterminal horizon there is also convergence of the covariance matrix. In (4) take the failure power arbitrarily large. Outside an exponentially small independent-clock exception, the centered heights divided by $\sqrt t$ are bounded by a constant times $1+\max_{j\le10t}|A_j-2j|/\sqrt t$, with bounded fourth moment by the martingale maximal inequality. On the exceptional event the normalized actual heights are $O(\sqrt t)$ deterministically. This proves uniform integrability of products. Conditioning on a basin of positive limiting probability preserves it.

## 4. [P] Finite budgets and a quantitative normal approximation

### 4.1 [P] Record counting

Let $k_i$ count odd inputs before shortcut time $i$, $q_i=\lambda k_i-i$. The affine formula gives
$$
 T^i x=2^{q_i}x+\frac d2\sum_{j<i,\ T^jx\ {\rm odd}}2^{q_i-q_{j+1}} .
$$
At a new minimum of $q$ the absolute error is at most $5i/2$. Suppose in each octave of integer rank $m$ at most $O(2^{(1-D)m})$ starts fail to reach $q_i<-\eta m$ by $\lceil Cm\rceil$. For $C=1$, $0<\eta<\mu$ we may take
$$
 D=D(\eta)=1-H_2((1-\eta)/\lambda).
$$
A failure forces at least $(1-\eta)m/\lambda$ ones in $m$ bits. Count words by Bernoulli weighting at this proportion. Each word has one start in the octave. Appendix B gives $D=.072194$ for $+1$ with other fixed $C,\eta$.

Restart at the first such drop. All successful endpoints are global slope records and the next rank is at most $(1-\eta)m+O(1)$ for large $m$ by the stage version of the formula. Thus the total time through first failure or landing at $\le B$ from $I_t$ is bounded by $H=K(t+1)$ for a fixed large $K$ and sufficiently large $B$. For $B\ge 10H$ a survivor gives a first failed state $y>B$. Fix the elapsed pair $(i,k_i)$. At this record $Q=2^{q_i}\gg y/2^t$, and $|Qx-y|\le5H/2$. As $y\ll2^t$, at most $O(H2^t/y)$ starts give this state and pair. Summing the $O(H^2)$ pairs and the dyadic reciprocal series yields
$$
 \Pr_{I_t}(\tau_B^T>H)\ll (t+1)^3B^{-D}. \tag{5}
$$
This also holds with odd starts. No inverse-tree multiplicity estimate has been assumed.

**[P]** Uniformly in $t$, the right side can be replaced by $O(B^{-d_0})$ for any $d_0<D$, increasing $K$. Here are details needed for very slow floors. Choose $0<\xi<\min(1/2,(D-d_0)/3)$, $V=B^\xi$. Below $V$, (5) applies for large $B$. Above $V$, compare odd-octave survival with remaining budget $r\ge K(t+1)$ by the one-gap rule, taking $b=\lfloor t/100\rfloor$. Earlier states exceed $B$ on the retained windows and the remaining test at their endpoint depends only on the marked clock. The cost is $O_A(t^{-A})$.

Iterate $\lfloor t/4\rfloor=m$ times in the independent experiment. Stop branches when the partial sum exceeds $.60t$ or the next gap exceeds one quarter of its current scale. Until then scales lie in $[.4t,2t]$ and budgets are ample. Discarded mass is exponentially small by the geometric moment bound. With exponentially small further error $1.8m\le A_m\le2.2m$. The new scale $t'=t+\lambda m-A_m$ lies in $[.60t,.98t]$ and $r-A_m\ge K(t'+1)$ for $K\ge100$ and large $t$. The bound for the supremum over budgets is therefore the supremum over these smaller scales plus $O_A(t^{1-A})$. Sum backwards along the geometric descent to get $O_A(V^{1-A})$, choosing $(A-1)\xi>d_0$. Bounded $B$ only changes the constant. A shortcut witness costs at most twice as many raw steps and no more odd steps than shortcut steps. The terminal odd in a crossing gap accounts for an odd update already taken. Initial even halvings cost at most $\log x$. Thus for all three clocks,
$$
 \Pr_{I_t}(\tau_B^J>K'(t+1))\ll B^{-d_0}. \tag{6}
$$
For initial valuation $v$, the odd part is uniform on the odd octave at $t-v$ and weights are $O(2^{-v})$ apart from rounding $O(2^{-t})$ per class. This justifies the all-start version. Small scales with $2^{t+1}\le B$ have already hit.

### 4.2 [P] Independent passage with its clock

Let $N_z=\inf\{n:D_n\ge z\}$, $z>0$. Use rewards $R(G)=G,G+1,1$ and sums $S_n$ for $T,C,U$. We claim
$$
 \sup_r|\Pr(S_{N_z}\le r)-\Phi((r-a_Jz)/(\sigma_J\sqrt z))|\ll z^{-1/2}. \tag{7}
$$
The negative binomial $A_n$ has atoms $2^{-w}\binom{w-1}{n-1}$ of maximum $O(n^{-1/2})$ by the successive ratio or central binomial bound. For $z/(2\gamma)\le n\le3z/(2\gamma)$, a crossing by $m=\lfloor n/2\rfloor$ costs $O(e^{-cz})$ by exponential moments and a union bound. Given the last $n-m$ increments, a later crossing with $D_n<z$ restricts $D_m$ to an interval of length $\max_{m\le j\le n}(D_j-D_n)$. Its expectation is bounded by summing exponential upper tails of the reversed negative-drift walk. Independence and the atom bound give error $O(z^{-1/2})$ in replacing $\Pr(N_z\le n)$ by $\Pr(D_n\ge z)$.

Berry–Esseen for the centered gaps gives $\Phi((\gamma n-z)/\sqrt{2n})$ with the same error, including the endpoint atom. Replace $n$ in the denominator by $z/\gamma$ using the mean value theorem and boundedness of $u^2e^{-c u^2}$. Outside this window use monotonicity at the two ends. This proves (7) for $U$, and gives $\sup_n\Pr(N_z=n)\ll z^{-1/2}$. For $T,C$ the reward is $z+(\lambda+j)N_z+O_z$ where $O_z=D_{N_z}-z\ge0$. Geometric memorylessness at the last step gives $\Pr(O_z\ge v,N_z=n)\le2^{1-v}\Pr(N_z=n)$ for $v\ge0$. Summing across the possible $n$ below a deadline costs $O(z^{-1/2})$ by a geometric series. This proves (7).

### 4.3 [P] Charge only unresolved deadlines

Write $F(s,u)$ for the odd-octave probability of hitting by budget $u$ at log scale $t=\log B+s$. Use zero for negative budgets. The independent comparison $F^*(s,u)$ is the law in (7) with $z=s$, taking $N_s=0$ for $s\le0$. For $s>0$,
$$
 F(s,u)=\mathbb E F(s+\lambda-G,u-R(G))+O_A((1+s)^{-A}). \tag{8}
$$
For large $s$ apply §3.1 with $b=\lfloor s/100\rfloor$ and $G\le s/4$. During the first gap and $3b$ following shortcut steps no landing is possible by the halving bound. On the retained event the deadline test is a function of the visible triple, even when the budget ends inside it. Discarded clocks are exponentially unlikely. At small $s$ boundedness suffices. The independent equation is exact. Empty octaves may be assigned the immediate-hit convention below the floor.

There exist fixed $K_1,c_1>0$ such that for $s\ge0,\ u\ge K_1(s+1)$,
$$
 1-F(s,u)+1-F^*(s,u)\ll B^{-d_0}+e^{-c_1u}. \tag{9}
$$
The independent estimate follows by testing $\lfloor u/5\rfloor$ gaps and bounding both $A_n>3n$ and $A_n<1.8n$. For the true estimate use (6) if $s\ge\epsilon\log B$ with fixed small $\epsilon$. Otherwise set $m=\min(\lfloor u/2\rfloor,\lfloor\log B\rfloor)$. Take a small $\eta'>0$ with $D(\eta')>d_0$ when using the elementary exponent. Choose $K_1$ large and $\epsilon$ small so $\eta'm\ge s+2$ for large $B$. A record of this size forces a hit by $2m$ raw steps, apart from a fraction $O(2^{-D(\eta')m})$ by the parity count. This is $O(e^{-c_1u}+B^{-d_0})$.

For the stronger exponent, instead use the local test of Appendix B on **intervals of length $2^m$**, with parameters $C,\eta$ and $D>d_0$. Set $m=\min(\lfloor u/(2(C+1))\rfloor,\lfloor\log B\rfloor)$. Cover the starting octave by these intervals, increasing its length by at most a factor three. The same record bound gives (9). For $-1\le s\le0$ the argument works with $s$ replaced by zero in the inequality on $m$, with bounded $u$ covered by a constant. For $s\le-1$ every actual start has already hit.

Start at $(z,r)$ and follow $(s_n,u_n)=(z-D_n,r-S_n)$ until $s_n\le0$, $u_n<0$ or $u_n\ge K_1(s_n+1)$. For finite $r\ge0$ this is bounded in time by $\lfloor r\rfloor+1$. At negative budgets both tests vanish. At other exits (9) charges $O(B^{-d_0})$ **once**, plus an exponential in the remaining budget for $s_n\ge-1$. At interior visits use (8). The expected sum of the other errors is $O(z^{-1/2})$, as follows.

* For $s_n\in[j,j+1)$, $-1\le j\le z/2$, and $u_n$ in a given unit bin, only $O(1)$ indices $n$ are possible. Indeed $S_n=z-s_n+(\lambda+i)n$ for $i=0,1$, or $S_n=n$. Each probability is $O(z^{-1/2})$ by the atom bound when $n\gg z$, and exponentially small when $n$ is less than a sufficiently small multiple of $z$ by a positive exponential moment. The interior has $O(j+2)$ budget bins. At exit the exponential is summable over all nonnegative bins.
* Above $z/2$ the expected occupation of each unit scale bin is $O(1)$, by starting at its first visit and summing $\Pr(D_l\le1)$ over later lags $l$. This series converges by negative exponential moments. The interior costs $O_A(\sum_{j>z/2-1}(1+j)^{-A})$ for large $z$, and a large-budget exit here costs exponentially little beyond the single floor charge.

Take $A=4$. Telescoping the two equations proves (1) on an odd octave by (7). This is why a polynomial error in **log** scale can coexist with a power of the floor itself.

**[P]** Decompose $[1,X]$ into octaves backwards from $X$, allowing one endpoint, and strip initial twos. For octave distance $j$ and valuation $v$ the weight is $O(2^{-j-v})$ with cumulative rounding $O((1+L)^2/X)$. Terms $j+v>z/2-2$ are negligible at the rate in (1). In the others the distance parameter changes by $O(1+j+v)$ and the initial clock cost is at most $v$. Comparing shifted and scaled normal CDFs costs $O((1+j+v)/\sqrt z)$ uniformly, using boundedness of the normal density and of $|u|\Phi'(u)$. If the start after stripping is above $B$, the initial halvings did not cross it. This proves (1). For (2) use $\tau_{2^h}\le\tau_f\le\tau_b$ on the retained input range. One may discard whole bottom octaves meeting $[1,\sqrt X)$ at cost $O(X^{-1/2})$. In each remaining octave bracket the variable normal threshold by its extrema over its log interval. The same normal comparison, now with changes $O(1+j+v+h)$, gives (2). Dividing by the log scale gives the LLN.

## 5. [P] Independence of the basin

For an invariant indicator $F$ on odd starts write $p(t)$ for its odd-octave mean. The marked comparison with no budget gives
$$
 p(t)=\mathbb E p(t+\lambda-G)+O_A(t^{-A}). \tag{10}
$$
This holds also for any label preserved until entry at or below a fixed floor, using sufficiently large $t$. Use a bounded extension at negative $t$. Iterate $m=\lfloor t/4\rfloor$ times for $t$ and $t+j$ with fixed integer $j$, stopping if the clock exceeds $.7t$. This exceptional event is exponentially small by the generating function. All live arguments are comparable to $t$. The negative-binomial law is unimodal with largest atom $O(t^{-1/2})$, so its distance from an integer translate is $O(|j|t^{-1/2})$ by telescoping. Thus $p(t+j)-p(t)\to0$. Equation (10) and truncation then give the same for shift $\lambda$. Endpoint counting gives $|p(t+v)-p(t)|\ll |v|+2^{-t}$ for $|v|\le1$. Irrationality of $\lambda$ and a finite net of integer combinations now give uniform convergence of differences on bounded shift intervals.

The oriented flux $J(t)=\mathbb E\int_{t+\lambda-G}^t p(v)\,dv$ has a limit, since its difference over any interval is the integral of the summable error in (10). Bounded shifts and the finite first moment imply $J(t)-\gamma p(t)\to0$. Hence $p(t)\to p$. Stripping twos and summing octaves gives the same all-input natural density. Appendix A proves positivity for each cycle.

In §3.2 the final fresh start, conditionally on the stopped independent prefix, has label probability $p(s_N)=p+o(1)$ uniformly on $s_N\ge h/2$. Its label equals the true label except on coupling failure. The fresh start can be sampled independently of the *future independent gaps* given that prefix. Thus any bounded test of the independent path factors asymptotically from the label. This yields the conditional path law.

For a fixed floor $B$ the final fresh orbit reaches $\le B$ in $O(h)$ further steps except with probability $O(B^{-d_0})+o(1)$ by (6). The first $b$ fresh gaps precede this landing with high probability. On the specified basin choose $B$ larger than every cycle vertex. The maximum remaining time from basin points $\le B$ to the chosen vertex is finite, depending on $B$. The early segment through $N+b$ is above $B$. The terminal clock therefore differs from the independent reward through $N$ by $o_P(\sqrt t)$ on the basin, first taking $t\to\infty$ then $B\to\infty$. No growth bound on that finite maximum is used. For moving floors, the same argument gives the upper comparison for every eventually larger threshold. For a lower comparison, the path through any fixed preterminal time stays above the moving floor with high probability. More precisely, for a joint terminal approximation one can run §3.2 with
$$
 h=\max(t^{1/3},6\sup_{x\in I_t}\log f(x))
$$
and the same $b$, using the corresponding original-input envelope when stripping twos. Then $h=o(\sqrt t)$ and all early states exceed the floor. Combining with §3.3 and the octave reduction proves Theorems A–C, including joint convergence. For the all-input path statement one may first fix the octave index and initial valuation. Then the difference of the two log time parameters is bounded and the leading even segment takes bounded time. The deterministic bound on single-step log changes makes both replacements negligible. Truncating the geometric weights removes the restrictions. For second moments truncate instead at $10\log L$, whose omitted probability times the deterministic $O(L)$ product bound tends to zero. In particular the two limits used for the true stopping time do not require a uniform bound on the time spent below a growing floor.

**[R]** If a positive integer for $+1$ misses 1, an odd successor prime to 3 also misses 1. The positivity argument of Appendix A applied to this target gives a positive fraction missing 1. Thus an unconditional finite Gaussian law to the fixed target 1 for all inputs would settle the conjecture. None is asserted.

## 6. [P] Prime and polynomial samples

**[R]** A merger sieve giving $\Pr_{\rm primes}(E)\ll_m\Pr_{\rm integers}(E)^{1-1/m}$ transfers vanishing exceptional sets, hence a fixed-floor-bracketed LLN. It does not give the value of a limiting CDF. A bounded mean-one weight $1+\epsilon\,\mathrm{sgn}(Z)$ on a normal variable meets such bounds and changes its law. We give the additional comparison. The key is that only a small total number of bits is needed **in each term of an approximation**, even when the union of bits over the terms is large.

### 6.1 [P] A counted meeting estimate

In this section $d=1$. Read low bits of a uniform binary integer (all claims through time $r$ involve only complete periods modulo $2^r$). Two arms have initial states $x,3^m x+b$ and initial counts $0,m$, $m\ge0$. A meeting requires equal states and equal counts. At each step orient the lower count first, folding the sign of $b$ at zero level. The lower state is an affine function of the unread quotient with odd coefficient, so each alternative below has probability $1/2$.
$$
\begin{array}{c|cc}
 &\multicolumn{2}{c}{(m',b')}\\
 b\ {\rm even}&(m,b/2)&(m,(3b+1-3^m)/2)\\
 b\ {\rm odd},\ m>0 &(m+1,(3b+1)/2)&(m-1,(b-3^{m-1})/2)\\
 b\ {\rm odd},\ m=0 &(1,(3b+1)/2)&(1,(1-3b)/2)
\end{array}
$$
These follow by substitution. For $Z=|b|/3^m$, $Z'\le L' Z+1$, with $L'$ taking $1/2,3/2$ equiprobably or bounded by such a choice. Thus $\mathbb E((L')^a\mid\mathrm{past})\le\rho_a=(2^{-a}+(3/2)^a)/2<1$ for $0<a<1$. Also $\mathbb E m_n^2\le m_0^2+n$.

At positive level $m$, $j$ equal successive bits require $(3^m-1)x+b=0\bmod2^j$, so the expected wait for a mismatch is $\ll1+v_2(m)$ by $v_2(3^m-1)\le2+v_2(m)$. At mismatches the level makes simple symmetric jumps. Before hitting 0 or $H=\lceil\sqrt n\rceil$, the expected visits to any positive level $j<H$ are at most $2\min(m,j)$ by the gambler's ruin formula (solve the discrete second-difference equation with a unit source at $j$). The probability of reaching $H$ first is at most $m/H$, with the estimate needed only for $0<m<H$. Since $\sum_{j<H}(1+v_2(j))\le2H$, the time to hit zero truncated at $n$ has expectation $O(m\sqrt n)$, trivially also for $m\ge H$. At zero, an epoch of one step and any ensuing excursion has truncated expectation $O(\sqrt n)$.

Here is a return estimate at level zero. For epoch length $R$, iterate the affine bound to get $Z_R\le Z_0\prod_{i<R}L'_i+V_R$ with $V$ started at zero and updated by $L'V+1$. The product to power $1/10$ has expectation at most $\rho_{1/10}$ by stopping after the first step and Fatou. At deterministic times $\mathbb E\sqrt{V_i}\ll1$. On $2^j\le R<2^{j+1}$, Hölder bounds the contribution to $\mathbb E V_R^{1/10}$ by $O((2^j)^{1/5}(2^{-j/2})^{4/5})$, summable. Thus the expected next potential $Z^{1/10}$ is at most $\rho_{1/10}Z_0^{1/10}+O(1)$. Outside a fixed finite set it loses at least one in expectation. Stopping the drift inequality at that set bounds the expected return cost in epochs. From even $b>0$ one can halve. From odd $b>1$ choose $(1,(1-3b)/2)$, halve while even and take the down step, reaching magnitude at most $(3b+1)/4<b$. From 1 the path $(1,2),(1,1),(0,0)$ works. Thus from the finite set a bounded number of epochs has a uniformly positive chance of absorption. The expected return cost weighted by trial failure is bounded by iterating the potential estimate over this bounded number. Summing the geometric series, the expected number of epochs is $O(1+|b|^{1/10})$. Summing truncated lengths gives failure probability $O((1+|b|^{1/10})/\sqrt n)$ at zero level.

We will use the following consequence, uniformly for $n\asymp L$, $m=O(\sqrt L)$ and $\log(2+Z_0)\le O(L^{2/3})$:
$$
 \Pr(\text{no counted meeting by }n)\ \ll m/\sqrt n+o(1). \tag{11}
$$
Run $l=\lfloor L^{3/4}\rfloor$ steps. Then $\mathbb E m_l\le m+\sqrt l$ and $\mathbb E\sqrt{Z_i}\ll1$ for $l\le i\le n$ by contraction. With probability $1-o(1)$ every such $Z_i\le L^3$. Failure to reach zero by $n/2$ after $l$ costs $O((m+\sqrt l)/\sqrt n)$. At that first zero apply the preceding estimate with $|b|\le L^3$, costing $o(1)$. The cutoff is tested at the stopping time, without conditioning the fresh bits on future success. This proves (11).

### 6.2 [P] Approximating one count by functions of few windows

For a uniform integer $y\bmod 2^B$, $B\asymp L$, write $K_b(y)$ for the number of odd updates among $b$ shortcut steps, i.e. $K_b=k_b$. We claim that for each $\epsilon,\zeta>0$ any $|g|\le1$ of $K_B(y)$ has an approximation in mean absolute error at most $\zeta+o(1)$ by a bounded sum of bounded functions of subsets of the following probes:
$$
 Z_i=\left\lfloor 3^{p_i}y/2^{u_i}\right\rfloor\bmod2^{b_i},
 \qquad p_i=\max(0,\lfloor u_i/2-M\sqrt L\rfloor). \tag{12}
$$
Partition $B$ into $m$ nearly equal windows of lengths $b_i$ starting at $u_i$. Each summand uses $\sum b_i\le\epsilon L$. The number of terms and bounds depend on the fixed parameters, never on $L$ or $g$. Limits in $L$ are always taken with $m,M$ fixed.

The coordinates (12) are independent uniform. Given the preceding bits of $y$, the new block enters with an odd coefficient. This triangular bijection also makes the exact statistic a function $F$ of all the $Z_i$. Its approximate evaluation keeps a count $k$, initially zero, and performs
$$
 k\longleftarrow k+K_{b_i}(3^{k-p_i} Z_i).
$$
Declare failure outside $p_i\le k\le u_i/2+M\sqrt L+2$. For a true word the probability of leaving the corridor is $O(B/(M^2L))$ by the maximal inequality for independent bits. At a cut the true state is $3^k2^{-u_i}y+E_i$. The nonnegative additive term has $\mathbb E\sqrt{E_i}\ll1$ by the same contraction as above. The difference from the model input modulo $2^{b_i}$ is an integer shift bounded by $3^{k-p_i}+E_i$, determined by the earlier bits. For fixed $m,M$ the probability that any $E_i>2^{L^{2/3}}$ tends to zero. Equation (11) at equal count now gives agreement of outgoing counts at every window except with probability $O(B/(M^2L))+o(1)$. Apply the comparison on the original count path, without conditioning on subsequent agreements.

Resample just $Z_i$ independently. The two model outputs just after this window differ in count by $d$ with $\mathbb E d\le\sqrt{b_i}$ on live common inputs, by the binomial variance. We explain why the future discrepancy for the exact statistic has probability bounded by
$$
 O\left(\min\{1,\sqrt{b_i/(B-u_i-b_i)}\}\right)
       +O(B/(M^2L))+o(1), \tag{13}
$$
using 1 in the last window. Given the two outgoing counts, generate the remaining common probes by a fresh binary integer $z$ via
$$
 Z_j=\lfloor3^{p_j-p_{i+1}}z/2^{u_j-u_{i+1}}\rfloor\bmod 2^{b_j},\quad j>i .
$$
This has exactly the independent law. For each count $k$ start a true continuation at $3^{k-p_{i+1}}z$ with that count. The same comparison applies at every future cut because the exact leading coefficient is $3^{k_{\rm current}-p_{i+1}}2^{-(u_j-u_{i+1})}$. Exits can be charged to the two original corridor events or prior failed comparisons. Now the true continuations are a pair with level $d$ and intercept zero. Apply (11) for the remaining duration and average. This proves (13).

For completeness, expand $F=\sum_S F_S$ by taking the product of independent coordinate averages off $S$ and of identity minus average on $S$. These components are orthogonal. If $F^{(i)}$ resamples coordinate $i$,
$$
 \sum_S |S|\|F_S\|_2^2=\tfrac12\sum_i\mathbb E|F-F^{(i)}|^2
 \ll\sqrt m+mB/(M^2 L)+o(1).
$$
Delete orders above $\lfloor\epsilon Lm/(2B)\rfloor$, capping this at $m$. The squared error is bounded by the last display divided by one plus the cap. Choose $m$ large and then $M$ large. The retained terms have the stated bit budget and sup norm at most $2^m$. This proves the claim.

**[P] Real input convention.** In sparse terms one may replace $y=\lfloor v\rfloor$ by $v$ in (12), in any population where $y\bmod2^B$ is uniformly absolutely continuous with respect to uniform residues (events of vanishing uniform probability have vanishing sample probability). The difference in each probe is 0 or 1 since $3^{p_i}\le2^{u_i}$. For a prescribed pattern of additions by one, compare the two full evaluations with common coordinates except for these deterministic translations. Both vectors are uniform under the reference product law. While incoming counts agree, the input shift is at most $3^{k-p_i}$, so (11) and the corridor argument bound disagreement by $O(B/(M^2L))+o(1)$. Each conditional average defining $F_S$ inherits the corresponding $L^1$ bound by integrating over identical unused coordinates. Sum over the finitely many terms and all $2^m$ possible patterns, taking $M$ sufficiently large **after** $m$. For quantitative clarity, apply uniform absolute continuity to the bounded error of the whole approximation for integer $y$ as follows. When an exceptional set bound is only a fractional power of its uniform probability, a large sup norm could lose the gain from truncation. We address this at the initial cut in §6.4. On bounded-density laws there is no loss except a fixed factor. For the translation errors alone, all sup norms are fixed once $m$ is fixed.

### 6.3 [P] Comparing products of sparse terms

Write $L=\log Y$. The sample is $x=p$ prime in $[Y,2Y)$ with $D=1$, or $x=P(n)$ for $Y\le n<2Y$ with degree $D$. The reference is uniform integer $x\in[Y^D,2Y^D)$. Constant factors in the sizes of $x$ will not matter. We compare a fixed finite product of bounded functions of probes
$$
 \lfloor 3^{k_i}2^{-t_i}x\rfloor\bmod2^{b_i},
 \quad k_i=t_i/2+O(\sqrt L),\qquad
 \rho L/2\le t_i\le (D-\delta)L/\mu,\quad \sum b_i\le\epsilon L. \tag{14}
$$
Here $\rho,\delta>0$ are fixed and $\epsilon$ may be taken sufficiently small in terms of them and $D$. All $k_i,t_i,b_i$ are nonnegative integers. The number of probes is fixed but need not be bounded in terms of the small exponents. We prove that sample and reference expectations differ by $o(1)$, uniformly over the functions with the stipulated bounds.

We use the [rational Subspace Theorem, Schlickewei's form](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2). For fixed rational bases of linear forms at $\infty,2,3$ in dimension at least two, nonzero integer vectors with the product of the absolute values of all forms at their respective places at most $\|z\|_\infty^{-\xi}$ for fixed $\xi>0$ lie in finitely many proper rational subspaces. We normalize $|p|_p=p^{-1}$. Dimension one follows by the product formula.

Choose $a>0$ much smaller than $\mu\rho,\delta,1$. Put $s_i=t_i+b_i$. For $|h_i|\le C2^{b_i}$ with fixed $C$, every nonzero
$$
 \theta=\sum h_i3^{k_i}2^{-s_i}
 \quad\text{satisfies}\quad Y^{-D+2a}\le|\theta|\le Y^{-2a} \tag{15}
$$
for sufficiently small $\epsilon$. The upper bound is immediate, and each nonzero term is at least $Y^{-D+4a}$. For the lower bound put $s=\max s_i$ and $z_i=h_i3^{k_i}2^{s-s_i}$, deleting zeros. The product for coordinate forms is at most $\prod|h_i|\le Y^{\epsilon+o(1)}$. Replacing one infinite form by the sum would save $Y^{-2a}$ upon violating (15), with height $Y^{O_D(1)}$. On a resulting fixed proper subspace express the sum as a rational linear combination of a smaller subset of original coordinates. Discard zero coefficients. The product bound holds on every subset, and replacing one coordinate with nonzero coefficient again gives the same saving. Infinite descent is impossible since a single term cannot be so small. This argument applies along any contrary sequence after fixing the index sets. Exact cancellation is allowed and gives identical means on the two populations.

Here and below a nonzero frequency in (15) has mean $O(Y^{-\beta})$ in all required populations for some $\beta=\beta(a,D)>0$. On the integer interval this is geometric summation. For primes choose a reduced Dirichlet approximant with $q\le Y^{1-a}$ and $|q\theta-p|\le 2Y^{-1+a}$. Then $p\ne0$ and $q\gg Y^{2a}$. Use [Vaughan's exponential-sum estimate, §5](https://math.berkeley.edu/~avizeff/additive/talk_17.pdf#page=7) in the form
$$
 \left|\sum_{n\le Z}\Lambda(n)e^{2\pi i\theta n}\right|
 \ll (Z/\sqrt q+Z^{4/5}+\sqrt{Zq})(\ln(2Z))^4
$$
for $|\theta-p/q|\le q^{-2}$, $Z\asymp Y$ (take Dirichlet with integer bound $\lfloor Y^{1-a}\rfloor$). Remove prime powers and partial-sum, using the prime number theorem. For $P(n)$ of degree $D\ge2$ use the same approximation with upper bound $\lfloor Y^{D-a}\rfloor$ on the denominator for $D!\operatorname{lc}(P)\theta$. To recall the Weyl estimate, $D-1$ differences and Cauchy–Schwarz give the normalized sum to power $2^{D-1}$ bounded by a constant times
$$
 Y^{-1}+Y^{-D}\sum_{1\le l_1,\ldots,l_{D-1}\le 2Y}
 \min\{Y,\|D!\operatorname{lc}(P)\theta l_1\cdots l_{D-1}\|^{-1}\}.
$$
Indeed each squaring groups pairs by their difference, zero differences cost $O(Y^{-1})$, and the last sum is linear on an interval. Products have $O_{D,\xi}(Y^\xi)$ representations for every $\xi>0$ by the divisor bound. Within each consecutive block of $\lfloor q/2\rfloor$ products the phases are $1/(2q)$ separated by the approximation. Thus the bound is $\ll_{D,\xi}Y^\xi(1/q+1/Y+q/Y^D)\ln(2Y)$, a power saving. Linear $P$ uses geometric summation.

Regard the probes as a partition of the torus into cells of widths $2^{-b_i}$ evaluated at phases $3^{k_i}2^{-s_i}x$. Convolve the bounded function on the cells with a product of Fejér kernels of orders $\lceil C2^{b_i}\rceil$. There are $Y^{\epsilon+o(1)}$ coefficients of bounded size. By (15) and $\epsilon<\beta/2$, the expectations of the convolutions agree up to $o(1)$. The boundary error is $O(\eta+1/(C\eta))+o(1)$ per coordinate. Indeed points within $\eta$ of an integer in $3^{k_i}2^{-t_i}x$ have mass $O(\eta)+o(1)$ by the one-frequency estimate for each fixed harmonic and trigonometric approximation. Else the kernel mass beyond $\eta 2^{-b_i}$ is $O(1/(C\eta))$ by the sine formula. Let $C\to\infty$ and then $\eta\downarrow0$. This proves the comparison. It does not assert independence between adjacent blocks.

### 6.4 [P] Individual block laws and joint comparison

Consider cuts $t_i$ from $t_0=\lfloor\rho L\rfloor$ to $t_e=\lfloor(D-\delta)L/\mu\rfloor$, with $0<\rho<.01$, $0<\delta<.1$. The first block has length $\lfloor .05L\rfloor$. Include $t_*=\lfloor(D-.5)L/\mu\rfloor$ and one short block following it chosen independently of $\delta$. Use a finite partition with all block lengths $B_i=t_{i+1}-t_i\asymp L$, constants allowed to depend on the parameters. At each cut consider a fixed finite collection of candidate counts $k=t_i/2+O(\sqrt L)$, including a single initial choice $\lfloor t_0/2\rfloor$. Its probe starts at
$$
 y=\lfloor\alpha x\rfloor,\qquad \alpha=3^k2^{-t_i}.
$$
We require control of the residues of $y$ through $B_i+B_{i+1}$ bits (omit the second at the last block), sometimes together with $\{\alpha x\}$.

At the first cut work directly on the original input bits through $t_0+B_0+B_1<L/2$. For primes the density relative to uniform residues is bounded by [Brun–Titchmarsh](https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem) and the prime number theorem, since the modulus is a power of two and all primes here are odd. For polynomials, outside $2^h\mid P'(n)$ the density is $O(2^{2h})$ for fixed $h$ and sufficiently large $L$. In a class modulo $2^h$ the value-difference valuation equals $v_2(n-n')+v_2(P'(n))$ by Taylor expansion. For $l\ge2h$ the preimages of one value modulo $2^l$ therefore lie in one class modulo $2^{l-h}$ per good class, giving the bound. The exceptional fraction tends to zero with $h$, since the zero set of a nonzero polynomial in $\mathbb Z_2$ is finite and the decreasing congruence sets converge to it. Equivalently, for degree $e>0$ of $P'$, $e+1$ solutions distinct modulo $2^v$, $v=\lceil(h-v_2(\operatorname{lc}P'))/e\rceil$, contradict leading-coefficient interpolation. This gives $O_P(2^{-h/e})$. A nonzero constant derivative poses no problem. Under uniform low input bits, given the first $t_0$ bits, the subsequent quotient enters $y$ with odd coefficient.

At later cuts require that each two-block length be sufficiently small compared with $L$ for the following estimate. For $\alpha$ in $[Y^{-D+\omega},Y^{-\omega}]$ at fixed $\omega>0$, the law of $\alpha x\bmod2^l$ assigns $O(2^{-l})$ to every unit cell for $l\le c(\omega,D)L$. In fact the same bound with $O(H^{-1})$ holds for each of $H$ equal cells where $2^l\le H\le Y^{c(\omega,D)}$. Use the single-frequency proof of §6.3 for the phases $j\alpha/2^l$ with $1\le j\le H$, shrinking $c$ below both $\omega/4$ and half the resulting power saving. The Fejér kernel of order $H$ has mean $1+o(1)$ and is $\gg H$ within $1/(2H)$ of its center. In particular one can partition the fractional part into $3^{O(\sqrt L)}$ equal cells together with the integer residue, with bounded joint density relative to the product uniform law. The reference has the same property by interval counting. Such schedules exist. Up to and just beyond $t_*$ the margin $\omega$ may be fixed from the first block length and the remaining $.5L$, independently of $\rho,\delta$. Thereafter refine using a margin depending on $\delta$. Keep the first post-$t_*$ block short enough for the two-block condition there, and shorten its successor as necessary.

**[P]** For each chosen deterministic probe, a bounded function of $K_{B_i}(y)$ is approximable in $L^1$ *under both samples* by the same sum from §6.2 with real input $\alpha x$. Indeed the reference law on $y$ residues has bounded density. Products of any two terms of the approximation satisfy (14) if each is allocated less than half its bit budget. Their reference second moment after summing is bounded by a constant independent of requested accuracy, by orthogonality and the $L^2$ version of the real-input replacement (bounded summands, then take $M$ sufficiently large). Thus §6.3 gives the same bound for the sample second moment of the sum. This resolves the initial polynomial exceptional set. First choose $h$ large to make its contribution small by Cauchy–Schwarz, then approximate sufficiently well on the bounded-density part. No sup norm depending on the approximation has been multiplied by the bad-set probability.

For any fixed product with one count test on each of a fixed list of deterministic probes, compare its expectations by replacing the factors one at a time. Allocate bit budgets small enough for the whole product and the preceding second-moment checks. Choose each accuracy sufficiently small to pay for the fixed sup bounds of earlier approximants. The other unreplaced factors are bounded by one. Every term of the final expansion has the form (14), since each local $u_j,p_j$ adds to the global time and count of its probe. The product difference tends to zero by §6.3 and arbitrary initial tolerance. In particular joint probabilities of any fixed sequence of count bins agree up to $o(1)$, including bins depending on $L$. This reasoning never requires a joint product law for the actual blocks.

### 6.5 [P] Routing by counts and the terminal error

Start with the single initial choice. After a probe block record its output count (entering count plus the block count), then round to a grid of spacing at most $\eta_i\sqrt L+1$ at the next cut, on a fixed bounded range in centered $\sqrt L$ units. Stop with a failure flag on overflow. Each grid is finite with cardinality bounded independently of $L$. The last output is left unrounded. We show that with arbitrarily small error in both populations the output at every block end equals the actual cumulative count. The rounded probe may differ at the beginning of its block.

For the first meeting compare the true state after $t_0$ with the chosen probe. Under uniform low bits the initial count error has mean $O(\sqrt{\rho L}+1)$ and its additive term has bounded half moment. Given the first $t_0$ bits, the lower-count arm has an odd coefficient on unread bits. If the count difference is $m$, the other arm is $3^m$ times that one plus an integer intercept with $Z_0\le 2+E_{t_0}$ by the affine formula and the floor error. Apply (11), first restricting to count errors $O(\sqrt L)$ by an arbitrarily large fixed cutoff. The probability of failing to meet in the first block is $O(\sqrt\rho)+o(1)$ under uniform bits. Use the initial domination of §6.4 and let $\rho$ be sufficiently small. In particular the first block length was chosen independently of $\rho$.

Now fix **one** previous probe at $t_i$, irrespective of whether it was chosen. Under the dominating law its $y$ has uniform low bits through both blocks, and the fractional cell of $v=\{\alpha x\}$ is independent of them. At the initial probe use the original uniform input bits, conditioning on the low $t_0$ bits which determine $v$. Given the first $B_i$ bits of $y$, write $r=K_{B_i}(y)$ and $k'=k+r$. Under uniform bits $r$ is binomial. Choose a bounded output range in $\sqrt L$ units with arbitrarily small overflow and restrict the additive term $E_{B_i}$ to at most $2^{\sqrt L}$ by its half moment. The next true state for this probe is $3^r2^{-B_i}y+E_{B_i}$. For the rounded count $k''$ the next candidate is
$$
 \left\lfloor 3^{k''-k}2^{-B_i}(y+v)\right\rfloor .
$$
The exponent $k''-k$ is positive for large $L$ and $3^{k''-k}2^{-B_i}<1$. Both states are affine in the remaining quotient with coefficients $3^r,3^{k''-k}$. The floor involving $v$ has at most two possible integer intercepts given the first bits, so we can simply union over them. Their normalized shifts relative to one another are at most $E_{B_i}+3$. Apply (11) over the next block, giving a failure cost $O(\eta_{i+1}\sqrt{L/B_{i+1}})+o(1)$ per previous probe, apart from overflow and the additive exception. At equality both state and count are correct, and subsequent iterates cannot split.

Choose the grids in forward order. The number of **previous** probes is fixed before selecting the next mesh and range. Sum these unconditional errors over previous probes, taking tolerances sufficiently small, then over the finitely many blocks. This avoids conditioning fresh bits on the actual route. For the first comparison under polynomial sampling, convert small uniform errors by the good-derivative split. The grids through $t_*$ and the meeting in its following block can be fixed before choosing $\delta$. The earlier error budget is fixed separately from the errors of later blocks. If only a fixed final time is desired the same construction uses a partition ending there.

A particular route and final CDF test are a product of deterministic single-probe count tests. Sum §6.4 over the finitely many routes, then send the routing error to zero. This proves comparison of the actual $k_{t_e}$ distributions to the reference at every fixed $\delta$. The proof also works with a fixed finite list of intermediate count tests. With probability arbitrarily close to one no moving-floor crossing occurred up to $t_e$. Indeed at each true cut $k_t=t/2+O(\sqrt L)$ on the retained range (at $t_0$ use the initial bit bound), so $T^t x\ge 3^{k_t}2^{-t}x$. Choose each block shorter than half the remaining drift log height there, and use the deterministic halving bound within each block.

**[P]** To complete the proof, first fix the routing tolerance and finite list at $t_*$. For each of these probes $y=\lfloor3^k2^{-t_*}x\rfloor$ has size comparable to $Z=3^k2^{-t_*}Y^D=Y^{1/2+o(1)}$. Its probability at any particular value is $O_P(1/Z)$. For polynomials this follows from the derivative bound $P'(n)\asymp Y^{D-1}$ on the octave. For primes each preimage is an interval of length $Y/Z$, so Brun–Titchmarsh with modulus 1 gives $O((Y/Z)/\ln(Y/Z))$ primes, and $\ln(Y/Z)\asymp\ln Y$. Thus these finitely many unconditioned laws are dominated by ordinary interval counting. All their first short blocks stay far above the moving floor.

On a successful meeting, the future after this block is the same, including counts. Put $r=t_e-t_*$. For a uniform integer on the comparable probe interval, Theorems A–C and their joint coupling give
$$
 \frac{\tau_b^T(y)-\mu^{-1}\log y
       -(\lambda/\mu)(K_r(y)-r/2)}{\sqrt L}
 \ \Longrightarrow\ N(0,\sigma_T^2\delta). \tag{16}
$$
Here $b$ is either the common minimum or the common maximum of $f$ over the original input octave. The two times bracket $\tau_{f(x)}^T(y)$, using the original threshold. Both are diverging with log $o(\sqrt L)$. Indeed $\log y=L/2+O(\sqrt L)$, $r/\log y\to(1-2\delta)/\mu$, and on this preterminal interval the cumulative additive log error is negligible by (4). The difference in (16) is the Brownian increment over the remaining fraction $2\delta$, scaled by $\sqrt{1/2}$. The odd and raw versions use coefficients $1/\mu$ and $(1+\lambda)/\mu$ in place of $\lambda/\mu$ as follows. The odd residual uses $\tau_b^U(y)-\log y/\gamma-(K_r(y)-r/2)/\mu$, and the raw one adds the shortcut and odd residuals since each odd update inserts one raw step. This identity holds through a threshold crossing after stripping initial twos. On the odd clock the number of odd inputs before the first shortcut hit equals the number of odd updates needed.

For clarity, (16) for uniform starts on a comparable interval follows by subtraction of two cumulative laws with their actual log centers, or by using full-octave upper bounds for the error probabilities. One can use the common deterministic time $r$ because stochastic equicontinuity permits replacing its normalized time by its limit. For a probe with count $k$, $\log y=\log x-t_*+\lambda k+o(1)$, and $k_{t_e}=k+K_r(y)$ at a successful meeting. Adding the elapsed $t_*$ shortcut steps gives exactly the full version of the residual, up to $o(1)$ before scaling. For the other clocks add $k$ and $t_*+k$, respectively. In particular the coefficients cancel the rounding error at the artificial start. For shortcut time the extra expression is $t_*+(\lambda k-t_*)/\mu-(\lambda/\mu)(k-t_*/2)=0$. For odd time it is $k+(\lambda k-t_*)/\gamma-(k-t_*/2)/\mu=0$.

Sum the tail probabilities of (16) over the fixed list using the domination just proved. For any fixed positive tolerance these tails tend to zero as $\delta\downarrow0$ **after** $Y\to\infty$. The list and domination constants here do not depend on $\delta$. By comparison with integer starts and the preterminal height limit (the odd count and the height satisfy $\log T^t x=\log x+\lambda k_t-t+o_P(1)$ there),
$$
 \frac{k_{t_e}-t_e/2}{\sqrt L}\Rightarrow N(0,(D-\delta)/(4\mu)).
$$
Since $\log x=DL+O(1)$, the residual estimates and then arbitrary routing tolerance give the stated three Gaussian limits, with their common standardized variable. Sum backwards over argument octaves, using the prime number theorem for prime weights and discarding a vanishing bottom fraction. This proves Theorem D. The transfer does not require the prime number theorem in intervals of subpower length.

**[R]** This argument transfers a moving-floor clock through a final approximation by a count. It does not approximate an arbitrary terminal label by that count. Equality of prime and integer densities for the individual basins is not a corollary.

## 7. [P] Large deviations and the extreme clocks

### 7.1 [P] What the random walk predicts

Specify a height loss of $aL$ with $a=1-\delta$ for a power floor and $a=1$ at subpower scale, $L=\log x$. In the fair shortcut model the loss by time $t$ is $t-\lambda k_t$. For $c>a/\mu$ put
$$
 q=(c-a)/(c\lambda),\qquad I_a(c)=c(1-H_2(q)).
$$
Survival costs $2^{-L I_a(c)+o(L)}$. The endpoint upper bound is binomial. For a lower bound take weight $\lfloor q t\rfloor+O(1)$ at $t=\lfloor c L\rfloor$ with total loss strictly less than $aL$. At least one cyclic rotation of each word keeps every partial loss below $aL$. Subtract the linear interpolation of its total loss, then start just after a maximum of the centered partial sums. Rotation costs at most $t$ and Stirling's formula gives the exponent. The same squeeze with $a\pm o(1)$ handles a sublinear perturbation of the loss.

For raw deadline $rL$ use $c=(\lambda r+a)/(1+\lambda)$, and for odd deadline $rL$ use $c=a+\lambda r$. These are the substitutions $r=c+(c-a)/\lambda$ and $r=(c-a)/\lambda$ respectively. One justification is to stop the iid shortcut walk at its first crossing. Its loss is in $[aL,aL+1)$, so the odd count there differs from $(t-aL)/\lambda$ by at most $1/\lambda$. The raw clock is the sum of the other two. Squeezing deadlines by bounded shifts preserves the rate. The substitutions apply on the late side of each typical clock.

**[H]** For integer starts the model count exponent on an octave is $1-I_a(c)$ while this is positive. The predicted endpoint solves $I_a(c)=1$. For $a=1$ this reduces to $H_2(q_*)=\lambda q_*$ and $c_*=1/(1-\lambda q_*)$. Uniqueness follows from strict decrease of the entropy on the relevant half and strict increase of $\lambda q$. The conversions are $c_*,(1+q_*)c_*,q_*c_*$ in bits, divided by $\ln2$ in nats. Negative expected-count exponents for an octave are not literal negative exponents for a cumulative nonempty integer set.

### 7.2 [P] Integer upper bounds

For the shortcut map define
$$
 \Lambda_f(c)=\limsup_{X\to\infty}
 \frac{\log\#\{1\le x\le X:\tau_{f(x)}^T(x)>c\log x\}}{\log X},
 \qquad \log0=-\infty .
$$
Cumulative exponents are unaffected by a multiplicative constant in the octave size. Let $D(a)=1-H_2((1-a)/\lambda)$ for $0\le a<\mu$ and $D_*=.072194982$. For $0<\delta<1$ and $c>1/\mu$ one elementary bound is
$$
 \boxed{\ \Lambda_{x^\delta}(c)\le1-\delta D\big((1-\delta)/(c-\delta)\big).\ } \tag{17}
$$
Indeed on $[2^L,2^{L+1})$ use the fixed lower floor $2^{\delta L}$. Take any $a>(1-\delta)/(c-\delta)$ below $\mu$. In the record procedure of §4.1 charge $m$ steps per attempt and a rank loss of at least $am-O(1)$ per success. If the last attempt is at rank $m_*\ge\delta L-O(1)$, total work through this attempt is at most
$$
 (L-m_*)/a+m_*+O_{a,\delta}(1)
 \le ((1-\delta)/a+\delta)L+O_{a,\delta}(1).
$$
There are boundedly many stages for fixed $\delta$. Apply (5) and let $a$ decrease to the indicated value. A refined bound takes the supremum of savings $\beta<\delta D(0)$ with
$$
 \delta+\int_\delta^1 \frac{dv}{a(v)}<c,\qquad D(a(v))=\beta/v,\quad 0<a(v)<\mu. \tag{18}
$$
Use the increasing speed $a(m/L)$ at each rank, extending constantly at the ends. Every failure costs $2^{-\beta L+o(L)}$ before the polynomial clock charge. A successful drop from normalized rank $v$ to $v'$ above the floor pays $v\le\int_{v'}^v du/a(u)+o(1)$ by monotonicity. Pay the last $v_*$ by $\delta+\int_\delta^{v_*}du/a(u)$. This proves (18).

**[P]** A second bound, using Appendix B, is
$$
 \Lambda_{x^\delta}(c)\le1-\delta(D_*-3\sigma)
 \quad\text{if}\quad
 0<\sigma<.02,\quad M=\lceil8/\sigma\rceil,\quad
 \eta=\sigma/(8M),\quad c\ge (8/\eta)^{M+2}. \tag{19}
$$
The reserve in Appendix B is $C=H_1\le(6/\eta)^{M+1}$. The sum of tested ranks is at most $L/\eta+O_{\eta,\delta}(1)$ by the geometric decrease, so the sufficient clock above has slack. Apply (5) directly. Taking $\sigma$ a sufficiently large constant times $\ln\ln c/\ln c$ for large $c$ gives the bound $1-\delta D_*+O(\delta\ln\ln c/\ln c)$. This is a limiting upper bound supplied by these tests. It is not an asymptotic equality for $\Lambda$.

A useful mixed form is the saving
$$
 \delta\min\{\kappa D(a),D_*-3\sigma\},\qquad
 1\le\kappa\le1/\delta,\quad 0<a<\mu,\quad
 c>1/a+\kappa\delta\, C/\eta. \tag{20}
$$
Use the elementary test above rank $\kappa\delta L$ and the other test below it. The two geometric sums give the stated sufficient cost and the two reciprocal sums give the minimum. One may take the best of (17)–(20). In particular for every fixed $c>1/\mu$ the limiting inferior of the guaranteed saving divided by $\delta$ as $\delta\downarrow0$ is at least $D_*$, by fixing $a>1/c$, then $\kappa$ large and $\delta$ sufficiently small.

**[P]** On subpower scales one still has a useful probability bound. For $c>1/\mu$, $0<d_0<D_*$ and sufficiently small fixed $\delta_0>0$ depending on these choices, on a log octave $L$ for $+1$,
$$
  \Pr(\tau_B^T>cL)\ll_{c,d_0}B^{-d_0},\qquad 1\le B\le 2^{\delta_0 L}. \tag{21}
$$
Here are explicit quantifier details. Choose $a>1/c$ below $\mu$ and a local late test with $D_2>d_0$, rank loss $\eta m$, cost $\lceil Cm\rceil$. Choose $\xi>0$ small with $3\xi<D_2-d_0$ and $\xi<1/2$. When $L\le B^\xi$, use (20)'s two tests switching at a small fixed rank fraction $vL$ with $1/a+vC/\eta<c$. The clock count is $O(L^3)$ and the two losses are $O(2^{-vLD(a)})$ and $O(B^{-D_2})$. Choose $\delta_0$ small to absorb the first, and use $L^3\le B^{3\xi}$ on the second. The rounding overhead is $O(\log(2L))$ by geometric descent even for a small final rank.

For $L>B^\xi$ and odd starts, run (8) down to log height $v'L$ with $0<v'\ll1$. Choose $\delta_0<v'/4$. The pre-entry scales are far above the floor, so $O(L)$ replacements cost $O_A(L^{1-A})$. For sufficiently small $v'$, the iid shortcut time to that height plus $K'(v'L+1)$ is below $cL$ except with exponentially small probability. To see this, test $\lceil((1-v')/\gamma+\zeta)L\rceil$ gaps for small fixed $\zeta>0$, use exponential deviations for their sum from twice that index, and choose $2\zeta+K'v'$ smaller than the available slack. At entry apply (6), which allows every $d_0<D_*$ by the slack in Appendix B. Choose $(A-1)\xi>d_0$. For even starts first remove valuations exceeding a small fixed fraction of $L$ at exponentially small cost. For the rest use the same odd estimate at the reduced scale, allowing a smaller $\delta_0$ and a slightly smaller $c>1/\mu$ if needed. This proves (21).

| Floor | [P] Consequence for $c>1/\mu$ |
|---|---|
| Fixed $B$ | The survival fraction tends to the density $F_1(B)$ of never hitting. If positive, $\Lambda_B(c)=1$. |
| $(\log x)^A$, $A>0$ | Octave fraction $O((\log X)^{-A d_0})$. The resulting exponent bound is only 1. |
| $\exp(c_0\sqrt{\log x})$, $c_0>0$ | Octave fraction $O(\exp(-d_0 c_0\sqrt{\log X}))$ up to a constant. The exponent bound is still 1. |
| $x^\delta$, $0<\delta<1$ | Strict savings in (17)–(20). For $\delta\ge1$ the floor includes the start. |

**[P]** For the fixed-floor limit use (10) for the no-hit indicator. On starts eventually hitting $B$, passage to any fixed larger $A$ leaves a finite maximum residual time among the finitely many qualifying states $\le A$. Apply (21) to $A$ with slack in $c$, then let $A$ grow. For the critical exponential floor, (1) shows a nonzero shift of the limiting normal mean under the original centering, namely $-a_J c_0/(\sigma_J\ln2)$ with our binary log convention. For fixed power floors the natural centering is $a_J(1-\delta)L_x$ and the scale is $\sigma_J\sqrt{(1-\delta)L_x}$ by octave bracketing in (1).

**[R]** A density-zero tail need not have exponent below 1. Conversely $F_1(B)=0$ does not give a power saving for a clock at that floor. Restricting to finite hitting times removes the infinite atom and leaves the issue of rare very long finite times. Neither (21) nor the Brownian limit supplies the full Cramér spectrum. The final rank contributes a cost measured in bits of the floor, which is $o(L)$ on the subpower examples. There is no proved sharp barrier for the actual dynamics here.

### 7.3 [P] A certified family of long finite trajectories

The shortcut Mersenne calculation $T^n(2^n-1)=3^n-1$ forces only $(1+\lambda-o(1))n$ steps by the halving bound, and does not ensure a finite hit. [Applegate–Lagarias](https://arxiv.org/abs/math/0103054) prove a finite coefficient $6.14316$ per **natural** logarithm. It is below the typical coefficient in those units. We use the window method cited in §1, with a small independently generated certificate.

For a ternary unit $y$, inverse shortcut choices are $E:y\mapsto2y$ and $O:y\mapsto(2y-1)/3$. Allow $O$ only for $y=2,8\bmod9$ to keep a unit. With $Q=3^{12}$ the state is $s=y\bmod Q$. Under uniform ternary unit digits, $E$ has deterministic successor and $O$ has three equiprobable successors $(2s-1)/3+jQ/3\bmod Q$. This remains true given the state history. With $o$ odd choices made, the free ternary tail has been divided by $3^o$ and multiplied by the unit $2^i$, so the next revealed trit is uniform. Equivalently each cylinder splits into three equal classes at an odd inverse step.

**[C]** The integer certificate uses $D=10^9$, $g=552709000$, starting with $V=0$ and iterating 310 times
$$
 V_{\rm new}(s)=\left\lfloor\max_{\rm allowed}\{D\,1_O+\mathbb E_s V(s')\}\right\rfloor .
$$
For the final $V$ choose a maximizing action, breaking ties in favor of $E$. There are 354294 unit states and 92611 odd choices. The minimum of $3D\,1_O+3\mathbb E_s V(s')-3V(s)-3g$ is 909, and the span is 8489299685. The check recomputes successors from the three possible integer lifts. All iteration values lie in $[0,310D]$.

**[P]** Set $\theta=g/D=.552709$. Telescoping the drift inequality gives at least $\theta m-O(1)$ odd choices plus a bounded-increment martingale after $m$ steps. Its variance is $O(m)$, so for fixed $q<\theta$ the fraction failing to make $\lfloor qm\rfloor$ odd choices tends to zero. Stop choosing odd inverses once this many have occurred, using even inverses to complete $m$ steps. Success is measurable modulo $3^{12+\lfloor qm\rfloor}$, because before the cap the state history is determined by these trits.

Fix $1/2<q<\theta$, $0<r\le1$, let $m=\lfloor rn\rfloor$, $k=\lfloor qm\rfloor$ and $v=1-(1-\lambda q)r$. Take $y$ in $[2^{vn},2^{vn+1})$. As $v\ge\lambda q r$, the exceptional unit classes give $o(2^{vn})$ integers even at equality, by covering with complete periods. A positive proportion of these integers are odd units reaching 1 with $\tau(y)=(v/\mu+o(1))n$. Indeed §3.1 compares each odd residue class with the full odd octave for the invariant basin label, and §5 gives the conditional LLN. The $o(1)$ tolerance can be taken by a diagonal choice.

Reverse the successful capped path. At depth $i$ with $k_i$ odd inverses the value is $2^i3^{-k_i}(y-E_i)$ with $0\le E_i\le m3^k$ by expanding the inverse updates. More sharply, $E_i\le\sum_{j\le i}3^{k_j-1}2^{1-j}1_{O_j}\ll(3/2)^k$, since the $l$-th odd choice occurs no earlier than time $l$. This is $o(y)$ even when $v=\lambda q r$. Every reverse vertex has log height at least $(v-(\lambda-1)qr)n-O(1)$, and the final $x$ has $\log x=n+O(1)$. The vertices are positive, and $T^m x=y$ gives distinct $x$ for distinct $y$. Therefore $\tau(x)=m+\tau(y)$ on this family, and
$$
 \limsup_{\substack{x\to\infty\\\tau(x)<\infty}}\frac{\tau(x)}{\log x}
 \ \ge\ 1+\frac{\lambda\theta}{\mu}
$$
by $r=1$, $q\uparrow\theta$. The same inequality holds allowing infinity. This is a lower bound, not an evaluation of the limsup.

For floors with $\log f(x)/\log x\to\delta\ge0$ and $\delta<v-(\lambda-1)qr$, all reversed vertices exceed the floor. By the preterminal height law at $y$, outside $o(2^{vn})$ starts there is no crossing in any fixed strictly shorter time than $(v-\delta)n/\mu$ after $y$. Consequently
$$
 \boxed{\quad \Lambda_f(c)\ge v\quad\text{whenever}\quad
 c<r+(v-\delta)/\mu .\quad} \tag{22}
$$
This includes fixed and subpower floors with $\delta=0$ and remains valid restricting to finite trajectories. It is an actual lower spectrum over a limited range, with no assertion near the predicted root.

**[C]** The $12$-trit replay is intentionally smaller than [Leen's 16-trit computation](https://doi.org/10.5281/zenodo.23268829) reporting $7.626913$ per nat and [the 20-trit extension](https://rstation.ai/problems/collatz/papers/109) reporting $7.695086$ per nat. We did not rerun those large certificates.

## Appendix A. [P] Joint ternary smoothing and positive mass

### A.1 [P] Primitive characters

Here is a proof of the quantitative mixing input, including the extra precision used only for positivity. Write $\chi_r(z)=\exp(2\pi i(z\bmod3^r)/3^r)$. If $p$ gaps are used, $r=p+k$, $0\le k\le C\sqrt p$, and $3\nmid t$, then for every $A$
$$
 \mathbb E\left|\mathbb E(\chi_r(tY_p)\mid\mathcal D)\right|\ll_{A,C} p^{-A}, \tag{23}
$$
where $\mathcal D$ records pair sums of consecutive disjoint pairs and a last singleton if present. In particular marking any total clock preserves this *unnormalized* bound.

Given $\mathcal D$ the splits are independent uniform compositions. The second phase of a pair and the entering frequency of each next pair are fixed. After $2i$ gaps the balanced unit frequency is $t_i=t2^{-A_{2i}}\bmod3^{r-2i}$. Write its remaining exponent as $R$. Whenever the next pair sum is 3 and $|t_i|\ge\eta3^R$, the first phases differ by $t_i/4$ in that ring, of circular distance at least $\eta/4$ by multiplying by four. The modulus thus costs a factor at most $\cos(\pi\eta/4)<1$. Other factors cost at most 1. We show that for any prescribed $\epsilon>0$ one can choose fixed $0<\eta<1/100$ so that the expected product over the first $\lfloor15r/32\rfloor$ pairs is below $\epsilon$ for all sufficiently large $r$ when these pairs fit.

At a fresh pair start let the balanced frequency be $t'=2^s u$, $u$ odd, $s<\lambda R$. First consider large $s$. Realize gaps by waiting for heads in fair flips. Take a fixed window of $W$ flips immediately after the first $s$ flips. With probability tending to one as $s\to\infty$, the first $s$ contain at most $.54s$ heads. Thus for fixed $W$ all pairs used below fit in $\lfloor9R/20\rfloor$ pairs for large $s$, since $.54\lambda<.9$. Skip five window flips, then inspect disjoint five-flip groups. Each occurrence of $11011$ gives an even-indexed head at the first or second position of the group followed by two gaps totaling 3. The choice depends only on the entering head parity and the window. With probability $1-O(1/W)$ there are at least $W/500$ such groups by the binomial variance.

If the chosen head is at window position $j$, and $2l$ heads have occurred since the start, its balanced frequency $t''$ satisfies
$$
 2^j t''=u+z3^{R-2l},\qquad z\equiv-u\,9^l3^{-R}\pmod {2^j}.
$$
The normalized frequency differs modulo 1 from $z/2^j$ by at most $2^{-s-j}3^{.54s+W}$, tending to zero. The number $H$ of heads in the first $s$ flips modulo $2^{W+1}$ is asymptotically uniform for fixed $W$, by the binomial Fourier multipliers $((1+e^{2\pi i h/2^{W+1}})/2)^s$. Conditional on parity in that uniform comparison, $9^{\lfloor H/2\rfloor}\bmod2^W$ is uniform on $1\bmod8$, since $v_2(9^{2^l}-1)=3+l$ by squaring. Given the window and parity, $9^l$ at each chosen position is this variable times a fixed odd unit. As $j\ge 6$, the fraction of choices with $\|z/2^j\|<2\eta$ is $O(\eta+2^{-j})$. Summing and using Markov's inequality, except with probability $O(\eta+1/W)+o_s(1)$ fewer than $W/1000$ chosen positions are small. The comparison uses only the low bits of $H$ and we have separately charged the event $H>.54s$. Choose $\eta$ small, then $W$ large and then $s_0$ large. The expected product in a long test for $s\ge s_0$ is below $\epsilon/3$.

For $s<s_0$, in a short test of $s_0+2$ pairs all sums equal 3 with fixed positive probability. A small frequency divisible by 8 then divides literally by 8 as the modulus drops by 9. A small frequency not divisible by 8 gives next relative magnitude at least $(1-9\eta)/8>\eta$. Thus some pair pays a fixed factor. The expected product is bounded by $\rho<1$ uniformly at large conductors. Run at most a fixed $N$ short tests with $\rho^N<\epsilon/3$, switching to one long test on encountering $s\ge s_0$. Independence of future sums after each test bounds the whole expectation by $\rho^N+\epsilon/3$. The fixed short cost plus $9r/20$ fits within $15r/32$ for large $r$. This proves the claim.

Iterate at deterministic cut lengths $\lfloor15R/32\rfloor$ from the current conductor $R$ while $R$ exceeds a fixed threshold and $32(k+1)$. The remaining conductor is between $R/16$ and $R/16+2$, with the same excess $k$. Future pairs are independent and the new frequency is a unit. There are at least $\frac12\log_{16}p-O_C(1)$ iterations. Taking $\epsilon$ arbitrarily small proves (23).

### A.2 [P] From characters to marked densities

Let $H_{r,p,w}=3^r\Pr(Y_p=\cdot\bmod3^r,A_p=w)$ and let $P_j$ average on fibers modulo $3^j$. For $r=p+k$ as in (23), the sum over clocks of $\|H_{r,p,w}-P_{r-1}H_{r,p,w}\|_1$ is smaller than every fixed inverse power of $p$. Indeed split off the last $l=\lfloor p/12\rfloor$ gaps. For the head of length $a=p-l$ keep clocks $v\in[1.8a,3a]$ and $Y_a\le p^J$. The discarded mass is $O(e^{-ca}+p^{1-J})$ by exponential moments and $\mathbb E Y_a=a/3$. At fixed $v$ the integers $2^vY_a$ are distinct. Subtract $3^{a-1}$ and take the binary valuation to recover the last gap, divide and repeat, with the total fixing the first gap. Counting integers in a residue gives normalized head density at most $p^J+3^r2^{-v}\le p^J+1$ for large $p$. Its normalized $L^2$ norm is at most $(p^J+1)^{1/2}$.

At fixed head and tail clocks the law is the convolution with the law of $3^a2^{-v}Y_l$ marked at the tail clock. Subtracting the fiber average retains only frequencies coprime to 3, where the tail multiplier is bounded by (23) with conductor $l+k$. Parseval and $L^1\le L^2$ give arbitrary power savings after choosing $J$ and then the exponent in (23). There are $O(p^2)$ clock pairs through total $3p$, with exponentially small remainder. This proves (3). For every $1\le j\le p$ it also proves
$$
 \sum_w\|H_{p+k,p,w}-P_j H_{p+k,p,w}\|_1\ll_{A,C}j^{-A}. \tag{24}
$$
Telescope adjacent projections. For conductor $r'\le p$ the residue uses only the first $r'$ gaps and the remaining independent clock convolves their clock law, contracting the summed error. Above $p$ use the preceding bound, increasing the exponent to pay for the sum.

### A.3 [P] A lower bound uniform over lifts

An averaged estimate alone is insufficient at a particular fixed target. We give the pointwise step. For large integers $h$, put $n=101h^2$, $p=101h$, $0\le K\le202h$. There are nonnegative functions $g_w$ of residues modulo $3^p$, zero on nonunits and outside $1.8n\le w\le3n$, such that
$$
 \sum_w\langle g_w\rangle\ge1-O(n^{-3}),\quad
 g_w(z\bmod3^p)\le3^{n+K}2^{-w}\#\{\mathbf e:A_n=w,\ Y_n\le n^{10},\
                   Y_n=z\bmod3^{n+K}\}. \tag{25}
$$
Brackets denote uniform mean. For a prefix $u$ of length $l$ and clock $v$, transport a density $f$ on $3^q$ to $3^{l+q}$ by assigning $Q_u f(y)$ at $Y_u+Q_u y$ and zero off that image, $Q_u=3^l2^{-v}$. This injects the smaller ring, composes by concatenation, commutes with lifting densities to higher precisions, and multiplies their mean by $2^{-v}$. For prefixes with $Y_u\le F$, $Q_u\le\Omega$, summing transported $f_v$ has sup norm at most
$$
 (F+3^q\Omega)\sum_v\langle|f_v|\rangle . \tag{26}
$$
Indeed for fixed output, $v,y$, distinct $2^vY_u$ lie in one residue modulo $3^{l+q}$ and a real interval of length $2^v F$. Multiply their count by $Q_u$ and sum.

Begin with prefixes of length $100h$ with clock in $[1.8l,3l]$ and $Y_u\le h^{10}$. Extend by blocks of $h$ with clock in $[1.8h,3h]$ until $l=100h^2$. At each stage form the clock-indexed density by transporting, through these prefixes, the remaining unrestricted $n-l$ gaps at precision $h$, subtracting the prefix clock from the requested total. The initial family has mass $1-O(h^{-9})$ by the mean estimate and exponential tails, including restriction to central total clocks. Each prefix has $Q_u\le2^{-l/5}$ and $Y_u\le h^{10}+1$, by summing the contributions $2^{-l/5}2^h$ of appended blocks.

On passing to the next stage compare the remaining law at precision $h$ with its refinement at precision $2h$, then remove the bad first $h$-block. The sum of absolute mean errors over remaining clocks is $O_A(h^{-A})$ by (24) and the exponential tail. Transporting the refined law gives exactly the next family by concatenation. By (26), with $q=2h$, the sup error for each total clock is at most $(h^{10}+2)O_A(h^{-A})$, since the different prefix clocks give distinct residual clocks. At the last stage refine the remaining $h^2$ gaps from precision $h$ to $h^2+K$. The identical argument uses (24) with $K\le202\sqrt{h^2}$, and $3^{h^2+K}2^{-20h^2}<1$. Even an unrestricted final tail adds at most $2^{-20h^2}2^{h^2}$ to the real offset. Thus the resulting family is bounded by the right side of (25). Subtract the summed per-clock sup errors from the initial family lifted from precision $101h$, taking positive parts. The $O(h)$ stages and $O(h^2)$ clocks cost $O(h^{-6})$ by choosing $A$ large. The first trit is a unit. This proves (25).

### A.4 [P] Harmonic mass implies positivity here

Fix an odd target $y$ prime to 3 and any of our offsets. A reversed block from parent $p_0$ to child $x$ satisfies $p_0=Qx+dY$. Prescribing $x=a\bmod3^K$ selects $Y=d^{-1}(p_0-Qa)\bmod3^{n+K}$. Thus in weight $Q$ the family (25) supplies at least $3^{-K}g_w(d^{-1}p_0)$ to each requested child cell, provided intermediate vertices are positive. Thin fractionally to equality in each cell and clock. The prescription is disjoint over cells.

Take lengths $n_j=4^j n_0$ with $n_0=101h_0^2$ large. Repeat each length $l_j$ times, $H\le l_j\le5H$, $H=100$, in increasing order. Request the next block's coarse precision (at most $202h$) and finally zero. Any sufficiently large multiple of $n_0$ is such a total length. The digit sums through $j$ fill $[H(4^{j+1}-1)/3,5H(4^{j+1}-1)/3]$ in integers by overlapping consecutive translates, and successive ranges overlap. Make $n_0$ so large that the total deficits in (25) over all these blocks sum to less than $1/4$.

Seed with one inverse step $M=(2^e y-d)/3$ in a residue maximizing the first sum of $g_w(d^{-1}M)$, so its sum is at least $1/2$. This is possible for arbitrarily large $M$ because 2 generates the units modulo each power of three, by $v_3(4^j-1)=1+v_3(j)$. The same seed works for every sufficiently long schedule, since the first block is repeated. For every partial expansion from $M$, the accumulated absolute offset is bounded by
$$
 25H\left(n_0^{10}+\sum_{j>0} n_j^{10} 2^{-Hn_j/20}\right).
$$
Each complete block contracts by $2^{-n_j/5}$, the preceding scale gives the indicated bound, and partial offsets are bounded by full offsets. Partial multipliers are at most $2^{n_0}$ at the first scale and at most $2^{n_j-Hn_j/20}$ later. Choose $M$ so large that all inverse vertices stay above $y$. Integrality follows by reduction at each reversed prefix and oddness by the inverse formula.

At each such depth the retained total weight is at least $1/4$, by summing the equal weights into each next residue and multiplying the subsequent mean masses. For total length $n$ from $M$, each start $x=(M-dY)/Q$ is at most $2M\,2^{3n}$ and $1/x\ge Q/(2M)$. Starts are disjoint within and between depths by uniqueness and first hit of $y$. Summing over depths therefore gives reciprocal mass $\gg\ln X$ up to $X$. The natural density exists by (10) since the hitting label is invariant above $y$. If that density were zero, partial summation would give $o(\ln X)$, a contradiction. Every cycle contains an odd vertex prime to three since each odd successor is a unit. This proves the positivity used in §5.

## Appendix B. [P] A local estimate beyond one binary period

We supply the stronger local count used in (6), (9) and (19). Throughout this appendix $d=1$. In any translated interval of length $2^n$ the number of positive starts with $q_i\ge-\eta n$ for $0\le i\le H_1 n$ is at most
$$
 O_\sigma(2^{(.927805018+3\sigma)n}) \tag{27}
$$
for the parameters of (19). All exponents below mean upper bounds for $n^{-1}\log$ of an absolute value or count, up to $o(1)$ as $n\to\infty$ with every other parameter fixed. Times and drifts in this appendix are scaled by $n$ unless written with an integer subscript. We may fix finitely many cut times and odd counts for a polynomial cost. Rounding lengths costs $O(1/n)$.

### B.1 [P] Separation

Consider a bounded integral linear combination of a bounded number of rows with coefficients summing to zero. At observation starts $s_i$ of disjoint ordered blocks of lengths $l_i$, write $W_i$ for the combined state, $K_i$ the common cumulative odd count, $u_i=\lambda K_i/n-s_i$ and $D_i=2^{-nu_i}W_i$. The normalized change between two cuts has exponent at most minus the lowest scaled drift on that segment, since an odd step at time $j$ adds $2^{-q_j}/3$ to the normalized state. If words agree the paired forcing cancels.

Suppose $2^{nl_i}\mid W_i$, one zero forces all zeros, $D_1$ has exponent at most 1 and $D_{i+1}-D_i$ exponent at most $-d_i$. If
$$
 d_i,\ u_{i+1}\ge u_i+\Delta_i-\eta,\qquad
 \sum_{i=1}^r l_i>1+u_r-\sum_{i<r}\Delta_i+2r\eta \tag{28}
$$
with fixed strict slack and all $D_i$ of at most exponential size, all $W_i$ vanish for large $n$.

Otherwise use nonzero integral coordinates $Y_i=3^{K_r}D_i=3^{K_r-K_i}2^{ns_i}W_i$. Along a contrary sequence choose a fixed rational subspace of smallest dimension $m$ containing infinitely many points at unbounded $n$. Restrict coordinates to it, choosing the earliest independent indices $i_1<\dots<i_m$ and the latest $j_1<\dots<j_m$ by greedy scans. Every coordinate functional is nonzero. The intervals $[i_b,j_b]$ cover all indices. Indeed the prefix and suffix ranks through an index sum to at least $m+1$ by the common nonzero functional, and $i_b\le j_b$ by greediness. Project onto the earliest basis, use it at 3, the latest at 2, and $Y_1,Y_{i_b}-Y_{i_b-1}$ for $b>1$ at infinity. The latter are independent by triangularity. All forms are fixed rational forms.

The product of absolute values has exponent at most
$$
 1-\sum_b(s_{j_b}+l_{j_b}-s_{i_b})+\sum_b u_{i_b}-\sum_{b>1}d_{i_b-1}.
$$
Here the common $3^{K_r}$ factors at infinity cancel the $K_r$ parts of the savings at 3. The spans cover all lengths. Telescoping the first inequalities of (28) bounds the last two sums together by $u_r-\sum\Delta_i+2r\eta$. Thus the product is exponentially small and the height at most exponential. The theorem in §6.3 contradicts minimality of the subspace, with dimension one handled directly. This proves separation uniformly over translates.

### B.2 [P] Choosing observations with nested reserves

Set $l=(1+\sigma)/M$, $J=\lceil2/\eta\rceil+3$, $H_{M+1}=2$ and $H_i=2+(J+1)H_{i+1}$ for $i=M,\ldots,1$. Then $H_1\le(6/\eta)^{M+1}$. For each retained row start the first data block at zero. At the start of block $i$ the full next $H_i n$ clocks are protected above its starting drift $u_i$ minus $\eta$. Read $\lfloor ln\rfloor$ letters, ending at drift $v_i$. From this end test the next $H_{i+1}n$ clocks. If a drop larger than $\eta$ occurs, move to a minimum there and repeat, otherwise use the current position for the next start. The first $J$ tests fit inside the reservation. Each failed test loses more than $\eta$, impossible $J$ times since the total available drop is at most $(\lambda-1)l+\eta+o(1)$. The next start is a minimum on the gap and has its own reservation. In particular the *entire future selected schedule* stays above $u_i-\eta$ for each $i$, and $u_i-\eta\le u_{i+1}\le v_i$.

Write $z=u_{M+1}$, so $-\eta\le z\le(\lambda-1)(1+\sigma)+o(1)$. Read a final guard of length $g=\tfrac34(1+z)+2\sigma$ within the reserved two units. We have $g-z>\eta$ with slack. Freeze all times and odd counts, including the guard end. Assign data blocks to four classes greedily by adding weight $l+\Delta_i$, $\Delta_i=u_{i+1}-u_i$, to a lightest class. Weights are positive and at most $\lambda l<\sigma/4$ up to rounding, and total $1+\sigma+z+o(1)$. Thus for each class $A$
$$
 g+\sum_{i\in A}(l+\Delta_i)>1+z+\sigma/2. \tag{29}
$$
The slack exceeds $2(M+1)\eta$. A fixed unchanging lookahead at successive starts would not guarantee the protected intervals.

### B.3 [P] Counting tuples

For a word $H$ of length $b$ and weight $w$ use
$$
 2^b T^b x=3^w x+F(H),\quad F(H)=\sum_{H_i=1}2^i3^{w-k_{i+1}},\quad E(H)=3^{-w}F(H).
$$
Shared data words identify a row uniquely. Their differences have the binary divisibilities at all data starts. On a shared block the forcing cancels and on its gap the normalized change has exponent at most $-u_{i+1}$. A nonzero difference has normalized magnitude of exponent at least $l-u_i$, larger than $-u_{i+1}$, so zero propagates both ways. Apply (28) with telescoping increments through the last data block and total length $1+\sigma+o(1)$.

Take ordered triples of rows agreeing internally on the guard word, repetitions allowed. Group by the two guard-start differences from row one. On data block $i$ record for each other row the pair of labels
$$
 f\bmod 2^{nl},\quad \lfloor f/2^{nl+n(v_i-u_{i+1})}\rfloor,
 \qquad f=F(H_b)-F(H_1), \tag{30}
$$
with actual rounded lengths. **One class of labels fixes the group.** Compare corresponding differences in two triples with equal labels on that class. The first label gives binary divisibility of the difference of differences at each selected start, and guard divisibility holds by internal agreement. The second label makes the normalized discrepancy from that block at most of exponent $-u_{i+1}$. Through the gap and all skipped blocks the change has exponent at most $-u_{i+1}+\eta$ by the next reservation. The next observed drift is at least $u_{i+1}-\eta$. A zero propagates backward since $l>2\eta$. Any earlier zero forces a guard zero since the remaining normalized change has exponent at most $2\eta$ (all drifts are at least $-\eta$) and guard divisibility demands exponent $g-z>2\eta$. The first normalized value has exponent at most 1 by the original interval length and the drift bound. Apply (28) to the selected starts and guard using the original $\Delta_i$ of the selected indices and (29). This proves the assertion.

Conversely, for fixed group, propagate discrepancies backward from the guard. At a data start their unnormalized exponent is at most $\eta$, and at its end at most $v_i-u_{i+1}+\eta$ by the gap minimum and next reservation. There are at most $2^{\eta n+o(n)}$ possibilities for an integer start difference, determining the first label. With that difference fixed the end uncertainty costs at most $2^{\eta n+o(n)}$ possibilities for the second label. Thus across a class $A$ there are at most $2^{4|A|\eta n+o(n)}$ label choices per group.

Let $L_0$ be the row count, $D_g$ the number of guard words, $R_i(c)$ the number of data word triples on the fixed weight slice with the two first labels equal to vector $c$, and $E_i=\sum_c R_i(c)^4$. Convexity gives at least $L_0^3/D_g^2$ triples. For each group, in each class sum products of piece counts over the realized labels. Multiplying the four sums bounds the triples by row identification. Sum over groups by Hölder with exponent four. Raising a class sum to the fourth power costs at most its label multiplicity cubed times the sum of fourth powers. Class labels are disjoint across groups. Forget the second labels after raising to powers by $\sum a_i^4\le(\sum a_i)^4$ for nonnegative counts. Hence
$$
 L_0^3/D_g^2\le 2^{3M\eta n+o(n)}\prod_i E_i^{1/4}. \tag{31}
$$

### B.4 [P] The finite moment

Put $q=157/250$, $m=11$, $u=1/\lambda$, $h=H_2(u)$, $A_q=u\log(q/(1-q))$, $C_q=-\log(1-q)-A_q$, $a=u\log(u/(1-u))$. Let $\nu$ be the residue law of $E(H)$ modulo $2^m$ for independent Bernoulli-$q$ letters. Define
$$
 e=\sum_{s,t}\left(\sum_x\nu(x)\nu(x+s)\nu(x+t)\right)^4
$$
on this cyclic group. To bound $E_i$ consider four independent triples with equal binary differences. On the fixed weight slice one may use $E$ in place of $F$ since the multiplier is an odd unit. Drop the weight constraints after this change to bound the probability. For each new $m$-bit chunk the concatenation rule
$E(HJ)=E(H)+2^{|H|}3^{-\mathrm{wt}(H)}E(J)$
gives fixed translations, including carries, and row-specific odd unit multipliers conditional on earlier chunks. Hölder across the four copies bounds the probability of matching by the geometric mean of the four fourth-power sums of the marginal difference-vector laws. Each such sum is the agreement probability of four independent copies with the same multipliers. Equivalently the three differences from copy one are the same across all three rows. Each row's vector law is a common law permuted by its unit. Hölder across the rows bounds this probability by $e$. This uses independent bits solely to count words.

Iterating over complete chunks and dividing by the common probability on the weight slice yields
$$
 \frac{\log E_i}{12n}\le l\left(C_q+\frac{\log e}{12m}\right)-A_q(v_i-u_i)+o(1).
$$
The guard loses at most $\eta$, so by weighting at $u$ its word count has exponent at most $hg+a\eta$. Since $\sum_i(v_i-u_i)\ge z$, (31) gives, with $D'=C_q+\log e/(12m)$,
$$
 \frac{\log L_0}{n}\le h/2+D'+(D'+4h/3)\sigma
 +(h/2-A_q)z+(2a/3+M)\eta+o(1). \tag{32}
$$

**[C]** The replay enumerates $\nu$ via the reflected input residues. Write $D=2^{17}/q^{11}$, $b_x=\lceil D\nu(-x)\rceil$, $P_3=\sum b_x^3$, $S_{st}=\sum b_x b_{x+s}b_{x+t}$. Set $d_{st}=\lceil2^{32} S_{st}/P_3\rceil$, $r_0=2^{38}$, $r_i=\lceil r_{i-1}d_{st}/2^{32}\rceil$ separately per pair. Direct summation gives
$$
 P_3=17975924924906859,\qquad \sum_{s,t}r_4=555773465815258.
$$
It checks $S_{st}\le P_3$ and $\sum S_{st}=(\sum b_x)^3$. Upward rounding gives $e\le(P_3/D^3)^4\,2^{-38}\sum r_4$. Directed logarithm bounds imply $h/2+D'<.927805018$, $D'+4h/3<2$, $h/2<.475<A_q<.5$ and $a<.5$.

**[P]** Use $z\ge-\eta$, $2M\eta=\sigma/4$ in (32). There is strict slack below $.927805018+3\sigma$ to absorb polynomially many frozen classes. This proves (27), hence every fixed $D<D_*$ with sufficiently small $\sigma$. The ineffective threshold arises only after taking all the observation parameters fixed.

## Appendix C. [C] Numerical certificates and empirical laws

### [C] Constants

Entries below are truncated downward at 14 decimal places. All clock coefficients are per binary log unless marked per nat. The function $I$ is $I_1$ in §7.1. The inverse cutoff is the proved lower bound at the certified policy slope.

| Quantity | Lower decimal |
|---|---|
| λ | 1.58496250072115 |
| μ | 0.20751874963942 |
| γ | 0.41503749927884 |
| 1/μ | 4.81884167930641 |
| 3/γ | 7.22826251895962 |
| 1/γ | 2.40942083965320 |
| height SD | 0.79248125036057 |
| 1−H₂(1/λ) | 0.05004447281166 |
| T variance | 70.27582710934692 |
| T SD | 8.38306788170935 |
| C variance | 186.92891159222859 |
| C SD | 13.67219483448903 |
| U variance | 27.97486392262047 |
| U SD | 5.28912695277968 |
| LW fraction | 0.60908976792381 |
| T root per bit | 28.88874396488766 |
| T root per nat | 41.67764765565440 |
| C root per bit | 46.48458232207170 |
| C root per nat | 67.06307639384762 |
| U root per bit | 17.59583835718404 |
| U root per nat | 25.38542873819322 |
| I(5) | 0.00032466413773 |
| I(6) | 0.01150638021786 |
| I(8) | 0.06268293563285 |
| I(10) | 0.13319108776276 |
| I(15) | 0.34363243660936 |
| I(20) | 0.57379564485464 |
| I(25) | 0.81192240117159 |
| I(28) | 0.95685743022801 |
| I(29) | 1.00540645451763 |
| I(30) | 1.05405449987776 |
| I(40) | 1.54435527236826 |
| I(50) | 2.03869647015961 |
| I(100) | 4.52867295330784 |
| inverse slope cutoff | 5.22141633145554 |
| lower exponent at cutoff | 0.87602303881108 |
| inverse cutoff per nat | 7.53291144780755 |

**[C]** For rational $x\in[1,2]$ the constant calculation uses $y=(x-1)/(x+1)$ and 52 terms of $2\sum_{j\ge0}y^{2j+1}/(2j+1)$. Round down at denominator $2^{132}$ and add 53 units to bound the true log, since the residual is at most $2/(105\cdot3^{105}(1-1/9))<2^{-132}$. Reduce general arguments by powers of two, divide by oppositely rounded bounds on $\ln2$, and enclose square roots by integer squares. The two signs in the bisection of $H_2(q)-\lambda q$ are certified with these intervals.

### [C] Sampling and error bounds

The census uses $[2^{m-1},2^m)$ with $m=10,14,18,20$. Squares are square **values** in the octave, primes are selected by an Eratosthenes sieve. For controls the clock is the first visit to the indicated minimal vertex of the eventual cycle. The pooled $+5$ row uses each start's own such target. A time to 1 pooled over all cycles would have an infinite atom. The six $+5$ targets found here are $1,5,19,23,187,347$. All orbits in the sample reached a listed target and the program checks return to that target and absence of a smaller cycle vertex. Exhaustion of all possible cycles globally is not claimed.

**[C]** The raw binary file `clocks.bin` has one little-endian record of six unsigned 16-bit integers per start, in the octave order above, increasing $x$ within each octave. These are three pairs (shortcut time, target), in offset order $+1,-1,+5$. Together with the input index they specify the exact empirical distributions including the irrational normalizers. A second implementation verifies every record by memoized first hitting times. The survival table uses $2^{\tau(x)}>x^c$ with exact integers. The peak encountered in the enumerated paths is 336487075618.

**[C]** Means and variances use divisor $n$, skewness is the third centered moment divided by variance to the $3/2$ power, and KS is the maximum on **both** sides of all jumps. The height grid is $(.5,1,2,3,4)$ using the floor convention, with the orbit continued around its cycle. In the covariance tables $ij$ means the entry for grid points $i,j$ indexed from 1. The separate chord grid is $(1/4,1/2,3/4)$. For $k=\lfloor u\tau\rfloor$ and target $y$, the chord variable is
$$
 \frac{\log T^k x-(1-k/\tau)\log x-(k/\tau)\log y}{(\lambda/2)\sqrt{L_x/\mu}} .
$$

**[P]** On a fixed positive-density basin the joint limit gives a standard Brownian bridge at those interior fractions. Substitute $\tau/L_x\to1/\mu$ in the preterminal random argument by stochastic equicontinuity, and use the joint terminal fluctuation to obtain $\sqrt\mu(B(u/\mu)-uB(1/\mu))$. Its covariance is $\min(u,v)-uv$. This is a different process from $W_x$. Distributional convergence alone would not prove convergence of unbounded bridge moments. No corresponding true-target theorem for primes or squares is used to interpret the census.

**[C]** All dynamical transitions and grid indices are exact. For the latter, take the bit length of $x^j$ for $j=1,2,3,4$ and halve the integer log for $j=1/2$. Products fit in 128 bits. The real statistics are bounded approximations. In computing logs, 44 fractional bits are generated by squaring a normalized fixed-point mantissa at 63 fractional bits, extracting the high bit and renormalizing downwards. In log coordinates each step doubles previous error and adds at most $2^{-62}$, hence the initial-log error after decoding is below $2^{-44}+2^{-62}$. Factors are floored at denominator $2^{44}$. Square roots use corrected integer comparisons, with a machine square root only as an initial guess. At $9\le L_x<20$, logs below 54, $\tau\le4096$, the fixed-point errors including final rounding towards zero at $10^{-9}$ give absolute errors below $10^{-8}$ per standardized observation. For instance the centering error before normalization is below $30\cdot2^{-44}$, reciprocal scale errors are below $2^{-44}$ per stored factor and the denominator is at least $3-2^{-42}$. The checked magnitude bounds are 25 for clock scores and 50 for trajectory scores. Signed 128-bit sums suffice even for $2^{19}(25\cdot10^9)^3$. Moment propagation uses rational intervals. For skewness, if the input error is $\epsilon$, the variance error is at most $4\epsilon\sqrt v+4\epsilon^2$ and the third central moment error at most $6\epsilon v+12\epsilon^2\sqrt v+8\epsilon^3$ at computed variance $v$. The replay checks the resulting skewness bounds for each row.

**[C]** For KS, the standard normal CDF grid on $[0,8]$ at spacing $1/512$ uses Machin's identity, alternating arctangent enclosures and 176 integrated exponential-series terms in fixed point. The last remainder is bounded by $8\cdot32^{176}/176!$. At scale $2^{152}$, the absolute rounding error before normalization is bounded by $2^{71}$ integer units. Indeed the absolute-term recurrence propagates each unit by at most $e^{32}<3^{32}$ and $8\cdot176^2\cdot3^{32}<2^{70}$. Grid entries are checked within $10^{-9}$. Use symmetry and the normal tail bound beyond 8. Linear interpolation costs at most $1/(32\cdot512^2)$ since $|\Phi''|\le1/4$. A uniform perturbation of the sample by $\epsilon$ shifts the KS statistic against the continuous CDF by at most $\epsilon/\sqrt{2\pi}$ by CDF bracketing, irrespective of score order. Including printed rounding, score statistics and KS are within $0.0001$, and covariances within $0.0006$ by the product error bound.

**[R]** The samples do not give a close fit at every time. At $m=20$ the ordinary $+1$ variance at $s=4$ is 2.121 against 4, while at $s=2$ it is 1.916 against 2. Early landings and subsequent cycling remain visible. The same sample's clock KS distance is 0.0773 and skewness is 0.5995. The $-1$ conditional KS distances are larger. These numbers neither verify nor refute a limiting law.

### [C] Standardized shortcut times

| m | sample | n | max τ | mean | variance | skew | KS |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 10 | +1 all | 512 | 113 | -0.0417 | 0.9385 | 0.5711 | 0.1851 |
| 10 | +1 primes | 75 | 110 | 0.1157 | 0.9516 | 0.4556 | 0.1568 |
| 10 | +1 squares | 9 | 37 | -0.7412 | 0.0558 | 0.3610 | 0.6524 |
| 10 | −1 → 1 | 168 | 51 | -0.8489 | 0.0975 | 0.4381 | 0.5887 |
| 10 | −1 → 5 | 162 | 50 | -0.9222 | 0.1169 | 0.8763 | 0.6055 |
| 10 | −1 → 17 | 182 | 77 | -0.6703 | 0.4775 | 1.0440 | 0.4449 |
| 10 | +5 pooled | 512 | 79 | -0.7920 | 0.3703 | 1.4158 | 0.4875 |
| 10 | +5 → 1 | 79 | 70 | -0.8042 | 0.1901 | 1.1932 | 0.5281 |
| 10 | +5 → 5 | 102 | 79 | -0.4277 | 0.8403 | 0.6722 | 0.3742 |
| 10 | +5 → 19 | 237 | 62 | -0.8023 | 0.2193 | 0.8709 | 0.4910 |
| 10 | +5 → 23 | 47 | 34 | -1.2347 | 0.0513 | 1.1599 | 0.7494 |
| 10 | +5 → 187 | 24 | 37 | -1.0167 | 0.1994 | -0.2494 | 0.6513 |
| 10 | +5 → 347 | 23 | 30 | -1.1199 | 0.1410 | -0.1729 | 0.7462 |
| 14 | +1 all | 8192 | 174 | -0.0250 | 0.9006 | 0.4886 | 0.1131 |
| 14 | +1 primes | 872 | 166 | 0.0679 | 0.9402 | 0.5697 | 0.0946 |
| 14 | +1 squares | 37 | 133 | -0.0821 | 1.1268 | 0.4175 | 0.2563 |
| 14 | −1 → 1 | 2673 | 137 | -0.6914 | 0.3179 | 1.3011 | 0.4405 |
| 14 | −1 → 5 | 2667 | 124 | -0.7665 | 0.3586 | 1.4888 | 0.4711 |
| 14 | −1 → 17 | 2852 | 163 | -0.5800 | 0.5689 | 0.9966 | 0.3404 |
| 14 | +5 pooled | 8192 | 169 | -0.6692 | 0.5300 | 1.2024 | 0.3844 |
| 14 | +5 → 1 | 1150 | 169 | -0.6931 | 0.4345 | 1.5909 | 0.4307 |
| 14 | +5 → 5 | 1638 | 137 | -0.3721 | 0.7863 | 0.4671 | 0.2540 |
| 14 | +5 → 19 | 4069 | 149 | -0.6546 | 0.4613 | 1.4243 | 0.3918 |
| 14 | +5 → 23 | 743 | 77 | -1.1270 | 0.1563 | 0.8290 | 0.6339 |
| 14 | +5 → 187 | 261 | 76 | -1.0545 | 0.2441 | 0.3687 | 0.5677 |
| 14 | +5 → 347 | 331 | 88 | -0.9054 | 0.4177 | 0.6894 | 0.4961 |
| 18 | +1 all | 131072 | 278 | -0.0365 | 0.8946 | 0.5678 | 0.0902 |
| 18 | +1 primes | 10749 | 240 | 0.0713 | 0.9099 | 0.5586 | 0.0645 |
| 18 | +1 squares | 149 | 181 | -0.0480 | 0.9935 | 0.3731 | 0.1107 |
| 18 | −1 → 1 | 43180 | 235 | -0.6080 | 0.4662 | 1.2466 | 0.3762 |
| 18 | −1 → 5 | 42190 | 235 | -0.6509 | 0.5759 | 1.6147 | 0.3926 |
| 18 | −1 → 17 | 45702 | 223 | -0.5101 | 0.6606 | 0.9702 | 0.2960 |
| 18 | +5 pooled | 131072 | 237 | -0.5840 | 0.6374 | 1.1025 | 0.3274 |
| 18 | +5 → 1 | 18512 | 217 | -0.5883 | 0.6052 | 1.3433 | 0.3652 |
| 18 | +5 → 5 | 26214 | 204 | -0.3584 | 0.7683 | 0.5345 | 0.2074 |
| 18 | +5 → 19 | 64875 | 225 | -0.5561 | 0.5962 | 1.1987 | 0.3293 |
| 18 | +5 → 23 | 12337 | 237 | -0.9465 | 0.4737 | 2.1970 | 0.5206 |
| 18 | +5 → 187 | 4225 | 149 | -0.9710 | 0.3108 | 0.5142 | 0.5148 |
| 18 | +5 → 347 | 4909 | 155 | -0.8959 | 0.4573 | 0.8720 | 0.4819 |
| 20 | +1 all | 524288 | 329 | -0.0356 | 0.9004 | 0.5995 | 0.0773 |
| 20 | +1 primes | 38635 | 296 | 0.0643 | 0.9259 | 0.5995 | 0.0593 |
| 20 | +1 squares | 299 | 193 | -0.0843 | 0.9562 | 0.4584 | 0.0985 |
| 20 | −1 → 1 | 171843 | 256 | -0.5800 | 0.5226 | 1.2278 | 0.3570 |
| 20 | −1 → 5 | 169868 | 266 | -0.6067 | 0.6333 | 1.4456 | 0.3647 |
| 20 | −1 → 17 | 182577 | 350 | -0.4885 | 0.6832 | 0.9547 | 0.2869 |
| 20 | +5 pooled | 524288 | 285 | -0.5535 | 0.6720 | 1.0620 | 0.3073 |
| 20 | +5 → 1 | 73876 | 257 | -0.5620 | 0.6471 | 1.3023 | 0.3461 |
| 20 | +5 → 5 | 104858 | 241 | -0.3361 | 0.7887 | 0.5666 | 0.1910 |
| 20 | +5 → 19 | 260610 | 285 | -0.5273 | 0.6355 | 1.1459 | 0.3117 |
| 20 | +5 → 23 | 48659 | 270 | -0.9043 | 0.5150 | 1.8922 | 0.4912 |
| 20 | +5 → 187 | 16958 | 193 | -0.9180 | 0.3658 | 0.6262 | 0.4927 |
| 20 | +5 → 347 | 19327 | 181 | -0.8506 | 0.5090 | 0.8381 | 0.4458 |

### [C] Survival counts for the shortcut map to 1

| m | 5 | 6 | 8 | 10 | 15 | 20 | 25 | 28 | 29 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 10 | 188 | 172 | 100 | 5 | 0 | 0 | 0 | 0 | 0 |
| 14 | 3396 | 2723 | 668 | 63 | 0 | 0 | 0 | 0 | 0 |
| 18 | 55926 | 33644 | 6575 | 1046 | 1 | 0 | 0 | 0 | 0 |
| 20 | 225848 | 134912 | 24535 | 3384 | 8 | 0 | 0 | 0 | 0 |

### [C] Log-height covariances

| m | sample | 11 | 12 | 13 | 14 | 15 | 22 | 23 | 24 | 25 | 33 | 34 | 35 | 44 | 45 | 55 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 10 | +1 all | 0.419 | 0.417 | 0.348 | 0.245 | 0.129 | 0.936 | 0.919 | 0.711 | 0.494 | 1.790 | 1.750 | 1.503 | 2.492 | 2.363 | 2.761 |
| 10 | +1 primes | 0.281 | 0.219 | 0.110 | 0.018 | 0.005 | 0.687 | 0.635 | 0.471 | 0.330 | 1.362 | 1.397 | 1.325 | 2.275 | 2.396 | 3.187 |
| 10 | +1 squares | 0.480 | 0.235 | 0.010 | -0.121 | -0.036 | 0.914 | 0.808 | 0.453 | -0.045 | 0.943 | 0.624 | -0.074 | 0.498 | -0.041 | 0.033 |
| 10 | −1 → 1 | 0.370 | 0.385 | 0.479 | 0.318 | 0.045 | 0.927 | 1.079 | 0.530 | 0.113 | 2.173 | 1.094 | 0.176 | 0.954 | 0.176 | 0.121 |
| 10 | −1 → 5 | 0.419 | 0.448 | 0.313 | 0.121 | 0.023 | 1.036 | 0.601 | 0.246 | 0.044 | 0.975 | 0.349 | 0.127 | 0.383 | 0.134 | 0.100 |
| 10 | −1 → 17 | 0.453 | 0.410 | 0.342 | 0.322 | 0.168 | 0.853 | 0.688 | 0.574 | 0.300 | 1.255 | 1.148 | 0.699 | 1.394 | 0.935 | 0.914 |
| 10 | +5 pooled | 0.419 | 0.408 | 0.349 | 0.211 | 0.161 | 0.918 | 0.738 | 0.586 | 0.500 | 1.402 | 1.131 | 1.028 | 1.434 | 1.303 | 1.568 |
| 10 | +5 → 1 | 0.406 | 0.484 | 0.604 | 0.310 | 0.149 | 1.151 | 1.197 | 0.733 | 0.292 | 2.201 | 1.413 | 0.598 | 1.654 | 0.735 | 0.693 |
| 10 | +5 → 5 | 0.415 | 0.444 | 0.596 | 0.448 | 0.341 | 0.996 | 1.166 | 1.084 | 0.965 | 2.123 | 2.201 | 2.075 | 2.836 | 2.752 | 2.955 |
| 10 | +5 → 19 | 0.375 | 0.315 | 0.160 | 0.071 | 0.041 | 0.726 | 0.251 | 0.181 | 0.069 | 0.517 | 0.181 | 0.072 | 0.304 | 0.117 | 0.194 |
| 10 | +5 → 23 | 0.541 | 0.460 | 0.118 | -0.029 | -0.015 | 0.620 | 0.250 | -0.017 | -0.018 | 0.263 | -0.005 | -0.020 | 0.034 | 0.012 | 0.035 |
| 10 | +5 → 187 | 0.273 | -0.001 | -0.030 | -0.046 | -0.029 | 0.277 | -0.064 | -0.054 | 0.173 | 0.116 | 0.099 | -0.091 | 0.229 | -0.060 | 0.205 |
| 10 | +5 → 347 | 0.235 | 0.116 | -0.120 | 0.054 | 0.024 | 0.248 | -0.065 | 0.069 | 0.138 | 0.190 | -0.061 | 0.004 | 0.072 | 0.026 | 0.139 |
| 14 | +1 all | 0.443 | 0.442 | 0.420 | 0.307 | 0.176 | 0.958 | 0.914 | 0.704 | 0.413 | 1.859 | 1.652 | 1.188 | 2.359 | 2.012 | 2.429 |
| 14 | +1 primes | 0.368 | 0.361 | 0.358 | 0.243 | 0.142 | 0.881 | 0.848 | 0.665 | 0.414 | 1.796 | 1.614 | 1.166 | 2.326 | 1.991 | 2.400 |
| 14 | +1 squares | 0.554 | 0.587 | 0.638 | 0.712 | 0.629 | 1.127 | 1.134 | 1.211 | 1.139 | 1.945 | 1.812 | 1.784 | 2.424 | 2.357 | 2.807 |
| 14 | −1 → 1 | 0.453 | 0.486 | 0.610 | 0.571 | 0.357 | 1.037 | 1.250 | 1.109 | 0.688 | 2.506 | 1.994 | 1.177 | 2.365 | 1.426 | 1.407 |
| 14 | −1 → 5 | 0.425 | 0.425 | 0.493 | 0.340 | 0.191 | 0.926 | 0.971 | 0.704 | 0.371 | 1.876 | 1.288 | 0.697 | 1.493 | 0.835 | 0.774 |
| 14 | −1 → 17 | 0.450 | 0.420 | 0.285 | 0.151 | 0.135 | 0.921 | 0.686 | 0.379 | 0.277 | 1.287 | 0.854 | 0.530 | 1.067 | 0.689 | 0.700 |
| 14 | +5 pooled | 0.443 | 0.439 | 0.365 | 0.234 | 0.136 | 0.951 | 0.812 | 0.550 | 0.322 | 1.581 | 1.166 | 0.816 | 1.579 | 1.209 | 1.400 |
| 14 | +5 → 1 | 0.454 | 0.454 | 0.520 | 0.449 | 0.294 | 0.933 | 1.060 | 0.880 | 0.528 | 2.399 | 1.763 | 1.064 | 2.365 | 1.479 | 1.484 |
| 14 | +5 → 5 | 0.443 | 0.439 | 0.365 | 0.228 | 0.139 | 0.956 | 0.878 | 0.604 | 0.344 | 1.714 | 1.517 | 1.145 | 2.160 | 1.935 | 2.291 |
| 14 | +5 → 19 | 0.455 | 0.483 | 0.389 | 0.246 | 0.148 | 1.046 | 0.851 | 0.538 | 0.337 | 1.453 | 0.947 | 0.561 | 1.138 | 0.702 | 0.712 |
| 14 | +5 → 23 | 0.376 | 0.356 | 0.283 | 0.083 | 0.015 | 0.823 | 0.607 | 0.208 | 0.046 | 1.019 | 0.392 | 0.108 | 0.450 | 0.102 | 0.115 |
| 14 | +5 → 187 | 0.386 | 0.208 | 0.025 | 0.037 | -0.024 | 0.440 | -0.042 | 0.122 | -0.108 | 0.200 | -0.070 | 0.142 | 0.158 | -0.071 | 0.175 |
| 14 | +5 → 347 | 0.388 | 0.225 | 0.084 | 0.013 | 0.015 | 0.461 | 0.059 | 0.106 | -0.065 | 0.264 | 0.032 | 0.058 | 0.212 | -0.102 | 0.127 |
| 18 | +1 all | 0.456 | 0.456 | 0.449 | 0.344 | 0.224 | 0.968 | 0.945 | 0.725 | 0.473 | 1.910 | 1.598 | 1.051 | 2.295 | 1.804 | 2.204 |
| 18 | +1 primes | 0.405 | 0.405 | 0.393 | 0.319 | 0.215 | 0.915 | 0.898 | 0.721 | 0.487 | 1.872 | 1.605 | 1.081 | 2.345 | 1.853 | 2.283 |
| 18 | +1 squares | 0.606 | 0.637 | 0.712 | 0.632 | 0.382 | 1.142 | 1.171 | 0.979 | 0.595 | 2.063 | 1.720 | 1.082 | 2.481 | 1.911 | 2.263 |
| 18 | −1 → 1 | 0.447 | 0.448 | 0.511 | 0.503 | 0.326 | 0.968 | 1.106 | 1.077 | 0.692 | 2.320 | 2.148 | 1.399 | 2.870 | 1.912 | 1.900 |
| 18 | −1 → 5 | 0.460 | 0.464 | 0.498 | 0.423 | 0.260 | 0.975 | 1.046 | 0.874 | 0.549 | 2.048 | 1.699 | 1.072 | 2.145 | 1.422 | 1.381 |
| 18 | −1 → 17 | 0.460 | 0.455 | 0.364 | 0.247 | 0.173 | 0.964 | 0.777 | 0.509 | 0.360 | 1.462 | 0.989 | 0.623 | 1.259 | 0.798 | 0.829 |
| 18 | +5 pooled | 0.456 | 0.455 | 0.419 | 0.298 | 0.179 | 0.966 | 0.887 | 0.637 | 0.385 | 1.736 | 1.324 | 0.843 | 1.773 | 1.254 | 1.417 |
| 18 | +5 → 1 | 0.454 | 0.459 | 0.506 | 0.462 | 0.299 | 0.978 | 1.080 | 0.990 | 0.648 | 2.287 | 1.986 | 1.303 | 2.762 | 1.884 | 1.989 |
| 18 | +5 → 5 | 0.456 | 0.455 | 0.413 | 0.247 | 0.148 | 0.966 | 0.889 | 0.555 | 0.349 | 1.789 | 1.407 | 0.887 | 2.006 | 1.579 | 1.892 |
| 18 | +5 → 19 | 0.452 | 0.452 | 0.420 | 0.300 | 0.177 | 0.970 | 0.898 | 0.642 | 0.378 | 1.714 | 1.229 | 0.743 | 1.497 | 0.920 | 0.937 |
| 18 | +5 → 23 | 0.457 | 0.467 | 0.463 | 0.321 | 0.190 | 0.970 | 0.935 | 0.657 | 0.407 | 1.680 | 1.204 | 0.721 | 1.453 | 0.908 | 0.888 |
| 18 | +5 → 187 | 0.493 | 0.465 | 0.190 | 0.073 | 0.020 | 0.919 | 0.319 | 0.158 | 0.048 | 0.497 | 0.113 | 0.020 | 0.255 | 0.038 | 0.131 |
| 18 | +5 → 347 | 0.483 | 0.446 | 0.204 | 0.087 | 0.054 | 0.888 | 0.413 | 0.161 | 0.119 | 0.588 | 0.208 | 0.058 | 0.316 | 0.063 | 0.174 |
| 20 | +1 all | 0.460 | 0.460 | 0.452 | 0.371 | 0.252 | 0.972 | 0.950 | 0.768 | 0.518 | 1.916 | 1.632 | 1.070 | 2.333 | 1.754 | 2.121 |
| 20 | +1 primes | 0.408 | 0.408 | 0.406 | 0.349 | 0.248 | 0.918 | 0.914 | 0.779 | 0.535 | 1.900 | 1.668 | 1.116 | 2.416 | 1.836 | 2.237 |
| 20 | +1 squares | 0.547 | 0.567 | 0.611 | 0.519 | 0.297 | 1.123 | 1.122 | 0.911 | 0.535 | 2.060 | 1.778 | 1.147 | 2.404 | 1.784 | 2.140 |
| 20 | −1 → 1 | 0.458 | 0.455 | 0.496 | 0.498 | 0.341 | 0.965 | 1.063 | 1.062 | 0.714 | 2.234 | 2.161 | 1.464 | 3.014 | 2.082 | 2.146 |
| 20 | −1 → 5 | 0.465 | 0.468 | 0.493 | 0.432 | 0.269 | 0.982 | 1.044 | 0.911 | 0.579 | 2.069 | 1.797 | 1.162 | 2.309 | 1.570 | 1.559 |
| 20 | −1 → 17 | 0.458 | 0.458 | 0.396 | 0.274 | 0.177 | 0.969 | 0.833 | 0.570 | 0.375 | 1.601 | 1.117 | 0.666 | 1.398 | 0.839 | 0.924 |
| 20 | +5 pooled | 0.460 | 0.460 | 0.434 | 0.317 | 0.192 | 0.971 | 0.914 | 0.671 | 0.409 | 1.806 | 1.390 | 0.867 | 1.856 | 1.289 | 1.435 |
| 20 | +5 → 1 | 0.463 | 0.462 | 0.491 | 0.457 | 0.296 | 0.982 | 1.052 | 0.986 | 0.645 | 2.225 | 1.985 | 1.328 | 2.841 | 1.941 | 2.084 |
| 20 | +5 → 5 | 0.460 | 0.459 | 0.434 | 0.286 | 0.190 | 0.970 | 0.911 | 0.602 | 0.405 | 1.840 | 1.425 | 0.892 | 2.015 | 1.490 | 1.777 |
| 20 | +5 → 19 | 0.461 | 0.458 | 0.432 | 0.314 | 0.185 | 0.966 | 0.917 | 0.669 | 0.395 | 1.789 | 1.324 | 0.797 | 1.639 | 1.042 | 1.046 |
| 20 | +5 → 23 | 0.450 | 0.457 | 0.467 | 0.328 | 0.172 | 0.962 | 0.968 | 0.689 | 0.383 | 1.848 | 1.346 | 0.768 | 1.574 | 0.973 | 0.942 |
| 20 | +5 → 187 | 0.463 | 0.488 | 0.287 | 0.131 | 0.056 | 1.026 | 0.554 | 0.258 | 0.118 | 0.827 | 0.332 | 0.096 | 0.415 | 0.125 | 0.219 |
| 20 | +5 → 347 | 0.464 | 0.464 | 0.274 | 0.134 | 0.071 | 0.959 | 0.557 | 0.252 | 0.136 | 0.855 | 0.415 | 0.151 | 0.472 | 0.185 | 0.253 |

### [C] Chord covariances

| m | sample | 11 | 12 | 13 | 22 | 23 | 33 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 10 | +1 all | 0.096 | 0.050 | -0.007 | 0.189 | 0.134 | 0.225 |
| 10 | +1 primes | 0.077 | 0.018 | -0.039 | 0.146 | 0.125 | 0.232 |
| 10 | +1 squares | 0.057 | 0.058 | 0.006 | 0.122 | 0.000 | 0.007 |
| 10 | −1 → 1 | 0.085 | 0.045 | 0.030 | 0.085 | 0.057 | 0.062 |
| 10 | −1 → 5 | 0.073 | 0.052 | 0.051 | 0.118 | 0.056 | 0.079 |
| 10 | −1 → 17 | 0.123 | 0.103 | 0.029 | 0.176 | 0.051 | 0.041 |
| 10 | +5 pooled | 0.087 | 0.068 | 0.061 | 0.142 | 0.121 | 0.163 |
| 10 | +5 → 1 | 0.057 | 0.045 | 0.042 | 0.111 | 0.088 | 0.084 |
| 10 | +5 → 5 | 0.102 | 0.119 | 0.086 | 0.256 | 0.195 | 0.210 |
| 10 | +5 → 19 | 0.071 | 0.018 | 0.018 | 0.055 | 0.044 | 0.097 |
| 10 | +5 → 23 | 0.053 | 0.041 | 0.009 | 0.078 | 0.031 | 0.043 |
| 10 | +5 → 187 | 0.049 | 0.031 | 0.012 | 0.043 | 0.023 | 0.022 |
| 10 | +5 → 347 | 0.041 | 0.006 | 0.001 | 0.052 | -0.004 | 0.008 |
| 14 | +1 all | 0.174 | 0.067 | -0.022 | 0.128 | 0.034 | 0.198 |
| 14 | +1 primes | 0.180 | 0.067 | -0.028 | 0.128 | 0.020 | 0.205 |
| 14 | +1 squares | 0.111 | 0.030 | 0.025 | 0.156 | 0.070 | 0.260 |
| 14 | −1 → 1 | 0.114 | 0.064 | 0.039 | 0.127 | 0.049 | 0.064 |
| 14 | −1 → 5 | 0.097 | 0.056 | 0.039 | 0.105 | 0.056 | 0.109 |
| 14 | −1 → 17 | 0.103 | 0.039 | 0.026 | 0.121 | 0.062 | 0.093 |
| 14 | +5 pooled | 0.119 | 0.071 | 0.032 | 0.151 | 0.084 | 0.136 |
| 14 | +5 → 1 | 0.104 | 0.057 | 0.045 | 0.091 | 0.057 | 0.086 |
| 14 | +5 → 5 | 0.113 | 0.041 | -0.017 | 0.115 | 0.069 | 0.184 |
| 14 | +5 → 19 | 0.132 | 0.090 | 0.033 | 0.160 | 0.048 | 0.061 |
| 14 | +5 → 23 | 0.059 | 0.024 | 0.029 | 0.059 | 0.044 | 0.090 |
| 14 | +5 → 187 | 0.093 | -0.011 | 0.012 | 0.031 | -0.007 | 0.018 |
| 14 | +5 → 347 | 0.074 | 0.020 | 0.023 | 0.061 | -0.004 | 0.027 |
| 18 | +1 all | 0.182 | 0.089 | -0.012 | 0.168 | 0.003 | 0.129 |
| 18 | +1 primes | 0.183 | 0.097 | -0.014 | 0.187 | 0.001 | 0.121 |
| 18 | +1 squares | 0.167 | 0.095 | 0.018 | 0.188 | 0.016 | 0.153 |
| 18 | −1 → 1 | 0.115 | 0.069 | 0.030 | 0.143 | 0.049 | 0.064 |
| 18 | −1 → 5 | 0.119 | 0.074 | 0.033 | 0.140 | 0.056 | 0.083 |
| 18 | −1 → 17 | 0.136 | 0.053 | 0.026 | 0.123 | 0.052 | 0.091 |
| 18 | +5 pooled | 0.131 | 0.079 | 0.033 | 0.165 | 0.072 | 0.138 |
| 18 | +5 → 1 | 0.127 | 0.069 | 0.037 | 0.124 | 0.054 | 0.081 |
| 18 | +5 → 5 | 0.159 | 0.064 | -0.016 | 0.119 | 0.010 | 0.146 |
| 18 | +5 → 19 | 0.122 | 0.080 | 0.035 | 0.176 | 0.064 | 0.081 |
| 18 | +5 → 23 | 0.103 | 0.068 | 0.034 | 0.128 | 0.052 | 0.074 |
| 18 | +5 → 187 | 0.105 | 0.057 | 0.017 | 0.114 | 0.016 | 0.030 |
| 18 | +5 → 347 | 0.109 | 0.060 | 0.025 | 0.121 | 0.023 | 0.049 |
| 20 | +1 all | 0.181 | 0.104 | -0.003 | 0.200 | 0.008 | 0.101 |
| 20 | +1 primes | 0.182 | 0.109 | -0.002 | 0.218 | 0.010 | 0.095 |
| 20 | +1 squares | 0.180 | 0.110 | 0.006 | 0.196 | 0.011 | 0.105 |
| 20 | −1 → 1 | 0.120 | 0.071 | 0.032 | 0.144 | 0.054 | 0.075 |
| 20 | −1 → 5 | 0.124 | 0.073 | 0.032 | 0.144 | 0.059 | 0.083 |
| 20 | −1 → 17 | 0.141 | 0.066 | 0.028 | 0.137 | 0.049 | 0.087 |
| 20 | +5 pooled | 0.133 | 0.081 | 0.034 | 0.167 | 0.070 | 0.137 |
| 20 | +5 → 1 | 0.129 | 0.074 | 0.030 | 0.139 | 0.053 | 0.079 |
| 20 | +5 → 5 | 0.162 | 0.076 | -0.011 | 0.143 | 0.004 | 0.119 |
| 20 | +5 → 19 | 0.125 | 0.077 | 0.037 | 0.170 | 0.070 | 0.094 |
| 20 | +5 → 23 | 0.103 | 0.064 | 0.030 | 0.131 | 0.049 | 0.068 |
| 20 | +5 → 187 | 0.110 | 0.081 | 0.018 | 0.162 | 0.031 | 0.041 |
| 20 | +5 → 347 | 0.119 | 0.072 | 0.030 | 0.139 | 0.038 | 0.063 |

### [C] Reproduction and evidence boundary

Run `bash replay.sh` in the accompanying directory. It compiles the three C11 programs with optimization and warnings as errors. The virtual-memory limit is 240000 KiB, each executable and Python run has a 12-second timeout, and the driver enforces an elapsed time below 15 seconds. The replay recomputes the coefficients, root brackets, drift and rectangular moment certificates, deterministic checks on the clock and transfer algebra, all records and all printed tables. It checks their correspondence to this report. The driver uses the Python standard library and links C against the system math library. It performs no downloads.

**[R]** Verification of the finite predicates is distinct from proof of the limit exchanges, uniform estimates, schematic inequalities for all sufficiently large parameters, and applications of classical probability, sieve and Diophantine theorems. Those are paper arguments. No exact large-deviation spectrum, effective onset for the Subspace Theorem bounds, or resolution of the Collatz conjecture is claimed.
