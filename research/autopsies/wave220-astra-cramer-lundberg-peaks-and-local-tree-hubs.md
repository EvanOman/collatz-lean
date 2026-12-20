# Wave 220-Astra: Extreme-Value Cramér–Lundberg Peak Laws ($\alpha_0 = 1$, $60$-Digit Spitzer Constants, & Exact $N(X,\beta)\sim \frac{C_{\mathrm{CL}}^T}{1-\beta}X^{1-\beta}$, `Test 566`), and Periodic Pointwise Local Limit Laws, Mod-$m$ Equidistribution, $O(B^{-0.08})$ Pre-Floor Disjointness, & Collatz-Tree First-Meeting Hubs (`Test 567`)

> **Candidate Dossier `#236`** · **Fast-Kill / Positive-Engine Markdown (`0` LOC Lean)** · Both parts independently replayed (`7.06 s` and `5.39 s`, `0` errors) and hygiene-verified.
>
> - **Part I (`Wave 220-Astra-A`, `Test 566`):** Proves the full stopped-lifetime peak law $\nu_{\max}$ (purely atomic!) with late-return control across all three clocks (`T, C, U`) and the conditioned peak-time CLT (`5.298802786555887` pre-peak steps/bit, variance `70.0765194464393`); certifies `60`-digit Cramér–Lundberg / Spitzer constants ($p_0 = 0.286315396530001\ldots$, $C_{\mathrm{CL}}^T = C_{\mathrm{CL}}^{U,\mathrm{odd}} = 0.831837568522166\ldots$, $C_{\mathrm{CL}}^C = 2 C_{\mathrm{CL}}^T = 1.663675137044332\ldots$); and proves via disjoint first crossings that the $1/\sqrt{\log X}$ penalty vanishes: $N(X,\beta)\sim \frac{C_{\mathrm{CL}}^T}{1-\beta} X^{1-\beta}$ for every $0 < \beta < \mu_+ = (3\log_2 3 - 4)/4$ (halving at the critical exponent $\beta = \mu_+$).
> - **Part II (`Wave 220-Astra-B`, `Test 567`):** Refutes both pure Gaussian pointwise LLT (on all three clocks) and unrestricted adaptive-floor mod-$m$ equidistribution (explicit counterexample); proves pointwise LLT with a nonconstant periodic factor for common growing floors (crediting David Leen's *Gaussian but not locally Gaussian* for the periodic fixed-target histogram law), mesoscopic Gaussian LLT for every diverging subnormal window $W \to \infty$, $W = o(\sqrt{L})$, and joint Gaussian + uniform mod-$m$ mixing on common floors and fixed cycle basins (giving exact equal-step coalescence limits `1/2`, `1/3`, `1` for `T, C, U`); proves unconditional pre-floor pairwise collision bound $O(B^{-0.08})$ uniformly in $X$ and equivalence of all-time disjointness to no divergent orbits; and computes the exact first-meeting hub spectrum over $4 \times 10^{12}$ ordered pairs through $2\times 10^6$ (`v = 20`: `43.9704%`, `v = 8`: `11.6560%`, `v = 11`: `9.6691%`; `9,687,496` branching rows).

---

## Part I (`Wave 220-Astra-A`, `Test 566`): Extreme-Value Theory, Full-Lifetime Peak Laws, and Cramér–Lundberg Excursion Geometry

# Peak heights and passage times of Collatz excursions

## Abstract

**[P]** A uniformly sampled positive integer, run until its first visit at or below a diverging subpower floor, has a limiting shortcut peak ratio with a **purely atomic** law. Its atoms are dense above one. Its upper tail is asymptotic to $C/t$. The odd Syracuse clock gives the same law on odd starts. The raw clock gives tail constant $2C$. These conclusions concern stopped peaks. For unrestricted peaks, §8 identifies any missing finite mass with the density of unbounded orbits. For a high excursion, the ascent has asymptotic odd fraction $3/4$ and a Gaussian peak time. The first move away from the maximum is necessarily a halving. The long descent has odd fraction $1/2$.

**[P]** Write $\lambda=\log_2 3$, $v=3\lambda/4-1$. For $0<\beta<v$ the number of starts $n\le X$ reaching $n^{1+\beta}$ within $\lfloor\log_2 n\rfloor$ steps is asymptotic to
$$
                   \frac{C}{1-\beta}X^{1-\beta}.
$$
At $\beta=v$ the coefficient is halved. Both are lower bounds in the sense of a lower limit for the full excursion and the unrestricted supremum. A separate argument covers small inputs when the common deadline is $\lfloor\log_2 X\rfloor$. For an arbitrary slowly diverging floor the full upper estimate retains an explicit floor error.

**[C]** The first digits are $C=0.831837568522166\ldots$ and $\Pr(W=1)=0.286315396530001\ldots$. The numerical appendix gives outward intervals, an exhaustive census and two samples of $4\,194\,304$ starts each.

**[H]** A true integer record exponent above $\lambda$, the proposed value 2, absence of divergent orbits and the Collatz conjecture remain unresolved here.

**[C] Evidence convention.** A tag governs the ensuing argument, equations and tables until another tag or heading. **[P]** denotes a paper proof, including applications of specified theorems. **[C]** denotes a source check or a finite computation. **[R]** identifies a refutation, scope restriction or invalid inference. **[H]** marks a conjecture or remaining question. All proofs are informal. No external research preprint is used as a premise.

## 1. Provenance and dependencies

**[C]** [Lagarias and Weiss (1992)](https://doi.org/10.1214/aoap/1177005779), equation (1.5), give the elementary integer lower exponent $\log_2 3$. Theorems 2.3–2.4 concern the repeated random walk. Their Conjecture 3 concerns integers. [Kontorovich and Lagarias (2010), §§2.4 and 4.3–4.4](https://arxiv.org/pdf/0910.1944#page=26), restate the distinction in Theorems 4.3–4.4 and Conjecture 4.2, give the two-segment prediction including the $3/4$ slope, and discuss coalescence. Neither the optimizer nor the quadratic prediction originates here.

**[C]** [Oliveira e Silva (1999)](https://doi.org/10.1090/S0025-5718-99-01031-5) and [Roosendaal’s path records](https://www.ericr.nl/wondrous/pathrecs.html) provide computational benchmarks. [Krasikov and Lagarias](https://arxiv.org/abs/math/0205002) count predecessors reaching 1. A count for a fixed root supplies no small predecessor for each prescribed growing height. [Tao, Theorem 1.3](https://doi.org/10.1017/fmp.2022.8) concerns almost-bounded minima in logarithmic density. [Inselmann](https://arxiv.org/abs/2402.03276) studied simultaneous height approximation on a logarithmic clock. None of these statements alone gives the late-return estimate below. The literature search located no verified improvement of the unrestricted integer lower **power** beyond $\lambda$. This is a statement about the sources examined, with no claim of priority or completeness.

**[C]** The probability ingredients are classical. See [Spitzer’s combinatorial lemma](https://doi.org/10.1090/S0002-9947-1956-0079851-X), Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, chapters XI, XII and XVIII, the [key renewal theorem](https://encyclopediaofmath.org/wiki/Blackwell_renewal_theorem), [Iglehart (1972)](https://doi.org/10.1214/aoms/1177692642) on queue extremes, [Asmussen (1982)](https://doi.org/10.2307/1426737) on passage to a high level, and [Doney and Maller, §2](https://doi.org/10.1214/105051605000000016) for the Cramér estimate. I could not identify a joint “Siegel–Iglehart” result matching this question. The argument below derives the needed passage law and its normalization.

**[C]** Earlier project manuscripts already contain substantial parts of the analysis.

| Manuscript | Prior content or input used |
|---|---|
| *Heights of Shortcut Orbits, a Natural Boundary for Rational-Cycle Zetas, and Reduced-Denominator Pressure*, Theorems 113.1–3 | Atomic walk law, ladder formula, certified tail constant and peak law within fixed periodic basins |
| *Peak Heights beyond the Binary Horizon and Dynamics of the Parity Permutation*, §§1–3 | Tilt, optimal clock, capped entropy spectrum, binary cut and logarithmic record surpluses |
| *Excursion peaks of the shortcut Collatz map*, §§2, 6–7 | Mersenne lift, separation argument and finite moment parameters. Only the nested search specified in §6 below is used |
| *Almost-bounded Collatz orbits in natural density* (**D**), §§3–7 | Counting-measure comparison, floor exception estimate, invariant labels, rectangular moment with nested reserves |
| *Almost-bounded Collatz orbits on sparse sets and in translated intervals* (**S**), §§2–5 | Counted mergers, prime and polynomial sampling |
| *Gaussian clocks and Brownian paths for the Collatz map* (**G**), Theorems A, B, D, §§6–7 | Preterminal path and passage clock, sparse count comparison, long-clock bound (21) |

**[P]** The integer inputs D, S and G are the project’s mathematically reviewed results. Only their stated counting, path, clock and mixing estimates are needed. In particular the argument for the stopped law uses neither a positive density for any specified basin nor a theorem on the asymptotics of individual records. Sections 5 and 7 below give independent details for the binary cutoff. Section 8 separates the unrestricted question. The numerical certificate for a modified choice in D is supplied here.

## 2. The stopped law and late excursions

### [P] Definitions and theorem 1

Use $\log=\log_2$ except where $\ln$ is written. On evens, $T$ and $C$ halve. On odds they give $(3x+1)/2$ and $3x+1$, respectively. On odd inputs $U(x)=\operatorname{oddpart}(3x+1)$. Let $f(n)\to\infty$ and $\log f(n)=o(\log n)$ without a monotonicity assumption. Stop each clock on first reaching a value $\le f(n)$, including time zero and the landing. The results hold for a strict floor as well by changing the integer boundary. Denote the shortcut time by $\tau$, its maximum by $M_f$, and its **first** maximizing time by $J$. At a missed floor use the supremum, assigning $J=\infty$ for an unbounded path. Write $M$ for the unrestricted shortcut supremum. Raw and odd maxima carry subscripts $C,f$ and $U,f$.

Let $B_i$ be independent fair bits, $K_j=\sum_{i=1}^j B_i$, $S_j=\lambda K_j-j$, $S_0=0$, and put
$$
 a=\lambda-1,\qquad \mu=1-\lambda/2,\qquad
 W=2^{\max_{j\ge0}S_j},\qquad J_*=\arg\max_{j\ge0} S_j .
$$
For integers, $B_i$ denotes the parity of $T^{i-1}n$ when the sampling law is clear. The fair walk drifts down by $\mu>0$ per step. Distinct times cannot tie by unique factorization.

For uniform $1\le n\le X$, the pair $(M_f/n,J)$ converges to $(W,J_*)$, jointly with every fixed number of initial bits. In fact for **every** $t>1$,
$$
 \lim_{X\to\infty}\Pr_X(M_f/n\ge t)=\Pr(W\ge t).
 \tag{1}
$$
The convention at an atom is important. For this positive offset even the strict integer event $M_f/n>t$ has the right side of (1). At 1 the probability of equality tends to $p_0=\Pr(W=1)$.

### [P] Proof of tightness

Use octaves $[Y,2Y)$ and $L=\log Y$. The D and G results imply
$$
 \tau/L\longrightarrow1/\mu,\qquad
 \sup_{j\le (1-\delta)L/\mu}
 |\log T^jn-\log n+\mu j|=o_{\mathbb P}(L)
 \quad(0<\delta<1).
 \tag{2}
$$
For the clock use G, Theorem B at the minimum and maximum of $f$ on the octave. Both floors diverge and their logarithms are $o(L)$, so the two centers divided by $L$ tend to $1/\mu$. The $O(\sqrt L)$ scale and the vanishing floor errors suffice. This use of the LLN does not require $\log f=o(\sqrt L)$. Cumulative bounds apply on octaves by subtraction or domination. G, Theorem A gives the second assertion by tightness of the centered process divided by $\sqrt L$ on a slightly larger compact interval. The bounded difference between $\log n$ and $L$ causes no problem.

For each fixed $0<c<1$ and $\epsilon>0$,
$$
 \Pr_Y\{\exists j\in[cL,\tau]:T^jn\ge\epsilon n\}=o(1).
 \tag{3}
$$
Indeed, take $\delta$ small enough that $c<(1-\delta)/\mu$ and $\delta+2\delta/\mu<1$. Up to $j_0=\lfloor(1-\delta)L/\mu\rfloor$ the log height from time $cL$ is at most $(1-c\mu)L+o_{\mathbb P}(L)$. At $j_0$ it is $\delta L+o_{\mathbb P}(L)$. With probability tending to one, at most $2\delta L/\mu+O(1)$ steps remain. Each increases log height by at most one. This proves (3) through the **actual end** of the excursion, including the terminal stretch beyond the range of the Brownian theorem.

For $j\le cL$ the parity words of length $m=\lfloor cL\rfloor$ each occupy one class modulo $2^m$. Lifting by $2^m$ changes the output by the odd number $3^{K_m}$ and splits the next parity, proving the claim by induction. For any set of words the frequency equals its fair probability times $1+O(2^m/Y)$, with the empty case interpreted exactly. Composition gives
$$
 T^jn=2^{S_j}n+E_j,\qquad 0\le E_j\le (3/2)^j-1.
 \tag{4}
$$
Thus $\max E_j/n=o(1)$ here. With $r=\mathbb E2^{S_1/2}=(1+\sqrt3)/\sqrt8<1$, the probability of a visit to $[\epsilon n,\infty)$ during $m_0\le j\le cL$ is at most $(1+o(1))\sqrt{2/\epsilon}\,r^{m_0}/(1-r)$. Combining with (3) and then sending $m_0$ to infinity proves tightness of the peak time. In particular for **any** $\omega(X)\to\infty$ a first drop below $n/\omega(X)$ cannot occur by a fixed time, since $T^jn\ge 2^{-j}n$. A later return above $n$ before the floor therefore has probability $o(1)$.

At fixed time the floor is eventually absent. Equation (4) gives convergence for every fixed word and preserves the unique limiting maximizer for large $n$. At a tied threshold $t>1$ the positive correction is strict because at least one odd step occurred. This proves (1) and the joint assertions by truncation. A fixed number of octaves below $X$ suffices up to an arbitrarily small discarded fraction.

### [P] Raw and odd clocks

Let $D_0$ count the leading zeros of the fair sequence, with $\Pr(D_0=d)=2^{-d-1}$. Denote by $Z$ the supremum of the multiplier at **odd inputs** relative to the initial odd input after stripping. It is independent of $D_0$. At consecutive odd inputs the logarithmic increments are $\lambda-G$ for independent $G$ with $\Pr(G=j)=2^{-j}$, $j\ge1$.

Every noninitial shortcut record is the output of an odd step. With $V=(3/2)2^{-D_0}Z$, the limiting full shortcut and raw ratios are
$$
                   W=\max(1,V),\qquad W_C=\max(1,2V).
 \tag{5}
$$
For the integer maps the intermediate raw output is exactly twice the shortcut output. It cannot be the first downward crossing. If an even stretch crosses the floor, its remaining halvings down to an odd value add no peak. Thus the truncation proof also gives (5) for the raw law and gives $Z$ for the odd law on odd starts. Conditioning on an odd start is legitimate since it has probability tending to $1/2$. Given $D_0=0$, the shortcut law is both $(3/2)Z$ and $(3/2)W'$ with $W'$ a fresh fair supremum. Hence $Z\stackrel d=W$.

For $t>2$, $\Pr(W_C\ge t)=\Pr(W\ge t/2)$. Also $\Pr(W_C=1)=p_0/2$, by conditioning on the first bit, since $V$ given a first zero is distributed as $V'/2$. If even starts are stripped for $U$ but the original $n$ is retained as both denominator and candidate, the law is $W_{U,\mathrm{all}}=\max(1,2^{-D_0}Z)$. At $t>1$ its tail equals $\Pr(W\ge3t/2)$. Omitting $n$ as a candidate removes the clamp. Dividing by the stripped start instead gives $Z$ again. These identities distinguish all the tail constants.

### [P] Sparse starts

For prime inputs the limiting initial residue is Haar on odd binary integers by the prime number theorem in fixed progressions. Consequently the shortcut and raw laws are $(3/2)W$ and $3W$, and the odd law is $W$. For $x=P(n)$ with fixed nonconstant $P\in\mathbb Z[X]$ eventually positive, uniformly sampled by its argument, push binary Haar measure through $P$ and then through the parity map. Take the supremum along that bit sequence. This describes the exact limit, including all initial biases. Finitely many nonpositive arguments are omitted.

Here are the uniformity details. Work on argument octaves $[Y,2Y)$, $L=\log Y$, with $\log x=DL+O(1)$, $D=\deg P$ or $D=1$ for primes. Through $\lfloor L/2\rfloor$ bits the prime distribution is bounded by a constant times fair measure, by [Brun–Titchmarsh](https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem) and the prime number theorem. For polynomials discard $v_2(P'(n))\ge h$. Its limiting mass tends to zero with $h$, since a nonzero polynomial has finitely many binary-adic roots. On each remaining class modulo $2^h$, the valuation $e<h$ is fixed and
$$
 v_2(P(n)-P(n'))=v_2(n-n')+e
$$
for distinct arguments in that class by Taylor expansion. Thus at most $2^{h+e}$ lifts per output residue suffice as an upper bound, uniformly for large word lengths. Full periods plus one partial period give bounded domination depending on $h$. This justifies the geometric tail test for the initial segment, first at fixed $h$ and then as $h\to\infty$.

For later times use G §6.4–6.5, specifically its comparison for a **fixed finite list** of intermediate cumulative counts. At each fixed $j/L$ in $(0,D/\mu)$ it yields $K_j=j/2+o_{\mathbb P}(L)$ by comparison with integer inputs. A finite mesh and the unit increment bound give this uniformly up to $(D-\delta)L/\mu$. On that event $T^j x\ge 2^{S_j}x\ge2^{\delta L-o(L)}$ in this range, so accumulated log corrections are $o(1)$. For the upper clock use G, Theorem D at the smaller floor $\min(f(x),1+\log x)$, which has log $o(\sqrt{\log x})$. This gives $\tau\le (D+o_{\mathbb P}(1))L/\mu$, as needed in the terminal argument of (3). S supplies the sparse sampling and merger estimates underlying this use of G. A mere floor-hit estimate would leave the intervening peak uncontrolled.

**[R]** Neither sample is generically fair at the start. For $P(n)=2n$ the shortcut law is $\max(1,W/2)$ with tail constant $C/2$. Squares occupy only $0,1,4\bmod 8$. A polynomial permuting every binary residue ring does recover the fair law. No universal polynomial tail constant is asserted.

## 3. The walk, its atoms and the renewal constant

### [P] Factorization

Let $P$ denote fair bits. The cumulant equation is
$$
 m(s)=\frac{1+3^s}{2^{s+1}}=1.
$$
Strict convexity, $m'(0)<0$ and $m(0)=m(1)=1$ give the unique positive solution $1$. The likelihood $dQ/dP=2^{S_j}$ on the first $j$ bits defines a probability law. Under $Q$ the odds have probability $3/4$, independently, with log drift $v$ in bits. In multiplicative height this is the Doob transform by $h(x)=x$. It is harmonic for the multiplier chain. For a fair affine step the mean height is $x+1/4$, so the same identity would fail there.

Write $L_j=(\ln2)S_j$, $\sigma=\inf\{j\ge1:L_j>0\}$ and $H=L_\sigma$ under $Q$. Let
$$
 p_0=P(\sigma=\infty),\qquad q_0=Q(L_j>0\text{ for every }j\ge1).
$$
The strict ladder factorization gives
$$
 \begin{aligned}
 p_0&=\exp\left(-\sum_{j\ge1}P(S_j>0)/j\right),\\
 q_0&=\exp\left(-\sum_{j\ge1}Q(S_j<0)/j\right),\\
 E_Q\sigma&=1/q_0,\qquad E_Q H=v\ln2/q_0 .
 \end{aligned} \tag{6}
$$
For clarity, factor the formal series $(1-zF)^{-1}$ of the increment law $F$ in the convolution algebra of measures. Split each walk at its unique maximum. The prefix ends at a strict record, the suffix stays negative. Reversing that suffix gives a descending record. The two generating measures therefore equal the renewal series of the strict ascending and descending ladder laws. Taking formal logarithms separates positive and negative supports, since products preserve each strict half-line and there are no ties. From $-\log(1-zF)=\sum z^j F^{*j}/j$, taking masses on the positive side gives
$$
 1-E[z^\sigma;\sigma<\infty]=\exp\left(-\sum_{j\ge1}z^j\Pr(S_j>0)/j\right).
$$
Use $P$ and let $z\uparrow1$. Use $Q$ with signs reversed for $q_0$. For the ascending law under $Q$, divide by $1-z$ and take the limit to obtain $E_Q\sigma$. Both small tails in (6) are bounded by $r^j$ by Markov at the half tilt. Wald’s identity applies since the steps are bounded and the time is integrable. In particular $0<p_0<1/2$, with strict upper bound from words 1 and 011.

Let $A_{j,k}$ count length-$j$ words of weight $k$ with every nonempty partial sum positive, starting with $A_{0,0}=1$. Then
$$
 A_{j,k}=\mathbf1_{3^k>2^j}(A_{j-1,k}+A_{j-1,k-1}),\qquad
 P(J_*=j,W=3^k/2^j)=p_0\,2^{-j}A_{j,k}. \tag{7}
$$
Reverse the record prefix and require no later ascent. This includes the initial atom. Every $3^k/2^j>1$ with $0<k\le j$ occurs, since putting the ones first realizes a positive word. These values are dense by irrational rotation of $k\lambda$ modulo one. The law gives all its mass to this countable set and 1. Formula (7) is also an exact CDF algorithm. Omitting dates $j>N$ costs at most $r^{N+1}/(1-r)$.

### [P] Renewal at a high level

In natural logs put $h_+=\ln(3/2)$. Under $Q$, $0<H\le h_+$, and $E_Q e^{-H}=P(\sigma<\infty)=1-p_0$ by summing first-ascent cylinders. A two-point step law **is** contained in a translated lattice. The relevant arithmetic test is absence of a common $h\mathbb Z$ for the ladder heights. Words 1 and 011 give $h_+$ and $\ln(9/8)$ with irrational ratio, since any rational relation would give a nontrivial equality of powers of 2 and 3.

For the first strict passage of $x>0$ in natural logs, write $O_x$ for the excess. The strict ladder heights are iid increments of a renewal process under $Q$. For continuous $g$ on $[0,h_+]$, the renewal kernel at remaining distance $s\ge0$ is $E_Q[g(H-s)\mathbf1_{H>s}]$. It vanishes outside a compact interval and is Riemann integrable, by uniform approximation using finitely many atoms. The key renewal theorem for nonarithmetic positive increments of finite mean gives
$$
 E_Q g(O_x)\longrightarrow
       \frac{\int_0^{h_+}g(u)Q(H>u)\,du}{E_Q H}.
$$
In particular the limiting mean excess is $E_Q H^2/(2E_QH)$, finite and strictly positive. The level-crossing likelihood is exactly $e^{-x-O_x}$. Taking $g(u)=e^{-u}$ gives
$$
 \boxed{\quad C=C_{\rm CL}^{T}
   =\frac{1-E_Q e^{-H}}{E_Q H}
   =\frac{4p_0 q_0}{\ln(27/16)},\qquad
 P(W>t)\sim P(W\ge t)\sim C/t .\quad} \tag{8}
$$
The weak inequality follows by squeezing with strict passages of $(1-\epsilon)t$ and $t$. Equivalently a renewal at a specified distant point has probability tending to zero, by bounding it with the renewal mass of a short interval and then shrinking the interval. This also gives the same excess limit for weak passage. For every $t>1$ the bounded overshoot gives $2/(3t)\le P(W\ge t)\le1/t$. Equations (5) and (8) yield
$$
 C_{\rm CL}^{C}=2C,\qquad C_{\rm CL}^{U,\mathrm{odd}}=C,\qquad
 C_{\rm CL}^{U,\mathrm{all}}=2C/3 .
$$
Conditional on $W\ge t$, $W/t$ converges to the Pareto tail $1/y$ for $y\ge1$. This tail statement is compatible with the dense atoms.

## 4. Theorem 2. The path on both sides of its peak

### [P] Passage and location

In this section limits for the integer model take $X\to\infty$ **first**, followed by $t\to\infty$, conditional on $M_f/n\ge t$. Write $b=\log t$, $s_+^2=3\lambda^2/16$. Then
$$
 \begin{aligned}
 J/b&\xrightarrow{\mathbb P}1/v,&
 (J-b/v)/\sqrt b&\Longrightarrow N(0,s_+^2/v^3),\\
 K_J/J&\xrightarrow{\mathbb P}3/4,&
 \sqrt b(K_J/J-3/4)&\Longrightarrow N(0,3v/16).
 \end{aligned} \tag{9}
$$
The two Gaussian limits are perfectly negatively correlated. In (9) one can replace $b$ by $\log(M_f/n)$.

For the fair model set $H_b=\inf\{j:S_j\ge b\}$ and $R_b=S_{H_b}-b$. For any bounded statistic $F$ measurable at passage,
$$
 2^b E_P[F;H_b<\infty]=E_Q[F\,2^{-R_b}]. \tag{10}
$$
Thus conditioning is an **overshoot-weighted** tilt. A bounded weight alone proves transfer of probability-one limits, but does not justify transfer of a CLT.

Under $Q$, $H_b/b\to1/v$ by the strong law. At $m=\lfloor b/v+x\sqrt b\rfloor$, the difference $\max_{i\le m}S_i-S_m$ has the distribution of the maximum up to $m$ for the negated increments by reversal, hence is tight. The ordinary CLT at $m$ now gives
$$
 Q(H_b\le m)\longrightarrow \Phi(xv^{3/2}/s_+).
$$
To transfer it, stop first at $b-b^{1/4}$. The remaining distance lies in $[b^{1/4}-a,b^{1/4}]$. The mean remaining time under $Q$ is $O(b^{1/4}+1)$, by summing an exponential lower-deviation bound for times exceeding twice the distance divided by $v$. The remaining time divided by $\sqrt b$ vanishes. The conditional mean of the final weight in (10) tends uniformly to $C$ by the renewal limit throughout that distance interval. Apply this to bounded Lipschitz tests of the earlier centered time, then use the negligible difference of times. This proves the tilted normal limit under the original conditional law. The same proof factors bounded continuous excess tests from that normal limit.

Under $P$ after first crossing, the remaining bits are fresh even conditional on crossing. The ultimate peak is at $H_b+J_*'$ with height in bits $b+R_b+\log W'$, where the primed pair is independent and has the unconditioned walk law. Consequently the extra time and height are tight. From $K_J=(J+b+O_{\mathbb P}(1))/\lambda$ in the model,
$$
 \sqrt b(K_J/J-3/4)=-\frac{v^2}{\lambda}\frac{J-b/v}{\sqrt b}+o_{\mathbb P}(1).
$$
The ascent also satisfies
$$
 \max_{i\le J}|S_i-vi|/b\to0,\qquad
 \max_{i\le J}|K_i-3i/4|/b\to0
$$
in conditional probability, by the tilted strong law on the stopped initial part and tightness of the remainder. For a fixed initial word $w$ of length $j$, the limiting high-passage conditional probability is $2^{-j}2^{S_j(w)}$ by (8) at the shifted level. This is exactly its $Q$-probability. All these statements pass to integers by (1), truncation of $J$ at fixed $t$, and (4).

### [P] Descent

At the **ultimate maximum** the future walk has the law of fair increments conditioned to stay strictly negative at every positive time. This follows by factoring each event specifying a record prefix and requiring no higher future, an event of probability $p_0$ for the suffix. The first step must be even. A long block nevertheless has odd fraction tending to $1/2$ by the ordinary strong law on that positive-probability event. This also gives the local post-peak law after transfer, for fixed windows followed by a growing-window limit.

For the entire remaining integer lifetime, at each fixed $t$ the conditioning event has positive limiting probability. Hence (2) and the terminal argument give $\tau/\log n\to1/\mu$ and $J=o_{\mathbb P}(\log n)$. At each prelanding odd input the log correction is at most $\log(1+1/(3f(n)))=o(1)$. Since the last height lies in $(f(n)/2,f(n)]$, telescoping over the descent gives
$$
 \frac{K_\tau-K_J}{\tau-J}\to\frac12,\qquad
 \frac{\log T^\tau n-\log M_f}{\tau-J}\to-\mu
$$
in probability. More strongly the maximum over $0\le i\le\tau-J$ of
$|\log T^{J+i}n-\log M_f+\mu i|/\log n$ tends to zero. Use (2) before $j_0$, bounded steps afterwards, and then let $\delta\downarrow0$. This remains true in the iterated limit.

**[R]** Neither the next bit at the peak nor a fixed window there is an unconditioned fair sample. No assertion about the whole descent conditional on a polynomially rare *full-lifetime* event follows merely by reversing the limits.

## 5. Theorem 3. Moving levels on the binary clock

### [P] Exact first-order counts

For $0<\gamma\le1$ write $m_n=\lfloor\gamma\log n\rfloor$ and $N_\gamma(X,\beta)$ for the number of $n\le X$ with $\max_{j\le m_n}T^jn\ge n^{1+\beta}$. The same conclusions hold for the common deadline $\lfloor\gamma\log X\rfloor$ **in the first two lines** below. Put $H_2(p)=-p\log p-(1-p)\log(1-p)$ with zero endpoints. Then
$$
 \begin{array}{ll}
 N_\gamma(X,\beta)\sim C X^{1-\beta}/(1-\beta) & 0<\beta<\gamma v,\\
 N_\gamma(X,\beta)\sim C X^{1-\beta}/[2(1-\beta)] & \beta=\gamma v,\\
 N_\gamma(X,\beta)\asymp X^{1-I_\gamma(\beta)}/\sqrt{\log X}
   &\gamma v<\beta<\gamma a,\\
 I_\gamma(\beta)=\gamma[1-H_2((1+\beta/\gamma)/\lambda)].&
 \end{array} \tag{11}
$$
The first two asymptotics also hold when the clock is cut short at $\tau$. For the unrestricted or floor-stopped peak, in particular,
$$
 \liminf_{X\to\infty} X^{\beta-1}
   \#\{n\le X:M_f(n)\ge n^{1+\beta}\}
       \ \ge\ \frac{C}{1-\beta}\quad(0<\beta<v).
 \tag{12}
$$
The same holds with $M$ and with a factor $1/2$ on the right at the boundary $\beta=v$.

**[P] Proof.** The entropy calculation is exact,
$$
 1-H_2(p)-(\lambda p-1)=D_2(p\Vert3/4)\ge0,\qquad 1-H_2(3/4)=v.
$$
At a single optimal date a rounded-up admissible weight gives order $2^{-b}/\sqrt b$ for gain $2^b$, by Stirling. The ratio of successive masses tends to $1/3$ at that weight. The extra factor $\sqrt b$ comes from **disjoint first crossings**. In fact (9)–(10) give the crossover formula for the fair maximum $W_m$ through time $m$,
$$
 2^b P(W_m\ge2^b)\ \longrightarrow\
 C\,\Phi(zv^{3/2}/s_+),\qquad
 \frac{m-b/v}{\sqrt b}\longrightarrow z\in[-\infty,\infty].
 \tag{13}
$$
Use the first-passage version of (9) here. In particular every nondegenerate fixed interval of standardized first-passage times gives the corresponding positive normal mass times $C$.

Fix $0<u<w\le1$ and count on $(uX,wX]$, $L=\log X$. Both deadlines lie within $O(1)$ of $\gamma L$. Equation (4) changes the ratio by $O_{u}(X^{a\gamma-1})=o(1)$ throughout. For a constant gain $t_X=dX^\beta$, $d>0$ fixed, this means a shift of $o(1)$ in its log. Through
$m_-=\lfloor\gamma L-L^{1/4}\rfloor$
the count agrees with the fair probability to multiplicative $1+o(1)$, including at $\gamma=1$. The same lower estimate holds before $\tau$. The deterministic bound $n2^{-m_-}$ can be smaller than the floor, so a path estimate is needed. Under $Q$ the minimum of the drifted walk over all time is finite almost surely. By (10) paths crossing after having lost $L/2$ bits cost $o(2^{-b})$ under $P$. All other crossing paths stay above $uX^{1/2}$ until crossing by (4). These paths supply the lower estimate.

Through $m_+=\lceil\gamma L\rceil+1$ each word has at most a constant times its fair mass on this macroscopic interval. Apply this only to first crossings of the slightly **lowered** gain in $(m_-,m_+]$. Both endpoints have the same limit in (13), so this error is $o(X^{-\beta})$. This step avoids a relative equidistribution claim at a complete binary horizon on a partial interval. Squeeze $n^\beta$ between $(uX)^\beta$ and $(wX)^\beta$, and sum over a partition. The integral is $\int_0^1 x^{-\beta}dx=1/(1-\beta)$ once small starts are controlled.

For the individual deadline the octave $[Y,2Y)$ costs $O(Y^{1-\beta})$ by word domination, (4) and the martingale bound. For the common deadline, any excess over $\lfloor\log Y\rfloor$ gives at most a factor $O((X/Y)^a)$ on shifted height, since $T(x)+1\le(3/2)(x+1)$. The same bound on the initial octave thus gives
$$
          O\big(Y^{1-\beta}(X/Y)^a\big) \tag{14}
$$
starts, using the trivial bound if the required early ratio is bounded. This sums with a vanishing relative contribution near zero for $\beta<1-a$, covering the first two lines and giving the common-clock $O(X^{1-\beta})$ in that larger range.

For the third line, a feasible time $j$ in an octave with $l=\lfloor\log Y\rfloor$ requires $K_j\ge(j+\beta l-O(1))/\lambda$. The endpoint $j=\gamma l+O(1)$ costs $2^{-lI_\gamma(\beta)}/\sqrt l$ by Stirling and the decreasing geometric tail. At earlier times let $p=(1+\beta l/j)/\lambda$. The derivative of $j(1-H_2(p))$ with respect to $j$ is strictly negative when $p>3/4$, by strict convexity and tangency at $3/4$. On the final small fixed fraction of times it is bounded above by a negative constant and the weight ratios are in a compact subset of $(3/4,1)$. Thus the sum there is geometric times the endpoint bound. Earlier feasible times pay an additional fixed exponential factor by the entropy bound, using $\beta l-O(1)$ as the level throughout. For the lower estimate take a complete dyadic octave just below $X$, use $\lfloor\gamma l\rfloor$ bits and raise the threshold to $2^{\beta(l+1)}$. Every word has its full count. This proves the third line after geometric summation. The lower bound can again be stopped at the floor, since a drop to $2^{o(l)}$ would require nearly $l$ halvings and leave too little time for a polynomial ascent.

For each $0<\gamma\le1$ the two rate branches meet with slope one at $\gamma v$. Above that point $I_\gamma$ is strictly convex and strictly exceeds $\beta$. For $\beta>\gamma a$ only finitely many starts qualify at the individual deadline by the shifted-height bound. At the endpoint the $O(X^{1-\beta})$ count still holds by word domination and summation for $\beta<1$. At $\gamma=1$, $n\ge2$, even equality at $\beta=a$ is impossible by the sharp binary ceiling in *Peak Heights beyond the Binary Horizon*, §2. Indeed any even step loses a factor at most $4/9$ on shifted height, while an all-odd run of length $\lfloor\log n\rfloor=l$ requires $n=2^{l+1}-1$ and $(n/2^l)^a>1+1/n$ for $l\ge2$. The lone case $n=3$ gives $5<3^\lambda$. Shorter all-odd runs satisfy the same strict ceiling directly.

**[R]** The literal bound $O(X^{-\beta})$ for **every** $\beta>0$ on $[1,X]$ is false. Start 1 always counts, and even after omitting it, 27 reaches 4616, exceeding $27^{2.1}$. A single fixed hit refutes that bound when $\beta>1$. On an octave with its own binary horizon, the bound holds for every $\beta>0$, including eventual emptiness past the growth ceiling. Section 7 gives the common-clock estimate throughout the proposed physical range, treating small starts separately.

## 6. Quantitative late returns and the floor error

### [P] A bound uniform in the threshold

Let $d<0.07223453$ be positive. On $[Y,2Y)$ let $B$ be a common floor with $1\le B\le Y^{\delta_0}$ for some sufficiently small fixed $\delta_0>0$. For each fixed $0<c<1$ and $\epsilon>0$ there is a $\kappa>0$ such that
$$
 \Pr_Y\{\exists j\in[cL,\tau_B]:T^jn\ge\epsilon n\}
       \ll Y^{-\kappa}+ B^{-d},\qquad L=\log Y.                 \tag{15}
$$
A missed floor is included in the possible error. In particular, for arbitrary $t\ge1$ and arbitrary input-dependent floor,
$$
 \Pr_Y(M_f/n\ge t)
 \ll t^{-1}+Y^{-\kappa}+B^{-d}+\Pr_Y(f(n)<B).                    \tag{16}
$$
The first term uses only (4) and word counting until $cL$. For the requested subpower $f$, set $b_X=\inf_{\sqrt X\le n\le X} f(n)$. For every fixed $\beta>0$ this gives
$$
 \boxed{\Pr_X(M_f\ge n^{1+\beta})\ll b_X^{-d}=o(1).}             \tag{17}
$$
Indeed cover the upper range by octaves, allowing a partial final octave by counting the full one at floor $b_X$. The discarded fraction is $O(X^{-1/2})$ and all polynomial errors are absorbed since $b_X=X^{o(1)}$. For irregular floors the infimum over $B$ in (16), separately per octave, can be sharper. The explicit choices $d=.07219$ and $d=.07223$ are both admissible. The latter uses the finite calculation below. The estimate is ineffective.

### [P] Proof of (15)

We need a polynomially small error in the second assertion of (2) at **fixed linear tolerance**, and a floor-dependent upper clock. Here is an elementary proof of the former. For $s_0<1/\mu$ and $\epsilon_0>0$ consider times through $s_0 L$. Choose $0<\theta<(1-\mu s_0)/3$. At each new stage let $m$ be the binary rank of the current state $y$. While $m\ge\theta L$ test its next $m$ bits for
$$
        |S_i+\mu i|\le \zeta m \quad (0\le i\le m).
$$
The failing fraction in the whole rank is $O(e^{-c_\zeta m})$ by the exact binary bijection and the maximal exponential inequality. On success restart at the **first** minimum of this block, at time at least $(1-2\zeta/\mu)m$, for $\zeta<\mu/4$. Its slope is a new global minimum. If the desired time lies before this restart, finish inside the tested block.

At a restart after $j$ steps, (4) improves to $0\le E_j\le j/2$, because every added half has suffix multiplier at most one. For fixed $j,K_j$ and $y\ge 2^{\theta L}$, $2^{S_j}\gg y/Y$, so at most $O(LY/y)$ original inputs can give this state. Here $y=O(Y)$ at a record. There are $O(L^2)$ clock pairs, giving a polynomially small probability for **any first failed high test**. Up to the last test the sum of tested lengths is $O_{s_0}(L)$ by the restart-time bound. Thus the total absolute slope error is at most $O_{s_0}(\zeta L)$. Choose $\zeta$ so this is below both $\epsilon_0 L/2$ and $\theta L/2$. The slope lower bound on actual height then prevents a premature exit below $\theta L$ and gives exponentially small relative log corrections throughout. This proves the asserted polynomial control, with no independence assumption on successive restarts.

For every $c'>1/\mu$ the upper clock needed is
$$
                    \Pr_Y(\tau_B>c'L)\ll B^{-d}.                \tag{18}
$$
This is G §7.2 (21) at the original exponent. We specify the dependence on the local descent bound to justify the improved choice. Suppose that rank $m$ has at most $O(2^{(1-D_*)m})$ starts with no slope drop below $-\eta m$ through $\lceil K m\rceil$ for fixed $\eta,K>0$ and $D_*>d$. D §§3–4 gives the same estimate as (18) for a sufficiently large constant clock per bit, for any exponent strictly below $D_*$. In its record count, the cost before the floor is $O(L^3B^{-D_*})$ when $B$ exceeds a large multiple of $L$. For larger $L$ relative to $B$, the clock-marked comparison removes the power of $L$.

For precision, choose $\xi>0$ with $\xi<1/2$ and $d+3\xi<D_*$. When $L\le B^\xi$, use first the one-period slope test for a loss $\alpha m$, $1/c'<\alpha<\mu$, down to rank $wL$. It costs at most $L/\alpha+O(\log L)$ steps by summing the rank drops. Failures there cost $O(L^3 2^{-wL[1-H_2((1-\alpha)/\lambda)]})$. Below $wL$ use the long test costing at most $O(KwL/\eta)+O(\log L)$. Choose $w$ small enough for clock slack and then $\delta_0$ small enough to absorb the high-rank error. The remaining failure cost is $O(L^3 B^{-D_*})$.

When $L>B^\xi$, for odd starts use the marked comparison of D §3.3, G §4, down to log scale $w'L$, where $w'>0$ is small. At current scale $s\ge w'L$ replace one gap by an independent geometric gap $G$ of mean 2, decrement the **remaining** shortcut budget by $G$ and update the scale by $\lambda-G$. The comparison costs $O_A(s^{-A})$ per replacement for every fixed $A$. This uses the joint clock and endpoint estimate, with $\lfloor s/100\rfloor$ gaps in its comparison window. For $\delta_0<w'/4$ that window stays above $B$ on the retained clocks. Use at most $\lceil((1-w')/(2-\lambda)+\zeta')L\rceil$ replacements. Except with exponentially small probability their sum is at most $(2+\zeta'')$ times that number and the scale has crossed $w'L$ by then, by the geometric generating function and small fixed $\zeta',\zeta''>0$. Very large single gaps have exponentially small total mass. The available budget exceeds the comparison window wherever a replacement is used by choosing $w'$ first with enough slack for the large-clock estimate at entry, then $\zeta',\zeta''$ small. More explicitly, one can restrict partial gap sums to within $\epsilon' L$ of twice their index throughout. At index $i$ the scale is $L-(2-\lambda)i+O(\epsilon'L)$ and the remaining clock is $c'L-2i+O(\epsilon'L)$. The latter exceeds the former by at least $(c'-1/\mu)L-O((\epsilon'+\zeta')L)$ through entry. Apply the large-clock estimate at entry. Summed comparison errors $O_A(L^{1-A})$ are absorbed for $(A-1)\xi>d$. Remove initial even valuations above a sufficiently small fixed multiple of $L$ at exponential cost and apply the odd estimate with slack to the others. This proves (18). Taking $s_0=(1-\delta)/\mu$ and $c'=(1+\delta)/\mu$ in the proof of (3), with small fixed tolerances, proves (15).

### [P] The local input and its numerical margin

We use D §§6–7, specifically its rectangular-moment inequality (20) with $k=3$, $j=4$. To make clear which search it covers, first fix $\sigma>0$ small, then $M$ large with $\lambda l<\sigma/4$, $l=(1+\sigma)/M$, then $0<\eta\ll\sigma/M^2,l$. Let
$$
 R=\lceil 2/\eta\rceil+3,\qquad H_{M+1}=2,\qquad
 H_i=2+(R+1)H_{i+1}.
$$
The initial hypothesis is no slope drop below $-\eta m$ for $H_1m$ steps. At the start of data piece $i$ the following $H_i m$ steps are protected to within $\eta m$ below the starting slope in bits. After $\lfloor lm\rfloor$ data steps, test for a fall greater than $\eta m$ in the next $H_{i+1}m$ steps. On failure move to a minimum of that test and repeat. The first $R$ tests fit inside the reserve. The total possible fall since the data end is at most $(al+\eta)m$, excluding $R$ failures. The accepted start has the next reserve, is a minimum since the data end and is at most $\eta m$ below the prior data **start**. This is the nested invariant. The final guard of length $[\tfrac34(1+z)+2\sigma]m$ fits in its reserve, where $z$ is its starting slope in units of $m$ and $-\eta\le z\le a(1+\sigma)$. All clocks and weights can be frozen at polynomial cost for fixed parameters.

For $u=1/\lambda$, $h=H_2(u)$, $q=62758/100000$, let $\nu$ be the distribution modulo $2^{11}$ of the input residue of an 11-bit word with independent odd probability $q$. Reflection does not affect
$$
 e=\sum_{r,s}\left(\sum_x\nu(x)\nu(x+r)\nu(x+s)\right)^4 .
$$
The cited inequality bounds the log count divided by $m$ by
$$
 F+(h/2-u\log(q/(1-q)))z+O(\sigma)+O_M(\eta)+o(1),
 \qquad F=h/2-u\log q-(1-u)\log(1-q)+\log(e)/132.
$$
The choice of $q$ changes only the independent word weights in D §6.3. The proof counts actual tuples by first freezing the observations, then bounding collisions of difference labels by Hölder on independent chunks. It does not sample actual post-horizon bits independently.

**[C]** With $A=2^{17}/q^{11}$ let $b_x=\lceil A\nu(x)\rceil$, $P_3=\sum b_x^3$ and $S_{rs}=\sum_x b_x b_{x+r}b_{x+s}$. Round $d_{rs}=\lceil2^{32}S_{rs}/P_3\rceil$, $t_0=2^{38}$, $t_i=\lceil t_{i-1}d_{rs}/2^{32}\rceil$. Then $e\le(P_3/A^3)^4 2^{-38}\sum t_4$. The replay obtains $P_3=18160927381926934$, $\sum t_4=580187238535711$, $F\le0.927765469527841$, and $u\log(q/(1-q))-h/2>0.000029$. It sums the ordered shift pairs by rotating their three sites so the largest gap is last, weighting ties and repeated sites, and checks the number of pairs and $\sum S_{rs}=(\sum b_x)^3$.

**[P]** The coefficient of $z$ is negative, so its worst contribution is $O(\eta)$. In the indicated order take the errors below the strict slack to $0.92776547$. This gives $D_*=0.07223453$, with finite initial ranks absorbed into the implied constant. No uniform short reserve after an arbitrary move is assumed.

**[R]** A polynomial ceiling for the height of an entire escaping trajectory and the probability that a random start reaches one large height are different predicates. Excluding the former gives no upper bound on the latter. The full estimate (17) may be much larger than $X^{-\beta}$. An asymptotic equivalent for the full count would require a late-event error $o(X^{-\beta})$ in the subcritical range.

## 7. A common deadline for small inputs

### [P] The claim

For $0<\gamma\le1$ and $0<\beta\le0.60$, the proportion on $[1,X]$ crossing $n^{1+\beta}$ by $\lfloor\gamma\log X\rfloor$ is $O_\beta(X^{-\beta})$. For $\gamma=1$ it is $o(X^{-\beta})$ above $v$ in this range. The sharp convex exponent of (11) refers to the **individual** binary horizon or a comparable-input octave. A common cutoff can extend well beyond a smaller start’s own bit length.

Equation (14) covers $\beta\le.41$. For $\gamma=1$ and $v<\beta\le.41$, discard small octaves by that bound and apply the strict entropy gap on each fixed macroscopic interval. For larger $\beta$ we give the additional argument. By monotonicity take $\gamma=1$. For each possible first crossing at date $m$, sort the starts by binary rank $l$. When $m\le l$, (11) or the same one-period entropy bound suffices. We show a uniform strict exponential saving over $2^{(1-\beta)m}$ for $l<m$, $.41\le\beta\le.60$.

### [P] Profile and a separation estimate

Pass to a sequence of classes attaining the upper rate, with $m\to\infty$, $l/m\to s\in[0,1]$ and $\beta$ convergent, using the same letter for its limit. Freeze the counts at cuts every $\lceil\sqrt m\rceil$ steps, retaining the largest class at cost $2^{o(m)}$. Linearly interpolated slope paths $S_{\lfloor um\rfloor}/m$ then converge along a subsequence to a common Lipschitz function $b(u)$, $0\le u\le1$. Any fixed finite list of additional cuts can be frozen exactly at polynomial cost. First-passage paths have distinct states up to the crossing, as a repetition would prevent a new high. Thus the cumulative log correction is $O(\sum_{j\le m}1/j)=o(m)$ by distinctness, and overshoot is bounded. Therefore
$$
 b(0)=0,\qquad b(1)=\beta s,\qquad p(u)=(a-b'(u))/\lambda\in[0,1]\quad\text{a.e.}
$$
Here $p$ is the local **zero** fraction. Write
$$
 d=1-s,\quad x=\int_0^s p,\quad y=\int_s^1p,\quad x+y=(a-\beta s)/\lambda,
 \quad A=\int_0^s H_2(p),\quad B=\int_s^1 H_2(p),\quad V=\int_0^s(-b')_+ .
$$
Let $\rho$ be the upper log count divided by $m$ along this sequence. Observing the first $l$ bits identifies a start in its rank, so $\rho\le A\le s$. In general observing a fixed finite union of intervals costs at most the integral of $H_2(p)$ over that union. Refine a fixed mesh, count each weight by the binomial bound and then pass to the limit by convergence of interval averages in $L^1$ and continuity of entropy.

We use the separation idea of *Excursion peaks of the shortcut Collatz map*, §6. Keep the initial and final pieces and omit finitely many internal gaps $G$ in $[0,s]$. If the initial observed length exceeds $V$ and
$$
           \sum_G (|G|+ b(\operatorname{end}G)-\min_G b)<d,       \tag{19}
$$
the observed words identify a row for all large $m$. The initial length restriction removes a possible multiplicity from earlier drops.

To prove this, suppose two distinct starts agree on the observed pieces. At their starts $u_i$ with lengths $l_i$ in normalized units, the integer state differences $W_i$ are divisible by $2^{ml_i}$, using actual rounded times and lengths. Let $k_i$ be the shared cumulative count there and $D_i=2^{mu_i}3^{-k_i}W_i$. These normalized differences do not change on observed pieces. On a gap their change has size at most $2^{m(-\min_G b+o(1))}$ by the normalized affine sum, since an odd update contributes $2^{-S_j}/3$ before subtraction. The initial difference is a nonzero multiple of a power of two of exponent strictly greater than $Vm$ by a linear margin. Since $\min_G b\ge -V$, every $D_i$ remains nonzero and $|D_1|\le2^{m(s+o(1))}$.

Set $Y_i=3^{k_{\rm last}}D_i$, integers of size $2^{O(m)}$. Choose a rational subspace of minimal dimension $r$ containing infinitely many such vectors. On it greedily choose the earliest independent coordinates $i_1<\cdots<i_r$ at 3, and the latest independent coordinates $j_1<\cdots<j_r$ at 2. The spans from $i_h$ to $j_h$ cover all pieces. Indeed each prefix and suffix meeting at a coordinate have ranks summing to at least $r+1$ since the shared coordinate is nonzero on the subspace. This gives $i_h\le j_h$ and the asserted coverage. At infinity use $Y_1$ and $Y_{i_h}-Y_{i_h-1}$ for $h>1$, independent by triangularity. These are fixed rational forms after projecting to the earliest coordinate basis.

Taking the log of the product of the indicated absolute values and dividing by $m$ gives at most
$$
 s-\sum_h(u_{j_h}+l_{j_h}-u_{i_h})
   +\sum_{h>1}\big(b(u_{i_h})-\min_{G_{i_h-1}} b\big)+o(1).
$$
Indeed the 3-adic factors cancel the common power at infinity leaving $\lambda k_{i_h}/m=u_{i_h}+b(u_{i_h})+o(1)$, while the binary divisibilities supply $-u_{j_h}-l_{j_h}$. The first sum covers all observed lengths. The second is bounded by the sum of the nonnegative gap rises. Thus (19) makes the product exponentially small. The [rational $S$-adic Subspace Theorem, Bilu, Theorem 2.3](https://smf.emath.fr/sites/default/files/2024-10/AST317__sample.pdf#page=5) with places $\infty,2,3$ puts these points in finitely many proper subspaces, contradicting minimality. The projected coordinates are integers, of at most exponential norm, so exponential smallness suffices for the required negative power. Bounded repeated vectors force a zero form and a proper kernel. In dimension one use the product formula directly. This proves the separation assertion.

### [P] Removing a fraction of the prefix

If $V=s$ then $A=0$. Otherwise retain the first $V+\epsilon$ units and omit a proportion $R'$ of the rest of the prefix, taking middle subintervals of a fine equal mesh. Gap cost is at most the integral of $1+(b')_+$ on the omitted pieces. As the mesh shrinks this tends to $R'$ times the integral over the relevant region, by approximation by step functions. The same holds for omitted entropy. The total prefix cost is
$$
       \int_0^s(1+(b')_+)=\lambda(s-x)+V .
$$
The retained initial interval costs at least $V+\epsilon$ and has entropy at most $V+\epsilon$. Thus (19) holds for fine fixed meshes when $R'<R=\min(1,d/[\lambda(s-x)])$. Let $\epsilon\downarrow0$ and $R'\uparrow R$. Together with the original observation this gives
$$
 \rho\le A,\qquad
 \rho\le (1-R)A+RV+B .                                          \tag{20}
$$
If $d=0$ only the first bound is needed. When $s=x$ the prefix has zero entropy. All limiting choices here follow the subsequence selection, with a fixed finite mesh before applying separation.

### [P] Finite verification of the entropy margin

For $p_0'\in(0,1/2]$ define $a_0=-\log(1-p_0')$, $u_0=\log((1-p_0')/p_0')$. For any $\theta\ge0$ satisfying
$$
 (1-p_0')(2/3)^\theta+p_0'2^\theta\le1
$$
the entropy inequality gives
$$
 H_2(p)+\theta(\lambda p-a)_+\le a_0+u_0p .
$$
For the positive branch use nonnegativity of relative entropy against the two tilted weights normalized by their sum. For the other branch use the original weights. Therefore $A+\theta V\le a_0s+u_0x$ and $B\le a_1d+u_1y$ for any second tangent. With $0<R_0\le R$ and $0\le r\le\min(R_0,\theta/(1+\theta))$, (20) implies
$$
 \rho\le (1-r)(a_0 s+u_0 x)+(r/R_0)(a_1 d+u_1 y).              \tag{21}
$$
Indeed for $A\ge V$ the right side of the second bound in (20) can only increase on lowering $R$ to $R_0$. For $A<V$ that relaxed bound follows from $\rho\le A$. Mix the relaxed bound with $\rho\le A$ in proportions $r/R_0$ and $1-r/R_0$, then absorb $rV$.

**[C]** The exact certificate in `boxes.py` covers $(\beta,d,x)\in[.41,.60]\times[0,.60]\times[0,.369071]$. Larger $d$ is trivial by $\rho\le s$, and $x\le a/\lambda$. It visits 1,895 boxes including parent nodes. The tangent points are $j/100$, $1\le j\le50$, with admissible $\theta$ in twentieths checked by raising rational root bounds to the twentieth power. On each box use upper endpoints for $s,x,d$, and for $y$ use
$$
 (0.584963-\beta_{\min}(1-d_{\max}))/1.584962-x_{\min}
$$
rounded up, rejecting infeasible boxes. Round $R_0$ down using $\lambda\le1.584963$, $s_{\max}$ and $x_{\min}$. Coefficients round up, $r$ rounds down. The test proves $\rho<1-\beta_{\max}$ using $s$, the prefix tangent, or (21). It bisects a longest side on failure. Every leaf passes. The finite cover and compactness argument give strict uniform slack, rather than a non-strict exponent susceptible to a polynomial prefactor.

**[P]** Summing the resulting bound over ranks and first crossing clocks through $\log X$ proves the common-deadline claim. The argument uses the rational Subspace Theorem for comparisons of differences, with no random-lift assertion beyond one period.

**[H]** I leave the best possible common-clock exponent on the full interval above the transition open. The upper estimate for $.60<\beta\le1$ on that convention is also unresolved here.

## 8. Removing the floor

### [P] The unrestricted law on the extended half-line

Let $\mathcal E$ be the set of starts with unbounded forward orbit. D §5.1 gives existence of its natural density $\Delta$, since its indicator on odd inputs is invariant under $U$ and stripping initial twos preserves it. For the unrestricted shortcut maximum the precise comparison is
$$
 \mathcal L_X(M/n)\Longrightarrow
                  (1-\Delta)\mathcal L(W)+\Delta\,\delta_\infty .
 \tag{22}
$$
The analogous mixture holds for raw starts and for the odd clock on odd starts. The mixing weight is the same. For $t>1$ the shortcut weak-threshold limit is $\Delta+(1-\Delta)P(W\ge t)$. For each $\beta>0$ the unrestricted fraction attaining $n^{1+\beta}$ tends to $\Delta$.

First, membership in $\mathcal E$ is asymptotically independent of any fixed prefix. S §2, (4), applied to $x,x+1$, bounds the probability of failure to merge by $O(1/\sqrt j)$ in a complete $j$-bit period. The equality with the same odd count persists under a lift by $2^j$. Take $X\to\infty$ at fixed $j$, then $j\to\infty$. The symmetric difference of the indicator and its unit translate has density zero. Consequently all residue classes modulo any fixed power of two have equal limiting shares of $\mathcal E$, by telescoping finitely many translates and using the existing density. The finite-prefix transfer to the stopped peak therefore factors with this label.

Second, fix $B$. For bounded paths hitting $[1,B]$, the future maximum after that hit is bounded by the largest finite supremum among the finitely many bounded states there. For large $n$ with $f(n)\ge B$ this observation alone does not control the intervening portion from $f(n)$ down to $B$. Instead apply (15) **at the fixed floor $B$**. Its late error has upper limit $O(B^{-d})$, and the same bound covers missing $B$ by D. Before the late window use the geometric bound from §2. Take the sample limit, then enlarge the finite prefix and send $B\to\infty$. This proves (22). Apply (16) at $B$ with $t=Y^\beta$ and the same finite future bound for the polynomial assertion. Conditioning on odd starts costs at most a factor two for vanishing errors.

### [P] Why the mass at infinity matters

For completeness we give the positivity argument needed **only for this comparison**, using the natural-conductor estimate D §3 and the reverse construction in D §5.4. It avoids an assumption on the density of any specified basin. Each fixed odd $y$ prime to 3 has positive lower logarithmic mass of odd predecessors whose first odd landing at or below $y$ is $y$. D §5.1 therefore makes this a positive natural density.

Take independent gaps $\Pr(G=e)=2^{-e}$ and write
$$
 A_n=\sum_{i=1}^n G_i,\quad Q_n=3^n2^{-A_n},\quad
 Y_n=\sum_{i=1}^n3^{i-1}2^{-A_i},\qquad
 \rho_n(z)=3^n\Pr(Y_n\equiv z\bmod 3^n).
$$
Set $\rho_0=1$. For inverse words from an odd root $M$ the endpoint is $(M-Y_n)/Q_n$. It is integral exactly when $M\equiv Y_n\bmod3^n$, which implies integrality of all preceding reverse states by reduction. Each reverse step is $(2^e x-1)/3$. D §3.2, (3), gives
$\|\rho_{n+1}-\rho_n\|_1\ll_A n^{-A}$
on uniform residues with the shorter density lifted. Indeed at fixed $A_n$ the additional term in $Y_{n+1}$ is an independent translation by a multiple of $3^n$. It preserves the lift average, and summing the marked deviations gives this inequality.

Use successive block lengths $b_i=b_0 2^{\lfloor i/100\rfloor}$, $s_i=\sum_{j<i}b_j$, with $b_0$ a sufficiently large fixed integer. Keep blocks whose total gap lies in $[1.8 b_i,3 b_i]$. The total discarded probability is below $.01$ by the geometric exponential bound. For every retained history $Q$ and $Y$ are bounded above throughout by a constant $C_0$ depending on $b_0$, also allowing one last block of length at most $3b_i$. In fact completed blocks give $Q_{s_i}\le2^{-s_i/5}$, an intermediate local multiplier is at most $2^{3b_i}$ and the local offset is at most $3^{3b_i}$. The resulting series converges since $s_i\ge100(b_i-b_0)$.

At depth $s_i$, sum $Q_{s_i}\rho_{b_i}(x)$ over integral retained histories ending at $x$. As a function of $M\bmod3^{s_i+b_i}$ its mean is the retained probability, because the congruence fixes $s_i$ digits and the remaining lifts give uniform endpoint residues. Choose a large fixed $i_0$ and a class giving at least $.99$. Realize it by $M=(2^e y-1)/3$ as large as needed. One parity of $e$ gives integrality and $4$ generates $1+3\mathbb Z$ modulo each $3^j$ by $v_3(4^r-1)=1+v_3(r)$. Take $M>C_0(y+1)$, so every retained integral prefix exceeds $y$.

For $i\ge i_0$ the measure of endpoints with weights $Q_{s_i}$ has density $O_{b_0}(b_i)$ on residues modulo $3^j$ for $j\le3b_i$. Indeed, at each total clock with multiplier $Q$ the endpoints occupy an interval of length $C_0/Q$, distinct by forward determinism. Since $3^j Q\le1$, each class has normalized weight at most $C_0+1$. There are $O(b_i)$ clocks, as $s_i=O(b_i)$. Appending $r$ gaps and testing the next density $\rho_h$ replaces $\rho_{b_i}$ by $\rho_{r+h}$ before retention, by the affine splitting formula. Requiring the appended block's gap to lie in $[1.8r,3r]$ loses exponentially little in normalized $L^1$ by averaging over the old endpoint residues. For $b_i\le r\le r+h\le3b_i$ the total change is thus $O_{b_0}(b_i^{-6})$ after multiplying by the histogram bound, using the estimate on successive densities with $A=8$. Choose $i_0$ large enough for the sum to be below $.1$. The estimates are independent of the chosen lift $M$.

Take $(r,h)=(b_i,b_{i+1})$ for successive transitions, and $(n-s_i,0)$ for a final depth $s_i+b_i\le n<s_{i+1}+b_{i+1}$. Hence every sufficiently large depth has retained weight at least $1/2$. Its endpoints satisfy $x\le M/Q_n\le M2^{3n}$ and contribute reciprocal mass at least $1/(2M)$. Distinct depths are disjoint because the first odd landing at or below $y$ occurs at step $n+1$ via $M$. Summing through depth $N$ proves the positive logarithmic mass claim. Existence of natural density for this first-landing label follows from D §5.1, since the label is invariant above $y$. Partial summation then proves positivity in natural density.

Every unbounded orbit has a later odd state prime to 3 and remains unbounded from it. Thus $\Delta>0$ if there is even one unbounded orbit. Conversely $\Delta=0$ if none exists. In particular the unrestricted, unmodified probability law in (1) for all starts is equivalent to absence of divergent orbits. The result does not exclude additional bounded cycles.

**[P] Conditional obstruction to a uniform rate.** If such an orbit exists, choose successively higher odd unit states $y_i$ on it after its last visit to $[1,i]$. This is possible since an unbounded orbit never repeats. The first-landing sets just constructed reach $y_i$ while staying above $i$, and thereafter escape. Their densities $c_i$ are positive. Given any positive prescribed $g(X)\to0$, choose a sufficiently late octave ending at $X_i$ for each $i$, with at least $c_i X_i/4$ such starts, $g(X_i)<c_i/i$ and $X_i>2^{i^2}$. Choose the octaves disjoint with increasing endpoints. Put $f=i$ on each such octave and keep that value until the next chosen octave. This is a diverging subpower floor, and the stopped polynomial fraction along $X_i$ is not $O(g(X_i))$. This implication explains why a rate in $X$ uniform in the sense of holding for every such floor, even with floor-dependent constants, would have much stronger consequences.

## 9. Theorem 4. Records, first descent and controls

### [P] Constructions

Define $\Gamma=\limsup_{n\to\infty}\log M(n)/\log n$. For every $m$ the first $m$ steps from $n=2^m-1$ give
$$
                 T^j n=3^j2^{m-j}-1\quad(0\le j\le m).
$$
Thus $\Gamma\ge\lambda$ and $\max_{n\le X}M(n)\gg X^\lambda$ for every large $X$. Both claims also hold for $M_f$. They hold for the raw clock, and on odd starts for $U$ by the preceding odd input to the high output. No claim of eventual convergence of the constructed starts is needed.

The following prior Mersenne lift from *Excursion peaks of the shortcut Collatz map*, §2, gives a stronger surplus on a subsequence. For $j\ge1$ take $0\le r<2^j$ with $9^r\equiv-7\bmod2^{j+3}$. Such $r$ exists uniquely since $v_2(9^{2^k}-1)=k+3$ by squaring, so the powers generate the classes $1\bmod8$. Set $m=2(r+2^j)$. Three halvings after the initial rise give $(3^m-1)/8\equiv-1\bmod 2^j$. Thus
$$
 T^{m+3+j}(2^m-1)=(3/2)^j(3^m+7)/8-1
          \gg 3^m m^{a}.
$$
For large $m$ this entire segment after the initial climb stays above the start. Hence infinitely often $M_f(n)\gg n^\lambda(\log n)^a$. The first strict descent $\sigma_n=\inf\{i\ge1:T^in<n\}$ needs at least the log gain in further steps because a move cannot drop by more than one bit. It follows along the same sequence that
$$
          \sigma_n\ge \lambda\log n+\lambda\log\log n-O(1).
$$
In particular the limsup first-descent coefficient per bit is at least $\lambda$. This is a glide bound, distinct from total stopping time to 1.

For a quadratic peak even the maximal growth estimate $T(x)+1\le(3/2)(x+1)$ requires at least $(\log n)/a-O(1)$ steps. Given a length-$m$ word with $k$ ones and positions $i_1<\cdots<i_k$ starting at zero, backward reconstruction requires
$$
       2^m y\equiv\sum_{h=1}^k 2^{i_h}3^{k-h}\pmod{3^k},\qquad
       n=\frac{2^m y-\sum_h2^{i_h}3^{k-h}}{3^k}.
$$
Moving to the next admissible endpoint increases $n$ by $2^m$. Existence of a lift therefore gives no suitably small positive start when $2^m\gg X$. The entropy optimum for gain $n$ has duration $(1/v)\log n$, well past this threshold.

**[P] A restriction on extensions.** A bounded number of even letters cannot give a fixed power improvement over $\lambda$. This is a special case of *Extremal Records on the Positive Integers and Logarithmic Cutoff of the Modular Shortcut Walk*, Theorem C, and also follows from the separation proof above. Suppose a prefix of $m\ge(1+\epsilon)\log n$ letters has a bounded number of zeros. Pass to a subsequence on which their positions divided by $m$ converge. The macroscopic odd runs have total normalized length 1, the gaps have length $o(m)$, and $b(u)=au$. Use $W_i=T^{m u_i}n+1$ at the starts of these runs in the product calculation of §7. They are positive, divisible by the powers of two for the run lengths, and their normalized values are constant along an odd run. Each even step contributes half the inverse outgoing multiplier to the normalized value. Thus the gap charges vanish, and the first normalized size exponent is at most $1/(1+\epsilon)$. The same fixed-form product argument requires $1\le1/(1+\epsilon)$, a contradiction. An arbitrarily complicated long word is outside this obstruction.

**[H]** No fixed positive increase of the record power is established by this logarithmic surplus, and no infinite family reaching $cn^2$ for fixed $c>0$ is established. Such a family would imply $\Gamma\ge2$. The converse need not follow from a limsup exponent. The repeated random walk has exponent 2. The equality $\Gamma=2$ for integers is conjectural.

### [P] Control contrast

For the shortcuts $(3x+d)/2$ on odd inputs with $d=-1,1,5$, the parity bijection is unchanged. Equation (4) has signed error bounded by $|d|((3/2)^j-1)$. G, Theorems A and B apply to these three offsets, with any error exponent strictly below $1-H_2(1/\lambda)$ sufficient. Thus (2)–(3) and the stopped weak limits are identical. The one-sided threshold convention at atoms above one reverses for $d=-1$. Each has the same $p_0,C$ and tilt. This does not distinguish the cycles through 5 and 17 for the negative offset or 187 for offset 5.

For $5x+1$ the fair log drift is $(\log 5)/2-1>0$. The multiplier supremum is infinite almost surely and the no-ascent mass is zero. There is no finite Cramér tail constant of the preceding type. Even the stopped integer ratio tends to infinity **in probability** by taking an arbitrarily long fixed initial word before taking the sample limit, since the floor is subpower. The cycles through 13 and 17 show why this implies no pointwise escape statement.

**[R]** These statistics are insensitive to the sign of a fixed tripling offset at continuity points. They cannot by themselves exclude cycles. A variable offset can destroy parity coding. For odd $x$ choose the unique $d(x)\in\{1,7,13,19\}$ with $3x+d(x)\equiv2\bmod8$. Then every odd input has an odd shortcut successor. In the carry-free polynomial model over $\mathbb F_2[t]$ with odd update $((1+t)x+1)/t$, the degree of a positive-degree odd input stays constant, so there is no positive odd log-height increment in the degree convention. Neither comparison supplies a convergence argument for integers.

## 10. Numerical certificates and integer data

### [P] Error bounds

The Spitzer computation uses $N=4500$. At date $j$ let $k$ be the largest exponent with $3^k\le2^j$. The two terms before division by $j$ in (6) are exactly
$$
  1-2^{-j}\sum_{i\le k}\binom ji,\qquad
  4^{-j}\sum_{i\le k}\binom ji3^i .
$$
Pascal updates need only the boundary mass and cumulative sum since $k$ increases by zero or one. The half-tilt estimate has $r<0.966$, so each omitted series is at most
$$
              \frac{0.966^{N+1}}{(N+1)(1-0.966)} .
$$
Every term is rounded down at scale $10^{78}$, adding $N$ units for the opposite bound. Exponentiation uses the positive series through degree 99 with both rounding directions and inverts the resulting interval. The tail on $[0,2]$ is bounded by $2^{101}/100!$. Logs use reduction to $1\le x\le2$ and the first 100 terms of $2\operatorname{atanh}((x-1)/(x+1))$. Each recursively floored power loses under two units, and the omitted log tail is below one unit. The resulting allowance is 501 units. Rational endpoint operations give the enclosures below.

As an independent calculation, the recurrence (7) through 1,500 steps gives the table of tail probabilities, with the geometric error following (7). Its total mass checks $p_0$ and its $3^k4^{-j}$ weighted survival checks $q_0$ using the same tail majorant. This supplies a second check of the normalization in (8). The finite binary first-crossing table uses absorbing Pascal recursion, discarding cells with $3^k\ge 2^{m+b}$ at step $m$.

### [C] Enclosures

Each of the following five quantities lies in the closed interval from the displayed decimal to **that decimal plus $10^{-60}$**. The replay also prints both endpoints.

| Quantity | Lower endpoint |
|---|---|
| $p_0$ | `0.286315396530001375387632754823405749035821133186918550028564` |
| $q_0$ | `0.380050696642531221974087349680042383088580699342445157476426` |
| $C_T=C_{U,\mathrm{odd}}$ | `0.831837568522166247708505322878555916992722852984937582087242` |
| $C_C$ | `1.663675137044332495417010645757111833985445705969875164174484` |
| $C_{U,\mathrm{all}}$ | `0.554558379014777498472336881919037277995148568656625054724828` |

**[C]** The next intervals give the drift and central limit parameters in bits.

| Quantity | Lower | Upper |
|---|---|---|
| $v$ | 0.188721875540867136 | 0.188721875540867137 |
| $1/v$ | 5.298802786555886603 | 5.298802786555886604 |
| $s_+^2$ | 0.471019899129798939 | 0.471019899129798940 |
| $s_+^2/v^3$ | 70.076519446439269129 | 70.076519446439269130 |
| $3v/16$ | 0.035385351663912588 | 0.035385351663912589 |

**[C]** Model values below have absolute error at most $10^{-12}$, with the lower endpoints displayed. Here $P_b$ means the tail at $2^b$ for the indicated clock. At $b=0$ it means strict ascent. The all-start odd law has mass in $[0.502157708785,0.502157708786]$ at one.

| $b$ | $P_b$ shortcut | $2^bP_b$ shortcut or odd | $2^bP_b$ raw | $2^bP_b$ all-start odd |
|---|---|---|---|---|
| 0 | 0.713684603469 | 0.713684603469 | 0.856842301734 | 0.497842291214 |
| 1 | 0.427369206939 | 0.854738413879 | 1.427369206939 | 0.563999957916 |
| 2 | 0.203437697729 | 0.813750790916 | 1.709476827759 | 0.546523003905 |
| 3 | 0.104273963156 | 0.834191705251 | 1.627501581832 | 0.558590433787 |
| 4 | 0.053272795045 | 0.852364720728 | 1.668383410502 | 0.565978324648 |
| 5 | 0.026234519706 | 0.839504630596 | 1.704729441457 | 0.559183857138 |
| 6 | 0.013092733894 | 0.837934969244 | 1.679009261193 | 0.557726167358 |
| 7 | 0.006510990494 | 0.833406783294 | 1.675869938489 | 0.555034730944 |
| 8 | 0.003240568448 | 0.829585522695 | 1.666813566589 | 0.553325357189 |
| 9 | 0.001623092081 | 0.831023145639 | 1.659171045390 | 0.554130383365 |
| 10 | 0.000812224435 | 0.831717821820 | 1.662046291278 | 0.554475242183 |
| 14 | 0.000050936254 | 0.834539592409 | 1.666054284272 | 0.556656338985 |
| 15 | 0.000025513257 | 0.836018409289 | 1.669079184819 | 0.557546171123 |
| 19 | 0.000001597078 | 0.837329331667 | 1.675404474835 | 0.558044164089 |
| 20 | 0.000000797836 | 0.836592448179 | 1.674658663334 | 0.557517993023 |

### [C] Sampling and measurement

The first population is $1\le n\le10^6$. At $L=30,40$ take the first $2^{22}$ values of the fixed permutation of $[2^L,2^{L+1})$ in `census.c`. It adds a fixed offset modulo $2^L$, interleaves invertible right-xor shifts with two odd multipliers modulo $2^L$, and adds $2^L$. There are no repeated inputs. This is deterministic sampling, with no claim of independent trajectories. The two deep ranges begin at $2^{30}$ and $2^{40}$.

All sampled tripling-plus-one paths reached 1. Heights include the ensuing cycle for the unrestricted maxima, so $M_T(1)=2$ and $M_C(1)=4$. In the cohort tables the descent ends on the first hit of 1. The odd maximum is the largest odd input visited. The all-start odd version retains the original start as a candidate. Distributions list the empirical mass at 1 and scaled tail frequencies, so the empirical left CDF at $2^b$ is one minus the entry divided by $2^b$. Cohorts overlap and use arithmetic means of individual ratios. The record column compares shortcut maxima with all smaller positive starts. The row for 77,031 is included for comparison.

The accelerated enumeration strips powers of two and reuses precomputed odd suffixes. A separate ordinary step loop checks each start through one million and every 256th deep index. Large products use checked wide integers or a proved size bound. For example the 40-step quintupling control has $x_j+1\le(5/2)^j(x_0+1)<2^{96}$. A guard violation aborts the run. Integer ratios use directed division. To estimate log heights, normalize each positive integer to $[1,2)$ and use 40 successive integer squarings with a 64-bit normalized significand. At each normalization the downward log error is less than $2^{-62}$, discounted by $2^{-i}$ at step $i$. Including truncation, each log is within two units of $2^{-40}$ from below. Their difference has error at most two such units. The time-ratio code divides by both resulting endpoints, and the replay checks agreement of displayed digits. Decimal empirical entries are truncated.

The binary control populations use the complete rank $L=18$ and the first $2^{19}$ permuted points for $L=30,40$. The fixed-gain table compares $T^j n$ with $2^b n$ and the pure coefficient $3^{K_j}2^{-j}$ with $2^b$. The moving-threshold table counts $\max_{j\le L}T^jn\ge n^{1+p/q}$ by comparing the $q$th power of the actual maximum with $n^{p+q}$. Its five column headings are the values of $\beta$. Only candidates with gain at least $2^{\lfloor L/10\rfloor}$ need the power tests. The controls compare the first $L$ steps and a separate run to 4,096 for the tripling maps. “At start” counts maxima equal to the start, and “at least 32” tests a ratio. No termination test is imposed on quintupling. The final table is exact fair-word enumeration, independent of the integer samples.


### [C] Empirical peak distributions

| Sample | Map | $N$ | $M=n$ | Mass | $2P_1$ | $4P_2$ | $32P_5$ | $1024P_{10}$ | $2^{15}P_{15}$ | $2^{20}P_{20}$ |
|---|---|---|---|---|---|---|---|---|---|---|
| million | T | 1000000 | 287337 | 0.287337 | 0.850382 | 0.804780 | 0.792864 | 0.813056 | 0.262144 | 0.000000 |
| million | C | 1000000 | 143290 | 0.143290 | 1.425328 | 1.700764 | 1.633216 | 1.547264 | 1.212416 | 0.000000 |
| million | Uodd | 500000 | 143742 | 0.287484 | 0.851408 | 0.803448 | 0.797440 | 0.784384 | 0.065536 | 0.000000 |
| million | Uall | 1000000 | 504150 | 0.504150 | 0.559718 | 0.535808 | 0.524128 | 0.500736 | 0.032768 | 0.000000 |
| $L=30$ | T | 4194304 | 1201402 | 0.286436 | 0.854284 | 0.813151 | 0.844741 | 0.822509 | 0.781250 | 0.750000 |
| $L=30$ | C | 4194304 | 600411 | 0.143149 | 1.427126 | 1.708569 | 1.703445 | 1.648925 | 1.656250 | 2.500000 |
| $L=30$ | Uodd | 2096509 | 600752 | 0.286548 | 0.854444 | 0.813663 | 0.842116 | 0.817633 | 0.844008 | 1.000306 |
| $L=30$ | Uall | 4194304 | 2106982 | 0.502343 | 0.563495 | 0.545950 | 0.560920 | 0.540527 | 0.562500 | 0.500000 |
| $L=40$ | T | 4194304 | 1200499 | 0.286221 | 0.854579 | 0.813018 | 0.836959 | 0.848144 | 1.101562 | 0.250000 |
| $L=40$ | C | 4194304 | 600579 | 0.143189 | 1.427557 | 1.709158 | 1.702636 | 1.680419 | 1.898437 | 0.750000 |
| $L=40$ | Uodd | 2096421 | 600257 | 0.286324 | 0.854087 | 0.812708 | 0.834733 | 0.856743 | 1.172283 | 0.500174 |
| $L=40$ | Uall | 4194304 | 2105971 | 0.502102 | 0.563436 | 0.546013 | 0.555656 | 0.567382 | 0.734375 | 0.250000 |

### [C] Conditional means to first hit of one

| Sample | $b$ | Starts | Pre odd | Post odd | $J/\log_2(M/n)$ |
|---|---|---|---|---|---|
| million | 5 | 24777 | 0.79324 | 0.46402 | 4.98800 |
| million | 10 | 794 | 0.78642 | 0.45464 | 4.61462 |
| million | 15 | 8 | 0.81120 | 0.43940 | 4.80861 |
| million | 20 | 0 | — | — | — |
| $L=30$ | 5 | 110722 | 0.78734 | 0.47603 | 5.42966 |
| $L=30$ | 10 | 3369 | 0.77079 | 0.47912 | 5.43280 |
| $L=30$ | 15 | 100 | 0.76433 | 0.48123 | 5.49619 |
| $L=30$ | 20 | 3 | 0.73158 | 0.48946 | 6.47675 |
| $L=40$ | 5 | 109702 | 0.78698 | 0.48133 | 5.44914 |
| $L=40$ | 10 | 3474 | 0.77180 | 0.48274 | 5.38819 |
| $L=40$ | 15 | 141 | 0.75920 | 0.47932 | 5.60632 |
| $L=40$ | 20 | 1 | 0.75471 | 0.49090 | 5.09688 |

### [C] Selected trajectories

| Start | Record | $M_T$ | $M_C$ | $M_U$ | $J$ | $K_J$ | End | Total odds | Pre odd | Post odd | $J/\log_2(M/n)$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 27 | yes | 4616 | 9232 | 3077 | 45 | 33 | 70 | 41 | 0.73333 | 0.32000 | 6.06670 |
| 703 | yes | 125252 | 250504 | 83501 | 48 | 35 | 108 | 62 | 0.72916 | 0.45000 | 6.41960 |
| 9663 | yes | 13557212 | 27114424 | 9038141 | 26 | 23 | 118 | 66 | 0.88461 | 0.46739 | 2.48701 |
| 60975 | yes | 296639576 | 593279152 | 197759717 | 67 | 50 | 211 | 123 | 0.74626 | 0.50694 | 5.47018 |
| 77031 | no | 10966508 | 21933016 | 7311005 | 61 | 43 | 221 | 129 | 0.70491 | 0.53750 | 8.52735 |
| 77671 | yes | 785412368 | 1570824736 | 523608245 | 39 | 33 | 148 | 83 | 0.84615 | 0.45871 | 2.93149 |
| 270271 | yes | 12324038948 | 24648077896 | 8216025965 | 124 | 88 | 256 | 150 | 0.70967 | 0.46969 | 8.01203 |
| 704511 | yes | 28495741760 | 56991483520 | 18997161173 | 37 | 33 | 156 | 86 | 0.89189 | 0.44537 | 2.41770 |

### [C] Binary horizons

| $L$ | $b$ | Tested | Integer hits | Slope hits | Word probability | Integer fraction |
|---|---|---|---|---|---|---|
| 18 | 1 | 262144 | 105136 | 105136 | 0.4010620117 | 0.4010620117 |
| 18 | 3 | 262144 | 18808 | 18808 | 0.0717468261 | 0.0717468261 |
| 18 | 4 | 262144 | 8327 | 8327 | 0.0317649841 | 0.0317649841 |
| 18 | 5 | 262144 | 2786 | 2786 | 0.0106277465 | 0.0106277465 |
| 18 | 9 | 262144 | 4 | 4 | 0.0000152587 | 0.0000152587 |
| 30 | 3 | 524288 | 47844 | 47844 | 0.0913133975 | 0.0912551879 |
| 30 | 5 | 524288 | 9247 | 9247 | 0.0175517685 | 0.0176372528 |
| 30 | 6 | 524288 | 3900 | 3900 | 0.0075434762 | 0.0074386596 |
| 30 | 9 | 524288 | 200 | 200 | 0.0004111900 | 0.0003814697 |
| 30 | 15 | 524288 | 0 | 0 | 0.0000000633 | 0.0000000000 |
| 40 | 4 | 524288 | 24923 | 24923 | 0.0474342327 | 0.0475368499 |
| 40 | 7 | 524288 | 2238 | 2238 | 0.0042376238 | 0.0042686462 |
| 40 | 8 | 524288 | 929 | 929 | 0.0017224801 | 0.0017719268 |
| 40 | 12 | 524288 | 27 | 27 | 0.0000405429 | 0.0000514984 |
| 40 | 20 | 524288 | 0 | 0 | 0.0000000008 | 0.0000000000 |

### [C] Moving polynomial thresholds

| $L$ | Tested | $1/10$ | $3/16$ | $1/5$ | $3/10$ | $1/2$ |
|---|---|---|---|---|---|---|
| 18 | 262144 | 50221 | 12592 | 9644 | 1539 | 3 |
| 30 | 524288 | 45968 | 5034 | 3558 | 150 | 0 |
| 40 | 524288 | 23613 | 1331 | 862 | 23 | 0 |

### [C] Constant-offset controls

| $L$ | Rule | Tested | At start by $L$ | At least 32 by $L$ | At start to floor | At least 32 to floor |
|---|---|---|---|---|---|---|
| 18 | 3x+1 | 262144 | 79830 | 2786 | 75918 | 6460 |
| 18 | 3x-1 | 262144 | 79830 | 2786 | 75568 | 7052 |
| 18 | 3x+5 | 262144 | 79830 | 2786 | 75669 | 6860 |
| 18 | 5x+1 | 262144 | 16362 | 126143 | — | — |
| 30 | 3x+1 | 524288 | 153420 | 9247 | 150398 | 13830 |
| 30 | 3x-1 | 524288 | 153340 | 9293 | 150338 | 13652 |
| 30 | 3x+5 | 524288 | 153509 | 9205 | 150396 | 13685 |
| 30 | 5x+1 | 524288 | 18919 | 335750 | — | — |
| 40 | 3x+1 | 524288 | 151588 | 11295 | 149798 | 13751 |
| 40 | 3x-1 | 524288 | 151779 | 11245 | 150008 | 13742 |
| 40 | 3x+5 | 524288 | 151901 | 11222 | 150088 | 13651 |
| 40 | 5x+1 | 524288 | 13685 | 389693 | — | — |

### [C] First passage in the fair model

| Steps $m$ | Gain bits $b$ | Regime | $2^b P_m$ | $-m^{-1}\log_2 P_m$ |
|---|---|---|---|---|
| 40 | 4 | below | 0.75894772 | 0.109948 |
| 40 | 7 | critical, rounded down | 0.54241585 | 0.197063 |
| 40 | 12 | above | 0.16606403 | 0.364754 |
| 40 | 20 | above | 0.00093173 | 0.751694 |
| 160 | 16 | below | 0.80671854 | 0.101936 |
| 160 | 30 | critical, rounded down | 0.48143319 | 0.194091 |
| 160 | 48 | above | 0.01712322 | 0.336674 |
| 160 | 80 | above | $<10^{-8}$ | 0.723225 |
| 640 | 64 | below | 0.82898644 | 0.100422 |
| 640 | 120 | critical, rounded down | 0.45739164 | 0.189263 |
| 640 | 192 | above | 0.00001195 | 0.325549 |
| 640 | 320 | above | $<10^{-8}$ | 0.705821 |
| 1280 | 128 | below | 0.83170976 | 0.100207 |
| 1280 | 241 | critical, rounded down | 0.43812640 | 0.189211 |
| 1280 | 384 | above | $<10^{-8}$ | 0.323332 |
| 1280 | 640 | above | $<10^{-8}$ | 0.702816 |

### [C] Reading the data

At $L=40$ the shortcut mass at one is 0.286221, compared with 0.2863153965 in the limit. At gain 32 the scaled shortcut tail is 0.836959 against the walk value 0.8395046306. The pre-peak mean among the 141 starts at gain at least $2^{15}$ is 0.75920. At $2^{20}$ the three samples contain just 0, 3 and 1 hits. Start 77,031 has shortcut peak 10,966,508, far below 296,639,576 from 60,975. The next record is 77,671.

**[R]** These counts do not establish convergence of conditional means or of any extreme record statistic. The local phase transition is quantified by (11) and (13). The fair-word table illustrates the remaining finite-time bias near the critical point. A zero in the observed high-threshold column is compatible with a small positive word probability.

## 11. Verification and scope

**[C]** Run `bash replay.sh` in the accompanying directory. The driver uses a 240,000 KiB virtual-memory limit, a 12-second timeout per calculation and a 14-second outer timeout. It builds both programs with GCC at optimization level 2, C11, all standard and extra warnings enabled, warnings fatal, and the math library linked. It regenerates the orbit census, candidate rows, constants and tables, checks their digests and compares the numerical sections with this text. The arithmetic replay checks the 11-bit moment, the entropy cover, binary cylinders through length 14 on all four rules, the finite stopped likelihood, the listed control cycles, the Mersenne lift through $j=128$ and actual lifted trajectories through $j=13$.

| Claim | Main support | Evidence ceiling |
|---|---|---|
| [P] Stopped supremum and no late return | D and G, (2)–(4) | Natural-density statement up to the specified floor |
| [P] Sparse variants | S and G §6, fixed-prefix arithmetic | Sampling-dependent initial law |
| [P] Walk tail and peak CLT | (6)–(10), renewal and independent increments | Iterated limits for integer trajectories |
| [P] Binary polynomial counts | (11)–(14) | Sharp for the input-dependent cutoff |
| [P] Later crossings | (15)–(18) and the checked moment | Error depends on the floor |
| [P] Common cutoff | (19)–(21) and the finite entropy cover | Upper bound in the stated range |
| [P] Unrestricted comparison | Invariant labels, mergers and reverse weights | Possible mass $\Delta$ at infinity |
| [H] Record exponent 2 and $\Delta=0$ | Open | No inference from the finite census |

**[R]** Passing the replay certifies the indicated finite identities, enclosures and reproducible observations. It cannot verify an infinite limit, the Subspace Theorem or the imported path estimates by running examples. Those steps rest on the mathematical arguments and their stated dependencies.


---

## Part II (`Wave 220-Astra-B`, `Test 567`): Local Laws for Three Collatz Clocks, Pre-Floor Disjointness, and First-Meeting Tree Hubs

# Local laws for three Collatz clocks and the distribution of the first common vertex

**[P] Abstract.** A common diverging cutoff gives three local limit laws with a nonconstant periodic factor. The Gaussian alone is wrong at unit resolution on **each** clock. Every diverging window of subnormal width averages out the factor. Fixed congruences mix jointly with the normal limit, also on a fixed cycle basin. The proof keeps a clock and an exact endpoint through a change of input law. It never assumes that an initial word is independent of its endpoint.

**[R]** Allowing an arbitrary threshold function of the starting integer changes the answer. Even a factor-two choice of thresholds can bias a residue, and an admissible choice can empty a central window on the local scale. There is no universal diverging subnormal window for that class.

**[P]** For two independent draws the probability of meeting before either descent to $[1,B]$ is $O(B^{-0.08})$, uniformly in the sampling cutoff. On the tree rooted at 1, with the outgoing edge at 1 deleted, the limiting conditional first-meeting law is a probability measure with masses twice the products of child flows. For unrestricted trajectories the corresponding **all-time** tail assertion is equivalent to the absence of divergent positive orbits.

**[C]** Of $4\,000\,000\,000\,000$ ordered pairs through two million, $1\,758\,814\,069\,011$ first meet at 20 and $466\,238\,974\,689$ at 8. Both counts include pairs for which one input is the meeting point.

**[R] Evidence convention.** [P] denotes a mathematical argument on paper, [C] a source observation or finite computation, [R] a refuted assertion or restriction of scope, and [H] an unresolved question. Tags extend to the ensuing paragraphs, equations and tables until the next tag or heading. Proofs below are informal. Finite replay cannot certify statements about all integers or limits. No resolution of the Collatz conjecture is claimed.

## 1. [C] Provenance and scope

* [Terras (1976)](https://doi.org/10.4064/aa-30-3-241-252) studies first descent relative to the starting point. [Lagarias (1985), §§2–3](https://web.williams.edu/Mathematics/sjmiller/public_html/1/addcomments/Lagarias_3x%2B1AndItsGeneralizations.pdf) distinguishes stopping times, coefficient stopping times and total stopping times. Counting complete binary periods is classical.
* [Borovkov and Pfeifer](https://doi.org/10.1137/S0040585X97978245) study a probabilistic model. [Kontorovich and Miller, §5](https://arxiv.org/pdf/math/0412003) discuss Benford statistics and two limits. [Kontorovich and Lagarias](https://arxiv.org/abs/0910.1944) distinguish stochastic predictions, initial trajectory laws and integer results. [Tao, Theorem 1.3 and Proposition 1.14](https://arxiv.org/pdf/1909.03562) supplies the logarithmic-density antecedent and the Syracuse Fourier approach. These statements alone do not yield the local integer laws here.
* The closest precursor is David Leen's [*Gaussian but not locally Gaussian*](https://doi.org/10.5281/zenodo.23252397), especially Appendix B. It gives a modulated $\ell^1$ law on the convergent basin for shortcut and ordinary clocks, with periods $\log_2 3$ and $\log_2 6$. His [Gaussian law](https://doi.org/10.5281/zenodo.23046896), [Brownian motion](https://doi.org/10.5281/zenodo.23252395), [joint laws](https://doi.org/10.5281/zenodo.23268759) and [fate–phase synthesis](https://doi.org/10.5281/zenodo.23268765) cover closely related limits. A starting residue and a time residue are different observables. A periodic $\ell^1$ law with a Riemann-integrable profile and irrational sampling rotation already implies fixed-modulus mixing by summation on progressions.
* Related work includes [Allikvere on conditioned mixing](https://doi.org/10.5281/zenodo.21499244), [Mazur's predecessor result](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/), [first-landing estimates](https://rstation.ai/problems/collatz/papers/12), [terminal laws and first-hit rays](https://rstation.ai/problems/collatz/papers/175), and [same-clock pairs at a prescribed anchor](https://rstation.ai/problems/collatz/papers/265). The first meeting with **some smaller start** studied [elsewhere](https://rstation.ai/problems/collatz/papers/178) has a different sampling law.
* The immediate project antecedents are *Almost-bounded Collatz orbits in natural density*, *Gaussian clocks and Brownian paths for the Collatz map* (§§3–5 and Appendix A), *Consecutive Collatz trajectories, carry progressions and the shortest synchronizing words*, *Shared parity bits and independent Collatz stopping times*, and the studies of inverse trees, full-lifetime modular statistics and affine dilations. We reuse the marked averaging argument, record estimate and reverse construction, with proofs below. Orthogonality to Möbius, an occupation law modulo an integer and mixing of **arrival times** modulo that integer require separate arguments.

**[R]** This comparison establishes no priority. Recent manuscripts are cited for overlap. The proof does not import any unrefereed external Collatz theorem, computational convergence assumption, affine-independence theorem or lookahead rule.

## 2. [P] Definitions and the replacement of one step

Logarithms are binary except for $\ln$. On even inputs both $T_d$ and $C_d$ halve. On odd inputs the outputs are $(3x+d)/2$ and $3x+d$, respectively, with $d=1$ unless stated and $d=-1$ also allowed. The odd map $U_d$ takes the odd part of $3x+d$ on odd inputs and starts by stripping all initial twos for free. A hit includes time zero. A miss has time $\infty$, contributes to no finite bin and has zero weight in a time character. A floor is tested with $\le$, and real floors may be rounded down. A fixed target means a specified vertex, with an odd target for $U$.

Write $N=\tau_B^T$ and $K$ for the number of odd departures before $N$. For $B\ge1$, on finite hits,
$$
 (\tau_B^T,\tau_B^C,\tau_B^U)=(N,N+K,K).
 \tag{1}
$$
An omitted raw intermediate cannot be the first crossing from above. If a halving run crosses, its terminal odd part is already below the cutoff. This also proves the identities for a specified odd target when all three clocks refer to it. Write $c(n,k)=a n+b k$ for one of these three linear forms, in this order. Define
$$
 \lambda=\log 3,\quad \mu=1-\lambda/2,\quad \gamma=2\mu,\quad
 h=a\lambda+b,\quad m_0=a+b/2,\quad
 a_J=m_0/\mu,\qquad \sigma_J=h/(2\mu^{3/2}).
 \tag{2}
$$
In particular the three variances per bit are $2(\lambda^2,(1+\lambda)^2,1)/\gamma^3$. Set $L=\log X$, $s=\log(X/B)$ and $g_\sigma(x)=e^{-x^2/(2\sigma^2)}/(\sigma\sqrt{2\pi})$.

### 2.1 [P] A marked averaging lemma

Let $F(s,l)$ be the mass at time $l$ for integer starts weighted by $X^{-1}\phi(x/X)$, where $\phi$ is smooth with compact support in $(0,\infty)$, or the indicator of a fixed interval there. The same notation permits a mark of modulus at most one depending arbitrarily on the **first landing state** and its future. For fixed targets take $B$ a constant large enough to cover the target and any raw intermediate of interest. One can also count the label of a fixed basin without a time. Let
$$
 (\mathcal PF)(s,l)=\tfrac12\sum_{e=0}^1 F(s-1+\lambda e,l-a-be).
$$
For every $A>0$, uniformly in $B\ge1$ and the mark, at sufficiently large $s$,
$$
 \sum_l |F(s,l)-\mathcal PF(s,l)|\ll_{A,\phi}(1+s)^{-A}. \tag{3}
$$
For an unclocked label omit $l$ and the clock shifts. Landing at a common floor, missing it and all possible marks together can equally be treated in total variation. The weights are always those of the indicated current scale. A derivative in $s$ for smooth input has the same estimate, since differentiation just replaces $\phi(u)$ by $-(\ln 2)(\phi(u)+u\phi'(u))$.

Here is the counting step. At binary length $j$ the word of shortcut parities selects a single residue modulo $2^j$. Lifts separated by $2^j$ have images separated by the odd number $3^k$ if there were $k$ odd departures. This proves the assertion inductively. The step from the even class gives exactly the first summand. The odd class gives inputs in one class modulo 3 at scale $3X/2$, with a bounded translation. The translation costs $O_\phi(X^{-1})$ by endpoint counting or bounded variation. It remains to erase the imposed trit.

It suffices to use intervals in a fixed $[cX,CX]$, $0<c<C$, with errors measured relative to $X$ even for a short interval. Integration of indicators gives the smooth version. Strip $v$ initial twos, discarding $v>s/8$ at cost $O(2^{-s/8}+X^{-1})$. In the residual odd interval of scale $Z\asymp X2^{-v}$ compare a prescribed trit $\alpha$ with no trit. Use $p=\lfloor s/100\rfloor$ odd updates, and keep the pair (total halvings $w$, final odd integer $y$). The discarded event $w>3p$ costs $O(e^{-cp}+2^{3p}/Z)$ in normalized scale, by complete binary periods, CRT with 3 and the geometric tail estimate. Indeed on odd starts the subsequent bits to the next odd states give independent gaps of mass $2^{-e}$ in the complete-period model. All retained steps precede a possible hit since each shortcut step reduces by at most a factor two. The marked pair therefore suffices for the entire residual time and terminal test.

In reverse order of the gaps let $A_i=\sum_{j\le i}e_j$, $Y_p=\sum_{i=1}^p3^{i-1}2^{-A_i}$, $Q=3^p2^{-w}$. For an odd input interval $I$, the endpoints are precisely the odd integers satisfying
$$
 y\in QI+dY_p,\qquad y\equiv dY_p+Q\alpha\pmod {3^{p+1}}.
$$
Use modular inverses of powers of two. Reduction at successive precisions gives integral odd inverse steps, and the input interval guarantees positivity by forward iteration. Dropping the real translation costs $O(2^{4p}/Z)$ in total since $Y_p\le 2^p$ and there are at most $2^{3p}$ compositions. Normalize odd-cell sums by $6/Z$. On $QI$ the resulting mass per odd $y$ at clock $w$ is
$$
 {2\over QZ}\,H_{p+1,p,w}(d^{-1}(y-Q\alpha)),\qquad
 H_{r,p,w}(z)=3^r\Pr(Y_p=z\bmod 3^r,\ A_p=w)
$$
under independent geometric gaps. By Appendix A, replacing $H$ by its average over the three lifts of the residue modulo $3^p$ costs $O_A(p^{-A})$ after summing over clocks. Indeed one complete period of odd residues has $3^{p+1}$ terms, and covering the interval by complete periods costs a bounded factor since $Z2^{-w}\gg1$. The new weight is independent of $\alpha$. Average over $\alpha$, then sum the valuation classes with their geometric weights. This proves (3), including its uniformity in all future tests. For the raw clock the first step on the odd branch costs two and the omitted intermediate lies above the fixed target at these scales.

**[R]** At a fixed depth, conditioning on an endpoint does not restore a fresh fair word. Even the inputs 2 and 3 have different shortcut images. More pointedly, 5 and 6 have two-step words $10,01$ with the same count and endpoints 4 and 5. A counted merger at equal depth and equal count gives zero displacement for all three costs. The initial dyadic valuation has limiting mass $2^{-v-1}$, whose parity transform is $1/3$. Neither fact furnishes the asserted local smoothing.


## 3. [P] Uniform descent, fixed labels and the central scale

### 3.1 [P] A short-path estimate

Use the uniform law on $[2^t,2^{t+1})$, real $t\ge0$ with nonempty octave. For a sufficiently large absolute $K_0$,
$$
 \Pr(\tau_B^T>K_0(t+1))\ll B^{-0.04}. \tag{4}
$$
We give the elementary exponent, sufficient for all applications. The word up to time $i$ has slope $2^{q_i}$ with $q_i=\lambda k_i-i$ and odd count $k_i$. The exact intercept is
$$
 \tfrac d2\sum_{j<i,\ T_d^j x\ {\rm odd}}2^{q_i-q_{j+1}} .
$$
At a new slope minimum its absolute value is at most $i/2$. From a start of integer binary rank $r=\lfloor\log x\rfloor$, try to lower $q$ by more than $r/200$ within $r$ steps. Failure requires at least $5r/8$ ones since $(5/8)\lambda<199/200$. In the entire rank there are $\le 2^{(1-D)r}$ failures by the binomial entropy bound, $D=1-H_2(5/8)>0.045$, where $H_2$ is binary entropy.

Restart at each first such drop, stopping on hitting the floor. Successful ends are global slope records. Above a sufficiently large $B$ the next rank is at most $(1-1/400)r$ by the intercept bound. Hence first failure or landing occurs within $H=K_0(t+1)$ steps. For $10H\le B$, the first failing state $y>B$ is itself at a record, possibly at time zero. For fixed $(i,k_i)$ the relation $|2^{q_i}x-y|\le H/2$ gives $O(H2^t/y)$ possible inputs, since $2^{q_i}\asymp y/2^t$ and $y\ll 2^t$. Sum over $O(H^2)$ pairs and the failing states rank by rank. This costs
$$
 O\left(H^3\sum_{r\ge\lfloor\log B\rfloor}2^{-Dr}\right)=O(H^3 B^{-D}).
 \tag{5}
$$
In particular this works for **logarithmic indices** $t\le V=B^{1/1000}$ at large $B$.

For $t>V$ iterate (3) for $\lfloor t/4\rfloor=n$ shortcut steps. The current log scale lies between $t-n$ and $t+n$ throughout, well above $\log B$. Normalizing by the exact octave count instead of $2^t$ costs $O(2^{-t})$ at scale $t$. The resulting distribution is a mixture of fresh octaves at $t'=t-n+\lambda K_n$, $K_n\sim{\rm Bin}(n,1/2)$, with elapsed cost $n$. Its error is $O_A(t^{1-A})$. Except with exponentially small probability $.75t\le t'\le .98t$ by a binomial tail. On these branches $n+K_0(t'+1)\le K_0(t+1)$ by increasing $K_0$. Repeat until $t'\le V$. Along any retained chain, in reverse order the active indices are at least $V(.98)^{-j}$, $j=0,1,\dots$. The sum of errors is $O_A(V^{1-A})$, and can be made $O(B^{-2})$. This proves (4) by (5). It also proves the same reduction to a mixture for any bounded function of the landing point, a miss, or a mark subsequently read from that point. The clock shifts are then immaterial.

For later use, if $s=t-\log B\ge-1$ and $u\ge K_1(1+\max(s,0))$, the probability of failing to land by budget $u$ on any clock is
$$
 \ll e^{-c u}+B^{-0.04}. \tag{6}
$$
For $s\ge\epsilon\log B$, use (4) and (1). Otherwise take $r=\min(\lfloor u/2\rfloor,\lfloor\log B\rfloor)$. By choosing $\epsilon$ small and $K_1$ large, $r/200>s+2$ for large $B$ (bounded budgets can be absorbed). The record test in $r$ bits forces a hit for all but $O(2^{-Dr})$ of the octave, by covering it with full periods and using $r/2=o(B)$. This yields (6). All these estimates also apply under a fixed bounded weight supported on a fixed number of comparable octaves.

### 3.2 [P] Existence of natural frequencies

Let $p(t)$ be the normalized octave average of a bounded label preserved above a fixed threshold, for example hitting a fixed vertex or membership in a given basin. Extend it boundedly at small scales. By (3),
$$
 p(t)=\mathbb E p(t-D_1)+O_A(t^{-A}),\qquad
 D_n=n-\lambda K_n,\quad K_n=\sum_{i=1}^n E_i,
 \tag{7}
$$
where the $E_i$ are independent fair bits. Iterating $n=\lfloor t/4\rfloor$ times shows $p(t+\lambda)-p(t)=O(t^{-1/2})$ by the variation between the binomial and its unit translate (unimodality and Stirling). Equation (7) now gives the same for unit translations. Counting the symmetric difference of octaves gives $|p(t+v)-p(t)|\ll |v|+2^{-t}$ for $|v|\le1$. A finite net of integer combinations of $1,\lambda$ proves the differences go to zero uniformly on bounded shift intervals, since $\lambda$ is irrational by unique factorization.

The oriented integral $\mathbb E\int_{t-D_1}^t p(v)\,dv$ has integrable derivative at infinity by (7). It differs from $\mu p(t)$ by $o(1)$, so $p(t)$ converges. Summing whole octaves backwards from $X$ gives the same limit in $[1,X]$. Call the density of a fixed target $p_*$. For a point on a cycle this is its basin density. Appendix B supplies positivity separately. Existence and all unnormalized conclusions do not require that step.

### 3.3 [P] A quantitative baseline for arbitrary thresholds

For a common floor with $s=\log(X/B)\ge1$,
$$
 \sup_l\left|\Pr(\tau_B^J\le l)-
 \Phi\left({l-a_Js\over\sigma_J\sqrt s}\right)\right|
 \ll s^{-1/2}+B^{-0.04}. \tag{8}
$$
Here and below a uniform integer sample has denominator $\lfloor X\rfloor$. We include details because this estimate serves a different purpose from a local limit.

First take the independent walk $D_n$ in (7), start at distance $s$ and use its first $D_n\ge s$. From an initial odd state the independent lengths between ones have law $\Pr(G=i)=2^{-i}$, $i\ge1$. With $A_j=\sum_{i\le j}G_i$, let $N_*=\inf\{j:A_j-\lambda j\ge s\}$. The maximum loss in an odd-to-odd gap is at its end or its beginning. The $U$ count is $N_*$. For $T,C$ the clock is exactly $\lceil s+(\lambda+b)N_*\rceil$ because the crossing from positive distance is on the halving part. Leading zeros give an independent geometric shift of finite mean in distance and in the first two clocks, except for immediate crossing with probability $O(2^{-s})$.

For $j\asymp s$ in $[s/(2\gamma),3s/(2\gamma)]$, passage by $\lfloor j/2\rfloor$ costs $O(e^{-cs})$ by exponential moments. Given the last half, passage by $j$ but ending below the level restricts the first-half sum to an interval of length bounded by the maximum reversed drawdown of that last half. This has bounded mean by summing exponential tails for a negative-drift walk. The maximum first-half atom is $O(j^{-1/2})$ by $2^{-w}\binom{w-1}{i-1}$ for $i$ gaps of sum $w$ and Stirling. Thus replacing the passage CDF by $\Pr(A_j-\lambda j\ge s)$ costs $O(s^{-1/2})$. Berry–Esseen with mean 2 and variance 2 gives $\Phi((\gamma j-s)/\sqrt{2j})$ to the same error. Replacing $j$ in the denominator by $s/\gamma$ costs $O(s^{-1/2})$ by the Gaussian derivative bound, and monotonicity handles both tails. The clock formulas and leading-zero shifts now give (8) for the walk without the floor term. Its analogue of (6) follows by testing $\lfloor u/2\rfloor$ bits.

Compare the integer octave CDF and independent CDF at distance $s=t-\log B$, budget $u$. At $s>0$ their recurrences have difference of defects $O_A((1+s)^{-A})$ by (3), using boundedness for small $s$. Follow $(s-D_n,u-c(n,K_n))$ until the distance is nonpositive, the budget negative, or the budget at least $K_1(1+\max(s-D_n,0))$. Exit is almost sure by positive drift. At negative budget both CDFs vanish. At other exits use (6), also for $-1\le s-D_n\le0$ with an enlarged constant for small budgets. The floor error is paid once.

In a unit distance bin $j\le s/2$ and fixed remaining integer budget, only $O(1)$ pairs $(n,K_n)$ are possible because the determinant of $(D_n,c)$ is $h>0$. Each has probability $O(s^{-1/2})$ since $n\ge s/2-O(1)$. At interior visits there are $O(j+2)$ budgets and at exit the exponential budget errors are summable. Above $s/2$ the expected occupation of each unit bin is $O(1)$ by starting at its first visit and summing $\Pr(D_i\le1)$ over subsequent lags. The large-budget exit there costs exponentially little apart from the single floor term. Summing the interior errors with $A=4$ proves (8) on an octave. Summing octaves backwards gives (8) as written, since the weighted mean change in log scale is bounded and the bottom half of the log range has exponentially small mass.

If $b_X=\min_{\sqrt X\le x\le X}f(x)$ and $H_X=\max_{\sqrt X\le x\le X} f(x)$, put $\Delta_X=\log(H_X/b_X)$. Monotonicity in the **threshold** brackets the CDF by the two common-floor CDFs up to $O(X^{-1/2})$. This yields the moving-floor CLT with $L$ centering and error $O((1+\log H_X)/\sqrt L+b_X^{-0.04})$. Replacing $L$ by $\log x$ in the normal statistic gives the same order by octave bracketing. For a window of $W$ consecutive integers take the difference of CDFs, centering first at $s_H=\log(X/H_X)$. Its absolute error relative to the normal interval there is
$$
 O\left((1+\Delta_X)/\sqrt L+b_X^{-0.04}\right). \tag{9}
$$
Consequently a Gaussian local window law holds for arbitrary such $f$ if
$1+\Delta_X+\sqrt L\,b_X^{-0.04}=o(W)$ and $W=o(\sqrt L)$. In the resulting density approximation one can replace $s_H$ by $L$ when $\log H_X=o(\sqrt L)$.


## 4. [P] The pointwise law for a common floor

For $B\to\infty$ and $s=\log(X/B)\to\infty$ at **any relative rates**, define
$$
 q(u)={\bf1}_{u\ge0}\Pr\left(\inf_{i\ge1}D_i>u\right),\qquad
 \theta_J(l,s)=
 \begin{cases}l-s&J=T,C,\\-\lambda l-s&J=U.\end{cases}
$$
The function $q$ vanishes off $[0,1)$, since $D_1\le1$. Put
$$
 \Omega_h(\theta)={h\over\mu}\int_0^1
       \sum_{j\in\mathbb Z} q(\theta+jh-\log v)\,dv.
 \tag{10}
$$
Then for each clock
$$
 \boxed{\ \sup_{l\in\mathbb Z}
 \left|\sqrt s\,\Pr(\tau_B^J=l)
 -g_{\sigma_J}\left({l-a_Js\over\sqrt s}\right)
        \Omega_h(\theta_J(l,s))\right|\longrightarrow0.\ } \tag{11}
$$
The phase keeps the actual $s$ even when $\log B=o(\sqrt L)$ allows $L$ in the Gaussian terms. This distinction is essential.

### 4.1 [P] Passing from an integer recurrence to the walk at local resolution

Start with a smooth weight $\phi$ as in §2. For the comparison law $F^\circ(s,l)$ integrate against $\phi(v)\,dv$ the walk first crossing $D_n\ge s+\log v$, including $n=0$. Multiply both laws by the same smooth cutoff in $s$ which is zero below $-R$ and one above $-R+1$, with $R$ fixed and sufficiently large. Write $E=(I-\mathcal P)F$ and $E^\circ=(I-\mathcal P)F^\circ$ for these modified functions. Both vanish sufficiently far to the left. For large positive $s$ the walk defect is zero and (3) applies to the other.

For bounded $s$ the weighted integer law converges in total variation on the finite-clock bins to the walk law as $B\to\infty$, uniformly on compact intervals of $s$. To see this, truncate at a fixed $n$ shortcut steps. Each word is one progression and the scaled iterate at step $i$ is $2^{\lambda k_i-i}v+O_n(X^{-1})$. Boundaries of all crossing inequalities are finitely many points of the $v$ interval, with a moving boundary error $O_n(X^{-1})$ by progression counting. The omitted walk mass tends uniformly to zero as $n\to\infty$ by positive drift, and the integer remainder is bounded by the same finite-horizon survival test. This argument works also for the differentiated weight. For the walk, differentiation can equivalently be taken after changing variable to $2^s v$. Hence on $I_j=[j,j+1]$
$$
 \sum_{j\ge-R-3}(1+|j|)^2\sum_l
       \sup_{u\in I_j}|(E-E^\circ)(u,l)|=o(1).
 \tag{12}
$$
Indeed for each bin use its left endpoint plus the integral of the absolute derivative, sum over $l$, and dominate the tail with (3) for both weights. A bound on the supremum of the sum alone would not justify (12).

Iterating the inhomogeneous recurrence gives
$$
 F(s,l)=\sum_{n\ge0}\sum_{k=0}^n 2^{-n}\binom nk
 E(s-n+\lambda k,l-c(n,k)). \tag{13}
$$
The remainder tends to zero by the strong law and the left cutoff, including for $U$ with zero-cost steps. For each fixed residual clock $r$ and unit bin $I_j$ of residual distance, the equations $c(n,k)=l-r$ and $s-n+\lambda k\in I_j$ admit $O(1)$ integer pairs. For $j\le s/2-1$ every atom costs $O(1/\sqrt s)$ by Stirling. For the rest use 1. Thus (12) in (13) proves $\sup_l\sqrt s\,|F-F^\circ|=o(1)$ and also justifies absolute convergence. With no subtraction it gives a uniform $O(1/\sqrt s)$ bound on finite atoms even for fixed floors, targets and bounded marks. No power of $B$ is lost on the local scale.

Two useful consequences hold with the same proof.

1. For a fixed finite parity pattern tested immediately **after** landing, the limiting walk contribution is multiplied by its independent probability. In the compact comparison append the fixed number of bits to the crossing word. In (3) read the mark from the actual endpoint.
2. If a family of nonnegative marks bounded by one has mass tending uniformly to zero at every compact range of $s$, for any fixed compact input support and bounded weights, its marked atoms are $o(1/\sqrt s)$. Use (12) with zero comparison, including the derivative weight. For a changing event the derivative holds with $B$ and the event fixed when differentiating the sampling scale.

### 4.2 [P] The reversed crossing and its phase

Condition on $K_n=k$ and reverse the $n$ bits. With $\widetilde D_i$ the reversed partial losses, first passage at $n\ge1$ is exactly
$$
 0\le u=n-\lambda k-s-\log v<\min_{1\le i\le n}\widetilde D_i. \tag{14}
$$
For fixed $l=c(n,k)$ the possible $D=n-\lambda k$ form a lattice of spacing $h$, with $D-s$ congruent to $\theta_J(l,s)$ modulo $h$. For $T,C$ vary $k$ and for $U$ vary $n$. With compact support for $\phi$, only boundedly many points have $u\in[0,1)$ somewhere in that support. At such points $D=s+O_\phi(1)$ and
$$
 n={\lambda l+b D\over h},\qquad
 k-n/2={\mu l-m_0D\over h}. \tag{15}
$$
In a bounded standardized window all these points are feasible, $n=s/\mu+O(\sqrt s)$ and $k/n\to1/2$. Every fixed reversed prefix tends in variation to fair bits, by sampling without replacement. Uniformly here,
$\Pr(\widetilde D_i\le1\mid K_n=k)\le C e^{-ci}$ by the hypergeometric Hoeffding bound, since the required fraction tends to $1/\lambda>1/2$. Summing beyond any fixed prefix proves uniform convergence of the conditional test in (14) to $q(u)$, even at jumps. Stirling's formula in (15) gives
$$
 \sqrt s\,2^{-n}\binom nk
 ={h\over\mu}\,g_{\sigma_J}((l-a_Js)/\sqrt s)+o(1).
$$
Outside expanding central windows the scaled contributions vanish uniformly. Indeed $n\ge s-O(1)$, $n=O(|l|+s+1)$ and the binomial bound $C n^{-1/2}\exp(-c(k-n/2)^2/n)$ follows from Stirling in the central half and an exponential tail outside it. This proves (11) for smooth weights with $\phi(v)\,dv$ in (10).

For the sharp sample, sandwich $[\epsilon,1]$ by smooth weights whose integral gap is arbitrarily small. The periodized $q$ is bounded. For the bottom tail cover $(0,\epsilon)$ by dyadic octaves and use a fixed nonnegative smooth majorant at scales $s-j$. The contribution to the scaled atom up through $j\le s/2$ is $O(\epsilon)$ by (13) and geometric weights. The remaining input mass is $O(2^{-s/2}+X^{-1})$. This proves (11) and both marked consequences for sharp sampling when the compact hypotheses hold. The argument works also with any fixed bounded input interval separated from zero.

### 4.3 [P] Why all three Gaussian pointwise laws fail

Put $I=\inf_{i\ge0}D_i$ and $J'=\inf_{i\ge1}D_i$. Both are integrable by exponential tails and $J'$ has law $D_1+I'$ with $I'$ an independent copy of $I$. Thus $\int q=\mathbb E(J'-I)=\mu$. The periodic factor has mean one. It is continuous since it convolves a bounded periodic function with the integrable density $(\ln 2)2^{-y}{\bf1}_{y\ge0}$ in the variable $y=-\log v$. At frequency $k/h$ the multiplier is $\ln 2/(\ln 2-2\pi i k/h)$, never zero.

For $T,C$ the unaveraged periodization has a gap because $h>1$. For $U$, $h=1$ but $q(0+)>0$ and $q(1-)=q(0+)/2$. The first inequality follows by taking enough initial zeros to build a reserve and using the exponential tail of the future infimum. For the second, $J'\ge1$ requires a first zero followed by a walk staying nonnegative. Positive drift and irrationality exclude an attained zero after time zero, and the minimum is attained. Thus every profile is nonconstant. The phase increment per clock is irrational relative to the period. Every sufficiently long central block visits an open arc where the profile differs from one by a fixed amount, uniformly in the initial phase by compactness. This disproves the unmodulated supremum law on every clock.

For every $W\to\infty$ with $W=o(\sqrt s)$, uniformly in $l$,
$$
 {\sqrt s\over W}\Pr(l\le\tau_B^J<l+W)
 =g_{\sigma_J}((l-a_Js)/\sqrt s)+o(1). \tag{16}
$$
Uniform averaging of a continuous function along an irrational rotation follows by trigonometric approximation and the geometric series. The Gaussian changes by $o(1)$ across the window. The same proof works on any fixed arithmetic progression, with the corresponding fraction $1/m$ for a residue inside the window. No fixed positive integer width makes the Gaussian exact asymptotically, since averaging finitely many successive translates has a nonzero multiplier on every nonzero harmonic of this irrational rotation.

### 4.4 [P] Fixed targets and a concrete moving floor

For a fixed target the smooth-input version of (13) also yields a continuous periodic profile. Put $\beta=1$ for $T,C$ and $\beta=-\lambda$ for $U$. The multiplier of the Gaussian is
$$
 {h\over\mu}\sum_{r\in\mathbb Z}\sum_{j\in\mathbb Z}
 E(-\theta+\beta r+jh,r).
 \tag{17}
$$
Indeed $D\equiv\beta(l-r)\pmod h$. First truncate to bounded $r$ and bounded residual distance. Apply (15) with $l-r$ in place of $l$, then use the absolutely summable bin suprema from §4.1 to remove both truncations uniformly. For fixed $B$ this summability follows from the derivative bound including bounded bins, with no walk comparison. The profile is continuous by uniform convergence. Its mean is $\mu^{-1}\int\sum_r E(u,r)\,du=p_*\int\phi$. To see the last equality integrate the recurrence defect up to a large right endpoint. The lower boundary vanishes and the upper oriented intervals tend to $\mu p_*\int\phi$ by §3.2 and approximation by step weights. The reference scale for a fixed target can be translated by a constant without altering the Gaussian asymptotic.

Averaging as in (16), then squeezing the input as in §4.2, proves (16) for a fixed target with right side multiplied by $p_*$ and $s$ replaced by $L$. Conditional on a positive-density basin the multiplier becomes one. Summing the smooth local law over bounded standardized intervals gives the Gaussian with that same mass. The total finite mass tends to $p_*\int\phi$ for nonnegative $\phi$, so the tails are tight after conditioning. Sharp sampling follows by the same squeeze. This argument needs no bound on the time to a fixed target from all small inputs.

For $f(x)=1+\lfloor\log x\rfloor$, split $[1,X]$ at powers of two. On each of the top finitely many pieces the floor is constant with $\log f(x)=\log L+o(1)$. Use the interval version of (11) with $v=x/X$. A moving endpoint of an interval is allowed by a finite mesh and positive upper bounds for the strips between mesh points. The bottom octaves are negligible by the geometric majorant argument. Hence (11) holds for this single function with $s=L-\log L$ and the same $\Omega_h$. It supplies a counterexample to the proposed pure pointwise law even with a nondecreasing floor.

**[R]** A sharp-cutoff pointwise formula at an arbitrary fixed target does not follow just by applying the smooth squeeze to (17). That argument would need control of the profile of thin input strips. The fixed-target claims here concern smooth sampling, diverging windows, congruences and the central limit.


## 5. [P] Congruences with a quantitative rate

Let $F$ be a common-floor time or a fixed-target hitting time on its finite part. Write $s=\log(X/B)$ as above, with $B$ fixed large enough in the target case. Let $M$ be any mark of modulus at most one determined at landing, including the indicator of a subsequent basin. For fixed $m\ge2$, $0<j<m$ and every integer deadline $u$ (also $+\infty$),
$$
 \left|\mathbb E_{x\le X}{\bf1}_{F\le u,\ F<\infty}\,
 M\, e^{2\pi i j F/m}\right|\ll_m {1\over\log(2+s)}. \tag{18}
$$
The estimate uses no density assumption. We use an elementary logarithmic rate to avoid any external Diophantine estimate.

First work on $[2^t,2^{t+1})$ at distance $s=t-\log B$. Take $n=\lfloor s/4\rfloor$. Compare the expansions of the same test by (3) through $n$ and $n+p$ steps. For integers $p,q>0$ of size $\le s^{1/4}$, couple their odd counts as $k$ and $k+q$ with failure $O((p+q)/\sqrt s)$. Indeed convolve a binomial by the $p$ extra bits and use the unimodal translate bound. At success the two fresh input log scales differ by $\lambda q-p$, and the elapsed clocks differ by $d_*=ap+bq$. For $|\lambda q-p|\le1$ the normalized octave measures differ in variation by $O(|\lambda q-p|+2^{-s/2})$. Compare using the **same** residual integer on overlap. The changed deadline costs $O((1+d_*)/\sqrt s)$ by the atom bound of §4.1 at the fresh scale. All errors from (3) are $O_A(s^{1-A})$. Therefore the left-hand character average times $|1-e^{2\pi i j d_*/m}|$ is
$$
 \ll |\lambda q-p|+(1+p+q)/\sqrt s.
$$

Take consecutive continued-fraction convergents $p_i/q_i,p_{i+1}/q_{i+1}$ with $q_i\le Q<q_{i+1}$ and $Q=\lfloor(\log s)/20\rfloor$. Both errors are $\le1/Q$. Since $|2^{p_i}-3^{q_i}|\ge1$, the mean value theorem gives $|p_i-\lambda q_i|\gg 3^{-q_i}$. Thus $q_{i+1}\ll3^Q$ and both pairs fit the size cap for large $s$. Their determinant is a unit, so at least one of $ap+bq$ is nonzero modulo $m/\gcd(j,m)$, since $(a,b)$ is primitive. This proves (18) on the octave. Sum backwards from $X$, bounding the terms of distance below $s/2$ by their exponentially small mass. Subtraction gives the bound also on subintervals with comparable endpoints when normalized by $X$.

By finite Fourier inversion, for a common floor, each residue $r$ and real $w$,
$$
 \Pr\left({\tau_B^J-a_Js\over\sigma_J\sqrt s}\le w,\
               \tau_B^J\equiv r\bmod m\right)
 ={\Phi(w)\over m}
 +O_m\big(1/\log(2+s)+B^{-0.04}\big). \tag{19}
$$
This follows from (8), also at $w=+\infty$ with only finite hits counted. If $\log B=o(\sqrt L)$ the error with $L$ normalization gains $O((1+\log B)/\sqrt L)$. Normalization by $\log x$ follows by bracketing on octaves. The bit-length example has the same conclusions with $O_m(1/\log L+L^{-0.04}+(1+\log L)/\sqrt L)$ by summing over its octave pieces. In particular the limiting residue is uniform and independent of the standardized time.

For a fixed cycle vertex, taking $M=1$ in (18) gives the requested cancellation with denominator $X$. If the basin fraction is $p_X$, the count through $X$ in each residue divided by the full cutoff is $p_X/m+O_m(1/\log L)$. Upon division by $p_X$ the error is $O_m(1/(p_X\log L))$. Positive upper density alone only guarantees control on suitable subsequences. Sections 3.2 and Appendix B give a positive limit for each fixed cycle of $3x\pm1$. The conditional joint product limit follows from (18) and §4.4.

### 5.1 [P] Equal steps

Fix one target vertex on a cycle of least period $P$ for the chosen clock. Two basin starts meet at equal times if and only if their first times to **that vertex** agree modulo $P$. Sufficiency follows by waiting until the later hit. Necessity follows by advancing an equal-time meeting far enough that both have hit the target. It also covers a meeting in the incoming tree. A first entry time into an unmarked cycle would omit the entry phase.

For independent conditional draws write $\pi_r$ for the phase probabilities. Then
$$
 \Pr(\text{equal-step meeting})=\sum_r\pi_r^2
 ={1\over P}+\sum_r(\pi_r-1/P)^2
 ={1\over P}+O_P((p_X\log L)^{-2}). \tag{20}
$$
For the positive cycle through 1 the limits are $1/2,1/3,1$ respectively. For $U$ the probability is identically one. At the negative offset the period triples through $1,5,17$ are $(1,2,1),(3,5,2),(11,18,7)$. The cycle convention for the odd clock always starts at the odd part.

## 6. [R] The quantifier over all floor functions

A function of the initial integer may encode trajectory data. A sandwich by two common floors compares CDFs, but does not compare their residues. The following constructions are deterministic functions of a single integer once their parameters are chosen.

### 6.1 [P] Bias at any specified modulus and clock

Fix $m\ge2$ and $r$. On the octave $[2^j,2^{j+1})$ start with $H=j+1$. If the shortcut path reaches $\le H$ from above, let $y$ be its first landing, so $H/2<y\le H$. For $T,C$ use the mark $A=\{y\ {\rm even}\}$, and for $U$ use $A=\{y\ {\rm odd},\,T(y)\ {\rm even}\}$. For large $H$, lowering the floor to $y-1$ then adds exactly **one** chosen clock unit. Indeed for $U$ the next odd part is at most $(3y+1)/4<y$, and the landing is odd. For $T,C$ the next step halves. Define
$$
 f(x)=
 \begin{cases}
 y-1 & A\ \text{holds and }\tau_H^J(x)\equiv r-1\bmod m,\\
 H&\text{otherwise}.
 \end{cases}
$$
Use floor 1 on finitely many small octaves. This stays between $\lfloor H/2\rfloor$ and $H$ and satisfies both growth requirements. If a computable rule with a finite search is desired, require the initial hit by $K_0(j+1)$ shortcut steps and otherwise use $H$. This changes a set of density zero by (4).

By §4.1 the two marks have limiting masses $1/2$ and $1/4$ on a full octave. More explicitly the marked local law sums to the indicated fraction on expanding central windows by (16) and tightness from (8). Equation (18) makes the original residue uniform inside that mark. Therefore at $X=2^{j+1}-1$, summing the octaves,
$$
 \Pr(\tau_f^J\equiv r\bmod m)\longrightarrow
 \begin{cases}3/(2m)&J=T,C,\\5/(4m)&J=U.\end{cases} \tag{21}
$$
The original mass at $r$ remains and the selected mass at $r-1$ moves into it. This disproves both the universal modular and universal joint-product assertions.

### 6.2 [P] No universal subnormal window

Prescribe any integer $W(X)\to\infty$ with $W=o(\sqrt L)$. Take a subsequence $X_i$ of squares so rapidly increasing that the blocks $[\sqrt{X_i},X_i]$ are disjoint. On each block put $W=W(X_i)$, $H=2^{6W}$, $b'=2^W$ and $I=[\lfloor a_J L\rfloor,\lfloor a_J L\rfloor+W)$ using $L=\log X_i$. Set the floor to $b'$ if $\tau_H^J\in I$, and to $H$ otherwise. Off the blocks use the bit length. The required little-oh condition holds even at the lower ends of the blocks.

An output in $I$ now requires **both** common-floor times in $I$. From the first landing above $H/2$ it takes at least $5W$ shortcut steps to reach $b'$. This excludes $T,C$. For $U$ both hits in the window require at most $W$ ones in the first $4W$ shortcut bits after landing. This mark satisfies consequence 2 of §4.1. In fact at any compact range of $\log(X/H)$ with smooth input supported away from zero, first restrict landing to the first $R$ steps, with the omitted mass small by finite-horizon convergence as $R\to\infty$. At each possible landing time $i\le R$, ignore the landing condition and count just the next $4W$ bits. This costs at most a constant times
$$
 \Pr({\rm Bin}(4W,1/2)\le W)+O(2^{R+4W}/H)=o(1)
$$
for fixed $R$, by complete periods. Thus each marked atom is $o(L^{-1/2})$ at $X_i$. The omitted lower inputs cost $O(X_i^{-1/2})$. For all three clocks the resulting window mass is $o(W/\sqrt L)$ instead of asymptotic to $g_{\sigma_J}(0)W/\sqrt L$. A width-one version already fails by §4.3.

**[H]** For arbitrary functions with specified envelopes, (9) is a sufficient criterion. Whether its floor-power term can always be removed when the width dominates $1+\Delta_X$ is left open. For common growing floors (16) has no such term.


## 7. [P] Independent paths and the first descent through a floor

Let $\mathcal P_B(x)=\{T^i x:0\le i<\tau_B^T(x)\}$ with distinct vertices counted once. With independent uniform $x,y\le X$ write $p(v)=\Pr(v\in\mathcal P_B(x))$. Then for $B\ge2$,
$$
 \boxed{\ \sup_X\sup_{v>B}p(v)\ll B^{-0.04},\qquad
 \sup_X\Pr(\mathcal P_B(x)\cap\mathcal P_B(y)\ne\varnothing)
       \ll B^{-0.08}.\ } \tag{22}
$$
Take integral $B$ by rounding. Delete the empty paths from starts $\le B$ without renormalizing. Label all remaining starts by their first landing $z\in(B/2,B]$ or a cemetery symbol for a miss. A shared pre-floor vertex forces equal labels, since the future is deterministic. For finite hits the converse holds too, since the last vertex above the floor is $2z$ and an odd step cannot cross from above. Two misses need not meet.

For each octave with index $t>V=B^{1/1000}$ use the reduction of §3.1 for this label, with total variation error $O(B^{-2})$. It suffices to dominate the sublaw for $t\le V$. A partial octave intersecting the floor may simply be restricted after the count. The mass with time $>H=K_0(t+1)$ is $O(B^{-0.04})$. For a short first hit $z$ at step $i$ with $k$ odd inputs,
$$
 z=Qx\prod_{j<i,\ T^jx\ {\rm odd}}\left(1+{1\over3T^jx}\right),\quad
 Q=3^k2^{-i},\qquad 0\le z-Qx\le H/3.
$$
The last bound uses $1-\prod(1+a_j)^{-1}\le\sum a_j$ and $z\le B$. Thus $Q\asymp B/2^t$ for large $B$. For each $i$ only $O(1)$ values of $k$ fit. The interval for $x$ at fixed $(i,k,z)$ has length $O(H2^t/B)$, with the rounding term absorbed since $2^t>B/2$. Each finite good label has mass $O(H^2/B)=O(B^{-0.998})$.

Summing backwards over octaves, the sublaw is $g+e$ where $g$ is nonnegative with maximum $O(B^{-0.998})$, and the nonnegative exceptional part has mass $\|e\|_1\ll B^{-0.04}$. One can couple the finite approximating mixtures and put unmatched mass into $e$. A fixed vertex above $B$ determines its eventual label, proving the first estimate. The second follows from
$$
 \sum_z(g_z+e_z)^2\le 2\|g\|_\infty+\|e\|_1^2 .
$$
This argument uses the probability of a **first landing**, with a short-path count after descent in scale. A bound on the entire inverse tree at a fixed depth or an occupation law modulo a fixed integer would not give this conclusion by itself.

### 7.1 [P] What can be squared

For either full or pre-floor vertex sets, Tonelli gives
$$
 \mathbb E|\mathcal P_B(x)\cap\mathcal P_B(y)|=\sum_{v>B}p(v)^2
 \quad\text{in }[0,\infty]. \tag{23}
$$
For the full version intersect each full orbit with $(B,\infty)$ first. In particular the union bound is valid. For pre-floor paths the portion $B<v\le V'$ costs at most $(V'-B)O(B^{-0.08})$ for integral endpoints, and truncating to the first $N$ vertices costs at most $N$ times the meeting bound. If an unbounded orbit exists it has no repeats, hence eventually stays above each fixed $B$. Take a start on that suffix. Its diagonal pair already gives **infinite** pre-floor energy for all $X$ containing that start. Even eventual finiteness of the unrestricted energy for each sufficiently large $B$ would therefore rule out divergence.

There is a stronger uniform energy bound after deleting a small set of starts. For every $V=2^jB$ require that from first landing at $\le2V$ (including a start already there) the path reaches $\le V$ in $\le C V^{1/1000}$ more steps. Treat a missing upper landing as a failure as well. The failure probability is $O(V^{-0.04})$ because for $t\le V^{1/1000}$ use (4) at $V$, and for larger $t$ apply the same reduction as in §3.1 to this future test at $2V$ down to index $\le V^{1/1000}$. The retained mass is at least $1-O(B^{-0.04})$ by summing in $j$.

For retained starts let $p_j(v)$ be the unnormalized probability of visiting $v$ from this upper landing up to but excluding the lower one. These intervals partition the pre-floor time range, with empty intervals allowed. Their vertices need not be confined to a height band. Since $p_j(v)\ll V^{-0.04}$ by (22) at $V$, and $\sum_v p_j(v)\ll V^{0.001}$, Minkowski gives
$$
 \sum_v p_{\rm retained}(v)^2
 \le\left(\sum_{j\ge0}\|p_j\|_2\right)^2\ll B^{-0.039}.
 \tag{24}
$$
Equivalently the original sum is bounded by $2O(B^{-0.039})+2\epsilon\,\mathbb E[|\mathcal P_B(x)|{\bf1}_{\rm deleted}]$, where $\epsilon$ is the deleted fraction. The exceptional energy cannot be discarded merely because its probability is small.

**[H]** Decay of the untrimmed, unrestricted sum in (23) is not established here. The short-path argument proves (22) without requiring that stronger assertion.

### 7.2 [P] Excursions after landing

Write $M(A)=\sup_{u\le A,i\ge0}T^i(u)$, possibly infinite. If $M(A)<\infty$, a shared vertex above $M(A)$ must be pre-$A$ on both paths. Hence the all-time probability above any $B\ge M(A)$ is $O(A^{-0.08})$. Likewise the maximum full visitor fraction there is $O(A^{-0.04})$. If all positive orbits are bounded these bounds give the requested iterated limit, even uniformly in $X$.

Conversely suppose an orbit is unbounded. It contains an odd vertex $y$ prime to 3 with unbounded future, by taking an odd successor. By Appendix B a positive proportion $p_y$ of starts visits $y$. For every $B$ a fixed later vertex above $B$ has at least this limiting visitor mass. Thus the lower limit of the all-time pair probability is at least $p_y^2$ for **every** $B$. This proves the equivalence, also for the corresponding maximal visitor statement.

**[R]** A finite excursion refutes the replacement of $M(A)$ by $A$ in the inclusion. It does not refute the asymptotic all-time assertion. Also, a *uniform in $X$* bound on full visitor fractions can be affected by a single unbounded start at fixed $X$, independently of density.

## 8. [P] Exact tree law

Let $G_1$ consist of all positive shortcut inputs that reach 1. Delete the edge **out of** 1. Paths now end there and the first common vertex is their lowest common ancestor in this rooted tree. The two candidate children of $v$ are $2v$ and, when $v\equiv2\bmod3$, $(2v-1)/3$. Omit the latter at $v=2$ since it is 1. A vertex such as 40 is unary. This convention also handles an input already on the cycle.

Let $N_X=|G_1\cap[1,X]|$, $D_v$ the number of these inputs whose stopped path visits $v$, $s_v={\bf1}_{v\le X}$ for $v\in G_1$, and $E_v,O_v$ the two child counts with missing children of count zero. Then
$$
 D_v=s_v+E_v+O_v,\qquad
 W_v=D_v^2-E_v^2-O_v^2
 =2E_vO_v+s_v(2D_v-1). \tag{25}
$$
The last term counts the ordered pairs with at least one start at $v$. Thus $2E_vO_v/N_X^2$ alone is the finite cross-child probability. The exact first-meeting probability is $W_v/N_X^2$ conditional on the basin, or $W_v/\lfloor X\rfloor^2$ for the joint event including both basin memberships. The odd split is $O_v/D_v$ as requested, or $O_v/(D_v-s_v)$ conditional on arriving from a child, provided the denominator is positive.

Summing (25) through depth $<j$ leaves $N_X^2-\sum_{|v|=j}D_v^2$. Over the entire finite union of sampled paths it leaves $N_X^2$. In a pre-floor forest of **finite hits**, cut outgoing edges at the last pre-floor vertices. Sum the same identity over each component to get the squares of its root counts. For unrestricted truncations one can also use the first $j$ levels of any tree with arbitrary boundary masses. A nonlanding cycle cannot simply be treated as a finite rooted tree.

For each fixed $v$ on $G_1$, hitting $v$ has a natural frequency by §3.2 (the stopped and full vertex events can only differ for the cycle edge, with the finite exception of start 1). Write $\delta(v)=\lim D_v/N_X$. By Appendix B the denominator density is positive. Consequently $\delta(1)=1$, $\delta(v)=\delta(E)+\delta(O)$ in child notation. Unconditionally normalized frequencies instead have root mass $p_1$. The finite-level identities pass to the limit without exchanging an infinite sum and a limit.

To exclude a boundary atom fix $A$ and take the finite maximum $M_1(A)$ of all forward iterates from $G_1\cap[1,A]$. Every basin visitor of $v>M_1(A)$ is pre-$A$ there, so (22) gives $\delta(v)\ll A^{-0.04}/p_1$. Hence $\delta(v)\to0$ as the numerical vertex tends to infinity. The minimum numerical vertex at depth $j$ tends to infinity, since each finite set occupies bounded depths. The residual sum of squares is bounded by the maximum mass on that level times the level mass one. It tends to zero. We conclude
$$
 \boxed{\quad\sum_{\substack{v\in G_1,\ v\equiv2\ (3)\\v\ne2}}
 2\delta(2v)\delta((2v-1)/3)=1.\quad} \tag{26}
$$
With unconditioned densities the right side is $p_1^2$. Pointwise convergence of (25) and total limiting mass one give tightness and convergence in total variation on this countable set. The limiting branching probability at a node of positive mass is the child-to-parent mass ratio for one path, and separation of two paths conditional on both reaching it has probability twice the product of the two ratios. No universal split ratio is implied. The same finite argument works at a designated root in a negative-offset basin, with possible odd child $(2v+1)/3$ and with the chosen root's outgoing edge deleted.

**[R]** Absence of high *individual* masses by itself would not control the sum of squares over every height of a general tree. The level mass identity is what allows passage to (26). A pair of consecutive inputs and two independent inputs have different laws.


## Appendix A. [P] Clock-marked ternary smoothing

Here the geometric variables are independent, in reverse order as in §2.1. Write $P_j$ for averaging a density over the lifts of its residue modulo $3^j$. All norms in a finite ring use uniform probability. For fixed $A,C>0$, integers $p\ge1,\ 0\le k\le C\sqrt p$ and $1\le j\le p$, we prove
$$
 \sum_w\|H_{p+k,p,w}-P_j H_{p+k,p,w}\|_1\ll_{A,C} j^{-A}.
 \tag{27}
$$
Only $k=1,j=p$ is needed in (3). The extended range is used in Appendix B.

### A.1 [P] Unit characters

Let $r=p+k$, $\chi_r(y)=\exp(2\pi i(y\bmod3^r)/3^r)$, and $t$ be any unit modulo 3. Let $\mathcal D$ record consecutive disjoint pair sums and any last singleton. We show
$$
 \mathbb E\,|\mathbb E(\chi_r(tY_p)\mid\mathcal D)|\ll_{A,C}p^{-A}.
 \tag{28}
$$
Given the sums, the internal splits are independent uniform positive compositions. The second term of each pair is fixed and so is the entering frequency for the next pair. At the start of pair $i+1$ the balanced representative is $t_i=t2^{-A_{2i}}$ modulo $3^R$, $R=r-2i$. If the sum is 3, the two first terms have phase difference $t_i/4$ in that ring. Its normalized distance from zero on the circle is at least $|t_i|/(4\cdot3^R)$ by multiplying by four. Hence for $|t_i|\ge\eta3^R$ the conditional modulus costs a factor at most $\cos(\pi\eta/4)<1$. Other factors are at most one. These bounds depend only on pair sums.

We prove that for any $\epsilon>0$ the expected product of these bounds over $\lfloor15R/32\rfloor$ available pairs, starting with any unit at sufficiently large remaining conductor exponent $R$, is below $\epsilon$. Constants may depend on $\epsilon$. Write that balanced unit as $2^s u$ with $u$ odd, $0\le s<\lambda R$. Generate the gaps by waiting for successive heads in independent fair flips.

For large $s$ inspect a fixed window of $W$ flips **after** the first $s$. Except on a set of probability $o_s(1)$, the number $H$ of heads in the first $s$ flips is $\le .54s$. Thus all pairs to be inspected fit within $\lfloor9R/20\rfloor$ pairs, since $.54\lambda<.9$ and $W$ is fixed. Skip the first five window flips, then partition the rest into disjoint groups of five. With probability $1-O(1/W)$ at least $W/500$ groups are $11011$ by binomial variance. In each such group choose the first or second head so its index since the test began is even. It is followed by two gaps summing to 3. The choice depends only on the window and $H\bmod2$, and the selected pairs are distinct.

For a chosen head at window position $j\ge6$, write $2l=H+\#\{\text{heads through position }j\text{ in the window}\}$. Since $A_{2l}=s+j$ in this test, the new balanced unit $t''$ satisfies
$$
 2^j t''=u+z3^{R-2l},\qquad z\equiv-u\,9^l3^{-R}\pmod {2^j}.
$$
Indeed the entering unit has been multiplied by $2^{-s-j}$ modulo the remaining power of three. The difference of $t''/3^{R-2l}$ from $z/2^j$ has size at most $2^{-s-j}3^{.54s+W}=o_s(1)$. For fixed $W$ the distribution of $H$ modulo $2^{W+1}$ tends in variation to uniform because every nonconstant Fourier factor $((1+e^{2\pi i a/2^{W+1}})/2)^s$ tends to zero. Conditional on parity in this uniform comparison, $\lfloor H/2\rfloor$ is uniform modulo $2^W$. Since $v_2(9^{2^a}-1)=3+a$ by factoring successive squares, the powers of 9 fill $1\bmod8$ uniformly modulo $2^W$. For the given window and parity, $l-\lfloor H/2\rfloor$ is fixed. Thus $z$ modulo $2^j$ is uniform on one odd class modulo 8. The fraction with $\|z/2^j\|_{\mathbb R/\mathbb Z}<2\eta$ is $O(\eta+2^{-j})$.

Summing over positions and using Markov, the chance of at least $W/1000$ small positions is $O(\eta+1/W)+o_s(1)$. The low-bit comparison is unconditional on the count bound $H\le.54s$, whose exception was charged separately. The test may use the full flips to diagnose factors since the product being averaged is itself a function of the pair sums. Choose $\eta<1/100$ small, then $W$ large enough also to make $\cos(\pi\eta/4)^{W/1000}$ small, then $s_0$ large. The expected product on the long test for $s\ge s_0$ is below $\epsilon/3$.

For $s<s_0$ use $s_0+2$ pairs. With fixed positive probability all sums are 3. While the entering representative is small and divisible by 8, the next is literally its quotient by 8 (the new modulus is divided by 9). If it is small and indivisible by 8, the next normalized magnitude is at least $(1-9\eta)/8>\eta$. Consequently some pair pays the fixed factor. This gives a uniform expectation $\le\rho<1$. Try at most a fixed number $N$ of such short tests with $\rho^N<\epsilon/3$, switching to one long test on first seeing $s\ge s_0$. Future sums after any completed test are fresh. The expected product on branches taking only short tests is at most $\rho^N$, and branches switching to the long test cost in aggregate at most $\epsilon/3$. The fixed short-test overhead fits in the difference between $15R/32$ and $9R/20$ for large $R$.

Finally iterate at **deterministic** cuts of $\lfloor15R/32\rfloor$ pairs while $R$ exceeds both the fixed threshold and $32(k+1)$. The new exponent lies in $[R/16,R/16+2]$, still at least $k$, so the pairs fit among the $R-k$ remaining gaps. The excess $k$ stays fixed and the new frequency is a unit. At least $\frac12\log_{16}p-O_{C,\epsilon}(1)$ cuts are possible. Choosing $\epsilon$ sufficiently small proves (28), with constants uniform in the frequency. In particular the sum over total clocks of the absolute unnormalized marked Fourier coefficients is bounded by (28), by conditioning on $\mathcal D$.

### A.2 [P] From Fourier decay to a summed variation estimate

First subtract only $P_{r-1}$. Split off the last $l=\lfloor p/12\rfloor$ gaps, leaving $a=p-l$. On this head keep clocks $1.8a\le v\le3a$ and $Y_a\le p^J$. The removed mass is $O(e^{-ca}+p^{1-J})$ by the geometric generating function and $\mathbb E Y_a=a/3$, since $\mathbb E 2^{-G}=1/3$. At fixed $v$ the integers $2^vY_a$ are distinct. Subtract $3^{a-1}$ and read the last gap from the binary valuation, divide it out and iterate, using $v$ for the first gap. All lie in $[0,2^v p^J]$. Counting in one residue modulo $3^r$ bounds the normalized marked head density by $p^J+3^r2^{-v}\le p^J+1$ for large $p$, since $1.8(11/12)>\lambda$. Its $L^2$ norm is at most $(p^J+1)^{1/2}$.

At each pair of clocks the sum $Y_a+3^a2^{-v}Y_l'$ is a convolution. Subtracting $P_{r-1}$ leaves just unit frequencies. There the tail Fourier multiplier has conductor exponent $l+k$ and is smaller than every inverse power of $p$ by (28), with the constant in $k\ll\sqrt l$ adjusted. Parseval and $L^1\le L^2$ suffice. Up to total clock $3p$ there are $O(p^2)$ clock pairs, and the remainder is exponentially small. First choose $J$, then the saving in (28). Removed mass costs at most twice its mass under subtraction.

To telescope, at precision $r'\le p$ only the first $r'$ gaps affect the residue. The remaining clock convolves the family of marked differences by a probability distribution on the clock index. The triangle inequality and summation over that index contract its summed norm. Apply the preceding single-level estimate with length $r'$ and excess zero. At $p<r'\le p+k$ use length $p$ and excess $r'-p$. Summing these bounds with two extra powers proves (27).

## Appendix B. [P] Positivity for every fixed cycle

We prove positive natural frequency of hitting any fixed odd $y$ prime to three for $d=\pm1$. The proof uses (27) beyond the single extra trit. This part is independent of the modular cancellation and of the pre-floor bound.

### B.1 [P] A minorant valid on every lift

Let $h_0$ here be a large integer parameter, denoted by $h$ locally. Set $n=101h^2$, $p=101h$ and $0\le K\le202h$. We construct nonnegative functions $g_w$ modulo $3^p$, supported on units and $1.8n\le w\le3n$, such that
$$
 \sum_w\langle g_w\rangle\ge1-O(h^{-6}),\qquad
 g_w(z\bmod3^p)\le 3^{n+K}2^{-w}
  \#\{\mathbf e:A_n=w,\ Y_n\le n^{10},\
                    Y_n=z\bmod3^{n+K}\} \tag{29}
$$
for **every** lift $z$ and every clock. Brackets denote uniform mean. The minorant can be chosen simultaneously for all the indicated $K$.

For a prefix $u$ of length $l$ and clock $v$, transport a density $f$ from precision $q$ to $l+q$ by placing $Q_u f(y')$ at $Y_u+Q_u y'$, with $Q_u=3^l2^{-v}$. This is injective on residues of $y'$, composes under concatenation, commutes with lifting, and multiplies the mean by $2^{-v}$. For prefixes with $Y_u\le F,\ Q_u\le\omega$, the sum of the transports of clock-dependent $f_v$ has sup norm bounded by
$$
 (F+3^q\omega)\sum_v\langle |f_v|\rangle . \tag{30}
$$
For fixed output, $v,y'$, the distinct integers $2^vY_u$ lie in a single class modulo $3^{l+q}$ in an interval of length $2^vF$. Multiplication of the count by $Q_u$ and summation gives (30).

Start with length $100h$ prefixes of clock in $[1.8l,3l]$ and offset $\le h^{10}$. Append blocks of $h$ gaps with clocks in $[1.8h,3h]$ until $l=100h^2$. For each current prefix use the remaining $n-l$ unrestricted gaps at precision $h$, with the remaining clock, and sum the transports. Retain only central total clocks. The initial family is at precision $101h$, has mass $1-O(h^{-9})$ by Markov and exponential tails, and is independent of $K$. Every allowed prefix has $Q_u\le2^{-l/5}$ and offset $\le h^{10}+1$, since subsequent block offsets are at most $2^h$ before multiplication by the preceding prefix factor.

To extend, first refine the remaining distribution from $h$ to $2h$ digits, then remove words with noncentral next block. The sum over residual clocks of absolute mean changes is $O_A(h^{-A})$ by (27) and the exponential tail. For each fixed total clock, prefix clocks give distinct residual clocks. Thus (30) charges **both** errors in sup norm by $(h^{10}+2)O_A(h^{-A})$, using $3^{2h}2^{-20h}<1$. Splitting off the new block now gives exactly the next family. At the last stage refine the remaining $h^2$ gaps from $h$ digits to $h^2+K$. Use (27) with $K\le202\sqrt{h^2}$ and (30) with $3^{h^2+K}2^{-20h^2}<1$ for large $h$. Even a full last offset $2^{h^2}$ is harmless after multiplication by $2^{-20h^2}$. Thus the final transported family is bounded by the right side of (29). Subtract a uniform upper bound on accumulated sup errors per clock from the initial family and take positive parts. There are $O(h)$ stages and $O(h^2)$ clocks. Taking $A$ sufficiently large proves (29), uniformly for all $K$. Unit support follows from the first trit.

### B.2 [P] Iterating the minorant in the reverse tree

If a parent $v$ and an inverse endpoint $x$ obey $v=Qx+dY$, then prescribing $x\equiv a\bmod3^K$ amounts to $Y\equiv d^{-1}(v-Qa)\bmod3^{n+K}$. For integral odd parents reduction through successive trits gives integral odd predecessors. In weight $Q$, (29) gives at least $3^{-K}g_w(d^{-1}v)$ to each child cell for clock $w$, because $n\ge p$. Thin each cell fractionally to equality. We check positivity of intermediate integers below.

Choose a sufficiently large initial $h_0$ and lengths $n_j=4^j n_0$, $n_0=101h_0^2$. Use successive scales $0,\dots,J$, each repeated from $H=100$ to $5H$ times. Each block requests the next block's coarse precision, at most $202h$ for current parameter $h$, and the last requests zero. The sums of lengths fill every sufficiently large multiple of $n_0$. Indeed the attainable sums in units $n_0$ at a fixed last index $J$ fill the integer interval $[H(4^{J+1}-1)/3,5H(4^{J+1}-1)/3]$ by induction using overlapping translates by $4^J$, and these intervals overlap for successive $J$. The sum of deficits from (29), including repeats, can be made below $1/4$.

Start at a fixed inverse odd predecessor $M=(2^e y-d)/3$ with $d^{-1}M$ maximizing $\sum_w g_w$ at the initial precision. Its value there is at least $1/2$. Such $M$ can be arbitrarily large because $2$ generates the units modulo $3^{p+1}$ by $v_3(4^j-1)=1+v_3(j)$, and $d+3M$ is a unit. The initial prescription is the same for every schedule.

Over any partial expansion from $M$ the total offset is at most
$$
 5H\left(n_0^{10}+\sum_{j\ge1}n_j^{10}2^{-Hn_j/20}\right).
$$
All block offsets are positive before multiplication by $d$, and a partial offset is bounded by its completed offset. A complete multiplier is $\le2^{-n_j/5}$, and a partial multiplier within a block is $\le2^{n_j}$. Thus the accumulated multiplier is at most $2^{n_0}$ at the first scale and $2^{n_j-Hn_j/20}$ later. Take $M$ so large that $(M-dY)/Q>y$ at every such prefix. This also keeps all intermediate inverse steps positive. Between odd states the forward path cannot hit the odd target earlier.

The first block has retained total weight at least $1/2$. The equal weights across the requested cells make each next factor exactly its mean mass. The product is at least $1/4$. At total length $n$ from $M$, the starts satisfy $x\le2M\,2^{3n}$ and $1/x\ge Q/(2M)$. Distinct selected paths give distinct starts within a depth by deterministic forward evolution, and between depths by first hit of $y$. Use one schedule per depth. Summing reciprocal masses to $X$ therefore gives $\gg_y\ln X$. A zero natural frequency would give $o(\ln X)$ by partial summation, contradicting this estimate. Section 3.2 gives existence. Each cycle has an odd successor prime to three, proving the promised positivity. This proof gives no useful uniform lower constant as the target varies.


## Appendix C. [C] Exact computational evidence

The reproducible entry point is `bash replay.sh`. Both sources compile as C11 with `gcc -O2 -Wall -Wextra -Werror -std=c11` and `-lm`. The shell imposes a 240000 KiB virtual-memory ceiling, a 12-second timeout on each executable and Python check, and a 15-second total gate. Counts and all proof checks use integer or rational arithmetic. Run the package in a writable directory. The replay streams the full split table through a digest check. To save its approximately 244 MB after compiling, run `(ulimit -v 240000 && timeout 12s ./tree --full && sha256sum -c spectrum.sha256)` in the same directory.

**[C] Sampling.** The clock census covers $[1,10^6]$ exhaustively. In each deep octave $[2^b,2^{b+1})$ for $b=30,40$ it uses 131072 deterministic draws from the high $b$ bits of successive SplitMix64 outputs starting at state zero, plus $2^b$. Each octave resets the state. Identical draws, if present, count with multiplicity. The deep results are exact **sample** counts. They do not enumerate either full octave. The positive-offset study tests the bit-length floor and the fixed target 1 separately. The negative-offset controls use first hits of the named targets. The shortcut traversal records both duration and odd departures. Direct checks on 2222 records independently follow each of the three maps. A missed target, excessive path length or arithmetic overflow in the checked operations would stop the census.

**[C] Numerical enclosures.** Files `clock_hist.tsv` and `clock_local.tsv` give positive histogram bins and the complete pointwise comparison including gaps. The discrepancy is
$$
 \sup_{k\in\mathbb Z}\left|\sqrt Z\,n_k/N-g_{\sigma_J}((k-a_J Z)/\sqrt Z)\right|.
$$
The clock checker encloses $\pi$ by Machin's formula with alternating-series bounds, logarithms by the odd-power expansion of $2\operatorname{atanh}$ after binary normalization, and roots by integer square root. It encloses $e^{-x}$ by reducing $x$ by $2^{80}$ and squaring the bounds $1-y$ and $1-y+y^2/2$ outward 80 times, using $e^{-x}\le2^{-100}$ at $x\ge100$. Dyadic working precision is 160 bits. Both adjacent exterior bins are checked and monotonicity outside them is verified using the location of the normal center. The reported witness attains the maximal lower bound and the upper endpoint covers every bin.

**[C] Tree enumeration.** Forward discovery stores the union of trajectories in a bit set and an overflow table, with no discarded high vertices. Reverse traversal of the cut trees produces the three positive-offset ranges in one pass. Their combined support has 15909301 vertices, with peak 30171305459816. The negative-offset union through two million has 3181526 vertices. A second forward census through two million checks the incoming edges at every visited vertex up to 10000, the phase counts for both signs and the first crossings of four floors. Each finite tree checks (25), total pair conservation and the endpoint correction against a separate depth sum. For the largest range the conservative bound $2049(10^7)^2$ on the sum of squares follows from the checked depth bound and $D_v^2\le X D_v$. No pair loop of quadratic size is needed.

**[C] File conventions.** In `tree_full.tsv` the 9687496 data rows index visited potential split vertices in the largest union for each sign. Columns `e1,o1,e2,o2,e10,o10` are the child counts by cutoff in millions. Only the middle two columns apply at the negative offset. For a given range recover $D_v$ by (25) including the start indicator. Missing potential vertices have zero sampled mass. The smaller `splits.tsv` spells out exact fractions for the visited potential splits up to 10000. The two rankings are stored separately. All pair probabilities below concern independent ordered draws including the diagonal.

### C.1 [C] Residues and equal steps

The following counts are for all one million positive-offset starts. The vector runs from residue zero to $m-1$. The moving floor is the input bit length. The two deep samples and the negative-offset controls have the same full vectors in `clock_mod.tsv`.

| Clock | $m$ | To 1 | To bit length |
|---|---|---|---|
| T | 2 | 499388,500612 | 498812,501188 |
| T | 3 | 332875,335143,331982 | 334862,331438,333700 |
| T | 4 | 245259,250988,254129,249624 | 247064,252450,251748,248738 |
| T | 5 | 201929,198971,201493,199037,198570 | 199818,203362,197754,199502,199564 |
| T | 6 | 166251,167590,165584,166624,167553,166398 | 165833,165787,167328,169029,165651,166372 |
| T | 7 | 143169,142412,140862,142915,141476,145071,144095 | 143257,143057,144198,142001,142426,142220,142841 |
| C | 2 | 498896,501104 | 498477,501523 |
| C | 3 | 332858,333314,333828 | 332805,333793,333402 |
| C | 4 | 248603,252353,250293,248751 | 251260,251512,247217,250011 |
| C | 5 | 198897,200282,201630,195897,203294 | 200979,196939,203344,200273,198465 |
| C | 6 | 166389,166526,165719,166469,166788,168109 | 166141,170938,169481,166664,162855,163921 |
| C | 7 | 143179,142683,144470,141335,142631,141877,143825 | 141198,145294,141907,143320,143927,142363,141991 |
| U | 2 | 496160,503840 | 503145,496855 |
| U | 3 | 337168,335745,327087 | 332132,334773,333095 |
| U | 4 | 240036,248725,256124,255115 | 249267,252585,253878,244270 |
| U | 5 | 195030,204044,194918,203281,202727 | 196386,199666,201889,198026,204033 |
| U | 6 | 165973,159121,153563,171195,176624,173524 | 164623,159090,162839,167509,175683,170256 |
| U | 7 | 140234,146499,140696,143594,143519,141016,144442 | 140545,146833,140265,145092,140496,143745,143024 |

Equal-step numerators use independent draws with replacement within the indicated sample. The denominator in each row is $N^2$. For the three negative-offset rows the sample is the indicated basin among the first million. Different basins cannot have a common vertex.

| Offset | Range or exponent | Root | $N$ | $T$ | $C$ | $U$ |
|---|---|---|---|---|---|---|
| 1 | million | 1 | 1000000 | 500000749088 | 333333804344 | 1000000000000 |
| 1 | 30 | 1 | 131072 | 8590021954 | 5726777402 | 17179869184 |
| 1 | 40 | 1 | 131072 | 8590357792 | 5726846106 | 17179869184 |
| -1 | million | 1 | 327679 | 107373527041 | 53686936981 | 107373527041 |
| -1 | million | 5 | 323351 | 34852168531 | 20923082823 | 52277979301 |
| -1 | million | 17 | 348970 | 11311965118 | 7486070408 | 17447014310 |

On the complete octave $[2^{14},2^{15})$, applying §6.1 with $H=15$, $m=2$, $r=0$ increased the numbers of even times as follows. These are finite examples, with no assumed convergence rate.

| Clock | Before | Added | After |
|---|---|---|---|
| T | 7989 | 6073 | 14062 |
| C | 8195 | 5874 | 14069 |
| U | 8176 | 270 | 8446 |

### C.2 [C] Gaussian discrepancies at single integers

Each cell lists a witness clock and an enclosing interval in units of $10^{-12}$ for the supremum of the absolute discrepancy on the $\sqrt Z$ scale. Here $Z=L-\log B_*$, with $L=\log 10^6$ or the left octave exponent. Reference 1 uses the requested unshifted Gaussian. References 20, 31 and 41 are representative bit lengths. Each reference changes both the center and the variance. The observed histogram is unchanged.

| Range | Target | $B_*$ | $T$ | $C$ | $U$ |
|---|---|---|---|---|---|
| million | 1 | 1 | 50 · [39418372439, 39418372440] | 82 · [34326450101, 34326450102] | 19 · [49065426665, 49065426666] |
| million | bits | 1 | 41 · [49056100778, 49056100779] | 75 · [38704838947, 38704838948] | 18 · [56634357335, 56634357336] |
| million | bits | 20 | 41 · [29784892318, 29784892319] | 163 · [31512224731, 31512224732] | 38 · [31815523159, 31815523160] |
| 30 | 1 | 1 | 144 · [47585449315, 47585449316] | 194 · [62200852082, 62200852083] | 46 · [28205450930, 28205450931] |
| 30 | bits | 1 | 91 · [54463187646, 54463187647] | 132 · [63204270696, 63204270697] | 41 · [36457455041, 36457455042] |
| 30 | bits | 31 | 91 · [34735829385, 34735829386] | 132 · [49211580570, 49211580571] | 41 · [14034370946, 14034370947] |
| 40 | 1 | 1 | 179 · [50490571769, 50490571770] | 266 · [68351445899, 68351445900] | 87 · [28857570215, 28857570216] |
| 40 | bits | 1 | 134 · [49712827681, 49712827682] | 214 · [61396724129, 61396724130] | 62 · [35808850128, 35808850129] |
| 40 | bits | 41 | 145 · [32643910101, 32643910102] | 214 · [49413765914, 49413765915] | 59 · [15386976864, 15386976865] |

### C.3 [C] Pre-floor and all-time overlap

Here $X=2\,000\,000$. Divide the pair counts and sums of squares by $4\cdot10^{12}$, and the maximum count by $X$. The first square sum counts distinct shared vertices before the floor. The second counts all distinct shared vertices above it.

| $B$ | Pre pairs | Pre squares | Maximizer | Max count | All pairs | All squares | Pre visits to 4616 |
|---|---|---|---|---|---|---|---|
| 10 | 2394384913482 | 38926293229665 | 20 | 1494552 | 3533666494712 | 42456685567825 | 788034 |
| 100 | 213729334914 | 2757579449368 | 122 | 255442 | 847482606389 | 26174031886614 | 219116 |
| 1000 | 24482523226 | 311545828373 | 1802 | 42091 | 702232680549 | 7067076354722 | 1784 |
| 10000 | 2304145040 | 29429521989 | 10696 | 4962 | 13962177050 | 157315264873 | 0 |

The shortcut trajectory from 27 has maximum $T^{45}(27)=4616$ and reaches 1 after 70 steps. At $B=100$ the pre-floor paths of 108 and 164 are disjoint singletons. The paths go through $54,27,41$ and $82,41$ respectively, then both see 4616. Through two million, only 17 starts visit 27, while 788034 visit 4616. A vertex divisible by 3 has only its doubling chain as predecessors.

### C.4 [C] Split ratios and the leading first meetings

The denominator of $\delta_X(v)$ in this table is $X$ since every sampled positive-offset start reaches 1. The ratio column is the odd-child count divided by the parent count, including the parent start. A zero child count is literal. Vertex 40 has no odd child.

| $X$ | $v$ | Even child | Odd child | Parent | Ratio |
|---|---|---|---|---|---|
| 1000000 | 8 | 62285 | 937711 | 999997 | 937711/999997 |
| 1000000 | 20 | 462994 | 474695 | 937690 | 474695/937690 |
| 1000000 | 26 | 15197 | 459496 | 474694 | 459496/474694 |
| 1000000 | 32 | 62267 | 16 | 62284 | 16/62284 |
| 1000000 | 80 | 6465 | 456527 | 462993 | 456527/462993 |
| 2000000 | 8 | 124282 | 1875714 | 1999997 | 1875714/1999997 |
| 2000000 | 20 | 925638 | 950053 | 1875692 | 950053/1875692 |
| 2000000 | 26 | 30171 | 919880 | 950052 | 919880/950052 |
| 2000000 | 32 | 124263 | 17 | 124281 | 17/124281 |
| 2000000 | 80 | 12852 | 912784 | 925637 | 912784/925637 |
| 10000000 | 8 | 620919 | 9379077 | 9999997 | 9379077/9999997 |
| 10000000 | 20 | 4623225 | 4755827 | 9379053 | 4755827/9379053 |
| 10000000 | 26 | 150304 | 4605521 | 4755826 | 4605521/4755826 |
| 10000000 | 32 | 620898 | 19 | 620918 | 19/620918 |
| 10000000 | 80 | 63963 | 4559260 | 4623224 | 4559260/4623224 |

At 8 the odd branch is 5 and the even branch is 16. The top 20 at two million have the same order by cross-child mass and by inclusive first meeting. Divide the last two columns by $4\cdot10^{12}$.

| Rank | Vertex | Even | Odd | Parent | Cross pairs | First pairs |
|---|---|---|---|---|---|---|
| 1 | 20 | 925638 | 950053 | 1875692 | 1758810317628 | 1758814069011 |
| 2 | 8 | 124282 | 1875714 | 1999997 | 466234974696 | 466238974689 |
| 3 | 11 | 507373 | 381140 | 888514 | 386760290440 | 386762067467 |
| 4 | 182 | 157538 | 411378 | 568917 | 129615334728 | 129616472561 |
| 5 | 29 | 118387 | 357943 | 476331 | 84751595882 | 84752548543 |
| 6 | 911 | 735677 | 50572 | 786250 | 74409314488 | 74410886987 |
| 7 | 92 | 43563 | 824376 | 867940 | 71824583376 | 71826319255 |
| 8 | 47 | 189633 | 186099 | 375733 | 70581023334 | 70581774799 |
| 9 | 35 | 33711 | 867960 | 901672 | 58519599120 | 58521402463 |
| 10 | 17 | 31365 | 888514 | 919880 | 55736483220 | 55738322979 |
| 11 | 26 | 30171 | 919880 | 950052 | 55507398960 | 55509299063 |
| 12 | 425 | 31801 | 687795 | 719597 | 43745137590 | 43746576783 |
| 13 | 74 | 72650 | 277495 | 350146 | 40320023500 | 40320723791 |
| 14 | 38 | 290006 | 67935 | 357942 | 39403115220 | 39403831103 |
| 15 | 1154 | 788035 | 24615 | 812651 | 38794963050 | 38796588351 |
| 16 | 65 | 135356 | 137712 | 273069 | 37280290944 | 37280837081 |
| 17 | 137 | 32697 | 568918 | 601616 | 37203823692 | 37205026923 |
| 18 | 101 | 90414 | 194981 | 285396 | 35258024268 | 35258595059 |
| 19 | 44 | 31040 | 476331 | 507372 | 29570628480 | 29571643223 |
| 20 | 155 | 20506 | 611457 | 631964 | 25077074484 | 25078338411 |

The negative-offset comparison cuts the edge out of each listed target. Each row gives the leading hub, with denominator $N^2$ within the basin or $4\cdot10^{12}$ for the joint event in all pairs. The full rankings at all three positive cutoffs and for each control basin appear in `tree_hubs.tsv`.

| Root | $N$ | Vertex | Even | Odd | Cross pairs | First pairs |
|---|---|---|---|---|---|---|
| 1 | 654579 | 16 | 387868 | 266686 | 206877930896 | 206879240005 |
| 5 | 648087 | 10 | 112552 | 535533 | 120550620432 | 120551916603 |
| 17 | 697334 | 61 | 393487 | 196374 | 154541232276 | 154542411999 |

### C.5 [C] Verification boundary

The replay tests both signs, complete parity periods through length 12, 8190 reversed first-crossing cases, exact killed-walk distributions at three rational height ratios, fixed-clock uniqueness of reversed offsets, inverse lifts, the dyadic and ternary orders used in the smoothing proof, the entropy margin, deterministic renewal inversion on rational scales, binomial translate inequalities, adjacent-convergent congruences, threshold selection, and direct ordered-pair enumeration on four small forests. It regenerates the numerical tables, checks the report's embedded tables against them and verifies file digests. The C paths also check branch and endpoint mass separately at every visited vertex.

**[R]** These are reproducible finite tests of the algebra and computations. In particular they cannot verify a decay estimate for every conductor, passage to an infinite limit, basin positivity or the truth of a universal conjecture. The local results depend on the uniform replacement (3) and the summed derivative estimate (12). The unconditional pre-floor result uses (3) and (5), independently of positivity. The unconditional interpretation of the basin-normalized conclusions also uses Appendix B.

**[H]** Whether every positive orbit is bounded and whether every positive orbit reaches 1 remain open here.

