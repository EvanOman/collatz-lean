# Stage-2 Certified Dossier #32 — Coalescence of Shifted Orbits and the Entire Dynamics of the Canonical Extensions (Continents 131–132)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA` (Stage-1 Wave 116A + Cross-Model Hostile Referee Certification Wave 128, errata `E1–E7` absorbed).** Paper mathematics with an exact and interval-certified computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **External dependency map (`[R]`):**
> - **(D8)** Dossier #8, [`weighted-protected-inverse-tree.md`](./weighted-protected-inverse-tree.md), Theorem 1 (weighted first-landing protection, empty marks): lower natural density \(\ge c/L\) for odd sources first landing at a fixed odd 3-unit \(y\le L\), for \(d=1,-1,5\). Source of \(p>0\) in §5. Its Step F cites Petojević–Tamura (2026 preprint, not independently checked there); the fixed-shift coalescence needed in that step is proved here in §2 (\(p_{3,d}(2|d|)=1\)), so for the present use the input reduces to Tao, Proposition 1.14 (Stage 2, `M1`).
> - **(D21)** Dossier #21, [`rotating-local-limit-and-fusion-graphs.md`](./rotating-local-limit-and-fusion-graphs.md), Theorem 109.2 (marked scalar renewal, eq. (1)), the marked top-digit estimate of §3.1, and §§4.1–4.2 (existence of the basin density and the hitting-time CLT). **The existence of the basin density there carries an external-review recommendation** (see the dependency map of [Dossier #30](./canonical-wraps-and-rational-denominators.md)). It is used by §5, by the *conditional* form of (13a), and by every statement of §§5.1–5.3 (erratum `E1`).
> - **(Tao)** T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, [arXiv:1909.03562](https://arxiv.org/pdf/1909.03562#page=35): Proposition 1.14, §7.1, Lemma 7.2 and Proposition 7.3, (7.7)–(7.10). Enters only through (D8), (D21) and Appendix A.
> - **(LR)** N. Lygeros and O. Rozier, *Dynamique du problème 3x+1 sur la droite réelle*, [arXiv:1402.1979](https://arxiv.org/abs/1402.1979): Lemma 2.4 (p. 5, invariant right tubes \(a=7/2\)), Theorem 3.3 and **Corollary 3.4** (Conjecture 3.2 — every odd crest \(c_n\), \(n\ge7\), is attracted to \(\{1,2\}\) — is logically equivalent to the \(3x+1\) problem). Priority for the crest–integer equivalence of §10.3 belongs there (erratum `E4`).
> - **(Ch)** M. Chamberland, *A continuous extension of the 3x+1 problem to the real line*, Dynam. Contin. Discrete Impuls. Systems **2** (1996), 495–509 (the map \(F_1\); immediate-basin capture of integer cycles, as credited in (LR)).
> - **(PRW)** Prochorov–Rempe–Waterman, *Absence of bounded-orbit wandering domains*, [arXiv:2609.28279](https://arxiv.org/abs/2609.28279) (2026 preprint). Optional; used only in the remark after (23).
> - **(PT)** Petojević–Tamura, [arXiv:2611.39424](https://arxiv.org/pdf/2611.39424#page=105), and Leen, [doi:10.5281/zenodo.23268751](https://doi.org/10.5281/zenodo.23268751): attribution only; no input of this dossier depends on them.
> - **(MPFR)** GNU MPFR 4.2 correct rounding, including `mpfr_cospi`, for the certificates of §11.
> - **(M)** Meta-barrier catalogue: Theorem M and F0–F6 in [`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md), F9 in [`../autopsies/wave82-thmh-cert-and-c46-w8-kill.md`](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md), F10 in [`../autopsies/wave99a-theorem-m-inversion-and-f10.md`](../autopsies/wave99a-theorem-m-inversion-and-f10.md).
>
> **Conditionality (erratum `E1`):** §§1–3 (Theorem 131.1, the phase classification, the \(5x+1\) and \(\mathbb F_2[[z]]\) controls), the unconditional form of §4 (first common forward vertex, \(\Pr(H\le L)\to0\)) and all of Part II are proved without (D8) or (D21). Everything in §5, and the conditional-on-\(\mathcal B_1\) form of (13a), is **conditional on (D8) and (D21)**, the latter carrying an external-review recommendation.
> **Scope boundary:** permanent theory and fast-kill controls. Every integer mechanism is stress-tested against \(3x-1\), \(3x+5\) and \(5x+1\); every analytic mechanism against the corresponding canonical extensions. Nothing here proves or refutes cycle-freeness or non-divergence. Stage-1 record: [`wave116a-c131-coalescence-and-c132-entire-dynamics.md`](../autopsies/wave116a-c131-coalescence-and-c132-entire-dynamics.md).

**[H] The integer conjecture is open.** [P] The odd rule here includes one halving. Inserting the omitted intermediate even values preserves reaching 1 on positive integers. Tree lengths count shortcut edges. This is a paper and reproducible computation with zero Lean changes. Tags cover the associated paragraph, theorem, proof or table until superseded. [P] denotes proof, [C] finite certificate, [R: reference] an input and [H] an open assertion, question or limitation. A theorem using a named input carries that dependency throughout. Decimal endpoints in proofs denote rationals.

## Findings and Gate 0

* **[P]** For the three triple maps the Haar answer at a fixed nonzero integral shift is $\mathbf1_{d\mid h}$. Even when this is zero the pointwise set can be nonempty. For $5x+1$ the answer lies strictly between zero and one for every nonzero integral shift. Over the carry-free analogue the answer at 1 is one.
* **[P]** For $3x+1$ and every fixed nonzero integral $h$, the individual masses satisfy $c_s(h)=s^{-3/2+o(1)}$. The proof gives a limit of logarithms with a lower bound at **every** sufficiently large time. It also derives a tail equivalent. [H] A local equivalent with a leading constant is stronger and remains unresolved here.
* **[P]** For $3x+1$, fixed shifts have only the high-altitude law in the limit. Conditioning on its complement in that limiting experiment is undefined. **[P][R: D8, D21 — conditional, see the dependency map]** Independent starts in the basin have a discrete recursive genealogy and joint Gaussian branch fluctuations. The altitude tail has infinite mean. A positive power upper bound is equivalent to a polynomial record bound on pairs. [H] The numerical tail exponent and the full-basin assertion are unresolved.
* **[P][C]** Each canonical map has exactly two nonreal critical points. The singular values in the plane are precisely the critical values. All Fatou components are simply connected and uniformly bounded. There are nonreal escaping Julia hairs and a full-dimensional set of real Julia orbits escaping at maximal exponential rate.
* **[P]** The conformal radius at a successful integer has order $n/\sum_{j\le\tau} (T^j n)^2$. The two real sides behave differently. Sufficiently high positive integer cycles of the positive triple maps, if present, must have attracting noninteger companions of the same period and a separating repeller.
* **[C]** All tested real critical points of the three triple maps are captured. The positive $+1$ sample through 4002 splits 3964 to the integer pair and 38 to a noninteger pair. The $+5$ crests near 187 and 347 go to noninteger companions. For the quintuple map the Stage-1 certificate captures 321 and leaves 7683 unclassified; the Stage-2 certificate captures 6 more (327 captured, 7677 unclassified; erratum `E6`).
* **[P] Gate 0 verdict.** Both global proof engines fail. A second integer component can have boundary of density zero at every fixed shift. A new integer cycle can supply its own local critical points. Neither proposed obstruction has a winning margin.

**[R: scope and attribution]** Wave 110B ([`../autopsies/wave110b-c107-real-line-and-c108-equal-runs.md`](../autopsies/wave110b-c107-real-line-and-c108-equal-runs.md)) §108.2–3,6 already uses a balanced merger clock, excursion estimates and speed away from zero. [Petojević–Tamura, Theorem 13.19, Corollary 13.41 and discussion of Problem 14.2](https://arxiv.org/pdf/2611.39424#page=105) gives the binary almost-sure criterion and attributes binary leading constants to [Leen, Theorem 7.3](https://doi.org/10.5281/zenodo.23268751). We make no priority claim for those facts. We prove the fixed-shift estimates used here, including a separate local exponent argument. The distinction matters because a tail of order $n^{-1/2}$ by itself permits zeros at infinitely many individual times. Wave 112B ([`../autopsies/wave112b-c115-genealogy-and-c116-noncommutative.md`](../autopsies/wave112b-c115-genealogy-and-c116-noncommutative.md)) already treats depth collisions. The altitude question uses numerical labels, which can increase or decrease along a ray. For real dynamics see Chamberland, *A continuous extension of the 3x+1 problem to the real line*, DCDIS 2 (1996), 495–509, and [Lygeros–Rozier, §§2–3](https://arxiv.org/abs/1402.1979) for the right tubes, the noninteger attractor and (Corollary 3.4) the equivalence of crest attraction with the \(3x+1\) problem. The earlier sign and trace tests are excluded as evidence.

# I. The merger experiment

## 1. Equal affine maps and exceptional intersections [P]

Use $(a,d)=(3,1),(3,-1),(3,5),(5,1)$. On the binary integers $\mathbb Z_2$ put $T_{a,d}(x)=x/2$ for even $x$ and $(ax+d)/2$ for odd $x$. Each branch maps its clopen domain continuously onto $\mathbb Z_2$. Write $K_t(x)$ for the odd count at dates $0,\dots,t-1$, and take $h\in\mathbb Z\setminus\{0\}$. With normalized Haar probability, set
\[
 \mathcal C_h=\{x:\ T^s(x)=T^t(x+h)\ \text{for some }s,t\ge0\},
 \qquad p_{a,d}(h)=p_{\rm cong}(h)=\Pr(\mathcal C_h).
\]
A balanced meeting requires $s=t$ and equal counts. Its first time $B$ is infinite if there is no such meeting and $c_s(h)=\Pr(B=s)$. On the positive integers the tree quantities in §§4–5 use the standard $(3,1)$ map, with explicit exceptions for controls.

For a parity word $w$ of length $s$, let $i_1<\cdots<i_k$ be the zero-based locations of its ones. Put
\[
 Q_d(w)=d\sum_{l=1}^k2^{i_l}a^{k-l},\quad
 u(w)=\sum_{l=1}^k2^{i_l}a^{-l},\quad
 T^s x=2^{-s}(a^k x+Q_d(w)).
\]
The identity follows by induction. Each word occurs on precisely the residue $x(w)=-d u(w)\pmod{2^s}$. Each successive start bit toggles the new parity with odd coefficient, and the final numerator must be divisible by $2^s$. Conditional on any past, the first current arm is again Haar. These statements concern binary integers, with odd denominators allowed.

For fixed times refine the two domains into common binary cylinders. Agreement at two different points of one cylinder forces equal slopes, hence $s_1=s_2=s$ and $k_1=k_2=k$ by unique factorization. Agreement is then precisely
\[
 Q_d(w_1)-Q_d(w_2)=a^k h.                                      \tag{1}
\]
The second residue automatically fits since subtracting the formulas for $x(w)$ gives $h$ modulo $2^s$. Conversely congruence alone supplies only a multiple of $2^s$ in the difference of numerators. For unequal slopes the only possible point is
\[
 x=\frac{2^{s_1}(a^{k_2}h+Q_d(w_2))-2^{s_2}Q_d(w_1)}
 {2^{s_2}a^{k_1}-2^{s_1}a^{k_2}} .
\]
Keep it precisely when it is binary integral and satisfies the two residue tests. Thus $\mathcal C_h$ is the union of the open balanced set and at most countably many rationals. For example $T_{3,5}(-3)=-2$ and $T_{3,1}(1)=2$ at shift 1. Divisibility for **nonemptiness** fails. It holds for positive measure since $(a,d)=1$ in (1). The countably many exceptions do not change any first-time mass. Write $B$ for the first balanced time.

Here is the exact state chain for $d=1$. Orient the arms as $Y=a^m X+b$, $m=|K_Y-K_X|$, with the larger odd count on $Y$. At $m=0$ take $b\ge0$ by exchange. Initially $(m,b)=(0,|h|)$. For each row choose either entry with probability $1/2$ and fold negative level-zero intercepts to positive.
\[
\begin{array}{c|cc}
 b\text{ even}&(m,b/2)&(m,(ab+1-a^m)/2)\\
 b\text{ odd},\,m>0 &(m+1,(ab+1)/2)&(m-1,(b-a^{m-1})/2)\\
 b\text{ odd},\,m=0 &(1,(ab+1)/2)&(1,(1-ab)/2).
\end{array}                                                    \tag{2}
\]
These are direct substitutions. The state $(0,0)$ is absorbing. An odd $b$ is precisely a mismatch. At $m>0$ the wait for a mismatch is finite almost surely. With $v=v_2(1-a^m)$ the probability of at least $v+j$ common steps is at most $2^{-j}$, since common steps require $b+(1-a^m)u(w)\equiv0\bmod 2^{v+j}$ and $u(w)$ is uniform modulo that power. Here $v\le 2+v_2(m)$ by repeated squaring. At zero a nonzero $b$ has exactly $v_2(b)$ common steps before departure.

No exceptional point enlarges the interior. From any live prefix one can force a departure if needed, then prescribe infinite sequences of mismatch directions staying strictly above zero. There are continuum many, for example after reaching level 2 concatenate up-down and down-up blocks there. Finite intervening waits can be chosen at each step. The resulting starts are distinct by parity coding. Some are irrational, so no such cylinder lies in $\mathcal C_h$. For general $d$ the relation has binary-integral rational intercept and common-step term $d(1-a^m)$, giving the same argument. This settles even the reading where times may vary point by point on a ball.

Write $p_{a,d}$ for the mass and $G_{a,d}(h;z)=E[z^B;B<\infty]$, $0\le z\le1$. Unit multiplication $T_{a,d}(dx)=dT_{a,1}(x)$ and exchange give sign invariance and $G_{a,d}(dh;z)=G_{a,1}(h;z)$. Negation followed by exchange is $x\mapsto-x-h$. For integer shifts the first common parity gives
\[
 G(2h;z)=\tfrac z2\{G(h;z)+G(ah;z)\},\qquad
 G(2^l h;z)=(z/2)^l\sum_{j=0}^l {l\choose j}G(a^j h;z).         \tag{3}
\]
Thus $p(ah)=2p(2h)-p(h)$. These are exact mixture identities.


## 2. A recurrent clock with contracting intercept [P]

For 3 denote $Z=|b|/3^m$. By (2),
\[
 Z_{t+1}\le L_t Z_t+1,\qquad
 E(L_t^\theta\mid\mathcal F_t)\le\rho_\theta
 =\tfrac12(2^{-\theta}+(3/2)^\theta)<1\quad(0<\theta<1).
 \tag{4}
\]
Take $L=1/2,3/2$ according to the lower arm's parity, except at a zero-level mismatch where both can be $1/2$. The strict inequality is concavity. Thus $E Z_t^\theta\le\rho_\theta^t Z_0^\theta+C_\theta$.

At a positive level the embedded mismatch chain is simple symmetric walk killed at zero by fresh fair bits. Let $D$ be its physical time to zero from 1. Uniformly in $b$,
\[
 E(D\wedge n)\ll\sqrt n,\qquad \Pr(D>n)\ll n^{-1/2}.             \tag{4a}
\]
Indeed the killed walk mass at $q\ge1$ after $i$ jumps is the difference of the free kernels from $1,-1$ by reflection, bounded by $Cq(i+1)^{-3/2}e^{-cq^2/(i+1)}$ by binomial ratios and Stirling. The mean physical cost there is at most $C(1+v_2(q))$. Summation using $\sum_{q\le u}(1+v_2(q))\le2u$ gives cost $O((i+1)^{-1/2})$. At most $n$ jumps need be considered. Reflection gives almost sure return from every finite level.

At level zero take one physical step and wait for return if positive. Repeat and stop on absorption. For one such epoch length $T$, (4a) gives $\Pr(T>n)\ll n^{-1/2}$ uniformly. Write $Z_T\le Z_0\prod_{i<T}L_i+R_T$ by iterating (4), with $R$ started at zero. The product to power $\theta$ is a nonnegative supermartingale and $T\ge1$, so its expectation is at most $\rho_\theta$ by truncation and Fatou. Also $E R_t^{1/2}\le C$ at deterministic times. On $2^l\le T<2^{l+1}$ use Hölder and the sum over those deterministic times to bound the contribution to $E R_T^{1/10}$ by $C 2^{l/5}(2^{-l/2})^{4/5}$. Thus at epochs $V=Z^{1/10}$ satisfies $E V'\le \rho V+C$ with $\rho<1$.

The chain absorbs from every zero state along a finite path of positive probability. Halve even $h=b$ with the first choice. From odd $h>1$ choose $(1,(1-3h)/2)$, halve the intercept while even, then move down. The new absolute value is at most $(3h+1)/4<h$. From 1 go to $(1,2)$, then $(1,1)$, then zero. Outside a finite set the drift in $V$ is at most $-1$, so summing the stopped drift gives expected time to this set at most $V$. From within the set take a fixed number of epochs large enough for all these paths, with a common positive absorption probability. On failure the unconditional expected cost to return on that event is bounded by the uniform expected $V$ at the end of the trial. Summing over a geometrically bounded number of trials proves expected epoch count $O(1+h^{1/10})$. In particular, writing $A(h)$ for the expected number of departures into level 1,
\[
 1\le A(h)<\infty,\qquad
 \Pr_h(B>n)\ll (1+|h|^{1/10})/\sqrt n .                       \tag{5}
\]
Sum the expected truncated lengths over epochs and divide by $n$ for the inequality. The only positive conditional increment of the absolute level in expectation is 1 at a mismatch from zero. Therefore $A(h)=\lim_t E|K_t(x+h)-K_t(x)|$. This establishes the triple-map phase, including multiples of 5 by (1) and (3).

### The other side of the phase [P][C]

For 5 every nonzero integer shift has positive mass. Even displacements halve. For odd $h>1$ choose the sign making $(1\pm5h)/2$ even. Halve this level-one intercept until odd and go down. The absolute result is at most $(5h+1)/8+1/2<h$. [C] At $h=1$ exactly one length-11 residue succeeds by direct enumeration in `verify.py`.

[P] The opposite inequality has a one-arm proof. On Haar input put $U=\sum_{l\ge1}2^{i_l}/5^l$. The expected quarter power is at most $5^{-1/4}/(2(1-\rho))<60$ with $\rho=(2^{1/4}+(2/5)^{1/4})/2<0.993$, by summing over time indices and subadditivity (bounds by fourth powers). For positive $h$, (1) requires $U\ge h$. Given 32 initial odd steps,
$U\le 1/3+(2/5)^{32}U'$ with $U'$ distributed as $U$. Markov bounds the conditional probability of $U\ge1$ by $60(3/2)^{1/4}(2/5)^8<1/2$. Hence $p_{5,1}(h)\le1-2^{-33}$, and also $p_{5,1}(h)\le60|h|^{-1/4}$. No claim about a particular divergent integer follows.

[P] Over $\mathbb F_2[[z]]$ take the even branch $f/z$, odd branch $((1+z)f+1)/z$, with shift by XOR. Coding and the mismatch walk persist since the multiplier is a unit. Each positive-level hold has a geometric excess over the finite valuation of $1+(1+z)^m$ by the common-word proof. At a balanced return at time $s$, the numerator difference has degree at most $s-1$ from the two offsets, plus a term $(1+z)^k$ of degree $k<s$ since the first bits differ. It is divisible by $z^s$, hence zero. The first walk return gives $p(1)=1$. This conclusion uses the constant additive polynomial 1.


## 3. The individual first-hit exponent [P]

### 3.1. A uniform killed limit

Let the chain (2) with $a=3$ start at any positive $m_0\le C\sqrt n$ and stop on first reaching level zero at $D$. Write $J_t$ for the number of jumps up to $t\wedge D$. Uniformly in these starts, including arbitrary intercepts,
\[
 n^{-1}\max_{t\le n}|J_t-(t\wedge D)/2|\to0
 \quad\text{in probability}.                                  \tag{6}
\]
We include the decorrelation argument because a binomial model of two independent arms fails after contact. For $q>0$, differencing $|m-q|$ gives an expected count of departures from $q$ at most $\sqrt n$, by the stopped second moment of the increments. Hence the expected occupation of $q$ up to killing or $n$ is at most $C'(1+v_2(q))(1+\sqrt n)$ by §1. For any fixed locally constant $0\le P\le1$ on binary integers,
\[
 \limsup_n n^{-1} E\sum_{i<n\wedge D}P(3^{m_i})
 \le C'/M^2+C'(C+M)\|P\|_2 .                                   \tag{7}
\]
Above $(C+M)\sqrt n$ use the martingale maximum inequality. Below, apply Cauchy–Schwarz to occupation, using bounded average of $(1+v_2(q))^2$ by summing over multiples of powers of two. Powers of 3 modulo $2^l$, $l\ge3$, have period $2^{l-2}$ by squaring, so their limiting mean square of $P$ is at most four times the Haar one.

Let $f_l(u)=(-1)^{T^l u}$. Given live history at $i$, the predicted product of parity signs $l$ steps later, continuing both arms even after killing, is $\int f_l(u) f_l(au+b)\,du$, $a=3^{m_i}$. Translate $u$ by $j=0,\ldots,H-1$ and average. Replacing $f_l(u+j)$ by $f_l(u)$ costs $o_l(1)$ for fixed $H$ by (5). The remaining absolute value is at most
\[
 P(a)=\left\|H^{-1}\sum_{j<H} f_l(\cdot+aj)\right\|_2,\qquad
 \int P(a)^2\,da=1/H,\quad 2^l\ge H .
\]
Indeed an off-diagonal difference is uniform on a subgroup of depth $v_2(j-j')\le l$, on whose cosets $f_l$ has mean zero. The prediction errors times the indicator $i<D$ have mean zero given history at $i$ and are measurable at $i+l+1$. The normalized sum has variance $O((l+1)/n)$ by orthogonality at larger separations. Moving the time cut by $l$ costs $O(l/n)$. Apply (7) with $M$, then $H$, then $l$ sufficiently large. This proves (6) first at any fixed fractional date, then on a mesh by bounded increments.

Consequently for $m_0/\sqrt n\to x\ge0$, the live endpoint measure on scale $\sqrt n$ before first zero, at time $\lfloor nt\rfloor$, tends for $t>0$ to the killed kernel
\[
 K_t(x,y)\,dy=\frac{e^{-(y-x)^2/t}-e^{-(y+x)^2/t}}{\sqrt{\pi t}}\,dy,\quad y>0.     \tag{8}
\]
For instance, pad the embedded walk by independent fair signs after killing. By (6) the survival event is squeezed, up to $o(1)$, by walk survival to $nt/2\pm\epsilon n$. Reflection and Stirling give (8) for the deterministic clock, by summing on the appropriate parity sublattice. The endpoint error in that window exceeds $\eta\sqrt n$ with probability $O(\epsilon/\eta^2)$ by forward and backward maximal inequalities. Let $\epsilon$ decrease to zero. At $x=0$ the limiting measure is zero.

The same limit holds with survival meaning $B>\lfloor nt\rfloor$ in the full chain, for bounded initial $Z$. Indeed up to $nt$ the probability of any $Z_i>n^3$ is $o(1)$ by (4) with exponent $1/2$ and a union bound. At first zero before $(t-\epsilon)n$, (5) therefore leaves survival probability $O_\epsilon(n^{3/10-1/2})$ plus this error. First zero within the final window is negligible as $\epsilon\downarrow0$ by continuity of the survival integral of (8), also if started at zero. All compact-range uniformities here follow by taking convergent subsequences of the scaled starting levels.

### 3.2. Rare survival and its constant

From level 1, (6) can be used with exceptional probability $o(n^{-1/2})$ for each fixed tolerance $\epsilon n$. Ignore the first $\gamma n$ physical steps, $\gamma<\epsilon/4$. If still alive, the probability is $O_\gamma(n^{-1/2})$ by (4a). The probability of a surviving level above $M\sqrt n$ is at most $1/(M\sqrt n)$ by the nonnegative stopped martingale. Apply (6) afresh on the compact range and send $M$ to infinity. This proves the assertion uniformly in the initial intercept.

Walk survival from 1 through $j$ jumps is $2^{-j}\binom{j}{\lfloor j/2\rfloor}\sim\sqrt{2/(\pi j)}$ by reflection. The preceding squeeze now gives $\Pr(D>n)\sim2/\sqrt{\pi n}$ uniformly. Also for any compactly contained positive interval $I$ of nonzero length,
\[
 \Pr(D>n,\ m_n/\sqrt n\in I)\gg_I n^{-1/2}.                     \tag{9}
\]
Indeed at $\lfloor n/2-\epsilon n\rfloor$ jumps require survival and an endpoint in a smaller interval inside $I$. The reflected binomial difference gives mass $\gg_I n^{-1/2}$ uniformly for small $\epsilon$. Conditional on this past the probability of moving by more than the remaining margin over $2\epsilon n+3$ further jumps is $O_I(\epsilon)$ by the maximal inequality. Subtract the improved clock error.

Sum truncated durations. Each departure contributes $4\sqrt{n/\pi}+o(\sqrt n)$ to expected time in nonzero levels up to $n$ if made at a fixed date, uniformly bounded by $C\sqrt n$ at any date. Sum over dates by dominated convergence with summable departure probabilities from §2. Expected live level-zero time is bounded by the expected epoch count. Thus $E(B\wedge n)\sim4A(h)\sqrt{n/\pi}$. Taking difference quotients on $[n,(1+\epsilon)n]$ and $[(1-\epsilon)n,n]$ and using monotonicity yields
\[
 \Pr(B>n)\sim 2A(h)/\sqrt{\pi n}.                              \tag{10}
\]
This proves a macroscopic window law. One cannot take $\epsilon=1/n$ in this argument.

### 3.3. A descent through time scales

**Theorem 131.1 [P].** For every fixed $h\ne0$,
\[
 \lim_{n\to\infty}\frac{\log\Pr_h(B=n)}{\log n}=-\frac32.        \tag{11}
\]
The same holds for the other triple maps on admissible shifts.

Fix a large integer $M\ge4$. At a checkpoint with $(Mr)^2$ steps remaining, run to the checkpoint with $r^2$ remaining. Call the elapsed time $l$. For live states set
\[
 W_r(m,b)=e^{-m/r}(1+M^{-2}Z^{1/4})
\]
and put it zero at absorption. There is an absolute $C$ such that for every sufficiently large $r$ depending on $M$,
\[
 E W_r(m_l,b_l)\le C M^{-2} W_{Mr}(m,b).                        \tag{12}
\]
Here and below the left side starts from a live state. The checkpoint scale is an integer, and absorbed states contribute zero. To verify (12), put $x=m/(Mr)$. For bounded $x,Z$ the unweighted exponential on survival tends, in the sense of (8), to
$\int e^{-My}K_{1-M^{-2}}(x,y)\,dy\le C M^{-2}e^{-x}$.
Indeed $K_t\le Cxy e^{-(x-y)^2/t}$, and $e^x x e^{-(x-y)^2/t}\le C(1+y)e^y$ for $t\in[3/4,1]$. To extend uniformly, use the original **signed** odd-count difference, a martingale with increments bounded by one, allowed to change sign at zero. The event $m_l<m/2$ has probability $\le e^{-x^2/8}$ by the exponential martingale inequality. Hence $(E e^{-2m_l/r})^{1/2}\le e^{-Mx/2}+e^{-x^2/16}=:L(x)$. By (4) and Cauchy–Schwarz the weighted extra term is bounded by $C M^{-2} L(x)(1+\rho_{1/2}^{l/2} Z^{1/4})$. Since $e^x L(x)$ is bounded absolutely, the term with $Z$ is absorbed when $\rho_{1/2}^{l/2}\le M^{-2}$. The unweighted term is already small enough for $x$ above a sufficiently large cutoff depending on $M$. On the remaining compact range choose a finite cutoff for $Z$ so large the right side dominates 1 above it. Use (8) on the resulting compact set. This proves (12) with an absolute constant.

Conversely there is an absolute $c>0$ and, for each $M$, a finite $K$ such that
\[
 Mr\le m\le2Mr,\ Z\le K
 \quad\Longrightarrow\quad
 \Pr(B>l,\ r\le m_l\le2r,\ Z_l\le K)\ge c M^{-2} .              \tag{13}
\]
Indeed (8) integrated from $1/M$ to $2/M$ is at least $c_0 M^{-2}$ for $1\le x\le2$ by the explicit difference of exponentials. Choose $K$ before the lower threshold on $r$, using (4) and Markov to make the discarded probability at most $c_0/(3M^2)$.

Take integer $r_0$ sufficiently large, then $R=r_0M^j$ maximal with $R\le\sqrt n/2$. At the first checkpoint $s=n-R^2$, the expected $W_R$ is $O_h(n^{-1/2})$. For the moment term condition at $\lfloor s/2\rfloor$ on survival and use (4) over the remaining time and (5). There is also mass $\gg_{M,h} n^{-1/2}$ in $R\le m_s\le2R$, $Z_s\le K$. Prescribe a fixed initial path to level 1 and use (9) there, taking a finite cover of possible $R/\sqrt s$ bounded away from zero. Enlarge $K$ using the same conditional moment estimate. Rechoose $r_0$ as necessary. The bounds on $R/\sqrt s$ depend only on $M$.

For clarity about lattice effects, every state in the final lower window can absorb at **exactly** $r_0^2$ more steps. At $m>0$ force a mismatch in at most $v_2(1-3^m)+1$ steps of waiting by §1, then descend. At $(1,1)$ avoid premature absorption by going to $(2,2)$, then $(2,1)$, then $(1,-1)$ and down to $(0,1)$. The total to level zero costs $O(r_0)$ since the valuations sum linearly. By (4) pathwise the resulting positive $h'$ has $\log(2+h')=O(r_0+\log(2+K))$. The reduction to 1 in §2 costs $O(1+\log h')$ steps. Indeed an odd reduction with $l$ halvings has new value at most $3h'/2^{l+2}+1/2$, at most $5h'/6$ for $h'\ge3$, and at most $3h'/2^{l+1}$ since the final value is at least one. The log drop thus pays a fixed multiple of $1+l$. At $(1,2)$ the common odd choice is a self-loop, allowing arbitrary padding before the last two steps. All these finite prescriptions have probability at least $2^{-r_0^2}$. For the upper bound a state capable of absorbing within $r_0^2$ has $m\le r_0^2$, hence $W_{r_0}\ge e^{-r_0}$ if live.

Multiplying (12) or (13) over the $j$ transitions gives lower and upper bounds equal to $n^{-1/2}$ times $(c/M^2)^j$ and $(C/M^2)^j$, respectively, up to positive factors depending on $h,M,r_0$. Since $j=(\log n)/(2\log M)+O_{M,r_0}(1)$, letting $M$ grow proves (11). [H] The argument loses a constant at each scale. It does not assert $c_n\sim A(h)n^{-3/2}/\sqrt\pi$.


## 4. Shifted genealogies [P]

Delete $1\to2$ in the positive $3x+1$ graph and restrict to $\mathcal B_1$, the set that reaches 1. Write $\tau$ for first hit of 1. Let $H$ be the label of the deepest common ancestor, $D=\tau(H)$ its depth. For a fixed shift, delete the bounded exceptional starts where one arm is nonpositive. For each finite $s,k$ let $N_{s,k}$ count first balanced residues with common odd count $k$. Then, conditional on both starts in $\mathcal B_1$,
\[
 (B,H/X,d_{\rm Col})\ \Longrightarrow\
 \sum_{s,k}2^{-s}N_{s,k}\ \mathcal L(s,3^k2^{-s}U,2s),          \tag{13a}
\]
where $U$ is uniform on $[0,1]$. **[R: D21, D8]** The conditional statement uses the **existence** (D21, §§4.1–4.2) and positivity (D8) of the natural density of $\mathcal B_1$; uniformity of the real coordinate needs $|\mathcal B_1\cap[1,uX]|/|\mathcal B_1\cap[1,X]|\to u$, which a positive lower density alone does not give (erratum `E1`). The residue part and the $(B,d_{\rm Col})$ marginal need only positive lower density. Without conditioning the first common **forward** vertex has the same height law, using a cemetery label for no meeting.

Indeed for fixed cutoff $r$ all balanced events through $r$ are periodic modulo $2^r$. On them earlier unbalanced intersections between the two length-$r$ prefixes have only finitely many exceptional starts by §1. So do repetitions on one arm. Away from these exceptions the first meeting is the indicated LCA when in the tree. At bounded times the heights are slope times start plus $O_r(1)$. First take $X$ large, then use (5) and let $r$ grow. For the conditioning, a membership discrepancy at any fixed shift has density zero by the same merger argument, since the bounded prefixes cannot reach 1 for large starts. Translation by 1 then equalizes counts in all fixed residue classes up to $o(X)$, also on any fixed proportional subinterval. This proves (13a), including independence of the real coordinate. The same proof gives the entire finite shifted tree for any fixed tuple by taking the union of the pair exceptions and using their **joint** residues. The $O_{\Pr}(1)$ clock has infinite limiting mean.

[P] In particular $\Pr(H\le L)\to0$ for every fixed $L$ here. The proposed low component has mass zero. For $3x+5$ with $5\nmid h$, the two arms cannot even enter the same residue orbit under multiplication by $2^{-1}$ if one starts at zero modulo 5 and the other does not. And a different obstruction applies to the proposed general high-altitude interpretation. For 5 as multiplier a positive fraction may have no balanced merger. A claim of tight late meetings or independence does not follow from this fact. [H] No rare-event conditional distribution with a growing deadline is asserted.

## 5. Independent particles and the altitude obstruction

### 5.1. Inputs and a uniform estimate [P][R: D8, Theorem 1 and D21, Theorem 109.2]

Here is the dependency list. The exact estimates needed are stated so the conditional uses can be checked separately.

* **[R: (D8) [Dossier #8](./weighted-protected-inverse-tree.md), Theorem 1, empty marks]** For every odd $3$-unit $y\le L$, the odd sources whose first odd state at most $L$ is $y$ have lower natural density at least $c/L$ among all starts. The constant is uniform. This uses [Tao, Proposition 1.14](https://arxiv.org/pdf/1909.03562#page=11) and the fixed-shift theorem. It also applies to $-1,+5$.
* **[R: (D21) [Dossier #21](./rotating-local-limit-and-fusion-graphs.md), §3.1, marked top-digit estimate following (2)]** For iid $g_i$ with $\Pr(g_i=l)=2^{-l}$, $l\ge1$, put $S_b=\sum_{i\le b}g_i$, $B_b=\sum_{i\le b}3^{i-1}2^{-S_i}$. Randomizing the highest ternary digit of $B_b\bmod3^b$ given the lower digits, retaining $S_b$, changes their joint law by $O_A(b^{-A})$ in $\ell^1$ for every $A$. Here randomization uses a fresh uniform digit. Its input is [Tao, §7.1, Lemma 7.2 and Proposition 7.3, particularly (7.10)](https://arxiv.org/pdf/1909.03562#page=35), with the mark fixed on conditioning on adjacent gap sums. **[R: (D21), Theorem 109.2 and §§4.1–4.2; the density existence carries an external-review recommendation]** A fixed finite odd target has a hit density and conditional shortcut CLT when that density is positive. With $h=\log_2 X,\ \lambda=\log_2 3,\ \delta=2-\lambda,\ \mu=\delta/2$,
\[
 \frac{\tau_{\rm target}-h/\mu}{\sqrt h}\Rightarrow
 N(0,\sigma^2),\qquad \sigma^2=2\lambda^2/\delta^3.
 \tag{14}
\]
These are unformalized research inputs. The proof below details the changes for nonfixed cutoffs. No uniform bound on finite stopping times is assumed.

[P][R: D8] Let $P(v)$ be the cone of successful starts passing through $v$ up to their first 1. Its density is $w(v)$, $p=w(1)>0$, $m(v)=w(v)/p$. For odd successful $v$ the cone is just the hit set (including $v=1$). For even $v>2$ partition by first odd descendant $(2^g v-1)/3$ for $g\ge1$ when integral, the residual all-even inverse tower being negligible. Until truncation is justified, upper and lower densities can be used in this partition. No cone density is used to prove the uniform path lemma. The exceptional $v=2$ has mass $p$. A multiple of 3 has only doubling predecessors and zero cone density. Any successful unit has $w(v)\ge c'/v$ by the first input for odd $v$ and by choosing $1\le g\le6$ giving an odd unit descendant for even $v>2$ (2 generates the units modulo 9). If an integer fails, some odd unit fails by iterating past the first odd step and stripping twos. Its hitting set is disjoint from success and has positive lower density. Thus assuming $p=1$ would already resolve the integer problem.

**Uniform path lemma [P][R: marked estimate above].** Let $\Gamma$ be any finite simple successful path down to 1. For a uniform integer start up to any $X$, contact with $\Gamma$ **strictly before** first reaching $[1,B]$ has probability $O(B^{-\eta})$ for some absolute $\eta>0$, uniformly over the path and $X$.

First, in each octave $[V,2V)$ such a path has $O(V^{1-\beta})$ vertices for an absolute $0<\beta<1$. Take $l=\lfloor\frac12\log_2 V\rfloor$. The parity permutation and the binomial bound $\sum_{i>.6l}\binom li\ll 2^{lH_2(.6)}$ give a power saving on atypical starts ($H_2$ is binary entropy). The rest have $T^l x\le 2V3^{.6l}/2^l+(3/2)^l$ by iteration. These images are distinct except possibly within the last $l$ steps. This proves sparsity, also for any injective trajectory and for the union of all periodic points since $T$ permutes that union. The estimate works for fixed positive odd offsets with a constant in the additive term.

For an elementary count take dyadic shell starts $[Y,2Y)$, $Y\ge B/2$. At $z$ allow $l(z)=\lfloor\rho\log_2 z\rfloor$ steps to reach $\le z/2$, $0<\rho<\beta/4$. The same binomial estimate gives $O(V^{1-\gamma})$ failures per octave for some $\gamma>0$ (split at changes of $l$). Stop before such a failed block or on contact, and restart at each first halving of scale. For paths counted, the number of steps taken is $O((1+\log Y)^2)$, since block starts halve. At a failed block start $v>B$ all prior sources are at least $v$. At contact $v>B$ in a block starting at $z$, all prior sources are at least $z/2$, and $v\ll z^{1+\rho}$, so they are $\gg v^{1-\rho}$. For fixed elapsed time and odd count, telescoping logarithms with odd corrections $\log(1+1/(3x))$ confines the starting log to length $O((1+\log Y)^2/v)$ or $O((1+\log Y)^2/v^{1-\rho})$ respectively. There are $O((1+\log Y)^4)$ clock pairs. Sum these lengths over failures up to $2Y$ and path vertices up to $O(Y^{1+\rho})$ by dyadic sparsity. The extra rounding term per endpoint per clock costs $O(Y^{-\gamma}+Y^{(1+\rho)(1-\beta)-1})$ as a proportion. Thus, reducing $\gamma>0$ if necessary, the relative count up to $X$ is at most
\[
 C(1+\log X)^6 B^{-\gamma}.                                   \tag{15}
\]
This includes starts already at contact. The same proof applies to a finite portion of a single doubling ray extended to the root.

To remove the logarithm we spell out the renewal estimate. Let $U(u)$ be counts up to $2^u$ divided by $2^u$ for this indicator, or the vector of finite first times to an odd state $\le B$. Write $V$ for odd starts with the same denominator. For the vector let $\mathcal S_s$ add $s$ to the time, and for a scalar take identity. Then for $u\ge 20\log_2(2B)$,
\[
 U(u)=\sum_{g\ge1}2^{-g}\mathcal S_g U(u+\lambda-g)+O_A((1+u)^{-A})              \tag{16}
\]
in $\ell^1$, uniformly. To see this take $b=\lfloor\beta u/40\rfloor$ odd returns on odd starts. Discard total gap $s>3b$ at exponentially small cost by the geometric moment generating function and parity coding through $3b+1$ bits. Encountering $[1,B]$ or $\Gamma$ prematurely costs at most
$C 2^{3b-u}(B+2^{(1-\beta)(u+3b+2)})$ by at most two predecessors per step. This estimate remains exponentially small also at scales $\ge u/2$ using a proportional block there. Outside exceptions the label is transported to the endpoint with its time shift. For reversed gaps the endpoint satisfies $y=3^b2^{-s}x+B_b$. Each odd $y$ in that residue modulo $3^b$ gives a unique odd inverse word by successive division by 3. Replacing the endpoint range by $(0,Y_s]$, $Y_s=2^{u+\lambda b-s}$, costs $O(1)$ lattice points per word since $B_b=O((3/2)^b)$ and stride is $2\cdot3^b$. Up to exponentially small error $V$ is therefore the average over $s\le3b,B_b$ of
\[
 \mathcal S_s\frac{3^b}{Y_s}\sum_{y\le Y_s,\ y\ {\rm odd},\ y\equiv B_b\ (3^b)} v(y),
\]
where $v$ is the individual indicator or unit time vector (zero if missing). Its norm is bounded by 2. Apply the marked estimate and average over the three lifts. This replaces $3^b$ by $3^{b-1}$ and $B_b$ by $B_{b-1}$, leaving the last reversed gap independent before the sum cutoff. The resulting average is exactly the analogous expansion for the right side of (16) with $V$, peeling the first forward gap. Gaps $g>b/2$ have exponentially small cost and otherwise $3b-g\ge 5b/2$, so the truncation errors remain exponentially small. For all starts sum the initial $i$ halvings with weight $2^{-i}\mathcal S_i$. For the path indicator discard $i>\beta u/4$, and bound early encounters for smaller $i$ by the same sparse preimage count. For the time vector the halving decomposition is exact. This proves (16), with the estimates at $u-i$ valid since $u-i\ge u/2$ and $B\le 2^{u/20}$.

Iterate (16) until $u+\lambda j-S_j<J$. The expected number of visits of $S_j-\lambda j$ to any unit interval is bounded uniformly. After its first visit, a further visit after $l$ steps requires a new sum within 1 of $\lambda l$, exponentially unlikely by positive drift and the geometric generating function. Thus total error is $O_A(J^{1-A})$. The stopped expansion is justified by finite truncation and the law of large numbers. Take $J=B^{\gamma/12}$ for large $B$. The terminal scalar is bounded by (15), including zero for negative scale. This proves the uniform path lemma.

[P][R: uniform path lemma, hence D21] In the even-cone decomposition the portion approaching via $2^jv$ along the doubling line without an earlier odd descendant at lower index lies in the cone of $2^j v$. Its minimum successful unit tends to infinity since each fixed successful path has finite length. Every member of that cone is at least half the minimum unit, as a nonunit becomes a unit at its first odd step with output at most twice the initial value, before or at the specified unit vertex. Therefore the uniform path lemma makes this remainder negligible (nonunit cones were already handled). This proves the density claim and (14) jointly with any fixed cone label by finite decomposition, since the remaining time from a fixed vertex is constant. More generally $m(v)\le C u(v)^{-\eta}$ for least unit $u(v)$ in a unit cone. In particular the maximal mass at depth $j$ tends to zero.


### 5.2. The limiting tree [P][R: §5.1]

The cut tree has children $2v$ and, only for $v>2,\ v\equiv2\bmod3$, $(2v-1)/3$. Cone masses add at every vertex, $m(1)=1$. At a node visited by $l$ labels, send each label independently to child $c$ with probability $m(c)/m(v)$ and recurse, suppressing vertices with only one occupied child if desired. This is the exact limiting law for $k$ independent starts conditioned on success, including all branch labels. Indeed convergence at fixed depth follows by independent sampling and cone densities. The probability that a pair is still together at depth $j$ tends to $\sum_{\tau(v)=j}m(v)^2$, bounded by the maximal mass there. A union bound and truncation prove total variation convergence for the finite labelled branching skeleton. Duplicate samples and ancestral coincidences have limiting probability zero by the same truncation. In particular
\[
 \pi(v)=2m(2v)m((2v-1)/3)\quad(v>2,\ v\equiv2\bmod3),           \tag{17}
\]
zero otherwise. At 2 the deleted child is essential. At 8 the odd child is 5 and both children have positive mass. This genealogy is binary with parent-specific probabilities. Normalized by $h$, the shared lengths vanish. Keeping a cemetery event for a failed sample gives missing probability $1-p^k$ for the whole successful experiment.

With $D_{ij}=\tau(H_{ij})$ we have $d_{ij}=\tau_i+\tau_j-2D_{ij}$. The $D_{ij}$ are jointly tight. The cone version of (14), independence and truncation give jointly, independently of the limiting skeleton,
\[
 d_{ij}/h\to 2/\mu,\qquad
 (d_{ij}-2h/\mu)/\sqrt h\ \Rightarrow Z_i+Z_j,\quad
 Z_i\ {\rm iid}\ N(0,\sigma^2).                               \tag{18}
\]
Thus each pair has variance parameter $2\sigma^2$ and the Gromov product at 1 is exactly $D_{ij}$. This is finite-sample metric convergence to a star. No claim of uniform convergence over all vertices is involved.

**Even Pearson correlation vanishes.** This requires a separate estimate because a weak CLT gives no upper second moment bound. Work with two independent successful starts. Set $a=h/\mu$, $D=D_{12}$ and $s_h^2=\operatorname{Var}\tau$. From (14), $s_h^2\gg h$ by two separated quantiles and $E(\tau-a)^2=O(s_h^2)$ by the positive mass within $O(\sqrt h)$ of $a$.

For $\sqrt h\le k\le2a$ take $B=\lfloor2^{\epsilon k}\rfloor$, $\epsilon=10^{-4}$. The probability of first entry to $[1,B]$ before $a-k/2$ is
\[
 O_A(e^{-c k^2/h}+k^{-A}).                                     \tag{19}
\]
To verify this for successful starts use (16) for the first odd entry with $J=21\epsilon k$ for large $h$, paying $O_A(k^{-A})$ by increasing the exponent. At $j=\inf\{i:S_i-\lambda i>h-J\}$ a finite terminal time contributes at least $S_j>h-J+\lambda j$. If $j<h/\delta-k/(6\lambda)$, some $i\le h/\delta$ has $S_i-2i>\delta k/(6\lambda)-J\gg k$. The bound follows from the exponential submartingale of the centered sum with parameter a sufficiently small constant times $k/h$, since its log moment is $O(t^2)$ near zero. Otherwise $S_j\ge a-J-k/6$. First ordinary entry can precede the first odd one by at most $\log_2 B$ halvings. Division by the success probability costs a bounded factor.

By the uniform path lemma applied conditionally on the other arm, the chance of contact before either arm's first floor entry is $O(B^{-\eta})$. In the complement, each entry precedes or equals the common ancestor. Hence
\[
 \Pr(D\ge k)\le O_A(e^{-ck^2/h}+k^{-A}+B^{-\eta})+
             \Pr(\tau\ge a+k/2)^2.
\]
For $k>2a$ the last term alone suffices by $D\le\min\tau_i$. Integrate against $2k\,dk$. Up to $K\sqrt h$ the contribution is $o_K(h)$ by tightness for fixed $K$. Above, the errors contribute $O(h e^{-c'K^2})+o(h)$. One copy of the last probability is uniformly small as $K$ grows by (14), and the other integrates to $O(s_h^2)$. It follows that $E D^2=o(s_h^2)$. Cauchy–Schwarz and independence now give $\operatorname{Corr}(\tau_1-D,\tau_2-D)\to0$.

### 5.3. Altitude is a record question [P][R: §5.1]

Let $T_L=\sum_{v\ge L}\pi(v)$, and let $b_L$ be the least $\max(y,z)$ for two **distinct successful units** whose LCA label is $\ge L$. Then for some $\eta>0$ and all large $L$,
\[
 \Pr_\pi(L\le H\le2L)\gg L^{-1},\qquad
 c b_L^{-2}\le T_L\le C b_L^{-\eta}.                          \tag{20}
\]
Indeed $v\equiv2,8\bmod9$ has two unit children. There are $\sim2pL/9$ such successful vertices in that shell by the translation argument in §4. Each supplies $\gg L^{-2}$ by (17). Thus $b_L\le4L$ and $EH=\infty$. For a minimizing pair neither need be assumed to branch if one is ancestor of the other. In that case $b_L\ge L$ and the shell lower bound suffices. Otherwise the two disjoint child cones contain the minimizing cones, proving the lower bound.

Take $B=\lfloor b_L/5\rfloor$. This diverges since finitely many finite paths have bounded labels. Except for $O(B^{-\eta})$ the two successful arms meet only after or at their first entries to $[1,B]$, by the path lemma uniform in the partner. For fixed $B$ both entry labels are units in $(B/2,B]$ in the limit, since nonunits have only a doubling tower and the last crossing is by halving. If the labels coincide the LCA is that label, below $L$ for this $B$. If distinct their LCA equals the original one and is below $L$ by minimality. This proves (20).

Equivalently some positive power upper bound on $T_L$ holds precisely when the maximum **numerical LCA** of distinct successful units $\le N$ is $O(N^A)$ for some $A$. Both implications follow by inversion of (20). A useful exact abscissa is
\[
 \sup\{s\ge0:E_\pi H^s<\infty\}
 =\liminf_{L\to\infty}\frac{-\log T_L}{\log L}\le 1,
\]
by Markov in one direction and dyadic summation in the other. [H] Neither regular variation nor a numerical value of this abscissa is established. A claim of exponent 1 from typical cone size alone would miss rare pairs with high records.


# II. Entire dynamics

## 6. All critical points and all finite singular values [P][C]

Use
\[
 f(z)=A z+B-(Cz+B)\cos\pi z,\qquad
 (A,B,C)=((a+1)/4,d/4,(a-1)/4),\quad b=B/C,\quad L=A/C .
\]
Thus $f'=C D$ with $D=L-\cos\pi z+\pi(z+b)\sin\pi z$. Reflection gives $F_{-1}(z)=-F_1(-z)$ and $F_5(z)=F_1(z+2)-1$. The second identity translates derivatives and critical values only, not whole forward orbits.

**Theorem 132.1 [P][C].** For $F_1,G$ there is one simple real critical point $c_n$ for every $n\in\mathbb Z\setminus\{0\}$ in the open half-cell from $n$ to
\[
 n-\tfrac12(-1)^n\operatorname{sgn}(n+b).
\]
There is also one simple nonreal conjugate pair and no other critical point. Reflect for $F_{-1}$ and translate labels and points by $-2$ for $F_5$, so its missing label is $-2$. These labels distinguish maxima and minima by the sign change, with odd positive labels maxima for $F_1$.

[P] At each indicated integer $D>0$ and at the other endpoint $D=L-\pi|n+b-(-1)^n\operatorname{sgn}(n+b)/2|<0$ by direct substitution (the minimum absolute argument for $F_1$ is 1). On the square with sides at $\Re z,\Im z=\pm(N+1/2)$, $|\sin\pi z|\ge1$ and $|\cot\pi z|\le2$ for $N\ge1$ by the complex sine formula. The term $\pi(z+b)\sin\pi z$ dominates the other two terms for large $N$. Rouché counts $2N+2$ zeros including multiplicity. The real list already accounts for $2N$.

[C] In the upper half-plane the remaining zero is in the disk of radius $10^{-6}$ centered at $z_0$ below. The associated value is in the disk of radius $10^{-5}$ centered at $w_0$.
  
| Map | $z_0$ | $w_0$ |
|---|---|---|
| $F_1$ | $-.15170104+.19283136i$ | $-.05725464+.03954005i$ |
| $G$ | $-.07992307+.16025928i$ | $-.03504849+.04287609i$ |

[P][C] In `verify.py` the rational degree-44 Taylor sums give $|D(z_0)|<1.01\cdot10^{-6}$, $|D'(z_0)|>1.99$ and $|f(z_0)-w_0|<1.1\cdot10^{-7}$. The 30-place $\pi$ input is within $10^{-30}$ by Machin's formula and alternating terms through index 24. For the actual arguments $|\pi z|\le1.6$ including reduced real tests, the tail is bounded by $e^{1.6}1.6^{45}/45!<10^{-44}$, and perturbing the angle by $10^{-30}$ costs below $10^{-28}$. On the disks $|D''|=|3\pi^2\cos\pi z-\pi^3(z+b)\sin\pi z|<200$ using $|\Im z|<.2$ and $|z+b|<1$. Thus the linear term dominates the constant plus remainder on the boundary. Integrating $f'=CD$ gives the asserted value bound. Reflection fills the count and proves simplicity and completeness. For $F_{-1}$ take negative conjugates, for $F_5$ subtract 2 from the abscissa and 1 from the value. In particular all four have two genuinely nonreal critical values.

[P] An all-orders expansion is obtained as follows. Put $e=(-1)^n$, $N=n+b$ and $q=(1-eL)/\pi^2$. Then
\[
 c_n=n+\frac qN+\frac{\pi^2 q^3/6-3q^2/2}{N^3}+O(|N|^{-5}).    \tag{21}
\]
Substitute $u=c_n-n=tV$, $t=1/N$ in $eD(n+u)=0$ to get
$eL-\cos(\pi tV)+\pi(1+t^2V)\sin(\pi tV)/t=0$.
This is analytic and even in $t$ with $V$ derivative $\pi^2$ at $(0,q)$, giving a convergent series by the implicit function theorem. Coefficient matching gives (21) and recursively every higher coefficient. For rigorous enclosures at **any** index bisect the given sign bracket with rational sine and cosine bounds. If a midpoint does not separate, test two interior trisection points in parallel, one of which must separate by uniqueness. Keep a sign bracket of length at most two thirds the last. Thus no assumption about algebraicity of a zero is needed. Finite boxes in §11 use direct signs.

[P] The critical values satisfy $f(c_n)=T(n)+O(1/|n|)$ by Taylor. They have no finite accumulation. Suppose $z$ tends to infinity along a continuous curve with bounded image. Dividing by $Cz+B$ gives $\cos\pi z\to L>1$. The imaginary part is bounded by the sine-hyperbolic growth formula. Modulo period 2 the only possibilities approach the two distinct points $\pm i\operatorname{arcosh}(L)/\pi$. Small disjoint disks about all their translates trap the connected tail in a single bounded disk, impossible. Thus there are no finite asymptotic values. For a path in the complement of the critical values, any lift up to but excluding its endpoint either continues by the inverse function theorem at a bounded subsequential limit, or goes to infinity giving an asymptotic curve. Lifting in a small disk and monodromy give the usual covering, so the finite singular values are exactly those listed. The maps belong neither to class $\mathcal B$ nor to the finite-singular-set class.

### 6.1. Real fixed points and the first trap [P][C]

For $F=F_1$ the equation is $(2x+1)\cos\pi x=1$. The solutions consist of $0$, one $\xi_j\in(j-1,j)$ for $j\ge1$, and their reflections $-1-x$ including $-1$. Indeed on each positive cosine hump the logarithmic derivative $2/(2x+1)-\pi\tan\pi x$ is strictly decreasing, with value positive at the center and tending to negative infinity at its right end. At the center the product is greater than 1 except at zero. On $(-1,0)$ its absolute value is below 1. At a root,
\[
 F'(x)=1-\frac1{2(2x+1)}+\frac\pi4(2x+1)\sin\pi x,\qquad F'(-1-x)=2-F'(x).
\]
[C] The first three positive roots lie strictly between successive billionths with lower numerators $277733766,1577373244,2445707693$ by `verify.py`. [P] At 0 the multiplier is $1/2$, at $-1$ it is $3/2$. At $\xi_1$ it is between 1 and 2 by the enclosure and $\sin^2=1-(2x+1)^{-2}$, so its reflection attracts. At each later positive root the sine term has magnitude $\pi\sqrt{(2x+1)^2-1}/4>3$, hence both members repel. Repelling fixed points are Julia points by derivative growth and normality.

[P] The requested endpoint is $x_*=\xi_3$. Both $[0,x_*]$ and $[\xi_1,x_*]$ are invariant. Between 0 and $x_*$ the extrema are $c_1,c_2$, with $1<c_1<1.25$ from the derivative sign at 1.25 and $1.5<c_2<2$. The upper envelope $(3x+1)/2$ at $c_1$ gives $<2.375$ and the lower envelope $x/2$ at $c_2$ gives $>.75$. Check the endpoints directly. Since $F(x)>x$ immediately to the right of $x_*$ this trap cannot be increased slightly. This does not assert uniqueness among all invariant intervals.

For later use the four maps have repelling real fixed points with bounded gaps towards both infinities. At large real roots $\cos\pi x\to(A-1)/C\in(-1,1)$, with roots bracketing every large integer by signs at consecutive integers. The sine term in the derivative grows in modulus.


## 7. Julia curves and a global Fatou diameter bound [P]

**Theorem 132.2.** Each of the four maps has an embedded copy of $\{-1,1\}^{\mathbb N}\times[T,\infty)$ of nonreal escaping Julia points. Every Fatou component is simply connected and their diameters are bounded by a common constant for each map. In particular there are no Baker domains.

Put $H(t)=Ct e^{\pi t}/2$ in this section only. For $q=\pm1$, uniformly on $|u|\le1/4$,
\[
 f(q+it+u)/(iH(t))=e^{-i\pi u}+O(t^{-1})
\]
also after one $u$ derivative, by the two exponentials of cosine. For $t\ge T$ large, $|w-iH(t)|\le2$ has a unique inverse in $D(q+it,1/4)$ by Rouché against $e^{-i\pi u}-1$. This branch depends continuously on $t,w$ and its derivative in $w$ is $O(1/H(t))<1/2$. For address $\omega$ and $t_j=H^j(t)$ pull $\omega_N+it_N$ back through the branches at $j=N-1,\ldots,0$. Successive differences are bounded by $2^{-N}/4$, giving a continuous limit $\gamma_\omega(t)$, with $f\gamma_\omega(t)=\gamma_{\rm shift\,\omega}(H(t))$. Different heights separate under iteration since $H'>2$, and different addresses at the same height separate at the first differing disk. Properness follows from the initial height bound and compactness of the address space. This gives a family of hairs, with no assertion that it exhausts the escaping set.

At any Fatou point $z$ escaping to infinity the iterates tend to infinity locally uniformly on a small disk. Indeed any normal subsequential limit taking infinity there is identically infinity by Hurwitz for holomorphic approximants. On a smaller fixed disk of radius $r$, $\log f^j$ exists for large $j$ and has positive real part. The half-plane derivative bound gives
\[
 |(f^j)'(z)|/|f^j(z)|\le 2\log|f^j(z)|/r .                     \tag{22}
\]
On the hairs $|f'(z_i)|\ge2|z_{i+1}|$ by the normalized estimates, while $\log|z_j|=O(|z_{j-1}|)$. The chain rule contradicts (22). Thus the hairs lie in the Julia set.

For any Jordan curve in a Fatou component and its bounded interior $D$, $f^j(D)$ is bounded open with boundary contained in the image of the curve, hence in the Fatou set by complete invariance. It cannot meet a fixed unbounded connected Julia hair without the hair meeting that boundary. All iterates omit two points of this hair on $D$, so Montel proves normality there. This proves simple connectivity. A component meeting the real line is conjugation invariant and intersects it in an interval, by taking a normalized Riemann map based at a real point and using uniqueness under conjugation. Real repelling fixed points therefore bound the length of every such intersection by a constant $W$.

**Horizontal width.** Suppose $f(U)\subset V$ for Fatou components. On $x=n+1/2$,
\[
 \Im f(x+iy)=Ay+(-1)^n(Cx+B)\sinh\pi y .
\]
Thus a path in $U$ crossing a whole unit strip $[n-1/2,n+1/2]$ far from zero forces a real image in $V$. Take the subcrossing staying in the strip. Either it meets the real line or the two endpoint imaginary parts of the image have opposite signs. At such a real image, with $c=\cos\pi x\cosh\pi y$, elimination of $\sin\pi x\sinh\pi y$ gives
\[
 \Re f=Ax+B-(Cx+B)c+Cy^2(A-Cc)/(Cx+B).
\]
Far to the right, in an odd-centered strip $c\le0$ and this is $\ge Ax+B$. In an even-centered strip it is $\le Ax+B+O(1)$. Indeed if $Cc<A$ and $y\ne0$, the zero imaginary part implies $|\sin\pi x|\le A/(\pi|Cx+B|)$, so $\cos\pi x\ge1/2$ and $y$ is bounded. The other cases follow immediately. Far to the left reverse the inequalities. Therefore a long segment of the projection of $U$ on the positive side would give real points in $V$ separated by at least $A$ times its length minus a constant, using an even strip near its left end and an odd one near the right. Reverse their order on the negative side. Since $V\cap\mathbb R$ has length at most $W$, the real width of every $U$ is bounded by $W'$.

**Vertical width.** For $z,w$ in one component with $|\Im z|\ge|\Im w|+K$, $K$ sufficiently large, $|f(z)|\ge4|f(w)|+4(K+W')$. Indeed $|z|\ge|w|-W'$, $|f(w)|\ll(1+|w|)e^{\pi|\Im w|}$ and at large imaginary height $|f(z)|\gg |z|e^{\pi|\Im z|}$. Since $|\Re f(z)|\le |f(w)|+W'$, the imaginary gap persists forever. But $|f'|\ge2$ there by the same exponential formula, contradicting the uniform derivative bound of $4W'/r$ for every iterate on a fixed disk $D(z,r)\subset U$, from the real-part estimate for holomorphic functions. Connectedness bounds vertical width by $2K$. This finishes the theorem.

[P] In particular the Julia set is connected. Each bounded simply connected component has connected boundary, for example as the intersection of nested compact connected closures of outer annuli in a Riemann parametrization. Between two Julia points use the segment's Julia portion together with the boundaries of all complementary components met. Any continuous two-coloring extends to the segment by filling each omitted interval with its endpoints' common color. At accumulating intervals continuity follows by taking the nearest endpoint. Hence both Julia points have the same color. This excludes describing the whole Julia set as disjoint bouquet strands.

[P] A stronger size bound will be useful. For a Fatou point $w$ let $R(w)=\sup_{z\in U(w)}|z-w|$. Then
\[
 R(w)\ll (1+|w|)^{-1}.                                        \tag{23}
\]
Choose small $\epsilon>0$ with $C\cosh\pi\epsilon<A$. For $|\Im w|\ge\epsilon$ and $|u|\le\min(\epsilon,1/4)$, the sine product for the cosine difference gives $|\cos\pi(w+u)-\cos\pi w|\gg e^{\pi|\Im w|}|u|$. Thus $|f(w+u)-f(w)|\gg |w||u|$ for large $|w|$, and connectedness plus the diameter bound give (23). Otherwise $|f(w)|\asymp|w|$ for large $w$ with upper constant $M$, and cosine is bounded throughout $U(w)$. Set $r=\min(R(w)/2,1/8)$. At one of the radii $r,r/2$ a point $z$ of the component has $\operatorname{dist}(z+w,2\mathbb Z)\ge r/4$. Indeed the two radii cannot both come strictly closer than $r/4$ to the same reflected lattice point, nor to distinct ones by their spacing. The sine product gives a cosine difference $\gg r^2$, so $|w|r^2\ll R(fw)+r$. Thus $r=R(w)/2$ eventually and $b(w)=|w|R(w)$ satisfies $b(w)^2\ll b(w)+b(fw)$. Above a fixed threshold including the other cases this forces $b(fw)>(M+1)b(w)$ perpetually, contradicting the uniform diameter bound and growth $\le M^j|w|$ along such an orbit.

[P] These conclusions exclude periodic escaping components and multiply connected wandering. **[R: Prochorov–Rempe–Waterman, *Absence of bounded-orbit wandering domains*, abstract and main result, September 2026 preprint](https://arxiv.org/abs/2609.28279)** also excludes wandering with bounded forward orbit if that input is used. [H] We do not decide existence of escaping or oscillating wandering components. Bounded diameters do not bound the sequence of their centers.

## 8. Integer cycles and integer components [P]

For a positive integer cycle of length $S$ with $K$ odd inputs the multiplier is exactly
\[
 \Lambda=\frac{a^K}{2^S}=\prod_{n\ {\rm odd\ on\ cycle}}\left(1+\frac{d}{an}\right)^{-1},
 \tag{24}
\]
since the derivative at an integer is its branch slope and the height ratios telescope. Thus it attracts for $d>0$ and repels for $d=-1$. For an attracting cycle the union of its immediate components contains a critical point. Indeed maps between successive components are proper by boundedness and complete invariance of the Julia set (a boundary limit cannot map to an interior point). They are onto by openness and properness. Without a critical point all would be unbranched coverings of simply connected domains and thus isomorphisms. The return would be a disk automorphism fixing an interior point with derivative of modulus below 1, impossible. This is the immediate-basin capture argument, with no need for an assumption on an asymptotic tract; for $F_1$ the fact is credited to Chamberland (Ch) by (LR).

For $F_1,F_{-1},G$ there is also **no attracting cycle off the real line**. By §6 the nonreal critical values have modulus below $1/10$. The disk $|z|\le1/10$ is contracted towards zero since
\[
 |f(z)|\le |z|/2 + (1+4/10)\pi^2\cosh(\pi/10)|z|^2/8
 < .7 |z| \qquad(0<|z|\le1/10).
\]
The bound follows by the cosine series around 0. The two nonreal critical points thus feed zero, and every other critical point has real orbit. An attracting cycle disjoint from the real line would have no available critical point. [H] This reasoning does not classify the nonreal critical orbits of $F_5$.

[P] For $F_1$, and verbatim for $F_5$ (erratum `E3`: the §5.1 sparsity bound covers fixed positive odd offsets and (24) gives attraction for $d>0$), a positive integer belongs to the Fatou set **exactly when** it is eventually periodic. Moreover no component contains two different positive integers. The latter follows from the intervening real Julia fixed points and connected real intersections. For the former direction, a nonrepeating integer orbit $n_j$ tends to infinity and $\sum 1/n_j$ is bounded by an absolute constant by octave sparsity (§5.1, elementary counting part). Thus $A_j=(F^j)'(n)=3^{K_j}/2^j\asymp n_j/n$ by the telescoping correction factors. It tends to infinity, impossible on a Fatou disk by the uniform horizontal width derivative bound. Conversely (24) and complete invariance give membership. For $n\in\mathcal B_1$ different integers are therefore in distinct immediate or preimage components, even when joining at the next iterate.


## 9. The basin at an integer [P][C]

### 9.1. Exact real intervals

Write $I_n=(n-\delta_n^-,n+\delta_n^+)$ for the real component of the basin of the integer pair containing $n\in\mathcal B_1$. Define $R_1$ as the first root above 1 of $F^2(x)=x$. Then
\[
 1.023<R_1<1.03,\quad R_2=F(R_1),\quad
 L_2=\max\{x<2:F(x)=R_1\},\quad F(L_1)=L_2,\quad .8<L_1<1 .
\]
We have $I_i=(L_i,R_i)$ for $i=1,2$. For general $n$ take the component containing $n$ of $(F^{\tau(n)})^{-1} I_1$ on the line. This is an exact algorithm by first boundary hits on each side.

Here are details of the enclosures. At an integer $n$, with $s_n=1/2$ or $3/2$ and $e_n=(-1)^n$,
\[
 F(n+u)-Tn=s_n u+e_n(2n+1+2u)(1-\cos\pi u)/4 .               \tag{25}
\]
For $0<u\le.023$ use $1-\cos t\in[t^2/2-t^4/24,t^2/2]$. The positive displacement of the first image from 2 is at most $u(1.5-3.68u)$, so $(F^2(1+u)-1)/u$ is at most
$.5(1.5-3.68u)+1.234\cdot5.069u(1.5-3.68u)^2$.
This increases to less than 1. [C] At 1.03 the first image exceeds 2.041 whose image exceeds 1.0301. The needed endpoint comparisons are checked in `verify.py`. [P] $F$ increases on $[.8,1.03]$ and $[2,2.05]$ by the critical brackets and derivative signs. For $0\le y\le.2$,
$F(2-y)\ge1-.5y+5y^2\ge.9875$, while for $y\le.04$ it is at most $1-.5y+6.25y^2\le1$. Since $F(1.8)>1.03$, $1.8<L_2<1.96$. Also $F(.8)<1.8$, $F(.98)>1.96$, so $.8<L_1<.98$. The first interval maps onto the second and the second into $[.98,R_1)$. For $0<u\le.02$, $0<2-F(1-u)\le1.575u$, giving $1-u<F^2(1-u)\le1$. From $(1,R_1)$ the second iterate decreases strictly while staying above 1. Thus all interior points converge, whereas endpoints land on the distinct boundary cycle. The preimage description follows by continuity and basin invariance.

### 9.2. Exact order of the conformal radius [P]

Let $r(n)$ be the derivative at 0 of the Riemann map onto the component, normalized at $n$ with positive derivative. Continue the integer orbit around the pair forever. Set $W_j=n_j A_j$, $S=\sum_{j\ge0}W_j$, $M=\max W_j$, $P_n=\max n_j$. Then
\[
 \boxed{\quad r(n)\asymp S^{-1}\asymp
 \frac{n}{\sum_{0\le j\le\tau} n_j^2},\qquad
 \frac{c n}{P_n^2}\le\delta_n^-\le\frac Cn,\qquad
 \delta_n^+\asymp\frac1n.\quad}                              \tag{26}
\]
Constants are absolute. Up to $\tau$ the correction factors are bounded above and below by the injective path estimate of §5.1, so $A_j\asymp n_j/n$ and in particular $\Lambda_n=A_\tau\asymp1/n$. The pair tail is geometric every two steps. Thus $M\asymp P_n^2/n$ and the two expressions for $S^{-1}$ agree in order. The upper bounds on both real sides follow from (23).

For displacements $u_j$ along an orbit write $v_j=u_j/A_j$. For small $n_j|u_j|$ equation (25) gives
\[
 \frac1{v_{j+1}}=\frac1{v_j}
 -\frac{\pi^2}{4}\frac{e_{n_j}(n_j+1/2)}{s_{n_j}}A_j
 +O(n_j|u_j|W_j).                                            \tag{27}
\]
This is the expansion of the reciprocal of $1+O(n_j|u_j|)$, with absolute error constant, valid for nonzero complex displacements. For a disk $|u_0|<c/S$ with $c$ small, induction gives $|v_j|\le2|u_0|$ by summing the absolute increments in (27), so $u_j\to0$. Equivalently this follows from $|u_{j+1}|\le s_{n_j}|u_j|+O(n_j|u_j|^2)$. This disk is in the component, giving the lower conformal bound.

For even and odd partial sums $E_t,O_t$ of $W_j$ over $0\le j<t$, telescoping $W_{j+1}=s_{n_j}^2 W_j+\mathbf1_{\rm odd}(3/4)A_j$ gives
\[
 3E_t=4(n-W_t)+5O_t+3\sum_{j<t,\ n_j\ {\rm odd}} A_j.
\]
The signed sum in (27) without $\pi^2/4$ is at least $2E_t-O_t\ge (E_t+O_t)/2-2M$, and at infinity at least $S/2$. For negative real $u_0$ the sign persists while $n_j|u_j|$ is sufficiently small. Summing (27) for $1/|v|$ gives $1/|v_t|\ge1/|u_0|-C M$ in that regime by absorbing the errors into the positive partial sum. Starting with $|u_0|\le c/M$ for sufficiently small $c$ closes the induction, proving the left lower bound.

Suppose now that $r(n)S$ can be arbitrarily large. Start at $u_0=1/S$. By the Koebe quarter theorem and Schwarz on the contained disk the inverse Riemann coordinate has modulus at most $4/(r(n)S)$. The coordinates at all later times are no larger by Schwarz. Koebe growth and $r(n_j)\ll1/n_j$ from (23) imply $\sup n_j|u_j|=o(1)$ along this sequence. All displacements stay positive. Yet summing (27) makes $1/v_t$ eventually negative since $\pi^2/8>1$. Contradiction. This proves the upper conformal bound without assuming the return maps univalent.

**Right side [P][C].** Following the right-tube method of [Lygeros–Rozier, Lemma 2.4 (p. 5) and Theorem 3.3 (p. 7)](https://arxiv.org/pdf/1402.1979#page=5), set $s=\pi^2 n u\in[0,3.5]$ and $s'=\pi^2 Tn (F(n+u)-Tn)$. For $n\ge2$ the range is preserved. Indeed even steps give
$0\le s'\le s/4+(1+1/(2n)+s/(\pi^2 n^2))s^2/8<3.5$.
For odd $n\ge3$ use (25). Nonnegativity follows from $1.5-(1+1/(2n)+s/(\pi^2n^2))s/4>0$. The upper bound is
$(1.5+1/(2n))(1.5s-.987(1+1/(2n))s^2/4)\le3.375/.987<3.5$ by the cosine bound and maximizing the quadratic.

Every successful $n>40$ passes 16, 13 or 40, except possibly $3\cdot2^k$, by tracing the two children from 2 through 4, 8, 5, 10 and 20. For the exception $S=O(n)$ by the initial halvings. [C] From each gate the whole right tube enters $[1,1.023)$ by `verify.py`. For an even input the upper displacement map is $u/2+1.234(2n+1+2u)u^2$. From 13 the image displacement at 20 is bounded by the maximum of $1.5u-33u^2$, below .0171, and from 40 the even bound gives the same cutoff. At 5 use $1.5u-13.5u^2$ on $0\le u\le.05$. These odd bounds follow from the fourth-order cosine estimate on the indicated ranges (at 13 use $u\le3.5/(9.869\cdot13)$). The final displacements for 16,13,40 are respectively below $.022794,.020025,.020025$. [P] This and finitely many open neighborhoods complete (26).

**Sharpness [P].** Put $q=3^{k-1}$, $P=2q$, $m(v)=2^k(2^v+1)/3^k-1$ for $v=q,3q$. These are integers by cubing $2+1\equiv0\bmod3$ successively. The first $k$ steps are odd and lead to $2^v$ by the identity for $T(x)+1$ on odd inputs. For large $k$ compare
\[
 n_A=m(3q),\qquad n_B=2^P m(q).
\]
Both first hit 1 after $k+3q$ steps with the same $K=k$ and identical $\Lambda_n$, and $n_A/n_B\to1$. For $A$, $M,S\asymp n_A(9/4)^k$ by the odd run and subsequent halvings. Negative real displacements in the interval expand by at least $3/2$ through every odd step by (25), remaining to the left since all component displacements are smaller than 1 by the fixed points. Applying (23) after the run gives $\delta^-_{n_A}\ll (4/9)^k/n_A$. For $B$ the initial halvings give $M,S\asymp n_B$, as $4^{-P}(9/4)^k$ tends to zero. Thus both bounds for the left side are sharp along explicit families. Neither $r(n)$ nor $\delta^-_n$ has order $g(\Lambda_n)/n$ for any single function $g$.

**An actual scale limit [P].** Along $n=2^k m$ with $m$ fixed successful, $\pi^2 n\delta_n^-\to8$, $\pi^2 n\delta_n^+\to6$, and $\pi^2 n r(n)$ tends to the conformal radius at 0 of the immediate basin of $P(z)=z/4+z^2/8$. Indeed the one-step maps in coordinates $\pi^2 n(z-n)$ converge locally uniformly to $P$ by (25). The rescaled domains contain a common small disk by the disk proof and lie in a common bounded disk by (23). Every compact connected neighborhood of zero in the immediate basin eventually lies in these domains, by sending it into the small disk in a fixed finite number of steps and using local convergence. Conversely any subsequential limit of normalized Riemann maps is nonconstant and univalent. All iterates of $P$ on its image are bounded by the same bound by passage through fixed finite products. Normality and convergence near zero imply convergence to zero throughout that image. Compact exhaustion with the inverse maps (Schwarz on the common disk, then normality) proves surjectivity onto the immediate basin. Finally the real interval is $(-8,6)$ by direct iteration of $P$, with all points outside its closure tending to infinity. The compact inclusion gives the lower endpoint bounds and escape outside the closure contradicts the common disk bound for any larger limiting intervals.


## 10. Escape, companion cycles and the analytic obstruction

### 10.1. Full dimension at maximal real growth [P]

For $F_1$ let $I$ denote the real positive points tending to infinity. Even the subset in the Julia set for which $F^j(x)/(3/2)^j$ has a **strictly positive finite limit** has Hausdorff dimension 1. The separated-set entropy in the Euclidean metric is infinite on a compact set of such initial points. Under the convention taking the supremum over compact forward-invariant subsets of $I$ there is no nonempty test set.

Here is a construction with gaps. On $J_m=[2m,2m+1]$ for positive integers $m$ the map is increasing with image $[m,3m+2]$, by the derivative formula. For large $m$ keep all children $J_l$ wholly inside
\[
 [3m+2-2m/(\log m)^2,\ 3m+2-m/(\log m)^2].
\]
There are $\asymp m/(\log m)^2$ choices, separated by at least one. For a retained preimage $x=2m+1-u$ the exact loss from $3m+2$ is
$1.5u+(2x+1)(1-\cos\pi u)/4$. Therefore $u\asymp1/\log m$ and $F'(x)\asymp m/\log m$. Along a branch $m_{j+1}/m_j=3/2+O((\log m_j)^{-2})$, at least $4/3$ for a sufficiently large initial label. The relative errors are summable uniformly, so $\log m_j=j\log(3/2)+O(1)$ and the normalized heights have positive limits. No larger exponential rate is possible by $F(x)+1\le1.5(x+1)$ on the positive axis.

Nested inverse intervals contract to single points by the lower derivative bound on each retained preimage. The derivative product grows as $\exp(\tfrac12\log(3/2)j^2+O(j\log(j+2)))$, contradicting (22) at every such point. Assign equal mass to every child at each vertex. The largest level-$j$ mass is at most $\exp(-a j^2+O(j\log(j+2)))$, $a=\log(3/2)/2$. Distinct level-$j$ intervals are separated by at least $\exp(-a j^2-Cj)$ using the first differing child gap and $|F'|\ll m$ on each parent. Choose $j$ so that an interval's small length lies between the consecutive lower gap bounds at $j+1,j$. Its mass is at most twice the level-$j$ bound, hence $O_s(|I'|^s)$ for that interval $I'$ for any $s<1$. Summing over covers proves the dimension claim. Taking one extension per level-$j$ prefix yields $\exp(a j^2+O(j\log(j+2)))$ points separated by at least one in the first $j+1$ observations. This also gives infinite Bowen covering entropy with the Euclidean metric, since every order-$j$ dynamical ball of radius below $1/2$ meets at most one prefix and its mass decays faster than any exponential. An interval covering graph alone does not give an interval of escaping points.

### 10.2. The normalized right side and forced companion cycles [P]

Consider $F_d$ with $d=1,5$, a large positive integer $n$, its image $n'$, and coordinate $v=n(x-n)$. Write $s=1/2,3/2$ as appropriate, $e=(-1)^n$, $a_n=s n'/n$. The step in the new coordinate is
\[
 P_n(v)=n'(F_d(n+v/n)-n')=a_n v y_n(v),\qquad
 y_n(v)=1+\frac{e\pi^2}{4s}v\left(1+\frac d{2n}+\frac{v}{n^2}\right)
 \operatorname{sinc}^2\!\left(\frac{\pi v}{2n}\right),           \tag{28}
\]
where $\operatorname{sinc}(z)=\sin(z)/z$ continuously at zero. On $[0,h]$, $h=7/20$, the limiting quadratics are $v/4+\pi^2v^2/8$ and $9v/4-3\pi^2 v^2/8$. Both map $(0,h]$ strictly into $(0,h)$ with ratios bounded away from zero (odd maximum $27/(8\pi^2)<h$). These properties persist uniformly at large $n$. Moreover for some absolute $\kappa>0$,
\[
 |y_n(v)+v y_n'(v)|\le y_n(v)^2(1-\kappa v^2).                 \tag{29}
\]
Indeed $y\ge1-7\pi^2/120+o(1)>.42>\sqrt2-1$, $vy'=y-1+O(v^2/n^2)$, and $|y-1|\gg v$. The gap $y^2-|2y-1|$ is $(y-1)^2$ when $y\ge1/2$ and at least $.42^2+2(.42)-1>0$ otherwise.

**Theorem 132.3.** (Not effective: (29) holds only for large $n$; a Stage-2 float scan for $d=5$ finds $\kappa>0$ from $n\approx300$, so the period-27 cycles of $F_5$ at 187 and 347 are numerical agreement, not instances; note `M3`.) For any sufficiently high positive integer cycle (minimum sufficiently large) of either map, each interval $[n,n+h/n]$ at a cycle vertex contains exactly three fixed points of the period return. Besides the integer there is a repelling point followed by an attracting point. These constitute two distinct noninteger cycles of the same exact period. The right critical point at every odd vertex is attracted to the noninteger cycle. At least one even left critical point lies in the immediate basin of the integer cycle.

To prove this, the product $\Lambda$ in (24) tends uniformly to 1 as the minimum tends to infinity, since $-\log\Lambda\le(d/3)\sum 1/n_j$ on the cycle and the reciprocal series over **all** periodic points converges by §5.1. Let $w_0=1,w_{j+1}=a_{n_j}w_j$, $w_S=\Lambda$, $A_*=\sum_{j<S}w_j$. For the even and odd sums $E,O$ of these weights, $.75 E\ge1.25 O$ by telescoping, since $a_n=1/4$ or $9/4+3d/(4n)$. Therefore
$B_*=\sum_{j<S}y'_{n_j}(0)w_j\ge c A_*$
by the coefficients $\pi^2/2$ and $-\pi^2/6$ in (28) up to $o(1)$.

For the return $P$ and $0<v\le\epsilon/A_*$, with $\epsilon$ a sufficiently small fixed constant,
\[
 P(v)=\Lambda v(1+B_*v+O(A_*^2v^2)),\quad
 P'(v)=\Lambda(1+2B_*v+O(A_*^2v^2)).
\]
Indeed for $u_j=v_j/w_j$ the recurrence is $u_{j+1}=u_j y_{n_j}(w_j u_j)$. Bounding the products by $\exp(C\sum w_j |u_j|)$ first closes $|u_j|\le2v$ by induction, then gives $u_j=v(1+O(A_*v))$. Expand the products of $y$ and $y+v_j y'$ using the uniform second derivative bound to get the two formulas. Hence the return is below the diagonal immediately after zero, above it at $\epsilon/A_*$ for high cycles, and below at $h$. Every positive root in the small range has $P'>1$ by subtracting $P(v)/v$.

At any larger root $\sum v_j\ge c_\epsilon>0$. Otherwise $v_j=w_jv\exp(O(\sum v_i))$ would give sum $\ge\epsilon/2$. If all $v_j\le\delta$ for a sufficiently small fixed $\delta$, telescoping their increments with coefficients $a_n-1+O(\delta)$ gives $\sum_{\rm even}v_j\ge\sum_{\rm odd}v_j$. Thus $\sum\log y_{n_j}(v_j)\ge c'\sum v_j$, contrary to its value $-\log\Lambda\to0$. So some $v_j\ge\delta$. By (29)
\[
 |P'(v)|\le\prod a_{n_j}y_{n_j}(v_j)^2(1-\kappa v_j^2)
 \le\Lambda^{-1}(1-\kappa\delta^2)<1 .
\]
All crossings are strict with the stated orientations, so there is exactly one of each. The boxes are disjoint and follow the integer itinerary, proving exact period. The small root is $O((1-\Lambda)/A_*)$ by the first expansion, so all its transported coordinates are $O(1-\Lambda)$. Denote these separators by $r_j$ in local coordinates.

For completeness the argument applies also to the doubled word since $\Lambda^2\to1$ and all product estimates are unchanged. Thus $P^2$ has the same three fixed points with the same displacement signs as $P$. Each one-step map takes inputs above $r_j$ to outputs above $r_{j+1}$, by monotonicity near zero and uniform positivity away. Below the separator the increasing near-zero maps preserve the lower side. To see convergence, if $P(x)>x$ then all later iterates are $>x$. Otherwise before the first crossing back choose an orbit value $y>x$ with $P(y)\le x$ and a $z\in(x,y]$ with $P(z)=x$. Let $t<z$ immediately precede the first iterate $\ge z$. Then $t\ge x$ and some $u\in(t,z]$ has $P(u)=t$, giving $P^2(u)=P(t)\ge z\ge u$ despite $P(u)<u$. This contradicts the sign agreement. Reverse inequalities for a decreasing step. If liminf and limsup were distinct, every increasing-step source would be at most the liminf, every decreasing-step source at least the limsup. Infinitely many transitions in both directions would give a two-cycle by continuity. Hence the iterates converge, and the repelling root cannot be reached or approached from the strict upper side. The crest coordinate tends to $3/\pi^2<h$ by (21), above the separator. The last claim now follows from immediate capture, (23) and the unique nearby critical label in §6. This proof locates the capturing point at a cycle vertex. [H] It does not bound that vertex by a constant times the minimum over arbitrarily large cycles.

### 10.3. If an integer escapes [P]

A further consequence of (29) distinguishes a wandering component from a Baker domain. If a positive integer orbit of either positive triple map escapes, then sufficiently far along it the open right intervals $0<v<h$ lie in **escaping wandering Fatou components**. In particular there are escaping real critical points at all sufficiently late odd vertices.

Here is the complex stability argument. In reciprocal coordinates $w=1/v$, put $Q_n(w)=1/P_n(1/w)$. On $w\ge1/h$,
$|Q_n'(w)|\le a_n^{-1}(1-\kappa/w^2)$ by (29). This estimate with the factor replaced by 1 holds on disks of a fixed radius $\epsilon>0$ about every such $w$. Indeed $a_n Q_n(w)=w/y_n(1/w)$, whose second derivative is $O(w^{-3})$ uniformly on small fixed disks. This follows from (28), the lower bound on $y_n$ and bounded first two derivatives on a uniform neighborhood of $[0,h]$ (direct differentiation cancels the linear terms). Reduce $\epsilon$ so the derivative variation is absorbed by the margin. Along the tail of the orbit,
\[
 \prod_{i<j} a_{n_i}=(n_j/n_0)^2
 \prod_{i<j,\ n_i\ {\rm odd}}(1+d/(3n_i))^{-1}\to\infty
\]
by injective path sparsity, and the infimum is positive. Thus a small complex disk around each starting reciprocal coordinate stays within $\epsilon$ of the moving real coordinate by induction, using these partial products. Transforming back proves locally uniform escape. The components must wander since a repeated one would be a periodic escaping component. Odd vertices occur infinitely often and (21) places the crests in the indicated intervals.

For $F_1$ conversely every sufficiently high odd crest tracks its integer within the right tube of §9 until a visit to 1 or forever. In the former case it stays bounded by §6, in the latter a bounded integer orbit gives a bounded real orbit. Hence existence of a divergent positive integer is equivalent to escape of some sufficiently high odd crest, and implies escape of infinitely many. **[R: LR, Corollary 3.4]** The equivalence of attraction of all odd crests $c_n$, $n\ge7$, to $\{1,2\}$ with the whole $3x+1$ problem (cycles included) is due to Lygeros–Rozier; what is new here is the divergence-only form together with the wandering-domain description (erratum `E4`). [H] The full-dimension construction does not decide this, the existence of an escaping real interval without an integer escape, or the fate of every even-label critical orbit.


### 10.4. What interpolation can and cannot tell us [P]

For $F_{d,\alpha}=F_d+\alpha\sin\pi z$ all integer arrows persist. For any particular simple critical point the implicit function theorem gives
$c'(0)=-\pi\cos(\pi c)/F_d''(c)$ and the critical value derivative is $\sin(\pi c)$. In (21) the leading $q$ becomes $(1-\pi\alpha/C-eL)/\pi^2$ by the same substitution. The expansion is uniform on compact parameter sets for large $|n|$. The integer cycle multiplier is
\[
 (1/2+\pi\alpha)^{S-K}(3/2-\pi\alpha)^K .
\]
At either zero it is superattracting for a mixed cycle. At $\pi\alpha=1/2$ it is 1, and at sufficiently large modulus it repels. On a strictly attracting parameter neighborhood every compact subset of the corresponding basin persists locally, by a small contracting return disk, finite-time continuity and a finite subcover. The same holds for an individual captured critical point under continuation. Global continuous motion of whole basin boundaries across neutral parameters is not implied. Stability itself changes while the integer system is fixed.

There is also an interpolation obstruction at arbitrary height **with derivatives preserved**. For a concrete integer edit take odd positions $5,11$ with offset 7 instead of 1. Its shortcut cycle is $5,11,20,10$, with multiplier $9/16$ if the integer derivatives are unchanged. For any finite set $E$ of altered integer arrows add to $F_1$
\[
 \sum_{m\in E}(T_{\rm new}(m)-T(m))\operatorname{sinc}^2(\pi(z-m)).
\]
At every integer this has precisely the prescribed change and derivative zero. This particular formula alone does not preserve the canonical singular set.

For a stronger exact obstruction one may plant the same four-cycle scaled by any positive odd $q$ by changing the two odd offsets to $7q$. These two edits are finite, although their sizes grow with $q$. Each has multiplier $9/16$ and a nearby supply of critical points can be enforced even without invoking a global basin theorem. For example use instead an entire interpolant that at each cycle point $m$ has the same value and derivative as this edited extension and is arbitrarily close, on small mutually disjoint disks, to the local models below. We give an explicit construction to avoid an approximation assumption.

Let the four labels in cyclic order be $m_0,\ldots,m_3$, $m_0=5q$, and $s_i$ their prescribed slopes. In local coordinates take the three maps at $m_1,m_2,m_3$ to be linear $u\mapsto s_i u$, and the one at $m_0$ to be $u\mapsto s_0u+M u^2$ with $M$ large. For fixed $q$ start from the edited interpolant $f_0$ and add
$\sum_i (M\mathbf1_{i=0}-f_0''(m_i)/2)(z-m_i)^2\operatorname{sinc}^4(\pi(z-m_i))$.
Every integer jet through first order is unchanged. In local coordinates $v=M(z-m_i)$ the maps converge on compacta with derivatives to $s_i v+\mathbf1_{i=0}v^2$. The limiting return at $m_0$ is $v\mapsto(3/8)(1.5v+v^2)$. Its critical point $-.75$ and the interval $[-.8,0]$ are in the basin of zero, since the absolute ratio there is at most $9/16$. The continued real critical point is in the same immediate component as $m_0$ for large $M$, by uniform convergence of a fixed iterate on this interval into a small invariant contracting disk. Thus a critical point at height comparable to the minimum can coexist with the edited data at arbitrarily high scales. This is a countermodel to an inference using only those data. No claim is made that these interpolants have the canonical formula or its full rigidity.

**[P] Boundary of the obstruction.** Even for the canonical formula the companion theorem shows why observing attraction of odd critical orbits without naming the attractor cannot exclude cycles. A proof that every sufficiently high odd crest goes to the specific integer pair would be qualitatively different, contradicting both §10.2 and §10.3 for sufficiently high counterexamples. One would still have to handle finite exceptions, including cycles with small minima. [H] This missing global selection of the destination is not proved by a local capture theorem, and no impossibility of all complex-analytic approaches is claimed.

# III. Reproducibility and adversarial review

## 11. Finite certificates [C][P]

Run on GNU/Linux with GNU C on LP64, Python 3 and GNU MPFR (≥ 4.2, providing `mpfr_cospi`). No downloads, randomness, external data files or prebuilt scratch binaries are needed. From a fresh copy of the bundle directory `w116a/` (sources `mass.c`, `census.c`, `orbits.c`, `verify.py`, `replay.sh`, `SHA256SUMS`):

```bash
(ulimit -v 240000 && timeout 12s ./w116a/replay.sh)
```

The driver changes to its own directory, so it is relocatable (Stage 2 ran it in a fresh directory: exit 0, 10/10 digests, 6.4 s). Its MPFR compile line names a host-specific include directory; on another host substitute the local MPFR include and library paths (erratum `E7`). The shell compiles inside the bundle directory, overlaps the small-memory interval run with the integer calculations, and hashes every regenerated data file against the supplied `SHA256SUMS`. All integer shifts of signed negatives in C use GCC arithmetic shift. Assertions are part of the certificate.

### 11.1. Exact coalescence tables [C]

`mass.c` stores the two active layers of (2), coalescing equal states by addition of integer multiplicities. The fields in `ternary.txt` and `quinary.txt` are multiplier, shift, depth, first count, cumulative count, surviving **stored** states. Each of the two counts has denominator $2^s$. The last column depends on pruning and is not a survival probability. With $r$ steps left, prune $m>r$ and $b<-2^r/4$. Indeed cancellation requires $b=a^m u_X-u_Y$ in the suffix with $u_Y\le2^{r-k}(1-(2/a)^k)/(a-2)\le2^r/4$ by putting all ones last (check $k=0,1$ separately). This remains valid for earlier absorption by persistence. Weight sums are bounded by $2^{56}$ and powers and intercepts have checked signed headroom. The packed key uses the signed intercept above six low bits. Hash collisions are resolved by full key comparison. `verify.py` repeats the full residue calculation independently through 14 and checks the accumulation and the Wave 110B depth-24 checksum.

First-hit numerators for $a=3,h=1$, in order from 1 to 56, eight successive times per row, are

```text

0 0 1 1 2 2 3 4
6 11 19 34 60 106 190 341
623 1148 2124 3963 7451 14072 26699 50913
97379 186769 359164 692079 1336125 2583668 5002992 9701007
18831364 36594031 71181933 138581314 270031575 526578515 1027613844 2006798034
3921584878 7668141740 15002963695 29370243602 57526910624 112734491839 221031241437 433564004317
850836869693 1670413825338 3280797880277 6446216287340 12670482008933 24913697485299 49004228719811 96421404080949
```

At depth 56 the cumulative numerator is 34318495333206287. [H] These finite tables are pre-asymptotic: $s^{3/2}c_s(1)$ rises from about $0.34$ at $s=20$ to $0.56$ at $s=56$, so they are not numerical evidence for the exponent in (11), which rests on the proof alone (note `M4`). For 5 the first positive mass occurs at 11. At 32 the first and cumulative numerators are 564619 and 26742649. At depth 12 the cumulative control counts out of 4096 are

| map / shift | 1 | 2 | 3 | 4 | 5 | 6 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $3x\pm1$ |1476|900|407|532|494|252|265|
| $3x+5$ |0|0|0|0|1476|0|900|
| $5x+1$ |3|17|178|16|35|89|16|

`census.c` computes first clocks by descending to an already tabulated start, with checked time and height guards. Two 14-bit affine lookups independently provide the 28-step image and count. For each $h$ the left starts are exactly $1,\ldots,10^7$. The maximum first time over the extended table is 429. Columns give merger through 28, equal first times, equal first times and odd counts, and eventual balanced merger allowing traversal of the root cycle. For the last column equality of $2K-\tau$ is necessary and sufficient since the tail has period 2 with one odd step. This is a finite population, not Haar data.

```text

h B28 same_tau same_tau_K ever_balanced
1 4260491 4964705 4964705 4964708
2 3126466 4028820 4028820 4028824
3 2059535 3107039 3107039 3107043
4 2376329 3411909 3411909 3411917
5 2190014 3219759 3219759 3219768
6 1705092 2815855 2815855 2815864
7 1493362 2597613 2597612 2597621
8 1834558 2970201 2970201 2970212
9 1434561 2555378 2555378 2555386
10 1620784 2748359 2748359 2748374
11 1343892 2496487 2496486 2496498
12 1381137 2556379 2556379 2556390
```

### 11.2. Critical orbit tables [C]

`orbits.tsv` uses label $n$ of §6, covering both extrema per period through period index 2000 in either direction with spare endpoints. `T` rows give id, $a,d$, exact period, central integer $m$, offset $u$ and radius exponent $k$. The box is
$[m+u/2^{61}-2^{-k},m+u/2^{61}+2^{-k}]$.
`C` rows give $a,d,n$, offset $u$, radius numerator $v$, trap id, steps, refinement precision, and peak lower bound for unresolved cases. The critical point is in $n+2^{-61}[u-v,u+v]$. For $d=-1$ reflect the trap at zero. A negative id is **unclassified**. Each orbit certificate is a finite inclusion into a verified attracting box or a lower bound for a finite maximum.

The full list of trap boxes follows. A nonzero offset certifies a noninteger periodic point because the box excludes all integers. A zero offset is checked by the integer return itself. The displayed sample includes traps near zero even when no counted orbit enters them.

```text

T	0	3	1	1	0	0	7
T	1	3	1	2	1	0	10
T	2	3	1	2	1	443948351914076048	8
T	3	3	1	11	-17	19663168068124	20
T	4	3	1	11	-17	-6290657787517932	12
T	5	3	1	1	-1	-640410463149388633	7
T	6	3	1	3	-5	2907454446120084	14
T	7	3	1	3	-5	-106073707003053828	9
T	8	3	5	1	0	0	7
T	9	3	5	3	1	0	9
T	10	3	5	2	5	0	11
T	11	3	5	5	19	0	16
T	12	3	5	5	23	0	16
T	13	3	5	27	187	0	28
T	14	3	5	27	347	0	27
T	15	3	5	1	-5	-182113180746137325	8
T	16	3	5	11	-85	3932631591760	23
T	17	3	5	11	-85	-1258123361867232	14
T	18	3	5	3	-25	581312919375012	16
T	19	3	5	3	-25	-21359110210823700	10
T	20	3	5	2	5	99398608264499884	9
T	21	3	5	5	19	14745104175404820	11
T	22	3	5	5	23	21327130701009860	11
T	23	3	5	27	187	177754012344384	17
T	24	3	5	27	347	744336028831168	15
T	25	5	1	1	0	0	7
T	26	5	1	5	1	0	14
T	27	5	1	7	13	0	23
T	28	5	1	7	17	0	21
T	29	5	1	2	-1	10977490101708074	11
```

Counts by indicated id in order. $+$ and $-$ denote the sign of the real critical point. For $F_5$ include label 0 on the negative side and omit $-2$. For $F_{-1}$ exchange the signs of $F_1$ and reflect the attractors. Each row sums to its cutoff.

| map and side | ids | through 2000 | through 4002 |
|---|---|---|---|
| $F_1,+$ | 1,2 | 1974,26 | 3964,38 |
| $F_1,-$ | 0,3,4,5,6,7 | 318,275,398,377,279,353 | 617,538,824,741,552,730 |
| $F_5,+$ | 9,10,11,12,13,14,20,21,22,23,24 | 293,391,708,171,13,7,7,274,23,55,58 | 598,737,1582,365,47,40,19,379,28,101,106 |
| $F_5,-$ | 8,9,10,11,15,16,17,18,19,20,21,22 | 3,1637,2,2,84,58,71,58,64,6,14,1 | 3,3274,2,3,153,115,152,112,133,16,38,1 |
| $G,+$ | 26,27,28,? | 64,22,21,1893 | 90,36,28,3848 |
| $G,-$ | 29,? | 112,1888 (Stage 2: 116,1884) | 167,3835 (Stage 2: 173,3829) |

[C] In particular $F_1$ has a noninteger attracting positive 2-cycle (id 2), and none of the 4002 positive critical points tested escapes. For $F_5$, $c_{187},c_{347}$ enter ids 23,24 respectively after 27 steps, while $c_{582},c_{1436}$ enter the **integer** ids 13,14 after 1520,1441 steps. **[C] Stage 2 (erratum `E6`).** An independent MPFR ball-arithmetic certificate captures six further negative-side $G$ crests, labels $-1,-318,-894,-944,-2478,-2480$, all in the noninteger 2-cycle (id 29), after 139–234 steps at 256 bits. Thus 327 are captured and 7677 remain unclassified; every other label of all four maps receives the same destination. The 7683 Stage-1 unresolved $G$ cases include 5541,2824,646 certified to attain absolute value at least $10^5,10^6,10^7$ respectively. Label $-3755$ attains at least 246704737 by step 17. None is thereby certified to escape.

### 11.3. Proof of enclosure [P][C][R: GNU MPFR]

The directed-error certificate in `orbits.c` uses center-radius arithmetic. A box is accepted only if its entire period image is strictly inside, the product of derivative upper bounds is strictly below one, and no intermediate time meets the starting box. Images are also separated from the other trapping boxes of that map. The contraction principle gives existence and uniqueness of the indicated return point, the disjointness gives its exact period, and the strict derivative bound gives holomorphic attraction. Each recorded successful path ends strictly inside such a box. The following details specify the error budget.

1. Units are $1/B$, $B=2^{61}$. Both directions of MPFR rounding certify $\lfloor B\pi\rfloor$. For $|u|\le1/2$, computed $\pi|u|$ and its square have errors at most 2 and 8 units. Form positive Taylor magnitudes by multiplying by the square, truncating, then dividing by consecutive factorial factors. Magnitude errors are at most 10 by induction using $(2.5e+16)/(j(j-1))+1$ for previous error $e$ (initial errors 0,2). The first cosine step starts with error zero. The alternating sums through degrees 24 and 25 have error at most 128 units including a tail below one unit, or on early termination by bounding the remainder from the first zero rounded term. Products before factorial division in scaled real units are below $1.571^3+o(1)<4$.
2. With $g=|n|+4$ and $n$ nearest to center, formula (25) with coefficients generalized as in `eval` gives errors $E=160g$ units for the value and $4E$ for the derivative (the $\pi\sin$ error is below 405 units, and $|(a-1)(n+u)+d|\le4g$). Both errors vanish at integer centers. On radius $r<1/64$ the analytic second derivative is bounded by $12g$. Thus the derivative upper bound $M$ is the computed absolute center derivative plus $4E/B+12gr$ and the new radius is $(E+\lceil BMr\rceil)/B$. Signed 128-bit products are split into integer and fractional parts for `up`, with second factor below $32B$ and centers below $10^9$. The bisection endpoints at each of at most 44 halvings are exactly representable. Only strict certified signs move an endpoint.
3. Difficult paths restart at precision $p$ from Newton **proposals**. The endpoint tests at $x\pm2^{48-p}$ explicitly check exact addition, half-cell membership and opposite derivative signs. With $|x|<2^{13}$, angle error $<2^{16-p}$, sine and cosine errors $<2^{17-p}$ and linear factor times $\pi$ below $2^{18}$, the numerator error in $4f'$ is below $2^{44-p}$, smaller than the accepted signs. Uniqueness in the half-cell identifies the same critical point independently of Newton convergence.
4. Propagate radius $2^e$ starting at $e=48-p$ while $e\le-62$, $|x|<2^{28}$. At $q=48-e$ bits or higher the correctly rounded cosine of $\pi x$ and the linear operations cost less than $2^{40-q}$ in absolute value (fewer than twelve operations of magnitude below $2^{32}$ including amplification of cosine error). For $E'=\max(3,\operatorname{exp}_2(x))$, where the exponent means $|x|<2^{E'}$, $|f'|<2^{E'+3}-1$ on the box by direct substitution. Thus incrementing $e$ by $E'+3$ is outward. Returning to the fixed-point calculation by rounding the center and taking radius $2/B$ is safe. For unresolved points the nearest integer magnitude minus 1 gives a lower bound. Exceptional arithmetic flags are checked. [R: [GNU MPFR manual, §§4–5](https://www.mpfr.org/mpfr-4.2.2/mpfr.html)] We rely on the specified correct rounding, including `mpfr_cospi`.



### 11.4. Reproducibility manifest [C]

The measured full replay after adding independent branch and radius-family tests took 6.06 seconds with maximum individual resident set 152192 KiB on the working host. The speed limit is a test environment constraint, not a hardware-independent runtime guarantee. `verify.py` also checks 65536 ordered pairs on the cut tree through 256 against child-cone products (55052 split strictly between children at 52 distinct vertices), and the two equal-clock families for $k=2,\ldots,7$.

```text

484fd528fb406b244e4ad223fc292dd5cfc14a354e61497c318e1e1492f9ad5e  mass.c
7e19d5f42a13138105984f8125e6e093a809b9ede28b95f5fb742baa2d808b72  census.c
2db929792b8e2e3af9c071bed0f036ea9c3f7e9457616aabd2b837dcae23afbf  orbits.c
96cd598be9d7cc0d8d6b5e9e8d0ef106c5baa50290245f1bc4aaf24f9e5860c1  verify.py
f9ab88200eb2e34a68d11b3448c64ad73aafc499830564002fd0e6d219030d3f  replay.sh
d624f0122d01ea267bb84a1b30fe00654b0ac41a1d3556fcb15727cf37db6b00  ternary.txt
cebe25af28b61c24eed20ed03505d2915239b57ccdff5d8a0958979b44d2185e  quinary.txt
d5eb43f68fd5ec5091a8a4713d9d7002888f2121a6a1df35772a05f79e3552c7  census.txt
834251927638da77dd2b2f56cddf8b6973dd6ca6e79ce2ea8467e6ae4fc9bc9e  orbits.tsv
f949c25000a4d0e8d0f1e9a20a71350d801df869ba9d9593445948caa37298e9  checks.txt
```

## 12. Gate 0 and the elimination filter [P][C]

**Counterexample probes.** A second component feeding a different terminal cycle supplies a nonconstant invariant indicator, yet every fixed shift sees the same indicator on both arms off a density-zero set. A positive integer cycle of the canonical extension supplies a multiplier below one and an immediate critical point. At high minimum it additionally supplies a second attracting orbit and a repeller. A divergent positive integer supplies a real Julia point next to an escaping wandering component. These are necessary probes. The proposed independent obstructions would have to force respectively a detectable boundary, a shortage of critical points, or absence of these wandering domains.

**Scaling test.** The first obstruction needs a nonvanishing fixed-shift boundary, contradicted by (5) even on a disconnected control. The second needs a smaller critical budget than the number required. There is one critical point per large integer cell, and the normalized maps explicitly support two attractions per itinerary. For escape, (29) permits contraction on the moving reciprocal disks even when the exact integer derivative product tends to infinity. Ruling out periodic escaping domains does not address this motion.

| Control | Merger and tree mechanism | Analytic mechanism and precise point of failure |
|---|---|---|
| $3x-1$ | Reflection gives the entire same balanced clock for every shift. Yet 1,5,17 have distinct cycles with $(S,K)=(1,1),(3,2),(11,7)$, each with positive lower basin density by (D8). | The reflected geometry, unbounded critical supply, hairs and no Baker theorem persist. Equation (24) changes direction. The positive attraction argument fails exactly at the sign. |
| $3x+5$ | The congruence obstruction is exact. At multiples of 5 the entire merger law survives. Six checked terminal cycles coexist with that law. | (24), (28), (29) and companion creation persist. Integer and noninteger period-27 captures coexist by §11. A bound that only counts available critical points cannot exclude this example. |
| $5x+1$ | The concavity bound (4) breaks because the mean log multiplier is positive. The two strict bounds in §2 replace almost sure merger. The path descent estimate at .6 also fails. Cycles at 1,13,17 have $(5,2),(7,3),(7,3)$. | Capture and the diameter theorem still hold. The right quadratic at odd sites changes, invalidating the specific invariant tube and its contraction margin. Finite large peaks are not escape tests. |
| $\mathbb F_2[z]$ | First count return suffices for offset 1. With polynomial offsets encoded by binary masks 13,31,35 the checked cycles include $(1,7,2)$, $(1,14,7,11)$, and $(7,21,14)$ respectively. | No ordered positive real branch or complex derivative is supplied by the parity model. The degree cancellation in §2 uses the absence of carries and gives no analogue of the signed curvature in (27). |
| $O(\log X)$ edits | For fixed depth the probability of encountering an edit goes to zero, by boundedly many predecessors per date and linear height bounds at that depth. The high-merger limit thus persists for unconditioned starts. The edits at 5 and 11 plant a second cycle. | §10.4 preserves all integer derivatives in a finite interpolation. More generally choose offsets 1 or 7 on a ray from 7 to make $3x+d\equiv2\bmod4$. Every next state is odd and greater than $1.5x$, so there are $O(\log X)$ edits and true integer escape. The code checks 256 steps. This ray does not have a claimed canonical analytic extension. |

[P] The two-point edit's new cycle has positive lower basin density, for example from the unedited first-landing mass at 5 with floor 11 avoiding both edited states until landing. The ordinary cycle has a protected first landing at 1 at the same floor. Fixed-depth agreement therefore really does coexist with two macroscopic basins. For the infinite ray the count of altered inputs is sparse in the ambient integers, with no corresponding density-zero assertion about its whole component.

### Theorem M audit [P]

[R: (M) [Theorem M and extended table](../autopsies/wave60-meta-barrier-and-continents24-25.md), [Wave 82 F9](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md), [Wave 99A Test 93](../autopsies/wave99a-theorem-m-inversion-and-f10.md), [Wave 111B C111](../autopsies/wave111b-c111-higher-fields-polys-and-c112-quantum-walks.md), [Wave 115B C126](../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md), and the Wave 115B shared-record and local-limit audit.] The logic of the test is soundness across a family of models. A conclusion false on a member cannot follow by a uniform argument from premises shared with it. These entries audit the two probes. They are not new impossibility results about arbitrary proofs.

| Class | Audit and verdict |
|---|---|
| F0, broad periodically linear maps | Both probes require special hypotheses, particularly fixed binary multipliers and a chosen cosine interpolant. No uniform termination argument survives. |
| F1, profinite closure | Equal slope and Haar measure forget the sign and cannot separate the reflected cycles. The real sign in (24) separates the negative offset only. |
| F2, stability under local edits | Two edited sources preserve all fixed-prefix limits and can preserve integer derivatives. The terminal partition changes. |
| F3, bounded offsets | The 1-or-7 ray is an explicit failure of transferring negative average drift to every path. The two-point control already suffices for cycles. |
| F4, exceptional sets | Countably many exceptional intersections matter for set equality. Neither an almost-sure clock nor a finite critical census bounds every integer. |
| F5a, rational cycles | Dividing a $+5$ cycle by 5 gives a rational $+1$ cycle with the same parity slopes. Integer interpolation uses exact lattice locations. That premise alone leaves the local supply problem. |
| F5b, fixed rank | Taking any fixed number of samples gives no estimate uniform in a growing tree or cycle period. The companion proof uses uniform sums over the entire itinerary. |
| F6, equivalences and component counts | Substituting $p=1$ into (18) would assume the conclusion by §5.1. Counting Fatou components alone does not select an integer terminal cycle. |
| F7, termwise spectral detection | (7) averages in a slope variable for a weak limit. It asserts no small pointwise Fourier bound at an integrality target. |
| F8, entropy and capacity | The quintuple sign of log drift invalidates the tight-intercept proof. In particular no independent residue proxy is used after the two arms have met. |
| F9, lift blindness | The same jets on an integer cycle can be compatible with different critical shapes, and integer values permit different multipliers. Finite parity tables cannot enforce the exact global lift. |
| F10, terminal attachment | The independent law uses actual cone weights. Marginals of inverse counts cannot determine which high branches feed which low target. The uniform path lemma keeps the target path fixed. |
| F11-NF | There is no inference from a norm drift across embeddings to boundedness in one embedding. The order inequalities and cosine estimates are explicitly Archimedean. |
| F12-GGT | Local displacements and denominator data do not locate the integer LCA. Equation (20) needs the actual numerical record of two successful paths. |
| F-REC | Records on two shifted arms share input bits. No product estimate is taken there. Products in (17)–(19) use distinct independently sampled starts. |
| F-LOC | The high law is obtained by truncation plus a proved survival bound. Terminal selection is a separate input. Fixed local limits survive the two-point edit. |

**[H] Remaining gaps, in order of relevance to the integer question.**

1. No mechanism selects the specific attractor for every high odd crest or excludes the moving wandering components in §10.3. The stronger high-cycle probe in §10.2 has no independent global contradiction.
2. The polynomial pair-record condition and the exact numerical altitude exponent in §5.3 remain unresolved. Conditional sampling cannot determine the missing basin mass.
3. A local leading constant in (11), complete classification of arbitrary critical orbits beyond the census and ultimate fate of the 7677 undecided quintuple cases remain open here. The absence of Baker domains does not resolve them.

**[P] Disposition.** Retain the fixed-time exponent argument, the altitude obstruction, component bounds, radius formula, companion construction and conditional wandering result for adversarial checking. Reject both proposed uses of coarse merger or critical-capture statistics as proofs of the integer conjecture. No Lean promotion is proposed.


## Appendix A. Details behind the renewal input [P][R: Tao, Proposition 7.3]

This appendix records the argument of (D21) §§3–4 in the specialization used here. The analytic estimate imported for this argument is [Tao, (7.7)–(7.10), Lemma 7.2 and Proposition 7.3](https://arxiv.org/pdf/1909.03562#page=35). The lower density input from Dossier 8 is separate.

**Marked smoothing.** In the notation of §5.1 and with dyadic denominators inverted modulo $3^n$, Tao's estimate implies
\[
 \left| E H(S_n) \exp(2\pi i \xi B_n/3^n)\right|\ll_A n^{-A},
 \qquad |H|\le1,\quad 3\nmid\xi.                              \tag{30}
\]
Condition on sums of successive pairs of gaps and the final singleton if present. This fixes $H$ and the remaining splits are independent. A pair with sum 3 has two equiprobable orders, with phase difference in turns $\pm\xi\,3^{2j-2}2^{1-S_{2j}}/3^n$. On the white set of Tao's Lemma 7.2 its averaged phase has modulus at most $\exp(-\epsilon^3)$. All other factors have modulus at most one. Taking absolute values conditionally removes the mark without loss, so the bound is exactly the expectation controlled in (7.10). The sign choice has no effect on distance to an integer.

To turn (30) into a total variation estimate stop the prefix when $S_j\ge\lambda n-C\log_2 n$. Except for probability $O_A(n^{-A-2})$ one has $j\le.85 n$, overshoot at most $C_1\log_2 n$, and $B_j\le n^{C_2}$ in real arithmetic. The first two follow by exponential tails and a union bound, since $2(.85)>\lambda$. For the last, the increasing real series has a bounded small fractional moment because $E(3/2^{g})^\theta<1$ for small positive $\theta$ by negative log drift. Choose $C>C_1+C_2+3$. Within each group $j,S_j=s$ the integers $2^s B_j<3^n/2$ are distinct. Indeed one can take a common odd terminal integer congruent to the common proposed $B_j\bmod3^j$ and invert either word. The same rational offset and total give the same odd start, whose forward valuations determine the word. Thus each residue in such a prefix measure $\nu$ has mass at most $2^{-s}\le n^C 3^{-n}$.

Convolve this prefix with the independent remaining offset scaled by $3^j2^{-s}$, marking the remaining sum by its exact value up to $4n$. A larger sum costs exponentially little. Randomizing the highest ternary digit deletes precisely primitive Fourier coefficients. On these, the remaining transform is $O_D(n^{-D})$ by (30) at depth $n-j$. Parseval on the cyclic group and Cauchy–Schwarz bound the $\ell^1$ cost by
$O_D(n^{-D})(3^n\sum \nu(x)^2)^{1/2}\le O_D(n^{C/2-D})$.
There are only polynomially many groups and marks, so arbitrary power savings follow. The same argument allows any bounded mark of the sum.

**Passage from (16) to (14).** Use (16) for a fixed odd target, whose premature encounters have exactly the same upper bound as those with the whole low set. Write $R=U-KU$ for the defect of this relation, $K$ the displayed averaging operator. It is zero for $u<1-\lambda$, bounded on compact intervals and rapidly decreasing in $\ell^1$ towards positive infinity. Iteration gives
\[
 U(h)=\sum_{j\ge0}\sum_s b_j(s)\,\mathcal S_s R(h+\lambda j-s),
 \quad b_j(s)=2^{-s}\binom{s-1}{j-1}\quad(s\ge j\ge1),
\]
with a unit atom at $(0,0)$ and zero elsewhere. The remainder tends to zero by positive drift and the series converges absolutely by the unit-interval visit bound after (16). On compact $u$ one can approximate $R(u)$ uniformly in $\ell^1$ by finitely supported, piecewise continuous vectors, since only finitely many source integers and first gaps contribute. The unit-interval bound makes the tail outside compact $u$ uniformly negligible.

For compact $u=h+\lambda j-s$, the relevant $j$ are $h/\delta+x\sqrt h$. Stirling on $b_j(s)=(j/s)\binom{s}{j}2^{-s}$ gives uniformly on bounded $x$
\[
 \sqrt h\,b_j(s)=\frac{\sqrt\delta}{2\sqrt\pi}
             e^{-\delta^3 x^2/4}+o(1).
\]
Tails in $x$ are uniformly negligible as the cutoff grows, since the same factorial bounds give $C j^{-1/2}\exp(-c\min((s-2j)^2/j,|s-2j|))$ by the quadratic binary entropy deficit near $s=2j$ and exponential decay elsewhere. For a fixed component of $R$, summing over $s$ now averages its periodization on $h+\lambda j\bmod1$. Irrationality of $\lambda$ gives uniform equidistribution on every growing block of consecutive $j$ by summing each nonconstant character as a geometric progression, then approximating Riemann-integrable functions by continuous upper and lower sums. Partition the bounded $x$ range into small fixed subintervals before this averaging. A bounded continuous test of normalized time thus sees $\lambda x+o(1)$ because $s=h+\lambda j-u$ and the retained terminal shifts are bounded. The Gaussian density above integrates to $1/\delta$, yielding target density $\delta^{-1}\int\sum_t R_t(u)\,du$ and, after normalization, variance $2\lambda^2/\delta^3$. This proves exactly the version used in (14), without moment convergence.

## Appendix B. Exterior tract and terminology [P]

There is one component of $|f|>R$ for every fixed $R>0$. No bounded component can occur by maximum modulus. For sufficiently large $Y$ both half-planes $|\Im z|>Y$ lie in this set by exponential growth, and arbitrarily far vertical lines of half-integer real part join them since $|\Re(f(z)/(Cz+B))|$ there tends uniformly to $L>0$ as the absolute real part grows. In the intervening horizontal strip, at large absolute real part, $|f|\le R$ is possible only in arbitrarily small fixed disks about the translates of $\pm i\operatorname{arcosh}(L)/\pi$. All points outside those disks there connect to the half-planes by paths avoiding the disks. A separate unbounded component would have to remain in disjoint bounded disks in both far ends, which is impossible by connectedness (between successive disks there are whole vertical lines in the first component). This exterior component contains critical points of arbitrarily large value, so it is not a logarithmic covering tract over that exterior disk.

[P] In §7 the unbounded Julia hairs certify simple connectivity without an assumption that the maps belong to class $\mathcal B$. In §10.3 the Fatou points are displaced from the integers. A divergent integer itself would lie in the Julia set by §8. These two conclusions are compatible.


## Referee Certification Record

**Verdict: `CERTIFIED WITH ERRATA`.** 0 Fatal, 7 Errata (`E1–E7`, all absorbed above), 9 Minor notes (`M1–M9`). Every theorem statement survives: the phase classification \(p_{3,d}(h)=\mathbf1_{d\mid h}\), Theorem 131.1, (13a), the uniform path lemma, (17)–(20), Theorems 132.1–132.3, (23), (26), the \((8,6)\) scale limit, §10.1 and §10.3. The errata make conditional dependencies explicit (`E1`, `E2`), extend one proved statement to the map where it is used (`E3`), restore priority (`E4`), correct one table cell (`E5`), sharpen one census (`E6`) and repair citation and replay hygiene (`E7`).

**Integrity.** The frozen statement hash `9932b904…c74f` was verified, and the repository was left untouched. The bundle manifest passed 10/10. The Stage-1 replay was run in place and in a fresh directory under `(ulimit -v 240000 && timeout 12s …)`. Both exit 0, reproduce every output byte-identically (5.9–6.4 s, peak RSS about 152 MB), and leave the bundle unchanged.

**Independent recomputation.** The referee wrote fresh C (GCC, MPFR) and Python (`int`/`Fraction` only) from the definitions, with no Stage-1 code reused. Every job ran under `(ulimit -v 240000 && timeout 12s …)`; the crest census was split into 132 jobs, the longest taking 7.3 s. There were 12 check families and more than \(5\cdot10^8\) elementary assertions, with 0 mathematical discrepancies:
- **Coalescence chain.** An independent state-chain DP with different pruning (\(-2^r/(2a)\le b\le a^m2^r/(2a)\), \(m\le r\)) reproduces all 56 first-hit and cumulative numerators for \(3x+1\), \(h=1\) (cumulative \(34{,}318{,}495{,}333{,}206{,}287/2^{56}\)), and all 32 rows for \(5x+1\) (first mass at 11; \(564{,}619\) and \(26{,}742{,}649\) at 32).
- **Brute force.** Exhaustive residue enumeration to depth 25 for both maps agrees with the DP. The 28 control cells at depth 12 agree, except the \(5x+1\), \(h=10\) cell, which is 16 (`E5`). \(3x+5\) vanishes at \(5\nmid h\), and \(T_{3,5}(5x)=5T_{3,1}(x)\).
- **Census.** Direct iteration of all \(10^7+12\) starts reproduces max \(\tau=429\) and all 48 census entries.
- **Controls and constants.** \(\mathbb F_2[[z]]\): through depth 18, balanced count returns force equality and equality only occurs at balanced counts. The \(5x+1\) bounds (\(\rho<0.993\), \(E U^{1/4}<60\), the 32-odd prefix \(<1/3\), the Markov bound \(<1/2\)) and the explicit absorbing descents to \(h\le2\cdot10^4\) were checked exactly. So were the gate tree to \(3\cdot10^5\), the sharpness families for \(k=2..8\), the telescoping identity behind (26) and the edited 4-cycles. In total 6,552,377 exact assertions.
- **Critical-orbit census.** An independent MPFR midpoint-radius certifier, with its own traps (37 certified attracting cycles, contraction plus exact period) and its own crest enclosures, covers all 32,016 labels of \(F_1,F_{-1},F_5,G\). \(F_{-1}\) was computed directly, not by reflection.
  - \(F_1\), \(F_{-1}\) and \(F_5\) agree label by label: 3964/38 on the positive side of \(F_1\); \(c_{187},c_{347}\) to the noninteger period-27 companions; \(c_{582},c_{1436}\) to the integer cycles after 1520 and 1441 steps.
  - \(G\): six more captures (`E6`). Every Stage-1 peak lower bound is dominated by a Stage-2 certified bound, and label \(-3755\) attains \(\ge246{,}704{,}738\) at step 17.
- **Analytic certificates.**
  - Rouché in the \(10^{-6}\) disks for all four maps (\(|D(z_0)|=3.3\cdot10^{-8}\), \(|D'(z_0)|=6.63\), \(\sup|D''|<50\)). Critical values lie within \(6\cdot10^{-9}\) of \(w_0\), with \(|w|=0.0696\) for \(F_1,F_{-1}\) and \(0.0554\) for \(G\), but \(1.058\) for \(F_5\), consistent with its exclusion in §8.
  - \(\xi_{1,2,3}\) match the billionth brackets, and the multiplier at \(\xi_1\) is 1.6143. \(c_1=1.18094\), \(F(c_1)=2.1392\), \(c_2=1.95831\), \(F(c_2)=0.98968\). \(R_1=1.023686\), \(L_2=1.879857\), \(L_1=0.931052\).
  - Along \(n=2^k\), \(\pi^2n(\delta^+_n,\delta^-_n)\to(6.000000,8.000000)\) by \(k=36\). This is numerical illustration of the proved limit.
  - A (non-rigorous) argument-principle count gives \(2N+2\) zeros of \(D\) for \(N\le6\).
- **Finite decomposition.** Over all 65,536 ordered pairs \(\le256\) on the cut tree, the 55,052 strict splits occur at 52 vertices, and every one matches (17). The 1-or-7 ray holds for 256 steps.
- **Line-by-line audit.** Two independent hostile sub-audits (Part I; Part II with Appendix B and §12) rederived every proof. Neither found a broken inference in a core argument; their findings are `E1–E4`, `M1–M3`, `M5`, `M8`.
- **Citations.**
  - Checked on source: (LR) (Lemma 2.4, Theorem 3.3, Corollary 3.4, \(x_1=1.023686\)), (PRW) (abstract), (Ch) (bibliographic), (D8), (D21) and its external-review status, and the internal autopsy links.
  - Attribution only, previously cited in certified dossiers: (PT) and Leen.

**Absorbed errata.**
- `E1`: §5 and the conditional form of (13a) depend on the **existence** of the basin density ((D21) §§4.1–4.2, external-review recommendation) and on (D8). The dependency map and tags now say so.
- `E2`: two §5.1 paragraphs tagged [P] used [R] inputs. They are retagged.
- `E3`: the Fatou criterion "a positive integer is Fatou iff eventually periodic" was stated for \(F_1\) only but used for \(F_5\) in §10.3 and Appendix B. It is now stated for both, by the same proof.
- `E4`: priority for the crest–integer equivalence is credited to Lygeros–Rozier, Corollary 3.4, immediate-basin capture is credited to Chamberland, and the Lemma 2.4 page locator is corrected.
- `E5`: the \(5x+1\), \(h=10\) control count is 16, not 178.
- `E6`: \(G\) census: 327 captured and 7677 unclassified at the Stage-2 budget.
- `E7`: a non-public scratch path in a citation was replaced by Dossier #21, and the replay instructions were made relocatable, noting the host-specific MPFR include path.

**Minor notes.**
- `M1`: "two fixed points of this hair" corrected to "two points".
- `M2`: the convergence step of Theorem 132.3 could be shortened by Coppel's theorem.
- `M3`: (29) and Theorem 132.3 are not effective; the \(F_5\) period-27 data are agreement, not instances.
- `M4`: the exact numerators are pre-asymptotic (\(s^{3/2}c_s\) still rising at \(s=56\)) and are not evidence for (11).
- `M5`: symbol collisions: \(h\) is a shift in §§1–4 but \(\log_2X\) in §5; \(H\), \(K\), \(B\) and \(D\) also carry two meanings each.
- `M6`: the stated Rouché constants (\(|D'|>1.99\), \(|D''|<200\)) are valid but loose.
- `M7`: the Stage-1 \(F_{-1}\) census was obtained by reflection; Stage 2 confirms it directly.
- `M8`: arXiv 2611.11641 (reported in the sub-audit; not read in full here) overlaps the multiplier formula (24) and should be cited as related work.
- `M9`: the Stage-1 replay applies one 12 s limit to the whole driver rather than per job. It is still satisfied (6.4 s).
