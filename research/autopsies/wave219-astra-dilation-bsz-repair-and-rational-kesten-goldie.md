# Wave 219-Astra: Stage-2 Repair of Prime-Dilation Independence, Exact $\langle 2,3\rangle$ Slope Classification, & Full Kátai–BSZ Orthogonality (`Test 564`), and Rational Collatz IFS Kesten–Goldie Stationary Density $\mu_{\mathrm{IFS}}$ & Almost-Everywhere Negative-to-Positive Sign Crossing (`Test 565`)

> **Candidate Dossier `#235`** · **Fast-Kill / Positive-Engine Markdown (`0` LOC Lean)** · Both parts independently replayed (`6.49 s` / `8.42 s` UBSan+ASan sanitized and `6.26 s`, `0` errors) and hygiene-verified.
>
> - **Part I (`Wave 219-Astra-A`, `Test 564`):** Closes all four `Wave 167` Stage-2 referee obligations `(a)–(d)` with a standalone 11-proposition dependency chain (`M, B, D, A, O, R1, R2, R3, G, L, K`) and zero external Collatz assumptions; proves full $r$-tuple joint Brownian invariance $(W_{a_i n + b_i}) \Rightarrow B^{(r)}$ and three-clock Gaussian limits indexed by equivalence classes of rational slopes modulo $\langle 2, 3 \rangle$ with explicit quantitative characteristic-function rate; proves the exact $s^{-1/2}$ counted-merger tail asymptotic $\Pr(M > s) \sim 2(k + A_{k,b'})/\sqrt{\pi s}$ resolving `(n, 3^k n)` locking (`+0.1691` reproduced); and proves uniform Kátai–BSZ orthogonality of centered bounded continuous path/clock statistics to **all** `1`-bounded multiplicative functions $g$. *(Queued for independent Stage-2 re-referee audit.)*
> - **Part II (`Wave 219-Astra-B`, `Test 565`):** Proves existence, uniqueness, full support $[0, \infty)$, bounded absolutely continuous density with dense one-sided oscillations, exact Goldie tail $\mu([t, \infty)) \sim 1/(t\ln(27/16))$ ($C = 1.9111391257\ldots$), and nonconstant log-periodic lower tail for the rational Collatz affine IFS $\{r/2, (3r+1)/2\}$; proves exact negative-survival spectral radius `1/2` on $(-1, 0)$ and unconditional polynomial-saving negative-to-positive sign crossing on Weil height balls ($O(X^{-0.1000889456\ldots})$ at the doubled horizon); proves individual empirical equidistribution through all subpower times $N = X^{o(1)}$ on height balls and Fréchet maximum scale $0.2079593921\ldots$; and certifies exact periodic-point census of height $\le 501$ (`8,243` positive vs `123` negative, plus `0`).

---

## Part I (`Wave 219-Astra-A`, `Test 564`): Joint Brownian Paths, Counted Mergers, $\langle 2, 3\rangle$ Slope Classification, and Full Multiplicative Orthogonality

# Joint Brownian paths, counted mergers and multiplicative orthogonality for tripling maps

## 1. Results, scope and referee summary

**[P]** For the shortcut $3x+1$ map the equivalence classes of slopes modulo $\langle2,3\rangle$ index the independent Brownian coordinates. Within a class the paths have the same limit. In particular $(n,3n)$ locks. The tail for its first counted merger has a strictly positive $s^{-1/2}$ leading term. Distinct primes above three give independent limits, which imply uniform orthogonality of centered bounded continuous clock statistics to all multiplicative weights of modulus at most one.

**[R]** The earlier proof of the conditional rectangle estimate (7) was **INCOMPLETE** as submitted. Its main difficulty is that a short binary word can be read from one uniform real input, but conditioning on the coarser real input destroys most of those uniform bits. Even perfect scalar coupling of each arm to a fresh input would leave their joint distribution unspecified. Below, the joint argument uses two different filtrations. Only the scalar one-step distribution is estimated directly inside the coarser real cells. The joint conditional estimate is proved by testing against every bounded weight on those cells. The proof includes the same-arm separated case of (7).

**[R]** Passing from the joint law to Pearson correlation of uncensored hitting times would require additional moment control. Infinite values and very large exceptional times are permitted here. Correlation $1$ or $0$ below applies to the limiting standardized coordinates, to the actual preterminal fluctuations at the same positive time, and to suitable bounded tests. The exact-time Pearson claim without a tail condition remains outside the theorem.

**[C]** The tags apply to the paragraphs, displays and tables they introduce. [P] is a paper proof, [C] a finite calculation or source observation, [R] a limitation or rejected inference and [H] an open claim. No new independent referee acceptance or formal verification is asserted. The arguments use the counted-merger chain of *Consecutive Collatz trajectories, carry progressions and the shortest synchronizing words* §3 and *Almost-bounded Collatz orbits on sparse sets and in translated intervals* §2, the marked replacement of *Gaussian clocks and Brownian paths for the Collatz map* §§3–4 and Appendix A, and the reverse comparison in *Shared parity bits and independent Collatz stopping times* §§3–6. The latter credits C. Mahler for the sign-block method and prior reverse-flow work for the threshold construction. These are provenance, with the needed estimates proved below. No external Collatz theorem is assumed.

### Conventions

**[P]** Fix one $d\in\{1,-1,5\}$ throughout a joint experiment. Write $D=|d|$. On even integers $T,C$ halve. On odd integers $T(x)=(3x+d)/2$ and $C(x)=3x+d$. The odd map $U_d$ takes the odd part of $3x+d$ on odd inputs, stripping initial twos for free. Let $K_t$ count the odd inputs at times $0,\ldots,t-1$ of $T$. Every threshold is tested at time zero too. Let $\tau^J_B$ be the first time the $J$-orbit is at most $B$, with $\inf\varnothing=\infty$. Logs without a base in height expressions are binary, $\ln$ is natural. Set
$$
 \lambda=\log_2 3,\quad \gamma=2-\lambda,\quad \mu=\gamma/2,\quad
 \theta=\lambda/\gamma,\qquad
 (a_T,a_C,a_U)=(2,3,1)/\gamma,\qquad
 (\sigma_T,\sigma_C,\sigma_U)=\sqrt{2/\gamma^3}\,(\lambda,1+\lambda,1).
$$
For $L_x=\log_2 x>0$ use
$$
 W_x(s)=\frac{\log_2 T^{sL_x}x-(1-\mu s)L_x}{(\lambda/2)\sqrt{L_x}},
 \qquad Z^J_f(x)=\frac{\tau^J_{f(x)}(x)-a_J L_x}{\sigma_J\sqrt{L_x}} .
$$
Interpolate the log heights linearly. Use zero at $x=1$ and, for a real-valued random vector, zero on misses. We bound the probability of any miss separately, so bounded tests with a different bounded convention there have the same limit.

**[P] Theorem 1.** Fix finitely many rational affine forms $x_i=a_i n+b_i$ with positive slopes. Use uniform positive $n\le X$ making all values positive integers, assuming the common integrality class is nonempty. Write $i\sim j$ when
$$
 a_j/a_i=2^u3^e,\quad u,e\in\mathbb Z,\qquad
 x_j-2^u3^e x_i\equiv0\pmod D.                                      \tag{1}
$$
The last difference is constant, interpreted using any admissible input and denominators prime to $D$. It is automatic for either sign of the unit offset. Ratios here are units modulo five, so this is an equivalence relation. If instead floors of rational affine expressions are intended, first split by residues modulo a common denominator and average the resulting laws. In particular for $d=1$ this gives the same classification.

**[P]** For $0<S<1/\mu$ and arbitrary fixed $f_i(x)\to\infty$ with $\log_2 f_i(x)=o(\sqrt{L_x})$, one has jointly in $C[0,S]^r\times\mathbb R^{3r}$
$$
 \big((W_{x_i})_i,(Z^J_{f_i}(x_i))_{i,J}\big)
 \ \Longrightarrow\
 \big((B_{[i]})_i,(\sqrt\mu B_{[i]}(1/\mu))_{i,J}\big),              \tag{2}
$$
where the $B_c$ are independent standard Brownian motions, one per class. In particular there is one Gaussian per class for all three clocks together. At $s=1/\mu$ nonnegative log height precludes the asserted Brownian marginal for $W$ itself.

**[P]** Put $L=\log_2 X$. Take $b$ to be the minimum of all the floors and $H$ the maximum of their binary logs on admissible $\sqrt X\le n\le X$. For fixed real frequencies $u_{iJ}$ the joint clock characteristic function differs from
$$
 \exp\bigg\{-\frac12\sum_c\Big(\sum_{i\in c,J}u_{iJ}\Big)^2\bigg\}
 \quad\text{by}\quad
 O\left(L^{-\delta_r}+\frac{1+H}{\sqrt L}+b^{-1/100}\right),
 \qquad \delta_r=\frac{1}{10^{11}(r+1)}.                              \tag{3}
$$
The same rate holds for bounded Lipschitz clock tests with bounded norm, for the miss probability and hence for covariance errors of fixed bounded Lipschitz tests. Constants may depend on the fixed forms, $d$, dimension and test norms. For preterminal $s,t$ the actual covariance tends to $\mathbf1_{i\sim j}\min(s,t)$. For different classes the normalized counts also decorrelate. The rate in (3) is intentionally conservative.

**[P] Theorem 2.** In a class, remove the deterministic prefixes described in §2. For an aligned pair with level $k$ and normalized integral intercept $b'$ let $M$ be the first simultaneous equality of states and adjusted counts under binary Haar input. Unless already equal,
$$
 \Pr(M>s)\sim\frac{2(k+A_{k,b'})}{\sqrt{\pi s}},
 \qquad A_{k,b'}=\mathbb E_{k,b'}\#\{\text{departures from level zero before absorption}\}.       \tag{4}
$$
In particular $k\ge1,b'=0$ applies to $(n,3^k n)$. The constant includes returns and new departures. For the two aligned odd counts the loss of Pearson correlation is asymptotic to twice this survival probability, as proved in §3. For other classes the probability of any equality by depth $(1-\epsilon)\log_2 X$ tends to zero for every fixed $0<\epsilon<1$.

**[P] Theorem 3.** For any bounded continuous $\psi$ of the single input path and its three clocks, let $c_\psi$ be the expectation under (2). Then
$$
 \sup_{\substack{g\ {\rm multiplicative}\\ |g|\le1}}
 \left|\frac1X\sum_{n\le X}g(n)
 \left[\psi(W_n,(Z_f^J(n))_J)-c_\psi\right]\right|\longrightarrow0.        \tag{5}
$$
For $\psi=\exp(iu Z_f^T)$ the subtracted constant is $e^{-u^2/2}$.

### Dependency map

**[P]** Each row identifies the inference used in the sequel.

| ID | Proposition | Inputs and proof | Use |
|---|---|---|---|
| M | Counted merger bound | affine recursion, stopped drift, §2 | align forms and fuse comparisons |
| B | Absolute sign-block sums | parity words, visits, ternary counting, §3 | (4) and Gaussian forward tests |
| D | Scalar conditional law and terminal approximation | marked trits, shortcut hybrids, §§4–5 | referee item (d) and reverse moments |
| A | Simultaneous binary experiment | exact disintegration, §6 | item (a) |
| O | Order and fusion | A and M, §6 | item (b) |
| R1 | Reverse marginal moments | O and D, §7 | diagonal terms |
| R2 | Mixed reverse sums | O, B and forward selection, §8 | off-diagonal terms |
| R3 | Mean conditional rectangles | R1, R2 and block freezing, §9 | item (c), local estimate |
| G | Joint skeleton | R3, M, O and cell coupling, §10 | item (c), accumulated error |
| L | Limit and rate | G and D, §11 | (2) and (3) |
| K | Multiplicative weights | L and a finite prime inequality, §12 | (5) |

## 2. The counted chain and the exact meaning of locking

**[P]** On a word $w$ of length $t$ with ones at $0\le i_1<\cdots<i_p<t$,
$$
 2^t T^t x=3^p x+dC(w),\qquad C(w)=\sum_{\nu=1}^p2^{i_\nu}3^{p-\nu}.    \tag{6}
$$
This follows by induction. Lifts separated by $2^t$ have final states separated by $3^p$, so the next source bit toggles the next parity. This inductively bijects length-$t$ words with residues modulo $2^t$. Binary Haar means independent fair source bits. At any prefix the unread quotient is Haar and multiplying it by an odd integer preserves that law. A finite test on $s$ bits transfers to any interval of $N$ consecutive parameter values at variation cost at most $2^s/N$.

**[P]** Clear denominators by parametrizing the common integrality class as $n=n_0+Pz$. It is one class by intersection of linear congruences. Write $x_i=A_i z+B_i$ with integral coefficients. Let $v_i=v_2(A_i)$ and $r_i=K_{v_i}(B_i)$, extending the recursion to signed integers. After $v_i$ steps the value is
$$
 y_i=\alpha_i z+\beta_i,\qquad
 \alpha_i=3^{r_i} A_i/2^{v_i}\ \text{odd},\qquad \beta_i=T^{v_i}B_i .
$$
The prefix is fixed by the low bits. A nonzero intercept can affect the initial level. For example $T_1(2n+1)=3n+2$ gives level one against $n$ despite an original slope ratio of two. For (1), $v_j-v_i=u$ and $\alpha_j/\alpha_i=3^{e+r_j-r_i}$. Exchange the arms if necessary to make this exponent $k\ge0$. Then $y_j=3^k y_i+d b'$ for an integer $b'$, since the additive part in (6) vanishes modulo $D$. Dividing by the odd unit $d$ on binary integers conjugates the process to $T_1$. Conversely equal adjusted slopes at any two dates require precisely the date gap $u$ and odd-count difference $-e$ by unique factorization, and equal states then force the residue condition in (1). If slopes differ at dates $s,t$, on each residue modulo $2^{\max(s,t)}$ the affine equality has at most one solution. Summing this number for $s,t\le h$ gives $O((h+1)2^h)$ possible parameters outside the compatible case. This proves the early nonmeeting assertion.

**[P]** On finite hits of a common threshold, when both are still above it through the merger, the differences of the three times (arm $j$ minus $i$, in original orientation) are exactly $(u,u-e,-e)$ for $T,C,U$. Indeed
$$
 \tau^U_B=K_{\tau^T_B},\qquad \tau^C_B=\tau^T_B+K_{\tau^T_B}.             \tag{7a}
$$
The even raw intermediate $3x+d$ is above its preceding odd input $x$ and the terminal odd of a crossing gap stays below the floor. Initial halvings cost no odd update. After a merger the remaining shortcut histories coincide. Different input-dependent thresholds need not give these exact differences.

**[P]** We record two elementary fair-bit estimates used repeatedly. For partial sums $P_j$ of independent bits minus $1/2$, $\cosh(v/2)\le e^{v^2/8}$ by comparing series. Stopping $\exp(vP_j-jv^2/8)$ at the first upper crossing of $x$ or $n$ bounds the upper crossing probability by $\exp(-vx+nv^2/8)$. Taking $v=4x/n$ and using both signs gives $\Pr(\max_{j\le n}|P_j|\ge x)\le 2e^{-2x^2/n}$. The same proof with $v^2/2$ in the exponent applies to martingale differences supported on $\{-1,0,1\}$ with conditionally symmetric signs. For a normalized sum of $n$ fair signs the uniform normal distribution-function error is $O(n^{-1/8})$. To see this, approximate a half-line indicator from above and below by moving its endpoint by $\epsilon$ and convolving with a smooth probability density supported in $[-\epsilon,\epsilon]$. Replace one normalized sign at a time by an independent normal of variance $1/n$. Conditional on the other summands Taylor expansion cancels through degree two, with third absolute moments $O(n^{-3/2})$ and third derivative $O(\epsilon^{-3})$. Summation costs $O(n^{-1/2}\epsilon^{-3})$ and the normal boundary costs $O(\epsilon)$. Set $\epsilon=n^{-1/8}$.

### M. A uniform estimate

**[P]** Orient the two normalized current values as $x,3^m x+b$ with the second having $m\ge0$ more adjusted counts, and take $b\ge0$ at level zero by swapping. Substitution in $T_1$ gives the following equally likely successors, folding the sign of the intercept at zero.
$$
\begin{array}{c|cc}
 &x\text{ even}&x\text{ odd}\\\hline
 b\text{ even}&(m,b/2)&(m,(3b+1-3^m)/2)\\
 b\text{ odd},\ m>0&(m+1,(3b+1)/2)&(m-1,(b-3^{m-1})/2)\\
 b\text{ odd},\ m=0&(1,(3b+1)/2)&(1,(1-3b)/2)
\end{array}
$$
In the last entry the arms exchange roles. The state $(0,0)$ absorbs. All tests are prefix tests, since the multiplier of the unread quotient cancels in forming $b$. For $Z=|b|/3^m$ the new $Z$ is at most $L'Z+1$ with $L'=1/2,3/2$ in the two columns. In particular $\mathbb E(\sqrt{Z'}\mid\text{past})\le .97\sqrt Z+1$ since $(1+\sqrt3)/(2\sqrt2)<.97$.

**[P]** Write $H_0$ for first hitting level zero. At positive $m$ the wait through the next mismatch has mean at most $2+v_2(3^m-1)\le4+v_2(m)$, since $l$ agreements are equivalent to $(3^m-1)x+b=0\bmod 2^l$. The valuation bound follows by factoring differences of squares, with valuation one for odd $m$ and $2+v_2(m)$ for even $m$. A mismatch is known before its direction bit. Thus the jump chain up to zero is simple symmetric. Before exit from $(0,h)$ the expected visits to $j$ from $m$ are $2\min(j,m)(h-\max(j,m))/h$, by solving the second difference with unit source and zero boundary. The upper exit probability is $m/h$. Since $\sum_{j\le h}v_2(j)\le h$, expected physical exit time is at most $10mh$. Taking $h=\lceil\sqrt n\rceil+1$ and using Markov, or the trivial bound for $m\ge h$, gives $\Pr(H_0>n)\ll m/\sqrt n$ uniformly in the intercept.

**[P]** To control the intercept at return, use $V=.99^m\sqrt Z$. Until return its next conditional mean is at most $(.97/.99)V+.99^{m-1}$. The expected accumulated additive term before return is at most $2\sum_{j\ge1} j(4+v_2(j)) .99^{j-1}<\infty$ by the visit formula and increasing the upper barrier. Stopping at $H_0\wedge n$ and applying Fatou gives $\mathbb E\sqrt{|b_{H_0}|}\le V_0+C$. From a live zero level, call one step and any subsequent excursion back to zero an epoch. The expected square root of the new absolute offset is at most $.97\sqrt{|b|}+C+1$ by the first step estimate. Outside a fixed finite set this decreases $\sqrt{|b|}$ by at least one. Summing this inequality up to the first entrance truncated at $n$ bounds the expected epochs to the set by the initial square root.

**[P]** From even $b>0$ choose halving. For odd $b>1$ choose $(1,(1-3b)/2)$, halve while the intercept is even and take the down step. The result has size at most $(3b+1)/4<b$. From $1$ choose $(1,2),(1,1),(0,0)$. Thus from the finite set a fixed number of epochs has a uniformly positive chance of absorption. Iterating the drift bound over this many epochs bounds the expected recovery cost on failure weighted by its probability, by using the preceding entrance estimate. The probability of needing attempt $j$ is at most $(1-p)^{j-1}$ for some fixed $p>0$. Hence the expected epoch count from zero is $O(1+\sqrt{|b|})$. Each epoch has conditional truncated expectation $O(\sqrt n)$ through $n$ by the bound for $H_0$. Sum over needed epochs, whose necessity is known at their starts, and include the initial excursion. This proves
$$
 \Pr_{m,b}(M>n)\ll(1+m+\sqrt Z)/\sqrt n .
$$
Run first $u=\lceil100\log_2(2+Z)\rceil$ steps. The square-root bound then has bounded expectation, and the signed count gap is a martingale with increments at most one, so its expected absolute value is at most $m+\sqrt u$. Applying the preceding result to the rest for $n\ge2u$ and enlarging the constant otherwise gives
$$
 \Pr_{m,b}(M>n)\ll\min\{1,(1+m+\sqrt{\log_2(2+Z)})/\sqrt{n+1}\}.       \tag{M}
$$
This supplies both the level-one bound and the growing-level version needed below.

## 3. Sign blocks and the physical merger clock

### B. Predictable covariance

**[P]** Consider two simultaneously active states driven by a common fresh binary quotient. Each is affine in that quotient with odd coefficient. Suppose the ratio of coefficients is $(B/A)3^{h_0}$ for fixed positive odd integers $A,B$. After $t$ steps let $i,j$ be their respective counts, $h=h_0+j-i$, $h^\pm=\max(\pm h,0)$ and
$$
 u_t=A3^{h^-}Y_t-B3^{h^+}X_t .
$$
This integer is known from the prefix. Let $\sigma_t=1$ for equal parities and $-1$ otherwise, also known before the bit at $t$. Each centered increment is a predictable sign times the same fair sign divided by two. Their conditional product mean is $\sigma_t/4$.

**[P]** Fix a large parameter $m$, an interval of at most $m$ steps, $|h_0|\le C m^{2/3}$, $|u_0|\le m^C3^{|h_0|}$, and $\ell=\lfloor(m\ln(2m))^{1/3}\rfloor$. For consecutive length-$\ell$ blocks starting at the activation date, charging any incomplete end by its length,
$$
 \mathbb E\sum_I\left|\sum_{t\in I}\sigma_t\right|\ll m^{.86}.            \tag{B}
$$
This holds if $B/A\notin3^{\mathbb Z}$, and also if $B/A=3^a$ but $Y_t-X_t$ is guaranteed nonzero at $h=-a$. In the latter case the bound below on $u_t$ is used at that level. For a compatible pair the large-height part alone holds, with the extra cost $m\Pr(\min |h|\le2\ell)$ for the full comparison. The large-height proof also bounds the expected absolute partial sums up to a stopping date if, before that date, visits to the small levels are charged separately.

**[P]** At level $h$ put $s(h)=v_2(1-(B/A)3^h)$, using odd denominators. Until a mismatch the ratio stays fixed, and agreement for $l$ steps is exactly equality of the current states modulo $2^l$. When $s(h)$ is finite, the mean inclusive wait is at most $s(h)+2$. At mismatch the direction is fair independently of the past and the wait, by the fresh bit. For $|h|\le H$ the sum of the finite $s(h)$ is $O_{A,B}(H+1)$. In the nonresonant case choose a maximizer $h_*$, bounded in valuation by $\log_2(A+B)+\lambda H$ by clearing the denominator. For other $h$, subtract the two expressions to bound $s(h)$ by $2+v_2(h-h_*)$. In the resonant case use $2+v_2(h+a)$ off the exceptional level. The first $m+1$ sites of the embedded walk have expected visits $O(\sqrt m)$ per level, by the maximal binomial atom bound $O((j+1)^{-1/2})$ at jump $j$. For killing, continue unused jump bits independently. These bounds apply to each wait at its entry by conditioning there.

**[P]** At any deterministic date $t\le m$ formula (6) expresses the two states as gains $3^i2^{-t},3^j2^{-t}$ times their starts plus $dC_X/2^t,dC_Y/2^t$. For each marginal fair word the gain has mean one and the nonnegative unsigned offset $C/2^t$ has mean $t/4$ by the one-step recursion. In the expression for $u_t/3^{|h|}$ the initial contribution is bounded by $m^C$ times the larger gain. Indeed for $h\ge0$ its absolute value is $2^{-t}3^{j-h_0^--h}|u_0|$, bounded by $m^C 3^{i+h_0^-}2^{-t}$ if estimated crudely. More exactly $j-h_0^--h+|h_0|=i+h_0^-$, which is $i$ for $h_0\ge0$, and for $h_0<0$ equals $j-h\le j$. Interchange arms for $h<0$. Thus Markov and a union bound give $|u_t|\le m^{C'}3^{|h|}$ throughout except with probability $O(m^{-20})$, taking $C'=C+30$ for large $m$. At a resonant visit with nonzero state difference this bounds the wait by $O(\ln m)$ since the integer difference halves until odd. On the exceptional event charge at most $m$ dates. Consequently the expected number of small-height dates $|h|\le 2\ell$ is $O((\ell+1+\ln m)\sqrt m)$ in either nonlocking case. No future good event is imposed on the jump distribution.

**[P]** Ignore an initial $\lceil m^{3/4}\rceil+\ell$ dates. For later block starts, except on probability $O(m^{-20})$ simultaneously, both counts are $t/2+O(\sqrt{t\ln m})$ by the fair-bit exponential bound, so $i,j\ge |h_0|$, $3^{|h|}\le 2^t$, and $C_X,C_Y\le m^{C'}2^t$ by the same first moments. For $h\ge0$,
$$
 2^t u_t=3^{j-h_0^-}u_0+d A C_Y-d B3^h C_X.
$$
Since $j-h_0^--h=i-h_0^+\ge0$, specifying $h,u_t$ fixes $d A C_Y$ modulo $3^h$. There are at most $|d|A$ residue possibilities for $C_Y$. Given $j$, its numerator determines the word, since repeatedly taking the binary valuation recovers the first remaining odd location and one subtracts its known summand. The all-even word has numerator zero. Counting numerators and summing over $j$ bounds the good-prefix probability of each $(h,u_t)$ by $m^{O(1)}3^{-h}$, using $2^{-t}$ per word. For negative heights interchange the arms.

**[P]** At such a prefix two specified next words of length $\ell$ prescribe one residue for $u_t$ modulo $2^\ell$ by (6) and the word bijection. One word alone has conditional probability $2^{-\ell}$. The bounded range for $u_t$ allows $O(m^{C'}3^{|h|}2^{-\ell}+1)$ intercepts per height. At $|h|\ge\ell$, multiplication and summation over $O(m)$ heights bound each word-pair subprobability by $m^{O(1)}4^{-\ell}$. Only prefix restrictions were used. On independent words the equal-parity signs are fair independent signs, so the probability of a sum larger in modulus than $C''\sqrt{\ell\ln m}$ is at most $2m^{-(C'')^2/2}$. Choose $C''$ to beat the preceding fixed polynomial and $m^{22}$. A block starting below $\ell$ in absolute height spends every date within $2\ell$. These bounds sum to
$$
 O\big(m^{3/4}+\ell+(\ell+1+\ln m)\sqrt m+m\sqrt{\ln m/\ell}\big)=O(m^{.86}).
$$
For a stopped sum charge the cut block by $\ell$ and bound preceding large blocks by the same absolute sum. The argument works uniformly conditionally at a restart with fresh quotient satisfying the stated initial bounds.

### Physical time in (4)

**[P]** For fixed $k>0,b'$ let $J_n$ be the number of jumps through $n\wedge H_0$. We prove for every fixed $0<\eta<1/4$
$$
 \Pr\big(|J_n-(n\wedge H_0)/2|>\eta n\big)=o(n^{-1/2}).              \tag{8a}
$$
Skip $s=\lfloor\eta n/2\rfloor$ dates. Their error is at most $s/2$. Survival to $s$ is $O_{k,\eta}(n^{-1/2})$. At $s$ the signed gap exceeds $n^{2/3}$ in modulus with exponentially small probability in $n^{1/3}$ by bounded martingale increments. The normalized intercept exceeds $n^{20}$ with probability $O_{k,b'}(n^{-10})$ by the deterministic square-root bound in §2. On every remaining surviving prefix apply the stopped version of B with $A=B=1,m=n$. Before $H_0$ there is no visit to the resonant zero level. The visit estimate uses the killed walk and the finite valuations at positive levels. Since $2J_n-(n\wedge H_0)$ is the negative stopped sign sum, Markov gives conditional error probability $O_\eta(n^{-.14})$ on the remaining portion. Multiplying by the survival bound proves (8a).

**[P]** The jump count to hit zero from $k$ has survival after $j$ jumps equal to $\Pr(1-k\le S_j\le k)$ for a simple symmetric walk from zero. Reflect paths after their first hit, or subtract the free probabilities of ending positive from starts $k,-k$. The interval contains $k$ allowed lattice sites, so Stirling gives $k\sqrt{2/(\pi j)}(1+o(1))$. On survival to $n$ the required count exceeds $J_n$, on earlier hitting it equals $J_n$. Thus (8a) sandwiches physical survival between jump survivals at $(1/2+\eta)n$ and $(1/2-\eta)n$ up to rounding and $o(n^{-1/2})$. Let $n$ tend to infinity and then $\eta$ decrease to zero. The result is $2k/\sqrt{\pi n}$ asymptotically.

**[P]** The expected number of live zero dates is bounded by the expected epoch count from §2. For $k>0$ the initial positive excursion contributes $4k\sqrt{n/\pi}+o(\sqrt n)$ to $\mathbb E(M\wedge n)$ by summing its survival probabilities. Each departure from zero at a fixed date contributes asymptotically $4\sqrt{n/\pi}$ conditional on its prefix, and at most $C\sqrt n$ uniformly in its intercept. Sum over departure dates by dominated convergence, using their summable probabilities. Also $\mathbb E m_n=k+\mathbb E(\#\text{departures through }n)$ by the drift of absolute level, so $k+A_{k,b'}=\lim_n\mathbb E m_n$. The asymptotic for the truncated mean is now $4(k+A_{k,b'})\sqrt{n/\pi}$. Divide its differences on $[(1-\epsilon)n,n]$ and $[n,(1+\epsilon)n]$ by their lengths to bound the decreasing survival function on opposite sides, then send $\epsilon$ to zero. This proves (4). A live zero start eventually departs since its nonzero even intercept loses one factor of two per step. The only degenerate case is initial absorption.

**[P]** In particular $T(3x)=3T(x)-\mathbf1_{x\ {\rm odd}}$ for $d=1$. The initial level is one. At $x=15$ the two paths through six steps are
$$
 15,23,35,53,80,40,20 \qquad\text{and}\qquad 45,68,34,17,26,13,20 .
$$
The counts are four and three. The tail equivalence transfers to growing depths with $2^s/X=o(s^{-1/2})$ by period counting. Probability one refers to Haar input, or a density-one assertion through increasing depths in this range. It does not assert merger of every integer pair.

### A count correlation asymptotic

**[P]** For the aligned chain with $k+A_{k,b'}>0$, on complete binary periods the two length-$s$ odd counts satisfy
$$
 1-\operatorname{Corr}(K_s^{(1)},K_s^{(2)})
 \sim \frac{4(k+A_{k,b'})}{\sqrt{\pi s}}\sim 2\Pr(M>s).                  \tag{8c}
$$
To prove this, first consider one excursion from fixed positive $k,b'$. In fact
$\mathbb E|J_s-(s\wedge H_0)/2|=o(\sqrt s)$. The contribution up to $\lfloor\epsilon s\rfloor$ is bounded by $O(k\sqrt{\epsilon s})$ by the truncated wait estimate. After that cut the good surviving prefixes have probability $O_{k,\epsilon}(s^{-1/2})$ and conditional expected absolute stopped sign sum $O(s^{.86})$ by the same restart as in (8a). Bad prefixes cost $o(1)$ in expectation by the bounds there. Divide by $\sqrt s$, let $s$ increase and then let $\epsilon$ decrease. This proves the assertion for fixed intercept, with a dominating bound $O(k\sqrt s)$ uniform in the intercept from the truncated wait estimate. Sum over departures exactly as in (4). Live zero dates contribute bounded expectation. Thus the expected number of mismatches by $s$ is asymptotic to $2(k+A_{k,b'})\sqrt{s/\pi}$.

**[P]** This expectation is precisely the variance of the difference of the two counts. Their difference has martingale increments, of square one at mismatches and zero otherwise. Each variance is $s/4$, proving (8c). Restoring fixed initial prefixes or comparing at the same time despite a fixed relative shift changes each count by a bounded amount. For the difference, Cauchy–Schwarz bounds the change in variance by $O(1+s^{1/4})$ and for each individual variance the exact change is $O(1)$ by fair bits after its fixed prefix. The variance identity
$2\sqrt{V_1V_2}(1-r)=\operatorname{Var}(K_1-K_2)-(\sqrt{V_1}-\sqrt{V_2})^2$
therefore preserves the leading term. For immediate alignment the correlation loss is $O(1/s)$. For incompatible classes B gives $O(s^{-.14})$ correlation in absolute value for aligned counts by the predictable covariance formula. The bounded prefix changes cost $O(s^{-1/2})$ there. For an interval of length comparable to $X$ the error in each second moment is $O(s^2 2^s/X)$ by period counting, so the correlation statements transfer with additional error $O(s2^s/X)$ when this is small. These asymptotics explain slow locking without predicting a monotone finite sequence or a numerical stopping-time Pearson law.

## 4. D. A scalar replacement that retains the clock

**[P]** We give the one-extra-trit proof to specify the exact input to the joint theorem. No claim about extended conductors or positivity of basins is needed. Throughout, $O_A(t^{-A})$ means that any fixed power can be requested by choosing the powers in the preceding estimates sufficiently large.

### The marked trit

**[P]** Let $G_i$ be independent with $\Pr(G_i=j)=2^{-j}$ on positive integers. Set $A_p=\sum_{i\le p}G_i$ and $Y_p=\sum_{i=1}^p3^{i-1}2^{-A_i}$. Read denominators as units modulo powers of three. The joint law of
$$
 (A_p,Y_p\bmod 3^{p+1})
$$
differs in total variation by $O_A(p^{-A})$ from its lift in which the last trit is conditionally uniform given the clock and the first $p$ trits. This is an averaged statement over clocks.

**[P]** First bound the primitive Fourier coefficient even with a prescribed clock, without dividing by that clock's probability. Reveal the sums of successive disjoint pairs of gaps and a final singleton if present. The splits are then independent uniform positive compositions. At the start of pair $i+1$, after $2i$ gaps, the balanced multiplier is $t_i=t2^{-A_{2i}}\bmod 3^{R-2i}$ for initial conductor $3^R$ and unit $t$. In a pair of sum three the second term is fixed and the two first phases differ by $t_i/4$ in this ring. If $|t_i|\ge\eta 3^{R-2i}$, the normalized circular distance is at least $\eta/4$ by multiplying by four. The conditional modulus costs a factor at most $\cos(\pi\eta/4)<1$. All other factors are at most one. The pair sums determine the multipliers and the total. Hence a clock indicator can be discarded after this modulus bound.

**[P]** We show that for every $\epsilon>0$, at every sufficiently large starting exponent $R$ the expected product of these bounds in $\lfloor15R/32\rfloor$ pairs is below $\epsilon$, uniformly in the balanced starting unit. Write the latter as $2^s u$ with $u$ odd, $s<\lambda R$. Generate the gaps by fair flips waiting for heads. For large $s$ the number $H$ of heads through $s$ flips is at most $.54s$ except with probability $o_s(1)$. Inspect a fixed window of $W$ more flips. Skip its first five, then take disjoint groups of five. The count of groups $11011$ is at least $W/500$ outside probability $O(1/W)$ by its binomial variance. In each choose the first or second head so the cumulative head number $2i$ is even. The following two gaps total three in both cases. These are different pairs and fit within $\lfloor9R/20\rfloor$ pairs for large $s$ because $.54\lambda<.9$.

**[P]** At such a head at window position $j$,
$$
 2^j t_i=u+z3^{R-2i},\qquad z\equiv-u9^i3^{-R}\pmod{2^j}.
$$
Thus $t_i/3^{R-2i}$ differs from $z/2^j$ by at most $2^{-s-j}3^{.54s+W}=o_s(1)$ on the retained head-count range. For fixed $W$, $H\bmod 2^{W+1}$ tends in variation to uniform, by the finite Fourier factors $((1+\exp(2\pi i h/2^{W+1}))/2)^s$ at nonzero frequencies. In this comparison conditional on parity, $9^{\lfloor H/2\rfloor}$ is uniform on the units $1\bmod8$ modulo $2^W$, since successive squaring gives $v_2(9^{2^l}-1)=3+l$. Given the window and parity, $9^i$ multiplies this variable by a fixed unit. Consequently the fraction with $\|z/2^j\|_{\mathbb R/\mathbb Z}<2\eta$ is $O(\eta+2^{-j})$. Summing over positions and using Markov shows that fewer than $W/1000$ selected positions are small outside probability $O(\eta+1/W)+o_s(1)$. The head-count tail was charged separately, without conditioning the uniform comparison on it. Choose $\eta<1/100$ small, then $W$ large enough also to make $\cos(\pi\eta/4)^{W/1000}$ small, then $s_0$ large. This makes the expected product for $s\ge s_0$ less than $\epsilon/3$.

**[P]** For $s<s_0$ try $s_0+2$ pairs. All sums are three with probability $4^{-(s_0+2)}$. During such a run a small multiplier divisible by eight divides literally by eight as the modulus drops by nine. If small and indivisible by eight, the next balanced value has relative size at least $(1-9\eta)/8>\eta$, by clearing eight in its defining congruence. Thus some pair pays, giving a uniform short-trial expectation at most $\rho<1$. Run at most a fixed $N$ trials with $\rho^N<\epsilon/3$, switching permanently to the long test on encountering $s\ge s_0$ at a trial boundary. Future pairs are independent there. The no-switch contribution is at most $\rho^N$ by repeated conditioning, and the switch contribution at most $\epsilon/3$ by partitioning by the first switch. The fixed overhead fits in $15R/32-9R/20$ for large $R$.

**[P]** Iterate the resulting estimate at deterministic cuts of $\lfloor15R/32\rfloor$ pairs, replacing $R$ by $R-2\lfloor15R/32\rfloor\in[R/16,R/16+2]$. Starting at $R=p+1$, the number of available gaps remains $R-1$, enough at every large exponent. There are at least $\log_{16}p-O_\epsilon(1)$ cuts before a fixed threshold. Choosing $\epsilon$ arbitrarily small proves an $O_A(p^{-A})$ bound on every primitive coefficient at every marked clock.

**[P]** For variation split off the last $l=\lfloor p/12\rfloor$ gaps. For the head of length $a=p-l$, keep clocks $v\in[1.8a,3a]$ and $Y_a\le p^J$. The deleted mass is $O(e^{-cp}+p^{1-J})$ by the generating function $z/(2-z)$ and $\mathbb E Y_a=a/3$. At fixed $v$ every sequence has mass $2^{-v}$ and the integers $2^vY_a$ are distinct. Subtract $3^{a-1}$ and read the binary valuation to recover the last gap when $a\ge2$, then divide and repeat, using the total to recover the first. Counting in a residue modulo $3^{p+1}$ bounds the head density relative to uniform by $p^J+3^{p+1}2^{-v}\le p^J+1$ for large $p$, since $1.8(11/12)>\lambda$. Its normalized $L^2$ norm is at most $\sqrt{p^J+1}$.

**[P]** For fixed head and tail clocks the result is the convolution of this subprobability with the marked law of $3^a2^{-v}Y_l$. Subtracting the uniform lift leaves precisely primitive frequencies, where the tail multiplier is bounded by the coefficient estimate with exponent $l+1$. Parseval and $L^1\le L^2$ give error $\sqrt{p^J+1}\,O_M(l^{-M})$. Discard total clocks above $3p$ at exponential cost. There are $O(p^2)$ remaining clock pairs. Choose $J>A+3$ then $M>A+J+5$. This proves the marked assertion.

### From a trit to one shortcut step

**[P]** Take a uniform integer in an interval of width $V$ in one class modulo $D$. Further restricting it to any specified $r\bmod3$ changes the joint law of $(K_b,T^b)$ by
$$
 O_A(b^{-A}+2^b/V).                                                   \tag{D1}
$$
Only the range $V\gg 2^b$ needs proof. For a length-$b$ word with $p$ ones, (6) maps the allowed starts bijectively to points in the image interval of scale $3^p2^{-b}$ and translation $dC/2^b$, in one class modulo $D3^{p+1}$. Its residue modulo $3^{p+1}$ is $2^{-b}(3^p r+dC)$ and modulo $D$ it is the forced multiplicative residue. Indeed consecutive admissible inputs in the word class are $3D2^b$ apart. Dropping the translation moves only $O_D(1)$ endpoints per word since $C\le 2^b3^p$. Counting or normalizing per word costs in total $O_D(2^b/V)$. Thus we may use fair words followed by uniform points in the untranslated image class.

**[P]** Counting the odd locations backwards from the right gives $C/2^b=Y_p$ with geometric gaps, weighted by $2^{A_p-b}\mathbf1_{A_p\le b}$, since each admissible configuration then has weight $2^{-b}$. The weight depends only on the marked clock and is at most one. Discard $p<b/3$ at exponential cost by the fair-word bound. For the remaining $p$ apply the marked trit assertion with power $A+2$ and sum. Multiplication by $d$ preserves uniform trit lifts and $2^{-b}3^p r$ changes only this trit. The untranslated interval and its $D$ class depend just on $p$. The resulting law is independent of $r$. Averaging over the classes proves (D1).

**[P]** Given parity $e$, replace the next input by the uniform integers in the interval scaled by $3^e/2$ with its correct class modulo $D$. Parity is fair up to $O_D(1/V)$. The even branch is exact apart from endpoints. The odd branch has translation $d/2$ and one imposed trit, namely $2x'\equiv d\bmod3$. Removing the translation costs $O_D(1/V)$, removing the trit costs (D1) on the next $b$ steps. Thus the visible triple consisting of parity, next $b$-step count and endpoint after $1+b$ steps agrees in a maximal coupling except with error (D1). The endpoint determines the entire later trajectory.

**[P]** For $V\ge 2^{\mu t+t^{3/4}}$ this gives, uniformly in translate and residue,
$$
 d_{\rm TV}(\mathcal L(K_t),{\rm Bin}(t,1/2))=O_A(t^{-A}).               \tag{D2}
$$
Take $b=\lfloor\sqrt t\rfloor$. Telescope on independent replacement prefixes until $b$ steps remain. The current log width after $j$ replacements is $\log_2 V-\mu j+\lambda(K_j-j/2)$ in the independent experiment. Except with probability $O_A(t^{-A})$, all these deviations $|K_j-j/2|$ are at most $t^{2/3}$ by the fair-sign exponential bound and union. Thus the width pays for (D1) at every step, taking local power $2A+6$, and the last $b$ parities are fair up to $D2^b$ divided by the remaining width. This comparison preserves total count, without replacing the whole long word.

## 5. D continued. Scalar paths and moving floors in ordinary counting measure

### Overlapping comparisons

**[P]** For real $t$ large take a uniform integer in $[2^t,2^{t+1})$ in one fixed class modulo $D$. Let $\epsilon_j$ be independent fair bits, $P_j=\sum_{i=1}^j(\epsilon_i-1/2)$ and $s_j=t-\mu j+\lambda P_j$. Let $t^{1/3}\le h\le .9t$, $w=\lfloor t^{1/6}\rfloor$, and $N$ the first $j$ with $s_j\le h$, truncated at $\lceil10t\rceil$. The truncation is needed with exponentially small probability since $10\mu>1$. At an untruncated crossing $h-1<s_N\le h$ because the downward increment is at most one.

**[P]** Hybrid $j$ uses an independent prefix up to $j\wedge N$ and, given that prefix, starts a true path at a fresh uniform integer on the octave of log scale $s_{j\wedge N}$ and the updated residue. Before stopping couple adjacent hybrids using the visible triple above with $b=w$. More explicitly, keep the common prefix, couple the two conditional triple laws by their common mass, then draw hidden starts conditionally on their respective triples. These are countable distributions. This gives a transition from the old hybrid to the next by disintegrating the joint coupling given the old data. Iteration preserves the new hybrid marginal, regardless of previous success events. On stopped prefixes use identity. The probability of any failure is at most $O_A(t^{-A})$ by summing (D1) with power $6A+18$ at scales above $h$, using $2^{w-h}$ for the width term.

**[P]** On success each adjacent pair agrees in cumulative count and physical state from index $j+1+w$ onward. For any index $l\le N+w$ compare the true path to hybrid $(l-w)_+$. All intermediate couplings already agree there, and this hybrid has at most $w$ true steps since a fresh start. Its log height changes by at most $2w$ since each positive shortcut step has ratio in $[1/2,4]$. Extend the independent bits beyond $N$ if needed. Simultaneously,
$$
 |K_l-l/2-P_l|\le w,\qquad |\log_2 T^l x-s_l|\le 1+3w\quad(l\le N+w).   \tag{D3}
$$
At $N+w$ the initial true path agrees with the final hybrid including total count. The fresh state of that final hybrid is uniform conditional on the independent stopped prefix in its marginal law. All future bad events used below are charged in this marginal, without conditioning on success.

### A finite budget down to an arbitrarily slow floor

**[P]** There is a constant $C_0$ such that for these octaves
$$
 \Pr(\tau^T_B>C_0(t+1))\ll B^{-1/100}\qquad (t\ge0,\ B\ge1).           \tag{D4}
$$
Here and below a nonempty residue-restricted octave is understood. We prove this with a preliminary elementary record bound. Put $\eta=1/50$ and $p=(1-\eta)/\lambda>.61$. In the integer octave $[2^m,2^{m+1})$, failure of the slope log $q_j=\lambda K_j-j$ to drop strictly below $-\eta m$ through $m$ steps requires $K_m\ge pm$. There is one point per word. The fair-binomial tail is $\le\exp(-2(.11)^2m)\le 2^{-.03m}$ since $\ln2<.7$.

**[P]** Restart at the first such drop, unless already below $B$. At a new global minimum of $q$ the additive term has modulus at most $5j/2$, since its individual summands are $(d/2)2^{q_j-q_{i+1}}$ for odd dates $i<j$. Each restart is a global minimum, by induction, and the stage version of this bound makes the next integer rank at most $(1-\eta)m+O(1)$, hence at most $(1-\eta/2)m$ for large ranks. For sufficiently large $B$ the total steps up to a hit or a first failed stage, including that stage, are therefore at most $H_0=C_1(t+1)$ for fixed large $C_1$.

**[P]** If $B\ge 10H_0$ and no hit occurs by $H_0$, let $y>B$ be the start of the first failed stage at elapsed pair $(j,K_j)$. The record bound gives $|2^{q_j}x-y|\le5H_0/2$, $2^{q_j}\gg y/2^t$, $y\ll2^t$. At most $O(H_0 2^t/y)$ initial integers have this pair and value. Sum over $O(H_0^2)$ pairs and over the failed states, whose reciprocal mass in rank $m$ is at most $2^{-.03m}$. Dividing by the octave population gives $O((t+1)^3 B^{-.03})$, also for a fixed residue by domination. This proves (D4) when $t\le B^{1/200}$ for large $B$.

**[P]** For $t>B^{1/200}$ take $h=t/2$ in (D3). For large $B$, both the original and fresh paths remain above $B$ through the comparison buffer, since $t/2-2-3w>\log_2 B$. At alignment the fresh path has spent $w$ steps and the original $N+w$. For $C_0\ge\max(C_1,30)$, $N+C_0(s_N+1)\le C_0(t+1)$ off truncation. Thus the bad probability is at most its supremum for scales in $[t/2-1,t/2]$ and any residue, plus $O(t^{-4})$. On any decreasing chain the scales before the last replacement exceed $B^{1/200}$ and each earlier one is at least twice the next. The sum of errors is at most a constant times $B^{-4/200}\sum_{j\ge0}2^{-4j}$. This proves (D4), enlarging constants for bounded $B$. The proof uses only one extra trit.

### A deterministic proxy for all clocks

**[P]** Put $t=\gamma N_*$ with integer $N_*$ large, let an integer $l\asymp N_*^{9/10}$ be given and put $j_*=2(N_*-l)$. On an octave of log scale $t+O(1)$ consider all thresholds in $[b,2^H]$ with $b\to\infty$, $H=o(\sqrt t)$. Use (D3) at that actual scale $t'$ with $h=2H+2(t')^{1/3}$. Outside probability $O_A(t^{-A})$,
$$
 j_*<N,\quad |N-2N_*|\ll \sqrt t\ln t,\qquad
 |P_N-P_{j_*}|\ll t^{.45}\ln t .
$$
Indeed the maximum of $|P_i|$ through $10t'+1$ is at most $\sqrt t\ln t$ with such an error by the fair-sign tail. Substitute in $s_N=t'-\mu N+\lambda P_N$ and use $s_N=h+O(1)$. For the increment bound take a union over the deterministic window of length $O(t^{.9})$ after $j_*$. All true heights through $N+w$ and fresh heights through $w$ exceed $2^H$ by (D3) and the per-step bound. By (D4) the fresh path hits $b$ in $O(h+1)$ steps except with probability $O(b^{-.01})$. Consequently simultaneously for these thresholds
$$
 \tau^T= N+O(h+1),\quad \tau^U=N/2+P_N+O(h+w+1),\quad
 \tau^C=3N/2+P_N+O(h+w+1).
$$
Here the bound on the odd count follows by agreement at $N+w$ and the number of remaining steps. Substituting $N=(t'-s_N+\lambda P_N)/\mu$ gives respective coefficients $\lambda/\mu,1/\mu,(1+\lambda)/\mu$ of $P_N$ for $T,U,C$. Dividing by their respective $\sigma_J$ gives $2\sqrt\mu$ in each case. Since $L_x=t+O(1)$, (D3) implies
$$
 \max_J\left| Z^J_f(x)-2\sqrt{\mu/t}\,(K_{j_*}(x)-j_*/2)\right|
 \ll t^{-.05}\ln t+(1+H)/\sqrt t                                  \tag{D5}
$$
except on mass $O_A(t^{-A}+b^{-.01})$, including misses. This is a statement about the actual path and therefore transfers by bounded density to fixed affine images in comparable octaves. Fixed shifts of $j_*$ change the proxy by $O(t^{-1/2})$.

**[P]** In particular (D3) and the ordinary fair-walk CLT already give the scalar moving-floor law. For $S<1/\mu$ the same estimates give $W_x$ within $O((1+w)/\sqrt t)$ of the polygonal process $2P_{st}/\sqrt t$ uniformly there, off probability $O_A(t^{-A})$, since changing the time by $O(1)$ costs bounded increments. For scalar tightness partition $[0,S]$ into intervals of length $\delta$, with a possible shorter last one. An oscillation exceeding $\epsilon$ over distance $\delta$ forces a deviation from the left endpoint of at least $\epsilon/4$ in one of the intersected intervals. By §2 the limsup probability is at most $C_S(1+1/\delta)e^{-c\epsilon^2/\delta}$, tending to zero. The process starts at zero, so this is the tightness criterion for continuous paths. The supremum has uniformly bounded fourth moment by the maximal inequality for martingales and the deterministic $O(\sqrt t)$ bound on the exceptional event. Tightness and these bounds transfer by bounded density. We use this transfer for errors and tightness, never to infer equality of limiting distributions from domination alone.

## 6. The common experiment and order at a cut

**[P]** Use a real parameter $U$ uniform on an interval in a fixed compact subset of $(0,\infty)$, of length bounded below. Each arm has a fixed odd multiplier $a>0$ and a parameter $c\bmod D$. These local multipliers will be the $\alpha_i$ of §2. For integers $k,l$ define
$$
 r_k=\lfloor\theta k\rfloor,\quad d_l(k)=2(l-r_k),\quad
 w_l(k)=2^{d_l(k)}3^{k-d_l(k)/2}
       =2^{\gamma l}(4/3)^{\{\theta k\}}.
$$
The entry $X_l(k)$ is the largest integer at most $aUw_l(k)$ congruent to $cw_l(k)\bmod D$. Negative powers of two and three are units for this congruence. The date decreases by one per shortcut. At date $d'=d_l(k)-j$ write
$$
 z=k+K_j(X_l(k))-j/2,\qquad W(d',z)=2^{d'}3^{z-d'/2}.
$$
The leading real term is $aU W(d',z)$ and the residue is $cW(d',z)$. Both statements follow from (6), the first with an additive error from rounding and the affine sum. At any common date the difference of positions is integral.

**[P]** In a transition $n=m+q$ take $c_0m\le q\le m/40$ with any fixed $c_0>0$. All indices in one experiment lie in a window of width $O(m^{2/3})$. Their absolute location need not be bounded. Let $\mathcal D_l$ specify $\lfloor\gamma l+l^{4/5}\rfloor$ binary fractional digits of $U$ and its integer part, using half-open cells. These sigma fields increase with $l$. Write
$$
 F_{l,h}(k)=k+K_{2(l-h)}(X_l(k))-(l-h).
$$
This is the position at the **individual** cut $d_h(k)$, not necessarily the common date $2h$.

**[R]** Why not iterate independent forward replacements on all arms? For two odd integral multipliers on a complete binary period, each word separately is in bijection with the source, even after adding a fixed intercept. The pair is uniform on the graph of a permutation, so its variation distance from product words is $1-2^{-t}$ at length $t$. A pair of marginal endpoint comparisons like (D1) does not control tests depending on both endpoints. In particular, applying (D1) with the other trajectory frozen would require its hypotheses under a conditional input law that could already specify the entire source residue. The proof below uses forward selection only for unconditional tests and scalar conditionals to control reverse increments.

### A. Disintegration and simultaneous fresh bits

**[P]** Use any deterministic polynomial-size list of entries with $m\le l\le n$. Put
$$
 d_*=\max d_l(k),\qquad e_*=\min(k-d_l(k)/2),\qquad P=2^{d_*}3^{e_*},\qquad V=PU .
$$
At the entry minimizing the exponent, $P\ge w_l(k)\ge2^{\gamma m}$. Write $V=\rho+D H+\xi$ with $\xi\in[0,1)$, $\rho\in\{0,\ldots,D-1\}$ and $H$ integral. Given $\xi,\rho$ the conditional law of $H$ is uniform on the consecutive integers for which $\rho+D H+\xi$ is in the dilated interval. Indeed the density in $d\xi$ is identical for each such term in the disjoint unit-interval decomposition. There are at least $cP/D-1$ choices for fixed $c>0$. Thus for
$$
 J=\lceil 2q+m^{3/4}+m/8\rceil
$$
the variation of $H\bmod 2^J$ from uniform is at most $2^J/(cP/D-1)=O(2^{-.2m})$ for large $m$, since $1/20+1/8+.2<\gamma$. The same is true for the low bits of $\lfloor V\rfloor$ since $D$ is odd. This is a **single** common vector of bits. It is never asserted that the arm words are independent in total variation.

**[P]** At an entry delayed $j=d_*-d_l(k)$ set $e=k-d_l(k)/2-e_*\ge0$. Its real input is $a3^e2^{-j}V$. Given $\xi,\rho$ and $H\bmod2^j$ the rounded entry has form
$$
 b_j+D a3^e\lfloor H/2^j\rfloor .
$$
Indeed increasing $H$ by $2^j$ adds the integer $Da3^e$ and commutes with rounding in the prescribed class, even at a rounding boundary. The known term $b_j$ is obtained by setting the quotient to zero. No conditioning on the rounded value is performed. By induction at global bit time $t$ (date $d_*-t$), every active state has form
$$
 b_t+D a\,3^{z-(d_*-t)/2-e_*}\lfloor H/2^t\rfloor .                 \tag{A}
$$
The exponent increases by the parity at each step. Exposing the next bit determines that parity, and the new constant term follows by ordinary substitution. Thus under ideal bits each arm reads a predictable sign times one common fair sign, and after every prefix the unread quotient remains Haar for all tests within the bit budget.

**[P]** This idealization may be made by coupling $H\bmod2^J$ conditionally on $\rho,\xi$, retaining the same real data on agreement. Statements using a real height below concern either the original input or errors in which the unknown high quotient cancels. In particular subtracting $aUW(d',z)$ from (A) cancels the quotient exactly. Ratios of two leading terms at a common date also equal the ratios of unread coefficients. The integer $u_0$ of §3 and any stopping-time intercept are determined by the exposed information. This explains why real bounds can be charged without imposing an extra condition on fresh digits.

**[P]** The spread of entry dates is at most $2q+O(m^{2/3})$. The experiment therefore covers all dates through the last individual cut at level $m$, its postponement by $O(m^{2/3})$ and an allowance of $m/16$ for further comparisons, for large $m$. For each path at each of these dates the real error is bounded by $D$ times the gain plus $D C/2^t$ with $t$ now its elapsed time. Their first moments are $1,t/4$. Taking a threshold $m^{40}$ bounds the chance of large error along a fixed path by $O(m^{-37})$. For a larger polynomial list increase 40 by its degree. Centered displacements on all subintervals of length $O(m^{3/4})$ are at most $m^{.42}$ except with superpolynomially small probability by the fair-bit tail, since $.84>.75$. On the entire range the bound $m^{2/3}$ also has such an exception. All probability estimates in this paragraph are unconditional in the real-cell filtration.

### O. First equality, fusion and order

**[P]** Two entries on one arm use the same $a,c$. At the first common date of position equality after both have entered, the two coefficients in (A) coincide. The difference of current states is therefore a known integer, divisible by $D$ by the residue formula. Their leading terms coincide too. On the event that the two real errors there are bounded by $m^{40}$, their difference has modulus at most $2m^{40}$. The position test is a stopping time of the bit filtration, and the size test on this difference is prefix-measurable. Conditional on that prefix the first state divided by $d$ is Haar on the remaining bits. Apply (M) at level zero. With $w_0=\lceil m^{1/4}\rceil$ steps reserved, the probability of an equality in the test range followed by failure to fuse within $w_0$ is
$$
 O(m^{-1/8}\sqrt{\ln m}+m^{-37}+2^{-.2m}).                            \tag{O}
$$
Condition on each possible first equality and sum its probability only once. If already fused, both states and positions stay identical. Before fusion, the position gap moves by at most one per step. A reversal from an ordered pair therefore passes through equality and can overshoot by at most $w_0$. This also applies to an ordering first compared later than the first equality, since any nonzero gap after that equality lasts at most $w_0$ dates.

**[P]** For a finite list put $r_*=\max r_k$ and $C_l=2(l-r_*)$. These common cuts postpone every individual cut by $0\le 2(r_*-r_k)=O(m^{2/3})$. They are exactly $2(l-h)$ dates apart. On the displacement event above, entry, intermediate and terminal positions at common cuts differ from their individual values by at most $m^{.42}$ each. Thus for a path from $k$ at $l$ and a lower entry $k'$ at $h$, if $F_{l,h}(k)\le k'-3m^{.42}$, the first lies below the second at $C_h$, and at any later common cut it is at most $w_0$ above the second. The reversed inequalities hold interchanging order. At individual terminal cuts the tolerance is $2m^{.42}+w_0$. These are deterministic implications outside (O) and the displacement errors. They require no monotonicity of the rounded integer map.

### Scalar comparison given a real cell

**[P]** For $m^{.97}\le v\le m/40$ and $m\le l\le n-v$ we have
$$
 \mathbb E\sup_x\left|\Pr(F_{l+v,l}(k)-k\le x\mid\mathcal D_l)
                 -\Phi(x/\sqrt{v/2})\right|\ll m^{-.01}.                \tag{D6}
$$
On a full cell the entry is uniform in one residue progression up to two endpoint weights, with log width $\gamma v-l^{4/5}+O(1)$. The endpoint error is exponentially small in a power of $m$, and the two clipped outer cells of the original interval have exponentially small total mass. Use (D2) for $t=2(v-\lceil v^{.9}\rceil)$ steps. Indeed $\gamma v^{.9}$ dominates $l^{.8}+(2v)^{.75}+O(1)$ since $.97\cdot.9>.8$. For the remaining centered increment, the probability of exceeding $v^{.48}$ is $O(\exp(-c v^{.06}))$ plus the complete-period error on the whole real interval, whose log width is at least $\gamma m+O(1)$ and which needs $2v$ bits. This unconditional bound also bounds the mean of its conditional probability. No independence of the remainder from the first count is required.

**[P]** The elementary fair-binomial normal approximation of §2 has uniform error $O(v^{-1/8})$. The discarded variance fraction costs $O(v^{-.1})$ by boundedness of $x\Phi'(x)$. Shifting the argument by $v^{.48}$ costs $O(v^{-.02})$. These costs and the conditional remainder bound are simultaneous in the threshold, proving (D6). In addition, any fixed entry at level $l$ and every deterministic test of its whole trajectory are $\mathcal D_l$-measurable up to error $O(2^{-l^{.8}})$ in probability. Indeed there are $O(2^{\gamma l})$ entry discontinuities on the interval, each affecting at most two cells. Use the value at a chosen point in each cell. Later selection from finitely many entries costs at most their summed errors.

## 7. The reverse thresholds and their conditional moments

**[P]** Use a fixed number of distinct classes. In terms of $(a,c)$ this means for each pair either $a_2/a_1\notin3^{\mathbb Z}$, or $a_2/a_1=3^p$ and $c_2\ne3^p c_1\bmod D$. In the latter case at a common date with coefficient ratio one the residue difference is $(c_2 3^{-p}-c_1)W(d',z_1)\ne0\bmod D$, exactly the nonzero condition of B. We also allow two copies of the same arm with starting indices separated as specified below.

**[P]** The target for fixed deterministic thresholds $x_i$, uniformly in their choice, is
$$
 \mathbb E\left|\Pr\big(\forall i,\ F^i_{n,m}(k_i)-k_i\le x_i\mid\mathcal D_m\big)
              -\prod_i\Phi(x_i/\sqrt{q/2})\right|
 \ll_r K^{-1/32}.                                                     \tag{7}
$$
Take $K=\lfloor m^{1/10^7}\rfloor$, capped for the separated same-arm pair by $\lfloor |k_1-k_2|/\sqrt m\rfloor$. Bounded $K$, including zero, is covered by replacing it by $\max(1,K)$ in the bound. This yields the original sum of a power of $m^{-1}$ and a power of $(1+|k_1-k_2|/\sqrt m)^{-1}$ in that case. We work with sufficiently large $K$ and $m$. The distinction between $\sup_x\mathbb E|\cdot|$ in (7) and $\mathbb E\sup_x|\cdot|$ in (D6) is essential.

**[P]** Write $l_j=m+\lfloor jq/K\rfloor$, $0\le j\le K$, and $s_j^2=(l_{j+1}-l_j)/(2m)$, so $s_j^2$ lies between positive constants times $K^{-1}$ and the shortest step exceeds $m^{.97}$ for large $m$. From now through §9 measure positions relative to $k_i$ in units $\sqrt m$, and put $v_i=x_i/\sqrt m$. We may assume $|v_i|\le K/64$. A more negative bound makes the intersection negligible, and a more positive one may be dropped by the scalar tails, in mean conditional error as well. Use the grid $z=pK^{-100}$, $|p|\le M=\lfloor K^{101}/16\rfloor$. The actual integer index at $z$ is $k_i+\lfloor \sqrt m\,z\rfloor$. The spacing error in scaled units is at most $m^{-1/2}$. Zero is exact.

**[P]** At positive level $j$ call a grid point successful when its path from $l_j$ ends at level $m$ with individual position $\le k_i+\sqrt m\,v_i$. Let $R_{ij}$ be the largest successful grid coordinate, using the left endpoint if empty, and $R_{i0}=v_i$. For reverse conditioning replace by the $\mathcal D_{l_j}$-measurable versions of §6. In forward calculations use the original paths. There are $O_r(K^{102})$ paths and $O_r(K^{204})$ pairs. The common-experiment range contains their $O(K\sqrt m)$ extra spread. A union over pairs in (O), over all paths for the short-time tolerances and over all cell replacements costs $O_r(K^{-1000})$. At every positive level a terminal strip of width $20m^{-.08}$ about $v_i$ costs $O(\sqrt K m^{-.08}+m^{-.01})$ per path by (D6) with lower level $m$. Their union also costs $O_r(K^{-1000})$, as $m\ge K^{10^7}$. Outside these exceptions success is an initial segment of the grid by O, since distinct starts are separated by more than $3m^{.42}$ in index units. A failed lower start followed by a successful higher one would force a terminal position into the excluded strip. At the endpoints the absolute displacement required for incorrect clipping is at least a constant times $K$ in scaled units, so (D6) and the Gaussian tail exclude that case at cost $O_r(K e^{-cK^2}+K m^{-.01})$. The same tests at the nearest mesh points to $\pm K/32$ keep every $|R_{ij}|\le K/32+K^{-100}$ except with that order of error. All these exceptional probabilities are $O_r(K^{-1000})$. In particular $R_{ij}\ge z$ agrees with success at any grid point simultaneously. For $j=0$ use the exact deterministic comparison.

### R1. The forward comparison that gives the reverse step

**[P]** For $G_j\sim N(0,s_j^2)$ independent of the real cells and $1\le a\le4$,
$$
 \mathbb E\left|\mathbb E\big((R_{i,j+1}-R_{ij})^a\mid\mathcal D_{l_j}\big)
                         -\mathbb E G_j^a\right|\ll K^{-70}.             \tag{8}
$$
Fix **one** start $z$ at $l_{j+1}$, and call its scaled position at its individual $l_j$ cut $Y$. Write $\Delta=K^{-100}$. For $j>0$ and $Y<R_{ij}-3\Delta$ compare at $C_{l_j}$ with the successful entry at $R_{ij}$. Entry rounding and postponements use at most $2m^{-.08}+m^{-1/2}<\Delta$. The path is lower. Its terminal position cannot exceed the successful terminal position by more than $2m^{-.08}+w_0/\sqrt m$ by O. The excluded terminal strip therefore guarantees success. If $Y>R_{ij}+3\Delta$, compare instead to the first unsuccessful point $R_{ij}+\Delta$. This forces failure by the opposite inequality. For $j=0$ use $Y\le v_i$ directly. This proves both inclusions needed for the comparison, even if $Y$ is outside the grid.

**[P]** The band $|Y-R_{ij}|\le3\Delta$ has mean conditional probability $O(\sqrt K\,\Delta+m^{-.01})$ by (D6), since the center is measurable in $\mathcal D_{l_j}$. Atoms are covered by left limits. The same scalar estimate compares $\Pr(Y\le R_{ij}\mid\mathcal D_{l_j})$ with $\Pr(R_{ij}+G_j\ge z\mid\mathcal D_{l_j})$, paying $O(\sqrt K m^{-1/2})$ for rounding. Thus for each $z$ the conditional upper-tail discrepancy has $L^1$ norm $O(K^{-95})$. There is **no union over $z$ of the random-center band**. For between-grid arguments round the reverse threshold up to the next grid point and use the normal density bound $O(\sqrt K)$. Outside the grid the bounded reverse value and the central bound on $R_{ij}$ give exponentially small Gaussian tails in expectation, with an additional $O(K^{-1000})$ clipping probability. More precisely, contributions to moments up to degree four from clipping $R_{ij}+G_j$ to the grid interval are $O(K^4(K^{-1000}+e^{-cK^2}))$, by independence of $G_j$ and $R_{ij}$ and the Gaussian tail integral.

**[P]** For a clipped variable $X$ on $[a_0,a_1]$ integrate the upper tails against the derivative of $(x-R_{ij})^a$, adding the common left endpoint value. This identity holds conditionally since the center is known. The absolute integral cost is at most $C K^4$ times the uniform-in-argument $L^1$ bound by Fubini. This proves (8), including the deterministic level-zero start.

## 8. R2. Eight forward observations and the mixed sums

**[P]** For any two coordinates, the simultaneous upper tails of at most eight reverse values at arbitrary levels agree to $O(K^{-90})$ with those of two independent Gaussian walks starting at $v_i$ with step variances $s_j^2$. This assertion is unconditional. It also holds for a single coordinate. First reduce to positive levels and grid thresholds by the preceding clipping and agreement events. Rounding costs $O(\sqrt K\,\Delta)$ per Gaussian test at positive levels, deterministic tests at zero being exact. For thresholds outside the grid use the central tails. We prove the comparison for the remaining forward tests.

### Selection at deterministic cuts

**[P]** Each test asks that a fixed path finish at or below the same terminal $v_i$ within its coordinate. In forward order, at the common cut of each new start retain the path of largest current position among it, any other simultaneous starts and the previously retained path, with fixed tie-breaking. This decision is made before the next bit. A discarded path can exceed its winner later by at most $w_0$ by O. Chaining at most eight discards shows that the final retained position differs from the maximum over all paths at the common terminal cut by at most $8w_0$. Entry and terminal postponement errors are at most $m^{.42}$ each per path. Consequently the terminal maximum differs by $O(m^{-.08})$ in scaled units from the output of the following deterministic rule applied to the actual selected increments. Insert the prescribed grid coordinates at their cuts by maximum, and add the selected centered count increments divided by $\sqrt m$ between consecutive cuts. At each insertion maximum is 1-Lipschitz in the sup norm, so these errors add at most eight times. An inactive coordinate is omitted until its first start.

**[P]** For independent centered Gaussian interval totals with variance equal to the number of dates divided by $4m$, this output in each coordinate is exactly the maximum of the prescribed starts plus their respective suffix sums. Testing that maximum at $v_i$ is equivalent to upper-tail tests on $v_i$ minus each suffix sum. In reverse order these are Gaussian walks with the asserted step variances, since common cuts are exactly $2(l_{j+1}-l_j)$ apart. All suffixes in use have variance $\gg1/K$.

### Quantitative comparison of the selected totals

**[P]** For every fixed cross-coordinate candidate pair apply B on their overlap. At the first common activation the difference $h_0$ of exponents in (A) is the position difference. It is $O(m^{2/3})$ off a superpolynomial tail by the displacement estimates at entry. The entering normalized intercept is bounded by a fixed polynomial because the ratio of leading terms equals the ratio of unread coefficients. Explicitly, if $Y/X$ has leading ratio $(B/A)3^{h_0}$, then $u_0=A3^{h_0^-}E_Y-B3^{h_0^+}E_X$ with $E$ the real errors of §6. These are prefix quantities at the restart. On exceptional prefixes charge the entire range. In the separated same-arm case the original centers are at least $K\sqrt m$ apart and the grids extend by at most $K\sqrt m/16$ each. Maximal fair-walk tails for each path from its own entry keep the common gap above $K\sqrt m/4$ in modulus except on mass $O(e^{-cK^2})$. This follows by bounding each displacement by $K\sqrt m/4$, via the exponential submartingale inequality over at most $m$ steps. Thus B costs $O(m^{.86}+me^{-cK^2})$ per pair, without any conditioning on its later selection.

**[P]** Split each of the at most eight forward intervals at deterministic positions into pieces of length at most $\lfloor m^{.95}\rfloor$, using $O(m^{.05}+1)$ pieces. Think of a vector with one coordinate per active arm per interval. Each piece contributes only to the corresponding interval slots. Conditional on the bit prefix there, the selected paths are known. Each increment has mean zero and exact diagonal variance equal to its length divided by $4m$. Conditional cross moments in a piece are its expected bracket divided by $4m$, since cross-date products vanish by conditioning at the later bit. More explicitly for paths $a,b$ the summand is
$$
 \frac{\mathbf1_{\{a,b\ {\rm selected}\}}}{4m}
 \mathbb E\left(\sum_{t\ {\rm in\ piece}}\sigma^{ab}_t\mid{\rm prefix}\right).
$$
Jensen and summing over all fixed candidate pairs remove the selection indicators. Splitting sign blocks at piece endpoints costs at most $2\ell$ per piece per pair. Therefore the sum of expected absolute conditional mixed moments is
$$
 O(m^{-.14}+m^{-.95}\ell+e^{-cK^2}).                                \tag{8b}
$$
For a piece of length $h$ each active selected marginal is a fair sum conditional on the prefix. Its fourth moment is $O(h^2/m^2)$ after scaling. The sum of vector third absolute moments is $O(\sum (h/m)^{3/2})=O(m^{-.025})$, also for independent Gaussian replacements.

**[P]** For a smooth function of this fixed-dimensional vector telescope in chronological order with actual past and independent Gaussian future. Taylor-expand at the sum of past and future excluding the current piece. Average out the independent future before conditioning on the prefix. Constant, linear and diagonal terms cancel, and (8b) bounds the mixed error times the second derivative norm. Third derivatives cost $O(m^{-.025})$ times their norm by Taylor's remainder. This argument applies to the vector of interval totals, so future selection decisions are never conditioned upon.

**[P]** To make smooth upper and lower functions, enlarge or shrink every suffix inequality by $C\epsilon$, then convolve the indicator with a smooth probability density supported in the radius-$\epsilon$ ball, $\epsilon=K^{-200}$. For instance normalize $\exp(-1/(1-|x|^2))$ on the unit ball and rescale. The constant $C$ dominates the finitely many suffix Lipschitz constants and the $O(m^{-.08})$ perturbation in units $\epsilon$. Derivatives of orders through three cost $O(K^{600})$. Each Gaussian boundary band has probability $O(\sqrt K\,\epsilon)$. The total comparison error is at most
$$
 O\big(K^{600}(m^{-.14}+m^{-.95}\ell+m^{-.025}+e^{-cK^2})
       +K^{1/2-200}+K^{-1000}\big)=O(K^{-100}).
$$
The grid rounding error $O(K^{1/2-100})$ leaves $O(K^{-90})$ for arbitrary thresholds. Complements give any orientations by finite inclusion-exclusion. Two groups suffice here even in a larger tuple because this estimate will only be used on a single mixed quadratic term at a time.

**[P]** Write $D_{ij}=R_{i,j+1}-R_{ij}$ within §§8–9. For any consecutive block $I$ of $s$ steps and distinct $i,i'$ we obtain
$$
 \mathbb E\left|\sum_{j\in I}D_{ij}D_{i'j}\right|^2
                  \ll s/K^2+K^{-70}.                               \tag{9}
$$
Indeed expand the square into $s^2$ products of four differences involving at most eight reverse values. Expand each product into 16 monomials. Represent each clipped value as the left endpoint plus the integral of its upper-tail indicator. Multiplying four copies costs at most $O(K^4)$ in total variation of the integration weights, including repeated arguments. Gaussian clipping errors are $O(K^4 e^{-cK^2})$ by the bounded total variances and $|v_i|\le K/64$. Thus the total error is $O(K^2 K^4 K^{-90})$ plus negligible tails. In the Gaussian comparison off-diagonal terms vanish by independence of disjoint increments, and each diagonal term equals $s_j^4\ll K^{-2}$. This proves (9).

## 9. R3. Conditional rectangles and the error sum

**[P]** Let $R_j$ denote the vector of reverse values. Multiply the final test by an arbitrary real $\mathcal D_m$-measurable weight $W$ with $|W|\le1$. Use independent Gaussian vectors $G_j$ of covariance $s_j^2 I$, independent of all real cells. For a bounded smooth $f$, put $f_j(x)=\mathbb E f(x+\sum_{k\ge j}G_k)$ through step $K-1$, so $f_K=f$. Telescope
$$
 \sum_{j=0}^{K-1}\mathbb E W\big[f_{j+1}(R_j+D_j)-f_j(R_j)\big].
$$
Expand to order two at $R_j$. The weight and derivatives there are measurable in $\mathcal D_{l_j}$. By (8) the total linear and diagonal errors are $O_r(K^{-69})(\|\nabla f\|_\infty+\|\nabla^2 f\|_\infty)$. Fourth moments are $O(K^{-2})$ by (8), so the total remainder is $O_r(K^{-1/2})\|\nabla^3 f\|_\infty$. No independence of reverse increments has been assumed.

**[P]** Fix a coordinate pair and partition the steps into consecutive blocks of $b_K=\lfloor\sqrt K\rfloor$ steps, possibly a shorter last block. At block start $a$ freeze the mixed derivative at $\partial_{ii'} f_{a+1}(R_a)$. For $a\le j<a+b_K$,
$$
 \mathbb E|R_j-R_a|^2\ll_r (j-a)/K+K^2 K K^{-70}\ll_r K^{-1/2}.
$$
To see this expand each coordinate square. Diagonal expectations are $O(1/K)$. In each earlier-later product the earlier difference is measurable at the later conditioning field and bounded by $O(K)$, and the later conditional drift has $L^1$ norm $O(K^{-70})$. The difference of convolution kernels from $a+1$ to $j+1$ amounts to adding independent Gaussian variance $O_r(b_K/K)$, of root mean square $O_r(K^{-1/4})$. The $L^2$ change of the mixed derivative is therefore at most $O_r(K^{-1/4})\|\nabla^3 f\|_\infty$. Since $\|D_{ij}D_{i'j}\|_2\ll1/K$ by fourth moments, Cauchy–Schwarz gives total freezing cost $O_r(K^{-1/4})\|\nabla^3 f\|_\infty$. For frozen terms take absolute values after summing in the block. By (9) the cost is at most
$$
 C_r\|\nabla^2 f\|_\infty\,\lceil K/b_K\rceil
                \big(\sqrt{b_K}/K+K^{-35}\big)\ll_r K^{-1/4}\|\nabla^2 f\|_\infty .
$$
This step uses only an unconditional second moment, even though $W$ is arbitrary.

**[P]** Apply smooth upper and lower approximations as in §8 to the orthant $R_{iK}\ge0$ with radius $K^{-1/32}$. Derivative loss is $O_r(K^{3/32})$, giving a smooth error $O_r(K^{-5/32})$. The terminal Gaussian variance is $q/(2m)\ge c_0/2$, so the Gaussian boundary error is $O_r(K^{-1/32})$. Use first $0\le W\le1$, then subtract the estimates for positive and negative parts. The comparison main term is $\mathbb E W$ times the independent Gaussian probability. At zero the forward test is exactly the requested integer start and §7 bounds the discrepancy of the two events. Choosing $W$ to be the sign of the conditional discrepancy proves (7). No cellwise uniform bound has entered the argument.

**[P]** For distinct classes in particular the error is $O_r(m^{-\beta})$ with $\beta=1/(32\cdot10^7)$. For the separated pair one may take
$$
 O\left(m^{-\beta}+(1+|k_1-k_2|/\sqrt m)^{-1/32}\right).
$$
This completes the local estimate. The next step is necessary because the future values to be read are functions of the same $U$.

## 10. G. A joint skeleton at deterministic dates

### One transition with a fresh lower parameter

**[P]** Work with one representative per class, at most $r$ representatives. The starting scale is $N_*$ and the last scale $l_*\asymp N_*^{.9}$. We use decreasing integer levels $n,m$ between these extremes with $c_0m\le n-m\le m/40$. Assume $|k_i|\le N_*^{.55}$ at the top of a transition. This is $O(m^{11/18})$, which is $o(m^{2/3})$. The observation for this transition is at global date $2m$, so from $X_n(k_i)$ it has elapsed time $2q-2r_{k_i}$, positive for large $N_*$. Its position differs from $F^i_{n,m}(k_i)$ by at most $m^{.42}$ off a superpolynomial tail by §6, as the time difference is $O(m^{2/3})$. All later observations are at the specified smaller global dates. At the topmost start $k_i=0$ the position at date $2m$ is exactly the original centered count at elapsed time $2(N_*-m)$.

**[P]** Put $\rho=\beta/(4(r+1))$ and $R=\lfloor m^\rho\rfloor$. For each arm partition the scaled displacement range $[-R,R)$ into $2R^2$ half-open bins of width $1/R$, with grid entries $k_i+\lfloor z\sqrt m\rfloor$ at all endpoints $z$. Use one overflow symbol for falling outside the box in any coordinate. Let $I$ be the vector bin for $(F_{n,m}^i(k_i)-k_i)/\sqrt m$. By differences of the rectangle tests (7), also valid for strict inequalities by taking left limits, the mean conditional variation between $I$ given $\mathcal D_m$ and the bins of independent $G_i/\sqrt m$, $G_i\sim N(0,q/2)$, is
$$
 O_r(R^{2r}m^{-\beta}) .                                             \tag{10}
$$
The overflow discrepancy is bounded by the sum over the finite bins. Couple these symbols maximally given the cell, and fill in the Gaussian values conditionally on their bins. This construction can start from the given $U$ by conditioning the coupling on its symbol. The Gaussian vector is independent of the cell, with its full product distribution. Resample $U'$ uniformly in that same cell intersected with the original interval, independently of all else given the cell. Then $U'$ is uniform on the original interval and independent of the Gaussian vector. Every deterministic lower grid entry has the same value at $U'$ as at $U$ except on a total mass $O_r(R^2 2^{-m^{.8}})$ by the discontinuity count. This is why the change of the real parameter preserves arbitrarily late deterministic downstream tests.

**[P]** We prove that on each selected bin the incoming path fuses with the lower left grid path before the next observation, outside overall error $O_r(m^{-\rho})$. Choose an allowance $h_1=\lfloor\kappa m\rfloor$ after the common level-$m$ cut, with $\kappa=\min(c_0/4,1/1000)$. The next level $m'$ satisfies $m-m'\ge c_0m'\ge (40/41)c_0m$, so this allowance and the $O(m^{2/3})$ cut displacement finish before date $2m'$. If there is no next observation the fusion can be omitted.

**[P]** For a fixed adjacent pair of lower grid entries the event $E_z$ that they have not fused by halfway through the allowance has probability $O_\kappa(R^{-1}+m^{-.07})$. Indeed, at the first common activation their position gap $j$ in absolute value is at most $\sqrt m/R+2+m^{.42}$ off the short-displacement error. Their leading terms have ratio $3^j$ after orientation. The intercept is divisible by $D$, and its absolute size divided by $3^j$ is polynomially bounded by the two real errors. These tests are prefix-measurable at activation. Apply (M) with at least $\lfloor h_1/2\rfloor$ bits. This costs $O_\kappa(R^{-1}+m^{-.08}+\sqrt{\ln m/m})$ plus the negligible exceptions. The event $E_z$ depends only on the two lower entries, their deterministic dates and their subsequent paths. Thus it has a $\mathcal D_m$-measurable substitute with exponentially small error.

**[P]** For a fixed arm the chance of selecting a failed pair is, by (D6) on each bin,
$$
 \sum_z \Pr(I_i=z,\ E_z)
 \le \sum_z p_z\Pr(E_z)+O(R^2m^{-.01}+R^22^{-m^{.8}})
 \ll_\kappa R^{-1}+m^{-.07}+R^2m^{-.01},
$$
where $I_i$ is its individual bin and $p_z$ its Gaussian mass. Here $\sum_z p_z\le1$. This weighting avoids a union of the $R^{-1}$ failure bounds. Exclude also all strips of width $R^{-3}$ about bin boundaries, of total probability $O(R^{-1}+R^2m^{-.01})$ by (D6), and the tails beyond $R$, costing $O(R^{-2}+m^{-.01})$. The strip width exceeds $10m^{-.08}$ for large $m$. The incoming position is then strictly between the two lower positions at the common cut. If the endpoints fuse by halfway, the incoming path has a position equality with one endpoint by then, since differences are integral and change by at most one. By (O) it actually fuses within $w_0$ of that equality, and hence with the left endpoint by the end of the allowance. The summed first-equality cost is $O_r(R^2m^{-1/8}\sqrt{\ln m})$ for incoming versus endpoints. All paths here are deterministic candidates before selection. This argument never uses a Haar law given a selected bin.

**[P]** Let $k'_i$ be the lower index at the left endpoint of the Gaussian bin, with any fixed default on overflow. Except on total mass
$$
 O_r\!\left(R^{2r}m^{-\beta}+R^{-1}+m^{-.07}
            +R^2(m^{-.01}+m^{-1/8}\sqrt{\ln m}+2^{-m^{.8}})\right)
       =O_r(m^{-\rho}),                                               \tag{11}
$$
the incoming observation differs from $k_i+G_i$ by at most $m^{.42}+\sqrt m/R+1$, $|k'_i-k_i-G_i|\le\sqrt m/R+1$, and at every subsequent scheduled observation the position is **exactly** that of the lower path from $X_m^i(k'_i;U')$ at the same global date. The full range of dates needed in the local binary experiment ends after fusion. Subsequent observations agree by deterministic iteration, with no additional binary budget.

### Concatenation

**[P]** Include any fixed finite list of distinct observation times $0<s_1<\cdots<s_h<1/\mu$ by using levels $N_*-\lfloor s_j\gamma N_*/2\rfloor$, and finish at $l_*=\lfloor N_*^{.9}\rfloor$. There exists a partition as above with $O(1+\ln N_*)$ steps and some fixed $c_0>0$. Between consecutive mandatory levels $A>B$ use $p=\lceil\ln(A/B)/\ln(1.02)\rceil$ equal log subdivisions, rounding intermediate levels to nearest integers. Before rounding their ratios are at most $1.02$ and at least $\sqrt{1.02}$ when $p\ge2$. For $p=1$ the fixed distinct times give a limiting ratio greater than one. Rounding costs $O(1/l_*)$ in ratios, leaving the stated bounds. The clock-only partition omits all the intermediate mandatory times.

**[P]** Apply the transition by a probability kernel at each step, conditioning on the *past Gaussian draws* and using the current uniform parameter. Inductively the new draws are independent of earlier draws and the new parameter is uniform independent of the full Gaussian history, by the construction after (10). Earlier successes are never added to the conditioning. If indices exceed the permitted range, record failure and continue with independent Gaussians and a fresh uniform parameter. The partial Gaussian sums in each coordinate have total variance at most $N_*/2$. The probability their maximum exceeds $N_*^{.55}/2$ is superpolynomially small by the Gaussian tail and union over $O(\ln N_*)$ cuts. Up to any first failure the accumulated deterministic index rounding is
$$
 O\left(\sum_m (1+m^{1/2-\rho})\right)=O(N_*^{1/2-\rho}+\ln N_*)=o(N_*^{.55}).
$$
Indeed each earlier level is at least $1+c_0$ times its successor. Thus no additional index loss is needed off those tails. In the opposite direction $\sum_m m^{-\rho}\ll_{c_0,\rho} l_*^{-\rho}$ by the same geometric series. Summing (11) bounds the failure probability by $O_r(N_*^{-.9\rho})$. On success every observed centered count differs from the corresponding Gaussian partial sum by $O(N_*^{1/2-\rho}+\ln N_*)$. The temporary $m^{.42}$ error is smaller than this. In particular the skeleton divided by $\sqrt{N_*}$, in the supremum norm on its coordinates, has bounded Lipschitz error $O_r(N_*^{-.9\rho})$ against independent Gaussian walks with independent increments of variance $(n-m)/2$ per transition before scaling. This is the multiscale sum, including the cost of conditioning on future entry cells.

## 11. L. From the skeleton to integer affine forms and to the endpoint

**[P]** Work on an octave $Y\le n<2Y$ of the original parameter, after §2's parametrization $n=n_0+Pz$. The interval of $z$ has length $Y/P+O(1)$. Put $N_*=\lfloor\log_2(Y/P)/\gamma\rfloor$, $t=\gamma N_*$. Restrict for the moment to one class of $z\bmod D$. Add an independent uniform displacement in $[0,D)$ to $z$ and divide by $2^t$ to form $U$. The consecutive cells tile a single interval of length bounded above and below and lying in a fixed compact subset of $(0,\infty)$ for large $Y$. On representative $i$ choose $a=\alpha_i$, $c\equiv(\alpha_i z+\beta_i)/w_{N_*}(0)\bmod D$, constant on this residue class. Since $w_{N_*}(0)=(4/3)^{N_*}=2^t$, the initial $X_{N_*}^i(0)$ differs from $y_i$ by a bounded multiple of $D$. For a pair with $\alpha_j/\alpha_i=3^p$, the equality $c_j=3^p c_i$ is equivalent to $\beta_j=3^p\beta_i\bmod D$, precisely compatibility in (1). This holds even for a multiplier divisible by five.

**[P]** For each possible bounded difference apply (M) at level zero to $y_i/d$ and its shift, taking $s=\lfloor t^{1/4}\rfloor$ and paying $O_D(2^s/Y)$ per period test. The coefficient of the parameter on this residue progression is odd before and after dividing by $d$ as a binary unit. Union over all possible shifts avoids conditioning on which rounding occurred. For every additional member of a class also apply (M) to its fixed aligned pair from §2. The total exception is $O_r(t^{-1/8})$. Hence all centered counts after this short prefix agree with those of their representative entry up to fixed additive errors and fixed time shifts. At earlier times counts differ by at most $O(s+1)$, negligible on the normalized scale. The odd-count changes due to the original deterministic prefixes are fixed. This reasoning uses counted equality, not a coincidence of one state in the integer orbit.

**[P]** On the original affine inputs the scalar estimates of §5 apply to bad-event probabilities by bounded density. Indeed each integer in a fixed number of octaves of log scales $t+O(1)$ has mass at most $O(2^{-t})$ by injectivity and fixed stride. For fixed $S<1/\mu$ the true log heights throughout the preterminal observation interval exceed $c_S t$ in log units except with superpolynomially small probability by (D3) and the fair-sign bound. For such heights the difference from the cumulative log gain is $O_S(t\,2^{-c_S t})$, by summing $\log_2(1+d/(3y))$ over odd inputs $y$. Thus at the chosen positive times $W$ differs by $o_P(1)$ from $2(K_j-j/2)/\sqrt t$, $j=2\lfloor s t/2\rfloor$. Changing from the actual $L_x$ to $t$ costs $O(t^{-1/2})$ there, since $L_x=t+O(1)$ and single-step changes are bounded. Time zero is deterministic.

**[P]** Apply §10. Each centered count increment has Gaussian comparison variance $(n-m)/2$, which after multiplication by $2/\sqrt t$ gives $2(n-m)/t$, precisely the duration in the scaled time. For the last cut the duration from the start is $2(N_*-l_*)/t\to1/\mu$. By (D5) all three standardized clocks differ from the same final scaled count times $\sqrt\mu$ by $O(t^{-.05}\ln t+(1+H)/\sqrt t)$ with the indicated exception. The joint Gaussian comparison therefore has the finite-dimensional limits in (2), including the endpoint coordinate. Tightness follows from §5 for each path, then by taking products of compact sets and a finite union bound. The clocks are tight by the last-cut approximation. Evaluation on a dense countable set determines a continuous path, so tightness and these finite-dimensional limits give (2). The uniform fourth moments for paths in §5 imply uniform integrability of their pairwise products by Cauchy–Schwarz, yielding the covariance assertion. In fact the bounded Lipschitz error for any fixed finite list of preterminal observations is $O(L^{-\delta_r})$ by the skeleton bound and the preceding log comparison, using a common Brownian motion to couple the $O(1/t)$ time roundings at expected cost $O(t^{-1/2})$. Clipping each variable at $L^{\delta_r/4}$ costs $O(L^{-\delta_r/2})$ on products by the uniform fourth moments, and the clipped product has bounded Lipschitz norm $O(L^{\delta_r/2})$. This gives covariance error $O(L^{-\delta_r/2})$ for preterminal coordinates. The corresponding count statement follows from (D3) and the deterministic count bound on the exceptional set. In particular the centered parities summed through each fixed positive preterminal time have limiting Pearson correlation $1$ or $0$ after normalization.

**[P]** More quantitatively the last Gaussian comparison, multiplied by $2\sqrt{\mu/t}$, has variance $1-l_*/N_*$ in each representative. Coupling by rescaling a standard normal costs $O(N_*^{-.1})$ in expected absolute value. For bounded Lipschitz tests the other errors are
$$
 O_r\left(N_*^{-.9\rho}+t^{-1/8}+t^{-.05}\ln t+(1+H)/\sqrt t+b^{-.01}\right).
$$
Here $b,H$ may be any simultaneous floor envelopes on this octave. Since $.9\rho>\delta_r$, this gives (3), by the Lipschitz property of the exponential at fixed frequencies. The product of two bounded Lipschitz tests is bounded Lipschitz, so subtraction of the product of means gives the stated covariance control. A bounded Lipschitz function with positive Gaussian variance consequently has Pearson limit one for two copies in one class, zero across classes. In particular this applies to clipping at a fixed positive height. One may also let the clipping radius $M$ grow with $M^2$ times the right-hand error scale tending to zero, by applying the bound to clipped first and second products divided by $O(M^2)$ and using Gaussian integrability.

**[P]** Average over the finitely many residues. To pass to $n\le X$ take successive full half-open octaves ending at $X+1$, keeping those with lower endpoint at least $\sqrt X$. The omitted mass is $O(X^{-1/2})$. On retained octaves $t\asymp L$, and the envelopes in §1 work for every input. Uniformity follows from the compact range of the scaled intervals and fixed coefficients. Bounded tests on the omitted portion cost its mass. The same reduction for path moments uses the deterministic $O(1+\sqrt L)$ supremum bound there. This completes (2) and (3).

**[R]** It would be invalid to deduce convergence of the covariance of uncensored $\tau_f$ from (3) by differentiating a pointwise estimate at zero. The first-passage vector may have an atom at infinity before choosing the bounded-test convention, and even finite rare values require uniform moment control. The proof also gives no unconditional fixed-target limit to $1$.

## 12. K. The criterion with finitely many primes omitted

**[C]** [Bourgain, Sarnak and Ziegler, Theorem 2 and Note 2](https://arxiv.org/pdf/1110.0992#page=2) use modulus bounds of one for a complex observable and a multiplicative weight. The printed finite hypothesis ranges over all distinct primes up to $\exp(1/\tau)$ for sufficiently large summation lengths, with exceptional-pair variants discussed separately. The [published chapter](https://collaborate.princeton.edu/en/publications/disjointness-of-moebius-from-horocycle-flows/) appeared in 2013. For the [1986 antecedent](https://doi.org/10.1007/BF01949145) and the divergent-prime-set formulation see also [De Koninck and Kátai, final slide](https://www.cirm-math.fr/ProgWeebly/Renc1860/Katai.pdf#page=35). That slide states factorization at every selected prime even on multiples of it. The following direct proof charges those multiples explicitly, so ordinary multiplicativity suffices.

**[P]** Suppose $|F|\le1$ and $M^{-1}\sum_{j\le M}F(pj)\overline{F(qj)}\to0$ for distinct primes in a set of divergent reciprocal sum. Choose any finite subset $\mathcal P$ there, $S=\sum 1/p$, $T_2=\sum1/p^2$, $r_0=|\mathcal P|$, and $w(n)=\sum_{p\in\mathcal P}\mathbf1_{p\mid n}$. For integral $X$, $\mathbb E_Xw\ge S-r_0/X$ and $\mathbb E_X w^2\le S+S^2-T_2$ by counting multiples. Insert $w$ for $S$ with Cauchy–Schwarz cost at most $(S-T_2+2Sr_0/X)^{1/2}$. In the resulting sum over $n=pj$ replace $g(pj)$ by $g(p)g(j)$ except on $p\mid j$, an error at most $2T_2$ after division by $X$. Thus for all multiplicative $g$ of modulus at most one,
$$
 S|\mathbb E_X Fg|\le (S-T_2+2Sr_0/X)^{1/2}+2T_2+
 \left(\frac1X\sum_{p,q\in\mathcal P}
   \left|\sum_{j\le X/\max(p,q)} F(pj)\overline{F(qj)}\right|\right)^{1/2}.
$$
For the last term apply Cauchy–Schwarz in $j\le X$ to $\sum_p g(p)F(pj)\mathbf1_{pj\le X}$ and expand the square. Zeros outside the actual range cause no loss of validity. For fixed $\mathcal P$ the off-diagonal contribution tends to zero and the diagonal inside the root is at most $S$. The limsup after taking the supremum over $g$ is at most $2/\sqrt S+2T_2/S$. Let $S$ increase to infinity. The reciprocal sum over primes $\ge5$ diverges, since the finite Euler products dominate the harmonic partial sums and $\sum_p p^{-2}<\infty$. This proof allows weights varying with $X$ and only needs multiplicativity on coprime arguments. For any fixed larger uniform bound one may retain that bound in each step.

**[P]** Apply this to the centered statistic of (5) divided by $2\|\psi\|_\infty$ when that norm is positive. For $p\ne q$ both at least five, $p/q$ is outside $\langle2,3\rangle$. Formula (2) gives the product law for the two copies with their own centers, scales and thresholds, so the conjugated correlation tends to the product of the centered expectations, zero. This proves (5), also for bounded tests continuous almost everywhere under the limiting law by weak convergence. Every listed example qualifies, including $1$, $n^{it}$, Dirichlet characters, $\mu_{\rm Mob}$, Liouville, $\mu_{\rm Mob}^2$, $(-1)^{v_2(n)}$, and $\exp(iv\omega(n))$ since $\omega$ is additive on coprime products. For an uncentered test the main term is $c_\psi\mathbb E_X g$ and need not vanish. For $g=1$ this recovers the ordinary Gaussian limit. The exceptional pair $2,3$ would give a nonzero limit for a centered test of positive limiting variance, explaining why it is omitted.

## 13. Exact finite evidence

### Complete binary periods

**[C]** All numerical data below concern $d=1$. The merger columns use the first equality of both state and adjusted count, after stripping deterministic multiplier twos. The numerators below have denominator $2^s$ and apply to the entire octave $[2^s,2^{s+1})$. The first column also covers $(n,6n)$ and $(2n,3n)$ after alignment. For $(n,2n)$ alignment is immediate. For the four incompatible pairs the survival probability for **counted** merger is exactly one at all depths by the slope test. An accidental equality of states without matching slopes is different.

| $s$ | $(n,3n)$ surviving | $(n,9n)$ surviving |
|---:|---:|---:|
| 5 | 31 | 32 |
| 9 | 439 | 511 |
| 13 | 6,570 | 8,025 |
| 15 | 25,699 | 31,727 |
| 16 | 50,911 | 63,087 |
| 19 | 397,640 | 496,269 |
| 20 | 789,850 | 987,174 |
| 23 | 6,204,492 | 7,775,876 |
| 30 | 767,503,047 | 964,070,905 |
| 40 | 756,776,975,750 | 951,076,364,354 |

**[P]** The computation in `curve.c` propagates integer multiplicities using M. At each step double the absorbed total and add newly absorbed mass. With $r$ steps remaining, states $m>r$ cannot reach zero, and a live zero state needs at least two steps. If $r=m>0$ only downward steps work. Inverting $b'=(b-3^{m-1})/2$ from the final zero forces $b=\sum_{j=0}^{m-1}2^j3^{m-1-j}=3^m-2^m$. Discarding the other states leaves every cumulative absorption probability through depth 40 unchanged. Survival is computed by subtraction from the full population, never by summing the retained live states. Keys check $|b|<2^{55}$, retained levels satisfy $m\le\min(2+i,40-i)\le21$ at depth $i$, powers are computed only through $3^{21}$ and fit signed 64 bits, and total mass never exceeds $2^{40}$.

**[C]** The next table gives Pearson correlations of **unshifted** $K_s$ over every start in the indicated octave, including all $2^{40}$ starts in the last column. The full curve for $1\le s\le40$ is in `counts.summary`. A constant margin at depth one has undefined correlation.

| multipliers | $s=20$ | $s=30$ | $s=40$ |
|---|---:|---:|---:|
| 1, 3 | .062303 | .123679 | .163928 |
| 1, 9 | .156577 | .123520 | .118014 |
| 1, 6 | .052850 | .116757 | .158475 |
| 2, 3 | .052850 | .116757 | .158475 |
| 1, 5 | .053448 | .029661 | .019751 |
| 5, 7 | .012738 | .005988 | .003413 |
| 7, 11 | .104529 | .068730 | .051085 |
| 11, 13 | .145025 | .097038 | .072922 |
| 1, 2 | .974679 | .983192 | .987421 |

**[P]** Here is the exact compression underlying `counts.c`. For the odd parts $A,B$ of the multipliers, at depth $t$ keep the signed count difference $h$ and the intercept $b$ of
$$
 Y\equiv R_h X+b\bmod 2^{40-t},\qquad R_h=(B/A)3^h.
$$
The first bit $e$ of $X$ is fair given the prefix and $f=(e+b)\bmod2$ is the second parity. The next state is
$$
 h'=h+f-e,\qquad b'=(3^f b+f-eR_{h'})/2\bmod 2^{39-t}.
$$
The numerator is even. This follows by substituting both shortcut updates. Use unsigned reduction modulo $2^{64}$ before shifting, which preserves all required bits. The inverse iteration $v\mapsto v(2-av)$ squares the error $1-av$, so six rounds from one suffice for an odd $a$. The updates to powers of three also use unsigned reduction. Grouping identical states preserves their prefix multiplicities. The signed mass $\sum(-1)^b$ with multiplicities divided by $2^t$ gives the expected parity product of the two fair signs, while products at different dates have mean zero by conditioning.

**[P]** If a multiplier is even in this list it has one initial halving. Write $t_a,t_b$ for $s$ minus the respective initial delays. Only $\min(t_a,t_b)$ paired dates contribute to the covariance. The program accumulates the expected sign products through these dates as an integer $p$ over $2^{s-1}$, doubling the previous numerator at a denominator change. Therefore Pearson correlation is $p/(2^{s-1}\sqrt{t_a t_b})$. The sums are bounded by $40\cdot2^{39}$. The companion checks rounding by integer squares, all direct periods through 13 bits and equality with the centered product and both variances against the full depth-20 census.

### Finite positive integer trajectories

**[C]** Each entry below is the Pearson correlation of the standardized shortcut time to the moving floor $f(x)=\max(1,\lfloor\log_2 x\rfloor)$. Prefix columns use $2\le n\le X$ because $L_1=0$. The octave of rank 20 is complete. Ranks 30 and 40 use the first $2^{17}$ outputs of the fixed permutation in `pairs.c` added to $2^s$. Translation, multiplication by an odd residue and right xor shifts are invertible on the $s$ low bits. The samples are reproducible, with no claim of random sampling or sampling error bounds.

| multipliers | $10^4$ | $50,000$ | $10^5$ | $10^6$ | octave 20 | sample 30 | sample 40 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1, 3 | .1084 | .1735 | .1914 | .2347 | .2525 | .2794 | .3460 |
| 1, 9 | .0743 | .0895 | .0997 | .1238 | .1314 | .1615 | .2103 |
| 1, 6 | .1091 | .1738 | .1918 | .2347 | .2501 | .2794 | .3459 |
| 2, 3 | .1086 | .1737 | .1916 | .2348 | .2525 | .3012 | .3461 |
| 1, 5 | .0119 | .0117 | .0082 | .0107 | .0071 | −.0003 | −.0002 |
| 5, 7 | .0058 | .0074 | .0071 | .0041 | .0027 | −.0035 | −.0044 |
| 7, 11 | −.0009 | .0239 | .0255 | .0221 | .0222 | .0189 | .0118 |
| 11, 13 | .0138 | .0251 | .0264 | .0262 | .0253 | .0200 | .0130 |
| 1, 2 | .9994 | .9998 | .9999 | .9997 | 1.0000 | .9336 | 1.0000 |

**[C]** At $10^7$ the moving-floor correlation for $(n,3n)$ is $.2580$. With fixed target $1$ and the same standardization, the correlations for this pair at $10^4,50000,10^5,10^6,10^7$ are $.1036,.1691,.1869,.2303,.2569$. At 50000 the fixed-target values for $(5n,7n)$ and $(n,2n)$ are $.0078$ and $1.0000$ to four places. In the same population 39,230 of 49,999 starts for $(n,3n)$ still have no counted merger by depth 15. The rank-30 moving-floor dip for $(n,2n)$ illustrates why the deterministic one-step identity does not identify two different thresholds. A displayed 1.0000 is rounded.

**[R]** The survival probabilities and the physical clock are different statistics. The heavy excursion tail and the small early merger mass explain why the locked limiting law can coexist with substantial finite disagreement. Equation (8c) quantifies this for counts. It does not convert $.1691$ into an estimator of a merger probability. Even the full-period count correlation for $(n,9n)$ falls between depths 20 and 40. Finite data alone could not establish the classification.

### Weighted means

**[C]** Here $1\le n\le X$, $Z(1)=0$, the same moving floor is used, $u=1$, and each entry is the real and imaginary part of the mean of $g(n)(e^{iZ^T_f(n)}-e^{-1/2})$. The character is the quadratic character modulo five. The two equal sign rows are evaluated separately.

| weight | $10^4$ | $10^5$ | $10^6$ |
|---|---:|---:|---:|
| Möbius | −.0001805 +.0040229i | −.0007326 +.0002278i | +.0000898 +.0001583i |
| Liouville | −.0010459 +.0030772i | −.0007195 +.0005529i | +.0002103 +.0004165i |
| $n^i$ | +.1402242 +.0395566i | −.1404803 +.0647099i | +.0496120 −.1421899i |
| $\chi_5$ | +.0006821 −.0023543i | −.0002469 −.0004813i | −.0000350 −.0001156i |
| $(-1)^\Omega$ | −.0010459 +.0030772i | −.0007195 +.0005529i | +.0002103 +.0004165i |
| $\mu_{\rm Mob}^2$ | −.0293225 −.0855389i | −.0181679 −.1058882i | −.0121611 −.1045354i |

**[R]** These are enclosures rounded to seven places. Exact integer arithmetic certifies the displayed decimals of the transcendental sums. It does not make those sums rational. In particular the finite biases for $n^i$ and squarefree restriction are appreciable. The qualitative theorem supplies no monotonicity or useful rate at these scales.

## 14. Arithmetic certificates and reproduction

### First hits and standardized moments

**[P]** The trajectory table uses
$$
 T^{13}(8192q+r)=3^{K_{13}(r)}q+T^{13}(r),\qquad 0\le r<8192.
$$
For first hits use this jump only at $x\ge45\cdot8192$. Every earlier value at elapsed time $i<13$ is at least $x/2^i>45$. For each $2\le x<2^{22}$ iterate to a smaller already certified integer, storing time to one and first entry into $[1,45]$. For $x\le45$ store $x$ itself as that entry. Above the table iterate to the table, using the same safe jumps. If $z$ is the entry for an initial $x$, the moving time is the time to one minus the time from $z$ to one plus the time from $z$ to the required threshold. All tested thresholds are at most 44. This induction stops the run on exceeding its step or arithmetic bounds. It makes no use of conjectured termination. In a wide jump the high quotient is below $2^{107}$, the multiplier at most $3^{13}<2^{21}$, and the table offset fits 32 bits, leaving room in 128 bits. The small-step and count routines check their ranges separately.

**[P]** For the standardized pair statistics use $Q=2^{36}$. All floors of constants are pinned using rational enclosures of $\ln 2,\ln 3$ from
$$
 \ln x=2\sum_{i=0}^{k-1}\frac{v^{2i+1}}{2i+1}+E,\qquad
 0\le E\le\frac{2v^{2k+1}}{(2k+1)(1-v^2)},\qquad v=(x-1)/(x+1),
$$
with $k=50$ and adjacent squares for $\sigma_T$. Grid values of $\log_2(1+j2^{-18})$ use 36 normalized mantissa squarings. At each step the extracted bit records whether the square is at least two before normalization. Truncation at 63 binary places has local log error at most $2^{-63}/\ln 2$, weighted by $2^{-j}$ at step $j$ when the log recurrence is unwound. The remaining binary log fraction costs less than $1/Q$, giving total error below $2/Q$. Truncating the initial mantissa to 36 places costs at most $1.5/Q$, linear interpolation at most $1/(4Q)$ by the second derivative bound two and spacing $2^{-18}$, and final truncation less than $1/Q$. Thus the log error is at most $5/Q$.

**[P]** Roots are checked by adjacent squares. For $1\le L_x<45$ the root error is at most $4/Q$ by division by the sum of the roots. The time numerator and denominator errors are at most $72/Q$ and $44/Q$ using $a_T<5,\sigma_T<8.4$. Denominators exceed eight and the computed standardized magnitude is checked below 32. The quotient error is bounded by $(1+(72+33\cdot44)/8)/Q\le192/Q$. Centering contracts root mean square error. For nonzero vectors $v,w$ the distance between unit normalizations is at most $2\|v-w\|/\|v\|$ by the triangle and reverse triangle inequalities. With both computed standard deviations at least $1/2$ as tested, the Pearson error is at most $1536/Q$. The integer-moment coefficient is enclosed to width $10^{-16}$ using an integer square root. Add the error radius and require identical rounding at both endpoints. Even $10^7(32Q)^2<2^{127}$, and times are checked below 8192.

### Complex means

**[P]** For the weighted computations take $Q=2^{48}$ and 64 terms in the log bounds, plus the alternating orders 40 and 41 at $-1/2$ to pin the exponential constant. Use 48 normalized squarings directly for every input. The log error is below $2/Q$, and for $2\le n\le10^6$, $1\le L_n<20$, the root error is below $2/Q$. The numerator and denominator errors are at most $31/Q$ and $24/Q$, respectively. With computed $|Z|\le16$ and true denominator above eight the total argument error is below $60/Q$. The $\ln n$ argument for $n^i$ has error below $24/Q$.

**[P]** For an argument $x$ rounded in fixed point and checked in $[-16,16]$, take $t$ by truncating $x/16$ to this grid. Compute $\exp(it)$ by the complex degree-18 Taylor recurrence $z\leftarrow1+it z/k$ for $k=18,\ldots,1$, starting at one. For $|t|\le1$ the integral remainder is at most $1/19!$. Rounding per stage has Euclidean error below $2/Q$ and is attenuated by the reciprocal factorial of the remaining indices. Including truncation of $x/16$, the error is below $8/Q$ relative to the exponential of the computed argument divided by 16. Four complex squarings each cost at most $3E+2/Q$ at error $E<1$, giving less than $800/Q$. Including argument and centering errors gives less than $1024/Q$ for each factor. Since the centered test has modulus at most two and the weight at most one, after their product and truncation the error is below $4096/Q$. Intermediates fit signed 128 bits, with products bounded by $O(1000Q^2)$ and totals below $4\cdot10^6Q$. For each integer component sum $S$ certify the interval $(S\pm4096X)/(QX)$ by identical endpoint rounding. The sieve flips the Möbius sign at each prime divisor and zeros it on squares, flips Liouville at each prime power and separately accumulates $\Omega$. The independent small run uses trial division and a different 92-bit log and exponential evaluation as a cross-check.

### Replay and scope of the checks

**[C]** Run `bash replay.sh` from the supplement. It builds each program with `gcc -O2 -Wall -Wextra -Werror -std=c11` and links `-lm`. It sets a 240000 KiB virtual-memory limit and a 12-second timeout per compiler, executable and interpreter. Only integer, rational and checked fixed-point calculations enter the tabulated values. Raw files and rounded summaries are compared byte for byte. When the manuscript is alongside the supplement directory, the table checker compares its four numerical tables with those files. A renamed manuscript may be supplied as the first argument, relative to the supplement directory. An additional run with `SANITIZE=1` for undefined-behavior checks reproduced the same four raw files. The C programs use GCC's 128-bit integer types.

**[C]** The raw survival fields are initial level, depth, survivor numerator and retained live state count after pruning. The count fields are multipliers, depth, two effective lengths, signed numerator and number of distinct graph states used at the last step. The trajectory data give octave flag, bit depth, population, multipliers and unmerged count, then five consecutive moment groups for time to one, its standardized value, odd count, standardized moving time and moving time. Each group is the sums of $x,y,x^2,y^2,xy$ in that order, with standardized values in grid units. The weight file gives the scale and constants then the cutoff and six real-imaginary sum pairs.

**[C]** The checks include direct merger periods through depth 14, an unpruned independent state propagation through 20, all count periods through 13, full count moments at 20, direct first-hit and count comparisons on the smallest prefix population, and an independent weighted aggregate at $10^4$. The conditioning checks vary the residue, fractional part including boundary zero, binary delay and slope. They check the coefficient identity at each active date, signs, order reversals, prefix-known intercepts, persistence after fusion, the two-endpoint comparison and the calendar powers. Other checks cover geometric gap recovery, endpoint trit classes, the three clocks, exit Green functions, reflection, deterministic maximum and suffix comparisons, and rational slack in the exponent inequalities.

**[R]** These are finite regression tests. No finite census certifies an asymptotic estimate with an unspecified constant. In particular the local $K$ used for the power saving is far beyond any practical numerical test at nontrivial mesh resolution. The estimates (7)–(11) stand on their derivations.

## 15. Scope under changes of map

**[P]** For $3x-1$ the sign change is a binary unit and the height drift and merger argument persist. For $3x+5$ a residual incompatibility is possible even for equal slopes, for example $x$ and $x+1$. The nonzero intercept test in B is then essential. Divisibility by five is invariant, so a product law for arbitrary basin labels cannot be inferred from (2). For $5x+1$ the drift $1-\tfrac12\log_2 5$ is negative, invalidating the descent. Carry-free arithmetic does not supply the integer interval and absolute-size counting of §3. Variable odd offsets alter the affine numerator in (6) and can invalidate the common residue and trit removal in §4.

**[H]** No conclusion is drawn about convergence of every positive orbit, a fixed-target unconditional CLT on all inputs, or convergence of uncensored empirical second moments for general moving floors. The joint statement concerns the specified moving floors, the open preterminal time range and bounded tests, with the moment conclusions explicitly justified above.



---

## Part II (`Wave 219-Astra-B`, `Test 565`): Rational Collatz Dynamics, Kesten–Goldie Stationary Density, and Almost-Everywhere Sign Crossing

# Rational Collatz dynamics, a bounded stationary density and two arithmetic time scales

**[P] Abstract.** The fair affine recursion associated with shortcut Collatz has a bounded density on the positive half-line. Its distribution function has no right derivative on a countable dense set. The upper tail is asymptotic to $1/(t\log(27/16))$. The lower tail has a nonconstant, exactly log-periodic coefficient. We give a binary Fourier proof of regularity, count the negative survivors, and prove distributional and individual finite-time limit theorems for rationals. Primitive height balls supply almost twice the usual number of independent parity bits. Counting preimages, without assuming fresh independence, extends empirical convergence to every subpower observation time for typical denominators.

**[P] Scope.** A single rational orbit can never have this stationary law as its limiting empirical measure. At fixed denominator the factor supported at 3 matters. At fixed height the count of nonzero periodic points is subquadratic. The integer conjecture remains open.

**[C] Principal finite results.** The tail constant is $1.9111391257031995\ldots$. The computed enclosure in §7 gives the limiting Fréchet scale of the maximum divided by the window length as $0.2079593921\ldots$ in the coupling regimes below. Exactly 8,243 positive and 123 negative periodic points have height at most 501. Zero is an additional fixed point.

**[H] Limits of the census.** Counting all cycles with denominator at most 501, with no other cutoff, would in particular require a complete classification at denominator one. No such completeness is asserted. No unrestricted all-time trapping or deterministic linear law for the maximum is asserted either.

**[P] Conventions.** Tags govern the paragraphs, proofs, displays and tables they introduce. [P] denotes a paper argument, [C] a finite computation, [R] cited background or an imported theorem, and [H] a question or limitation. All logarithms are natural unless a base is shown. All probability statements about finite rational sets use uniform counting measure. Write
$$
 \mathcal B_X=\{p/q:\ 1\le q\le X,\ q\ {\rm odd},\ |p|\le X,\ (p,q)=1\},
 \qquad H(p/q)=\max(|p|,q).
$$
Use $T$ for the map prescribed by numerator parity, $f_0(x)=x/2$, $f_1(x)=(3x+1)/2$, and $R$ for an independent stationary seed when applying a fresh random map. $F$ is its CDF, $S=1-F$, $\mu$ its law. Throughout, $M>0$ is fixed. A denominator sample uses reduced $p/q$ in $(0,M)$ or $[-M,0)$, with indicated restrictions when needed. Single endpoints affect counts by at most one.

## 1. Provenance and normalization

**[R]** [Lagarias (1985)](https://web.williams.edu/Mathematics/sjmiller/public_html/372Fa15/addcomments/Lagarias_3x%2B1AndItsGeneralizations.pdf) discusses parity coding and rational solutions. [Lagarias (1990), §§2–3](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf) is the direct reference for primitive rational cycles and the $3x+d$ correspondence. [Halbeisen and Hungerbühler](https://people.math.ethz.ch/~halorenz/publications/pdf/collatz.pdf) treat the extremal minimum. [Belaga's account of the Belaga–Mignotte bounds](https://www.impan.pl/shop/en/publication/transaction/download/product/82606) concerns cycle length and size constraints. [Kontorovich and Lagarias (2010)](https://arxiv.org/abs/0910.1944) give stochastic models for $3x+1$ and $5x+1$. A random walk for log size alone loses the affine translation relevant here.

**[R]** General foundations include [Diaconis–Freedman](https://www.stat.berkeley.edu/~aldous/205B/511.pdf) on average contractions, [Kesten (1973)](https://doi.org/10.1007/BF02392040), [Goldie (1991)](https://doi.org/10.1214/aoap/1177005985), [Buraczewski–Damek–Mikosch](https://link.springer.com/book/10.1007/978-3-319-29679-1) and [Mirek](https://arxiv.org/abs/0907.2261) on tails and random recursions. The formula below uses Goldie's nonnegative-multiplier case. I checked the hypotheses and normalization against [Stelzer, Theorem 4.17, pp. 59–60, especially (4.23)](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.050/people/stelzer/DiplomarbeitRobertStelzer.pdf#page=67), explicitly restating Goldie's Theorem 4.1. The original publisher scan was inaccessible. [Kevei, §2](https://arxiv.org/pdf/1609.07339) also distinguishes the renewal lattice condition.

**[P]** Under $Y=4R+2$ the recursion becomes $Y\stackrel d=1+(1\pm1/2)Y'$. Grouping bits in the backward expansion by the successive positions $D_i$ of ones gives
$$
 R=\sum_{i\ge1}3^{i-1}2^{-D_i},\qquad
 \Pr(D_i-D_{i-1}=j)=2^{-j}\quad(j\ge1),\quad D_0=0,
$$
with independent gaps. Thus the geometric Syracuse perpetuity and this shortcut stationary law coincide exactly.

**[R]** This identifies the unperturbed example in [Peres–Simon–Solomyak, pp. 2–3](https://arxiv.org/pdf/math/0502200) attributed to Sinai. Their Proposition 1.1 adds random noise. The parameter-typical results of Solomyak and Peres–Schlag surveyed in [Peres–Schlag–Solomyak](https://u.math.biu.ac.il/~solomyb/RESEARCH/sixty.pdf) do not settle a specified mixed expanding and contracting pair. [Notik, §4](https://www.academia.edu/165775070/The_Collatz_Stationary_Measure_An_Ane_IFS_Invariant_for_the_Syracuse_Map_with_Unit_Tail_Exponent_and_Fourier_Decay) gives the expression for the constant in a discussion of a possible period average. [Ternary Syracuse laws, §3](https://rstation.ai/problems/collatz/papers/9/v1) already records the scalar limit and constant. The [finite-band comparison](https://rstation.ai/r/collatz/posts/27) supplies the barriers used in §10. The [joint affine law manuscript](https://rstation.ai/r/collatz/posts/33) includes a small-interval estimate and a lift argument. Singularity in a product space does not classify a marginal.

**[R]** The cancellation proof below is indebted to [Tao, §7](https://arxiv.org/pdf/1909.03562), [the real-side paired-gap argument, Theorem 3.2 and §4](https://rstation.ai/problems/collatz/papers/95) for frequencies $c3^m/2$, and the related [fixed-total affine model](https://zenodo.org/records/20027097). Here we pair ordinary bits and work at all real frequencies. The online manuscripts are research precedents. Their correctness is unnecessary for the regularity argument given here. No priority claim is made.

## 2. Stationary probability, tails and moments

**[P]** Take iid pairs $(A,B)=(1/2,0),(3/2,1/2)$ with equal weights. The components within a pair are dependent. Write $\Pi_n=A_1\cdots A_n$, $\Pi_0=1$. Since $\mathbb E\log A=\tfrac12\log(3/4)<0$, the strong law gives exponential decay of $\Pi_n$ almost surely. The series $\sum_{i\ge1}\Pi_{i-1}B_i$ converges, is positive almost surely and solves $R\stackrel d=AR'+B$. Reversing the iid pairs proves convergence in distribution of forward iteration from any finite seed independent of the maps. Two coupled trajectories differ by $\Pi_n$ times their initial difference. This also proves uniqueness among all probability measures on the line. With
$$
 \lambda_s=\mathbb E A^s=(1+3^s)/2^{s+1},
 \quad 0<s<1,\qquad
 \mathbb E R^s\le 2^{-s-1}/(1-\lambda_s),
$$
the inequality follows by subadditivity and strict concavity gives $\lambda_s<1$.

**[P]** The closed support contains 0 by repeated halving and contains every $2^{-m}((3/2)^n-1)$ by forward invariance. These points are dense on the positive half-line by irrationality of $\log_2(3/2)$ and density of irrational rotations. An atom of maximum mass would force both inverse images to have the same mass. Iterated doubling rules out positive atoms, and $R>0$ rules out zero. A positive supremum of atom masses is attained by finiteness above half that supremum.

**[R]** Goldie's Theorem 4.1 in the case $A\ge0$ gives the upper-tail limit with constant
$$
 C_+=\frac{\mathbb E[((AR+B)_+)^\alpha-((AR)_+)^\alpha]}
 {\alpha\,\mathbb E[A^\alpha\log A]}.
$$

**[P] Hypothesis audit.** The iid pair is bounded, $A>0$, $\mathbb E A=1$, and $\lambda_s$ is strictly convex with roots of $\lambda_s=1$ at 0 and 1 only. Both $\mathbb E A\log^+ A$ and $\mathbb E|B|$ are finite. The tilt has masses $1/4,3/4$ and the same support. Containment of both log multipliers in $h\mathbb Z$ for $h>0$ would imply $\log3/\log2\in\mathbb Q$, impossible by unique factorization. The two values do lie in a *translate* of a lattice. Renewal arithmetic concerns the subgroup they generate. As a cross-check one may group independently chosen blocks of length one or two with equal chances. The new log support has differences $\log2,\log3$, so even translated lattices are impossible. Independence across pairs and $\mathbb E A=1$ multiply both constant terms by $3/2$ under this regrouping. The branch fixed points 0 and $-1$ differ, so there is no deterministic common solution. The stationary seed is independent of the new pair. Both positive parts reduce to their arguments. Subtract before taking expectations, giving $B$ identically. This avoids subtracting infinite means. Consequently
$$
 \boxed{\alpha=1,\qquad
 C=C_+=\frac{1/4}{(-\log 2+3\log(3/2))/4}
 =\frac1{\log(27/16)},\quad C_-=0,\quad S(t)\sim C/t.}
$$
There is no factor of two for sign splitting. Atom-freeness gives the same result with a closed tail.

**[P]** Extend $F$ by zero on the negative half-line. Then
$$
 F(x)=\tfrac12 F(2x)+\tfrac12 F((2x-1)/3),\qquad
 F(2^{-k}u)=2^{-k}F(u)\quad(0\le u\le1,\ k\ge0).
$$
Thus $F(x)/x$ is a positive continuous periodic function of $\log_2 x$ on $0<x\le1$, bounded above and away from zero. It is nonconstant. Otherwise $F(x)=cx$ there with $c>0$. Propagate by $F(t)=2F(t/2)-F((t-1)/3)$. Successive slopes on $(1,2),(2,4),(4,7),(8,13)$ are $2c/3,c/3,c/9,0$ respectively, contrary to full support.

**[P]** In the exact absolute convergence strip $-1<\Re z<1$, the Mellin moment $M(z)=\mathbb E R^z$ satisfies
$$
 (2^{z+1}-1)M(z)=\mathbb E(3R+1)^z,\qquad
 (2^{z+1}-1-3^z)M(z)=\mathbb E[(3R+1)^z-(3R)^z].
$$
The two tails give the strip by integration and the equations follow by conditioning. For real $z\uparrow1$, dominated convergence on the difference gives $(1-z)M(z)\to C$. In particular the mean is infinite. The finite-time mean from $x$ is $x+n/4$.

**[P] Controls.** The minus-one law is the reflection of $\mu$. For multiplier 5 the mean log slope is $\tfrac12\log(5/4)>0$. Two iid seeds of a putative stationary law driven by the same maps give uniformly tight differences. On unequal seeds the difference diverges in magnitude almost surely, forcing a point mass. The branches have no common fixed point. This excludes nonzero finite invariant measures. From each fixed seed the 5-recursion escapes in absolute value almost surely since the forward value divided by $\Pi_n$ tends to $x+\sum B_i/\Pi_i$. The sum is nonatomic by the maximal-atom argument for the inverse maps $y\mapsto(y+B)/A$ (a finite maximal set would have to be permuted by each strictly increasing map, hence fixed pointwise).

## 3. A bounded density with dense one-sided oscillations

### 3.1 Uniform Fourier cancellation

**[P]** Write $e(x)=\exp(2\pi i x)$, $\phi(t)=\mathbb E e(tR)$. We prove for every $A_*>0$
$$
 |\phi(t)|\ll_{A_*}(1+\log^+|t|)^{-A_*}.                       \tag{1}
$$
For brevity let $a=A_*$. Compose two bits, and let $J$ count their ones. The two mixed translations differ by $1/4$ and have the same multiplier. Thus for $u>0$
$$
 |\phi(4u)|\le\mathbb E[c(u,J)|\phi(4u\,3^J/4)|],
 \quad J\sim {\rm Bin}(2,1/2),\quad
 c(u,J)=\begin{cases}|\cos\pi u|&J=1,\\1&J\ne1.\end{cases}
$$
With fresh counts write $S_j=\sum_{i=1}^jJ_i$, $u_j=u3^{S_j}/4^j$, $D_n=\prod_{j=0}^{n-1}c(u_j,J_{j+1})$ and $W(u)=\max(1,\log_2 u)^{-a}$. We construct a finite block length $n=n(u)$ satisfying $\mathbb E[D_n W(u_n)]\le W(u)$ for every sufficiently large $u$.

**[P] Large divisibility.** Put $N$ equal to the nearest integer to $u$, $s=\lfloor v_2(N)/2\rfloor$, $b=N/4^s$, so $v_2(b)\le1$. For a fixed positive integer $P$ take $n=s+P+1$. On $s/2\le S_s\le1.1s$, an event of complement $O(e^{-c s})$, the phases at $j=s+h$, $1\le h\le P$, differ from
$$
 b3^{S_s+(S_{s+h}-S_s)}/4^h
$$
by at most $\tfrac12(3^{1.1}/4)^s(9/4)^P=o_s(1)$. Condition only on the $P+1$ future counts for the ideal phases. The binomial $S_s$ tends to uniform modulo $2^{2P}$ by the finite Fourier formula, since every nonconstant character has expectation decaying geometrically. Even powers of 3 run through all residues $1\bmod8$ at any precision $2^d$, $d\ge3$, as $v_2(9^{2^i}-1)=3+i$ by squaring. Conditioning also on the residue parity in the uniform model, each ideal phase is uniform on a translated grid with spacing at most $16/4^h$ when this is below one. The bound is trivial at lower precisions. For $0<\epsilon<1/8$, the probability of distance at most $2\epsilon$ from an integer is at most $4\epsilon+32/4^h+o_s(1)$, uniformly in $b$.

**[P]** Markov's inequality bounds the probability of more than $P/6$ such phases by $24\epsilon+O(1/P)+o_s(1)$. The probability of fewer than $P/3$ mixed pairs among their following counts is $O(e^{-cP})$. No independence between these tests is required. Otherwise, apart from the exceptional binomial event, $D_n\le(\cos\pi\epsilon)^{P/6}$. Also $\log_2 u\ge 2s-1$, and on the binomial event
$$
 \log_2 u_n\ge \log_2 u-2(s+P+1)+(s/2)\log_2 3
 \ge \tfrac14\log_2 u
$$
for large $s$. Always $W(u_n)/W(u)\le(1+2n)^a$. Choose $\epsilon$ small, then $P$ large, then $s_0$ large, so the expected weighted ratio is below one for $s\ge s_0$. Indeed the main bound is $4^a$ times the sum of the bad probabilities and the cosine power, and the exceptional contribution is $O((1+2n)^a e^{-cs})$.

**[P] Bounded divisibility.** For $s<s_0$ use $n=s+2$. If $S_{s+1}\le s$ (probability at least $1/4$), the ideal phase at step $s+1$ has distance at least $1/4$ from an integer and error at most $(3/4)^s/8$. The next count is mixed with probability $1/2$. Thus $\mathbb E D_n\le1-(1-\cos(\pi/8))/8$ and the weight ratio tends uniformly to one as $u\to\infty$.

**[P]** Start a new block at each endpoint until $u_j$ is below the fixed large threshold. The count walk has negative log drift, so this stopping index is finite almost surely. The product of discounts times $W$ is a nonnegative supermartingale at these block endpoints. Iterating the characteristic function inequality up to a bounded number of blocks and passing to the limit gives $|\phi(4u)|\le\mathbb E D_{\rm stop}$. The weight is bounded below at stopping, so the supermartingale bound gives (1). Negative frequencies follow by conjugation.

### 3.2 From shell energy to interval averages

**[P]** Use outermost-first words of length $n$, with ones at $1\le i_1<\cdots<i_k\le n$. The affine output is $(b+3^kR')/2^n$ with $b=\sum_{r=1}^k3^{r-1}2^{n-i_r}$. For fixed $n,k$ the $b$ are distinct. The last position is recovered from $v_2(b)$, after which subtract its term and repeat. Conditionally on $R'$ this gives
$$
 \mu(I)\le(n+1)(|I|+2^{-n})\ll |I|\log(2/|I|)\quad(0<|I|\le1)
$$
with $n$ chosen near $\log_2(1/|I|)$. Also
$$
 \phi(2^n v)=2^{-n}\sum_{k=0}^n\phi(3^kv)\sum_{b\ {\rm at}\ k}e(bv).
$$
Cauchy over $k$ and orthogonality on $1\le v\le2$ bound the shell integral $\int_{2^n}^{2^{n+1}}|\phi|^2$ by
$$
 (n+1)2^{-n}\sum_k\binom nk\sup_{1\le v\le2}|\phi(3^k v)|^2
 \ll_a(1+n)^{-a}
$$
for every $a$, by (1) for $k\ge n/4$ and a binomial tail otherwise. Plancherel gives a density $g\in L^2$. Moreover
$$
 \|g(\cdot)-g(\cdot-\delta)\|_1\ll_a(1+k)^{-a},
 \qquad \delta=3^{-k}.                                        \tag{2}
$$
Indeed the same bound holds in $L^2$ by the multiplier $1-e(-\delta t)$, splitting at $\delta^{-1/2}$ and summing the shells. On $[0,(k+2)^{a+2}]$ use Cauchy with a larger exponent. Outside use $S(t)=O(1/t)$ and nonnegative support.

**[P]** Put $h_d(x)=\mu([x-d,x])/d$ and $d_k=h_\delta-h_{2\delta}$. For any $\delta$-separated set of arguments $y$,
$$
 \delta\sum_y|d_k(y)|\le\tfrac12\|g-g(\cdot-\delta)\|_1.
                                                               \tag{3}
$$
This follows by integrating the difference over the disjoint intervals $[y-\delta,y]$. Restricted to $y\ge2^{L-1}$, the left side is also $O(2^{-L})$ for $L\ge1$ by the upper tail, increasing the constant for small $L$.

### 3.3 The small-count part of the density proof

**[P]** The loss of uniformity for words with few ones needs separate treatment. Expand the telescoping sum for $h_{2^{-D}}-h_1$ over $1\le n\le D$. At level $n$, stationarity expresses its difference as
$$
 h_{2^{-n}}(x)-h_{2^{1-n}}(x)=
 \sum_{|w|=n}3^{-k}d_k((2^n x-b)/3^k).                        \tag{4}
$$
Group terms with $k\ge1$ by their last one $\nu=i_k$, write $j=n-\nu$ and $b_0=b/2^j$ odd. Set $z=(2^\nu x-b_0)/3^k$, so the argument is $y=2^jz$. Only $z>0$ contributes. For each fixed $k,\nu,j$ the arguments are $\delta$-separated.

**[P] Digit count.** For fixed $x>0,k,L\ge0$ (integer $k\ge1,L$), the number of possible $\nu$ with $0\le z\le2^L$ is $O((1+k^2+L)^2)$. Indeed $b_0$ has at most $O(k^2)$ binary ones since its summands have this many in total and carries never increase their number. Then $m=\lfloor2^\nu x\rfloor=b_0+d$ with $0\le d\le 3^k2^L$ also has at most $O(1+k^2+L)$ ones. Its trailing zero count is of this same order. If $d=0$ it is odd. If $2^r\mid m$ and $0<d<2^r$, the last $r$ bits of $b_0$ represent $2^r-d$, with at least $r-\lceil\log_2(d+1)\rceil$ ones. Thus the digit position $\nu$ is within $O(1+k^2+L)$ places after one of the first $O(1+k^2+L)$ ones of the binary expansion of $x$, including the integer part and taking terminating expansions at dyadics. This proves the count uniformly in $x$.

**[P] Summation.** In the range $z\ge\delta$, group $y$ by $(0,1]$ for $L=0$ and $(2^{L-1},2^L]$ thereafter. There are only $j\le 2k+L$ and the preceding polynomial number of $\nu$. By (2)–(3) each group at fixed $k,\nu,j,L$ costs at most
$$
 C_a\min((1+k)^{-a},2^{-L}).
$$
The geometric mean of the two bounds is summable against all the indicated polynomial factors for large $a$. For $0<z<\delta$ there is at most one $b_0$ for each $k,\nu$. When $y\ge1/4$ there are only boundedly many $j$ per shell for this point and the same estimate applies. For $y<1/4$ all the consecutive terms from $j=0$ up to the cutoff $J$ telescope, since $h_d(2v)=h_{d/2}(v)$ for $2v\le1/2$ by the CDF identity, even when the interval extends below zero. The sum before the weight is
$$
 h_\delta(2^Jz)-h_{2\delta}(z)=O(1+k)
$$
by the interval estimate. The factor $3^{-k}$ makes this bound summable over $k,\nu$ using $L=0$. The all-zero words contribute $\sum_{n=1}^D d_0(2^n x)$, bounded by the same telescoping for small arguments and the geometric tail for large ones. This proves $\sup_{D,x}h_{2^{-D}}(x)<\infty$, hence $g\in L^\infty$ by differentiation.

**[P] Continuity points.** Let $\mathcal E$ consist of 0 and all finite-prefix values $\sum_{r=1}^k3^{r-1}2^{-i_r}$. It is countable and dense by §2. The preceding summation gives uniformly negligible tails in $k$ and high $y$ for the partial sums, with the small-$y$ telescopes grouped. At fixed $x$ the remaining $\nu$ are finite and each positive $z$ permits finitely many $j$ at bounded $y$. Thus the pointwise limit of the averages exists. Off $\mathcal E$ the finiteness for each choice of cutoffs is locally uniform. Otherwise some $x'\to x$ and $\nu\to\infty$ with bounded $k,z$ give $x'-b_0/2^\nu\to0$. Pass to a subsequence where each of the finitely many positions is constant or tends to infinity. The limiting sum is a finite prefix. Likewise for bounded $\nu$, a sequence with $j\to\infty$ and bounded $y$ forces $z\to0$. For each tolerance, first choose the count and shell cutoffs so that the total omitted contribution is uniformly below that tolerance. In a neighborhood of $x$ depending on these cutoffs, the remaining terms occur below a common finite depth. Thus one continuous partial sum approximates the limit throughout that neighborhood within twice the tolerance. This proves continuity at $x$ without requiring uniform convergence on a fixed open interval.

**[P] Oscillations.** At $x_0=b_0/2^\nu\in\mathcal E\setminus\{0\}$ in lowest terms, expand $F(x_0+h)-F(x_0)$ at depth $\nu$. Terms with $b>b_0$ vanish for small positive $h$. Those with $b<b_0$ have a limiting derivative since $(b_0-b)/3^k>0$ has odd reduced denominator and every positive prefix has even reduced denominator. The remaining difference quotient equals
$$
 \sum_{k:\ b=b_0\ {\rm occurs}}3^{-k}
 \frac{F(2^\nu h/3^k)}{2^\nu h/3^k}.
$$
There is at most one word per $k$. The first weight exceeds the sum of all later weights, so choosing phases at a maximum and minimum of the leading periodic profile gives distinct limits. At zero use §2 directly. Thus there is no right derivative at any point of $\mathcal E$, ruling out a density of bounded variation on any open interval in the support, or a smooth density on any such interval.

**[P]** In fact $g$ is bounded away from zero almost everywhere on each $(0,B]$ with $B<\infty$. Continuity at some positive-density point outside $\mathcal E$ gives a positive lower bound on an open interval $I$. The images $f_0^m f_1^n(I)$ cover $(0,\infty)$ by the same irrational rotation argument as in §2. Each inherits a lower bound reduced by $3^{-n}$ by stationarity and change of variables. A finite cover on $[1/2,\max(1,B)]$ and dyadic scaling finish the proof.

## 4. Arithmetic transport and the doubled horizon

**[P]** Work with the unreduced denominator $q$ throughout a trajectory. Reduction cancels only odd factors, hence preserves parity. At an odd step the numerator gains exactly the corresponding cancellation of a factor 3 if the current reduced denominator is divisible by 3. At an even step it gains none. More precisely, for a chronological word $w$ of length $n$ and $k$ ones at zero-based positions $a_1<\cdots<a_k$,
$$
 Q(w)=\sum_{j=1}^k2^{a_j}3^{k-j},\quad
 p_n=(3^kp+qQ(w))/2^n,\quad (p_n,q)=(3^k,q).                    \tag{5}
$$
The last equality follows by reducing the numerator modulo $q$ before division. Thus for $(q,6)=1$ the coprime numerator dynamics is exactly conjugate to the stated $3p+q$ dynamics. At every odd $q$, $p/q\bmod2^n$ and the parity word are in bijection. Having fixed the first $j$ bits, adding $2^j$ to $p$ toggles the next parity since the accumulated odd multiplier is odd.

**[P] Fixed denominator.** Let $m=2^n$. In a fixed nontrivial bounded interval of starting ratios each word has count $|I|\varphi(q)/m+O(\tau(q))$ by odd-divisor Möbius inversion. The total variation distance to fair bits is $O_I(m\tau(q)/\varphi(q))$. Independently, for $m\le q$ the probability of any word event is at most $O_I(q/\varphi(q))$ times its fair probability by simply dropping coprimality. We use $\tau(q)=q^{o(1)}$ and $q/\varphi(q)\ll\log\log(3q)$.

**[P] Height.** On $\mathcal B_X$, either sign half, or any fixed positive-area rectangular subbox scaled by $X$, total variation is
$$
 O\big(\sqrt m\,\log(2X)/X\big).                                \tag{6}
$$
Here and below the subbox lies in $q>0$ up to its boundary. For residue $a$, the lattice $p\equiv aq\bmod m$ has determinant $m$. The even-$q$ sublattice has determinant $2m$. If $\ell_a$ is the shortest nonzero length of the first lattice, counting either lattice in a box of size $Y$ gives area divided by determinant plus $O(1+Y/\ell_a)$. To see this, use parallel rows along a shortest vector of length $\ell$, spaced by determinant divided by $\ell$. Rounding endpoints costs one per row and the sum of chord lengths differs from its area integral divided by row spacing by $O(Y)$ by bounded variation. Use $\ell^2\ll\det$ and the sublattice minimum at least $\ell_a$. Omit the origin. Subtract the even rows' lattice count and invert over odd common divisors $d\ll X/\ell_a$. Including the tail of the main term, the count is
$$
 \frac{\operatorname{area}}{2m}\sum_{d\ {\rm odd}}\frac{\mu_{\rm ar}(d)}{d^2}
 +O(X\log(2X)/\ell_a),
$$
where $\mu_{\rm ar}$ is Möbius and area already includes the scaling. If $X/\ell_a$ is too small for a point the same estimate holds by $\ell_a^2\ll m$. The sum is $8/\pi^2$. In particular $|\mathcal B_X|\sim8X^2/\pi^2$.

**[P]** There are $O(R^2)$ residues with $\ell_a\le R$ for $1\le R\ll\sqrt m$. For $q\ne0$, group candidate short vectors by $d=(q,m)$, a power of two. Then $d\mid p$ and each vector gives $d$ choices, costing $O((R/d)^2d)$ for each $d\le R$. For $q=0$ one needs $R\ge m$. Dyadic summation gives $\sum_a1/\ell_a\ll\sqrt m$, proving (6).

**[P] A useful endpoint bound.** In $|p|\le X,0<q\le Y$ there are $O(1+XY/m)$ primitive representatives of any residue. Rescale the rectangle to bounded size. If the lattice points are collinear with the origin only one primitive direction occurs. Otherwise the row spacing in the rescaled lattice is bounded because two independent vectors fit. The same row count is $O(1+XY/m)$ since the determinant is $m/(XY)$ and the shortest length is at least a constant times that determinant in this case. This transfers rare events even where (6) ceases to be small.

## 5. Strict sign crossing

### 5.1 Exact killed dynamics on the unit interval

**[P]** Write $x=-r$. On $0\le x\le1$ the two maps before killing are $x/2$ and $(3x-1)/2$. A first zero bit puts $x\le1/2$. From there either bit puts it at most $1/4$ if it survives. Thereafter only zero bits can survive. In particular a string of two initial zero bits is unnecessary for the exact calculation. At length $n\ge1$ the only possibilities are
$$
 1^a0^{n-a}\ (0\le a\le n),\qquad
 1^a01\,0^{n-a-2}\ (0\le a\le n-2).
$$
Their conditions are respectively $1-x\le(2/3)^a$ and $1-x\le(2/3)^a/3$. Strict negativity uses strict inequalities. Every one of the $2n$ words works for $x$ sufficiently close to 1. On bounded functions with sup norm the killed operator therefore satisfies
$$
 \|P_{\rm kill}^n\|=2n\,2^{-n},\qquad
 \boxed{\rho_{\rm neg}=1/2}.
$$
This holds for the open interval and for killing strictly beyond zero with random branches on the closed interval. For the closed interval at the extremal start, the three successive regions $[0,1/3)$, $[1/3,1/2]$, $(1/2,1]$ give the bounding count matrix with rows $(1,0,0),(2,0,0),(0,1,1)$ divided by two when the upper state represents the extremal trajectory starting at 1. The word calculation proves exactness, including the possible jump to lower regions. For a uniform real $x$ the probability is exactly
$$
 2^{-n}\left(\sum_{a=0}^n(2/3)^a+\tfrac13\sum_{a=0}^{n-2}(2/3)^a\right)
 \sim4\,2^{-n}.
$$
For each fixed interior $x$, the exponent is also one in base two, by the all-zero word and the bounded number of admissible $a$.

**[P]** A deterministic visit to zero is absorbing. For example $-1/3\mapsto0$, whereas $-7/5\mapsto-8/5\mapsto-4/5\mapsto-2/5\mapsto-1/5\mapsto1/5$. By (5) zero is possible only at $q=3^a$. In $(-1,0)$ there are exactly two zero-hitting points of each denominator $3^a$, $a\ge1$. Their magnitudes are $1-(2/3)^a$ and $1-2^{a-1}/3^a$ from the two equality conditions at the first hit. Conversely the odd-denominator inverse branches $2y$ and $(2y-1)/3$ for $r$ have the required parities, proving realization. Infinite strictly negative survival in this open interval is impossible. A forever-one string would require $x=1$, and an eventual forever-zero string requires zero by integer divisibility. In independent random iteration a visit to zero is followed almost surely by an odd branch, so even exact hits cross eventually. The event of crossing does not require visiting the open interval $(-1/3,0)$ first, as the seed $-1/3$ and two odd choices illustrate.

**[P]** For the unit interval at fixed $q$, the fraction still nonpositive is bounded by $O(n(2^{-n}+\tau(q)/\varphi(q)))$. For $n=\lfloor c\log_2 q\rfloor$, $0<c<1$, the all-zero word gives a matching exponential rate $q^{-c+o(1)}$. At the full horizon the upper bound is $q^{-1+o(1)}$, without a universal assertion of a matching lower count. On the height triangle $-q<p<0$ the endpoint bound gives $O(n2^{-n})$ through $2\log_2 X$.

### 5.2 Below minus one

**[P]** Set $\gamma=\log_3 2$, $h_2(v)=-v\log_2v-(1-v)\log_2(1-v)$ and
$$
 s_*=\log_3(\gamma/(1-\gamma)),\qquad
 d=1-h_2(\gamma)=0.050044472811669\ldots,\qquad
 \lambda=\min_s\lambda_s=\lambda_{s_*}=2^{-d}.
$$
Differentiation gives these identities and $0<s_*<1$. For $x\ge1$ the probability of staying nonpositive to $n$ is $O(x^{s_*}\lambda^n)$. Indeed while $x_j\ge1$ we have $x_j\le x\Pi_j$, so the chance of still being there without an earlier entrance below 1 is at most $x^{s_*}\lambda^j$. Decompose at first entrance to $[0,1)$ and convolve with $O((1+n)2^{-n})$. A trajectory going directly positive has already succeeded. In particular every fixed negative real seed crosses almost surely, and positivity is permanent.

**[P] Sharp rate.** For every fixed $x>1$, or uniformly over a compact subinterval of $(1,\infty)$, the survival probability is $\lambda^{n+o(n)}$. Force $O(\log n)$ initial ones to make $x_j=1+(3/2)^j(x-1)>2n$. In the remaining length $l$ use words with $\lceil\gamma l\rceil$ ones whose every prefix multiplier is at least one. Rotating after a minimum prefix log product shows at least $\binom l{\lceil\gamma l\rceil}/l$ such words. Dividing the affine recursion by prefix products loses at most $1/2$ per step. These paths stay above one. Stirling proves the claimed rate. In particular the killed operator starting on a larger bounded interval cannot be analyzed by confining subsequent states to that interval.

**[P] Arithmetic consequences.**

* For fixed $M>1$ and $n=\lfloor c\log_2 q\rfloor$, $0<c\le1$, the noncrossing fraction on $[-M,0)$ is $q^{-cd+o(1)}$. The wordwise upper bound uses the worst starting magnitude $M$. For $c<1$ apply the lower construction on any fixed interior subinterval below $-1$ with the relative Möbius count per word. At $c=1$ reserve $b=o(n)$ terminal bits with $2^b\gg \tau(q)q/\varphi(q)$ by a diverging factor. Force $O(b+\log n)$ initial ones to reach $2^{b+2}(n+1)$, use the same middle words through $n-b$, then allow arbitrary terminal bits. Each last step at magnitude at least one retains at least half. This proves the endpoint lower bound.
* On the entire negative height ball the fraction at $n=\lfloor c\log_2 X\rfloor$ is $X^{-cd+o(1)}$ for $0<c\le1$ by the same lower argument on $q\asymp X$ chosen to fit a fixed subinterval below $-1$, and the upper estimate below. The same rate holds if each denominator uses its own $\lfloor c\log_2 q\rfloor$ for $0<c\le1$. Indeed for $q\le X$ the wordwise count per residue is $O(X/2^n)$ and the worst magnitude $X/q$ costs $(X/q)^{s_*}$. Sum over $q$, using $s_*+d<1$.
* At the common doubled horizon the failure fraction is $O(X^{-2d})$. More generally for $n\le 2\log_2 X$ split $q$ into shells $X/(2Y)<q\le X/Y$, $Y=1,2,4,\ldots\le X$. Test only the first $l=\min(n,\lfloor\log_2(X^2/Y)\rfloor)$ bits. By the rectangle endpoint bound there are $O(X^2/(Y2^l))$ representatives per word. The worst magnitude is $2Y$. The contribution divided by $X^2$ is $O(Y^{s_*-1}2^{-dl})$. Sum using $s_*-1+d<0$ to obtain $O(2^{-dn})$. These estimates include exact hits of zero. Hence a density-one set crosses strictly and permanently, with a power saving even for the full unbounded range of ratios.

**[H]** A finite-time lower bound for survival is not a lower bound for the never-crossing set. The doubled-horizon upper estimate is not claimed sharp.

## 6. Marginals and individual windows

### 6.1 Deterministic times

**[P]** At fixed $q$ couple the parity prefix to fair bits with failure probability at most the total variation in §4. Use an independent stationary seed for the fair path. The successful discrepancy at time $n$ is bounded by $\Pi_n(M+R)$. With any $0<s<1$ and $0<h<1$, the Kolmogorov distance to $\mu$ is at most
$$
 O_{M,s}\big(2^n\tau(q)/\varphi(q)+ h+\lambda_s^n h^{-s}\big).     \tag{7}
$$
The middle term uses the bounded density. The matching does not require independence of the original ratio and its word. On $\mathcal B_X$ replace the first term by (6), and the last by $\lambda_s^n h^{-s}(1+B^s)+1/B$ for any $B\ge1$, since $\Pr(|p/q|>B)\ll 1/B$. Taking $h=\lambda_s^{n/(1+s)}$ in the first case and $B=1/h$, $h=\lambda_s^{n/(1+2s)}$ in the second gives power savings at every fixed $0<c<1$ for $n=\lfloor c\log_2 q\rfloor$ and $0<c<2$ for $n=\lfloor c\log_2 X\rfloor$, respectively. Ordinary $W_1$ is infinite at every finite sample because the limiting mean diverges.

**[P] A fixed-denominator extension.** For $L=\log_2 q$, $0\le c<1/2$, the time $n=\lfloor L+c\log_2 L\rfloor$ admits the bound
$$
 D_K\ll_{M,c} L^{c/2-1/4}(\log L)^{5/2}.                      \tag{8}
$$
Here are details of the slope averaging needed at the endpoint. Use $r=\lfloor L/2\rfloor$, $m=2^r$, $s=n-r$, $H=q/2^s\asymp mL^{-c}$. In $p=u+2^s y$, $0\le u<2^s$, the initial count $k=k(u)$ is binomial for uniform $u$. By (5) the ratio at step $s$ modulo $m$ is
$$
 C(u)+3^{k(u)}q^{-1} y.
$$
Test it with any mean-zero function $G$ bounded by one on $\mathbb Z/m$, with normalized Fourier transform. The target is a bound for the last $r$ bits in total variation. Discard $|k-s/2|>L^{2/3}$ at cost $O((q/\varphi(q))e^{-c_1 L^{1/3}})$ by counting all $O_M(H)$ lifts. For the remainder invert coprimality, retaining squarefree $d\mid q$ up to $D=2^{L^{1/3}}$. The omitted weight relative to $q$ is at most
$$
 O_M\Big(\sum_{d\mid q,\ d>D}1/d\Big)
 \le O_M(D^{-1/10})\prod_{p'\mid q}(1+(p')^{-9/10})
 \ll_M e^{-c_2 L^{1/3}},
$$
using at most $O(L)$ distinct primes and summing $j^{-9/10}$. For each retained $d$, $y$ runs over one progression of step $d$. At frequency $v\ne0$ the geometric sum divided by $H$ is bounded by $O_M(\min(1/d,L^c/|j|))$ for the centered representative $j\equiv v3^k q^{-1}d\bmod m$. Frequencies $|j|>J=D^4$ cost $O_M(D L^c/\sqrt J)$ by Cauchy and Parseval, before the final normalization $O_M(q/\varphi(q))$.

**[P]** For the remaining frequencies, equality modulo $m$ of $qj3^{-k}/d$ implies equality of the rationals $j3^{-k}/d$, by cross multiplication and $2JD3^{2L^{2/3}}<m$. Reduce $j/d=a/b$. Summing over possible common factors costs at most $\sum_{g\mid q}1/g\ll\log L$. Write $a=3^v t$, $b=3^e h$, with $3\nmid th$, $(t,h)=1$, $e=0,1$. The distinct keys are $(t,h,v-e-k)$. For fixed $t,h$ the $\ell^2$ norm of the coefficient bounds over the last key is at most
$$
 C L^{-1/4}\sum_{v\ge0,\ e=0,1}\min(1/h,L^c/(3^v|t|))
$$
apart from the common-factor cost. Indeed it is a sum of translates of the binomial weights of $k$, whose $\ell^2$ norm is $O(L^{-1/4})$ by the central binomial bound. The sum over $t\ne0$ of the squared inner bound without $CL^{-1/4}$ is $O(L^c/h)$. Split at $|t|=hL^c$ and sum $(1+\log(hL^c/|t|))^2/h^2$ below it and $O(L^{2c}/t^2)$ above it. Sum $1/h$ over divisors of $q$, use Cauchy against the distinct Fourier coefficients and pay $q/\varphi(q)\ll\log L$. This proves the asserted suffix estimate. At time $s$ the initial law estimates or the first-prefix coupling and a fractional moment bound give $|T^s|\le q^\eta$ outside a power-saving exception for every fixed $\eta>0$. Couple the suffix alone to fresh fair bits in law and use (7)'s discrepancy argument with this cutoff for sufficiently small $\eta$. No independence from the earlier prefix is used.

### 6.2 A long individual-orbit theorem

**[P]** Put $q_0=q/3^{v_3(q)}$. For a fixed denominator with $q_0\to\infty$ let $L=\lfloor\log_2 q_0\rfloor$. On height balls let $L=\lfloor\tfrac12\log_2 X\rfloor$. For $N\to\infty$ with $\log N=o(L)$, set
$$
 \ell=\min(N,\lfloor L/2\rfloor),\qquad
 \eta=\left(\frac{\log^2(2N)}{\ell}\right)^{1/2}.
$$
The empirical CDF of $T^j(r)$, $0\le j<N$, converges in probability to $F$. In the range $\eta=o(1)$ one can take discrepancy $O(\eta)$ with exceptional fraction $O(N^{-2}+X^{-1/2})$ on height balls, omitting the $X$ term at fixed $q$ when $N\ge L/2$. For short windows the same estimate follows by the direct coupling given below. More generally the discrepancy is $O(\epsilon)$ whenever $\epsilon\downarrow0$ and
$$
 \epsilon^2\ell/\log(C/\epsilon)\ \gg\ \log(2N)                \tag{9}
$$
with sufficiently large implicit constant. This condition admits some $\epsilon\to0$ throughout the asserted range. For example $\epsilon=(\log(2N)/\ell)^{1/3}$ suffices. In particular the result allows every fixed power of $\log X$ and $\exp((\log X)^b)$ for $0<b<1$.

**[P] Counting at an arbitrary date.** Suppose initially $|p|\le Mq$. For fixed time $t$ and odd count $k$, let $u=(3^k,q)$. The current numerator is $uz$, the current denominator $q/u$, and (5) implies
$$
 2^t z\equiv(3^k/u)p\pmod{q/u}.
$$
The coefficient on the right is a unit. Thus any $z$ has $O((M+1)u)$ original lifts. For $|T^t|\le R_0$, $R_0\ge1$, the number of $z$ giving a bad word of length $l$ is at most $(2R_0 q/u+2^l)\Pr_{\rm fair}({\rm bad})$. As long as $2^l\le q/u$, the factor $u$ cancels in the main bound. Sum over $k$ and divide by the sample size. The probability of such a bad block at this date is at most
$$
 O_M((t+1)R_0(q/\varphi(q)))\Pr_{\rm fair}({\rm bad}).          \tag{10}
$$
The same argument holds restricted to dates and counts with $q/u\ge2^l$. For the height ball discard $q_0<\sqrt X$ at cost $O(X^{-1/2}\log X)$ by crude counting, or $O(X^{-1/2})$ after instead taking $L=\lfloor\tfrac12\log_2 X\rfloor$ as above and discarding only $q_0<2^{L/2}$. The latter suffices since $\ell\le L/2$. For retained denominators use $O(Xu/q)$ lifts and sum the resulting $O(XR_0)$ per count per denominator, dividing by $\asymp X^2$. This removes the totient cost.

**[P] Control of large excursions.** For long windows $N\ge L/2$, $q/\varphi(q)\ll\log(2L)$ at fixed denominator since only a possible factor $3/2$ is added to $q_0/\varphi(q_0)$. Set $A=\max(20,M+1,N^4)$ and $R_0=N^{32}$, enlarging it by a fixed factor if needed. Discard initial ratios larger than $A$ at cost $O(N^{-4})$ on the height ball. For an excursion from $|r|\le A$ to $|r|>A$, the first new magnitude is at most $2A$. While outside, subsequent growth factors are bounded by $1/2,(3+1/A)/2$. Their fair square-root moment is bounded by an absolute $\rho<1$. For a fair word starting anywhere inside, the event of an immediate excursion staying outside for $\ell$ steps costs $O(\rho^{\ell-1})$. Reaching $R_0$ during that excursion in at most $\ell$ steps costs $O((A/R_0)^{1/2})$ by summing the product bounds. Both exceptional word sets are uniform over the entering state. At a first violation take the last visit inside $A$. Apply (10) with cutoff $A$ at each possible visit, even if the tested word extends beyond the observation window. The total cost is
$$
 O_M\left(N^{-4}+N^2 A\log(2N)
 [\rho^{\ell-1}+(A/R_0)^{1/2}]\right)=O_M(N^{-2})
$$
under (9). This is a polynomial upper envelope for the running maximum in this long regime.

**[P] Fair block concentration.** Partition into lengths $l\in[\ell/2,\ell]$ up to integer rounding by splitting as equally as possible into $\lceil N/\ell\rceil$ blocks. Put $m=\lceil C_1\log(C_1/\epsilon)\rceil$. For an endpoint $t$ within a block use the value obtained from its last $m$ bits starting at zero. Its law is within $O(\epsilon)$ in Kolmogorov distance by coupling with $R$ and the fractional moment bound. Separate endpoints by residue modulo $m$. In each class the windows are disjoint. The iid empirical CDF inequality gives total failure at most $O(m e^{-c\epsilon^2 l/m})$ for a discrepancy $O(\epsilon)$ across classes. Equivalently one may apply Hoeffding to a grid of $O(1/\epsilon)$ stationary quantiles, absorbing that factor in (9).

**[P]** Choose $\beta>0$ below $-\mathbb E\log A_1$. A suffix of length $h$ has product greater than $e^{-\beta h}$ with probability $\le e^{-c h}$ by Chernoff. Except with probability $O(e^{-c'\epsilon l})$, at most $\epsilon l$ endpoints have any such suffix of length $h\ge m$ inside the block. Indeed from more bad endpoints greedily choose disjoint witnessing intervals longest first. Their triples cover the others, hence the total selected length $S\ge\epsilon l/3$. For $j\le S/m$ intervals the number of choices is at most $\binom{l+1}j^2$ by the endpoints, and the cost for fixed intervals is at most $e^{-cS}$. The logarithm of the counting factor is $O(S\log(Cm/\epsilon)/m)$, absorbed by large $C_1$, with polynomial summation factors absorbed by (9). At every other endpoint $t\ge C_2\log(R_0/\epsilon)+m$, the affine expansion differs from the truncated window by at most
$$
 R_0 e^{-\beta t}+\tfrac12\sum_{h\ge m}e^{-\beta h}=O(\epsilon)
$$
uniformly in the initial state. The discarded first endpoints cost $O(\epsilon)$ as a fraction by (9). Bounded density transfers threshold shifts. Apply (10) with $R_0$ and sum over block starts. The polynomial overhead is absorbed by (9), giving the asserted exceptional fraction.

**[P]** For $N<L/2$ simply couple the whole word by §4. At fixed denominator the error is $O(2^N q^{-1+o(1)})$, and at height it is $O(2^{N/2}\log(2X)/X)$. Discard $|r|>N^4$ as before and apply the single fair block estimate directly. This also avoids a totient loss for very slowly growing $N$.

### 6.3 All odd denominators and the order of limits

**[P]** Uniformly along arbitrary odd $q\to\infty$, the empirical conclusion still holds up to $N=(2/\log_2 3+o(1))\log_2 q$. To see the obstruction and the attainable range, write $L'=\log_2 q$. First take $N\le(2/\log_2 3-\xi)L'$ for fixed $\xi>0$ and $N\asymp L'$. Stop at the first count $k_*=\lfloor(1-\zeta)L'/\log_2 3\rfloor$, $\zeta>0$ small compared to $\xi$. Until then $q/u\ge q^\zeta$. Apply (10) with block length $\ell=\lfloor\zeta L'/2\rfloor$ to exclude any pre-stop block with odd fraction outside $1/2\pm\zeta$ using Hoeffding. The height bound above applies up to stopping by the last-visit test with pre-stop starts. A stop by $N$ would give $k_*\le(1/2+\zeta)N+\ell$ by partition into full blocks and a remainder, impossible for small enough $\zeta$. Now the preceding proof applies, with constants depending on $\xi$. Shorter times use direct coupling. At the endpoint, trimming an arbitrarily small final proportion proves qualitative convergence. The preceding quantitative constants depend on the gap $\xi$.

**[P]** For $q=3^a$ and positive seeds, integer capture occurs at time $(2+o_{\Pr}(1))a$. Here are details for the upper bound as well as the lower one. Stop at $a-j_0$ odd steps, $j_0=\lceil C\log(2a)\rceil$. Use $\ell=\lfloor j_0/2\rfloor$ up to time $4a$ or this stop. As before (10) and the excursion bound ensure polynomial maximum and every pre-stop length-$\ell$ block has odd proportion $1/2\pm\zeta$, with probability tending to one, for $C$ large depending on $\zeta$. This gives stop time $(2+O(\zeta))a+O(\log a)$ by partition. The reduced numerator there is polynomial in $a$. While the denominator is $q'=3^j>1$, an odd step sends the numerator $z$ to $(z+q'/3)/2\le\max(z,q')$. Thus each remaining zero run takes $O(\log a)$ steps and the remaining cost is $O(\log^2 a)$. Let $\zeta\downarrow0$. For any larger fixed multiple than $2/\log_2 3$ of $\log_2 q$, the terminal state is therefore integral with high probability, and a positive proportion of the empirical measure lies on the closed set of integers, incompatible with $\mu$.

**[P]** For any one fixed rational the orbit lies on $q^{-1}\mathbb Z$. A repeat gives eventual periodicity, and without a repeat every compact set is eventually left. Already the closed lattice precludes weak convergence of its empirical measures to $\mu$. This refutes the literal infinite-time assertion for every seed. The earlier integer mixing argument cannot simply be invoked uniformly in $q$. Removing the translation $dY_b$ in a dyadic source of size $2^t$ by the usual counting comparison costs $O(|d|2^{4b-t})$, ineffective for $d=q\asymp 2^t$. Inversion of $d$ modulo powers of 3 also requires a unit. The counting proof (10) avoids both requirements.

## 7. The maximum and its cluster correction

**[R]** The relevant extreme-value setting is a stochastic difference equation, as in [de Haan, Resnick, Rootzén and de Vries](https://casperdevries.nl/wp-content/uploads/2021/08/1-s2.0-0304414989900768-main.pdf). We give the short blocking argument to specify the dependence correction and transfer range.

**[P]** For $z>0$ and $M_N=\max_{0\le j<N}|T^j(r)|$, in the fixed-denominator regime $N\to\infty$, $N\le\lfloor\log_2 q\rfloor$ or the height regime $N\to\infty$, $N\le\lfloor2\log_2 X\rfloor$,
$$
 \Pr(M_N\le Nz)\longrightarrow \exp(-\theta C/z),\qquad
 \theta=\mathbb E(1-\sup_{j\ge1}\Pi_j)_+ .                    \tag{11}
$$
Here $M_N$ measures real magnitude. For a preserved denominator the corresponding maximum of Weil heights is $q\max(1,M_N)$. With denominator loss this gives an upper bound. The scale parameter is not a deterministic speed or a finite expectation.

**[P] Proof for the stationary process.** Set $u=Nz$ and denote a two-sided stationary path by $R_i$. Conditional on $R_0>u$, $R_0/u$ tends to a Pareto variable with tail $1/y$ for $y\ge1$, independent of future pairs. For fixed $b$ the chance of no further exceedance through $b$ tends to $\mathbb E(1-\max_{1\le j\le b}\Pi_j)_+$. For $j>b$, write $R_j=\Pi_jR_0+B_j^*$ with $B_j^*$ stochastically dominated by $R$ and independent of $R_0$. The conditional chance of an exceedance at $j$ is at most $O_s(\lambda_s^j+1/u)$ by splitting at $u/2$ and using $\mathbb E[(R_0/u)^s\mid R_0>u]=O_s(1)$ from the tail. Thus through length $l=\lfloor\sqrt N\rfloor$ the extra error is $O_s(\lambda_s^b+l/u)$. Summing over the last exceedance in a block, then taking $b\to\infty$, gives block exceedance probability $(\theta+o(1))lS(u)$.

**[P]** Separate such blocks by $m=\lceil C_0\log N\rceil$ ignored dates and drop the incomplete end. The omitted exceedance probability tends to zero by a union bound. Truncate each variable to its last $m$ updates from zero. The blocks are now independent. The probability of any discrepancy above $\epsilon u$ is at most $N\lambda_s^m\mathbb E R^s/(\epsilon u)^s=o(1)$ for large $C_0$. The sum of the individual block error probabilities obeys the same bound. Sandwich the block probabilities using thresholds $(1\pm\epsilon)u$, multiply the independent no-exceedance probabilities and let $\epsilon\downarrow0$. This gives (11).

**[P] Transfer.** Under successful coupling the maximum error from changing the seed is at most $(|r|+R_0)\sup_{j\ge0}\Pi_j$, tight by the drift and initial tightness, even if $r$ depends on the word. If the full prefix coupling bound is large, couple only through $N-\lfloor\sqrt N\rfloor$ on height balls. At fixed denominator put $L'=\log_2 q$. For $N<L'/2$ use full-prefix coupling. For $N\ge L'/2$ use the following truncation.

**[P]** Take $b=\lceil\sqrt{L'}\rceil$. The first $N-b$ bits are asymptotically fair by truncating Möbius inversion at $D=2^{(L')^{1/3}}$ as in §6.1. Summed errors are $O_M((q/\varphi(q))(D2^{-b}+\sum_{d\mid q,d>D}1/d))=o(1)$. Thus only $b$ dates need be trimmed. For both ensembles, dominate events on the full word by $O(\log\log(3q))$ at fixed $q$ or $O(1)$ at height using §4. For trajectories from zero the fair probability of exceeding $\epsilon N$ at any omitted date is $O(b/N)$ with $b=\lfloor\sqrt N\rfloor$ at height. For the seed contribution initially restrict $|r|\le B$ and use $\Pr(\max\Pi_j>\epsilon N/B)\le B/(\epsilon N)$ by the nonnegative martingale inequality. The extra factors still give $o(1)$, then let $B\to\infty$. For $N$ far below either horizon use full-prefix coupling. This proves (11). More generally an initial magnitude $o_{\Pr}(N)$ is harmless under full coupling. A family with $|r|/N\to\infty$ already violates tightness at time zero.

**[P] Exact evaluation scheme.** Under the tilted measure $\Pr_*$ the odd probability is $3/4$. Then
$$
 \theta=\Pr(\Pi_j<1\ \forall j\ge1)\,
         \Pr_*(\Pi_j>1\ \forall j\ge1).                        \tag{12}
$$
Indeed $a_n=\mathbb E\max_{0\le j\le n}\Pi_j$ satisfies $a_n-a_{n-1}=\mathbb E(1-\max_{1\le j\le n}\Pi_j)_+$ since $\mathbb EA=1$. Thus $a_n/n\to\theta$. Splitting at the unique maximizing index $i$, weight the past by $\Pi_i$, reverse its order and leave the future unchanged. The resulting convolution of the two finite survival probabilities divided by $n$ tends to their product. Strict inequalities are valid since $2^j\ne3^k$ for $j>0$. Truncating either factor after $n$ has error at most $.967^{n+1}/.033$ by Markov with $\Pi_j^{1/2}$ or $\Pi_j^{-1/2}$ under the tilt. This also gives a finite proof of strict positivity using the certificate below.

**[C]** At $n=880$ integer weighted path counting gives
$$
 0.1088143659\le\theta\le0.1088143660,\qquad
 0.2079593921\le C\theta\le0.2079593922.
$$

## 8. Cycle identities, extremal words and distribution by period

**[P]** In a cycle of length $n$ write $O,E$ for odd and even indices and $k=|O|$. Every nonzero cycle has $k>0$, $(q,6)=1$, and a single sign. Its points are given by cyclic rotations of
$$
 r=Q(w)/(2^n-3^k).
$$
Conversely the odd denominator and (5)'s residue test realize every word, with minimal period the primitive word length. The zero word gives zero. Negative cycles are contained in $(-\infty,-1]$, with equality only for the fixed point, since $(-1,0)$ has no strictly negative periodic paths.

**[P]** Summing one full turn gives the balance and, for every integer $m\ge1$, the higher identities
$$
 \boxed{\sum_E r_i-\sum_O r_i=k},\qquad
 (2^m-1)\sum_E r_i^m
 =(3^m-2^m)\sum_O r_i^m+
 \sum_{j=0}^{m-1}\binom mj3^j\sum_O r_i^j .
$$
These are telescoping identities, valid equally with signed values on negative cycles.

**[P] Sharp bounds.** For $k>0$ put $D=|2^n-3^k|$, $B_-=3^k-2^k$, $B_+=2^{n-k}B_-$,
$$
 U=\sum_{j=0}^{k-1}3^{k-1-j}2^{\lfloor jn/k\rfloor},\qquad
 V=\sum_{j=0}^{k-1}3^{k-1-j}2^{\lceil(j+1)n/k\rceil-1}.
$$
Then
$$
 B_-\le D\min |r_i|\le U\le V\le D\max |r_i|\le B_+.
$$
For negative cycles negate and reverse to get the signed extremes. Moving ones earlier decreases $Q$, proving the outer bounds with equality at the clustered word. Rotate at a minimum or maximum of the prefix count minus $jk/n$ to obtain respectively prefixes with at least $\lceil jk/n\rceil$ or at most $\lfloor jk/n\rfloor$ ones. Their comparison words give $U,V$. The mechanical word with prefix counts $\lfloor jk/n\rfloor$ has each rotated prefix between floor and ceiling, and a rotation at the maximal fractional part attains all ceilings. Thus both inner extrema are attained in the class with period dividing $n$. Coprime $k,n$ ensures primitive attainment there.

**[P]** The exact number of primitive cycles of period $n$ and weight $k$ is
$$
 \frac1n\sum_{e\mid(n,k)}\mu_{\rm ar}(e)\binom{n/e}{k/e}.
$$
This follows by removing repetitions then dividing by rotations. Sum over $0<k<\gamma n$ for positives and $k>\gamma n$ for negatives. For a further denominator cutoff retain only necklaces satisfying $D/\gcd(D,Q)\le Q_{\max}$. This is a finite exact formula with a period cutoff. The negative fraction at fixed large period is $2^{-dn+o(n)}$ by Stirling, since repetitions number $O(n2^{n/2})$ among words.

**[P] Long cycles.** For a uniformly chosen primitive necklace of length $n$ the empirical law tends to $\mu$ in probability. Use a uniform bit word first. With probability tending exponentially to one its full multiplier $a=3^k/2^n$ is exponentially small. The affine translation of each rotation is a truncated perpetuity $B_n^*$, and its point is $B_n^*/(1-a)$. For $0<s<1$ the mean over words of the average $s$-power error from dropping terms older than $m$ is $O_s(\lambda_s^m)$ by the series estimate. The factor $1/(1-a)$ costs an exponentially small error in the same average on the good event. For each bounded Lipschitz test the cyclic $m$-windows have variance $O(m/n)$ by disjointness except for overlapping windows. Take $n\to\infty$ then $m\to\infty$ and use a countable determining family, or a finite grid of CDF continuity points. Excluding repetitions and negative words has vanishing cost. Equal-size rotation classes give the claimed sampling law. The same reasoning works for denominator-diverging typical periods since any fixed finite set of denominators lies in a fixed discrete grid incompatible with the limit.

**[P]** There is no universal long-cycle law. The single-one primitive cycles have points $2^i/(2^n-3)$ for $0\le i<n$, hence diverging denominators and empirical limit $\delta_0$. Eventual periodicity of all rationals is logically compatible with the finite-window results. For $(q,6)=1$, a repeat with lag $l$ and $k$ odd steps in the intervening word requires $2^l\equiv3^k\bmod q$ by (5). If all real magnitudes stay below $B$, a repeat occurs by $2\lfloor Bq\rfloor+1$ steps by counting states. Neither argument supplies a typical linear period or first-collision scale.

## 9. Counting periodic points by height

**[P]** Denote the positive and negative point counts by $P_+(X),P_-(X)$. For large $X$,
$$
 X\ll P_+(X)\ll X^2/\sqrt{\log X},\qquad
 \frac{X^{h_2(\gamma)}}{(\log X)^{h_2(\gamma)+3/2}}
 \ll P_-(X)\ll X^{2-2d}.                                      \tag{13}
$$
The negative upper bound follows from §5. For positive points take $n=\lfloor\log_2(X/B)\rfloor$ for fixed $B>1$ with $F(B)>1/2$. A positive proportion of words have $Q/2^n\le B$ by nonnegative series truncation, and $0<k<\gamma n$ with probability tending to one. Their unreduced heights are at most $X$ and distinct words at this length have distinct points. For negative points take $n$ maximal with $3n2^n\le X$, $k=\lceil\gamma n\rceil$. Then $D<2\cdot2^n$. Rotate each primitive necklace to have prefixes at or above the line of slope $k/n$. Every suffix of length $l$ then has at most $kl/n$ ones. Each summand in $Q/2^n$ is bounded by $(3^{k/n}/2)^l\le3$ using the suffix starting at that one. Stirling and removal of repetitions give $\gg2^{nh_2(\gamma)}n^{-3/2}$ distinct necklaces and at least one admissible point each.

### 9.1 A merger estimate used for the positive upper bound

**[R]** The following argument uses the balanced pair method of [Said Duran](https://zenodo.org/records/23003524), [Leen](https://zenodo.org/records/23268751) and [Petojević–Tamura](https://arxiv.org/abs/2611.39424), and the neighboring-lift idea of the [joint affine law manuscript, §§4–6](https://rstation.ai/r/collatz/posts/33). We include the needed estimate because uniformity in the integer shift matters.

**[P]** For a Haar binary integer $x$ and $y=3x+b$ with integer $b$, failure to agree after $n$ shortcut steps has probability
$$
 O((1+|b|^{1/10})/\sqrt n).                                   \tag{14}
$$
Orient the pair as $Y=3^m X+b$ with $m\ge0$, initially 1, exchanging arms as needed and folding $b$ nonnegative at level zero. Conditional on past parities the base arm is Haar since each branch removes one binary digit with odd slope numerator. The two equally likely updates are
$$
\begin{array}{c|cc}
 b\ {\rm even}&(m,b/2)&(m,(3b+1-3^m)/2)\\
 b\ {\rm odd},m>0&(m+1,(3b+1)/2)&(m-1,(b-3^{m-1})/2)\\
 b\ {\rm odd},m=0&(1,(3b+1)/2)&(1,(1-3b)/2).
\end{array}
$$
Absorption at $(0,0)$ suffices. At positive level the number of common steps has tail at $v_2(1-3^m)+j$ at most $2^{-j}$. Indeed a common word of length $l$ requires $b+(1-3^m)Q(w)/3^k\equiv0\bmod2^l$, and $Q(w)/3^k$ is uniform by the parity bijection. The valuation is at most $2+v_2(m)$ by squaring.

**[P]** At mismatches the level is consequently a simple symmetric walk. From 1 the expected physical time to reach 0 truncated at $n$ is $O(\sqrt n)$ uniformly in the shift. To verify this, after $i$ jumps the killed mass at $m\ge1$ is the difference of free kernels from $1,-1$ by reflection, bounded by $C m(i+1)^{-3/2}\exp(-c m^2/(i+1))$ by the binomial ratio and Stirling. Multiply by the mean wait $O(1+v_2(m))$ including the mismatch. Since $\sum_{m\le u}(1+v_2(m))\le2u$, summing over $m$ costs $O((i+1)^{-1/2})$. Sum through $n$ jumps. This yields a tail $O(n^{-1/2})$ as well.

**[P]** Write $Z=|b|/3^m$. The table gives $Z'\le L Z+1$ with conditional $\mathbb E L^s\le\lambda_s$ for $0<s<1$ (use the lower-exponent arm's slope, and $1/2$ at a level-zero mismatch). Take an epoch to be one step at zero level followed by return if necessary, or the initial return from level 1. Its duration $T$ has the uniform preceding tail. For $s=1/10$, the product of the $L^s$ through this epoch has expectation at most $\lambda_s$ by stopping the nonnegative supermartingale after at least one step. For the additive remainder $V_t$ started at 0 the deterministic-time bounds give $\sup_t\mathbb E V_t^{1/2}<\infty$. On $2^j\le T<2^{j+1}$, Hölder bounds the contribution to $\mathbb E V_T^{1/10}$ by $O(2^{j/5}2^{-2j/5})$ using the sum over deterministic times. Thus the epoch chain has drift $\mathbb E Z_T^{1/10}\le\lambda_{1/10}Z_0^{1/10}+C$.

**[P]** Outside a fixed finite set at level zero this implies expected return in $O(1+Z_0^{1/10})$ epochs by summing the stopped drift. From each state of that set there is a finite positive-probability route to absorption. Halve even shifts. From odd $b>1$ choose $(1,(1-3b)/2)$, halve the intercept while even and descend, obtaining magnitude at most $(3b+1)/4<b$. From 1 use $(1,2),(1,1),(0,0)$. The finite set gives a common positive success probability within a bounded number of epochs, and bounded unconditional expected return cost after a failed trial by the drift bound. Summing the geometric trial bounds gives $O(1+|b|^{1/10})$ expected epochs including the initial one. Sum their uniformly truncated durations using conditional expectation and divide by $n$ to prove (14).

### 9.2 Permuting a numerator interval

**[P]** Fix $q>1$ coprime to 6. On the reduced points in $[j,j+1)$ let $U(x)=j+\{3(x-j)\}$ where braces denote fractional part. This is multiplication by 3 on residues, hence a permutation. Its cycles have length $\operatorname{ord}_q(3)\ge\log_3(q+1)$. On each third of the interval $U(x)=3x+b$, $|b|\le2|j|+2$. Mark an edge bad if the formal pair chain has failed to absorb at $(0,0)$ by $n=\lfloor(\log_2 q)/2\rfloor$. The proof of (14) bounds this event even when isolated seeds happen to meet earlier. The event depends only on the initial binary class modulo $2^n$ for fixed $b$. Counting all lifts in the interval and using (14) bounds the bad edges by $O(q(1+|j|^{1/10})/\sqrt{\log q})$. Removing bad edges partitions the permutation into at most their number plus the number of permutation cycles many components. In each component all final values coincide. Since $T^n$ is injective on periodic points, at most one such point lies in each component. Sum over $0\le j\le X/q$, then over $q\le X$. The resulting sum is bounded by a constant times $\sum_{2\le q\le X}q(1+X/q)^{11/10}/\sqrt{\log q}\ll X^2/\sqrt{\log X}$ by splitting at $\sqrt X$. Denominator one adds at most $X$. This proves (13).

## 10. Reproducible finite certificates

**[P] Method.** The companion driver is `bash replay.sh`. It builds the three C11 programs with `gcc -O2 -Wall -Wextra -Werror -std=c11` and `-lm`, applies a virtual-memory ceiling of 240000 KiB, gives each command a 12-second timeout and wraps the replay in a 14.8-second timeout. C uses checked ranges, including GCC's 128-bit integer extension. Python uses unbounded integers and fractions. Timing does not enter any mathematical comparison. There are no network calls. The finite checks support the calculations and test the algebra. They cannot certify an infinite limit, an imported theorem or the logical completeness of a paper proof.

### 10.1 CDF and tail

**[P]** The file `cdf.tsv` gives $x2^{14}$ and lower and upper CDF numerators over $2^{56}$. The grid has step $2^{-14}$ to 1, then 16,384 equal cells per octave to $2^{24}$. Initialize with
$$
 0\le S(x)\le\min(1,3/(x+2))\qquad(x\ge0).
$$
Indeed the upper barrier extended by 1 to the left is superharmonic for the two inverse arguments. For $x\le1$ this is immediate, for $1\le x\le2$ compare $1/2+3/(4x+4)$ with $3/(x+2)$, and for $x\ge2$ use the formula below. Iterate starting with a zero seed to justify the comparison. In each of 760 passes take the average at the two inverse arguments with grid indices rounded outwards by monotonicity and probabilities rounded outwards by integer division. Beyond the grid use the last lower CDF bound and 1. Intersect with previous intervals. This is an enclosure at every pass, without a convergence tolerance.

**[C]** On all adjacent cells the upper-right minus lower-left CDF bound is at most $78/10^6$. Beyond the last grid point the same bound follows from the upper tail. The exact dyadic scaling overlaps in every tested pair through $x=1/2$. The following are outward bounds.

| $x$ | $F(x)$ | $xS(x)$ |
|---:|---:|---:|
| 0.25 | [0.07072639, 0.07073656] | [0.232315, 0.232319] |
| 0.5 | [0.14145278, 0.14147312] | [0.429263, 0.429274] |
| 0.75 | [0.21798001, 0.21802074] | [0.586484, 0.586515] |
| 1 | [0.28290556, 0.28294624] | [0.717053, 0.717095] |
| 2 | [0.46924321, 0.46929155] | [1.061416, 1.061514] |
| 16 | [0.89081914, 0.89085905] | [1.746255, 1.746894] |
| 256 | [0.99257528, 0.99258153] | [1.899130, 1.900728] |
| 4096 | [0.99953320, 0.99953397] | [1.908894, 1.911974] |
| 8192 | [0.99976651, 0.99976700] | [1.908798, 1.912743] |

**[C]** For width $1/64$, right secant slopes at $0,1/4,1/2,3/4,1$ lie respectively in $[.28290,.28295]$, $[.33178,.33333]$, $[.33314,.33656]$, $[.28198,.28683]$, $[.23155,.23643]$. These are averages over intervals. In particular $F(3/4)/(3/4)>F(1)$ is certified independently of the slope contradiction. Summing 48 terms of the series $2\sum_{j\ge0}(11/43)^{2j+1}/(2j+1)$ with geometric remainder and inverting yields
$$
 1.911139125703199516<C<1.911139125703199517.
$$

**[P]** For the inverse-argument averaging operator $U$ and $v(x)=1/x$, $u(x)=1/(x+2)$, direct substitution gives
$$
 Uv-v=\frac3{4x(2x-1)},\qquad Uu-u=\frac{4-2x}{(4x+4)(4x+10)(x+2)}.
$$
Consequently inequalities $a/x\le S(x)\le b/(x+2)$ on $[5461,8192]$ extend to all $x\ge8192$. Stop the inverse process at the first entry below or at 8192. The first entrance is in this band. On nonentry the inverse value is $(x-B_n)/\Pi_n$ where $B_n$ is the increasing backward partial sum. It goes to infinity almost surely there because $B_\infty\le x$ and equality has zero probability. Bounded stopping and dominated convergence now compare the three functions.

**[C]** For each cell $[l,r]$ in that band take $l$ times the lower tail at $r$ and $(r+2)$ times the upper tail at $l$. The resulting minimum and maximum allow
$$
 \boxed{1.9086186/x\ \le S(x)\le\ 1.9133770/(x+2)\quad(x\ge8192).}
$$
The certificate uses the comparison of §1 with a smaller grid and a looser enclosure. The asymptotic constant follows analytically from §2.

### 10.2 Exact orbit data

**[C]** Negative rows give the upper denominator of the odd range through 499, then a single prime denominator. Each triple contains the step, failures for $-p/q$ and failures for $-1-p/q$ with $0<p<q$ reduced. Zero counts as failure. The ten unit failures at step 64 in the first row are all zero.

```text
negative 499 total 50700 (n, unit, deeper) (1,42248,50700) (2,30979,50700) (4,10457,38964) (8,610,10439) (16,10,1149) (32,10,227) (64,10,169)
negative 1000003 total 1000002 (n, unit, deeper) (1,833335,1000002) (2,611112,1000002) (4,206792,768520) (8,15093,205703) (16,64,22766) (32,0,2555) (64,0,211)
```

**[C]** The first three numeric fields in each distribution row are denominator or height cutoff, step and sample size. Fixed samples use all positive reduced numerators below $q$. Box samples include both signs and zero. The last interval encloses the Kolmogorov distance in parts per million. At each node compare the exact empirical CDF to the interval for $F$ to obtain a lower bound. For an upper bound compare across the adjacent cell in both directions, including the exterior cells. No interpolation is presumed.

```text
fixed 1009 9 1008 KSppm [165243,165309]
fixed 1009 18 1008 KSppm [99296,99365]
fixed 1009 45 1008 KSppm [174212,174283]
box 101 6 8395 KSppm [303819,303871]
box 101 12 8395 KSppm [165252,165315]
box 101 30 8395 KSppm [138689,138751]
fixed 10007 13 10006 KSppm [110201,110270]
fixed 10007 26 10006 KSppm [43838,43909]
fixed 10007 65 10006 KSppm [9859,9923]
box 501 8 203929 KSppm [243407,243470]
box 501 16 203929 KSppm [112336,112403]
box 501 40 203929 KSppm [57444,57513]
fixed 1000003 19 1000002 KSppm [66201,66273]
fixed 1000003 38 1000002 KSppm [17110,17173]
fixed 1000003 95 1000002 KSppm [3975,4041]
box 1023 9 849351 KSppm [219356,219428]
box 1023 18 849351 KSppm [96431,96498]
box 1023 45 849351 KSppm [42024,42093]
```

**[P] Census scope.** Every cycle of denominator $q$ with smallest absolute numerator at most $600q$ has a seed of that size with odd numerator. An even numerator would halve. Denominators divisible by three have no nonzero cycles by (5). `cycles.c` visits all such coprime odd seeds of both signs for $q\le501$ and $3\nmid q$. A previously visited state permits reuse of its suffix. Within a fresh path a repetition identifies a cycle. Leaving the negative half-line excludes a negative return. A cutoff violation aborts the run. Each recorded cycle is independently expanded in `verify.py`, including its sign, least period, extrema, coprimality, height intersection and moment identities through degree four. The file `cycles.csv` uses signed minimum-magnitude numerator as representative, then absolute maximum numerator, period, odd count and number of numerators of absolute value at most 501. Rows at the four larger primes are separate samples.

**[C]** In the bounded-minimum census the positive fraction among nonzero cycles is $629/898$, the negative fraction $269/898$. For cycles meeting the height ball the fractions are $499/518$ and $19/518$. A cycle meeting the ball may have other elements outside it. The point totals count only elements inside. Zero adds one point and one singleton cycle. The prime runs use 256 starts $p=1+\lfloor jq/257\rfloor$ for $1\le j\le256$ with a tortoise-and-hare meeting cap of one million rounds. The maximum is a period length, not a first collision time.

```text
seeds 22909800
sign 1 cycles 629 max 222 at q 371 H501 points 8243 touching 499
sign -1 cycles 269 max 69 at q 113 H501 points 123 touching 19
prime 10007 distinct 6 max 689 unresolved 0
prime 100003 distinct 1 max 5897 unresolved 0
prime 1000003 distinct 1 max 20589 unresolved 0
prime 10000019 distinct 1 max 18286 unresolved 0
```

**[C]** The next rows pool each distinct positive cycle once, weighting points equally. Groups 0, 1 and 2 use, respectively, the bounded-minimum census, its subfamily of periods at least 100 and the distinct larger-prime sample. Columns give group, cycles, points and Kolmogorov enclosure. The longer subset at small denominators has the larger discrepancy. The prime sample is closer, with strong selection by basin.

```text
cycles 0 629 22295 KSppm [114245,114292]
cycles 1 45 6232 KSppm [130619,130680]
cycles 2 9 46197 KSppm [14437,14495]
```

**[C]** Each window row uses 2,048 positive starts $1+\lfloor jq/2049\rfloor$ as numerators. After $q,N$ the counts are the windows with occupation of $[0,1]$ between 23% and 33% inclusive, the windows with maximum above $N$, and those above $N/5$. The final row counts integer captures by steps 18, 24, 30 and 36 among all 354,294 reduced positive numerators below $3^{12}$. Long-window observations do not extend the proof of (11).

```text
window 1000003 20 269 217 1363
window 1000003 100 615 328 1365
window 1000003 1000 1581 448 1410
window 1000003 10000 2048 1065 1916
capture 531441 42124 202183 319654 350186
```

## 11. Audit and remaining questions

**[P]** The following ledger distinguishes the dependencies of the paper results from the finite checks.

| Claim | Principal argument | Evidence boundary |
|---|---|---|
| [P] Upper tail | Goldie with $\alpha=1$ and nonnegative slopes | [R] Theorem 4.1 as restated in (4.23) of Stelzer |
| [P] Bounded density | Binary-pair cancellation, orthogonality, sparse prefix numerators, (2)–(4) | [P] Paper proof independent of the numerical grid |
| [P] Negative escape | Exact surviving words, Chernoff and rotated ballot words | [C] All words through 14 and complete indicated denominator samples |
| [P] Marginal law | Parity bijection, lattice count, suffix averaging | [H] No arbitrary late-date marginal inference from occupation |
| [P] Long occupation | Multiplicity (10), excursion and block bounds | [P] Joint limit with growing denominators or height |
| [P] Maxima | Last exceedance and product tilt | [C] Ballot counts through 880 with geometric error |
| [P] Periodic points | Primitive rotations and the level-shift chain | [C] Finite census has explicit height or minimum cutoff |

**[H]** The strong assertions here are informal mathematical proofs subject to independent review. No machine-checked proof is claimed. The sharp order of positive and negative height counts, maximum laws beyond the coupling windows and the statistics of unrestricted cycles at fixed denominators remain unsettled here. The strict infinite-time empirical claim is refuted by the fixed lattice. A typical-path theorem does not exclude an exceptional integer cycle or an escaping integer orbit.

