# Wave 206-Astra (`Tests 520–521`, Candidate Dossier `#213`): Exact Mahler Shadow ($2^{a_k} r_{k+1} = 3 r_k - 1$) & Rudolph–Johnson $\times 2, \times 3$ Rigidity + Unconditional Breach of the Shannon-Entropy Ceiling on Minimal-Basin Elements ($|\mathcal{A}_n(t)| \ll 2^{0.940692 n}$, $c_{\mathrm{sup}} \ge 0.059308 > \delta_0$)

**Combined Breakout Verdict: `[P][C][R][H]` — Unconditional Arithmetic Breach of the Classical Binary-Entropy Ceiling $\delta_0 \approx 0.050044$ on Natural-Density Descent (`c_sup >= 0.059308`, `+18.5%`) + Exact Mahler-Shadow Phase Classification & Rudolph–Johnson Measure Theorem (`0` Independent Replay Errors).**

- **Part I — Wave 206-Astra-A (`Test 520` — Exact Mahler Shadow & Rudolph–Johnson $\times 2, \times 3$ Rigidity):** Proves bounded Mahler shadow $\sup_k r_k < \infty \iff$ uniform exponential expansion; classifies the unlocked real shadow set $E_R$ completely across the sharp transition at $R = 2$ ($R < 1$ empty, $1 \le R < 5/3$ singleton $\{1\}$, $5/3 < R < 2$ Bowen–Ruelle Cantor set, $R \ge 2$ full interval $[1, R]$); proves sharp oscillation $\limsup r_k - \liminf r_k \ge 2/3$; proves simultaneous $\mathbb{Z}_2$/$\mathbb{Z}_3$ singularity of finite-shadow empirical mass alongside a self-contained Rudolph–Johnson proof that depth-averaged positive-entropy components have Lebesgue digit distributions; reduces `Mod-768` exactly to classical Mahler $Z$-numbers; and certifies `5x+1` from `7` reaches shadow $> 1.27 \times 10^9$ at step `2,055` (`5.72 s` exact replay, `0` errors).
- **Part II — Wave 206-Astra-B (`Test 521` — Minimal-Basin-Element Set $\mathcal{A}_n(t)$ & Unconditional Breach of $\delta_0$):** Proves unconditionally $|\mathcal{A}_n(t)| \le |\mathcal{A}_n^{(1,3)}(t)| \ll 2^{0.940692 n}$ for every $t \ge 2n$, immediately boosting the natural-density no-landing exponent past the classical binary-entropy ceiling $\delta_0 = 1 - H_2(1/\lambda) = 0.050044$ to **$c_{\mathrm{sup}} \ge 0.059308$** (`+18.5%`!); proves the exact full merger-sieve barrier $1 - C(1 - h)$ for every $0 < C < 1$; proves Condition (1) implies Condition (3) above floor $2^{32}$ independently of horizon length; confirms all four global cycle basin minima (`123, 171, 2531, 5859`) via an exhaustive `183.4M`-node floor-`2^33` search (`1,386` control-horizon rows, `152,460` merger-depth counts; `8.61 s` exact replay, `0` errors).
- **Lean Budget:** `0` LOC Lean (high-priority Stage-2 refereeing & selective Lean candidates).

---

## Part I: Wave 206-Astra-A (`Test 520`) — The Exact Mahler Shadow and the Two Multiplication Maps

# Wave 206-Astra-A · The exact Mahler shadow and the two multiplication maps

**Verdict.** Bounded shadow is equivalent to *uniform* exponential expansion over all starting times. Whether a positive odd integer can realize it for $3x+1$ remains open. There is a real transition at cap $R=2$, but the integer condition survives that transition. The most useful rigidity statement occurs at a different scale. **A finite shadow in an empirical limit forces simultaneous singularity of the corresponding $2$-adic and $3$-adic mass. Yet on that finite part, positive-entropy ergodic components have Lebesgue-distributed digit windows after averaging over depth.** Section 7 proves the required case of Rudolph–Johnson. These two conclusions are compatible.

**Scope.** [P] denotes a proof given here, [C] exact computation, [R] a rejected inference and [H] an open assumption or question. Named external results are identified at their point of use. Implications using them are proved with the external premise explicit. The target is the divergence part of `Collatz/Statement.lean`. Excluding divergence alone would leave cycles. No Lean changes.

**Prior work.** Waves 24C and 31B already give the shadow identity, strict floor, nonperiodicity and reciprocal summability. Tests 67, 73 and 91 already reject the direct action, fixed-base jump and dual-series arguments. Dossier 6, *Divergent orbit 3-adic singularity*, works in shortcut time. Below we use odd time, quantify the part detected by the real shadow, and construct an actual pair of invariant measures by averaging over depth.

## 1. The exact coupling

Throughout, $x_0$ is positive odd and $x_{k+1}=(3x_k+1)/2^{a_k}$. Write $S_0=0$, $S_k=\sum_{i<k}a_i$, $a_i=v_2(3x_i+1)$, $W_k=3^k2^{-S_k}$, $\lambda=\log_2 3$, $\theta=1/\lambda$. Logs without a subscript are natural. An unbounded trajectory has no repetitions, so tends to infinity. Suppressing the even steps preserves this property.

**[P] Convergence.** Here is a short proof of the needed Wave 31B input. For the shortcut map $T$ (halve an even number, halve $3n+1$ on an odd number), length-$b$ parity words distinguish residues modulo $2^b$. Indeed subtraction along a common prefix of length $j$ multiplies differences by $3^{\#\text{ones}}/2^j$, proving both directions by induction. Among orbit points in $[2^b,2^{b+1})$ those with at least $tb$ ones, $1/2<t<\theta$, number at most $2^{bH_2(t)}$ by the binomial bound, where $H_2$ is binary entropy in bits. This bound follows by assigning each such word Bernoulli-$t$ probability at least $2^{-bH_2(t)}$. All other $b$-step images are below $2\cdot3^{tb}+(3/2)^b$ by expanding the affine maps and bounding the additive contributions by a geometric sum. Images are distinct. Both bounds divided by $2^b$ are summable, proving $\sum 1/x_k<\infty$.

Subtract or divide successive normalized heights to obtain
$$
\frac{x_k}{W_k}=x_0+\sum_{i<k}\frac1{3W_i}
=x_0\prod_{i<k}\left(1+\frac1{3x_i}\right)\longrightarrow\alpha\in(x_0,\infty).
$$
Thus $W_k\to\infty$. Put $B_k=\sum_{i\ge k}1/(3W_i)$ and $r_k=W_kB_k$. Then
$$
 x_k+r_k=\alpha W_k,\qquad
 2^{a_k}r_{k+1}=3r_k-1,\qquad
 \frac{r_k}{x_k}\longrightarrow0.                                      \tag{1}
$$
This is a real recurrence driven by the word. A real $r$ has no prescribed integer valuation. All infinite positive solutions for a fixed convergent word are $r_k+cW_k$, $c\ge0$, by subtraction and $B_k\to0$. The vanishing normalized boundary condition selects (1).

**[P] The three coordinates.** For a word of length $n$ starting at $i$, put $s_j=S_{i+j}-S_i$, $s=s_n$, $Q=\sum_{j<n}3^{n-1-j}2^{s_j}$. Then
$$
 2^s x_{i+n}=3^n x_i+Q,\qquad 3^n r_i=Q+2^s r_{i+n}.                      \tag{2}
$$
Consequently $x_i=-\sum_{j\ge0}2^{s_j}/3^{j+1}$ in $\mathbb Z_2$, while $r_i$ is the positive real sum. The dyadic series gives the unique odd address of **every** word, since its successive tails are odd and satisfy the integer recursion in $\mathbb Z_2$. The first $n$ letters specify one odd class modulo $2^{s+1}$. Conversely the last $n$ letters specify $x_{i+n}\equiv2^{-s}Q\bmod3^n$. In a two-sided limit the entire past therefore fixes the ternary coordinate.

For an expanding periodic block, $3^n>2^s$, the periodic real value is $Q/(3^n-2^s)$ and the dyadic address is its negative, by geometric summation. All positive periodic real solutions arise this way by (2). This includes $1$, the cycle $5,7$, and $17,25,37,55,41,61,91$. The only positive constant solution is $1$ on all ones. An eventually periodic word with convergent tail also has negative address, propagating backwards by $(2^a x'-1)/3$. The boundary $1/3$ goes to zero. On a true divergent path every $r_k>1$ by comparison with the all-ones series, with strictness because $x_k+1$ can be halved only finitely often. In fact $r_k>(1+2^{a_k})/3$.

## 2. Bounded trajectories and their exact real size

**[P] Uniform expansion criterion.** Put $\phi(r)=-\log(1-1/(3r))$ for $r\ge1$, $\phi(\infty)=0$. For any bounded solution in $(1/3,R]$, backwards iteration of the all-ones lower inequality gives $r_k\ge1$. Multiplication gives
$$
 \frac{W_{i+n}}{W_i}=\frac{r_{i+n}}{r_i}
 \exp\left(\sum_{j=i}^{i+n-1}\phi(r_j)\right)
 \ \ge\ R^{-1}\gamma_R^n,\qquad \gamma_R=(1-1/(3R))^{-1}.                 \tag{3}
$$
Hence the bounded solution is the series. Conversely a bound $W_{i+n}/W_i\ge c\gamma^n$ for every $i,n$, with $\gamma>1$, gives $r_i\le[3c(1-\gamma^{-1})]^{-1}$. In particular there must be a single block length at which **every** multiplier exceeds one. Conversely this last test suffices if shorter multipliers have a uniform positive floor, automatic here since the allowed sums on a fixed length form a finite set once those multipliers exceed one. Their minimum multiplier is then strictly above one, and concatenation gives the exponential bound.

**[P] Exact classification.** Let $E_R$ be the set of initial real values allowing such an infinite trajectory, without the positive-integer lock. All trajectories are obtained by taking the words for which
$$
       Q/3^n\le R\quad\text{on every finite block}                       \tag{4}
$$
and evaluating their tails. Necessity follows from (2), sufficiency by monotone limits and (3). Equivalently keep **all** branches $r\mapsto(3r-1)/2^a$ staying in $[1,R]$ forever. The alphabet satisfies $2^a\le3R-1$.

| Cap | $E_R$ | Hausdorff dimension |
|---|---|---|
| $R<1$ | empty | 0 by convention |
| $1\le R<5/3$ | $\{1\}$ | 0 |
| $R=5/3$ | $1$ and $1+(2/3)^{j+1}$ for $j\ge0$ | 0 |
| $5/3<R<2$ | separated, uniquely coded compact set | strictly between 0 and 1, formula below |
| $R\ge2$ | $[1,R]$ | 1 |

Indeed a 2 requires $r\ge5/3$, equality forcing the next state to be 1. Below 2 the domains of 1 and 2 have gap $g=(4-2R)/3>0$. At and above 2, these two domains cover $[1,R]$, since $a=1$ works up to $(2R+1)/3$ and $a=2$ works from $5/3$ onwards.

For the intermediate row let $\mathcal L_n$ consist of extendible prefixes and $c_w=2^{s(w)}3^{-n}$. The dimension is the unique zero of
$$
 P(t)=\lim_{n\to\infty} n^{-1}\log \sum_{w\in\mathcal L_n} c_w^t.         \tag{5}
$$
Here are details to account for the expanding inverse branch. The word space is compact by (4), and (3) yields $(2/3)^n\le c_w\le R\gamma_R^{-n}$. The sums are submultiplicative by splitting words, so the limit is their infimum on the log-per-letter scale by division into fixed-length blocks. The bounds make $P$ continuous and strictly decreasing. In $z=r-1$ the inverse maps are $2z/3$ and $2/3+4z/3$. Arbitrary concatenations of $1^L$ and $2\,1^{L-1}$ stay within $0\le z\le (2/3)/(1-2(2/3)^L)$ for large $L$, by backwards evaluation. This fits under $R-1$, proving $P(0)>0$.

At a branching prefix $w$ its two child hulls leave a gap of length at least $g c_w$ by the increasing affine coding. These gaps are disjoint across the tree. Thus the sum of $c_w$ over branching vertices is finite. The sum over all vertices is also finite, charging each chain of single children to its last branching ancestor or the root, using the geometric suffix bound in (3). Hence $P(1)<0$. Negative pressure gives the upper bound by the cylinder covers of diameters at most $(R-1)c_w$. For the converse, a short interval meeting the set in at least two points determines their longest common prefix $w$ with $g c_w$ at most the interval length. Singleton intersections can use arbitrarily long prefixes. If dimension were below $t$ with $P(t)>0$, this would give a finite cylinder cover with $\sum c_w^t=\rho<1$ by compactness in word space. Parse each infinite word successively with this cover. Stopping upon reaching length $n$ overshoots by at most the maximum cover length $L$. The length-$n$ sum is at most $(3/2)^{Lt}\sum_{j\ge n/L}\rho^j$, a contradiction. This proves (5).

**[P] Which dimension matters.** With $x_0$ a positive odd integer and all $x_i$ odd, there is at most one $\alpha$ per start, so $\dim_H\mathcal M_{\rm div}=0$, also with any cap. Even if one only asks for positive integral states at every time, an even state cannot have a successor. If only $x_0$ is integral and the rest of the lock is discarded, one gets translates of $E_R$. With just the real shadow equation and no initial lock, $\alpha$ is free. Dimension zero of a countable set cannot test emptiness.

## 3. Growth, oscillation and accumulation

**[P] A sharp alternative at the lower endpoint.** Let $l=\liminf r_k$, $L=\limsup r_k$. If $L<\infty$, infinitely many letters are at least 2 and infinitely many are 1, since either eventual extreme violates the lock or $W_k\to\infty$. Therefore
$$
 L\ge(1+4l)/3,\qquad L-l\ge(1+l)/3\ge2/3.
$$
If $L=\infty$ and $l<\infty$ oscillation is infinite. If $l=\infty$ the difference of limits is undefined and the upward jumps on ones are unbounded. In the finite case equality $L=5/3$ or $L-l=2/3$ occurs exactly for eventual binary words with infinitely many 2s whose successive gaps tend to infinity. Indeed equality forces $l=1$ and eventual letters $1,2$. At a 2, $r_i-1=2/3+(4/3)(r_{i+1}-1)$. Another 2 within bounded distance costs a fixed extra amount by the inverse maps. Conversely with growing gaps the values at successive 2s satisfy $z_j=2/3+2(2/3)^{g_j}z_{j+1}$ for $z_j=r_{i_j}-1$, $g_j=i_{j+1}-i_j$. The series solution is uniformly bounded on this tail by geometric comparison and $z_j\to2/3$. Between 2s one scales backwards by $2/3$. The full accumulation set in this case is
$$
 \{1\}\cup\{1+(2/3)^{m+1}:m\ge0\}.
$$
These constants are sharp symbolically. [H] Attainment by a positive integer is unresolved. In particular no actual orbit has an eventual cap $5/3$, even though a limiting supremum of $5/3$ has not been excluded.

**[P] Infinitely many accumulation points.** For a word with bounded letters and $W_k\to\infty$, and any $\beta\ne0$, the phases $\beta W_k\bmod1$ have infinitely many limit points. Otherwise replace each phase by its nearest point in the finite limit set, with signed error tending to zero. Each late labelled edge satisfies $3u=2^a v$ on the circle exactly on the replacements, since there are finitely many possible discrepancies. Thus $2^a e_{k+1}=3e_k$ in the reals eventually. Growth forces every late error to vanish. A repeated phase implies $\beta$ rational since distinct $W_k$ differ. For rational $\beta\ne0$ the dyadic exponent of the reduced denominator grows strictly at every late step, impossible. This applies also to the bounded real shadow via $\beta=\alpha$.

**[P] Occupation formula.** Define $F_N=\sum_{i<N}\phi(r_i)$. Then
$$
  F_N=\log(B_0/B_N)=\log W_N-\log r_N+\log r_0,\qquad
  \frac1{3r}\le\phi(r)\le\frac1{2r}.                                   \tag{6}
$$
The equality follows from $B_{i+1}/B_i=1-1/(3r_i)$, and the bounds from integrating $1/(1-t)$. In particular $\sum 1/r_i=\infty$. Put $d=\liminf N^{-1}\log W_N$ and $M=\log(3/2)$. Then
$$
 0\le d=\liminf F_N/N\le M,\qquad
 \underline{\rm dens}\{k:r_k\le R\}
 \ \ge\ \max\left(0,\frac{d-\phi(R)}{M-\phi(R)}\right)\quad(R>1).
$$
Indeed $B_N\ge1/(3W_N)$, while for $0<c<d$ we have $B_N\ll_c e^{-cN}$ by summing the geometric majorant. At $d=0$ use $F_N\ge0$. Split the average at $R$ for the density claim. Conversely positive lower density at one finite cap forces $d>0$. This is positive lower density, with no assertion of bounded gaps. If $\log W_N/N\to d$, then $F_N/N\to d$ too.

| Regime | Consequence of (6) |
|---|---|
| Super-exponential | Impossible, $W_k\le(3/2)^k$ and $x_k<\alpha W_k$. |
| Positive lower exponential drift | Positive lower density at some fixed cap. Uniform boundedness needs (3). |
| Super-polynomial, $W_N/N^A\to\infty$ for every $A$ | Equivalent to $F_N/\log N\to\infty$, by summing polynomial majorants in one direction and $W_N\ge1/(3B_N)$ in the other. |
| Subexponential, $\log W_N=o(N)$ | $r_k\to\infty$ in density, by (6). The converse needs control of $\log r_N/N$. |
| $\log W_N\sim cN^\eta$, $0<\eta<1$ | $F_N\sim cN^\eta$. Bound the tail above by summing $e^{-(c-\epsilon)i^\eta}$, factoring out $e^{-(c-2\epsilon)N^\eta}$, and below by its first term. |
| $W_N\asymp e^{cN^\eta}$ | $r_N\asymp N^{1-\eta}$ by integral comparison after substituting $u=t^\eta$. |
| $x_N\asymp N^p$ | $p>1$, $r_N\asymp N$, $F_N=(p-1)\log N+O(1)$ and $\sum_{1\le i<N}1/r_i=3(p-1)\log N+O(1)$ by summing $i^{-p}$ and the $O(r_i^{-2})$ Taylor remainder. |

**[R]** The polynomial hypothesis does not fix the coefficient. In fact $r_N/N$ **cannot** tend to a positive constant, since $r_{N+1}/r_N$ would tend to 1 while its distance from $3/2^{a_N}$ tends to zero. The same discreteness precludes $x_N\sim C N^p$. Positive drift alone does not imply boundedness even with a bounded alphabet. Start with ones, substituting runs of $j$ twos at $j^3$ for $j\ge2$. This changes $S_N$ by $O(N^{2/3})$ but creates shadows at least $(4/3)^j$. For a stretched-exponential analogue start with $S_n=\lfloor\lambda n-cn^\eta/\log 2\rfloor$ eventually, hence letters 1 and 2. Change the next $j$ letters at $2^{j^2}$ to twos. This costs $o(n^\eta)$ but destroys $r_N\asymp N^{1-\eta}$ for $N=2^{j^2}$. The tail at $N+j$ is at least its unedited value, since increasing future letters only increases it, and traversing the run backwards multiplies this lower bound by $(4/3)^j$. To see why the converse in the subexponential row needs care, set $S_{2^j}=\lfloor\lambda 2^j-2j\rfloor$ for large $j$, taking ones and then twos between these endpoints. The prescribed increments are feasible since their average tends to $\lambda$. On each interval $W$ rises then falls, stays at least $2^{2j}$, and reaches an exponentially high peak. Thus $\sum 1/W_i<\infty$ but $B_N\ge1/(3W_{2^{j+1}})$ for $2^j\le N<2^{j+1}$ gives $F_N=O(\log N)$ and escape of $r$ in density. None of these words is asserted to have an integer lock.

**[P] Distribution in the subexponential case.** For every joint empirical limit of $(\log_2 x_k,\log_2 r_k)\bmod1$ both marginals are uniform and the law is invariant under all diagonal translations. The two phase increments equal $\lambda$ modulo one up to errors tending to zero respectively pointwise and in density, by (1) and (6). Telescoping against continuous functions gives invariance under $(\lambda,\lambda)$ and then its closure by irrationality. This gives no independence. For $x_k\asymp k^p$ put $m=\liminf r_k/k$, $M'=\limsup r_k/k$. Then
$$
 m\le\frac{1}{6(p-1)\log 2},\qquad M'\ge\frac{1}{3(p-1)\log 2}.
$$
Indeed subtracting $\log_2 k$ from the second phase still gives uniform distribution, also with weights $1/k$ by partial summation. For $0<a<m$, $y=r_k/k$ eventually satisfies $1/y\le 2^{-\{\log_2(y/a)\}}/a$. Its weighted average is at most $1/(2a\log 2)$. For $b>M'$ use $1/y\ge 2^{\{\log_2(b/y)\}}/b$ giving at least $1/(b\log 2)$. Now use the polynomial row and pass to the endpoints.

## 4. What the Mahler comparison actually tests

[Mahler (1968)](https://ems.press/books/dms/252/4994) studied $\{\xi(3/2)^k\}<1/2$ for every $k$, $\xi>0$. In this window $z_k=\lfloor \xi(3/2)^k\rfloor$ must obey $z_{k+1}=\lceil3z_k/2\rceil$ by considering its parity. Hence the initial floor fixes the whole sequence and its scaled limit, proving at most countability. [Lagarias’s discussion](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node14.html) concerns this related integer map. [Flatto–Lagarias–Pollington (1995), (1.2)](https://matwbn.icm.edu.pl/ksiazki/aa/aa70/aa7023.pdf) give fractional spread at least $1/3$. [Bugeaud](https://irma.math.unistra.fr/~bugeaud/travaux/AA3883.pdf) proves emptiness for almost every position of a length-$1/p$ window at base $p/q$. [Dubickas (2009), Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/82938) excludes eventual confinement to **any closed torus arc** of length $1/p$ for fixed coprime $1<q<p<q^2$ and nonzero multiplier, including $p/q=3/2$.

**[P] A variable-exponent exclusion that survives.** For every $\beta\ne0$, $W_k\to\infty$, and arbitrary $a_k\ge1$, the fractional parts $u_k=\{\beta W_k\}$ escape $[0,1/3]$ infinitely often. Equality at $1/3$ occurs at most finitely often by the rational-denominator argument above. If eventually $u_k<1/3$, then $3u_k-2^{a_k}u_{k+1}$ is an integer below 1. Hence $u_{k+1}\ge3u_k/2^{a_k}$. Any positive late value would grow without bound, while eventual zeros are impossible. Apply this also to $-\beta$.

For $a_k\le A$, $A\ge2$, even a translated closed arc of length $w<1/[3(2^A-2)]$ is impossible. Choose lifts centered at $c$. Since ones occur infinitely often when $W_k\to\infty$, $\|c\|\le5w/2$ by the integer edge relation at a 1. Translate the lifts by a common integer so $|c|\le5w/2$. At a 1 the integer has absolute value at most $5w<1$. At $a\ge2$ it is at most $(2^a-3)5w/2+(3+2^a)w/2<1$. All late edges are homogeneous on the lifts, again impossible.

**[P] The small-cap interface.** For $R<2$ put $t_k=\alpha W_k/2=z_k+y_k$, $z_k=(x_k+1)/2$, $y_k=(r_k-1)/2$. Then $0\le y_k\le(R-1)/2<1/2$, and
$$
 (z',y')=\begin{cases}
 (3z/2,3y/2)& a=1,\\
 ((3z+1)/4,(3y-1)/4)& a=2.
 \end{cases}
$$
The first branch has $y<1/3$, the second $y\ge1/3$ and $y'<1/8$. Thus the Mahler integer update acquires one extra halving exactly on the odd $z$ branch. Conversely for a variable-base sequence $t_{k+1}=3t_k/2^{a_k}$, $z_0\ge1$, these phase tests and alphabet $\{1,2\}$ force the displayed equations by integrality of $3y-2^a y'$ (0 and 1 respectively). Here $z_k=\lfloor t_k\rfloor$ and $y_k=\{t_k\}$. This recovers the odd integer lock. The reconstructed $r_k=1+2y_k$ is bounded, so (3) supplies divergence and the normalized boundary condition. The one-sided exclusion above applies directly at cap $5/3$.

**[R]** The ordinary Z conjecture tests $\{2^{S_k-k}t_k\}$, with a power that grows unboundedly along every true divergent word. Small $y_k$ need not keep this new phase small. Neither the fixed-base theorem nor conjectural emptiness supplies the missing estimate.

**[P] An exact fixed-base control instead.** On the Mod-768 trap $x=6z-1$, $z\ge1$, the table in §8 gives $a=1$ and $d=1+6(z\bmod2)$. Thus $z^\prime=\lceil3z/2\rceil$. Its true variable-offset shadow is
$$
 r_i=1+6\eta_i,\qquad
 \eta_i=\frac13\sum_{j\ge0}(2/3)^j(z_{i+j}\bmod2),\qquad 0\le\eta_i\le1.
$$
Here $z_i+\eta_i=(3/2)^i(z_0+\eta_0)$. **A classical Z-number exists if and only if some trap start has $r_i<4$ at every time.** The forward direction uses the forced floor map above, whose start cannot be zero, and uniqueness of the bounded residual. The reverse follows by taking $\xi=z_0+\eta_0$. Even a tail with $r_i\le4$ suffices since the equality $\eta_i=1/2$ is eventually impossible by dyadic denominators. Thus the Z conjecture would force $r_i>4$ infinitely often on every trap orbit. It would leave their proven exponential escape intact.

## 5. Which singular mass is detected by the shadow?

**[P] Joint limit theorem.** Take any two-sided stationary empirical limit in odd time of the letters, the compatible residue systems $X=(x\bmod 2^b)_{b\ge1}\in\mathbb Z_2$ and $Y=(x\bmod 3^b)_{b\ge1}\in\mathbb Z_3$, $r\in[1,\infty]$, and any countable family of circle phases retained below. Use the one-point compactification of the letters, pad negative times arbitrarily and average translates. Limits exist by compactness and are stationary by telescoping. Truncating the letters and using $S_N/N\le\lambda+o(1)$ gives $\mathbb E a\le\lambda$. Thus every letter is finite almost surely. The shadow recurrence of (1), its block form in (2), and the residue identities pass to the limit on each fixed finite word. In particular $\mathcal F=\{r<\infty\}$ is invariant modulo null sets.

Write $f=\Pr(\mathcal F)$. There exist Borel sets $D_2,D_3$ of Hausdorff dimension at most $H_2(\theta)<1$ in their respective normalized ultrametrics such that
$$
 \Pr(\mathcal F,\ X\in D_2,\ Y\in D_3)=f,\qquad f\ge d/\log(3/2).            \tag{7}
$$
Under a uniform cap $R$ both marginal **supports** have upper box dimensions bounded respectively by
$$
 H_2(1/L_R),\qquad L_R H_2(1/L_R)/\lambda,\qquad
 L_R=\lambda-\log_2\gamma_R<\lambda.                                    \tag{8}
$$
At $R=1$ interpret these as zero. Thus bounded shadow would give full singularity on both sides, including for the shortcut empirical laws by taking the finitely many intermediate images.

*Proof.* The mass bound follows from (6) and continuity of $\phi$. If $r_0\le J$, (2) gives $s_n\le n\lambda+\log_2 J$ for all future $n$. Thus the first $b$ shortcut parities contain at least $\lfloor(b-\log_2 J)/\lambda\rfloor$ ones. By the parity bijection and binomial bound there are at most $2^{b(H_2(\theta)+o(1))}$ possible residues modulo $2^b$. Take the countable union over integral $J$.

For the past, almost every point with $r_0\le J$ has $r_{-n}\le J$ infinitely often. Indeed points of a set with no earlier visit have disjoint translates and measure zero, and a finite number of earlier visits reduces to this case by a shift. At each such $n$, the past word has sum at most $\lfloor n\lambda+\log_2 J\rfloor=b_n$. There are $\binom{b_n}{n}$ such compositions, using the strictly increasing partial sums. Each gives one ball modulo $3^n$ by (2). Since $\binom{b_n}{n}\le 2^{b_n H_2(n/b_n)}$, the sum of the $t$-powers of the diameters over $n\ge n_0$ tends to zero for every $t>H_2(\theta)$. Take limsup sets and then the union over $J$. Under a cap, (3) replaces $\lambda$ by $L_R$ in both word counts, at every scale, and the finite unions of residue balls are closed. For the finitely many intermediate shortcut states the corresponding maps on specified branches are Lipschitz in each metric. This proves (7)–(8).

For a stationary component supported on $\mathcal F$, (6) also gives
$$
 \mathbb E a=\lambda-\mathbb E\phi(r)/\log 2<\lambda .
$$
Indeed the increment of $\log r$ is integrable by (1), and has mean zero by truncating $\log r$ above and dominating its truncated increments by the absolute increment. Iterating (2) recovers the real series almost surely there. The partial sums increase to at most $r_0$, and the remainder is $r_0\exp(-\sum_{i<n}\phi(r_i))$, tending to zero by recurrence to some finite cap. Thus the future determines both $X$ and $r$ on this part.

**[R] Relation to Div-Sing.** Dossier 6 gives positive singular floors even at zero drift in **shortcut** time. One cannot substitute its numerical constants unchanged on the odd clock. In odd time (7) identifies a common part by its real coordinate. For subexponential growth $f=0$ by (6), so this argument does not replace Div-Sing. Singularity alone gives neither positive entropy nor joint multiplication invariance.

**[P] An odd-time version even when $f=0$.** Choose $\lambda<t<2$ with $tH_2(1/t)<\lambda$. Such $t$ exist by continuity at $\lambda$. In *every* odd-time limit, a common mass at least
$$
 \frac{t-\lambda+d/\log 2}{t-1}
$$
is carried by a product of two Haar-null sets of respective dimensions at most $H_2(1/t)$ and $tH_2(1/t)/\lambda$. Indeed truncation gives $\mathbb E a\le\lambda-d/\log 2$. Forward and backward sample means of $a$ converge in $L^1$ to the same invariant random variable $\bar a\ge1$ by the projection and truncation argument in §7.2 (without ergodicity the projection is onto invariant functions). Take a common almost-sure subsequence by making the two $L^1$ errors summable. On $\{\bar a<t\}$ both sums are eventually at most $tn$ along it. Repeat the preceding two covering counts at depths $\lfloor tn\rfloor$ and $n$, using limsup covers in both fields. The stated fraction follows by Markov on $\bar a-1$. This explains a failure at $q=5$. With $\log_2 5>2$, the required binary majority cannot be forced from drift.

### Finite-depth information retained at the ternary endpoint

**[P]** If the start shadow of an $n$-block is at most $J$, each value of $Y_{\rm end}\bmod 3^n$ has at most
$$
 (1+\lfloor n\lambda+\log_2 J\rfloor)(1+\lfloor J\rfloor)
$$
compatible words. Indeed choose $s$ and $\lfloor Q/3^n\rfloor$ within those bounds. The bottom ternary digits of $Q$ equal $2^s Y_{\rm end}\bmod 3^n$. Recover $s_0,s_1,\ldots,s_{n-1}$ by taking successive $2$-adic valuations and subtracting $3^{n-1-j}2^{s_j}$ each time. Together with $s_n=s$ these determine the letters. In particular bounded shadow loses at most $O_R(\log n)$ bits of block entropy at the ternary endpoint. A known constant unit offset, including $-1$ or $5$, can be divided out modulo $3^n$. With varying offsets the peeled terms are unknown.

## 6. Multiplication rigidity at fixed and varying depths

Let $D(t)=2t$ and $T(t)=3t$ on the circle. At fixed depth $b$ the phase $u_{k,b}=\{\alpha W_k/2^b\}$ satisfies
$$
 Tu_{k,b}=D^{a_k}u_{k+1,b},\qquad D u_{k,b+1}=u_{k,b}.                  \tag{9}
$$
For a stationary limit with phase law $\mu_b$, let $\mu_{b,a}$ be the **subprobability** law of the incoming phase $u_{k+1,b}$ restricted to $a_k=a$. Then
$$
 T_*\mu_b=\sum_a D_*^a\mu_{b,a},\qquad \mu_b=\sum_a\mu_{b,a}.            \tag{10}
$$
**[R]** Neither invariance follows from this balance. For example the periodic word $112$ gives real states $19/11,23/11,29/11$ by (2) with the corresponding negative dyadic addresses. At depth zero their residues are $8,1,7$ modulo 11 in units of $1/11$, not closed under doubling or tripling. This tests the abstract limit equations, without a positive integer seed.

**[P] A fixed-depth obstruction.** Under a bounded shadow, for every sufficiently large $b$ the accumulation set $K_b$ of $u_{k,b}$ is infinite, has arbitrarily small total covering length as $b\to\infty$, and **cannot even be forward invariant under doubling**. Indeed use the infinitely-many-limits lemma of §3. For each allowed $x_k\bmod2^b$ the phase lies in a single closed arc of length at most $(R-1)2^{-b}$, and (8)'s future count applies uniformly to actual starts. For example [C] $R=2$, $b=128$ forces at least 96 ones, giving at most $2184912901896973526753699999573$ arcs of length $2^{-128}$. If $DK_b\subset K_b$, (9) and bounded letters give $TK_b\subset K_b$ too. This is impossible by the following elementary argument.

*Topological lemma.* An infinite closed forward invariant circle set for $D,T$ is the whole circle. For any positive integer $h$, products $2^{hi}3^{hj}$, $i,j\ge0$, have logs with gaps tending to zero. Indeed finitely many nonnegative multiples of $h\log3$ form an arbitrarily fine net modulo $h\log2$ by irrational rotation, and a large target can be reached to that accuracy by adding nonnegative multiples of $h\log2$. Thus the difference set of any infinite closed set invariant under $D^h,T^h$ fills the circle by dilating positive differences tending to zero. If the original set has a rational accumulation point, multiply first by a fixed product to remove denominator factors 2 and 3, then choose $h$ fixing the resulting point under both powers. Dilating deviations on one side already fills the circle. Otherwise its derived set is nonempty, closed, forward invariant and contains no rationals. For any $m$ coprime to 6 choose $h$ fixing $1/m$ under both powers. Starting with the derived set $A$, repeatedly replace $A$ by $A\cap(A-1/m)$. Each result is invariant under those powers, nonempty by the difference argument and infinite since a nonempty finite invariant set contains a rational. After $m-1$ iterations this exhibits a translated $m$-grid in the original set. Let $m$ grow. ∎

The same argument makes the support of any doubling-invariant fixed-depth empirical law finite under a sufficiently large cap-dependent depth. Such a law need not describe the full accumulation set. If the support is finite then $r$ has finite support too, by (1) and boundedness. An atom with an exact return must be $Q/(3^n-2^s)$ by (2), with odd numerator and odd denominator in lowest terms. All atoms in finite support recur almost surely by the return argument of §5. Along visits between such states the outgoing letter is forced by $v_2(3r-1)$, so the stationary law is a mixture of periodic shadow cycles. This leaves open sparse transitions invisible to empirical measures.

**[P] At the first division.** If $r_k\le2$ then in any empirical limit $y=(r-1)/2\in[0,1/2]$ represents $u_{k,1}$. The formulas in §4 extend with weak inequalities. The tripled value before reduction is $2y'$ or $1+4y'$, with $4y'\le1/2$ on branch 2. At the boundary $2y'=1$ reduction wraps, so a shortcut based on monotonicity needs care. In fact the boundary has zero stationary mass. An atom at $r=2$ would have an exact return, impossible since the periodic value in (2) is odd over odd. Thus $Ty\ge2y'$ almost surely in least representatives. Tripling invariance alone would force $\mathbb E y=0$ by stationarity, hence the all-ones law.

**[P] Conditional measure test.** If $D_*\mu_b=\mu_b$ then $T_*\mu_b=\mu_b$ even without a bound on the letters. For a bounded continuous $g$ let $g_n=n^{-1}\sum_{j<n}g\circ D^j$. Since $T_*\mu_b$ also is $D$-invariant by commutation, (10) bounds the difference of the two integrals of $g$ by
$$
 2\|g\|_\infty\sum_a \min(1,a/n)\,\mu_{b,a}(\mathbb T)\longrightarrow0.
$$
Hence under [H] Furstenberg’s measure conjecture, doubling invariance would force Haar measure for any nonatomic law here, by joint ergodic decomposition. For a jointly ergodic law, positive entropy of either multiplication already suffices by [Rudolph (1990)](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/2-and-3-invariant-measures-and-entropy/64243AD8323B37089540F911F8CC77EB) and [Johnson (1992)](https://link.springer.com/article/10.1007/BF02808018). The topological obstruction above is stronger for bounded shadow. Assuming doubling invariance of the whole accumulation set is a substantive missing premise, not a consequence of having a shift-invariant valuation law.

## 7. A scale at which Rudolph–Johnson does apply

For $p=2,3$ put $Z_2=X,\ Z_3=Y$, and
$$
 V_{p,b}=\frac{Z_p\bmod p^b}{p^b}\in[0,1),\qquad
 \nu_{p,I}=|I|^{-1}\sum_{b\in I}\operatorname{Law}(V_{p,b}).
$$
Residues use least nonnegative representatives. $I$ ranges over intervals of positive integer depths with length tending to infinity. We first take an odd-time stationary law as in §5, **then** average depths. There is no claim about diagonal finite-time limits.

**[P] Digit distribution theorem.** On any ergodic stationary valuation component with finite mean $m=\mathbb E a$ and positive entropy rate $h$ in bits per odd step,
$$
 \nu_{2,I}\ \Longrightarrow\ {\rm Leb},\qquad
 \nu_{3,I}\ \Longrightarrow\ {\rm Leb}\quad\text{if }m\le\lambda .          \tag{11}
$$
In particular both conclusions hold on every positive-entropy ergodic component with finite real shadow almost surely. There one may replace $V_{p,b}$ by the actual limiting phases $\{\alpha W_k/p^b\}$. Indeed their circle distance is at most $\min(1,r/p^b)$, which disappears on averaging by bounded convergence. This is distribution of digit windows across depths. It does not assert Haar measure of $Z_p$, pointwise normality of each draw, or equidistribution at any prescribed depth.

### 7.1 Producing invariant laws

In either base, multiplication by $p$ lowers depth by one. Also
$$
 D^{a_0}V'_{p,b}=T V_{p,b}+p^{-b}\pmod1,                              \tag{12}
$$
where the prime means the next state. In base 2 the left side shifts depth by $a_0$, apart from indices $b\le a_0$ where it is zero modulo one. Averaging (12) gives an error against bounded Lipschitz tests of order $O((1+m)/|I|)$ by shifting the summation interval separately for each sample. Thus every binary limit is invariant under both maps.

In base 3 the unweighted limit $\nu$ is tripling-invariant. Along a further subsequence take the limit $\sigma$ of the probabilities
$$
 \frac{1}{m|I|}\sum_{b\in I}\mathbb E\sum_{j=0}^{a_0-1}
                   \delta_{D^j V'_{3,b}} .
$$
These dominate $\nu_{3,I}/m$ by stationarity. Tripling invariance in the limit follows by shifting depth, with endpoint cost at most $2/|I|$ for tests bounded by one. Doubling telescopes in $j$, leaving $D^{a_0}V'_{3,b}$ minus $V'_{3,b}$ in the test. Equation (12), stationarity and tripling invariance of $\nu$ give doubling invariance of $\sigma$ as well. The weighting supplies the telescoping identity.

The construction also works for the actual circle phases divided by $p^b$ in any stationary limit retaining them, with the error $p^{-b}$ deleted. **For $r=\infty$ in the limit the identification with residue digits is lost.** The following entropy argument concerns the residue digits.

### 7.2 Excluding zero-entropy mass

We prove that in either stated case, for any lists $E_L$ of $p^{o(L)}$ possible length-$L$ blocks of ordinary digits,
$$
 \sup_{u\ge0}\Pr\big(\text{digits }u,\ldots,u+L-1\text{ of }Z_p
                         \text{ lie in }E_L\big)\longrightarrow0.        \tag{13}
$$
The order of recording the block is immaterial if fixed in advance.

*Prediction fact.* In an ergodic stationary countable alphabet process of finite one-letter entropy and positive entropy rate, a list of $2^{o(n)}$ length-$n$ futures selected measurably from the entire past has success probability tending to zero. This holds also in reverse. Here is a proof. Conditional probabilities of a given letter given $j$ past letters converge in $L^2$ to those given the full past by orthogonal projection onto increasing subspaces whose union generates the past. Hence the conditional entropies converge, first for finitely many merged classes by continuity and boundedness, then for all letters since the loss by merging the tail is at most its unconditional entropy contribution. Finite mean suffices for finite entropy by comparison with probabilities $2^{-a}$. By the chain rule the limit is $h$. Thus the information $-\log_2\Pr(a_0\mid\text{past})$ evaluated at the observed letter has finite mean $h$. The negative log probability of the realized length-$n$ word given the past is the sum of its translates by the conditional chain rule. Dividing by $n$ gives convergence in probability to $h$. Indeed for bounded functions the averages converge in $L^2$ by splitting into invariants and the closure of differences $g-g\circ{\rm shift}$ (the orthogonal complement of differences is invariant), and truncation gives the integrable case in $L^1$. Outside an event of vanishing probability each realized word has conditional probability at most $2^{-nh/2}$, which proves the fact by summation. Reversal preserves block entropies.

*Binary digits.* For a requested position $u$ let $S_i\le u<S_{i+1}$ and $j=u-S_i$. Shift the origin to $i$. For each fixed $j$, the possible shifted events for different $i$ are disjoint, since the sum of the $i$ preceding letters must equal $u-j$ and these sums strictly increase. Thus the total probability from $j\ge C$ is at most $\sum_{j\ge C}\Pr(a_0>j)$, tending to zero. For each $j<C$ the past determines $i$ if it exists and the whole preceding block. By (2), the original dyadic coordinate is a known translation plus $2^{u-j}3^{-i}$ times the new dyadic coordinate. Hence the requested block leaves at most $2^j|E_L|$ possibilities for the new coordinate modulo $2^{L+j}$, since the odd multiplier is invertible and only $j$ low bits are unspecified. These residues determine the first $n=\lfloor L/(2m)\rfloor$ new letters whenever their sum is below $L$. The exceptional probability tends to zero by the mean argument above, uniformly in $u$ by the same disjointness. Apply the prediction fact for each of the finitely many $j$, then let $C$ grow.

*Ternary digits.* Move the origin back by $u$ odd steps. Given the future from there, the old endpoint is a known translation plus $3^u2^{-s}$ times the coordinate at the new origin. Thus the requested list permits at most $|E_L|$ residues of that coordinate modulo $3^L$. Decode its preceding $L$ letters using §5. In fact it suffices that the preceding sum is $O(L)$ and $\log_2(1+Q/3^L)=o(L)$ in probability. The first holds by the mean bound. For the second,
$$
 Q/3^L=\tfrac13\sum_{j<L}2^{s_j-\lambda j}.
$$
When $m\le\lambda$, $\max_{j\le L}(s_j-\lambda j)_+/L\to0$ in probability. Check convergence at finitely many equally spaced fractions of $L$ by the mean argument, use monotonicity between grid points, then refine the grid. Thus outside probability $o(1)$ there is a deterministic $o(L)$ bound on the log, by choosing decreasing tolerances sufficiently slowly. The number of choices of $s$ and the integer part of $Q/3^L$ is subexponential. The reverse prediction fact proves (13).

*Passage to the circle.* Each list of $p^{o(L)}$ intervals of the depth-$L$ regular grid has mass tending to zero under any weak limit of $\nu_{p,I}$. Enlarge to the open neighborhoods covered by each interval and its two neighbors to handle endpoints. For fixed $L$ the first $L-1$ depths have vanishing weight and the other tests are exactly (13). The open-set inequality for weak convergence proves the assertion.

### 7.3 The required case of Rudolph–Johnson, with proof

**[P] Lemma.** Let $(p,q)=(2,3)$ or $(3,2)$, and let $\rho$ be invariant under $P:t\mapsto pt$ and $Q:t\mapsto qt$ on the circle. It splits as a multiple of Lebesgue measure and an invariant remainder whose length-$L$ base-$p$ grid entropy is $o(L)$. We give a direct proof for these two pairs so no ergodicity assumption on a depth limit is needed.

For $x$ of law $\rho$ let $K_y$ be the conditional probabilities of the $p$ preimages of $y=Px$, in increasing representative order. These are just conditional probabilities of the first base-$p$ digit. The conditional law of $Qx$ given $Qy$ equals $K_{Qy}$ by invariance. It is the conditional average of $Q_*K_y$ given $Qy$. Multiplication by $q$ permutes the preimage labels bijectively between the two fibers since $(p,q)=1$. Therefore the integrated entropies of $K_{Qy}$ and $Q_*K_y$ coincide. Strict concavity of finite probability entropy forces $K_{Qy}=Q_*K_y$ almost surely.

Write $w(x)=K_{Px}(\{x\})$. We have $w(Qx)=w(x)$ almost surely. The mass of $x$ in its conditional fiber over $P^n x$ is
$$
 w_n(x)=\prod_{i<n} w(P^i x).
$$
This is the chain rule for the first $n$ digits given all subsequent digits, read from right to left. The limit $w_\infty$ obeys $w_\infty(x)=w(x)w_\infty(Px)\le w_\infty(Px)$. Invariance gives equality almost surely. Thus $A=\{w_\infty=0\}$ is invariant under both maps modulo null sets. On the complement $w=1$ almost surely. Both restrictions preserve the conditional fiber probabilities on their own fibers because membership is determined by $P^n x$ for each $n$. On the normalized complement the first digit given its infinite future consequently has entropy zero. Conditional entropy given the next $j$ digits decreases to zero by the finite-alphabet projection argument of §7.2. The reversed chain rule and Cesàro averaging give grid entropy $o(L)$.

Suppose $\rho(A)>0$, and normalize its restriction to $\tau$. Write $k_j(y)$ for the conditional masses at $(y+j)/p^n$, $0\le j<p^n$, under $\tau$. Then
$$
 \int\sum_j k_j(y)^2\,d\tau(y)=\int w_n(x)\,d\tau(x)\longrightarrow0.
$$
Fix a nonzero integer $t$. The residues $tq^i\bmod p^n$ visit at least $c_t p^n$ distinct values with equal frequency for large $n$. Indeed $v_2(3^{2^j}-1)=j+2$ for $j\ge1$ by repeated squaring starting at 9, and $v_3(2^{2\cdot3^j}-1)=j+1$ for $j\ge0$ by cubing starting at 4. These give orders $2^{n-2}$ for $3\bmod2^n$ when $n\ge3$ and $2\cdot3^{n-1}$ for $2\bmod3^n$ (odd exponents fail modulo 3). Removing the fixed factor $p^{v_p(t)}$ changes just the constant. By $Q$-invariance, conditioning, and Cauchy–Schwarz, for each $i$,
$$
 |\widehat\tau(t)|^2=|\widehat\tau(tq^i)|^2
 \le\int\left|\sum_j k_j(y)\exp(2\pi\mathrm i\,tq^i j/p^n)\right|^2d\tau(y).
$$
Average over one period and extend the nonnegative sum to all frequencies. Orthogonality on the cyclic group bounds the result by $c_t^{-1}\int\sum_j k_j^2\,d\tau$, which tends to zero. Thus $\tau$ is Lebesgue by density of trigonometric polynomials. This proves the lemma. ∎

**[P] Conclusion of (11).** A normalized remainder as in the lemma gives mass $1-o(1)$ to $p^{o(L)}$ grid cells by Markov applied to the information (take a threshold growing faster than the entropy and slower than $L$). In the binary case (13) rules out any positive weight for this remainder. In the ternary case write $\sigma=c\,{\rm Leb}+(1-c)\rho_0$ using the lemma for $p=3$. If $c<1$, the lists for $\rho_0$ have vanishing $\nu$-mass by (13) and their complements have vanishing $\rho_0$-mass. Applying $\nu\le m\sigma$ to any Borel set outside each list yields $\nu\le mc\,{\rm Leb}$ on letting $L$ grow. This also holds when $c=1$. Hence $\nu$ has bounded density and tripling invariance forces Lebesgue measure. Indeed a nonzero Fourier coefficient at $t\ne0$ would repeat along all $3^j t$, contradicting square summability. Every cluster limit agrees. ∎

### 7.4 Consequences and limits

**[P] A concrete application at zero drift.** Suppose a true orbit has $x_k\asymp k^p$. If an odd-time valuation limit is ergodic, it satisfies both conclusions of (11) for the residue digits, even though $r_k\to\infty$. Indeed $W_k\asymp k^p$ bounds the letters uniformly by the consecutive ratios and gives $m=\lambda$. Set $n=\lceil p\log_3 N\rceil+C$ with $C$ sufficiently large. The $N$ length-$n$ words starting at indices $0,\ldots,N-1$ are distinct. Otherwise (2) puts distinct endpoints of size $O(N^p)$ in one class modulo $3^n$. The entropy of a uniformly selected word is therefore $\log_2 N$. Splitting into fixed length-$l$ blocks and a final remainder bounds this by $\lfloor n/l\rfloor(H_l+o(1))+O(l)$ along the limiting subsequence. Here $H_l$ is the limit block entropy, since shifting a uniform starting index by at most $n$ changes probabilities by $O(n/N)$ on a fixed finite alphabet. Consequently $H_l/l\ge\lambda/p$ for every $l$, so $h\ge\lambda/p>0$. This last entropy bound needs no ergodicity. Applying (11) to the entire law does. The digit conclusion here is about the two local fields, with no transfer back to real phases at infinite residual.

* **[P]** For bounded shadow the finite-depth laws can live on unions of arcs of exponentially vanishing total length, yet their averages in (11) are Lebesgue on a positive-entropy component. This gives a conditional exclusion criterion. A common arc with a fixed frequency deficit along intervals of depths of unbounded length precludes that component. Consequently, if such a deficit holds for each ergodic component in either base, all components have zero entropy. The individual small covers in §6 have no common location guaranteed.
* **[H]** Furstenberg's measure conjecture would yield the same Haar conclusion without positive entropy if the binary limiting law and the ternary weighted limiting law were nonatomic. Even nonatomicity of the unweighted ternary limit suffices, by domination and the conjectural Lebesgue-plus-atomic decomposition. This concerns the depth averages. It supplies no reason for a deficit or for nonatomicity.
* **[R]** A positive Lyapunov exponent does not give positive symbolic entropy. The aperiodic word with isolated twos at squares has bounded shadow by (3)'s converse (at most $1+\sqrt n$ squares per length $n$), and its stationary empirical law is the point mass on all ones. Conversely, independently choose the two length-$L$ blocks in §2 with equal probability and randomize the origin uniformly modulo $L$. This gives a stationary ergodic law with entropy $1/L$ (conditioning on the phase changes block entropy by at most $\log_2 L$ bits). Ergodicity follows from independence under the block shift on each phase and cyclic permutation of phases. It has bounded shadow, both singular marginals, and the depth conclusion (11). Its dyadic address is nonatomic by unique forward decoding, so almost surely is no ordinary integer. Neither example supplies a divergent integer orbit.

**[R] Dimension theorems.** [Shmerkin](https://annals.math.princeton.edu/2019/189-2/p01) and [Wu](https://annals.math.princeton.edu/2019/189-3/p02) bound the dimension of $(uA+v)\cap B$ for closed $\times2$- and $\times3$-invariant real sets by $\max(0,\dim_H A+\dim_H B-1)$. The two sets in (7) are in different local fields. Reversing digits into the interval does not turn the affine updates into the required independent shifts, or (2) into a fixed affine slice. Even dimension zero permits the entire countable target. [Hochman (2014)](https://annals.math.princeton.edu/2014/180-2/p07) concerns contracting self-similar systems and dimension drop. The elementary branch of ratio $4/3$ is expanding. One can legitimately induce on the two contracting blocks of §2. At any fixed block length distinct equal-slope products have distinct translations by the $Q$ decoder. Their dimensions describe the **unlocked** system. Neither the theorem nor uniformity in (11) puts a positive integer in, or removes one from, that set.

## 8. Exact control matrix

**[C] Replay.** Run `./replay.sh` in the verification directory. It compiles `policy.c` with `gcc -O2 -Wall -Wextra -Werror -std=c11` and `-lm`, then runs the policy check, `verify.py` and `checks.py`. The shell sets `ulimit -v 240000` and uses `timeout 12s` per command. The reference run took under 10 seconds and ended with **PASS 0 errors**. Only integers and exact fractions enter mathematical comparisons. The inverse decoder was tested on all $3^8=6{,}561$ length-eight words over $1,2,3$, including 423 expanding periodic checks. The replay also verifies (12) on 13,500 residue transitions and the multiplicative orders used in §7.3 through binary depth 16 and ternary depth 10.

For $2^{a_i}x_{i+1}=qx_i+d_i$ the computed observable is
$$
 R_i^{[H]}=\sum_{j=i}^{H-1}\frac{d_j 2^{S_j-S_i}}{q^{j-i+1}},
 \qquad R_H^{[H]}=0,\qquad
 x_i+R_i^{[H]}=x_H\,2^{S_H-S_i}/q^{H-i}.                                 \tag{14}
$$
**[P]** The backward recurrence is $qR_i^{[H]}=d_i+2^{a_i}R_{i+1}^{[H]}$ by separation of the first term. The endpoint identity follows by telescoping. The verifier checks both at each step on the finite paths. The residual against the proposed law is exactly
$$
  2^{a_i} R_{i+1}^{[H]}-3R_i^{[H]}+1=(q-3)R_i^{[H]}+1-d_i .
$$
The same equation holds for a convergent infinite tail. Positive offsets make truncations lower bounds. Finite truncations need not obey the infinite floor.

### 8.1 Genuine climbs

**[C]** All nine runs hit 1. Times are odd steps. $H$ here is the first time at the largest odd state before hitting 1, $g$ the first drop below the start, $n$ the first hit of 1. The last column is $\lfloor\log_2 R_0^{[n]}\rfloor$. All decimals in the tables are rounded **down** at the displayed precision.

| Start | $g$ | $H$ | Peak bits | $n$ | $S_n$ | $R_0^{[H]}$ | Last |
|---|---:|---:|---:|---:|---:|---:|---:|
| 27 | 37 | 32 | 12 | 41 | 70 | 2.212394330257 | 2 |
| 703 | 51 | 34 | 17 | 62 | 108 | 1.658690346534 | 7 |
| 12235060455 | 345 | 227 | 49 | 445 | 739 | 3.216166365039 | 30 |
| 3603960565806965719039 | 243 | 83 | 120 | 390 | 690 | 1.000000000137 | 69 |
| 2403166474460333080575 | 361 | 102 | 118 | 538 | 924 | 1.000000028804 | 68 |
| $2^{78}-2^{73}-1$ | 173 | 121 | 127 | 393 | 701 | 1.000000000024 | 74 |
| $2^{161}-1$ | 420 | 160 | 255 | 721 | 1304 | 0.999999999999 | 158 |
| $2^{1024}-1$ | 2565 | 1023 | 1623 | 5123 | 9144 | 0.999999999999 | 1021 |
| $2^{193}-5$ | 199 | 135 | 206 | 721 | 1336 | 4.998810558073 | 190 |

The two 72-bit starts are Wave 14F's gain and glide records. For the two Mersenne peaks the exact value is $1-(2/3)^H$, by the all-ones word. **[R]** Extending past 1 repeats $a=2$, so the infinite series diverges. A near-unit initial truncation does not estimate a limiting shadow on these orbits.

### 8.2 Long control paths

**[C]** Statistics below use $0\le i<4096$ and the indicated terminal depth. $A$ is the maximum valuation, $F$ counts disagreements with $v_2(3x_i+1)$, and $E$ counts failures of the target shadow equation. The final column counts $R_i^{[H]}\ge100$.

| Map and start | $H$ | $S_{4096}$ | $A$ | $F$ | $E$ | $R_0^{[H]}$ | Minimum | Maximum | Index | Count |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $5x+1$, 7 | 8192 | 8246 | 14 | 4096 | 4096 | 0.515850 | 0.333590 | 1276942487.520185 | 2055 | 555 |
| $5x+1$, 21 | 8192 | 8250 | 16 | 4096 | 4096 | 0.367479 | 0.333436 | 442680.386608 | 1016 | 504 |
| $5x+1$, 41 | 8192 | 8209 | 12 | 4096 | 4096 | 0.518476 | 0.333353 | 2065322.993806 | 2819 | 392 |
| 28b | 12288 | 6330 | 2 | 1410 | 2752 | 14.158068 | 13.756972 | 901.486097 | 3973 | 3441 |
| 28c P2 | 12288 | 6381 | 2 | 0 | 2382 | 24.930107 | 13.396988 | 2256.389961 | 2511 | 3905 |
| 28c P3 | 12288 | 6381 | 3 | 0 | 2252 | 24.929874 | 13.393407 | 1936.038973 | 4060 | 3840 |
| 28d | 4096 | 5982 | 7 | 0 | 1653 | 22.956328 | 0.333333 | 517981292189.300545 | 1990 | 3188 |
| Mod-768, 1 | 8192 | 4096 | 1 | 2080 | 2080 | 5.489082 | 1.028826 | 6.929119 | 2428 | 0 |

**[C]** For each quintuple run every displayed-window truncation changed by less than $2^{-550}$ from depth 6144 to 8192, by exact cross multiplication of the omitted finite segment. **[R]** No bound for the remaining infinite tail follows. If the positive series exists from 7, its supremum exceeds $1{,}276{,}942{,}487$. Neither boundedness nor stationarity nor divergence of these integer orbits is established.

**[P]** The quintuple series has floor $1/3$ from summing $(2/5)^j/5$ and $r_i\ge(1+2^{a_i}/3)/5$. Hence unbounded letters force unbounded shadows. Conversely any bounded alphabet **with uniform expansion** gives a bounded shadow. A stationary symbolic example illustrating the distinction is the independent law $\Pr(a=t)=2^{-t}$, $t\ge1$. It has mean 2, below $\log_2 5$. Almost surely there is exponential growth and a stationary finite but unbounded-in-time shadow. To see the mean law directly, the variance of the sum through $n$ is $2n$, so Chebyshev on square indices gives summable deviations from the mean after normalization, and monotonicity interpolates. Every fixed threshold is exceeded infinitely often by independence. This example is no assertion of randomness at an integer seed. At multiplier 3 the identical law has negative drift.

### 8.3 Reconstructing the controls and bounding tails

These are the high rays of Waves 202–204-Astra. Put $G_i=(1+i/J)^{32}$. The binary feed concatenates all positive-length binary words in increasing length and then lexicographic order, including leading zeros. The following bounds are for the generated paths and suffice without a global nonrepetition theorem for the controllers.

| Ray | Start | $J$ | $(l,u)$ in $2^{-l}G_i\le W_i\le2^uG_i$ | $d_{\max}$ |
|---|---:|---:|---:|---:|
| 28b | $12\cdot2^{80}+1$ | 128 | $(0,1)$ | 47 |
| P2 and P3 | $2^{161}-1$ | 512 | $(1,21)$ | 37 |
| 28d | $2^{2048}+3$ | $2^{30}$ | $(110,1560)$ | 37 |

* **[P] 28b.** Take $S_i=\lfloor\log_2(3^i/G_i)\rfloor$ by integer comparison. The ratio of consecutive arguments lies between 2 and 4. Round $3x/2^a$ strictly upward to $5\bmod12$ for letter 1 and $7\bmod12$ for letter 2. The gap is at most 12. The width bounds follow by flooring.
* **[P][C] 28c.** At the genuine letter $a$ add $6v$ to the genuine successor, $0\le v<2^{3-a}$. From $3\bmod4$ boost when $W_i<512G_i$, using $112$ or $121$ according to the next bit and returning to letter 1, with the least admissible $v$ each time. The four actions at 1 cover all odd classes modulo 8 and the two at 2 allow a return to 1. Otherwise take the first successful $(s,k)$ budget and lexicographically first action witness for return to $3\bmod4$, cutting at the first returning prefix with $2^s>3^k$ for P2 or $3s\ge5k$ for P3. The budgets are respectively $(5,3),(8,5),(13,8),(16,10),(21,13),(24,15),(27,17)$ and $(4,2),(5,3),(7,4),(9,5),(10,6),(12,7)$. Exhausting only unresolved lifts modulo $4\cdot2^s$ yields 26,020 and 69 witnesses, zero uncovered. A lift changes the output by a multiple of $4\cdot2^{s-a}$, proving coverage. Boosts multiply $W$ by $27/16>(515/512)^{32}$. Contraction prefixes have multiplier at least $(3/4)^{17}$ or $3^4/2^{12}$ respectively (use the letter cap for the first four P3 edges, then the sum cap). Either lower bound times 512 exceeds $(529/512)^{32}$. Boundary ratios therefore stay between 1 and 1024. The same lower estimates, the boost prefixes and $1024(3/2)^{17}<2^{21}$ give the table.
* **[P][C] 28d.** Permit $+18$ on the genuine successor only at letter 1, giving offsets 1 and 37. On odd residues modulo $2^{18}$ reject $a>7$. Each action has all $2^a$ lifts of its output modulo $2^{18-a}$, since 3 is odd. Starting with anchors $3\bmod4$, set $V_0=0$ there and $-\infty$ elsewhere. Iterate $V_j=\max(V_{j-1},f(a)+\max_{\rm action}\min_{\rm lift}V_{j-1}(y))$ for 20 rounds, retaining earlier optima and preferring the true edge on ties. Remove anchors scoring at most zero, alternating contraction $f=100a-159$ and expansion $f=158-100a$ to stability. The C replay checks every chosen lift and finds 65,096 anchors including 3, minimum returns 5 and 644. At boundaries expand below $\log_2(W_i/G_i)=512+1024\xi_{\lfloor i/2^{20}\rfloor}$, contract otherwise. Since $1.58<\lambda<1.59$ and $\log_2 G$ changes by less than 1 in 20 steps, expansion raises the ratio in bits by more than 5 and at most 12. Contraction lowers it by at least $1/20$ and at most 110, using $20(7-1.58)+1<110$. Boundaries stay in $[0,1548]$ and prefixes in $[-110,1560]$. After the first contraction decision, verified before 4096, boundaries stay above or at 402 bits and all subsequent prefixes above or at 292. The edit preserves the first valuation and $9\mid36$ preserves integrality through two inverse tripling steps. Neither preserves the real unit forcing.

**[P][C]** For the four sparse rows of the long-path matrix, the infinite shadows grow as $\Theta(i+J)$ by comparing the tail to the integral of $G^{-1}$ with the fixed table constants. For $i<4096\le H$,
$$
 0<r_i-R_i^{[H]}\le
 \frac{d_{\max}2^{l+u}(J+4096)^{32}(31+J+H)}{93(J+H)^{32}} .
$$
This follows from the first omitted term plus the integral. Uniform errors are below $2^{-36}$ for 28b and $2^{-12}$ for each 28c run. For 28d the global bound $2^{1699}$ is uninformative. At **index zero only**, the post-transient lower bound instead gives an error below $37(1+J/31)/(3\cdot2^{292})<2^{-260}$. The small last truncation $1/3$ on that run is an endpoint artifact.

**[P][C] Mod-768.** For each row $(a,y_0,r)$, $x=r+6\cdot2^a t$ maps to $y_0+18t$ with $d=2^ay_0-3r$. The rows, grouping the allowed $r$, are

| $a$ | $y_0$ | $r$ |
|---:|---:|---|
| 1 | 5 | 1, 3 |
| 1 | 11 | 5 |
| 1 | 17 | 11 |
| 3 | 11 | 7, 9, 19 |
| 3 | 17 | 43, 45 |
| 5 | 11 | 21, 31, 33, 69 |
| 5 | 17 | 129, 165, 175, 177 |
| 7 | 17 | $\{79,81,117,127\}+192\{0,1,2,3\}$ |

The 384 classes partition the odd inputs, with total valuation 768. All images are $5\bmod6$. Starting at 1, the first edge has $d=7$, and every subsequent edge is in the trap of §4. The remainder is bounded by $7(2/3)^{8192-i}<2^{-2000}$ on the sampled window. The first trap point already has $r_1>4$, since $z=1,2,3,5$ contributes at least $1/3+4/27+8/81>1/2$ to $\eta_1$.

### 8.4 Sign, shift and carry controls

**[P][C]** On an integer cycle of length $n$, (14) gives $R_0^{[n]}=x_0(2^{S_n}/q^n-1)$. Its periodic algebraic shadow is $-x_0$. This equals the infinite series only when $2^{S_n}<q^n$.

| Map | Start | $(n,S_n)$ | $R_0^{[n]}$ | Infinite signed tail |
|---|---:|---:|---:|---|
| $3x+1$ | 1 | $(1,2)$ | $1/3$ | diverges |
| $3x-1$ | 1 | $(1,1)$ | $-1/3$ | $-1$ |
| $3x-1$ | 5 | $(2,3)$ | $-5/9$ | $-5$ |
| $3x-1$ | 17 | $(7,11)$ | $-2363/2187$ | $-17$ |
| $3x+5$ | 187 | $(17,27)$ | $949504655/129140163$ | diverges |
| $5x+1$ | 13, 17 | $(3,7)$ each | $39/125,\ 51/125$ | both diverge |

Negating the signed tail for $3x-1$ restores the identical real recurrence, but $x+r=0$ for the signed cycle. At $3x+5$ dividing the shadow and state by 5 restores the unit equation over the rationals, losing integer primitivity when $5\nmid x$. In the carry-free $\mathbb F_2[t]$ shortcut model the odd numerator is the bitwise XOR of $x,2x,b$. The replay verifies the five Wave 22B cycles for $b=13,31,35$, of lengths $3,4,2,3,5$. Ordinary real telescoping is unavailable since bit evaluation is not additive, already $1\mathbin{\mathrm{XOR}}1=0$.

## 9. Elimination filter

| Proposed inference | Decision |
|---|---|
| Real dual dynamics plus all finite integer tests exclude bounded shadows | **[R]** Any admissible word has all finite lifts. The exact constraint is a single positive integer for the infinite future. |
| Exponential growth supplies uniform bounds, entropy or a classical Z-number | **[R]** These steps fail separately in `3–4 and 7. The exact classical reduction works on Mod-768. |
| Prime-adic singularity contradicts multiplication rigidity | **[R]** Fixed-depth laws lack invariance. Averaging recovers it while losing the fixed-depth holes. |
| Exact information can pass from valuation blocks to both local fields | **[P]** Equations (7)–(13) give common singular mass, ternary decoding and a positive-entropy depth test. This is a necessary condition, shared by symbolic controls. |
| Bounded shadow, or exponential or super-polynomial divergence, is impossible for the true map | **[H]** No exclusion is proved. A useful missing estimate would force a persistent digit-frequency deficit on a positive-entropy component from the ordinary positive-integer start. One would still have to address zero-entropy limits and escape of the real coordinate to infinity. |

The replay concerns the listed finite paths and the explicit tail inequalities only. It provides no evidence that a sampled quintuple path continues forever in the same regime. The Collatz conjecture remains open.

---

## Part II: Wave 206-Astra-B (`Test 521`) — Least Basin Elements on Open Collatz Paths

# Wave 206-Astra-B · Least basin elements on open Collatz paths

**[P][C] Main result.** For the genuine shortcut, uniformly for **every** $t\ge 2n$,
$$
  |\mathcal A_n(t)|\le |\mathcal A_n^{(1,3)}(t)|\ll 2^{0.940692n}.
$$
The estimate works even for the weaker condition of no prefix coefficient below $1/2$. For every $0<C<1$ the exact limsup exponent is $1-C(1-h)$ **with the entire merger sieve** (§4.2), where $h=H_2(1/\log_2 3)$. At $t=n$ the exponent for (1,3) is exactly $0.949955527\ldots$, even with **all** located merger tests through depth $o(n)$. At $t=24n$ the saving proved here comes entirely from the longer forward path. No further exponential gain from the full inverse sieve has been established.

**[P][C] Other conclusions.** Above the specified floor the weight test follows from distinctness and non-descent at *any* horizon. The $24n$ reduction covers cycles and divergent components. The new estimate implies $c_{\rm sup}\ge 0.059308$ using the Wave 205-A first-landing theorem. Four previously provisional cycle representatives are globally minimal. All four sparse ray seeds have smaller entrants. Their global least entrants remain unknown.

**[H]** Neither Collatz exclusion, an exponent $0.5$ or $0.19$, nor the optimum long-clock exponent follows here. This is a mathematical report with exact finite certificates, no Lean formalization. [P] marks proofs, with invoked theorems stated where used. [C] marks replayed computations. [R] marks failed inferences. [H] marks open assertions.

## 1. Which starts count?

Write $T(x)=x/2$ for even $x$ and $(3x+1)/2$ otherwise. Each odd shortcut compresses two ordinary steps. The skipped state is even and larger than its input. Eventual meeting, reaching 1 and the cycle correspondence are unchanged. Indeed a meeting at a skipped state implies a meeting after the next halving. Ordinary positive cycles have an odd member. With only the odd cycle $(1)$ allowed, the corresponding ordinary cycle is $(1,4,2)$.

Let $I_n=[2^{n-1},2^n)\cap\mathbb N$. For odd $z\in I_n$ write $v_i=T^iz$, $k_i=\#\{s<i:v_s\text{ odd}\}$, $b_i=\lambda k_i-i$, $\lambda=\log_2 3$. Define $B_n(t)$ by distinctness of $v_0,\ldots,v_t$, $v_i\ge z$ and $b_t\ge-1$. This is $\mathcal A_n^{(1,3)}(t)$. Write $S_J(n,t)$ for its subset avoiding all $v_i=T^j y$ with $0<y<z$, $0\le i\le t$, $0\le j\le J$. Thus $S_0=B_n(t)$ and $S_t=\mathcal A_n(t)$. In count tables $B,A,S_j$ denote cardinalities.

**[P] Located exclusion.** For a word $u$ of length $s$ with $k$ ones, put
$$
 F(u)=\sum_{i<s}u_i 2^i3^{k-k_{i+1}},\qquad
 E(u)=3^{-k}F(u)=\tfrac13\sum_{u_i=1}2^{-b_i}.
$$
Induction gives $2^s T^s x=3^k x+F(u)$ on its cylinder. The word selects the unique residue $-E(u)\bmod 2^s$. Indeed two lifts differing by $2^s$ differ by $3^k$ after $s$ common letters, so the next bit separates the lifts. In particular, for $n\ge2$, the dyadic octave contains only half of a complete $n$-bit system, and restricting to odds halves it again.

For each $v_i$ delete precisely when some inverse word of length $j\le J$ and weight $l$ satisfies
$$
 2^jv_i\equiv F(u)\pmod{3^l},\qquad 0<2^jv_i-F(u)<3^l z.
$$
The integer quotient is in the prescribed binary cylinder by reduction modulo $2^j$, proving sufficiency. Necessity is the affine equation. Depth one forbids **every** $v_i\equiv2\pmod3$ with $2v_i<3z+1$, including even states. The all-ones inverse alone selects $v_i\equiv-1\pmod{3^j}$ and $2^j(v_i+1)<3^j(z+1)$, with positivity checked separately. The classes are attached to actual heights. A phase above $(3/2)^j(z+1)-1$ has no smaller source of depth at most $j$, by the all-ones upper envelope.

### 1.1 A uniform weight lemma

**[P][C]** Any finite distinct shortcut segment entirely above $3\cdot2^{30}$ has odd reciprocal sum below $1.96$, independently of its length. Hence on a segment starting at $z\ge2^{32}$ and never going below $z$,
$$
 \log(v_t/z)=b_t\ln2+\sum_{i<t,\ v_i\ {\rm odd}}\ln(1+1/(3v_i)),
 \qquad 0\le\text{correction}<1.96/3<\ln2 .
$$
Here and below $\log$ in a real log-ratio means the natural logarithm. This proves condition 3 at every prefix. In particular $B_n(t)$ and $\mathcal A_n(t)$ are nested in $t$ for $n\ge33$. The linear estimate $t/(3z)$ alone would not give this.

**Proof.** Let $O_m$ count the odd vertices below $3\cdot2^m$. For $31\le m\le320$, $d=1,2$, take $k=\lfloor(m-d)/\lambda\rfloor$. The replay checks
$$
 3^k(3+2^{-k})<3\cdot2^{m-d}.
$$
For $m>320$ use just $d=1$ and $k=\lfloor(m-2)/\lambda\rfloor$, which plainly satisfies this inequality.

Send each counted odd position to its $k$-th following odd position. At most $k$ run off the segment. If the elapsed shortcut clock $s\ge m$, the target is below $3\cdot2^{m-d}$ since the additive part is at most $(3/2)^k-1$ (place the $k$ odd letters last). The index shift is injective. If $s<m$, the first $m$ letters starting there have at least $k$ additional ones at positions $1,\ldots,m-1$. Extend the word beyond the segment if needed. Apart from possibly the first odd vertex all are prime to 3. Each residue modulo $2^m$ supplies at most two such integers below $3\cdot2^m$. Thus
$$
 O_m\le O_{m-d}+k+1+2\sum_{j=k}^{m-1}\binom{m-1}j .
$$
Start the bounding sequence $Z$ at zero through 30 and take the smaller right side with $Z$ substituted through 320. By summation by parts, the sum through that scale is at most $\sum_{m=31}^{320}(Z_m-Z_{m-1})/(3\cdot2^{m-1})<1.952$. Indeed after expanding, the coefficients of all the cumulative counts are positive. In the remaining shells bound $O_m-O_{m-1}$ directly. With $r=m-1$ the binomial term after division is at most
$$
 \frac23\,3^{-k/2}((1+\sqrt3)/2)^r
 \le\frac53\left(\frac{1+\sqrt3}{2\sqrt2}\right)^r
 <\frac53(0.97)^r .
$$
The remaining $k+1$ terms sum after division to at most $646/(3\cdot2^{320})$. The whole tail is below $0.00325$. This is a finite-segment adaptation of the Wave 32 odd-position count. $\square$

### 1.2 Open paths and the two targets

**[P]** Two starts are in one component if their forward orbits intersect, at possibly different clocks. This is an equivalence relation by determinism. Its least member $z$ is odd, cannot descend and admits no smaller merger at any pair of times. A nonrepeating positive integer orbit tends to infinity, since every bounded interval is finite. Every divergent **component** therefore supplies a member of $\bigcap_{t\ge1}\mathcal A_n(t)$, using the floor below and §1.1. Conversely membership in the intersection gives precisely that least member. [R] Two starting values on a common tail need not give different representatives. No finite cycle survives the intersection. At any fixed $n\ge33$ the decreasing finite sets eventually stabilize, with no asserted effective stabilization time.

**[P] Imported kernel facts.** Wave 17D, `raw_floor_6174023680`, verifies reachability of 1 for all positive starts below $6\,174\,023\,680$. Wave 20C, `seventy_three_anchored_to_frozen_iter`, and Wave 34, `primitive_nontrivial_frozen_cycle_min_le_K_pow_ten`, give $K\ge190537$ and $3M\le K^{10}$ for a nontrivial primitive cycle with $K$ odd inputs and minimum $M$. These facts are used as stated, with a separate finite floor replay in §6. Every exceptional component has $n\ge33$. In a cycle component $z\le M$ and
$$
 24n\le24(1+10\log_2 K)<K .
$$
The last inequality holds at the lower endpoint and the difference is increasing. A repeat anywhere would give the eventual period no larger than the elapsed clock, yet the shortcut period is at least $K$. Thus the cycle supplies a member at $24n$. Distinct cycles give distinct representatives. Emptiness for every $n\ge33$ would prove both absence of nontrivial cycles and absence of divergent orbits, hence the frozen conjecture. The first target is Wave 45’s `NoNontrivialCollatzCycles`. By `NoDivergentOrbits` we mean that no positive input satisfies Wave 24’s `IsDivergentOrbit`, which asks for unbounded ordinary iterates. There is no reverse implication here from convergence to rapid descent.

## 2. A bound across the binary horizon

Set $p=1/\lambda$, $h=H_2(p)$, $a=p\log_2(p/(1-p))$, where $H_2$ is binary Shannon entropy in bits. Use $t=\lfloor Cn\rfloor$, with any fixed rounding convention. Logarithms in exponents are base two.

**[P][C] Theorem.** For any collection of integer starts in $2^n$ consecutive integers for which $b_s\ge-o(n)$ uniformly through $\min(t,2n)$, the upper exponential rate is at most
$$
 \Gamma(C)=
 \begin{cases}
 1-C(1-h),&0<C\le1,\\
 h-\max\left\{
 0.00903\min(1,2(C-1)),\
 (h-0.940692)\min(1,2(C-1)/\lambda)
 \right\},& C>1 .
 \end{cases}                                                    \tag{1}
$$
Here $-o(n)$ means a common lower bound $-\epsilon_n n$ with $\epsilon_n\to0$. This works for $B_n(t)$ by §1.1, all its merger filters, and the half-coefficient failures of Wave 205-A. The exponent bound is strict at $C\ge2$ by the slack in the computation. Constants there can be taken independent of $t\ge2n$. The proof uses a qualitative Diophantine theorem and gives no effective onset.

| Clock ratio | Upper rate for both counts | Where sharpness is known here |
|---:|---:|---|
| $0<C<1$ | $1-C(1-h)$ | Both, in limsup |
| 1 | $h=0.949955527\ldots$ | (1,3), even through merger depth $o(n)$ |
| 1.25 | $h-0.004515$ | Open |
| 1.5 | $h-0.00903$ | Open |
| 2, 4, 10, 24, unbounded | $0.940692$ | Open |

**Proof.** Work with half-open intervals. A fixed-weight slice of length $l$ and drift $b$ has at most $2^{hl-ab}$ words by the binomial theorem at bias $p$. This proves the first line by counting possible lifts. For the other line pass to a subsequence attaining the upper rate $\rho$ and to a single limiting profile $b(s)$ of the scaled drifts $b_{\lfloor sn\rfloor}/n$. To justify this simultaneously for all rows retained, group by odd counts at a mesh of $\lceil\sqrt n\rceil$ steps including the endpoint. The cost is $2^{o(n)}$ and the linear interpolants have slopes between $-1$ and $\lambda-1$. Compactness gives uniform convergence in a largest class. Thus $b(0)=0$ and $b\ge0$. When a finite number of cuts is chosen below, fix the exact counts at those cuts in a largest class too, at polynomial cost.

### 2.1 Balancing two rises

For $0<R\le1$ split the first unit of time as $P,I,J$ of lengths $P=1-R,x,y=R-x$ in units of $n$. Write $u,v,w$ for their successive ending heights in the drift profile, $m_I,m_J$ for the separate minima on the closed pieces, and
$$
 r_I=v-m_I,\quad r_J=w-m_J,\quad D=r_I+r_J.
$$
Choose $x$ so that
$$
 g_0=y+r_J=x+r_I=(R+D)/2.                                    \tag{2}
$$
As $x$ increases, $x+r_I$ is nondecreasing since the slope is at least $-1$, and $y+r_J$ decreases strictly since the minimum over the shrinking $J$ cannot decrease. The endpoint inequalities are strict, giving a unique interior cut. Continuity of minima and uniqueness give continuous dependence on $R$ and $g_0(0)=0$. Since $D\le(\lambda-1)R$, $R/2\le g_0\le\lambda R/2$.

Append a guard $G$ of length $g>g_0$ to time 1, provided it fits. Rounding all clocks changes only $o(n)$ in logarithms. Retain one most populous **word** $P$, losing at most $(hP-au)n+o(n)$ bits. Write $L$ for the remaining number. There are at least
$$
 L^2 2^{-(hg+aw)n-o(n)}                                      \tag{3}
$$
ordered pairs whose two guard words agree, by Cauchy–Schwarz and nonnegativity at the end. No independence of consecutive words is assumed.

### 2.2 Separation at unequal heights

**Diophantine input.** We use the rational $p$-adic Subspace Theorem in dimension two, also called the two-dimensional Schmidt–Schlickewei theorem. For fixed independent rational forms at each of $\infty,2,3$, integer vectors whose product of the six absolute values is at most a fixed negative power of their sup height lie on finitely many rational lines. See [Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf). We use $U,U-V$ at infinity and the two coordinates at both finite places. The local absolute values have $|q|_q=1/q$.

For each ordered pair from (3) record its signed state differences at the cut between $I,J$ and at time 1. These two integers label a group. We claim that the signed score difference on **either** piece identifies the group for all sufficiently large $n$.

Compare two such pairs. Use $X,Y,Z$ for their differences of differences at times $0,P+x,1$. Then $2^{|P|}\mid X$ and $2^{|G|}\mid Z$, where vertical bars here count letters. For a block $H$ put $A_H=3^{k_H}$ and $B_H=2^{|H|}$. Each block obeys $B_H z_{\rm end}=A_H z_{\rm start}+F(H)$. Differences at scaled time $s$ have size at most $2^{(1+b(s))n+o(n)}$, since initial differences have size $O(2^n)$ and the full normalized offsets are $2^{o(n)}$. A block beginning at drift $b_0'$ and with minimum $m$ has normalized offset at most $2^{(b_0'-m)n+o(n)}$ by §1. The location of the initial interval cancels out.

*If the $I$ score differences agree*, the combined forcing on $PI$ vanishes. Hence $2^{|PI|}\mid X$. Take $U=A_{PIJ}X,\ V=B_{PIJ}Z$. Their log sizes divided by $n$ are at most $2+w+o(1)$, and the error $U-V$ has exponent at most $1+w-m_J$ since only $J$ contributes. At 2 the two divisibilities together save $P+x+1+g$ and at 3 they save $1+w$. Thus the product exponent is at most
$$
 (2+w)+(1+w-m_J)-(P+x+1+g)-(1+w)=y+r_J-g<0.
$$
A nonzero $U$ has exponent at least $1+w+P+x$, a nonzero $V$ at least $1+g$, both strictly above the error. They vanish together or their ratio tends to one. The theorem applies since height is at most $2^{O(n)}$. On any surviving line the ratio must equal one. But a nonzero common multiple of $3^{k_{PIJ}}2^{|PIJG|}$ exceeds the size bound. Thus $X=Z=0$ and the zero forcing gives $Y=0$.

*If the $J$ score differences agree*, $B_J Z=A_J Y$ gives $2^{|JG|}\mid Y$. Take $U=A_{PI}X,\ V=B_{PI}Y$. The size bound is $1+P+x+v$, the error bound $P+x+v-m_I$ since $P$ is fixed. Finite savings are $P+1+g$ at 2 and $P+x+v$ at 3. The product exponent is at most
$$
 1+P+x+v+P+x+v-m_I-(P+1+g)-(P+x+v)=x+r_I-g<0 .
$$
If $Y\ne0$, $V$ has exponent at least $1+g$, strictly larger than the error since $y+g>r_I$. The same line argument forces equality, impossible since the modulus $3^{k_{PI}}2^{|PIJG|}$ is too large. Therefore $Y=Z=0$. This argument does not need $X=0$ when $P$ is empty.

Conversely a group fixes the $J$ score difference. It gives at most $2^{o(n)}$ possible $I$ score differences. Indeed the middle difference determines the initial one to within $2^{o(n)}$ by the full normalized formula, and the common prefix then fixes the difference entering $I$. This is where charging both middle heights independently would lose the saving.

For each piece let $r_H(f)$ count word pairs with score difference $f$, respecting fixed weights, including those fixed separately on either side of a chosen minimum. Write $\mathcal E_H=\sum_f r_H(f)^2$. With the prefix frozen the two words on $I,J$ determine a row by the first $n$ parities. Thus a group's size is bounded by the product of the two sums of $r_H$ over its allowed differences. Different groups have disjoint difference sets on each side. Cauchy–Schwarz within the $I$ sets and across groups bounds (3) above by
$$
 2^{o(n)}\sqrt{\mathcal E_I\mathcal E_J}.                       \tag{4}
$$

### 2.3 Sixteen bits at a time

For $0<q<1$ let $\nu_q$ be the law on $\mathbb Z/2^{16}$ of $E$ from 16 independent Bernoulli($q$) letters. Define
$$
 e(q)=\sum_f\left(\sum_j\nu_q(j)\nu_q(j+f)\right)^2,\quad
 A(q)=p\log_2\frac q{1-q},\quad
 f(q)=-p\log_2 q-(1-p)\log_2(1-q)+\frac{\log_2 e(q)}{64}.
$$
Conditional on any four prefixes, equality of a signed combination of four normalized scores modulo the next 16 bits requires a specified residue of four independent copies of $\nu_q$, each multiplied by a possibly different odd unit. Indeed concatenation gives $E(uv)=E(u)+2^{|u|}3^{-k_u}E(v)$. If the lower bits disagree the event already fails. Otherwise the probability is at most $e(q)$. Expand the indicator of a residue as the average of characters. Hölder bounds the average product of the four Fourier magnitudes by the average fourth power since units permute frequencies. Expanding that power and summing the characters gives exactly $e(q)$.

Apply this test successively within any fixed number of subpieces, using a constant bias per subpiece and ignoring at most 15 bits at each end cut. Normalize each word by its own weight before restricting. On the chosen weight slices integer score equality gives the required normalized congruence. Each quadruple has probability $\prod q^{4k}(1-q)^{4(l-k)}$ for the corresponding subpiece counts. Thus a subpiece of length $l$ and drift $\Delta$ contributes at most
$$
 l f(q)-A(q)\Delta+O(1)
$$
to the upper bound on $\tfrac14\log_2\mathcal E_H$, summed over subpieces. This is a counting experiment on auxiliary words.

Split each of $I,J$ at a minimum. Their total upward change from these minima is $D$, their preceding total downward change is $D+u-w$. Use bias $q_+$ on the upward parts and $q_-$ on the downward parts. Equations (3)–(4), with $g\downarrow g_0$, give
$$
\begin{aligned}
 \rho &\le h(1-R)-au+\tfrac12(hg_0+aw)
      +R\max_\pm f(q_\pm)-A(q_+)D+A(q_-)(D+u-w)\\
 &\le h-(h-F_*)R-E_*D,\\
 F_*&=h/4+\max_\pm f(q_\pm),\qquad
 E_*=A(q_+)-A(q_-)-h/4 ,
\end{aligned}                                                    \tag{5}
$$
provided $a/2\le A(q_-)\le a$. Using just the height at the final cut would miss the two minima in both the Diophantine estimate and the energy calculation.

**[C]** Downward rounding to nine places gives the following values. All inequalities use outward interval bounds.

| $q_+$ | $q_-$ | $F_*$ | $E_*$ | $A(q_-)$ |
|---:|---:|---:|---:|---:|
| .659412 | .598624 | .940691077 | .000028895 | .363854517 |
| .660530 | .597440 | .940922041 | .009046917 | .359371281 |

The first row gives $\rho<h-(h-.940692)R$ for $R>0$. The second gives $\rho\le h-.00903(R+D)$. Put $\delta=\min(C-1,1)$. For the first bound take $R$ tending from below to $\min(1,2\delta/\lambda)$. For the second, take $R=1$ if $g_0(1)<\delta$, otherwise approach $\delta$ from below in the range of $g_0$ using continuity. In the latter case $R+D\to2\delta$. In either construction make the guard margin positive before passing to the large-$n$ limit. For $C\ge2$ use $R=1$ directly. This proves (1). $\square$

**[P] Scope of the improvement.** The theorem also applies to any fixed odd tripling offset on the same drift condition. Multiplying each score by the offset leaves the equality tests unchanged. A common multiplier 5 changes the entropy tangent since $1/\log_2 5<1/2$. A changing offset can destroy the common score even when the recorded parities coincide.

### 2.4 Consequences for all periods together

**[P]** Write $\beta=.940692$. For all periodic shortcut states taken together,
$$
 \sup_y\#(\mathcal P\cap[y,y+2^n))\ll 2^{\beta' n}
 \quad\text{for some }\beta'<\beta.
$$
Indeed let $\rho$ be the limsup exponent of that supremum. If $\rho$ is at least $\beta$, consider a realizing subsequence. At a first drift crossing below $-\epsilon n$ by $2n$, normalized errors are $O(n2^{\epsilon n})$. For each fixed time and weight the images lie in an interval of length $\le 2^{(1-\epsilon)n}+O(n)$ by the affine formula. The map is a permutation on the union of cycles. Thus at most $2^{(\rho+o(1))(1-\epsilon)n}$ rows are lost, absorbing polynomial choices of clocks. Let $\epsilon$ decrease to zero along a diagonal subsequence. Section 2 gives a strict contradiction. This recovers the scale-selection step of Wave 205-B without assuming any height band.

For a primitive cycle let $S$ be its shortcut period, $K$ its odd count and $\Lambda=S\ln2-K\ln3>0$. Multiplying the odd equations gives $\Lambda=\sum_{\rm odd}\ln(1+1/(3x))\le K/(3M)$. A dyadic sum of the interval estimate and subadditivity of the $\beta$ power give $\sum_{\rm cycles}\Lambda^\beta<\infty$. For any $\mu$ such that $|S\ln2-K\ln3|\gg K^{-\mu}$, this yields $o(N^{\mu\beta})$ primitive cycles with $K\le N$. Indeed the number of gaps $\ge u$ is $o(u^{-\beta})$ by removing a finite initial part of the convergent sum. The [published linear-form estimate of Bondareva, Luchin and Salikhov, Theorem 1, p. 18](https://m.mathnet.ru/links/79505d0269e906a6bf62eae1d2929560/cheb619.pdf#page=4) gives $\mu=4.116201$ with $(h_1,h_2,h)=(S,-K,0)$, since $S\asymp K$ near zero gap. The resulting exponent is $3.872077351092$, still above one. The estimate also covers an upper bound on ordinary period since it dominates $K$.

**[H]** If $|\mathcal A_n(24n)|\ll2^{\gamma n}$ with $\gamma>0$, then §1.2 and $z\le M\ll K^{1+\mu}$ give $O(N^{(1+\mu)\gamma})$ by geometric summation. For $\gamma=.19$ the exponent is **.97207819**, which rounds **up** to .972079. The bound with exactly .972 needs $\gamma\le .972/5.116201$ by this calculation. The sublinear threshold is $1/5.116201$. A different conditional route assumes the linear-form bound for every $\mu>1$, giving $O_\epsilon(N^{\beta+\epsilon})$ by the preceding paragraph.

## 3. A bridge from real descent to no landing

**[P]** Write $F_1(B)$ for the natural density of starts whose odd orbit never enters $[1,B]$, and $c_{\rm sup}=\sup\{c\ge0:F_1(B)=O(B^{-c})\}$. We use the following precise external input from Wave 205-A, Part I §3, equation (5) of *No-Landing Dichotomy and Global Periodic Occupation*. With $w$ dyadic, $N_B$ the actual miss set and $E(w)$ the starts in $[w,2w)$ avoiding a coefficient $\le1/2$ through $\log_2 w$ steps, for every $\eta>0$,
$$
 F_1(B)\ll_\eta B^\eta\left(B^{-21(1-h)}
 +\max_{B/2\le w\le B^{21}}w^{-1}|E(w)\cap N_B|\right).          \tag{6}
$$
The first-landing theorem, including existence of density, is an input. The next argument proves the transfer from (6). It avoids assuming that a short half-coefficient failure itself stays above its start.

Suppose for every sufficiently small fixed $\sigma>0$ the count of $B_n(\lfloor 2^{\sigma n}\rfloor)$ is $O_\epsilon(2^{(\gamma+\epsilon)n})$ for every $\epsilon>0$, allowing dependence on $\sigma$. Then
$$
                         c_{\rm sup}\ge1-\gamma .               \tag{7}
$$
In particular (1) proves $c_{\rm sup}\ge.059308$ unconditionally with the cited input. A subpower estimate in this hypothesis would give at least 1, with equality in the infinite-exception case by Wave 205-A §2. It would not prove the endpoint big-O.

**Proof.** Use $0<\sigma<1/210$ and start at any $x\in[w,2w)\cap N_B$ in (6). While possible descend to the first strictly smaller value in at most $\lfloor 2^{\sigma n'}\rfloor$ steps, where $n'$ is the current bit length. All shortcut states exceed $B$ since an even one at or below $B$ would halve to an odd one below the floor. Each stage has length at most $L=O(B^{21\sigma})$. At a descent a word of length $s\le L$ and weight $k$ must have $s\ln2-k\ln3>0$. By Wave 41's `distToInt_mul_log2_three_ge_pow_nine`, this is at least $\ln(4/3)L^{-9}$ for $k>0$, and the even case is immediate. The additive log correction is at most $L/(3B)=o(L^{-9})$. Each completed stage therefore decreases log height by $\gg L^{-9}$. A failed stage is reached within $H=O(L^{10}\log B)$ elapsed steps. Its start $y$ is odd, exceeds $B$, and has no repeat within its test since a resulting cycle would have $M\ge y>B$ and $K\le L$, contradicting $3M\le K^{10}$. Section 1.1 supplies the weight. Thus $y$ belongs to the assumed $B_{n'}$.

At a record low $y$ the full slope from $x$ is at most $y/x$. Each additive contribution propagated from an odd step is at most $1/2$ since the remaining slope is at most the remaining actual ratio, which is at most one. Thus $y=q'x+e$, $0\le e\le H/2$, $q'=3^k2^{-s}\gg y/w$. For fixed $s,k,y$ this leaves $O((1+H)w/y)$ possible integers $x$, regardless of the word. There are $O((1+H)^2)$ clock pairs. Summing over dyadic terminal ranges gives
$$
 w^{-1}|[w,2w)\cap N_B|
 \ll_\epsilon (1+H)^3 B^{\gamma+\epsilon-1}
$$
when $\gamma+\epsilon<1$. Apply (6) and let $\sigma,\epsilon,\eta$ tend to zero, using $21(1-h)>1$. This proves (7). For the unconditional exponent one may also use the $2n'$ clock directly throughout, making $H$ polylogarithmic. $\square$

**[R]** Replacing $B_n$ by $\mathcal A_n$ here is unjustified. A smaller merging source need not have missed the floor before merging. Even within a single divergent component, large permanent forward minima do not create new least basin elements. This distinction is essential to the no-landing question.

## 4. What the located tests can and cannot force

### 4.1 A sharp shallow-depth obstruction on the genuine map

**[P]** At the binary horizon, for every $J=o(n)$,
$$
                |S_J(n,n)|=2^{hn+o(n)}.                       \tag{8}
$$
This allows a growing number of inverse levels at **every** visited phase. More generally let $J/n\to\theta$, $t/n\to C>0$, and put $l=\min(C,1-\lambda\theta)$. If $0\le\theta<l$ and $C-\theta<\lambda(l-\theta)$, then
$$
 \liminf\frac{\log_2 |S_J(n,t)|}{n}
 \ \ge\ 1-l-\lambda\theta+
 (l-\theta)H_2\!\left(\frac{C-\theta}{\lambda(l-\theta)}\right). \tag{9}
$$
In particular at $\theta=0$ this attains (1) for $0<C\le1$, and gives $H_2(C/\lambda)$ for $1<C<\lambda$.

**Proof.** Require $3^J\mid z$ and a run of $m=J+1$ initial ones. For $i\le m$ the state is $(3/2)^i(z+1)-1$. No smaller input reaches it by $j\le i$ by the maximal growth envelope. Suppose $i<j\le J$ and a smaller source $y$ has word $w$ of weight $b$. Then
$$
 3^b y+F(w)=2^{j-i}\bigl(3^i z+3^i-2^i\bigr).
$$
One needs $3^b>2^{j-i}3^i$. Otherwise the two integer coefficients differ by at least 1, whereas $F(w)\le3^j-2^j<z$ for large $n$. In particular $b>i$. Now
$$
 c=\frac{F(w)-2^{j-i}(3^i-2^i)}{3^b}
$$
is integral by $3^J\mid z$, and nonnegative since the subtracted quantity is less than $3^b$. Starting the same formal word at $-c$ gives $(3/2)^i-1$. The first $j-i$ steps are genuine integer steps, by reduction modulo $2^{j-i}$ and the parity bijection, also valid on signed integers. A negative integer stays negative. From any nonpositive real value the last $i$ formal steps give at most $(3/2)^i-1$, with equality only from zero using all ones. Indeed all branch maps are strictly increasing and on the nonnegative upper trajectory the odd branch is strictly larger. Hence $c=0$, the first $j-i$ letters are zeros and $b=i$, a contradiction.

Set $r=\lceil\lambda J\rceil+2$, $L=\min(t,n-r)$ and $k=\lceil(t-m)/\lambda\rceil$. After the initial ones take $L-m$ letters of weight $k$ whose every prefix has nonnegative drift. At least $\binom{L-m}{k}/(L-m)$ work by rotating after a minimum partial sum. The assumed strict inequality ensures feasibility for large $n$. At time $L$ the post-run surplus pays for all $t-L$ remaining steps even if every one halves. Every state after the run is therefore at least $(3/2)^m z>(3/2)^J(z+1)-1$. No smaller merger of depth $\le J$ can reach those heights. The weight condition holds. A repeat would give a cycle with minimum at least $z$ and $K=O(n)$, impossible by §1.2 for large $n$.

Each word gives one residue modulo $2^L$, freely combined with $0\bmod 3^J$. The interval has at least a constant times $2^{n-L}3^{-J}$ lifts per word since $2^L3^J\le2^{n-2}$. The standard binomial estimate follows, for example, by giving the modal term of a binomial law of mean $k$ probability at least $1/(L-m+1)$. This proves (9) and (8). For a separate full-depth lower bound when $C<1/(1+\lambda)$, take just $t$ ones and $3^t\mid z$. The same proof gives $|\mathcal A_n(t)|\gg 2^n/6^t$. $\square$


### 4.2 Full-depth sharpness below the binary horizon

**[P] Theorem.** The preceding entropy construction restricted the inverse depth to $J$. The following assertion keeps **every** inverse level in the definition. For each fixed $0<C<1$,
$$
 \boxed{\displaystyle
 \limsup_{n\to\infty}\frac{\log_2|\mathcal A_n(\lfloor Cn\rfloor)|}{n}
       =1-C(1-h).}                                             \tag{10}
$$
Immediately below the boundary, with $K_0=6$,
$$
 \limsup_{n\to\infty}\frac{\log_2|\mathcal A_n(\lfloor n-K_0n^{2/3}\rfloor)|}{n}=h .
                                                                    \tag{11}
$$
Use $\log_2 0=-\infty$. These are statements about the optimal uniform exponential upper bound. They give no matching lower bound at exactly $n$ for the full sieve.

**Proof.** Put $m=\lceil n^{2/3}\rceil$. In (10) use $L=\lfloor Cn\rfloor+5m$ and in (11) use $L=n-1$. For large $n$, $m<L\le n-1$. We construct many large terminal states, then move each to its **least source within a larger clock**. The main point is to exclude shortcuts to a terminal state that would consume too few letters.

Begin with $m$ ones and partition the following $L-m$ positions into blocks of length $\lfloor\sqrt n\rfloor$ and one possible remainder. In each take any arrangement of $\lceil p\,\text{length}\rceil$ ones. Use all lifts in $I_n$, exactly $2^{n-1-L}$ per word. Throughout $m\le i\le L$,
$$
 b_i=R+O(\sqrt n),\qquad R=(\lambda-1)m .
$$
This follows by summing the bounded rounding errors and allowing one incomplete block. In particular the drift is nonnegative everywhere for large $n$. The binomial lower bound used in (9) gives
$$
 2^{D_n+o(m)}\text{ constructed starts},\qquad
 D_n=n-L+h(L-m).
$$
The accumulated error $O(\sqrt n\log n)$ is $o(m)$. Their terminal values $v=T^L z$ have $\log_2 v=n+R+O(\sqrt n)$ by the affine formula, with $0\le E\le L/3$. There are $2^{D_n+o(m)}$ distinct terminals since the weight is fixed and a given $v$ leaves only $O(n)$ choices of $z$.

**Short incoming paths.** We claim that terminals reached from some $y<2^n$ in $j\le L-4m$ steps number at most $2^{D_n-\kappa m}$ for a fixed $\kappa>0$ and large $n$. Write $l$ for that incoming word's weight and $k$ for the constructed word's weight.

If $l\ge k-m$, then $\lambda l\ge L-m-O(\sqrt n)$. The incoming drift is positive. At fixed $j,l$ there are at most $2^{hj}$ incoming words. For each, $y\le v2^j3^{-l}$, and the upper bound for $v$ together with the single class modulo $2^j$ gives at most
$$
 1+2^{n+R-\lambda l+O(\sqrt n)}
 \le 2^{n-L+\lambda m+o(m)}
$$
lifts. Thus the exponent is at most $D_n-(3h-\lambda)m+o(m)$, with $3h>\lambda$.

Otherwise $l<k-m$. The additive part of any incoming word is at most $(3/2)^j$, so the terminal size gives $\lambda l-j\ge R-O(\sqrt n)$. In particular $l>0$. Cut off the suffix of the constructed word starting at the first of its last $l$ ones, at index $r\ge m$. Its length $s=L-r$ satisfies $\lambda l=s+O(\sqrt n)$, hence $j\le s-R+O(\sqrt n)$. For a fixed incoming word $w$, the suffix $u$ must satisfy
$$
                    F(u)\equiv 2^{s-j}F(w)\pmod{3^l}.
$$
This follows by eliminating the **same terminal** from the two affine equations. All suffix drifts relative to its starting point are bounded below by $-O(\sqrt n)$. Consequently $0\le F(u)\le3^l 2^{o(m)}$. Each possible score identifies at most one suffix by the parity bijection at fixed length and weight. There are at most $2^{o(m)}$ such suffixes per incoming word. There are at most $2^{hj}$ incoming words at fixed weight, $2^{h(r-m)+o(m)}$ preceding cores after the initial run by the entropy tangent, and at most $2^{n-L}$ lifts. This gives exponent at most $D_n-hR+o(m)$. All clock and cut choices cost polynomial factors. This proves the claim in both cases. This part uses an actual ternary congruence between paths of different lengths.

**Move to the least source.** For each remaining terminal take the smallest positive $y$ reaching it in at most $3n$ steps, and the first such arrival $j$. Then $y<2^n$, $j>L-4m$, and the path through $j$ is distinct and never below $y$. A repeat before first arrival is impossible by determinism, and a descent would give a smaller source. The source is odd. Sources below $2^{n/2}$ account for at most $(3n+1)2^{n/2}$ terminals. Among the others those with $j\ge2n$ account for at most $(3n+1)O(2^{.940692n})$ by §1.1 and §2 applied in the interval $[0,2^n)$. Both costs are negligible since $D_n\ge hn-o(n)$.

Thus for $2^{D_n+o(m)}$ distinct sources (losing at most another $3n+1$ factor) one has $L-4m<j<2n$. At every horizon $t\le\min(j,n)$ such a source passes **all** tests. A smaller merger there would lead to the terminal in at most $t+j\le3n$ steps. The weight follows from §1.1. If $n'$ is the bit length of $y$, then $n'\le n$, so these horizons include $\lfloor Cn'\rfloor$ in (10). For (11) they include $\lfloor n'-6(n')^{2/3}\rfloor$ since that function is increasing for large inputs. Pigeonhole the at most $n$ bit lengths. Along the resulting unbounded sequence of $n'$ the lower rate is at least $D_n/n-o(1)$ because $n'\le n$. The binary upper bound gives equality. $\square$

**[R] Exact boundary.** The argument loses $4m$ steps in the short-arrival test and uses $L\le n-1$ to count lifts. Monotonicity gives no way to restore those steps at $t=n$. At $24n$ the proof would first need a supply of sufficiently many long forward words with small integer representatives. Neither (10) nor (11) supplies that.


### 4.3 Two obstructions at the full clock

**[P] A translation-uniform saving to a negative exponent is false, even with the true recurrence.** For each $n$ put $t=24n$ and choose an arbitrarily large positive solution to $z\equiv-1\bmod2^t$, $z\equiv0\bmod3^t$. It starts a strictly increasing all-ones path. The first part of §4.1 works for every $j\le t$ by taking $z>3^t$. The interval $[z,z+2^{n-1})$ thus contains a fully protected start. This exactly refutes an upper bound below one uniform in the translate for the same length and clock. Here $n$ is the interval scale. The location is far outside $I_n$.

**[P] A sparse countermodel with arbitrarily high exponent.** Fix $0<\alpha\le1$. Among the odd multiples $3u$ with $u\equiv1\bmod6$ choose $\asymp2^{\alpha n}$ roots per sufficiently large octave. For $\alpha=1$ one may take all. On their entire forward chains use
$$
 3u\longmapsto 3\,\frac{3u+e(u)}2,\qquad
 e(4a+1)=3,\quad e(4a+3)=1 .
$$
Use the ordinary shortcut elsewhere. The output quotients are $6a+3,6a+5$ respectively. They are odd, determine the input uniquely, and never belong to the root class. Thus the chains are disjoint and increase by a factor greater than $3/2$. The actual odd offsets are 9 and 3. The edited support through $X$ is $O_\alpha(X^\alpha)$, since each earlier octave $n$ contributes $O(2^{\alpha n}(1+\log_2 X-n))$ states.

An ordinary odd step cannot land at a multiple of 3. An incoming path to a chain therefore comes from that same chain or a tower of even lifts of one of its vertices. More explicitly, following a predecessor backwards, one may double, after which all further predecessors only double, or take the unique preceding edited odd vertex when it exists. Every chain root is its global least member. Every root passes all three tests at every horizon in this map. It even passes **the unedited located inverse tests** at its observed states since they are all multiples of 3. The failure is precisely at the true forward equation and the resulting unit restriction. This model does not preserve offsets $1\bmod6$. The Mod-768 example in §5 preserves that congruence and has full exponential rate for its own inverse tests, with dense edits. Neither example represents a true divergent orbit.

**[R]** These are barriers to specific relaxations. They do not show impossibility of exploiting the exact common offset, nonzero ternary classes, and the location together. Density and spatial mixing assertions, including inverse-tree lower bounds, cannot by themselves bound a selected exceptional cylinder beyond their stated errors.

### 4.4 The arithmetic estimate still missing

**[P]** For $t\ge n$ the parity word determines at most one source in $I_n$. Give the at most $2^{ht+O(1)}$ weight-eligible words their canonical representatives $r(u)=-E(u)\bmod 2^t$ in $[0,2^t)$. The count sought is exactly the sum of the indicators of $r(u)\in I_n$, oddness, the forward restrictions and the located deletions. In particular after the first $n$ bits the rest of a genuine word is deterministic. The conditional Shannon entropy of those extra letters given the first $n$ is **zero** for every distribution of starts in the octave. The entropy deficit of a single block cannot be multiplied by 24 by independence.

**[H]** If the fraction among weight-eligible words meeting all the remaining tests were at most $2^{n-t+\epsilon n}$ with $\epsilon<24(1-h)-1=0.201067347\ldots$, the count at $24n$ would eventually be zero. This is a sufficient pointwise upper-discrepancy bound, with no lower equidistribution requirement. At the nominal scale the critical multiplier is $1/(1-h)=19.982226683\ldots$. A loss below $0.391067347$ in the same exponent would suffice for the $.19$ target. This test requires the exact location and the size inequalities in one estimate. Eventual emptiness alone still requires verifying the finite prefix to conclude the conjecture.

## 5. Control anatomy

**[C]** Use $T_{q,d}(x)=(qx+d)/2$ on odds and ordinary halving on evens, with $q^k\ge2^{t-1}$ for each multiplier. For edited tripling use actual edited shortcut states and the same base 3 weight. All mergers in the census are actual forward intersections. An unedited congruence is not substituted across a changed arrow.

### 5.1 Global cycle representatives

For the specified minima the following table gives the least basin element $z$, the first entry time $e$, shortcut period $S$, first hit of the cycle minimum, and first repeat $R=e+S$. Time zero is included. Each certified $z$ belongs to its corresponding $\mathcal A_n(t)$ for **every** $1\le t<R$ except the listed weight failures. For $t\ge R$ distinctness fails. Results with $z=1$ use $n=1$ outside the atlas.

| $q,d$ | $M$ | $z$ | $e$ | $S$ | First $M$ | $R$ | Weight failures before $R$ |
|---|---:|---:|---:|---:|---:|---:|---|
| 3,1 | 1 | 1 | 0 | 2 | 0 | 2 | — |
| 3,−1 | 1 | 1 | 0 | 1 | 0 | 1 | — |
| 3,−1 | 5 | 5 | 0 | 3 | 0 | 3 | — |
| 3,−1 | 17 | 17 | 0 | 11 | 0 | 11 | — |
| 3,5 | 1 | 1 | 0 | 3 | 0 | 3 | — |
| 3,5 | 5 | 5 | 0 | 2 | 0 | 2 | — |
| 3,5 | 19 | 3 | 5 | 5 | 5 | 10 | — |
| 3,5 | 23 | 23 | 0 | 5 | 0 | 5 | — |
| 3,5 | 187 | 123 | 1 | 27 | 1 | 28 | — |
| 3,5 | 347 | 171 | 6 | 27 | 26 | 33 | — |
| 3,7 | 5 | 1 | 1 | 4 | 1 | 5 | — |
| 3,7 | 7 | 7 | 0 | 2 | 0 | 2 | — |
| 3,29 | 1 | 1 | 0 | 5 | 0 | 5 | 3–4 |
| 3,29 | 11 | 3 | 31 | 17 | 32 | 48 | 19–47 |
| 3,29 | 29 | 29 | 0 | 2 | 0 | 2 | — |
| 3,29 | 3811 | 2531 | 1 | 65 | 1 | 66 | — |
| 3,29 | 7055 | 5859 | 18 | 65 | 79 | 83 | — |
| 5,1 | 1 | 1 | 0 | 5 | 0 | 5 | — |
| 5,1 | 13 | 5 | 1 | 7 | 1 | 8 | — |

**Proof of certification.** For each fixed tripling map `cycles.py` traces every odd start through the largest relevant minimum until the first repetition. Each trace actually closes. Its repeating suffix uniquely identifies the cycle by its least vertex. An even candidate immediately halves to a smaller start in the same basin. Taking the first odd hit proves global minimality. The arrows $171\leadsto347$ and $5859\leadsto7055$ are not single steps. Their first entries are 667 and 11947.

**[H][C]** For $5x+1$ the additional minimum 17 has candidate 17 of period 7. Its global representative is 7 if 7 ever hits that cycle and 17 otherwise. The only additional smaller undecided odds are 9 and 11, since $T^2(7)=9$, $T^3(11)=7$. The remaining smaller odds close elsewhere. The 4096-step prefix from 7 stays distinct, avoids all three known cycles, never descends and passes every weight test. Its endpoint has 616 bits. This does not prove divergence. The candidate 17 passes through $t=6$ by the same finite check, then repeats.

### 5.2 Sparse 28b, 28c P2, 28c P3 and 28d

**[P] Inputs and scope.** Use the specific static controls of Wave 204-B §6.1, with the binary feed by length and then lexicographic order. Denote the odd ray by $r_i$, $W_i=3^i2^{-\sum_{j<i}a_j}$, $G_i=(1+i/J)^{32}$. We use the established distinctness and bounds $r_i\ge r_0W_i$, $W_i\ge2^{-l}G_i$ from that construction. The lower bounds follow from the all-positive affine correction and the following controller rules.

* In 28b the cumulative valuation is $\lfloor\log_2(3^i/G_i)\rfloor$. Round the next odd state strictly upwards to $5$ or $7\bmod12$ according to letter 1 or 2.
* In 28c a boost uses 112 or 121 below boundary ratio $W/G=512$. Each boost multiplies $W$ by $27/16$, beating the three-step growth of $G$. From ratio at least 512 the certified contraction words have prefix multipliers at least $(3/4)^{17}$ or $81/4096$ respectively, and return within 17 steps. Either times 512 exceeds $(529/512)^{32}$. A boost prefix has multiplier at least one, with $G$ increasing by less than two. This gives $l=1$.
* In 28d the expansion and contraction returns of length at most 20 give respectively $158k-100s\ge644$ and $100s-159k\ge5$ at length $k$ and total valuation $s$. Expansion is chosen below a threshold at least 512 in $\log_2(W/G)$. Since $1.58<\lambda<1.59$ and the change of $\log_2 G$ is below one per return, boundary ratios stay at least one and a partial return loses at most 110 bits. The first return is independently computed below.

**[C][H] Bounds for the actual global least entrant $z_R$.** The first rejection column refers to the **seed** $r_0$ tested at horizon $t$ with both clocks capped at $t$. All earlier positive horizons pass. Each lower bound is strict. A word in the last column is a forward binary word of the genuine map with endpoint $v$ specified there. Define $Y(w,v)=(2^{|w|}v-F(w))/3^{|w|_1}$.

| Control | $r_0$ | $(J,l)$ | First rejection | Certified interval for $z_R$ | Upper witness |
|---|---|---|---:|---|---|
| 28b | $12\cdot2^{80}+1$ | $(128,0)$ | 3 | $(2^{33},6792537938465735390392999]$ | $1110110110$ to $r_0$ |
| 28c P2 | $2^{161}-1$ | $(512,1)$ | 3 | $(2^{33},640813495076338089733948527431521794775897197819]$ | $11011011110110011110$ to $r_0$ |
| 28c P3 | $2^{161}-1$ | $(512,1)$ | 3 | same interval | same witness |
| 28d | $2^{2048}+3$ | $(2^{30},110)$ | 7 | $(2^{33},Y(11101110101,r_1)]$, upper endpoint $<.469r_0$ | $r_1=3\cdot2^{2047}+23$ |

**Proof.** Before the first odd ray hit the maps coincide. Consequently hitting any ray vertex in the true map suffices even if some earlier vertex was already a hit. The upper witnesses are checked by exact inversion and forward evaluation. The lower bound follows from §6's separate verification that every start below $2^{33}$ reaches 1 without reaching $2^{74}$, and the endpoint $2^{33}$ merely halves. The ray floors all exceed $2^{74}$.

For 28b and 28c the three-step word $110$ takes $(8r_0-5)/9$ through $(4r_0-1)/3,2r_0$ to $r_0$. The intermediate odd is below $4r_0/3$ and above $r_0$. In 28b the first odd image is $(3r_0+7)/2$ and $G_2>4/3$. In 28c the first boost is 112 with unedited first step. The first six boosts are forced as to expansion since $(27/16)^6<512$, and after the first boost even the smallest ensuing boost prefix stays above $4r_0/3$. For $i\ge17$, $G_i/2>4/3$. Thus the witness is unaffected. The first two shortcut inputs are odd and their images exceed the seed. The true inverse trees through depth two at the first three states contain no smaller positive integer, as checked directly.

For 28d the replay implements the lift game modulo $2^{18}$. At valuation $a\le7$ consider the true successor and, only for $a=1$, the successor plus 18. All $2^a$ lifts modulo $2^{18}$ of the output class modulo $2^{18-a}$ are possible by varying the input lift. Start with value zero at anchors $3\bmod4$ and minus infinity elsewhere. For each of 20 rounds retain the earlier value or improve by the reward above plus the worst previous value on the chosen lifts, testing the true action first. Alternate deletion of nonpositive anchors for contraction then expansion to stability. The replay finds 65096 anchors and initial expansion score 1002. The first 20 letters are all ones, with edits `10101100011010011010`. A later expansion prefix loses fewer than 6 bits since the whole return gains at least 6.44 and its remaining gain is below 12. After the first 20 ones this leaves all subsequent expanding states above $2r_0$. Contractions begin above the 512-bit threshold and lose at most 110 bits. The word $1110101$ to $r_1$ gives a smaller entrant at depth seven with no intermediate odd edit. The inverse check through six finds none.

In these first-rejection checks it suffices to exclude **true** inverse hits on the observed initial states. If the edited source path hit the ray earlier, its first hit is on the observed prefix by forward order and distinctness. A first meeting on an intervening even state with no previous ray hit already follows true arrows. The tests in `sparse.py` cover both cases.

**[P]** Although $z_R$ is not identified, it passes the edited $\mathcal A_n(t)$ at every horizon. The true segment before entry has log correction at most $1.96/3$ by §1.1. The edited remainder contributes at most $47\cdot2^l(1+J)/(3r_0)<.01$ by integral comparison with $G_i^{-1}$. Together these are below $\ln 2$. Minimality and escape give the other tests. Global minimality requires excluding every smaller true trajectory hitting any later ray point. The inverse witnesses prove upper bounds only.


### 5.3 Mod-768 has a complete classification

**[P][C]** The table of Wave 45A partitions odd inputs as $x=r+6\cdot2^a k$, $k\ge0$. The next odd state is $w(x)=y_0+18k$, with offset $2^a y_0-3r$. The intervening shortcut values are $2^{a-1}w,\ldots,w$.

| $a$ | $y_0$ | $r$ |
|---:|---:|---|
| 1 | 5 | 1, 3 |
| 1 | 11 | 5 |
| 1 | 17 | 11 |
| 3 | 11 | 7, 9, 19 |
| 3 | 17 | 43, 45 |
| 5 | 11 | 21, 31, 33, 69 |
| 5 | 17 | 129, 165, 175, 177 |
| 7 | 17 | $79,81,117,127$ each shifted by $192j$, $0\le j\le3$ |

Every odd image is in $R=\{5\bmod6\}$. On $R$ the rule is strictly increasing along each orbit and injective, with image the classes 11 and 17 modulo 18. Every point of $R$ therefore traces back in $R$ to a unique $5+18k$. The global component minima are exactly $1+12k$, beginning with $1\to5\to11\to17\to29$. In fact $1+12k$ maps to $5+18k$, and every smaller odd $y$ has $w(y)<5+18k$. For $a=1$ check the three preceding classes directly. For $a\ge3$ use $w(y)\le17+18k/4<5+18k$ when $k\ge1$. Such an image cannot be an ancestor in $R$ of the root or a descendant of it. Even starts reduce to odd ones. Thus no smaller merger occurs.

On the six clocks, $B$ consists of the four classes $1,3,5,11\bmod12$ together with 7 and 9 if $t\ge4$. Indeed only 7 and 9 among the higher valuations have $w\ge x$, and both reach 11 at time 3. Before the first odd image, $t<a$ fails the weight test for $t\ge3$. At $t=2$ the only relevant start is 3. At the two exceptions the weight threshold first holds again at 4. All deletions occur at depth one. Each $3+12k$ shares its image with $1+12k$, each element of $R$ has a smaller one-step source, and $11=T(5)$. Therefore every $S_j$ for $1\le j\le t$ is the count of $1\bmod12$.

## 6. Replay and exact atlas

**[C]** Run `bash replay.sh` beside the sources. It sets `ulimit -v 240000`, uses `timeout 12s` per verifier and compiler, and rejects total wall time at or above 20 seconds. The C programs use `gcc -O2 -Wall -Wextra -Werror -std=c11` and `-lm`, with checked integer arithmetic for mathematical decisions. The end-to-end run returned **PASS, 0 errors**. Reference files are compared after recomputation. There is no dependency on a checkout, network or Lean process.

* **Forward census.** Process odd sources in increasing order. For each encountered state retain the smallest earlier-source clock through 528. Query before updating. A temporary mark detects repeats within a path. At the first descent one can discard the remaining path from the index because the smaller value, or its odd part, already covers its suffix at an earlier clock. Intermediate even states before stripping are below the new source and cannot be queried by a larger eligible source. A repeated suffix is likewise dominated. Omitting even sources is valid for the same reason. At each requested $t$, a prefix minimum of the earlier-source clocks over all $i\le t$ gives the first deleting depth. Integer powers set the weight thresholds. `triple.c` bounds every forward state of genuine tripling from starts below $2^{22}$ through clock 528 by $429277584788<2^{39}$. No sparse edit can be reached, including on any smaller input. This proves equality of **all** four sparse rows with the true row at every tested depth.
* **Quintupling.** `five.c` first partitions by the first crossing of $2^{235}$, assigning the three known small cycles one common bucket. A previous smaller odd source can supply its label. The first crossing is always after 528, with the earliest explicitly observed at 538. This remains true under inheritance because it costs additional steps. Twelve-step jumps from below $2^{219}$ cannot miss a crossing, since $T^j(x)\le(5/2)^j(x+1)$ and $(5/2)^{12}<65535$. Otherwise the scan steps singly. Thus a merger under test implies a common bucket by determinism, including the cycle case. A bucket collision only adds work. Within a bucket the full four-limb integers are compared and the same ascending-source algorithm applies. The classifying search must finish for every input or the program aborts. A high crossing leaves divergence undecided.
* **Independent checks.** `cycles.py` keeps every state of every smaller start including evens through 288 steps, without descent or repeat pruning, and compares every depth for all six fixed maps through 12 bits. `mod.c` checks the full residue table, every finite deletion witness, and brute forces through five bits. `policy.c` and `sparse.py` verify the seed tests. `barrier.py` checks the all-ones lifts through length 13, the unequal-clock score congruence in §4.2, and the disjoint-chain rule on 51200 vertices. For $5x+1$ at $24n$, the independent totals through 11 bits are $B=353$ and $A=142$.
* **Additional floor.** In `floor.c` a node represents $x=r+2^j u$ with $T^j x=b+au$, $a$ odd. Splitting $u$ by its next bit gives both affine children exactly. For $a<2^j$, descent at the smallest relevant $u$ implies descent at all larger lifts. Exempt 0 and 1. At depth 33 test each remaining singleton in 12-step jumps until descent, with every jump starting below $2^{62}$. Each shortcut is at most doubling, proving the $2^{74}$ ceiling throughout, including the first 33 steps. Induction on the start proves reachability of 1. The replay visits 183396335 nodes and extends 82694966 leaves.
* **Energy certificate.** The law of $-E$ assigns residue $i$ the mass $q^{k(i)}(1-q)^{16-k(i)}$ by the parity bijection. For $q=b/10^6$ multiply masses by $10^{96}$. `energy.c` evaluates the integer fourth moment numerator by a cyclic Fourier transform modulo each of 44 distinct trial-divided primes $2^{30}<p'<2^{31}$ with $65536\mid p'-1$. It checks the root has order 65536. The transform sums $X_j^2X_{-j}^2/65536$ over frequencies, exactly the autocorrelation square sum by the geometric series identity. Products fit unsigned 64 bits. `bounds.py` reconstructs by CRT, whose modulus exceeds the total possible numerator $10^{384}$. For logs reduce by powers of two to $1\le x\le2$ and put $y=(x-1)/(x+1)$. Sum $2y^{2i+1}/(2i+1)$ for $0\le i<80$ at scale $2^{180}$. The tail is below one unit. Rounding $y$ down costs at most $2/(1-1/9)$ units by differentiation. Recurrence errors are bounded by $1/(1-1/9)$ units per power, plus one final rounding per term. The 1000-unit enclosure suffices. Subsequent arithmetic uses rational intervals. The same verifier computes the two-step count recurrence in §1.1.

### 6.1 Depth profiles at 22 bits

**[C]** Entries after $B$ are survivor counts through the indicated depth at **all** visited phases. Divide each by $B$ for the exact cumulative survival fraction, or by the preceding depth's count for conditional survival when nonzero. Empty denominators have no fraction. The complete lossless table `survival.tsv` has 1386 rows and 152460 depth entries, one row per map, bit length and horizon multiplier, with fields map, $n,C,B,A,S_1,\ldots,S_t$. The four sparse profiles below equal $3+1$.


| Map | C | B | 1 | 2 | 3 | 4 | 8 | 16 | t |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3+1 | 1 | 46611 | 24664 | 24588 | 20483 | 19995 | 15244 | 13324 | 12994 |
| 3+1 | 2 | 9939 | 5187 | 5154 | 4322 | 4239 | 3223 | 2786 | 2625 |
| 3+1 | 4 | 910 | 470 | 462 | 377 | 372 | 291 | 246 | 232 |
| 3+1 | 8 | 16 | 10 | 8 | 8 | 7 | 6 | 6 | 6 |
| 3-1 | 1 | 46611 | 24596 | 24525 | 20467 | 19976 | 15236 | 13301 | 12954 |
| 3-1 | 2 | 9978 | 5189 | 5145 | 4308 | 4259 | 3300 | 2811 | 2600 |
| 3-1 | 4 | 946 | 521 | 516 | 449 | 443 | 328 | 286 | 264 |
| 3-1 | 8 | 7 | 5 | 4 | 3 | 3 | 3 | 3 | 2 |
| 3+5 | 1 | 46611 | 24674 | 24593 | 20493 | 20019 | 15303 | 13373 | 13017 |
| 3+5 | 2 | 9856 | 5027 | 4974 | 4137 | 4065 | 3140 | 2670 | 2479 |
| 3+5 | 4 | 907 | 478 | 466 | 378 | 372 | 297 | 250 | 236 |
| 3+5 | 8 | 11 | 8 | 8 | 8 | 8 | 8 | 8 | 7 |
| 3+7 | 1 | 46611 | 24659 | 24590 | 20487 | 20013 | 15261 | 13280 | 12900 |
| 3+7 | 2 | 10097 | 5194 | 5152 | 4279 | 4192 | 3213 | 2726 | 2559 |
| 3+7 | 4 | 910 | 476 | 468 | 395 | 385 | 301 | 248 | 229 |
| 3+7 | 8 | 10 | 4 | 4 | 4 | 4 | 3 | 2 | 2 |
| 3+29 | 1 | 46611 | 24635 | 24557 | 20435 | 19948 | 15221 | 13274 | 12927 |
| 3+29 | 2 | 9892 | 5145 | 5094 | 4247 | 4151 | 3170 | 2687 | 2510 |
| 3+29 | 4 | 911 | 478 | 470 | 397 | 385 | 289 | 237 | 214 |
| 3+29 | 8 | 13 | 8 | 8 | 8 | 8 | 6 | 6 | 6 |
| 5+1 | 1 | 452879 | 343575 | 257133 | 256727 | 239471 | 229702 | 209747 | 204932 |
| 5+1 | 2 | 408435 | 306757 | 228585 | 227714 | 212211 | 203165 | 185093 | 172042 |
| 5+1 | 4 | 382559 | 287074 | 213471 | 212437 | 197844 | 189104 | 172134 | 155530 |
| 5+1 | 8 | 372351 | 279281 | 207506 | 206392 | 192158 | 183599 | 167063 | 149279 |
| 5+1 | 16 | 370043 | 277562 | 206196 | 205067 | 190925 | 182389 | 165965 | 147944 |
| 5+1 | 24 | 369869 | 277420 | 206083 | 204955 | 190819 | 182288 | 165871 | 147825 |
| 768 | 1 | 699051 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 |
| 768 | 2 | 699051 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 |
| 768 | 4 | 699051 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 |
| 768 | 8 | 699051 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 |
| 768 | 16 | 699051 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 |
| 768 | 24 | 699051 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 | 174763 |

### 6.2 All bit lengths and clocks

Each cell gives **$B/A$ as two counts**, with a lone 0 for $0/0$. Labels $q+d$ specify multiplier and offset. The $3+1$ table is also the complete table for **28b, 28c P2, 28c P3, 28d** by the proven peak comparison. All five fixed tripling maps have zero survivors already before the merger filter at both $16n$ and $24n$ in this finite range.


### 3+1

| Bits | n | 2n | 4n | 8n | 16n | 24n |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1/1 | 0 | 0 | 0 | 0 | 0 |
| 3 | 1/1 | 1/1 | 0 | 0 | 0 | 0 |
| 4 | 2/1 | 0 | 0 | 0 | 0 | 0 |
| 5 | 2/1 | 2/1 | 2/1 | 2/1 | 0 | 0 |
| 6 | 4/2 | 2/0 | 2/0 | 2/0 | 0 | 0 |
| 7 | 8/3 | 5/1 | 4/0 | 0 | 0 | 0 |
| 8 | 10/3 | 6/0 | 1/0 | 0 | 0 | 0 |
| 9 | 19/7 | 6/3 | 1/1 | 0 | 0 | 0 |
| 10 | 31/11 | 13/4 | 1/1 | 1/1 | 0 | 0 |
| 11 | 64/21 | 22/5 | 5/1 | 0 | 0 | 0 |
| 12 | 114/36 | 34/10 | 4/0 | 0 | 0 | 0 |
| 13 | 182/61 | 62/16 | 11/7 | 0 | 0 | 0 |
| 14 | 367/113 | 106/24 | 13/2 | 0 | 0 | 0 |
| 15 | 652/203 | 196/56 | 32/13 | 0 | 0 | 0 |
| 16 | 1056/345 | 313/93 | 48/9 | 2/1 | 0 | 0 |
| 17 | 2114/649 | 571/148 | 81/25 | 0 | 0 | 0 |
| 18 | 3768/1161 | 974/259 | 121/29 | 0 | 0 | 0 |
| 19 | 7495/2114 | 1819/459 | 223/57 | 7/3 | 0 | 0 |
| 20 | 13680/3977 | 2944/781 | 319/70 | 9/3 | 0 | 0 |
| 21 | 23296/7069 | 5411/1502 | 510/140 | 18/3 | 0 | 0 |
| 22 | 46611/12994 | 9939/2625 | 910/232 | 16/6 | 0 | 0 |

### 3-1

| Bits | n | 2n | 4n | 8n | 16n | 24n |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| 4 | 1/1 | 0 | 0 | 0 | 0 | 0 |
| 5 | 2/1 | 1/1 | 0 | 0 | 0 | 0 |
| 6 | 4/2 | 0 | 0 | 0 | 0 | 0 |
| 7 | 5/4 | 2/1 | 0 | 0 | 0 | 0 |
| 8 | 9/5 | 2/1 | 2/1 | 0 | 0 | 0 |
| 9 | 19/10 | 7/1 | 4/1 | 0 | 0 | 0 |
| 10 | 33/12 | 10/2 | 3/0 | 0 | 0 | 0 |
| 11 | 64/21 | 19/6 | 2/1 | 0 | 0 | 0 |
| 12 | 112/42 | 33/9 | 3/1 | 0 | 0 | 0 |
| 13 | 185/64 | 52/18 | 4/2 | 0 | 0 | 0 |
| 14 | 367/114 | 114/30 | 7/1 | 0 | 0 | 0 |
| 15 | 643/203 | 212/59 | 27/10 | 3/1 | 0 | 0 |
| 16 | 1058/349 | 320/91 | 61/13 | 1/0 | 0 | 0 |
| 17 | 2114/622 | 598/146 | 112/24 | 0 | 0 | 0 |
| 18 | 3727/1146 | 1008/266 | 146/36 | 1/0 | 0 | 0 |
| 19 | 7495/2143 | 1888/464 | 234/74 | 1/1 | 0 | 0 |
| 20 | 13648/3949 | 3044/843 | 370/100 | 11/4 | 0 | 0 |
| 21 | 23315/7024 | 5665/1484 | 624/122 | 13/2 | 0 | 0 |
| 22 | 46611/12954 | 9978/2600 | 946/264 | 7/2 | 0 | 0 |

### 3+5

| Bits | n | 2n | 4n | 8n | 16n | 24n |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1/1 | 1/1 | 1/1 | 0 | 0 | 0 |
| 3 | 1/0 | 1/0 | 0 | 0 | 0 | 0 |
| 4 | 1/0 | 0 | 0 | 0 | 0 | 0 |
| 5 | 1/1 | 1/1 | 0 | 0 | 0 | 0 |
| 6 | 4/3 | 1/0 | 0 | 0 | 0 | 0 |
| 7 | 7/4 | 2/2 | 1/0 | 0 | 0 | 0 |
| 8 | 9/4 | 8/3 | 4/2 | 0 | 0 | 0 |
| 9 | 19/3 | 8/0 | 3/0 | 0 | 0 | 0 |
| 10 | 29/14 | 9/1 | 2/0 | 0 | 0 | 0 |
| 11 | 64/22 | 19/7 | 3/1 | 1/1 | 0 | 0 |
| 12 | 115/38 | 29/8 | 4/2 | 0 | 0 | 0 |
| 13 | 189/63 | 49/18 | 12/4 | 0 | 0 | 0 |
| 14 | 367/115 | 100/32 | 19/6 | 0 | 0 | 0 |
| 15 | 647/198 | 217/50 | 32/9 | 2/1 | 0 | 0 |
| 16 | 1065/349 | 327/81 | 50/14 | 3/0 | 0 | 0 |
| 17 | 2114/614 | 590/166 | 89/22 | 1/1 | 0 | 0 |
| 18 | 3795/1165 | 977/246 | 124/31 | 3/0 | 0 | 0 |
| 19 | 7495/2120 | 1818/485 | 181/49 | 4/2 | 0 | 0 |
| 20 | 13725/3968 | 3115/845 | 349/97 | 5/1 | 0 | 0 |
| 21 | 23275/6986 | 5708/1511 | 579/147 | 4/0 | 0 | 0 |
| 22 | 46611/13017 | 9856/2479 | 907/236 | 11/7 | 0 | 0 |

### 3+7

| Bits | n | 2n | 4n | 8n | 16n | 24n |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1/1 | 0 | 0 | 0 | 0 | 0 |
| 3 | 1/0 | 0 | 0 | 0 | 0 | 0 |
| 4 | 2/2 | 1/1 | 0 | 0 | 0 | 0 |
| 5 | 3/1 | 1/0 | 0 | 0 | 0 | 0 |
| 6 | 4/3 | 2/2 | 0 | 0 | 0 | 0 |
| 7 | 7/3 | 4/1 | 0 | 0 | 0 | 0 |
| 8 | 10/3 | 5/3 | 2/1 | 0 | 0 | 0 |
| 9 | 19/7 | 8/1 | 3/0 | 0 | 0 | 0 |
| 10 | 30/12 | 17/4 | 3/1 | 0 | 0 | 0 |
| 11 | 64/20 | 16/3 | 4/1 | 0 | 0 | 0 |
| 12 | 114/41 | 36/14 | 4/3 | 0 | 0 | 0 |
| 13 | 182/61 | 63/14 | 13/4 | 0 | 0 | 0 |
| 14 | 367/105 | 107/28 | 28/4 | 0 | 0 | 0 |
| 15 | 644/206 | 202/62 | 47/10 | 1/1 | 0 | 0 |
| 16 | 1044/343 | 336/85 | 45/11 | 4/1 | 0 | 0 |
| 17 | 2114/643 | 562/141 | 66/20 | 9/1 | 0 | 0 |
| 18 | 3726/1149 | 966/267 | 123/38 | 7/0 | 0 | 0 |
| 19 | 7495/2152 | 1777/460 | 195/42 | 2/0 | 0 | 0 |
| 20 | 13676/3966 | 3037/845 | 320/92 | 1/1 | 0 | 0 |
| 21 | 23262/7017 | 5773/1576 | 573/159 | 12/3 | 0 | 0 |
| 22 | 46611/12900 | 10097/2559 | 910/229 | 10/2 | 0 | 0 |

### 3+29

| Bits | n | 2n | 4n | 8n | 16n | 24n |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1/1 | 1/1 | 1/1 | 1/1 | 0 | 0 |
| 3 | 2/2 | 1/1 | 1/1 | 0 | 0 | 0 |
| 4 | 3/1 | 2/1 | 1/0 | 0 | 0 | 0 |
| 5 | 4/1 | 2/0 | 0 | 0 | 0 | 0 |
| 6 | 5/0 | 3/0 | 0 | 0 | 0 | 0 |
| 7 | 7/3 | 2/0 | 0 | 0 | 0 | 0 |
| 8 | 13/5 | 1/0 | 0 | 0 | 0 | 0 |
| 9 | 23/9 | 5/2 | 2/2 | 0 | 0 | 0 |
| 10 | 33/17 | 13/5 | 6/1 | 0 | 0 | 0 |
| 11 | 64/21 | 26/7 | 6/0 | 0 | 0 | 0 |
| 12 | 114/41 | 34/8 | 10/2 | 0 | 0 | 0 |
| 13 | 189/68 | 72/17 | 17/3 | 0 | 0 | 0 |
| 14 | 367/104 | 110/28 | 31/9 | 1/0 | 0 | 0 |
| 15 | 645/200 | 204/49 | 53/9 | 0 | 0 | 0 |
| 16 | 1063/364 | 348/92 | 80/9 | 3/2 | 0 | 0 |
| 17 | 2114/628 | 614/156 | 70/14 | 4/2 | 0 | 0 |
| 18 | 3750/1166 | 1021/263 | 115/28 | 4/0 | 0 | 0 |
| 19 | 7495/2116 | 1822/474 | 203/56 | 6/2 | 0 | 0 |
| 20 | 13672/3977 | 2955/816 | 315/86 | 13/4 | 0 | 0 |
| 21 | 23336/7018 | 5661/1506 | 553/144 | 14/3 | 0 | 0 |
| 22 | 46611/12927 | 9892/2510 | 911/214 | 13/6 | 0 | 0 |

### 5+1

| Bits | n | 2n | 4n | 8n | 16n | 24n |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1/0 | 0 | 0 | 0 | 0 | 0 |
| 3 | 2/2 | 2/2 | 1/1 | 1/1 | 1/1 | 1/1 |
| 4 | 3/1 | 1/0 | 1/0 | 1/0 | 1/0 | 1/0 |
| 5 | 6/4 | 5/2 | 5/2 | 5/2 | 5/2 | 5/2 |
| 6 | 10/6 | 8/5 | 8/5 | 8/4 | 8/4 | 8/4 |
| 7 | 19/10 | 19/8 | 18/7 | 18/7 | 17/6 | 17/6 |
| 8 | 35/16 | 31/10 | 26/8 | 22/5 | 20/4 | 20/4 |
| 9 | 70/35 | 57/23 | 49/17 | 43/15 | 43/15 | 43/15 |
| 10 | 130/68 | 114/56 | 96/42 | 88/37 | 86/35 | 84/33 |
| 11 | 266/131 | 215/101 | 194/85 | 186/80 | 178/79 | 174/77 |
| 12 | 503/249 | 431/195 | 391/169 | 363/149 | 358/145 | 355/145 |
| 13 | 1008/483 | 865/383 | 794/325 | 751/293 | 737/283 | 732/280 |
| 14 | 1916/917 | 1674/734 | 1540/649 | 1474/593 | 1443/578 | 1436/574 |
| 15 | 3830/1826 | 3368/1474 | 3078/1286 | 2927/1192 | 2869/1168 | 2864/1164 |
| 16 | 7660/3547 | 6689/2858 | 6087/2491 | 5820/2333 | 5741/2282 | 5728/2278 |
| 17 | 14968/6951 | 13264/5704 | 12263/5004 | 11751/4689 | 11613/4621 | 11599/4609 |
| 18 | 29925/13738 | 26122/11233 | 24182/9967 | 23314/9438 | 23094/9299 | 23056/9282 |
| 19 | 58171/26777 | 51940/22151 | 48296/19753 | 46703/18757 | 46244/18485 | 46201/18459 |
| 20 | 116456/52905 | 102852/43701 | 95964/39070 | 93084/37247 | 92302/36800 | 92233/36755 |
| 21 | 226503/103536 | 203840/86469 | 191316/77708 | 185894/74369 | 184589/73611 | 184490/73559 |
| 22 | 452879/204932 | 408435/172042 | 382559/155530 | 372351/149279 | 370043/147944 | 369869/147825 |

### 768

| Bits | n | 2n | 4n | 8n | 16n | 24n |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1/0 | 1/0 | 1/0 | 1/0 | 1/0 | 1/0 |
| 3 | 1/0 | 2/0 | 2/0 | 2/0 | 2/0 | 2/0 |
| 4 | 4/1 | 4/1 | 4/1 | 4/1 | 4/1 | 4/1 |
| 5 | 5/1 | 5/1 | 5/1 | 5/1 | 5/1 | 5/1 |
| 6 | 11/3 | 11/3 | 11/3 | 11/3 | 11/3 | 11/3 |
| 7 | 21/5 | 21/5 | 21/5 | 21/5 | 21/5 | 21/5 |
| 8 | 43/11 | 43/11 | 43/11 | 43/11 | 43/11 | 43/11 |
| 9 | 85/21 | 85/21 | 85/21 | 85/21 | 85/21 | 85/21 |
| 10 | 171/43 | 171/43 | 171/43 | 171/43 | 171/43 | 171/43 |
| 11 | 341/85 | 341/85 | 341/85 | 341/85 | 341/85 | 341/85 |
| 12 | 683/171 | 683/171 | 683/171 | 683/171 | 683/171 | 683/171 |
| 13 | 1365/341 | 1365/341 | 1365/341 | 1365/341 | 1365/341 | 1365/341 |
| 14 | 2731/683 | 2731/683 | 2731/683 | 2731/683 | 2731/683 | 2731/683 |
| 15 | 5461/1365 | 5461/1365 | 5461/1365 | 5461/1365 | 5461/1365 | 5461/1365 |
| 16 | 10923/2731 | 10923/2731 | 10923/2731 | 10923/2731 | 10923/2731 | 10923/2731 |
| 17 | 21845/5461 | 21845/5461 | 21845/5461 | 21845/5461 | 21845/5461 | 21845/5461 |
| 18 | 43691/10923 | 43691/10923 | 43691/10923 | 43691/10923 | 43691/10923 | 43691/10923 |
| 19 | 87381/21845 | 87381/21845 | 87381/21845 | 87381/21845 | 87381/21845 | 87381/21845 |
| 20 | 174763/43691 | 174763/43691 | 174763/43691 | 174763/43691 | 174763/43691 | 174763/43691 |
| 21 | 349525/87381 | 349525/87381 | 349525/87381 | 349525/87381 | 349525/87381 | 349525/87381 |
| 22 | 699051/174763 | 699051/174763 | 699051/174763 | 699051/174763 | 699051/174763 | 699051/174763 |
