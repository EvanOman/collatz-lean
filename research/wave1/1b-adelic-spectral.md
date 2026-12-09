# Wave 1B · Adelic and transfer-operator rigidity

**The finite joint operators have an exact spectral gap and admit maximally expanding trajectories at the same time.** For $3n+1$ and $3n-1$, reflection conjugates the Haar-lift operators on residues modulo $2^a3^b$, including every odd-step tilt. At $b\ge1$ their absolute eigenvalue gap is exactly $1/2$. Their positive integer cycles already differ at period one. At every finite horizon, arbitrarily large positive $3n+1$ inputs realize the all-odd slope $3/2$ per step. The open problem is to constrain the successive prefixes of **one fixed positive integer**.

## What Lean proves

The frozen target quantifies over each $n>0$ and requires some standard iterate to equal 1. The following results were kernel-checked in Lean 4.36.0 with only `Collatz.Statement` imported. All theorem names except those prefixed with `RationalWords` belong to `Collatz.Wave1.AdelicSpectral`. [Frozen statement](../../Collatz/Statement.lean) · [Lean proofs](../../Collatz/Wave1/AdelicSpectral.lean)

| Declarations | Exact content |
|---|---|
| `trajectory_eq_iter`, `reaches_one_iff`, `conjecture_iff_compressed` | $T^m n=\mathrm{iter}(m+o_m(n),n)$. Hitting 1 is equivalent under both maps. This gives the equivalence for the original positive-natural quantifiers. |
| `ParityBijection` | For every $m$, including zero, $Q_m:\mathrm{Fin}(2^m)\to(\mathrm{Fin}(m)\to\mathrm{Bool})$ is injective and surjective. Its $i$-th bit is exactly the parity of $T^i n$. Adding $2^m$ preserves the first $m$ bits and flips the next one. |
| `affine_numerator`, `affine_formula`, `cylinder_lift`, `modular_periodicity` | $2^mT^m n=3^{o_m}n+C_m$. On an even step $C$ is unchanged. On an odd step at time $j$, $C\gets3C+2^j$. Adding $2^mk$ preserves the odd count and adds $3^{o_m}k$ to the endpoint. |
| `periodic_iff` and the `RationalWords` declarations `follows_iff`, `periodic_witness`, `periodic_unique` | Natural periodicity has the exact endpoint equation above. For each nonempty chronological word $w$, a unique rational of odd denominator, up to cross multiplication, follows $w$ and returns. The word may repeat a shorter period. |
| `all_odd_shadow`, `arbitrarily_large_increasing_prefixes` | For every horizon $m$ and bound $B$, some $n>B$ has $m$ odd steps and increases strictly at every step. The exact intermediate values are given below. |

For the rational statement let $m=|w|$, $o=|w|_1$, and $j_1<\cdots<j_o$ be the odd positions, starting at zero. Write
$$
 C(w)=\sum_{i=1}^o 2^{j_i}3^{o-i},\qquad D(w)=2^m-3^o.
$$
Lean represents $x/d\in\mathbb Q\cap\mathbb Z_2$ by integer numerator $x$ and any odd signed denominator $d$. An odd numerator goes to $(3x+d)/2$ with the same denominator. The predicate checks every parity along the word. It proves $D(w)x=C(w)d$ is necessary **and sufficient** for a return. For a nonempty word $D(w)$ is odd, so $C(w)/D(w)$ is an actual witness. Word $100$, in chronological order, selects $1/5$. Word $1$ selects $-1$. Word $1010$ selects $7/7$ and has least period two. The empty word fixes every starting point. For an arbitrary periodic point of $\mathbb Z_2$, composing its actual branches gives the same affine equation. Since $D(w)$ is a unit in $\mathbb Z_2$, this forces the point to equal the displayed rational. This is an odd-denominator model of the classical periodic-point theorem. The inverse-limit topological conjugacy and the spectral results below are mathematical arguments outside the Lean development. [Lagarias, The set of rational cycles for the $3x+1$ problem, Thm. 2.1](https://doi.org/10.4064/aa-56-1-33-53)

### Why the parity conjugacy leaves an arithmetic question

Write $Q(x)=\sum_{j\ge0}(T^jx\bmod2)2^j$ for the map from inputs to itineraries. Bernstein and Lagarias use $\Phi$ for its inverse. Compatible prefix bijections give an isometry of $\mathbb Z_2$ that takes $T$ to the one-sided shift. Haar parity bits are independent and fair. For $3n+1$, $Q(1)=-1/3$ has chronological tail $1010\ldots$. The exact conjecture is that every $Q(n)$ with $n>0$ eventually shifts to this particular tail. Rationality of $Q(n)$ would give eventual periodicity with an unspecified cycle. A finite-support parity word would eventually reach the all-even point 0. Even some words eventually hitting $Q(1)$ come from nonintegral inputs, for example $T(1/3)=1$. Every finite word occurs for infinitely many positive integers, whereas the whole set $Q(\mathbb N)$ is countable and Haar-null. [Bernstein and Lagarias, The $3x+1$ conjugacy map](https://websites.umich.edu/~lagarias/doc/bernstein.pdf)

## Which transfer operator and which gap?

Put $M=2^a3^b$, $a,b\ge0$, and let $T_{q,d}$ use the odd branch $(qx+d)/2$. Division by two consumes an input bit, so reducing the map modulo $M$ generally requires a choice of lift. We use the following stochastic compression on observables, with the transpose acting on probability laws,
$$
 P_M f(r)=\tfrac12\{f(T_{q,d}(r)\bmod M)+f(T_{q,d}(r+M)\bmod M)\}.
$$
These are the two equiprobable lifts modulo $2M$. Edge multiplicities matter even when the targets coincide. In coordinates $(w,y)=(Q_a(r),r\bmod 3^b)$, $w$ records the next $a$ parity bits. Read its first bit $\epsilon$, shift it out, append a fresh fair bit, and send $y$ to $F_\epsilon(y)$, where
$$
 F_0(y)=y/2,\qquad F_1(y)=(qy+d)/2\pmod {3^b}.
$$
At $a=0$ the next branch itself is fair. At $b=0$ and $a>0$, the word shift forgets every initial bit in exactly $a$ steps, giving $P^a$ identical uniform rows. The gap below is $1-\max_{\lambda\ne1}|\lambda|$, with value 1 in the singleton case.

**Reduction to the odd modulus.** Write $K_b f=(f\circ F_0+f\circ F_1)/2$. For $a>0$ factor $P_{a,b}=UV$. Here $V$ averages an observable over the appended bit and $U$ deletes the first bit and updates $y$ using it. In the other order $VU=P_{a-1,b}$, including $VU=K_b$ at $a=1$. The rectangular determinant identity gives
$$
 \det(tI-P_{a,b})=t^{(2^a-1)3^b}\det(tI-K_b).
$$
If $\nu_b$ is stationary for $K_b$, uniform independent $w$ times $\nu_b$ is stationary for the joint chain. The used bit is independent of the remaining and appended bits. Uniqueness follows from the simple eigenvalue 1 below.

**For $q=3,\ d=\pm1$.** Put $L_j=2\cdot3^{j-1}$. In the Fourier basis, on characters of exact conductor $3^j$ the even branch permutes frequencies by multiplication by $2^{-1}$. It gives one cycle of length $L_j$, the order of 2 modulo $3^j$ (use $v_3(4^k-1)=1+v_3(k)$). The odd branch goes to a lower conductor. Thus, for all $b$,
$$
 \det(tI-K_b)=(t-1)\prod_{j=1}^b(t^{L_j}-2^{-L_j}).
$$
Every nonconstant eigenvalue on the odd modulus has modulus $1/2$. The unique stationary law is the law modulo $3^b$ of
$$
 d\sum_{i=1}^{b}3^{i-1}2^{-S_i},
$$
where $S_i$ is the position of the $i$-th head in fair independent bits read backwards from the present, numbered from one. Compose past branches until the $b$-th odd branch, when the starting coordinate disappears modulo $3^b$. Summing each independent geometric waiting time modulo $L_b$ gives exact rational probabilities for $b>0$. Modulo 9 the $+$ law, in residue order $0,\ldots,8$, is $(0,8,16,0,11,4,0,2,22)/63$. The $-$ law is its reflection. Modulo 3 the $+$ masses are $(0,1/3,2/3)$. Tao gives these same Syracuse random-variable laws. His high-frequency estimates concern scale and first-passage transport beyond the fixed-modulus eigenvalue computation. [Tao, §1.3, Syracuse random variables](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/almost-all-orbits-of-the-collatz-map-attain-almost-bounded-values/1008CC2DF91AF87F66D190C5E01C907F)

**For $q=5,\ d=1$.** Both branches permute $\mathbb Z/3^b$. Their two compositions in opposite orders have equal slope and differ by the unit translation $d/4$. The finite permutation group they generate is transitive, and the positive semigroup contains their inverses. The even loop at 0 gives aperiodicity. Thus the unique stationary law is uniform and the finite gap is positive. There is also an exact algebraic answer for each $b$. For $1\le j\le b$, put $h=2^{-1}\bmod 3^j,\ \zeta=e^{2\pi i/3^j}$. Form the block $B_j$ on unit frequencies $u\bmod3^j$ by putting $1/2$ in row $hu$ of column $u$ and $\zeta^{hdu}/2$ in row $5hu$, adding coincident entries. The two branch actions on characters prove
$$
 D_b(t)=\prod_{j=1}^b\det(tI-B_j)=\det(tI-K_b)/(t-1).
$$
With eigenvalues $\lambda_i$ the roots of $D_b$, form the real rational polynomial $A_b(X)=\prod_{i\le k}(X-\lambda_i\lambda_k)$. For $b\ge1$ the exact gap is $1-\sqrt{\max\{X\ge0:A_b(X)=0\}}$. Complex conjugates occur in pairs and every product has modulus at most the squared spectral radius. This gives the gap as an algebraic number at each level.

| Odd modulus | $3n\pm1$ gap | $5n+1$ gap |
|---|---:|---:|
| $1$ | $1$ | $1$ |
| $3$ | $1/2$ | $1/2$, since $\chi_{2K}=x(x-2)(x+1)$ |
| $9$ | $1/2$ | $1-r/2\in[0.273686,0.273687]$, where $r>1$ solves $r^4-r-3=0$ |

At 9 the exact $5n+1$ polynomial for $2K$ is $x^3(x-2)(x+1)(x^4+x-3)$. A quartic root $z$ satisfies $|z|^4\le |z|+3$, and $-r$ attains equality. Multiplying the joint modulus by powers of two only adds zero eigenvalues.

### Extremal growth and the sign control

On a length-$m$ path the **homogeneous** archimedean multiplier is $q^{o_m}/2^m$. The fair mean of its logarithm per compressed step is $\tfrac12\log(q/4)$. With time measured from one odd input to the next it is $\log(q/4)$, since the mean block has two compressed steps. These are slope exponents. The translation contributes separately to the actual change of $\log n$, and around every positive cycle the latter change telescopes to zero.

The labeled graph has minimum and maximum odd frequencies $0$ and $1$ at every modulus. An all-even loop goes through 0. For $q=3$ an all-odd loop goes through $-d$ at every level. For $q=5$ the all-odd binary coordinate is $-1/3\in\mathbb Z_2$. Its odd branch acts on $\mathbb Z/3^b$ in one cycle of length $3^b$. Indeed
$$
 F_1^k(y)-y=((5/2)^k-1)(3y+1)/3,\qquad v_3(F_1^k(y)-y)=v_3(k).
$$
In the inverse limit this fiber has an invariant Haar probability and no finite period. The extremal slope exponents are therefore $-\log2$ and $\log(q/2)$. Both endpoints persist on the support of the stationary law. For $q=3$ and $b>0$ that support is precisely the units in the odd coordinate. After a head the residue is a unit, and the even branch cycles transitively through all units. For the even extremum one may therefore use an all-even word paired with a unit cycle under $F_0$. For $q=5$ the stationary law has full support. Mixtures of the extremal path measures realize the whole interval. At modulus 36, exact max-plus computation finds the all-odd fixed residues 35 and 1 for the two 3-maps, and the cycle $9,5,13,33,29,1,21,17,25$ for the 5-map. These periodic graph paths and the odometer describe admissible itineraries. An IID fair sequence has probability zero of staying all odd or all even forever.

Weight a branch by $z^\epsilon$, $z>0$, to form the tilted transfer $P_z$. The positive function $h(w,y)=z^{|w|_1}$ obeys $P_z h=((1+z)/2)h$, also for $a=0$. Conjugating by $h$ and normalizing gives a stochastic matrix. Hence **the entire tilted spectral radius is $(1+z)/2$** for all three systems. With slope weight $(q^\epsilon/2)^s$, the radius is $2^{-s}(1+q^s)/2$. This detects the change of drift at $q=4$. Reflection $J(x)=-x$ satisfies $JT_{q,+}=T_{q,-}J$ on signed integers and both local coordinates. It preserves parity, giving $Q^-_k(n)=Q^+_k(-n\bmod 2^k)$ and a permutation similarity for every tilt. Labeled residues, the sign of the rational cycle representative $dC(w)/(2^m-q^o)$ (with $q$ used in $C$), and the restriction to positive integers retain the distinction.

On $\mathbb Z_2$ itself the Haar transfer on densities is $Lf(x)=[f(2x)+f((2x-d)/q)]/2$. This convention is the adjoint of deterministic pullback. On real Lipschitz observables of the binary metric its Lipschitz seminorm contracts by $1/2$, since both inverse branches contract distances by $1/2$. On mean-zero $L^2$, $\|L^k\|=1$ for every $k$, since a centered bit observable at position $k$ transfers back to the centered bit at position 0. Thus the finite pure-binary gap 1 supplies no operator-norm gap on all of $L^2_0$. A choice of function space changes the spectral question.

## Exact experiments and their scope

The Python program uses integer edges and characteristic polynomials for $2P$, rational stationary probabilities and Sturm root counts, and Karp's max-plus algorithm on the labeled graph. It checks matrix powers against actual lifts, stationary laws against the full joint matrix, and sign reflection edge by edge. The Newton/Mahler coordinates are forward differences on the representatives $0,\ldots,2^k-1$. The rational-valued matrix acts on these by evaluating the binomial basis, applying $P$, and taking differences again. The finite interpolation is exact on the representatives. No infinite Mahler convergence or Banach spectrum is assumed. [Experiment](../../scripts/wave1_1b.py)

The script also implements the inverse-branch transfer on actual polynomials over $\mathbb Q_2$. For $f(x)=\sum_{j\le J}c_j\binom{x}{j}$ with rational coefficients, $Lf$ has degree at most $J$. Its differences at $0,\ldots,J$ thus determine a polynomial identity on all of $\mathbb Z_2$. The degree-$j$ diagonal entry is $2^{j-1}(1+q^{-j})$, from the leading terms of the two inverse branches. The translation changes lower coefficients. For $f=\binom{x}{3}$, the constant Mahler coefficient of $Lf$ is $-7/81$ for $3n+1$ and $5/162$ for $3n-1$, while the degree-three coefficient is $112/27$ for both. The $5n+1$ coefficient at degree three is $504/125$. These rational entries describe the finite polynomial space over $\mathbb Q_2$. Their ordinary absolute values have no implication for the real $L^2$ gap.

| System | $Q_6(1)$ | Histogram of odd counts for $n=1,\ldots,32$, counts 0 through 6 | All positive primitive cycles with compressed period $\le12$, as (minimum, period, odd steps) |
|---|---:|---|---|
| $3n+1$ | 21 | 0, 4, 9, 10, 7, 2, 0 | (1, 2, 1) |
| $3n-1$ | 63 | 0, 3, 6, 10, 8, 4, 1 | (1, 1, 1), (5, 3, 2), (17, 11, 7) |
| $5n+1$ | 35 | 0, 3, 9, 9, 8, 2, 1 | (1, 5, 2), (13, 7, 3), (17, 7, 3) |

A complete 64-residue block gives the same histogram $1,6,15,20,15,6,1$ for each map. The first eight Mahler coefficients of $Q_6\bmod64$ are $0,21,0,36,48,16,8,0$ for $3n+1$ and $0,63,0,60,16,56,8,0$ for $3n-1$. These use a fixed arithmetic coordinate system, so they can differ under reflection. The cycle enumeration solves the affine word equation for *every* word through the indicated length, filters for positive integrality, and replays every retained orbit. This gives a complete period-bounded list without a bound on the initial integer. For instance the minus cycle at 5 is $5,7,10$ and the cycle at 17 is $17,25,37,55,82,41,61,91,136,68,34$.

## The real coordinate and the missing arithmetic theorem

The elementary adelic lift acts on $(x_2,x_3,r)$ by using the parity of $x_2$ to choose the same affine branch on all three coordinates. One can take $r\in\mathbb R$ and mark the invariant positive-integer diagonal $(n,n,n)$ for these three systems. This explicit product carries a skew map. A compact solenoid quotient and a commuting higher-rank action would each require a separate construction. Every finite projection of the positive diagonal onto the two residue coordinates is surjective by CRT. Adding the real factor makes integer height and sign visible, but a product probability with Haar binary marginal still assigns zero mass to the diagonal.

The obstruction is visible along a single real fiber. For $3n+1$, set $x_2=x_3=-1$ and take any $r>0$. Both local entries stay at $-1$, while $r_j=(3/2)^j(r+1)-1$ escapes. This orbit lies off the integer diagonal. Its locally visible all-odd behavior also has positive diagonal witnesses. Put $n=2^m(k+1)-1$. For $0\le j\le m$,
$$
 T^j(n)+1=3^j2^{m-j}(k+1),\qquad o_j(n)=j .
$$
Choosing $3^b\mid k+1$ matches the same fiber mod $3^b$ throughout. The positive witnesses change with $m$. With the minus sign the all-odd diagonal point itself is $+1$. Passing to absolute values at every place still preserves the sign reflection.

**A transfer norm test on positive integers.** Kill the $3n+1$ orbit on reaching 1 and push point masses forward by $U$ on $\ell^1(\{2,3,\ldots\})$. Then $\|U^m\delta_n\|_1$ is the indicator of survival to step $m$. Strong convergence $U^m\to0$ is exactly universal hitting, by density of finite sums and $\|U^m\|\le1$. Nevertheless $\|U^m\|=1$ at every $m$. More sharply, with weight $w(n)=(n+1)^s,\ s\ge0$, the norm is $\|U^m\|=(3/2)^{sm}$. The inequality $T(n)+1\le(3/2)(n+1)$ gives the upper bound and the all-odd positive witnesses give equality. Even this norm on arithmetic point masses measures the worst changing starting value. In a holomorphic formulation one can encode an orbit by $z^n\mapsto z^{T(n)}$, in which cycle sums of monomials are fixed. The Banach space and the particular vectors accessible from the positive integers matter. For a related weighted Bergman operator, hypercyclicity holds independently of the conjecture. [Neklyudov, Functional analysis approach to the Collatz conjecture](https://arxiv.org/abs/2106.11859) · [Vincent Béhani, Linear dynamics of an operator associated to the Collatz map](https://arxiv.org/abs/2303.03203)

### An escape threshold and its entropy obstruction

A non-eventually-periodic orbit of a positive integer has distinct positive entries $n_j$, so $n_j\to\infty$. Telescoping gives
$$
 \log(n_m/n_0)=o_m\log3-m\log2+
       \sum_{j<m,\ n_j\ {\rm odd}}\log(1+1/(3n_j)).
$$
The sum lies between zero and $(1+\log m)/3$ for $m\ge1$, by distinctness and the harmonic sum. Thus every escaping integer orbit has $\liminf o_m/m\ge\theta=\log2/\log3=0.63092975\ldots$. For an actual positive periodic orbit the same identity summed over one period gives the opposite strict inequality $o/m<\theta$, because the correction is positive.

**A residue test for the arithmetic obstruction.** For an infinite word $w$, compute the least nonnegative lift of its first $m$ bits directly from the word,
$
 r_m(w)=\big[-C(w_{<m})\,3^{-|w_{<m}|_1}\big]_{2^m}.
$
The affine equation and the parity bijection give this residue. Compatibility forces $r_{m+1}\in\{r_m,r_m+2^m\}$, so $w$ is the itinerary of an ordinary nonnegative integer precisely when these representatives are bounded, equivalently eventually constant. Let $E_\theta$ consist of all words with lower limiting odd frequency at least $\theta$. The telescoping argument gives an exact identification on positive integers, namely
$
 \{n>0:Q(n)\in E_\theta\}
 =\{n>0:T^j(n)\longrightarrow+\infty\}.
$
To see why a word in $E_\theta$ forces escape, use the strict cycle inequality, since every eventually periodic itinerary has the frequency of its eventual cycle. Thus the escape part is equivalent to the explicit assertion that **every word in $E_\theta$ makes $r_m(w)$ jump infinitely often**. For the all-odd word $3n+1$ gives $r_m=2^m-1$, and $3n-1$ gives $r_m=1$ for $m\ge1$. This is precisely the information lost under residue reflection. Even a dimension bound leaves this question open. For each $p\in(1/2,\theta)$ the number of length-$m$ prefixes with at least $pm$ ones is at most $\exp(mH(p))$ by the binomial bound, and every word of $E_\theta$ has at least $pm$ ones in each prefix from some time onward. Cover by those cylinders of diameter $2^{-m}$ and take $p\uparrow\theta$. The resulting Hausdorff dimension bound is $H(\theta)/\log2\approx0.94996$ in the binary metric. It still allows individual eventually constant lift sequences.

A precise **arithmetic-measure reformulation of exclusion of escape** is the following. For every positive integer with pairwise distinct iterates, at least one weak limit $\mu$ of the empirical measures of its shifted parity itinerary has one-bit frequency $\mu([1])<\theta$. Compactness of the binary shift gives limits, and the one-bit cylinder is clopen. Every such limit is shift invariant. Its cylinder mass is the subsequential odd frequency, so the preceding inequality rules out this alternative for an escaping orbit. Conversely, when all orbits are eventually periodic the quantifier is empty. This criterion is equivalent to exclusion of escape. A stronger demand on the individual limit is $h_\mu(\mathrm{shift})>H(\theta)=0.658459\ldots$ nats for at least one such limit, where $H(p)=-p\log p-(1-p)\log(1-p)$. Indeed $h_\mu\le H(\mu([1]))$, and $H$ decreases from $p=1/2$ to 1. Under the same quantifier over distinct orbits this entropy demand is also vacuous when escape is absent. Neither reformulation supplies an independent rigidity theorem. There is a separate cycle problem. For a primitive word with $C(w)>0$, one must show that $D(w)>0$ and $D(w)\mid C(w)$ force $w=10$ up to rotation. Both the escape and cycle exclusions are open at the required quantifiers.

Rudolph's theorem concerns a probability on the **circle** invariant under both $\times2$ and $\times3$, ergodic for their joint action and of positive entropy for a generator. It gives Lebesgue measure. Host's normality theorem gives an almost-everywhere conclusion for a positive-entropy $\times p$-ergodic measure. Higher-rank solenoid rigidity requires commuting automorphisms and structural assumptions on the action. A Collatz empirical limit is shift invariant. Its affine branches satisfy $F_1F_0-F_0F_1=d/4$ on the real coordinate. Positive shift entropy by itself is insufficient, as a Bernoulli process with odd probability $0.7$ illustrates. To apply a rigidity theorem one would have to construct a factor with the required independent invariances and entropy, and prove that the resulting measure determines the parity frequencies of this fixed arithmetic orbit. Periodic orbits have zero entropy. A divergent positive orbit can also lose all mass on a noncompact real coordinate. These are concrete missing hypotheses. [Rudolph, $\times2$ and $\times3$ invariant measures and entropy](https://doi.org/10.1017/S0143385700005629) · [Host, Nombres normaux, entropie, translations](https://doi.org/10.1007/BF02761660) · [Einsiedler and Lindenstrauss, Rigidity properties for commuting automorphisms on tori and solenoids](https://arxiv.org/abs/2101.11120)

Tao's Theorem 1.3 says that for **each** $f(N)\to\infty$, the orbit minimum is less than $f(N)$ outside a set of logarithmic density zero. It is already a theorem on integer starts and exploits $3$-adic Fourier estimates. A fixed cutoff $f=1$ or $2$ is outside the theorem, and even a logarithmic-density-one basin could omit an exceptional orbit. Neither Haar-typical parity nor Tao's transport gives one of the preceding entropy limits for each integer. [Tao, Theorem 1.3 and Remark 1.4](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/almost-all-orbits-of-the-collatz-map-attain-almost-bounded-values/1008CC2DF91AF87F66D190C5E01C907F)

### A sign-sensitive transfer estimate sufficient for the whole conjecture

Consider the unproved short-interval estimate, with absolute constants $C\ge1,\ A\ge0$,
$$
 \tag{*}\sum_{1\le n\le H}2^{o_m(n)}
     \ \le\ C H^A(3/2)^m
       \qquad (H\ge1,\ m\ge0).
$$
On a complete block $H=2^m$ the left side is **exactly** $3^m$ by the parity bijection. The hard range is $H\ll2^m$. For one fixed $n$, use $H=n$ and positivity to get $o_m(n)\le\log_2 C+A\log_2 n+m\log_2(3/2)$. Until the orbit reaches $\{1,3,5\}$, every odd entry is at least 7. Multiplying the step ratios gives
$$
 T^m(n)\le n\,2^{-m}(22/7)^{o_m(n)}.
$$
Since $\log_2(3/2)<3/5$ and $(22/7)^3<2^5$, the right side is bounded by a fixed power of $n+1$ times an exponentially decreasing function of $m$. A positive integer cannot satisfy that indefinitely. All three small inputs reach 1, so (*) implies **both** cycle exclusion and exclusion of escape.

In fact (*) is equivalent, up to constants, to the stronger assertion that total *compressed* stopping time is $O(\log(2+n))$ uniformly. The displayed decay gives the forward direction. Conversely if 1 is reached by time $t\le B\log_2(2+n)$, alternating bits thereafter give $o_m(n)\le m/2+t/2+1$. Summing $2^{o_m(n)}\le2(2+n)^{B/2}(\sqrt2)^m$ proves (*). Allowing an arbitrary constant for each fixed height would remove the logarithmic time bound and essentially restate convergence. The comparison identifies the strength a short-interval spectral estimate would have to earn.

Here are values of the ratio to the full-block benchmark, $R_m(H)=\sum_{n\le H}2^{o_m(n)}/(H(3/2)^m)$, at $m=32$. Values shown are rounded from exact fractions.

| System | $H=1$ | $H=16$ | $H=64$ |
|---|---:|---:|---:|
| $3n+1$ | 0.151901 | 0.097311 | 1.731727 |
| $3n-1$ | 9954.961195 | 1538.146012 | 420.840759 |
| $5n+1$ | 0.037975 | 0.483590 | 0.543075 |

The $+$ example at $H=64$ disproves pointwise domination by the Haar mean with prefactor $H$ and constant 1. For $3n-1$, $R_m(1)=(4/3)^m$ disproves (*) even with arbitrary fixed $A,C$. For the 5-map the slope threshold for escape is $\log2/\log5<1/2$, and a fair-looking parity frequency can accompany positive slope. These finite data establish no asymptotic estimate for the $+$ map.

## Wave 2 challenges

- **1A.** For the cycle equation, test divisibility *together with the real sign* of $D(w)$. The words for the minus cycles at 1, 5 and 17 give integral negative starts for the plus map. Any criterion using only valuations and absolute divisibility must explain how it excludes the wrong sign. An integrality sieve for periodic words also needs a separate lemma for aperiodic escape.
- **1C.** Make the ranking depend on a quantity that changes along the positive diagonal and measure its cost against the starting height. At any fixed modulus and any fixed horizon the all-odd path is realized arbitrarily high. A block-length descent rule has to allow the lookahead to grow, or provide a well-founded quantity that decreases even along this initial real ascent.
- **1D.** Test proposed spectral estimates with the reflected orbit at $+1$ for $3n-1$, the positive shadows $2^m(k+1)-1$ for $3n+1$, and the all-odd $3$-adic adding-machine fiber for $5n+1$. For (*) specifically, compare a proposed exceptional-set bound with the mass of an individual integer at $H\ll2^m$. A bound larger than that mass can lose exactly the orbit under investigation.

## Verification

Run these commands from the repository root.

~~~sh
lake env lean Collatz/Wave1/AdelicSpectral.lean
python3 -B scripts/wave1_1b.py
python3 -B scripts/wave1_1b.py --a 1 --b 3 --bits 4 --period 8
~~~

The Lean command checks the isolated file directly with the pinned toolchain. The 18 printed axiom lists are subsets of $\{\mathtt{propext},\mathtt{Quot.sound},\mathtt{Classical.choice}\}$. The Python commands use only the standard library. The default run checks binary precision 6 for the parity experiment, joint moduli through 36, exact fourth powers against all 16 lifts, and every word of lengths 1 through 12 for cycles. The second run checks the odd modulus 27 and joint modulus 54. The spectral formulas for arbitrary moduli and the conditional bridge (*) have the proofs and hypotheses given above. The conjecture itself remains open.
