# Wave 216-Astra: Global Cycle Spectrum of the `3x + b` Family, Almost-All Denominator Law & Coprime Rigidity (`Test 558`), and Unrestricted Additive Energy ($E_+ \ll n^{3-c}$), Multiplicative Expansion ($|BB|,|B/B| \gg_\epsilon n^{4/3-\epsilon}$), `k-AP`, & Perfect-Power Orbit Structure (`Test 559`)

> **Methodology (`docs/METHODOLOGY.md`, 0 LOC Lean):** Two major structural investigations verified by independent exact-arithmetic C11/Python replay suites (`0` errors under `240 MB` virtual-memory and `12 s` per-step caps).
> - **Part I (`Test 558`, Candidate Dossier #232A):** Global `3x + b` cycle spectrum: sharper prime family $c(4^p - 3^p; p, 2p) \sim (4^p - 3^p)/(2\sqrt{\pi}\,p^{3/2})$ beating the entropy benchmark to exponent `1` (crediting Lagarias 1990 Thm 3.3); almost-all denominator law ($K \le c \log_2 B$ aggregate count $B^{H_2(\min(c, 1/2)) + o(1)}$, concentrated on $B^{o(1)}$ denominators) and super-polylog mean fluctuations for $c \ge 1/2$; coprime bounded-dictionary structural theorem ($\gcd(K, S) = 1 \implies b = D^{1 - o(1)}$); and exact global census of all `3,333` admissible odd $b \le 10,000$ (`0` offsets missing a primitive cycle, `18,218` primitive cycles with min $\le 10^5$, max $K_{\min} = 1,136$ at $b = 8431$) plus exact global $b_{\min}(K)$ for all $K = 1 \dots 167$ (`5.56 s` replay, `10/10` checksums OK, `0` errors; under Stage-2 audit in `Wave 166`).
> - **Part II (`Test 559`, Candidate Dossier #232B):** Unrestricted additive, multiplicative, arithmetic-progression, & perfect-power bounds **independent of $h = m_3$**: with explicit $c = 1/30{,}000{,}000$, $E_+(B) \ll n^{3 - c}$, $|B \pm B| \gg n^{1 + c}$, and $L_{\mathrm{AP}}(B) \ll \min\{n^{1-c}, (X/M)^{\log_3 2}, 2^{a_{\max}}\}$; multiplicative expansion $|B \cdot B|, |B / B| \gg_\epsilon n^{4/3 - \epsilon}$, geometric progressions $O(\sqrt{n})$, rank-1 subgroup ratios $O(n \log n)$; unique two-step square chain $1 \to 1 \to 1$ ($u^2 \to v^2 \to w^2$); all mixed-exponent perfect powers occupy $O(n / \log n)$ positions; and exact census across `255` integer control cycles, `54` delay records, `38` Mersenne starts, & `66` polynomial cycles (`5.75 s` replay, `0` errors).

---

## Part I — Wave 216-Astra-A (`Test 558`): Global Cycle Spectrum of the `3x + b` Family & Coprime Denominator Rigidity

# The denominator spectrum of positive rational Collatz cycles

## Abstract

[P] Let $c(b;K,S)$ count positive cycles of exact reduced denominator $b$ with $K$ odd steps and $S$ shortcut steps in a least period. Write $D=2^S-3^K>0$. For $K/S$ bounded away from zero and one, we obtain the uniform asymptotic
$$
 c(D/m;K,S)\sim\frac1S\binom SK\,\frac{\varphi(D/m)}{D}
 \qquad(m\mid D,\quad \ln m\le c_0 S/\ln S)
$$
for a sufficiently small fixed $c_0>0$. This gives an explicit family of size asymptotic to $b/(2\sqrt\pi K^{3/2})$ at $b=4^K-3^K$ for prime $K$. Lagarias had already established a lower growth exponent of one.

[P] Put $L=\log_2 B$. With $H_2$ denoting binary Shannon entropy and for every fixed $c>0$, the count over $b\le B$ and $K\le cL$ is $B^{H_2(\min(c,1/2))+o(1)}$. Only $B^{o(1)}$ denominators contribute. Below $c=1/2$ we give an arithmetic asymptotic equivalent. At and above $1/2$, the mean exceeds every power of $\ln B$ along a subsequence. Yet at any individual denominator the contribution of all $K\le b^{o(1)}$ is $O(\varphi(b)/\ln b)$.

[P] A different result addresses extreme cancellation. For primitive concatenations of at most $m$ powers of words from a fixed finite dictionary, $b\ge D^{1/m-o(1)}$. For coprime $(K,S)$ in this class, $b=D^{1-o(1)}$. With a growing dictionary, one exact denominator can receive $b^{H_2(1/\log_2 3)-o(1)}$ cycles even when $b=D^{o(1)}$ on the critical line.

[C] Two exhaustive censuses cover all 3,333 admissible offsets through 10,000. They certify 18,218 primitive cycles with minimum at most 100,000 and 16,751 with $K\le167$. Every offset has a primitive cycle. We determine its least odd period and the unrestricted minimum denominator for each $1\le K\le167$.

[H] The unrestricted maximum and mean, universal existence and finiteness, universal eventual periodicity, and the general coprime power bound remain unresolved. No result here settles the integer Collatz conjecture.

**Reading convention.** [P] denotes a mathematical proof or an explicitly identified theorem input, [C] an exact finite computation, [R] a rejected inference or limitation, and [H] a hypothesis or open question. A tag governs its paragraph, ensuing proof, displays and tables until the next tag. These are paper arguments. The finite checks do not certify the asymptotics or establish priority.

## 1. Scope and provenance

[P] Throughout $b$ is a positive integer prime to six. $T_b$ halves even integers and sends odd $x$ to $(3x+b)/2$. The map $x\mapsto x/b$ conjugates this to the rational shortcut with offset one, using parity in the odd-denominator rationals. Indeed $\gcd(T_bx,b)=\gcd(x,b)$ on both branches, including for composite $b$. In a cycle this common gcd is one exactly when the reduced denominator is $b$. A cycle of gcd $g$ is $g$ times a primitive cycle at $b/g$. Thus the total count is $\sum_{d\mid b}c(d)$, also with a common period cutoff. Under a minimum cutoff $X$ the summand at $d$ must instead use $Xd/b$.

[P] The positive shortcut cycle $\{b,2b\}$ is primitive only at $b=1$. At prime $b$, every nonprimitive cycle scales a cycle of $T_1$. Asserting that this leaves just the displayed one assumes the no-other-cycles assertion for $T_1$. Reinserting the omitted even value after every odd step gives the ordinary uncompressed map. Its period is $S+K$, and the ordinary trivial cycle is $\{1,4,2\}$. Thus $c(1)=1$ is precisely the cycle half.

### What was already known

| Status | Source and relevant scope |
|---|---|
| [P] | [Lagarias, *The set of rational cycles for the 3x+1 problem* (1990), §§2–4](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf) gives the parity parametrization after Böhm–Sontacchi, primitive correspondence, existence and finiteness conjectures, arbitrarily long compulsory periods, large values and aggregate upper bounds. Theorem 3.3 already uses balanced words. Its written counting step on p. 43 needs a factor of two for rotations and a period correction. The positive proof below avoids both issues. Theorem 4.3 cuts off shortcut period. |
| [P] | [Eliahou (1993)](https://doi.org/10.1016/0012-365X(93)90052-U) and [Halbeisen–Hungerbühler, *Optimal bounds for the length of rational Collatz cycles*](https://people.math.ethz.ch/~halorenz/publications/pdf/collatz.pdf) study period bounds and extremal minima. [Brox (2000)](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9229.pdf) proves finiteness with few descents. [Simons–de Weger (2005)](https://math.deweger.net/papers/%5B35%5DSidW-3n%2B1-ActaArith%5B2005%5D.pdf) treat cycles with prescribed numbers of circuits. The number of circuits differs from $K$. |
| [P] | [Belaga–Mignotte, *Cyclic structure*](https://www.researchgate.net/publication/2459588_Cyclic_Structure_of_Dynamical_Systems_Associated_with_3xd_Extensions_of_Collatz_Problem) treat the positive family and report extensive computations through 19,999. [Belaga, *Effective polynomial upper bounds*](https://www.impan.pl/shop/en/publication/transaction/download/product/82606) gives perigee and fixed-odd-length bounds, building on their earlier work. The present computation makes specific finite completeness claims. |
| [P] | [Krasikov–Lagarias](https://www.impan.pl/shop/en/publication/transaction/download/product/81918) give lower bounds for predecessors. [Tao](https://arxiv.org/abs/1909.03562) proves almost-boundedness in logarithmic density. Neither result alone gives eventual recurrence. |
| [P] | Relevant recent manuscripts include [the fixed-divisor asymptotic](https://rstation.ai/problems/collatz/papers/245/v2), [the small-discrepancy and periodic-piece analysis](https://rstation.ai/problems/collatz/papers/259) and [the note on aggregate logarithmic gaps and denominator concentration](https://rstation.ai/r/collatz/posts/173). The growing-modulus estimate below is proved directly. |
| [P] | The accompanying `estimates.md` preserves the earlier mathematical arguments used for the seventh-power separation estimate, interval drift and basin density. The two four-prefix dictionaries in §6 are inherited constructions. We vary their coefficients or suffixes and count the resulting distinct cycles. |

[R] A statement about all rational cycles may include negative cycles. Here every lower bound uses positive cycles. Finiteness, existence, and eventual periodicity are three separate assertions. Changing the sign exchanges which side of $2^S=3^K$ supplies positive cycles.

### Words, periods and the gap

[P] For a shortcut bit word $w$ of length $S$, let $0\le t_0<\cdots<t_{K-1}<S$ be its ones. Set
$$
 Q(w)=\sum_{j=0}^{K-1}3^{K-1-j}2^{t_j},\quad
 D=2^S-3^K,\quad \Lambda=S\ln2-K\ln3,\quad \lambda=\log_2 3.
$$
For a gap word $a_i\ge1$ the corresponding bits are the concatenation of $10^{a_i-1}$, so $t_j=\sum_{i<j}a_i$. Composition gives $2^S T_b^S x=3^Kx+bQ$. In particular $Q(uv)=3^{K_v}Q(u)+2^{S_u}Q(v)$. If $K>0,D>0$, the rational root $Q/D$ has precisely this parity word. The first bit is its residue modulo two and one step carries it to the rotated root. Conversely a positive cycle has $D>0$ and this root. Its denominator is
$$
 b(w)=D/\gcd(D,Q(w)).
$$
The denominator is rotation invariant. The shortcut word is aperiodic precisely for least period $S$. We identify cyclic rotations. Repetitions do not produce additional cycles. Thus the primitive necklace count at this signature is
$$
 P(K,S)=\frac1S\sum_{d\mid(K,S)}\mu(d)\binom{S/d}{K/d}.
$$
This follows by inversion over repetition multiplicity. The odd-step representation counts the same necklaces, with $K$ possible odd marks.

[P] At odd states $x_i$ of an integer realization, writing $M=\min x_i$,
$$
 \Lambda=\sum_{i<K}\ln(1+b/(3x_i)),\qquad
 M\le\frac{b}{2^{S/K}-3}\le\frac{bK}{3\Lambda},
 \qquad S\le K\log_2(3+b).                                      \tag{1}
$$
There are finitely many words for each fixed $K,b$. Every $K$ admits a primitive positive word, for instance $1^K0^K$. Hence $\lim b_{\min}(K)=\infty$ is equivalent to finiteness for every admissible $b$. One direction uses finitely many denominators in a bounded interval, the other uses (1) to force unbounded weights from infinitely many cycles at one denominator.

[P] We use the published [Bondareva–Luchin–Salikhov estimate, Theorem 1, p. 18](https://m.mathnet.ru/php/getFT.phtml?jrnid=cheb&option_lang=rus&paperid=619&what=fullt#page=4) with constant term zero. For $\nu=4.116201$, it gives $\Lambda\gg K^{-\nu}$ when $0<\Lambda\le1$, after absorbing finitely many exceptions. Thus $\ln D=S\ln2+O(\ln(2S))$ uniformly for positive words. The exponent on a linear form is one less than the corresponding quotient irrationality exponent. A convergent, even with a very large next partial quotient allowed by this bound, cannot change the limiting power by shrinking $D$ alone.

## 2. A uniform denominator law

[P] **Theorem 1.** Fix $0<\epsilon<1/2$ and $\rho=K/S\in[\epsilon,1-\epsilon]$. For sufficiently small $\delta_\epsilon>0$, uniformly over $D>0$ and $m\mid D$ with $\ln m\le\delta_\epsilon S/\ln S$, put $b=D/m$. Then
$$
 c(b;K,S)=(1+o(1))\,\frac{\binom SK}{S}\frac{\varphi(b)}D .         \tag{2}
$$
In total variation the law of $b(w)$ on uniform primitive necklaces tends to the measure $\varphi(d)/D$ on $d\mid D$. In particular $b(w)\ge D/S^{f(S)}$ with probability tending to one for every $f(S)\to\infty$.

### 2.1 A Fourier estimate with an increasing modulus

[P] For each fixed $A>0$ there is $\eta=\eta(A,\epsilon)>0$ such that for a uniform bit word of weight $K$,
$$
 \Pr(Q\equiv a\bmod M)=M^{-1}(1+O(S^{-A})),\qquad
 (M,6)=1,\quad \ln M\le\eta S/\ln S.                              \tag{3}
$$
The assertion is automatic for $M=1$. Group bits into adjacent pairs, numbered from zero. Reveal the pair weights $w_i$ and any leftover bit. Mixed orientations are independent fair choices. Changing $10$ to $01$ changes $Q$ by $4^i3^{K-1-\sum_{j<i}w_j}$. For frequency $t\ne0\bmod M$ the conditional characteristic function therefore has modulus
$$
 \prod_{i:w_i=1}|\cos(\pi t_i/M)|,\qquad
 t_0=t3^{K-1},\qquad 3^{w_i}t_{i+1}\equiv4t_i\pmod M,
$$
where here $t_i$ denote centered frequency residues. None vanishes.

[P] Choose the least $u$ with $4^u>M$, and make consecutive blocks of $n=C_\epsilon(u+1)$ pairs with a fixed sufficiently large integer $C_\epsilon$. Condition only on each complete block's total weight and the remaining bits. A block is good if each symbol occurs at least $\epsilon n$ times. Except with probability $\exp(-\Omega_\epsilon(S))$, at least half the complete blocks are good. Indeed use independent Bernoulli-$\rho$ bits, a binomial tail $\le2e^{-c_\epsilon n}$ per block, a union bound over subsets of blocks, then divide by the probability $\gg S^{-1/2}$ of the required weight. Increase $C_\epsilon$ even for small $u$. The unused remainder is $o(S)$.

[P] Conditional on the totals, the blocks are independent and each incoming frequency is a fixed unit multiple of $t$. In the first $u+1$ pairs of a good block the conditional chance of a mixed pair given its past is bounded below by a constant $p_\epsilon>0$. This is sampling without replacement with at least $\epsilon n-2u$ copies of each symbol still available. Call a phase large if $|t_i|\ge M/13$ and let $N$ count large phases in those pairs. With $Z$ their product of orientation factors, including a factor one for unmixed pairs, some $a_\epsilon>0$ gives
$$
 \mathbb E(Z^2 e^{a_\epsilon N})\le1,\qquad
 F(t):=\mathbb E Z\le(\mathbb E e^{-a_\epsilon N})^{1/2}.
$$
For the first inequality iterate conditional expectation, since largeness is known before revealing the pair and the conditional squared factor is at most $1-p_\epsilon\sin^2(\pi/13)$ at such a phase. The second is Cauchy–Schwarz.

[P] For a fixed internal weight path the first $u$ integers
$$
 d_i=(4t_i-3^{w_i}t_{i+1})/M\in[-6,6]
$$
encode the incoming frequency injectively. Equal carries force $4^u$ to divide the difference of the final residues, of magnitude less than $M$, hence equality back to the start. The zero vector is reserved for zero frequency. Every nonzero carry touches a large phase, so its support has size at most $2N$. If there are $j$ good blocks, Jensen's inequality for $j/2\ge1$ gives for each
$$
 \sum_{t\ne0} F(t)^j
 \le \mathbb E\sum_{t\ne0}e^{-a_\epsilon jN/2}
 \le (1+12e^{-a_\epsilon j/4})^u-1.
$$
Hölder across the $j$ blocks gives the same bound on the sum of absolute nonzero Fourier coefficients. The incoming permutations preserve the sums. Bad total configurations cost at most $M e^{-\Omega_\epsilon(S)}$. Since $j\gg_\epsilon S/(u+1)$, sufficiently small $\eta$ makes the bound $O(S^{-A})$. Inversion proves (3). No distribution of actual integer orbits was assumed.

### 2.2 Sieving to the exact denominator

[P] The event is $m\mid Q$ with $q\nmid Q/m$ for each prime $q\mid b$, even when $q\mid m$. Start with primes $q\le S^5$ and truncate inclusion–exclusion at the consecutive even and odd orders around $(\ln S)^2$. The moduli $md$ used have $\ln d=O(\ln^3 S)$. Apply (3) with $A=10$. The accumulated error is at most
$$
 O(S^{-10}/m)\prod_{q\mid b}(1+1/q)=O(S^{-9}/m).
$$
Indeed $\omega(b)\le S$ and the $i$th distinct prime is at least $i+1$. The same comparison gives $\varphi(b)/b\ge1/(S+1)$. The omitted model tail is smaller than $S^{-10}/m$ by the factorial bound $(\sum_{q\mid b}1/q)^r/r!$ at the truncation order $r$. For $S^5<q\le(mS)^J$ use (3) individually on $mq$ and the union bound, losing $O(S^{-4}/m)$ in probability. Here $J$ will be fixed first and $\delta_\epsilon$ chosen small enough for all these uses of (3). The missing Euler factors cost the same order.

[P] Repetitions contribute at most $S2^{SH_2(\rho)/2}$ rooted words and can now be removed. For a larger prime $q\mid b$, a surviving necklace with $mq\mid Q$ is a cycle at offset $D/(mq)$. Its minimum by (1) and $\Lambda\ge D/2^S$ is at most $K2^S/(3mq)$. Set $\ell=\lceil S-\log_2(mq)\rceil$. A length-$\ell$ shortcut prefix fixes one residue of the start modulo $2^\ell$, since the odd multiplier is a unit and the offset is fixed. At most $O(S)$ possible minima share a prefix. Each such prefix has Bernoulli-$\rho$ probability at least
$$
 2^{-SH_2(\rho)}(1-\epsilon)^{-(S-\ell)}
$$
by completing it with its actual suffix. Thus at most $O(S2^{SH_2(\rho)}(mq)^{-\kappa})$ necklaces occur, $\kappa=-\log_2(1-\epsilon)>0$. Summing over at most $S$ primes and taking $J\kappa>8$ makes this negligible even relative to $2^{SH_2(\rho)}/(mS^{5/2})$. Dividing the earlier rooted counts by $S$ proves (2).

[P] If $U$ is uniform modulo $D$, then $D/\gcd(U,D)$ has the stated totient law. Its expectation of $\ln\gcd(U,D)$ is at most $\sum_{q\mid D,\ q\ {\rm prime}}\ln q/(q-1)=O(\ln S)$, by the elementary Chebyshev bound up to $S$ and $\ln D\le S\ln2$ above $S$. Markov gives negligible model mass outside the range of (2). Inside, uniform relative errors sum to $o(1)$ after normalizing by $P(K,S)$. The remaining actual mass is negligible by subtraction. This gives total variation and the stated typical lower bound.

[R] Total variation says nothing comparable about an individual extremely small $b$. Extrapolating (3) to $M=D$ would spend nearly $S$ bits of modulus, outside its proved range.

### 2.3 Individual large counts

[P] For any large prime $p$ take $K=p,S=2p,D=4^p-3^p$. Each prime $q\mid D$ has $\operatorname{ord}_q(4/3)=p$ since $4-3=1$. Hence $q\equiv1\bmod 2p$ for odd $p$, and $\sum_{q\mid D,\ q\ {\rm prime}}1/q\ll(\ln p)/p$ by ordering at most $2p$ factors. Consequently
$$
 c(D;p,2p)\sim\frac{\binom{2p}p}{2p}
 \sim\frac{D}{2\sqrt\pi\,p^{3/2}},\qquad
 \limsup_{b\to\infty}\frac{\ln c(b)}{\ln b}\ge1.                    \tag{4}
$$
The limsup can be read over positive counts, with infinity allowed. This gives $c(b)\ge M$ for every prescribed $M$ on an infinite family, and $c(b)>b^\alpha$ there eventually for each $\alpha<1$.

[P] There is an elementary proof independent of (2). On a cycle of $T_d$ consider $\log_2\max(x,2d)$. Each odd step gains at most $\log_2(7/4)<5/6$, each even step above $4d$ loses one. A balanced cycle has at least $p/6$ states at most $4d$. Disjointness gives at most $24d/p$ such cycles. The only proper powers are the two alternating words. Every proper denominator lifts to at least one $T_{D/q}$. Therefore
$$
 \frac{\binom{2p}p-2}{2p}-\frac{24D}{p}\sum_{q\mid D,\ q\ {\rm prime}}\frac1q
 \le c(D;p,2p)\le\frac{\binom{2p}p-2}{2p}.
$$
The relative loss is $O(\ln p/\sqrt p)$. This also proves that the selected denominators grow, which is needed in a divisor pigeonhole argument.

[P] On the critical line $S=\lceil\lambda K\rceil$, (2) at $m=1$ gives $c(D;K,S)=D^{h+o(1)}$, $h=H_2(1/\lambda)$. This holds for every sufficiently large $K$. Along upper convergents the $S^{-3/2}$ factor in the necklace count matters. The two-logarithm bound makes the effect of the next partial quotient only polynomial in $K$. This leaves the unrestricted maximum open.

[C] When both $p$ and $D$ are prime, the only smaller denominator is one. Equality in $\prod(3+1/x_i)\le4^p$ would require all odd states equal to one. Thus the upper endpoint above is exact. Trial division and an order certificate give the following individual counts.

| $p$ | $b=4^p-3^p$ | Exact $c(b;p,2p)$ |
|---:|---:|---:|
| 7 | 14,197 | 245 |
| 17 | 17,050,729,021 | 68,635,477 |
| 59 | 332306984815842876487217260305275077 | 206412709386903552066428869508701 |

[C] At $p=59$ the order of two modulo $D$ is $D-1$. The script verifies the complete factorization of $D-1$, primality of its factors and nonidentity at each prime quotient. This forces $D$ prime. These counts are lower bounds on unrestricted $c(b)$.

## 3. Summation over denominators

[P] Let $A(B,T)=\sum_{b\le B,(b,6)=1}\sum_{K\le T,S}c(b;K,S)$, $L=\log_2 B$, and $T=\lfloor cL\rfloor$. The number of admissible offsets is $B/3+O(1)$. Divide by this for their empirical mean or by $B$ for the normalization over all integers.

[P] **Theorem 2.** For fixed $c>0$, put $h_c=H_2(\min(c,1/2))$. Then
$$
 A(B,T)=B^{h_c+o(1)},\qquad
 \#\{b\le B:c(b;K\le T)>0\}=B^{o(1)}.                              \tag{5}
$$
The maximum truncated count up to $B$ is also $B^{h_c+o(1)}$. For $0<c<1/2$ an asymptotic equivalent retaining arithmetic fluctuations is
$$
 A(B,T)\sim
 \sum_{\substack{1\le K\le T,\ S\ge K\\0<D=2^S-3^K}}
 \frac{\binom SK}{S D}\sum_{\substack{d\mid D\\d\le B}}\varphi(d).    \tag{6}
$$
One can truncate (6) at $S=C_c L$ for a sufficiently large constant. For $c\ge1/2$ and each $0<a<32\sqrt e/15$ there are arbitrarily large $B$ with
$$
 A(B,T)/B\ \ge\ \exp\big((\ln\ln B)^a\big).                          \tag{7}
$$

### 3.1 Large shortcut periods at small odd weight

[P] At most $2K$ shortcut states exceed $b$. Indeed on each excursion above $b$, the clipped height $\log_2\max(x/b,1)$ gains at most one at an odd step. Every high even step except possibly the exit loses one. If there are $n$ high odd steps and $e$ excursions, $n+e\le K$. Hence there are at most $K+e$ high even steps. If the whole cycle is high the same argument has $e=0$.

[P] For $S>CL$ with $C>2c+3$, take $r=\lceil2L\rceil+1$. Some start $x\le b$ sees at most $rK/(S-2K)$ ones in its next $r$ bits, since all circular windows together have $rK$ ones. Equal prefixes for $x/b,x'/b'$ force $2^r\mid xb'-x'b$ by the affine formula. The difference has magnitude at most $B^2<2^r$. Equality of reduced fractions identifies the cycle across all denominators. Thus the entire tail costs at most $B^{2H_2(c/(C-2c))+o(1)}$ when the argument of $H_2$ is below $1/2$. Its exponent can be made arbitrarily small.

[P] For $S\le CL$ there are $O_c(L^2)$ signatures and $\tau(D)=B^{o(1)}$ divisors per signature by the classical divisor bound. This proves the support assertion, letting $C$ grow after taking upper exponents. Below $S\le\lfloor L\rfloor$ count words directly. Above it, (1) bounds each minimum by $B L^{O(1)}$. Its first $\lfloor L\rfloor$ bits have at most $T$ ones, with only $L^{O(1)}$ representatives per prefix at fixed $b$. This proves the upper exponent. For the lower bound take $S=\lfloor L\rfloor$, so every positive denominator qualifies. For $c<1/2$ use $K=T$, giving $\gg_c B^{h_c}/L^{3/2}$. For $c\ge1/2$ sum over a half-central window of width $\asymp\sqrt L$ just below $S/2$, giving $\gg B/L$. Proper powers are negligible by inversion. The maximum follows by pigeonholing over the support.

[P] In fact the typical value is zero for **every prescribed** $T=B^{o(1)}$. By (1), $S\le U=T\log_2(B+3)$. The union $\mathcal P$ of prime divisors of all possible positive differences satisfies $\sum_{q\in\mathcal P}\ln q=O(TU^2)$. All supported $b$ use only these primes. Summing their logarithms over $b\le B$ costs at most $B\sum_{q\in\mathcal P}\ln q/(q-1)=O(B\ln(2+TU^2))$, splitting at $TU^2$ as above. Divide by $\tfrac12\ln B$ and add $\sqrt B$. This gives $o(B)$, also when restricted to admissible integers. For primes in $[B/2,B]$ the elementary product bound alone gives at most $O(TU^2/\ln B)$ possibilities. Absence of a short cycle says nothing about absence of a cycle.

### 3.2 Proof of the arithmetic main term

[P] Fix $c<1/2$, $l=\lfloor L\rfloor$. It suffices to make discarded actual and model counts $o(2^{Lh_c}/L^{3/2})$. The actual $S>CL$ tail has already been handled. In the model $D\asymp2^S$ there. For every $K\le cL$,
$$
 \binom SK\le 2^{Lh_c}(1-c)^{-(S-L)}
$$
by Bernoulli weighting. The model denominator proportion is at most $\tau(D)B/D$. Since $2(1-c)>1$ and $\tau(D)=\exp(o(S))$, its tail is geometrically small for sufficiently large $C$.

[P] For $S\le l$ the model counts all words divided by $S$ and only the repetitions need be discarded. Their cost per signature is $\le S2^{L h_c/2}$ by monotonicity of $S H_2(K/S)$ at fixed $K$. For $l<S\le CL$ write $v=S-l$, $j=\lfloor\log_2(B/b)\rfloor$, $r=l-j$. Then $m=D/b\asymp 2^{v+j}$ and $S>2K$. Here $M\le b$. Each possible $r$-bit prefix from a state $\le b$ has at most three representatives at fixed $b$. Prefix counting with Bernoulli parameter $c$ costs at most
$$
 O_c(2^{L h_c}(1-c)^j).
$$
For $K\le cL/2$ it saves another factor $(c/(1-c))^{cL/2}$. This excludes those weights even after divisor summation. The same extra factor applies to the model by the previous binomial bound.

[P] A saving in $v$ is also needed. Put $w=\lfloor(1-2c)L/3\rfloor$, $h'=\min(v,w)$. For $j\le w$ one has $r-h'>2K$ for large $L$. From the minimum choose a low state $\le b$ at an index $i\in[h',r-1]$ using §3.1. If the preceding $h'$ bits have at least $ch'/2$ ones, the $r$ bits starting at $i$ have at most $cL-ch'/2$ ones since $r+h'\le S$. Otherwise the original $r$ bits contain a sparse interval of length $h'$. Its Bernoulli-$c$ probability is at most $r\exp(-\kappa_c h')$ by the binomial tail bound. In both cases the prefix count gains $O_c(L e^{-\kappa'_c h'})$ for some $\kappa'_c>0$. When $j>w$ the saving in $j$ alone suffices. Since $v\le CL$, for some $\xi>0$ the count per $b$ is bounded by
$$
 O_c(L 2^{Lh_c}e^{-\xi(v+j)}).
$$
The model contribution per divisor satisfies the same estimate after decreasing $\xi$, using $\varphi(b)/D\le1/m$ and $2(1-c)>1$.

[P] For fixed $0<\sigma<1$ the number of candidate $m$ in this cell is
$$
 \ll 2^{\sigma(v+j)}\prod_{q\mid D,\ q\ {\rm prime}}(1-q^{-\sigma})^{-1}
 \le 2^{\sigma(v+j)}\exp(O_{\sigma,C}(L^{1-\sigma})).
$$
The last estimate orders $O_C(L)$ distinct primes. Choose $\sigma\ln2<\xi/2$. All cells $v+j>\delta L/\ln L$ are negligible for every fixed $\delta>0$, even after polynomially many choices of indices. In the remainder $K/S$ is bounded away from both endpoints. Take $\delta$ sufficiently small for (2), and sum its uniform relative error against nonnegative terms. This proves (6). It is a divisor sum with no orbit search or unknown cycle counts on the right.

### 3.3 Large averages in the central range

[P] Use [Lichtman, Theorem 1.1](https://arxiv.org/pdf/2211.09641#page=1) with shift one. For fixed $15/(32\sqrt e)<\theta<1$, there are $n\gg X/(\ln X)^C$ primes in $(X,2X]$ with largest prime factor of $p-1$ at most $X^\theta$. The earlier [Baker–Harman theorem](https://matwbn.icm.edu.pl/ksiazki/aa/aa83/aa8342.pdf) also suffices for a slightly smaller range. Put
$$
 H=\prod_{q\le X^\theta,\ q\ {\rm prime}} q^{\lfloor\log_q(2X)\rfloor},
 \quad K=H^3,\quad S=2K+H,\quad R=\prod_{p\ {\rm selected}}p .
$$
Then $p-1\mid H$, so $R\mid D$. Chebyshev's estimates give $\ln H\asymp X^\theta$. Also $\ln R=O(X\ln X)=o(H)$. Among the $2^n$ squarefree divisors of $R$ one dyadic interval $[M,2M)$ contains at least $2^n/O(X\ln X)$ of them. Take $B=\lfloor D/M\rfloor$. Then $L\ge2K$ for large $X$, and these distinct $m$ give distinct $b=D/m$ in $(B/2,B]$. By (2), $\varphi(b)/b\ge1/(S+1)$ and the central binomial estimate ($H=o(\sqrt K)$), each contributes $\gg B/S^{5/2}$. Since $\ln\ln B\asymp X^\theta$, this proves (7) by choosing $\theta$ with $a\theta<1$.

[R] The gain in (7) comes from many denominators. It is compatible with every one of them carrying $o(b)$ short cycles. For $c\ge1/2$ the exact subpower factor in the full mean remains open here.

## 4. Uniform bounds from periodic states

[P] Let $\mathcal P_b$ be the union of all positive periodic states of $T_b$. The restriction of $T_b$ to this set is a permutation, even if there are infinitely many cycles. For every $h<\beta\le1$ the elementary argument below proves
$$
 \#\{x\in\mathcal P_b:x\le X,\ (x,b)=1\}
 \ll_\beta\varphi(b)(X/b)^{\gamma}\quad(X\ge b),\qquad
 \sum_{C\ {\rm primitive\ at}\ b}\Lambda_C^\beta\ll_\beta\varphi(b)       \tag{8}
$$
for some $\gamma<\beta$. **With the earlier interval drift estimate** in `estimates.md` §§6–7.3, the same conclusions hold for $\beta=0.927805018$ with ineffective constants. The elementary version and all results in §§2–3 are independent of that estimate.

[P] To see the uniformity, fix one residue modulo $b$ and normalize $y=x/b$. Its starting values have integer spacing. In any half-open interval of normalized length $2^n$ the parity paths up to any fixed length $t$ agree with those of an interval of consecutive integers for offset one. Indeed reduce the first numerator times $b^{-1}$ modulo $2^t$ and add successive integers. Put $z_i=\lambda k_i-i$ for the number $k_i$ of odd steps through time $i$ (steps numbered $0,\ldots,i-1$). The number with $z_i\ge-\epsilon n$ through $Cn$ is $O(2^{\gamma_0 n})$, $\gamma_0<\beta$, uniformly in the translate. For the elementary version take $C=1$, $\epsilon$ small and use $k_n\ge(1-\epsilon)n/\lambda$. For the stronger version use the translated interval form of the nested lookahead argument with the strict margin in its moment estimate. The direct finite calculation in `moment.c` and `interval.py` checks the numerical margin.

[P] At the first crossing $z_t<-\epsilon n$, freeze $t,k_t$. In normalized coordinates
$$
 y_t=2^{z_t}y_0+\tfrac13\sum_{i<t,\ {\rm odd\ step}}2^{z_t-z_i}.
$$
The sum is $O(n)$, since all earlier drifts are greater. The image lies in a translated interval of length at most $2^{(1-\epsilon)n}+O(n)$. Its numerator residue modulo $b$ is fixed by $2^t x_t\equiv 3^{k_t}x_0$. Let $V_n$ be the supremum over $b$, residue and translate of the periodic population. Permutation injectivity at each frozen time gives
$$
 V_n\ll 2^{\gamma_0 n}+n^2 V_{\lceil(1-\epsilon)n\rceil+2}.
$$
Induction with any $\gamma_0<\gamma<\beta$ gives $V_n\ll2^{\gamma n}$. Summing over unit residues gives (8), and counting one minimum per cycle yields $N_b(X)\ll_b X^\gamma$ even including scaled cycles, by summing all residues. For $X<b$ one can always use the trivial count $\lfloor X\rfloor$.

[P] For the gap budget use $(\sum a_i)^\beta\le\sum a_i^\beta$ for $0<\beta\le1$. At $x\ge b$ sum (1) on dyadic intervals using $\gamma<\beta$. At $x<b$ use $u^\beta\le1+u$ and
$$
 \sum_{x\le b,(x,b)=1}\ln(b/x)
 =\int_1^b \#\{x\le t:(x,b)=1\}\,\frac{dt}t
 \le \varphi(b)+O(2^{\omega(b)}\ln b)\ll\varphi(b)
$$
by inclusion–exclusion and the elementary divisor bounds. This proves (8) also at $\beta=1$.

[P] In particular, with $\nu=4.116201$ as above,
$$
 c(b;K,S)\ll\varphi(b)\min(\Lambda^{-1},\Lambda^{-\beta}),\qquad
 \sum_{K\le T}c(b;K)\ll\varphi(b)T^{\nu\beta}.                       \tag{9}
$$
Here $c(b;K)=\sum_S c(b;K,S)$. For fixed $b$ the latter bound is $o_b(T^{\nu\beta})$ by cutting off a finite initial part of the convergent moment sum. The stronger interval input gives in particular $o_b(T^{3.819032})$. All but finitely many cycles at fixed $b$ have $S=\lceil\lambda K\rceil$, since every extra step costs at least $\ln2$. Including scaled cycles replaces $\varphi(b)$ in the uniform bound by $b$. For an explicit alternative at each $K$, sum $\lfloor b/(2^{S/K}-3)\rfloor$ over $S$ allowed by (1) with $b\mid D$, or use the smaller of the individual minimum bound and $P(K,S)$ for each.

[P] [Chudnovsky, preprint, Theorem 11.1](https://arxiv.org/pdf/2610.28079) states a quotient irrationality exponent at most three. Using that result as a separate input would allow $\nu=2+\epsilon$ in (9). The displayed unconditional numerical baseline uses the published estimate.

[R] A bound for the number of **consecutive** distinct values confined below a ceiling, such as the earlier $0.925459$ estimate, need not control isolated visits of many cycles that cross the ceiling. The first-crossing proof uses a drift bound on arbitrary intervals. No $0.925459$ assertion for $N_b(X)$ is made here.

### Excluding large counts at short and moderately growing periods

[P] Fix $0<\delta<1-\lambda/2$. Cycles with $\Lambda\ge\delta\ln b$ number $O_\delta(\varphi(b)/\ln b)$ across all periods by (8). For smaller gaps and $K\le T$ the minimum is $\ll b T^{1+\nu}$ by (1). Since $b\mid D$, $S>\log_2 b$. Beginning at the minimum, each prefix of length $r=\lfloor\log_2 b\rfloor$ satisfies
$$
 0\le\log_2(x_r/M)\le\lambda k_r-r+\Lambda/\ln2 .
$$
The cumulative correction is bounded by the full gap. Therefore there are at most $b^{H_2((1-\delta)/\lambda)+o(1)}$ possible first words, and $O(1+T^{1+\nu})$ candidate starts per word. It follows, even for every fixed
$$
 0<\xi<\frac{1-h}{1+\nu},
 \qquad c(b;K\le b^\xi)\ll_\xi\frac{\varphi(b)}{\ln b}.              \tag{10}
$$
Indeed choose $\delta$ small enough to retain a strict power saving. This includes every prescribed subpower cutoff and proves the earlier claim about individual denominators. For $b=D=4^p-3^p$, (4) falls only a square root of a logarithm below this uniform envelope.

[P] For any primitive cycle with $S/K\ge\lambda+\delta$, sorting the $K$ distinct odd states and integrating the decreasing function $\ln(1+b/(3t))$ on $(0,K]$ gives
$$
 \delta\ln2\le \Lambda/K
 \le\ln(1+u)+u\ln(1+1/u),\qquad u=b/(3K).
$$
The right side tends to zero with $u$, forcing $b\gg_\delta K$. Since $u\ln(1+1/u)\le1$, one also gets $b\gg K2^{S/K}$ for large $S/K$. The obstacle to unrestricted upper bounds is concentrated at very small positive logarithmic gaps.

## 5. Extreme cancellation and the role of coprimality

### 5.1 A theorem for repeated templates

[P] **Theorem 3.** Fix a finite dictionary of nonempty shortcut bit words and an integer $m\ge1$. On primitive positive necklaces representable up to rotation as a concatenation of at most $m$ powers of dictionary words, as $S\to\infty$,
$$
 \boxed{ b\ge D^{1/m-o(1)},\qquad
         (K,S)=1\ \Longrightarrow\ b=D^{1-o(1)}. }                   \tag{11}
$$
This includes bounded numbers of ordinary circuits by using the dictionary $\{0,1\}$. In particular even a composite signature with a bounded number of fixed templates cannot give vanishing logarithmic denominator exponent. The result is ineffective.

[P] We use the outside-place polynomial gcd theorem of Corvaja–Zannier and Levin, as stated in [Levin–Wang, Theorem 1.13(a), p. 82](https://www.degruyterbrill.com/document/doi/10.1515/crelle-2019-0033/pdf#page=6). For relatively prime polynomials evaluated at rational units outside $\{\infty,2,3\}$, the logarithm of the common divisor away from these places is at most any prescribed positive multiple of the maximum coordinate height, outside finitely many translates of proper algebraic subgroups. Heights here are logarithmic. The outside-place form needs no condition at the origin. It applies to Laurent polynomials after separately clearing monomials, removing coordinate factors and clearing fixed rational constants, at cost $O(1)$.

[P] Suppose a fixed positive loss in (11) occurs infinitely often. Fix the templates and pass to an infinite subsequence on which every exponent is fixed or tends to infinity. Rotate and write the result as
$$
 W_1^{n_1}G_1\cdots W_l^{n_l}G_l,\quad l\le m,\quad n_i\to\infty
$$
with fixed, possibly empty bridges. Choose a rational affine subspace of **minimal** dimension containing infinitely many of these exponent tuples, and restrict to them. Parametrize its integer points as $n=n^0+Lz$ in a lattice basis, taking $n^0$ an actual point. Discard a finite prefix so $n_i\ge n_i^0$. Then $z=O(S)$, no proper rational affine subspace in $z$ contains infinitely many selected points, and the dimension is positive.

[P] Set $X_j=2^{z_j},Y_j=3^{z_j}$. Length and weight are affine functions $S=S_0+s\cdot z,\ K=K_0+k\cdot z$. A template acts by its prescribed affine branch, of slope $3^{\mathrm{wt}(W_i)}2^{-|W_i|}\ne1$. Write $y_i$ for its rational fixed point and use the same letter $G_i$ for the bridge's affine map. Successive deviations from $y_i$ obey
$$
 t_{i+1}=A_i t_i+c_i,\qquad c_i=G_i(y_i)-y_{i+1},
$$
where $A_i$ is the slope of the whole piece including its bridge. Indices are cyclic. These slopes are rational multiples of Laurent monomials, and
$$
 t_1=R/(1-A),\quad R=\sum_i c_i\prod_{j>i}A_j,\quad
 A=\prod A_i=3^{K_0}2^{-S_0}X^{-s}Y^k.
$$
At the actual points $t_1\ne0$, since otherwise the first template alone returns the starting rational before a least lap. Also $\operatorname{den}(t_1)\mid b\operatorname{den}(y_1)$.

[P] Let $e$ be the gcd of the components of $(-s,k)$, a nonzero vector since $S$ grows. Put $Z=X^{-s/e}Y^{k/e}$, and complete its primitive exponent vector to a unimodular monomial basis. Apart from a rational unit the denominator is
$$
 F(Z)=2^{S_0}-3^{K_0}Z^e.
$$
The suffix monomials of $R$ occupy distinct exponent classes modulo the subgroup generated by $e$ times the exponent of $Z$. Otherwise the length of a proper intervening arc is a fixed integer plus an integer multiple of $S$. Both this arc and its complement contain a growing power, a contradiction.

[P] View $R$ as a Laurent polynomial in the complementary variables with coefficients in $\mathbb Q[Z^{\pm1}]$. Choose a nonzero coefficient. It contains at most $l$ monomials with distinct exponents modulo $e$. At the $e$ roots of $F$ its samples are the discrete Fourier transform of a nonzero vector supported on at most $l$ indices, after multiplying coefficients by powers of one chosen root. At least $e/l$ samples are nonzero by Parseval and Cauchy–Schwarz. A common root with the entire numerator must annihilate this coefficient. Thus after removing the polynomial gcd the remaining factor $F_1$ has degree $r\ge e/l$. If $\gcd(S,K)=1$, then $\gcd(e,S_0,K_0)=1$. A monic rational factor of degree $d$ of the monic normalization of $F$ has absolute constant term $(2^{S_0}/3^{K_0})^{d/e}$. The two valuations force $e\mid d$, so $F$ is irreducible and $r=e$.

[P] Each exceptional translate in the gcd theorem imposes a nontrivial monomial equation. Comparing two selected points in it gives $2^{a\cdot(z-z')}3^{b'\cdot(z-z')}=1$ with $(a,b')\ne0$. Unique factorization forces a proper affine restriction. By minimality each translate therefore loses only finitely many points. Applying the theorem for each fixed positive tolerance to the coprime remaining numerator and denominator bounds the logarithm of further common factors by $o(S)$.

[P] Finally take primitive integral factors $F=F_1F_2$ up to sign. At $Z=N/M$ with $N=3^{(K-K_0)/e}$ and $M=2^{(S-S_0)/e}$ the homogeneous evaluations multiply to $D$. Neither has a factor two or three. The complementary factor is $O(2^{(e-r)S/e})$ since $3^K<2^S$. By (1) and the two-logarithm bound the surviving factor thus has size at least $2^{rS/e-O(\ln S)}$. The gcd loss and the fixed shift $y_1$ give $\ln b\ge(r/e)S\ln2-o(S)$. This contradicts the proposed violation and proves (11).

[R] The affine restriction step is necessary. Irreducibility of a formal binomial alone does not bound common **integer** factors after evaluation. A dictionary depending on $S$ also changes the polynomials and their exceptional translates.

### 5.2 Separation after several edits

[P] Two distinct periodic rational points of denominators $a,b$ beginning with the same $t$ shortcut bits satisfy $2^t\mid xb-x'a$ when written $x/a,x'/b$. Hence
$$
 ab\max(x/a,x'/b)\ge2^t.
$$
For two distinct phases of one cycle the prefactor can be replaced by $b$ alone. This directly gives an exponential denominator lower bound when a long repeated factor has two low starting heights.

[P] Suppose a primitive critical parent has $a=D^{o(1)}$ and consists of $r\to\infty$ equal-signature blocks. Replace at most $m$ disjoint intervals of total length $o(S)$ by strings of total length $o(S)$, with $m$ fixed. Assume the result is critical, primitive and coprime in signature. All cyclic prefix discrepancies $t-\lambda k_t$ are $o(S)$ on both words. Complete blocks contribute at most one in total, partial blocks cost $O(S/r)$, and edits cost $o(S)$. Thus every rotated rational height $Q/D$ is $2^{o(S)}$ by the numerator formula and the two-logarithm bound. The two primitive necklaces differ in signature. On their longest unchanged arc $t\ge(S-o(S))/m$. Consequently
$$
 b_{\rm edited}\ge D_{\rm edited}^{\,1/m-o(1)} .
$$
Even 19 separated sublinear edits cannot asymptotically cross $1-h$ this way. A single localized edit restores the full exponent. This argument does not bound a word without a nearby parent.

### 5.3 Odd weights that are prime

[P] For every $K$ the ceiling signature has a primitive word $1^K0^{S-K}$, giving $b_{\min}(K)\le 2^{\lceil\lambda K\rceil}-3^K$. More quantitatively, for every $0<\alpha<1/(3\nu+3)$, each sufficiently large dyadic interval $[X,2X]$ contains a **prime** $K$ with
$$
 b_{\min}(K,\lceil\lambda K\rceil)\ll D K^{-\alpha}.                \tag{12}
$$
In fact the divisor $D/m$ achieved below has asymptotic multiplicity (2). This polynomial gain in $K$ leaves the exponent in $D$ unchanged.

[P] Take $m$ a power of five in $[X^\alpha,5X^\alpha)$ and $r=\varphi(m)$. The order of two is $r$ by $v_5(2^{4j}-1)=1+v_5(j)$. Choose $a$ with $2^a\equiv3\bmod m$. We require $\{K(\lambda-a)/r\}\in(1-1/r,1)$, exactly the condition $\lceil\lambda K\rceil\equiv aK\bmod r$. Here $\{\,\}$ denotes fractional part.

[P] For clarity, use the classical [Vaughan estimate for prime exponential sums](https://encyclopediaofmath.org/wiki/Vaughan_identity) in its standard von Mangoldt form $O((X/\sqrt q+X^{4/5}+\sqrt{Xq})\ln^4 X)$ for a reduced approximant of error at most $q^{-2}$. Choose small $\zeta>0$. For every $1\le j\le X^{\alpha+\zeta}$ approximate $j(\lambda-a)/r$ by Dirichlet with denominator $q\le Q=\lfloor X^{1-2\alpha-2\zeta}\rfloor$ and error at most $1/(qQ)$. Then
$$
 (qj)^{-\nu}\ll\|qj\lambda\|\le r/Q,\qquad
 q\gg X^{(1-3\alpha-2\zeta)/\nu-\alpha-\zeta}.
$$
For sufficiently small $\zeta$ this last exponent exceeds $2\alpha+2\zeta$. Vaughan's estimate on the two endpoints, with the negligible prime powers removed, gives $O(X^{1-\alpha-\zeta}\ln^4 X)$ for the logarithmically weighted prime sums. The weighted Erdős–Turán inequality with these frequencies gives discrepancy $o(X/r)$. The prime number theorem supplies total weight $\sim X$. Thus the required interval is hit. The ceiling signature has $m\mid D$, and (2) gives (12). For large prime $K$ this signature is automatically coprime.

[H] Neither (11) nor (12) decides whether unrestricted primitive coprime critical words can have $b<D^{0.050044}$ infinitely often. Prime $K$ and $\gcd(K,S)=1$ are distinct conditions outside the ceiling range.

## 6. How many necklaces can share a strongly cancelled denominator?

[P] In this section $k,s$ are the weight and length of one block. Put $U=2^s,V=3^k,\Delta=U-V>0$, and concatenate $r$ blocks of that signature. Take reduced upper convergents $s/k$ of $\lambda$ with $r<k$. Then $0<r(s-k\lambda)<1$, so the final $(K,S)=(rk,rs)$ lies on the positive critical line. We use the exact identities
$$
 D=U^r-V^r,\quad Q=\sum_{i=0}^{r-1}q_i U^i V^{r-1-i},\quad
 q_i=Q(\text{block }i).
$$
A coefficient array of period $d\mid r$ contributes to $Q/D$ a rational with denominator dividing $U^d-V^d$, by the geometric series. A strict Raney rotation means $K\sum_{i<j}a_i<jS$ at every proper nonempty prefix. Rotating after a unique maximum of the discrepancy $\sum_{i<j}a_i-js/k$ gives exactly one such representative and proves primitivity.

### 6.1 Variable suffixes give power-law multiplicity

[P] Take $h_0\to\infty$, $p=h_0^2+1$, $r=ph_0$ and $k>r$. Use the four gap prefixes
$$
 P_{00}=112212,\quad P_{10}=211221,\quad
 P_{01}=211122,\quad P_{11}=122211 .
$$
Their numerators are $977,1375,1151,1549$, the values of $977+398u+174v$. In block $i$ choose $(u,v)=([p\mid i],[h_0\mid i])$. Append a composition $W_{i\bmod p}$ of $s-9$ into $k-6$ positive parts, with every prefix at or below its own linear interpolation. Rotating at a maximum gives at least
$$
 M=\binom{s-10}{k-7}/(k-6)
$$
such choices per residue, since every rotation class has at most $k-6$ elements. The $p$ choices are independent.

[P] The full block numerator is
$$
 3^{k-6}(977+398[p\mid i]+174[h_0\mid i])+2^9 Q(W_{i\bmod p}).
$$
The unique global discrepancy maximum is at gap four of block zero. In fact $7-4s/k>2-s/k$ for $s/k<5/3$, direct prefix sums bound all competing prefix types by $2-s/k$, and all suffixes interpolate from $9-6s/k<0$ to zero. The fixed rotation is injective on our choices, giving at least $M^p$ distinct necklaces.

[P] Every denominator divides
$$
 L_*=\operatorname{lcm}(U^p-V^p,U^{h_0}-V^{h_0})\le U^{p+h_0}.
$$
It is also divisible by $F/\gcd(F,174)$ with $F=(U^{h_0}-V^{h_0})/\Delta$. Indeed the $h_0$-periodic contribution has numerator $174\cdot3^{k-6}V^{h_0-1}$ over $U^{h_0}-V^{h_0}$, and the other denominator divides $U^p-V^p$. Their gcd is $\Delta$ because $\gcd(p,h_0)=1$. At each prime, the second denominator can remove at most the valuation in $\Delta$ from the required denominator of the sum. This proves the stated divisibility.

[P] Since $\log_2 M=hs+o(s)$ and $\tau(L_*)=L_*^{o(1)}$, some **single exact** $b\mid L_*$ has
$$
 c(b;K,S)\ \ge \frac{M^p}{\tau(L_*)}\ \ge b^{h-o(1)},\qquad
 \frac{\ln b}{\ln D}\longrightarrow0.                               \tag{13}
$$
The lower factor forces $b\to\infty$ and $\ln K=o(\ln b)$ for every realization. Thus (10) precludes an exponent above one here. For every fixed $\alpha<h$ this gives infinitely many highly cancelled denominators with $c(b)\ge b^\alpha$.

### 6.2 The four-prefix primorial construction

[P] Let $r$ be odd squarefree with at least three prime factors and $p-1<r/p$ for every prime $p\mid r$. Use gap prefixes $1113113,1212113,1121321,1311113$ for $c=-1,0,1,2$ respectively. Their numerators are $3511+540c$. Append the increments of $\lfloor j(s-11)/(k-7)\rfloor$ as common suffix $W$. Thus
$$
 q_i=q_*+Tc_i,\quad q_*=3511\cdot3^{k-7}+2^{11}Q(W),
 \quad T=540\cdot3^{k-7}.
$$
The discrepancy maximum is unique at position two of block zero whenever $c_0=2$ is the only two. This follows by comparing the seven partial sums at $11/7<s/k<2$ sufficiently close to $\lambda$ and interpolating along the suffix.

[P] For a unit $a\bmod r$ use
$$
 c_a(i)=\prod_{p\mid r}([i=0\bmod p]-[i=a\bmod p])
       +\prod_{p\mid r}([i=0\bmod p]-[i=-a\bmod p]).
$$
The sums on every coordinate line of the Chinese remainder grid vanish. Thus $C(X)=\sum c_iX^i$ vanishes at every root of order properly dividing $r$, including one. Write $F=\Phi_r(U,V)$ for the homogeneous cyclotomic value and $J=D/(\Delta F)$. Integral polynomial division gives
$$
 Q=J(q_* F+T\Delta C'),\qquad C'\in\mathbb Z.
$$
For every prime $P\mid F$, $U/V$ has order $r$ modulo $P$. Otherwise $P\mid r$ and its order is $r/P$ by reduction of the squarefree cyclotomic polynomial, contrary to $r/P>P-1$. Thus $F$ is prime to $\Delta T$.

[P] For $\zeta$ of order $r$ and Chinese remainder idempotents $m_p$ one has
$$
 C(\zeta)=(1+(-1)^{\omega(r)}\zeta^{-a})
               \prod_{p\mid r}(1-\zeta^{a m_p}).
$$
All factors are nonzero modulo each $P\mid F$. Hence $\gcd(Q,F)=1$ and the exact common denominator is
$$
 b_*=F\,\Delta/\gcd(q_*,\Delta).                                    \tag{14}
$$
The only support points with every coordinate nonzero are $a,-a$. Thus the dilations give exactly $\varphi(r)/2$ different necklaces at this same denominator. Conversely every four-letter coefficient array with all proper Fourier orders absent lies in a space of dimension $\varphi(r)$. Projection onto independent coordinates bounds their number by $4^{\varphi(r)}$, or $4^{\varphi(r)+1}$ if a constant mode is allowed. This argument counts orderings in this dictionary only.

### 6.3 Matching the scale of the logarithm of the multiplicity

[P] One can get substantially more than the dilations at the exact value (14). Choose $k$ along the upper convergents. Let $m$ be an odd primorial tending slowly to infinity with $m=k^{o(1)}$, $t=\lfloor\sqrt{k/(16m)}\rfloor$, and choose primes $t<q<2t$, $2t<q'<4t$. Then $r=mqq'\asymp k$, $r<k$ and the preceding restrictions hold for large $k$. Also $\varphi(r)/r\to0$ by the divergent reciprocal prime sum.

[P] Start with $c_1$. For each coordinate $p\ne q$ make $(p-1)/2$ disjoint pairs. In the $q$ coordinate pair $j$ with $j+L_q$ for $2\le j\le L_q+1$, $L_q=(q-3)/2$. These pairs miss $0,\pm1$. For each Cartesian product of pairs add an independent zero-or-one multiple of the product of signed pair contrasts. These disjoint boxes miss the old support. Thus the alphabet and unique two are preserved, as are the zero line sums. There are
$$
 N=L_q\prod_{p\mid r,\ p\ne q}(p-1)/2=r^{1-o(1)}
$$
free bits. It remains to ensure coprimality with the entire $F$.

[P] Fix $P\mid F$ prime. Condition on all bits except a row with the other coordinate pairs fixed and the $q$ pair varying. Evaluation modulo $P$ gives a constant plus a nonzero multiple of $\sum_{j=0}^{L_q-1}\epsilon_j x^j$ with $x$ of order $q$. This follows by factoring the contrasts at $\zeta=U/V$ and taking $x=\zeta^{m_q}$. We give the needed elementary concentration bound.

[P] Write $E(t)=\sum_{j<L_q}\|tx^j/P\|^2$, using distance to the nearest integer. Fourier inversion and $|\cos\pi u|\le e^{-2\|u\|^2}$ bound every atom by $P^{-1}\sum_t e^{-2E(t)}$. To count small energies, start with $A=\{x^i:0\le i<\lfloor q/1000\rfloor\}$ in $\mathbb F_P$. Four growth steps give $|A|\gg\min(P,q^{16})$, all elements sums of a bounded number of signed powers with exponents $<q/32$. Here are the details.

* [P] Put $R=(A-A)/(A-A)$, omitting zero denominators. If $R$ is proper, some $\xi\in R$ has $\xi+1\notin R$ because addition by one is transitive. Then $A+(\xi+1)A$ is injectively parametrized by $A^2$. Otherwise choose $\xi\in R$ with $|A+\xi A|\ge\frac12\min(P,|A|^2)$ by averaging collisions over $\xi$ and applying Cauchy–Schwarz. The total number of collisions is $P|A|^2+|A|^3(|A|-1)$.
* [P] Write $\xi=(a-b)/(c-d)$ with entries in the old set. Multiply the resulting set by $c-d$. This at most doubles the exponent range and replaces a signed-term bound $H$ by $6H^2$. Four steps suffice. The resulting absolute constants can be very large.

[P] For $E(t)\le10\ln q$ and $a\in A$, the sum of $\|tax^j/P\|^2$ over $j<J_0=\lfloor q/4\rfloor$ is at most $H^2E(t)$ by the triangle inequality and Cauchy–Schwarz. All shifted indices still lie below $L_q$. For large $q$ the real part of $\sum_{a,j}\exp(2\pi i tax^j/P)$ is at least $|A|J_0/2$. Parseval bounds the sum of its squared moduli over $t$ by $P|A|J_0^2$ since each target has at most $J_0$ representations. At most $4P/|A|$ frequencies have small energy. The others contribute at most $q^{-20}$ to the atom. The required bound is therefore $O(P^{-1}+q^{-16})$.

[P] All primes $P\mid F$ are $1\bmod r$, their number is $O(kr)=q^{4+o(1)}$, and $\sum 1/P\ll\ln(kr)/r$. The union bound shows that $(1-o(1))2^N$ choices retain (14). Since $\Phi_r(U,V)$ is between $V^{\varphi(r)}$ and $(U+V)^{\varphi(r)}$ here (for the lower bound use $\Phi_r(z)\ge1$ for real $z\ge1$ by paired root distances), $\ln b_*=r^{2+o(1)}$ and $\ln b_*/\ln D\to0$. Together with the dimension bound the count **within this alphabet and top Fourier order** is
$$
 \exp\!\big((\ln b_*)^{1/2+o(1)}\big).
$$
This is a lower bound only for the unrestricted $c(b_*)$. The upper bound does not include other dictionaries, signatures or periods.

[C] At $r=105,k=306,s=485$ the replay certifies 24 dilations and 16 box choices, 39 distinct necklaces in their union, all with the same 23,756-bit denominator. The unreduced difference has 50,922 bits. The limiting concentration estimate rests on the proof. At $k=41,s=65,p=5,h_0=2$ it separately verifies 32 variable-suffix rectangles.

### 6.4 Why prescribed congruences alone cannot give arbitrary powers

[P] More generally a fixed signature satisfies $c(b;K,S)\le bK/(3\Lambda)$ by (1). Thus $c(b;K,S)\le bK^{1+\nu}O(1)$, independent of how many factors divide $D$. If $\ln K=o(\ln b)$, (10) is stronger. The two explicit constructions have this property. Assigning residues by switches cannot change either budget.

[R] Neither a small upper bound $b\le D^\epsilon$ nor a large number of possible switches says how many **primitive necklaces of one exact denominator** result. In particular, to obtain $b^{1+\delta}$ cycles one would have to leave the period range in (10). No such superlinear construction follows from either family.

## 7. Circuit and prime-support restrictions

[P] Define $F(K)=\ln K(\ln K/\ln\ln K)^{1/7}$. The separated-scale theorem in `estimates.md`, first manuscript §§A1–A6, applies uniformly to primitive cycles with $\ln b\le K^\theta$ for any fixed $\theta<1$, as follows. In its proof choose $\eta'$ strictly between $\max(\eta,\theta)$ and one. Start at the minimum, so $\ln M\ll\ln K+\ln b$ by (1). On the geometric intervals starting at $t\ge K^{(1+\eta')/2}$ the growth bound $x_t+b\le(3/2)^t(M+b)$ still gives the initial quarter-length inequality. The shift for each template is multiplied by $b$, adding $O(\ln b)$ to the log coefficient cost, with unchanged template denominator. The combined $O(r^2(K^\eta+\ln b))$ for $r\le\ln K$ is $o(t/r)$. The subsequent lattice argument uses only the resulting integer relations, with the same fixed bases two and three. The number of usable geometric intervals is still $\gg_{\eta'}\ln K$.

[P] Thus any partition into segments of bit period at most $K^\eta$, $\eta<1$, has $\gg_{\eta,\theta}F(K)$ pieces in this range. In particular a family with $o(F(K))$ circuits or such a partition with $o(F(K))$ parts must have $\ln b>K^\theta$ eventually for each fixed $\theta<1$. On a critical signature this gives $b\ge\exp(K^{1-o(1)})$ in the lower-bound sense. The fixed-dictionary theorem (11) yields a full positive exponent there under its stronger structure assumption.

[P] For prime support one can remove dependence on the offset in the short-gap regime. Let $s_*=\omega(\prod x_i)$ over odd states, $S\le C K$. Then
$$
 s_*\gg_C(\ln K)^{3/2}\sqrt{\ln\ln K}.                                \tag{15}
$$
Here is the return-distance proof, including how the denominator enters. At a lag $r$, $\gcd(x_i,x_{i+r})$ divides the corresponding $Q_{i,r}$ by composition and $\gcd(x_i,b)=1$. Its log size is at most $O(r+A_r)$ for the sum $A_r$ of the next $r$ gaps. For known endpoint supports of combined size $s'$ there are $\exp(O(1+s'))$ possible edges. Indeed $(2^{a_i}x_{i+1}/b,-3x_i/b)$ solves $u+v=1$ in a subgroup of $(\mathbb Q^\times)^2$ generated by the endpoint primes in the respective coordinates, $(2,1),(1,3)$, a sign and the **single** element $(1/b,1/b)$. Use [Beukers–Schlickewei, Theorem 1.1](https://matwbn.icm.edu.pl/ksiazki/aa/aa78/aa7826.pdf). Its rank increases by at most one due to $b$, even when $b$ has many prime factors. The second coordinate determines the source.

[P] For completeness, choose an index uniformly around the cycle. The preceding bound with the entire support first gives $\ln K=O(1+s_*)$. Write $s=s_*$ temporarily, $L_0=\lceil(s\ln s)^{1/3}\rceil$, $H=2^J L_0$ with $\ln s\le2^J<2\ln s$. If $H\ge K/2$ the result already follows. Encode the next $H+1$ gaps in unary, at average cost $O_C(H)$. At either endpoint of the first edge the known candidate universe for primes returning within $d\le H$ is the set of factors of $\prod_{r\le d}Q_{i,r}$. Its expected size is $O_C(d^2/\ln(2d))$ since the expected logarithm is $O_C(d^2)$ and a number with $v$ distinct factors is at least $(v+1)!$. The expected number of endpoint primes whose next return exceeds $d$ is at most $s/d$, by spacing of those occurrences.

[P] Send the support returning within $L_0$ by a bit mask. For returns in $(d,2d]$, $d=2^jL_0$, send the subset size in unary and its rank among subsets of the known universe at $2d$. For mean size $\mu$ and mean universe size $\nu'$ the expected rank length is at most $1+\mu\log_2(e\nu'/\mu)$ by concavity. Thus the scale costs $O_C(1+(1+j)2^{-j}s/L_0)$ on average. Returns beyond $H$ use the full universe, costing $O(1+(s/H)\ln(2H))$. The final edge index costs $O(1+s')$ bits, covered by the preceding expected bounds. Distinct sources identify the index. The prefix code inequality gives $\ln K\ll_C s/L_0$, yielding (15).

[R] This controls primes of the **states**. It provides no analogous constraint on primes of $D$. A word class violating (15) for every fixed $C$ must have $S/K\to\infty$, hence $b/K\to\infty$ by §4. It does not imply that arbitrary high-support words have large denominators. On the ceiling line (15) excludes the indicated low-support class altogether.

## 8. Basins, recurrence and existence

[P] **Theorem 4, with the common inverse-word minorant.** For every fixed admissible $b$, each existing positive cycle of $T_b$ has a basin of positive natural density. More generally each connected component of the functional graph has positive density. Here two starts are in the same component if their forward paths intersect, possibly at different times. We specify the earlier input since the distinction between a minimum and recurrence is important.

[P] Use the common inverse-word minorant (14) of the second manuscript in `estimates.md`. Its modulus is a power of three. A reversed odd path of $n$ gaps and total clock $w$ from $y$ starts at
$$
 x=2^w3^{-n}(y-bY_n),\qquad Y_n=\sum_{i=1}^n 3^{i-1}2^{-a_1-\cdots-a_i}
$$
with gaps ordered from the endpoint backwards. The transformations below need only fixed $b$. In all congruence tests replace $v-Qa$ by $b^{-1}(v-Qa)$ for an incoming residue $a$ and multiplier $Q=3^n2^{-w}$. This is a permutation at every required precision. In the real interval comparison replace the discarded endpoint width $5n^D$ by $bn^D$. The relative error is still exponentially small for the block length used there, since $b$ is fixed.

[P] For details of convergence let $F$ be any component indicator on odd states or a label of first odd landing at or below a fixed floor $B_0$. Normalize its count on the real octave $[2^t,2^{t+1})$ by $2^{1-t}$ and call the result $f(t)$. The common mass calculation in §§5.1–5.2 of the supporting argument compares odd cells modulo three with error $O_{A,b,B_0}(t^{-A})$ for every fixed $A$. The one-gap image fills the class $2^e v\equiv b\bmod3$ with weight $2^{-e}$ and real translation $b2^{-e}$. Truncating at $e\le t/4$ gives
$$
 f(t)=\mathbb E f(t+\lambda-G)+O_{A,b,B_0}(t^{-A}),
 \qquad\Pr(G=e)=2^{-e}\quad(e\ge1).
$$
The renewal argument there uses the variation distance of the negative-binomial clock from its unit translate to get asymptotic invariance under bounded integer shifts, then under $\lambda$. Irrationality and the octave endpoint bound give all bounded shifts. Integrating the summable error shows $\mathbb E\int_{t+\lambda-G}^t f$ has a limit, which by bounded shifts differs from $(2-\lambda)f(t)$ by $o(1)$. Summing octaves and stripping initial twos gives ordinary natural density.

[P] Positivity uses a separate lower bound. Pick an odd $y$ prime to three in the component and $B_0\ge\max(b,y)$. Such an odd state exists since the next odd image is always a three-unit. For the seed in §5.3 of the supporting proof, take the first reverse exponent at least $\lceil\log_2(B_0/y)\rceil+C_1$. For $v$ a three-unit one parity makes $(2^e v-b)/3$ integral. Increasing $e$ by two runs through every required next residue by the order of four modulo powers of three. The seed translation is bounded by $b2^{-e_1}/(1-3/16)$, and the later translated block errors are the old errors multiplied by $b$ instead of a bounded offset. Since $b\le B_0$, choosing $C_1$ sufficiently large makes the translated part below $y/50$ and keeps the inverse path above $B_0$ after its initial vertex. The retained clock weights in that proof are unchanged because of the residue permutation. They give $\gg X/(B_0\sqrt{\log_2(X/B_0)})$ starts in $[X,4X]$ at each of $\asymp\sqrt{\log_2(X/B_0)}$ central depths. These first landings are disjoint. The density of the basin is positive. This use of the earlier minorant and the interval drift estimate in §4 are independent.

[P] If $\pi$ is the natural density reaching one for $T_1$, the basin of the scaled trivial cycle has density exactly $\pi/b$ by gcd preservation and scaling. A primitive cycle at $b$ is equivalent to **one** bounded orbit from a unit modulo $b$. Indeed a bounded orbit must repeat, and any orbit with infinitely many visits to a bounded interval must repeat. If $c(b)=0$, every start coprime to $b$ therefore tends to infinity. This is a set of density $\varphi(b)/b$.

[R] One visit to $[1,B_0]$ supplies no return guarantee. If a component escapes, its low vertices can still have positive-density sets of predecessors. The preceding positivity proof works for such a component too. A density-one result for small orbit minima, even with a power-law tail, cannot by this argument supply a primitive cycle. Conversely one cycle need not attract all unit starts.

[P] The offsets $b=2^a-3$ for $a\ge2$ have a primitive cycle through one. These are exactly the primitive offsets for $K=1$, since $(2^a-3)x=b$ then forces $x=1$. Equations (2), (4), (7) and (13) give other infinite families with growing counts. A complementary obstruction works for $b=2^{31}-1$. At any primitive signature, $3^{31K}\equiv1\bmod b$, since $2^{31}=1\bmod b$.

[C] Here $\operatorname{ord}_b(3)=715827882$, checked by exponentiation and integer factorization of that order. Thus **$23091222\mid K$**. This excludes every primitive odd period or shortcut period below ten million at this explicit prime. It says nothing about a minimum-state cutoff of ten million.

[H] No proof of $c(b)\ge1$ for all admissible $b$, for a full congruence class of positive density or even for a positive-density subset of offsets follows. No example with $c(b)=0$ is certified here. The sparse support theorem for bounded periods and the positive-density basin theorem for fixed offsets concern different variables.

## 9. Exhaustive arithmetic census

### 9.1 Coverage and verification

[P] **Pass one.** For each admissible $b\le10000$, `census.c` scans odd potential cycle members up to $X=100000$, skipping multiples of three. Every cycle minimum is odd and is a three-unit by the odd recursion. Follow the exact odd map without a height cutoff. A visited label inside the box records the first starting value that touched the state. Encountering an earlier walk is enough by determinism. A repeat within a walk gives a cycle. A doubling checkpoint also detects cycles lying wholly above the box. The code rejects overflow or an exceeded walk limit. All cycles with minimum at most $X$ are counted exactly once. Extra discoveries outside this box are deduplicated by $(b,M)$.

[P] **Pass two.** Let $K_0$ be the shortest primitive weight found in the box, and $T_b'=\max(167,K_0-1)$. For any missed primitive cycle with $K\le T_b'$, $M>X>b$ implies $S<2K$. Also $2^S\equiv3^K\bmod b$. For each $K$ the smallest such $S\ge s_0=\operatorname{bitlength}(3^K)$ maximizes the admissible minimum. If no such $S\le2K$ occurs, skip the weight. Otherwise with $v=3^K,u=2^S$ use
$$
 M\le \left\lfloor \frac{bK(u+v)}{6(u-v)}\right\rfloor,
 \qquad
 M\le \left\lfloor\frac{bK}{2(S-s_0)}\right\rfloor\quad(S>s_0).
$$
These follow from (1), $\ln z\ge2(z-1)/(z+1)$ for $z\ge1$, and $\ln 2>2/3$. The script uses the second bound for differences at least two. `ranges.py` takes the maximum over weights. `extend.c` scans the additional minima. For $M>b$ a first gap greater than one would drop below $M$, so $M\equiv b-2\bmod4$. Stop on a drop, first return or the certified weight limit. Larger minima cannot improve the observed least $K$ or contribute to $K\le167$.

[P] **Reconciliation.** `analyse.py` iterates each directly detected cycle with independent integer arithmetic, checking first return, minimum, peak, $K,S$, and the congruence at its **reduced** denominator. It adds all scaled copies for the short-period census and compares both totals with the appropriate divisor sums. A primitive denominator above 10,000 cannot lower any weight minimum for which a smaller witness was found. All 167 weights have such a witness. Thus `odd_weights.csv` gives **global** $b_{\min}(K)$ over every positive $S$ for these weights.

[C] The first pass used 194,268,125 odd steps, with longest walk 1,148. The additional scan tested 29,835,244 starts in 179,275,758 steps. Its largest sufficient minimum cap was 24,405,026. The largest pre-halving values seen in the two searches were 20,949,255,436,352 and 791,489,923,506,644. No overflow or truncation guard fired.

[C] Independent enumeration by cyclic rotation and exact rational reduction matches all 2,376 primitive necklaces in 125 cells with $S\le16$ and $b\le10000$. The window checker also verifies distinct rational prefixes on 5,347 qualifying cycles.

### 9.2 Counts and distributions

[C] The columns headed by $M$ impose only $M\le100000$. The columns headed by $K$ impose only $K\le167$. “Union” is a certified **lower bound** on the sum of unrestricted primitive counts. The two boxes overlap.

| $B$ | Admissible | Primitive $M$ | Total $M$ | Primitive $K$ | Total $K$ | Primitive union | No primitive $K\le167$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 33 | 89 | 180 | 89 | 180 | 89 | 0 |
| 500 | 167 | 628 | 1,299 | 629 | 1,301 | 629 | 0 |
| 1,000 | 333 | 1,217 | 2,736 | 1,224 | 2,751 | 1,225 | 1 |
| 2,000 | 667 | 2,793 | 6,333 | 2,762 | 6,381 | 2,801 | 18 |
| 5,000 | 1,667 | 7,867 | 18,092 | 7,508 | 18,404 | 7,894 | 129 |
| 10,000 | 3,333 | 18,218 | 40,763 | 16,751 | 41,872 | 18,474 | 586 |

[C] All 1,227 primes from five through 10,000 and all other admissible offsets had a primitive cycle. For example $b=5$ has primitive minima $1,19,23,187,347$ in the minimum box. The minimum five is scaled. At $b=17,19,23,25$ the primitive minimum-box counts are $2,1,3,2$ and the exact least odd periods are $2,5,2,4$ respectively.

[C] The record offsets for both cutoffs, in order, are $1,5,13,233,355,431,499,1319,1631,6005,6487$. Their primitive counts are $1,5,9,19,20,23,52,53,97,142$ followed by 332 for the minimum window or 534 for the period window. At $6487$ the latter split is 456, 59, 12, 5, 1, 1 at the successive multiples one through six of $(10,16)$. Its least primitive minimum 13,993 is the largest such minimum in the sample. At $8431$ the cycle starting at 23 has $(K,S)=(1136,2254)$ and peak odd state 5,600,495. This $K$ is the largest exact least weight in the sample.

[C] The median primitive counts for the minimum and period windows are 3 and 2 among all offsets, and 2 and 2 among primes. For the bins $0,1,2,3,4,5,6$–$9,10$–$19,20$–$49,50$–$99,\ge100$ the histograms are as follows.

| Population | Counts in bin order |
|---|---|
| All, minimum | 0, 777, 775, 529, 305, 208, 356, 241, 104, 29, 9 |
| Primes, minimum | 0, 422, 313, 159, 94, 67, 82, 55, 24, 8, 3 |
| All, period | 586, 642, 578, 435, 231, 167, 318, 235, 103, 29, 9 |
| Primes, period | 309, 289, 199, 137, 80, 48, 77, 53, 24, 8, 3 |

[C] The exact $K_{\min}$ medians are 64 overall and 80 for primes. The following bins have inclusive upper endpoints and begin immediately after the preceding endpoint.

| Upper endpoint | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1,024 | 2,048 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| All | 12 | 18 | 39 | 119 | 253 | 506 | 753 | 809 | 546 | 229 | 48 | 1 |
| Primes | 7 | 6 | 17 | 35 | 80 | 141 | 240 | 282 | 263 | 126 | 29 | 1 |

### 9.3 Coprime critical signatures and the unrestricted minimum

[C] For the 102 positive critical signatures with $2\le K\le167$ and $\gcd(K,S)=1$, the exact minimum of $\ln b/\ln D$ occurs at $(94,149)$, $b=343$, $M=177337$. It lies strictly between $0.059$ and $0.060$. Every other such signature exceeds $0.060$. All comparisons use integer powers. In particular the proposed $0.050044$ threshold is passed throughout this **finite** range.

[C] To prove the upper end of this comparison, `edge.py` enumerates every possible divisor $b>10000$ with $b^{1000}\le D^{60}$ for each missing coprime signature. The only additional cases are $(155,246,17497)$ and $(159,253,16295)$ in $(K,S,b)$ order. From $\Lambda\ge D/2^S$ the sufficient minimum caps are 4,411,720 and 1,738,192. `edge.c` excludes both by first-return search. The trivial weight one is deliberately excluded from this logarithmic comparison.

[C] For 51 of the 167 critical positive signatures the exact minimum denominator is at most 10,000. A blank in `critical.csv` means strictly larger. Over **all** $S$, the largest of the 167 minimum denominators is only 4,439 at $K=137$. The distinction is visible in the following exact values.

| $K$ | Global minimum $b$ | Witness $S$ | Witness minimum | Critical minimum $b$ |
|---:|---:|---:|---:|---:|
| 7 | 47 | 18 | 5 | 83 |
| 10 | 145 | 22 | 23 | 499 |
| 17 | 5 | 27 | 187 | 5 |
| 24 | 91 | 48 | 1 | 1,631 |
| 41 | 29 | 65 | 3,811 | 29 |
| 91 | 647 | 174 | 7 | 2,231 |
| 94 | 343 | 149 | 177,337 | 343 |
| 126 | 439 | 200 | 4,513 | 439 |
| 137 | 4,439 | 282 | 29 | $>10000$ |
| 167 | 3,013 | 324 | 43 | $>10000$ |

### 9.4 Controls and reproducibility

[C] The independent controls give the following shortcut cycles. The polynomial map identifies binary digits with coefficients in $\mathbb F_2[t]$, halves by division by $t$ and uses $((1+t)x+b)/t$ on a nonzero constant term.

| Control | Certified return |
|---|---|
| $3x-1$ | Starts 5 and 17 have $(K,S)=(2,3),(7,11)$ |
| $3x+5$ | Start 187 has $(17,27)$ |
| $5x+1$ | Starts 13 and 17 both have $(3,7)$ |
| Polynomial offsets 13 and 31 | Start 1 has period three and four respectively |
| Polynomial offset 35 | Starts 13, 7, 1 have periods two, three, five respectively |
| Variable offset | Use seven only at 5 and 11, otherwise one. The odd map has the fixed point one and the separate cycle $5,11$ |

[R] The negative-offset examples require $D<0$. For multiplier five the balanced line has $4^K-5^K<0$. Carry-free arithmetic changes the characteristic and destroys the integer size estimates. A varying offset destroys the single common numerator multiplier. These tests separate the hypotheses. None is a disproof of the ordinary conjecture.

[C] Run `bash replay.sh` from the supplied directory. It compiles four C11 programs with `gcc -O2 -Wall -Wextra -Werror -std=c11` and links `-lm`. Every compiler, executable and Python process has a twelve-second timeout and inherits a 240000 KiB virtual-memory cap. The harness fails if total elapsed time reaches fifteen seconds or if any reference digest differs. The arithmetic uses integers or rational bounds. Files include `denominators.csv`, `cycles.csv`, `odd_weights.csv`, `critical.csv`, `balanced.csv`, `primorial.txt` and the independent proof inputs in `estimates.md`. In `cycles.csv` the two inclusion flags are authoritative. Direct discoveries outside both windows, if any, carry no completeness guarantee.

[R] Finite checks reproduce algebraic identities, divisibility, example constructions, moment bounds and finite exclusions. The Fourier and gcd arguments, the shifted-prime input and all limiting assertions require their mathematical proofs. No empirical slope of the last table estimates the unrestricted mean with a controlled error.

## 10. What remains

| Status | Conclusion |
|---|---|
| [P] | Balanced signatures reach exponent one. Small and moderately growing cancellation factors obey a totient law. The truncated mean has the exponent in (5), with the equivalent (6) below the transition and the large subsequences (7) at and above it. |
| [P] | Fixed repeated templates obey (11). Growing families can concentrate exponentially many words relative to block parameters at one very small fraction of the original denominator, as in (13)–(14). |
| [R] | Neither prescribed residues nor a bounded orbit minimum imply the missing global assertions. The short-period bound (10) rules out superlinear powers from the tested amplification regimes. |
| [H] | The general coprime critical exponent, a matching full average formula at and above the transition, universal primitive existence, universal cycle finiteness, unrestricted maximal order, and eventual periodicity are left open. |

---

## Part II — Wave 216-Astra-B (`Test 559`): Unrestricted Additive Energy, Multiplicative Expansion, Arithmetic Progressions, & Perfect Powers on Collatz Orbits

# Progressions, energy and perfect powers in odd Collatz trajectories

**[P]** Let $B=\{x_0,\ldots,x_{n-1}\}$ consist of distinct positive odd states in chronological order under
$$
 x_{i+1}=U(x_i)=\frac{3x_i+1}{2^{a_i}},\qquad a_i=v_2(3x_i+1).
$$
One lap of a least cycle has $n=K$. An injective prefix has $n=N$. A divergent trajectory has no repeated state. Here odd refers to the states, without a parity assumption on their count. Write $M=\min B,\ X=\max B$. Set $a_{\max}=1$ for an open singleton. No distribution of the $a_i$ is assumed.

**Evidence key.** [P] marks a mathematical deduction, including a deduction with explicitly cited theorem inputs. [R] identifies a reference or a previously established result. [C] records an exact finite check. [H] marks an unresolved question or a limitation. The analytical arguments are written proofs. The finite replay does not certify their universal quantifiers.

## Main results

**[P]** With $c_*=1/30{,}000{,}000$, the following estimates hold uniformly in the source, even on convergent segments up to their first repetition.

$$
\begin{aligned}
 E_+(B)&\ll n^{3-c_*},&
 |B+B|,\ |B-B|&\gg n^{1+c_*},\\
 P_3(B)&\ll n^{2-c_*/2},&
 L_{\rm AP}&\ll\min\{n^{1-c_*},(X/M)^{\log_3 2},2^{a_{\max}}\}.
\end{aligned}
$$

**[P]** In particular, every subset of positive relative size has unbounded doubling as the trajectory length grows. A positive density of states in a generalized progression of fixed rank and linear volume is impossible. These are asymptotic bounds. The tiny power in the first estimate is not a practical numerical exclusion.

**[R]** The unrestricted additive power saving was already proved in [*A uniform power saving for the additive energy of Collatz trajectories*, Sections 3–5](https://rstation.ai/problems/collatz/papers/357). Section 3 gives a quantitative variant of its rotation method, with a derivative estimate, a different block selection and an explicit exponent. Sections 2 and 3 treat respectively the span and length questions. Containment of a whole orbit in an AP and containment of an AP in an orbit are different questions.

**[P]** For a cycle or an increasingly long prefix of a fixed divergent source,
$$
 E_\times(B)\ll n^3\exp(-c\sqrt{\log n}),\qquad
 |BB|,\ |B/B|\gg_\epsilon n^{4/3-\epsilon},\qquad L_{\rm GP}\ll\sqrt n.
$$
The constant $c>0$ need not equal $c_*$. Section 4 also bounds the total number of pairs in a subgroup of fixed rank, including $O(n\log n)$ pairs in any rank-one group. Section 5 gives bounds for a single fixed ratio.

**[R]** The multiplicative energy and product estimates draw on [*Uniform energy bounds and dense samples in odd Collatz trajectories*](https://rstation.ai/problems/collatz/papers/159) and [*Uniform multiplicative expansion of odd Collatz segments*](https://rstation.ai/problems/collatz/papers/157). Their source-uniform formulations cover arbitrary injective segments. The proofs below isolate what suffices for the two settings in the question.

**[P]** Two squares separated by exactly two steps force the fixed point. A single square-to-square edge has an infinite Pell parametrization. No common exponent $m\ge3$ occurs at both ends of an edge other than $1\to1$. For any fixed finite set of primes $\mathcal S$, the number of states powerful outside $\mathcal S$, including **all** mixed perfect powers, is
$$
 O_{\mathcal S}\left(\frac{n}{\log(2n)}\right)
$$
on cycles and on long prefixes of a fixed source. Section 7 proves the stronger bound on their total logarithmic height. It uses the recently verified fixed-degree number-field $abc$ inequality. The elementary square estimate in Section 6 is independent of this input. For the union of exponents at least $k\ge3$, Section 7.4 gives the explicit upper coefficient $(\log_2 3-1)/(k-2)$ on the $n/\log_2 n$ scale using only rational $abc$.

**[H]** These results do not establish optimal exponents, a bounded AP length, arbitrarily long APs, sublinear multiplicity for every fixed ratio, or the nonexistence of a single exceptional all-mixed-power cycle. They do not settle the Collatz conjecture.

## 1. Arithmetic of a block

**[P]** For $r\ge1$ edges starting at $x$ with endpoint $y$, put $A_j=\sum_{i<j}a_i$ in local coordinates, $A=A_r$. By substitution,
$$
 2^A y=3^r x+Q,\quad
 Q=\sum_{j<r}3^{r-1-j}2^{A_j},\qquad
 0<Q\le 2^{A-r}(3^r-2^r)<3^A.                          \tag{1}
$$
Indeed $A_j\le A-r+j$. In particular $\gcd(x,y)\mid Q$. The internal budget $S$ includes the closing edge on a cycle and otherwise stops just before the final state. Write $\ell=n$ or $n-1$ accordingly. Multiplication of the edge equations yields
$$
 S=\ell\log_2 3+\log_2(x_0/x_\ell)
      +\sum_{i<\ell}\log_2(1+1/(3x_i)).
$$
The last sum is $O(\log(2n))$ by distinctness. Thus $S\le 2\ell+\log_2(x_0/x_\ell)$ and $S\le n\log_2 3+O(\log(2n))+\log_2 x_0$, with the source term omitted on cycles. Every statement below using $S=O(n)$ is uniform for a fixed bound on $S/n$, hence eventually uniform on each fixed divergent path. A varying arbitrarily high source requires keeping the budget or using a source-uniform result.

**[P]** Energies count ordered quadruples with repetitions. Thus $E_+=\sum r_{B+B}^2=\sum r_{B-B}^2$, and $E_\times=\sum r_{BB}^2=\sum r_{B/B}^2$. Here $r$ counts ordered representations. $P_3$ counts strictly increasing triples once. Representations with endpoints reversed and the diagonal give $2P_3+n=\sum_{b\in B}r_{B+B}(2b)$. Ratio equality $x_j/x_i=x_l/x_k$ means $x_jx_k=x_lx_i$.

## 2. Two forced branches of an arithmetic progression

**[P]** Write its terms as $u+jd$, $0\le j<L$, $d>0$. For $L\ge2$, $d$ is even. Every state with an incoming edge is prime to 3. Thus $3\mid d$ for $L\ge3$ on cycles or after omitting a possible initial multiple of 3. In a prefix allowing that initial exception, $3\nmid d$ forces $L\le5$.

**[C]** The odd trajectory from 27 contains $23,27,31,35$. The four valuations are all 1, while $v_2(d)=2$. This also refutes unconditional one-step forcing at the original AP.

### Common initial word

**[P]** Start with $z=v_2(d)$. If $a=v_2(3u+1)<z$, every term has valuation $a$, and the images form an AP with step $3d/2^a$. Iterate this operation, working in the infinite continuation if necessary. At each iteration $z$ drops by at least one. After $r$ common edges the current AP $Y_j$ has step with valuation $z\ge1$ and $2^z\mid3Y_0+1$. Thus
$$
 T_j=(3Y_j+1)/2^z
$$
is an increasing integral AP with odd step. Every $2^t$ successive indices give each residue modulo $2^t$ once. Forcing starts **here**. One residue gives a large division. A different residue gives a long rise.

### Prefix boundary lemma

**[P]** Three equally spaced distinct states with the same first $r$ valuation symbols cannot all occur in a time interval of span $r$. Order them by time as $a,b,c$ with gaps $p,q>0$. If $p+q\le r$, the common word of length $p+q$ reads both $w_p w_q$ and $w_q w_p$, with $w_i$ its length-$i$ prefix, by overlap at the other two starts. The two affine maps commute. Their slopes $\lambda_i=3^i/2^{A_i}\ne1$ imply a common fixed point, so
$$
 \frac{c-b}{b-a}=\lambda_p\frac{\lambda_q-1}{\lambda_p-1}.
$$
Its 3-adic valuation is $p$. Three equally spaced numbers in any order give valuation zero. This contradiction also handles triples selected from one AP residue class. In particular, of three such starts sharing $r$ symbols, at least one has $r+1$ edges left inside the prefix, since the last $r+1$ positions have span $r$.

### Quantitative conclusion

**[P]** Let $b=1$ on a cycle, $b=3$ on an open segment, and take $a_{\max}$ over the budget edges. For $L\ge b$ use $t=\lfloor\log_2(L/b)\rfloor$. Among the first $b2^t$ terms there are $b$ equally spaced choices with $T_j=0\bmod 2^t$. At least one has the necessary internal edge by the lemma, or by cyclic continuation. Its valuation is at least $z+t$. Hence, whenever there is an edge (the case $L<b$ is immediate),
$$
                         L<b\,2^{a_{\max}}.                    \tag{2}
$$

**[P]** For the span choose $t=\lfloor\log_2(L/(2b))\rfloor\ge1$. Use the first $b2^t$ terms as above, and the last $b2^t$ to impose $T_j=-1\bmod 2^t$. In the latter class the next valuation is exactly $z$, followed by $t-1$ ones. Indeed $U(w)+1=3(w+1)/2$ when $w\equiv-1\bmod4$. These starts share $r+t$ symbols, so one realizes the entire rise internally. Writing $i<j$ for the two usable indices gives
$$
 M\le T_i/2^t,\qquad X+1\ge(3/2)^{t-1}(T_j+1),\qquad
 \boxed{(X+1)/M\ge 2\cdot3^{t-1}}.                            \tag{3}
$$
This proves the claimed span exponent. Short lengths are absorbed in the constant. For example $L<4b[3(X+1)/(2M)]^{\log_3 2}$ also covers the short cases.

## 3. An explicit additive-energy saving

**[P]** We prove the following slightly more general statement. Replace $1$ by any fixed odd integer $D$ in the odd map and keep distinct, positive states. The constant in $E_+(B)\ll_D n^{3-c_*}$ may depend on $D$. The proof works on a finite segment as long as its internal edges stay positive. It follows that even the fixed tripling controls cannot have cubic energy along any sequence of increasing lengths.

### 3.1. Removing very few positions

**[P]** Uniformly in $V\ge2$, there are $O_D(V^{0.967})$ states at most $V$. Insert the shortcut steps $T(x)=(3x+D)/2$ at odds and $T(x)=x/2$ at evens. The expanded segment, ending at the last odd state, is injective. A repeated even state would give the same next odd state at two distinct times. Put $k=\lfloor\log_2 V\rfloor$, ignoring the last at most $k$ starts if necessary. A $k$-bit shortcut parity word with $p$ odd steps determines the initial residue modulo $2^k$ by its affine equation with leading coefficient $3^p$. Thus words with $p\ge0.61k$ contribute $O(2^{kH_2(0.61)})$ starts by the binomial tail bound, with $H_2$ binary entropy. For the other words the distinct endpoints are positive integers at most
$$
 3^p(V/2^k+|D|).
$$
This follows by summing the offsets $D/2$ over their remaining halvings, bounding all later multipliers by $3^p$. Both $H_2(0.61)$ and $0.61\log_2 3$ are less than $0.967$.

**[P]** Use blocks of $m=\lfloor n^{0.031}\rfloor$ odd dates. Discard an incomplete block, blocks containing $x\le n$, and remaining blocks with $\sum 1/x>\delta=n^{-1.001}$. Over all states $x>n$, dyadic summation of the low-state estimate gives $\sum 1/x\ll_D n^{-0.033}$. Hence the number discarded is
$$
 \ll_D m(1+n^{0.967}+n^{1.001-0.033})\ll_D n^{0.999}.
$$
They affect at most $O_D(n^{2.999})$ ordered quadruples. On every retained block starting at $x_b$, for every $R>0$,
$$
 \log_2(x_{b+i}/R)=s+i\gamma-\text{integer}+O_D(\delta),
 \quad \gamma=\log_2 3,\quad s=\log_2(x_b/R),                  \tag{4}
$$
by summing the errors $\log_2(1+D/(3x))$. We can assume $n$ sufficiently large in terms of $D$.

### 3.2. Uniform cancellation for a rotation

**[R]** We use $\|q\gamma\|\gg q^{-8}$ for positive integers $q$, where the norm is distance to the nearest integer. This follows from Rhin's estimate in [Lagarias and Soundararajan, Lemma 5.3, equation (5.11)](https://arxiv.org/pdf/math/0509175#page=13) with the constant coefficient zero. We also use [Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493#page=3). If $k\ge3$ and a smooth real phase on $[0,J]$ has $k$-th derivative between $\lambda>0$ and a fixed multiple thereof, the absolute exponential sum at $1,\ldots,J$ is
$$
 \ll_{k,\epsilon} J^{1+\epsilon}
 \big(\lambda^{1/K}+J^{-1/K}+J^{-2/K}\lambda^{-2/(kK)}\big),
 \qquad K=k(k-1).
$$
The implied constant also depends on the derivative ratio. A negative derivative is handled by conjugation.

**[P]** Write $e(t)=\exp(2\pi it)$, $H=n^{1/300}$ and $\rho=n^{-c_*}$. We claim, uniformly in $s$, that
$$
 \left|\frac1m\sum_{i=0}^{m-1}e\!\left(F2^{\{s+i\gamma\}}\right)\right|
 \ll\rho,\qquad \tfrac12n^{0.0005}\le |F|\le2n^{1.001}.        \tag{5}
$$
By Dirichlet approximation choose $q\le\lceil 4H\rceil$ with $\|q\gamma\|\le1/(4H)$. This norm is $\gg H^{-8}$. Multiply $q$ by the smallest positive integer bringing the absolute increment to at least $1/(4H)$. The resulting $q'\ll H^8$ has signed increment $\theta$ with $1/(4H)\le|\theta|\le1/(2H)$.

**[P]** Partition indices by residue modulo $q'$ and then into runs of $\lfloor H\rfloor$ consecutive indices in that residue, discarding at most $O(H^9)$ indices. Their relative cost is $O(n^{-0.001})$. Each run wraps around the unit circle at most once. Split there and discard pieces shorter than $H^{0.99}$, losing proportion $O(H^{-0.01})$. On any remaining piece of length $J$ the phase at integer arguments is $F2^{u+\theta j}$, $1\le j\le J$, with $u+\theta j$ in a bounded interval even on the extension to $j=0$.

**[P]** Take $f=\log_H|F|$, $k=\max(3,\lceil f\rceil+1)$, $\beta=k-f$. For large $n$, $0.1\le f\le301$ and $3\le k\le303$. The absolute derivative of order $k$ is comparable to $\lambda=H^{-\beta}$ with constants depending only on $k$. We have $1\le\beta\le2.9$ for $k=3$, and $1\le\beta\le2$ otherwise. In powers of $H$ the normalized saving in the cited estimate with $\epsilon=10^{-7}$ is at least
$$
 \frac{\min(\beta,0.99,1.98-2\beta/k)}{k(k-1)}-10^{-7}>10^{-5}.
$$
For $k=3$ the third numerator is at least $1.98-5.8/3$. For $k\ge4$ the minimum is at least $0.98$. As $H^{-10^{-5}}=\rho$, recombination proves (5). Only finitely many derivative orders are used.

### 3.3. Exact equalities below the frequency resolution

**[P]** In each octave $[R,2R)$ rescale the retained observations by $1/R$, calling the resulting set $A$. For each full retained block put mass $1/n$ at each of
$$
 2^{\{s+i\gamma\}+j},\qquad 0\le i<m,\quad j=-1,0,1.
$$
The total measure $\mu$ has mass at most 3. Every member of $A$ has its own assigned mass within $C_D\delta$ by (4), including near an endpoint. Coincident atoms are counted with their multiplicities. Equation (5) gives $|\widehat\mu(t)|\ll\rho$ on $T_0=n^{0.0005}\le |t|\le1/\delta$.

**[P]** For any finite real set $W$, let $E(A,W)$ count $a+w=a'+w'$. The useful estimate is
$$
 E(A,W)\ll_D n^2\big(\delta T_0 |W|^2+\rho^2 |W|\big).         \tag{6}
$$
To see this, put the entries of $W$ in half-open bins of width $\delta$ at left endpoints $u\in\delta\mathbb Z$, with occupancies $m_u$. Fix $a,a',u,v$. An equality permits at most $\min(m_u,m_v)$ ordered pairs and requires $|a-a'+u-v|\le\delta$. Count that minimum one level at a time with $D_j=\{u:m_u\ge j\}$. In particular $\sum_j|D_j|=|W|$.

**[P]** For a sufficiently large constant $Q_0>4C_D+4$, the nonnegative kernel $\Phi(z)=(\sin(\pi z/Q_0)/(\pi z/Q_0))^2$ is bounded below on $|z|\le 2C_D+1$ and has transform $Q_0(1-Q_0|t|)_+$ by convolution of intervals. Integrating $\Phi((x-x'+u-v)/\delta)$ against the assigned masses for $a,a'$ costs at least a constant times $1/n^2$ for each eligible pair. One may sum over the whole measure by positivity and the disjoint assignments. Fourier inversion bounds the count at level $j$ by
$$
 O_D\left(n^2\delta\int_{|t|\le1/\delta}|\widehat\mu(t)|^2
       \left|\sum_{u\in D_j}e(tu)\right|^2dt\right).
$$
For $|t|<T_0$ use the mass bound. On the remaining band use (5), then integrate the squared grid sum on the full interval, giving $2|D_j|/\delta$ by orthogonality. Summing with $\sum_j|D_j|^2\le |W|^2$ proves (6). Arbitrary clustering inside a bin is allowed.

### 3.4. Summing the octaves and excluding structured subsets

**[P]** Taking $W=A$ gives $E_+(A)\ll_D n^2\rho^2|A|$, since $\delta T_0n=n^{-0.0005}\le\rho^2$. This also holds for a union of two adjacent octaves after rescaling back. In fact the mixed count from four sets is bounded by the geometric mean of their four energies by Cauchy–Schwarz first on sum counts, then on difference counts.

**[P]** Let $Z$ be the whole retained set and $Z_j=Z\cap[2^j,2^{j+2})$ with $m_j=|Z_j|$. By positivity the two largest entries of an equality are within a factor two and lie together in some $Z_j$. For each assignment of their positions, Cauchy–Schwarz on sums or differences gives a contribution at most $E_+(Z_j)^{1/2}E_+(Z)^{1/2}$. Consequently
$$
 E_+(Z)^{1/2}\ll\sum_j E_+(Z_j)^{1/2}
 \ll_D\sum_j (m_j^3\,n^2\rho^2 m_j)^{1/4}
 =2n^{1/2}\rho^{1/2}|Z|
$$
where the last bound uses $\sum m_j=2|Z|$. Squaring and restoring the discarded dates proves the asserted energy estimate.

**[P]** Cauchy–Schwarz gives $n^4\le|B\pm B|E_+(B)$ separately for both signs and $(2P_3+n)^2\le n E_+(B)$. For $A'\subset B$ of size $m'$,
$$
 \frac{|A'\pm A'|}{m'}\gg_D(m'/n)^3 n^{c_*},\qquad
 |B\cap P|\ll_D (2^r V n^{3-c_*})^{1/4}
$$
when $P$ is a rank-$r$ GAP of parameter volume $V$. Indeed $|P+P|\le2^r V$ by doubling each parameter interval, even without properness. This proves escape from every fixed-rank GAP of volume $O(n)$ directly. The proposed Balog–Szemerédi–Gowers and Freiman route would yield a forbidden dense subset or progression if cubic energy held. No inverse theorem is needed in this direction.

**[P]** For the length of a contained AP one can avoid the cubic root loss. Its upper half lies in one factor-two interval. If it loses at least $L/4$ points to the deleted dates then $L\ll_D n^{0.999}$. Otherwise a retained subset $A'$ of size $\gg L$ is in that interval and has $|A'+A'|\le2L$. Hence $L^3\ll E_+(A')\ll_D n^2\rho^2 L$ by (6) applied to the subset and its own assigned masses. This proves $L\ll_D n^{1-c_*}$.

**[H]** The dependence on fixed $D$ enters the low-state count and the logarithmic corrections. No assertion uniform over offsets growing arbitrarily with $n$ follows. The proof needs both the height estimate and curvature in real coordinates.

**[P]** Prime-support growth by itself does not enforce additive expansion. For example, by the Chinese remainder theorem one can give the $n$ terms of a translated interval arbitrarily many prescribed distinct prime divisors while retaining its maximal additive energy.

## 4. Products, ratios and multiplicative energy

### 4.1. A return budget for an entire family of cosets

**[P]** For any odd integer $d>1$ the number of multiples in $B$ is at most $1+S/\log_3 d$. Indeed order the hits chronologically and charge disjoint gaps between successive hits using $d\mid Q<3^A$ from (1). On a cycle one may omit the 1 by charging the closing gap too. For $d$ even there are no hits.

**[P]** Let $\Gamma\subset\mathbb Q^\times$ have rank $r$. Only its positive part matters. Rank zero gives only diagonal pairs. For $r\ge1$, choose $r$ prime coordinates separating the elements of its positive part by a nonzero minor of the valuation matrix of a basis. The same coordinates work in every coset. Write $h_j$ for the sizes of the nonempty intersections with those cosets. For each integer $T\ge1$,
$$
 \sum_j(h_j-T^r)_+
 \le \#\{x\in B:\text{some selected }v_p(x)\ge T\}
 \le r(1+S/T).                                               \tag{7}
$$
In fact the $r$ coordinates in $[0,T)$ specify at most $T^r$ integer points per coset, and the upper bound uses prime-power returns, with 2 ignored.

**[P]** For $2\le m\le n$, take $T=\lfloor(m/2)^{1/r}\rfloor$. Each coset of size at least $m$ contributes at least half its weight to (7). For $S\ll n$, this yields, with an absolute implied constant for a fixed budget ratio,
$$
 \sum_{h_j\ge m}h_j\ll r n m^{-1/r},\quad
 h_{\max}\le (C r n)^{r/(r+1)},
$$
$$
 \#\{(x,y)\in B^2:y/x\in\Gamma\}=\sum_jh_j^2
 \ll_r\begin{cases} n\log(2n)&r=1,\\ n^{2r/(r+1)}&r>1.\end{cases} \tag{8}
$$
The last estimate sums the tail over $m\le h_{\max}$. Counting all cosets jointly is important here. In particular a GP lies in one rank-one coset. More precisely, with reduced ratio $p/q>1$, its terms are $b p^i q^{L-1-i}$, $b$ a positive integer by coprimality. The middle terms with $\lfloor L/4\rfloor\le i\le L-1-\lfloor L/4\rfloor$ share $(pq)^{\lfloor L/4\rfloor}$, so for $L\ge4$
$$
                         L^2\log(pq)\ll S.                    \tag{9}
$$
If $3\mid pq$ only two terms are possible, or one on a cycle. A GP with at least two terms has odd numerator and denominator.

### 4.2. Extracting rank from energy

**[R]** [Reiher–Schoen, Theorem 1.2](https://arxiv.org/pdf/2308.10245) gives a subset of size $\gg n/\sqrt K$ with difference doubling $O(K^4)$ when ordered energy is $n^3/K$ in an abelian group. The standard conversion $|A+A|\le |A-A|^2/|A|$ follows by taking a nonempty $Y\subset A$ minimizing $|Y-A|/|Y|$ and applying the minimal-growth inequality to $Y-A-A$. For completeness, that inequality $|Y-A+C|\le (|Y-A|/|Y|)|Y+C|$ follows by adding translates $Y+c$ one by one. If $Y_0+c$ was covered previously, at most $|Y-A|-|Y_0-A|$ new points enter the expanded union, at most the minimal ratio times $|Y|-|Y_0|$. [Gowers–Green–Manners–Tao, Theorem 1.3](https://arxiv.org/pdf/2311.05762#page=2) supplies a subset of relative size $L^{-O(1)}$ and affine dimension $O(\log(2L))$ for sum doubling $L$ in $\mathbb Z^d$.

**[P]** Apply both results to the prime-valuation vectors of $B$, with $K=n^3/E_\times(B)$. Multiplication becomes addition injectively. The resulting $m\gg n/(2K)^C$ points lie in one coset of rank $r\ll\log(2K)$ by generating the subgroup of differences from one point. The dimension over $\mathbb Q$ equals that over $\mathbb R$ for these integer vectors. If $r=0$ then $m=1$. Otherwise (8) gives
$$
 \frac{\log n}{r+1}\le C'\log(2K)+\log(C'' r).
$$
Thus $\log n\ll\log^2(2K)$, proving the claimed stretched exponential saving. It beats every fixed inverse power of $\log n$. A fixed power of $n$ is still missing. The rank multiplies the loss in relative size in this argument.

### 4.3. Why both product and ratio sets have a polynomial gain

**[P]** Here is a proof of the needed equal-size case of the mixed-product theorem cited above. Take $Z=B$ or $Z=B^{-1}$, $V=|BZ|$, $Y=n^{40}$, and $L=\{x\in B:x\le Y\}$ with size $l$. First suppose $l\le n^{1/3}$. On the vertex set $BZ$, draw
$$
             P=xz\ \longrightarrow\ P'=U(x)z
$$
for each internal edge with both states above $Y$ and each $z\in Z$. Since $3P<2^aP'\le4P$, the endpoints determine $a$, then $z=2^aP'-3P$ and $x$. This is a simple directed graph with $e\ge n(n-1-2l)$ edges. Cut a cycle at one point for this argument.

**[P]** A simple directed cycle of length $t\le n^2$ gives $|t\log_2 3-\text{integer}|\ll t/Y$ by telescoping, contradicting the $t^{-8}$ bound of Section 3 for large $n$. In topological order each cut is crossed by at most $n(l+1)$ edges, since for each multiplier the chronology breaks into at most $l+1$ retained runs. Sum the lengths of the edges in that order. From a vertex of outdegree $d$ the lengths sum to at least $d(d+1)/2$. Thus $e^2/(2V)\le Vn(l+1)$, yielding $V\gg n^{4/3}$.

**[P]** Otherwise use the prime-valuation vectors on the finite joint support of $L,Z$. On the corresponding torus with probability Haar measure, let $f,g$ be the character sums for their vectors. Orthogonality and Hölder for a fixed integer $h\ge2$ give
$$
 E_\times(L,Z)=\int|f|^2|g|^2
 \le\left(\int|f|^{2h}\right)^{1/h}
     \left(\int|g|^{2h/(h-1)}\right)^{1-1/h}
 \le l\,n^{1+1/h+o(1)}.
$$
Indeed an $h$-fold product from $L$ has at most $n^{o(1)}$ ordered representations by the divisor bound on integers $\le n^{40h}$. For each fixed $\eta>0$, $\binom{a+h-1}{h-1}\le p^{\eta a}$ for all large primes and $a\ge1$, with a constant factor per small prime, proving the bound. For $g$ use $\|g\|_\infty\le n,\int|g|^2=n$. Therefore $V\ge l^2n^2/E_\times(L,Z)\ge n^{4/3-1/h-o(1)}$. Choose $h$ large in terms of $\epsilon$.

**[R]** [Solymosi's ray argument](https://arxiv.org/pdf/0806.1040) gives $E_\times(B)\ll |B+B|^2\log(2n)$. In a dyadic group of rays of slopes $y/x$ each supporting between $t$ and $2t$ points of $B^2$, sums of points on adjacent rays are all distinct for each ray pair by linear independence and lie in disjoint open sectors. For $k\ge2$ rays this gives $(k-1)t^2\le|B+B|^2$, and the one-ray case costs at most $n^2$. Summation and Cauchy give
$$
 |B+B|^2\min(|BB|,|B/B|)\gg n^4/\log(2n).
$$
**[P]** This complements the separate lower bounds. A lower bound for one factor alone cannot be substituted into this product inequality to infer a lower bound on the other.

## 5. One prescribed ratio

**[P]** Invert the ratio if necessary and write $p/q>1$ in lowest terms. Zero, negative ratios and even $pq$ give no pairs. A factor 3 in $pq$ gives at most one pair, zero on a cycle. Otherwise write the $m$ pairs as $qx,px$, calling the latter entries targets. No adjacent states both contain $p$ as a divisor. Together with (1),
$$
 m\le\min\{\lceil n/2\rceil,1+S/\log_3 p\}.
$$
For the following refinements cut any cycle to an open list, set $e=\sum_{i=0}^{n-2}(a_i-1)$, $t=n+1-2m\ge0$, and assume $m\ge1$.

### 5.1. The ordinary ratios

**[P]** Except for $7/5$ we have
$$
                22m\le 10n+12+e.                               \tag{10}
$$
In particular $m\le (9+\log_2 3)n/22+O(\log(2n)+\log_2 x_0)$, with the source term omitted on a cycle. If $p\notin\{5,7\}$, the stronger $3m\le n+2+e/2$ holds.

**[P]** Among the $m-1$ successive gaps between targets, at most $l\le t$ have length greater than two, where $l$ denotes their actual number. For a two-edge gap $px\to z\to px'$ with symbols $a,b$,
$$
 p\mid3+2^a,\qquad z\equiv-1/3\pmod p,\qquad
 2^{a+b}x'=9x+(3+2^a)/p.
$$
Unless $p=5,7$, the cost $a+b-2$ is at least 2. This gives $e\ge2(m-1-t)$, as asserted.

**[P]** There are at most $R=n-m-(m-1-l)=t+l$ dates other than targets and the displayed intermediate states. So all but at most $R$ bases $x$ satisfy $x\bmod p\in\{0,-(3q)^{-1}\}$, since their sources $qx$ occur in the list. At most $2R$ of the two-edge gaps have a bad base at either end. For $p=5,q=1$ the allowed residues are $0,3$. The only small first symbol is $a=1$. Substitution forces $b\ge4$ from 0 and $b\ge3$ from 3. For $p=7,q=1$ the residues are $0,2$, and $a=2$ forces $b\ge3$ from 0 and is impossible from 2. These exhaust the small cases other than $7/5$. Thus $e\ge2(m-1-l-2R)\ge2m-2-10t$, proving (10).

### 5.2. The exceptional ratio

**[P]** For $7/5$ one has
$$
                   m\le54(n+2-2m)^2.                            \tag{11}
$$
Put $d=t+1$. At most $d$ targets are irregular, meaning they have no next target two steps later. A regular target $7x$ has $a\ge2$ and is $1\bmod4$, making $5x$ equal to $3\bmod4$. Hence sources and targets overlap in at most $2d$ states. The set of intermediate states of regular targets contains at least $m-d$ entries and is disjoint from the targets. At most $4d$ sources lie outside it, by counting its complement and the overlap.

**[P]** Exclude also the sources paired to irregular targets and the intermediate sources followed by irregular targets, at most $2d$ more. Each remaining $5x$ has valuation one, since $5x\equiv3\bmod4$, and maps to a target $7x'=(15x+1)/2\equiv1\bmod4$. Thus $x\equiv7\bmod8$, forcing valuation two at $7x$. With $W=\{x+1\}$ over all pairs this gives $(15/14)w\in W$ for all but $6d$ entries. For these same entries the intermediate state after $7x$ is $(21x+1)/4$. At most $n-2m+2d\le3d$ such states lie outside the source and target union, and none is a target. Thus $(21/20)w\in W$ for all but $9d$ entries.

**[P]** These two factors are multiplicatively independent, as their 3- and 5-valuations show. Each coset of the group they generate is a copy of $\mathbb Z^2$. Every occupied row and every occupied column has an extremal point missing the respective forward neighbor. Summed over cosets there are at most $6d$ rows and $9d$ columns, giving (11).

**[H]** The estimates bound one ratio even if it varies with the sample. They leave open $m=o(n)$ for a fixed ratio. A bound on $\sum_r m_r^2$ of order $n^{3-o(1)}$ is too large to imply it.

## 6. Squares and common higher powers

**[R]** The Pell parametrization, square-triple factorization and common-exponent Thue classification already appear in the project account *Consecutive Smooth Pairs, Perfect-Power Chains and Additive Growth on a Single Collatz Path*, Section 149.4 (repository file `research/theorems/smooth-powers-and-orbit-additive-combinatorics.md`). We give the arguments for clarity and distinguish the stronger lag-two return statement.

### 6.1. Exact edge and return classification

**[P]** For odd $u$, $3u^2+1\equiv4\bmod8$. Thus a square has outgoing valuation exactly 2. Any incoming edge to a square has even valuation by reduction modulo 3. These statements require different hypotheses.

**[P]** The positive odd solutions of $3u^2+1=2^a v^2$ are precisely
$$
 a=2,\qquad (u,v)=(Y_{2j+1},X_{2j+1}/2),\quad
 X_i+Y_i\sqrt3=(2+\sqrt3)^i,\qquad j\ge0.
$$
Indeed $X^2-3Y^2=1$ with $X=2v,Y=u$. Multiplying a positive solution by $2-\sqrt3$ gives $(2X-3Y,2Y-X)$, with positive first coordinate and smaller nonnegative second coordinate because $\sqrt3Y<X\le2Y$. Descent ends at $(1,0)$. Multiplication by $2+\sqrt3$ swaps coordinate parities, and $Y$ odd gives $X^2\equiv4\bmod8$, so the half is odd. This proves both directions.

**[P]** If $x_i=u^2$ and $x_{i+2}=w^2$ with arbitrary middle state, write the second symbol as $2b$ by the incoming condition. Equation (1) gives
$$
 (2^{1+b}w-3u)(2^{1+b}w+3u)=7.
$$
The factors are 1 and 7, so $u=w=b=1$, and the middle state is 1. This settles every consecutive triple without invoking simultaneous Pell theory. On a nontrivial cycle the number of squares is at most $\lfloor n/2\rfloor$ since translating the square positions by two gives a disjoint set. The analogous prefix bound is $\lceil\lceil n/2\rceil/2\rceil+\lceil\lfloor n/2\rfloor/2\rceil$ by separating the parities of time.

**[R]** [Bennett, Győry, Mignotte and Pintér, Theorem 1.1](https://personal.math.ubc.ca/~bennett/BGMP.pdf#page=2) classify the relevant binomial Thue solutions $Ax^m-By^m=\pm1$ for positive coefficients supported on two primes at most 13, $A<B,\ m\ge3$. Among their exceptional pairs for $xy>1$ there is none with $A=2$. Those with $A=3$ require $x=2$.

**[P]** Sort the two coefficients $2^a,3$ **without** reducing $a$ modulo $m$. For $a=1$ the smaller coefficient is 2. For $a\ge2$ it is 3 with odd variable $u$. Both exclude the exceptional list. Thus
$$
          3u^m+1=2^a v^m,\quad m\ge3
          \quad\Longleftrightarrow\quad (u,v,a)=(1,1,2)
$$
for positive odd roots. This also handles exponents with a common divisor at least three. It does not classify pairs of different coprime exponents.

### 6.2. An elementary logarithmic sparsity theorem

**[P]** Fix $m\ge2$ and one class $x=D u^m$, $D$ a fixed positive integer. Color its occurrences by the pair (time modulo $m$, cumulative division count modulo $m$). Between successive hits of a color, $r$ and $A$ in (1) are multiples of $m$. With $y=Dv^m$,
$$
 Q=D\big[(2^{A/m}v)^m-(3^{r/m}u)^m\big]\ge D u^{m-1}\ge x^{1-1/m}.
$$
Hence $\log x<\frac{m}{m-1}A\log3$. The gaps have disjoint interiors per color. Paying for the last hit of each color separately shows that the sum of logarithms of the hits is at most
$$
         m^2\big(\tfrac{m}{m-1}S\log3+\log X\big).
$$
For $n$ consecutive states, $\log X\le\log x_0+n\log2$, and on a cycle we can start at its minimum. On a cycle one can remove the last-hit cost entirely by repeating the word for $m$ laps, after which the colors repeat, applying the disjoint budget cyclically and dividing by $m$.

**[P]** For $P$ distinct integer hits the sum is at least $\log(P!)$. Thus $P\ll_m n/\log(2n)$ in the two main settings, in particular for squares. Any fixed finite collection of power classes is allowed, including $m$-th powers up to factors supported on fixed $\mathcal S$, by reducing those valuations modulo $m$. The dependence on $m$ matters when taking unions.

### 6.3. A sharper square count from overlapping triples

**[P]** For three chronological hits $x,y,z$ with the two intervening words of lengths $r,s$, budgets $a,b$ and carries $f,g$ define
$$
 A=3^{r+s}x,\quad B'=2^a3^s y,\quad C=2^{a+b}z,\quad
 c=3^s f,\quad d=2^a g,\quad H=a+b.
$$
Then $B'=A+c,\ C=B'+d$ and $c+d<3^H$. When the three hits are squares, their positive scaled roots $u=\sqrt A,v=\sqrt{B'},w=\sqrt C$ belong to $\mathbb Q(\sqrt2,\sqrt3)$. Their differences divide $c,d,c+d$ respectively in its ring of integers. Therefore
$$
                 \lambda=\frac{v-u}{w-u},\quad
                 1-\lambda=\frac{w-v}{w-u}
$$
are units outside prime ideals over $cd(c+d)$. For fixed words $\lambda$ determines the triple. Indeed
$$
 \frac{c}{c+d}=\lambda\,\frac{2u/(w-u)+\lambda}{2u/(w-u)+1}
$$
is strictly increasing in $2u/(w-u)$ at fixed $0<\lambda<1$, and $w^2-u^2=c+d$ then fixes the scale.

**[R]** The [Evertse–Schlickewei–Schmidt unit-equation theorem, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2) bounds the number of nondegenerate solutions in two variables in rank $R$ by $\exp(O(1+R))$. Both coordinates here are nonzero. By the unit theorem and the valuation map the rank for the pair is at most $2(3+4\omega(cd(c+d)))$.

**[P]** For $H\le h$ this rank is $O(h/\log(2h))$ since the product of $j$ distinct primes is at least $j!$. There are at most $h2^h$ split words by compositions of their budgets. For a fixed split word each initial value occurs at most once. Thus among consecutive sliding triples of square hits, the number with $H\le h$ is at most
$h2^h\exp(O(h/\log(2h)))$. The others number at most $2S/h$, since each edge is charged at most twice. On a cycle wrap the triples around the list, allowing more than one lap when there are fewer than three hits. On an open list add two. Taking $h=\lfloor(1-\epsilon)\log_2 n\rfloor$ and then letting $\epsilon\downarrow0$ gives
$$
               P_{\rm square}\le(2\log_2 3+o(1))\,n/\log_2 n.    \tag{12}
$$
The coefficient uses $\log x_0=o(n)$ for a prefix. This proof also works for a fixed finite set of square classes by adjoining their square roots and accounting for the finitely many choices.

**[P]** As a check on the geometry, for unscaled square roots $x=u_0^2,y=v_0^2,z=w_0^2$ the integral point $T=y,\ Y=3^r2^b u_0 v_0 w_0$ satisfies
$$
 Y^2=3^r2^b T(2^aT-f)(3^sT+g).
$$
The roots $-g/3^s,0,f/2^a$ are distinct. No assertion about the rank of this elliptic curve is needed.

**[R]** For comparison, [*Uniform Sparsity of Odd Perfect Powers Along Collatz Trajectories*, Theorems 1–2](https://rstation.ai/problems/collatz/papers/377) gives coefficient $\log_2 3$ for a fixed exponent $m\ge3$ on cycles and fixed-source prefixes, using a two-hit word count, and treats growing but restricted exponent ranges.

## 7. A uniform bound covering every power and all powerful numbers

**[P]** Say that $x$ is powerful outside $\mathcal S$ when no prime outside that fixed finite set occurs to exponent one. This includes every perfect power, the integer 1, and numbers that become powers after multiplying or dividing by factors supported on $\mathcal S$. For the hits in one lap or one prefix we prove
$$
 \boxed{\displaystyle\sum_{\text{hits }i}\log x_i
    \ll_{\mathcal S} n+\log x_0}                               \tag{13}
$$
with the source term removed on cycles. Unlike the fixed-exponent argument, this requires a uniform Diophantine input.

### 7.1. The external theorem being used

**[R]** We use the fixed-degree clause of the [published number-field $abc$ statement, definitions at lines 16–19, 42–44 and 61–79](https://math.mit.edu/~drew/alpoge-anon-claude/project-13/logs/AbcInequalityFields.lean). [Sutherland's independent verification record, project 13](https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html) reports passing statement comparisons and kernel checks on the solution. The linked statement file is the challenge, with the proof supplied separately. For the rational case see also [the independent verification of classical $abc$](https://math.mit.edu/~drew/abc/). These are recent external results. They are not rebuilt in the numerical replay.

**[R]** Precisely, for degree $k\le8$, $\eta=1/(j+1)$, $j\ge0$, and $u\ne0,1$ in a number field $F$,
$$
 h(u)\le(1+\eta)\left(\frac1k\sum_{\mathfrak p}\log N\mathfrak p+
                 \frac{\log|\operatorname{disc}F|}{k}\right)+O_{k,\eta}(1).
 \tag{14}
$$
Here $h$ is absolute logarithmic height and only finite primes where $u$ or $u-1$ is not a unit are summed. The field-independent constant at each degree is essential. A constant depending freely on the field would not suffice.

### 7.2. Three hits force height at most exponential in the division cost

**[P]** Use the scaled $A,B',C,c,d,H$ of Section 6.3 for any three powerful hits. Put $L=\log C$ and write $D_Z$ for the squarefree part of $Z$, so $Z/D_Z$ is a square. With $\mathcal T=\mathcal S\cup\{2,3\}$ one has
$$
       \operatorname{rad}(Z)\le\Big(\prod_{p\in\mathcal T}p\Big)
                           \sqrt{Z/D_Z},\qquad Z=A,B',C.
$$
Outside $\mathcal T$, every positive odd exponent is at least three. This explains the factor $D_Z$ in the denominator.

**[P]** Apply (14) over $\mathbb Q$ to $B'/c$ with $\eta=1/100$. Its height is at least $\log B'-\log c$ even after common factors are removed, and the radical is at most $c\,\operatorname{rad}(A)\operatorname{rad}(B')$. Thus
$$
 \log B'-\log c\le(1+\eta)
 \left(\log c+\log B'-\tfrac12\log(D_A D_{B'})\right)+O_{\mathcal S}(1).
$$
Do the same for $C/d$. Rearrangement yields
$$
 \log(D_A D_{B'}),\ \log(D_{B'}D_C)
                 \le 2\eta L+O_{\mathcal S}(H).                 \tag{15}
$$
All logarithms of $c,d,c+d$ are $O(H)$.

**[P]** Take $F=\mathbb Q(\sqrt A,\sqrt{B'},\sqrt C)$. Its degree $k\le8$ and
$$
 \frac{\log|\operatorname{disc}F|}{k}
 \le\frac12\sum_{Z=A,B',C}\log(4D_Z)
 \le 2\eta L+O_{\mathcal S}(H).
$$
Indeed a nontrivial quadratic adjunction of $\sqrt{D_Z}$ has relative discriminant dividing the discriminant $4D_Z$ of the order with basis $1,\sqrt{D_Z}$. The discriminant tower formula adds at most $\frac12\log(4D_Z)$ after degree normalization. Trivial adjunctions add zero. The second inequality follows by adding (15).

**[P]** Now set
$$
         u=\frac{\sqrt C+\sqrt{B'}}{\sqrt C-\sqrt A},\qquad
         u-1=\frac{\sqrt{B'}+\sqrt A}{\sqrt C-\sqrt A}.
$$
Each numerator and denominator divides one of $d,c,c+d$ as an algebraic integer by the conjugate-factor identities. The normalized radical in (14) is at most $\log(cd(c+d))$, since the sum of residue degrees above a prime is at most $k$. At the positive real embedding,
$$
 u=\frac{(\sqrt C+\sqrt{B'})(\sqrt C+\sqrt A)}{c+d}>
 \frac C{c+d}>1,\qquad h(u)\ge\frac{L-\log(c+d)}8.
$$
Applying (14) again, now with parameter 1, gives $L/8\le4\eta L+O_{\mathcal S}(H)$. Since $4/100<1/8$, this proves
$$
              \max(\log x,\log y,\log z)\le L\ll_{\mathcal S}H. \tag{16}
$$

### 7.3. Summation and the remaining finite question

**[P]** Sum (16) over sliding triples. The sum of their budgets is at most $2S$, also with wraparound for one or two hits on a cycle. On a prefix the last two hits cost at most $2\log X$. This proves (13). It gives $P\ll_{\mathcal S} n/\log(2n)$ by $\log(P!)$, and $P\ll_{\mathcal S} n/\log M$ on cycles with $M>1$. No finite upper cutoff for the power exponent was imposed.

**[P]** One can reduce the start dependence even for an open list. For $n\ge3$ put $b=(\log n)/4$, $\Phi(x)=\log(\max(b,\log x)/b)$. Split the hits into disjoint chronological triples. Those beginning below $\sqrt n$ number at most $\sqrt n$. For each other triple of length $j$ edges, (16) and $H\log 2\le j\log4+\log x-\log z$ show
$$
 1\ll_{\mathcal S}\frac{j}{\log n}+
                   \max(0,\Phi(x)-\Phi(z)).
$$
Indeed divide by $\log x$ and use $1-v\le-\log v$ for $v=\log z/\log x$ when $z$ is above the cutoff. Below it, the potential decrease is at least $\log2$. Positive increments of $\Phi$ along the orbit are $O(1/\log n)$ since $U(x)\le2x$. Its total decreases therefore cost at most $\Phi(x_0)+O(n/\log n)$. Including leftover hits gives the source-sensitive bound $P\ll_{\mathcal S}n/\log n+\Phi(x_0)$.

**[P]** In particular no divergent trajectory can have a positive upper density of such hits, even allowing an arbitrary mixture of exponents. An all-powerful cycle would have $\log(n!)\ll n$, bounding its length, then (13) bounds its maximum. Only finitely many such cycles are possible. The same conclusion applies to cycles with any prescribed positive lower fraction of powerful hits, using (13) for length and then $X\le2^n M$ for height.

**[H]** The imported constants are enormous. This finiteness argument gives no practical exhaustive check at that threshold. It does not exclude every individual all-perfect-power cycle with varying exponents.

### 7.4. An explicit leading coefficient for unbounded exponents

**[P]** Rational $abc$ alone gives a sharper count for the union of all exponents at least a fixed $k\ge3$. Denote its number of hits by $P_{\ge k}$, counting each value once even if it has several representations. On cycles and fixed-source prefixes, with $\gamma=\log_2 3$,
$$
 \limsup_{n\to\infty}\frac{P_{\ge k}\log_2 n}{n}
                  \le \frac{\gamma-1}{k-2}.                    \tag{17}
$$
The limit superior on cycles refers to any family with lengths tending to infinity. In particular the upper coefficient for all nonsquare perfect powers together is $\gamma-1$. Combining with (12) gives coefficient at most $3\gamma-1$ for the full union, independently of number-field $abc$.

**[P]** For consecutive hits $x,y$ of this union, put $Z=2^A y=3^r x+Q$, $g=\gcd(Z,Q)$. In the primitive sum the radical is at most $6(Q/g)(xy)^{1/k}$, since $\operatorname{rad}(x)\le x^{1/k}$ and similarly for $y$. This use of $Q/g$ avoids paying for the common factor twice. With $s=1+\epsilon$ sufficiently close to 1, rational $abc$ and $g^{1-s}\le1$ give
$$
 Z\ll_\epsilon Q^s(xy)^{s/k},\qquad
 (1-2s/k)\log_2 Z
 \le s\left[A+(\gamma-1)r-(A+\gamma r)/k\right]+O_\epsilon(1),
$$
using $xy\le Z^2/(2^A3^r)$ and (1). Subtracting $A$ after division by $1-2s/k$ yields
$$
 \log_2 y\le
 \frac{A+((k-1)\gamma-k)r}{k-2}
       +O_k(\epsilon A)+O_{k,\epsilon}(1).
$$
The coefficient of $r$ is positive for $k\ge3$. Sum over successive gaps, omitting the first hit of an open list. Their budgets sum to at most $S$, their lengths to at most $n$, and the elementary count in the next paragraph, first at fixed small $\epsilon$ and $\xi=1/2$, gives $O(n/\log n)$ hits by absorbing the constant per gap into the logarithmic lower bound for large hits. The resulting upper bound, divided by $n$, is $k(\gamma-1)/(k-2)+O_k(\epsilon)+o(1)$.

**[P]** For fixed $0<\xi<1$, at most $O_k(n^{1-\xi}\log n)$ different such powers lie below $n^{k(1-\xi)}$, by counting bases separately for each possible exponent up to $k\log_2 n$, and adding 1. Every other hit contributes at least $k(1-\xi)\log_2 n$. Letting $n$ grow and then $\epsilon,\xi$ decrease proves (17). The same coefficient holds for powers up to factors supported on fixed $\mathcal S$ if the count below a height $V$ is enlarged by a factor $O_{\mathcal S}((1+\log V)^{|\mathcal S|})$. Indeed the part coprime to $\mathcal S$ is an actual power, and the radical acquires only the fixed factor $\prod_{p\in\mathcal S}p$.


## 8. Exact census and controls

### 8.1. Coverage and conventions

**[C]** The integer matrix contains 350 rows. The tripling scan tests every odd minimum through $10^6$ for each odd offset $-63\le D\le63$. It stops on returning to the minimum, falling below it, or detecting a repeated state above it. No period cutoff was reached or needed. There are 135 positive-offset cycles, of which 93 have $K>1$, and 117 negative-offset cycles, of which 85 have $K>1$. The counts include scalings and offsets divisible by 3. The supplementary $5x+1$ scan tests minima through $10^5$ and periods through 32 and finds the cycles through 1, 13 and 17.

**[R]** The comparison inventory is [*Cycle data for rational worlds*](https://docs.google.com/spreadsheets/d/1WF_vPAAXi-smm8do-3qNGYG6-bOFQjQuV5Tv3RfQnGo/edit?usp=sharing), using its signed primitive rows through denominator 63. Negative starts are reflected to a negative offset. **[C]** The 78 primitive $(D,M,K,S)$ tuples with $\gcd(M,D)=1$ matched that inventory, including the trivial rows. The replay pins their sorted digest and regenerates the tuples offline. **[H]** This is bounded search completeness and a match to a specified published list. There is no global completeness theorem for undiscovered cycles.

**[P]** For an odd input and positive even offset, $3x+D$ stays odd and increases, so no positive cycle arises. A nonzero offset is fixed in each of the integer scans. If a candidate minimum $m$ has nonpositive first numerator, it cannot occur in a positive cycle. Otherwise all checked higher states also have positive numerator. Clipping the search on a strict drop is valid since the candidate is the proposed minimum.

**[C]** The 54 strict ordinary total-delay records through $10^7$ include 1 and 2, whose odd lists before 1 are empty. Ordinary delay counts $x\mapsto3x+1$ and each division separately. A scan in increasing starting order uses the previously computed delay after the first strict drop, with checked unsigned integer arithmetic. For orbit measurements, strip initial powers of two and omit the terminal 1. The recorded maximum valuation and count $h$ include the last edge to 1. This gives one more outgoing edge than the internal prefix convention in Sections 1–2. The matrix also contains 38 starts $2^j-1$ with $2\le j\le32$ or $j\in\{53,61,63,64,89,127,161\}$, plus 9663, 2312267 and 63728127.

**[P]** Each unordered distinct pair has weight two in the sum and product histograms, and each diagonal has weight one. Positive differences and reduced ratios above one reconstruct the ordered energies independently via $n^2+2\sum r^2$. For a fixed difference or ratio the smaller predecessor is unique. Processing upper endpoints in increasing order therefore gives exact longest chains by adding one to the predecessor's length. Midpoint counting independently checks $P_3$, and exact divisibility of the middle square by the preceding term checks GP extension. Perfect-power tests use integer root searches, excluding 1 in the matrix.

### 8.2. Selected rows

**[C]** Cycle labels specify the map and minimum. For the other rows the label gives the start or control. The columns sum, diff, prod and ratio give set cardinalities. The fixed column is the largest multiplicity of a ratio greater than one. AP and GP give lengths. The final columns count squares and all perfect powers with base greater than one. The full integer file is `census/matrix.tsv`. The additional control file is `controls.tsv`.

| Evidence and sample | n | sum | diff | prod | ratio | E+ | E× | AP | P3 | fixed | GP | sq | pp |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [C] 3x-1, 5 | 2 | 3 | 3 | 3 | 3 | 6 | 6 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x-1, 17 | 7 | 26 | 35 | 28 | 43 | 107 | 91 | 2 | 0 | 1 | 2 | 1 | 1 |
| [C] 3x+5, 19 | 3 | 6 | 7 | 6 | 7 | 15 | 15 | 2 | 0 | 1 | 2 | 1 | 1 |
| [C] 3x+5, 23 | 3 | 6 | 7 | 6 | 7 | 15 | 15 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+5, 187 | 17 | 145 | 237 | 153 | 273 | 633 | 561 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+5, 347 | 17 | 152 | 269 | 153 | 273 | 569 | 561 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+11, 1 | 2 | 3 | 3 | 3 | 3 | 6 | 6 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+11, 13 | 8 | 30 | 39 | 35 | 55 | 164 | 124 | 3 | 1 | 2 | 3 | 2 | 2 |
| [C] 3x+13, 131 | 15 | 107 | 179 | 120 | 211 | 511 | 435 | 3 | 7 | 1 | 2 | 0 | 0 |
| [C] 3x+13, 211 | 5 | 15 | 21 | 15 | 21 | 45 | 45 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+13, 227 | 5 | 15 | 21 | 15 | 21 | 45 | 45 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+13, 251 | 5 | 15 | 21 | 15 | 21 | 45 | 45 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+13, 259 | 5 | 15 | 21 | 15 | 21 | 45 | 45 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+13, 283 | 5 | 15 | 21 | 15 | 21 | 45 | 45 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+13, 287 | 5 | 15 | 21 | 15 | 21 | 45 | 45 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+13, 319 | 5 | 15 | 21 | 15 | 21 | 45 | 45 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+29, 11 | 9 | 40 | 53 | 45 | 73 | 197 | 153 | 3 | 1 | 1 | 2 | 2 | 2 |
| [C] 3x+29, 3811 | 41 | 861 | 1641 | 861 | 1641 | 3321 | 3321 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+29, 7055 | 41 | 861 | 1641 | 861 | 1641 | 3321 | 3321 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 3x+31, 13 | 12 | 55 | 77 | 78 | 133 | 460 | 276 | 4 | 8 | 1 | 2 | 0 | 0 |
| [C] 5x+1, 1 | 2 | 3 | 3 | 3 | 3 | 6 | 6 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 5x+1, 13 | 3 | 6 | 7 | 6 | 7 | 15 | 15 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] 5x+1, 17 | 3 | 6 | 7 | 6 | 7 | 15 | 15 | 2 | 0 | 1 | 2 | 0 | 1 |

| Evidence and sample | n | sum | diff | prod | ratio | E+ | E× | AP | P3 | fixed | GP | sq | pp |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [C] 27 | 41 | 569 | 905 | 859 | 1633 | 6505 | 3337 | 4 | 40 | 2 | 2 | 1 | 2 |
| [C] 626331 | 189 | 17794 | 35051 | 17955 | 35533 | 72905 | 71253 | 6 | 9 | 1 | 2 | 0 | 0 |
| [C] 837799 | 195 | 18676 | 36733 | 19104 | 37809 | 80871 | 75903 | 4 | 40 | 3 | 2 | 1 | 2 |
| [C] 8400511 | 256 | 32516 | 64335 | 32894 | 65273 | 135264 | 130832 | 3 | 38 | 2 | 2 | 1 | 2 |
| [C] 2^21 − 1 | 109 | 5460 | 10405 | 5992 | 11761 | 29761 | 23677 | 5 | 53 | 2 | 2 | 1 | 1 |
| [C] 2^61 − 1 | 309 | 47567 | 94315 | 47891 | 95159 | 194173 | 190685 | 4 | 38 | 3 | 2 | 1 | 1 |
| [C] 2^161 − 1 | 721 | 260272 | 519089 | 260281 | 519121 | 1039025 | 1038961 | 3 | 2 | 1 | 2 | 1 | 1 |
| [C] poly 13, 1 | 2 | 2 | 2 | 3 | 3 | 8 | 6 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] poly 31, 1 | 3 | 4 | 4 | 6 | 7 | 21 | 15 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] poly 35, 7 | 2 | 2 | 2 | 3 | 3 | 8 | 6 | 2 | 0 | 1 | 2 | 1 | 1 |
| [C] slow | 257 | 33153 | 65793 | 33153 | 65793 | 131841 | 131841 | 2 | 0 | 1 | 2 | 0 | 0 |
| [C] periodic | 257 | 33153 | 65793 | 33153 | 65793 | 131841 | 131841 | 2 | 0 | 1 | 2 | 0 | 0 |

**[C]** The largest AP in the cycle matrix is $17,29,41,53$ on $3x+31$ through 13. The $3x+11$ cycle through 13 contains $25,35,49$, a GP of ratio $7/5$. The $3x+29$ cycle through 11 contains the edge $121\to49$ of valuation 3. The largest record AP is $23+114j$ for $0\le j<6$ at 626331. The Mersenne maximum is $47+216j$ for $0\le j<5$ at exponents 21 and 22.

### 8.3. Carry-free and variable-offset controls

**[P]** Over $\mathbb F_2[t]$ use the odd-polynomial map that strips the exact power of $t$ from $(1+t)x+b$, omitting zero numerators. Binary integers encode coefficients from the constant term upward. A cycle cannot exceed degree $\deg b$. Above that degree the degree never increases, and a constant higher degree forces every division exponent to be 1. Subtracting the fixed point $b$ would then give multiplication by $(1+t)/t$ around the cycle, which has infinite order. Addition and subtraction are XOR. Distinct APs have length at most two in characteristic two. Products use carry-free multiplication and ratios are reduced in the polynomial ring. A polynomial square or power must have a root of no higher degree, making the enumeration finite.

**[C]** All odd masks $1\le b\le63$ yield 66 polynomial cycles in total. The table displays non-singleton cycles for masks 13, 31 and 35. The two variable-offset controls use 257 states each from $12\cdot2^{80}+1$. The slow schedule takes successive differences of $\lfloor\log_2(3^j128^{32}/(128+j)^{32})\rfloor$, computed by integer division and bit length. The periodic schedule repeats $1,1,3,1,1,2$. At each step choose the least integer above $3x/2^a$ congruent to $5\bmod12,\ 7\bmod12,\ 5\bmod6$ for $a=1,2,3$ respectively. The replay verifies every resulting offset lies in $[1,47]$ and is $1\bmod6$, with no repeated input. Both lists have distinct unordered sums and distinct unordered products.

### 8.4. Power search

**[C]** The search through odd $u\le10{,}000{,}001$ gives seven square edges, including the fixed point. In root coordinates they are
$$
 (1,1),\ (15,13),\ (209,181),\ (2911,2521),\
 (40545,35113),\ (564719,489061),\ (7865521,6811741).
$$
Only 1 gives a lag-two square return or a three-square chain. For $m=3,4,5$ and $u^m\le10^{18}$, the respective numbers of odd roots tested are 500000, 15811 and 1991. Each exponent gives just $1\to1$. A separate union scan of 505098 odd perfect powers through $10^{12}$, including 1, finds six edges to any perfect power, all square edges. Its target list extends to $2\cdot10^{12}$, since $U(x)\le2x$. These counts use no floating-point tests.

**[C]** Useful nonconsecutive witnesses include $357^2\to71^2\to5^2$ at times $0,4,8$, and $131^2,35^2,125,11^2$ at times $0,14,22,27$. The latter includes a nonsquare cube. The replay checks the scaled integer equations, the elliptic identity when applicable and the factorization identities used in the height argument.

## 9. Referee findings and reproducibility

| Evidence | Proposed inference | Finding |
|:---|:---|:---|
| [P] | An AP immediately forces a large valuation | Only after stripping its common branch. Both the drop and the rise are needed for (3). |
| [P] | An AP at the end of a prefix might evade all internal tests | The common-word lemma forces usable representatives in triples. |
| [P] | Large full-set doubling rules out cubic energy | The Cauchy inequality alone runs the wrong way. Section 3 bounds energy directly. |
| [P] | Subgroup sparsity settles a single ratio | The rank-one aggregate still allows linear multiplicity for a particular ratio. |
| [P] | A square chain needs simultaneous Pell estimates | The two-step factorization already settles it. |
| [P] | A fixed-exponent theorem controls arbitrary mixtures | Summing nonuniform constants is invalid. The radical bound supplies uniformity. |
| [P] | These restrictions exclude the comparison maps | Additive cancellation holds for each fixed tripling offset. The return budget survives many other maps. The square congruence uses the exact coefficients. |
| [H] | The estimates settle nonexistence or give the optimal exponents | No conflicting lower bound on the same quantities is proved. |

**[C]** Run `bash replay.sh` from the accompanying directory. It rebuilds both C11 programs, regenerates all matrices, checks their digests, compares the displayed rows with the regenerated tables and runs the exact arithmetic fixtures. The scripts use Python's standard library and the C compiler with `-O2 -Wall -Wextra -Werror -std=c11` and `-lm`. Each execution is limited to 240000 KiB of virtual memory and 12 seconds. The overall driver enforces a deadline below 15 seconds.

**[H]** The numerical checks cover bounded statements, rational exponent margins, the bin counts, sample graph and coset inequalities, explicit recurrences and witnesses. They cannot verify the universal Fourier, inverse-additive, unit-equation, Thue or height theorems by enumeration. Those dependencies are identified in the proofs. No formalization of this report is claimed.
