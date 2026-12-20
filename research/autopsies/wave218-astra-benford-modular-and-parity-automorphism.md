# Wave 218-Astra: Full-Lifetime Benford's Law & Simultaneous Modular Equidistribution (`Test 562`), and the $2$-Adic Parity-Permutation Automorphism $Q_\infty \in \operatorname{Aut}(\mathcal{T}_2)$ (`Test 563`)

> **Candidate Dossier `#234`** · **Fast-Kill / Positive-Engine Markdown (`0` LOC Lean)** · Both parts independently replayed (`4.40 s` and `4.22 s`, `0` errors) and hygiene-verified.
>
> - **Part I (`Wave 218-Astra-A`, `Test 562`):** Full-lifetime individual-orbit Benford's law ($D_B = O_\epsilon((\log X)^{-1/2+\epsilon})$ across all three clocks `T, C, U` and all integer bases $b \ge 2$, with exact classification of the three exceptional rotation cases: `U` base 2, `T` base 3, `C` base 6), simultaneous modular equidistribution modulo $m = 2^a 3^b m'$ with sharp $o(\log X)$ total-variation range, typical odd-orbit prime support $\sim N \ln\log_2 x$, and exact rational Syracuse stationary vectors modulo $3^b$ (`(1/3, 2/3)` mod `3`, `(8, 16, 11, 4, 2, 22)/63` mod `9`, exact vectors through `3^4`). *(Under independent cross-model Stage-2 audit in `Wave 169`.)*
> - **Part II (`Wave 218-Astra-B`, `Test 563`):** Exact theory of the $2$-adic parity-permutation automorphism $Q_\infty \in \operatorname{Aut}(\mathcal{T}_2)$: fixed-point growth $\liminf F_n/(n\log_2 n) > 100/39$ and $\log F_n = O(n/\log\log n)$, zero Hausdorff and upper box dimension of $\operatorname{Fix}(Q_\infty)$, exact permutation sign $\operatorname{sgn}(Q_n) = (-1)^{\operatorname{wt}(f_{n-1})}$, cycle-count upper bound $c(Q_n) = O(2^n/\log n)$ ($O(31^{n/5})$ for `5x+1`) vs exact Haar-random wreath-product martingale mean $(3/2)^n$, exact eventual order $e(n) = n - 4$ with Haar mass $1/16$ of continuum many infinite orbits, Boolean ANF/Walsh complexity through $j = 18$, and three exhaustive rational $Q_\infty$-orbit classifications (all denominators $\le 1,000$ without numerator or period cutoff; reduced odd box $|p|, q \le 101$ with `4,208` certified infinite orbits; and exact proof that among positive integers `1–100`, only the `7` powers of two are periodic under $Q_\infty$ while `93` have certified infinite orbits).

---

## Part I (`Wave 218-Astra-A`, `Test 562`): Full-Lifetime Individual-Orbit Benford's Law & Simultaneous Modular Equidistribution

# Leading digits, congruences and distinct prime factors on stopped Collatz orbits

**[P] Abstract.** On a set of starts of natural density one, all three clocks have uniform logarithmic phases in every fixed integral base up to the first passage below a diverging subpower floor. The same holds up to a specified cycle vertex within its basin. A two-logarithm estimate gives discrepancy $O_\epsilon(L^{-1/2+\epsilon})$ for every $\epsilon>0$, with $L$ the input bit scale. Except for one rotation base per clock, no power greater than $1/2$ can work for all moving floors. We obtain joint laws with every fixed congruence, a uniform result over unbounded moduli in maximum cell error, and a different, sharp scale in total variation. On the odd clock, the number of distinct primes seen is asymptotic to the number of observations times the natural logarithm of the bit length. The main device is to test every possible continuation at a record of the multiplicative part of the orbit. This avoids conditioning future binary digits on all the previous observations. A separate comparison handles the last short part of the path. We give the sparse-input arguments as well.

**[R] Reading convention.** [P] denotes a paper proof, including applications of named theorems. [C] denotes a source check or finite computation. [R] denotes a limitation or refuted inference. [H] denotes an open question or conditional improvement. A tag covers the following argument, displays and tables until the next tag. No machine proof, priority claim, or resolution of the Collatz conjecture is intended.

## 1. [C] Scope of earlier work

* [Kontorovich and Miller, §5, especially Theorem 5.3](https://arxiv.org/pdf/math/0412003#page=14) take a density limit over starts, then a large odd-step limit for a **normalized ratio**. Their finite-type condition on $\log_B2$ excludes powers of two. Their warning about those bases concerns that statistic.
* [Lagarias and Soundararajan, Theorem 2.1](https://arxiv.org/pdf/math/0509175#page=5) give the individual initial shortcut result for **every fixed integer** $B\ge2$, including 2, with $X\ge2^N$, discrepancy at most $2N^{-1/36}$ outside $O_B(XN^{-1/36})$ exceptions. They use indices $1,\ldots,N$. Moving one endpoint costs at most $1/N$. [Kontorovich and Lagarias, §9](https://arxiv.org/pdf/0910.1944#page=57) discuss this finite-time interpretation and the stochastic models.
* [Tao, Theorem 1.3, Remark 1.13 and §7](https://arxiv.org/pdf/1909.03562) gives almost-bounded descent in logarithmic density and the ternary random variable underlying our stationary law. [Inselmann, Theorem 1.1](https://arxiv.org/pdf/2402.03276) gives simultaneous log-height approximation on the drift scale in natural density. An error $o(\log x)$ in log height alone does not control fractional parts.
* The October 2026 manuscripts of David Leen, [A Gaussian law for Collatz total stopping times](https://doi.org/10.5281/zenodo.23046896) and [Brownian motion in Collatz orbits](https://doi.org/10.5281/zenodo.23252395), Theorems 1–3, Corollaries 1.1 and 1.3 and §1.6 of the latter, treat the basin clock, path to the minimum, and independence from terminal labels and fixed **initial** progressions. The latter explicitly separates target positivity from the clock theorem. See also [Petojević and Tamura](https://arxiv.org/abs/2611.39424) on coalescence and transfer to primes.
* **Direct overlap.** The 18 December 2026 [preprint on past-horizon adelic equidistribution, Theorem 3](https://rstation.ai/problems/collatz/papers/389) already states all-base individual shortcut discrepancy at deterministic $(1/\mu-\epsilon)\log_2 H$ on translated intervals. Its fixed-time modulus cutoff concerns the distribution **over starts**. [Joint torus equidistribution for Syracuse orbits](https://rstation.ai/problems/collatz/papers/335) likewise averages over starts and uses linear phases. We do not rely on either preprint.
* The project study *Noisy Collatz and the skew product*, §§9–11, already treats base-two stuttering, comparability with ordinary rotation discrepancy at the binary horizon, and nonuniform invariant lifts. The counting and transfer arguments below build on the working papers *Almost-bounded Collatz orbits in natural density*, *Almost-bounded Collatz orbits on sparse sets and in translated intervals* and *Gaussian clocks and Brownian paths for the Collatz map*. We include the needed arguments, in particular the extra ternary precision for sparse samples and positivity. The short-interval exponent in the second paper is unnecessary here.

**[R]** The factor $4.81884\ldots$ relates the drift lifetime to one binary window. It is neither a factor of improvement in discrepancy nor a claim to be first beyond that window. Infinite continuations of eventually periodic orbits have atomic empirical measures.

## 2. [P] Statement

Write $\log=\log_2$, $\ln=\log_e$, $\lambda=\log 3$, $\mu=1-\lambda/2$, and $\mathbf e(z)=\exp(2\pi i z)$. For $d=1,-1,5$ the raw map $C$ halves even states and sends odd $y$ to $3y+d$. The shortcut $T$ incorporates the next halving. $U$ acts on odds by dividing $3y+d$ by $2^{G(y)}$, where $G(y)=v_2(3y+d)$. Strip initial twos before using $U$.

The conclusions below concern positive integer starts. A sample consists of states at indices $0\le i<\tau$, where $\tau$ is the **first** time the indicated clock reaches $\le f(x)$, with $f(x)\to\infty$ and $\log f(x)=o(\log x)$. The floor is fixed from the original input. Alternatively restrict to the basin of a fixed cycle and stop at a chosen vertex of that cycle, odd for $U$. All statements disregard empty or infinite samples as exceptional. They have relative density zero in the specified populations. Use the appropriate clock length $N_J$, $J=U,T,C$. Put $L=\log X$ for starts uniform up to $X$, or the bit length of the input up to comparable constant factors for rates. For asymptotic equivalents use $L_x=\log x$.

**[P] Theorem 1.** For $d=\pm1$, in natural-density probability,
$$
 (N_U,N_T,N_C)/L_x\longrightarrow (1,2,3)/(2-\lambda).
$$
For a fixed integer $B\ge2$, **every power below $1/2$** is available in (1), by the 2026 two-logarithm theorem in (6a). Thus, for example, $\varepsilon(X)=(\log_2 X)^{-0.49}$ works eventually with exceptional fraction $o(1)$ for each fixed base and modulus. The onset is ineffective. For a separate bound using only the older published Diophantine input, put $s_B=\beta$ if $B=2^i3^j$ and $s_B=2\beta$ otherwise, where $\beta=4.116201$. For each clock, each fixed $m\ge1$ and every residue $r$, outside a set of probability $o(1)$ the bounds are
$$
 \sup_{0\le u\le1}\left|
 \frac{\#\{y\text{ sampled}:y\equiv r\bmod m,\ \{\log_B y\}\le u\}}{N_J}
       -u\,\nu^J_m(r)\right|
 \ll_{B,m,\epsilon}\begin{cases}
 L^{-1/2+\epsilon} & \text{by (6a), any fixed }\epsilon>0,\\
 (\ln L/L)^{1/s_B} & \text{by the 2018 bound}.
 \end{cases}                                                        \tag{1}
$$
In particular $m=1$ gives the requested star discrepancy. The implied constant can be absorbed by a slightly smaller exponent for sufficiently large $X$. In the second row, the marginal bound improves to $O(L^{-1/\beta})$ for **all three clocks** in bases supported on 2 and 3. In this older version the guaranteed powers are $1/4.116201$ in bases 2 and 3 and $1/8.232402$ with the indicated logarithmic loss in base 10.

The conclusions hold separately on every fixed cycle basin, including the three indicated by $1,5,17$ for $d=-1$. We make no assumption that this list is exhaustive. For $d=1$ the moving-floor conclusions also hold for primes up to $X$ and for $x=P(n)$ with $n$ uniform up to $Y$, $P$ any fixed nonconstant integer polynomial with positive leading coefficient. Ignore finitely many exceptions and use $L=\log Y$ for rates in the polynomial case. These assertions concern each fixed $f$. They give no uniform rate for the exceptional fraction over arbitrarily slowly diverging $f$.

**[P] Theorem 2.** Write $m=2^a3^c q$ with $(q,6)=1$. Let $H_a$ be uniform modulo $2^a$, $H_a^o$ uniform on the odd classes, and $V_q$ uniform modulo $q$. Missing factors are one-point spaces. With independent $G_i$ of law $2^{-e}$ at $e\ge1$, set
$$
 A_i=G_1+\cdots+G_i,\qquad Y_c=\sum_{i=1}^c3^{i-1}2^{-A_i},\qquad
 \pi_c^d=\mathcal L(dY_c\bmod3^c).
$$
Denominators are inverted in the odd ring. With $F(y)=3y+d$ and $\#$ denoting pushforward,
$$
 \nu^U_m=H_a^o\otimes\pi_c^d\otimes V_q,\qquad
 \nu^T_m=H_a\otimes\pi_c^d\otimes V_q,\qquad
 \nu^C_m=\tfrac23\nu^T_m+\tfrac13 F_\#\nu^U_m.                       \tag{2}
$$
In all populations of Theorem 1 with empirical law $\widehat\nu$,
$$
 \sup_{m\ge2}\max_r|\widehat\nu^J_m(r)-\nu^J_m(r)|=o_{\Pr}(1).          \tag{3}
$$
Thus **no finite growing cutoff** is required for the stated absolute error. In total variation the uniform range $m\le M(L)$ holds for $M=o(L)$. For unrestricted integer starts it fails if $\limsup M/L>0$. In particular these two answers describe different metrics.

Every fixed $q$ prime to 6 divides a fraction tending to $1/q$ of the observations. At a fixed prime $p\ge5$ the empirical state valuation has masses $(1-1/p)p^{-k}$, $k\ge0$. The joint laws at finitely many such primes factor. Along the shortcut clock the state valuation $v_2$ has masses $2^{-k-1}$ for $k\ge0$. On the raw clock the corresponding masses are $1/3$ at zero and $2^{1-k}/3$ for $k\ge1$ by (2). All sampled odd states have $v_2=0$. On odd inputs the **outgoing** valuation $G$ has empirical masses $2^{-e}$, $e\ge1$, and empirical mean tending to 2. These laws hold simultaneously in the usual countable sense. For any fixed $f$, intersect the first $j$ good conditions with tolerances tending to zero on successive sufficiently late ranges, making the bad proportion up to every endpoint tend to zero by choosing cutoffs where the first $j$ bad proportions together are $\le 1/j$ for all later endpoints. Equivalently one can use summable bounds $2^{-j}$ on those proportions. There is no uniform assertion over unbounded bases.

**[P] Theorem 3.** For $d=\pm1$ on integer starts and within each basin, and for $+1$ on primes,
$$
 \omega\left(\prod_{i<N_U}U^i(\operatorname{oddpart}(x))\right)
      =(1+o_{\Pr}(1))\,N_U\ln L_x.                                    \tag{4}
$$
Polynomial samples for $+1$ have at least $\gg_P L_x\ln L_x$ distinct primes with probability tending to one. Only the order of a lower bound is asserted for that sample.

**[P] Controls.** The integer clock and marginal phase arguments work also for $d=5$. For $5\nmid q$, (1)–(3) hold over these moduli. When $5\mid q$ there is a conserved distinction between multiples and nonmultiples of 5. For $q=5q_0$, $(q_0,30)=1$, replace uniform modulo 5 by the point mass at zero or uniform on its four units according to the initial class. The computation uses this correction.

## 3. [P] The finite kernels and phases

**Binary coding.** If $\epsilon_i=T^i x\bmod2$ and $k_i=\sum_{j<i}\epsilon_j$, then
$$
 T^t x=\alpha_t x+d E_t,\quad \alpha_t=3^{k_t}2^{-t},\quad
 2^tE_t=\sum_{i<t}\epsilon_i2^i3^{k_t-k_{i+1}}=:F_t .
 \tag{5}
$$
Lifts differing by $2^t$ have the same word and images differing by the odd number $3^{k_t}$. Induction gives a bijection on words. In particular $F_t$ is injective at fixed count, $F_t<6^t$ and $E_t<3^{k_t}$ (sum the $2^i$). The current binary residue is decoded from the **next** $a$ bits. In a two-sided fair sequence the odd modulus reads the past. On $3^c$ the last $c$ ones erase the entering residue. Reading backwards from a cut, the distances to the ones have independent geometric increments. This gives exactly $\pi_c^d$, also at an odd cut because the current bit is fresh. The same argument at successive odd sections yields the iid-gap kernel. This is a stationary model for the tests, not an assertion that a fixed integer orbit is a Markov chain.

The ternary vector has a finite closed form. In $Y_c$ replace every $G_i$ by a value $e=1,\ldots,h$, $h=2\cdot3^{c-1}$, with weight $2^{h-e}/(2^h-1)$, then sum the products with the required residue. Indeed $2^h=1\bmod3^c$. For $d=1$ a single step gives residues 1 and 2 with probabilities $1/3,2/3$ respectively. Inserting the compulsory raw image at every odd shortcut step proves (2) once empirical convergence is established. In particular the raw ternary masses modulo 3 are $5/9,4/9$ on 1 and 2. The raw binary and ternary factors need not be independent. When $a\ge1$ the inserted measure has binary law uniform on even classes and ternary law $F_\#\pi_c^d$. For $d=1$, modulo 6, the mass at the odd class 1 is $1/9$, different from the product $5/27$.

**The coprime kernel.** Suppose $(q,6d)=1$, $q>1$. Each $x\mapsto(3x+d)2^{-e}$ is a permutation, proving double stochasticity. The finite semigroup is a group. It contains division by 2 by taking the quotient of two consecutive maps, hence $x\mapsto3x+d$. Conjugating by doubling gives $3x+2d$, and composing with the inverse gives translation by $d$. Thus even composite $q$ give irreducibility. The first map fixes $-d$, giving aperiodicity. For $d=5$ on $5q_0$ the same group contains all translations by multiples of 5 and division by 2 permutes the units transitively modulo 5. The two classes are closed. Both are aperiodic by the following argument. Modulo 5 the multiplier $3/2^e$ includes the identity. A cyclic decomposition would have a common one-step increment under every generator, zero under the quotient of two generators and thus under doubling and the translation obtained from conjugation. Its classes would be constant on translation fibers, and the identity multiplier forces period one.

**An explicit spectral estimate.** Assume $q>1$ and $(q,6d)=1$ again. For the odd kernel $P$ and the fair shortcut kernel $K$ on $q$, even after multiplying the branch weights by unit phases depending additively on the clock and the odd count, the mean-zero Fourier coefficient $\ell^1$ norm contracts in $D=\lfloor\log q\rfloor+3$ steps by a factor at most $1-1/1024$. Consequently the second eigenvalue modulus of either untwisted kernel satisfies
$$
 \rho\le(1-1/1024)^{1/D},\qquad 1-\rho\ge 1/(1024D).                  \tag{6}
$$
This is a power bound, not a one-step singular-value bound.

To prove it, follow a nonzero character with balanced frequency $t$ after multiplying its index by $d$. Each branch multiplies $t$ by the slope. When $|t|\ge q/6$, pair the next two words $01,10$ for $K$, or gaps $(1,2),(2,1)$ for $P$. They have identical final frequency and twist. The translations differ in absolute value by $d/4$ in both cases. The phase separation in turns is at least $1/24$, since multiplication by four increases circular distance by at most four. The paired mass is $1/2$ or $1/4$. Only the first eligible cut is used.

While $|t|<q/6$, an even frequency divides literally by two in a shortcut step, possibly with a factor 3. An odd frequency then produces a large one. For $P$, start with $s=v_2(t)$. Realize gaps by waiting for heads. With probability $1/2$ flip $s+1$ is a head. Until then the cumulative divisions through flip $s$ are literal unless the large region was already entered. At the crossing step the numerator after those divisions is odd and has magnitude at most $3q/6$, so the last division produces a large representative. This fits in $s+1$ gaps. Thus the saving including the factor $1/2$ is at least $(1-\cos(\pi/24))/8>1/1024$ by $1-\cos x\ge x^2/2-x^4/24$ and $\pi>3.14$. Pair only at the **first** eligible cut, which is determined before the two new steps. There is room for both, since $s\le\lfloor\log q\rfloor-1$. Apply the triangle inequality on all remaining terms and iterate on Fourier columns. For $d=5$ on units modulo 5, a nontrivial multiplicative character of the multiplier has expectation of modulus strictly below one, but a twist could cancel it. We account for this twist explicitly in §4.


## 4. [P] Estimates on a binary block

Let $u=\log_B2,\ v=\log_B3,\ w=2u-v$ and define
$$
 R(h)=\max(\|hw\|,\|hu\|^2),
 \qquad z_i=\mathbf e(h(vk_i-ui)),\qquad
 A=\tfrac12\mathbf e(-hu)(1+\mathbf e(hv)).
$$
Double bars denote distance to the nearest integer. The two increments are $a=\mathbf e(-hu)$ and $b=\mathbf e(h(v-u))$. We have $1-\Re A\ge4\|hu\|^2$, $|1-ab|\le 2|1-A|+|1-a||1-b|\le 4|1-A|$, and $|a-b|\ll\sqrt{R(h)}$. Therefore $|1-A|\gg R(h)$.

**Diophantine input.** [Bondareva, Luchin and Salikhov (2018), Theorem 1, p. 18](https://m.mathnet.ru/php/getFT.phtml?jrnid=cheb&option_lang=rus&paperid=619&what=fullt#page=4) explicitly treats $h_1\ln2+h_2\ln3+h$ for large coefficient height, despite the narrower title about $\ln3$. Taking the constant term zero gives $|p\ln2-q\ln3|\gg\max(|p|,|q|)^{-\beta}$ for nonzero integer pairs, absorbing bounded heights by unique factorization. For $B=2^i3^j$ multiply $hw-\operatorname{nint}(hw)$ by $\ln B$ to obtain such a nonzero form of height $O_B(h)$, since $(2,-1)$ is not parallel to $(i,j)$. For arbitrary $B$, let $p,r$ be nearest integers to $hu,hw$. Then
$$
 |(2p-r)\ln2-p\ln3|\ll \sqrt{R(h)} .
$$
For large $h$, $p>0$, and for bounded $h$ simultaneous vanishing is impossible. Thus $R(h)\gg_B h^{-s_B}$. Only two logarithms are needed even in base 10.

**A stronger two-logarithm input.** [G. V. Chudnovsky, Theorem 11.1 and Corollary 11.5](https://arxiv.org/pdf/2610.28079#page=46) give, for fixed multiplicatively independent positive rationals $a_1,a_2$ and each $\delta>0$, a lower bound $\gg_{a_1,a_2,\delta}\max(|p|,|q|)^{-2-\delta}$ for nonzero integer pairs in $p\ln a_1+q\ln a_2$. See also [Corollary 1.2 of the later manuscript](https://arxiv.org/pdf/2611.30820#page=2). Apply this to **$4/3$ and $B$**. A nonzero positive or negative power of $4/3$ cannot equal an integral power of $B$ since the former has prime valuations of opposite signs. With $p=h$ and $q$ minus the nearest integer to $hw$, we get
$$
 R(h)\ge\|h\log_B(4/3)\|\gg_{B,\delta} h^{-2-\delta}.                  \tag{6a}
$$
The packing argument below consequently gives every exponent below $1/2$ for every base. For example $\delta=0.01$ gives $1/2.01>0.49$, absorbing the logarithmic loss and fixed constants. This is a direct use of the stated theorem in a recent preprint, with an ineffective constant. The two older routes give separately checkable fallbacks. We have checked the statement and its applicability here, without rerunning the preprint's formal supplement.

**[C] Earlier and explicit-constant alternatives.** [Rhin as quoted in Lagarias–Soundararajan, (5.11)](https://arxiv.org/pdf/math/0509175#page=13) supplies the older $\beta=7.616$. [A December 2026 preprint, Theorem 1.6](https://aixiv.online/pdf/2612.00003#page=2) states $\beta=4.054323765$ with prefactor $\ln(4/3)$ in the homogeneous form normalized by the coefficient of $\ln3$. The last two rows below show the substitution only. They use the separate explicit-prefactor preprint, while (6a) is stronger asymptotically. “Smooth” means supported on $\{2,3\}$. Base 10 uses the general row. Numbers in the rate rows are exponents.

| Quantity | Lower | Upper |
|---|---:|---:|
| odd steps per bit | 2.4094208 | 2.4094209 |
| shortcut steps per bit | 4.8188416 | 4.8188417 |
| raw steps per bit | 7.2282625 | 7.2282626 |
| uncovered fraction at one bit per step | 0.7924812 | 0.7924813 |
| published smooth | 0.2429424 | 0.2429425 |
| published general | 0.1214712 | 0.1214713 |
| Rhin smooth | 0.1313025 | 0.1313026 |
| Rhin general | 0.0656512 | 0.0656513 |
| preprint input smooth | 0.2466502 | 0.2466503 |
| preprint input general | 0.1233251 | 0.1233252 |

**[P] Random word estimates.** For any prescribed $A_0$, the estimates here fail on at most $O(L^{-A_0})$ of fair words. Allow all prefixes of a block of length $n\ll L$, every integer $1\le h\le L$, and any polynomial number of specified starting residues and tests, increasing constants as needed. The increments $z_{i+1}-Az_i$ are martingale differences of modulus $\ll\sqrt{R(h)}$. Summing the telescoping equation and using the bounded differences inequality in each coordinate gives, simultaneously,
$$
 \left|\sum_{i<t}z_i\right|
 \ll\min\{t,\ R(h)^{-1}+\sqrt{n\ln L/R(h)}\},\qquad
 \max_{i\le n}|k_i-i/2|\ll\sqrt{n\ln L}.
 \tag{7}
$$
The inequality follows by multiplying the conditional exponential bounds $\mathbb E\exp(vD)\le\exp(v^2b^2/2)$ for centered real differences bounded by $b$, using convexity and $\cosh t\le e^{t^2/2}$. A union over the times suffices.

**Joint tests.** Take a bounded test of the current residue, possibly marked by the current bit. For $m\le L^A$ split its input into $q$, the last $c$ ones, and the next $a'= \max(a,1)$ bits. Put $g=\lceil C_A(1+\ln L)^2\rceil$, enlarging the constant also for $A_0$. Discard the first $2g$ and last $a'$ positions if needed. Except with probability $O(L^{-A_0-A-10})$ per test the previous $g$ bits contain $c$ ones, by a binomial tail. Replace missing past by any fixed default. The future bits decode the binary part without conditioning on the starting binary state.

Condition at $i-2g$, just before that bit. For any fixed suffix from $i-g$ through $i+a'-1$, the test at $i$ is a bounded function of the coprime state at $i-g$, transported by a permutation. Fourier-expand it there. The nonconstant modes in the first $g$ steps, **including the multiplicative phase of that stretch**, cost at most $q(1-1/1024)^{\lfloor g/D\rfloor}$ by (6). The constant mode contributes $c_h z_{i-2g}$ with a coefficient independent of the entering state and time, $|c_h|\le1$ for tests bounded by one. For $h=0$ it equals the stationary expectation to within the missing-past error. In the $5q_0$ control, expand also on the four units using multiplicative characters. On the constant $q_0$ mode keep the entering character along with $z_{i-2g}$. Its two increments differ from $a,b$ by fourth roots of unity. The preceding proof of (7) uses the shifted distances to integers, bounded below in the combined quantity by $R(4h)/16$. For $h=0$ each nonconstant character has a strictly contracting average. The nonconstant $q_0$ modes still obey (6), as the extra character depends only on the count and length.

The centered residuals after conditional expectation form martingale differences on each progression of stride $2g+a'+1$. Summing their bounds by Cauchy–Schwarz gives
$$
 O\big(\sqrt{n g\ln L}+g\big)                                      \tag{8}
$$
for every prefix, including boundary losses. This proves the joint test estimate with (7) for $h\ne0$, and concentration around the stated expectation at $h=0$. An initial phase, even one chosen from the whole word, multiplies the entire sum by a unit. For raw insertions use the odd mark, compose the test with $F$ and add phase $v$ in the linear model. For odd states just use the mark. This proves considerably more than untwisted mixing on $q$ alone.

**Passage to discrepancy.** On a concatenation of $O(\ln L)$ blocks of total length $\ll L$ with $\sum\sqrt n\ll\sqrt L$, divide by a sample length $\asymp L$. The contribution for each nonzero harmonic is bounded by a constant times
$$
 \min\{1,\ (Z R(h))^{-1}+(Z R(h))^{-1/2}\}
       +O(L^{-1/2}(\ln L)^2),\qquad Z=L/\ln L.                          \tag{9}
$$
The constant $4h$ variant works identically. For a subprobability use the Erdős–Turán inequality normalized by its mass, then multiply back and add the zero-mode error. Endpoints can be approached by slightly larger or smaller intervals. The relevant bound is a constant times $H^{-1}+\sum_{h\le H}|\widehat\nu(h)|/h$ plus that error, by [Proposition 3.2 of Lagarias–Soundararajan](https://arxiv.org/pdf/math/0509175#page=6).

Here is the gain over using the worst denominator separately at every frequency. For any $s>2$ with $R(h)\gg h^{-s}$, integers with $R(h)\le r$ are spaced by $\gg r^{-1/s}$, including from zero, since $R(h-h')\le4r$. Their harmonic weight through $H$ is $\ll r^{1/s}(1+\ln^+(Hr^{1/s}))$. Take $H=\lfloor Z^{1/s}\rfloor$. The range $R\le1/Z$ costs $O(Z^{-1/s})$. On $2^j/Z<R\le 2^{j+1}/Z$ the cost is $\ll Z^{-1/s}(1+j)2^{j(1/s-1/2)}$, summable. The error from (8) is negligible. This proves (1) once the block and terminal assertions are supplied.

**Removing a logarithm on smooth bases.** If $B=2^i3^j$, then $(i+2j)u-jw=1$. For $R(h)$ sufficiently small in terms of the base, the nearest-integer errors of $hu,hw$ therefore satisfy that same relation with right side zero. Consequently $\|hu\|+\|hv\|\ll_B R(h)$, also true away from zero after increasing the constant. In (7) keep the martingale numerator itself, now bounded by $O_B(R(h)\sqrt{n\ln L})$. Multiply each local estimate by the true entering **linear** phase and add across the contiguous blocks. The exact identity
$$
 (1-A)\sum_{i<t}z_i=z_0-z_t+\sum_{i<t}(z_{i+1}-Az_i)
$$
pays only two boundary values globally. Moreover $\sum_{i<t}(\epsilon_i-1/2)z_i$ is bounded by $O(\sqrt{L\ln L})$ by the same prefix tests and summation of square roots. The odd marginal uses $\epsilon_i z_i$ and the raw marginal uses $(1+\mathbf e(hv)\epsilon_i)z_i$. Thus all three normalized bounds are $\ll_B\min(1,1/(LR(h)))+O(\sqrt{\ln L/L})$. The packing proof now takes $Z=L$, giving $O(L^{-1/\beta})$. These numerator estimates are tests on words just as in (7). They hold on subsegments by differencing prefixes, so the suffix transfer in §10 also retains them.

**Pure rotations and limits of the exponent.** Up to the terminal cut below, each true logarithm differs from its linear value plus seed phase by $O_d(L\,2^{-h_0})$ with $h_0\gg(\ln L)^2$. Indeed each odd correction is $\log_B(1+d/(3y))$. Thus $U$ in base two advances by $\lambda$ modulo one up to this cumulative error. The shortcut in base three advances by $-\log_3 2$ up to the same error. For either rotation $\theta$, $\|k\theta\|\gg k^{-\beta}$. The convergent denominators $q_i$ obey $q_{i+1}\ll q_i^\beta$. A stretch of $q_i$ terms is within $1/q_i$ of a rotated grid and has bounded count error. Greedy expansion of length $N$ uses $\ll\min(q_i^{\beta-1},N/q_i)$ such stretches at scale $i$. Sum below and above $N^{1/\beta}$ using $q_{i+2}\ge2q_i$. This gives $O(N^{-1/\beta})$. Enlarging arcs handles the true errors. In base two there are $G-1$ intervening even shortcut states and $G$ intervening even raw states, all at the **next** odd phase. In base three the raw insertion repeats the current phase up to the small correction. In both cases the marked-word argument accounts for the unequal weights.

### 4.1 [P] Which powers can be sharp?

Define the supremal power for a clock and a base to be the supremum of $\kappa$ for which the marginal discrepancy is $O(L^{-\kappa})$ with probability tending to one for **every** admissible moving floor, on unrestricted integer starts. Constants may depend on the floor. Put $\tau_*=\mu_{\rm irr}(\log_2 3)-1$, where the irrationality exponent is the supremum of the exponents of infinitely many rational approximations. Then the power is

| Clock | Pure rotation | Supremal power at that base | All other integer bases |
|---|---|---:|---:|
| $U$ | 2 | $1/\tau_*$ | $1/2$ |
| $T$ | 3 | $1/\tau_*$ | $1/2$ |
| $C$ | 6 | $1/\tau_*$ | $1/2$ |

Here $1\le\tau_*\le2$ using the two-logarithm result above. We prove the upper obstruction as well as the estimates giving these suprema. This distinction matters because exceptional-set size and endpoint logarithms affect attainment.

**Rotation cases.** In base 6 both raw increments equal $-\log_6 2$ modulo one up to the small correction. The three angles, up to signs, are $\lambda,1/\lambda,1/(1+\lambda)$. Integer translation and inversion preserve irrationality exponent, by transforming good fractions whose numerators and denominators are comparable. For each angle $\tau_*=\limsup\log q_{i+1}/\log q_i$ by best approximation and $(q_i+q_{i+1})^{-1}<\|q_i\theta\|<q_{i+1}^{-1}$. Thus the grid argument gives every power below $1/\tau_*$, including if $\tau_*=1$ by taking a slightly larger type.

Conversely choose integer octave indices $L$ nearest $q_{i+1}/(8c_J)$, where $c_J$ is the clock length per bit from Theorem 1. Then with probability tending to one $N_J$ lies between $q_{i+1}/10$ and $q_{i+1}/6$. The $q_i$-th harmonic of the rotation through that length stays in an arc of at most $1/6$ of a circle, hence its normalized sum has modulus bounded below. True errors on the high portion are negligible even at frequency $q_i=O(L)$, and the omitted portion is $o_{\Pr}(L)$. Integration by parts against the empirical distribution bounds this coefficient by $2\pi q_i D^*$. Along convergents realizing the limsup, this rules out every larger power. It works for any fixed admissible floor. It does not give a numerical evaluation of $\tau_*$.

**The other cases.** We exhibit a two-floor obstruction. Fix $h=1$ in the block notation and write $\zeta=\mathbf e(v)$, $b=a\zeta$. With $z_0=1$ in the linear model put
$$
 M_n=\sum_{j<n}(\epsilon_j-1/2)z_j,\qquad S_n=\sum_{j<n}z_j .
$$
Since $(1-A)S_n=z_0-z_n+(b-a)M_n$ and $A\ne1$, the Fourier sums on $T,U,C$ over the same shortcut segment are, up to bounded errors, $M_n/(1-A)$ times
$$
 b-a,\qquad 1-a,\qquad \zeta-a,
$$
respectively. Indeed $U$ uses $S_n/2+M_n$ and $C$ uses $S_n+\zeta(S_n/2+M_n)$. Vanishing means that $B$ is an integral root of 3, 2 or 6 respectively, giving exactly the rotations listed. With fair bits, $\mathbb E|M_n|^2=n/4$ and $\mathbb E|M_n|^4\ll n^2$ by integrating the bounded-difference tail. Hence $\Pr(|M_n|\ge\sqrt{n/8})\gg1$ by Cauchy–Schwarz.

To realize a random segment near the end, let $L=\lfloor\log x\rfloor$, $D=\lfloor L/\ln L\rfloor$, $t=\lfloor(L-2D)/\mu\rfloor$, $n=\lfloor D/4\rfloor$. Use the two deterministic floors on each octave
$$
 f_1=2^{L-\mu t},\qquad f_2=2^{L-\mu(t+n)}.
$$
Define them arbitrarily at bounded inputs. Both diverge and are subpower. On the octave the $n$ actual bits from time $t$ have fair law up to $o(1)$ in variation. Indeed apply the one-bit replacement of §7 through time $t-n$, with $n$ steps left before the inspected segment. Except with probability $O(\exp(-cD^2/L))$, the fair scales throughout exceed $3D/2$ by the maximal inequality. The summed (11) errors tend to zero. From the last fresh interval the next $2n$ bits fit in a single binary test. This proves the marginal assertion, with no independence claimed from the entering phase, which only rotates the sum.

By §5 the actual shortcut crossing indices differ from $t,t+n$ by $O(\sqrt{L\ln L})$ with probability tending to one. Replacing those indices costs $o(\sqrt n)$ **in the first harmonic sum**. In detail include the §4 fixed-frequency martingale and odd-mark tests on every subinterval of every high block. The union is polynomial. An interval of length $b'$ crossing at most $O(\ln L)$ blocks then has absolute sum $O(\ln L+\sqrt{b'}\ln L)$ by (7), the mark identity and Cauchy–Schwarz. The same holds for the other clocks through their mark formulas. The true phase errors are negligible and these windows lie above the terminal cut. With $b'=O(\sqrt{L\ln L})$ the bound is $o(\sqrt n)$. Thus on a fraction bounded below, the two stopped sums differ by $\gg_B\sqrt n$ in modulus. At least one stopped sample has discrepancy $\gg_B1/\sqrt{L\ln L}$ by the first harmonic inequality. At least one of the two fixed functions therefore violates any proposed power greater than $1/2$ on infinitely many octaves. An octave of positive exceptional proportion also obstructs natural density one up to its upper endpoint.

**[R]** This gives a sharp supremum for the guarantee over floors, without asserting a fluctuation lower bound for every single choice of floor, for each fixed basin or for sparse inputs. It gives no universal root-scale constant. For the rotation cases, a numerical claim of $1/\tau_*=1$ would require the additional irrationality-exponent result $\mu_{\rm irr}(\log_2 3)=2$.

## 5. [P] From one binary period to a stopped orbit

**High states.** Work on $[2^L,2^{L+1})$, using real $L$. Set $h_0=\lceil(1+\ln L)^3\rceil$ and $H_0=2^{h_0}$. Begin at time zero. At a record minimum of $\log\alpha_t$ with $s=L+\log\alpha_t\ge h_0/2$, test a block of length $n=\lfloor s/4\rfloor$. Look at **all** candidates for this test before selecting a real record. Enumerate only triples with $\alpha_t\le1$, as time zero is among the competitors. For $t\le100L$ the multiplier is determined by $(t,k_t)$, and at a record $0\le E_t\le t/2$ since each additive contribution has subsequent multiplier at most one. Thus $T^tx$ is one of
$$
 \lfloor\alpha_t x\rfloor+j,\qquad |j|\le 1+5t.
$$
For fixed $(t,k_t,j)$ every candidate value has at most $1+1/\alpha_t$ preimages. The candidates occupy an interval of length $O(2^s)$, and $2^n$ fits. A bad fraction $\delta$ of words therefore costs $O(\delta)$ among original starts for that triple, even if the actual record event is strongly biased. Summing a polynomial number of bounds gives any prescribed inverse power of $L$ by increasing the exponents in §4. The argument only needs bad events depending on the word, tested for **all** possible entering odd residues. There is no resampling conditional on a realized history.

Go to the minimum of the multiplier over the block, taking the last minimum in a tie. By (7) the change at the end is $-\mu n+O(\sqrt{n\ln L})$ and this minimum occurs after $n/2$, since $s\gg(\ln L)^3$. The next $s$ is at most $(1-\mu/10)s$ for large $L$ and at least $3s/4$. The average loss per elapsed step is at least $\mu/2$ for large $L$, so the time cap is ample. The lengths have $\sum\sqrt n=O(\sqrt L)$ and there are $O(\ln L)$ blocks before $s<h_0/2$. At that record the true value is below $H_0$. Truncate at the first crossing of $H_0$ or the actual floor, whichever comes first. All prefix estimates still apply. Up to the former crossing, including its endpoint, the log correction is $O(L/H_0)$. Equation (7) yields $\log T^t x=L_x-\mu t+O(\sqrt{L\ln L})$ there. Therefore the truncated time is $(1+o(1))L/\mu$ for subpower floors, with $(1/2+o(1))$ of its positions odd.

**Aligning clocks.** Deleting raw insertions preserves first passage from above, since an inserted value exceeds the preceding odd state. The odd list of the shortcut prefix before a crossing consists exactly of the odd observations before the odd clock crosses. A crossing within halvings commits the next odd to be at or below that floor. At a fixed target use a common odd cycle vertex and allow at most a period to change targets. The initial and last unfinished runs of zeros up to the high cut have length $O((\ln L)^2)$ outside inverse-power exceptions, by including the longest-run test on each block and summing the boundary losses. The empirical mean of the gaps follows from the two clock lengths and these boundary bounds, with the last incomplete gap contributing also at most $O(h_0)$ after crossing $H_0$. For an earlier moving crossing, extend the high-block tests to $H_0$ to control the rest of that gap. If it runs through $H_0$, only $O(h_0)$ more halvings remain. The frequency at each fixed $e$ follows by testing the future pattern $10^{e-1}1$ of probability $2^{-e-1}$, or the corresponding binary residue. Pointwise convergence to a probability vector gives convergence in total variation by truncation.

**Terminal assertion.** With probability tending to one the first crossing of $H_0$ is followed within $O(h_0)$ further shortcuts by a hit of any common $B_0\to\infty$ below $H_0$, however slow. On a fixed basin replace $B_0$ by a large constant, then allow the maximum remaining time from basin points below that constant. This maximum is finite and independent of $L$. For every error tolerance choose the constant first, then let $L$ grow. This proves a negligible tail even for the rates in (1). For a varying $f$ use its infimum over the input octave, capped at $H_0$. The proof of the assertion follows in §§6–7. Rates for the high part hold on events whose complements have arbitrarily small polynomial probability. The last assertion only requires $o(1)$.

**[R] A rejected coupling.** CRT allows an extra fixed congruence when counting initial words. For a fixed word an endpoint in that congruence is forced by its slope and offset. Forgetting a trit does not decouple that endpoint from the coprime component or from the path's phase. A full random word of length greater than $(1+\epsilon)L$ is impossible in total variation by counting possible starts. The power estimate (6) gives a sufficient $O(\log^2 q)$ mixing time to small fixed variation error, not the proposed $O(\log q)$ inference from irreducibility. The proof above uses cancellation with the clock twist, and pays for candidate selection explicitly.


## 6. [P] A marked ternary comparison

We give details because a terminal event can involve the entire future. Throughout, the proof uses ordinary exponential bounds for fair bits and for sums of geometric gaps. For the latter, $\mathbb E z^G=z/(2-z)$ for $0<z<2$, so exponential Markov bounds at any fixed linear deviation follow by taking $z$ near 1 on the appropriate side. All measures in this section use ordinary counting. Write $\chi_r(z)=\mathbf e((z\bmod3^r)/3^r)$, with the representative in $[0,3^r)$. For $p$ independent gaps and $p\le r\le1.015p$ let
$$
 H_{r,p,w}(z)=3^r\Pr(Y_p=z\bmod3^r,\ A_p=w).
$$
Let $P_j$ average over the lifts of each residue modulo $3^j$. With norms relative to uniform counting we claim, for any $D_0>0$,
$$
 \sum_w\|H_{r,p,w}-P_jH_{r,p,w}\|_1\ll_{D_0} j^{-D_0}
 \quad(1\le j\le p).                                                  \tag{10}
$$
This estimates the joint law, without dividing by small clock probabilities.

**Primitive frequencies.** At conductor $3^r$, even with just $p'\ge .90r$ gaps, the absolute Fourier coefficients at unit frequencies, summed over total clocks, are $\ll_{D_0}r^{-D_0}$. To prove this condition on successive disjoint pair sums and any last singleton. Within each pair the splits are independent uniform compositions. At pair $i$ (zero-based) put $R_i=r-2i$ and let $t_i$ be the balanced representative of $t2^{-A_{2i}}$ modulo $3^{R_i}$ for a fixed unit $t$. When the pair sum is 3 the two first-term phases differ by $t_i/4$ in this ring. The second term of a pair and all later entering frequencies are fixed by the sums. Whenever $|t_i|\ge 3^{R_i}/100$ such a pair contributes a factor at most $\cos(\pi/400)<1$. All other factors cost at most one. It suffices to bound the expected product in the first $N=\lfloor .42r\rfloor$ pairs. Taking absolute values after conditioning on the finer data dominates the sum at marked clocks by the triangle inequality.

Generate gaps by fair flips ending in heads. At a fresh pair start write $t_i=2^s u$ with $u$ odd, $s<\lambda R_i$. A trial reads $s+W$ flips and continues to the next even-numbered head strictly beyond these flips. For large $s$ use $W=\lfloor(\log s)/5\rfloor$. In the first $s$ flips the number $B_s$ of heads exceeds $.55s$ with exponentially small probability. In the next $W$ flips skip five, then take disjoint groups of five. Each $11011$ has an even-numbered head at its first or second position followed by a pair of gaps summing to 3. Which position depends only on the window and $B_s\bmod2$. If this head is at window index $j$ and $2l$ heads have been read since the trial began, then the new balanced frequency $t'$ satisfies
$$
 2^j t'=u+z3^{R_i-2l},\qquad z\equiv-u\,9^l3^{-R_i}\pmod{2^j}.
$$
On $B_s\le .55s$ the normalized phase differs from $z/2^j$ modulo one by at most $2^{-s-j}3^{.55s+W}$, exponentially small. These pairs fit the conductor since $.55\lambda<.9$.

The law of $B_s\bmod2^{W+1}$ differs from uniform by $O(2^{W+1}\exp(-c s/4^{W+1}))$, by the binomial Fourier multipliers. Use this replacement for the indicators built from $z$ alone, charging the exceptional head count separately. Conditional on parity, $9^{\lfloor B_s/2\rfloor}$ in the uniform model is uniform on $1\bmod8$ modulo $2^W$ by $v_2(9^{2^a}-1)=3+a$. Read its bits in increasing order. At each chosen $j$ the fresh bit at $j-1$ shifts $z/2^j$ by half a turn since the other multiplier is odd. With conditional probability at least half the distance is at least $1/4$. Each chosen position thus gives a fixed expected saving. Averaging over the binomial number of patterns bounds the expected trial product by $O(e^{-c'W})+O(e^{-c' s^{1/2}})\ll s^{-\delta}$ for some $\delta>0$.

For bounded $s$ take $W\ge 3(s+2)$. With probability $4^{-(s+2)}$ the first $s+2$ pair sums are all 3. A small frequency divisible by 8 then divides literally by 8 as the modulus decreases by a factor 9. A small frequency not divisible by 8 produces relative size at least $(1-9/100)/8>1/100$. This forces a paying pair. For all trial starts before $N$, $R_i\ge.16r$. There is consequently a common bound $\rho_0<1$ for short trials $s<\sqrt r$, and a bound $r^{-\delta'}$ for long ones. For a trial overshooting $N$, define factors beyond the available conductor as one. All selected marks used in the bounds fit except on the already charged exceptional event.

If $C\ln r$ short or $C$ long trials complete by $N$, the expected product restricted to that event is $\ll r^{-D_0}$ for large $C=C(D_0)$. Indeed divide each trial product by its predictable bound, obtaining a nonnegative supermartingale. Stop at the first count threshold or when the trial reaches or passes $N$. On the stated event every factor used at the threshold lies inside the horizon.

Otherwise, outside probability smaller than any inverse power, the first $2N$ heads use between $1.63r$ and $3r$ flips and the first $10r$ gaps are $O(\log^2 r)$, by exponential tails. Include the possibly incomplete last trial. Short trials use $o(r)$ flips in total, as do the windows and overshoots. The bounded list of long trial starts $i_1,\ldots,i_b$ therefore has $\sum s_\nu>1.61r$. Put $a_\nu=A_{2i_\nu}$, $R_\nu=r-2i_\nu$, $Z_\nu=2^{a_\nu}t_{i_\nu}$. Then $Z_\nu\equiv t\bmod3^{R_\nu}$, $|Z_\nu|\le2^{a_\nu}3^{R_\nu}$, and $v_2(Z_\nu)=a_\nu+s_\nu$. Use the coordinate forms at infinity and 2, and $Z_1,Z_2-Z_1,\ldots,Z_b-Z_{b-1}$ at 3. The product of all local absolute values is at most
$$
 3^{R_1}2^{-\sum s_\nu}\le 2^{-(1.61-\lambda)r},
 \qquad \max|Z_\nu|\le2^{5r}.
$$
For $b=1$ this is impossible directly. For each fixed $b\ge2$ the [rational $S$-adic Subspace Theorem, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2) puts the integer vectors in finitely many proper rational subspaces. The forms are fixed and independent at each place. Successive binary valuations increase by at least the preceding long window length, tending to infinity. No fixed nonzero rational linear relation can survive the unique term of least valuation. This contradiction proves the primitive frequency estimate. This use of the Subspace Theorem makes the onset ineffective.

**From Fourier coefficients to (10).** First subtract $P_{r-1}$. Use a head of length $a=\lfloor .85r\rfloor$, keeping clocks $v\in[1.9a,3a]$ and $Y_a\le r^J$. Omitted mass is $O(e^{-ca}+r^{1-J})$ since $\mathbb EY_a=a/3$. At fixed $v$, $2^vY_a$ are distinct integers. Subtract $3^{a-1}$ and take the binary valuation to read the last gap, then divide and repeat, with the clock fixing the first gap. Hence the head density has supremum at most $r^J+3^r2^{-v}\le r^J+1$ eventually. Its normalized $L^2$ norm is at most the square root of this bound. At fixed clocks the convolution tail is $3^a2^{-v}Y_{p-a}$, with primitive conductor exponent $r-a$ and $(p-a)/(r-a)>.90$ eventually. Only primitive frequencies survive the subtraction. Parseval, $\|f\|_1\le\|f\|_2$ and the primitive estimate give any inverse power after paying for $O(p^2)$ clock pairs up to total $3p$, the remainder being exponentially small. Choose $J$ first. Telescope adjacent lifts. At precision $r'<p$ only the first $r'$ gaps affect the residue, and convolving the remaining clock cannot increase the summed norm. Summing with an increased exponent gives (10). The same bound for $j\le r<p$ follows by keeping just the first $r$ gaps and convolving the remaining clock, as needed in (12).

**Counting lemma.** Start uniformly on an interval $I$ of width $V$ restricted to one cell modulo $3^b$, $b\le l/200$. Provided $2^l3^b/V$ is small, the law of $(k_l,T^l x)$ differs from that on the unrestricted interval by
$$
 O_A(l^{-A}+2^l3^b/V)                                                \tag{11}
$$
in total variation. A word of weight $p$ selects a single binary cell, and its exact image fills a progression of step $3^{p+b}$ in $3^p2^{-l}I+dE_l$, with residue $dE_l+3^p2^{-l}a$ for entering residue $a$. Removing the real translation costs $O_d(1)$ points per word by (5), as does replacing progression lengths by their means. CRT accounts for the stated total rounding error. Under fair words discard $p<l/3$ exponentially. Reversing from the end up to the $p$-th one gives $E_l=Y_p$ and weight $2^{w-l}1_{w\le l}$ on the geometric word of clock $w$, since the remaining leading bits must be zero. Now $p+b\le1.015p$. Apply (10) with $j=p$, summing over counts with one spare power. The uniform lift is unchanged by $3^p2^{-l}a$. Selecting an integer of the progression in the untranslated interval is a common probability kernel. Averaging over entering classes proves (11). The same comparison holds when $d=-1,5$ since both are ternary units.

## 7. [P] The low part and positive basin mass

**Reset at deterministic times.** Write $I_t=[2^t,2^{t+1})$. When passing from uniform octaves to all inputs through $X$, sum over the successive octaves ending at $\lfloor X\rfloor+1$. The part below $\sqrt X$ is negligible, and the remaining log scales are comparable. From a uniform start on $I_t$, revealing one bit gives the interval $I_{t-1+\lambda\epsilon}$ up to a bounded shift, restricted for bit one to the class $d/2\bmod3$. The bit has weights $1/2+O(2^{-t})$. If at least $l$ more steps are ignored before inspecting the endpoint and cumulative count, (11) allows a fresh unrestricted interval at that new scale at cost $O_A(l^{-A}+2^{l-t})$. It also preserves every test of the subsequent future. For $i$ deterministic steps, iterate to $i-l$ and leave the last $l$ steps real. The prefix bits in this comparison are fair, and its scale is $s_j=t-j+\lambda k_j$. Up to $i\le(1-\eta)t/\mu$ with fixed $\eta>0$, take $l=\lfloor\eta t/10\rfloor$, leaving the whole word real if shorter. The event that any scale falls below $\eta t/2$ costs exponentially little by the fair maximum bound. The comparison error is smaller than any inverse power of $t$ by summation. This is a marginal comparison for each deterministic time, not a joint coupling of all individual bits.

**A deadline at ordinary scale.** From an octave of bit size $t$, a floor $B_0$ is hit in $\lceil100(t+1)\rceil$ steps outside a probability tending uniformly to zero as $B_0\to\infty$. For $t\le\log B_0-1$ there is nothing to show. If $\log B_0\ge .95t$, take $j=\lfloor t/2\rfloor$ real steps. Then $\alpha_j2^{t+1}\le2^{.93t}$ outside an exponentially small exception by the fair binomial bound, and $E_j\le (3/2)^j$ deterministically. This gives a hit.

For $\log B_0<.95t$ use $i=\lfloor t/10\rfloor$ fresh steps via resets with $l=\lfloor t/1000\rfloor$. Upper-bound failure by absence of a hit in just the suffix starting at $i+l$. This event is visible at every replacement. All scales through $i$ are at least $.9t$. The new $s_i$ lies in $[.97t,.99t]$ except exponentially rarely. On this central range $s_i-l>\log B_0+2$, so the first $l$ real steps from the fresh interval cannot already hit the floor. Also the full deadline at $s_i$ fits after time $i$, since $100(t-s_i)\ge t$. Thus failure is bounded by the supremum of the ordinary failure fractions over these smaller scales plus $O_A(t^{-A})$ by (11). Errors sum backwards over geometrically decreasing scales to $O_A((\log B_0)^{-A})$ for large $B_0$. This uses no assumption on the orbit after a hit.

For the terminal assertion in §5 take as bad event failure to reach $H_0$, or failure to reach $B_0\le H_0$ within $300(h_0+1)$ steps **from first reaching** $H_0$. Above $2h_0$ use the same tenth-window reset. Both the original path up to $i+l$ and the fresh interval's first $l$ steps necessarily stay above $H_0$ on the central scales, by halving. The bad event thus depends on the common suffix. Iterate to $t\le 2h_0$, where the deadline just proved suffices. This proves the assertion. The argument works for any externally specified $h_0\to\infty$ with $2h_0$ below the initial bit scale.

**Natural densities of basins.** Let $p(t)$ be an octave probability of a label invariant above a fixed height, such as membership in a specified basin. A one-bit reset gives
$$
 p(t)=\mathbb E p(t-1+\lambda\epsilon)+O_A(t^{-A}),
$$
with $\epsilon$ fair. Extend $p$ boundedly below its range. Iterating $\lfloor t/4\rfloor$ times and using the binomial's unimodality and $O(t^{-1/2})$ largest atom gives $p(t+\lambda)-p(t)=o(1)$ (compare the same number of steps). The equation gives the same for shift 1. Counting endpoints gives $|p(t+z)-p(t)|\ll |z|+2^{-t}$ for $|z|\le1$. Irrationality and finite nets give uniform convergence of differences on bounded shift ranges. The oriented integral $\mathbb E\int_{t-1+\lambda\epsilon}^t p(v)\,dv$ has a limit because its derivative is the summable error almost everywhere. It equals $\mu p(t)+o(1)$. Thus $p(t)$ converges, and summing octaves gives the natural density.

**Positive mass requires a pointwise argument.** We supply it since merely having a density would not justify conditioning. Put $n=101h^2$, $p=101h$, $0\le K\le202h$ for large integral $h$. There are nonnegative functions $g_w$ on residues modulo $3^p$, supported on units and $1.8n\le w\le3n$, with
$$
 \sum_w\langle g_w\rangle\ge1-O(n^{-3}),\qquad
 g_w(z)\le3^{n+K}2^{-w}\#\{\mathbf G:A_n=w,\ Y_n\le n^{10},
                       \ Y_n\equiv z\bmod3^{n+K}\}                      \tag{12}
$$
for **every** lift, with the left argument reduced modulo $3^p$. Brackets mean uniform average.

For a prefix of length $l$, clock $v$ and multiplier $Q=3^l2^{-v}$, transport a density $f$ on $3^q$ to $3^{l+q}$ by assigning $Q f(y)$ at $Y_l+Qy$, zero elsewhere. This map on cells is injective. Transport commutes with lifting and composes by concatenation. Mean mass is multiplied by $2^{-v}$. Summing over prefixes with $Y_l\le F$, $Q\le\Omega$, the sup norm of the transport of $f_v$ is at most
$$
 (F+3^q\Omega)\sum_v\langle|f_v|\rangle .                              \tag{13}
$$
Indeed for fixed output, $v,y$, the distinct integers $2^vY_l$ lie in one cell modulo $3^{l+q}$ in an interval of length $2^vF$. Multiply the counting bound by $Q$ and sum.

Keep a first prefix of length $100h$, $Y_l\le h^{10}$ and clock in $[1.8l,3l]$. Append $h$-blocks with the same central clock restriction on each block until $l=100h^2$. Then $Q\le2^{-l/5}$ and $Y_l\le h^{10}+1$, since an appended $h$-block has offset at most $2^h$. At each stage transport the remaining $n-l$ gaps at precision $h$, marking the remaining clock $w-v$. The initial family on $3^{101h}$ has total mean $1-O(h^{-9})$ including the central total clock restriction. Refine the remaining law from $h$ to $2h$ trits, then delete bad next blocks. By (10) and exponential tails the summed absolute mean error is $O_A(h^{-A})$. By (13) this costs at most $(h^{10}+2)O_A(h^{-A})$ in sup norm for each total clock, as different prefix clocks give different residual clocks. Concatenation gives exactly the next family. Finally refine the remaining $h^2$ gaps to $h^2+K$ trits by (10), valid for large $h$, with $3^{h^2+K}2^{-20h^2}<1$. This final tail contributes at most $2^{-20h^2}2^{h^2}$ to the real offset. Subtract the accumulated uniform error from the initial family and take positive parts. The $O(h)$ refinements and $O(h^2)$ clocks still cost $O(h^{-6})$ in mean. This proves (12).

For a prescribed odd cycle vertex $y$ prime to 3, an inverse block from parent $v$ to child $x$ obeys $v=Qx+dY_n$. Requesting $x=a\bmod3^K$ selects $Y_n=d^{-1}(v-Qa)\bmod3^{n+K}$. Thus (12) gives weight at least $3^{-K}g_w(d^{-1}v)$ in each cell, weighting each word by $Q$. Thin fractionally to equality. Inverse integrality follows successively modulo powers of three and every predecessor is odd. We ensure positivity next.

Use lengths $n_j=4^j n_0$ with $n_0=101h_0'^2$ sufficiently large. Repeat each length between $H=100$ and $5H$ times in increasing order, asking for the coarse precision of the next block and finally zero. It never exceeds $202h$ for the current $h$. Every sufficiently large multiple of $n_0$ is obtained. Indeed the digit sums with weights $1,4,\ldots,4^j$ fill the integer interval $[H(4^{j+1}-1)/3,5H(4^{j+1}-1)/3]$ by overlapping consecutive translates, and successive intervals overlap. The sum of mean deficits over such a schedule is below $1/4$ for large $n_0$.

Start first with a single predecessor $M=(2^e y-d)/3$ in a cell maximizing $\sum_w g_w(d^{-1}M)$ at the first scale, hence giving at least $1/2$. The first scale and next precision are fixed. Arbitrarily large such $M$ exist since 2 generates the units modulo powers of 3 by $v_3(4^k-1)=1+v_3(k)$ (binomial expansion). All partial offsets in an inverse expansion relative to $M$ have absolute value bounded by
$$
 25H\left(n_0^{10}+\sum_{j>0}n_j^{10}2^{-Hn_j/20}\right).
$$
This uses positivity of the unsigned offset terms, and contraction over the preceding scale. Partial multipliers are at most $2^{n_0}$ initially and $2^{n_j-Hn_j/20}$ later. Choose $M$ large enough to keep every partial predecessor above $y$. Equal child weights in each coarse cell now multiply the subsequent mean masses, leaving total weight at least $1/4$ at each selected total depth $n$. At that depth $x\le2M2^{3n}$ and $1/x\ge Q_{\rm total}/(2M)$. Within and between depths first hits of $y$ give disjoint starts by determinism. Their reciprocal mass through $X$ is $\gg\ln X$. Zero natural basin density would give $o(\ln X)$ by partial summation. Every cycle has an odd vertex prime to 3. This completes the conditioning argument.


## 8. [P] Uniformity in the modulus

**Total variation upper bound.** In the fair stationary experiment take the $q$ coordinate uniform independently of the entire two-sided bit string and propagate by permutations, using inverses backwards. This is stationary. For $m\le L^A$ a gap of $O_A((1+\ln L)^2)$ steps suffices to couple a subsequent run to a stationary run, with error at most $L^{-D_0}$ for any prescribed $D_0$ after increasing the constant. Leave $a+1$ bits for the preceding observation, mix $q$ by (6) with the trivial Fourier inversion loss $q$, and use a fresh suffix containing $c$ ones to overwrite the ternary state. A coupling of the two finite distributions with agreement probability one minus their variation distance is obtained by matching common mass. After agreement use the same bits. This argument is uniform in the earlier data. For the $5q_0$ control the same estimate on a fixed component follows by the untwisted character decomposition in §4.

For a stationary segment of $n$ positions, use the unnormalized counting vector $V$ on residues, possibly marking by the current odd bit. We claim
$$
 \mathbb E\|V-\mathbb EV\|_2^2\ll n.                                  \tag{14}
$$
Here the norm is the sum-of-squares norm on cells. At lag $l$ the trace of the covariance is bounded above by the probability of a residue coincidence. Past $C(1+\ln m)^2$ use instead the coupling error, summable over lags by (6), the exponential tail for fewer than $c$ ones and the binary lookahead. More explicitly the bound beyond that cutoff is $O(m e^{-c_1 l/(1+\ln m)}+e^{-c_2 l})$ with absolute positive constants, and $C$ can absorb the factor $m$. For bounded $m$ the finitely many smaller lags cost $O(1)$. For large $m$ drop a single factor 5 first in the divisible $+5$ control and, for shorter lags, take a factor of size $Q\ge(m/5)^{1/3}$ among $2^a,3^c,q$. For the binary factor, equality imposes $a$ independent bit equalities even with overlap, since the two words of length $a$ at separation $l$ must agree and there are $2^l$ possible combined words. For either odd factor, condition on the past up to the last $j=\min(l,\lfloor\log Q/4\rfloor)$ steps. At fixed count, the distinct offsets $F_j<6^j<Q$ show that at most one suffix gives the prescribed return, so the probability is at most $(j+1)2^{-j}$. Here the earlier odd-modulus residue is known and no future binary bits are exposed. These bounds sum to $O(1)$ up to the cutoff, also for bounded $m$. Summing the covariance proves (14).

Consequently $\mathbb E\|V-\mathbb EV\|_1\ll\sqrt{mn}$. To promote this estimate to a simultaneous one, cut a fair block of length $n$ into runs of length $\lceil\sqrt n\rceil$ separated by discarded gaps of length $g'=C(1+\ln L)^2$, including an initial gap. Couple retained runs to independent stationary runs successively by the previous argument. For their **sum** (14) still holds by independence. Changing one retained run changes the $\ell^1$ deviation by at most twice its length. Revealing runs successively and applying the bounded differences argument gives, except with probability $O(L^{-D_0})$,
$$
 \|V-n\nu\|_1\ll\sqrt{mn}+n^{3/4}\sqrt{\ln L}+(\sqrt n+1)g'.           \tag{15}
$$
Here $\nu$ is the appropriate stationary subprobability. Short or incomplete runs may simply be discarded. Take unions over all prefixes, moduli, marks and entering odd residues, with costs polynomial in $L$. Apply §5, summing (15) over the geometrically shrinking lengths and using the negligible terminal part. Renormalize by the observed count. The raw insertion is a pushforward, which cannot enlarge $\ell^1$ error. This gives $O_{\Pr}(\sqrt{m/L}+o(1))$ uniformly and proves the upper claim.

**Necessity for uniform TV.** Suppose $M\ge c L$ on a subsequence. Take a $q\asymp L$ below $M$, prime to 6, for instance a suitable integer $1\bmod6$. Use the first $\lfloor L/4\rfloor$ shortcut bits and retain only marked odd positions. The initial word is fair up to exponentially small boundary error. We take a union bound over all $q$ possible entering residues. Couple separated runs of length $b=\lceil\sqrt L\rceil$ to independent stationary runs as above. At a given residue the expected marked hits in one run are $b/(2q)$. Given a hit, the sum of subsequent return probabilities is $O(1+b/q)$ by the same suffix bound through the mixing cutoff and by mixing thereafter. Conditioning on the mark fixes one extra bit, which costs at most a factor two. Thus the second moment is $O(b/q)$ and the probability of at least one hit is $\gg b/q$ by Cauchy–Schwarz. Partition the runs into $K$ equal-size groups up to rounding, with $K$ a large fixed integer. Each residue has probability bounded below by a positive constant depending on $K,c$ of being hit in all groups, by multiplying the group bounds $1-(1-c' b/q)^{\#\text{runs in group}}$. The expected number of such residues is $\gg_{K,c}q$. Changing a run alters at most $2b$ indicators, so bounded differences preserves half that many except with probability $\exp(-\Omega_{K,c}(\sqrt L))$. Every full clock contains these marked observations with probability tending to one, since the early states exceed the floor. Choose $K>2\max_J N_J/q$ on the high-probability deterministic length bounds. The excess over the uniform target on these cells gives TV bounded away from zero. The same proof works on fixed positive-density basins. This proves sharpness for the uniform range, without asserting a universal TV limit profile.

**All moduli in maximum cell error.** It remains to handle very large $q$. For large $2^a$ or $3^c$ first project to any fixed smaller power. The stationary binary atoms go to zero, and so do the ternary ones by the last-$j$ injectivity bound used in (14), now with any specified target. For $q$ take a fixed large $k$. Suppose the same residue $r$ at shortcut positions has two visits separated by $l\le k$. A return word satisfies
$$
 (2^l-3^{k_l})r\equiv d F_l\pmod q .
$$
For $q$ larger than a constant depending only on $k,d$, any two such return words for that residue yield the **same rational**
$dF_l/(2^l-3^{k_l})$: cross-multiply, and the absolute difference of cross products is smaller than $q$. No denominator was inverted modulo $q$. Each denominator is odd, so this rational has a unique binary itinerary and each such word is its initial segment returning exactly to itself by (5). Concatenations of short returns therefore follow this same itinerary. Partition visits into chains separated by gaps $>k$. At most $k$ positions in each chain could lack $k$ further steps of short returns, which by itself would be too expensive. Instead take $j=\lfloor\sqrt k\rfloor$. At most $j$ visits per chain lack $j$ such steps. All others share a single length-$j$ parity word. By the fixed binary law their proportion is at most $2^{-j}+o_{\Pr}(1)$, uniformly over the finite list of words. The remaining fraction is at most $j/k+o_{\Pr}(1)$. Send $k$ to infinity after taking the large-input limit. The odd clock is a subsequence of positive limiting proportion, and raw additions are images of odds under a permutation modulo $q$. Projections and finite-modulus convergence now prove (3). Absolute convergence over all cells does not imply small **relative** error in a cell of mass $1/q$.

## 9. [P] Prime support

Here is a proof of (4) for integers. It distinguishes the typical scale from any worst-case lower bound for a hypothetical infinite nonrepeating orbit.

**Uniform upper controls.** On the high portion of §5, with arbitrarily small inverse-power exceptions, all $E_t\le L^C$ for an appropriate fixed $C$. Indeed for any subword of a tested block, the multiplier has half moment $\rho^{\text{length}}$ with $\rho=(\sqrt{1/2}+\sqrt{3/2})/2<1$. Test all subwords and apply Markov and a union bound. At block starts the accumulated error is at most $t/2$, so (5) gives the assertion at every cut. Also $\alpha_t\ll L^C$ and $2^L\alpha_t\gg H_0$ before the cut. Every actual value here has $\omega(y)=O(\ln L)$ with arbitrarily high polynomial probability. To see this enumerate $t,k_t$ and all integer shifts of size $\le 1+5L^C$ as in §5. At a fixed scale $Z=2^L\alpha_t$ each candidate has mass $O((1+\alpha_t)/Z)$ per integer in $[1,3Z]$. The mean of $2^{\omega(y)}$ on that interval is $O(1+\ln Z)$ by counting squarefree divisors. Markov with a sufficiently large constant in $O(\ln L)$ pays every polynomial loss. The last $O(h_0)$ steps after first crossing $H_0$ contribute at most $O(h_0^2)$ prime occurrences since each increases the bit length by at most a constant. On basins the same holds with probability tending to one by §7.

**Typical marginal.** Fix $\eta>0$ small and $i\le (1-\eta)L/\mu$. The deterministic-time comparison in §7 leaves at most $l=\lfloor\eta L/10\rfloor$ actual steps from a uniform interval of bit scale at least $\eta L/2$. For any two distinct primes in $[5,2^{\delta L}]$ with $2\delta<\eta/5$, the final value conditional on a word of these steps is uniform modulo their product up to exponentially small error by the odd slope on the unread quotient and complete periods. Single primes obey the same bound. Take $\delta$ smaller if necessary so summation over pairs is harmless. By the reciprocal-prime estimate of Mertens the mean number of these factors is $\ln L+O_\delta(1)$ and the variance is $O(\ln L)$ in the comparison. The same holds to leading order if the lower bound is raised to $L^A$ for fixed large $A$, since the removed mean is $O(\ln\ln L)$. The actual total variation error transfers the **probability** of deviation. Larger factors number $O_\delta(1)$ because $\log T^ix=O(L)$. Averaging these probabilities shows that all but $o_{\Pr}(L)$ indices have the claimed counts to within $o(\ln L)$, by taking a slowly decreasing tolerance. This argument does not require independence across times. It applies in particular to the subset of odd positions.

**Avoiding duplicates.** With probability tending to one, no prime $L^A<p\le2^{\delta L}$ repeats at two of these early odd positions, for $A$ large enough and $\delta$ sufficiently small in terms of $\eta$. Work first on the high-probability event of the preceding upper controls and the deviation bound for $k_i$. Then $2^L\alpha_i\ge2^{\eta L/2}$ on this range. For $i<j$ separated by at most $\eta L/10$, enumerate the earlier candidate $y=\lfloor\alpha_i x\rfloor+e$ as before. In its interval the next $j-i$ bits can be counted in complete periods with relative upper loss $O(1+\alpha_i)$ including the truncated ends. For any word starting odd, a shared prime divides the nonzero lag offset $d F_{j-i}$. There are $O(L)$ possible primes for this word. Its starting cell modulo $2^{j-i}$ meets each prime divisibility condition with fraction $\ll1/p$ among its lifts since $2^{j-i}p\ll 2^L\alpha_i$. Summing over words costs $O((1+\alpha_i)L^{1-A})$ per candidate.

For a larger lag enumerate both candidates, with multipliers $\alpha,\alpha'$ and shifts $e,e'$. The uniform count bound (7) gives $\alpha'/\alpha\le 2^{-\mu\eta L/20}$ eventually. Take $\delta<\mu\eta/40$. For fixed $p$ the later divisibility condition restricts the real variable $x$ to at most $O(2^L\alpha'/p)$ intervals of length $1/\alpha'$. In each interval the earlier divisibility condition has at most $O(\alpha/(\alpha'p))$ unit cells in the earlier scaled variable, each containing at most $1+1/\alpha$ integers in $x$. This gives fraction $O((1+\alpha)/p^2)$. Sum over $p>L^A$. All losses from candidates and time pairs are polynomial with exponents fixed before $A$ is chosen. This proves the nonrepetition claim.

The early odd count is $(1-\eta)L/(2\mu)+o_{\Pr}(L)$, and all those indices precede stopping with high probability. Their large prime incidences give the lower bound. For the upper bound sum the typical counts, using the uniform upper control on exceptional positions and on the omitted $O(\eta L)+o_{\Pr}(L)$ positions. That control has a constant independent of $\eta$. Let $\eta\downarrow0$. This proves (4), also within basins by positivity. In terms of the odd sample length $N$ the typical scale is $N\ln N$, compared with the project's worst-case lower bound of order $(\ln N)^{3/2}\sqrt{\ln\ln N}$ for a different, infinite-orbit question. No conclusion for an exceptional divergent orbit follows.


## 10. [P] Sparse inputs

**A counted meeting bound for $d=1$.** On uniform binary input take two arms $x,3^m x+b$, crediting the second with $m$ initial odd steps, $m=0,1$. Equality with equal counts persists, depends only on exposed bits, and occurs by time $s$ except with probability
$$
 \ll(1+|b|^{1/10})/\sqrt{s+1}.                                      \tag{16}
$$
Here are details. Reorient after every step to put the larger count second and make $b\ge0$ at equal counts. The coefficient of the unread input in the lower arm is odd, so its next bit is fair. Substitution gives the equiprobable updates, folding signs at level zero,
$$
\begin{array}{c|cc}
 b\text{ even}&(m,b/2)&(m,(3b+1-3^m)/2)\\
 b\text{ odd},\ m>0 &(m+1,(3b+1)/2)&(m-1,(b-3^{m-1})/2)\\
 b\text{ odd},\ m=0 &(1,(3b+1)/2)&(1,(1-3b)/2).
\end{array}
$$
For $Z=|b|/3^m$ we have $Z'\le L'Z+1$ with $L'=1/2,3/2$ according to the lower bit, or $1/2$ at the last row. Thus $\mathbb E((L')^a\mid\text{past})\le \rho_a=((1/2)^a+(3/2)^a)/2<1$ for $0<a<1$.

At positive level $m$, $j$ consecutive matches require $b+(3^m-1)x=0\bmod2^j$. The expected wait through the next mismatch is $\le2+v_2(3^m-1)\ll1+v_2(m)$. At mismatches the level is a fair nearest-neighbor walk. From 1 killed at 0 the mass at $h>0$ after $i$ jumps is $\ll h(i+1)^{-3/2}\exp(-c h^2/(i+1))$ by reflecting at 0, subtracting the binomial atoms from $1,-1$ and taking their ratio. The usual binomial Gaussian upper bound follows from the central atom bound and successive ratios. Since $\sum_{h\le u}(1+v_2(h))\le2u$, summing weighted by the expected wait gives $O((i+1)^{-1/2})$. Up to $n$ jumps this is $O(\sqrt n)$, bounding the mean duration truncated at $n$ of an excursion, uniformly in the intercept.

An epoch from zero is one step plus any resulting excursion. For its duration $D$, iterate $Z_D\le Z_0\prod_{i<D}L'_i+R_D$, starting $R=0$ with update $L'R+1$. The product to power $1/10$ has expectation $\le\rho_{1/10}$ by stopping the nonnegative supermartingale after its first step and using Fatou. At deterministic times $\mathbb ER_i^{1/2}=O(1)$ by subadditivity. On $2^j\le D<2^{j+1}$, Hölder bounds the contribution to $\mathbb ER_D^{1/10}$ by $O(2^{j/5}2^{-2j/5})$, using $\Pr(D\ge n)\ll n^{-1/2}$ and summing the half moments up to $2^{j+1}$. Therefore $Z^{1/10}$ at zero has expected drift at most $-1$ outside a finite set. Summing this stopped drift bounds expected epochs to that set by the starting potential. At zero halve even intercepts. For odd $b>1$ choose $(1,(1-3b)/2)$, halve while even and take the down step, obtaining magnitude at most $(3b+1)/4<b$. From 1 use $(1,2),(1,1),(0,0)$. Thus the finite set has a common positive probability of absorption within bounded epochs. The unconditional expected potential after a failed trial weighted by its failure probability is bounded by the preceding drift recursion. Repeating gives $O(1+Z_0^{1/10})$ expected epochs, including a possible initial excursion by the same argument. Sum conditional truncated means and divide by $s$ to get (16).

**Primes.** For $X=2^L$, $s=\lfloor\epsilon L\rfloor$ with any fixed $0<\epsilon<1/3$, write $R=2^s$, $x=Ru+r$ with $Q=X/R\le u<2Q$, $0\le r<R$ (use integral $L$). Partition residues by $(k_s(r),T^s r)$ into classes $A$. At fixed $u,A$ the entire future is common. For $r$ uniform and $r'$ uniform in its class, shifting just $r$ by $1\le h\le s$ changes the pair law in variation by at most $h/R+O((1+h^{1/10})/\sqrt s)=O(s^{-2/5})$, by (16) and equality of the conditional uniform laws on an unchanged class. Repetitions have exponentially small probability, equal to the number of classes divided by $R$. Indeed the classes with $k_s\le .55s$ number $O(s3^{.55s})$ by (5), and the remaining residues are exponentially rare by the binomial tail.

For $\Delta=|r-r'|>0$ the expectation, with the indicator of distinctness included, of $\prod_{p\mid\Delta}(1+4/p)$ is bounded. Primes above $s^2$ cost at most $\exp(4s/s^2)$. The truncated product, defined also at zero, is $O((1+\ln s)^4)$ by Mertens. Average over the shifts just used, paying the variation loss times this supremum. For any fixed difference, expanding the truncated product and counting a congruence in $h$ costs at most $\prod_p(1+4/p^2)+s^{-1}\prod_{p\le s^2}(1+4/p)$.

For a distinct pair, the fraction of $u$ making both forms prime is
$$
 \ll (\ln X)^{-2}\prod_{p\mid\Delta}(1+4/p).
$$
For completeness, sieve primes $4<p\le z=D^{1/200}$ with $p\nmid\Delta$, $D=Q^{1/20}$. They each forbid two classes, with density $g(p)=2/p$. Extend multiplicatively over squarefree products and use $h(p)=g(p)/(1-g(p))$, $G=\sum_{e\le D}h(e)$ on these products. Choose weights by $\sum_{e\le D:l\mid e}\lambda_e g(e)=\mu_{\rm Mob}(l)h(l)/G$. Inversion gives $\lambda_1=1$, $|\lambda_e|\le h(e)/g(e)\le e$. Square the sum of weights over products of violated primes. It majorizes the sifted indicator and its mean is at most $1/G+O(D^8/Q)$. Indeed $g([e,f])=g(e)g(f)\sum_{l\mid(e,f)}1/h(l)$ gives the main term, and rounding costs at most $[e,f]^2$ per pair before weights. Under the full normalized product of the $h$ weights the expected log product is $\sum g(p)\ln p\le4\ln z$, so at least half the mass lies below $D$. Mertens gives the displayed bound.

The prime fraction within the random class at fixed quotient, multiplied by $\ln X$, thus has bounded second moment. Cauchy–Schwarz and the prime number theorem bound the prime probability of **any** event measurable from $T^s x$ by a constant times the square root of its integer probability. The first $s$ steps stay high. Therefore the terminal assertion transfers. For §5 and §8 any inverse-power exception simply loses $O(L)$ by restriction to primes. For (4), apply the class comparison to the distinct support of the suffix up to a common floor. For an arbitrary moving floor sandwich by the infimum and supremum on the octave, both admissible. On integers the first $s$ steps contribute at most $O(\epsilon L\ln L)$ with an absolute constant by §9, also on primes by the inverse-power bound. Transfer the two suffix bounds for fixed $\epsilon$, then let $\epsilon\downarrow0$. Dyadic summation, bounding a partial last octave by the whole, proves the prime assertions.

**Polynomial values before the terminal comparison.** Take $Y=2^L\le n<2Y$ with integral $L$ and degree $D\ge1$. Then $P(n)\asymp_P Y^D$ and $P'(n)\asymp_P Y^{D-1}$. We need two elementary bounds.

1. For $2h\le t\le L$ a bad fraction $p$ of binary words at length $t$ costs $O_P(2^{-h/D}+2^{2h}p)$ on $P(n)$. Indeed for a nonconstant polynomial $F$ of degree $e$, the roots modulo $2^h$ occupy $O_F(2^{-h/e})$ of residues. Otherwise take $e+1$ roots distinct modulo $2^v$, $v=\lceil(h-v_2(\operatorname{lc} F))/e\rceil$. Lagrange interpolation makes the leading coefficient have valuation at least $h-e(v-1)$, impossible. Apply this to $P'$ (constant derivatives are immediate). Outside the exceptional derivative classes, within a fixed class modulo $2^h$ Taylor expansion forces equal images to have arguments equal modulo $2^{t-h}$. This gives the multiplicity bound.
2. Put $\nu=2^{-D-12}$. For $Y^{-D+1/16}\le\alpha\le Y^{-1/16}$ and $2^b\le Q\le Y^\nu$, each arc of length $1/Q$ receives $O_P(1/Q)$ of $\{\alpha P(n)/2^b\}$. Indeed for frequencies $1\le h\le Q$, $\gamma=D!h\alpha\operatorname{lc}(P)/2^b$ lies between $Y^{-D+1/32}$ and $Y^{-1/32}$ eventually. In degree one sum the geometric progression. Otherwise Dirichlet approximation gives reduced $a/q$ with $q\le R=\lfloor Y^{D-1/64}\rfloor$, $|q\gamma-a|\le1/R$, hence $a\ne0$ and $q\gg Y^{1/32}$. Repeated differencing bounds the normalized sum to power $2^{D-1}$ by a constant times
$$
 Y^{-1}+Y^{-D}\sum_{1\le u_1,\ldots,u_{D-1}\le2Y}
           \min(Y,\|\gamma u_1\cdots u_{D-1}\|^{-1}).
$$
Indeed square, group by differences of arguments, use Cauchy–Schwarz before each next square, and sum the final linear phase on the intersection interval. Zero differences give the first term. Products have $O_{D,\delta}(Y^\delta)$ representations by the divisor bound, by absorbing the prime-power multiplicities into small powers. In consecutive blocks of $\lfloor q/2\rfloor$ products the phases are $1/(2q)$ separated by the approximation. Each block costs $O(Y+q\ln(2q))$, giving $O_D(Y^{-1/128})$ after absorbing the small powers and logarithm. Thus $Q$ times the largest normalized sum tends to zero. A centered Fejér kernel of order $Q$ is at least $4Q/\pi^2$ on the arc and has sample mean $1+o(1)$, proving the claim.

Cut first at $t_0=\lfloor L/2\rfloor$, then in a fixed number (depending on $D$) of blocks of lengths $b\asymp_D L$, $b\le\nu L/2$, to $t_*=\lfloor(D-1/2)L/\mu\rfloor$. At each cut we show
$$
 k_t=t/2+O_{\Pr}(\sqrt L),\qquad E_t=O_{\Pr}(1).                       \tag{17}
$$
The notation means tightness. At $t_0$ use the first bound with fixed large $h$, the fair maximal inequality and $\mathbb E E_b^{1/2}\ll1$ from the half-moment sum. At the same time all estimates of §§4 and 8 hold on that block with probability tending to one (take $h$ slowly increasing for those tests).

At the next cut assume fixed bounds $C\sqrt L,M$ on the two errors at the preceding time $t$. With $k_0=\lfloor t/2-C\sqrt L\rfloor$, $J=\lceil2C\sqrt L\rceil+2$, write $\alpha P(n)=z+v$, $z$ integral, $0\le v<1$, $\alpha=3^{k_0}2^{-t}$. The actual input to the block is among
$$
 3^j z+\lfloor3^jv\rfloor+e,\quad 0\le j\le J,\quad |e|\le M+2,         \tag{18}
$$
with credited count $j$. Bound 2 dominates $(z\bmod2^b,\lfloor3^Jv\rfloor)$ by a constant times independent uniform laws since $2^b3^J\le Y^\nu$ eventually and $\log\alpha=-\mu t+O_{D,C}(\sqrt L)$ is in range. All floors in (18) are settled by the cell. For each candidate the binary word in the comparison law is fair because the coefficient on $z$ is odd. Thus all block tests with inverse-power failures survive the union. All states here remain exponentially high by the lower bound at each cut and halving over one block. These estimates account also for any initial twos.

For tightness the union alone would lose $\sqrt L$. At an interior time $s$, partition (18) by equal state and total credited count. Conditional on the first $s$ bits of $z$, each representative has a fresh Haar lift to the available precision. The expected number of classes is
$$
 \ll 1+(J+1)(M+3)/\sqrt{s+1}.                                       \tag{19}
$$
List the candidates by level and then shift. Adjacent candidates at one level differ by one, and across levels one is three times the previous plus $O(M+3)$. Use (16) and bound classes by one plus failed adjacent meetings. At dyadic cuts $s=1,2,4,\ldots<b$, test each representative until $\min(2s,b)$. The probability of any centered increment exceeding $K\sqrt{s(1+\ln(b/s))}$ in absolute value is
$\ll_{C,D,M}(1+\sqrt{b/s})e^{-2K^2}(s/b)^{2K^2}$
by (19) and the exponential maximal inequality. This sums to arbitrarily little as $K$ increases. The thresholds sum to $O(K\sqrt b)$, giving count tightness for all arms.

At $s=\lfloor b/2\rfloor$ measure the residual relative to $3^{j+k_s}2^{-s}(z+v)$, with $k_s$ the arm's new count. It is bounded by $E_s+(M+3)3^{k_s}2^{-s}$ uniformly in the fractional cell. The half moment and a union over $O_{C,M}(\sqrt L)$ arms bound all these residuals by $L^{10}$ with probability tending to one. Within a merged class the residual itself is identical for fixed $v$. Over the remaining half, multipliers are exponentially small except with exponentially small probability per representative. The fresh additive terms have bounded half moment. Now (19) gives bounded expected representative count, so these terms are tight uniformly over representatives. This proves (17) by finite induction, choosing each successive constant after fixing the desired failure tolerance.

**Leaving the polynomial sample.** At $t_*$ repeat (18) with fixed tightness constants. Here $Z=\alpha Y^D=Y^{1/2+o(1)}$. The **whole** pair $(z,\lfloor3^Jv\rfloor)$ is dominated by a constant times the product of uniform laws on an integer interval $[c_1 Z,c_2 Z]$ and the fractional cells. Indeed each pair has at most $1+O_P(Y/(Z3^J))$ preimages by the derivative bound and $Z3^J=o(Y)$. Use $s=\lfloor L/100000\rfloor$. For each arm §4 and §8 still apply to these $s$ bits after a polynomial union. Expose the fractional cell and these low bits of $z$. By (19) the expected number of representatives is bounded, since the low bits are dominated by twice uniform counting. Under the dominating product law alone, for each representative the remaining quotient ranges uniformly over consecutive integers. Its endpoint fills a progression of step $3^{j+k_s}$ of width and location between $Y^{.49}$ and $Y^{.51}$ for large $Y$, with location comparable to width by (5).

Take $l=\lfloor L/100\rfloor$. Then $j+k_s\le l/200$ eventually. All initial values on this progression and in the full interval remain exponentially high for these $l$ steps. Test the word for these steps directly by CRT, since $2^l3^{j+k_s}$ is negligible compared with the width. By (11) the endpoint after them can be tested against **any** bad future with the unrestricted law up to $o(1)$ uniformly. To see that the good future has the desired statistics, run §§4–9 on the unrestricted interval, covered by boundedly many comparable octaves. Its first $l$ steps are high. The same conclusions on the suffix follow by subtracting the prefix estimates, including for all phase harmonics and residue counts. For (3) one may use the large-class argument on the suffix directly. For the support lower bound use the early odd indices **after** $l$ in §9, still numbering $\gg L$. For the moving stop use a common lower envelope for the terminal assertion and an upper envelope for retaining those early indices. Test all prefixes of the suffix down to $H_0$ simultaneously, and use just the common lower floor in the terminal test. This allows the actual stopping choice to depend arbitrarily on the original parameter. These are properties of the suffix alone, using the known scales, and (11) transfers them. The bounded expected number of representatives absorbs their failure probabilities. In this step $l$ is included only once in the actual trajectory. The observed lengths follow from (17), the binary block bounds, and the remaining log height, or by adding the losses in (5). Tightness errors can be made arbitrarily small before the final limit. This proves the polynomial assertions. Constants in (1) can be fixed independently of the tightness tolerance since the high-probability word bounds have arbitrary inverse-power savings and the number of blocks is fixed.


## 11. [C] Exact finite results

### 11.1 [C] Ternary law

Read entries in increasing order of residues prime to three. All other entries are zero. The vectors are for $d=1$. Multiplication by $d$ pushes them to the other two maps. The calculation both multiplies the previous vector by the finite gap matrix and checks stationarity under the gap and shortcut kernels.

[C] Modulo 3, divide by **3**.

    1 2

[C] Rows indexed by the input modulo 3. Columns follow increasing unit order. Divide by 63.

    0   1 2 4 32 16 8
    1   16 32 1 8 4 2
    2   4 8 16 2 1 32

[C] Modulo 9, divide by **63**.

    8 16 11 4 2 22

[C] Modulo 27, divide by **262143**.

    9632 19264 5240 8632 2408 10480
    17264 12784 23285 4816 4316 34492
    6392 34528 17246 3196 1598 46570

[C] Modulo 81, divide by **18014398509481983**.

    206304311253152 412608622506304 163308720110816 301050069372640 81671712270368 326617440221632
    602100138745280 258424660871968 600646079023112 163343424540736 60046094422472 455371241498248
    178974237051488 1204200277490560 351372190518488 64606165217992 44743559262872 1201292158046224
    326686849081472 257834729134336 120369824284304 120092188844944 32229341141792 152825774682640
    344093055606416 357948474102976 808261435137035 103152155626576 150525034686320 702744381036976
    129212330435984 480368755379776 227685620749124 89487118525744 32303082608996 382463211367876
    128917364567168 653373698162944 76412887341320 172046527803208 51576077813288 240739648568608
    240184377689888 262140006879760 191231605683938 64458682283584 86023263901604 1212165610948228
    131070003439880 688186111212832 606082805474114 65535001719940 32767500859970 1616522870274070

**[P]** The recursion uses only the previous ternary precision because $3x+d\bmod3^c$ depends only on $x\bmod3^{c-1}$. The rows in the displayed matrix group all nine inputs by that lower precision. Their unequal entries rule out a uniform stationary law already at the first trit.

### 11.2 [C] Second eigenvalue moduli

For $q>1$ coprime to 6 the table gives integers $a,g$ such that $a/10^7<\rho<(a+1)/10^7$ and $g/10^7<1-\rho<(g+1)/10^7$ for $d=\pm1$. In the final column “same” means conjugacy by multiplication by 5. The entry 1 means a second eigenvalue exactly 1, counting multiplicity. The one-state quotient has no second eigenvalue.

| $q$ | $a$ | $g$ | $\rho$ for $d=5$ |
|---:|---:|---:|---:|
| 5 | 7006963 | 2993036 | 1 |
| 7 | 5282639 | 4717360 | same |
| 11 | 5480623 | 4519376 | same |
| 13 | 6164858 | 3835141 | same |
| 17 | 5457492 | 4542507 | same |
| 19 | 6186919 | 3813080 | same |
| 23 | 5939059 | 4060940 | same |
| 25 | 7006963 | 2993036 | 1 |
| 29 | 5992941 | 4007058 | same |
| 31 | 5511127 | 4488872 | same |
| 35 | 7006963 | 2993036 | 1 |
| 37 | 5558506 | 4441493 | same |
| 41 | 5626236 | 4373763 | same |
| 43 | 5691426 | 4308573 | same |
| 47 | 5619818 | 4380181 | same |
| 49 | 5717420 | 4282579 | same |
| 53 | 5853972 | 4146027 | same |
| 55 | 7006963 | 2993036 | 1 |
| 59 | 5491801 | 4508198 | same |
| 61 | 5702810 | 4297189 | same |
| 65 | 7006963 | 2993036 | 1 |
| 67 | 5548192 | 4451807 | same |
| 71 | 6296431 | 3703568 | same |
| 73 | 6093602 | 3906397 | same |
| 77 | 5778021 | 4221978 | same |
| 79 | 5699967 | 4300032 | same |
| 83 | 5730187 | 4269812 | same |
| 85 | 7006963 | 2993036 | 1 |
| 89 | 5513260 | 4486739 | same |
| 91 | 6164858 | 3835141 | same |
| 95 | 7006963 | 2993036 | 1 |
| 97 | 5924626 | 4075373 | same |
| 101 | 5686315 | 4313684 | same |

**[P] Exact algebraic specification.** For pullbacks by $x\mapsto x/2$ and $x\mapsto(3x+1)/2$ write $A,B$. The gap matrix is $B(2I-A)^{-1}$. Each row of the accompanying coefficient file gives $q$ then descending coefficients of
$$
 f_q(z)=\det(z(2I-A)-B)/(z-1).
$$
Thus the exact answer is the largest modulus of the roots of the supplied integer polynomial. Several eigenvalues can have the same modulus. The degree-$q$ numerator has coefficients bounded by $2^{2q}$ since $\det(2I-A)=\prod_{\text{cycles}}(2^{\ell}-1)\le2^q$ and all eigenvalues have modulus at most one. The replay computes the geometric weights modulo distinct verified primes, uses Hessenberg similarity and last-column determinant expansion, reconstructs coefficients with product exceeding $2^{2q+1}$, then divides by $z-1$.

For a trial radius $r$, test $f_q(rz)$. With real leading and trailing coefficients $x,y$, if $|x|>|y|$, the polynomial $p$ has every zero strictly inside the disk exactly when $(xp-yp^*)/z$ does, where $p^*$ reverses coefficients. On the unit circle $|p|=|p^*|$, so Rouché proves the assertion if there is no boundary root, and a boundary root persists in both directions by the strict inequality. If $|y|>|x|$, a root lies strictly outside by the product formula. Common scaling and outward integer errors certify all strict tests. With coefficients approximated by integers of maximum modulus $t$ and errors at most $e$, a step costs at most $(4t+2e)e$ before rescaling. Equality or inadequate precision triggers higher precision, never rounding a decision. This brackets the algebraic answer without a floating eigensolver.

### 11.3 [C] Individual trajectories

The two windows are $[2^{40},2^{40}+10000)$ and $[2^{80},2^{80}+5000)$. “Primes” selects all primes therein. “Squares” uses $(2^{L/2}+i)^2$, $0\le i<512$, to give more than the single square in each narrow window. Numbers in the sample column are basin targets, partitioning the full window for that offset. The stopping event is the first visit to the indicated cycle minimum among the targets observed, including 1 for $+1$. All samples hit a listed target. Each target is checked by iterating once around its cycle. This finite list is not an exhaustion theorem. The empty odd sample for the initial power of two is omitted from odd averages, including for the first square.

The B columns are mean **individual** star discrepancies, not a discrepancy of pooled phases. M columns give means of the largest absolute cell errors against (2), including the component correction for $+5$. Mean lengths have error at most $0.005$. Discrepancy cells have error below $0.000051$. The raw index identifies the state even for the embedded shorter clocks.

| Bits | d | Sample | Clock | Count | Mean steps | B2 | B3 | B10 | M5 | M7 | M9 | M11 | M35 |
|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 40 | 1 | window | U | 9999 | 103.15 | 0.0326 | 0.0692 | 0.0908 | 0.0715 | 0.0684 | 0.0676 | 0.0570 | 0.0497 |
| 40 | 1 | window | T | 10000 | 203.72 | 0.0720 | 0.0140 | 0.0528 | 0.0446 | 0.0589 | 0.0458 | 0.0409 | 0.0338 |
| 40 | 1 | window | C | 10000 | 306.86 | 0.0564 | 0.0281 | 0.0314 | 0.0404 | 0.0482 | 0.0264 | 0.0321 | 0.0298 |
| 40 | 1 | primes | U | 372 | 111.62 | 0.0312 | 0.0659 | 0.0882 | 0.0667 | 0.0622 | 0.0616 | 0.0538 | 0.0460 |
| 40 | 1 | primes | T | 372 | 217.16 | 0.0672 | 0.0136 | 0.0503 | 0.0435 | 0.0524 | 0.0420 | 0.0379 | 0.0310 |
| 40 | 1 | primes | C | 372 | 328.79 | 0.0520 | 0.0270 | 0.0299 | 0.0392 | 0.0426 | 0.0239 | 0.0299 | 0.0274 |
| 40 | 1 | squares | U | 511 | 92.53 | 0.0335 | 0.0678 | 0.0914 | 0.0682 | 0.0617 | 0.0708 | 0.0557 | 0.0449 |
| 40 | 1 | squares | T | 512 | 186.59 | 0.0816 | 0.0143 | 0.0558 | 0.0468 | 0.0502 | 0.0402 | 0.0387 | 0.0311 |
| 40 | 1 | squares | C | 512 | 278.94 | 0.0639 | 0.0272 | 0.0337 | 0.0410 | 0.0379 | 0.0257 | 0.0307 | 0.0257 |
| 40 | -1 | window | U | 9999 | 92.86 | 0.0316 | 0.0653 | 0.0956 | 0.0618 | 0.0632 | 0.0707 | 0.0517 | 0.0429 |
| 40 | -1 | window | T | 10000 | 183.52 | 0.0740 | 0.0191 | 0.0604 | 0.0468 | 0.0536 | 0.0325 | 0.0378 | 0.0296 |
| 40 | -1 | window | C | 10000 | 276.37 | 0.0561 | 0.0269 | 0.0357 | 0.0412 | 0.0391 | 0.0224 | 0.0266 | 0.0242 |
| 40 | -1 | primes | U | 372 | 92.60 | 0.0314 | 0.0646 | 0.0945 | 0.0627 | 0.0628 | 0.0676 | 0.0507 | 0.0433 |
| 40 | -1 | primes | T | 372 | 183.15 | 0.0716 | 0.0191 | 0.0602 | 0.0480 | 0.0528 | 0.0311 | 0.0371 | 0.0299 |
| 40 | -1 | primes | C | 372 | 275.75 | 0.0542 | 0.0269 | 0.0365 | 0.0427 | 0.0389 | 0.0212 | 0.0263 | 0.0244 |
| 40 | -1 | squares | U | 511 | 89.37 | 0.0302 | 0.0691 | 0.0943 | 0.0742 | 0.0709 | 0.0687 | 0.0591 | 0.0481 |
| 40 | -1 | squares | T | 512 | 179.18 | 0.0838 | 0.0177 | 0.0579 | 0.0558 | 0.0579 | 0.0366 | 0.0410 | 0.0346 |
| 40 | -1 | squares | C | 512 | 268.37 | 0.0635 | 0.0286 | 0.0354 | 0.0488 | 0.0419 | 0.0244 | 0.0314 | 0.0274 |
| 40 | -1 | 1 | U | 140 | 160.46 | 0.0188 | 0.0503 | 0.0816 | 0.0524 | 0.0406 | 0.0708 | 0.0501 | 0.0368 |
| 40 | -1 | 1 | T | 141 | 292.48 | 0.0593 | 0.0130 | 0.0533 | 0.0406 | 0.0330 | 0.0422 | 0.0346 | 0.0261 |
| 40 | -1 | 1 | C | 141 | 451.80 | 0.0463 | 0.0209 | 0.0269 | 0.0352 | 0.0245 | 0.0234 | 0.0251 | 0.0209 |
| 40 | -1 | 5 | U | 2555 | 94.35 | 0.0285 | 0.0605 | 0.0876 | 0.0610 | 0.0542 | 0.0601 | 0.0525 | 0.0485 |
| 40 | -1 | 5 | T | 2555 | 187.12 | 0.0673 | 0.0169 | 0.0531 | 0.0626 | 0.0652 | 0.0317 | 0.0338 | 0.0323 |
| 40 | -1 | 5 | C | 2555 | 281.47 | 0.0483 | 0.0233 | 0.0331 | 0.0542 | 0.0505 | 0.0210 | 0.0218 | 0.0255 |
| 40 | -1 | 17 | U | 7304 | 91.04 | 0.0329 | 0.0673 | 0.0986 | 0.0623 | 0.0668 | 0.0745 | 0.0515 | 0.0411 |
| 40 | -1 | 17 | T | 7304 | 180.16 | 0.0766 | 0.0200 | 0.0631 | 0.0414 | 0.0499 | 0.0326 | 0.0392 | 0.0287 |
| 40 | -1 | 17 | C | 7304 | 271.19 | 0.0591 | 0.0283 | 0.0369 | 0.0367 | 0.0354 | 0.0229 | 0.0284 | 0.0238 |
| 40 | 5 | window | U | 9999 | 84.36 | 0.0332 | 0.0703 | 0.1072 | 0.0555 | 0.0676 | 0.0736 | 0.0628 | 0.0521 |
| 40 | 5 | window | T | 10000 | 170.70 | 0.0779 | 0.0179 | 0.0621 | 0.0259 | 0.0556 | 0.0369 | 0.0451 | 0.0350 |
| 40 | 5 | window | C | 10000 | 255.05 | 0.0588 | 0.0290 | 0.0377 | 0.0014 | 0.0434 | 0.0237 | 0.0338 | 0.0274 |
| 40 | 5 | primes | U | 372 | 84.94 | 0.0325 | 0.0717 | 0.1049 | 0.0654 | 0.0659 | 0.0697 | 0.0634 | 0.0477 |
| 40 | 5 | primes | T | 372 | 171.34 | 0.0778 | 0.0181 | 0.0622 | 0.0308 | 0.0524 | 0.0357 | 0.0449 | 0.0307 |
| 40 | 5 | primes | C | 372 | 256.28 | 0.0587 | 0.0296 | 0.0377 | 0.0018 | 0.0394 | 0.0229 | 0.0338 | 0.0233 |
| 40 | 5 | squares | U | 511 | 79.04 | 0.0342 | 0.0784 | 0.1050 | 0.0500 | 0.0697 | 0.0752 | 0.0637 | 0.0533 |
| 40 | 5 | squares | T | 512 | 161.88 | 0.0870 | 0.0185 | 0.0631 | 0.0232 | 0.0530 | 0.0407 | 0.0435 | 0.0362 |
| 40 | 5 | squares | C | 512 | 240.77 | 0.0668 | 0.0308 | 0.0381 | 0.0010 | 0.0406 | 0.0263 | 0.0341 | 0.0283 |
| 40 | 5 | 1 | U | 1697 | 67.91 | 0.0375 | 0.0819 | 0.1024 | 0.0846 | 0.0972 | 0.1066 | 0.0771 | 0.0624 |
| 40 | 5 | 1 | T | 1698 | 147.70 | 0.0965 | 0.0214 | 0.0555 | 0.0354 | 0.0725 | 0.0575 | 0.0500 | 0.0402 |
| 40 | 5 | 1 | C | 1698 | 215.58 | 0.0763 | 0.0328 | 0.0375 | 0.0024 | 0.0568 | 0.0352 | 0.0403 | 0.0300 |
| 40 | 5 | 5 | U | 2000 | 89.70 | 0.0362 | 0.0659 | 0.1142 | 0.0000 | 0.0622 | 0.0675 | 0.0566 | 0.0622 |
| 40 | 5 | 5 | T | 2000 | 180.12 | 0.0729 | 0.0157 | 0.0638 | 0.0000 | 0.0488 | 0.0369 | 0.0400 | 0.0488 |
| 40 | 5 | 5 | C | 2000 | 269.82 | 0.0558 | 0.0283 | 0.0368 | 0.0000 | 0.0416 | 0.0224 | 0.0275 | 0.0416 |
| 40 | 5 | 19 | U | 5411 | 88.29 | 0.0304 | 0.0660 | 0.1047 | 0.0641 | 0.0639 | 0.0643 | 0.0599 | 0.0456 |
| 40 | 5 | 19 | T | 5411 | 176.32 | 0.0743 | 0.0178 | 0.0629 | 0.0314 | 0.0554 | 0.0305 | 0.0439 | 0.0293 |
| 40 | 5 | 19 | C | 5411 | 264.60 | 0.0548 | 0.0279 | 0.0374 | 0.0017 | 0.0418 | 0.0210 | 0.0328 | 0.0222 |
| 40 | 5 | 23 | U | 106 | 47.59 | 0.0649 | 0.1170 | 0.1632 | 0.1846 | 0.0728 | 0.1932 | 0.1359 | 0.0820 |
| 40 | 5 | 23 | T | 106 | 111.02 | 0.1019 | 0.0212 | 0.0812 | 0.0615 | 0.0587 | 0.0670 | 0.0592 | 0.0370 |
| 40 | 5 | 23 | C | 106 | 158.61 | 0.0838 | 0.0384 | 0.0447 | 0.0033 | 0.0518 | 0.0328 | 0.0516 | 0.0293 |
| 40 | 5 | 187 | U | 700 | 76.63 | 0.0324 | 0.0844 | 0.1160 | 0.0594 | 0.0430 | 0.0672 | 0.0607 | 0.0456 |
| 40 | 5 | 187 | T | 700 | 153.94 | 0.0731 | 0.0174 | 0.0670 | 0.0297 | 0.0380 | 0.0304 | 0.0566 | 0.0288 |
| 40 | 5 | 187 | C | 700 | 230.57 | 0.0543 | 0.0302 | 0.0446 | 0.0007 | 0.0294 | 0.0197 | 0.0430 | 0.0220 |
| 40 | 5 | 347 | U | 85 | 146.00 | 0.0180 | 0.0464 | 0.0556 | 0.0398 | 0.0400 | 0.0586 | 0.0324 | 0.0342 |
| 40 | 5 | 347 | T | 85 | 263.00 | 0.0566 | 0.0090 | 0.0378 | 0.0231 | 0.0290 | 0.0426 | 0.0277 | 0.0215 |
| 40 | 5 | 347 | C | 85 | 409.00 | 0.0380 | 0.0189 | 0.0231 | 0.0018 | 0.0221 | 0.0238 | 0.0189 | 0.0163 |
| 80 | 1 | window | U | 4999 | 199.82 | 0.0168 | 0.0377 | 0.0663 | 0.0471 | 0.0566 | 0.0758 | 0.0311 | 0.0354 |
| 80 | 1 | window | T | 5000 | 396.88 | 0.0599 | 0.0075 | 0.0369 | 0.0256 | 0.0491 | 0.0408 | 0.0239 | 0.0263 |
| 80 | 1 | window | C | 5000 | 596.66 | 0.0444 | 0.0144 | 0.0267 | 0.0236 | 0.0368 | 0.0279 | 0.0204 | 0.0222 |
| 80 | 1 | primes | U | 85 | 199.12 | 0.0166 | 0.0388 | 0.0625 | 0.0471 | 0.0606 | 0.0690 | 0.0308 | 0.0361 |
| 80 | 1 | primes | T | 85 | 395.82 | 0.0586 | 0.0073 | 0.0364 | 0.0255 | 0.0520 | 0.0356 | 0.0241 | 0.0269 |
| 80 | 1 | primes | C | 85 | 594.94 | 0.0434 | 0.0145 | 0.0269 | 0.0240 | 0.0375 | 0.0250 | 0.0207 | 0.0225 |
| 80 | 1 | squares | U | 511 | 197.38 | 0.0187 | 0.0422 | 0.0602 | 0.0456 | 0.0440 | 0.0451 | 0.0375 | 0.0298 |
| 80 | 1 | squares | T | 512 | 392.44 | 0.0570 | 0.0078 | 0.0360 | 0.0337 | 0.0356 | 0.0266 | 0.0265 | 0.0222 |
| 80 | 1 | squares | C | 512 | 589.44 | 0.0433 | 0.0165 | 0.0225 | 0.0297 | 0.0276 | 0.0169 | 0.0204 | 0.0185 |
| 80 | -1 | window | U | 4999 | 221.63 | 0.0153 | 0.0404 | 0.0581 | 0.0597 | 0.0465 | 0.0810 | 0.0429 | 0.0335 |
| 80 | -1 | window | T | 5000 | 427.94 | 0.0538 | 0.0095 | 0.0396 | 0.0361 | 0.0335 | 0.0331 | 0.0316 | 0.0220 |
| 80 | -1 | window | C | 5000 | 649.53 | 0.0394 | 0.0173 | 0.0224 | 0.0360 | 0.0251 | 0.0259 | 0.0200 | 0.0181 |
| 80 | -1 | primes | U | 85 | 223.93 | 0.0152 | 0.0384 | 0.0567 | 0.0602 | 0.0445 | 0.0816 | 0.0403 | 0.0338 |
| 80 | -1 | primes | T | 85 | 431.68 | 0.0512 | 0.0093 | 0.0401 | 0.0362 | 0.0314 | 0.0340 | 0.0302 | 0.0220 |
| 80 | -1 | primes | C | 85 | 655.61 | 0.0374 | 0.0162 | 0.0228 | 0.0368 | 0.0237 | 0.0259 | 0.0196 | 0.0185 |
| 80 | -1 | squares | U | 511 | 184.91 | 0.0182 | 0.0461 | 0.0678 | 0.0512 | 0.0448 | 0.0462 | 0.0412 | 0.0313 |
| 80 | -1 | squares | T | 512 | 369.58 | 0.0547 | 0.0107 | 0.0416 | 0.0364 | 0.0356 | 0.0245 | 0.0289 | 0.0222 |
| 80 | -1 | squares | C | 512 | 554.13 | 0.0409 | 0.0184 | 0.0246 | 0.0314 | 0.0266 | 0.0160 | 0.0218 | 0.0179 |
| 80 | -1 | 1 | U | 748 | 243.94 | 0.0095 | 0.0553 | 0.1014 | 0.0662 | 0.0257 | 0.0551 | 0.0333 | 0.0305 |
| 80 | -1 | 1 | T | 749 | 466.05 | 0.0496 | 0.0060 | 0.0565 | 0.0412 | 0.0307 | 0.0310 | 0.0278 | 0.0219 |
| 80 | -1 | 1 | C | 749 | 709.66 | 0.0345 | 0.0208 | 0.0281 | 0.0396 | 0.0200 | 0.0203 | 0.0213 | 0.0194 |
| 80 | -1 | 5 | U | 844 | 212.37 | 0.0175 | 0.0389 | 0.0579 | 0.0444 | 0.0540 | 0.0690 | 0.0413 | 0.0381 |
| 80 | -1 | 5 | T | 844 | 414.09 | 0.0617 | 0.0101 | 0.0408 | 0.0328 | 0.0460 | 0.0276 | 0.0293 | 0.0236 |
| 80 | -1 | 5 | C | 844 | 626.46 | 0.0442 | 0.0171 | 0.0244 | 0.0307 | 0.0322 | 0.0227 | 0.0195 | 0.0187 |
| 80 | -1 | 17 | U | 3407 | 219.02 | 0.0160 | 0.0375 | 0.0486 | 0.0620 | 0.0492 | 0.0896 | 0.0454 | 0.0330 |
| 80 | -1 | 17 | T | 3407 | 423.00 | 0.0528 | 0.0101 | 0.0356 | 0.0359 | 0.0310 | 0.0349 | 0.0330 | 0.0217 |
| 80 | -1 | 17 | C | 3407 | 642.02 | 0.0392 | 0.0165 | 0.0207 | 0.0365 | 0.0244 | 0.0280 | 0.0198 | 0.0177 |
| 80 | 5 | window | U | 4999 | 192.74 | 0.0170 | 0.0427 | 0.0667 | 0.0477 | 0.0466 | 0.0761 | 0.0391 | 0.0350 |
| 80 | 5 | window | T | 5000 | 382.07 | 0.0488 | 0.0088 | 0.0397 | 0.0240 | 0.0358 | 0.0335 | 0.0312 | 0.0237 |
| 80 | 5 | window | C | 5000 | 574.77 | 0.0357 | 0.0165 | 0.0228 | 0.0008 | 0.0271 | 0.0220 | 0.0250 | 0.0180 |
| 80 | 5 | primes | U | 85 | 197.54 | 0.0159 | 0.0444 | 0.0674 | 0.0533 | 0.0528 | 0.0739 | 0.0416 | 0.0361 |
| 80 | 5 | primes | T | 85 | 389.47 | 0.0491 | 0.0087 | 0.0403 | 0.0269 | 0.0391 | 0.0321 | 0.0336 | 0.0247 |
| 80 | 5 | primes | C | 85 | 587.01 | 0.0356 | 0.0170 | 0.0225 | 0.0010 | 0.0300 | 0.0215 | 0.0268 | 0.0187 |
| 80 | 5 | squares | U | 511 | 170.29 | 0.0181 | 0.0485 | 0.0666 | 0.0336 | 0.0470 | 0.0499 | 0.0429 | 0.0362 |
| 80 | 5 | squares | T | 512 | 346.08 | 0.0561 | 0.0102 | 0.0411 | 0.0162 | 0.0380 | 0.0266 | 0.0308 | 0.0252 |
| 80 | 5 | squares | C | 512 | 516.03 | 0.0419 | 0.0192 | 0.0248 | 0.0006 | 0.0288 | 0.0172 | 0.0237 | 0.0195 |
| 80 | 5 | 1 | U | 970 | 193.44 | 0.0153 | 0.0427 | 0.0817 | 0.0610 | 0.0583 | 0.0751 | 0.0331 | 0.0387 |
| 80 | 5 | 1 | T | 971 | 386.38 | 0.0463 | 0.0093 | 0.0431 | 0.0305 | 0.0390 | 0.0297 | 0.0278 | 0.0251 |
| 80 | 5 | 1 | C | 971 | 579.62 | 0.0344 | 0.0156 | 0.0235 | 0.0012 | 0.0313 | 0.0209 | 0.0228 | 0.0197 |
| 80 | 5 | 5 | U | 1000 | 170.81 | 0.0210 | 0.0402 | 0.0564 | 0.0000 | 0.0287 | 0.0736 | 0.0330 | 0.0287 |
| 80 | 5 | 5 | T | 1000 | 348.66 | 0.0456 | 0.0093 | 0.0366 | 0.0000 | 0.0238 | 0.0271 | 0.0248 | 0.0238 |
| 80 | 5 | 5 | C | 1000 | 519.46 | 0.0345 | 0.0159 | 0.0229 | 0.0000 | 0.0182 | 0.0175 | 0.0191 | 0.0182 |
| 80 | 5 | 19 | U | 1884 | 187.61 | 0.0179 | 0.0434 | 0.0687 | 0.0614 | 0.0516 | 0.0870 | 0.0465 | 0.0388 |
| 80 | 5 | 19 | T | 1884 | 373.81 | 0.0513 | 0.0095 | 0.0409 | 0.0305 | 0.0432 | 0.0382 | 0.0310 | 0.0249 |
| 80 | 5 | 19 | C | 1884 | 561.42 | 0.0375 | 0.0176 | 0.0235 | 0.0010 | 0.0320 | 0.0248 | 0.0257 | 0.0193 |
| 80 | 5 | 23 | U | 233 | 232.86 | 0.0118 | 0.0461 | 0.0739 | 0.0448 | 0.0524 | 0.0685 | 0.0311 | 0.0345 |
| 80 | 5 | 23 | T | 233 | 444.57 | 0.0332 | 0.0065 | 0.0410 | 0.0228 | 0.0375 | 0.0336 | 0.0240 | 0.0267 |
| 80 | 5 | 23 | C | 233 | 677.43 | 0.0241 | 0.0187 | 0.0231 | 0.0011 | 0.0212 | 0.0204 | 0.0168 | 0.0199 |
| 80 | 5 | 187 | U | 633 | 206.00 | 0.0151 | 0.0396 | 0.0509 | 0.0606 | 0.0499 | 0.0485 | 0.0447 | 0.0310 |
| 80 | 5 | 187 | T | 633 | 399.00 | 0.0540 | 0.0079 | 0.0316 | 0.0308 | 0.0366 | 0.0285 | 0.0480 | 0.0198 |
| 80 | 5 | 187 | C | 633 | 605.00 | 0.0382 | 0.0141 | 0.0212 | 0.0012 | 0.0303 | 0.0203 | 0.0382 | 0.0125 |
| 80 | 5 | 347 | U | 279 | 240.00 | 0.0120 | 0.0513 | 0.0681 | 0.0530 | 0.0240 | 0.0835 | 0.0255 | 0.0283 |
| 80 | 5 | 347 | T | 279 | 452.00 | 0.0527 | 0.0051 | 0.0478 | 0.0281 | 0.0155 | 0.0493 | 0.0359 | 0.0162 |
| 80 | 5 | 347 | C | 279 | 692.00 | 0.0367 | 0.0186 | 0.0188 | 0.0000 | 0.0098 | 0.0279 | 0.0265 | 0.0132 |

[C] Valuation counts on the two full windows, pooled over odd visits.

| Bits | d | 1 | 2 | 3 | 4 | ≥5 | Total |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 40 | 1 | 521066 | 254565 | 126264 | 76281 | 53226 | 1031402 |
| 40 | -1 | 478640 | 225555 | 112784 | 57514 | 53970 | 928463 |
| 40 | 5 | 416140 | 211733 | 113080 | 43514 | 59022 | 843489 |
| 80 | 1 | 466843 | 319796 | 96998 | 56371 | 58894 | 998902 |
| 80 | -1 | 581947 | 269252 | 111790 | 87691 | 57227 | 1107907 |
| 80 | 5 | 476779 | 247146 | 128423 | 56272 | 54901 | 963521 |

**[C] Finite exceedances.** Each column below counts individual discrepancies strictly greater than $L^{-0.49}$ on the full window. Column U10, for instance, refers to the odd clock in decimal. The label $L$ here is the window exponent. The replay brackets the cutoff at spacing $10^{-9}$ by raising to the hundredth power, using $L^{49}$, then requires strict separation from the discrepancy enclosures for every comparison. These finite thresholds are diagnostics, with no stipulated maximum number of exceptions.

| Bits | d | U2 | U3 | U10 | T2 | T3 | T10 | C2 | C3 | C10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 40 | 1 | 0 | 44 | 784 | 15 | 0 | 4 | 1 | 0 | 0 |
| 40 | -1 | 0 | 0 | 159 | 7 | 0 | 0 | 1 | 0 | 0 |
| 40 | 5 | 0 | 51 | 998 | 60 | 0 | 0 | 7 | 0 | 0 |
| 80 | 1 | 0 | 0 | 4 | 1 | 0 | 0 | 1 | 0 | 0 |
| 80 | -1 | 0 | 0 | 181 | 1 | 0 | 0 | 1 | 0 | 0 |
| 80 | 5 | 0 | 9 | 162 | 1 | 0 | 0 | 1 | 0 | 0 |

**[R]** Two adjacent-start windows are highly correlated samples, and they cannot establish convergence. For example, mean odd-clock base-two error for $+1$ decreases from 0.0326 to 0.0168, while its mod-9 error **increases** from 0.0676 to 0.0758. The bit lengths and the stopping targets matter. There is no monotone convergence claim.

### 11.4 [P] Certificate and replay conventions

The prime list is certified by Lucas orders with full recursive factorizations of $p-1$ and base-two compositeness witnesses (or evenness) for excluded values. For included odd numbers the order is $p-1$, forcing primality by the size of the unit group. The census uses three 64-bit limbs with checked headroom. At each sample it records $U,T,C$ in that order. Order samples by bit length 40 then 80, window then squares, increasing index and offsets $1,-1,5$ innermost. Prime rows reuse window records.

Each record contains 18 little-endian unsigned 16-bit integers. First comes $n$. For each base $2,3,10$ it gives two pairs (zero-based sorted rank, raw time). The exact discrepancy is the larger of the two symbolic expressions
$$
 (i_++1)/n-\{\log_B y_{t_+}\},\qquad \{\log_B y_{t_-}\}-i_-/n .
$$
The first tests the value at a jump, the second its left limit. This formula handles ties by using both ends of a tied group. A zero length means no statistic. The last five integers are the exact maximum error numerators modulo $5,7,9,11,35$. Divide by $n$ times the size of the uniform support for coprime factors (use 1 or 4 modulo 5 and multiply by 7 at 35 in the $+5$ control). For modulus 9 divide by $63n$ on $U,T$ and $189n$ on $C$.

After binary normalization to $[1,2)$ with 63 fractional bits, square, renormalize, and truncate down for 52 binary log digits. Each truncation costs less than $2^{-62}$ in its local binary logarithm, weighted by $2^{-j}$ at the original scale. Including the unfinished digits gives error below $2\cdot2^{-52}$. Halving subtracts one exactly. Taking the ratio against the same bounds for the base, with log heights below 160, and rounding down costs below $512\cdot2^{-52}$ in total. Determine the integer logarithm with exact powers before clipping the fractional estimate to the unit interval. Compare close keys by cross multiplication using the difference of the two integral exponents. The replay requires the two best candidates **on each side** to be separated by more than twice the error unless only one term is present. This proves the two maximizing ranks, without asserting that logarithms are rational. The mean table uses sums of discrepancies rounded down at scale $10^9$ from those enclosures. A separate integer check on selected records verifies the extremizers by raising ratios of normalized significands to the sample length, and recomputes all modular numerators directly.

**[C]** From the companion directory run `bash replay.sh` with the manuscript in its original position one directory above. To inspect a single certificate under the same caps, use the command below. The four arguments are the window exponent, sample (`window` or `square`), zero-based index and offset.

    (ulimit -v 240000 && timeout 12s python3 read.py 80 window 1 -1)

The named example reaches a 130-bit state. The stored sample covers 48,072 trajectories, counting the two sets of square inputs separately. The prime subsets reuse 372 and 85 window starts respectively.

**[C]** The companion replay checks the census byte for byte, regenerates the vectors, polynomial coefficients and spectral enclosures, checks the displayed numerical constants by rational bounds, and reconciles the five generated table groups with this text. It also tests the affine identities, sample witnesses and numerical inequalities used in the estimates. Finite code checks neither the asymptotic quantifiers nor outside theorems. The real duration of a replay depends on the host.

## 12. [R] Boundaries and controls

| Status | Proposed inference | Finding |
|---|---|---|
| [R] | Uniform ternary units | Already false modulo 3. |
| [R] | Double stochasticity implies irreducibility | The $+5$ component at 5 prevents this. |
| [R] | A marginal modular gap proves phase independence | The twists and future binary bits require §4. |
| [R] | A clock comparison couples all parity bits | The possible number of words prevents this. |
| [R] | This decides attraction to 1 | The same stopped laws hold in distinct negative-offset basins. |
| [R] | Change the multiplier to 5 without altering the proof | The log drift changes sign. The record descent and contracting half moment fail. |
| [R] | Carry-free arithmetic or state-dependent offsets give the same inference | The ordered positive intervals in (5) and the common permutation translations in §3 require the integer affine model. |
| [H] | Numerical optimality in the three rotation cases | The exact expression is $1/\tau_*$, with its numerical value unresolved here. The other cases have supremal exponent $1/2$ over admissible floors. |
| [H] | Individual relative errors tending to zero up to the optimal growing modulus | A different metric from (3) and TV. No sharp relative cutoff is claimed. |
| [H] | Convergence to 1 on density one of all starts or a classification of all cycles | Neither follows from the stopped laws. |



---

## Part II (`Wave 218-Astra-B`, `Test 563`): The $2$-Adic Parity-Permutation Automorphism $Q_\infty \in \operatorname{Aut}(\mathcal{T}_2)$

# The parity permutation of the shortcut Collatz map

## Fixed words, rational orbits, cycle lifting and Boolean coordinates

[P] A result marked **[P]** has a paper proof below. **[C]** denotes an exact finite computation. **[R]** identifies prior work or an imported result. **[H]** marks a conjecture or gap. Tags govern the paragraph, display or table they introduce. Combined tags indicate dependencies. All logarithms are base two unless written $\ln$. The word “odd” for a rational in lowest terms with odd denominator refers to its numerator.

**[P] Main conclusions.** Write $Q$ for the parity map of the shortcut $3x+1$ rule, $\Phi=Q^{-1}$ and $F_n=\#\operatorname{Fix}(Q_n)$. Then
$$
\liminf_{n\to\infty}\frac{F_n}{n\log n}
 \ \ge\ \frac{5}{2(1-\eta)}>\frac{100}{39},
\qquad \eta=-\tfrac14\log\big((3+1/\sqrt2)/4\big),
\qquad \log F_n=O(n/\log\log n).
$$
[P] The infinite fixed set has Hausdorff and upper box dimension zero. It contains $0,-2^a,2^a/3$ for $a\ge0$. Every **infinite backward rational orbit** has unbounded denominators, even in Cesàro mean. For each fixed finite set of primes there are only finitely many odd rational periodic points whose **entire** cycles have denominator primes in that set. For positive integers, $Q^2(x)=x$ holds exactly at the powers of two.

**[P][C] Three distinct exhaustive tests.**

| Domain | Conclusion up to multiplication by powers of two |
|---|---|
| Fixed points with reduced denominator $3^e b$, $(b,6)=1$, $b\le1000$, no height limit | Only $-1,1/3$ among odd points |
| Rational cycles of arbitrary period, every denominator $\le1000$, no numerator limit | The same fixed points and the pairs $\{1,-1/3\}$ and $\{-1/5,5/7\}$ |
| Reduced odd $p/q$ with $1\le q\le101$, $\lvert p\rvert\le101$, no constraint on subsequent iterates | Those six points and 4,208 points on infinite orbits in $\mathbb Z_2$ |

[H] The distinction between **countably many** and **continuum many** fixed points remains unresolved here. So do an asymptotic equivalent for $F_n$, exhaustion of all rational fixed points, and rationality of every forward iterate. No conclusion about convergence of all positive Collatz trajectories follows from these results.

## 1. Provenance and conventions

[R] [Lagarias (1985), Theorem B and Table 2](https://web.williams.edu/Mathematics/sjmiller/public_html/372Fa15/addcomments/Lagarias_3x%2B1AndItsGeneralizations.pdf) treats the finite permutations and power-of-two phenomenon. [Bernstein (1994)](https://cr.yp.to/papers/231.pdf) gives the inverse series. [Bernstein and Lagarias (1996), §§2–6](https://websites.umich.edu/lagarias/doc/bernstein.pdf) give extensive finite data, the fixed-point conjecture, stable lifting, the exact eventual order and the odd cycle $\{1,-1/3\}$. Their permutations are inverses of ours. Their odd-residue counts must be distinguished from the full counts used here.

[R] [Yazinski (2011), Theorems 2.6–2.8](https://arxiv.org/abs/1102.5547) studies how far candidate prefixes can extend. [Rozier (2019), §§3.5–3.6, Table 3 and Conjecture 4](https://arxiv.org/pdf/1805.00133) studies ergodic components, identifies $\{-1/5,5/7\}$ and tests odd rationals of numerator and denominator magnitude below 1,000 through period 16. Our smaller box removes the period cutoff. Neither two-cycle is claimed as a discovery here.

[R] [Garner (1985)](https://www.sciencedirect.com/science/article/pii/S0012365X85800200) uses parity reconstruction. [Applegate and Lagarias](https://websites.umich.edu/lagarias/doc/3x%2B1bound.pdf) use parity sequences in stopping-time analysis. [Anashin, Khrennikov and Yurova, Theorem 2](https://arxiv.org/pdf/1111.3093) give the general triangular Boolean criterion and the odd-weight condition for transitivity. The polynomial analogue of Hicks, Mullen, Yucas and Zavislak (2008) is described in [subsequent work on polynomial rings](https://arxiv.org/abs/2312.00390). I could not identify a verifiable Hewitt source establishing one of the requested permutation results. No attribution is made on that basis.

[R] [Universal Mahler Valuation Spine, Theorem 4](https://rstation.ai/problems/collatz/papers/304) gives the sign law. The project's §§122.1–122.6 in `research/theorems/conway-frontier-and-tree-automorphism.md` already give sign, order, the rational subfamilies, the $5/2$ lower bound, subexponential growth and dimension zero. `research/theorems/peak-extremes-and-parity-dynamics.md` §§6–9 and Appendices B–C give the five degree formulas and larger finite spectra than required here. `research/theorems/holomorphic-dynamics-and-boolean-coding.md` §170.1 gives uniform Walsh cancellation. The arguments below explicitly build on those results. The two counting refinements, arithmetic restrictions and independent replay are presented without a priority claim.

[P] Use odd integers $q,d$ and
$$
 T_{q,d}(2u)=u,\qquad T_{q,d}(2u+1)=qu+(q+d)/2,
 \qquad Q(x)=\sum_{j\ge0}2^j (T^j x\bmod 2).
$$
[P] Subscripts on $T,Q$ indicating parameters are omitted when clear. A single depth subscript on $Q$ means reduction modulo $2^n$. Put $\sigma(x)=(x-(x\bmod2))/2$. Then $\sigma Q=QT$. In particular $Q$ and $T$ describe different dynamics.

[P] For $0\le u<2^m$ let $K_m(u)$ count odd steps in the first $m$ decisions. Their parities are unchanged on $u+2^m y$, and induction gives
$$
 T^m(u+2^m y)=T^m u+q^{K_m(u)}y,\qquad
 Q(u+2^m y)=Q_m(u)+2^m Q(T^m u+q^{K_m(u)}y).
 \tag{1}
$$
[P] The slope is odd. The first bit where two inputs differ is exactly the first bit where their images differ. This proves the isometry, finite bijections, surjectivity by compatible inversion, and $Q_j$-compatibility. The even rule gives $Q(2x)=2Q(x)$ and the $j$-th output is $F^{\rm bit}_j=x_j\oplus f_j(x_{<j})$, with $f_0=0$. At height $n$ the binary tree group has $2^{2^n-1}$ elements, one switch per internal vertex. Legendre's sum for $v_2((2^n)!)$ is $2^n-1$, so this iterated wreath product is Sylow.

[P] Undoing the even step multiplies by 2. Undoing the odd step sends $y$ to $(2y-d)/q$. Consequently, if the ones of $w$ occur at $a_0<a_1<\cdots$,
$$
 \Phi(w)=-d\sum_{k\ge0}2^{a_k}q^{-k-1}.
 \tag{2}
$$
[P] The remaining term after $m$ bits is a multiple of $2^m$. The sum stops for finite support. Thus the **exact** fixed-point test is $\sum_k2^{a_k}(1+dq^{-k-1})=0$ in $\mathbb Z_2$, including the empty sum. The first coefficient uses $q^{-1}$. In particular $\Phi(1)=-1/3$ for the standard rule.

## 2. Signs, symmetries and orders

[P] For a tree map $g$ let $s_j(g)$ be the XOR of the switches at depth $j$. It is additive under composition because the inner map permutes prefixes. On lifting a cycle $B$ at depth $j$, after one lap the new bit has gained $\bigoplus_{u\in B}f_j(u)$. A zero splits the cycle in two and a one doubles it. With $N_{j,i}$ cycles of length $2^i$ and $D_{j,i}$ of those doubling, start at $N_{0,0}=1$ and use
$$
 N_{j+1,i}=2(N_{j,i}-D_{j,i})+D_{j,i-1},\quad
 c(Q_j)=\sum_i N_{j,i},\quad
 \operatorname{ord}(Q_j)=2^{\max\{i:N_{j,i}>0\}} .
 \tag{3}
$$
[P] Missing indices mean zero. The recurrence with bit transport specifies the full permutation cycle structure at every finite depth. All lengths are powers of two. Two copies of a parent permutation have sign $+1$, leaving
$$
 \boxed{\operatorname{sgn}(Q_n)=(-1)^{s_{n-1}(Q)}
      =(-1)^{\operatorname{wt}(f_{n-1})}.}
$$
[P] Multiplying the left side by the preceding sign would be erroneous. At depths 3 and 4 both standard signs are negative, but $\operatorname{wt}(f_3)=1$. Boolean subset inversion identifies $s_j$ with the full monomial coefficient, since every proper monomial has even sum on the cube.

[P] Translation by 1 has one carrying vertex at each level. Multiplication by $q$ has sections $qy$ and $qy+b$, $b=(q-1)/2$, so its root signature is zero and its later signatures are $b\bmod2$. The sections of $Q$ are $Q$ and $Q\circ(qy+c)$, $c=(q+d)/2$. Their equal terms cancel, giving for **all odd** $q,d$
$$
 s_0=0,\qquad s_1=c\bmod2,\qquad s_{j\ge2}=c+b=(d+1)/2\pmod2.
 \tag{4}
$$
[P] Negation conjugates the shortcuts for $d$ and $-d$. More generally $T_{q,d}(dx)=dT_{q,1}(x)$, hence $Q^{(q,d)}(dx)=Q^{(q,1)}(x)$. This is input composition. Modulo four the plus code is the identity and the minus code swaps 1 and 3, excluding conjugacy even in the symmetric group. Complementation $x\mapsto-1-x$ cannot repair this. The offset 5 already changes the fixed count at depth 4.

[P] If $B$ of length $l$ doubles, its lift visits both children of each vertex. Sum the depth-one signatures of (1) to decide its next lift. Translation contributes the triggering bit sum 1 and the exponents sum to the total weight of the vertices. The next test is
$$
 1+cl+b\sum_{u\in B}\operatorname{wt}(u)\pmod2.                 \tag{5}
$$
[P] The total weight of the doubled cycle is $l\bmod2$. For tripling, two consecutive doublings starting at even length therefore force all future doublings. For $5x+1$, one doubling from even length suffices. A start at a singleton cannot be substituted into the tripling assertion.

[P][C] The three lengths at each base below establish the indicated order forever. A cycle realizing the third maximum must have doubled twice from a first maximum, and no lift grows faster. The finite exceptions are the entries of $e(n)$ before the base.

| Rule | $s_0,s_1,s_2,s_3,\ldots$ | Base | Three lengths | Earlier exponents | $e(n)$ from base |
|---|---|---:|---|---|---|
| $3x+1$ | $0,0,1,1,\ldots$ | 6 | 4, 8, 16 | 0, 0, 1, 1, 2 | $n-4$ |
| $3x-1$ | $0,1,0,0,\ldots$ | 9 | 16, 32, 64 | 0, 1, 2, 2, 2, 3, 3, 4 | $n-5$ |
| $3x+5$ | $0,0,1,1,\ldots$ | 9 | 16, 32, 64 | 0, 0, 1, 2, 2, 3, 3, 4 | $n-5$ |
| $5x+1$ | $0,1,1,1,\ldots$ | 4 | 2, 4, 8 | 0, 1, 1 | $n-3$ |

[P] The projected periods of a point stabilize iff the point is periodic. Otherwise the orbit closure is the inverse limit of its projected cycles, with time acting by addition of one on $\mathbb Z_2$. This follows by indexing each cycle from the point and using compatibility and density of integer times. In particular the standard pair $5,17\bmod32$ doubles at the next two levels. Every point of those two balls has an infinite orbit. They have total Haar mass $1/16$, so there are continuum many distinct countable infinite orbits. Unbounded order by itself would not justify this last inference.

### Cycle-count bounds and the random benchmark

[P] For $3x+1$ one has $F_n\le c(Q_n)=O(2^n/\log n)$. Here is the uniform obstruction behind the upper bound, following the project's §7.1 argument in `peak-extremes-and-parity-dynamics.md`. Write words in $Q$, $M(x)=3x$, $T_1(x)=x+1$ in order of action. Only positive words are needed. A section preserves the number $K$ of $Q$ letters since each section of $Q$ contains one $Q$. In $\mathbb F_2[z]$ put $u=z-1$, $P_K=(z^K-1)/u$. Record each translation in $X$ and each multiplier in $Y$ by adding $z^j$ where $j$ counts earlier coding letters. Use subscripts 0 and 1 for sections.

[P] For a word acting trivially on the first level,
$$
 Y_0+Y_1=P_K,\qquad X=u(Y_0-Y),\qquad X_0+X_1=X+Y+cP_K .
$$
[P] In fact each $Q$ emits a multiplier and $c$ translations on the odd input. Each multiplier emits one translation across both sections and a translation emits one. Following the bit from input zero, its value times $z^j$ changes by $z^j$ at a flip and by $uz^j$ at a coding letter entered at one. The endpoints vanish, proving the middle identity. For the polynomial rule below the last RHS becomes $Y+P_K$ since a translation emits none.

[P] If the action is trivial through depth $3r$, all of $X,Y,P_K$ are divisible by $u^r$. Induct from $r=0$, working modulo $u^{r+1}$. Depth $3r+1$ gives $X=0$ by the middle identity. Depth $3r+2$ gives $Y=cP_K$ by the two child identities for $X$ (use $c=1$ in the polynomial case). At depth $3r+3$ both child values of $Y$ coincide, so $P_K=0$, proving the induction. For $K=2^i$, $P_K=u^{K-1}$. Thus **no** section of $Q^K$ is trivial through $3K$ further levels. This works for the other two tripling rules as well.

[P] The fraction of vertices of period at most $K$ is at most $(1-2^{-3K})^{\lfloor n/(3K)\rfloor}$, losing at least one descendant per block at every surviving node. Longer periods contribute at most $2^n/K$ cycles. Choose a power of two between $(\log n)/12$ and $(\log n)/6$. This proves the upper bound and implies that periodic boundary points have Haar measure zero. For $5x+1$ every length at least four comes from a permanently doubling lift. In a section of $\Phi^2$, identity would require $\Phi(B+s\Phi(y))$ affine, $s\equiv1\bmod4$. This follows from (2), since inverse sections are translations of odd-unit multiples of $\Phi$. [C] None of the $32\cdot8$ choices modulo 32 is affine. [P] Thus at most $32\cdot31^{n/5}$ points have period dividing two. Only those cycles can split, so summing the increases gives $c(Q_n)=O(31^{n/5})$.

[P] For Haar-uniform $W_n$ the exact probability generating function of the cycle count is
$$
 G_0(z)=z,\qquad G_{n+1}=(G_n^2+G_n)/2.
$$
[P] At an unswapped root the two independent counts add. At a swapped root one counts cycles of the product of two independent uniform sections, itself uniform. The expected number of cycles of length $2^i$ is $\binom ni2^{-i}$ by this recursion. The total has mean $m_n=(3/2)^n$ and variance $m_n(m_n-1)/3$. Equivalently this is a branching process with offspring 1 or 2 equiprobably. Under that coupling the count divided by $m_n$ is an $L^2$-bounded martingale. Its limit has mean one and is positive almost surely, since its zero probability satisfies $p=(p+p^2)/2$. Thus $2^n/n$ is not the random scale. [H] The exact exponential rate for the deterministic standard cycle count is not inferred from this comparison.

## 3. Fixed prefixes and the infinite fixed set

[P] Set $F_0=1$. At a fixed prefix $u$ of length $m$ use $(S,C)=(3^{\operatorname{wt}(u)},T^m u)$ starting at $(1,0)$. By (1), both children survive if $C$ is even and neither otherwise. On survival the two successor states are
$$
 (S,C/2),\qquad (3S,(3C+3S+1)/2).                          \tag{6}
$$
[P] Counting with multiplicity gives $F_m$ exactly. The odd count is $F_m-F_{m-1}$. In particular the three other integer rules have only zero fixed on the boundary, since the odd count vanishes at depth 2 for $3x-1,5x+1$, and at depth 5 for $3x+5$. Their counts then remain 2, 2 and 8 respectively. For the standard law $Q(-1)=-1$, $Q(1/3)=1+2Q(1)=1/3$, and both families scale. They give distinct odd prefixes from depth three on. The full count increases strictly. More generally, for every rule here the $n$ invariant valuation strata of nonzero words together with zero imply $c(Q_n)\ge n+1$.

[C] The standard counts from depth 1 to 24 are
$$
 2,4,6,10,16,22,30,44,58,68,80,96,\quad
 122,144,162,182,200,212,228,254,286,324,360,398.
$$

[C] An independent C traversal of fixed prefixes gives 434 and 470 at depths 25 and 26. The corresponding control counts for both depths are 2, 8, 2, 2 and 8,192 in the order $3x-1,3x+5,5x+1$, CF and Lin.

[C] Here $h$ is the minimum over odd fixed words $x$ of $\min(n,\max(v_2(x+1),v_2(3x-1)))$. In particular every odd boundary fixed point agrees with a known one on at least 106 digits.

| Depth | Total | Odd | $h$ |
|---:|---:|---:|---:|
|24|398|38|8|
|64|3854|112|16|
|128|10682|112|50|
|256|56752|564|106|

### 3.1 A lower bound beyond the complete exponent periods

[R] The two prefixes in §122.3b of `conway-frontier-and-tree-automorphism.md` yield $(5/2-o(1))n\log n$ by full periods. [P] Character cancellation lets us use longer suffixes. For $L\ge3$ let $V_L=\langle3\bmod 2^L\rangle$, order $2^{L-2}$, consisting of units 1 or 3 modulo 8 by repeated squaring from $3^2-1=8$. Use these two rational functions on $L$-bit words, with $\Phi$ evaluated modulo $2^L$.

| Family | Suffix condition | $R(w)=(\Phi(w)+b)/(d w+e)$ | Required power |
|---|---|---|---|
| A | $w$ even | $(\Phi(w)+1)/(w+1)$ | $3^m$ |
| B | $w\equiv3\bmod4$ | $(\Phi(w)-2)/(3w+2)$ | $3^r$ |

[P] Read words from low to high. After optional zeroes use $m\ge1$ ones in A, or the first $2r$ digits of $1/3$ in B, then $w$. In A, $T^m(2^m-1)=3^m-1$. In B, $\sigma^{2r}(1/3)=-2/3$, $T^{2r}(1/3)=2$ and the prefix weight is $r+1$ for $r\ge1$. Equation (1) now gives exactly the power tests in the table. The ratios lie in $V_L$ since $\Phi(w)=w\bmod8$ on these classes, by direct substitution. The tests include all suffix bits.

[P] Let $\chi$ be a character of $V_L$ not factoring through $V_{L-1}$, $L\ge10$. For uniform admissible $w$ we claim
$$
 |\mathbb E\chi(R(w))|\ll L 2^{-\eta L}.                   \tag{7}
$$
[P] Write $h=\lceil L/2\rceil$, $H=L-h$, $w=u+2^h v$. The character on $1+2^h z$ equals $\exp(2\pi i c z/2^H)$ for odd $c$, by multiplication modulo $2^L$ and nontriviality at $1+2^{L-1}$. From (2), after a phase depending only on $u$ its argument in turns is
$$
 \frac{c}{2^H}(B\Phi(v)-A v),\qquad
 A=\frac d{du+e},\quad B=\frac{3^{-\operatorname{wt}(u)}}{\Phi(u)+b}.
$$
[P] Pair positions $j,j+1$ of $v$ for even $j$ with $r'=H-j\ge5$. Condition on pair weights and unpaired bits. In a pair of weight one, changing its orientation changes the exponent by $\pm c(A+3^{-k-1}B)/2^{r'}$, where $k$ counts earlier ones. Later ranks stay unchanged. Averaging independent orientations and taking absolute values gives a product of absolute cosines of $\pi$ times these differences. Bound this product by summing the products with dummy $p=0,\ldots,h$ in place of $\operatorname{wt}(u)$.

[P] Fix $p$ and the pair weights. Write $D=A+3^{-k-1-p}/(\Phi(u)+b)$. Turning on a zero bit of $u$ at position $m\ge2$ changes $D$ modulo $2^{m+2}$ by
$$
 2^m\left(-1-3^{-k-1-p-\operatorname{wt}(u\bmod 2^m)}\right).
$$
[P] Indeed odd squares are 1 modulo four, and (2) gives the change of $\Phi$ using $\Phi(y)\equiv y\bmod4$. The bracket is even. Thus $D\bmod2^{r'}$ ignores bits from $r'-1$ upward. Process the factors in order of increasing $r'$. Bits $r'-3,r'-2$ are fresh for each, even when the two low bits were prescribed. With probability $1/2$ over the first bit the bracket for the second is 2 modulo four. Then the second bit toggles the top bit of $D$, averaging an absolute cosine and sine to at most $1/\sqrt2$. Otherwise use 1. Finally each pair has weight one independently with probability $1/2$. This costs at most $(3+1/\sqrt2)/4$ per pair on average. There are $L/4+O(1)$ pairs, proving (7). Since $1/\sqrt2<5/7$ and $2\cdot13^{10}<14^{10}$, $\eta>1/40$.

[P] For either family and any interval $I$ of exponents, orthogonality gives
$$
 \#\{(w,a):a\in I,\ R(w)=3^a\bmod2^L\}
 =\frac{\#\{w\}\,|I|}{2^{L-2}}+O(L^2 2^{(1-\eta)L}).
$$
[P] Group nontrivial characters by least conductor $2^s$. The ratio reduces compatibly, so (7) holds at $s$, absorbing $s<10$ in the constant. At conductor $2^s$ the sum of absolute interval sums is $O(s2^s)$ by the geometric bound $O(2^{s-2}/\min(a,2^{s-2}-a))$ for nonzero frequency $a$. Summing yields the error displayed.

[P] Choose $H_0=\lfloor\gamma\log n\rfloor$ with $1<\gamma<1/(1-\eta)$ and $3\le L\le H_0$. Fill the remaining places with initial zeroes. In A take $1\le m\le n-L$ and in B take $H_0<2r\le n-L$. In A the first zero after the ones determines $m$. In B the first mismatch with $1/3$ determines $2r$. In B there are just two initial ones after stripping zeroes, with more than $H_0$ bits remaining after them, excluding A. The main terms are $2n+O(H_0)$ and $n/2+O(H_0)$ per $L$. The sum of errors is $o(n)$. Let $\gamma$ increase to the endpoint. This proves the stated lower bound without treating a finite survivor as an infinite path.

### 3.2 A uniform upper bound by weighted collisions

[P] We prove the stronger local statement
$$
 \log\#\{w\bmod2^n:\Phi(w)-s_*w=c_*\bmod2^n\}
 \ \ll\ n/\log\log n                                      \tag{8}
$$
for nonempty fibers, uniformly in the odd unit $s_*$ and $c_*\in\mathbb Z_2$. This refines the entropy argument of §122.3c cited above. The change is to count collisions **weighted by two adjacent block probabilities**. This permits a fixed scale ratio of four.

[P] Take $W$ uniform in the fiber of size $B$, padded to the next power of four $N\ge n$. For $L=4^a\le\log n$ choose a uniform aligned $L$-block starting at $J$ in $[0,N)$. At its start define
$$
 X=W\mathbin{\rm div}2^J,\quad S=s_*3^{\operatorname{wt}(W\bmod2^J)},\quad C=\Phi(X)-SX.
$$
[P] Use subscript $L$ for reductions to $L$ bits and $\mu_L$ for the resulting triple law. Reading a bit $\epsilon$ changes the state to
$$
 S'=3^\epsilon S,\qquad C'=(3^\epsilon C+\epsilon(1+3S))/2.
$$
[P] Hence $S_L,C_L$ are determined by the past at complete blocks ending by $n$, using initial $C=c_*\bmod2^n$. Define
$$
 h_L=H(X_L\mid S_L,C_L)/L,\qquad f_L^*=H(X_L\mid S_L)/L .
$$
[P] Conditioning on the location and all earlier digits and summing the chain rule gives $h_L\ge(\log B-L)/N$, losing at most the straddling block. For $L=4t$, $t\ge4$, the equally weighted mixture of the four subblocks with their local states is exactly $\mu_t$. Write $\bar S=S_L\bmod2^t$, whose law need not be the slope marginal of $\mu_t$. By conditioning on the preceding subblocks and using the state update,
$$
 h_L\le h_t,\quad
 D_L:=I(X_L;S_L\mid\bar S)\le L(f_t^*-f_L^*).
 \tag{9}
$$
[P] For the second inequality the unknown starting state is just $\bar S$, which suffices to track each later slope modulo $2^t$. Entropy after forgetting the subblock index can only increase.

**[P] Weighted fiber estimate.** For any candidate $y$ and slope $s$ modulo $2^L$, compute the four local $t$-bit states from the corresponding tails by the same definitions, starting with $C=\Phi(y)-sy$. For $i=0,\ldots,3$ let $\lambda_i$ be minus the log of the conditional probability under $\mu_t$ of block $i$ given its local state. Give unsupported states or values zero probability. Set
$$
 W'(y,s)=2^{-\max_{0\le i<3}(\lambda_i+\lambda_{i+1})},\quad
 M(x,s)=\sum_{\Phi(y)-sy=\Phi(x)-sx\bmod 2^L} W'(y,s).
$$
[P] Fix $x,\bar s$ and choose $s$ uniformly from the lifts of $\bar s$ in the slope coset $s_*V_L$. Then $\mathbb E_s M(x,s)\le 1+L$. To see this, group $j=v_2(y-x)=bt+d$ with $0\le b\le2$, $0\le d<t$. Each particular $y$ requires one congruence for $s$ modulo $2^{L-j}$, of probability at most $2^{-(L-j-t)}$. At the start of block $b$ and at position $j$ the state modulo $2^t$ is fixed on success. Indeed the prefixes agree up to there and the common fiber equation propagates to equality of the states with at least $t$ bits remaining. For $x$ these state reductions use only $\bar s$ and the known tail.

[P] Fix block $b$ of $y$. Its probability factor is now fixed. After reading its remaining $t-d$ digits from position $j$, the next slope is fixed modulo $2^t$ and the intercept modulo $2^d$. Majorize the next block probability by its sum over those $2^{t-d}$ possible intercept lifts. This bound is independent of the subsequently chosen slope lift. Summing the second block over its values, then the first, costs at most $2^{t-d}$. The free tail costs $2^{L-(b+2)t}$. Their product cancels the congruence probability exactly. For all $y$ agreeing through the first $3t$ bits, including $x$, the last state is fixed on success and the last probability alone sums to at most one. This proves the estimate.

[P] For the actual sample let $E=\{X_L\ne0\}$ and $p=\Pr(E)$. Occupied aligned blocks charge distinct first ones, whose preceding slopes traverse the coset in cyclic order. Thus $\Pr(S_L=s,E)\le 2L/|V_L|$. Conditional on $E$, compare the joint law $P$ of $(X_L,S_L)$ to its $(X_L,\bar S)$ marginal extended by uniform slope lifts, called $R$. Jensen on $MR/P$ yields $\mathbb E_P\log M\le\log(1+L)+D(P\Vert R)$. The divergence splits into conditional mutual information and the cost of uniformizing slope lifts. Multiplied by $p$ the first term is at most $D_L$, since $E$ is determined by $X_L$. The latter is at most $p\log(2L/p)$ by comparison to uniform on the whole coset. Given the state, use the probability distribution proportional to $W'$ on its fiber to upper bound entropy by cross entropy. On $E^c$ the block is known, and the event costs at most one bit. Therefore
$$
 Lh_L\le\mathbb E\max_{i<3}(\lambda_i+\lambda_{i+1})+D_L+O(\log L).
 \tag{10}
$$
[P] Terms for $p=0$ are omitted. All weights of actually sampled values are positive.

**[P] Amortizing the maximum.** Let $\zeta_i$ be the surprisal of subblock $i$ conditional on $(S_L,C_L)$ and previous subblocks in $\mu_L$. Then $Z=\sum_i\zeta_i$ is the full conditional surprisal. We have $\mathbb E\sum_i(\lambda_i-\zeta_i)=L(h_t-h_L)$. Also $\Pr(\zeta_i-\lambda_i>v)\le2^{-v}$ by summing the alternative conditional probabilities given the full past and state. Thus replacing the maximum in (10) by the corresponding $\zeta$ maximum costs at most $L(h_t-h_L)+4/\ln2$.

[P] Set $R_i=\zeta_i/t$, $R_*=Z/L$, and let $p_*$ be the largest adjacent pair sum of the $\zeta_i$ divided by $Z$ (zero at $Z=0$). With $\phi(x)=x\log x$ extended by zero,
$$
 p_*R_*\le\tfrac34 R_*+
 2\left(\tfrac14\sum_i\phi(R_i)-\phi(R_*)\right).
$$
[P] Indeed the parenthesis equals $R_*$ times the relative entropy of $(\zeta_i/Z)_i$ from uniform. Grouping the largest pair against the other pair gives at least $R_*/8$ when $p_*\ge3/4$ by binary relative entropy. For smaller $p_*$ convexity suffices.

[P] Write $a_L=(h_L+1/L)/64$, $\phi_a(x)=\max(0,x\log(x/a))$ and $P_L=\mathbb E\phi_{a_L}(R_*)$. Replacing $\phi$ by $\phi_{a_L}$ in the parenthesis costs at most $a_L$, since linear terms cancel and the clipped negative part is at most $a_L/(e\ln2)$. In the positive child terms one may replace $R_i$ by $\lambda_i/t$ for an upper bound at expected cost $O(\log L/L)$. Indeed $\phi_{a_L}$ is increasing with Lipschitz constant $O(\log L)$ on $[0,2]$, the expected positive excess of $\zeta_i$ over $\lambda_i$ is bounded, and $\Pr(\zeta_i>t+v)\le2^{-v}$ by alphabet size. The integral of the derivative beyond 2 against this tail is exponentially small.

[P] On scales with $h_t\le2h_L$, averaging the replaced terms costs at most
$$
 P_t+h_t\log(a_t/a_L)\ \le\ P_t+O(h_t-h_L+1/L)
$$
by $\ln(1+x)\le x$. Combining with (9)–(10),
$$
 (1/4-2/64)h_L\le f_t^*-f_L^*+2(P_t-P_L)
             +O(h_t-h_L+\log L/L).
$$
[P] Sum over these scales. At skipped scales $h_L<h_t/2$ the $h_L$ decrease geometrically. Their $P_L$ have bounded sum too, since clipping at 2 and the same alphabet tail give $P_L\ll h_L(1+\log(1/h_L))+O(\log L/L)$ with the continuous zero convention. Thus omitting those differences in the potential telescope costs only $O(1)$. Both entropy differences telescope with nonnegative terms. We conclude $\sum_L h_L=O(1)$. There are $\asymp\log\log n$ scales and $N<2n$, proving (8).

[P] For any fixed prefix of length $m$, the inverse identity $\Phi(u+2^m y)=\Phi(u)+2^m3^{-\operatorname{wt}(u)}\Phi(y)$ puts its fixed descendants into a fiber of (8). Thus every depth-$m$ ball meets at most $2^{O(n/\log\log n)}$ occupied depth-$(m+n)$ balls, uniformly in $m$. This proves **Assouad dimension zero**, hence also zero upper box and Hausdorff dimensions. A closed uncountable set in this space has continuum cardinality by the perfect set theorem. Zero dimension alone does not rule that out.

## 4. Rational points and inverse dynamics

### 4.1 Arithmetic of the two tails

[P] In this section $q$ denotes a reduced denominator and the multiplier is always 3. For a finite low-first word $v$ of length $l$ with $k$ ones define $B(v)=\sum_{i=0}^{k-1}2^{a_i}3^{k-1-i}$. If a binary string has prefix $u$ of length $m$ and repeating block $v$, use the same symbols for their packed integers. Write $s=\operatorname{wt}(u)$. Then
$$
 y=u+\frac{2^m v}{1-2^l},\qquad
 t=\Phi\!\left(\frac{v}{1-2^l}\right)=\frac{B(v)}{2^l-3^k},
 \qquad \Phi(y)=\frac{2^m t-B(u)}{3^s}.                   \tag{11}
$$
[P] This follows by summing (2), or by applying the $l$ branches once. It proves $\Phi(\mathbb Q_{\rm odd})\subseteq\mathbb Q_{\rm odd}$. Conversely $Q(x)$ is rational iff the $T$-orbit is eventually periodic, since an eventually repeating parity tail determines its state uniquely. [H] The periodicity conjecture would give $Q(\mathbb Q_{\rm odd})=\mathbb Q_{\rm odd}$. All backward traces here are unconditional.

[P] For a reduced $y=p/q$, $q>0$ odd, take $m$ minimal with $\sigma^m y=-r/q\in[-1,0]$. Indeed $\sigma^i y=(y-(y\bmod2^i))/2^i$ enters this interval by discreteness. Inside it the shifts are periodic. For $q>1$ we have $0<r<q$, and $r\mapsto(r+q(r\bmod2))/2$ acts by $2^{-1}$ on units, with period $l=\operatorname{ord}_q 2$. For $q=1$ use $r=0,1$ and $l=1$. For $m\ge1$, the last prefix bit is 1 iff $2r<q$, since otherwise the preceding shift would have been inside the interval. Consequently
$$
 |y|\ge 2^{m-1}/q,\quad
 |\Phi(y)|\le 2^{m-s}(1+|t|),\quad |t|\le3^l.               \tag{12}
$$
[P] For the second bound, $a_i\le m-s+i$ gives $B(u)/3^s\le2^m(2^{-s}-3^{-s})$. The same estimate on $v$ bounds $B(v)\le2^{l-k}(3^k-2^k)\le3^l$, and the denominator in (11) has modulus at least one. For $m=0$ only the first inequality may fail.

[P] Odd steps strip one factor 3 from a reduced denominator if present. No other odd prime can be lost. Thus the reduced denominator of $t$ is the part prime to 3 of the denominator of $\Phi(y)$. In particular, for a fixed point of denominator $q=3^e b$ with $(b,6)=1$ one needs
$$
 \operatorname{den}(t)=b,\qquad b\mid 2^l-3^k,\qquad b\mid3^k-1.       \tag{13}
$$
[P] All rotations of a periodic block give the same reduced denominator, since they form a $T$-cycle. The least $T$-period equals the least binary period by the conjugacy.

### 4.2 Integer classification and the basin of one

[P] No positive integer is fixed, since finite binary support would require a $T$-iterate zero. For a negative fixed integer let $Y=-T^i x$ and $Z=-\sigma^i x$ be positive at time $i$. Their parities agree. The difference updates to $(Y-Z)/2$ on even steps and $(3(Y-Z)+2(Z-1))/2$ on odd steps. For an odd start below $-1$ the difference becomes strictly positive and stays so. Yet the eventually all-one tail forces both to be 1 eventually. This gives precisely $0$ and $-2^a$ among integers.

[P] For $q=3^e$, $e\ge1$, the period is $2\cdot3^{e-1}$ by binomial lifting. Its half-power of two is $-1\bmod q$, so the two half-periods are complementary and $k=l/2$. If $t$ is integral it is positive by (11). Multiplying the step ratios around its cycle gives
$$
 \prod_{\rm odd\ states\ z}(3+1/z)=2^l=4^k.
$$
[P] Every odd state must be 1, so $l=2$ and $q=3$. For an odd fixed $p/3$, $T(p/3)$ is an integer. Negative $p$ cannot enter the positive cycle. For positive $p$ the last shift before the periodic part is $1/3$, whose inverse is itself. At any positive time the $T$-state is integral, so this last shift must have been the start. This gives exactly the additional family $2^a/3$.

[P] For any positive integer $x$, $x\in\operatorname{Basin}_T(1)$ iff $Q(x)$ has reduced denominator 3. In fact any power-of-three denominator forces this by the preceding balanced-cycle argument, and integer output is impossible by positivity and the two constant tails. Conversely the $1,2$ cycle gives an alternating tail and denominator 3. If $T^m x=1$ then $Q(x)=Q_m(x)-2^m/3$. Also $\Phi(x)$ has reduced denominator exactly $3^{\operatorname{wt}(x)}$ by the last summand of $B(x)$ modulo 3. Thus $Q^2(x)=x$ forces $\operatorname{wt}(x)=1$. Conversely
$$
 Q(2^a)=-2^a/3,\qquad Q(-2^a/3)=2^a.
$$
[P] Equation (11) also gives $Q(-1/5)=5/7$ and $Q(5/7)=-1/5$. Every one of these cycles scales by powers of two. Membership in the shortcut basin alone does not imply a finite $Q$-orbit, as the certificate for 3 below demonstrates.

### 4.3 A finite algorithm at each fixed denominator

[P] No nonintegral fixed point can have $m=0$. Starting in $(-1,0)$, each shortcut increases the real value strictly until possible exit to the invariant nonnegative half-line, precluding a cycle there. For $m>0$ at a fixed point, (6) gives $S=3^s$ and $C=t+Sr/q$. Induction in (6) gives $0\le C\le S-1$. A last bit 0 forces $2C\le S-1$, a last bit 1 forces $2C\ge S+1$. Combining with the last-bit criterion yields
$$
 S|q-2r|+q\le 2q|t|.                                     \tag{14}
$$
[P] Thus each $r$ requires only finitely many $s$. For each integer $C$ in range undo the unique last bit, replacing $(S,C)$ by $(S,2C)$ if $2C<S$, otherwise by $(S/3,(2C-S-1)/3)$. Reject invalid or nonintegral states, including $S>1,C=0$. In the latter case reversing zeroes forever cannot reach the root. Otherwise each run of reversed zeroes doubles a positive integer bounded by $S$, and every reversed one divides $S$ by 3. Stop at $(1,0)$, verify the last-bit criterion, and recover $u-2^m r/q$. Any extra low zeroes correspond exactly to scaling. This gives an exhaustive finite procedure for **all odd numerators at any specified denominator**, implemented by `sieve.py`.

[P] There is even a uniform cutoff for each $b>1$. Write $L=\operatorname{ord}_b2$, $e_0=1+v_3(L)$ and $L_0=\operatorname{lcm}(2,L)$. For $e\le e_0$, $l\le L_0\le\varphi(b)$. For $e\ge e_0$ the period is $l=hL_0$, $h=3^{e-e_0}$. It runs through all $h$ lifts of each residue in the orbit at $3^{e_0}b$, by equality of orbit sizes. Each odd-sized progression of lifts has $(h-1)/2$ odd members plus the parity of its first member, so $k=k_0+L_0(h-1)/2$.

[P] For $h\ge9$, $k\le5l/9$, so $t$ is positive. Write the distinct odd states as $n_i/b$ in increasing order. With $J=\lceil b/3\rceil\le b/2$,
$$
 2^{l/9}<\frac{2^l}{3^k}
  =\prod_{i=1}^k\left(1+\frac b{3n_i}\right)
 \le\binom{k+J}J\le16^J(16/15)^k\le2^{2b+l/18}.
$$
[P] Here $512>2\cdot243$, $n_i\ge i$, the binomial probability of $J$ successes with parameter $1/16$ is at most one, and $(16/15)^{10}<2$. Hence $l<36b$ in every case, also for $h=1,3$. In particular $q<54b^2$ since $2\cdot3^{e-1}\mid l$ when $e>0$.

[P][C] For $1<b\le1000$ prime to 6 the cutoff and lifting procedure leave 2,166 denominators and 60,665 primitive shift orbits. Of these 2,340 pass $3^k=1\bmod b$. **Zero** have $\operatorname{den}(t)=b$. No bound on numerator, binary preperiod or exponent of 3 was used as an assumption. [H] Allowing arbitrary $b$ is a genuine remaining gap.

### 4.4 Whole cycles with denominators through 1,000

[P][C] The following finite certificate is independent of the fixed-point sieve. Orient edges by $\Phi$. For each $q$ and pure tail $-r/q$ list the possible next denominators $u=3^a\operatorname{den}(t)\le1000$ using (11). Keep only edges in directed cycles. The remaining edges are
$$
 \{1,3\}\longrightarrow\{1,3\}\ \text{(all four)},\qquad
 5\leftrightarrow7,\qquad 85\leftrightarrow315 .
$$
[P][C] Restrict each $(q,r)$ to compatible targets. At $315$ every retained $t$ is negative, so every point at $85$ must be negative by (11). It also needs $s\ge2$ to produce denominator $315$ from 35. Thus at $85$ discard $2r<q$ and $m<2$. There remain 27 tail states with $|t|\le14$.

[P] On these states use the integer rank $5m+h(q,r)$, where unlisted entries are zero.

[C]
~~~text
(q,r)     (1,0) (1,1) (3,2) (5,3) (7,4) (85,59) (85,72)
h             3    12     6     1     1      12       7
(q,r)     (315,233) (315,274) (315,137) (315,226) (315,113)
h                21        16        11         6         1
~~~

[P] Consider a transition to $(u,v)$ with $m,m'\ge2$ and put $D=m'-m$. Oddness forces $s\ge1$, and $s\ge2$ for $u=315$ or $2r<q$ (distinct low and high ones in the latter case). Write $b_0=\operatorname{den}(t)$, $U=t/3^s$ and $A=\mathbf1_{2v<u}/2-v/u$. The common value $\Phi(y)/2^m$ lies in both
$$
 \left[U-\frac{2^{-s}-3^{-s}}{1+\mathbf1_{2r>q}},U\right],
 \qquad 2^D(A,A+1/2).
$$
[P] The first interval uses (12), gaining a factor two on $B(u_{\rm prefix})$ when the top bit is zero. The second follows from the next top bit, with strict endpoints by oddness and $m'\ge2$. Multiplying (11) by $u3^s$ and reducing gives
$$
 (u/b_0)\operatorname{num}(t)+2^D v3^s\equiv0\bmod b_0.
$$
[P] If $D\le-6$ the rank drops automatically. If $D\ge15$, the next lower bound $2^D/630$ exceeds 15. If $s\ge24$ the first interval gives modulus at most $15\cdot2^{-24}$, forcing $D<-5$. [C] For $1\le s\le23$, $-5\le D\le14$ all 189 tuples passing these tests strictly decrease rank. Thus a cycle has some $m\le1$. The 23 odd seeds are the admissible $-r/q$ or $1-2r/q$ (the latter when $2r<q$), excluding $q=85$. Exact inverse iteration either leaves the admissible graph or returns to one of the six known points. `rank.py` checks every exit and return. This excludes any further cycle **contained** in the cap, even if its period or numerators were arbitrarily large.

### 4.5 Backward denominators and infinite orbits

[P] Let $y_i=\Phi^i(y_0)$ be infinite with rational $y_0$ and reduced denominators $q_i$. Set $H(y)=\log\max(1,|y|)$ in the ordinary absolute value. From (12), $l\le q_i$ and $2^{m_i}\le2q_i\max(1,|y_i|)$ give
$$
 H(y_{i+1})\le H(y_i)+4q_i-s_i .
$$
[P] Write $w_k(y)$ for the weight of the first $k$ digits. Then $w_k(y_i)\le s_i$ unless $m_i<k$. In this case the excess is at most $k$, chargeable to $q_i$ unless $q_i<k$. There are $O(2^k k^2)$ possible exceptional points because $|y_i|\le2^k$ and $q_i<k$. All iterates are distinct. Hence
$$
 5\sum_{i<N}q_i\ge\sum_{i<N}w_k(y_i)-H(y_0)-O(2^k k^3).
$$
[P] If the projected period at depth $k$ is $2^{e_k}$, each of the $e_k$ doubling levels contributes an unbiased bit over a full period. The average weight is at least $e_k/2$. First send $N$ to infinity with $k$ fixed, then $k$ to infinity. The mean denominator tends to infinity. For permanently doubling orbits, $e_k=k-O(1)$, and taking $k=\lfloor\log N-5\log\log N\rfloor$ gives a mean at least $(1/10-o(1))\log N$ by dropping the last incomplete period. [H] This does not assert monotonicity, termwise divergence in general, or forward denominator divergence.

[C][P] For each of 4,214 distinct reduced odd fractions in the stated box, `certify.c` either flags a candidate of period one or two or produces integers $m,i$ with $i\ge1$ satisfying
$$
 Q^{2^{i-1}}x\ne x\bmod2^m,\quad
 v_2(Q^{2^i}x-x)=m,\quad v_2(Q^{2^{i+1}}x-x)=m+1.
$$
[P] These give exact periods $2^i,2^{i+1},2^{i+2}$ at depths $m,m+1,m+2$, hence permanent doubling by (5). [C] The largest $m$ is 43 and largest $i$ is 14. Examples are $(15,4)$ for 3, $(5,1)$ for 5, $(11,1)$ for 7, $(6,2)$ for 9 and $(36,9)$ for 11. `orbits.py` rechecks each certificate at its own modulus and checks the other six by rational equalities. Multiplication by two preserves exact periods, giving precisely seven periodic integers in $1,\ldots,100$, all powers of two.

[C] Some initial traces, with arrows denoting applications of the indicated permutation.

| Start | Forward $Q$ | Backward $\Phi$ |
|---:|---|---|
|1|$-1/3\to1$|$-1/3\to1$|
|2|$-2/3\to2$|$-2/3\to2$|
|3|$-23/3\to-61\to-1507/2047$|$-5/9\to47/37\to1450783482797/614988506223$|
|5|$-13/3\to-27\to-41/7\to9049/5\to3445278403471/31$|$-7/9\to89/37\to-72177691553/614988506223$|
|7|$-1595/3\to-10191/7\to1184967607027/5$|$-19/27\to515531/242461$|

[C] `orbits.txt` records every rational including the first denominator over 7 forward and over 10,000 backward. These different caps keep large numerators manageable. Forward counts first exceeding the cap at steps 2 through 7 are $22,22,36,8,1,4$. Backward counts at steps 2 and 3 are 72 and 21. Both directions have seven exact returns at step 2. Forward computation waits for an actual repeated shortcut numerator over a common denominator. Inversion uses (11). Every edge is checked in reverse. A cap exit has no role in proving infinitude.

### 4.6 Finiteness with a fixed set of denominator primes

[P] **Theorem.** Fix a finite set $\mathcal S$ of odd primes. Only finitely many odd rational points belong to $Q$-cycles of any length all of whose denominators are supported on $\mathcal S$.

[R] The proof uses counted synchronization. The oriented-pair method and the idea of selecting a lift with a larger odd count are indebted to [the account of Duran and Leen and the seed argument in `rStation paper 19`, sections 2 and 6](https://rstation.ai/problems/collatz/papers/19). We give a qualitative proof for the precise application here without importing a numerical rate.

[P] **Lattice lemma.** For fixed integer $M\ge1$, the number of $T$-periodic points in $\{n/b:0\le n<Mb\}$ is $o(b)$ as $b\to\infty$ through integers coprime to 6. We first prove the synchronization input.

[P] Start with Haar $X\in\mathbb Z_2$ and $Y=3^k X+D$ for $k\ge0$ and integer $D$. Iterate simultaneously, exchanging the labels as needed to keep $k\ge0$. Write $\alpha,\beta$ for the two parities. The new parameters are
$$
 k'=k+\beta-\alpha,\qquad D'=(3^\beta D+\beta-3^{k'}\alpha)/2.
$$
[P] If $k'=-1$, exchange the labels and use $k'=1,D'=(1-3D)/2$. The new base variable is Haar conditional on each past parity history because deleting the exposed bit leaves a uniform tail and the remaining affine slope is odd. Absorb at $(0,0)$, which records equality of the two affine branches, including their relative odd counts.

[P] Set $Z=\sqrt{|D|/3^k}$. From the update and $\sqrt{a+b}\le\sqrt a+\sqrt b$,
$$
 \mathbb E(Z'\mid k,D)\le\lambda Z+1,\qquad
 \lambda=(1+\sqrt3)/(2\sqrt2)<1 .
$$
[P] The coefficient before averaging is at most $\sqrt{3^\alpha/2}$ even at a swap. Observe the chain just after each odd-$D$ transition. While $D$ is even, $k$ is unchanged. For $k\ge1$ put $h=v_2(3^k-1)=O(\log(k+2))$. Below $h$ the valuation of a nonzero even $D$ drops by one. At or above $h$, including $D=0$, the two choices differ by $(3^k-1)/2$ when $D=0$ and in general by $D-(3^k-1)/2$, of valuation $h-1$. Thus with probability at least half the valuation drops below $h$. The mean waiting time is at most $h+2$. For $k=0$, a nonzero even $D$ loses one valuation per step with exact mean contraction $\lambda$. Retaining the first contraction and summing later expected increases up to the next observation gives
$$
 \mathbb E Z_{\rm next}\le\lambda Z+O(\log(k+2)).
$$
[P] One may first stop at a bounded time and use nonnegativity to pass to the limit. At observation times $k$ moves by $\pm1$ equiprobably when positive and to 1 at zero, except for absorption.

[P] Choose a fixed large $A$ with $\lambda(A/(A-1))^3<1$. The function $V=\ln(A+k)+Z/(A+k)^3$ has negative drift outside a finite set. For $k>0$ the drift is at most
$$
 -1/(2(A+k)^2)-cZ/(A+k)^3+O(\log(k+2)/(A+k)^3)
$$
for some $c>0$, by averaging the two logarithms. At zero the logarithmic increase is bounded and the drift is negative for large $Z$. A nonnegative supermartingale stopped on entering the finite set converges almost surely. On failure to enter, the path would then be confined to a finite sublevel set.

[P] From every state there is a positive-probability finite path to absorption. Force decreases until $k=0$. Halve even offsets using $\alpha=0$, then for odd $D$ choose the orientation giving $k'=1,D'=(3|D|+1)/2$. Halve until odd, then take $\alpha=1$ to return to zero exponent with offset $(\operatorname{oddpart}(D')-1)/2<|D|$. Iteration terminates. A path cannot stay forever in a fixed finite set without absorption, by a uniform positive chance in bounded time. This excludes finite trapping, and repeated returns to the drift set give absorption almost surely by the same finite-trial argument.

[P] For the lattice lemma choose a representative $X=n/b$ with **maximal** odd count for each distinct image under $T^a$ of the indicated finite grid. Choose $j\in\{0,1,2\}$ with $3\mid n+bj$. Then $Y=(X+j)/3$ lies in the same grid. The starting relation $X=3Y-j$ has exponent one. If counted absorption occurs by time $a$, $Y$ reaches the same endpoint with one more odd step, contradicting maximality. For fixed $a$, uniform $n$ in the grid makes $(j,Y\bmod2^a)$ asymptotically uniform, by counting modulo $3\cdot2^a$. The fraction of possible representatives therefore tends to zero as first $b$ and then $a$ tend to infinity. The iterate is injective on periodic points, proving the lemma.

[P] **Bounding denominators.** For $q$ supported on $\mathcal S$, $l=\operatorname{ord}_q2\gg_{\mathcal S}q$ as $q\to\infty$. Indeed for each $p^a\Vert q$ the order is divisible by $p^{\max(0,a-v_p(2^{p-1}-1))}$ by binomial lifting, and these powers are coprime. The $l$ shift residues are a positive fraction of the $q$-grid, invariant under doubling modulo one. Their proportion $k/l$ of odd numerators tends to $1/2$. To see this, the digit is one exactly when the next normalized residue is above $1/2$. Average any fixed nonzero Fourier mode over the first $J$ doublings. On the whole grid the average has mean square $1/J$ once the frequencies are distinct modulo $q$. Cauchy–Schwarz on the orbit and then $J\to\infty$ give uniform distribution by the Fourier criterion.

[P] Suppose there were cycles with unbounded maximal denominator $q$, attained at $y$. The $T$-cycle coded by its periodic tail has denominator $b$ prime to 3 dividing the denominator of $\Phi(y)$, so $b\le q$. We have $l\gg_{\mathcal S}q$ and $k\le5l/9$ eventually. By the product bound in §4.3 the positive cycle forces $b\to\infty$ (for $b=1$ the same binomial argument gives $2^{l/9}<k+1$, forcing bounded $l$). For fixed $M$ only $o(b)$ distinct states lie below $M$ by the lemma. If $a=o(b)$ of these are odd, their contribution to $\ln\prod(1+b/(3n_i))$ is at most $\ln\binom{a+\lceil b/3\rceil}a=o(b)$ by the elementary factorial bound. The remaining contribution is at most $l/(3M)$. This contradicts the lower bound $l(\ln2)/9$ for sufficiently large fixed $M$.

[P] **Bounding numerators.** With denominators bounded, suppose the maximum real modulus on odd cycles tends to infinity at $x=\Phi(y)$ with $y=\Phi(z)$. By (12) there is a uniform $C$ with $|\Phi(v)|\le C2^{-s_v}|v|$ for $m_v>0$, and bounded output for $m_v=0$. Hence $|y|\ge |x|/C$, $|z|\ge|x|/C^2$, and both prefix weights $s_y,s_z$ are bounded by maximality of $|x|$. Their preperiods go to infinity. Along a convergent 2-adic subsequence both limits are odd positive integers since their binary supports have bounded cardinality. Continuity would send the first to the second by $Q$, impossible by §4.2. This proves finiteness for the whole prime support, with no period restriction.

## 5. The polynomial comparison and Boolean complexity

### 5.1 Two different rules over $\mathbb F_2[[t]]$

[P] Write $Sx=(x-x_0)/t$. The conditional polynomial shortcut, denoted **CF**, is $Sx+x_0x$. This is $x/t$ on evens and $((1+t)x+1)/t$ on odds. In packed bits it is a right shift XOR the original word only when odd. Its first two corrections are $f_1=x_0$ and $f_2=x_0+x_1+x_0x_1$. It is nonlinear already at depth three. Carry-free addition alone does not remove the branch selection.

[P] The two sections are $Q$ and $Q\circ((1+t)y+1)$. Translation contributes only a root signature and multiplication by $1+t$ has only the depth-one signature, by its sections differing by 1. Thus $s_j$ begins $0,1,1,0,0,\ldots$ with zero tail. There are exactly two fixed residues at every positive depth by the absence of fixed odd words at depth two. The analogue of (5) is $l+\sum_{u\in B}\operatorname{wt}(u)\bmod2$ since a translation has zero depth-one signature. Three consecutive doublings starting at even length are impossible. Together with §2 this gives
$$
 n/3<2^{e(n)},\qquad e(n)\le 2n/3+1,\qquad c(Q_n)\ge 2^{n/3-1}.
$$
[R] The stronger $e(n)\le n/2+O(\log^*n)$ is proved by the binomial-time recursion in Theorem 134.4 of `peak-extremes-and-parity-dynamics.md`. [P] Equation (3) with the polynomial switch test is an exact all-depth order and spectrum algorithm. [H] No scalar closed form for the conditional rule's order is established here.

[P] For clarity **Lin** denotes the distinct linear rule $S+I$. Its parity matrix is lower triangular Pascal modulo two, $P_{ji}=\binom ji\bmod2$. Since $\sum_k\binom jk\binom ki=\binom ji2^{j-i}$, $P^2=I$. The square-zero difference $P-I$ has rank at most $\lfloor n/2\rfloor$, and the odd rows against their immediately preceding even columns give that many pivots. Thus there are $2^{\lceil n/2\rceil}$ fixed words and $(2^n-2^{\lceil n/2\rceil})/2$ pairs, with order 2 for $n\ge2$, order 1 at depth one. Only depth two has negative sign. Its correction has $2^{\operatorname{wt}(j)}-1$ linear terms by factoring $(1+t)^j$ in characteristic two, Walsh maximum $2^j$ and zero nonlinearity. This comparison makes the choice of polynomial law explicit.

### 5.2 Exact degrees

[P] Assign degree $-1$ to zero for tabulation. The following formulas apply to the correction on $j\ge1$ variables. The full output bit has degree $\max(1,\deg f_j)$.

| Map | $\deg f_j$ |
|---|---|
| $3x+1,\ 3x+5$ | $-1$ at 1, otherwise $j$ |
| $3x-1$ | $\max(1,j-1)$ |
| $5x+1$ | $j$ |
| CF | $j-\max\{r\ge0:2^r+r\le j\}$ |
| Lin | 1 |

[P] Equation (4) proves the full-degree cases. For $3x-1$ the first corrections are $x_0,x_0+x_1$. At $j\ge3$ omit variable 1. The two sections over inputs $4y,4y+1$ are $Q(y),Q(9y+1)$. At depth $j-2\ge1$ their coding signatures cancel, leaving affine signature $1+(9-1)/2=1\bmod2$. This proves the codimension-one coefficient.

[P] **General degree control.** If $d=1\bmod4$, the degree is $j$ at $j\ge2$ with $f_1=(c\bmod2)x_0$. If $d=3\bmod4$, put $b=(q-1)/2\bmod2$, $s=1-2b$, and
$$
 J=\min(v_2(q-s)+1,v_2(q+d-s+1)),\qquad
 g_j=f_j\oplus b\bigoplus_{i<j}F^{\rm bit}_i .
$$
[P] The model $(s,-1)$ has identity code for $s=1$ and Gray code $F^{\rm bit}_j=x_j\oplus x_{j-1}$ for $s=-1$, with $x_{-1}=0$. Indeed the latter odd step complements the shifted tail, leaving successive XORs unchanged above its first digit. These are the two cases $J=\infty$. Otherwise $J\ge2$, $g_j=0$ before $J$ and
$$
 g_J=x_0(\alpha+\beta x_1),\qquad
 \alpha=(q+d-s+1)/2^J\bmod2,\qquad
 \beta=(q-s)/2^{J-1}\bmod2.
$$
[P] This follows by comparing the two shortcuts on odd inputs. Their difference divided by $2^{J-1}$ is $\alpha+\beta x_1\bmod2$ and all earlier bits agree, so the first differing bit is transported unchanged by triangularity. At least one coefficient is nonzero. By (1) the Boolean derivative of $f_{j+1}$ in $x_j$ is $c+bK_j+f_j\bmod2$. Since $c=b\bmod2$, $D_{x_j}g_{j+1}=g_j$. Also $f_j=g_j\oplus b(x_{j-1}\oplus g_{j-1})$. Hence from $J$ onward $\deg f_j=\deg g_j$, since the first nonzero $g_J$ is independent of $x_{J-1}$ (if $J=2$ then $\beta=0$) and the degree then grows at least one per step. Thus $1\le j-\deg f_j\le J-1-\beta$ is nonincreasing, eventually constant. This supplies a general bound and an exact derivative recursion without assuming a universal constant deficiency.

[P] **Conditional polynomial degree.** We reproduce the covering argument of Theorem 134.5. By (2) in characteristic two, $\Phi(w)=\sum_i t^i w_i(1+t)^{-1-\operatorname{wt}(w_{<i})}$. The summand factors as
$$
 t^i w_i(1+t)^{-1}\prod_{a<i}\left(1+w_a\,t/(1+t)\right).
$$
[P] In output $J$ a term with largest input $i$ therefore has degree at most $1+J-i$, with every possible choice at equality appearing once. Write $\Phi(w)_j=w_j+h_j(w_{<j})$. For a monomial of $f_j$ missing the variable set $D$, change variables $x=\Phi(w)$ in the subset sum. Its coefficient is
$$
 \sum_{w<2^j}h_j(w)\prod_{a\in D}(1+\Phi(w)_a)\pmod2 .
$$
[P] A surviving product covers all $j$ variables using at most $|D|+1$ distinct outputs. Order selected nonconstant terms by decreasing largest input $i_l$ and call the cumulative degree $L_h$. Then $i_l\ge j-1-L_{l-1}$, because larger indices require previous terms, and the first $h$ output indices sum to at most $hj-h(h-1)/2$. Hence
$$
 L_h\le 2h-h(h-1)/2+\sum_{l=1}^h L_{l-1}\le U_h=2^h+h-1
$$
by induction from zero. So $j\le U_{|D|+1}$. At $j=U_{r+1}$ take the $r$ highest variables missing. Equality forces every intermediate equality, hence outputs $j+1-l$, largest inputs $j-1-U_{l-1}$ and disjoint consecutive blocks $[j-U_l,j-U_{l-1})$. Each term exists uniquely at equality, giving coefficient one. Between endpoints the full bit at $j+1$ comes by substituting $x_{i+1}+x_0x_i$ into the preceding full bit, raising degree by at most one because the nonlinear terms share $x_0$. Working back from the right endpoint gives the matching degree, with $j=1$ direct.

### 5.3 Walsh cancellation and monomial counts

[P] Use the unnormalized Walsh transform $W_f(a)=\sum_x(-1)^{f(x)+a\cdot x}$. Then
$$
 \operatorname{NL}(f)=2^{j-1}-\tfrac12\max_a|W_f(a)|,\quad
 \sum_a W_f(a)^2=2^{2j},\quad W_f(0)=2^j-2\operatorname{wt}(f).
$$
[P] These follow by optimizing the affine constant and by orthogonality. Adjoining the diagonal bit doubles both nonlinearity and maximum modulus. The vector permutation itself has a linear lowest component. Also $W_{f_j^+}(0)+W_{f_j^-}(0)=2$ for the two tripling signs by pairing nonzero $x$ with $2^j-x$ and applying the high-bit flip. Monomial count is the number of nonzero subset-transform coefficients, and its ratio to $2^j$ is the monomial density.

[R][P] The following argument follows §170.1 cited above. Uniformly over masks, the four integer corrections satisfy
$$
 2^{-j}\max_a |W_{f_j}(a)|\ll j^{-\delta},\quad
 \delta=-\tfrac14\log(\sqrt{2+\sqrt2}/2)>0.
$$
[P] For CF one can take $\delta=1/4$. Thus all five nonlinear laws have $\operatorname{NL}=2^{j-1}(1-o(1))$ and weight $2^{j-1}(1+o(1))$. No asymptotic for monomial density is inferred from these facts.

[P] Append the diagonal bit and include it in the input mask so normalized correlation is unchanged. Split into $s$ low and $r=j+1-s$ high bits. By (1) the high output sign is $H(C+q^K y)$ on the high input $y$, where $H$ changes sign on a top-bit translation, $K\sim\operatorname{Bin}(s,1/2)$ by bijectivity, and $C$ may depend on $K$. The maximal binomial mass modulo $L$ is at most $1/L$ plus twice the central mass, by bounding oscillations in consecutive length-$L$ blocks by total variation. The central mass is $O(s^{-1/2})$ by the Wallis product. For integers choose $M=2^r\asymp\sqrt j$. The order of 3 or 5 is $M/4$ for $r\ge3$, hence each slope has probability $O(1/M)$.

[P] Use normalized cyclic Fourier coefficients on $\mathbb Z/M$. Only odd frequencies occur for $H$. For a high Walsh mask $\chi$, correlation after removing the low phases is bounded by
$$
 \sum_{a\ {\rm odd}}|\widehat\chi(a)|\,\mathbb E|\widehat H(aq^{-K})|
 \ll M^{-1/2}\|\widehat\chi\|_1
$$
by distinct frequencies as the slope varies and Parseval. Factoring over digits gives factors $|\cos(\pi a/2^i)|$ or $|\sin(\pi a/2^i)|$. At the next binary refinement of a frequency fraction $x$ the two child weights have squared sum one. Their respective sums of next-generation weights are $\sqrt{1+\sin(\pi x/2)}$ and $\sqrt{1+\cos(\pi x/2)}$. Cauchy–Schwarz thus bounds each two-level sum by $\sqrt{2+\sqrt2}$. A leftover level costs $\sqrt2$. This proves the asserted decay.

[P] For CF take $s=\lfloor j/2\rfloor$. The input Walsh character is already additive. Distinct inverse slopes give distinct transformed characters since multiplying a nonzero difference by a monomial can expose its leading term at the tested top bit. The order of $1+t$ modulo $t^r$ is $2^{\lceil\log r\rceil}$ by repeated squaring. The binomial estimate and Parseval give average squared coefficient $O(j^{-1/2})$ and hence the result.

## 6. Scope and reproducibility

[P] A positive input missing 1 gives a code avoiding the tail $Q(1)$ at every shift, with inverse a positive integer. The current statistics constrain the coding map on whole levels or special self-coincidences. They supply no contradiction for that particular code. In particular even 3, which reaches 1 under the shortcut, has an infinite orbit under the coding map.

| Proposed inference | Verdict and test |
|---|---|
| A sign quotient gives the top coefficient | [P][C] False at depth 4 for $3x+1$. |
| Negating the shortcut conjugates the parity permutations | [P][C] False modulo 4. The minus shortcut has cycles of lengths 3 and 11 at 5 and 17. |
| The eventual sign or high degree forces convergence | [C] The same eventual negative sign occurs for $3x+5$ and $5x+1$, with cycles from 187 and from 13 and 17 respectively. |
| Removing integer carries gives a linear code | [P][C] The branch product survives in CF. Lin has a different even rule. |
| Bounded changes preserve the target dynamics | [C] Replacing 1 by 7 at 5 and 11 alone yields $5,11,20,10,5$. |
| A fixed residue must extend forever | [P][C] At depth two 1 is fixed, but neither child survives. |
| Zero dimension gives countability | [P] An arbitrary choice of bits only at square positions gives a continuum-sized set of dimension zero by the level cover. |

[H] The main remaining questions are extension of odd prefixes outside the two known rays, removal of all denominator restrictions, and the exact deterministic cycle-count asymptotic. The periodicity conjecture for the shortcut is logically separate from the finite-period classification for the coding permutation.

[C] Run `bash replay.sh` in the accompanying directory. It compiles the two C11 programs with warnings as errors and enforces the virtual-memory and individual time limits. The census uses the one-step recursion for the code and the triangular lift from (1), checks triangular projection, traverses parent cycles, lifts their histograms with (3), and independently counts fixed points by direct traversal through depth 26 in `fixed.txt`. The Boolean pass uses XOR subset butterflies and signed integer Hadamard butterflies. The largest array pair occupies 96 MiB. Integer transforms have absolute values at most $2^{18}$ and their energy uses 64 bits. The orbit certificate uses unsigned arithmetic modulo $2^{64}$ with eight-bit shortcut blocks. Truncation there is intentional, and all reported witnesses are rechecked with Python integers at the requisite precision.

[C] `audit.py` recomputes small permutations, inverse relations, cycles, next-lift tests, signs, control examples, representative general parameters, direct Boolean sums, ratio identities, fixed states and random-tree moments. `local.py` checks finite weighted collision shells, affine holes, binomial inequalities and the $5,17$ lifts. `arithmetic.py` checks rational tails, branch updates and maximal representatives on finite lattices. `sieve.py` and `rank.py` implement the two infinite-height reductions. `certificates.txt` gives numerator, denominator, period flag, depth and exponent. A zero flag means permanent doubling. `orbits.txt` contains both directions for the 100 integers. Hashes check exact regenerated data, and the report checker compares both appendices. Finite tests verify instances and certificates. Infinite statements rely on the arguments above. There is no proof-assistant certification.

## Appendix A. Complete cycle spectra

[C] Each row ends with the counts for lengths $1,2,4,\ldots,2^e$ in order. The maximum length equals the order. CF is the conditional polynomial map and Lin is the Pascal comparison.

~~~text
map n fixed cycles e order sign histogram[0..e]
3+1 1 2 2 0 1 + 2
3+1 2 4 4 0 1 + 4
3+1 3 6 7 1 2 - 6 1
3+1 4 10 13 1 2 - 10 3
3+1 5 16 23 2 4 - 16 6 1
3+1 6 22 39 2 4 - 22 13 4
3+1 7 30 63 3 8 - 30 23 7 3
3+1 8 44 105 4 16 - 44 40 15 3 3
3+1 9 58 165 5 32 - 58 61 33 7 3 3
3+1 10 68 253 6 64 - 68 96 57 21 5 3 3
3+1 11 80 377 7 128 - 80 136 94 39 17 5 3 3
3+1 12 96 565 8 256 - 96 184 164 62 33 15 5 3 3
3+1 13 122 833 9 512 - 122 237 243 122 57 26 15 5 3 3
3+1 14 144 1217 10 1024 - 144 300 354 220 107 40 26 15 5 3 3
3+1 15 162 1759 11 2048 - 162 381 483 373 191 80 37 26 15 5 3 3
3+1 16 182 2523 12 4096 - 182 477 662 559 328 158 68 37 26 15 5 3 3
3+1 17 200 3575 13 8192 - 200 568 904 795 535 289 129 66 37 26 15 5 3 3
3+1 18 212 5035 14 16384 - 212 672 1209 1103 847 481 234 122 66 37 26 15 5 3 3
3+1 19 228 7023 15 32768 - 228 758 1584 1504 1279 788 386 221 120 66 37 26 15 5 3 3
3+1 20 254 9775 16 65536 - 254 853 2008 2077 1843 1233 667 354 211 120 66 37 26 15 5 3 3
3+1 21 286 13577 17 131072 - 286 961 2474 2889 2599 1892 1066 586 338 211 120 66 37 26 15 5 3 3
3+1 22 324 18827 18 262144 - 324 1076 3003 3933 3674 2837 1681 916 568 329 211 120 66 37 26 15 5 3 3
3+1 23 360 26003 19 524288 - 360 1214 3583 5188 5138 4253 2573 1456 879 544 329 211 120 66 37 26 15 5 3 3
3+1 24 398 35841 20 1048576 - 398 1379 4249 6667 7103 6200 4060 2228 1363 837 542 329 211 120 66 37 26 15 5 3 3
3-1 1 2 2 0 1 + 2
3-1 2 2 3 1 2 - 2 1
3-1 3 2 4 2 4 + 2 1 1
3-1 4 2 6 2 4 + 2 1 3
3-1 5 2 10 2 4 + 2 1 7
3-1 6 2 16 3 8 + 2 1 11 2
3-1 7 2 28 3 8 + 2 1 19 6
3-1 8 2 48 4 16 + 2 1 31 12 2
3-1 9 2 82 4 16 + 2 1 49 21 9
3-1 10 2 136 5 32 + 2 1 67 46 16 4
3-1 11 2 222 6 64 + 2 1 91 84 29 13 2
3-1 12 2 344 7 128 + 2 1 115 128 59 30 7 2
3-1 13 2 528 8 256 + 2 1 155 174 114 50 25 5 2
3-1 14 2 794 9 512 + 2 1 195 244 199 79 46 21 5 2
3-1 15 2 1174 10 1024 + 2 1 243 324 315 145 79 39 19 5 2
3-1 16 2 1716 11 2048 + 2 1 297 425 469 246 154 61 35 19 5 2
3-1 17 2 2468 12 4096 + 2 1 367 556 648 401 251 127 54 35 19 5 2
3-1 18 2 3526 13 8192 + 2 1 453 721 878 624 394 236 103 53 35 19 5 2
3-1 19 2 4986 14 16384 + 2 1 547 924 1191 931 595 388 193 100 53 35 19 5 2
3-1 20 2 7010 15 32768 + 2 1 649 1163 1610 1327 946 581 346 171 100 53 35 19 5 2
3-1 21 2 9812 16 65536 + 2 1 765 1459 2127 1880 1458 892 546 299 169 100 53 35 19 5 2
3-1 22 2 13674 17 131072 + 2 1 885 1783 2825 2633 2163 1364 880 469 286 169 100 53 35 19 5 2
3+5 1 2 2 0 1 + 2
3+5 2 4 4 0 1 + 4
3+5 3 6 7 1 2 - 6 1
3+5 4 8 11 2 4 - 8 2 1
3+5 5 8 17 2 4 - 8 6 3
3+5 6 8 25 3 8 - 8 10 5 2
3+5 7 8 39 3 8 - 8 14 11 6
3+5 8 8 61 4 16 - 8 20 18 13 2
3+5 9 8 95 4 16 - 8 24 30 24 9
3+5 10 8 149 5 32 - 8 32 42 40 25 2
3+5 11 8 229 6 64 - 8 44 54 59 53 9 2
3+5 12 8 335 7 128 - 8 52 68 86 81 30 8 2
3+5 13 8 487 8 256 - 8 60 84 124 119 61 21 8 2
3+5 14 8 689 9 512 - 8 64 108 165 160 113 40 21 8 2
3+5 15 8 973 10 1024 - 8 68 134 215 214 196 71 36 21 8 2
3+5 16 8 1347 11 2048 - 8 72 158 272 285 279 149 57 36 21 8 2
3+5 17 8 1865 12 4096 - 8 78 189 347 357 388 273 103 55 36 21 8 2
3+5 18 8 2577 13 8192 - 8 78 219 446 464 530 425 189 96 55 36 21 8 2
3+5 19 8 3559 14 16384 - 8 78 249 579 618 680 649 321 159 96 55 36 21 8 2
3+5 20 8 4883 15 32768 - 8 78 275 722 826 891 910 550 247 158 96 55 36 21 8 2
3+5 21 8 6727 16 65536 - 8 78 305 871 1104 1209 1255 871 422 228 158 96 55 36 21 8 2
3+5 22 8 9275 17 131072 - 8 78 337 1015 1466 1636 1737 1344 692 358 228 158 96 55 36 21 8 2
5+1 1 2 2 0 1 + 2
5+1 2 2 3 1 2 - 2 1
5+1 3 2 5 1 2 - 2 3
5+1 4 2 9 1 2 - 2 7
5+1 5 2 15 2 4 - 2 11 2
5+1 6 2 23 3 8 - 2 15 4 2
5+1 7 2 35 4 16 - 2 23 4 4 2
5+1 8 2 51 5 32 - 2 31 8 4 4 2
5+1 9 2 71 6 64 - 2 39 12 8 4 4 2
5+1 10 2 95 7 128 - 2 47 16 12 8 4 4 2
5+1 11 2 125 8 256 - 2 59 18 16 12 8 4 4 2
5+1 12 2 165 9 512 - 2 79 20 18 16 12 8 4 4 2
5+1 13 2 211 10 1024 - 2 91 34 20 18 16 12 8 4 4 2
5+1 14 2 265 11 2048 - 2 107 38 34 20 18 16 12 8 4 4 2
5+1 15 2 327 12 4096 - 2 123 46 38 34 20 18 16 12 8 4 4 2
5+1 16 2 397 13 8192 - 2 139 54 46 38 34 20 18 16 12 8 4 4 2
5+1 17 2 475 14 16384 - 2 155 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 18 2 561 15 32768 - 2 171 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 19 2 655 16 65536 - 2 187 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 20 2 763 17 131072 - 2 215 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 21 2 885 18 262144 - 2 243 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 22 2 1015 19 524288 - 2 259 114 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
CF 1 2 2 0 1 + 2
CF 2 2 3 1 2 - 2 1
CF 3 2 5 1 2 - 2 3
CF 4 2 8 2 4 + 2 5 1
CF 5 2 14 2 4 + 2 9 3
CF 6 2 22 3 8 + 2 13 5 2
CF 7 2 34 4 16 + 2 17 11 2 2
CF 8 2 54 4 16 + 2 21 21 4 6
CF 9 2 86 5 32 + 2 29 37 6 8 4
CF 10 2 138 5 32 + 2 37 57 18 12 12
CF 11 2 214 6 64 + 2 45 83 33 25 22 4
CF 12 2 330 6 64 + 2 49 123 50 50 40 16
CF 13 2 506 7 128 + 2 57 165 89 87 62 36 8
CF 14 2 778 8 256 + 2 65 213 139 153 116 65 19 6
CF 15 2 1220 8 256 + 2 73 285 221 237 206 130 46 20
CF 16 2 1922 9 512 + 2 81 367 346 343 383 258 82 56 4
CF 17 2 3034 9 512 + 2 97 487 486 529 643 472 182 106 30
CF 18 2 4742 10 1024 + 2 113 625 685 807 1018 831 353 210 86 12
CF 19 2 7450 10 1024 + 2 133 787 951 1253 1557 1392 720 418 171 66
CF 20 2 11602 11 2048 + 2 149 983 1251 1864 2355 2210 1404 841 347 182 14
CF 21 2 18072 11 2048 + 2 171 1242 1674 2697 3489 3401 2544 1664 720 364 104
CF 22 2 28092 12 4096 + 2 183 1520 2184 3841 4982 5325 4331 3161 1485 758 294 26
Lin 1 2 2 0 1 + 2
Lin 2 2 3 1 2 - 2 1
Lin 3 4 6 1 2 + 4 2
Lin 4 4 10 1 2 + 4 6
Lin 5 8 20 1 2 + 8 12
Lin 6 8 36 1 2 + 8 28
Lin 7 16 72 1 2 + 16 56
Lin 8 16 136 1 2 + 16 120
Lin 9 32 272 1 2 + 32 240
Lin 10 32 528 1 2 + 32 496
Lin 11 64 1056 1 2 + 64 992
Lin 12 64 2080 1 2 + 64 2016
Lin 13 128 4160 1 2 + 128 4032
Lin 14 128 8256 1 2 + 128 8128
Lin 15 256 16512 1 2 + 256 16256
Lin 16 256 32896 1 2 + 256 32640
Lin 17 512 65792 1 2 + 512 65280
Lin 18 512 131328 1 2 + 512 130816
Lin 19 1024 262656 1 2 + 1024 261632
Lin 20 1024 524800 1 2 + 1024 523776
Lin 21 2048 1049600 1 2 + 2048 1047552
Lin 22 2048 2098176 1 2 + 2048 2096128
~~~

## Appendix B. Complete Boolean calculations

[C] Each row concerns the correction $f_j$. Terms count nonzero squarefree monomials. Divide by $2^j$ for density. The last two columns are the largest absolute unnormalized Walsh coefficient and the distance to the nearest affine function.

~~~text
map j weight degree terms maxAbsWalsh NL
3+1 1 0 -1 0 2 0
3+1 2 1 2 2 2 1
3+1 3 1 3 4 6 1
3+1 4 5 4 8 6 5
3+1 5 9 5 16 14 9
3+1 6 23 6 32 18 23
3+1 7 47 7 68 38 45
3+1 8 111 8 132 58 99
3+1 9 241 9 262 90 211
3+1 10 505 10 536 142 441
3+1 11 1005 11 1024 222 913
3+1 12 2027 12 2070 378 1859
3+1 13 4039 13 4088 694 3749
3+1 14 8103 14 8264 1110 7637
3+1 15 16243 15 16358 1850 15459
3+1 16 32587 16 32760 3162 31187
3+1 17 65359 17 65536 4958 63057
3+1 18 130787 18 130814 8018 127063
3-1 1 1 1 1 2 0
3-1 2 2 1 2 4 0
3-1 3 6 2 5 4 2
3-1 4 10 3 10 8 4
3-1 5 22 4 19 12 10
3-1 6 40 5 34 20 22
3-1 7 80 6 67 40 44
3-1 8 144 7 134 60 98
3-1 9 270 8 259 88 212
3-1 10 518 9 524 132 446
3-1 11 1042 10 1051 212 918
3-1 12 2068 11 2082 384 1856
3-1 13 4152 12 4129 700 3746
3-1 14 8280 13 8168 1116 7634
3-1 15 16524 14 16377 1836 15466
3-1 16 32948 15 32774 3148 31194
3-1 17 65712 16 65605 4944 63064
3-1 18 131356 17 131026 8076 127034
3+5 1 0 -1 0 2 0
3+5 2 1 2 1 2 1
3+5 3 3 3 5 6 1
3+5 4 7 4 8 6 5
3+5 5 17 5 17 10 11
3+5 6 37 6 33 18 23
3+5 7 67 7 66 38 45
3+5 8 131 8 137 58 99
3+5 9 259 9 273 78 217
3+5 10 521 10 518 126 449
3+5 11 1039 11 1021 170 939
3+5 12 2081 12 1991 258 1919
3+5 13 4127 13 3982 442 3875
3+5 14 8205 14 8039 630 7877
3+5 15 16377 15 16195 1066 15851
3+5 16 32799 16 32608 2098 31719
3+5 17 65637 17 65507 2910 64081
3+5 18 131365 18 131035 4834 128655
5+1 1 1 1 1 2 0
5+1 2 1 2 2 2 1
5+1 3 3 3 3 6 1
5+1 4 5 4 6 6 5
5+1 5 15 5 11 10 11
5+1 6 29 6 28 22 21
5+1 7 61 7 61 26 51
5+1 8 125 8 124 50 103
5+1 9 275 9 249 74 219
5+1 10 519 10 512 122 451
5+1 11 1011 11 1047 154 947
5+1 12 2029 12 2108 242 1927
5+1 13 4093 13 4159 398 3897
5+1 14 8179 14 8304 634 7875
5+1 15 16335 15 16561 814 15977
5+1 16 32723 16 32932 1346 32095
5+1 17 65461 17 65703 2078 64497
5+1 18 130981 18 131354 3810 129167
CF 1 1 1 1 2 0
CF 2 3 2 3 2 1
CF 3 6 2 5 4 2
CF 4 12 3 11 8 4
CF 5 20 4 17 12 10
CF 6 38 4 27 20 22
CF 7 72 5 49 32 48
CF 8 140 6 91 64 96
CF 9 264 7 173 112 200
CF 10 508 8 319 208 408
CF 11 1016 8 617 392 828
CF 12 2044 9 1135 696 1700
CF 13 4072 10 2281 1360 3416
CF 14 8172 11 4427 2376 7004
CF 15 16368 12 8857 4736 14016
CF 16 32760 13 17527 8544 28496
CF 17 65552 14 35529 16640 57216
CF 18 131112 15 70971 30896 115624
Lin 1 1 1 1 2 0
Lin 2 2 1 1 4 0
Lin 3 4 1 3 8 0
Lin 4 8 1 1 16 0
Lin 5 16 1 3 32 0
Lin 6 32 1 3 64 0
Lin 7 64 1 7 128 0
Lin 8 128 1 1 256 0
Lin 9 256 1 3 512 0
Lin 10 512 1 3 1024 0
Lin 11 1024 1 7 2048 0
Lin 12 2048 1 3 4096 0
Lin 13 4096 1 7 8192 0
Lin 14 8192 1 7 16384 0
Lin 15 16384 1 15 32768 0
Lin 16 32768 1 1 65536 0
Lin 17 65536 1 3 131072 0
Lin 18 131072 1 3 262144 0
~~~
