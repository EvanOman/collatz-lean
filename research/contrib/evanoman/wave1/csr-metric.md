# The zero count controls the CSR metric mean

**Scope.** A paper argument for [CSR, Theorem 5](../../../theorems/csr-continuation-equidistribution.md), not a Lean result. This is about an average majorant, not the value at a prescribed frequency. It does not settle any orbit.

Let $1\le K\le L$, $3^K>2^L$, $\lambda=\log_2 3$, $\alpha=1/\lambda$ and $r=L-K$. Let $E_K$ be the words with $K$ ones for which every nonempty prefix of length $s$ has $k_s>\alpha s$ ones. Take $J^*\ge K/2+2$ integral, $M=3^{J^*}$, and average over the **integers** $0\le\eta<M$. If $J^*<K$, the full majorant need not be periodic modulo $M$.

**All-slice estimate.** The odd-free majorant of CSR satisfies

$$
2^{-r-1}\le \overline U_K:=\frac1M\sum_{\eta=0}^{M-1}U_K(\eta)
\le \min\{1,100(r+1)^{3/2}\exp(-0.014r)\}.
$$

The lower bound improves to $2^{-r}$ for $J^*\ge K$. Thus the mean is $\exp(-\Theta(r))$ as $r\to\infty$, uniformly in the slice. Markov bounds the fraction with $U_K>e^{-0.007r}$ by $\min\{1,100(r+1)^{3/2}e^{-0.007r}\}$. For $r=0$ the only word is all ones and $U_K\equiv1$.

## Windows and conditioning

Number positions and ones from zero. Write $i_j$ for the position of one $j$. Admissibility means $i_j\le B(j)=\lfloor\lambda j\rfloor$: check the prefixes immediately before each one and the final prefix. Fix all even-indexed ones. Odd one $j$ ranges independently and uniformly from $i_{j-1}+1$ to $\min(i_{j+1}-1,B(j))$, using $i_K=L$ for a final free one. Write $W_j$ for this window, $w_j$ for its size, $e(x)=\exp(2\pi i x)$, and

$$
F(\eta)=\prod_{j\ {\rm odd},\,j<K}
 \frac1{w_j}\sum_{i\in W_j}e\left(\frac{\eta(2^{i-L}\bmod 3^{j+1})}{3^{j+1}}\right),
\qquad U_K(\eta)=\mathbb E_{w\ {\rm uniform\ on}\ E_K}|F(\eta)|.
$$

Here $2^{i-L}$ uses a modular inverse. The expectation weights each skeleton by its number of fillings, **not** uniformly over skeletons.

Let $p=K/L<1$, $q=1-p$, and $B_p=\Pr(\mathrm{Bin}(L,p)=K)$. In a Bernoulli-$p$ string, conditioning on $E_K$ gives precisely the required uniform law. We have

$$
\Pr_p(E_K)\ge B_p\max\!\left(\frac1L,\frac{p-\alpha}{1-\alpha}\right),
\qquad B_p\ge\frac3{20\sqrt{r+1}}.
$$

Indeed, fix any weight-$K$ word. Put $h_i=k_i-\alpha i$, $h_*=\min_{0\le i<L}h_i$. For every $t\in[h_*,h_*+h_L)$, cut after the **last** $i$ with $h_i\le t$. This is before $L$ since $h_*\le0$. Unwrapped later heights exceed $t$ and wrapped heights are at least $h_*+h_L>t$, so the rotation is good. Each cut covers at most $1-\alpha$ of the interval because $h_i\le t<h_{i+1}$. Average over uniformly chosen cuts, counting multiplicities even for periodic words. Finally $K$ is a binomial mode, and Chebyshev puts at least $3/4$ of the mass within $2\sqrt{r+1}$ of $K$ since the variance is $pr$. That interval has at most $5\sqrt{r+1}$ integers.

## Upper bound

For a complete window $j=2m+1$ with $j+1<K$, write $G_m=i_{j+1}-i_{j-1}$. We have $G_m-2\le w_j\le G_m-1$ because $B(j+1)-B(j)\le2$. Retain selected complete windows with $J=j+1\le J^*$, discarding the others at cost at most one. When $w_j\ge2$, the first two terms have sum of modulus $2|\cos(\pi x)|$, where $x$ is the first phase in turns. Given $\eta\bmod 3^{J-2}$ the two new trits make $x$ run through nine equally spaced points, since its coefficient is a unit modulo three. The maximal average of $|\cos(\pi x)|$ is

$$
\kappa_9=\frac{1}{9\sin(\pi/18)}<\frac{13}{20}.
$$

In fact, center the grid at $\delta\in[-1/18,1/18]$ and sum the cosines at $\delta+k/9$, $-4\le k\le4$. The average is $\kappa_9\cos(\pi\delta)$. For the rational bound, $2\sin(\pi/18)$ is the root in $(0,1)$ of $x^3-3x+1$, whose value at $40/117$ is positive.

By the triangle inequality the conditional mean of the normalized factor is at most $1-2b/(G_m-1)$ with $b=1-\kappa_9>7/20$. Peel retained rows in **decreasing** $J$: all earlier factors depend only on trits already fixed. For a sufficient cutoff $g_0$ guaranteeing $w_j\ge2$ when $G_m\ge g_0$, this bounds the mean for each admissible skeleton by the product of $1-2b\,\mathbf1_{G_m\ge g_0}/(G_m-1)$.

Only now discard the admissibility indicator, paying $1/\Pr_p(E_K)$. In the numerator keep the initial one and extend the Bernoulli word independently forever. Given that initial one, the successive two-success gaps are independent with mass $(g-1)p^2q^{g-2}$ for $g\ge2$. The initial factor $p$ can be dropped. Thus for $n$ retained rows,

$$
\overline U_K\le\frac{(1-2bpq^{g_0-2})^n}{\Pr_p(E_K)}.
$$

* If $p\le9/10$, use $g_0=4$ and the first $N=\min(\lfloor(K-1)/2\rfloor,\lfloor J^*/2\rfloor)\ge K/4-1$ rows. Then $2bpq^2N\ge(7/40)p^2q\,r-(7/10)pq^2\ge0.014r-0.15$: $p^2q\ge0.081$ on $[\alpha,0.9]$ and $pq^2\le4/27$. Here $L\le10r$.
* If $p>9/10$, retain $\lceil K/8\rceil\le m<\lfloor K/4\rfloor$, at least $K/8-2$ rows, all complete. No truncation occurs: $i_{j+1}-1\le j+r\le\lambda j$ since $r<K/9$ and $j\ge K/4$. Use $g_0=3$. Now $2bpqn\ge(7/80)p^2 r-(7/5)pq\ge0.014r-0.15$, and $(p-\alpha)/(1-\alpha)>0.72$.

Substitute the conditioning bounds and $e^{0.15}<20/17$ to get the stated upper estimate. Empty selections contribute the empty product. The final free one, when present, was never needed for this upper bound.

## Lower bound

Expand $F(\eta)=P^{-1}\sum_{a=1}^P e(\eta x_a)$ over the $P=\prod_j w_j$ fillings. If $z_j$ zeros lie between the corresponding anchors (or in the final tail), then $w_j\le1+z_j\le2^{z_j}$. These intervals are disjoint, so $P\le2^r$. For $J^*\ge K$, orthogonality gives $\mathbb E_\eta|F|\ge\mathbb E_\eta|F|^2\ge1/P$ from the diagonal. On a shorter grid keep the diagonal by using nonnegative Fejér weights:

$$
\frac{1}{M}\sum_{|\eta|<M}(1-|\eta|/M)|F(\eta)|^2
=\frac1{P^2}\sum_{a,b=1}^P
 \left|\frac1M\sum_{u=0}^{M-1}e(u(x_a-x_b))\right|^2\ge\frac1P.
$$

Evenness and $|F|\le1$ bound the left side by twice the canonical mean of $|F|$. Average over skeletons.

## Boundary law on the full grid

For fixed $r$ and $J^*\ge K$, $U_{L-r}(\eta)\to(2/\pi)^r$ in mean square as $L\to\infty$. For moment $s=1,2$ take $s$ independent words, using the **same** $\eta$. Before conditioning, their zero positions are independent uniform $r$-subsets. With probability $1-O_r(L^{-1/2})$ all $sr$ positions are at least $\sqrt L$ from either endpoint and from each other, by a union bound. The same holds after conditioning by the rotation estimate.

On this event each zero belongs to a unique complete untruncated window with $G_m=3$; other windows have size one. Indeed, a zero with $a$ preceding ones belongs to row $J=2\lceil a/2\rceil$, within $r+1$ of its position. Thus all $sr$ rows are distinct, with first row and successive spacings $\ge\sqrt L-O_r(1)$. Peel in decreasing order as before. Given the preceding retained row's trits (none at the first row), each factor averages $|\cos(\pi x)|$ over a translated grid of size $3^{\text{spacing}}$. By Lipschitz continuity this is $2/\pi+o_r(1)$ uniformly. The two moments therefore tend to $(2/\pi)^{sr}$, proving the claim.

See [adversarial checks and scope](redteam.md) and the [exact regression script](../../../../scripts/contrib/evanoman_w1_csr_metric.py).
