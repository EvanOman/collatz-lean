# T7 · Padé separation and a sub-$\delta$ circuit base

For every positive integer circuit path with $m$ maximal circuits, initial valley $x_0$, and $K$ odd shortcut steps,
$$
 K\le 13m\,\log_2(x_0+1)\,\bigl(\sqrt{5/2}\bigr)^m.
$$
The base is $1.5811388300\ldots < \delta=\log_2 3=1.5849625007\ldots$. The underlying pair bound is $H(z)\le (5/2)H(x)+10$, with $H(x)=\log_2(x+1)$. Both bounds hold for open paths. The path estimate includes $m=0$ and odd $m$, and the pair estimate allows any positive first fall. [T7 formalization](../../Collatz/Theory/PadeSmoothSeparation.lean) · [Circuit and path definitions](../../Collatz/Theory/SyracuseAndCircuits.lean)

## The integer Padé row

The moving-shift construction in Bennett, Filaseta and Trifonov uses a varying **integer** target exponent. At row $r\ge1$, the two degrees are $r-1$ and $r$, both approximating $(1-z)^{2r}$. The formalization uses the authors’ integral construction at $z=1/9$ and proves the bounds with the original integer coefficients. This dispenses with the prime-divisor table used for the sharper exponent in the Wave 5A report. [Bennett–Filaseta–Trifonov, §§3–5 and 7](https://people.math.sc.edu/filaseta/papers/BFTpaper0207.pdf#page=9) · [Wave 5A report](../wave5/5a-unconditional-circuits.md)

For $n,b\ge0$, put $N=(2n+b+1)!/(n!^2b!)$. The common normalization gives
$$
\begin{aligned}
 P(z)&=N\int_0^1 u^n(1-u)^b(z-u)^n\,du,\\
 Q(z)&=(-1)^n N\int_0^1 u^b(1-u)^n(1-u+zu)^n\,du,\\
 E(z)&=N\int_0^1 u^n(1-u)^n(1-zu)^b\,du.
\end{aligned}
$$
Splitting the first integral at $z$ gives $P-(1-z)^{b+n+1}Q=z^{2n+1}E$. Evaluating the beta integrals gives three polynomials over $\mathbb Z$ and $\deg P=\deg Q=n$. At fixed target exponent the determinant of the two adjacent degrees is $cX^{2n+1}$ with $c\in\mathbb Z\setminus\{0\}$. The remainder identity gives divisibility by $X^{2n+1}$, the degree bound excludes higher terms, and positivity of $E$ together with alternating signs of $Q$ proves nonvanishing at $1/9$. Thus the determinant is nonzero at every nonzero real argument. [Integral identity, polynomial expansions and determinant](../../Collatz/Theory/PadeSmoothSeparation.lean)

Take $(n,b)=(r-1,r)$ or $(r,r-1)$. Write $p=9^nP(1/9)$, $q=9^nQ(1/9)$, and $e_r=9^bE(1/9)$. These are integers satisfying
$$
 81^r p-64^r q=e_r,\qquad |q|\le8\cdot40^r,\qquad |e_r|\le8\cdot58^r .
$$
For example, at $r=1$ the triples are $(1,1,17)$ and $(-15,-19,1)$. Their determinant is $-4$. This checks the signed normalization at the lowest order. [Clearing and integer row](../../Collatz/Theory/PadeSmoothSeparation.lean)

The factorial estimate $(j+1)(3j)!\le27^j(j!)^3$ gives $N\le27^r$ in both rows. The exponential bounds come from the following two cubic inequalities on $0\le u\le1$.
$$
 243u(1-u)(1-u+u/9)\le40,\qquad
 243u(1-u)(1-u/9)\le58.
$$
For the first, $u(1-u)^2$ and $u^2(1-u)$ each have maximum $4/27$. For the second, the difference between $58$ and the cubic is
$$
 27(1-u)(u-1/2)^2 +216(u-31/64)^2+293/512.
$$
The two growth ratios $81/40$ and $64/58$ both exceed one. The bounds on the numerator and the unscaled error are recorded in `pade_ninth_numerator_and_error`. [Archimedean estimates](../../Collatz/Theory/PadeSmoothSeparation.lean)

## Arbitrary positive shifts

Suppose $t=3^k d$ and $t+D=2^m e$ with $D,d,e>0$ and $k,m\ge0$. Put $W=\max(d,e)$ and $M=\max(D,W)$. The uniform intermediate estimate is
$$
 t\le 2^{644}M^{47}.
$$
If $W\le 2^{215}D$, this gives $t\le2^{10749}D^{47}$. Otherwise $M=W$ and $2^{644}\le W^3$, giving $t\le W^{50}$. Consequently
$$
 \log_2 t\le10749+47\log_2 D
 \quad\text{or}\quad
 \log_2 t\le50\max(\log_2 d,\log_2 e).
$$
The factorization exponents can be zero, and the cofactors can contain additional powers of two or three. [Moving-shift theorems](../../Collatz/Theory/PadeSmoothSeparation.lean)

To see where the exponent $47$ comes from, take $r=\min(\lfloor k/4\rfloor,\lfloor m/6\rfloor)$ and write $t=81^r a$, $t+D=64^r b$. At least one remaining prime exponent is below its block size, so $t\le81^{r+1}W$. For $r>0$ the determinant supplies a row with $bp-aq\ne0$. Its integer comparison gives
$$
 81^r\le |81^r(bp-aq)|=|b e_r+Dq|
      \le 8\bigl(b\,58^r+D\,40^r\bigr).
$$
Set $U=16^{\lfloor r/29\rfloor}$. The integer inequalities $16\cdot58^{29}\le64^{29}$ and $16\cdot40^{29}\le81^{29}$ give $U\,58^r\le64^r$ and $U\,40^r\le81^r$. Substituting $b64^r=t+D$ and the upper bound on $t$ yields $U\le2^{10}M$. At $r=0$ this last inequality already follows from $M\ge1$. Finally $81^{29}\le2^{184}=16^{46}$ gives $t\le2^{184}U^{46}W\le2^{644}M^{47}$. [Integer block comparison](../../Collatz/Theory/PadeSmoothSeparation.lean)

## From the moving shift to a circuit path

For $x\to y\to z$, let $\ell$ be the first fall and let $u,v$ be the base-two logarithms of the odd cofactors of $x+1,y+1$. Here $D=2^\ell-1$, and $H(x)\le\log_2 t$. Using the intermediate estimate directly gives $H(x)\le644+47(\ell+u+v)$. The two circuit loss identities then yield
$$
 H(z)\le \left(\delta^2-\frac{\delta-1}{47}\right)H(x)
      +\delta+\frac{644(\delta-1)}{47}
 \le \frac52 H(x)+10 .
$$
The certified logarithm enclosure gives $5/2<\delta^2$. Applying `affine_pair_odd_ceiling` with slope $5/2$ and additive constant $10$ bounds the path prefactor by $\delta(1+10/(5/2-1))<13$. This is a bound on growth and odd-step counts along finite paths. Convergence of every Collatz orbit remains open. [Pair and path theorems](../../Collatz/Theory/PadeSmoothSeparation.lean) · [Wave 5A iteration](../../Collatz/Wave5/UnconditionalCircuits.lean)

## Kernel verification

The project pins Lean and Mathlib to v4.36.0. The following command exited with status 0 and zero warnings.

```sh
lake env lean Collatz/Theory/PadeSmoothSeparation.lean
```

All 33 public theorems have an individual end-of-file `#print axioms` command. Every report listed exactly `propext`, `Classical.choice`, and `Quot.sound`. A source scan found no `sorry`, `admit`, custom `axiom` declaration, or `native_decide`. The verified Lean source has SHA-256 `febac4ced5868874dc2faae30c0528e79078fed626d33e4b88256dcd91c7e6fd`. [Verified source and audit commands](../../Collatz/Theory/PadeSmoothSeparation.lean)
