# T8 · Chebyshev bounds and common divisors of integer Padé rows

Let $L(n)=\operatorname{lcm}(1,\ldots,n)$, with $L(0)=1$. In the moving-shift estimates, $t=3^kd$, $t+D=2^m e$, $D,d,e>0$, and $k,m\ge0$. Write $M=\max(D,d,e)$. For a circuit path, $H(x)=\log_2(x+1)$ and $K$ counts odd shortcut steps. [T8 Lean module](../../Collatz/Theory/ChebyshevAndSharpPade.lean)

| Quantity | T8 bound | Constant |
| --- | --- | --- |
| LCM | $(49/20)^n/4\le L(n)\le3^n$ | All $n\ge0$ |
| Moving shift | $t\le2^{174}M^{14}$ | Numerical |
| Two consecutive circuits | $H(z)\le2.4704H(x)+9$ | Numerical |
| Open path of $m$ circuits | $K\le12mH(x_0)(\sqrt{2.4704})^m$ | Numerical |
| Moving shift with PNT | $t\le 2^A M^9$ | One $A\in\mathbb N$ for all inputs |
| Open path with PNT | $K\le BmH(x_0)(\sqrt{2.4472})^m$ | One $B>0$ for all paths |
| Two-log form | $\lvert S\log 2-K\log 3\rvert\ge\log(4/3)K^{-18}$ | Optimal uniform prefactor |
| Two-log form | $\lvert S\log 2-K\log 3\rvert\ge10^{-69}K^{-17}$ | Numerical |

## Elementary LCM bounds

For the upper bound, the reciprocals of $2,3,7,43,1806$ sum to one. The quotient of $n!$ by the five factorials $\lfloor n/d\rfloor!$ collects at least one carry for each prime-power level in $(\lfloor n/1806\rfloor,n]$. In the multinomial estimate the five floors leave at most four unused slots. A sixth category accounts for these slots. Including the induction contribution $3^{\lfloor n/1806\rfloor}$, the resulting bound is $24\cdot1806^4(74/25)^n$. The slack up to $3^n$ absorbs the constant above 2500. A kernel-reduced recurrence verifies the initial range. The primorial divides $L(n)$, and the identity $\psi(n)=\log L(n)$ extends the estimate to $\theta(x)\le\psi(x)\le x\log3$ for every real $x\ge0$. [Hanson, *On the Product of the Primes*](https://doi.org/10.4153/CMB-1972-007-7)

For the lower bound, take
$$
 F_m=\frac{(30m)!\,m!}{(15m)!\,(10m)!\,(6m)!}.
$$
Legendre’s formula bounds its contribution at each prime-power level by one, giving $F_m\le L(30m)$. Ratios of successive factorials give $F_{m+1}\ge(49/20)^{30}F_m$ for $m\ge50$. The starting test $F_{50}\ge(49/20)^{1529}$ also pays for rounding an arbitrary index down to a multiple of thirty. A separate recurrence checks $(49/20)^n\le4L(n)$ below 1500. The upper and lower initial-range checks advance the LCM by its defining recurrence. [T8 formalization](../../Collatz/Theory/ChebyshevAndSharpPade.lean)

## Which prime powers cancel?

For $r\ge1$ the two rows have $(n,b)=(r,r-1)$ or $(r-1,r)$. Put $h=r+\lfloor\max(r-2,0)/2\rfloor$, and $G_r=L(h)/L(r)$. For each prime $p$, its valuation in $G_r$ counts the powers of $p$ in $(r,h]$. For a denominator coefficient of degree $j$, at least one of $b+j$ and $2n-j$ reaches $h$. The corresponding binomial in
$$
 \binom{b+j}{j}\binom{2n-j}{n}
$$
adds two indices at most $r$. Every power in the interval therefore contributes a carry in that binomial. The polynomial remainder identity and the degree of the numerator transfer divisibility to the numerator and error polynomials. Clearing at $1/9$ preserves the divisor, the integer row identity and the nonzero determinant. T8 also gives the general trinomial valuation, both as a sum of two carry counts and as a factorial floor sum. T7’s normalization is exactly $(b+1)\binom{2n+b+1}{n,n,b+1}$. [T7 row definitions and remainder](../../Collatz/Theory/PadeSmoothSeparation.lean)

The proposed interval $1/3<\{r/p\}<1/2$ fails for these coefficients. At $r=2,p=5$, the two constant terms have absolute values 6 and 2. The entire interval $r<p<2r$ also fails. At $r=3,p=5$, the degree-two row has constant term 6. For primes, the calculation uses the $t=2$ interval in Lemma 5.2 of Bennett, Filaseta and Trifonov. They combine a family of intervals and tabulate $1.9377$ from order 150 for $c/d=2$. [Bennett–Filaseta–Trifonov, §5](https://people.math.sc.edu/filaseta/papers/BFTpaper0207.pdf#page=11)

## From the divisor to separation

The two elementary LCM bounds give $(51/40)^r\le16G_r$. One comparison of small rational numbers handles the endpoint rounding, since $(3\cdot51/40)^2\le(49/20)^3$ and $3r\le2h+3$. Independently, Mathlib’s prime number theorem gives $G_r\ge(8/5)^r$ for every sufficiently large $r$. Positivity of the finite initial segment gives a uniform factor $2^N$ with $(8/5)^r\le2^NG_r$ at every order. This proof supplies no numerical $N$. [Mathlib, weak prime number theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/WeakPNT.html#Nat.tendsto_log_lcmUpto_div_atTop)

For either growth estimate $L^r\le2^NG_r$, choose $u,J$ with $40u\le81L$, $58u\le64L$, and $81\le u^J$. After extracting $r=\min(\lfloor k/4\rfloor,\lfloor m/6\rfloor)$ complete blocks, $t=81^r a$, $t+D=64^r b$, and $t\le32\cdot81^r M$. When $r=0$, the bound $t\le32M$ suffices. For $r>0$, the nonzero integer determinant supplies
$$
  G_r81^r\le8(D40^r+b58^r).
$$
Using $64^r b=t+D$ gives $u^r\le2^{9+N}M$, hence $t\le2^{5+(9+N)J}M^{J+1}$. The effective choice is $(L,u,J,N)=(51/40,45/32,13,4)$. It also yields the alternative $t\le2^{2610}D^{14}$ or $t\le\max(d,e)^{15}$. The PNT choice is $(L,u,J)=(8/5,7/4,8)$. [Integer row and circuit transfers](../../Collatz/Theory/ChebyshevAndSharpPade.lean)

The circuit height loss in the maximum-power estimate gives slope $\delta^2-(\delta-1)/(J+1)$, where $\delta=\log_2 3$. The rational upper bounds 2.4704 and 2.4472 give per-circuit bases about 1.57175 and 1.56435. The numerical path estimate covers all positive starting valleys, arbitrary first falls and either parity of the path length, including the empty path. These are bounds on finite paths. The Collatz conjecture remains open. [Circuit iteration](../../Collatz/Wave5/UnconditionalCircuits.lean)

## The Laurent two-log estimate

The bound $L(16i+1)\le3^{16i+1}$ controls the integration denominators. Weighting the polynomial coefficients by $5^j$ bounds the coefficient of degree $12i$ that multiplies the logarithm. Restricting the positive right moment to $[8.60,8.65]$ gives a lower bound with no cancellation in the integral. With $Q=5\cdot10^{29}$, $T=400000$, and $\rho=120$, the threshold inequality $QT\le\rho^{17}$ gives the effective exponent 17. A finite rational approximation through $K=10^6$, followed by T5’s certificate through $10^{100}$, upgrades the prefactor to one at exponent 18 for $K\ge2$. Equality at $(S,K)=(2,1)$ gives the largest possible all-$K$ prefactor $\log(4/3)$. The declarations apply to natural $S$ and positive natural $K$. The theorem `sharp_linearFormBound` supplies the bound in the form consumed by the circuit theory. [Laurent criterion and finite gap](../../Collatz/Theory/EffectiveIrrationality.lean) · [T6 endpoint estimate](../../Collatz/Theory/SmoothPartsAndSUnits.lean)

## Kernel verification

Lean and Mathlib are pinned to v4.36.0. The following command exited with status 0 and reported zero warnings.

```sh
lake env lean Collatz/Theory/ChebyshevAndSharpPade.lean
```

All 40 public theorems have individual end-of-file `#print axioms` checks. Each reported exactly `propext`, `Classical.choice`, and `Quot.sound`. A source scan found zero occurrences of `sorry`, `admit`, `axiom`, or `native_decide`. The SHA-256 of the checked module is `be14adb78359d2457c96b2effa56e756301731313ed8527ea46ffa06e2a4124e`. [Lean declarations and dependency reports](../../Collatz/Theory/ChebyshevAndSharpPade.lean)
