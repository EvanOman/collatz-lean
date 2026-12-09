# T10 — Interpolation determinants for two logarithms

For every natural $S$ and every positive natural $K$, write $\Lambda=S\log 2-K\log 3$, with natural logarithms. The module proves two explicit inequalities with different proofs. [Lean source](../../Collatz/Theory/InterpolationDeterminantTwoLogs.lean)

| Lower bound for the absolute gap | Lean theorem | Proof |
|---|---|---|
| $\exp[-145{,}000(\log K+1)^2]$ | `two_log_interpolation_bound` | Nonzero integer interpolation minor at large primitive heights. T5 handles the finite range and slopes outside $[1,2]$. |
| $\exp[-(\log K+9/2)^2]$ | `two_log_quadratic_bound` | T8's unit-prefactor estimate for $K\ge2$, with its uniform estimate at $K=1$. |

**The quadratic-log floor eventually lies below every fixed inverse power.** For fixed $C>0,D,A$, the logarithm of the ratio of a quadratic-log floor to $K^{-A}$ is $-C(\log K+D)^2+A\log K$, which tends to $-\infty$. Faster decay makes a lower bound smaller. The contribution of the first theorem is its independent determinant proof and the reusable estimates that produce it.

## The analytic estimate

Let $n$ be the matrix size, $0<q\le1$, $R>0$, and $|t_c|\le qR$. For row $i$, take an integer $d_i\ge0$, a real frequency $\lambda_i$, and $B_i\ge0$. If $|E_{ic}|\le B_iq^n$, then `det_exp_polynomial_add_error_le` gives

$$
 \left|\det\big[t_c^{d_i}e^{\lambda_i t_c}+E_{ic}\big]\right|
 \le n!\,q^{\binom n2}
      \prod_i\left(R^{d_i}e^{|\lambda_i|R}+B_i\right).
$$

To see where the triangular exponent comes from, expand each row in powers of $t_c/R$. In a term of the multilinear expansion, two rows choosing the same degree below $n$ have proportional evaluation vectors, so their determinant vanishes. Each normalized error row counts as a contribution of degree $n$ and can have arbitrary entries of magnitude at most $q^n$. If a term survives, its ordered degrees satisfy $e_{(i)}\ge i$ for $0\le i<n$, even when error rows repeat degree $n$. Summing these inequalities gives $\sum e_i\ge\binom n2$. The Leibniz expansion contributes the factor $n!$.

`det_mode_sums_le` proves the finite expansion. `det_series_add_error_le` passes to convergent row series by continuity of the determinant. The exponential specialization uses the absolute coefficient sum $R^{d_i}e^{|\lambda_i|R}$. A small log form controls the **error** to order $q^n$. The integer nodes themselves need only lie within radius $qR$. For example, the unperturbed functions $1$ and $2^x$ at $x=0,1$ have determinant $1$ even with zero entry error.

## The two-block zero estimate

Write $P(X,Y)=\sum_{j<L}Q_j(X)Y^j$ over a field. Choose $L$ points $(x_i,y_i)$ with distinct, nonzero $y_i$, and a second finite set $(u_t,v_t)$ with distinct $u_t$ and nonzero $v_t$. If $P(u_t+x_i,y_iv_t)=0$ for every $i,t$, then a nonzero $P$ forces

$$
  \#\{u_t\}\le \sum_{j<L}\operatorname{natDegree}(Q_j).
$$

Lean takes the natural degree of the zero polynomial to be zero. To prove the estimate, replace a zero $Q_j$ by $1$ to get $B_j$. Consider the polynomial determinant $D(X)=\det[B_j(X+x_i)y_i^j]$. Its coefficient in degree $\sum_j\deg B_j$ is the product of the leading coefficients times the Vandermonde determinant on the $y_i$, so $D\ne0$. At $X=u_t$ the evaluated matrix kills the vector with entries $v_t^j$ where $Q_j\ne0$ and zero elsewhere. That vector is nonzero if $P\ne0$. Every $u_t$ is therefore a root of $D$, giving the claimed bound. `twoBlock_zero_estimate` proves the root bound. `gridInterpolation_independent` converts the degree bound into full row independence.

For the integer minor, the first block consists of $(r,0)$ for $0\le r<L$, giving the $L$ distinct multiplicative coordinates $2^r$. The second block is $0\le r,s<U$. If $\gcd(K,S)=1$ and $U\le K$, its $U^2$ additive coordinates $rK+sS$ are distinct by reduction modulo $K$. Thus $(J-1)L<U^2$ rules out a nonzero row relation of bidegree $(<J,<L)$. The theorem selects $N=JL$ columns from the translated grid and produces an integer determinant of absolute value at least one. The proof uses a rectangular matrix, so it only requires the existence of one nonzero square minor. These are the two cardinality conditions in Laurent’s Theorem 1. In §2 Laurent attributes the corresponding full-rank conclusion to Lemma 5 of the 1995 paper. [Laurent, 2008, pp. 326–329](https://doi.org/10.4064/aa133-4-3)

## The integer minor and the constants

For a selected column, put $x=rK+sS$. The entry with degrees $(i,j)$ factors exactly as

$$
 x^i(2^r3^s)^j
  = x^i\exp\!\left(\frac{j\log 2}{K}x\right)
        \exp\!\left(-\frac{js\Lambda}{K}\right).
$$

On the primitive branch $10^{100}<K$ and $K\le S\le2K$, set $t=\lfloor\log_2 K\rfloor+1$. The checked parameters are

| Parameter | Value | Consequence |
|---|---:|---|
| $L$ | $4t$ | Exponential degree $j<L$ |
| $J$ | $22801t$ | Polynomial degree $i<J$ |
| $U$ | $302t$ | $12U\le K$ and $U^2=JL$ |
| $N$ | $91204t^2$ | Number of selected rows and columns |
| $q,R$ | $1/2,\ 12UK$ | $0\le x\le 6UK=qR$ |

Suppose $4LU|\Lambda|\le 2^{-N}$. Each selected row and column has $j\le L$ and $s\le2U$, so $2|js\Lambda/K|\le2^{-N}$. Applying $|e^z-1|\le2|z|$ for $|z|\le1$ bounds the entry error by its row majorant times $2^{-N}$. Applied to the nonzero integer minor, the analytic estimate gives

$$
 |\det M|\le N!\,2^{-\binom N2}
        \left(2(12UK)^J e^{12UL}\right)^N < 1.
$$

The strict inequality is a symbolic calculation for all admissible heights. Here $t\ge320$, so induction gives $12U\le2^{\lfloor t/15\rfloor}$. Together with $K\le2^t$, this controls the polynomial row factor. Also $12UL=48Ut\le(70Ut)\log 2$. With $a=17+2t$ and $b=1+(t+\lfloor t/15\rfloor)J+70Ut$, we have $N!\le2^{aN}$ and the parenthesized row bound is at most $2^b$. The choice of $J,L,U$ gives $(a+b)N<\binom N2$. The contradiction proves $2^{-N}<4LU|\Lambda|$. The reusable statement with the size and cardinality inequalities as parameters is `twoLog_grid_gap`.

Finally, $t\le(29/20)(\log K+1)$, $N=91{,}204t^2$, and $4LU=4{,}832t^2$. Using $\log 2\le7/10$ gives $N\log 2+4LU\le144{,}388.767(\log K+1)^2$. Since $4LU\le e^{4LU}$, this yields $4LU\exp[-145{,}000(\log K+1)^2]\le2^{-N}$. For a reduced denominator at most $10^{100}$, T5 supplies the finite rational-approximant bound $10^{-110}$. For a reduced slope outside $[1,2]$, T5 supplies $1/3$. Restoring the greatest common divisor multiplies the absolute log form by a positive integer and increases the denominator, which decreases the floor. [T5 finite-height and range estimates](../../Collatz/Theory/EffectiveIrrationality.lean)

## Exact comparison and the cycle denominator

The direct determinant floor is strictly smaller than $\log(4/3)K^{-18}$ for **every** positive natural $K$ (`interpolation_floor_lt_t8`). For the sharper Padé-derived floor, completing the square gives the exact ratio

$$
 \frac{\exp[-(\log K+9/2)^2]}{\log(4/3)K^{-18}}
 = \frac{\exp[-(\log K-9/2)^2]}{\log(4/3)}.
$$

The numerator floor wins precisely for the integers **30 through 274**. T8's uniform floor is strictly larger for $1\le K\le29$ and $K\ge275$. The theorems `t8_lt_quadratic_iff_range` and `quadratic_lt_t8_iff_outside` certify both endpoints using rational logarithm enclosures. Throughout that finite window T8 already gives the stronger unit-prefactor estimate $K^{-18}$. [T8 estimates](../../Collatz/Theory/ChebyshevAndSharpPade.lean)

For arbitrary $C,b>0$ and real $A,D$, `quadratic_log_lt_scaled_inverse_power` proves $e^{-C(\log k+D)^2}<b/k^A$ as soon as $k>\exp(\max\{1,(A-2CD+|\log b|)/C\})$. This gives an explicit threshold in the mathematically valid direction.

On a nonempty closed `CircuitPath`, let $S$ be the sum of the steps and $K$ the sum of the odd counts. The positive offset in the circuit identity gives $2^S>3^K$. Writing $u=2^S/3^K$ yields $0<\Lambda=\log u\le u-1$. Thus each certified floor $F(K)$ gives

$$
             3^K F(K)\le 2^S-3^K.
$$

`circuit_denominator_of_linearFormBound` proves this for any bound satisfying the repository's positive-gap interface. `circuit_denominator_interpolation` and `circuit_denominator_quadratic` instantiate it with the two floors. Their right side is the real cast of the natural-number denominator. [Circuit definitions and identity](../../Collatz/Wave3/TwoSidedCycles.lean)

## Sharpening the determinant constant

The figure **24.34** in Laurent–Mignotte–Nesterenko's Corollaire 2 belongs to a general algebraic-number theorem with degree and height factors, a weighted coefficient height, and a lower cutoff in its squared logarithm. A numerical comparison with either fixed-base coefficient above requires putting both bounds into the same normalization. [Laurent–Mignotte–Nesterenko, 1995](https://doi.org/10.1006/jnth.1995.1141) · [Mignotte, Remark 4, p. 111](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8621.pdf)

The formalization shows where the direct proof loses constants. It uses the largest row bound $(12UK)^J e^{12UL}$ for every row, although the analytic theorem retains the individual factors $R^{d_i}e^{|\lambda_i|R}$. Keeping that product preserves $\sum_i d_i=LJ(J-1)/2$. The selected grid already satisfies $r<U+L$ and $s<U$, which permits the smaller radius $2(3U+L)K$ at $q=1/2$. Keeping the factor $\log 2$ in the frequency also gives $e^{|\lambda_i|R}=2^{12Uj_i}$ at the current radius. Centering the nodes and the frequencies offers a further reduction. Replacing monomials by integer-valued binomial polynomials preserves integrality and introduces factorial savings. Laurent’s later treatment displays the resulting centered nodes, frequencies and factorial normalizations. [Laurent, 2008, §2.2](https://doi.org/10.4064/aa133-4-3)

## Verification

On Lean v4.36.0 and Mathlib v4.36.0, `lake env lean Collatz/Theory/InterpolationDeterminantTwoLogs.lean` exited successfully in 60.41 seconds with zero warnings. All 29 public theorem reports listed only `propext`, `Classical.choice`, and `Quot.sound`. As an independent dependency check, the determinant proof through `two_log_interpolation_bound` also compiled in isolation with T5 as its sole project import. The SHA-256 of the frozen statement matched `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.
