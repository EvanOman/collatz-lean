# T6 · Smooth parts and effective separation of powers of two and three

Import `Collatz.Theory.SmoothPartsAndSUnits` and open the namespace of the same name. The main bounds hold for every natural numerator $S$ and every positive denominator $K$. All real logarithms below are natural. Lean's `Nat.log` is the integer part of a logarithm in the indicated base. [Lean declarations](../../Collatz/Theory/SmoothPartsAndSUnits.lean)

## Effective separation

Writing $L=S\log 2-K\log 3$, the following three floors are available simultaneously.

| Lower bound on $\lvert L\rvert$ | Lean entry point |
| --- | --- |
| $10^{-28200}K^{-22}$ | T5's `two_log_power_bound_twenty_two` |
| $10^{-132}K^{-46}$ | `two_log_power_bound_forty_six` |
| $\log(4/3)K^{-48}$ | `two_log_power_bound_optimal`, `optimal_linearFormBound` |

`combined_linearFormBound` takes their pointwise maximum in Wave 3's positive-gap interface. The exponent-46 estimate improves both the prefactor and the exponent of T5's $10^{-1300}K^{-600}$ floor. T5's exponent-22 estimate eventually wins at large $K$. [T5](../../Collatz/Theory/EffectiveIrrationality.lean) · [Wave 3 chain filter](../../Collatz/Wave3/TwoSidedCycles.lean)

The coefficient $\log(4/3)$ is optimal at exponent 48. The form at $(S,K)=(2,1)$ equals $\log(4/3)$, and every $K\ge2$ satisfies the stronger bound $|L|\ge K^{-48}$. `linearFormBound_exponent48_iff` characterizes every admissible coefficient at this exponent. `two_log_power_bound_refined` gives the convenient rational floor $1/(4K^{48})$, with a signed-numerator version in `two_log_power_bound_refined_int`.

The improved Laurent estimate comes from the denominators of the two signed moments. Put $D(n)=\operatorname{lcm}(1,\ldots,n)$ and $M=(6m)!/((3m)!(2m)!m!)$. Every prime power $q$ with $m<q\le6m$ contributes a carry to the factorial valuation of $M$, giving $D(6m)\mid D(m)M$. Two binomial estimates give $M\le432^m$. Strong induction with $m=\lceil n/6\rceil$ gives $D(n)\le(7/2)^n$. The kernel checks the initial integers from 0 through 210. The remaining range uses $432<(7/2)^5$ with explicit slack for rounding.

With this LCM bound, the common coefficient has magnitude at most $35(6\cdot10^{36})^i$, the cleared moments have magnitude at most $7/(52/5)^i$, and the right moment is at least $10^{-3}/(7\cdot10^9)^i$. T5's signed-moment criterion then yields the exponent-46 row. Moving to exponent 48 absorbs the prefactor above $10^{100}$. Below that threshold the proof uses T5's finite certificate, the determinant estimate from $485/306$ through denominator 200, and an elementary estimate at $K=1$. [Moment and determinant criteria](../../Collatz/Theory/EffectiveIrrationality.lean)

For $a\ge0, b\ge1$, put $M=\max(2^a,3^b)$ and $g=|2^a-3^b|$. The real and integral versions give

$$
\frac{M}{5b^{48}}\le g,\qquad M\le(4b^{48}+1)g.
$$

`two_three_power_gap_refined` proves the real inequality and `two_three_power_gap_nat_refined` proves the denominator-cleared inequality in natural numbers. `two_three_power_gap_nat` retains both original T5 denominators. The transfer works for arbitrary positive $x,y$. If $x\le y$, the inequality $1/D\le\log(y/x)\le(y-x)/x$ gives $y\le(D+1)(y-x)$. The integer statement uses signed subtraction followed by `Int.natAbs`.

## Factorization and Størmer's equation

For a finite set $S$, `smoothPart` multiplies the full prime powers indexed by $S$, and `roughPart` divides out that product. Composite indices contribute one. At zero the values are $1,0$. Both predicates `IsSSmooth` and `IsSRough` require a positive input. `IsSSmooth` reuses Mathlib's `Nat.factoredNumbers`. `padicVal_eq_factorization` connects Mathlib's prime exponents to T1's valuation. [T1](../../Collatz/Theory/ValuationsAndOrders.lean)

| To prove | Use |
| --- | --- |
| Reconstruction and complementary prime support | `smoothPart_mul_roughPart`, `factorization_smoothPart`, `factorization_roughPart` |
| A positive integer's greatest smooth or rough divisor | `dvd_smoothPart_iff`, `dvd_roughPart_iff` |
| Coprimality and inclusion of prime sets | `coprime_smoothPart_roughPart`, `coprime_roughPart_of_mem`, `smoothPart_dvd_of_subset`, `roughPart_dvd_of_subset` |
| Multiplication, gcd and lcm | `smoothPart_mul`, `smoothPart_gcd`, `smoothPart_lcm` for positive operands. The three corresponding `roughPart` laws include zero. |
| Smoothness at two and three | `twoThreeSmooth_eq`, `twoThreeRough_eq_one_iff`, `twoThreeRough_eq_self_iff` |

`consecutive_twoThreeRough_eq_one_iff` classifies **all** consecutive smooth pairs. Their smaller entries are $1,2,3,8$. Consecutive integers have no common prime divisor, so two smooth endpoints greater than one must be opposite pure powers. In the equation $2^a+1=3^b$, T1's odd-prime LTE bounds the entire three-part by $3a$ for $a>0$. Since $3a<2^a$ from $a=4$, only small exponents survive. In the other orientation, powers of three are 1 or 3 modulo eight. `abs_two_pow_sub_three_pow_eq_one_iff` returns exactly $(1,0),(1,1),(2,1),(3,2)$, including the pair with zero exponent.

## Shifted pairs and rough cofactors

Write $[n]$ for `twoThreeSmooth n` and $R(n)$ for `twoThreeRough n`.

- For $a,b>0$, both $2^a+3^b$ and $|2^a-3^b|$ are coprime to six. Their entire values survive in the rough part. `rough_power_gap_refined` therefore gives $M\le(4b^{48}+1)R(g)$. The zero-exponent differences satisfy $2^a-1\le3aR(2^a-1)$ and $3^b-1\le4bR(3^b-1)$ when the other exponent is positive.
- If $t$ is smooth, then $[t+1]\le\max(4,3\lfloor\log_2t\rfloor)$. This gives both a rough-part lower bound for $t+1$ and an upper bound for $[t(t+1)]$. Rescaling gives $[t(t+c)]\le ct\max(4,3\lfloor\log_2(t/c)\rfloor)$ for $c\mid t$.
- For arbitrary $c\ge1$, if both endpoints are smooth, $n=t+c$ satisfies $n\le c(4\max(1,\lfloor\log_3 n\rfloor)^{48}+1)$. The proof applies the signed logarithmic estimate to the difference of their prime exponent vectors. The explicit search limit `smooth_shift_height_le_factorial` gives $n\le25\cdot96!\,c^2$. It follows by squaring the logarithmic bound and using $u^{96}\le96!e^u\le96!3^u$ at $u=\lfloor\log_3 n\rfloor\ge1$.
- If $t$ is smooth and the logarithmic height test fails, then $R(t+c)\ge5$ and $5[t(t+c)]\le t(t+c)$. For an arbitrary finite prime set and smooth $t$, `smooth_dvd_smoothPart_mul_add` also supplies the lower divisibility bound $t[\gcd(t,c)]_S\mid[t(t+c)]_S$.
- Write $w=v_2(3^k d-1)$ with $3^k d>1$. If $w\ne\ell$, then $2^m\mid3^k d+(2^\ell-1)$ exactly when $m\le\min(w,\ell)$. For $d=1$ and even $k>0$, LTE gives $w=2+v_2(k)$. If $k>0$ and $3\nmid2^\ell-1$, `dyadic_shift_le_mul_rough` bounds the shifted integer by $2^{\min(w,\ell)}$ times its rough part.
- `dyadic_shift_spacing` also covers cancellation at equal valuations. For odd $d$, positive even $h$, and any $c$, divisibility of both $3^kd+c$ and $3^{k+h}d+c$ by $2^m$ forces $m\le2+v_2(h)$. A uniform growing rough-part lower bound for one arbitrary cofactor is impossible. Already at $k=\ell=1$, `exists_odd_three_mul_add_one_eq_four_pow` constructs an odd $d$ with $3d+1=4^{q+1}$ for every $q\ge0$.

## From a quadratic estimate to a circuit chain

`QuadraticSmoothPartBound c C θ` means $[t(t+c)]\le C(t+c)^\theta$ for **all** $t>0$ at the specified shift. Its exponent-two instance is unconditional. The smooth-input estimates above have a narrower domain.

Let $H(x)=\log(x+1)$ and $\delta=\log3/\log2$. For consecutive circuits $x\to y\to z$ with first fall $\ell$, a supplied bound at $c=2^\ell-1$, with $C>0$ and $1\le\theta\le2$, gives

$$
H(z)\le \alpha H(x)+B,\qquad
\alpha=\delta^2-(\delta-1)(2-\theta),\qquad
B=(\delta-1)\bigl(\log C+(\theta-1)\log2\bigr).
$$

`twoCircuit_height_of_quadraticSmoothPartBound` needs only the first fall's shift. In its proof $t=3^k d$ and $t+c=2^{\ell+k'}e$, so the rough part of $t(t+c)$ divides $de$. The resulting lower bound on $\log d+\log e$ enters the existing two step-loss identities. [Wave 4 circuit losses](../../Collatz/Wave4/CycleArcStability.lean)

Uniform constants for all positive falls give `TwoCircuitEffectiveBound α B`. Its `chain` theorem yields $H(x_{2m})\le\alpha^mH(x_0)+B\sum_{i<m}\alpha^i$ for $\alpha\ge0$. The unconditional baseline is $(\alpha,B)=(\delta^2,0)$. A strict improvement through this bridge requires a supplied estimate with $\theta<2$.

## Verification record

The exact module passed the following command with Lean v4.36.0 and the repository's Mathlib v4.36.0 dependency.

```sh
lake env lean Collatz/Theory/SmoothPartsAndSUnits.lean
```

The command exited with status 0 and zero warnings. All 90 public theorems have a corresponding `#print axioms` at the end of the file. Their transitive dependencies use only `propext`, `Classical.choice`, and `Quot.sound`. A source audit also found zero proof placeholders, custom axiom declarations, or uses of `native_decide`. The finite LCM certificate uses `decide +kernel`.
