# Density, retarded inequalities, and the Collatz predecessor count

For every integer $x\ge1$, at least $x^\gamma/25$ positive integers through $x$ reach 1 under the repository’s ordinary Collatz map, where $\gamma=\log(41/40)/\log(21/20)\approx0.5060981657$. The public theorem uses that exact exponent and the rational prefactor $1/25$. A separate theorem proves $\gamma>1/2$. [Lean source](../../Collatz/Theory/KrasikovLagariasAndDensity.lean)

```lean
import Collatz.Theory.KrasikovLagariasAndDensity

open Collatz.Theory

example (x : ℕ) (hx : 1 ≤ x) :
    (1 / 25 : ℝ) * (x : ℝ) ^ klExponent ≤ predecessorCount 1 x :=
  predecessorCount_one_explicit_lower_bound x hx

example : HasNaturalDensity {n : ℕ | n ≡ 37 [MOD 6]} (1 / 6 : ℝ) :=
  hasNaturalDensity_arithProg 6 37 (by decide)
```

## Density on positive integers

`countingFn S X` counts $S\cap\{1,\ldots,X\}$ using a classical finite filter. Arbitrary sets work without a decidable membership instance from the caller. `naturalDensityRatio` divides by $X$. `logSum` weights each positive member $n\le X$ by $1/n$, and `logDensityRatio` divides that sum by $\log X$. Lean’s total division gives zero when the denominator vanishes. All limits are along `Filter.atTop` on natural cutoffs.

| Operation | Public API |
|---|---|
| Count and compare | `countingFn_le`, `countingFn_mono`, `countingFn_add_compl`, `countingFn_union_of_disjoint` |
| Bound natural densities | `lowerNaturalDensity_nonneg`, `lowerNaturalDensity_le_upperNaturalDensity`, `upperNaturalDensity_le_one` |
| Apply set inclusion | `lowerNaturalDensity_mono`, `upperNaturalDensity_mono` |
| Add or remove finitely many points | `lowerNaturalDensity_diff_finset`, `upperNaturalDensity_diff_finset`, `lowerNaturalDensity_union_finset`, `upperNaturalDensity_union_finset` |
| Use an existing density limit | `HasNaturalDensity.lower_eq`, `HasNaturalDensity.upper_eq`, `HasNaturalDensity.compl`, `HasNaturalDensity.disjoint_union` |
| Evaluate familiar sets | `HasNaturalDensity.of_finset`, `hasNaturalDensity_arithProg m r hm` for any representative $r$ and $0<m$ |
| Bound unions and complements | `disjoint_lower_density_add_le`, `upperNaturalDensity_union_le`, `lowerNaturalDensity_add_upperNaturalDensity_compl` |
| Exclude upper density one | `disjoint_positive_lower_density_prevents_upper_one` gives $\overline d(A)\le1-\underline d(B)<1$ for disjoint sets with $\underline d(B)>0$ |

`logSum_eq_abel` gives exact finite summation by parts. Writing $A(k)=\texttt{countingFn}\ S\ k$, its formula is

$$
\texttt{logSum}\ S\ X
=\frac{A(X)}{X+1}+\sum_{k=1}^{X} A(k)\left(\frac1k-\frac1{k+1}\right).
$$

`logSum_ge_of_countingFn_ge` takes a bound $dk-C\le A(k)$ for every $k$ and returns $dH_X-C\le\texttt{logSum}\ S\ X$, with $H_X$ the harmonic number. `lowerNaturalDensity_le_lowerLogDensity` gives the corresponding asymptotic inequality for every set. `logSum_add_compl` and `upperLogDensity_add_lowerLogDensity_compl` give the finite and asymptotic complement identities. `upperLogDensity_le_upperNaturalDensity` supplies the upper inequality, and `HasNaturalDensity.hasLogDensity` transports an existing natural density to the same logarithmic density.

## Applying a retarded system

Use `retarded_system_exp_lower_bound` for a natural grid or `retarded_system_real_exp_lower_bound` for real times and real delays. The finite state type can be `Fin m`. Give each state $i$ a finite set of edge labels, a destination $j(e)$, a delay $0<\delta_e\le D$, and a coefficient $A_e\ge0$. Different edge labels may have the same destination.

Both theorems require a growth factor $\lambda>1$, positive weights $w_i$, and two inequalities. First prove the time-independent certificate $w_i\le\sum_e A_e w_{j(e)}/\lambda^{\delta_e}$. Then prove the counting recurrence $\sum_e A_e\phi_{j(e)}(y-\delta_e)\le\phi_i(y)$ for $y>D$. The natural-grid theorem takes pointwise positivity through $D$. The real-time theorem takes monotonicity and positivity at zero. Each yields a **single** $c>0$ valid at every state and every nonnegative time.

`retarded_system_bound_of_floor` accepts an arbitrary state type when the caller supplies a uniform initial bound $c w_i\lambda^n\le\phi_i(n)$ through $D$. This is the variant used below. For a new matrix, the recurrence and base interval are the obligations that connect its numerical certificate to the intended counts.

## The modulo-27 certificate

The concrete proof starts at 5. Its compressed forward map `klParent` follows two or three ordinary Collatz steps at a time. The path $5\to8\to2\to2$ proves that 5 is nonperiodic for this map. Children of a nonperiodic vertex inherit nonperiodicity. A starting integer can hit such a vertex at only one time, so the two child subtrees are disjoint. `klTree_disjoint` records this counting step.

Put $B=21/20$ and $\lambda=41/40$. The population at $(a,n)$ counts distinct positive starting integers through $aB^n$ whose compressed forward orbit visits $a$. Every state has $a\equiv2\pmod3$ and a child $4a$ with delay 29. Set $b=(2a-1)/3$. The second branch depends on $a\bmod9$.

| $a\bmod9$ | Second child | Delay | Height bound |
|---:|---:|---:|---|
| 2 | $2b$ | 6 | $2b\le4a/3\le aB^6$ |
| 5 | none | — | Only the $4a$ subtree is counted |
| 8 | $b$ | 1 | $b\le aB$ |

The first child satisfies $4a\le aB^{29}$. These inequalities put each smaller-budget subtree inside its parent’s cutoff. The table below gives `klResidueWeight`. Checking the divided branch requires one extra ternary digit. Lean checks all 27 admissible parent residues modulo 81 by exact rational arithmetic with `decide +kernel`.

| $a\bmod27$ | 2 | 5 | 8 | 11 | 14 | 17 | 20 | 23 | 26 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $w(a)$ | 2462 | 1023 | 1450 | 2078 | 1182 | 2565 | 2130 | 1000 | 1872 |

`klTree_weighted_lower_bound` gives $(w(a)/10000)\lambda^n\le|\texttt{klTree}(a,aB^n)|$ at every nonperiodic root $a\equiv2\pmod3$. The root itself supplies the initial count. At $a=5$ the weight is 1023. Every counted starter reaches 5 under ordinary `Collatz.iter`, and $5\to16\to8\to4\to2\to1$ supplies the final five steps. `klTree_five_le_predecessorCount` transfers the tree bound to the requested count.

For $x\ge5$, choose $n$ with $5B^n\le x<5B^{n+1}$. The inequalities $5B\le B^{35}$ and $\lambda^{35}/25\le1023/10000$ give the rational prefactor $1/25$. For $1\le x<5$, the counted starting integer 1 suffices. `predecessorCount_one_power_lower_bound` packages the same result with an existential positive constant.

Krasikov and Lagarias report $0.6112620$ for their original level-three system. The exponent proved here comes from the displayed strictly retarded grid and its nine weights. Higher-level instances require their own certified rows and counting recurrences. Sharpe’s level-14 development is an example of the scale of those finite checks. [Krasikov–Lagarias, §6 and Table 2](https://arxiv.org/pdf/math/0205002) · [Sharpe’s level-14 Lean source](https://github.com/msharpe248/collatz/blob/ec8174b567d5cab4960024782210b5f5db02bd3a/lean/Collatz/KL14.lean)

## Verification

```sh
lake env lean Collatz/Theory/KrasikovLagariasAndDensity.lean
```

Lean 4.36.0 with Mathlib v4.36.0 accepts the file. Each of the 46 public theorems has a final `#print axioms` query. Their combined dependencies are `propext`, `Classical.choice`, and `Quot.sound`. A separate downstream module imported the compiled artifact and applied the explicit power bound, the arithmetic-progression density theorem, and its logarithmic consequence. The same import check included the three existing pure-Lean theory modules. To build the importable artifact in a fresh checkout, use `lake build +Collatz.Theory.KrasikovLagariasAndDensity`.
