# T9 · Krasikov–Lagarias bounds for ordinary Collatz predecessors

**For every positive integer $X$, the ordinary Collatz root has at least $X^{21/25}/1000$ predecessors in $[1,X]$.** The level-11 residue certificate gives $21/25=0.84$. For every target $a$ prime to three, the same exponent holds with a target-dependent $c_a>0$ for every $X\ge a$. [T9 formalization](../../Collatz/Theory/KrasikovLagariasLP.lean)

Here $\pi_a(X)$ counts integers $1\le n\le X$ for which $\mathrm{Collatz.iter}(k,n)=a$ for some natural $k$, including time zero. The public theorems `krasikov_lagarias_high_exponent` and `krasikov_lagarias_any_target` filter the closed interval directly. The former uses the constant from `krasikov_lagarias_root_explicit`. [Frozen definition of ordinary iteration](../../Collatz/Statement.lean)

## Why the induction works

A divided predecessor can be smaller than its parent. For example, the side child of 8 is 5. Treating that edge as a positive delay in relative log height would lose the coefficient $(3/2)^\gamma$.

Fix the absolute cutoff $X$. Write $T_X(a)$ for the finite set of positive starts at most $X$ whose trajectory under the grouped map reaches $a$. If $a$ is acyclic, $0<a\le X$, and $b$ is a grouped child, then $T_X(b)\subsetneq T_X(a)$. The parent $a$ witnesses strictness. A path from $a$ back through $b$ would return to $a$ at positive time. Distinct siblings have disjoint subtrees by uniqueness of the hitting time at an acyclic parent. Thus the natural number $|T_X(a)|$ strictly decreases on each induction edge, including $8\to5$. The cutoff restricts the starting integers counted in the tree. [Grouped map, tree and disjointness](../../Collatz/Theory/KrasikovLagariasAndDensity.lean) · [Strict rank and tree comparison](../../Collatz/Theory/KrasikovLagariasLP.lean)

For $a\equiv2\pmod3$, the selected children and their coefficients are

| $a\bmod9$ | Main child | Divided child | Coefficient of the divided weight |
|---:|---|---|---|
| 2 | $4a$ | $(4a-2)/3$ | $(3/4)^\gamma$ |
| 5 | $4a$ | — | — |
| 8 | $4a$ | $(2a-1)/3$ | $(3/2)^\gamma$ |

The main coefficient is $4^{-\gamma}$. For a divided coefficient $d^\gamma$ and actual child $b$, the exact inequality $db\le a$ gives $d^\gamma(X/a)^\gamma\le(X/b)^\gamma$. This accounts for both additive offsets even at small cutoffs. Let $M$ bound the positive weights. At $a\le X<4a$ the vertex itself pays for $w(a)(X/a)^\gamma\le M4^\gamma$. At $4a\le X$ every selected child is within the cutoff, so induction and disjointness give

$$
 w(a)(X/a)^\gamma \le M4^\gamma |T_X(a)|.
$$

For an arbitrary target prime to three, one doubling suffices to reach the required residue in the backward direction. If the resulting vertex has residue five modulo nine, multiplication by four gives a splitting vertex. Its two distinct children cannot both be periodic, since a periodic point of a function has just one periodic predecessor. This gives an acyclic anchor $r\le32a$ whose ordinary orbit visits $a$. Each grouped step is realized by two or three ordinary steps. For $X\ge r$ the tree bound transfers to $\pi_a(X)$. For $a\le X<r$ the target itself contributes one. [Anchor and transfer proofs](../../Collatz/Theory/KrasikovLagariasLP.lean)

For the root prefactor, the anchor $5$ has weight $1{,}897$ and the formal weight cap is $65{,}536\le50w(5)$. Since $\gamma\le1$, the scale costs obey $4^\gamma\le4$ and $5^\gamma\le5$. The product $50\cdot4\cdot5=1000$ gives the stated denominator for $X\ge5$. For cutoffs one through four, the predecessor $1$ suffices.

## Reusing the comparison theorems

- `RetardedSystem.induction` compares a proposed lower bound with a population along finite rows. The hypotheses supply a natural rank, strict descent, the two row inequalities and the bound on terminal states. Both the ordinary-cutoff theorem and the Collatz tree theorem instantiate this comparison.
- `RetardedSystem.affine_floor_power` treats edges $m=\lfloor\alpha n-b\rfloor_+$ with $0<\alpha<1$ and real offsets of either sign. A finite seed interval supplies a positive uniform constant. A common $K\ge1$ with $(1-\alpha)K\ge b+1$ on every edge gives $m+K\ge\alpha(n+K)$. This preserves equality in the weight inequality despite rounding. The eventual version constructs a common induction threshold from the finite set of edges.
- Positivity on the seed interval is necessary. For example, a one-state system with two half-scale branches, weight one and exponent one has exact row equality. Its identically zero population satisfies the recurrence and violates every positive power lower bound.
- `RetardedSystem.rational_row_certificate` certifies rational exponents $p/q$ from nonnegative rational lower endpoints $t_e$. It checks $t_e^q\le\alpha_e^p$ and a rational weighted sum. The transfer to real powers requires $q>0$.

## Finite certificate

| Quantity | Value |
|---|---:|
| Residue modulus $3^{11}$ | 177,147 |
| Positive state weights | 59,049 |
| Divisor $D$ | 10,000 |
| Numerators $A,B,C$ for $1/4,3/4,3/2$ raised to $21/25$ | 3,120 · 7,853 · 14,057 |
| Smallest and largest witness weights | 671 · 65,535 |
| Minimum integer slack for residues 2, 5 and 8 modulo 9 | 2,168 · 7,040 · 1,192 |

Write $N=3^{k-1}$. Entry $v_i$ supplies the weight of $3i+2$ modulo $3^k$. Multiplication by four sends $i$ to $4i+2\pmod N$. The divided child is known modulo $N/3$ in index coordinates. With $m_j=\min_{0\le t<3} v_{(j\bmod(N/3))+tN/3}$, the integer rows are

$$
D v_i\ \le\ A v_{(4i+2)\bmod N}+
\begin{cases}
 B m_{4j} & i=3j,\\
 0 & i=3j+1,\\
 C m_{2j+1} & i=3j+2.
\end{cases}
$$

The finite table certifies feasibility at one chosen rational exponent $p/q$. For each pair $(u,h/l)$ in $\{(A,1/4),(B,3/4),(C,3/2)\}$, the coefficient test is $u^q l^p\le D^q h^p$. Wave 6D used the same three multipliers to enclose the optima of the LPs through level 11. Those computations give certified brackets of width $10^{-4}$. Krasikov and Lagarias proved the classical $0.84$ bound for ordinary root predecessors. [Wave 6D, §1](../wave6/6d-redteam.md) · [Krasikov and Lagarias, *Acta Arithmetica* 109 (2003)](https://arxiv.org/abs/math/0205002)

A direct replay can bypass the minimum over lifts. For each $i=0,\ldots,3N-1$, put $a=3i+2$, $u=(2a-1)/3$, and $W(x)=v_{\lfloor x/3\rfloor\bmod N}$. Subtract $D W(a)$ from $A W(4a)$ and add $BW(2u)$ when $a\bmod9=2$ or $CW(u)$ when $a\bmod9=8$. Nonnegative results across these $3N$ integer inputs check every possible lift, including wraparound at the largest representative.

The witness can be regenerated using integer arithmetic. Start all weights at 65,535. For each row, let $U_i$ be the integer right-hand side above. Form $t_i=v_i+\lfloor U_i/10{,}000\rfloor$, then replace all entries simultaneously by $\lfloor65{,}535t_i/\max_j t_j\rfloor$. Use 86 updates. The SHA-256 of the resulting weights in index order, each encoded as two unsigned little-endian bytes, is `a9529b3650fa21758b2d67d5640d3f9f37f108da9b6b343ffcaf36a6a00bc3d7`.

The Lean elaborator supplies candidate numerals. The proof checks the integer inequalities by kernel reduction. The 729 batches each cover 27 parent indices in each of the three residue types. A soundness lemma identifies each entry selected by the finite checker with its actual residue weight, including across a period boundary. The induction and the bridge to ordinary iteration use those verified rows.

## Kernel audit

The project pins Lean and Mathlib to v4.36.0. The verification command from the repository root is

```sh
lake env lean Collatz/Theory/KrasikovLagariasLP.lean
```

The final run completed in **52.23 seconds** with exit status zero and no warnings. All 15 public theorems and the certificate definition have individual `#print axioms` checks at EOF. Each reports only `propext`, `Classical.choice` and `Quot.sound`. The module contains no proof placeholders, custom axioms or native decision shortcuts. The SHA-256 of the frozen statement file is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.

The theorem counts existential hits under the frozen unaccelerated iteration. A power lower bound with $\gamma<1$ permits orbits outside the target's basin and leaves the universal Collatz conjecture open.
