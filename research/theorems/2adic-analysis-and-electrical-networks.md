# Stage-2 Certified Dossier #42 — Parity Secants, Volkenborn Integrals and Electrical Current on Collatz Inverse Trees (Continents 151–152)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 121A and Cross-Model Hostile Referee Certification Wave 138; errata `E1`–`E2` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) **remains open**. Nothing here proves or disproves it.
>
> **External dependency map (`[R]`):**
> - **Published input (classical, reproved here):** R. Lyons, *Random walks and percolation on trees*, Ann. Probab. 18 (1990) 931–958. The flow, percolation and resistance thresholds of §152.1 are proved inline.
> - **Repository input with an external-review flag (load-bearing for the lower half of $\mathrm{br}=1+1/q$):** the stationary information engine, Lemma 19.1 of [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md) §2. The lower-bound flow of §152.1 re-derives it rather than citing it, but the argument is the same, and Dossier #19 recommends external expert review of that lemma (`E2`). The upper bound (U), every finite certificate, transience, finite resistance, zero speed, and all of Part I are independent of it.
> - **Repository inputs (orientation and audit vocabulary only):** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md), [`docs/STATUS.md`](../../docs/STATUS.md), the fusion convention of [Dossier #21](./rotating-local-limit-and-fusion-graphs.md) §6 (that dossier is partly conditional on its inputs (PT) and (D7); the resistance theorem below is self-contained, `M2`), and the Theorem M audit rows from the Wave 60, 82, 99A, 110A and 115B autopsies.
> - The Stage-1 record is the [Wave 121A autopsy](../autopsies/wave121a-c151-2adic-analysis-and-c152-electrical-networks.md) (Tests 178–179). The sparse-escape repair (`E1`) first appeared in the [Wave 122A autopsy](../autopsies/wave122a-c155-algorithmic-info-dst-and-c156-stat-mech.md).
>
> **Scope boundary:** permanent theory, exact finite certificates and fast-kill controls.
> - **Part I (C151)** treats the $2$-adic analysis of $T^k$, the parity coordinate $\Phi$ and its inverse.
>   - §151.1: exact Mahler and Van der Put expansions. $A_{T^k}=P/D^2$ with $\liminf v_2(a_n)/n=2^{1-k}$. Sharp isometry envelope $v_2(a_n)\ge\lfloor\log_2n\rfloor+1$. Inverse spikes $m(n)+s(n)-1\le v_2(a_n(\Phi^{-1}))$ with a finite upper bound. Exact mod-$2^h$ periodicity of $2^{-k}a_{2^k+j}(\Phi)$ for $0\le j\le16$. Carry-free nonlinearity.
>   - §151.2: nowhere differentiability of $\Phi$ and $\Phi^{-1}$ with exact secant cluster sets: $D\Phi(0)\subsetneq1+4\mathbb Z_2$, $D\Phi(-1)=\overline{\langle3\rangle}$, $D\Phi(1)=D\Phi(\text{Haar-a.e.})=\mathbb Z_2^\times$.
>   - §151.3: $I_V(\Phi^{-1})=1/2$ and $V_N(\Phi)\in-1/6+2\mathbb Z_2$. Two-disk Berkovich survivor set $\mathbb Z_2$, equilibrium measure Haar, repelling radius $2^{-S}$.
> - **Part II (C152)** treats electrical networks on the inverse tree $\mathcal T_1$ and on the clipped graphs $G_N,G_N^+$.
>   - §152.1: $\mathrm{br}(\mathcal T_y)=4/3$ ($q=3$, $p_c=3/4$) and $6/5$ ($q=5$, $p_c=5/6$) at every positive unit root, preserved by the sparse $O(\log X)$ escape (repaired proof, `E1`).
>   - §152.2: certified $5.80823908\le R_{\mathrm{eff}}(1\leftrightarrow\infty)=G(1,1)\le5.80823911$ and $p_{\mathrm{esc}}(1)\in[0.17216922,0.17216923]$ across 10 trees. Transient simple random walk on $\mathcal T_1$ has speed exactly $0$.
>   - §152.3: $G_N$ is disconnected for $N\ge3$. $R_{\max}(G_N^+)=\Theta(1)$, with exact diameters through $N=2048$, and cover time $\Theta(N\log N)$.
> - Both proposed global exclusion tests stop at Gate 0. **[H] No positive engine survives against the frozen statement.**

Erratum and note labels (`E1`–`E2`, `M1`–`M12`) refer to the Referee Certification Record at the end.

**[P] Principal conclusions.** Both directions of the parity coordinate are nowhere differentiable. At zero the forward secant limits miss entire residue classes, whereas at 1 every unit occurs. The inverse Volkenborn integral equals $1/2$. The deterministic unit-root integer trees have branching number $1+1/q$ for $q=3,5$ and the offsets tested here. Simple random walk on the full standard inverse tree is transient **with speed zero**. Adding the consecutive path to the clipped shortcut graph bounds the resistance diameter by a constant and gives cover time $\Theta(N\log N)$.

**[C]** For the tree rooted at 1, the resistance to infinity is in $[5.80823908,5.80823911]$. All numeric certificates use integer computations, rational inequalities or outward rounding. The accompanying digest manifest and executable replay cover the finite tables. Computation does not certify the asymptotic arguments.

**[H]** Open in this manuscript are convergence of the forward Volkenborn averages, a general finite upper bound and the unbounded-excess question for the forward Mahler coefficients, and a closed value for the carry-free branching number. None of the results excludes an additional positive cycle or divergent orbit. The conjecture remains open.

## Scope and Gate 0

**[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), definitions `step`, `iter`, `Conjecture`]** The target asks that every positive natural number reach 1 under the unshortened map. Its frozen SHA-256 is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. **[P]** Throughout we use $T(x)=x/2$ for even $x$, $(3x+1)/2$ for odd $x$, unless an alternative multiplier and offset are specified. Each odd shortcut combines the odd step and forced halving. The omitted intermediate number is positive even, so the reach-1 question is unchanged. Degrees, clocks, trees and clips here all refer to the shortcut. No Lean code was written or modified.

**[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md), §§1–3, and [`docs/STATUS.md`](../../docs/STATUS.md), §§1–2, in particular Tests 28, 28b, 53, 93, 117, 132, 137, 153 and the nonlinear isometry entry]** These give the screening criteria. We test two proposed implications, with the completed analysis retained as independent mathematical results. The direct flow construction avoids [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md) §3.3, but it reuses the stationary information engine of that dossier's §2 (Lemma 19.1), which carries an open external-review recommendation (`E2`). There is no claim of historical priority.

**[P] Probe A, arithmetic selection by local analysis.** A counterexample supplies a positive integral $x$ with all $Q(x)$ suffixes avoiding $Q(1)$. For a cycle it supplies a periodic code with a positive integral fixed point of its return branch. At length $n$, let the cost be the number of mismatches to the actual prescribed prefix and its affine return data. The encoder pays zero at every length. **[H]** A successful exclusion would need a strictly positive cost, for example at least $\epsilon n$, forced by a domain-independent incompatibility of these data with integrality and positivity. **[P] Kill.** Local affine expansion and the secant identities alone impose zero such penalty. All periodic codes already have a rational fixed point in $\mathbb Z_2$ by solving the branch equation. The cycling controls realize the identities at positive integer points. In particular scaling a solution by an odd $d$ gives $T_{3,d}(dx)=dT_{3,1}(x)$ and $Q_{3,d}(dx)=Q_{3,1}(x)$. This transports the entire analytic coordinate, even when the positive integer basins differ.

**[P] Probe B, current and basin coverage.** An omitted start supplies a second forward component. If that start is a multiple of 3, strip powers of 2 until odd and take its odd step to obtain a 3-unit outside the root component. Thus the omitted component supports its own transient inverse network. **[H]** One proposed obstruction would bound the number of disjoint positive-capacity components by one. A quantitative version would force total flow demand at depth $n$ above available capacity by an unbounded factor. **[P] Kill.** The capacity calculations are per component. Two copies can each route unit current, with a disjoint union of level cuts supplying the sum of the two capacities. On the actual cycling multiplier-3 controls even the exponential growth rates coincide. No shared bottleneck appears. Adding the consecutive path forces connectedness regardless of the missing dynamical attachments.

**[H] Ranked gap ledger.** (1) A pointwise arithmetic restriction tying the fixed offset $+1$ and integer carries to the positive lifts, with a strict margin. (2) For the current proposal, a global constraint coupling disjoint trees to one common resource that is exhausted by the first basin. **[P]** Neither proposed exclusion survives the controls. There is zero improvement in a verified Collatz floor, including at $2^{71}$. The following proofs concern the requested analytic and network questions only.

### Five executable controls

**[C]** The first block of `controls.out` gives the least chosen root, shortcut period, odd count and maximum label on the cycle. In characteristic two the integer is the bit mask in ascending powers of $z$. The last row reports the number of changed odd offsets over 512 ray transitions and the final bit length (`M6`).

```text
map offset root period odds max
3 1 1 2 1 2
3 -1 1 1 1 1
3 -1 5 3 2 10
3 -1 17 11 7 136
3 5 1 3 1 4
3 5 5 2 1 10
3 5 187 27 17 4162
5 1 1 5 2 8
5 1 13 7 3 208
5 1 17 7 3 108
CF 1 1 1 1 1
CF 13 1 3 2 7
CF 13 13 1 1 13
CF 31 1 4 3 14
CF 31 31 1 1 31
CF 35 1 5 1 16
CF 35 7 3 2 21
CF 35 13 2 1 26
CF 35 35 1 1 35
edits 245 bits 303
```

**[P]** The first three controls use $3x-1$, $3x+5$, $5x+1$. For a word of length $S$ and odd count $K$ the fixed-point equation is $(2^S-q^K)x=dU$ with $U$ the positive word numerator obtained by composing the branches. **[C]** The code checks this equation including $x=187$ where $\gcd(U,2^S-3^K)=(2^S-3^K)/5$. The fourth control uses the polynomial rule with XOR and the indicated masks. **[P]** The fifth uses the odd ray starting at 7, choosing $d=1$ if $3x+1\equiv2\bmod4$, otherwise $d=7$. Every next value is odd and exceeds $3x/2$. Define $d=1$ elsewhere. This is one well-defined function with only $O(\log X)$ changes through $X$. A separate two-edit map with $d(5)=d(11)=7$ cycles through $5,11,20,10$. Both preserve the bounded-offset conditions. Sparse integer edits need not define a continuous 2-adic map. They test edit-stable and fusion conclusions, not an assumed analytic continuation of the edited rule.

## 151 · Functional analysis of the parity coordinate

### 151.1 · Exact interpolation and two different rates

**[P] Setup.** Write $Q(x)=\Phi(x)=\sum_{i\ge0}2^i(T^i(x)\bmod2)$, $H=\Phi^{-1}$ and allow odd integers $p,d$ in the odd branch $(px+d)/2$. Put $s_k(x)=\sum_{i<k}(T^i x\bmod 2)$, $s(n)=\operatorname{popcount}(n)$, $m(n)=\lfloor\log_2 n\rfloor$ for $n>0$, and $v=v_2$ with $v(0)=+\infty$. Two inputs differing by $2^k u$, $u$ odd, take the same first $k$ branches and then differ by the odd number $p^{s_k(x)}u$. Thus $Q$ preserves distances and induces bijections at every finite precision, hence has an isometric inverse. Undoing the branches gives, for $j_1<j_2<\cdots$,
$$
 H\Big(\sum_i2^{j_i}\Big)=-d\sum_{i\ge1}2^{j_i}p^{-i}.
$$
Indeed the omitted tail after $k$ input digits is a multiple of $2^k$. Both maps obey $f(2x)=2f(x)$.

**[P] Van der Put.** For $n=2^m+r$, $0\le r<2^m$, put $Y=T^m(r)$, $b=p^{s_m(r)}$. With the constant basis function at zero and $\mathbf1_{n+2^{m+1}\mathbb Z_2}$ elsewhere, the three coefficients are
$$
\begin{aligned}
 B_n(T^k)&=\begin{cases}2^{m-k}p^{s_k(r)}&m\ge k,\\
 T^{k-m}(Y+b)-T^{k-m}(Y)&m<k,\end{cases}\\
 B_n(Q)&=2^m\sum_{i\ge0}2^i\big((T^i(Y+b)\bmod2)-(T^iY\bmod2)\big),\\
 B_n(H)&=-d\,2^m p^{-1-s(r)} .
\end{aligned}
$$
All three constant coefficients vanish. The first two formulas split the common prefix at $\min(m,k)$ or $m$, respectively. The last adds one high bit to the inverse sum. Both coding coefficients have valuation exactly $m$. Summing the series through a fixed digit gives the function at the corresponding truncated input by telescoping, proving convergence to the function.

**[P] Mahler.** Write $E f(x)=f(x+1)$, $\Delta=E-1$, $a_n(f)=\Delta^nf(0)$, $A_f(u)=\sum_{n\ge0}a_n(f)u^n$. Equivalently
$$
 A_f(u)=\frac1{1+u}\sum_{j\ge0}f(j)X^j,\qquad X=\frac{u}{1+u},
$$
by extracting the binomial sum. When $a_n\to0$, $\sum_n a_n\binom{x}{n}$ converges uniformly since $\binom{x}{n}$ is integral on the dense nonnegative integers and hence on $\mathbb Z_2$. Binomial inversion there, then continuity, proves the representation.

For $(p,d)=(3,1)$,
$$
 T(x)=x/2+(2x+1)(1-(-1)^x)/4,\qquad
 a_0=0,\quad a_1=2,\quad
 a_n=-(n+1)(-2)^n/4\quad(n\ge2).
$$
In particular $v(a_n)=n-2+v(n+1)$ for $n\ge2$. This follows by differencing $z^x$ at zero to get $(z-1)^n$ and applying $z\partial_z$ for $xz^x$ before setting $z=-1$.

For every $k\ge1$, set $q=2^k$, $D=(1+u)^q-u^q$, $C_r=T^k(r)$ and $b_r=p^{s_k(r)}$. A single rational series gives every coefficient,
$$
 A_{T^k}=P/D^2,\qquad
 P=\sum_{r<q}u^r(1+u)^{q-1-r}(C_rD+b_ru^q).
$$
Indeed $T^k(r+qj)=C_r+b_rj$ and the geometric and arithmetico-geometric series give this numerator. Explicitly $a_n=[u^n]P\sum_{l=0}^n(-1)^l(l+1)(D-1)^l$, an integer formula also evaluating its valuation exactly, including zeros.

**[P] Exact exponential rate for $p=3$.** We have $\liminf_{n\to\infty}v(a_n(T^k))/n=2/q$. For $0<i<q$ the coefficient $\binom qi$ has valuation at least $k-v(i)\ge2i/q$ by multiplying by $i$ and considering $i\le q/2$ and $i>q/2$ separately. Thus $v(a_n)\ge\max(0,\lceil2(n-2q+1)/q\rceil)$ by the polynomial formula. For the converse, some root $\zeta$ of $X^{q/2}+1$ in $\mathbb C_2$ satisfies $\sum_{r<q}b_r\zeta^r\ne0$. Otherwise this polynomial of degree below $q$ would be divisible by $X^{q/2}+1$, forcing $b_0=b_{q/2}$ although these are $1,3$. Reduction modulo the maximal ideal gives $\zeta\equiv1$ by repeated squaring. In $(1+(\zeta-1))^{q/2}+1=0$, all intermediate terms have valuation greater than one, so $v(\zeta-1)=2/q$. At $u=\zeta/(1-\zeta)$ we have $D=0$ and $P\ne0$. A strictly larger liminf would make $A_{T^k}$ converge there, contradicting $D^2A_{T^k}=P$.

For $p=3$ the maximal closed $\mathbb Q_2$ balls of single-series analyticity inside $\mathbb Z_2$ have radius $2^{-k}$. The displayed affine formula works there. The sibling inside the parent ball changes the final parity and hence the slope by a factor of $3$ or $1/3$. A single power series about the center agreeing with one affine branch near the center must have those same coefficients, since a first nonzero term of the difference would dominate sufficiently near the center. The individual affine polynomials themselves extend everywhere.

**[P] Exact coding coefficients.** For $Q$ and $H$, respectively, the following bit formulas require no extension of an integer orbit past a requested precision in the forward case, or past the input length in the inverse case.
$$
\begin{aligned}
 a_n(Q)&=\sum_{i\ge0}2^i\sum_{j=0}^n(-1)^{n-j}\binom nj
 \mathbf1_{\{j\bmod 2^{i+1}\in S_i\}},\\
 S_i&=\left\{-d\sum_{l=1}^{s(w)}2^{j_l(w)}p^{-l}\bmod 2^{i+1}:2^i\le w<2^{i+1}\right\},\\
 a_n(H)&=-d\sum_{j=1}^n(-1)^{n-j}\binom nj\sum_{l=1}^{s(j)}2^{j_l(j)}p^{-l}.
\end{aligned}
$$
Here $j_l(w)$ is the position of the $l$th one from the right, starting positions at zero. The inverse formula identifies $S_i$ exactly with the inputs giving parity one at time $i$, proving both identities.

**[P] Sharp lower envelope.** For any isometry $f$ of $\mathbb Z_2$ into itself,
$$
 v(a_n(f))\ge m(n)+1\qquad(n\ge2).
$$
Indeed $(f(x)-x)/2$ has differences bounded in norm by those of $x$, since corresponding unit quotients are odd. For such a Lipschitz function $g$, $\Delta^ng$ is divisible pointwise by $2^{m(n)}$. Induct on the dyadic blocks. At $n=2^m$ use $\Delta^n=E^n-1-\sum_{0<j<n}\binom nj\Delta^j$, with $v\binom nj\ge m-v(j)$ by $j\binom nj=n\binom{n-1}{j-1}$. Further differences preserve this divisibility. Applying this to $g=(f-\mathrm{id})/2$ proves the claim and the convergence needed above.

For the target, **both** $Q,H$ have $a_2=0$, $v(a_{2^m})=m+2$ for $m\ge2$ and $v(a_{3\cdot2^j})=j+2$ for $j\ge0$. In fact $a_3(Q)=-20/3$ and $a_3(H)=4/9$ by direct evaluation ($Q(1)=-1/3$, $Q(3)=-23/3$). For either map $f(2x)=2f(x)$ gives
$$
 a_{2n}=2a_n-\sum_{h=1}^n 2^h\binom nh a_{2n-h}
$$
by expanding $(E^2-1)^n$. Thus $a_4=-4a_3$. For $n=2^m\ge4$ the terms with $h=1,2$ have scalar coefficient valuation $m+1$, and those with $h\ge3$ have scalar valuation at least $m+2$ (`M5`). Since every $a_{2n-h}$ has valuation at least $m+1$, the sum vanishes modulo $2^{m+4}$. For $n=3\cdot2^j$ the $h=1$ index has $m(2n-1)=m(n)+1$, and $h\ge2$ supplies two extra factors of two. Thus the error vanishes modulo $2^{m(n)+3}$, proving the two inductions.

**[P] Inverse spikes and finite upper bound.** For $p=3,d=1$ and all $n\ge3$,
$$
 m(n)+s(n)-1\ \le\ v(a_n(H))\ \le\
 \left\lfloor\log_2\left(3^{\lfloor\log_2(n+1)\rfloor}\,n2^{n-1}/3\right)\right\rfloor .
$$
The nonvanishing step in the upper bound uses a finite **[C]** base check below. In particular, the inverse excess is unbounded even on the explicit subsequence $2^j-1$.

For the lower bound let $t=1/p$. Splitting the ordinary series into even and odd indices with $H(2x+1)=2tH(x)-dt$ gives
$$
 A_H(u)=\frac{-dt u}{1+2u}
 +\frac{2(1+(1+t)u)}{1+2u}\,A_H\!\left(\frac{u^2}{1+2u}\right).
$$
In fact the bound holds for all odd $p,d$. The first term at $n$ has valuation $n-1\ge m(n)+s(n)-1$ (increase $n$ by one, starting at one). For each $j\ge1$, the multiplier of $a_j$ at $n=2j+h$ has valuation at least $h+1$, by the binomial expansion and $1+t$ even. Now $s(n)\le s(j)+s(h)$ and
$m(n)-m(j)\le1+h-s(h)$. For $h=0,1$ the difference is one, for $h=2,3$ it is at most two, and for $h\ge4$ it is at most $\lceil\log_2(2+h)\rceil\le1+\lfloor h/2\rfloor\le1+h-s(h)$, using $2+h\le2^{1+\lfloor h/2\rfloor}$ by steps of two. Induction proves the claim.

For the upper bound put $Z(j)=-H(j)$ as a real rational. Then $0\le Z(j)\le j/3$ by the bit formula. Its denominator divides $3^{\lfloor\log_2(n+1)\rfloor}$ for $j\le n$ since $j\ge2^{s(j)}-1$. This gives the bound by absolute summation as soon as the numerator is nonzero. We prove $\sum_j(-1)^j\binom nj Z(j)>0$. For $3\le n\le512$ this is **[C]** checked by integer differences after multiplying by $3^9$. For $n\ge512$ pair even $j=2x$ with $j+1$ (out-of-range weights zero). For $j\ge2n/5$, $Z(x)\ge9/10$ because $Z(2y)=2Z(y)$ and $Z(2y+1)=(2Z(y)+1)/3$ give $Z(y)\ge1-(2/3)^l$ for $y\ge2^{l-1}$ by induction, and $x\ge32$. Hence
$$
 \frac{Z(j+1)}{Z(j)}\le14/27,\qquad
 \frac{\binom n{j+1}}{\binom nj}\le3/2 .
$$
Each such pair contributes at least $(2/5)\binom nj$. The normalized binomial mass of the other even indices is at most $\delta=(5/6)^n(3/2)^{2n/5}$ by weighting with $(2/3)^j$ and using the binomial theorem. Their partners are below $2n/5+1$ and hence have normalized mass at most $(3/2)\delta$ by the same weighting. This bounds the loss by $n\delta/2$. In fact $(n+1)\delta<1/10$ at $512$ by taking fifth powers and thereafter by successive ratios, since $(5/6)^5(3/2)^2<98/100$ and $(514/513)^5(98/100)<1$. The positive contribution is at least $(2/5)(1/2-\delta)$ after normalization, proving strict positivity.

**[P] Forward upper bounds and [H] remaining question.** The even recurrence supplies exact finite upper bounds on the two families above. The next section treats seventeen more families. For arbitrary $n$, if all $1\le j\le n$ reach $1$ within $L$ shortcuts, then $3Q(j)$ is integral with absolute value $<3\cdot2^L$ by the periodic suffix $Q(1)=-1/3$. Hence either $a_n(Q)=0$ or $v(a_n(Q))\le n+L+1$. This estimate is conditional. **[H]** No unconditional finite upper bound for every $n\ge3$ or resolution of bounded versus unbounded forward excess is obtained here. A single zero at $n=2$ cannot decide an asymptotic question.

**[P] Carry-free interpretation.** For $T(f)=f/z$ on even series and $((1+z)f+1)/z$ on odd series, literal translation by $1$ has order two in characteristic two, so $\Delta_1^2=0$. There is no direct ordinary Mahler basis from that operator. Instead use squarefree monomials in the input bits. For each finite nonempty support $S$, the coefficient is the XOR of the function values on all subsets of $S$ by Boolean inversion (each proper subset occurs an even number of times upon a second inversion). The inverse formula replaces $2,p,d$ by $z,1+z,1$ with sign immaterial. Its coefficient is
$$
 z^{\max S+\#S-1}(1+z)^{-\#S}.
$$
Only terms at the highest bit survive cancellation over higher digits, and each optional lower bit multiplies the sum by $1+(1+z)^{-1}$. The forward coefficients are given by the subset formula with the same substitution in the parity sets $S_i$ above, summing in characteristic two. The series converge since coefficients involving a bit at position $m$ are divisible by $z^m$ by pairing subsets. In particular the mixed coefficients of the inverse are nonzero. Neither map is linear. For direct comparison one can also transport both functions to $\mathbb Z_2$ by matching digit strings, using ordinary integer differences **only after** this transport.

**[C] Certificate.** `mahler.py` emits in `mahler.out` the complete arrays at $n=0,\ldots,512$ modulo $2^{24}$, plus the squarefree arrays modulo $z^{24}$ as little-endian bit masks. It computes with 48 digits, checks both compositions and the Van der Put valuations, checks the inverse signs above, and tests the rational series for $k=1,\ldots,6$ through order $4\cdot2^k-1$. The summary below gives, over $3\le n\le512$, the number of zeros, number attaining excess one, maximum **finite** excess $v(a_n)-m(n)$, and first maximizing index. The two extra carry-free zeros follow from transported $Q(j)=-j$ for $0\le j\le4$ by direct iteration.

| Map | $Q$ (zeros, hits, max, first) | $H$ (zeros, hits, max, first) |
|---|---|---|
| $3x+1$ | 0, 138, 12, 40 | 0, 8, 17, 414 |
| $3x-1$ | 0, 146, 19, 386 | 0, 8, 17, 414 |
| $3x+5$ | 0, 138, 14, 398 | 0, 8, 17, 414 |
| $5x+1$ | 0, 0, 10, 503 | 0, 0, 22, 301 |
| Carry-free, transported | 2, 196, 12, 472 | 0, 151, 9, 113 |

### A finite test for infinite families of forward coefficients

**[P]** There is more structure than a list of initial differences shows. For each fixed $j$ for which all starts $0,\ldots,j$ have reached $\{0,1,2\}$ by time $u$, the normalized coefficient
$$
 B_j(k)=2^{-k}a_{2^k+j}(Q)
$$
modulo $2^h$ is periodic in $k\ge u+h$ with period dividing $2^{h-2}$ for $h\ge4$. The conclusion concerns the exponent $k$. It imposes no stopping-time hypothesis on starts of size $2^k$.

For an isometry $f$ put $D_l(f)=2^{-l}\Delta^{2^l}f(0)$ and $f_*(x)=(f(2x)-f(0))/2$. With $n=2^l$, expansion of $(E^2-1)^n=(\Delta^2+2\Delta)^n$ shows
$$
 D_{l+1}(f)-D_l(f_*)=-\frac1{2n}\sum_{i=1}^n2^i\binom ni a_{2n-i}(f)\equiv0\bmod 2^{l+1}
$$
for $l\ge1$. Indeed $i+v_2\binom ni\ge l+1$ and $v_2(a_{2n-i})\ge l+1$. Apply this repeatedly to $f(x)=Q(s+x)$ for $0\le s\le j$. After $k-h$ reductions the function, up to an additive constant, is
$$
 Q\left(b_s+A_s x\right),\quad b_s=T^{k-h}(s),\quad A_s=3^{s_{k-h}(s)} .
$$
Consequently $B_j(k)$ modulo $2^h$ is the $j$th difference in $s$ at zero of $D_h$ of these functions.

Changing $k$ by $2^{h-2}$ fixes $b_s$ and either fixes $A_s$ or multiplies it by $3^{2^{h-3}}\equiv1\bmod 2^{h-1}$ by repeated squaring. If $A'-A$ has finite valuation $v$, the change of $D_h(Q(b+A x))$ is divisible by $2^{v+1}$. In its normalized binomial sum, each $1\le i\le 2^h$ contributes a change of valuation exactly $v$, since the isometry contributes $v+v_2(i)$ and the binomial has valuation $h-v_2(i)$. The latter identity follows from $\binom{2^h-1}{i-1}$ odd, by expanding $(1+X)^{2^h}$ modulo 2 and dividing by $1+X$. An even number of odd units sum to an even number. This proves periodicity.

**[C]** For $0\le j\le16$, $u=100$ suffices by direct iteration. The rows marked max give $j$ and the **exact maximum** of $v_2(B_j(k))$ for every tail $k\ge k_0$ with $k_0\ge119$. The two intermediate rows list $j,h$, the count and the surviving residues modulo $2^{h-2}$ for which $2^h\mid B_j(k)$. In particular $v_2(a_{2^k+6})=k+18$ precisely for $k\equiv6593,55745\bmod65536$ in this range.

```text
max 0 2
max 1 3
max 2 4
max 3 3
max 4 3
max 5 3
6 18 2 6593 55745
6 19 0
max 6 18
max 7 5
max 8 3
max 9 4
max 10 3
max 11 6
max 12 11
max 13 5
max 14 3
max 15 4
max 16 3
```

**[P] Certificate logic.** At precision four test every residue, then lift each zero through its two possible next residues. A nonzero residue fixes the exact valuation throughout its class. Every surviving class contains arbitrarily large exponents. The code evaluates one representative at least $100+h$ and stops with no survivors by precision 19 for all listed offsets. It forms the alternating binomial row by stripping powers of two and updating the odd factor by modular division, with inverse iteration $x\mapsto x(2-ax)$ squaring the error for odd $a$. The parity routine takes four 12-bit blocks by the common-prefix identity, retaining at least 48 correct code bits. Only $2h\le38$ bits before normalization are needed. For large exponents the finite prefix of the trajectory is followed by exact cycling and modular exponentiation. This shows that a finite large excess can repeat infinitely often even when the excess is bounded on each listed family.

### 151.2 · Secant limits, everywhere

**[P] An exact digit description.** Take the target $p=3,d=1$. For $x=H(y)$ write $y=r_k+2^k b_k$ with $0\le r_k<2^k$ and put $w_k=s(r_k)$. Define the following finite calculation for each $h\ge1$.

* Retain exactly the pairs $(a,e)=(b_k\bmod 2^h,3^{w_k}\bmod 2^h)$ occurring infinitely often. This is a specification by the recurrent marked factors of a given digit string. For an eventually periodic string one only has to follow a finite cycle of phases and residues.
* Form the set
$$
 C_h(y)=\bigcup_{(a,e)}\left\{
 e(t-a)(H(t)-H(a))^{-1}\bmod 2^h:
 0\le t<2^h,\quad t\not\equiv a\bmod 2
 \right\}.
$$
All quantities on the right use finite binary sums. Then
$$
 DQ(x)=\{u:u\bmod2^h\in C_h(y)\text{ for every }h\},\qquad
 DH(y)=\{u^{-1}:u\in DQ(x)\}.
$$

Indeed $H(r_k+2^k t)=H(r_k)+2^k3^{-w_k}H(t)$, so a change first at bit $k$ gives exactly the displayed quotient for $Q$. Each recurrent pair permits every indicated continuation. Conversely any convergent sequence with $k\to\infty$ gives a recurrent pair at each fixed precision by finiteness. Choosing successively larger $k$ for the prescribed residues proves sufficiency. The same input pairs in reverse give the reciprocal rule by isometry. This describes arbitrary points without assuming eventual periodicity or normality.

**[P] No derivative anywhere.** If $H$ had a derivative at $y$, pass to a subsequence on which $(b_k,3^{w_k})\to(b,e)$ by compactness. For every $t$ of opposite parity to $b$, continuity and the formula force the same value of $(H(t)-H(b))/(t-b)$. Hence $H$ is affine on the opposite parity ball. Both restrictions $H(2z)=2H(z)$, $H(2z+1)=(2H(z)-1)/3$ would individually force global affinity, contradicted by $a_3(H)\ne0$. This proves the assertion for $H$ and by reciprocity for $Q$, including zero. Strict differentiability, in which both endpoints may move to the point, implies pointwise differentiability and fails as well.

**[P] Closed sets at specific points.** Let $G=\overline{\langle 3\rangle}=\{u:u\bmod8\in\{1,3\}\}$. Indeed $v_2(9^{2^i}-1)=3+i$ by squaring, so powers of 9 exhaust $1+8\mathbb Z_2$ at every precision. For a suffix $a$, the possible inverse secants with opposite parity, before the prefix factor, are modulo 8
$$
 \{1,5\}\ (a\text{ even}),\qquad
 \{5\}\ (a\equiv1\bmod4),\qquad
 \{1\}\ (a\equiv3\bmod4).
$$
Substitute $H(0),\ldots,H(7)\equiv(0,5,2,3,4,1,6,7)\pmod8$ from the bit formula and use that odd residues are self-inverse modulo 8.

* At $x=0$ the set is proper, even contained in $1+4\mathbb Z_2$. Explicitly it is the inverse limit of the sets
$$
 \left\{-3(1+2v)/(1-2H(v))\bmod 2^h:0\le v<2^{h-1}\right\}.
$$
This follows by taking $t=1+2v$. Every displayed residue at every precision extends to an actual point of the set using the same integer $v$. In particular this is an exact membership tree with no dead vertices. It misses some residues even in that congruence class.
* At $x=-1$ the suffix is always $-1$, hence the answer is $G$. The prefix phases fill $G$, and even one secant in $G$ suffices. At $x=1$, $y=-1/3$ has alternating bits starting with 1. At the even suffixes the prefix counts run through consecutive integers. Thus the secants with residues 1 and 5 supply $G\cup5G=\mathbb Z_2^\times$. At $x=1/3$ we have $T(x)=1$, so the suffix answer is multiplied by 3 and is again all units. The latter point is preperiodic.
* At Haar-almost every $x$ the answer is all units. Prefix bijection makes the bits fair and independent. For fixed $h$ and order $m$ of 3 modulo $2^h$, an upcoming block of $m+h$ bits can realize any specified count phase at its first $m$ bits' end and any specified next $h$ bits, with conditional probability at least $2^{-m-h}$. The probability of failing for $j$ disjoint blocks is at most $(1-2^{-m-h})^j$. Restart after each finite time and intersect countably many full-measure events. All pairs recur, giving the two cosets as before.

**[C]** The exact zero-set residues and counts from the inverse sum are

```text
D0 mod 64 1 17 21 29 33 45 49 53 61
D0 counts bits 1..14 1 1 2 3 5 9 15 27 49 89 163 301 564 1053
```

**[P] Control.** In the polynomial system use $z^k$ in place of $2^k$ and $(1+z)^{w_k}$ for the unit factor. The identical compactness argument applies, because a finite coefficient field makes every digit space compact and either affine parity restriction again implies global affinity. The inverse mixed coefficient above forbids that. Even abstract $\mathbb F_2$-linearity would not by itself imply a derivative over $\mathbb F_2((z))$.

### 151.3 · Actual Volkenborn sums

**[P]** Write $V_N(f)=2^{-N}\sum_{r<2^N}f(r)$ with nonnegative representatives. For $N\ge k$ split by $r\bmod 2^k$. Each remaining index runs from zero through $2^{N-k}-1$ and averages $(2^{N-k}-1)/2$. The slopes in that index sum to $\sum_w3^{s(w)}=4^k$. With $P_k=\sum_{r<2^k}T^k(r)$ one obtains
$$
 V_N(T^k)=2^{-k}P_k+2^k(2^{N-k}-1)/2,\qquad
 I_V(T^k)=2^{-k}P_k-2^{k-1}.
$$
Here is a closed finite form with only powers and ordinary least residues, no orbit evaluations. For $A=\{j_1<\cdots<j_l\}\subseteq\{0,\ldots,k-1\}$ put $U_A=\sum_{i=1}^l 2^{j_i}3^{l-i}$ and $r_A=[-U_A3^{-l}]_{2^k}$. Then
$$
 I_V(T^k)= 2^{-2k}\sum_A (3^{|A|}r_A+U_A)-2^{k-1}.
$$
Indeed this is the prefix affine formula and each word occurs once. The only Bernoulli constant needed is $B_1=-1/2$. In particular $I_V(T)=0$, as the two progressions are $j,3j+2$ and $V_N(T)=2^{N-1}$. At $k=2$ the result is $3/4$.

**[P] Inverse integral.** Even and odd inputs and the inverse recursion give $V_{N+1}(H)=\frac43V_N(H)-\frac16$, $V_0=0$. Thus
$$
 V_N(H)=\tfrac12(1-(4/3)^N),\qquad I_V(H)=1/2 .
$$
This also shows why simply using the permutation modulo $2^N$ can change the limit.

**[P] Forward integral, exact remainder and obstruction.** For $L=2^N$ write $w=Q(r)\bmod L$ in $[0,L)$, $z_w=T^N(r)$. Then
$$
 V_N(Q)=(L-1)/2+\sum_{w<L}Q(z_w),\qquad
 z_w=-3^{s(w)}\,b_w,\qquad b_w=(H(w)-[H(w)]_L)/L.
$$

The first comes from dropping $N$ code digits and the second from the inverse prefix formula. The inverse integral calculation gives $\sum b_w=1-L/2-(4/3)^N/2$, odd for $N\ge2$. Hence $P_N$ is odd and $v_2(I_V(T^N))=-N$ for $N\ge2$. Also $Q(z)\equiv z\bmod4$, so for $N\ge3$
$$
 V_N(Q)\equiv-\tfrac12-1+2\sum_{s(w)\ {\rm odd}} b_w\pmod4 .
$$
In particular its residue modulo 2 is fixed from $N=2$ onward. Stabilization even modulo 4 requires eventual constancy of this parity-restricted carry sum modulo 2. The uncontrolled sum is exactly what gets lost on replacing the coding values by their residues.

**[C]** Both averages below are doubled and reduced modulo $2^{17}$, hence specify the averages modulo $2^{16}$ in $\mathbb Q_2$. The remaining two columns are exact integers. The calculation takes $N+16$ forward bits before division. Unsigned wrap in the inverse sum is reduction modulo $2^{64}$, more precision than needed. Even a run of all odd steps in the forward loop stays in range, since $y+1$ grows by at most $3/2$ per step from at most $2^{18}$ for at most 34 steps.

```text
N 2*mean(Q) 2*mean(H) sum_TN 2^(N+1)*I(T^N)
1 87381 87381 2 0
2 87377 72817 11 6
3 87241 97089 45 26
4 86733 85761 187 118
5 42321 70657 697 370
6 68589 94209 2751 1406
7 78733 81921 10427 4470
8 87901 65537 40571 15606
9 81717 1 151023 39902
10 37025 1 577705 106834
11 7365 1 2263795 333286
12 46625 1 8979249 1181282
13 40073 1 34930853 2752842
14 122569 1 140367029 12298602
15 56521 1 558969477 44197130
16 20089 1 2215624105 136280914
17 105489 1 8755946929 332024674
18 22193 1 34761498561 803520386
```

**[P]** One can also see the constant residue from the first level. Pairing $r$ and $r+2^N$ gives
$$
 2(V_{N+1}(Q)-V_N(Q))
 =\sum_{w<2^N}\big[Q(z_w+3^{s(w)})-Q(z_w)\big]
 \equiv 4^N\pmod 4.
$$
Thus every $V_N(Q)$ for $N\ge1$ belongs to $-1/6+2\mathbb Z_2$, using $V_1(Q)=-1/6$. At the next precision $Q(z)=z+4\mathbf1_{z\equiv1\bmod4}\pmod8$, so counting the slopes alone no longer evaluates the sum. In a complete ultrametric field the averages converge exactly if the displayed sum tends to zero, since any longer difference is bounded in norm by the maximum of the intervening increments.

**[H]** Convergence versus divergence of $V_N(Q)$ remains unresolved here. The finite changes modulo 4 cannot certify infinitely many changes. Nowhere differentiability does not settle existence, as $H$ demonstrates.

### The two analytic disks and their survivor set

**[P] Definition and scope.** Work on the Berkovich closed unit disk over $\mathbb C_2$, viewed through multiplicative seminorms on polynomials extending the absolute value. A closed disk condition is $|Z-a|_\xi\le r$. Let $U$ be the union of the two closed disks about 0 and 1 of radius $1/2$. Use the two given affine formulas on $U$ by substitution into polynomials, and stop at the first exit. These are isomorphisms from each disk onto the closed unit disk, with inverses $2Z,(2Z-1)/3$. The two disks are much larger than the embedded classical $\mathbb Z_2$ (for example they contain disk seminorms). A rational function agreeing with $Z/2$ on the entire first disk must equal it identically by clearing denominators, so there is no such rational self-map of the projective line agreeing on both disks. The standard global rational-map Julia set is consequently not defined by these data. In what follows Julia set means the boundary of the nonescaping set for the partial system. Sending all outside points to infinity need not even be continuous at the disk boundaries.

**[P]** Starting with the full closed unit disk, pull back $k$ times. The result is the union of the $2^k$ closed disks of radius $2^{-k}$ centered at the residues modulo $2^k$, by the prefix formulas or the two inverse similarities. Every survivor lies on a nested sequence with centers converging to $a\in\mathbb Z_2$. Its seminorm has $|Z-a|_\xi=0$, hence agrees with evaluation at $a$ by polynomial division. Conversely every such $a$ survives. This argument includes points without a disk center. The intersection is closed and has empty interior, since every embedded $a$ is approached by $a+2^j\sqrt2$ outside $\mathbb Q_2$. Thus the filled set and its boundary both equal $\mathbb Z_2$. There is sensitivity at every survivor even within this set, since arbitrarily long common prefixes can be followed by opposite bits. A disk point's radius doubles **while defined**. Starting at $\zeta_{0,2^{-3/2}}$ gives radius $2^{-1/2}$ after one step, outside $U$ before reaching the Gauss point.

**[P]** The equal-weight inverse branches give each cylinder mass $2^{-k}$, hence normalized Haar measure, uniquely by approximation by cylinder functions. Equally, pull back any probability on the unit disk, averaging over the $2^k$ branches. On every image disk a continuous function differs uniformly little from its value at the corresponding integer center as $k$ increases. Otherwise some sequence of those centers would have a convergent subsequence in $\mathbb Z_2$ and the seminorms in the shrinking disks would converge to the same evaluation by the polynomial test. This proves weak convergence. For the logarithmic energy with kernel $-\log_2|x-y|_2$ on the survivor set, count the coincident initial digits to get
$$
 \mathcal I(\nu)=\sum_{j\ge1}\sum_{a\bmod 2^j}\nu([a]_j)^2\ge\sum_{j\ge1}2^{-j}=1.
$$
Nonnegative partial sums justify the formula even for atoms. Equality requires uniform masses at every depth. Thus the balanced measure is also the unique logarithmic equilibrium measure.

**[P]** Any period-$S$ point $a$ is a survivor. On its closed itinerary disk of radius $2^{-S}$ the return map is exactly $a+(3^K/2^S)(Z-a)$ for $K$ odd visits. Translation linearizes it and the norm of its multiplier is $2^S$. This is the largest centered closed disk in the domain of that return map, since any larger disk contains seminorms of radius strictly between $2^{-S}$ and $\min(2^{1-S},r)$ for the proposed larger radius $r$, outside the itinerary union. For example take a disk centered at $a$ with radius in the value group in that interval, using the maximum coefficient norm weighted by powers of the radius (multiplicative by reducing normalized polynomials after rescaling). The affine germ itself extends to arbitrary radius, and the repelling disk is not forward invariant. For the itinerary $1,2$ the multiplier is $3/4$ with 2-adic norm 4. Its real absolute value alone describes no real neighbourhood dynamics without choosing a real extension.

## 152 · Electricity on the actual inverse graph

### 152.1 · Roots, cuts and thresholds

**[P]** Use the shortcut rule with multiplier $q$ and odd offset $d$. The rooted tree comprises vertices whose forward paths first reach $y$, together with $y$, each other vertex pointing toward its parent. Thus if $y$ is periodic we omit its outgoing arrow when forming the tree. In backward order retain all cycle vertices once, deleting just the edge that would reintroduce $y$. In particular the edge from 1 to 2 in backward order remains, and 2 has only child 4 for the standard tree. A descendant of depth $j$ has first hitting time $j$, which proves disjointness of branches. On the standard tree $1,2,4$ have depths $0,1,2$, respectively, and cannot occur again. Deeper labels need not be large: the path $3\to5\to8\to4\to2\to1$ puts **3 at depth 5** (`M1`). What does hold is that no descendant of 8 returns to $1,2,4$, and every integral odd preimage $(2x-1)/3$ of a positive integer $x$ is positive. Thus no positivity loss occurs there, even at the small label 3.

### Live residues, finite-state bounds and the limit of the certificates

[P] Let $q=3$ or $5$, with $d$ any of the indicated constant offsets, and start at a $q$-unit. The two formal backward operations are $x\mapsto 2x$ and $x\mapsto(2x-d)/q$, the latter only when integral. Call units live. From a nonunit only doubling is possible, forever. For the congruence calculation count words, retaining every integral branch including the ones later suppressed by positivity or cycle cutting. Write $L_n(x)$ for the number of live descendants at depth $n$ in this calculation. An odd inverse costs one digit of precision at $q$, and the terminal live test costs one more. Thus $x\bmod q^r$ determines **all** word counts through depth $r$ and **live** counts through depth $r-1$. For example $2$ and $5$ are congruent modulo $3$ but their odd children for $d=1$ are $1$ and $3$. The possible loss of one digit at the last test persists at arbitrary precision along words of all odd inverses. Indeed their successive lifts can be prescribed backwards from the terminal residue by iterating $y\mapsto(qy+d)/2$ modulo $q^{r+1}$, and all intermediate inputs are units. Scaling $x$ by $d^{-1}$ in the residue ring reduces these calculations to offset $1$.

[P] Here is one exact algebraic specification of the optimal one-step bounds using only a live vertex's residue. Index rows by $U_r=(\mathbb Z/q^r\mathbb Z)^\times$, with the modulus understood as $q^r$. For a positive vector $w$, include $w(2a)$ at row $a$. If $2a\equiv1\pmod q$, also include one term $w(b)$ with
$$
 b\equiv (2a-1)/q\pmod {q^{r-1}},
$$
interpreting a nonunit's weight as zero. At $r=1$ every $b$ is eligible, including zero. Each row selects its lift independently. Denote the resulting finite set of nonnegative integer matrices by $\mathcal A_r$, and the coordinatewise minima and maxima on $w$ by $F_- w,F_+ w$. Define
$$
 \beta_r=\min_{A\in\mathcal A_r}\rho(A),\qquad
 \gamma_r=\max_{A\in\mathcal A_r}\rho(A).
$$
Here $\rho(A)$ is equivalently the largest real zero of $\det(tI-A)$. This specifies exact algebraic numbers even for large $r$ without printing characteristic polynomials. A fixed choice of lifts need not describe any actual infinite tree.

[P] For completeness, $2$ cycles through $U_r$. It has order $q-1$ modulo $q$ by inspection and $2^{q-1}-1$ has $q$-valuation one. Raising a number $1+q^h c$ with $q\nmid c$ and $h\ge1$ to the power $q$ increases this valuation from $h$ to $h+1$ by the binomial theorem, proving the order assertion by induction. Thus $B=(I+A)^{|U_r|-1}$ is strictly positive for each policy. Maximize $t\in[0,2]$ with $Au\ge tu$, $u\ge0$, $\sum u_i=1$, possible by compactness. No larger value could work by considering a largest coordinate. Replacing $u$ by normalized $Bu$ gives positive coordinates and would make any nonzero slack strictly positive everywhere, contradicting maximality. Hence $Au=tu$ with $u>0$ after replacement. Any eigenvalue has modulus at most $t$ by comparing a corresponding eigenvector to $u$ at a largest absolute ratio. The transpose has the same argument using its maximum row sum in place of $2$, yielding a positive left eigenvector at the same eigenvalue.

[P] Take a minimizing policy and its positive right eigenvector $w$. If $F_-w$ were strictly smaller in any coordinate than $\beta_r w$, pairing with the positive left vector of a policy attaining $F_- w$ would contradict minimality. Thus $F_-w=\beta_r w$ and likewise $F_+w=\gamma_r w$ for the maximizing vector. For either sign and any $v>0$, the corresponding eigenvalue lies between $\min_a(Fv)_a/v_a$ and $\max_a(Fv)_a/v_a$. Compare $v$ with the positive eigenvector at the largest and smallest coordinate ratios using monotonicity and homogeneity. This proves optimality for uniform one-step subsolutions and supersolutions. Lifting either vector unchanged to level $r+1$ narrows the available choices, so $\beta_r$ increases weakly and $\gamma_r$ decreases weakly.

[C] In the following certificate, the first extrema are the numbers of all integral backward words of length $r$, including words that end on a nonunit. The second are the numbers of live (unit) endpoints of words of length $r-1$. Both are taken over unit rows $x\bmod q^r$ (`M7`). Divide only the final four columns by $10^9$ for closed enclosures. `pf.py` starts with ones, computes $y=F_\pm v$ and updates $v\leftarrow y$ (or $v+y$ for $q=5,r\le3$). It checks both integer inequalities on every coordinate at termination. No convergence assumption about this iteration is needed.

```text
q r all_min all_max live_min live_max beta_low beta_high gamma_low gamma_high (scale 10^9)
3 1 1 2 1 1 1000000000 1000000000 1618033988 1618033989
3 2 2 3 1 2 1249851588 1249851589 1403602124 1403602125
3 3 2 5 1 3 1307498763 1307498764 1376708842 1376708843
3 4 3 7 1 4 1321567145 1321567146 1359047074 1359047075
3 5 3 10 2 6 1325820564 1325820565 1347127731 1347127732
3 6 5 14 2 8 1328674561 1328674562 1341997499 1341997500
3 7 6 20 3 10 1330358938 1330358939 1338193514 1338193515
3 8 8 26 4 14 1331291430 1331291431 1336361025 1336361026
5 1 1 2 1 1 1000000000 1000000000 1380277569 1380277570
5 2 1 3 1 2 1144799063 1144799064 1295174536 1295174537
5 3 1 4 1 3 1163763747 1163763748 1268981394 1268981395
5 4 2 5 1 4 1175546966 1175546967 1238716474 1238716475
5 5 2 7 1 5 1186581291 1186581292 1228435677 1228435678
```

[P] For any of these actual integer trees with a live root, letting $A_n$ denote its full level size,
$$
 \beta_r\le \mathrm{br}(\mathcal T_y)\le
 \liminf A_n^{1/n}\le\limsup A_n^{1/n}\le\gamma_r.
$$
For the first inequality choose an intact live subtree. In the first-hit tree each label occurs once because its forward path is unique. Thus the finitely many labels where positivity or cycle cutting removes an edge have bounded depth. Live vertices occur arbitrarily deep by doubling from a nonperiodic root, or by first following the retained cycle to the parent of an odd cycle label and then doubling off the cycle. Such an odd label exists because repeated halving decreases positive integers, and doubling exits there by uniqueness of the predecessor within the cycle. In the intact subtree send flow to live children in proportion to their minimizing eigenvector weights. Each weight sum is at least $\beta_r$ times the parent weight. By telescoping, flow at depth $n$ is at most $C\beta_r^{-n}$, including the finite stem after adjusting $C$. Every cutset carries at least unit flow, as seen by taking first cut edges on rays (unbounded avoiding paths would produce an avoiding ray by successively choosing a child with unbounded continuation). This proves the branching bound. Level cutsets give the next inequality. The maximizing vector bounds total live weight at depth $n$ by $\gamma_r^n$ times its initial value, also when edges are suppressed. Each live vertex emits at most one new nonunit unary ray. Summing the resulting geometric bound through depth $n$ gives $A_n=O_r(\gamma_r^n)$ since $\gamma_r>1$ (already at $r=1$ a maximizing policy can have a row with two children, and pairing against the positive left eigenvector proves the strict inequality).

[P] The exact limits as uniform word-growth invariants are
$$
 \lim_r\beta_r=\sup_{n\ge1} m_n^{1/n}
 =\lim_n m_n^{1/n},\qquad
 \lim_r\gamma_r=\inf_{n\ge1} M_n^{1/n}
 =\lim_n M_n^{1/n},
 \quad (m_n,M_n)=(\min_x L_n(x),\max_x L_n(x))
$$
over unit residues modulo $q^{n+1}$. Indeed composition yields $m_{n+k}\ge m_nm_k$ and $M_{n+k}\le M_nM_k$, giving the limits by division into fixed length blocks and a bounded remainder. The eigenvector comparisons on the formal tree imply $m_n\ge c_r\beta_r^n$ and $M_n\le C_r\gamma_r^n$ by summing weights. Conversely at $r\ge n+1$, $F_-^n\mathbf1=F_+^n\mathbf1=L_n$ since each choice retains enough precision to settle all remaining tests. Apply the same ratio comparisons to these iterated maps to obtain $\beta_r^n\ge m_n$ and $\gamma_r^n\le M_n$. This also proves the limit formulas directly.

[P] With a uniform unit input the mean live count is exactly $(1+1/q)^n$. Doubling preserves uniformity. Each unit odd output modulo $q^h$ has exactly one unit input modulo $q^{h+1}$, giving a contribution $1/q$ times the previous mean. Hence
$$
 \lim_r\beta_r\le 1+1/q\le\lim_r\gamma_r .
$$
The mean alone gives no reverse inequalities. Equating both limits to the mean rate would require $M_n/m_n=\exp(o(n))$, a uniform statement beyond the finite row calculations.

### [P] Uniform upper bound by entropy on finite rings

**[R: precedent, `M4`]** This is the $q$-adic Rényi argument of [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md) §4 (for $q=3$, Dossier #15 Theorem 15.6), re-derived in full here. It does not use Lemma 19.1.

Let $q$ be an odd prime, $q\nmid d$, $c=1+1/q$, $\theta=1/(q+1)$ and $t=1-\theta=c^{-1}$. We count words in $x\mapsto 2x,\ x\mapsto(2x-d)/q$, requiring integrality in $\mathbb Z_q$ at every step. Write $N_n(x)$ for this count, including words ending on a nonunit. We prove
$$
\sup_{x\in\mathbb Z_q} N_n(x) \le c^n\exp(o(n)).
\tag{U}
$$
In particular the estimate applies to the maximum live count $M_n$ and to integer trees with any deletions for positivity or repeated vertices. No distribution hypothesis on integer orbit points is needed.

**[P] Distribution at the last division.** Take independent gaps $G_i$ with $\Pr(G_i=a)=\theta t^{a-1}$, $a\ge1$. Put $A_i=G_1+\cdots+G_i$ and let $\mu$ be the law of
$$
B=\sum_{i\ge1}q^{i-1}2^{-A_i}\in\mathbb Z_q.
$$
The $j$-digit law $\mu_j$ on $\mathbb Z/q^j\mathbb Z$ uses just the first $j$ terms. Write $B_j$ for this partial sum. For any realized first $j$ gaps,
$$
B=B_j+q^j2^{-A_j} B',\qquad B'\sim\mu
$$
with independent tail. Given the first $j$ digits of $B$ (least significant first), the law of the next $k$ digits is thus a mixture of affine permutations of $\mu_k$. Indeed, fix the gaps realizing the prefix $y$, represented by $0\le y<q^j$. The tail after stripping these digits is $(B_j-y)/q^j+2^{-A_j}B'$.

For fixed $p>1$ write $J(\eta)=\sum_x\eta(x)^p$, $J_j=J(\mu_j)$. By convexity each such conditional law has $J\le J_k$, so
$$
q^{-(p-1)j}\le J_j\le1,\qquad J_{j+k}\le J_j J_k .
$$
The lower bound follows by convexity for the uniform average. All logarithms in this argument are to base $q$. The limit $\alpha=\lim_j -j^{-1}\log J_j$ equals the supremum of the same ratios, by splitting $j$ into blocks of any fixed length and a bounded remainder. We show $\alpha=p-1$.

**[P] Entropy facts.** For finite laws $R,S$, put $H(R)=-\sum R\log R$, $D(R\|S)=\sum R\log(R/S)$, with zero terms omitted and positive mass against zero giving $+\infty$. Convexity of $-\log$ gives $D\ge0$, with equality precisely for identical laws. Conditional entropy is the average entropy of the conditional laws. Factoring joint probabilities into successive conditionals gives the chain rule for entropy and for relative entropy, with relative entropy's conditional costs averaged under its first argument. Thus projecting out a variable cannot increase $D$. Mutual information $I(X;Y)=D(P_{XY}\|P_X\otimes P_Y)=H(X)-H(X\mid Y)$ vanishes exactly at independence. Conditioning this identity shows that extra conditioning can only lower average entropy. Also
$$
D(P_{XY}\|R\otimes S)=I(X;Y)+D(P_X\|R)+D(P_Y\|S).
$$
These facts give $H(R)\le\log|\operatorname{supp}R|$ by comparison to the uniform law, and
$$
H(R)+p\,\mathbb E_R\log\eta \le \log J(\eta)
$$
by comparison to $\eta^p/J(\eta)$. The convexity inequalities used here follow by averaging the supporting tangent inequalities for $-\log x$ and $x^p$ on $x>0$ and passage to endpoints.

**[P] A convolution estimate.** Suppose $\alpha<p-1$. Along any sequence $m\to\infty$, let $\nu$ be uniform on a subset of $\mathbb Z/q^m\mathbb Z$ and $W=\mu_m*\nu$. We claim
$$
\log(J_m/J(W))=o(m)
\quad\Longrightarrow\quad
\log|\operatorname{supp}\nu|=o(m).
\tag{U1}
$$
The ratio is at least one by convexity. Define a law on pairs, with $Z=X+Y$ in the ring,
$$
P(x,y)=\frac{\mu_m(x)\nu(y)W(x+y)^{p-1}}{J(W)}.
$$
It has total mass one by summing at fixed $Z$. Under $P$, set
$$
D_1=D(P_{XY}\|(\mu_m^p/J_m)\otimes\nu),\quad
D_2=D(P_{ZY}\|(W^p/J(W))\otimes\nu).
$$
Taking logarithms of the probability ratios gives
$$
D_1+(p-1)D_2=\log(J_m/J(W)).
$$
Indeed $D_2=\mathbb E_P\log(\mu_m(X)/W(Z))$, and the same term cancels in the sum. Hence both costs are $o(m)$.

Partition the $m$ digits into consecutive blocks. At a block let the past be all earlier digits of the pair $(X,Y)$, equivalently of $(Z,Y)$. At each realized past the block variables $X_*,Y_*,Z_*$ satisfy $Z_*=X_*+Y_*+\text{carry}$ modulo $q^k$ for a length-$k$ block, with fixed carry. By the relative entropy chain rule, summed over the partition, the expected mutual informations of $X_*,Y_*$ and of $Z_*,Y_*$ given this past total at most $D_1+D_2$. The reference laws in both costs are products across the two variables, including after fixing the past.

For this block, let $R$ be the conditional law of $X_*$ under $P$ given the joint past. Let $\eta$ be its reference law under the original $\mu_m$ given just the $X$ past. Define the defect
$$
d_*=\log J_k-H(R)-p\,\mathbb E_R\log\eta .
$$
It is nonnegative by $J(\eta)\le J_k$. For a partition with lengths $k_j$, its total expected defect is at most
$$
\sum_j\log J_{k_j}-\log J_m+D_1+I_P(X;Y).
\tag{U2}
$$
Indeed the log probabilities telescope to $\log\mu_m(X)$. The block entropies sum to at least $H_P(X\mid Y)$ since conditioning on the rest of $Y$ can only decrease them. Use $D(P_X\|\mu_m^p/J_m)\le D_1$ to obtain (U2).

Fix $k$ and use all sliding length-$k$ blocks. Group them by starting index modulo $k$, completing each partition with at most two shorter boundary blocks. Drop the nonnegative boundary costs. The sum over all windows of the expected two mutual informations is at most $k(D_1+D_2)=o_k(m)$, where $o_k(m)/m\to0$ for fixed $k$. By (U2), $I_P(X;Y)\le D_1$ and $\log J_m=-\alpha m+o(m)$, the total expected window defect divided by $mk$ is at most
$$
\alpha+k^{-1}\log J_k+o_k(1).
\tag{U3}
$$
The first two terms together tend to zero as $k\to\infty$.

At a fixed past, if both mutual informations vanish and the first digit of $Y_*$ has positive entropy, $R$ must be uniform. Indeed the laws of $Z_*$ conditional on any two supported $Y_*$ values are translates of $R$, and they coincide. Two values differing in the first digit have difference generating the entire additive group modulo $q^k$. For fixed $k,\delta>0,\epsilon>0$, if that first digit has entropy at least $\delta$ and the sum of the two mutual informations is sufficiently small, $H(R)\ge(1-\epsilon)k$. Otherwise a convergent subsequence of finite probability vectors with fixed carry would contradict the zero-information conclusion, since entropy is continuous including at zero.

Choose $\epsilon$ so that $(p-1)(1-\epsilon)-\alpha\ge(p-1-\alpha)/2>0$. At these pasts,
$$
d_*\ge \log J_k+(p-1)H(R)\ge k(p-1-\alpha)/2
$$
by $D(R\|\eta)\ge0$. Consequently, for fixed $k,\delta$, the average probability over windows that the first $Y$ digit has conditional entropy at least $\delta$ is at most
$$
\frac{2(\alpha+k^{-1}\log J_k)}{p-1-\alpha}+o_{k,\delta}(1).
$$
Here pasts violating the small mutual information condition contribute $o_{k,\delta}(1)$ by the summed bound. Let $m$ tend to infinity, then $k$ to infinity, then $\delta$ to zero. Digit entropy is at most one, so the sum of the entropies of the $Y$ digits conditioned on the joint past is $o(m)$, the final $k-1$ digits being harmless. This sum bounds $H_P(Y\mid X)$ from above. Therefore $H_P(Y)=o(m)$, and uniformity of $\nu$ gives $\log|\operatorname{supp}\nu|=H_P(Y)+D(P_Y\|\nu)=o(m)$. This proves (U1).

**[P] Separated offsets force full exponent.** Still assume $\alpha<p-1$. Fix a large integer $L$. For any $1<s<1/t$,
$$
\Pr(A_n>Ln)\le s^{-Ln}\bigl(\theta s/(1-ts)\bigr)^n
$$
by summing the geometric series for $\mathbb E s^{G_1}$ and comparing $s^{A_n}$ on the event. Choose $L$ so this is at most $q^{-2pn}$. Take $m=Cn$ with integer $C$ satisfying $q^C>2^L$.

Given $B\bmod q^n=y$ and $A_n=a$, let $W_{y,a}$ denote the conditional law of the next $m$ digits. Write $w_{y,a}=\Pr(A_n=a\mid y)$, discarding zero terms. We have
$$
q^{-o(n)}
=\frac{J_{n+m}}{J_nJ_m}
\le\sum_{y,a}\frac{\mu_n(y)^p}{J_n}w_{y,a}\frac{J(W_{y,a})}{J_m}.
\tag{U4}
$$
The first equality follows from the existence of $\alpha$, the inequality from conditioning and convexity. The weights before the last ratio sum to one and each ratio is at most one. Terms with $\mu_n(y)<q^{-n}$ have total weight at most $q^{-(p-1)n}/J_n$, exponentially small. Those with $a>Ln$ have weight at most $q^{-2pn}/J_n$. Among the rest we can select $y,a$ with both $w_{y,a}$ and $J(W_{y,a})/J_m$ at least $q^{-o(n)}$. Indeed the remaining sum is bounded by $Ln$ times the largest product of these two factors.

All gap words realizing this $y,a$ have the same probability $\theta^nt^{a-n}\le\theta^n$. Their number is at least $q^{-n-o(n)}\theta^{-n}$, exponentially large. Yet their offsets $(B_n-y)/q^n$ are distinct modulo $q^m$. To check this, multiply $B_n$ by $2^a$. The resulting positive integer $\sum_i q^{i-1}2^{a-A_i}$ is below $q^n2^a<q^{n+m}$. Subtracting $q^{n-1}$ and taking the $2$-valuation of the remainder recovers $a-A_{n-1}$, since the exponents strictly decrease and $q$ is odd. Successive subtraction recovers all earlier exponents. Thus equality modulo $q^{n+m}$ forces equality of words. Multiplication by $2^a$ on the tail ring now turns $W_{y,a}$ into a convolution of $\mu_m$ with a uniform law on exponentially many distinct points. This contradicts (U1). We conclude $\alpha=p-1$ for every fixed $p>1$.

**[P] Return to the tree.** From $\max\mu_k\le J_k^{1/p}$, first taking $k\to\infty$ then $p\to\infty$ yields $\max\mu_k=q^{-k+o(k)}$. In a length-$n$ inverse word with $k$ divisions by $q$, let $A_i$ be their positions starting at one. The state immediately after the $i$-th division is $2^{A_i}(x-dB_i)/q^i$, by substitution. Thus integrality at all such positions is equivalent to $B_k\equiv d^{-1}x\bmod q^k$. The normalized weight of each word is
$$
c^{-n}=t^n=q^k\theta^kt^{A_k-k}\,t^{n-A_k}.
$$
The last factor is at most one. Summing over the gaps with $A_k\le n$ bounds the contribution by $q^k\max\mu_k$. The word with no division contributes at most one. Hence $c^{-n}N_n(x)\le1+\sum_{k=1}^n q^k\max\mu_k=\exp(o(n))$, since each term is bounded by $C_\epsilon e^{\epsilon k}$ for every fixed $\epsilon>0$. This proves (U).

### The lower limit by a direct flow

**[P]** We prove $\lim_r\beta_r\ge c=1+1/q$ for $q=3,5$ by a single return residue and variable-length prefix cuts. No homogeneous-block theorem, no assumption about a prescribed root being typical, and no invocation of Dossier 19 §3.3 enter the argument.

**[R: [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md), §§2 and 3.1–3.2]** The two directions of conditioning and information windows originate there. We supply the proofs, simplify the alphabet and derive the stationarity estimate directly. Use natural logs.

**Disclosure `E2`.** Dossier #19 §2 is the stationary information engine (Lemma 19.1). The Wave 117 re-audit recorded in that dossier passed it line by line but recommends external expert review before citing its consequences as established literature. The stationarity calculation and the entropy-deficit argument below are a re-derivation of the same engine. They are not an independent route. The lower half of the branching theorem, and every threshold below that uses it ($\lambda_c=\mathrm{br}$, $p_c=1/\mathrm{br}$ and the sparse-escape equality), therefore carries the same external-review recommendation. The upper bound (U), the finite certificates and the transience statements do not depend on it. The depth-3 policy certificate alone gives $\mathrm{br}>1.30$ for multiplier 3, and $\beta_8>1.3312$.

#### A finite alphabet returning to one residue

**[P]** Scale the offset to 1 in the formal tree on $q$-adic units. Write a vertex in the chosen class as $1+qx$. A gap $g$ denotes $g-1$ doublings followed by one odd inverse, so a vertex $v$ is followed by $v'=(2^gv-1)/q$ (`M12`). Fix $M$ large and $B=q^M$. A letter consists of $M$ gaps, cumulative times $S_i$, and total $T=S_M$, with $g_1$ a multiple of $q-1$. It acts from $1+qx$ to $1+qx'$ precisely when
$$
 x=D+B2^{-T}x',\qquad
 D=\left(\sum_{i=1}^M q^{i-1}2^{-S_i}+B2^{-T}-1\right)/q .
$$
Indeed, solving $2^g(1+qx)-1=q(1+qx')$ for $x$ gives the displayed formula at $M=1$. Backward substitution forces unit inputs at every gap. Offsets concatenate by adding the next offset times $B2^{-T}$, and total times add. At given total $S$ the concatenated offset decodes the word. After clearing the factor $q$ and removing the fixed endpoints, the numerator is $\sum_{i=1}^{l}q^{i-1}2^{S-S_i}$ with $l$ gaps. Subtract $q^{l-1}$ to recover the last gap by its 2-valuation when $l>1$, then recurse. For $n$ letters of any fixed finite alphabet the numerator is less than $2^S q^l$ with $S,l=O(n)$. Hence precision $B^{n+Cn}$ suffices for decoding with fixed sufficiently large integer $C$.

Fix an arbitrarily small $\epsilon>0$. We choose a law $r$ on distinct letters with
$$
 r(w)\le B^{-1} c^{-T(w)}e^{\epsilon M},\qquad H_r(W\mid T)>\log B.
$$
Use first the uniform law on compositions of $(q+1)M$ into $M$ gaps with $g_1=q-1$. Their number is $\binom{(q+1)M-(q-1)-1}{M-2}$, whose log is $M(\log q+(q+1)\log c)+O(\log M)$ by bounding $\sum\log j$ between adjacent integrals. Both inequalities hold strictly for large $M$.

We also need at least $2^M$ available letters for each value of $D\bmod B$, with $T\le 2q(q-1)M$. For any input in the given class choose each gap to return to that class. The equation $2^g y\equiv 1+q\bmod q^2$ for the current unit $y$ has a solution among the first $q(q-1)$ exponents by the order calculation above. Adding $q(q-1)$ gives another. Recursing gives the claim for any representative $1+qx$ of each target digit $x$. Mix all these letters in with sufficiently small positive weight, combining duplicates. Strict inequalities persist by continuity. Call these alternatives the covering choices.

#### A stationarity calculation

**[P]** The hidden variable $A$ belongs to $\mathbb Z_q$, viewed in base $B$. Its current law given public observations is $\sigma$. Using only $\sigma$, $A\bmod B$ and fresh randomness, choose a letter $W$ and a finite public label $L$. In the first application $Y,T$ are public and
$$
 A'=2^T(A+D-Y)/B,\quad Y=(A+D)\bmod B .
$$
In the second application there is no label and
$$
 A'=2^T(A-D)/B,\quad D\equiv A\bmod B.
$$
The next public law is obtained by conditioning on the label and applying this update. A realized word and its labels reveal all consumed digits. Suppose in a stationary version that for all $n$, given $\sigma_0$ and any realized $R=A_0\bmod B^n$, the conditional entropy of the $n$ letters **after** observing the $n$ labels (averaged over the labels) is at least $\eta n$ for fixed $\eta>0$. Then $\sigma_0$ is Haar almost surely. This assertion also applies to blocks with the corresponding power of $B$.

Here are the compactness details. Digit spaces are compact by diagonal extraction. Laws are compact in their cylinder coordinates by the same argument, since consistent masses define a random digit sequence by successive subdivision of the unit interval. More generally on a compact metric space use nested finite partitions of diameter tending to zero, extract limits of all cell masses and map the resulting random nested cells to their unique limit in the closures. Uniform continuity then gives convergence of integrals of continuous functions. A kernel taking continuous test functions to continuous functions has stationary subsequential limits of time-averaged laws by telescoping, even with varying starting states. Stationary finite windows can be realized on a two-sided path by this same compactness on the countable product, extending ever longer stationary windows arbitrarily outside their range. In the public process start from the stationary law of $\sigma$ and sample $A$ according to it. Bayes updating preserves this relation given the whole finite public history.

Write $H_j=\mathbb E H(\sigma_0\bmod B^j)$ and $H_0=0$. At time $i$ condition on the public state at $i-h$ and the intervening $h$ letters and labels, including the intervening public states. Call the conditional law of $A_i$ then $\lambda_i^h$. It is the tail of the earlier state conditioned on its first $h$ digits, translated and multiplied by a unit. Indeed choices depend only on those digits, which are revealed, so the remaining tail is conditionally independent of the choices. In particular
$$
 \mathbb E H(\lambda_i^h\bmod B^j)=H_{h+j}-H_h .
$$
The conditioning histories increase with $h$. Thus $H_{h+1}-H_h$ decreases to some $f$, and $H_j=jf+o(j)$.

Let $L_i^h$ be minus the log conditional probability of the realized low digit under $\lambda_i^h$. These variables converge in mean square to $L_i^\infty$. Indeed the probabilities of each digit converge in mean square because successive conditional expectations are orthogonal projections onto nested subspaces, so squared differences telescope. For the realized digit the probability of information exceeding $u$ is at most $B e^{-u}$, giving uniform square-tail control and allowing truncation of the logarithm. The averages of the stationary sequence $L_i^\infty$ converge in mean square to a shift-invariant random variable $F$. The orthogonal complement of the closure of differences $g-g\circ\mathrm{shift}$ consists exactly of invariant functions, and averages of differences telescope. In particular $\mathbb E F=f$.

Putting $I_n=-\log\sigma_0([A_0]_n)$, where brackets specify the first $n$ digits, we have
$$
 I_n=\sum_{i=0}^{n-1} L_i^i,\qquad I_n/n\longrightarrow F\quad\text{in mean square}.
$$
This is the probability chain rule since the affine unit change bijects the next digit on any fixed prefix. The information for a $J$-digit window after $h$ digits is $I_{h+J}-I_h$. Divided by $J$ it approaches $F$ in mean uniformly for $h\ge n$ when $n,J$ are large. Replace each $L_i^i$ with $L_i^\infty$ and use stationarity. Its conditional entropy divided by $J$ also approaches $F$ in mean, since $I_n/n$ is already measurable at the start of those windows. Conditioning on choices made up to $n$ does not alter that conditional tail.


**[P] No entropy deficit.** If $f<\log B$, there is a $\delta>0$ such that $\mathcal E=\{I_n/n<\log B-2\delta\}$ has probability bounded away from zero for large $n$. Condition on $E=(\sigma_0,R,\text{labels},S)$ where $S$ is total time. With $m=Cn$ as in the decoding argument,
$$
 A_n\bmod B^m=U+V,\qquad V=2^S(A_0-R)/B^n\bmod B^m.
$$
In the first rule $U=2^S(R+D_*-Y_*)/B^n$ reduced to this precision, with stars denoting concatenation using successive factors $B2^{-T}$. In the second it is $2^S(R-D_*)/B^n$. Thus $E,U$ decode the letters. Given $E$, $U,V$ are independent. The assumed entropy bound, losing at most $O(\log n)$ to $S$, gives $H(U\mid E,\mathcal E)\ge\eta n-O(\log n)$. Yet
$$
 0\le H(U+V\mid E)-H(V\mid E)\le H_m-H_{n+m}+H_n=o(n),
$$
since $E$ determines $\sigma_n$ and multiplication by a unit preserves the entire tail entropy at that precision.

For detail, expose digits from low to high. On $\mathcal E$, by the chain rule and the bound $\log B$ per digit, the expected number of positions where $U$'s conditional next-digit entropy, given $E$ and its earlier digits, exceeds some fixed $\rho>0$ is at least $\rho m$ for large $n$ (shrink $\rho$ as needed). In the same environments the expected number of positions for which a full $J$-digit window of $V$, conditional on its earlier digits and $E$, has entropy above $J(\log B-\delta)$ is arbitrarily small relative to $m$ for large fixed $J$ and then large $n$. Indeed each such window entropy is that of the corresponding tail of $A_0$ after $n+i$ digits, because the unit and the lower digits are known. Apply the preceding mean estimate and Markov's inequality to its difference after normalization from $I_n/n$. Ignore at most $J-1$ end positions. Some offset modulo $J$ therefore gives disjoint windows with expected count $\gg m/J$ satisfying both bounds.

Condition on both earlier prefixes and $E$. The carry is known, and the summands remain independent. Equality in $H(U_w+V_w)\ge H(V_w)$ would make $V_w$ invariant under a difference of two support points of $U_w$ nonzero modulo $B$. That difference generates a subgroup of size at least $B^{J-1}$ in the cyclic group of order $B^J$. This contradicts the window bound for $J\delta>\log B$. By compactness on the two finite probability simplices the gain is uniformly positive on the good windows. In the chain rule for the sum, conditioning on both prefixes gives a lower bound, and for $V$ this conditioning gives equality. Counting the gains, with nonnegative contributions from all other pieces, contradicts $o(n)$. Hence $f=\log B$. All digit entropy increments must be maximal, proving the assertion.


#### Producing uniform digits, then following a prescribed root

**[P]** Let $f_n(x)=B^n\Pr_r(D_*\equiv x\bmod B^n)$ for independent reference letters. Start the first rule at $A_0=0$. Under the reference choice let $v$ be the predicted law of $Y$ given the public history and let $u$ be uniform. With $e=\|Bv-1\|_\infty$ use a public correction flag of probability $\beta=e/(e+1/2)$. Normally draw from $r$. On correction draw $Y$ with law $u+(1-\beta)(u-v)/\beta$ (skip at $\beta=0$), then choose uniformly among $2^M$ designated covering letters giving the required digit. This law of $Y$ has entries in $[1/(2B),3/(2B)]$ and the mixture makes $Y$ uniform. Reveal flag, $T,Y$.

The entropy hypothesis holds for large $M$. Given the initial $n$ digits and the preceding letters and labels, the state digit is known. The flag entropy cancels in joint entropy minus label entropy because its law depends only on public information. On normal draws the time entropy cancels likewise, leaving at least $H_r(W\mid T)-\log B$. On correction the pair of digit and letter contributes at least $\log B-\log(3/2)+M\log2$, while the public digit and time cost at most $\log B+\log(2q(q-1)M)$. These are strictly positive margins. Summing the chain rules proves the bound even with the initial digits fixed.

The public-law kernel is continuous on continuous tests. Each digit test uses finitely many coordinates, Bayes division is continuous on labels of positive probability and disappearing labels have vanishing contribution. Thus every stationary time-average limit has Haar hidden law by the calculation just proved, and there $e=0$. The mean number of corrections in $n$ steps is $o(n)$. Given the full history the divergence of the next-letter law from $r$ is at most $\beta\log(1/\min r)$ by convexity. Conditioning instead only on preceding letters can only reduce average divergence. Hence the word law costs $o(n)$ relative to $r^n$. In this controlled process $D_*\equiv Y_*\bmod B^n$ is uniform, because each new digit enters with a public unit multiplier fixed before the draw. Forgetting all but this residue yields
$$
 d_n=B^{-n}\sum_{x\bmod B^n}-\log f_n(x)=o(n).
$$

Fix $k$ and use the second rule on $k$-letter blocks with base $B^k$. At $A=x$ draw the reference block conditioned on $D_*\equiv x\bmod B^k$. Every digit has multiple representations by repeated covering choices, so every conditional entropy is positive and their finite minimum is positive. The chain rule verifies the entropy hypothesis for any fixed initial digits. The kernel on $A$ preserves continuity of test functions. Any invariant law, taken as a constant public state with no labels, must therefore be Haar. Its mean one-block divergence is $k\log B+d_k$ because conditioning costs $k\log B-\log f_k(x)$. This cost is continuous. Compactness of time averages gives this limiting mean uniformly in the start. After $j$ blocks the word is supported on the prescribed residue of $x$ modulo $B^{jk}$. By the chain rule and forgetting all but the event,
$$
 jk\log B-\log f_{jk}(x)\le j(k\log B+d_k)+o(j)
$$
uniformly. For a remainder of less than $k$ letters append one covering choice at each step, at bounded cost for fixed $k$. Letting $k$ grow proves $\min_x f_n(x)=\exp(-o(n))$.

Finally use all successful $n$-letter words from each root $1+qx$. Their total weight $\sum c^{-S}$ is at least $\exp(-\epsilon Mn-o(n))$ by the individual reference bound. Put $b=c e^{-2\epsilon}>1$. Since $S\ge Mn$, the sum of $b^{-S}$ exceeds 1 uniformly for one sufficiently large fixed $n$. These words are prefix-free since each ends exactly at its $Mn$-th odd inverse. Split the incoming flow in proportion to $b^{-S}$, routing along their shared prefixes, then repeat at their endpoints. At return cuts flow is at most $b^{-\mathrm{depth}}$ and between them it is at most a fixed multiple thereof because word lengths are bounded. Any other live root can first double into the chosen class in at most $q-2$ steps. Thus $m_h\gg_b b^h$ uniformly. Letting $\epsilon$ decrease to zero and combining with the upper estimate proves
$$
 \boxed{\lim_r\beta_r=\lim_r\gamma_r=\mathrm{br}(\mathcal T_y)
 =\lim_{h\to\infty}|\text{level }h|^{1/h}=1+1/q}
$$
for each indicated integer map and every positive unit root with the stated cut. For a nonunit the pure ray has branching number 1. This proof does not assert comparability to $c^h$ with constant factors.

### The sparse escape control has the same integer branching number

**[P]** There is a stronger check than robustness of a finite truncation. For the single growing odd ray defined at Gate 0, the edited rule still has branching number $4/3$ at **every** positive 3-unit root, even though 7 escapes.

**Erratum `E1` (repaired).** The Stage-1 lower-bound step treated the ordinary odd child $u$ of an even parent as protected because $u\equiv1\bmod4$. That residue is exactly the one the ray edits ($d=7$ is used precisely when $3x+1\equiv0\bmod4$, i.e. $x\equiv1\bmod4$). For example the ray begins $7,11,17$, and $17$ is edited, so it loses its ordinary parent $26$. The paired-branch argument below, first given in the [Wave 122A record](../autopsies/wave122a-c155-algorithmic-info-dst-and-c156-stat-mech.md), replaces that step. The rest of the proof is unchanged.

**[P] Upper bound.** Fix a root $y$. The only added backward edges that can occur in its first-hit tree come from ray vertices whose edited future hits $y$. Since the ray is strictly increasing, this set is finite, and it is empty unless $y$ lies on the ray. Cutting out the added edges splits the tree into finitely many pieces, each contained in an ordinary inverse tree. The uniform upper level estimate (U) applies to each piece, giving the upper bound.

**[P] Paired side branches.** Start far enough down the doubling path from $y$ to pass every cycle cut and added edge, at a live label $x>128$. Doubling edges are never edited, so $2^jx$ is present for every $j$. Since $2$ generates $(\mathbb Z/9\mathbb Z)^\times$, some $y'=2^jx$ with $0\le j\le5$ satisfies $y'\equiv2\bmod9$. Then
$$
 u=\frac{2y'-1}{3}\equiv1\pmod 3,\qquad \frac{2\cdot4y'-1}{3}=4u+1\equiv2\pmod3
$$
are the ordinary odd children of $y'$ and $4y'$, and both are live. The ordinary edge $u\to y'$ (respectively $4u+1\to4y'$) is present in the edited tree unless its source is an edited ray vertex. The two sources cannot both lie on the ray. The ray is strictly increasing with successor in $[(3v+1)/2,(3v+7)/2]$, and $u\ge(2x-1)/3>25$. Three ray steps from $u$ reach at most $(27u+133)/8<4u+1$, and four steps reach at least $81u/16>4u+1$. So $4u+1$ cannot follow $u$ on the ray, and it cannot precede $u$ either. Take a surviving side child and pad by doubling to relative depth $8$ (the side child sits at relative depth at most $j+3\le8$). Together with $2^8x$ this gives two distinct live retained vertices at relative depth $8$, both exceeding $x$. Iterating gives at least $2^i$ distinct live retained vertices at depth $n_0+8i$.

**[P] Flows.** Fix $1<b<4/3$. From each retained live vertex at such a level $n$, start the ordinary formal flow with bound $C_b b^{-j}$ at relative depth $j$, using one fixed residue policy with $\beta_r>b$. Below a retained vertex beyond all finite exceptions, a path following unchanged arrows is an actual first-hit path until its first deleted edge. A deleted edge is an ordinary edge whose source is an edited ray vertex. Across all these flows the number of first deletions at relative depth $j$ is $O_y(n+j+1)$. Every source label is at most $2^{n+j}y$, and ray vertices up to $X$ number $O(\log X)$ because each ray step multiplies by more than $3/2$. Each deleted source has a unique ordinary path back to level $n$, so it is charged to one flow only. The total lost mass across the flows is therefore at most
$$
 C_b\sum_{j\ge1} O_y(n+j+1)b^{-j}=O_{b,y}(n+1),
$$
against at least $2^{(n-n_0)/8}$ unit flows. For large $n$ at least one flow keeps positive mass. Its cylinder masses define a probability on rays by successive subdivision. Restrict to rays avoiding every deletion, normalize, and attach the finite stem. This is the required $b$-flow. Let $b$ increase to $4/3$.

**[C]** The referee checked the ingredients independently. The ray from 7 begins $7,11,17$, and $17$ is edited. Over every live $x\in(128,10^5]$ the lemma holds with zero failures. On the first 2000 ray vertices, all 1024 edited vertices are $\equiv1\bmod4$. The only pair $u,4u+1$ on the ray is $7,29$, below the range $u>85$ forced by $x>128$. That is why the threshold is needed. The three-step and four-step ray bounds hold on all 2000 steps, and $(27u+133)/8<4u+1<81u/16$ holds exactly for $u>25$.

The separate two-edit cycle also preserves this branching number at every unit root. Only finitely many vertices are affected, and arbitrarily long doubling paths lead beyond every exception. Thus even the exact branching threshold is shared by a cycling edit and a genuinely escaping edit.

### The polynomial comparison

**[P]** For $t=1+z$ write a live polynomial as $x=1+a t+\cdots$. The even inverse $zx$ toggles $a$ and the odd inverse $(zx+1)/t$ is live precisely when $a=0$. A nonunit has only the even inverse. For any polynomial offset $d$ with $d(1)=1$ and $d(0)=1$, the same formal rules on units hold after dividing by $d$ in $\mathbb F_2[[t]]$. Integrality here costs only the constant term modulo $t$, since exact polynomial division by $t$ is the test. There is an intact unit subtree after the finite cycle cut, by the same odd predecessor argument (on nonzero polynomials, repeated even steps decrease degree).

**[C]** The verified uniform bounds, scaled by $10^6$, are

```text
CF bounds r=14 lower upper scale=10^6
1499869 1500165
```

**[P]** Use the same two extremal lift operators on live residues modulo $t^{14}$, with multiplication by $1+t$ for the first child and two choices above the second child's known 13 coefficients. Starting from ones, take $v\leftarrow v+F_\pm v$ one hundred times, then use $\min(F_-v/v)$ below and $\max(F_+v/v)$ above. Positivity and telescoping of the comparisons suffice without irreducibility. These bounds apply to the actual root 1 and the odd unit masks in the controls. Uniform live input has mean growth $(3/2)^n$ by counting lifts, but multiplication by $z$ on the unit residues need not be transitive. More importantly, a unit translation in the additive group modulo $t^k$ has order two. The entropy gain from invariance under a single difference in both integer proofs therefore fails. **[H]** Equality of the deterministic polynomial branching number to $3/2$ is not established.

### From cuts to percolation and escape

**[R: Russell Lyons, “Random walks and percolation on trees”, Annals of Probability 18 (1990), 931–958, [author’s publication list and abstract](https://rdlyons.pages.iu.edu/)]** This is the classical threshold problem. The proof below supplies both implications.


**[P]** Give each edge to depth $j$ capacity $b^{-j}$. A positive infimum of cut weights is equivalent to a unit flow bounded edgewise by $C b^{-j}$. Indeed in the finite truncation, the maximum deliverable amount up a subtree is computed by summing the minima of each child edge capacity and the amount deliverable from below it, with infinite supply at the terminal level. This is also the minimum cutting cost by the same choices. Every cut of a truncation separates infinity. Normalize and use a diagonal subsequence on the countably many edges to obtain the infinite flow. Conversely a cut meeting all rays blocks every sufficiently long path by finite branching, so it carries at least the flow. This proves the criterion from the cut definition of $\mathrm{br}$.

For bond probability $p$ with $1/p>\mathrm{br}$, a union bound over a cut costs at most $\sum p^j$, arbitrarily small. For $p>1/\mathrm{br}$ choose $1/p<b<\mathrm{br}$ and the indicated flow $\theta$. At depth $n$ sum $\theta(v)p^{-n}$ on vertices joined to the root by open paths. Its mean is one. Its second moment is the sum over pairs weighted by the two flows times $p^{-h}$, where $h$ is the common prefix depth. Bounding this factor by $\sum_{i=0}^h p^{-i}$ gives a bound $1+C\sum_{i\ge1}(pb)^{-i}$ since each level's squared masses sum to at most its maximum. Cauchy–Schwarz gives a uniform positive probability of an open path at every finite depth, hence of an infinite ray by nested events and finite branching.

For clarity on the electrical argument, on a finite connected graph with positive conductances the energy of a voltage is the sum of conductance times squared differences over unoriented edges. Grounding one point makes the quadratic form positive definite. Solving the resulting linear equations for a unit source gives a flow with energy equal to voltage drop by summation by vertices. Every difference from another unit flow has zero divergence and is orthogonal to this flow in resistance-weighted energy by the same summation. Thus its energy is minimal. With voltage 1 at the root and 0 at wired level $n$, interior harmonicity gives probabilities of hitting the root first for the walk choosing edges proportionally to conductance. Indeed these probabilities satisfy the same averaging equations by the first step and are unique by the maximum principle. Exit occurs almost surely on a finite network with reachable boundary by repeated trials of bounded length. Total current out is therefore root conductance sum times the probability of reaching the level before returning, and equals the reciprocal resistance. The limiting probability is escape, since a walk avoiding return cannot remain in a fixed finite set forever. Visiting a fixed vertex infinitely often would give infinitely many chances to hit the root via a fixed path. This also proves transience when escape has positive probability, by restarting at root visits.

Give an edge to depth $j$ resistance $\lambda^j$, so at nonroot vertices the weight toward the parent is $\lambda$ times each forward weight. For $0<\lambda<\mathrm{br}$ a flow with $b>\lambda$ has energy at most $C\sum_{j\ge1}(\lambda/b)^j$ (use $b=1$ on a ray if necessary). For $\lambda>\mathrm{br}$ take finite cuts with $\sum\lambda^{-j}$ arbitrarily small. By weighted Cauchy–Schwarz crossing one costs at least the reciprocal of this sum. Thus resistance diverges. This proves the threshold assertions directly, leaving endpoint behavior unspecified.

In particular for the three multiplier-3 rules, at each indicated unit root, $\mathrm{br}=\lambda_c=4/3$, $p_c=3/4$. For multiplier 5 these are $6/5$ and $5/6$. The depth-3 finite policy certificate alone gives a lower bound exceeding $1.30$ for multiplier 3, so transience and finiteness of resistance are independent of the limiting proof.

### 152.2 · Finite resistances and a certified tail

**[P] Network convention.** Keep the entire inverse tree including unary rays. For each listed periodic root cut just the backward edge that would reintroduce the root. The two-cycle based at 1 thus gives the path $1,2,4,8$ before its first split. In the integer cases the children of $x$ are $2x$ and, when positive and integral, $(2x-d)/q$. In the polynomial case they are $zx$ and, when polynomial, $(zx+1)/(1+z)$. Deterministic forward iteration precludes any further identification of vertices. The only integer positivity exception among integral candidates is $x=1$ for $3x+5$. Its forward cycle is $(1,4,2)$, so it cannot appear below the root of either listed $3x+5$ tree.

**[P] Series and parallel.** Wire level $k$ to ground and send a unit flow. For child subtrees of resistances $s_i$, the minimum of $\sum_i (1+s_i) u_i^2$ over $\sum_i u_i=1$ is $1/\sum_i(1+s_i)^{-1}$, attained at currents proportional to $(1+s_i)^{-1}$. This follows by Cauchy–Schwarz and proves the recursion starting at $R_0=0$. Restricting deeper flows proves monotonicity. If the limit is finite, a diagonal subsequence of the minimizing flows (currents in $[0,1]$) gives a conserved unit flow whose energy on every finite prefix is at most the limit. Conversely every infinite unit flow restricts to each finite prefix, so the limit is the minimum infinite energy $R$. A nonunit modulo $q$ (modulo $t=1+z$ in the polynomial case) begins a unary ray. Its resistance at depth $k$ is $k$, but an infinite flow of finite energy must put zero current there. These rays therefore enter the finite calculation and the walk degree, while dropping out of infinite parallel composition.

**[P] Uniform enclosure.** On unit subtrees beyond all exceptions, put $D=2(q-1)$, using $q=2$ for the polynomial case. Along the doubling ray a vertex with two unit children occurs within the first $D$ vertices, counting the start. For $q=3,5$ the powers of 2 run through the units modulo $q$ in $q-1$ steps. If the first eligible numerator $2^{j+1}x-d$ vanishes modulo $q^2$, the candidate $q-1$ steps later does not, since $2^{q-1}$ is respectively 4 or 16 and $q\nmid d$. In the polynomial case $x=1+a t+O(t^2)$ gives $(zx+1)/t\equiv 1+a\pmod t$, and multiplying by $z=1+t$ flips $a$. Splitting equally at these unit forks costs at most $D-1$ before the first split and $D\,2^{-j}$ on the $2^j$ paths from split generation $j-1$ to generation $j$ for $j\ge1$. The total is at most $2D-1$. The lower bound is 1, since level $j$ has at most $2^j$ edges carrying total current 1 and $\sum_{j\ge1}2^{-j}=1$.

**[P] Tail algorithm.** Start with $[1,2D-1]$ for every unit residue modulo $q^r$ (modulo $t^r$ for polynomials). Double the residue for the first child, multiplying by $1+t$ in the polynomial basis. The second child's integrality and unit test are known since $r\ge2$. If it conducts, its residue is determined to precision $r-1$. Use the interval hull over all $q$ lifts. Compose by the increasing function $(1+s)(1+u)/(2+s+u)$ or the unary $1+s$ and intersect with the old enclosure. Every round preserves inclusion by induction, with no assumption about frequencies or realizability of independent lifts. After 112 rounds, use the resulting intervals at depth $L$ of the actual tree and propagate to the root. The finite prefix explicitly checks the cycle cut. With scale $S=10^8$, branch endpoints $h,n$ already including the connecting edge use $\lfloor hn/(h+n)\rfloor$ below and $\lfloor(hn+h+n-1)/(h+n)\rfloor$ above. The code checks input endpoints before adding the edge, so $h,n\le17S$ and these expressions fit unsigned 64-bit arithmetic.

**[C] Resistance certificate.** The first eleven lines of `resist.out` are reproduced below. All five rightmost columns use scale $S$. Each inclusive interval $[a,b]$ for $SR$ also gives $[\deg(o)a,\deg(o)b]$ for $S G(o,o)$ and $[S/(\deg(o)b),S/(\deg(o)a)]$ for unscaled escape probability. The file continues with all 240 reduced fractions $R_1,\ldots,R_{24}$, computed independently of the tail using integer pairs. The polynomial finite calculation uses long division in the $z$ basis. The tail uses the $t$ basis.

```text
map root degree r L floor(1e8 R24) lo(1e8 R) hi(1e8 R) lo(1e8 escape) hi(1e8 escape)
3+1 1 1 9 40 537535810 580823908 580823911 17216922 17216923
3-1 1 1 9 40 557400496 651672443 651672446 15345132 15345133
3-1 5 1 9 40 362230190 390932854 390932856 25579840 25579841
3-1 17 1 9 40 307111726 322946520 322946522 30964879 30964880
3+5 1 1 9 40 741983059 834637729 834637732 11981246 11981247
3+5 187 2 9 40 342123160 413508539 413508541 12091648 12091649
5+1 1 1 7 50 697578063 734968277 734968523 13606024 13606030
5+1 13 2 7 50 540128895 710985441 710985609 7032491 7032493
5+1 17 1 7 50 601108843 681504975 681505250 14673401 14673408
CF 1 1 14 26 332185195 379602497 379602499 26343346 26343347
```

### Escape, harmonic measure and the speed law

**[P]** For unit conductance the preceding hitting calculation yields
$$
 p_{\rm esc}(o)=\frac1{\deg(o)R},\qquad
 G(o,o)=\sum_{j\ge0}\Pr_o(X_j=o)=\deg(o)R .
$$
Indeed the number of visits including time zero has a geometric distribution with expectation $1/p_{\rm esc}$. In particular **[C]** $5.80823908\le G(1,1)=R\le5.80823911$ and $0.17216922\le p_{\rm esc}(1)\le0.17216923$.

**[P]** The walk converges to an end, since after the final visit to each finite level its ancestral prefix is fixed. Given that the end goes through a vertex $v$, its probabilities on the child cylinders are
$$
 \frac{(1+R(u))^{-1}}{\sum_{w\text{ child of }v}(1+R(w))^{-1}}
$$
for the downward subtree resistances. To see this, on each visit to $v$ the chance to take child $u$ next and never return is $\deg(v)^{-1}(1+R(u))^{-1}$, by the hitting calculation on that branch with one series edge. Sum over all visits and normalize. Hence harmonic measure is exactly the energy-minimizing flow on cylinders and assigns mass zero to each nonunit ray. In the standard intact tree a live fork occurs within four successive vertices along any live path, since until a fork the only live continuation is doubling. Each conducting branch at a fork has conductance in $[1/8,1/2]$, so conditional masses are at most $4/5$. This proves non-atomicity and exponential decay of cylinder masses. The argument also makes every finite cylinder computable with shrinking enclosures. For example finite truncations with terminal live resistances 0 and 7 bound the answer. To see that their gap tends to zero, the flows minimizing to a wired live level have bounded energy, and the maximal terminal current is $O(n^{-1/2})$ since the entire path to it carries at least this much current at each edge in the sense that $n$ times its square is bounded by total energy. The extra terminal energy is at most seven times that maximal current.

**[P] The full-tree speed is exactly zero.** Write $|X_j|$ for depth and use the integer label in $\log_2 X_j$. On the actual tree, almost surely,
$$
 \lim_{j\to\infty}\frac{|X_j|}{j}
 =\lim_{j\to\infty}\frac{\log_2 X_j}{j}=0 .
$$
Start a clock counting only traversals between live vertices. A trip into a nonunit ray always returns but has infinite mean duration. Indeed on the ray, starting at distance 1, the probability to reach $L$ before 0 is $1/L$, and the expected time to either boundary is $L-1$. These follow by substituting $i/L$ and $i(L-i)$ in the first-step equations. Send $L$ to infinity. Repeated trips before a live move have a geometric bound on their number, so each tick occurs in finite time almost surely.

Group ticks in blocks of seven. From every live vertex beyond the initial stem, among $x,2x,\ldots,2^5x$ there is a label congruent to $5\bmod9$ because 2 has order six. At it the odd child starts a nonunit ray. Following the indicated doublings and entering that child has conditional probability at least $3^{-6}$. This excursion finishes within the block in the live clock. Only finitely many blocks start on the initial stem by transience. Thus for any fixed integer $B$, the conditional expected duration of a block capped at $B$ is eventually at least $3^{-6}\mathbb E\min(B,\tau)$, where $\tau$ is the return duration from distance 1 on the ray.

For completeness, bounded differences from conditional means have sample average tending to zero. Cross terms vanish by conditioning, so the second moment of a sum of $n$ such differences is $O_B(n)$. Chebyshev along $n=k^2$ gives summable error probabilities, and bounded increments fill the gaps. Summable probabilities imply only finitely many exceptions by the union bound on each tail. Apply this to all integer caps and then let $B$ increase. Elapsed time per block diverges almost surely. The number of live steps by time $j$ is therefore $o(j)$.

To include the current excursion, sum the increments of distance to the live tree only on steps **starting off** it, putting zero at all other times. This is a bounded-difference martingale with sum $M_j=o(j)$ by the same argument. Within an excursion the distance is one plus a difference of two such sums, bounded by $1+2\max_{i\le j}|M_i|=o(j)$. Live ancestral depth is at most the live clock. Finally $1\le X_j\le 2^{|X_j|}$ since no child exceeds twice its parent. This proves both limits. Deleting the rays for the resistance calculation and then timing the walk on that pruned network would change the question.

### 152.3 · Clipping and adding the consecutive path

**[P]** The shortcut graph $G_N$ keeps the in-range arrows on $[1,N]$ as simple undirected edges, suppressing loops and duplicates. It is a pseudoforest. Forward iteration from each vertex ends at a sink or in a directed cycle, and adjacent vertices have the same terminus. Every component therefore has one such terminus. A tree results at a sink or when the only cycle collapses after simplification. The largest odd label is a directed sink, but it need not be isolated. **[C]** For every $N\le2048$ every component is a tree after simplification (`M9`). Excluding longer cycles in every clip would require a further global result.

For $N\ge3$ the largest odd label is a sink because $(3x+1)/2>N$. The cycle $1,2$ is separate. Consequently the global resistance diameter is **infinite for every $N\ge3$**, as are the all-vertex cover time and worst commute time. For $N=1,2$ the diameters are respectively 0 and 1. For any $1,n$ in distinct components the round trip is impossible. In a common component containing 1, resistance equals tree distance because its only cycle collapsed and every unit flow must traverse the unique path. The same formula holds on every tree component. On an undirected cycle of length $l\ge3$ use $a(l-a)/l$ for the two arcs of lengths $a,l-a$, adding the lengths of the two off-cycle arms in series when the attachment points differ. At one attachment use the distance in its hanging tree. These formulas follow from conservation across bridges and minimization on the two arcs. If one instead maximizes only **finite** resistances, the bounds $\lfloor\log_2 N\rfloor\le R_{\max}^{\rm fin}\le N-1$ follow from powers of two and simple paths. **[H]** No sharp order for this changed statistic is claimed.

**[R: [Dossier #21](./rotating-local-limit-and-fusion-graphs.md), §6, Theorem 110.1 and equations (9)–(11); orientation only, `M2`]** The fusion convention and angular variable are those of C110. Its $H_N$ involves $m\log(2N)/N+\|m\log_2 3\|$ minimized over $m\ge1$. For the pointwise resistance problem the proof below sums reciprocal energy weights over all frequencies. No lower bound on a spectral gap independent of $N$ is assumed.

### A uniform resistance bound from dyadic interpolation

**[P] Theorem.** Fix an odd integer $a>1$ and bounded odd offsets $|d(u)|\le D$ on odd inputs. On $[1,N]$ take the simple graph with consecutive edges, doubling edges and all in-range edges from odd $u$ to $(au+d(u))/2$. Then
$$
R_{\max}(G_N^+)=\Theta_{a,D}(1)\qquad (N\ge2).
$$
This includes the three constant integer controls and arbitrary bounded sparse edits of the odd offset. The proof uses only integer separation of powers, even at scales admitting unusually close rational approximations.

**[P] Proof.** For real vertex values $f$, write $E=\sum_{uv\in E(G_N^+)}(f(u)-f(v))^2$ and interpolate linearly on the unit intervals. We show $|f(n)-f(1)|\ll_{a,D}\sqrt E$ for every $n$. Indeed the supremum of $|f(v)-f(w)|^2/E$ over nonconstant $f$ is $R(v,w)$. To see this, pair the edge differences of $f$ with those of the unit-current voltage from $v$ to $w$. Summation by vertices gives $f(v)-f(w)$ and the voltage energy is $R(v,w)$. Cauchy–Schwarz gives the upper bound and choosing the voltage gives equality. Conversely every unit current from $1$ costs at least $1/\deg(1)$ by Cauchy–Schwarz, and $\deg(1)\le D+5$ since an odd source mapping to $1$ is at most $(D+2)/a$. For $3x+1$ the degree is one.

For $n\ge4$, put $K=\lfloor\log_2 n\rfloor-1$ and $M=2^K$, so $2M\le n<4M$. On $0\le t\le1$ use
$$
h_j(t)=f(2^{j+t})\quad(0\le j\le K),\qquad
g_j(t)=(1-t)h_j(t)+t h_{j-1}(t)\quad(1\le j\le K).
$$
Each $g_j$ has equal endpoint values and extends periodically. The following three energy estimates use $L^2[0,1]$ norms and $\alpha=\log_2 a$.
$$
\sum_{j=1}^K 2^{-j}\|g_j'\|_2^2+
\sum_{j=2}^K 2^j\|g_j-g_{j-1}\|_2^2+
M\|g_K(\cdot+\alpha)-g_K\|_2^2\ll_{a,D} E. \tag{FT}
$$

For the first two terms, the chain rule gives $\sum_{j=0}^K 2^{-j}\|h_j'\|_2^2\ll \int_1^{2M}|f'|^2\le E$. Also
$$
\sum_{j=1}^K 2^j\|h_j-h_{j-1}\|_2^2
\ll \int_1^M |f(2x)-f(x)|^2\,dx\ll E.
$$
On $k\le x\le k+1$ compare via $k,2k$ using at most three adjacent unit edges and one doubling edge. Each such edge enters only boundedly many intervals. Differentiating and subtracting the displayed formulas for $g_j$ now gives both terms.

For the shift term let $x=2^{K+t}$ and $y=2^{K+\{t+\alpha\}}$, where braces denote fractional part. Put $b=\lceil\log_2 a\rceil$ and $\rho=a/2^b\in(1/2,1)$. Then $y=\rho x$ or $2\rho x$. In comparing the four values of $f$ at $x,x/2,y,y/2$, first use halving to reach $x/2^{b-1}$ from $x$ and to connect $y$ with $y/2$. One of $y,y/2$ equals $\rho x$. Choose a positive odd $u$ within one of $x/2^{b-1}$. Its image differs from $\rho x$ by at most $(a+D)/2$. For sufficiently large $M$ this edge is in range, since $\rho M\le \rho x\le2\rho M$ and $\rho<1$. The two discrepancies use boundedly many unit edges. Each comparison of real $s,2s$ uses the doubling edge from $\lfloor s\rfloor$ plus at most three unit edges. Interpolation and Cauchy–Schwarz therefore bound the squared difference of the convex combinations by a constant times the sum of squared edge differences on these paths. Each edge can occur only for $x$ in a set of bounded length, since at least one endpoint is within bounded distance of $cx$ for one of finitely many fixed positive $c$. As $M\,dt\ll dx$, integration proves the last term of (FT). Bounded $M$ uses only a bounded path.

Write $\widehat g(m)=\int_0^1 g(t)e^{-2\pi i mt}\,dt$ and $\|s\|_{\mathbb R/\mathbb Z}$ for distance to the nearest integer. For $1\le m\le M$ choose $j=\max(1,\lfloor\log_2 m\rfloor)$. Weighted Cauchy–Schwarz on the telescoping sum from $j$ to $K$ gives
$$
m|\widehat g_K(m)|^2\ll
2^{-j}m^2|\widehat g_j(m)|^2+
\sum_{l=j+1}^K 2^l|\widehat g_l(m)-\widehat g_{l-1}(m)|^2,
$$
since $m\sum_{l>j}2^{-l}\le2$. For any finite list of frequencies, the sum of squared coefficients is bounded by the squared norm, by expanding the nonnegative squared error after subtracting the corresponding Fourier sum. Apply this to the differences and to the derivatives, whose coefficients are $2\pi i m\widehat g_j(m)$ by integration by parts. The shift term supplies the factor $|e^{2\pi i m\alpha}-1|\ge4\|m\alpha\|_{\mathbb R/\mathbb Z}$. After summing we obtain
$$
\sum_{m=1}^M (m+M\|m\alpha\|_{\mathbb R/\mathbb Z}^2)|\widehat g_K(m)|^2
+\sum_{m>M}(m^2/M)|\widehat g_K(m)|^2\ll_{a,D} E.
$$

The key estimate controls the full sum of reciprocal weights.
$$
\sum_{m=1}^M \frac1{m+M\|m\alpha\|_{\mathbb R/\mathbb Z}^2}\ll_a 1.
$$
Let $P=\lfloor\sqrt M\rfloor$. Pigeonhole the fractional parts of $0,\alpha,\ldots,P\alpha$ in $P$ equal intervals and reduce the resulting fraction to $p/q$. Then $1\le q\le P$ and $|q\alpha-p|\le1/P$. For large $P$,
$$
1\le |a^q-2^p|\le 2a^q/P,
$$
by oddness and the mean value theorem. Thus $q\gg_a\log M$. For $1\le r\le B=\lfloor q/2\rfloor$ one has $\|r\alpha\|_{\mathbb R/\mathbb Z}\ge1/q-r/(qP)\ge 1/(2q)$. In each block $jB<m\le(j+1)B$, the fractional parts have that separation. A circular interval of radius $s$ about zero therefore holds at most $1+4qs$ of them. The first block also has separation from zero, so its contribution is $O(q^2/M)$ by summing inverse squares. For $j\ge1$, ordering by increasing distance bounds the contribution by
$$
\frac1{jB}+\sum_{r\ge1}\frac1{jB+Mr^2/(16q^2)}
\ll \frac1{jq}+\frac q{\sqrt{jqM}},
$$
by comparison with the integral from zero to infinity. Summing up to $M/B$ costs $O((\log M)/q+1)$. Bounded $M$ poses no difficulty.

Since $\sum_{m>M}M/m^2\le1$, weighted Cauchy–Schwarz bounds the sum of absolute nonconstant coefficients by $O_{a,D}(\sqrt E)$, including negative frequencies by symmetry. This bounds pointwise deviations from the mean. Indeed convolving with $J^{-1}|\sum_{r=0}^{J-1}e^{2\pi i rt}|^2$ multiplies coefficients by $(1-|m|/J)_+$. These kernels have integral one and mass tending to zero outside every neighborhood of zero by the geometric sum, so the convolutions converge uniformly by continuity.

Finally, the mean of $g_K$ differs from that of $g_1$ by $O(\sqrt E)$ by (FT) and $\sum_j2^{-j}<\infty$. The latter mean is within $O(\sqrt E)$ of $f(1)$ by the path up to $4$. At $t=\log_2(n/(2M))$, $g_K(t)$ averages $f(n/2)$ and $f(n/4)$ with nonnegative weights summing to one. Two rounded doublings give $|f(n)-g_K(t)|\ll\sqrt E$. Smaller $n$ use the path directly. This proves the claim. $\square$

### Exact diameter of the finite fusion graphs at nine scales

[P] Take the simple unit graph on $[1,N]$ with the path and all in-range shortcut edges. Write $N=2^h$. Ground vertex $1$ and let $L$ be the reduced Laplacian. It is positive definite because its quadratic form is the sum of squared edge differences with ground value zero, and the path connects every vertex to ground. Extend $H=L^{-1}$ by a zero row and column at the ground. The solution for one unit of current from $i$ to $j$ is the difference of columns $i,j$ of $H$, so
$$
R(i,j)=H_{ii}+H_{jj}-2H_{ij}.
$$
From $i$ one can subtract one when odd and then halve, reaching $1$ in at most $2h$ edges. Thus $H_{ii}=R(i,1)\le 2h$ by sending the unit along that path. Positivity of the two by two principal minors on the reduced indices gives $|H_{ij}|\le 2h$.

[P] Two logically separate checks certify the maximizing pair and the exact resistance. First, `fusion.c` uses integer elimination with rounding to produce a symmetric integer matrix $K$ at scale $S=2^{55}$. Regardless of elimination accuracy, if $e$ is the largest absolute column sum of $LK-SI$ on the reduced indices, then
$$
K-SH=H(LK-SI),\qquad \max_{i,j}|K_{ij}-SH_{ij}|\le 2he.
$$
Consequently each integer score $K_{ii}+K_{jj}-2K_{ij}$ differs from $SR(i,j)$ by at most $8he$. The checker enumerates every unordered distinct pair and requires the two largest scores to differ by more than $16he$. Signed products use 128-bit intermediates. In the back substitution, checked bounds $S$ for off-diagonal weights and $32S$ for entries and diagonal terms bound each accumulator by $2048\cdot32S^2=2^{126}$.

[P] Second, the winning pair is $(1,b)$ with $b=N-1$ in every certified row. Expanding a determinant along a column gives the cofactor formula
$$
R(1,b)=\det L_{\widehat b,\widehat b}/\det L .
$$
The program places $b$ last, rebuilds the exact sparsity pattern from the graph and fills in all pairs of remaining neighbors at each elimination. Over each trial-divided prime $2^{29}<p<2^{30}$, subtracting multiples of the pivot row leaves the determinant unchanged. Hence the product of pivots before $b$ gives the numerator and multiplication by the last diagonal gives the denominator. A zero pivot before $b$ discards that prime. To check the modular arithmetic, put $B=2^{32}$ and $pq\equiv -1\pmod B$. For stored residues $x,y<p$, the quantity
$$
\big(xy+p((xyq)\bmod B)\big)/B
$$
is integral, below $2p$, and congruent to $xy/B$ modulo $p$. This multiplies residues stored with a factor $B$ using only unsigned word operations and one conditional subtraction. The dividend is below $2^{63}$.

[P] Both minors are positive and bounded by $\prod_{i=2}^N\deg(i)$. Indeed each real positive definite principal block has positive pivots, and Schur subtraction can only reduce the remaining diagonals. The product of the distinct moduli exceeds this bound. Thus solving the simultaneous congruences uniquely recovers each integer in its allowed range. The reconstruction in `fusion.py` verifies the product bound, the score error and the displayed interval by integer inequalities before reducing the fraction.

[C] In the table, `residual` is $e$, `winner` and `runner_up` are integer scores, and the last two columns bound $10^8 R_{\max}$ from below and above. The first three exact diameters are $7/3$, $88700/32533$ and $16426138865439/5634642669532$. Full reduced fractions are in `fusion.rat`. The nonmonotonicity between successive displayed sizes precludes extrapolation by simple monotonicity. The 1024 and 2048 intervals are valid but not tight; the exact floors are 333740975 and 330531688.

**Note `M8`.** Powers of two understate $\sup_N R_{\max}(G_N^+)$. At $N=2^h-1$ the top vertex has degree one. A referee sweep of every $N\le4096$ (floating point, evidence only) found dyadic-band maxima of $\max_bR(1,b)$ rising 3.490, 3.837, 3.958, 4.054, 4.134, 4.181, 4.211, 4.233, 4.253, with shrinking increments. The overall maximum is about 4.2525, at $N=4063$. This is consistent with the theorem. The bounded order rests on the proof, not on the table.

```text
N E a b residual winner runner_up lower_e8 upper_e8
8 12 1 7 37 84067193044249208 72486508288153647 233333333 233333334
16 26 1 15 118 98231158994931221 94983313185610958 272646236 272646237
32 56 1 31 572 105031331656274294 102191610980901235 291520506 291520507
64 114 1 63 2054 111283835899730278 108476487140493383 308874692 308874693
128 232 1 127 10657 113103235013474639 111333090733071666 313924539 313924540
256 466 1 255 58798 117621414175629911 114833010892955541 326465005 326465006
512 936 1 511 240040 116436279727331811 115188045979261874 323175596 323175597
1024 1874 1 1023 1184984 120242858735371692 117400564233726469 333740975 333740977
2048 3752 1 2047 5726872 119086591015692788 117286976785042218 330531686 330531690
```

[C] The SHA-256 of `fusion.out`, including the prime and both residues on each `crt` row, is `31c8bdc13f972a89e095398a4e75804f5e9403603283de65e0ff1184a48c3ea0`. The SHA-256 of `fusion.rat` is `9be9a9c31c7e452462212d39c32a1f8240326cca1117ee74b626c5efebb1ec71`.

### Commute and cover times

**[P]** On a finite connected component write $n$ for its order, $m$ for its edge count and $d_w$ for degrees. For $n=1$ all internal times are zero. For $n\ge2$ define $H(u,v)$ to be expected first hitting time and
$$
 S(v)=\tfrac12\sum_w d_w R(v,w).
$$
Then
$$
 H(u,v)=mR(u,v)+S(v)-S(u),\qquad
 \kappa(u,v)=2mR(u,v).
$$
Indeed take the symmetric grounded inverse $K$ extended by zeros as above. The Laplacian in the first coordinate of column $K_{\cdot v}$ is $\delta_v-\delta_{\rm ground}$ by the defining equations and zero column sum of the Laplacian. Expand $R(u,v)=K_{uu}+K_{vv}-2K_{uv}$. Applying the Laplacian to the proposed hitting function cancels the diagonal terms in $u$ and gives $d_u-2m\mathbf1_{u=v}$. Off $v$ these are exactly the first-step equations, and the value at $v$ is zero. Finite expectation follows from a positive uniform chance of reaching the target within $n$ steps, and uniqueness from the maximum principle. Adding the two directions proves the second identity. In particular on $G_N$ use the number of edges of the common component, not the total across disconnected components.

For worst starting point expected cover time $C$, diameter $D_R$ and harmonic sum $h_n=\sum_{j=1}^n j^{-1}$,
$$
 mD_R\le C\le 2mD_R h_n.
$$
The lower bound uses the longer direction of a diameter commute. To prove the upper bound independently permute the vertices and let $\tau_j$ be the first time the first $j$ labels have all been visited, with $\tau_0=0$. For $j>1$, conditional on the entire trajectory and the unordered first $j$ labels, the last listed label has probability $1/j$ of being last visited among them. This is the event it is unvisited at $\tau_{j-1}$. With the permutation revealed first this event is known at that stopping time, so the expected increment is bounded by $2mD_R/j$ by restarting the walk there. The first label costs at most $2mD_R$. This argument also gives a lower bound $a(h_s-1)$ by ordering any subset of size $s$ with all distinct ordered hitting times at least $a$.

On $G_N^+$, bounded degree $\Delta$ gives $R(u,v)\ge 1/\Delta$ for distinct vertices, while the trace estimate bounds every resistance above by a constant. Thus every distinct pair has commute time $\Theta(N)$, in particular $(1,n)$ for $2\le n\le N$. The values $S(v)$ lie in $[0,mD_R]$. Partition that range into a bounded number of intervals of length at most $m/(2\Delta)$. One contains $\gg N$ vertices and all their ordered hitting times are at least $m/(2\Delta)$ by the formula. Since $m\asymp N$ and $h_n\asymp\log(n+1)$ by integral comparison,
$$
 \boxed{C(G_N^+)=\Theta(N\log N)}.
$$
The lower bound holds for every starting point. All constants can depend on the fixed multiplier and offset bound.

## Stage-1 adversarial audit and Theorem M

**[R: audit vocabulary only — [Wave 60](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, [Wave 82](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md) §2, [Wave 99A](../autopsies/wave99a-theorem-m-inversion-and-f10.md) §3, [Wave 110A](../autopsies/wave110a-c105-extremal-trees-and-c106-quadratic.md) §2, [Wave 115B](../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md), Executive Summary, item 2, and [Dossier #21](./rotating-local-limit-and-fusion-graphs.md), final audit rows F-REC and F-LOC]** These identify the scope tests below. **[P]** The logic is that a uniform deduction cannot have a conclusion false for a member satisfying its premises. Different rows can have different witnesses.

* **F0, periodically linear maps.** The local coordinate exists throughout the odd family. Periodicity of the rule does not force termination.
* **F1, closed local conditions.** Every code cylinder lifts, including prefixes of negative cycles. Positive integers are dense in the 2-adic space. The positive cone cannot be selected by a condition closed there and true on every positive integer.
* **F2, edit stability.** Two changes suffice to create a cycle. The fusion trace estimate still holds. Exact root resistance may change, so no edit-invariance of that value is claimed.
* **F3, bounded offsets.** The sparse ray forces positive growth despite bounded offsets. The constant-offset inverse formula fails precisely when pulling the common $d$ out of the sum.
* **F4, exceptional sets.** A Haar-typical slope law says nothing pointwise about the countable set of positive integer starts. No density-one basin assertion follows.
* **F5a, rational cycles.** Every periodic word gives a rational 2-adic fixed point because its denominator is odd. The multiplier sees no cancellation at the other primes.
* **F5b, rank.** Fixed finite residue policies have slack. Passing to unbounded precision needed separate uniform estimates and still proves only tree growth.
* **F6, component counts.** Claiming that the root tree contains every positive vertex would assume the target. We use only first-hit vertices.
* **F7, spectral detection.** The fusion Fourier sum controls voltage oscillation. It is not a detector for a single integral fixed-point congruence.
* **F8, entropy and capacity.** The gap distribution is an auxiliary probability on words. No entropy estimate is treated as transport of the actual positive integers to a uniform law. The $5x+1$ comparison is decisive here.
* **F9, lift blindness.** The worst and best lifts control all environments by inequalities. Their agreement in exponential rate does not recover a single high lift or the value of a variable offset.
* **F10, inverse attachment.** Current uses actual attachments inside the tree. Componentwise bounds cannot decide which root receives a specified exterior label.
* **F11-NF, number fields.** Neither local expansion nor the energy minimum supplies a descent from a number field or from $\mathbb Q_2$ to positive integral dynamics.
* **F12-GGT, affine displacements.** Return expansion measures the valuation of the slope. It leaves the integral divisibility of the translation by the fixed-point denominator unchecked.
* **F-REC, shared records.** Prefix counts, slopes and endpoints use one parity word. The arguments condition on the records they share. Independence in the reference gap experiment is imposed before conditioning, and the tilted law requires the two explicit divergence estimates.
* **F-LOC, local limits.** The tree bounds hold at deterministic roots by flows and uniform upper estimates. Even that strengthening does not establish that another component is absent.

**[P] Adversarial checks.** The all-even point 0 and all-odd point $-1$ test the endpoint formulas, and the zero second difference prevents a spurious finite upper bound. Using actual rather than truncated values matters even for the integrable inverse. A dyadic disk can exit before the Gauss point. The counterexample to a minimum depth label is 3. A cut through live descendants must still allow for nonconducting rays when computing ordinary random-walk time. The independent finite-resistance and tail recursions include and exclude those rays respectively. In the upper proof small conditional information is derived after tilting, and in the lower proof a correction flag is public so its entropy cancels. The latter proof uses the height of a *whole* gap word for decoding, not a promise that a single residue uniquely specifies an infinite environment. The polynomial translation step is explicitly withheld.

**[P] Elimination filter.** Eliminate local smoothness as a separator, permutation-only Volkenborn evaluation, inference of per-root growth from the Haar row mean, inference of positive speed from finite resistance, and inference of dynamical connectedness from fusion. Retain the exact secant tree, independent integer growth bounds, zero-speed theorem and bounded fusion resistance as structural results. **[H]** No surviving bridge to either half of the frozen conjecture is asserted.

## Reproducibility

**[C]** From the verification bundle, run `(ulimit -v 240000 && timeout 12s ./replay.sh)` with the Stage-1 manuscript placed one directory above the bundle under its original file name (`M3`). The manifest pins outputs, not sources. The accompanying directory contains the sources, exact output arrays and reduced fractions. The executable recompiles the C11 sources with the compiler's 128-bit integer extension for the fixed-point matrix calculation, regenerates the outputs in a temporary subdirectory, compares bytes and hashes, and checks the tables against the manuscript. All mathematical certificate comparisons are integer comparisons. The digests below identify the exact output files.

```text
2438ff958e9bdcb55380a60af60a940c9dbe7148bae1f67f2a5495ea0be09257  mahler.out
72fd20ad9c6c74b30ad3a01a593f04f20b5d5f46ad1466f2caa5b42e09b78042  lifts.out
7aab6785748c87abedfcee172facc45d2e4b95fe1a66d53a7ee2ebd9a911f282  checks.out
c1b19dba23119e99d5713ae5d24b244a82febc2fabba7826278f0ec9c12d261f  controls.out
59a240f412b9ed12abbec1732683c551c2ae3f1b997cf5138feeca4fe1797b38  pf.out
4718046e95c9c8a7fba139a901ac7b4445012d9a08b3d732330a531cfa2101da  resist.out
31c8bdc13f972a89e095398a4e75804f5e9403603283de65e0ff1184a48c3ea0  fusion.out
9be9a9c31c7e452462212d39c32a1f8240326cca1117ee74b626c5efebb1ec71  fusion.rat
```

## Referee Certification Record

**Verdict: `CERTIFIED WITH ERRATA`.** This is the cross-model hostile Stage-2 referee audit (Wave 138) of the Wave 121A Stage-1 manuscript and its verification bundle. It found **0 fatal errors**, **2 repairable errata** (absorbed above) and **12 minor notes**. New code was written from the mathematical definitions, with no reuse of Stage-1 code. It recomputed every displayed numerical panel and every auxiliary certificate: 283 named checks and roughly 8,000 elementary exact assertions, plus exhaustive scans, with 0 unexplained mismatches. Every job ran under `ulimit -v 240000` and `timeout 12s`.

**Replay and integrity.**
- All 8 output digests in the bundle manifest verify, and so does the frozen statement hash.
- The Stage-1 replay passes in about 4.2 s. It regenerates all outputs in a temporary directory and byte-compares each with its archived copy. It recomputes the manifest, checks every displayed panel, and byte-compares the whole manuscript.
- A relocated copy (a path containing a space, run from `/`) passes and leaves no residue.
- Altering one byte of an output, or one digit of the manuscript, makes the replay fail.

**Independent recomputation.**
- **Part I (§151).** 424 jobs, about 7,400 exact comparisons.
  - Mahler arrays of $\Phi$ and $\Phi^{-1}$ for $n\le512$ modulo $2^{24}$, for all ten maps. They were computed at 1,100-bit precision, so every valuation and every nonvanishing is exact. All ten arrays and all ten summary rows match.
  - $A_{T^k}=P/D^2$ was checked to order $4\cdot2^k-1$ ($k\le6$) and to order 600 ($k\le4$ and $k=6$), together with the lower bound $v(a_n(T^k))\ge\max(0,\lceil2(n-2q+1)/q\rceil)$.
  - Special values $a_3(\Phi)=-20/3$ and $a_3(\Phi^{-1})=4/9$; the valuation laws at $2^m$ and $3\cdot2^j$; the isometry envelope.
  - Both inverse-spike bounds and positivity for $3\le n\le512$, and every constant in the tail estimate.
  - Periodicity of $2^{-k}a_{2^k+j}(\Phi)$:
    - an independent implementation of the reduction lemma agrees with brute force in 4,947 of 4,947 cases;
    - the max table is reproduced, along with all 50 survivor rows;
    - the classes $6593$ and $55745\bmod2^{16}$ are confirmed.
  - The secant set $D\Phi(0)$ modulo 64 and its counts through $h=14$, computed both from the inverse sum and from forward secants. Also the mod-8 secant sets, and the sets at $-1$ and $1$.
  - All 72 Volkenborn table entries and the closed forms.
  - The carry-free inverse coefficient on all 1,023 supports, all 1,013 mixed coefficients nonzero, and the transported table.
  - The carry-free bounds `1499869`/`1500165` at $r=14$.
- **Part II (§152.1–152.2).** 75 sub-checks.
  - All 19 Gate-0 cycle rows. The identity $\gcd(U,2^{27}-3^{17})=(2^{27}-3^{17})/5$ at 187. The ray totals (245 edits, 303 bits) and the two-edit cycle.
  - All 13 Perron–Frobenius rows: 52 brackets and 52 counts, exact at scale $10^9$. Every $\beta_r<1+1/q<\gamma_r$.
  - All 240 reduced fractions $R_1,\dots,R_{24}$, byte-identical.
  - An independent tail certificate. It does not use the Stage-1 starting interval $[1,2D-1]$. It uses exact super- and sub-solution tables on residue classes. All ten resistance and escape enclosures lie inside the stated ones. For example, $5.80823909\le R\le5.80823910$ at root 1, and the three $5x+1$ enclosures are strictly tighter.
  - All ten root degrees.
  - The sparse-escape gap (17 edited, losing parent 26) and the paired-branch repair (all live $x\in(128,10^5]$).
- **Part II (§152.3).** 95 atomic checks.
  - Edge counts for $N=2^3,\dots,2^{11}$.
  - The maximizing pair $(1,N-1)$, certified by a residual-bounded floating inverse at scale $2^{40}$.
  - Exact diameters. Each reduced fraction is verified by modular elimination over up to 200 62-bit primes, disjoint from the Stage-1 primes, with a Hadamard size bound. Perturbed fractions fail every congruence.
  - Exact rational elimination for $N\le128$.
  - Commute and hitting identities exactly for every ordered pair at $N=8$ and $N=16$.
  - Disconnection of $G_N$ for every $3\le N\le2048$.
- **Repository inputs.** Every cited file and section exists. The external-review recommendation on Lemma 19.1 of Dossier #19 is now disclosed (`E2`).

**Proof audit.** Every proof in §§151.1–151.3 and §§152.1–152.3 was re-derived line by line, including theorems, lemmas, corollaries, edge cases, quantifiers and tags. This covers:
- the rational Mahler series and its exact liminf;
- the isometry envelope, the even recurrence and the inverse-spike inductions;
- the positivity estimate for $n\ge512$;
- the periodicity lemma;
- the secant description and nowhere differentiability;
- the Volkenborn identities and the pairing congruence;
- the Berkovich survivor, equilibrium and repelling-disk statements;
- the policy Perron–Frobenius bounds and the limit formulas;
- the entropy upper bound (U) and the direct-flow lower bound;
- the Lyons thresholds and the electrical identities;
- the uniform resistance enclosure and the tail algorithm;
- harmonic measure and zero speed;
- the fusion Fourier and Diophantine estimate;
- the determinant certificates;
- commute and cover times.

Only the sparse-escape protection step fails (`E1`). Its conclusion is restored by the paired-branch repair.

**Absorbed errata.**
- `E1`: the sparse-escape lower bound (§152.1) claimed that the ordinary odd child $u\equiv1\bmod4$ of an even parent is never edited. Edits occur exactly at ray vertices $\equiv1\bmod4$; for example, 17 is edited and loses its ordinary parent 26. The step is replaced by the paired-branch argument ($y'\equiv2\bmod9$ gives live side children $u$ and $4u+1$, which cannot both lie on the ray once $u>25$), first given in the Wave 122A record. The branching number $4/3$ under sparse escape stands.
- `E2`: Stage 1 cited Dossier #19 §§2, 3.1–3.2 as the origin of its conditioning and information-window method. It also re-derived that dossier's stationary information engine (Lemma 19.1) for the lower half of $\mathrm{br}=1+1/q$. It did not disclose Dossier #19's recommendation of external expert review for that lemma. The flag is now disclosed in the dependency map and at the point of use. It covers the lower half of $\mathrm{br}=1+1/q$, the derived thresholds $\lambda_c$ and $p_c$, and the sparse-escape equality. The upper bound (U), all finite certificates ($\beta_8>1.3312$), transience, finite resistance, zero speed and Part I are unaffected.

**Minor notes.**
- `M1`: a sentence in §152.1 answered an unstated "proposed bound of 5" on deeper labels. The positivity sentence after it was tautological. Both are reworded.
- `M2`: Dossier #21 (fusion convention) is partly conditional on its inputs (PT) and (D7). The Theorem M rows are imported from autopsy records. Both are orientation or audit vocabulary only; the resistance theorem of §152.3 is self-contained.
- `M3`: the replay requires the Stage-1 manuscript in the bundle's parent directory under its original file name. The manifest pins outputs, not sources. The driver's final `sha256sum -c` hashes the archived copies, while `tables.py` performs the fresh-versus-archived comparison. The absolute path in the reproducibility text is removed.
- `M4`: the uniform upper bound (U) re-derives the Rényi argument of Dossier #19 §4 (Dossier #15 Theorem 15.6 for $q=3$). Precedent attribution has been added. It does not use Lemma 19.1.
- `M5`: in the $a_{2^m}$ induction, "the others at least three" is loose. For $h\ge3$ the scalar valuation is at least $m+2$, which is what the congruence needs.
- `M6`: "512-step ray" means 512 transitions (245 edits); 511 transitions would give 244.
- `M7`: the column meanings of the Perron–Frobenius count table are now explicit. "All" includes words ending on nonunits, and "live" counts unit endpoints at depth $r-1$.
- `M8`: the fusion table at $N=2^h$ understates $\sup_NR_{\max}(G_N^+)$. Dyadic-band maxima reach about 4.25 for $N\le4096$ (floating-point evidence). The 1024 and 2048 intervals are valid but not tight. At $N=8$ the runner-up is an exact tie, $(1,6)$ and $(1,8)$ at $169/84$.
- `M9`: the largest odd label of $G_N$ is a directed sink, not an isolated vertex. For $N\le2048$ every simplified component is a tree, consistent with the `[H]` caveat on longer cycles.
- `M10`: referee coverage limits:
  - the large-$k$ periodicity values rest on the (proved) reduction lemma, validated by brute force for $k\le25$;
  - $\liminf v_2(a_n(T^k))/n=2/q$ and all asymptotic statements are certified by proof, with finite evidence only.
- `M11`: symbols are reused across sections: $H$ (inverse coding, entropy, hitting time, grounded inverse), $B$, $D$, $L$, $S$, $T$, and $q$ (multiplier, $2^k$, Diophantine denominator). Each use is local.
- `M12`: the gap-undoing sentence in the lower-bound alphabet was garbled. The vertex relation $v'=(2^gv-1)/q$ is now stated, and the displayed offset formula was checked at $M=1$.

No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **[H] `Collatz.Conjecture` remains open; neither direction is established here.**
