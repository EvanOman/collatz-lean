# Stage-2 Certified Permanent-Theory Dossier #24 — Harmonic Measure on the Cut Inverse Tree, and Hurwitz-Quaternion and Matrix Collatz Maps

> **Epistemic status:** **STAGE-2 CERTIFIED WITH ERRATA ABSORBED.** An independent hostile cross-model referee audited every statement line by line. The complete Stage-1 replay passed on a copied bundle under `ulimit -v 240000` and `timeout 12s` per job (about 86 s). It reproduced all 22 result digests and the table-against-text check byte for byte. Independently written referee code recomputed every finite claim with 0 residual mismatches (857 exact checks, §19). That covers all 492 census rows of Appendix A, the inverse-tree table of §6.1, the 9,871,561-start quaternion censuses with all 95 cycles of Appendix B, the matrix censuses, the Lyapunov enclosures, formula (16) on 189 cases, and the split-prime orders for `r ≤ 9`. All three external citations were checked against the primary texts. The referee found **0 fatal errors**. Errata E1–E4 (repairable) and M1–M9 (minor) are absorbed in place and listed in §18. Paper proofs at proof-sketch level; 0 lines of Lean.
>
> **External-review flag (inherited, E1).** Part I normalises by the basin density `p` and uses the uniform lower bound `w(v) ≥ c/v`, which includes `p > 0`. Positivity of the natural density of the basin of 1 is a **repository** result (Dossier #7 Theorem B, Dossier #8 Theorem 1). It supersedes the published `X^{0.84}` power lower bound of Krasikov–Lagarias (2003) and is **not** established in the published literature. Theorem 115.2 re-derives it with the same architecture. Every statement about `m = w/p`, harmonic measure, collision exponents or records is conditional on it, and on the merger input below. External expert review of Dossier #7 §4.2 and Dossier #12 Theorem 91.3 is recommended before citing Part I as established literature.
>
> **Markers:** [P] paper proof given here; [C] bounded exact computation; [R] attributed input; [H] open question or unproved inference. A tag governs its paragraph, display, proof or indicated table. A proof using identified inputs is tagged [P][R]. Stage-2 additions are marked "(Stage 2)".
>
> **Dependency map ([R]):**
> - **(Tao)** T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, Forum Math. Pi **10** (2022), e12; [arXiv:1909.03562](https://arxiv.org/pdf/1909.03562#page=11), Proposition 1.14 ("Fine scale mixing of n-Syracuse offsets"), (1.26)–(1.27), PDF p. 11. Used for (2), (3) and §4.
> - **(Merge)** A. Petojević and S. Tamura, *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*, [arXiv:2611.39424](https://arxiv.org/pdf/2611.39424#page=105) (2026 preprint, not kernel-checked here), Corollary 13.41, p. 105. For `T_r` with `d_r = |r|/3^{v_3(r)}`, Haar-almost every `N` and `N + c` merge with equal multiplication counts iff `d_r | c`. For `r = ±1`, `d_r = 1`. The transfer to integer natural density is Dossier #10 Theorem 10.2a.
> - **(Mat)** E. M. Matveev's lower bound for linear forms in logarithms, in the form of Theorem 4 (p. 3) of A. C. García Lomelí and S. Hernández Hernández, *Powers of two as sums of two Padovan numbers*, Integers **18** (2018), #A84 ([PDF](https://math.colgate.edu/~integers/s84/s84.pdf#page=3)). Used only in §10.
> - **(D7)** Dossier #7, Theorem B ([`haar-table-natural-density-mazur.md`](haar-table-natural-density-mazur.md), §4): positive lower density of the predecessor set of every 3-unit target. It is the source of `p > 0`; Theorem 115.2 sharpens it to the uniform form `c/v`.
> - **(D8)** Dossier #8, Theorem 1, Step C ([`weighted-protected-inverse-tree.md`](weighted-protected-inverse-tree.md)): the nonperiodic uniform seed, which is the architecture of the seed argument in §3.
> - **(D10)** Dossier #10, Theorem 10.2a ([`nilsequence-disjointness-and-haar-escape.md`](nilsequence-disjointness-and-haar-escape.md)): the integer form of (Merge).
> - **(D12)** Dossier #12, Theorem 91.3 ([`multiplicative-threshold-and-local-limits.md`](multiplicative-threshold-and-local-limits.md), §3): the signed boundary flux identity and the existence of natural densities. Formula (3) below **is** its formula (7), restated for odd-set indicators. The corollary to Theorem 92.4 (with D8) gives the Gate-0 statement of §14.
> - **(D15)** Dossier #15, Theorems 15.5 and 15.11 ([`late-landings-and-3adic-renyi-spectrum.md`](late-landings-and-3adic-renyi-spectrum.md)): integer spacing and the second-moment wall, behind the bound `‖ρ_i‖₂² ≪ (1+i)²`.
> - **(D19)** Dossier #19 ([`extremal-trees-sumsets-and-quadratic-countermodels.md`](extremal-trees-sumsets-and-quadratic-countermodels.md)): Theorem 19.A (1), where `U*(z) = max(1+z/3, z)` and `L* = U*` exactly for `0 < z ≤ 3/2`; §3.3 (homogeneous blocks from every unit root), applied here at the root 4 in accordance with the non-looping note after §3.3; §11 (meta-barrier F11-NF).
> - **(M)** Meta-barrier catalogue: Theorem M and `F0–F8` in [`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md); `F9` in [`../autopsies/wave82-thmh-cert-and-c46-w8-kill.md`](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md); `F10` in [`../autopsies/wave99a-theorem-m-inversion-and-f10.md`](../autopsies/wave99a-theorem-m-inversion-and-f10.md); `F11-NF` in (D19) §11; `F-REC`, `F-LOC` in Dossier #21 §12 ([`rotating-local-limit-and-fusion-graphs.md`](rotating-local-limit-and-fusion-graphs.md)).
> - **Background only:** [`../../docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md), [`../../docs/STATUS.md`](../../docs/STATUS.md), and the frozen statement `Collatz.Conjecture` in [`../../Collatz/Statement.lean`](../../Collatz/Statement.lean). The Stage-1 report is [`../autopsies/wave112b-c115-genealogy-and-c116-noncommutative.md`](../autopsies/wave112b-c115-genealogy-and-c116-noncommutative.md). Style precedents: Dossier #22 ([`higher-degree-number-fields-and-quantum-trees.md`](higher-degree-number-fields-and-quantum-trees.md)) and Dossier #23 ([`orbit-height-laws-and-dirichlet-boundary.md`](orbit-height-laws-and-dirichlet-boundary.md)).
> - Everything else is proved inline.
>
> **Scope boundary:**
> - Part I is a theory of the **successful** submeasure of a fixed periodic basin. Its mass `p` is the essential missing scalar, and nothing here shows `p = 1`. The same laws hold for `3n − 1`, for the exactly rescaled 5-basin of `3n + 5`, and for sparse edits carrying escaping orbits (§14). They therefore cannot by themselves decide convergence.
> - Part II concerns noncommutative analogues. It exhibits integral escape under negative mean drift (the invariant quaternion plane) and convergence under positive top exponent (the symmetric matrix control). Neither direction transfers to the integers.

**[H] `Collatz.Conjecture` remains OPEN.** The frozen statement asks whether every positive natural number reaches 1 under halving and the uncompressed odd rule. [P] In the positive problem, the shortcut used here simply includes the forced division by two after each odd step, so a visit to 1 is preserved. No exclusion of exceptional positive integers is claimed.

## 0. Abstract and main theorems

* **[P][R] Theorems 115.1–115.3.** In the metric with prefix diameter $2^{-k}$, the natural-density flow on the cut positive inverse tree satisfies exact flow equations (1). These refute the doubling equivalence $2n\in P(2v)\iff n\in P(v)$ at $v=8$, $n=5$. Every unit cone has mass $w(v)\ge c/v$ [R: D7, D8, D12]. The normalised harmonic measure is exact dimensional. Almost surely its odd frequency is $1/2$ and its information rate is $d=1-\tfrac12\log_2 3=\tfrac12\log_2(4/3)$, and $H_k/k\to d$ (Stage 2, M2). The boundary has Hausdorff dimension $2d=\log_2(4/3)$ [R: D19], an exact dimension ratio of $1/2$. A summable signed error on the odd tree and a first-violation argument transfer information to the **last** steps of a successful orbit.
* **[P][R] Theorems 115.4–115.6.** Write $u(v)$ for the least 3-unit in an entire cone. Uniformly $c/u(v)\le m(v)\le C\,u(v)^{-\eta}$ for an absolute $\eta>0$. Exponential collision decay is equivalent to a logarithmic worst-case hitting-time bound on the successful set. All polynomial moments of the limiting common-ancestor depth are finite exactly when successful hitting-time records are subpolynomial. For every $q>1$, the exact lower exponential decay exponent equals a pressure of **finite integer spheres**, with no basin densities in it. At $q=2$ it is at most $2(1-p_c\log_2 3)=0.0692\ldots<0.07<d$, which rules out the Shannon-rate guess. [H] Positivity of this exponent, equality to the displayed ceiling, existence of an ordinary rate limit and an evaluated general multifractal spectrum remain open.
* **[P][C] Theorems 116.1–116.4.** Left and two-sided Hurwitz-quaternion maps both have a full four-symbol $P$-adic coding. Only the left map has order-dependent linear return data ($N(1-W)=25/16$ versus $33/16$). An invariant affine plane gives exponential escape in the compact-direction, negative-drift left model with two expanding digits; the witness is $(-5,5,-3,-5)/2$ of norm 21. Also $\mathcal H/3^r\mathcal H\cong M_2(\mathbb Z/3^r\mathbb Z)$, and $\pi$ has order $8\cdot3^{r-1}$ on primitive rows. The plane's transverse coordinate gives effective finiteness at a fixed binary circuit count [P][R: Mat]. Exact censuses cover 9,871,561 starts per model, including 354,481 in the coordinate box. [H] Large-cutoff exits in the three-expanding-digit models remain unclassified.
* **[P][C] Theorem 116.5.** A pair of noncommuting determinant-three matrices admits an explicit projective contraction formula for the top exponent. Two and three active classes give opposite signs, despite negative mean log determinant in both. An affine invariant row gives genuine integer escape in the positive case. [C] A symmetric single-matrix control with positive exponent sends every nonzero tested point to one cycle.

**Tag inheritance (Stage 2, E1).** In Part I every [R] refers to (Tao), (Merge) via (D10), (D12) Theorem 91.3, (D7)/(D8) for positivity, and (D19) for inverse counts, as itemised in the dependency map. Every statement normalised by $p$ is conditional on (D7).


## Part I. Natural-density genealogy

## 1. The cut, the flow and a false doubling argument

[P] Let $T(2x)=x$ and $T(x)=(3x+1)/2$ on odd inputs. Put $\tau(n)=\inf\{j\ge0:T^j n=1\}$ and $B=\{\tau<\infty\}$. Delete the forward edge $1\to2$. Write $A_k=\{\tau=k\}$, **not** the full preimage with repetitions. For example $T^{-2}(1)=\{1,4\}$ while $A_2=\{4\}$. For $v\in B$, $P(v)$ consists of the starts visiting $v$ up to and including their first hit of 1. The root includes itself. Let $w(v)$ be its natural density and $p=w(1)$. Existence and positivity on units follow below.

**[P][R] Theorem 115.1.** With $m(v)=w(v)/p$ the following are exact.
$$
 w(1)=w(2)=w(4)=w(8)=p,\qquad
 w(v)=w(2v)+{\bf1}_{v>2,\ v\equiv2\ (3)}w((2v-1)/3),
 \qquad \sum_{A_k}w(v)=p.                                      \tag{1}
$$
[P] Omit the indicated term when the condition fails. Apart from $v$ itself the cone is a disjoint union of its child cones. This proves (1) by induction, with no odd child at 2 after cutting. If $3\mid v$, no odd step can end anywhere on the ray $2^jv$. The ray has density zero. Conversely every unit in the tree has positive mass. Thus $m$ defines a boundary probability by consistent cylinder masses, equivalently by repeatedly partitioning a unit interval in the indicated proportions. This is harmonic in the flow sense. No simple-random-walk hitting law is intended.

[P] For any fixed $v$ doubling a start leaves the event $P(v)$ unchanged except possibly for the new initial visit $2n=v$. Thus **half of each cone's own density** is even. In particular the even part of $P(2v)$ has density $w(2v)/2$. The proposed equivalence $2n\in P(2v)\iff n\in P(v)$ fails already for $v=8,n=5$. The latter visits 8 through the odd child, while 10 misses 16. In fact $w(16)=p-w(5)<p$. There is no universal factor of two.

[P] For independent starts sampled with replacement in $B\cap[1,X]$, the probability of a common ancestor at depth $k$ is the sum of squared cone counts divided by the square of the basin count. Starts of depth below $k$ do not contribute. Taking $X\to\infty$ at fixed $k$ gives $C_k=M_k(2)$ where
$$
 M_k(q)=\sum_{A_k}m(v)^q,\quad \mu_k=\max_{A_k}m(v),\quad
 H_k=-\sum_{A_k}m(v)\log_2 m(v).
$$
[P] Zero terms contribute zero. For the deepest common ancestor $D$, $\Pr(D=k)=C_k-C_{k+1}$. For every integer $q\ge2$ the same survival interpretation holds for $q$ independent rays. If $b_v$ is the fraction sent to the first child, with $b_v=1$ for a single positive child, the exact recursion subtracts
$$
 M_k(q)-M_{k+1}(q)=\sum_{v\in A_k:m(v)>0}m(v)^q[1-b_v^q-(1-b_v)^q].
$$
[P] The entropy increment is $\sum m(v)H_2(b_v)$ with $H_2(f)=-f\log_2 f-(1-f)\log_2(1-f)$ binary entropy and the usual zero convention. The branch probabilities in these formulas are determined by the following absolutely convergent expression.

## 2. A signed series for every weight

[P][R: Tao] Write $U(x)=\operatorname{oddpart}(3x+1)$ on odd $x$. **Indexing convention (Stage 2, E3).** Gaps are listed backward from the endpoint: $g_1$ is the valuation of the step that enters the endpoint, $g_2$ that of the step before, and so on. With this order, $U^nx=R$ along an inverse word is equivalent to $R=W_nx+B_n$ below. Read forward the identity fails; for $3\to5\to1$ the forward order $(1,4)$ gives $23/16$, while the backward order $(4,1)$ gives $1$. Since the gaps are iid, no law below changes. For independent gaps with $\Pr(g=a)=2^{-a}$, let $S_i=\sum_{j\le i}g_j$, $B_i=\sum_{j\le i}3^{j-1}2^{-S_j}$ and $W_i=3^i2^{-S_i}$. Define
$$
 \rho_i(z)=3^i\Pr(B_i\equiv z\bmod 3^i),\quad \rho_0=1,
 \quad a(x)=\rho_{\lfloor\log_3 x\rfloor}(x)/x,\quad
 e(y)=a(y)-\sum_{Ux=y}a(x).
$$
[P] Residues invert powers of two. Norms of residue functions use normalized counting measure. The recursion
$$
 \rho_{i+1}(z)=\sum_{g:\ 2^gz\equiv1\ (3)}3\,2^{-g}\rho_i((2^gz-1)/3)
$$
gives $\rho_i\le2^i$, so $a(x)\le x^{-\kappa}$ with $\kappa=1-\log_3 2>0$. All parent sums converge. [R] Proposition 1.14 of (Tao), stated there for $1\le m\le n$ and applied to the law modulo $3^j$ projected to $3^i$ (Stage 2, M3), gives $\|\rho_j-\rho_i\|_1\ll_A i^{-A}$ for $j\ge i\ge1$ by projecting the common initial gaps.

[P] We will also use $\|\rho_i\|_2^2\ll(1+i)^2$. Group words by $S_i=s$ and residue. Within a group the nonnegative reals $z=2^s B_i/3^i$ have spacing at least one. Indeed equal rationals would give the same odd inverse source from a sufficiently large odd root of that residue, and forward valuations recover the gaps. A group of size $l$ satisfies $l^2\le2\sum(1+z)$. Cauchy over $s\le 10i$ therefore bounds the squared norm from those sums by $20i$ times $\mathbb E_*(1+z)$, where the factors $3^i4^{-s}$ give iid gap probabilities $3/4^g$. Reversing the gaps gives $\mathbb E_* z=i/3$ since $\mathbb E_* 2^g/3=1$. The remaining law has density at most $3^i\Pr(S_i>10i)\le[9/(3/2)^{10}]^i$ by the geometric generating function.

[P][R] In particular
$$
 \sum_{y\ge Y,\ y\ \mathrm{odd}}|e(y)|\ll_A(1+\log Y)^{-A}.        \tag{2}
$$
[P] In shell $3^j\le y<3^{j+1}$ replace $1/x$ at a parent $x=(2^g y-1)/3$ by $3\,2^{-g}/y$. The total over the tail is $O(\sum_{x\gg Y}a(x)/x)=O(Y^{-\kappa})$. Compare the remaining density to $\rho_{j-1}$ by telescoping. For a digit difference $\rho_l-\rho_{l-1}$ we need $l\ge j$ and $3^l\le x$. For fixed $g$, the possible $x$ form a portion of a progression of step $2^{g+1}$, length $O(3^j)$. Hence the charge is at most
$C(2^{-g}+3^{l-j}2^{-g})\|\rho_l-\rho_{l-1}\|_1$, with $2^g\gg3^{l-j}$. Summing in $g$, then $j\le l$, costs $O(l+1)$ per digit. The recursion and Tao's estimate prove (2).

**[P][R: D12, Tao, Merge] Flux identity.** (Stage 2, E1: this is Dossier #12 Theorem 91.3, formula (7), restated for odd-set indicators. The argument is retained to make the deductions below self-contained.) For an odd-set indicator $F$ with density-zero defects and $\sum_{F(x)\ne F(Ux)}a(x)<\infty$, extended by halving, let $p(F)$ denote its density. Then, with $\alpha=\ln(4/3)/2$,
$$
 \boxed{\alpha p(F)=\sum_{x\ \mathrm{odd}} a(x)(F(x)-F(Ux))-\sum_{y\ \mathrm{odd}} e(y)F(y).}       \tag{3}
$$
[P] Here is a proof for defects of density zero, sufficient for every use below. In fact we use (3) only for finite defects or a geometric list. Fixed translations preserve $F$ outside $o(X)$ discrepancies on $[1,X]$. By the balanced merger input, first allow a fixed number of shortcuts before merger, then send that number to infinity. Each premature encounter with a defect costs $o(X)$ by bounded multiplicity and bounded image scale at fixed time. For a fixed time the two finite parity words depend only on residues modulo a power of 2. Equal odd counts cancel the linear coefficient of the lift when comparing endpoints, so the Haar test transfers to integer density. Thus on any fixed progression the count has the proportional share up to $o(X)$. As $F(2n)=F(n)$, $F(3n)\sim F(3n+2)\sim F(2n+1)\sim F(n)$, with $\sim$ denoting zero mean absolute difference. Consequently $p_X=X^{-1}\sum_{n\le X}F(n)$ changes by $o(1)$ under factors 2 and 3 and their inverses. Their powers generate a dense multiplicative subgroup by irrationality of $\log_2 3$, and boundedness gives the same statement uniformly on compact factor intervals by finite approximation.

[P] Truncate the two sums in (3) at $X$. Their difference is the signed crossing flux into $[1,X]$ weighted by $F(Ux)$, replaceable by $F(x)$ at cost $o(1)$ by absolute summability. For fixed valuation $g$ the oriented interval is $(X,(2^g X-1)/3]$, in one odd class modulo $2^{g+1}$. On each of the boundedly many ternary shells replace the density by $\rho_m$ at cost $O_g(m^{-A})$ using the shell length and mixing. For fixed $m$, progression uniformity and partial summation give $2^{-g-1}p_X\ln(2^g/3)+o(1)$, since the ternary factor has mean one. To justify the tail in $g$, on each shell $j$ split the density at $\lfloor j/2\rfloor$. The upper digits cost $O_A(j^{-A})$ even on the union of all tail classes. For the low digits the progression count gives $O(2^{-g}+3^{-j/2})$ per shell by the Chinese remainder theorem. Only $g\le C(j+1)$ and $j\ge\log_3 X-O(1)$ arise, with $O(g+1)$ shells per $g$. The total tail therefore vanishes as the gap cutoff grows after $X$. Summation gives $\alpha p_X+o(1)$, forcing convergence. This proves (3) in the stated uses.

[P] For the basin use $F=1_B$, with no defects. For an odd nonroot $v$ take the odd cone $Q(v)=P(v)\cap(2\mathbb N+1)$, with sole defect $v$. Thus
$$
 \alpha p=-\sum_{y\in Q(1)} e(y),\qquad
 \alpha w(v)=a(v)-\sum_{y\in Q(v)} e(y).                         \tag{4}
$$
[P] For an even $v$ the odd indicator of the cone, extended by halving, differs from the actual indicator only on a dyadic tower. Its defects are among $(2^g v-1)/3$, $g\ge1$, and possibly 1. Formula (3) applies unchanged. For example $w(5)$ is given by (4), $w(16)=p-w(5)$, and both 11 and 35 use (4). These are exact values as convergent series, with actual orbit membership in the summation sets. [H] They give no effective numerical determination of $p$ or of the two limiting percentages.

## 3. A uniform lower bound and harmonic typicality

**[P][R: D7, D8, D12] Theorem 115.2.** Every unit $v$ in the cut tree has $w(v)\ge c/v$ for an absolute $c>0$.

(Stage 2, E1.) Positivity of the basin and of each unit cone is the content of Dossier #7 Theorem B, and the seed below follows Dossier #8 Theorem 1, Step C. The result inherits their external-review flag. What is new here is the uniform form $c/v$, which the record theorems of §5 require.

[P] We include a seed argument because mere positivity at each fixed root would be insufficient for the record results. At an odd nonperiodic seed $R$ consider all its integral inverse gap words of length $n$. Their endpoints $x$ are distinct, and $R=W_nx+B_n$. Summing (4) over the disjoint cones at this odd depth gives
$$
 \alpha w(R)=\lim_n\sum_{U^n x=R} a(x).                         \tag{5}
$$
[P] Indeed the omitted finite odd generations can be countably infinite sets of integers, but have density zero. For any fixed number of gaps each gap on a path starting below $X$ is $O_R(1+\log X)$, giving polylogarithmically many possible odd starts, also after adjoining initial halvings. The sum of the errors on the tail tends to zero by (2), since each integer has a unique depth. For countably many cones, equality of their total **densities** requires care. It follows algebraically by summing (4) for the children and using $e(R)=a(R)-\sum_{Ux=R}a(x)$, then iterating. All rearranged error sums are absolutely convergent.

[P] Require $|S_i-2i|\le i^{2/3}$ for every $n_0\le i\le n$. For large fixed $n_0$ this costs less than $1/4$ in iid probability, by the geometric generating function $e^t/(2-e^t)$ and exponential Markov with $t$ of order $i^{-1/3}$ of either sign. The translations $B_i$ are bounded by a fixed $C$ on these prefixes, by summing $3^{i-1}2^{-2i+i^{2/3}}$ after the initial segment. For $R>2C$ every integral reconstruction is positive. Put $m_n=\lfloor n/20\rfloor$ and
$$
 Z_n(R)=\sum_{\rm good,\ integral} W_n\rho_{m_n}(x).
$$
[P] Integrality means $R\equiv B_n\bmod3^n$. Averaging over $R\bmod3^{n+m_n}$ gives at least $3/4$, since each admissible cell has conditional endpoint residue uniform and $W_n3^{-n}=2^{-S_n}$. This also defines $Z_n$ periodically, using large odd lifts.

[P] Here are the details of uniform persistence. Group good prefixes of length $j$ by their total. At fixed total the distinct endpoints lie in an interval of length $C/W_j$. Thus for a nonnegative residue test $G$ of precision $l$ the weighted sum in that group is at most $(C+3^l W_j)\langle G\rangle$, by counting representatives. There are $O(1+j)$ totals and $3^l W_j\le1$ eventually for $l\le j/5$. Unrestricted extension by one gap replaces $\rho_{m_n}$ by $\rho_{1+m_{n+1}}$ by recursion, at cost $O_A(n^{-A})$ by this bound and mixing. To bound rejections, cut at $j=\lfloor0.9n\rfloor$. The next $n+1-j$ gaps must deviate from their mean by at least $(n+1)^{2/3}-j^{2/3}\gg n^{2/3}$. Their weighted transfer of $\rho_{m_{n+1}}$ under this restriction has mean at most $O(\exp(-c_1 n^{1/3}))$ by the same residue averaging. Its precision $n+1-j+m_{n+1}$ is below $j/5$ eventually. Dropping intervening restrictions only enlarges it. Hence the increments are uniformly absolutely summable. Choose a fixed $N$ with subsequent total error below $1/4$ and a residue $c_0\bmod3^{N+m_N}$ with $Z_N\ge3/4$. All its large odd lifts have $Z_n\ge1/2$ for $n\ge N$.

[P] For each **fixed** such $R$ we may replace $\rho_{m_n}(x)$ in $Z_n$ by $\rho_{\lfloor\log_3 x\rfloor}(x)$ with $o(1)$ error. At fixed total, $R/(2W_n)\le x\le R/W_n$, so there are at most two final precisions, both eventually larger than $m_n$, with $3^l W_n\le R$. The group bound and mixing now suffice, with constants allowed to depend on $R$. Since $1/x\ge W_n/R$, (5) gives $\alpha w(R)\ge1/(2R)$ whenever $R$ is a nonperiodic lift in the tree.

[P] For any unit $v$ choose $R=(2^g v-1)/3$ in this class. Modulo $3^{N+m_N+1}$ the condition is $2^gv\equiv 1+3c_0$. The order of 2 is $2\cdot3^{N+m_N}$ by cubing $4=1+3$ successively. A fixed bounded interval of sufficiently large exponents works for every $v$, with $2C<R\ll v$. This odd input reaches $v$ by the indicated step and halvings with no earlier hit of 1. It is nonperiodic since the only cycle in $B$ is the root cycle. This proves the lower bound, including $p>0$.

**[P][R] Theorem 115.3 (exact dimension).** Let $V_k$ denote the vertex of a random boundary ray at depth $k$, and $s_k$ the number of odd sources on its segment back to 1. Then almost surely
$$
 \frac{s_k}k\longrightarrow\tfrac12,\qquad
 \frac{\log_2 V_k}k\longrightarrow d,\qquad
 \frac{-\log_2 m(V_k)}k\longrightarrow d .
                                                               \tag{6}
$$
[P] No ray hits a nonunit with positive probability. A ray eventually using only doublings is one of countably many. To exclude even a single atom of that kind, the odd-node argument below can be supplemented by the uniform cone estimate in §5, which is independent of (6). Alternatively (3) bounds the mass of the tower cone by the sum of its geometric defect weights and its absolute error on the cone. Both go to zero by (2) and escape of the cone from each finite set as its depth grows. Thus almost every ray has infinitely many odd vertices.

[P] If an odd exceptional set $E$ has $\sum_E a(x)<\infty$, almost every ray visits it only finitely often. Take the antichain of first visits at shortcut depth at least $L$. Its total probability is at most
$$
 (\alpha p)^{-1}\left(\sum_{x\in E\cap B,\ \tau(x)\ge L} a(x)
       +\sum_{y\in B,\ y\ {\rm odd},\ \tau(y)\ge L}|e(y)|\right),
$$
which tends to zero. The same first-violation argument with $\alpha p\,m(x)>2a(x)$ bounds its mass by twice the second sum divided by $\alpha p$. Thus eventually $\alpha p\,m(x)\le2a(x)$ along the odd subsequence. On each ternary shell the squared-density bound and at most two representatives per cell make $\rho_{\lfloor\log_3 x\rfloor}(x)>x^\epsilon$ summably exceptional in $a$-weight for every $\epsilon>0$. So is every set with $O(Y^{1-c})$ points in $[Y,2Y)$, $c>0$, by Cauchy. This proves $-\log_2 m(x)=\log_2 x+o(\log x)$ along the odd subsequence by Theorem 115.2.

[P] Here is the missing time reversal argument. For large odd $x$ set $b=\lfloor(\log_2 x)/10\rfloor$. In its first $b$ odd returns the total shortcut time $s$ satisfies $|s-2b|\le\epsilon b$ outside a power-sparse set, for each fixed $0<\epsilon<1/2$. Indeed the first $3b+1$ shortcut parity tests are a permutation code modulo $2^{3b+1}$ by successive lifting with odd linear numerators. Given initial odd parity the successive gaps are geometric up to this horizon. Exponential tails and one incomplete period prove the assertion, grouping $b$ on dyadic shells. Also the first gap exceeds $\epsilon\log_2 x$ only on a power-sparse set by a single congruence. Both assertions therefore hold eventually along the ray for a countable sequence $\epsilon\downarrow0$.

[P] Tile a terminal segment starting from a deep odd vertex **toward the root** by these blocks until reaching a fixed small initial part of the ray. Each good block fits, since $\tau(x)\ge\log_2 x$ and $s\le3b$. Ignoring the final bounded prefix, the total odd frequency is squeezed between $1/(2+\epsilon)$ and $1/(2-\epsilon)$. Along any successful path,
$$
 \log_2 v=k-\lambda s_k-\sum_{y\ {\rm odd\ source}}\log_2(1+1/(3y)),
 \qquad \lambda=\log_2 3.                                    \tag{7}
$$
[P] The sum is $O(\log(k+1))$ since there are at most $k$ distinct positive inputs. The small first-gap property at the deeper odd vertex and $\log_2 x\le\tau(x)$ imply adjacent odd depths have ratio tending to one. Monotonicity sandwiches both information and odd counts at all intermediate dates, giving (6). By Theorem 115.2 the information is bounded by $k+O(1)$ on positive cylinders, hence $H_k/k\to d$ by bounded convergence.

[P] For clarity about dimension, the sets with $2^{-(d+\epsilon)k}\le m(V_k)\le2^{-(d-\epsilon)k}$ at every $k\ge L$ exhaust a full-measure set as $L$ increases. At level $k$ at most $2^{(d+\epsilon)k}$ cylinders meet such a set. Conversely its positive-mass portions require total $(d-\epsilon)$-cost bounded below in every sufficiently fine cylinder cover. Any set of positive diameter is contained in a prefix ball of that diameter. This proves the measure dimension claim by letting $\epsilon\downarrow0$.

[R] Dossier #19 Theorem 19.A (1) gives, for unit-only depth-$k$ word sums $W_k(z)$ weighted by $z^{s_k}$, uniform exponential base $1+z/3$ for $0<z\le3/2$. Dossier #19 §3.3 gives, from **every** unit, for $0<f<p_c$, homogeneous blocks with frequency arbitrarily close to $f$ and rate arbitrarily close from below to $h(f)=H_2(f)-\lambda f$, where $p_c$ is the positive zero of $h$. These blocks can be repeated and padded by doublings. The estimate (2) there is an upper bound for Haar-almost every ternary root. It is not a pointwise upper bound at 1.

[P][R: D19] For the cut tree one may start at 4, whose entire inverse tree avoids the deleted edge. This meets the non-looping requirement recorded in Dossier #19 after §3.3. The upper bound follows by comparison with the full tree. Nonunits are obtained by a last odd exit and then forced doublings, contributing at most $z\sum_{j<k}W_j(z)$ in weighted counts. The uniform base thus applies near 1 to all cut counts. Exponential Markov with $z$ on either side of 1, differentiating $\log(1+z/3)$ in $\log z$, gives concentration at $1/4$ under uniform counting. The level covers give boundary dimension at most $\log_2(4/3)$. For fixed block length $l$, every unit has at least $\lfloor 2^{(2d-\epsilon)l}\rfloor$ unit descendants for all sufficiently large $l$. Give that many equal shares recursively below 4. The same cover lower bound gives dimension at least $2d-\epsilon-o_l(1)$. Thus the dimension ratio is exactly $1/2$.

[P][R] There is also a sharp **root-specific** count exponent at frequency $1/2$ in shrinking neighborhoods in the iterated-limit sense. Equation (7) bounds the number with $|s_k/k-1/2|\le\epsilon$ by $2^{(d+\lambda\epsilon)k}$. By (6) a subset of mass tending to one there has individual masses at most $2^{-(d-\epsilon)k}$, giving the reverse limiting exponent as $\epsilon\downarrow0$. This does not assert an exact central coefficient at every even $k$.

## 4. A uniform way to stop the density calculation

[P][R] Let $v$ be a unit vertex of depth at least 3. For an odd cone indicator $F_v$, write $L=3^J$. Truncating (3) at $L$ costs $O_A(J^{-A})$ **uniformly in the vertex**. Indeed the error tail is (2) and the defect beyond $L$ costs $O(L^{-\kappa})$ since a single point or a list $(2^g v-1)/3$ grows geometrically. The signed truncated sum is the crossing flux with the endpoint label $F_v(Ux)$. Omit negative terms. For incoming $x>L$, $F_v(Ux)=1$ implies $x\in P(v)$, as $x>1$ and the odd return cannot skip a prior 1. Consequently
$$
 \alpha w(v)\le
 \sum_{J\le j<2J}\ \sum_{\substack{3^j\le x<3^{j+1}\\x\ {\rm odd},\ x\in P(v)}}a(x)
 + O_A(J^{-A}).                                                 \tag{8}
$$
[P] To see the discarded tail, in shell $j\ge2J$ a crossing requires $2^g\ge3^{j-J}$ and thus a single congruence of this precision up to rounding. There are $O(3^J)$ possibilities per shell. Cauchy and the second moment give total $O(\sum_{j\ge 2J}(j+1)3^{(J-j)/2})$. Two useful consequences inside shell $j$ with $Y=3^j$ are
$$
 \sum_{x\in E}a(x)\ll (j+1)\sqrt{\# E/Y},\qquad
 \sum_{x\in I}a(x)\ll |I|/Y+3^{-j/2}+O_A(j^{-A}),               \tag{9}
$$
[P] for an arbitrary set $E$ of odd inputs and an interval $I$ in the shell, respectively. For the second inequality replace the density by $\rho_{\lfloor j/2\rfloor}$ and count complete residue periods plus one. In a union of intervals the mixing error need only be paid once. This approach uses no uniform global estimate on the onset of any natural density.

## 5. Records, extreme mass and the collision exponent

**[P][R] Theorem 115.4 (uniform cone bound).** Define
$$
 u(v)=\min\{y\in P(v):3\nmid y\},\quad U_k=\min_{v\in A_k,\ 3\nmid v}u(v).
$$
[P][R] (Stage 2, M1: for $3\mid v$ put $u(v)=+\infty$ and $1/u(v)=0$; then $m(v)=0$ and (10) is trivial.) For absolute constants $c,C,\eta>0$,
$$
                   c/u(v)\le m(v)\le C u(v)^{-\eta}.             \tag{10}
$$

[P] The lower bound is inclusion and Theorem 115.2. Put $u=u(v)$ large. Every input in the cone is at least $u/2$. An initial nonunit becomes a unit at its first odd step, whose output is at most twice that initial input and still in the cone. We bound the number of cone members in a shell of (8).

[P] At a starting point $z$ allow $\ell(z)=\lfloor(\log_2 z)/2\rfloor$ tests to reach $\le z/2$. Call $z$ bad if that descent fails. In $[Y,2Y)$ there are $O(Y^{1-\gamma})$ bad integers for some $\gamma>0$. Indeed the additive contribution after $\ell$ shortcuts is at most $(3/2)^\ell$ and the linear part is $3^s z/2^\ell$. A failure forces $s>0.60\ell$ for large $z$. The exact parity permutation, the bound $\binom{\ell}{s}\le2^{\ell H_2(s/\ell)}$ from the binomial theorem and at most one incomplete period suffice. Take $\gamma$ smaller than both $1/4$ and $(1-H_2(0.60))/2$.

[P] From a shell input in the cone, stop if at $v$, stop before a bad block, and otherwise run to the first descent or to $v$, whichever occurs first. Restart after a descent. There are $O(J^2)$ steps altogether, as the block starts at least halve. For a bad stopping point $y$ all prior sources are $\ge y$ since they precede completed first descents. For a stop at $v$ they are $\ge u/2$. For fixed total length and odd count, (7) with terminal point $y$ in place of 1 confines the starting logarithm to an interval of length $O(J^2/y)$ in the first case and $O(J^2/u)$ in the second. There are $O(J^4)$ clock pairs. In a shell of size $Y$ each interval of log length $D$ contains $O(YD+1)$ integers.

[P] Bad stopping points are in $[u/2,3Y]$. Their reciprocal sum is $O(u^{-\gamma})$ by dyadic summation and their number is $O(Y^{1-\gamma})$. In a nonempty shell $Y\gg u$. Thus the fraction of cone members is $O(J^6 u^{-\gamma})$. Apply the first estimate in (9) and sum (8) to get $O(J^5 u^{-\gamma/2}+O_A(J^{-A}))$. Taking $J=\lceil u^{\gamma/20}\rceil$ proves (10), for instance with $\eta=\gamma/4$. All bounded exceptions can be absorbed into $C$.

**[P][R] Corollary 115.5.** Let $R(X)=\max_{n\le X,\ n\in B}\tau(n)$. Then $U_k$ is the least unit with depth at least $k$, so $U_k\to\infty$. For $q>1$,
$$
 \mu_k^q\le M_k(q)\le\mu_k^{q-1},\qquad c/U_k\le\mu_k\le C U_k^{-\eta}.
$$
[P] In particular $D<\infty$ almost surely and $C_k\to0$. For $0<a\le1$ the following are equivalent, with constants allowed to change.
1. [P] $C_k=O(\exp(-c k^a))$ for some $c>0$.
2. [P] The same bound holds for $\mu_k$, or for any one fixed $M_k(q)$ with $q>1$.
3. [P] $R(X)=O((1+\log X)^{1/a})$.

[P] Indeed each is equivalent to $\log U_k\gg k^a$. Passing from unit records to all records adds at most $1+\log_2 X$ steps and changes the size cutoff to at most $2X$. Similarly
$$
 \boxed{\mathbb E D^r<\infty\ \text{for every }r>0
               \quad\Longleftrightarrow\quad R(X)=X^{o(1)}.}    \tag{11}
$$
[P] The moment condition is equivalent to $C_k=O_A(k^{-A})$ for every $A$ by Markov and tail summation. By (10) this says $U_k$ outgrows every fixed power of $k$. Constants in exponential bounds are necessary at small $k$ because the first three levels have mass one on a single vertex.

**[P][R] Theorem 115.6 (exact lower decay exponents).** Put
$$
 b=\liminf_k k^{-1}\log_2\min_{A_k,\ 3\nmid v}v,\quad
 Z_k(q)=\sum_{v\in A_k,\ 3\nmid v}v^{-q}.
$$
[P][R] Then
$$
 \liminf_k -k^{-1}\log_2\mu_k=b,\qquad
 \boxed{\liminf_k -k^{-1}\log_2 M_k(q)
       =\liminf_k -k^{-1}\log_2 Z_k(q)}\qquad(q>1).              \tag{12}
$$
[P] Equivalently, for $q=2$ the radius of convergence of $\sum_k C_k z^k$ is that of $\sum_{n\in B,3\nmid n}z^{\tau(n)}/n^2$. This is an arithmetic characterization of the sharp exponential upper-bound threshold. It does not evaluate the radius.

[P] If $b=0$, Theorem 115.2 and a subsequence of minima prove both assertions, since $Z_k(q)$ is bounded for $q>1$. Suppose $b>0$. Fix $0<b'<b$. Each unit at depth $j$ is $\gg 2^{b'j}$, and the same holds for nonunits: after $a$ initial halvings and one odd step, the original height is at least $2^{a-1}$ times the unit output. A path consisting solely of halvings is immediate. Thus $R(X)=O(1+\log X)$.

[P] On any segment ending at $v$ of depth $k$ the sum of reciprocal sources is $O((k+1)/u(v))$. Up to depth $\lceil2k/b'\rceil$ use $u(v)/2$ as a lower bound. For larger depths sum the geometric bound and use $u(v)\le v\le2^k$. Thus for each of $O(J^2)$ clock pairs in a shell of (8) the successful starts lie in a log interval of width $O((k+1)/u(v))$. Apply the **interval** estimate of (9), sum and take $J=\lceil2^{\epsilon k}\rceil$. With $A>2/\epsilon+3$ the errors are negligible versus $1/u(v)$. As $\epsilon$ is arbitrary,
$$
          c/u(v)\le m(v)\le 2^{o(k)}/u(v)
                  \quad\text{uniformly at depth }k.             \tag{13}
$$
[P] This proves the first assertion since $\liminf k^{-1}\log_2 U_k=b$. The minima of distinct cones are distinct. Therefore
$$
 Z_k(q)\le\sum_{A_k,\ 3\nmid v}u(v)^{-q}\le\sum_{j\ge k} Z_j(q).
$$
[P] For $q>1$, $Z_j(q)\ll2^{-(q-1)b'j}$ since $\sum v^{-1}\ll1$ on unit levels by Theorem 115.2. A positive sequence with positive lower decay exponent and its tail sum have the same lower exponent, by summing any strictly weaker exponential bound. This proves (12). For $0<q<1$, (13) still gives an exact logarithmic comparison with the cone-minimum sum when $b>0$.

### 5.1 What is known about the spectrum without an extra hypothesis?

[P][R] Write $\theta_k(q)=-k^{-1}\log_2 M_k(q)$. By the uniform blocks of §3 and $v\le 2^k3^{-s}$,
$$
 \limsup\theta_k(q)\le
 F(q):=\min_{0\le f\le p_c}\{q(1-\lambda f)-h(f)\}
 =\begin{cases}
 q-\log_2(1+3^{q-1})& q\le 1+\log_3(p_c/(1-p_c)),\\
 q(1-\lambda p_c)&\text{otherwise}.
 \end{cases}                                                   \tag{14}
$$
[P] To verify the minimum, the unconstrained optimum has $f/(1-f)=3^{q-1}$. The switching point is $1+\log_3(p_c/(1-p_c))=1.40368\ldots$ (Stage 2, M9). Start below 4, repeat a block, pad a bounded remainder and take limits before shrinking the tolerance. For $0<q<1$ concavity also gives $\liminf\theta_k(q)\ge-(1-q)2d$. For $q=1$ the spectrum is identically zero. For $q>1$ the lower exponent is nonnegative and lies between $(q-1)b$ and $qb$ by (12). The exponent for the maximum has limsup at most $1-\lambda p_c$ by the same blocks.

[P][C] At $q=2$, $p_c<3/4$ and $2(1-\lambda p_c)<0.07<d$. The rational comparisons are certified below. Thus even a putative ordinary collision exponent cannot be the Shannon exponent. The critical fair ternary second moment is relevant in (9), where it controls atypical sets. It concerns residues of a random offset. Squaring cone masses at a single positive root is a different operation. Nor does an entropy limit determine the mass of either of two specified cylinders at depth 10.

[H] One sufficient additional hypothesis for equality in (14) for **all $q>1$** is that all limiting unit frequencies at root 1 are $\le p_c$ and counts along every sequence of populated single frequencies converging to $f$ have upper log-rate $\le h(f)$. [P] This would imply $b\ge1-\lambda p_c>0$ by (7). Group $Z_k$ by the at most $k+1$ frequencies, take a converging subsequence of maximizing frequencies and apply (7) and (12). This proves the reverse inequality under that hypothesis. [H] Neither this fixed-root input nor unconditional polynomial versus exponential collision decay is settled by the argument.

## 6. Exact finite genealogy

[C] Each of five exhaustive runs uses the starts $1$ through $10^7$. The tag is the odd offset followed after the dot by the escape seed, or 0 for no edit. For seed $s=109$ or $1009$, put $z_0=s$, $z_{j+1}=(3z_j+e_j)/2$, where $e_j=7$ if $z_j\equiv1\bmod4$ and 1 otherwise. Replace the offset by $e_j$ there only. [P] These points stay odd and grow by a factor greater than $3/2$, so membership proves escape and edits cost $O(\log X)$. [C] Every other tested start reached a detected cycle. We cut at the **least** cycle member in each basin. The columns give tag, root, primitive shortcut period, basin size $B_X$ and maximum first-hit depth.

    tag root period B_X maxDepth
    1.0 1 2 10000000 429
    -1.0 1 1 3273791 349
    -1.0 5 3 3244985 355
    -1.0 17 11 3481224 429
    5.0 1 3 1403521 408
    5.0 5 2 2000000 349
    5.0 19 5 4976195 507
    5.0 23 5 924691 353
    5.0 187 27 326513 285
    5.0 347 27 369080 319
    1.109 1 2 6037021 418
    1.1009 1 2 9868503 429

[C] The two sparse maps sent respectively 3,962,979 and 131,497 starts to their escaping rays. The shortcut $3x+5$ basin at 5 contains exactly the two million multiples of 5 in the sample. [P] Indeed the residue 0 modulo 5 is preserved in both directions and dividing through by 5 conjugates that subsystem to the plus-one map. It already gives a structural control with precisely the same normalized limit genealogy at 5 and other components present.

[C] At depth 10 in the plus-one sample, the rows give vertex, raw cone count and odd count along its path. The vertices 11 and 35 have combined mass $8,952,209/10^7$. The short starts omitted by this sphere number 32. The multiples of 3 in the table count finite rays of starts and have zero limiting weight [P].

    vertex count odds
    11 4448721 4
    34 156799 3
    35 4503488 3
    96 17 2
    104 150303 2
    106 55771 2
    113 200673 2
    320 63962 1
    336 15 1
    340 36967 1
    341 377302 1
    1024 5950 0

[C] Write $n_v$ for the count of all starts reaching vertex $v$ before the cut, $N=\sum n_v$, $V$ for the number of nonempty cones and $O=\sum n_v s(v)$. Thus $\widehat w(v)=n_v/10^7$, $\widehat m(v)=n_v/B_X$, $\widehat\mu=M/B_X$ where $M=\max n_v$ and $a$ is the least maximizing vertex. The exact collision and MRCA numerators are $Q=\sum n_v^2$ and $J=Q_k-Q_{k+1}$, with $J=Q_{40}$ at the right-censored last row. Divide both by $B_X^2$. Sampling is with replacement. At finite $X$ the entropy contribution of this level in bits is
$$
 \widehat H=(N\log_2 B_X-\sum n_v\log_2 n_v)/B_X.
$$
[C] The printed integer $L$ encloses $10^6\widehat H$ in $[L-1,L+2]$. For a probability conditioned also on reaching depth $k$, divide masses by $z=N/B_X$ and use $\widehat H/z+\log_2 z$. For the uncensored law on starts one may instead add every shorter start as a separate leaf, contributing $(1-z)\log_2 B_X$ to entropy. These conventions are distinguished since the shortest control basins have visible truncation.

[C] The principal rows follow. Appendix A gives all 41 levels for every basin. The exact individual counts at every level are retained in the replay data.

    tag root k N V M a O L Q J
    1.0 1 10 9999968 12 4503488 35 33067519 1639401 40310929576316 11173544787148
    1.0 1 20 9999356 211 4072739 433 70330552 3787634 19125562017746 60510427073
    1.0 1 30 9989075 3319 3671680 1822 115807079 5504674 14258257315903 84483163223
    1.0 1 40 9894202 22291 3430986 283 173178146 6927615 12112214120866 12112214120866
    -1.0 1 10 3273759 10 1686562 115 6099379 1716317 4012815837373 1476818319212
    -1.0 1 20 3273244 186 636346 487 20931132 4392143 957653885064 158551283058
    -1.0 1 30 3264468 2807 226291 2066 35731045 6995523 215088856284 14087814883
    -1.0 1 40 3191420 16488 118806 2908 50480900 8888415 79174737068 79174737068
    -1.0 5 10 3244933 18 1141643 70 8381814 2803985 2009117681247 483632711278
    -1.0 5 20 3243999 332 560427 298 24778470 5098704 659259600643 44318990066
    -1.0 5 30 3229575 4529 238762 3554 39043207 7443878 208261992511 17271215481
    -1.0 5 40 3131696 19592 167735 4996 53494882 9099232 93130560378 93130560378
    -1.0 17 10 3481153 29 1805878 73 16462717 2520490 3747245713613 211907817657
    -1.0 17 20 3479725 510 760123 934 30215771 4731678 1211268500281 32578777547
    -1.0 17 30 3459917 5904 480525 1313 46619525 6840863 487033691399 65545229900
    -1.0 17 40 3351169 20681 466219 16606 60929055 8194096 337254086823 337254086823
    5.0 1 10 1403501 6 786507 106 2138336 1572188 782676775019 17041756516
    5.0 1 20 1403191 110 581637 433 8410591 3590091 394528117809 172545049686
    5.0 1 30 1397979 1603 240016 5437 14821082 5932750 113646647265 6955087393
    5.0 1 40 1359013 8300 221658 2539 21408723 7692985 61993330621 61993330621
    5.0 5 10 1999968 12 901672 175 6611838 1639924 1612033488198 445824793638
    5.0 5 20 1999356 211 815465 2165 14063622 3785571 766299244358 2400954605
    5.0 5 30 1990484 2733 735677 9110 23109014 5460843 572168141428 3352564979
    5.0 5 40 1936572 12386 687795 1415 34119500 6604296 486604367768 486604367768
    5.0 19 10 4976104 31 1753284 146 18983349 2555097 6362262167770 1457402537317
    5.0 19 20 4974519 564 1122505 191 43966640 5174073 1882645889971 36129519133
    5.0 19 30 4952665 6589 902398 778 65341820 7315866 980493051537 16062605629
    5.0 19 40 4824232 28322 435398 346 88049739 9076299 345140202274 345140202274
    5.0 23 10 924628 23 262599 841 2308349 3078369 135859954188 21603283209
    5.0 23 20 923444 420 122284 3613 6769774 5517354 40983505244 3821365166
    5.0 23 30 908267 3878 100970 5053 11049363 7545542 18544719381 687389178
    5.0 23 40 841551 12302 65271 7078 14508157 8645425 7808528235 7808528235
    5.0 187 10 326447 22 231459 781 1479756 1714109 55211434481 276598724
    5.0 187 20 325376 355 141712 3278 3027385 3587282 24993096134 28100699
    5.0 187 30 316856 1727 107036 1516 4726575 5223979 13305383162 1648825783
    5.0 187 40 294108 4105 31768 2111 5791102 6768114 2538225744 2538225744
    5.0 347 10 369005 30 266132 1436 1721810 1687770 73118024829 456294216
    5.0 347 20 367589 445 211629 667 3892046 3295433 46444585663 16297211554
    5.0 347 30 357250 2186 85743 917 5485041 5638934 9963101274 60213104
    5.0 347 40 331412 4957 68885 11578 6659089 6620848 5627852296 5627852296
    1.109 1 10 6036989 12 3972618 11 20708727 1665584 17178018617931 7603520426330
    1.109 1 20 6036377 211 975887 134 41930232 4805961 2422136060469 60019108525
    1.109 1 30 6026165 3292 322176 191 67945552 7241130 667686770337 67972041386
    1.109 1 40 5932678 21856 240878 767 95178890 9222226 276568103596 276568103596
    1.1009 1 10 9868471 12 4419520 11 32643827 1645800 39141054925595 10993091418350
    1.1009 1 20 9867859 211 3970443 433 69353441 3813192 18262334771861 60430170699
    1.1009 1 30 9857578 3319 3569384 1822 114207500 5545267 13501144709600 83164670139
    1.1009 1 40 9762710 22287 3328690 283 170623341 6974364 11419727765244 11419727765244

[C] In particular $C_{40}$ in the finite plus-one sample is $12,112,214,120,866/10^{14}$, the maximum is $3,430,986/10^7$ at 283, and $\widehat H_{40}/40$ lies in $[6927614,6927617]/40000000$. These are finite observations. [P] The cutoff at 40 and the concentration at depth 10 alone determine no asymptotic slope.

### 6.1 Independent inverse check and pressure data

[C] Starting from the singleton 1, a second program expands the two possible children directly and deletes the forbidden edge. Through depth 40 every observed vertex and its odd count agree with this enumeration. Every theoretical vertex at most $10^7$ occurs. At each $k<40$ the loss of sampled mass to the next level is exactly the number of theoretical vertices at most $10^7$ on this level. The table reports depth, all vertices, unit vertices $V_*$, least unit, maximum odd count on units, total odd count over **all** vertices, and $Z$ such that $Z\le 2^{90} Z_k(2)< Z+V_*$. This last bound sums integer floors term by term. It concerns the pressure on the right of (12), distinct from the sample collision numerator.

    k all V_* least maxOdd sumOdd Z
    0 1 1 1 0 0 1237940039285380274899124224
    1 1 1 2 0 0 309485009821345068724781056
    2 1 1 4 0 0 77371252455336267181195264
    3 1 1 8 0 0 19342813113834066795298816
    4 2 2 5 1 1 54353304849873727694789672
    5 3 2 10 1 3 13588326212468431923697418
    6 4 2 20 1 4 3397081553117107980924354
    7 5 3 13 2 6 8174359378133598148480343
    8 6 4 26 2 7 2214931026441410647832766
    9 8 6 17 3 12 5277967195476661143516462
    10 12 10 11 4 22 12668559483037306204165841
    11 18 13 7 5 41 30795397750659599018414930
    12 24 14 14 5 59 7753142672140816612412557
    13 31 18 28 5 84 3441770399835497477169467
    14 39 25 19 6 112 4667794740478525808129406
    15 50 33 37 6 152 2097492306658743515598582
    16 68 46 25 7 223 2764980503296813343036853
    17 91 61 49 7 319 1326478222602333433870544
    18 120 77 98 7 448 483625062239517636138225
    19 159 107 65 8 632 793580072135944687617628
    20 211 144 43 9 891 1036175448085455032031492
    21 282 189 86 9 1265 461916102661603957852221
    22 381 253 59 10 1813 583412638963710369875682
    23 505 331 115 10 2522 364738758603539448903201
    24 665 441 79 11 3466 325452662246690618164840
    25 885 591 157 11 4828 153140028525357728174869
    26 1187 802 305 11 6776 94655536560346603167480
    27 1590 1066 203 12 9478 133798548503373729481671
    28 2122 1412 139 13 13177 147679938689007311398227
    29 2829 1876 271 13 18281 100179734036698880819495
    30 3765 2492 185 14 25276 162453539779073746633618
    31 5014 3345 127 15 34912 163906229440644049892067
    32 6682 4453 247 15 48188 73765587470861378337115
    33 8902 5936 169 16 66358 93708003885498272218502
    34 11878 7925 329 16 91520 55953725881591342278444
    35 15844 10563 239 17 126075 55484252806053314063420
    36 21122 14079 427 17 173366 53124327276614194927972
    37 28150 18754 295 18 238130 49856857709715869773844
    38 37536 25033 569 18 326990 28878613478626727114277
    39 50067 33412 379 19 448699 33935748358013039592436
    40 66763 44474 283 20 614987 35789323314483983688620

## Part II. Quaternion and matrix dynamics

## 7. The four-symbol place

[P] Use bold $\mathbf i,\mathbf j,\mathbf k$ for the Hamilton generators and write
$$
 t=(1+\mathbf i+\mathbf j+\mathbf k)/2,\quad \pi=1+\mathbf i,\quad m=1+\mathbf i+\mathbf j .
$$
[P] The lattice $\mathcal H$ consists of four integers or four half-odd-integers. Multiplication is closed: the integral quaternion subring and $t$ generate it additively, $t^2=t-1$, and multiplying $t$ by a signed basis unit on either side differs from $t$ by an integral quaternion. Conjugation preserves it, and $N(x)=x\bar x=|x|^2$ is integral and multiplicative. Norm one gives the eight signed coordinate units and sixteen half-coordinate choices. There is no need to assume a global factorization theorem.

[P] Send each Hamilton basis unit to 1 and $t$ to $\omega$, where $\omega^2=\omega+1$ over $\mathbb F_2$. This is well-defined additively by the relation $2t=1+\mathbf i+\mathbf j+\mathbf k$. The integral multiplication table, $t^2=t-1$ and the fact that the differences of the products of $t$ by $\mathbf i,\mathbf j,\mathbf k$ from $t$ each have even integral coordinate sum verify multiplicativity. The kernel contains both $\pi\mathcal H$ and $\mathcal H\pi$. Each has index four since multiplication is a similarity of ratio $\sqrt2$ in dimension four. Hence both equal the kernel $P$. In particular $\pi$ generates the norm-two prime ideal, and the generator is not unique. Also $P^2=2\mathcal H$, $\pi^2=2\mathbf i$. Write $\nu(x)=\max\{l:x\in P^l\}$ for nonzero lattice elements. Products add valuations by normality of $\pi$ and the residue field property. Conjugation by $\pi$ preserves the lattice and $P$, so moving powers past units modulo $P$ does not change this argument.

[P] For the census order the nonzero classes as $1,\omega,\omega^2$ and take $u_c=d_c=1,t,t^2$ respectively. Denote the number of expanding classes by $k$, using the first $k$ in this order. Write $(a_c,b_c)=(1,0)$ at zero, $(1,-u_c)$ on the remaining contracting classes and $(m,d_c)$ on the expanding ones. Define
$$
 T_{\rm bi}(x)=(a_c x+b_c)\pi^{-1},\qquad
 T_{\rm L}(x)=\pi^{-1}(a_c x+b_c),\qquad c=x\bmod P.
$$
[P] These are integral since $m$ reduces to 1 and the characteristic is two. Coding and separation below work for arbitrary allowed digit lifts. Unit-offset bounds use $|b_c|\le1$.

**[P] Theorem 116.1.** The itinerary is an isometric conjugacy from the $P$-adic completion to the one-sided four-shift with distances $2^{-\nu(x-y)}$ and $2^{-\text{common prefix length}}$. For two points in one class, the image difference has valuation exactly one less because $a_c$ is a unit at $P$. Hence agreement on $l$ symbols is equivalent to congruence modulo $P^l$. There are exactly $4^l$ cells, so all words occur and each nested infinite address gives one point by completeness. Haar digits are iid uniform. The map itself shifts and expands local distances. At $k=2$ the binary flags are iid fair, and each length-$l$ binary word has $2^l$ lifts. A flag alone does not identify the point.

[P] The mean log **norm multiplier of the linear part** is $(k/4)\log3-\log2$, equal to $\frac12\log(3/4)$ at $k=2$. The mean log Euclidean length multiplier is half that. Translation terms cannot be dropped in a pointwise drift claim. [C] All six systems realized all 1,024 length-five words in a complete transversal, with exact checks after clearing the denominator.

## 8. Two return operators

**[P] Theorem 116.2.** For a word of length $S\ge1$ with $K$ expansions, the two-sided equation is
$$
 x\pi^S-m^Kx=C_S,\qquad C_0=0,\qquad C_{i+1}=a_i C_i+b_i\pi^i.       \tag{15}
$$
[P] This follows by induction on the iterate. Left and right multiplications commute even though $\pi m-m\pi=2\mathbf k$. Set $A=m^K,\ B=\pi^S,\ a=\Re A,\ b=\Re B,\ u^2=3^K-a^2,\ v^2=2^S-b^2$. In a lattice basis the return operator is an integer matrix and its determinant is
$$
 [(a-b)^2+(u-v)^2][(a-b)^2+(u+v)^2]
 =(3^K+2^S-2ab)^2-4u^2v^2.                                    \tag{16}
$$
[P] Independently rotate the imaginary axes of $A$ and $B$ onto $\mathbf i$ by unit conjugations, changing coordinates on the left and right of $x$. Such conjugations exist by the half-angle quaternion, or by normalizing the sum of two nonopposite unit directions for a half-turn. On $\mathbb C_{\mathbf i}\oplus\mathbb C_{\mathbf i}\mathbf j$ right multiplication uses the complex scalar on the first summand and its conjugate on the second. The two real determinants are the stated squared moduli, including vanishing imaginary parts. Unequal norms ensure nonsingularity.

[P] For the left system set $L_i=\pi^{-1}a_i,\ B_i'=\pi^{-1}b_i$. Now
$$
 (1-W)x=D_S,\qquad W=L_{S-1}\cdots L_0,\quad
 D_0=0,\quad D_{i+1}=L_iD_i+B_i'.                                 \tag{17}
$$
[P] Grouping the contractions following expansions gives factors $\pi^{-g}m$ cyclically. Here $N(W)=3^K/2^S$ is the reduced norm, the determinant in the complex two-dimensional representation. As a real four-dimensional map the determinant is $N(W)^2$, the operator norm is $\sqrt{N(W)}$, and **neither depends on order**. Left multiplication by $W$ has complex eigenvalues $\Re W\pm i|\Im W|$ each twice by rotating its axis. Hence
$$
 \det_{\mathbb R}(I-L_W)=(1-2\Re W+3^K/2^S)^2 .
$$
[P][C] With $A'=\bar\pi m=2+\mathbf j-\mathbf k$ and $D'=\bar\pi$, the products $A'A'D'D'$ and $A'D'A'D'$ have coordinates $(0,-4,8,8)$ and $(-4,-8,8,0)$. Divide by 16 to obtain $W$. The two $N(1-W)$ are $25/16$ and $33/16$. Noncommutativity affects the return denominator even for equal $K,S$. Formula (16) was also checked by integer determinants for $1\le S\le18$ and $0\le K\le S$.

[P] In both cases the affine fixed point over the rational quaternions is unique. For the left equation, if $W=1$ then $3^K=2^S$, impossible. The unique periodic address in the completion solves the same equation, so the rational solution has the designated itinerary locally. Global lattice membership suffices for realization. Alternatively clear all denominators, solve and check the forward word. A primitive digit word cannot then realize a shorter period because its itinerary would repeat.

## 9. A plane of escape and the split prime

**[P] Theorem 116.3.** For the left system any two distinct expanding classes give an affine plane whose lattice points never leave those two classes. In particular the balanced system admits escape.

[P] Put $h=\mathbf j-\mathbf k=\mathbf j\pi$, so $h^2=-2$. Direct multiplication gives $\pi^{-1}m=1+h/2=h^{-1}(h-1)$ and $\pi^{-1}=h^{-1}\mathbf j$. An expanding class with digit $d_i$ has center $p_i=\mathbf j d_i$, since the action is
$$
 x\longmapsto h^{-1}((h-1)x+p_i).
$$
[P] The residue of $p_i$ is the corresponding class. Take $b=p_2-p_1$ and $\mathcal L=p_1+\mathbb Q(h)b$. The maps for both classes preserve this plane. For $x\in\mathcal H\cap\mathcal L$, $(x-p_1)\bar b$ lies in $\mathcal H\cap\mathbb Q(h)=\mathbb Z[h]$, as seen from coordinates. Also $b$ is a unit modulo $P$, so $N(b)$ is odd (conjugation preserves $P$). Reducing $(x-p_1)\bar b$ gives 0 or 1 since $h\in P$. Thus $x$ has precisely one of the two residues. This proves invariance without a probabilistic assumption.

[P] On that plane $|Tx|\ge a|x|-1/\sqrt2$ with $a=\sqrt{3/2}$. Write $c=1/(\sqrt3-\sqrt2)$. Then $|T^n x|\ge c+a^n(|x|-c)$ and $c^2=5+2\sqrt6<10$. In the chosen example $b=\mathbf j t^2$ is a unit and the plane contains $\mathbf j+5\mathbf j t^2=(-5,5,-3,-5)/2$ of norm 21. Its orbit escapes exponentially in both left models with $k=2,3$. This gives at least order $R^2$ escaping lattice starts of length $\le R$ by taking the translates by $\mathbb Z[h]b$. [C] The example also passed 256 steps of exact digit and strict growth tests in each system.

**[P] The prime 3.** At level $r\ge1$ put $D=\mathbb Z/3^r\mathbb Z$. Send
$$
 \mathbf i\mapsto\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
 \mathbf j\mapsto\begin{pmatrix}1&b\\b&-1\end{pmatrix},\qquad b^2=-2\text{ in }D.
$$
[P] Lift $b=1\bmod3$ one digit at a time using the unit derivative $2b$. Both squares are $-I$ and the matrices anticommute. The images of $1,\mathbf i$ span the scalar and skew subspaces, and those of $\mathbf j,\mathbf i\mathbf j$ span the symmetric traceless subspace since $1+b^2=-1$. As 2 is invertible, this proves $\mathcal H/3^r\mathcal H\simeq M_2(D)$ and determinant equals reduced norm by the quaternion relations.

[P] The matrix $m$ has trace 2 and determinant 3, so $m^r\equiv 2^{r-1}m\ne0\bmod3$. Its two-sided ideal in $\mathcal H$ is the whole ring: it contains $3^r$, and a matrix with a unit entry generates the entire matrix ring as a two-sided ideal by matrix units. In particular a ring quotient by the two-sided ideal $(m^r)$ is zero. The right ideal $m^r\mathcal H$ has additive index $9^r$ by similarity. Over $D$ elementary row and column operations using a unit entry reduce $m^r$ to $\operatorname{diag}(1,0)$. The right-module quotient therefore identifies with a row of length two over $D$, retaining right action, and the opposite convention gives a column.

[P] On this row $\pi$ has order $8\cdot3^{r-1}$. Modulo 3 it lies in the nonsplit quadratic field, with $\pi^4=-4$ and $\pi^8=16$. Thus the order is eight there and $v_3(16^{3^l}-1)=l+1$ by cubing. Every primitive row has that full period: exponents not divisible by eight have invertible difference from identity mod 3, while powers of eight are scalar. There are $3^{r-1}$ primitive orbits, each of size $8\cdot3^{r-1}$, rather than one transitive unit orbit for $r>1$. [C] For $r=1,\ldots,9$ the orders were $8,24,72,216,648,1944,5832,17496,52488$. [P] Thus a primitive-root argument in a cyclic scalar quotient cannot be imported without alteration.

## 10. Effective fixed-circuit theorems

**[P][R] Theorem 116.4.** For both systems there are effectively finitely many primitive cycles with at most $l$ maximal runs of a **constant expanding digit**, allowing arbitrary contracting strings. For the left system this extends to at most $l$ expanding pieces each using at most two distinct expanding digits. In particular the ordinary binary count of expansion runs separated by contractions is sufficient for both $k=1$ systems and for left $k=2$.

[P] Pure contraction cycles lie in $|x|\le1/(\sqrt2-1)$ by applying the upper contraction estimate to their maximum. Pure expansion cycles lie in $|x|\le c$ by applying the lower expansion estimate to their maximum. The zero state is fixed. For a mixed primitive cycle let $Y=\min|x|>0$, $S$ its length and $K$ its expansion count. On either model the linear similarity ratio over a period is $r=3^{K/2}/2^{S/2}$. The smallest stretch of identity minus the linear product is at least $|1-r|$ by the reverse triangle inequality. In particular it is $N(1-W)$ that has lower bound $(1-r)^2$ in the one-sided equation, including the denominator.

[R] The multiplicative real Matveev bound cited above gives
$$
 |1-r|/\max(1,r)\ge\tfrac12(4B)^{-E},\qquad B=2S+2,\quad E=10^{10}.
$$
[P] (Stage 2, E4.) If $K=0$ the ratio is $2^{-S}$ and $|2^{-S}-1|\ge\tfrac12$ directly. Otherwise both exponents are nonzero, as Matveev requires. Apply it to the smaller of $2^S,3^K$ divided by the larger, minus one, in degree one with heights bounded by 1 and 2 and coefficient bound $B$. The constant $1.4\cdot30^5 2^{4.5}\cdot2$ is less than $E$. Taking square roots costs at most a factor two. At each step the ratio of actual length growth to linear growth differs from 1 by at most $1/Y$. Their product is $1/r$. For $Y\ge2S$ this gives $|1/r-1|\le\exp(S/Y)-1\le2S/Y$. It follows in all cases that
$$
                  Y\le4S(4B)^E .                                \tag{18}
$$

[P] A constant expanding run of length $a$ from $x$ gives $x,Tx$ at least $a-1$ common digits. They are distinct on a mixed cycle. Every nonzero element of $P^j$ has length at least $2^{j/2}$. Hence $2^{(a-1)/2}\le|x-Tx|\le3(|x|+1)$.

[P] For a left run using two digits form the transverse coordinate
$$
             D(x)=[h,(x-p_1)\bar b],\qquad [u,v]=uv-vu.
$$
[P] It vanishes exactly on $\mathcal L$, since the rational centralizer of $h$ is $\mathbb Q(h)$ by the cross product formula. On either digit $D(Tx)=h^{-1}(h-1)D(x)$: the extra term inside the commutator is zero or $h^{-1}N(b)$, which commutes with $h$. If $D=0$ the whole future is expanding, impossible on a mixed cycle. Otherwise integrality of the endpoint forces $D(x)\in P^a$, since $\nu(h)=1$ and $h-1$ is a unit at $P$. Thus $2^{a/2}\le |D(x)|\le4\sqrt2(|x|+1)$ for all allowed unit lifts.

[P] To make effectiveness explicit, put $R=|x|+1$. Every allowed expanding piece satisfies $2^{a/2}\le6R$ and its end has length plus one at most $36R^2$ by summing the affine growth bound $(\sqrt{3/2})^a(|x|+c)+1$. After $b$ contractions the length is at most $2^{-b/2}|x|+1/(\sqrt2-1)$. After $\lceil 2\log_2 R\rceil$ such steps the remaining states have length $\le4$. There are at most $17^4$ possible doubled coordinate tuples there, with no repeats before return. Thus each contraction piece costs at most $\lceil 2\log_2 R\rceil+17^4+1$ steps and also satisfies the same end bound.

[P] Start at a minimum, splitting one piece if necessary. With $L=2l+2$ pieces, take $R_0=1+4S(4B)^E$ and $R_{i+1}=36R_i^2$. Then
$$
 S\le L(2\log_2(6R_L)+17^4+3).
$$
[P] For $2^j\le S<2^{j+1}$ bound $\log_2 R_0$ by $4+j+E(5+j)$ and iterate $z\mapsto6+2z$. The resulting affine upper bound in $j$ is eventually beaten by $2^j$, and stays beaten by doubling. Enumerate through that finite ceiling and solve (15) or (17). This is an effective finiteness argument with no claim of practical size.

[H] Arbitrarily switching all three expanding digits on the left, or two or more on the two-sided map, is outside the binary-run proof. The reverse triangle inequality supplies (18) in those cases too, but gives no length bound on an expanding run with changing centers. Fixed $K$ is covered in all cases since it bounds the number of expanding pieces. These three notions of fixed complexity must be distinguished.

## 11. Quaternion census

[C] Enumerate all integer tuples $(a,b,c,d)$ of common parity representing $x=(a,b,c,d)/2$ with $a^2+b^2+c^2+d^2\le4000$. The box $[-10,10]^4$ in actual coordinates is contained in the ball, giving $21^4+20^4=354481$ starts. On a class $r=2(a\bmod2)+((a+b+c+d)/2\bmod2)$ the doubled offsets are $(2,0,0,0),(1,1,1,1),(-1,1,1,1)$ for classes 1, 2 and 3. For a numerator $(a,b,c,d)$ right division gives $(a+b,b-a,c-d,d+c)/2$ and left division gives $(a+b,b-a,c+d,d-c)/2$, still in doubled coordinates.

[C] Each start is followed to exact repetition, a proved escaping plane with norm at least 10, or first norm $\ge2^{40}$, tested in the order height, plane, repetition. A 4,096-step guard never fired. For the balanced two-sided map all 68 height exits coincided at doubled point $(89460,-1652836,316588,1790494)$. Replaying their full paths with unbounded integers closed all 68 at $(-1,-1,1,-1)/2$ with maximum norm 2,267,238,210,458 and latest repeat date 261. The tables include this continuation. (Stage 2, M4.) Under the literal $2^{40}$ rule alone, that row splits into 9,871,493 cycle starts (peak 690,298,838) and 68 height exits (prefix peak 1,511,491,665,069); the box triple is unchanged.

[C] Side 0 means two-sided and side 1 means left. For each category the two triples give starts, largest observed norm, and maximum steps to the test, first for the ball, then the box. Cycle counts include zero. Escape peaks refer to the prefix only, since certified escaping paths have infinite supremum [P]. Height exits are unresolved [H].

    k side class cycles ballN peak steps boxN peak steps
    1 0 cyc 4 9871561 113143 74 354481 6841 56
    1 1 cyc 4 9871561 111445 79 354481 6691 66
    2 0 cyc 7 9871561 2267238210458 368 354481 13021081 289
    2 1 cyc 38 5338647 61598245550 364 192439 9055565 260
    2 1 esc - 4532914 1130302459 345 162042 4633249 297
    3 0 cyc 10 10541 726974 224 1930 161804 110
    3 0 cut - 9861020 1649267235786 608 352551 1649239695453 478
    3 1 cyc 32 15083 1207184 247 2513 80664 197
    3 1 esc - 114185 15519864 290 15676 707828 207
    3 1 cut - 9742293 1649266876400 610 336292 1649154784885 500

[C] Appendix B gives all individual primitive cycles encountered, including the complete per-cycle basin counts and peaks in both regions. The six choices of classes and representatives are fixed in §7. No extrapolation to every lift, or to cycles disjoint from these orbits, is intended. [H] At $k=3$ the list concerns cycles detected before stopping. A trajectory crossing the cutoff might return to an additional cycle.

### 11.1 Complete finite-region cycle counts

[P][C] Every primitive cycle entirely inside either region is determined, **including at $k=3$**. Starting at one of its vertices cannot trigger either the large-height test or the escape test, and no trajectory reached the step guard. The first two numeric counts below give cycles contained in the ball and box. The next two give detected cycles intersecting each region, which may leave it. The final columns count periodic points on wholly contained cycles by summing primitive periods. The intersection counts are lower bounds if an unresolved exit could return.

    k side inBall inBox meetBall meetBox periodicBall periodicBox
    1 0 4 4 4 4 4 4
    1 1 4 4 4 4 4 4
    2 0 5 4 7 6 68 4
    2 1 7 4 36 9 37 4
    3 0 7 7 10 8 17 17
    3 1 14 6 32 17 110 24

## 12. Nonconformal matrix products

[P] To get genuinely noncommuting products use the vector version on the nonnegative quadrant, with
$$
 A=\begin{pmatrix}3&3\\0&1\end{pmatrix},\quad
 B=\begin{pmatrix}1&0\\3&3\end{pmatrix},\quad
 S=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$
[P] All three have determinant 3 and eigenvalues 1 and 3. The first two have distinct eigendirections and $AB\ne BA$. A single fixed matrix interspersed with scalar halvings would commute. Index $r=(x\bmod2)+2(y\bmod2)$ and update $v$ by componentwise $\lceil M_r v/2\rceil$. Thus the digit is exactly $M_r v\bmod2$ with entries 0 or 1. Use the following three ordered lists.
$$
 \mathsf D_2=(I,B,A,I),\qquad
 \mathsf D_3=(I,B,A,A),\qquad
 \mathsf S=(I,S,S,S).
$$
[P] In each case the residue itinerary is the full four-shift on the 2-adic completion by the same difference argument as §7, since odd determinant gives invertibility modulo 2. On a uniform square with side a multiple of $2^n$, length-$n$ products therefore have exactly the iid law. Write exponents with base-two logarithms, per original step.

**[P] Theorem 116.5 (projective formula and drift dichotomy).** For $\mathsf D_k$ write $p=k/4$ and condition on an active symbol, giving probabilities $(k-1)/k,1/k$ on $A,B$. Let $\nu$ be the unique stationary distribution of the two maps
$$
 f_A(t)=3/(4-t),\qquad f_B(t)=t/(3+t),\quad 0\le t\le1
$$
with these probabilities. The top linear exponent is
$$
 \Lambda_k=-1+p\int\bigg[\frac{k-1}{k}\log_2(4-t)
                      +\frac1k\log_2(3+t)\bigg]\,d\nu(t).       \tag{19}
$$
[P] It is strictly negative for $k=2$ and strictly positive for $k=3$. The second exponent is $-2+p\log_2 3-\Lambda_k$, so in both models the sum is negative. For $\mathsf S$ the top exponent is $-1+\frac34\log_2 3>0$.

[P] Indeed $t=x/(x+y)$ evolves by the displayed maps on active steps, and the length $x+y$ gains $4-t$ or $3+t$ before division by two. Each projective derivative is at most $1/3$. Composing from a two-sided iid past gives a limit independent of starting direction by the geometric diameter bound. This gives the stationary law and uniqueness by coupling. For a direct law of large numbers replace the past by its last $l$ active symbols. The log gain changes by $O(3^{-l})$ by bounded derivatives. The finite-window averages converge to their expectations by splitting into $l+1$ disjoint-window progressions and using the iid strong law. Let $l\to\infty$ and apply the strong law to the active count. Both coordinate columns have this rate, so the operator 1-norm does too. The smaller singular exponent follows from the determinant product. For $k=2$ the integrand is at most $\log_2(7/2)$ by concavity. For $k=3$ it is at least $\log_2 3$. For the symmetric model both active column sums equal three. This proves all signs and the formula without a random-matrix existence assumption.

[P] For the iid **affine** system using the same residue-dependent translations on arbitrary real inputs, negative exponent contracts the distance between all pairs under common driving exponentially. There is a unique stationary probability, and every fixed initial law independent of the future converges weakly to it. Indeed the pullback sum of past translations multiplied by subsequent linear products converges absolutely almost surely. For the backwards products the same exponent holds, for example by blocking into fixed lengths $l$, bounding column sums above and below by the products of their block extrema and using the strong law. The log difference of the two block extrema is bounded independently of $l$ by projective contraction, and the limiting expected rate is (19). The resulting stationary solution couples to any independent initial state, proving both claims. Positive exponent gives exponential escape at rate $\Lambda_3$ for every nonzero nonnegative initial vector almost surely. The lower estimate follows by positivity. For the upper estimate, the product from time $j$ to $n$ has log norm at most $(n-j)(\Lambda_3+\epsilon)+o(n)+O_\epsilon(1)$ uniformly in $j\le n$. To see this, use a fixed block size with expected log maximum per step below $\Lambda_3+\epsilon$, subtract two partial sums of the iid block logs and bound the two incomplete blocks. The max of the absolute centered partial sums through index $n$ is $o(n)$ by the strong law. Summing the bounded translation terms and letting $\epsilon$ decrease proves the rate.

[P] There is an actual **integer** version on growing horizons. For a uniform nonzero start in $[0,N]^2$ and $n\to\infty$, $n\le c\log_2 N$, $c<1/2$, the log length ratio divided by $n$ converges in probability to the same top exponent. The residue distribution differs from uniform by $O(2^n/N)$ by counting complete intervals on each axis. Both column sums control all positive directions simultaneously. At each date $j$ the additive error in length is at most $2^j$ by the one-step operator bound 2 and translation norm at most one. The linear length is at least $2^{-j}\|v\|_1$. With probability tending to one the initial length exceeds $N^{1-\epsilon}$ for any fixed $\epsilon>0$. Take $\epsilon<1-2c$. This proves the assertion even uniformly for the relative translation error through that horizon. It asserts no infinite iid law for a fixed integer start.

[P] In $\mathsf D_3$ the row $y=1$ always selects $A$ and stays there. The first coordinate becomes $\lceil(3x+3)/2\rceil$, certifying exponential integer escape. Conversely $(0,0)$ is fixed and $(2,7)$ has a four-cycle [C]. Thus a positive exponent does not entail escape of every integer. The left quaternion example already disproves the reverse implication from negative top drift to universal boundedness.

[P][C] A finite certificate for (19) uses all active words of length $n$. Each block multiplies the positive length by a factor between its minimum and maximum column sums. Average the two log bounds with their exact word probabilities, divide by $n$, multiply by $p$, then subtract one. In millionths of a bit per step, the following are outward intervals.
    
    model n  lower   upper
    2 4 -128221 -74756
    2 10 -111643 -90255
    2 14 -108486 -93207
    3 4 294507 377827
    3 10 316778 350143
    3 14 321024 344857

## 13. Matrix census

[C] Each square includes all $1,002,001$ points of $[0,1000]^2$. Stop at first repetition, entry on the certified row in $\mathsf D_3$, length $x+y\ge2^{58}$, or 4,096 steps. No start required the step cap. Modes 2, 3 and 4 denote $\mathsf D_2,\mathsf D_3,\mathsf S$. Negative codes give minus the primitive period with lexicographically least cycle representative. Code 0 denotes a height exit, code 1 the escaping row. The representative fields on exit rows are unused. The last two columns give the largest observed length and the latest stopping date within each class.

    mode code x y starts peak steps
    2 -1 0 0 1 0 1
    2 -3 2 1 244048 4488695561262896 817
    2 -3 1 2 244048 4488695561262896 817
    2 -8 2 17 52848 10698963277214 629
    2 -5 20 1 123429 143428715671221122 1158
    2 -5 1 20 123429 143428715671221122 1158
    2 -2 6 1 64349 14065814564938 879
    2 -54 2 143 16834 112321812802 648
    2 -4 2 7 11036 147276725288 260
    2 -2 1 6 64349 14065814564938 879
    2 -4 6 21 4390 72868054340 399
    2 -60 4 47 18984 4294538632418 675
    2 -5 1 24 13329 1198080050 461
    2 -5 24 1 13329 1198080050 461
    2 -1 1 1 1000 2000 11
    2 -27 1 188 1411 24300058648 423
    2 -27 1 348 674 50562919546 286
    2 -9 74 899 1204 63312650 183
    2 -27 188 1 1411 24300058648 423
    2 -9 8 293 1204 63312650 183
    2 -27 348 1 674 50562919546 286
    2 -83 228 3253 10 1343878 136
    2 -83 36 5151 10 1343878 136
    3 0 0 0 838815 576283477817612114 380
    3 1 0 0 163109 2263213338415768 175
    3 -1 0 0 1 0 1
    3 -4 2 7 76 1362 14
    4 -1 0 0 1 0 1
    4 -2 1 1 1002000 50143264 183

[C] All starts of mode 2 were resolved to cycles, including 100 which exceeded an earlier $2^{40}$ threshold. The symmetric mode sent every nonzero tested point to one cycle despite positive linear exponent. [H] The 838,815 height exits in mode 3 are unresolved by this stopping rule. Calling them divergent would conflate a finite maximum with a limit.

## Part III. Adversarial audit

## 14. Gate zero and the five controls

[P] The proposed integer argument would have required a successful-tree law to exclude even one missed start. If a start misses 1, the output of its first odd step is a unit that also misses 1. The lower-bound construction can be applied to a nonperiodic seed reaching that unit, outside the 1-tree. In detail, use the indicator of ever hitting the seed in (3)–(5). It has one odd defect, and each ancestor reaches the seed at a unique date. Among two large attached inverse odd seeds at most one is periodic, since a periodic target has a unique incoming cycle path at odd returns. Thus the missed set would have positive density. The numerical margin needed is $1-p=0$ against a strictly positive, start-dependent lower bound. Normalization divides out exactly that unknown mass. [H] No estimate setting $p=1$ is established.

[P] The proposed ring argument would have required local coding, contraction in mean and period separation to exclude every escaping integral orbit and bound all primitive periods. The norm-21 plane point violates the first of those conclusions with all three premises. A polynomial minimum estimate at each period cannot supply the missing all-period bound by itself.

| Control | Test and outcome |
|---|---|
| $3x-1$ | [C] Periods 3 at 5 and 11 at 17, with positive finite samples in all three basins. [P] The cut, flow and MRCA identities apply independently in each basin. They use no positive-offset uniqueness. Negating the input conjugates the two signs locally. |
| $3x+5$ | [C] Period 27 at 187, with six sampled basins. [R] (Stage 2, M7.) The merger corollary covers only shifts divisible by $d_5=5$, so no flux statement is applied to $3x+5$ directly; everything passes through the rescaling. [P] The 5-tree is an exact rescaling of the plus-one tree. Every normalized boundary statistic transfers, while 1 and 187 are outside it. This kills even a proposed separator using the full normalized spectrum. |
| $5x+1$ | [C] Period 7 at both 13 and 17. [P] Binary coding survives. The sign of $1-\frac12\log_2 5$ prevents the shrinking-block argument, and $2-\log_2 5$ gives the wrong flux direction. No integer escape is assumed. |
| Carry-free $\mathbb F_2[t]$ | [C] With masks $1,13,31,35$ the ten-bit tests each realize 1,024 addresses. Among starts 1 through 63 the sets of least cycle masks are respectively $\{1\},\{1,13\},\{1,31\},\{1,7,13,35\}$. [P] On odd masks use $(x\mathbin{\mathrm{xor}}(2x)\mathbin{\mathrm{xor}}b)\gg1$, on even masks shift right. Odd leading digit of $1+t$ gives the local permutation by lifting. Neither real interval counting with integer carries nor the positive length correction in (7) is available. |
| Bounded offsets | [P][C] The two rays of §6 preserve every fixed-time limiting parity histogram. Up to a fixed date $t$, only $O_t(\log X)$ starts can have a first edit by preimage counting through ordinary prefixes. Both maps have explicit escape. Even these sparse changes can materially alter the sampled cone masses. |

[P] The exact positive offset enters the defect sign in (7), the specific inverse congruences and the successful seed attachment. A bounded sign change leaves the small-error size argument in many of those steps intact. None of these lines supplies simultaneous separation against all five controls. The permanent results are retained and the global implication fails Gate 0.

## 15. Theorem M audit

[R: M] The row names follow the meta-barrier catalogue: Theorem M and F0–F8 ([wave 60 autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md)), F9 ([wave 82 autopsy](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md)), F10 ([wave 99A autopsy](../autopsies/wave99a-theorem-m-inversion-and-f10.md)), F11-NF (Dossier #19 §11) and F-REC/F-LOC (Dossier #21 §12). [P] Each entry addresses the attempted inference to global termination or uniqueness, without attributing a general impossibility result to a more restricted argument.

| Row | Disposition |
|---|---|
| F0 | [P] Reject a universal piecewise-affine convergence principle. The invariant row and plane are integral counterexamples. |
| F1 | [P] Reject separation by closed local data. Both scalar signs have conjugate local codes and each quaternion system realizes all addresses. |
| F2 | [P] Reject stability of the global inference under sparse changes. Fixed-time counts survive the two escaping edits. Full cone probabilities need not be stable. |
| F3 | [P] The explicit steering rule uses offsets 1 and 7 alone. Any argument valid for all such bounded choices fails to force boundedness. |
| F4 | [P] A typical ray is sampled conditional on success. The missing scalar $p$ survives even an exact-dimensional result. The converse using positivity is recorded in §14. |
| F5a | [P] Every quaternion word solves its rational return equation. Lattice membership is an additional filter. |
| F5b | [P] The bound in §10 depends explicitly on piece count. It does not pass to unbounded digit changes. |
| F6 | [P] Requiring all integers in the union of the spheres already asks for the conjecture. The record equivalences concern successful starts alone. |
| F7 | [P] The signed error controls sums and antichains. Cancellation in the flux cannot be converted into a pointwise no-exception statement. |
| F8 | [P] Full address capacity coexists with escape. The Shannon exponent does not fix a collision exponent. |
| F9 | [P] Finite digits do not certify an integral lift of a periodic point. Clearing denominators and checking actual lattice membership is essential. |
| F10 | [P] The identical normalized 5-subtree forgets every other attachment. The census exhibits the missing basins explicitly. |
| F-REC | [P] Independent starts justify powers of masses. Two related dilations of one start do not. Two-sided slopes at fixed counts also repeat the same determinant record. |
| F-LOC | [P] Local word laws persist in the escaping models. Terminal labels and entry to a specific plane are global observables. |
| F11-NF | [P] The left balanced example kills the weaker shared package of compact directions, isometric coding, negative mean and period separation. It has four residues and a split matrix algebra at 3. It does not instantiate the stronger cyclic unramified number-field package. |

## 16. Elimination filter and open gaps

| Proposal | Verdict and load-bearing issue |
|---|---|
| Even starts imply half-weight children | [P] Killed by the cut equations and the witness $v=8,n=5$. |
| Forward typicality alone determines the terminal law | [P] Insufficient. The antichain bound plus block tiling repairs the argument and proves (6). |
| Clock entropy fixes the pair rate | [P][R] Killed by (14). The strict separation is exponential. |
| Collision decay solves reachability | [P] Killed by rescaling into a proper basin. |
| Left and right order affects all singular values | [P] Killed by exact similarity. Order survives in the return determinant. |
| Negative top drift suffices for integers | [P] Killed by the invariant quaternion plane. |
| Matveev and a fixed circuit budget | [P][R] Retained with the explicit run qualifications of §10. |
| G1. Fixed-root spectrum | [H] Control the upper counts of high-odd-frequency words at the positive root, including the last populated frequency. This would evaluate (12) under the hypothesis of §5.1. Subunit $q$ also requires control of bottlenecks deeper in each cone. |
| G2. Worst successful records | [H] A logarithmic bound decides exponential decay. Even a subpolynomial bound suffices for all polynomial moments. Neither follows here from the typical law. |
| G3. Exceptional dynamics | [H] Exclude or exhibit unbounded switching on mixed cycles outside Theorem 116.4 and resolve the large-cutoff trajectories. These questions carry no established transfer to $p=1$. |

[P] Degeneracy checks include the deleted edge, bare rays, sample leaves at depth below $k$, pure runs, zero, the determinant convention, and the distinction between the ideal generated on one side and on both. No positive-integer exclusion is obtained at $2^{71}$ or any other frontier floor.

## 17. Bounded exact replay

[C] The Stage-1 bundle consists of C and Python sources for: the genealogy enumerator and its reduction check; the independent inverse enumeration; the quaternion census, partitioned by the first doubled coordinate, with cycle replay and the 68-start continuation; the matrix census; the proof script (rational bounds of §5, control cycles, return determinants, coding, split-prime orders); the Lyapunov certificate; and an assembler that regenerates every table in this text and compares it with saved SHA-256 digests. Each compiler, compiled program and Python job runs separately under `ulimit -v 240000` and `timeout 12s`.

[P][C] All code for mathematical claims uses integer arithmetic. In the entropy and projective tables, a positive integer $a$ is reduced to $a/2^e\in[1,2)$ with $z=(a-2^e)/(a+2^e)$; the normalising $\ln 2$ uses $z=1/3$. Evaluate $2\sum_{i=0}^{n-1}z^{2i+1}/(2i+1)$ with downward fixed-point products at scale $P$. The tail is at most $3(1/3)^{2n+1}$. The first ratio error is $\le1/P$, the squared ratio error $\le2/P$, and successive power errors are at most $4/P$ by contraction by $1/9$. Hence the log error is at most $10n/P$ plus the tail. Dividing by $\ln2>1/2$ and allowing one final truncation gives an error below $2^{-75}$ bits at both $(n,P)=(36,2^{100})$ and $(35,2^{90})$. The weighted averages and the displayed integer outward margins cover these errors. The comparisons $609/1000<p_c<610/1000$ and $15849/10000<\lambda<8/5$ use the signs of $b^b-a^a(b-a)^{b-a}3^a$ and comparisons of powers of 2 and 3.

## 18. Errata absorbed (Stage-2 referee)

| ID | Class | Location | Correction |
|---|---|---|---|
| E1 | Repairable | Inputs, (3), Theorem 115.2, all statements normalised by $p$ | Stage 1 described a single inverse-count result as its only black box. In fact (3) is Dossier #12 Theorem 91.3 (7), positivity is Dossier #7 Theorem B with Dossier #8 Step C, and the merger input reaches the integers through Dossier #10 Theorem 10.2a. The full dependency map, tag inheritance and the inherited external-review flag are now stated in the header. |
| E2 | Repairable | §3 [R] paragraph, §15 | Stage-1 wave labels replaced by Dossier #19 Theorem 19.A (1) and §3.3, the meta-barrier autopsies, Dossier #19 §11 and Dossier #21 §12. Root 4 is recorded as meeting Dossier #19's non-looping requirement. |
| E3 | Repairable | §2, (5) | Gap order made explicit: gaps are listed backward from the endpoint. Read forward, $R=W_nx+B_n$ fails, e.g. $3\to5\to1$ gives $23/16$. The iid laws and all estimates are unchanged. |
| E4 | Repairable | §10 | Matveev needs nonzero exponents; the case $K=0$ is handled by $\lvert2^{-S}-1\rvert\ge\tfrac12$. (18) is unchanged. |
| M1 | Minor | Theorem 115.4, Corollary 115.5 | Convention $u(v)=+\infty$, $1/u(v)=0$ for $3\mid v$. |
| M2 | Minor | Abstract | "Entropy per edge" replaced by $H_k/k\to d$. |
| M3 | Minor | §2 | Range $1\le m\le n$ of Tao Proposition 1.14 and the projection step stated. |
| M4 | Minor | §11 | Literal $2^{40}$-rule split of the two-sided $k=2$ row recorded next to the continued row. |
| M5 | Minor | Appendix B | Stage-1 representative selection compared raw bytes rather than coordinates; an independent lexicographic recomputation confirms all 95 printed representatives. |
| M6 | Minor | Title, §17 | Internal labels and machine-specific paths removed; the replay is described generically. |
| M7 | Minor | Inputs, §14 | The merger corollary covers shifts divisible by $d_r$ only: $d_{\pm1}=1$, $d_5=5$. The $3x+5$ control is used only through exact rescaling. |
| M8 | Minor | §6 | Verification note only: the edited-map rows were reproduced exactly by two independent programs. |
| M9 | Minor | §5.1 | Switching point $1+\log_3(p_c/(1-p_c))=1.40368\ldots$ of (14) recorded. |

## 19. Stage-2 verification record

[C] The referee code was written from the definitions in this text, without reusing Stage-1 programs. Each job ran under `ulimit -v 240000` and `timeout 12s`.

| Block | Independent recomputation | Checks |
|---|---|---|
| Genealogy, five maps on $1..10^7$ | Memoised first-hit times, own depth-$\le40$ vertex table and aggregation; basins, periods, $B_X$, maximum depth, escape counts; every Appendix A row including the enclosure $L-1\le10^6\widehat H\le L+2$. A memo-free brute force confirmed the seed-1009 escape count. | 12 basin rows, 2 escape counts, 492/492 rows, 1 brute force |
| Inverse tree | Explicit cut-tree expansion to depth 40: the §6.1 table with 90-bit $Z$; exact rational brackets for $k\le12$; the depth-10 list; the loss identity for $k<40$. | 41 + 13 + 12 + 40 |
| Quaternion algebra | Exact rational quaternions: the identities of §7 and §9, the $\mathbb F_4$ homomorphism and kernel, the plane and witness (400 exact steps in both left models), the transverse multiplier, return norms, (16) on all 189 pairs with $1\le S\le18$, $0\le K\le S$; $M_2(\mathbb Z/3^r)$, $\operatorname{ord}\pi=8\cdot3^{r-1}$ for $r\le9$, primitive orbits for $r\le4$. Doubled-integer arithmetic: all 1,024 words and the prefix–valuation isometry in all six systems. | 56 + 12 |
| Quaternion census | Own stepping by the Hamilton product, own commutator plane test, true lexicographic representatives: the §11 table, all 95 Appendix B cycles, §11.1. The 68 two-sided $k=2$ exits were rerun at cutoff $2^{56}$ and close at $(-1,-1,1,-1)/2$ with peak 2,267,238,210,458 and latest repeat date 261. | 112 + 4 |
| Matrix census and exponents | All three modes on $[0,1000]^2$; the count of 100 starts above $2^{40}$; exhaustive word bounds at $n=4,10,14$ inside the printed outward intervals; Monte Carlo $\Lambda_2\approx-0.1006$, $\Lambda_3\approx0.3318$. | 29 + 1 + 6 |
| Constants and controls | Exact $p_c$ and $\lambda$ brackets; $2(1-\lambda p_c)=0.06923\ldots<0.07<d=0.20751\ldots$; the closed form of $F(q)$; the Matveev constant below $10^{10}$; cycles of the $3x\pm1$, $3x+5$ and $5x+1$ controls; the carry-free mask sets and addresses. | 24 |

[C] Total 857 checks, 857 passed. The Stage-1 replay separately reproduced all 22 digests and regenerated the text byte for byte. The three external inputs were checked in their primary texts: Tao p. 11; Petojević–Tamura p. 105; Integers 18 (2018) #A84 p. 3.


## Appendix A. All census levels [C]

[C] Columns follow §6. The final column gives exact MRCA counts at depths 0 through 39 and survival at 40.

    tag root k N V M a O L Q J
    1.0 1 0 10000000 1 10000000 1 0 0 100000000000000 19999999
    1.0 1 1 9999999 1 9999999 2 0 0 99999980000001 19999997
    1.0 1 2 9999998 1 9999998 4 0 0 99999960000004 19999995
    1.0 1 3 9999997 1 9999997 8 0 0 99999940000009 11647314223519
    1.0 1 4 9999996 2 9379077 5 9379077 335694 88352625776490 432678366
    1.0 1 5 9999994 3 9379054 10 9379098 335738 88352193098124 43594109
    1.0 1 6 9999991 4 9379053 20 9379114 335767 88352149504015 43974536564128
    1.0 1 7 9999987 5 4755827 13 14134937 1273534 44377612939887 182174494105
    1.0 1 8 9999982 6 4755826 26 14372573 1333133 44195438445782 1967724351486
    1.0 1 9 9999976 8 4605521 17 23537347 1478039 42227714094296 1916784517980
    1.0 1 10 9999968 12 4503488 35 33067519 1639401 40310929576316 11173544787148
    1.0 1 11 9999956 18 4334811 23 39671221 2192339 29137384789168 64074968346
    1.0 1 12 9999938 24 4334790 46 39866754 2228121 29073309820822 770847776956
    1.0 1 13 9999914 31 4334789 92 42422537 2350177 28302462043866 3915554947183
    1.0 1 14 9999883 39 4118144 61 48637611 2688446 24386907096683 571209636985
    1.0 1 15 9999844 50 4118143 122 50830506 2799957 23815697459698 1076327599610
    1.0 1 16 9999794 68 4118125 244 52409769 2993973 22739369860088 1050980332894
    1.0 1 17 9999726 91 4118124 488 54706212 3192159 21688389527194 349077856823
    1.0 1 18 9999635 120 4085557 325 60839560 3275744 21339311670371 1057295394792
    1.0 1 19 9999515 159 4085556 650 64615943 3529457 20282016275579 1156454257833
    1.0 1 20 9999356 211 4072739 433 70330552 3787634 19125562017746 60510427073
    1.0 1 21 9999145 282 4072738 866 72720722 3859965 19065051590673 478737502658
    1.0 1 22 9998863 381 4058890 577 79677120 4050592 18586314088015 207909288969
    1.0 1 23 9998482 505 4058889 1154 81248940 4216239 18378404799046 1210555892811
    1.0 1 24 9997977 664 3935384 2308 82543218 4429556 17167848906235 350648862846
    1.0 1 25 9997313 878 3935383 4616 85124866 4598497 16817200043389 81065470295
    1.0 1 26 9996440 1176 3934725 3077 92347620 4744876 16736134573094 264896738136
    1.0 1 27 9995266 1547 3933882 2051 99362208 4936491 16471237834958 146889835451
    1.0 1 28 9993737 2059 3932616 1367 105984972 5099842 16324347999507 131165373122
    1.0 1 29 9991681 2631 3927092 911 113044637 5243159 16193182626385 1934925310482
    1.0 1 30 9989075 3319 3671680 1822 115807079 5504674 14258257315903 84483163223
    1.0 1 31 9985902 4376 3671679 3644 118894804 5665475 14173774152680 55728934935
    1.0 1 32 9981561 5307 3670622 2429 124727945 5776438 14118045217745 90484062177
    1.0 1 33 9976424 6433 3669386 1619 131661252 5931459 14027561155568 39421693661
    1.0 1 34 9970621 8390 3667145 1079 137864536 6054419 13988139461907 65129433049
    1.0 1 35 9962452 9782 3664588 719 144652509 6187690 13923010028858 130838769261
    1.0 1 36 9953491 12253 3655042 479 150984327 6332700 13792171259597 253466925234
    1.0 1 37 9942145 14429 3623630 319 157428369 6476087 13538704334363 31437756469
    1.0 1 38 9928532 16403 3623629 638 160326663 6589377 13507266577894 281893889550
    1.0 1 39 9914652 21129 3591119 425 167146487 6750346 13225372688344 1113158567478
    1.0 1 40 9894202 22291 3430986 283 173178146 6927615 12112214120866 12112214120866
    -1.0 1 0 3273791 1 3273791 1 0 0 10717707511681 6547581
    -1.0 1 1 3273790 1 3273790 2 0 0 10717700964100 6547579
    -1.0 1 2 3273789 1 3273789 4 0 0 10717694416521 150593281
    -1.0 1 3 3273788 2 3273766 8 22 126 10717543823240 6547574
    -1.0 1 4 3273786 2 3273765 16 21 122 10717537275666 5176353039256
    -1.0 1 5 3273784 3 1938891 32 1334893 975412 5541184236410 6547565
    -1.0 1 6 3273781 3 1938890 64 1334891 975408 5541177688845 204836122539
    -1.0 1 7 3273778 5 1884559 43 3219468 1084702 5336341566306 606678929791
    -1.0 1 8 3273773 6 1706840 86 3397181 1344119 4729662636515 648440392264
    -1.0 1 9 3273767 8 1706839 172 4412809 1667762 4081222244251 68406406878
    -1.0 1 10 3273759 10 1686562 115 6099379 1716317 4012815837373 1476818319212
    -1.0 1 11 3273749 14 983356 79 8204839 2313392 2535997518161 226144670558
    -1.0 1 12 3273735 18 925019 460 9430981 2562704 2309852847603 215591002616
    -1.0 1 13 3273717 25 919013 307 10956483 2772848 2094261844987 108678257341
    -1.0 1 14 3273692 34 910813 205 12893115 2920847 1985583587646 112502497680
    -1.0 1 15 3273658 45 864175 410 13301778 3099755 1873081089966 356178309245
    -1.0 1 16 3273613 57 864174 820 14349453 3443477 1516902780721 28810181099
    -1.0 1 17 3273556 75 856409 547 15648143 3573583 1488092599622 321264220537
    -1.0 1 18 3273481 100 641696 365 18006981 3953204 1166828379085 179746163672
    -1.0 1 19 3273381 137 641695 730 19251625 4268211 987082215413 29428330349
    -1.0 1 20 3273244 186 636346 487 20931132 4392143 957653885064 158551283058
    -1.0 1 21 3273058 249 578278 325 22925472 4709609 799102602006 51071519609
    -1.0 1 22 3272809 327 560974 217 24415765 4911740 748031082397 61413202471
    -1.0 1 23 3272482 430 544365 145 26385428 5142519 686617879926 112991959456
    -1.0 1 24 3272052 572 500515 97 28386835 5471339 573625920470 173019378505
    -1.0 1 25 3271481 764 315205 1742 29347940 5867507 400606541965 12853155469
    -1.0 1 26 3270722 1022 315204 3484 30103560 6003182 387753386496 33015427665
    -1.0 1 27 3269701 1337 313916 2323 31645247 6217780 354737958831 60588050435
    -1.0 1 28 3268380 1738 311532 1549 33089710 6524017 294149908396 24382551218
    -1.0 1 29 3266684 2242 306366 1033 34451050 6730091 269767357178 54678500894
    -1.0 1 30 3264468 2807 226291 2066 35731045 6995523 215088856284 14087814883
    -1.0 1 31 3261803 3700 226290 4132 37126114 7189988 201001041401 17902749458
    -1.0 1 32 3258141 4402 225368 2755 39054450 7428481 183098291943 12641638728
    -1.0 1 33 3253881 5242 224557 1837 40466020 7603486 170456653215 14935923869
    -1.0 1 34 3249180 6850 223272 1225 42070299 7812451 155520729346 14843587206
    -1.0 1 35 3242490 7715 221066 817 43724668 8014177 140677142140 17306839697
    -1.0 1 36 3235335 8882 196656 545 45039582 8218261 123370302443 5436731955
    -1.0 1 37 3228106 11335 196655 1090 46407107 8381497 117933570488 9329414180
    -1.0 1 38 3217468 12599 187937 727 47900980 8547258 108604156308 25753114336
    -1.0 1 39 3207028 16140 118807 1454 49331054 8778925 82851041972 3676304904
    -1.0 1 40 3191420 16488 118806 2908 50480900 8888415 79174737068 79174737068
    -1.0 5 0 3244985 1 3244985 5 0 0 10529927650225 6489969
    -1.0 5 1 3244984 1 3244984 10 0 0 10529921160256 3016727025551
    -1.0 5 2 3244983 2 2682736 7 2682736 665123 7513194134705 6489964
    -1.0 5 3 3244981 2 2682735 14 2682735 665123 7513187644741 27854548
    -1.0 5 4 3244979 3 2682734 28 2682753 665218 7513159790193 2783421714195
    -1.0 5 5 3244976 4 1979768 19 4662519 1351235 4729738075998 1939812728448
    -1.0 5 6 3244972 6 1288193 13 6233094 2093991 2789925347550 85899140
    -1.0 5 7 3244966 8 1288171 26 6233125 2094189 2789839448410 22713766704
    -1.0 5 8 3244958 11 1288170 52 6751145 2161706 2767125681706 518387979309
    -1.0 5 9 3244947 14 1141644 35 8066422 2539365 2248737702397 239620021150
    -1.0 5 10 3244933 18 1141643 70 8381814 2803985 2009117681247 483632711278
    -1.0 5 11 3244915 24 873640 140 9554338 3139117 1525484969969 42111464890
    -1.0 5 12 3244891 32 873639 280 10923743 3239026 1483373505079 86794504036
    -1.0 5 13 3244859 43 835901 187 12740111 3404315 1396579001043 138705716353
    -1.0 5 14 3244816 58 783787 125 14927031 3682991 1257873284690 47296279476
    -1.0 5 15 3244758 79 783786 250 16446043 3821195 1210577005214 248965650491
    -1.0 5 16 3244679 107 659174 167 18654189 4190164 961611354723 34345217365
    -1.0 5 17 3244572 140 659173 334 19473091 4380242 927266137358 52581374732
    -1.0 5 18 3244432 184 645772 223 21650864 4548161 874684762626 124115028638
    -1.0 5 19 3244248 249 560428 149 23597863 4856920 750569733988 91310133345
    -1.0 5 20 3243999 332 560427 298 24778470 5098704 659259600643 44318990066
    -1.0 5 21 3243667 443 531172 199 26367482 5292843 614940610577 50187079534
    -1.0 5 22 3243225 590 504720 133 27997456 5527275 564753531043 59790111614
    -1.0 5 23 3242635 779 452243 89 29197732 5773021 504963419429 71186772800
    -1.0 5 24 3241859 1043 452242 178 30296470 6054325 433776646629 124408942256
    -1.0 5 25 3240817 1356 259216 356 31635872 6375479 309367704373 9926191689
    -1.0 5 26 3239470 1738 259215 712 33241443 6566131 299441512684 21453045543
    -1.0 5 27 3237791 2302 254672 475 34808665 6776678 277988467141 36055078913
    -1.0 5 28 3235506 2829 241313 2665 36381502 7028505 241933388228 25378849198
    -1.0 5 29 3232752 3466 238777 1777 37856524 7270548 216554539030 8292546519
    -1.0 5 30 3229575 4529 238762 3554 39043207 7443878 208261992511 17271215481
    -1.0 5 31 3225136 5340 238761 7108 40285298 7642972 190990777030 26070085569
    -1.0 5 32 3220183 6627 194338 4739 41838769 7866753 164920691461 12699241768
    -1.0 5 33 3214055 7973 194337 9478 43179994 8069688 152221449693 10089491299
    -1.0 5 34 3206442 9106 193903 6319 44694519 8241228 142131958394 7348167598
    -1.0 5 35 3198598 11792 193214 4213 46194896 8395167 134783790796 4321241841
    -1.0 5 36 3187107 12529 192494 2809 47754437 8533219 130462548955 8622823948
    -1.0 5 37 3175509 13853 190759 1873 49292282 8685930 121839725007 13812094605
    -1.0 5 38 3164372 17707 186296 1249 50843523 8869063 108027630402 8640175941
    -1.0 5 39 3147527 18022 167736 2498 52092704 8982366 99387454461 6256894083
    -1.0 5 40 3131696 19592 167735 4996 53494882 9099232 93130560378 93130560378
    -1.0 17 0 3481224 1 3481224 17 0 0 12118920538176 6962447
    -1.0 17 1 3481223 1 3481223 34 0 0 12118913575729 2763976431615
    -1.0 17 2 3481222 2 3024255 68 456967 560901 9354937144114 6962442
    -1.0 17 3 3481220 2 3024254 136 456966 560901 9354930181672 213080981930
    -1.0 17 4 3481218 4 3002748 91 3789395 725891 9141849199742 336591464980
    -1.0 17 5 3481214 6 2945616 61 6735026 843226 8805257734762 3856530198266
    -1.0 17 6 3481208 9 1963626 122 7717038 1620383 4948727536496 44596703741
    -1.0 17 7 3481199 11 1963625 244 7812048 1702469 4904130832755 234692980003
    -1.0 17 8 3481188 15 1918862 163 10795256 1877344 4669437852752 278065550249
    -1.0 17 9 3481173 20 1872709 109 13812971 2087673 4391372302503 644126588890
    -1.0 17 10 3481153 29 1805878 73 16462717 2520490 3747245713613 211907817657
    -1.0 17 11 3481124 39 1747987 49 18387471 2695084 3535337895956 4753362293
    -1.0 17 12 3481085 52 1747967 98 18621134 2732349 3530584533663 113612499770
    -1.0 17 13 3481033 69 1747966 196 19463944 2940414 3416972033893 1539966401611
    -1.0 17 14 3480964 92 903643 392 20816518 3527135 1877005632282 8664972272
    -1.0 17 15 3480872 119 903642 784 20998876 3604669 1868340660010 182732146631
    -1.0 17 16 3480753 159 899731 523 23629983 3877431 1685608513379 36493412503
    -1.0 17 17 3480594 209 883666 349 24926106 4002723 1649115100876 235886059835
    -1.0 17 18 3480385 281 777443 233 26707427 4320759 1413229041041 22816514929
    -1.0 17 19 3480104 379 777442 466 28255872 4432861 1390412526112 179144025831
    -1.0 17 20 3479725 510 760123 934 30215771 4731678 1211268500281 32578777547
    -1.0 17 21 3479216 673 749548 1868 30933506 4882397 1178689722734 16847052266
    -1.0 17 22 3478548 892 749547 3736 32227816 5013065 1161842670468 93721934573
    -1.0 17 23 3477657 1150 747395 2491 34544938 5282215 1068120735895 376479665246
    -1.0 17 24 3476517 1469 500001 554 35829123 5757347 691641070649 3844076616
    -1.0 17 25 3475107 1940 500000 1108 36786873 5851562 687796994033 33925842745
    -1.0 17 26 3473190 2437 497473 739 39056615 6056457 653871151288 16023854363
    -1.0 17 27 3470875 3210 493879 4429 41367178 6215545 637847296925 102835659513
    -1.0 17 28 3467696 3810 493072 2953 43307840 6480546 535011637412 19588888449
    -1.0 17 29 3464001 4539 487449 1969 44852725 6674795 515422748963 28389057564
    -1.0 17 30 3459917 5904 480525 1313 46619525 6840863 487033691399 65545229900
    -1.0 17 31 3454137 6639 480524 2626 48095387 7087033 421488461499 13685585918
    -1.0 17 32 3447923 7602 472482 1751 49560396 7239345 407802875581 15103803740
    -1.0 17 33 3441573 9771 472481 3502 50983405 7410243 392699071841 7804837447
    -1.0 17 34 3432240 10508 470100 2335 52688531 7523125 384894234394 12787767818
    -1.0 17 35 3422972 12106 470086 4670 53985242 7669067 372106466576 7879772789
    -1.0 17 36 3413095 14565 470085 9340 55058505 7807124 364226693787 7452692157
    -1.0 17 37 3399746 15716 468740 6227 56774942 7912351 356774001630 7168409115
    -1.0 17 38 3387411 19930 468739 12454 57898656 8032983 349605592515 8122124038
    -1.0 17 39 3368403 19562 466220 8303 59743878 8115331 341483468477 4229381654
    -1.0 17 40 3351169 20681 466219 16606 60929055 8194096 337254086823 337254086823
    5.0 1 0 1403521 1 1403521 1 0 0 1969871197441 2807041
    5.0 1 1 1403520 1 1403520 2 0 1 1969868390400 2807039
    5.0 1 2 1403519 1 1403519 4 0 2 1969865583361 2807037
    5.0 1 3 1403518 1 1403518 8 0 3 1969862776324 2807035
    5.0 1 4 1403517 1 1403517 16 0 4 1969859969289 61753823
    5.0 1 5 1403516 2 1403495 32 21 266 1969798215466 2807030
    5.0 1 6 1403514 2 1403494 64 20 257 1969795408436 671133245270
    5.0 1 7 1403512 3 1097831 41 1097850 756337 1298662163166 2807021
    5.0 1 8 1403509 3 1097830 82 1097848 756327 1298659356145 515971139751
    5.0 1 9 1403506 5 786508 53 2138324 1572017 782688216394 11441375
    5.0 1 10 1403501 6 786507 106 2138336 1572188 782676775019 17041756516
    5.0 1 11 1403495 9 786488 212 2419421 1674556 765635018503 38492050721
    5.0 1 12 1403486 11 786487 424 2507702 1907364 727142967782 102085916995
    5.0 1 13 1403475 14 716096 281 3255319 2186597 625057050787 4559205442
    5.0 1 14 1403461 18 716095 562 3691318 2237375 620497845345 46917221524
    5.0 1 15 1403443 25 701048 373 4900456 2543176 573580623821 11245408689
    5.0 1 16 1403418 33 694308 247 5755412 2650465 562335215132 33718620083
    5.0 1 17 1403385 46 680052 163 6865027 2902615 528616595049 114919056598
    5.0 1 18 1403339 63 585448 326 7321107 3292867 413697538451 13168781291
    5.0 1 19 1403276 85 585447 652 7733739 3482907 400528757160 6000639351
    5.0 1 20 1403191 110 581637 433 8410591 3590091 394528117809 172545049686
    5.0 1 21 1403081 144 329635 866 9022691 4141936 221983068123 4850502912
    5.0 1 22 1402937 190 329634 1732 9380834 4285910 217132565211 11028589894
    5.0 1 23 1402747 256 325757 1153 10018634 4463028 206103975317 41151954254
    5.0 1 24 1402491 342 251983 2296 10643063 4784368 164952021063 5539297088
    5.0 1 25 1402149 453 248169 1534 10995244 4952698 159412723975 2656390277
    5.0 1 26 1401700 604 246733 9184 11724359 5075800 156756333698 3872617993
    5.0 1 27 1401097 788 246307 6121 12780295 5231797 152883715705 18383088686
    5.0 1 28 1400323 1053 241853 4079 13648143 5540109 134500627019 17906769584
    5.0 1 29 1399271 1307 241852 8158 14166334 5793032 116593857435 2947210170
    5.0 1 30 1397979 1603 240016 5437 14821082 5932750 113646647265 6955087393
    5.0 1 31 1396476 2105 235341 3623 15642866 6141234 106691559872 18104326570
    5.0 1 32 1394392 2455 235340 7246 16120942 6432163 88587233302 3122039097
    5.0 1 33 1392035 2896 231334 4829 16749959 6560658 85465194205 3345577248
    5.0 1 34 1389521 3740 231333 9658 17351107 6730854 82119616957 3937287119
    5.0 1 35 1385914 4170 226708 6437 18156163 6909071 78182329838 2812437204
    5.0 1 36 1382190 5068 226707 12874 18638064 7060917 75369892634 5918543073
    5.0 1 37 1377661 5874 226422 8581 19360083 7263889 69451349561 1309635469
    5.0 1 38 1372190 6465 226101 5719 19983298 7376456 68141714092 3177575022
    5.0 1 39 1366958 8272 222474 3811 20725095 7549890 64964139070 2970808449
    5.0 1 40 1359013 8300 221658 2539 21408723 7692985 61993330621 61993330621
    5.0 5 0 2000000 1 2000000 5 0 0 4000000000000 3999999
    5.0 5 1 1999999 1 1999999 10 0 0 3999996000001 3999997
    5.0 5 2 1999998 1 1999998 20 0 1 3999992000004 3999995
    5.0 5 3 1999997 1 1999997 40 0 2 3999988000009 466238974689
    5.0 5 4 1999996 2 1875714 25 1875714 335888 3533749025320 79027710
    5.0 5 5 1999994 3 1875693 50 1875733 336067 3533669997610 8224927
    5.0 5 6 1999991 4 1875692 100 1875747 336180 3533661772683 1758814317606
    5.0 5 7 1999987 5 950053 65 2825796 1273895 1774847455077 7295123729
    5.0 5 8 1999982 6 950052 130 2873270 1333494 1767552331348 78973598854
    5.0 5 9 1999976 8 919880 85 4705927 1478823 1688578732494 76545244296
    5.0 5 10 1999968 12 901672 175 6611838 1639924 1612033488198 445824793638
    5.0 5 11 1999956 18 867960 115 7932809 2192450 1166208694560 2595771834
    5.0 5 12 1999938 24 867941 230 7972086 2228527 1163612922726 30793600424
    5.0 5 13 1999914 31 867940 460 8482815 2350581 1132819322302 157005300719
    5.0 5 14 1999883 39 824376 305 9726197 2689120 975814021583 22383434043
    5.0 5 15 1999844 50 824375 610 10164739 2799276 953430587540 42826315922
    5.0 5 16 1999794 68 824359 1220 10480646 2992765 910604271618 42148904904
    5.0 5 17 1999726 91 824358 2440 10938314 3191143 868455366714 13758335889
    5.0 5 18 1999635 120 817977 1625 12165741 3274505 854697030825 42416174218
    5.0 5 19 1999515 159 817976 3250 12920532 3528245 812280856607 45981612249
    5.0 5 20 1999356 211 815465 2165 14063622 3785571 766299244358 2400954605
    5.0 5 21 1999145 282 815464 4330 14541202 3857315 763898289753 19233540355
    5.0 5 22 1998864 380 812652 2885 15930438 4047148 744664749398 8281612516
    5.0 5 23 1998484 498 812651 5770 16243254 4211494 736383136882 48366948386
    5.0 5 24 1997990 654 788035 11540 16500258 4422747 688016188496 13951988193
    5.0 5 25 1997337 839 788034 23080 17011797 4588229 674064200303 3270756446
    5.0 5 26 1996505 1068 787887 15385 18452184 4730861 670793443857 10573337955
    5.0 5 27 1995478 1419 787713 10255 19850645 4917972 660220105902 5854251057
    5.0 5 28 1994067 1728 787452 6835 21168040 5073870 654365854845 5402692141
    5.0 5 29 1992396 2117 786250 4555 22569983 5208628 648963162704 76795021276
    5.0 5 30 1990484 2733 735677 9110 23109014 5460843 572168141428 3352564979
    5.0 5 31 1987843 3220 735676 18220 23707478 5606007 568815576449 2205744393
    5.0 5 32 1984976 4185 735473 12145 24853355 5702476 566609832056 3623353582
    5.0 5 33 1980884 4591 735227 8095 26209478 5832928 562986478474 1577670883
    5.0 5 34 1976593 5174 734769 5395 27415715 5930310 561408807591 2580316643
    5.0 5 35 1972302 6655 734280 3595 28737909 6044658 558828490948 5221269101
    5.0 5 36 1965921 6989 732377 2395 29948972 6151005 553607221847 9981816177
    5.0 5 37 1959722 7942 726216 1595 31183740 6262460 543625405670 1241630941
    5.0 5 38 1953437 9660 726215 3190 31706543 6347500 542383774729 11457405860
    5.0 5 39 1944575 10118 719597 2125 32984435 6456269 530926368869 44322001101
    5.0 5 40 1936572 12386 687795 1415 34119500 6604296 486604367768 486604367768
    5.0 19 0 4976195 1 4976195 19 0 0 24762516678025 4001508530085
    5.0 19 1 4976194 2 4535016 11 4535016 431973 20761008147940 9952386
    5.0 19 2 4976192 2 4535015 22 4535015 431973 20760998195554 1945025109164
    5.0 19 3 4976190 4 4312408 13 9258061 721611 18815973086390 9174275007636
    5.0 19 4 4976186 6 2469385 7 12011210 1648587 9641698078754 127593998
    5.0 19 5 4976180 9 2469362 14 12011257 1648759 9641570484756 84299323
    5.0 19 6 4976171 11 2469361 28 12011277 1648863 9641486185433 1523010675853
    5.0 19 7 4976160 15 2111464 56 12410814 1976046 8118475509580 361495293361
    5.0 19 8 4976145 17 2111463 112 14256571 2107535 7756980216219 280121820027
    5.0 19 9 4976128 24 2053605 73 16667910 2250271 7476858396192 1114596228422
    5.0 19 10 4976104 31 1753284 146 18983349 2555097 6362262167770 1457402537317
    5.0 19 11 4976073 42 1753283 292 20083853 2981161 4904859630453 72333238830
    5.0 19 12 4976031 54 1744138 193 22328999 3064698 4832526391623 102497473742
    5.0 19 13 4975977 76 1725956 127 26413052 3188625 4730028917881 762179683108
    5.0 19 14 4975901 99 1498441 83 30071359 3511396 3967849234773 121309036703
    5.0 19 15 4975802 132 1498440 166 32152207 3668570 3846540198070 481071025652
    5.0 19 16 4975670 175 1447897 109 35745365 4022120 3365469172418 691477037007
    5.0 19 17 4975495 236 1256622 218 37490610 4395317 2673992135411 177557598968
    5.0 19 18 4975259 315 1256621 436 38914279 4573185 2496434536443 94840286925
    5.0 19 19 4974944 425 1244517 289 41139375 4759863 2401594249518 518948359547
    5.0 19 20 4974519 564 1122505 191 43966640 5174073 1882645889971 36129519133
    5.0 19 21 4973956 740 1122504 382 45019404 5336131 1846516370838 228170421427
    5.0 19 22 4973221 981 1098899 253 47790889 5613949 1618345949411 156840324342
    5.0 19 23 4972241 1269 1043647 167 50498762 5865268 1461505625069 42998651289
    5.0 19 24 4970982 1635 1043646 334 52293782 6063596 1418506973780 76335556010
    5.0 19 25 4969400 2169 1011071 221 54976956 6225265 1342171417770 32681706772
    5.0 19 26 4967248 2693 1011070 442 56462478 6417027 1309489710998 180694054422
    5.0 19 27 4964652 3427 945011 293 59002045 6702965 1128795656576 14190230540
    5.0 19 28 4961390 4243 945010 586 60594318 6864066 1114605426036 108806323428
    5.0 19 29 4957300 5121 902399 389 63565163 7121412 1005799102608 25306051071
    5.0 19 30 4952665 6589 902398 778 65341820 7315866 980493051537 16062605629
    5.0 19 31 4946244 7483 898279 517 68007370 7465414 964430445908 30965283279
    5.0 19 32 4939357 9052 889595 343 70697608 7645454 933465162629 120469426001
    5.0 19 33 4931252 11055 820646 227 73210898 7865894 812995736628 10942862333
    5.0 19 34 4920843 12521 820645 454 75036202 8006341 802052874295 25615482546
    5.0 19 35 4909799 14934 814721 301 77725472 8188789 776437391749 71426909671
    5.0 19 36 4896414 16822 774115 199 80188792 8373811 705010482078 88419650988
    5.0 19 37 4881512 19386 725714 131 82579369 8581152 616590831090 3867716903
    5.0 19 38 4865249 23076 725713 262 84232300 8695033 612723114187 258829557669
    5.0 19 39 4843838 23982 435399 173 86287330 8938274 353893556518 8753354244
    5.0 19 40 4824232 28322 435398 346 88049739 9076299 345140202274 345140202274
    5.0 23 0 924691 1 924691 23 0 0 855053445481 1849381
    5.0 23 1 924690 1 924690 46 0 1 855051596100 418863625919
    5.0 23 2 924689 2 528159 92 396530 985334 436187970181 1849376
    5.0 23 3 924687 2 528158 184 396529 985335 436186120805 84223084694
    5.0 23 4 924685 4 509370 121 1186427 1485831 351963036111 117180047566
    5.0 23 5 924681 5 333900 79 1520323 1997592 234782988545 18143565
    5.0 23 6 924676 8 333881 158 1520366 1998326 234764844980 38593016904
    5.0 23 7 924668 10 333880 316 1641119 2297638 196171828076 40199127664
    5.0 23 8 924658 14 266788 632 1804042 2662570 155972700412 7153686090
    5.0 23 9 924644 16 266787 1264 1827551 2770568 148819014322 12959060134
    5.0 23 10 924628 23 262599 841 2308349 3078369 135859954188 21603283209
    5.0 23 11 924605 30 245639 559 2806647 3394823 114256670979 23502299278
    5.0 23 12 924575 42 198637 1118 3140728 3733685 90754371701 2851881426
    5.0 23 13 924533 55 198636 2236 3572204 3865099 87902490275 3500394941
    5.0 23 14 924478 76 196593 1489 4096107 4036545 84402095334 6036905496
    5.0 23 15 924402 100 193347 991 4746927 4283849 78365189838 20569824258
    5.0 23 16 924302 132 143308 6106 5073817 4650138 57795365580 1213232966
    5.0 23 17 924170 175 142558 4069 5446435 4782771 56582132614 7476901341
    5.0 23 18 923995 237 123270 2711 5954972 5064493 49105231273 6044285823
    5.0 23 19 923758 315 123269 5422 6305291 5345676 43060945450 2077440206
    5.0 23 20 923444 420 122284 3613 6769774 5517354 40983505244 3821365166
    5.0 23 21 923024 546 121070 2407 7278915 5754725 37162140078 1972021577
    5.0 23 22 922481 706 119069 1603 7695378 5955088 35190118501 4274577710
    5.0 23 23 921793 938 114350 1067 8205772 6206042 30915540791 1848610710
    5.0 23 24 920861 1183 114349 2134 8450195 6385204 29066930081 2455855265
    5.0 23 25 919726 1564 106641 4268 8863202 6589191 26611074816 1511170483
    5.0 23 26 918173 1890 106640 8536 9300337 6792211 25099904333 2242486810
    5.0 23 27 916337 2258 104952 5689 9721288 7009043 22857417523 1209056377
    5.0 23 28 914292 2958 101319 3791 10179249 7182884 21648361146 1065862105
    5.0 23 29 911387 3347 101318 7582 10607040 7354016 20582499041 2037779660
    5.0 23 30 908267 3878 100970 5053 11049363 7545542 18544719381 687389178
    5.0 23 31 905053 4923 100178 3367 11473816 7702512 17857330203 4121549332
    5.0 23 32 900417 5437 80371 2243 11911541 7926353 13735780871 706521464
    5.0 23 33 895871 6864 80370 4486 12185926 8064248 13029259407 1196682551
    5.0 23 34 889398 7137 78095 2989 12583250 8189610 11832576856 1413315208
    5.0 23 35 882916 7702 69986 5978 12878159 8304805 10419261648 515119896
    5.0 23 36 877012 9766 69985 11956 13257155 8433894 9904141752 354934989
    5.0 23 37 867799 9520 69779 7969 13549344 8466802 9549206763 610199362
    5.0 23 38 859639 10000 69298 5311 13902848 8541905 8939007401 689577308
    5.0 23 39 852747 12436 65272 3539 14249517 8634689 8249430093 440901858
    5.0 23 40 841551 12302 65271 7078 14508157 8645425 7808528235 7808528235
    5.0 187 0 326513 1 326513 187 0 0 106610739169 11753855
    5.0 187 1 326512 2 326495 374 17 820 106598985314 653022
    5.0 187 2 326510 2 326494 748 16 785 106598332292 20568602030
    5.0 187 3 326508 3 291174 1496 35334 495112 86029730262 653013
    5.0 187 4 326505 3 291173 2992 35332 495071 86029077249 1251215283
    5.0 187 5 326502 5 289416 1993 356360 594790 84777861966 1520222511
    5.0 187 6 326497 7 287487 1327 666307 729927 83257639455 3977513485
    5.0 187 7 326490 11 280396 883 946732 877979 79280125970 16200185557
    5.0 187 8 326479 14 247695 587 1194431 1324654 63079940413 256039370
    5.0 187 9 326465 18 247694 1174 1207798 1404796 62823901043 7612466562
    5.0 187 10 326447 22 231459 781 1479756 1714109 55211434481 276598724
    5.0 187 11 326425 31 231443 1562 1526135 1801890 54934835757 289722437
    5.0 187 12 326394 41 231442 3124 1550119 1903494 54645113320 3691615835
    5.0 187 13 326353 54 223324 2081 1794411 2116944 50953497485 160872572
    5.0 187 14 326299 70 223323 4162 1828869 2205308 50792624913 851738950
    5.0 187 15 326229 95 221874 2773 2090560 2355993 49940885963 4399599509
    5.0 187 16 326134 125 211589 1847 2332746 2602017 45541286454 43792862
    5.0 187 17 326010 166 211588 3694 2387757 2657226 45497493592 451257332
    5.0 187 18 325844 213 210824 2461 2664097 2774441 45046236260 1017186188
    5.0 187 19 325632 268 208503 1639 2913228 2904367 44029050072 19035953938
    5.0 187 20 325376 355 141712 3278 3027385 3587282 24993096134 28100699
    5.0 187 21 325025 438 141711 6556 3081616 3642896 24964995435 534883355
    5.0 187 22 324614 580 140921 4369 3344191 3778015 24430112080 647556805
    5.0 187 23 324039 673 140271 2911 3590334 3930882 23782555275 866372634
    5.0 187 24 323387 782 139086 1939 3836280 4089392 22916182641 2033898264
    5.0 187 25 322699 1010 136589 1291 4062494 4352820 20882284377 1419122349
    5.0 187 26 321712 1085 133318 859 4281453 4578822 19463162028 1103055511
    5.0 187 27 320699 1210 129185 571 4455698 4726791 18360106517 1121930898
    5.0 187 28 319719 1554 124829 379 4619191 4878220 17238175619 3889006783
    5.0 187 29 318240 1600 107037 758 4686597 5175931 13349168836 43785674
    5.0 187 30 316856 1727 107036 1516 4726575 5223979 13305383162 1648825783
    5.0 187 31 315631 2157 101733 1009 4890224 5493638 11656557379 2637262952
    5.0 187 32 313701 2267 86697 671 5015275 5713053 9019294427 230966705
    5.0 187 33 312010 2867 86696 1342 5116230 5838416 8788327722 1553823786
    5.0 187 34 309324 2723 77539 893 5254810 6009482 7234503936 233366828
    5.0 187 35 307014 2794 77538 1786 5312553 6113801 7001137108 740384892
    5.0 187 36 305124 3462 73110 1189 5459238 6262530 6260752216 1716677383
    5.0 187 37 302007 3244 59217 2378 5534849 6434630 4544074833 101413046
    5.0 187 38 299477 3363 59216 4756 5600757 6508971 4442661787 181327735
    5.0 187 39 297490 4086 58395 3169 5718924 6607875 4261334052 1723108308
    5.0 187 40 294108 4105 31768 2111 5791102 6768114 2538225744 2538225744
    5.0 347 0 369080 1 369080 347 0 0 136220046400 738159
    5.0 347 1 369079 1 369079 694 0 3 136219308241 17099287967
    5.0 347 2 369078 2 344243 461 344243 355731 119120020274 738154
    5.0 347 3 369076 2 344242 922 344242 355728 119119282120 2769684370
    5.0 347 4 369074 4 340381 613 706180 476337 116349597750 14158124732
    5.0 347 5 369070 6 318516 407 1034239 851437 102191473018 1169098
    5.0 347 6 369064 9 318515 814 1034267 852403 102190303920 2369273285
    5.0 347 7 369055 12 314842 541 1369599 950909 99821030635 26176352178
    5.0 347 8 369043 17 266149 359 1657184 1574373 73644678457 28826645
    5.0 347 9 369026 21 266148 718 1667886 1591092 73615851812 497826983
    5.0 347 10 369005 30 266132 1436 1721810 1687770 73118024829 456294216
    5.0 347 11 368975 39 266131 2872 1782143 1793321 72661730613 3709262035
    5.0 347 12 368936 52 259011 1913 2065335 1947218 68952468578 633536112
    5.0 347 13 368884 70 259010 3826 2101984 2082320 68318932466 16221077028
    5.0 347 14 368814 95 222832 2549 2359446 2579466 52097855438 65647493
    5.0 347 15 368719 126 222831 5098 2397502 2627456 52032207945 449680367
    5.0 347 16 368594 167 222312 3397 2708137 2739034 51582527578 511407767
    5.0 347 17 368427 216 221364 2263 3008656 2844975 51071119811 721066759
    5.0 347 18 368212 275 220078 1507 3315389 2950691 50350053052 1013415303
    5.0 347 19 367949 364 218008 1003 3605069 3089567 49336637749 2892052086
    5.0 347 20 367589 445 211629 667 3892046 3295433 46444585663 16297211554
    5.0 347 21 367171 583 162383 443 4118118 3860420 30147374109 57872183
    5.0 347 22 366594 681 162382 886 4168149 3914380 30089501926 1297974069
    5.0 347 23 365941 796 159321 589 4413142 4058778 28791527857 3450556106
    5.0 347 24 365247 1035 149142 391 4693111 4363993 25340971751 8328214860
    5.0 347 25 364245 1123 113404 259 4889716 4765621 17012756891 922179129
    5.0 347 26 363222 1269 113387 518 4994656 4932160 16090577762 41248110
    5.0 347 27 362240 1615 113386 1036 5054150 5001897 16049329652 3005826501
    5.0 347 28 360749 1752 98974 689 5228559 5263091 13043503151 549045833
    5.0 347 29 359366 2226 98973 1378 5304068 5407204 12494457318 2531356044
    5.0 347 30 357250 2186 85743 917 5485041 5638934 9963101274 60213104
    5.0 347 31 355324 2288 85742 1834 5554117 5677558 9902888170 269269217
    5.0 347 32 353675 2862 85728 3668 5672788 5809285 9633618953 345369034
    5.0 347 33 351029 2730 85727 7336 5765823 5913172 9288249919 813921582
    5.0 347 34 348795 2863 82398 4889 5952979 6057335 8474328337 66178395
    5.0 347 35 346968 3528 82397 9778 6063582 6124212 8408149942 396448015
    5.0 347 36 343927 3574 81406 6517 6230770 6236674 8011701927 553858019
    5.0 347 37 341462 4430 79041 4343 6398577 6381992 7457843908 76392179
    5.0 347 38 337359 3984 79040 8686 6434284 6355750 7381451729 1525795459
    5.0 347 39 334048 4031 68886 5789 6594096 6533356 5855656270 227803974
    5.0 347 40 331412 4957 68885 11578 6659089 6620848 5627852296 5627852296
    1.109 1 0 6037021 1 6037021 1 0 0 36445622554441 12074041
    1.109 1 1 6037020 1 6037020 2 0 0 36445610480400 12074039
    1.109 1 2 6037019 1 6037019 4 0 0 36445598406361 12074037
    1.109 1 3 6037018 1 6037018 8 0 0 36445586332324 6725928382159
    1.109 1 4 6037017 2 5416098 5 5416098 477972 29719657950165 250381332
    1.109 1 5 6037015 3 5416075 10 5416119 478042 29719407568833 35668151
    1.109 1 6 6037012 4 5416074 20 5416135 478091 29719371900682 10141516650424
    1.109 1 7 6037008 5 4212267 13 9628398 1163756 19577855250258 182166568147
    1.109 1 8 6037003 6 4212266 26 9866034 1262480 19395688682111 1317927205174
    1.109 1 9 6036997 8 4068209 17 15074077 1472244 18077761476937 899742859006
    1.109 1 10 6036989 12 3972618 11 20708727 1665584 17178018617931 7603520426330
    1.109 1 11 6036977 18 2538303 22 23417320 2416185 9574498191601 63928062104
    1.109 1 12 6036959 24 2538302 44 23612853 2475449 9510570129497 770117719252
    1.109 1 13 6036935 31 2382930 29 26168223 2677063 8740452410245 2429039298691
    1.109 1 14 6036904 39 1791402 19 28902517 3147178 6311413111554 420696206379
    1.109 1 15 6036865 50 1791401 38 30613474 3320374 5890716905175 1072825809944
    1.109 1 16 6036815 68 1449641 76 32186228 3636782 4817891095231 707024743040
    1.109 1 17 6036747 91 1449640 152 34006981 3933712 4110866352191 125674590231
    1.109 1 18 6036656 120 1426495 101 36653301 4056969 3985191761960 1032411884008
    1.109 1 19 6036536 159 975888 67 39892480 4462747 2952779877952 530643817483
    1.109 1 20 6036377 211 975887 134 41930232 4805961 2422136060469 60019108525
    1.109 1 21 6036166 281 953289 89 44252793 4922517 2362116951944 371401296963
    1.109 1 22 6035885 379 763281 59 47537953 5218967 1990715654981 176735745359
    1.109 1 23 6035506 503 763262 118 49109419 5485970 1813979909622 274214133601
    1.109 1 24 6035003 660 763261 236 50341855 5753654 1539765776021 220193713888
    1.109 1 25 6034343 872 629597 157 52660542 5977111 1319572062133 56875092635
    1.109 1 26 6033476 1167 629596 314 55977943 6198129 1262696969498 257031909847
    1.109 1 27 6032311 1536 514464 2051 59311074 6511034 1005665059651 99952646938
    1.109 1 28 6030793 2044 513198 1367 62063336 6746050 905712412713 53953889883
    1.109 1 29 6028752 2612 507674 911 65429633 6959660 851758522830 184071752493
    1.109 1 30 6026165 3292 322176 191 67945552 7241130 667686770337 67972041386
    1.109 1 31 6023019 4338 288414 127 70702337 7494885 599714728951 47705588941
    1.109 1 32 6018716 5256 288413 254 73077792 7671199 552009140010 65516569466
    1.109 1 33 6013630 6366 256211 13121 76143028 7910241 486492570544 23845163854
    1.109 1 34 6007894 8299 255960 8747 78851749 8107482 462647406690 43718227830
    1.109 1 35 5999816 9660 255552 5831 81735204 8314624 418929178860 30194076040
    1.109 1 36 5990976 12088 254517 3887 84205489 8507733 388735102820 38519148481
    1.109 1 37 5979795 14215 245574 2591 87154236 8720869 350215954339 22459667201
    1.109 1 38 5966394 16134 244572 1727 89574060 8882852 327756287138 33223428212
    1.109 1 39 5952772 20770 243135 1151 92615572 9074995 294532858926 17964755330
    1.109 1 40 5932678 21856 240878 767 95178890 9222226 276568103596 276568103596
    1.1009 1 0 9868503 1 9868503 1 0 0 97387351461009 19737005
    1.1009 1 1 9868502 1 9868502 2 0 0 97387331724004 19737003
    1.1009 1 2 9868501 1 9868501 4 0 0 97387311987001 19737001
    1.1009 1 3 9868500 1 9868500 8 0 0 97387292250000 11484015989039
    1.1009 1 4 9868499 2 9247580 5 9247580 338926 85903276260961 426629504
    1.1009 1 5 9868497 3 9247557 10 9247601 338971 85902849631457 43331115
    1.1009 1 6 9868494 4 9247556 20 9247617 339001 85902806300342 42737500848092
    1.1009 1 7 9868490 5 4726626 13 13974239 1275740 43165305452250 182174231111
    1.1009 1 8 9868485 6 4726625 26 14211875 1336134 42983131221139 1945859716188
    1.1009 1 9 9868479 8 4576320 17 23245152 1482622 41037271504951 1896216579356
    1.1009 1 10 9868471 12 4419520 11 32643827 1645800 39141054925595 10993091418350
    1.1009 1 11 9868459 18 4232515 23 39117802 2201977 28147963507245 64070613512
    1.1009 1 12 9868441 24 4232494 46 39313335 2238236 28083892893733 770296348520
    1.1009 1 13 9868417 31 4232493 92 41867348 2361902 27313596545213 3869136125421
    1.1009 1 14 9868386 39 4015848 61 47978356 2703829 23444460419792 562537118203
    1.1009 1 15 9868347 50 4015847 122 50143820 2816476 22881923301589 1075114031692
    1.1009 1 16 9868297 68 4015829 244 51723083 3013023 21806809269897 1031146085350
    1.1009 1 17 9868229 91 4015828 488 53992095 3212915 20775663184547 342332920997
    1.1009 1 18 9868138 120 3983261 325 60021377 3297489 20433330263550 1054514694762
    1.1009 1 19 9868018 159 3983260 650 63768559 3554422 19378815568788 1116480796927
    1.1009 1 20 9867859 211 3970443 433 69353441 3813192 18262334771861 60430170699
    1.1009 1 21 9867648 282 3970442 866 71741841 3886481 18201904601162 475230641944
    1.1009 1 22 9867366 381 3956594 577 78594173 4079539 17726673959218 207908962255
    1.1009 1 23 9866985 505 3956593 1154 80165993 4247394 17518764996963 1170700979645
    1.1009 1 24 9866480 664 3833088 2308 81452685 4460721 16348064017318 350175432832
    1.1009 1 25 9865816 878 3833087 4616 84032563 4631864 15997888584486 80713953117
    1.1009 1 26 9864943 1176 3832429 3077 91125590 4780126 15917174631369 263210234654
    1.1009 1 27 9863769 1547 3831586 2051 98008681 4973889 15653964396715 145059462113
    1.1009 1 28 9862240 2059 3830320 1367 104509304 5139147 15508904934602 126924762282
    1.1009 1 29 9860184 2631 3824796 911 111446828 5283816 15381980172320 1880835462720
    1.1009 1 30 9857578 3319 3569384 1822 114207500 5545267 13501144709600 83164670139
    1.1009 1 31 9854405 4376 3569383 3644 117273610 5707952 13417980039461 55063149801
    1.1009 1 32 9850064 5307 3568326 2429 122996869 5820055 13362916889660 89141599087
    1.1009 1 33 9844927 6433 3567090 1619 129808035 5976909 13273775290573 38484048067
    1.1009 1 34 9839124 8390 3564849 1079 135909023 6100885 13235291242506 64300223013
    1.1009 1 35 9830955 9782 3562292 719 142567269 6234689 13170991019493 126373533977
    1.1009 1 36 9821994 12253 3552746 479 148776946 6380964 13044617485516 247028995648
    1.1009 1 37 9810648 14428 3521334 319 155111106 6525787 12797588489868 30849908926
    1.1009 1 38 9797036 16401 3521333 638 157983565 6639867 12766738580942 266631125002
    1.1009 1 39 9783158 21127 3488823 425 164701124 6796033 12500107455940 1080379690696
    1.1009 1 40 9762710 22287 3328690 283 170623341 6974364 11419727765244 11419727765244

## Appendix B. Quaternion cycle register [C]

[C] Coordinates are doubled. The representative is lexicographically least in its cycle (Stage 2, M5: confirmed by an independent lexicographic recomputation for all 95 cycles). The first peak is the maximum norm on the cycle itself. The two subsequent triples are basin counts, peaks including transients and latest repetition dates. A zero basin triple means the cycle was absent from the coordinate box.

    k side period representative cyclePeak ballN peak steps boxN peak steps
    1 0 1 -1,-1,1,-1 1 4009667 113143 74 146879 6841 56
    1 0 1 -1,1,1,-1 1 4397160 110183 70 154979 6773 51
    1 0 1 0,0,0,0 0 1429756 45483 55 51498 6498 44
    1 0 1 0,4,2,0 5 34978 11997 38 1125 1374 26
    1 1 1 -1,-1,-1,1 1 5551284 59247 79 201892 6691 66
    1 1 1 -1,1,-1,1 1 1872001 111405 64 65235 6674 43
    1 1 1 0,0,0,0 0 2292861 111445 59 81955 6579 45
    1 1 1 0,0,2,0 1 155415 19633 48 5399 2254 26
    2 0 1 -1,-1,1,-1 1 2369153 2267238210458 358 85024 802719 289
    2 0 1 -3,3,1,-1 5 70546 5735080 201 2591 71212 108
    2 0 1 0,0,0,0 0 6171451 690298838 366 220937 13021081 255
    2 0 1 0,4,2,0 5 114817 19562887 297 4169 1420607 173
    2 0 32 -61,-31,-3,-19 6702 218 311834 123 2 6702 32
    2 0 35 -301,-199,-75,-127 67475 13 67475 44 0 0 0
    2 0 64 -18,16,8,12 488 1145363 344986925 368 41758 3346835 266
    2 1 1 -1,-1,-1,1 1 2509456 61598245550 283 90344 9055565 222
    2 1 1 -1,1,1,-1 1 852392 107731028 364 30937 815240 185
    2 1 1 0,0,0,0 0 725015 174834364 263 26266 353291 189
    2 1 1 0,0,2,0 1 1249927 311486537 312 44859 6015871 260
    2 1 11 -15,-5,-9,-7 695 523 29666 64 14 695 23
    2 1 11 -15,-9,-13,-7 982 245 19050 51 6 982 12
    2 1 11 -22,-12,6,-44 2359 173 17338 71 2 2359 27
    2 1 11 -22,-14,4,-16 855 203 56939 77 4 907 18
    2 1 11 -23,-33,-29,-15 3402 15 3402 14 0 0 0
    2 1 11 -26,-4,14,-16 1494 103 16423 38 1 1494 11
    2 1 11 -28,-14,4,-22 1335 192 42405 43 3 1335 16
    2 1 11 -28,-6,12,-38 2199 40 4898 25 0 0 0
    2 1 11 -36,-20,-30,-8 2346 70 4088 28 2 2346 13
    2 1 11 -38,-10,24,-40 3482 57 55177 72 0 0 0
    2 1 11 -40,-36,36,4 2790 11 2790 13 1 2790 11
    2 1 11 -43,-11,7,-31 2679 37 15730 45 0 0 0
    2 1 11 -43,-3,15,-47 3911 3 3911 11 0 0 0
    2 1 11 -44,-32,32,16 2822 11 4059 19 0 0 0
    2 1 11 -44,-4,30,-34 3754 8 3754 16 0 0 0
    2 1 11 -46,-42,42,-2 3750 9 3750 13 0 0 0
    2 1 11 -47,-19,15,-67 6722 15 6722 33 0 0 0
    2 1 11 -47,-3,15,-35 4862 13 5371 20 0 0 0
    2 1 11 -50,-6,28,-44 4842 16 4842 21 0 0 0
    2 1 11 -52,12,30,-26 4039 16 4039 26 0 0 0
    2 1 11 -53,-13,21,-61 6610 2 6610 12 0 0 0
    2 1 11 -55,-5,13,-31 3735 16 3735 23 0 0 0
    2 1 11 -55,3,21,-47 5175 2 5175 11 0 0 0
    2 1 11 -56,-32,32,28 3990 29 10859 35 0 0 0
    2 1 11 -56,-50,50,-8 5454 9 5454 28 0 0 0
    2 1 11 -61,1,19,-25 4183 22 19345 37 0 0 0
    2 1 11 -61,3,21,-53 6343 2 6343 12 0 0 0
    2 1 11 -64,-54,54,-8 6654 3 6654 14 0 0 0
    2 1 11 -65,3,37,-41 6722 3 6722 19 0 0 0
    2 1 11 -68,0,34,-50 7610 2 7610 14 0 0 0
    2 1 11 -77,5,39,-49 9122 4 9122 29 0 0 0
    2 1 11 -82,-60,60,-2 9294 1 9294 11 0 0 0
    2 1 11 -94,-60,60,10 10782 1 10782 11 0 0 0
    2 1 11 -98,-56,56,22 10942 1 10942 11 0 0 0
    3 0 1 -3,-1,-1,-1 3 1065 26456 75 210 1008 38
    3 0 1 -3,3,1,-1 5 46 8728 29 8 198 9
    3 0 1 0,0,0,0 0 1 0 1 1 0 1
    3 0 1 0,4,2,0 5 54 1280 14 22 160 10
    3 0 32 -100,68,12,-84 5456 1127 109616 120 150 5456 67
    3 0 36 -608,-216,-108,-332 134552 8 134552 39 0 0 0
    3 0 36 -96,88,32,-12 4532 124 8532 76 7 4532 45
    3 0 4 -4,-4,0,2 14 1279 161804 131 253 161804 110
    3 0 4 -5,-3,-3,-1 22 144 3240 31 34 982 17
    3 0 5 -1,-1,-1,-1 4 6693 726974 224 1245 13592 94
    3 1 1 -1,1,-1,-1 1 1035 63870 85 186 992 48
    3 1 1 -1,1,1,-1 1 402 51528 48 114 560 32
    3 1 1 0,0,0,0 0 1 0 1 1 0 1
    3 1 1 0,0,2,0 1 2144 29584 148 374 24352 130
    3 1 11 -14,-10,4,-32 1756 40 2630 26 3 1756 15
    3 1 11 -16,-2,10,-4 334 9383 1207184 247 1527 80664 197
    3 1 11 -18,-8,-4,6 636 47 2084 18 7 636 13
    3 1 11 -18,2,26,-26 542 89 22530 49 10 542 19
    3 1 11 -20,-10,-8,2 510 76 28200 58 10 510 15
    3 1 11 -24,-8,76,0 2094 25 2980 25 0 0 0
    3 1 11 -24,46,-12,-26 878 49 3944 30 3 878 11
    3 1 11 -26,2,-12,2 1036 25 2220 18 2 1036 11
    3 1 11 -30,-2,-12,-40 3532 6 3532 12 0 0 0
    3 1 11 -30,-4,-2,-40 2254 9 2254 13 0 0 0
    3 1 11 -32,10,-16,-4 1692 324 19834 78 45 1944 48
    3 1 11 -34,-14,50,-34 1646 18 3294 22 0 0 0
    3 1 11 -42,-2,-12,-40 4700 7 4700 19 0 0 0
    3 1 11 -42,-22,70,-26 2590 32 6614 36 3 4564 23
    3 1 11 -42,-4,-2,-40 3038 17 3038 26 0 0 0
    3 1 11 -42,2,4,-40 3054 8 3054 14 0 0 0
    3 1 11 -46,-34,14,6 2380 18 2380 17 1 2380 12
    3 1 11 -46,-8,-14,-4 3276 14 3276 21 0 0 0
    3 1 11 -48,-8,100,-24 4254 7 8090 27 0 0 0
    3 1 11 -52,0,6,-46 4406 3 4406 11 0 0 0
    3 1 11 -58,-8,-14,-48 5326 2 5326 14 0 0 0
    3 1 11 -60,8,10,-34 4462 4 4462 12 0 0 0
    3 1 11 -8,-2,-2,-12 142 182 6340 46 35 936 26
    3 1 11 -9,-5,-15,-1 454 166 22740 46 22 794 21
    3 1 11 -9,-7,-9,5 462 547 55406 80 68 2174 44
    3 1 22 -50,-26,6,34 4008 31 34188 45 0 0 0
    3 1 9 -4,4,4,-12 48 289 12252 66 85 1220 31
    3 1 9 -8,16,24,-8 240 83 4960 39 17 600 19
