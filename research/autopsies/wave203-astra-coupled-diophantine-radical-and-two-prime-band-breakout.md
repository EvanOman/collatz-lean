# Wave 203-Astra (`Tests 506–507`, Candidate Dossier `#206`): Coupled Diophantine Radical Growth ($\log L, \log R \gg (\log X)^{3/2}$), Exact ABC/Vojta/GRH/Frey/Mason–Stothers Verdict, and Two-Prime Auxiliary-Polynomial Breach of the Symbolic Band-Chain Wall + `Test 28d`

**Combined Breakout Verdict: `[P][C][R][H]` — Two Major Unconditional/Conditional Positive Theorems + Two Sharp Global Barriers (`0` Independent Replay Errors Across All Controls).**

- **Part I — Wave 203-Astra-A (`Test 506` — Coupled Diophantine Geometry of the Collatz Cycle System):**
  1. **Unconditional + ABC Global Radical Growth (`[P]`):** For any positive $3x+1$ cycle with $X = \max x_j$, $h = \log X$, $L = \operatorname{lcm}_j x_j$, $R = \operatorname{rad}(\prod_j x_j)$, and $c = \frac{2}{3}\sqrt{\frac{2}{\log 3 + 2\log(3/2)}}$, proves $\log L \ge (c - o(1)) h^{3/2}$ **unconditionally** and **$\text{ABC} \implies \log R \ge (c - o(1)) h^{3/2}$** (forcing an orbit prime $P^+ \gg h^{3/2}$ and $\log\operatorname{rad}(x_j)/\log x_j \to 1$ in proportion, using a fixed-degree Belyi–Elkies construction without any dimension-uniform conjecture).
  2. **Quantitative Modular Barrier (`[P]`):** At every sufficiently large ceiling signature $S = \lceil K\log_2 3\rceil$ and any $M \ge 2$ coprime to $6$ with $K \ge C \log(2M)\log\log(3M)$, constructs $\ge 2^{n-1}/M$ primitive paired words with $Q(Y') = 5 Q(X')$ identically, bounded prefix discrepancy, and every prescribed residue $Q(X') \bmod M$.
  3. **Complete ABC / $n$-Term ABC / Vojta / Subspace / Frey–Szpiro / GRH / Mason–Stothers Audit (`[P][C][R]`):** Certified across `6,165` integer blocks, `6,542` PARI-cross-checked Frey elliptic-curve conductors, `28,058` Pratt-certified factorizations, and exhaustive $\mathbb{F}_2[t]$ / $\mathbb{C}[t]$ polynomial controls (`10.39 s` exact replay, `0` errors).
- **Part II — Wave 203-Astra-B (`Test 507` — Breaking the $D > 1$ Symbolic Word-Counting Wall + `Test 28d`):**
  1. **Unconditional Arithmetic Breach of the Symbolic Band-Chain Wall (`[P]`):** Via a self-contained two-variable Siegel-lemma / Wronskian auxiliary-polynomial proof (`Lemma 1`, vanishing at $(0,0), (1,1), (\infty,\infty)$) coupled with signed-pair decoding (`Theorem 2`), proves a **strict power saving over symbolic word-counting at every fixed band width $D > 1$** in both $\{1,2\}$ and full alphabets: $L_A(X, D) \le O_D(\log X) + X^{b_A(D)/\lambda + o(1)}$ with $b_A(D) \le \min\{h_A(D), \frac{1999}{2000}(D-1)\} < D - 1$ for $1 < D < 2$ (even where exact strip entropy $h_A(D) \equiv D - 1$!) and $b_A(D) = h_A(D) < D - 1$ for $D \ge 2$; also proves the full-alphabet graph is a 1-to-1 partial bijection on every fixed band with $D \le 2$.
  2. **Proposed `Test 28d` (`[P][C]`):** Explicit sparse escaping map using only two offsets $d \in \{1, 37\}$ passing **$F_1, B_2$ globally** with polynomial ray $j^{32}$, valuations $\le 7$, and positive entropy in every empirical shortcut limit (`6.385 s` exact replay, `0` errors).
- **Lean Budget:** `0` LOC Lean (high-priority Stage-2 refereeing candidates for selective formalization).

---

## Part I: Wave 203-Astra-A (`Test 506`) — Coupled Collatz Cycle Equations and the Limits of Radical Estimates

# Coupled Collatz cycle equations and the limits of radical estimates

**Wave 203-Astra-A · Mathematical report · No Lean claims**

## Executive verdict

**[P]** Let $X$ be the largest odd member of a positive $3x+1$ cycle, $h=\log X$, $L=\operatorname{lcm}_j x_j$, and $R=\operatorname{rad}(\prod_j x_j)$. Put
$$
 c=\frac23\sqrt{\frac{2}{\log 3+2\log(3/2)}}.
$$
For any sequence with $X\to\infty$,
$$
 \boxed{\log L\ge(c-o(1))h^{3/2}},\qquad
 \boxed{\text{ABC}\ \Longrightarrow\ \log R\ge(c-o(1))h^{3/2}}.
$$
In particular ABC forces an orbit prime $\gg h^{3/2}$. It also forces
$\log\operatorname{rad}(x_j)/\log x_j\to1$ in proportion along long primitive cycles. The proof uses a fixed number of affine forms at a time, then bounds the total cost of repeated primes in a growing window. It needs no dimension-uniform conjecture. The LCM bound is elementary. The constant is explicit, with no claim of optimality.

**[P]** A second result goes in the opposite direction. For every sufficiently large ceiling signature $S=\lceil K\log_2 3\rceil$, there are primitive paired words $X',Y'$ of that same signature with $Q(Y')=5Q(X')$ exactly, uniformly bounded prefix discrepancy, and **every prescribed value of $Q(X')\bmod M$** for $(M,6)=1$ and $K\ge C\log(2M)\log\log(3M)$ with an absolute, large $C$. This includes joint prime powers, even when chosen after inspecting the orders of 2 and 3. It gives a quantitative obstruction to tests on a restricted part of the denominator. It does not control simultaneous divisibility by the entire denominator.

**[P] [R]** All contiguous product differences give the same primitive triples as the corresponding affine blocks. A full turn cancels the root completely. Under ABC, on any *hypothetical* infinite sequence of distinct positive $3x+1$ cycles the maximum quality over every rotation and block converges to **one**, and eventually exceeds one. There is also an explicit infinite family of genuine rational cycles under the same ABC ceiling, and an unconditional construction of integer near returns with every actual block of quality tending uniformly to $1/2$. Neither construction supplies an integer cycle.

**[C]** The three requested positive differences at $(17,27),(41,65),(306,485)$ are squarefree. Their normalized ABC qualities exceed one. At the last signature the requested Frey model has Szpiro ratio in $[6.03397,6.03398)$. Across 17 listed integer cycles, all 3,968 proper blocks have quality below one. The independent conductor calculation agrees with 6,542 PARI models.

**[H]** Finiteness and absence of nontrivial cycles remain unresolved here. An implication from the conjunction of the named conjectures, or a proof of logical nonimplication, is not established. A conditional restriction on an infinite family is compatible with its nonexistence. This distinction is essential to interpreting the barriers below.

**Reading convention.** [P] marks a proof, including an implication from explicitly stated inputs. [C] marks an exact finite computation. [R] marks a refuted inference or a limitation of a specified test. [H] marks a hypothesis or unresolved question. Named theorems used as inputs are identified where used. All logarithms are natural unless subscripted. All asymptotics concern fixed maps unless otherwise stated.

## 1. Primitive triples and exact thresholds

**[P] Setup.** Take $q=3$ or $5$, $d\ne0$ odd, $(q,d)=1$, and positive odd states with $q x_i+d=2^{a_i}x_{i+1}$, $a_i\ge1$. Use least period $K$ and require $\gcd(d,x_0,\ldots,x_{K-1})=1$ for a primitive offset. A prime of $d$ dividing any state would divide every successor. Reduction of the preceding edge modulo $q$ excludes $q$ from every state. Thus $(x_i,2qd)=1$. A positive periodic orbit of the original even/odd map must meet an odd number, since successive halvings strictly decrease even positive integers. Grouping deterministic halvings gives these equations, and inserting them reverses the construction. For $3x+1$ the sole allowed odd cycle is $1$, corresponding to $1,4,2$ in the frozen iteration. This is the repository predicate `NoNontrivialCollatzCycles`. It says nothing about divergent trajectories.

**[P] Normalization.** Write $A_i=\sum_{t<i}a_{j+t}$ relative to the chosen start, $A=A_m$, $x=x_j,\ y=x_{j+m}$ and
$$
 Q_m=\sum_{i=0}^{m-1}q^{m-1-i}2^{A_i},\quad
 S=\sum a_i,\quad D=2^S-q^K.
$$
Multiplying the preceding block by $q$ and adding $2^{A_m}d$ proves $q^m x+dQ_m=2^A y$ by induction. The first and last summands give $(Q_m,2q)=1$. Hence
$$
 g=(x,y)=(x,Q_m),\qquad (U,V,W)=(q^m u,dz,2^A v),\quad
 (u,z,v)=(x,Q_m,y)/g .
$$
Indeed $(q^m x,2^A y)=(x,y)$, and taking the gcd with $dQ_m$ gives the other equality. The divided triple is pairwise coprime. With $H=\max(U,W)$, $\mathcal R=\operatorname{rad}(UVW)$ and $\mathcal Q=\log H/\log\mathcal R$, the exact test is
$$
 \mathcal R=2q\operatorname{rad}(uv|d|z),\qquad
 \mathcal Q>1+\eta\ \Longleftrightarrow\
 \log(H/\mathcal R)>\eta\log\mathcal R .
$$
For $d>0$, putting $B=uvdz$ makes the surplus
$$
 \log(H/\mathcal R)=(A-1)\log2-\log(qduz)+\log(B/\operatorname{rad}B).
$$
For $d<0$ use $H=q^m u$. Single steps have $g=z=1$. When $x,y$ are squarefree, $d$ fixed and $a=O(1)$, one gets $\mathcal Q=1/2+O(1/\log x)$, since consecutive states are coprime and $y\asymp x$. At larger $m$ the radical defect of $Q_m/g$ and the common endpoint factor both matter. No squarefreeness is presumed.

**[P] Full turn.** Here $g=x,\ dQ_K=Dx$. The primitive triple is exactly
$$
 (q^K,D,2^S),\qquad H_0=\max(q^K,2^S),\qquad
 \mathcal R_0=2q\operatorname{rad}D .
$$
Writing $b=\log(H_0/|D|)$ and $f=\log(|D|/\operatorname{rad}D)$ gives
$$
 \boxed{\mathcal Q_K=\frac{\log H_0}{\log H_0+\log(2q)-b-f}},\qquad
 \mathcal Q_K>1+\eta\ \Longleftrightarrow\
 b+f>\log(2q)+\frac{\eta}{1+\eta}\log H_0.                    \tag{1}
$$
In particular $D<2^S/6$ suffices for $q=3,d>0$, and is necessary when $D$ is squarefree. The equality $Dx=dQ_K$ has two terms and yields no ABC triple. Counting $x$ again in a radical of the undivided equation loses primitivity.

**[P] Coupled product and cross-elimination.** Put $P=\prod x_j$. The shifted product is $2^SP$, so its radical is $2\operatorname{rad}P$. This says that the shifted *values* have the same odd support. For example a prime dividing $x_j$ cannot divide $qx_j+d$. For every interval,
$$
 \prod_{i=0}^{m-1}(qx_{j+i}+d)-q^m\prod_{i=0}^{m-1}x_{j+i}
 = dQ_m\prod_{i=1}^{m-1}x_{j+i}.
$$
Substitute the step equations in the first product, then factor the common interior product. This proves cancellation even for pairs and triples. The two-term product identity with zero right side violates the nonzero-term requirement. Expanding the entire product and subtracting $2^SP$ introduces many terms and repeated support, treated in §4.

**[P]** Two other genuine eliminations, with $Z_i=qx_i+d$, are
$$
 Z_i-Z_j=q(x_i-x_j),\qquad
 (x_j-x_k)Z_i+(x_k-x_i)Z_j=(x_j-x_i)Z_k .
$$
Both follow by expansion. Divide all three entries by their common gcd, then apply the same $H,\mathcal R$ test. These identities introduce differences, whose primes the product identity does not bound. The control matrix tests all distinct pairs and triples.

## 2. A global lower bound from the coupled equations

**[P] Finite collision bound.** For any window of $w$ consecutive odd states, put $B_w=\prod_{i<j}Q_{j-i}^{(i)}$, using the actual letters between them. Then
$$
 \operatorname{lcm}_{i} x_i\ \ge\ \frac{\prod_i x_i}{B_w},
 \qquad
 \operatorname{rad}\Big(\prod_i x_i\Big)\ \ge\ \frac{\prod_i\operatorname{rad}x_i}{B_w}.                 \tag{2}
$$
At each prime, subtract the largest valuation from the sum. Pair the index of that largest valuation with every other index. The sum of the pairwise minimum valuations covers the difference. The same argument with valuations capped at 1 covers repeated supports. Each pairwise gcd divides its $Q$ by §1. This proves both inequalities, including repeated indices on a wrapped window.

**[P] Cost near a maximum.** End the window at $X=\max x_j$, indexing distances backward by $s=0,\ldots,w-1$. Let $w=\lfloor t\sqrt h\rfloor$ for fixed $t>0$ and $h=\log X$. Iterating $y\le(qx+|d|)/2$ gives
$$
 x_{-s}\ge(2/q)^s X-|d|/(q-2),\qquad
 \log x_{-s}\ge h-s\log(q/2)-o(1).
$$
The error is uniform since $w=O(\sqrt h)$. The product identity on a suffix of length $s$ yields
$2^{A_s}\le(q+|d|/\min_{\rm window}x)^s$, because the endpoint is $X$. Dropping the last $s-i$ letters costs at least $2^{s-i}$ in the denominator, so
$2^{A_i}q^{-i}\le(q/2)^s(1+o(1))$.
For the pair starting at distance $s$ and spanning $m\le s$,
$$
 \log Q_m\le (m-1)\log q+s\log(q/2)+\log m+o(1).
$$
Sum first over $1\le m\le s$, then over $1\le s<w$. Since $\sum_{s<w}s^2=w^3/3+O(w^2)$,
$$
 \log B_w\le \frac{\beta}{6}w^3+o(w^3),\qquad
 \beta=\log q+2\log(q/2).
$$
The total log height is $wh-O(w^2)$. More generally if the sum of the individual log radicals is at least $(\theta-o(1))wh$, (2) gives
$$
 \log R\ge(\theta t-\beta t^3/6-o(1))h^{3/2}.
$$
Choosing $t=\sqrt{2\theta/\beta}$ gives $c_q\theta^{3/2}$ with $c_q=(2/3)\sqrt{2/\beta}$. Taking ordinary heights and $\theta=1$ proves the LCM result unconditionally. This optimization is exact for the displayed cubic bound.

**[H] ABC input.** For every $\epsilon>0$ a constant $C_\epsilon$ bounds every primitive nonzero integer triple $a+b=c$ by $H\le C_\epsilon\operatorname{rad}(abc)^{1+\epsilon}$. Permute signs to use the positive version. The deductions below need no effective constants unless specified.

**[P] Fixed affine forms lemma under ABC.** For $r\ge2$ fixed nonconstant integral linear polynomials $F_i$ with distinct rational roots, for every $\delta>0$ and all sufficiently large integers $x$,
$$
 \log\operatorname{rad}\prod_i F_i(x)\ge (r-1-\delta)\log x.       \tag{3}
$$
Here is a direct version of the [Belyi–Elkies construction used by Granville](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf). Affinely send the extreme roots to 0 and 1. As long as an interior image $a/(a+b)$ remains, with $a,b>0$ integers, compose with $z^a(1-z)^b$ divided by its value there. This sends both endpoints to 0, the chosen maximum to 1, and the entire interval into itself. The derivative shows all finite critical values are 0 or 1. Composition preserves this property and reduces the number of distinct marked images each time. The resulting rational-coefficient polynomial $F$ has degree $n$, takes the marked points to 0 or 1, and has all finite critical values there. Over characteristic zero the number of distinct roots of $F(F-1)$ is $2n-(n-1)=n+1$, by summing the multiplicities in $F'$.

Write $F=P/b_0$ with integral coefficients and constant denominator. The gcd in $P(x)+(b_0-P(x))=b_0$ is bounded by $|b_0|$. After factoring $P(P-b_0)$ over the rationals and clearing fixed constants, its distinct factors other than the marked ones have total degree $n+1-r$. The primitive radical is at most $C x^{n+1-r}\operatorname{rad}\prod F_i(x)$, while the height is $\gg x^n$. Apply ABC and take $n\epsilon/(1+\epsilon)<\delta$, absorbing constants. This proves (3) with fixed data only.

**[P] Sharp loss for a fixed itinerary.** For a fixed list of $r-1$ exponents, the $r$ states starting at $x$ have numerators $q^i x+dQ_i$ over powers of 2, with $Q_0=0$. The roots are distinct since $Q_{i+1}/q^{i+1}-Q_i/q^i=2^{A_i}/q^{i+1}>0$. A power of 2 changes the union radical by at most 2. Thus (3) applies to every realized list. The exponent $r-1$ cannot be improved for arbitrary integral starts on that list. Indeed an odd final state prescribes one odd residue for $x\bmod 2^{A_{r-1}+1}$ by the final affine equation. Working backward in the congruences gives exactly the earlier valuations, since $q$ is odd. Choose a positive representative $x_*$, and take $x=x_*u^n$ for $u>1$ congruent to 1 modulo that modulus. The first radical stays bounded and the other $r-1$ values are $O(x)$. This sharpness example is an open path.

**[P] Recovering $\theta=1$.** Split the growing peak window into disjoint groups of $r$ states. The total of its internal exponents is $O(w)$ by the suffix estimate. Discard groups with any internal exponent above $T$. At most $O(w/T)$ groups are discarded, plus a final partial one. For fixed $r,T$ there are finitely many lists, so (3) with $\delta=1/r$ holds uniformly on every retained group as $h\to\infty$. Each contributes at least $(r-1-1/r)(h-O(w))-O(1)$ to the sum of individual log radicals. First let $h\to\infty$, then $T\to\infty$, then $r\to\infty$. This gives $\theta=1$ and proves the second boxed result. No growing-degree ABC estimate has been used.

**[P] Consequences.** For the largest orbit prime $P^+$, the primes in $(n,2n]$ divide $\binom{2n}{n}\le4^n$. Summing over dyadic $n$ gives $\log R=O(P^+)$. Thus ABC excludes $P^+=o(h^{3/2})$. On the entire cycle, $S=O(K)$ by the product identity. In a sequence of distinct cycles the minima tend to infinity because a fixed state has one future. Apply the same grouping there. Within retained groups log heights differ by $O_{r,T}(1)$, by the edge equation. Hence the sum of $1-\log\operatorname{rad}x_i/\log x_i$ in each such group is at most $1+1/r+o(1)$. The discarded proportion is $O(r/T)+O(r/K)$. Taking the limits as above proves convergence to zero of the mean deficit, hence of the fraction exceeding any fixed positive threshold. Likewise $a_j/\log x_j\to0$ in proportion, by $S=O(K)$. The step formula now gives $\mathcal Q_1\to1/2$ in proportion. These restrictions apply also to the other fixed integer maps, so do not single out $+1$.

**[P] Weaker inputs.** If one only knows $H\ll\mathcal R^\nu$ on single steps for a fixed finite $\nu$, summing over the peak window and using $\mathcal R\le 2q|d|\operatorname{rad}x_i\operatorname{rad}x_{i+1}$ gives $\theta=1/(2\nu)$. In particular the classical Szpiro input of §5 gives $\theta=1/3$ in the limit. This already gives a superpolynomial bound for $R$ as a function of $X$.

## 3. What happens to the worst block as the period grows?

**[P] The full-lap relative gap tends to zero on distinct tripling cycles.** Here is a short independent summability argument for fixed $q=3$. Use the shortcut map that removes just one factor 2 at each step, adding $d$ after tripling when odd. It permutes its positive periodic points, since two periodic predecessors of the same point must coincide on its cycle. For starts in $[2^n,2^{n+1})$ the first $n$ parities are all distinct. In fact different initial parities distinguish a pair immediately, and matching parities reduce the binary valuation of their difference by one. If there are $\ell$ odd steps, the endpoint is at most $(2+n|d|)3^\ell$ by expanding the recurrence. For $\ell\le3n/5$ this bounds the number of periodic starts by injectivity. For the rest the number of parity strings is at most
$$
 (1+3/2)^n(3/2)^{-3n/5}.
$$
This follows by weighting each by $(3/2)^\ell$. Both exponential bases are below 2, as seen by raising to the fifth power. Multiplying these shell bounds by $2^{-n}$ proves summability of reciprocals over the union of positive periodic points on such cycles. Thus on distinct cycles
$$
 \Lambda=S\log2-K\log3
 =\sum_j\log(1+d/(3x_j))\longrightarrow0 .
$$
For $d=1$, eventually $S=\lceil K\log_2 3\rceil$ and $b\to\infty$ in (1). Hence $\mathcal Q_K>1$ eventually, even if $D$ is squarefree.

**[P] Conditional supremum theorem.** On a hypothetical infinite sequence of distinct positive $3x+1$ cycles, ABC implies
$$
 \max_{j,\;1\le m\le K}\mathcal Q_{j,m}=1+o(1).
$$
The minimum primitive height over all these blocks tends to infinity. Otherwise $q^m\le H$ and $2^A\le H$ leave finitely many words, $g\mid Q_m$ is bounded, and $x=gu$ is bounded, impossible. ABC therefore gives a uniform upper limit 1, since $\mathcal R\to\infty$ uniformly and the constant is the same for every triple. The full turn supplies the lower limit. The conclusion constrains a hypothetical family without constructing one. A fixed $\epsilon$ alone bounds the upper limit by $1+\epsilon$.

**[P] Integer near returns with every contiguous block controlled unconditionally.** Choose increasing $K$ with $0<S-K\log_2 3\to0$. Such upper approximations follow by pigeonholing fractional parts of multiples of the irrational $\log_2 3$. A small positive fractional part can also be multiplied by its reciprocal rounded down to approach 1 from below. The irrationality follows by prime factorization. Prescribe the word of differences of $\lfloor iS/K\rfloor$. The residue class from §2 gives $x_0=x_*+2^{S+1}n$. Every $x_i$ is a nonconstant integral affine form of $n$. Roots of any two state forms are distinct by §2.

For clarity, the following elementary sieve works for **any fixed finite** set of nonconstant integral linear forms. Pick one representative of each proportionality class. Put into a finite bad set the primes of the leading coefficients, contents, pairwise nonzero determinants, and all primes up to twice the number of forms. Fix the valuations there by choosing one integer avoiding zeros and then a sufficiently fine progression through it. Outside that set no prime divides two representatives. For a progression parameter $1\le t\le N$, at most $N/p^2+1$ values per form are divisible by $p^2$, and only $p\ll\sqrt N$ can occur. The tail sum over those primes is bounded by the corresponding sum over all integers above twice the number of forms, so the excluded count is at most $N/2+O(\sqrt N)$, apart from finitely many zeros. There are arbitrarily large simultaneous choices. Each representative then contributes $\log n+O(1)$ to the log radical with bounded overlap.

Apply this to the state forms. Every block has $g\mid Q_m$ bounded for this fixed word, $\log H=\log n+O_K(1)$, $\log\mathcal R=2\log n+O_K(1)$. Choose $n$ successively large enough for all finitely many blocks to be within $1/K$ of $1/2$, with distinct states and $Q_K/(2^S x_0)<1/K$. Then $x_K/x_0=3^K/2^S+Q_K/(2^S x_0)\to1$, but $x_K\ne x_0$. One may include the forms $Z_i$ and all differences in the sieve. Their slopes are nonzero since $3^i/2^{A_i}$ are distinct. In the pair and triple eliminations every $Z_i=2^{a_i}x_{i+1}$ used has a distinct root. No such root is common to all three terms. For the determinant this follows because if $Z_i=0$, the other two $Z$'s are nonzero and vanishing would force all three states equal. Thus after dividing by the common gcd, three distinct $Z$-supports remain up to bounded factors. Their qualities are at most $1/3+o(1)$ for pairs and $2/3+o(1)$ for triples, from degrees one and two.

**[R] Exact missing equation.** On an open path $Dx_0=dQ_K+2^S(x_0-x_K)$. A near return cannot silently delete the error. If one also tests the independent signature triple $(3^K,D,2^S)$, on these near returns the joint upper limit is 1 **if and only if**
$\log\operatorname{rad}D=S\log2-o(K)$, by (1). This last estimate follows from ABC. The sieve does not prove it. Real numbers without a rational normalization have no integer radical.

**[P] Height and circuit cutoffs.** For $d=1$ and $m_0=\min x_j$,
$$
 0< D/2^S\le\Lambda\le K/(3m_0).
$$
The first inequality uses $1-e^{-\Lambda}\le\Lambda$. ABC on the signature gives
$\log m_0\le\log K+[\epsilon/(1+\epsilon)]S\log2+O_\epsilon(1)$,
hence $\log m_0=o(K)$. Effectivity makes each fixed-$\epsilon$ exclusion computable. It supplies no fixed logarithmic rate as $\epsilon\downarrow0$. As a separate standard input, the [Baker–Matveev bound, Theorem 1 in Evertse’s notes](https://pub.math.leidenuniv.nl/~evertsejh/linearforms.pdf) gives $|\Lambda|\gg K^{-C}$ for these fixed independent rational bases, since $S=O(K)$. The two-logarithm estimate of Laurent–Mignotte–Nesterenko (Theorem 3 there) also suffices for $b=o(K)$ via $-\log|\Lambda|=O((\log K)^2)$ with a fixed auxiliary parameter. The polynomial lower bound from Matveev gives $m_0\ll K^{C+1}$. A fixed $K$ needs neither result. There are finitely many words since $2^S=\prod(q+d/x_i)\le(q+|d|)^K$, and each gives at most one root.

For a precise compression test let $m$ count letters $a_i>1$ in a $3x+1$ cycle. Start at a minimum, which is preceded by such a letter. Partition into runs of $k_i-1$ ones followed by one large letter. At each run start $z_i$, $2^{k_i}\mid z_i+1$ since each initial one maps $z+1$ to $3(z+1)/2$ and the next state is odd. The last step divides by at least 4, giving $z_{i+1}+1\le (3/2)^{k_i}(z_i+1)$. Put $\alpha=\log_2 3$. Then
$$
 K\le\log_2(m_0+1)\frac{\alpha^m-1}{\alpha-1}.
$$
Thus ABC implies fixed-$m$ finiteness, and Baker gives $m\ge \log(K/\log K)/\log\alpha-O(1)$. These are thresholds of the displayed argument. The run estimate itself is elementary. The inequality has no contradiction for $m$ proportional to $K$.

## 4. Which higher-dimensional inequality is being applied?

**[P] One hyperplane, two different counting functions.** Form the $n=K+2$ signed coordinates
$$
 T=(q^Kx,-2^Sx,dq^{K-1},dq^{K-2}2^{A_1},\ldots,d2^{A_{K-1}}).
$$
They sum to zero, are primitive by the first two entries and $(x,qd)=1$, and there is no proper zero subsum because only one coordinate has the minority sign. Their log height is $h_T=\log H_0+\log x$, and the radical of their product has logarithm $r_T=\log(2q\operatorname{rad}(dx))$.

**[H]** Use the upper-bound form of the [Browkin–Brzeziński $n$-conjecture](https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/improved-lower-bounds-for-strong-nconjectures/881532D8B69924BBFA5C76A32A52063A), $h_T\le(2n-5+\epsilon)r_T+C_{n,\epsilon}$. Use [Vojta's truncated conjecture](https://arxiv.org/abs/math/9806171) on a fixed smooth variety with a reduced normal-crossings boundary $B$ in the form $h_{K_X+B}\le N^{(1)}(B)+\epsilon h_{\rm ample}+O(1)$ outside a proper closed subset. For rational points, truncation of the **whole divisor** takes each prime at most once. Adding the truncated counts of different components separately gives a weaker quantity when reductions intersect.

**[P]** The sum-zero hyperplane is $\mathbb P^K$. The $K+2$ coordinate sections are in general position since any $K+1$ coordinates determine the last and cannot all vanish. Their sum has degree $K+2$, the canonical divisor has degree $-K-1$ in hyperplane units (the affine volume form has a pole of order $K+1$ at infinity by a coordinate change). Thus the log canonical height is $h_T$ up to a fixed constant. In primitive coordinates the reduced union is met exactly at primes dividing the product, giving $r_T$. By contrast the sum of individual truncated counts includes one $\log(2q)$ for most of the $K$ monomials. The two conventions can differ by order $K$. In particular a small ratio obtained by summing separately, as in the benchmark of Test 240, cannot be used to dismiss the stronger union count.

| Test | [P] Exact positive excess required before constants | Remaining qualification |
|---|---|---|
| $n$-term ABC | $h_T-(2K-1+\epsilon)r_T$ | Must exceed $C_{K+2,\epsilon}$ |
| Hyperplane Vojta | $(1-\epsilon)h_T-r_T$ | Must exceed the constant and escape the exceptional set |
| Product Vojta | $(1-\epsilon)\sum\log x_i-\log R$ | Fixed bad primes and height constants, same exception issue |
| Subspace, coordinate forms | $\log H_0-\log x-\delta h_T$ | Positivity gives membership in exceptional subspaces |

**[P] [R]** Even with zero constants, the $n$-term test has no positive surplus for large $K$ on $3x+1$. Indeed $Q_K\le 2^S\sum_{\ell=0}^{K-1}(3/2)^\ell/2<2^S(3/2)^K$ since the last $\ell+1$ letters cost at least that many halvings. Thus $x\le Q_K$, $2^S\le4^K$, and $h_T\le K\log24<2K\log6\le 2K r_T$ with a linear margin. Expanding the product into $2^K$ monomials plus a negative term is still weaker. Its log height is $O(K^2)$ by the same height bound and its primitive radical at least 2, whereas $2n-5$ is exponential. The constant term is 1 and the signs exclude subsums.

**[P] [R]** At a minimum with $\log x=o(K)$, the strong Vojta test has linear surplus for every fixed $0<\epsilon<1$. More generally if $\log x/K\to\lambda$ and $\log\operatorname{rad}x/K\to\rho$ with $S/K\to\alpha$, the surplus per letter tends to $(1-\epsilon)(\log3+\lambda)-\rho$. But for $K\ge2$ two consecutive monomials already satisfy $qT_{i+1}=2^{a}T_i$ using monomial indices. At least one nonfinal exponent is bounded by $\lfloor S/(K-1)\rfloor$. For a fixed dimension these relations form a finite union of proper linear sections. An exceptional set may contain every candidate. Even a dimension-uniform constant alone does not rectify this.

**[P]** On $(\mathbb P^1)^K$ mark $0,\infty,-d/q$ on each axis. The product volume form has double poles along the infinities, so the log canonical multidegree is $(1,\ldots,1)$. Off primes dividing $2qd$, the union count on an integral cycle is precisely the log of the orbit radical there, by the step equations. The stated test follows. Again a bounded exponent puts a pair on one of finitely many curves $qx_i+d=2^a x_{i+1}$, pulled back to the product. Restricting to a fixed word on a path leaves a rational line parameterized by $x_0$, whose distinct finite marked roots are precisely the successive zeros of state forms since $qx_i+d=2^{a_i}x_{i+1}$. Including infinity gives (3) on the line. Closing that fixed path gives a single point because $D\ne0$. No fixed curve of general type containing a varying-period sequence has been obtained by this construction.

**[P] Subspace calculation.** Use the [rational $p$-adic Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf) as the input that $\prod_{v\in\mathcal S}\prod_i|L_{iv}(P)|_v<\|P\|^{-\delta}$ for primitive integral vectors and fixed independent systems at each place implies containment in finitely many proper linear subspaces. Here $\mathcal S$ consists of infinity and the primes of $2qd$. Use all coordinates except a largest one at infinity, and except a unit at each finite place. These are bases on the hyperplane, with finitely many choices for fixed $K$. Including all coordinates first gives $x^2$ by cancellation of the $\mathcal S$-parts. Omissions give $x^2/(H_0x)=x/H_0$, yielding the table. The exact threshold is $\log x/\log H_0<(1-\delta)/(1+\delta)$. For $\delta<1$ it is met at small roots, but a subspace conclusion is already explained by the bounded-letter relations. A proper linear relation need not be a vanishing subsum.

**[P] Compression with explicit cost.** Group the $K$ monomials into $r$ consecutive sums, each an $\mathcal S$-unit times a block numerator $Q_i$. Let $G$ be the gcd of all $r+2$ terms, and $z_*$ the positive part of $|z|$ supported outside $\mathcal S$, including value 1. Then $G\mid x$, and the primitive height is $H'=H_0 x/G$. The exact Subspace product becomes
$$
 \frac{x^2\prod_i(Q_i)_*}{G^{r+2}H'}.
$$
The same basis argument proves the formula. It must be $<(H')^{-\delta}$. For $n$-term ABC the multiplier is $2r-1+\epsilon$, and Vojta still uses multiplier 1 on the radical of the **divided** coordinates. These formulas quantify when a compression actually helps. A small number of blocks with large outside parts can lose the entire gain. At $r=1$, $G=x$ and the radical test is exactly (1). There is no threshold depending on the count $r$ alone.

**[P] A genuine gcd consequence.** [Corvaja–Zannier, Corollary 1, equation (1.3)](https://arxiv.org/pdf/math/0311030) bounds the total common local closeness of independent pairs $u,v$ in a fixed finitely generated multiplicative group to 1 by $o(\max(h(u),h(v)))$. For $u=2^S/3^K,\ v=2^A/3^m$ with $Sm\ne KA,\ A,m=O(K), S\asymp K$, independence follows by taking valuations at 2 and 3. At all other finite primes the common contribution is precisely that of the two integer differences. Thus, uniformly,
$$
 \log\gcd(|D|,|2^A-3^m|)=o(K).
$$
Taking $v=2^e$ or $3^e$ similarly gives $\log\gcd(|D|,|v-1|)=o(K)$ for $1\le e=O(K)$. The input is uniform outside a finite set of independent pairs for each fixed error, so varying $e$ is legitimate. In particular no bounded list of such orders covers exponential mass with the required prime powers. The numerator $Q$ is not one of these binomials. A parallel exponent vector is also a real exception, as repetition in §6 shows.

## 5. Frey curves, Szpiro and local information

**[P] Model and threshold.** For a primitive triple from §1 write $A=U,\ B=V,\ C=W=A+B$, with $A,B$ odd, $C$ even. Use exactly
$$
 E_{A,B}\colon y^2=z(z-A)(z+B).
$$
The squared root differences give $\Delta=16(ABC)^2$ and direct expansion gives $c_4=16(A^2+AB+B^2)$. Every odd prime of $ABC$ is multiplicative, with conductor exponent one, since exactly two roots coincide and $c_4$ is a unit. Other odd primes are good. On the normalized model the three distinct rational roots give the three nonidentity points of order two by the negation law. This full rational 2-torsion is present for every such triple.

**[P] Local calculation with standard reduction theory as input.** For a raw multiple $g(A,B,C)$, let $t$ be the squarefree part of $g$ modulo squares, so $g/t$ is a square. Write $g=ts^2$. Substituting $z=s^2z'$ and $y=s^3y'$ reduces the raw model to $tA,tB$. Put $a=v_2(C)$, and $\mathcal R=\operatorname{rad}(ABC)$. Then
$$
 |\Delta_{\min}|=16(ABC)^2t^6/2^{12e},\qquad
 N=2^f t^2\prod_{\substack{p\mid ABC\\p\nmid 2t}}p .
$$
The table uses $tB$, including its sign.

| Condition | $e$ | $f$ |
|---|---:|---:|
| $a=1$ | 0 | 5 |
| $a\ge2,\ tB\equiv1\bmod4$ | 0 | 4 |
| $a=2,3,\ tB\equiv3\bmod4$ | 0 | 3 |
| $a=4,\ tB\equiv3\bmod4$ | 1 | 0 |
| $a\ge5,\ tB\equiv3\bmod4$ | 1 | 1 |

**[P] Verification of the local formulas.** The inputs are [Tate's reduction algorithm and Ogg's conductor formula](https://mathworld.wolfram.com/TatesAlgorithm.html), and the Artin conductor definition as codimension of inertia invariants plus Swan conductor. At an odd prime of $t$, the model is minimal since either $v_p(\Delta)=6$ after twisting a good prime or $v_p(c_4)=2$ after twisting a multiplicative one. A ramified quadratic twist of good or multiplicative reduction there has conductor 2. Indeed wild inertia remains trivial and the ramified quadratic character multiplies an inertia action with eigenvalues 1 by a nontrivial sign, leaving no invariants.

At 2 translate $z=w-tB$ and replace $y$ by $y+w$. With $u=-tB,\ v=-tC$ the Weierstrass coefficients are
$(2,u+v-1,0,uv,0)$. For $a=1$, $v_2(b_8)=2$ gives type III, hence $f=6+1-2=5$. For $u\equiv1\bmod4,\ a\ge2$ the auxiliary cubic modulo 2 is $T^3+(uv/4)T$. At $a=2$ its double root is 1. Shifting $w$ by 2 gives $a_3=4,\ 8\mid a_4,\ 16\mid a_6$, so the next quadratic has linear coefficient 1 modulo 2, giving $I_1^*$ and $f=8+1-6=3$. At $a=3$ the triple root is zero, $a_3=a_6=0$ and $v_2(a_4)=3$, giving III* and $f=10+1-8=3$. At $a\ge4$ dividing $w,y$ by 4 and 8 in the coordinates of the new model gives coefficients $(1,(u+v-1)/4,0,uv/16,0)$. The discriminant valuation is $2a-8$ and $c_4$ is odd, giving good or multiplicative reduction as tabulated.

For $u\equiv3\bmod4,\ a\ge2$ this is the quadratic twist by $-1$ of the preceding case. The local character of $\mathbb Q_2(i)$ has conductor 2, hence upper break 1 (equivalently its unit character is the nontrivial sign modulo 4). In the good and multiplicative cases the original wild action is trivial. In the conductor-3 cases the additive curve has no inertia invariants and Swan conductor 1. Any nontrivial positive ramification group image has no fixed vector, since it is finite of determinant 1 on the two-dimensional representation at an odd auxiliary prime, and a finite-order determinant-one matrix fixing a vector is the identity. Thus its sole positive break is $1/2$, by integrating codimension to obtain Swan 1. After twisting, the groups at upper parameters strictly between $1/2$ and 1 act by a nontrivial scalar sign, and above 1 act trivially. Hence Swan is 2 and the conductor exponent 4. The initial $c_4$ has valuation 4, so a nonminimal model would scale to odd $c_4$ and semistable reduction, contradicting exponent 4. This finishes the table. In particular using the opposite sign twist from Test 308 without conversion would change the answer.

**[H] [P]** Take [classical Szpiro](https://www.math.columbia.edu/~goldfeld/ABC-Conjecture.pdf) in the form $|\Delta_{\min}|\ll_\epsilon N^{6+\epsilon}$. For the normalized curve $t=1$, let $s_*=\min(|A|,|B|,C)$, $\tau=\log s_*/\log H$. The middle absolute entry is between $H/2$ and $H$, since the largest is the sum of the others in absolute value. Consequently
$$
 \log|\Delta_{\min}|=(4+2\tau)\log H+O(1),\qquad
 \log N=\log\mathcal R+O(1).
$$
The exact ratio is the quotient from the table, and the asymptotic critical ABC quality for the direct Szpiro test is $3/(2+\tau)$. This is $3/2$ for fixed offsets on single steps. For the full turn, if $S\log2-K\log3=o(K)$ and $b=o(K)$, it is 1 in the limit. For fixed bases the latter small-gap condition follows from the two-log bound. Szpiro then forces $\log\operatorname{rad}D=\log H_0-o(K)$ on such signatures. A single ratio above 6 says nothing about the unspecified constant or limiting exponent.

**[R]** [Modularity over the rationals](https://math.stanford.edu/~conrad/papers/tswfinal.pdf) supplies a form at the conductor. A fixed finite-level argument would still have to remove the changing odd factors. For example, at a multiplicative odd prime occurring once in $ABC$ the minimal discriminant valuation is 2, not a multiple of any odd auxiliary prime. A strategy requiring a common large prime divisor of all these valuations has no such input from the step equations. The torsion calculation supplies no period-dependent torsion order.

**[P] [R]** For a fixed odd $p\nmid 6$, [Yu's $p$-adic linear forms bound](https://pub.math.leidenuniv.nl/~evertsejh/linearforms.pdf) for the fixed bases gives $v_p(2^S3^{-K}-1)=O_p(\log K)$ when $S=O(K)$. Even summing over any fixed finite set controls only $O(\log K)$ logarithmic mass. It does not bound the valuation of the growing sum $Q_K$. For every $p^e\mid D$ the rotation identity
$$
 2^{a_j}Q^{(j+1)}=qQ^{(j)}+D
$$
follows from moving the first term of the word to the end. All rotations therefore have the same truncated divisibility there. Counting these as independent tests would multiply evidence artificially.

## 6. A quantitative barrier for joint order and divisibility tests

**[P] [R] Scope.** [Effective Chebotarev under GRH](https://www.math.nsysu.edu.tw/~pjwong/stuff/leastprime.pdf) bounds a least unramified prime for a prescribed conjugacy class in a given extension. [Artin–Hooley type conclusions](https://arxiv.org/abs/0707.3062) concern densities of primes with specified order behavior. Neither statement selects a prime of a particular finite integer $D$ at which a particular word sum is nonzero. Even knowing every order at every prime of $D$ leaves $Q$ variable. Here is a precise positive construction measuring that freedom.

### 6.1 Simultaneous transfer at a fixed ceiling

**[P] Theorem.** Put $\alpha=\log_2 3,\ S=\lceil\alpha K\rceil$. For all sufficiently large $K$, and any $M\ge2$ coprime to 6 with
$K\ge C\log(2M)\log\log(3M)$, every $z\bmod M$ occurs as $Q(X')$ for paired primitive positive words of signature $(K,S)$ with
$$
 Q(Y')=5Q(X'),\qquad |A_i-\alpha i|\le C_0
$$
for both words and all prefixes. Here $C,C_0$ are absolute. In fact there are at least $2^{n-1}/M$ such pairs per residue, with $n=K/12+O(1)$. Primitivity here means least word period. There is no claim that either displayed root is the minimum.

**[P] Construction.** The following rows give the exponents as single digits before padding. Evaluate $Q$ by starting at $Q=0,A=0$ and replacing them by $3Q+2^A,A+a$ at each letter.

| Row | $X'$ piece | $Y'$ piece | Length, sum | $Q_X$ | $Q_Y$ |
|---|---|---|---|---:|---:|
| $L$ | 11211111152 | 14211121121 | 11,17 | 256259 | 1281295 |
| $B_0$ | 111111111316 | 121212313111 | 12,19 | 542705 | 2713525 |
| $B_1$ | 111112112116 | 121311313111 | 12,19 | 589361 | 2946805 |

Concatenation obeys $Q(uv)=3^{|v|}Q(u)+2^{S_u}Q(v)$, and increasing a last letter does not change that piece's numerator. The factor 5 persists under the paired operations. The two switch numerators differ by $46656=6^6$.

Choose $0\le r<12,\ r\equiv-K\bmod12$, $n=(K-11r)/12$, $E=S-17r-19n$. Since $2^{19}<3^{12}<2^{20}$, eventually $4\le E\le n+3$. Use $r$ copies of $L$, then $n$ switches. Increase the last letter of switch $j$, $0\le j<n$, on both sides by
$$
 e_j=\lfloor(j+1)(E-4)/n\rfloor-\lfloor j(E-4)/n\rfloor+4\,{\bf1}_{j=n-1}.
$$
This gives the required signature and a unique largest final letter on each side. At a boundary after $l$ switches the sum before the final extra 4 is $17r+19l+\lfloor l(E-4)/n\rfloor$. Subtraction of $\alpha(11r+12l)$ leaves a bounded quantity since $r<12$ and $S-\alpha K\in(0,1)$. Pieces have bounded length and sum, proving the discrepancy claim. The modular sum is a fixed base plus independent bits times
$$
 c_j=6^6\,2^{17r+\sum_{i<j}(19+e_i)}3^{12(n-1-j)} .
$$
All $c_j$ are units and $A c_{j+1}=2^{19+e_j}c_j$ with $A=3^{12}$. Only $j<n-1$ enters this recurrence, so $19+e_j$ is 19 or 20.

### 6.2 A counting proof uniform in the modulus

**[P]** Put $J=A+2^{20}$, $\rho=\cos(\pi/J)<1$, $\ell=1+\lceil\log_A M\rceil$, $b=\lfloor n/\ell\rfloor$. For any group of $\ell$ consecutive coefficients and frequency $u\bmod M$ take centered residues $v_j$ of $u c_j$, $|v_j|\le M/2$. Record the integers
$$
 d_j=(A v_{j+1}-2^{19+e_j}v_j)/M.
$$
The code is injective. Equal codes would force the difference of the first residues divisible by $A^{\ell-1}$, since the other multipliers are powers of 2. Its magnitude is below $M$, so the residues and frequencies coincide. The zero code belongs to zero. At each nonzero digit at least one endpoint has magnitude $\ge M/J$. A code with $l$ nonzero digits therefore has at least $l/2$ distinct such endpoints. There are at most $\binom{\ell-1}{l}(2J)^l$ such codes.

For fair independent bits the absolute Fourier factor on this group is $F(u)=\prod_j|\cos(\pi v_j/M)|\le\rho^{l/2}$, by taking the modulus of $(1+e^{2\pi i v_j/M})/2$. Thus
$$
 \sum_{u\ne0}F(u)^b\le(1+2J\rho^{b/2})^{\ell-1}-1.
$$
Use disjoint groups and discard leftover factors bounded by 1. The sum over $u\ne0$ of the product of the $b$ group factors is at most the same right hand side, by pointwise arithmetic-geometric mean on their $b$-th powers. If
$$
 b\ge 2\log(8J\ell)/(-\log\rho),
$$
this is at most $e^{1/4}-1<1/2$. Averaging the additive characters over $u$ gives the indicator of each residue, by the finite geometric series. Its probability is therefore between $1/(2M)$ and $3/(2M)$. This proves both the count and the stated order of growth. The constant in this sufficient bound is large. The finite checks in §8 use exact subset sums instead.

### 6.3 What the construction reproduces

**[P] Rational cycles.** For a positive word with $D>0$, the rotations $Q^{(j)}/D$ give an exact $3x+1$ rational cycle by the rotation identity. All numerators and denominators are odd, so the valuations are exact. A repeated state would force repetition of the letters, excluded by the marker. The denominator after reduction is the same at every rotation since $(D,6)=1$. In the paired construction $Y'$ on $3x+1$ and $X'$ on $3x+5$ have the same root. Every rotation has discrepancy bounded by a constant, by subtracting prefix discrepancies around the circle. Therefore
$$
 Q^{(j)}\asymp K3^K,\qquad x_j\asymp K3^K/D
$$
for either offset, since each summand is $3^{K-1}2^{A_i-\alpha i}$.

**[P] Matching the 187 root.** Let $D_0=2^{27}-3^{17}=5077565$, $Q_0=187D_0/5$, and fix any $N$ coprime to 6. Set $M=D_0N$ and take $T$ a common multiple of the orders of 2 and 3 modulo $M$. Choose $K=17+Tj,\ S=27+Tl$ with $0<S-\alpha K<1$ and $S-\alpha K$ bounded away from zero. Infinitely many choices exist. Indeed the fractional parts of $j\alpha$ visit any open subinterval infinitely often by the same small-step pigeonhole argument as in §3, applied from arbitrarily late starting points. Choose the interval so $S-\alpha K$ lies in a fixed neighborhood of $27-17\alpha$ inside $(0,1)$. Then $D\equiv D_0\bmod M$. Choose $Q(X')\equiv Q_0\bmod M$. It follows that $5Q(X')-187D$ is divisible by $D_0N$. For every prime dividing $N$, $v_p(D)=v_p(D_0)$ by the stronger congruence. Thus the reduced common root agrees with 187 to at least the requested precision at every such prime.

**[P]** In this last subfamily all roots are $O(K)$. Different words at the same signature give different $Q$'s, since subtracting $3^{K-1}$ exposes $a_0$ as the binary valuation of the remainder and division by $2^{a_0}$ recovers the suffix numerator. Repeat until the last exponent, determined by $S$. Only $O(KB^2)$ rationals in this interval have denominator $\le B$, by counting numerators for each denominator. Comparing with $2^{n-1}/M$ shows that for fixed precision one may insist on reduced denominator $>\exp(\gamma K)$ for any $\gamma<(\log2)/24$ and all sufficiently large selected $K$. These are genuine nonintegral controls.

**[P]** On these exact rational cycles, clear the common denominator $b_0$ of the $3x+1$ states to obtain a primitive integer orbit with offset $b_0$. Its proper block gcd divides $Q_m$. If any primitive height were bounded, then $m,A,Q_m,g$ would be bounded as in §3, contrary to the growing cleared states. Thus ABC gives the same uniform upper limit 1 for all blocks including the full turn. The lower limit is at least 1 since $\mathcal R_0\le6D\le6H_0$. This proves an actual infinite rational-family version of the conditional quality statement.

**[P] [R] Range limit.** For $M\mid D$ in the theorem's range, choose $z=0$ or $1$. The same orders, the same prime powers, and the same signature permit opposite divisibility outcomes. This disproves a universal exclusion by that part of $D$ alone on these words. It leaves open tests using more of $D$, imposing integrality separately, or selecting special roots. Indeed the $2^n$ choices cannot cover a modulus larger than $2^n$. The analytic guarantee ends at $\log M=O(K/\log K)$ with a sufficiently small coefficient, whereas $\log D\sim K\log3$ on the fixed-gap subfamily. Optimality of this range is open here.

**[P] Repetition check.** Increase the last letter in both pieces of $B_0$ by one and repeat the resulting pair $r$ times. With $U=2^{20},V=3^{12}$, the numerator acquires the factor $(U^r-V^r)/(U-V)$ by the concatenation law. Hence the gcd is exactly this factor times $\gcd(U-V,Q_{\rm piece})$, of size $D^{1-o(1)}$. This check deliberately uses imprimitive words. It illustrates the dependent-pair exception to the gcd input and makes no primitivity claim.

## 7. Polynomial control, with the separability condition restored

**[P]** Encode a polynomial over $\mathbb F_2$ by its binary coefficient mask, so 3 is $1+t$, 5 is $1+t^2$, 7 is $1+t+t^2$. An odd input has constant term 1. The accelerated edge is $q(t)x+b=t^a y$ with $a\ge1$ exact and $y$ odd. All states and triples used are nonzero. Replace 2 by $t$ in the block identity. Polynomial products give $\operatorname{rad}\prod(qx+b)=t\,\operatorname{rad}\prod x$ with monic radicals.

**[P] Mason–Stothers.** For coprime nonzero $U+V=W$ over either field here, write $H=\max\deg(U,V,W)$ and $R=\deg\operatorname{rad}(UVW)$. If not all derivatives vanish then $H\le R-1$. Indeed $U'V-UV'$ is nonzero, since otherwise coprimality implies $U\mid U'$, $V\mid V'$, forcing both derivatives zero. Up to sign this determinant can use any two of the three polynomials. Each irreducible with exponent $e$ in their product contributes at least $e-1$ to the determinant. Its degree is at most the sum of the two smaller degrees minus 1. Subtract to obtain the claim. This is the usual [polynomial ABC theorem](https://isa-afp.org/entries/Mason_Stothers.html).

**[P] [R]** In characteristic two, divide out the polynomial gcd first. If all derivatives vanish, take square roots of the triple until some derivative is nonzero. This is possible since only even exponents occur, and halves the degree while preserving support. Thus $H/2^l\le R-1$ after $l$ extractions. Applying $H\le R-1$ before descent is false. For $q=5,b=1,K=2^j,S=2K$, the full normalized equation is
$$
 (1+t)^{2K}+1=t^{2K}.
$$
Its raw $H/R=K$ is unbounded, while after descent it is $1/2$.

**[P] All-cycle statements and finite enumeration.**

* For $q=1+t$ and fixed odd $b$, every state in a cycle has degree $\le\deg b$. Above that degree an edge never increases degree and can maintain it only with $a=1$. A return from below is impossible. If every letter is 1, the fixed polynomial $-b$ solves the same recurrence. Subtracting it gives $(t^K-(1+t)^K)(x+b)=0$, so no larger degree occurs. In particular the unshifted tripling map has only $1$ over $\mathbb F_2$.
* For monic quadratic $q$ and $b=1$, each edge changes the degree by $2-a$. Hence $S=2K$. Each composition of $2K$ into $K$ positive parts has at most one root $Q_K/(t^{2K}-q^K)$. If the quotient is polynomial, its rotations are also polynomial by the rotation identity and coprimality of $t$ with the denominator. They are odd by the constant terms. A primitive word gives least period $K$. For $q=1+t^2$ and $K$ a power of two this denominator is 1, so every such composition works. For $K\ge2$ the word with $K-1$ ones and final $K+1$ gives an explicit infinite sequence of primitive cycles. The descent bound therefore applies to all cycles, while a finite list of all cycles would be impossible.
* Over $\mathbb C[t]$, for $q=t^2+1,b=1$ the same degree argument gives $S=2K$. Every state is an integer-coefficient polynomial because $Q_K$ and the denominator are integral, the latter has constant coefficient $-1$, and formal division at 0 determines integral coefficients successively. At $t=2$ each value is a strictly negative integer by the quotient formula. Write its negative as $u_j\ge1$. Then $\prod(5-1/u_j)=4^K$, forcing every $u_j=1$ and every $a_j=2$. The unique polynomial solution is $-1$. For $q=t^2+t+1$ the identical argument would require $\prod(7-1/u_j)=4^K$, impossible.
* Characteristic zero still permits shifted nonconstant cycles. With $q=t+1,\ b=t^4-(t+1)^2,\ x=2t+1,\ y=t^3+t+1$, expansion gives $qx+b=ty,\ qy+b=t^3x$. The two reduced step qualities are $4/10$, the full one $4/6$, by polynomial gcd and differentiation [C]. This example has a fixed polynomial offset different from 1.

**[R]** These controls refute an argument using only polynomial ABC and support closure uniformly across shifts. They do not refute a consequence of integer ABC specific to $3x+1$. The infinite quadratic family specifically exploits Frobenius, whereas the shifted characteristic-zero example does not.

### [C] Polynomial matrix

For linear $q$ the table is exhaustive at each indicated offset. For quadratic $q$ it lists every nonempty least-period class through $K=8$, enumerating cyclic compositions up to rotation. Counts use **odd** steps. Each cycle of length $K$ contributes $K^2$ blocks. “Raw failures” count $H\ge R$ before descent, including equality.

| $q,b$ masks | $K$ | Cycles | Blocks | Inseparable | Raw failures | Max raw $H/R$ | Max descended |
|---|---|---:|---:|---:|---:|---:|---:|
| 3,1 | all | 1 | 1 | 0 | 0 | 1/2 | 1/2 |
| 3,5 | all | 1 | 1 | 0 | 0 | 1/2 | 1/2 |
| 3,7 | all | 2 | 2 | 0 | 0 | 1/2 | 1/2 |
| 3,13 | all | 2 | 5 | 0 | 0 | 3/5 | 3/5 |
| 3,31 | all | 2 | 10 | 0 | 0 | 2/3 | 2/3 |
| 3,35 | all | 4 | 7 | 0 | 0 | 5/7 | 5/7 |
| 5,1 | 1 | 1 | 1 | 1 | 1 | 1 | 1/2 |
| 5,1 | 2 | 1 | 4 | 2 | 2 | 2 | 5/7 |
| 5,1 | 4 | 8 | 128 | 34 | 34 | 4 | 13/15 |
| 5,1 | 8 | 800 | 51200 | 6566 | 6566 | 8 | 29/31 |
| 7,1 | 2 | 1 | 4 | 2 | 2 | 1 | 3/4 |
| 7,1 | 4 | 1 | 16 | 6 | 6 | 2 | 9/11 |
| 7,1 | 8 | 5 | 320 | 64 | 62 | 4 | 21/22 |

## 8. Exact integer control matrix

**[C]** The following are certified decimal **floors**. A displayed $z$ means $[z,z+10^{-5})$. In the Step, Proper and Full columns, a slash separates independent maxima of ABC quality and Szpiro ratio. “Proper” means $1\le m<K$. The full column uses the normalized curve. “Raw” is the maximum full-turn Szpiro ratio over the original undivided models. “Cross” gives pair and determinant ABC maxima from §1. $r$ is the number of distinct odd state primes. The coupled radical ratio was **exactly 2 in every closed row**, including the fixed points. The replay also emits the entire odd radical as an integer. The list is a finite control atlas. It allows other integer cycles.

| Map and root | $K,S$ | $r$ | Step | Proper | Full | Raw | Cross | $h_T/r_T$ at root |
|---|---|---:|---|---|---|---:|---|---:|
| 3x+1/1 | 1,2 | 0 | 0.77370/2.00000 | — | 0.77370/2.00000 | 2.00000 | — | 0.77370 |
| 3x-1/1 | 1,1 | 0 | 0.61314/1.39255 | — | 0.61314/1.39255 | 1.39255 | — | 0.61314 |
| 3x-1/5 | 2,3 | 2 | 0.56937/2.20588 | 0.56937/2.20588 | 1.22629/3.56379 | 3.28009 | 0.43062/— | 1.11921 |
| 3x-1/17 | 7,11 | 8 | 0.63066/2.12719 | 0.85233/3.82692 | 1.14332/4.91402 | 4.91402 | 0.56910/0.58986 | 2.27536 |
| 3x+5/1 | 1,3 | 0 | 0.61138/2.25294 | — | 0.61138/2.25294 | 2.25294 | — | 0.61138 |
| 3x+5/19 | 3,5 | 3 | 0.60590/2.50893 | 0.63656/2.89749 | 1.01897/3.56064 | 3.56064 | 0.64810/0.46916 | 1.01017 |
| 3x+5/23 | 3,5 | 3 | 0.45798/2.00000 | 0.54995/2.56765 | 1.01897/3.56064 | 3.25154 | 0.44841/0.36685 | 1.00987 |
| 3x+5/187 | 17,27 | 21 | 0.53585/2.22714 | 0.80904/4.32946 | 1.08605/5.61508 | 5.23085 | 0.51615/0.48454 | 2.77400 |
| 3x+5/347 | 17,27 | 23 | 0.53283/2.14653 | 0.81487/4.43022 | 1.08605/5.61508 | 5.29228 | 0.53726/0.51554 | 2.65544 |
| 3x+7/5 | 2,4 | 2 | 0.47629/2.30363 | 0.47629/2.30363 | 0.74179/2.72169 | 2.92016 | 0.51658/— | 0.81951 |
| 3x+29/1 | 1,5 | 0 | 0.67177/2.57455 | — | 0.67177/2.57455 | 2.57455 | — | 0.67177 |
| 3x+29/11 | 9,17 | 9 | 0.62836/2.86976 | 0.93657/5.00342 | 0.87854/4.47690 | 4.47690 | 0.68148/0.64350 | 1.87660 |
| 3x+29/3811 | 41,65 | 58 | 0.50168/2.17724 | 0.84240/4.73318 | 1.06331/5.94195 | 5.18633 | 0.51109/0.47473 | 3.97623 |
| 3x+29/7055 | 41,65 | 57 | 0.52364/2.26260 | 0.87421/4.95182 | 1.06331/5.94195 | 5.24269 | 0.47481/0.48758 | 3.84550 |
| 5x+1/1 | 2,5 | 1 | 0.81518/2.50588 | 0.81518/2.50588 | 0.81575/2.75765 | 3.12314 | 0.61138/— | 1.50514 |
| 5x+1/13 | 3,7 | 4 | 0.64941/2.36591 | 0.65216/2.55091 | 1.42656/4.70796 | 3.97949 | 0.57477/0.43212 | 1.52376 |
| 5x+1/17 | 3,7 | 3 | 0.78799/2.69531 | 0.78799/3.01684 | 1.42656/4.70796 | 4.69995 | 0.52865/0.42977 | 1.49640 |

**[C] Open paths.** Here the last block is the actual start-to-end equation. The full-turn substitution is invalid. The two absolute errors of 2 are the smallest possible nonzero errors for odd endpoints. Every contiguous block of each path was checked. Cross-eliminations use the sources of the edges on each path.

| Endpoints | $K,S$ | Step | Proper | Start to end | Raw | Cross |
|---|---|---|---|---|---:|---|
| 73 → 71 | 5,8 | 0.81772/2.83851 | 0.81772/3.03549 | 0.59713/2.92447 | 2.92447 | 0.63000/0.55164 |
| 235 → 233 | 17,27 | 0.58329/2.19034 | 1.01948/5.15704 | 0.72467/3.96878 | 3.96878 | 0.52778/0.57233 |
| 589 → 593 | 17,27 | 0.81772/2.83851 | 0.87374/4.40359 | 0.72557/4.00979 | 4.00979 | 0.66685/0.65625 |
| 313 → 325 | 41,65 | 0.60668/2.24995 | 1.01948/5.30788 | 0.85425/4.89722 | 4.89722 | 0.66227/1.22629 |
| 9919 → 9841 | 41,65 | 0.76308/2.67408 | 0.94474/5.32989 | 0.84582/4.79956 | 4.66018 | 0.72007/0.60348 |

**[C]** There are 154 closed edges, 4,122 closed blocks counting full rotations, and 2,043 open blocks. Three open blocks have $H>\mathcal R$, two representing the same triple with $(H,\mathcal R)=(25427968,18354534)$. The cross audit covers 3,906 pairs and 45,493 triples including the open paths. The only cross hit is on the path from 313. Among the 1,984 closed pairs and 22,803 closed triples there are none.

### [C] Full signature arithmetic

For the floor word $a_i=\lfloor(i+1)S/K\rfloor-\lfloor iS/K\rfloor$, all three rows have $\gcd(Q,D)=1$. The rational root is the exact $Q/D$. The column with its integer part does not round it to an orbit.

| $K,S$ | Prime factors of $D$, each once | $\lfloor Q/D\rfloor$ | $\mathcal Q_K$ | $\sigma_K$ |
|---|---|---:|---:|---:|
| 17,27 | 5, 71, 14303 | 108 | 1.08605 | 5.61508 |
| 41,65 | 19, 29, 17021, 44835377399 | 867 | 1.06331 | 5.94195 |
| 306,485 | 929, 84958721, 1437465479, $P_{26},P_{98}$ | 72058 | 1.01538 | 6.03397 |

~~~text
P26 = 46777127526357837196396057
P98 = 19231970699168568692206159641463898527274405039282219231295668859629511743697206424938341838460889
~~~

**[C]** In the first two rows $D\equiv1\bmod4$, so $N=48D,\ |\Delta_{\min}|=16(3^KD2^S)^2$. In the last $D\equiv3\bmod4$, so $N=6D,\ |\Delta_{\min}|=(3^KD2^S)^2/256$. The switch in local reduction matters. Orders $(\operatorname{ord}_p2,\operatorname{ord}_p3)$ at $p=5,71,14303,929$ are respectively $(4,4),(35,35),(7151,7151),(464,928)$. At $K=17$, the two genuine shifted roots give exactly $Q=187D/5,347D/5$. At $K=41$ they give $3811D/29,7055D/29$. The signature triple alone cannot distinguish any of these from the corresponding floor word.

**[C] High-period profiles, not candidate orbits.** The replay substitutes $x=2^{71}+1$ into the small-root bounds. All four cases satisfy $2^S x<6^{2K-1}$, $(2^S x)^9>(6x)^{10}$ and $x^3<2^S$, so the Browkin upper exponent has slack while the Vojta and Subspace numerical tests have positive surplus even before using the actual radical. All four are independently excluded as minima by $2^S>(3+1/x)^K$, checked directly or through $3xD>K2^S$. The latter suffices by §3. This is a check against vacuous positive evidence.

| $K,S$ | Bits of $D$ | $6D<2^S$ |
|---|---:|---|
| 306,485 | 476 | yes |
| 665,1055 | 1054 | no |
| 35437,56167 | 56166 | no |
| 190537,301994 | 301971 | yes |

### [C] Adversarial controls

| Test | Exact computation | Scope |
|---|---|---|
| 27 | Eight $17,27$ words, $M=71\cdot14303$. Reflection about the sum 411974 modulo $M$, equal differences and separate marginals through rotation 1, separation at rotation 2 modulo 71. | One versus zero $M$-hits, no $D$-hits. |
| 28 and 28b | First 3,000 steps of the common exceptional ray, total exponent 4,607, offsets $1,7,13,19,25,31,37,43$. | Variable additive term $\sum d_i3^{m-1-i}2^{A_i}$ checked exactly. No constant-offset cycle or spatial mixing claim. |
| 29 | All 32 words at $68,108$, same two prime factors as Test 27. Every separate rotation marginal agrees, joint vectors differ. | One versus zero $M$-hits, no $D$-hits. |
| 30 | All eight words at $514,815$, $M=7\cdot17\cdot41$. The two four-word sides agree as multisets of entire rotation vectors at each prime. | One versus zero $M$-hits, no $D$-hits. |

**[C]** For the transfer construction the following are exact reachable-set tests. Starting with the bit for residue 0, each step unions the current set with its translate by $c_j$. Induction shows this is exactly the possible subset sums. Stop at the first full set and backtrack a witness. The smaller $K=306$ row uses a final extra 3 instead of 4 and checks primitivity directly. The others follow §6. Each witness satisfies the integer equality $Q(Y')=5Q(X')$.

| $K$ | Switches available | $M$ | First full set | $Q(X')\bmod M$ | $\gcd(D,Q(Y'))$ |
|---:|---:|---:|---:|---:|---:|
| 306 | 20 | 929 | 12 | 0 | 929 |
| 35437 | 2943 | 126025 | 22 | 16756 | 355 |
| 190537 | 15868 | 5077565 | 26 | 2031026 | 1 |

**[C]** In the middle row $v_5(D)=v_{71}(D)=1$ and $355^2\mid Q(Y')-187D$. Thus the reduced rational root matches 187 modulo 355 but is nonintegral. In the last row the matched object is only the numerator of the 187 word modulo $D_0$. The denominator differs, and no matching of roots is inferred there.

### Verification contract

**[C]** Run the supplied **replay.sh** with Bash and Python 3. It uses the standard library, enforces **ulimit -v 240000** and **timeout 12s** per script, and exits on any failed assertion. The complete replay returned **PASS, 0 errors** in 8.72 seconds on the verification host, within the 20-second total budget. The per-block file **matrix.tsv** records the input label, zero-based position, length, gcd, height, radical, both minimal discriminants and conductors, and quality floors. The model pairs in **curves.txt** were computed independently using [PARI/GP 2.15.4](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Elliptic_curves.html) with **ellminimalmodel** and **ellglobalred**. Replay recomputes the formulas and compares the saved pairs, without requiring PARI. The optional **regenerate.py** rebuilds the factor and model files with PARI, and a second generation matched both byte for byte. The $K=306$ signature is calculated separately from its certified factors and local row. The remaining scripts check cross-eliminations, compressed-coordinate products, run transitions, peak collisions, transfer, perturbations and the polynomial census. Finite controls test identities and counterexamples. They cannot verify an asymptotic conjecture.

**[P] Certificate details.** Factor lists in **factors.txt** are hints. Replay divides out every power and requires remainder 1. Below 10,000 primality is by trial division. Above that, for each prime $l\mid p-1$ it recursively proves the factorization and finds an $a$ with $a^{p-1}=1\bmod p$ and $\gcd(a^{(p-1)/l}-1,p)=1$. For every prime divisor of $p$ the multiplicative order then contains the full $l$-part of $p-1$. Hence each such divisor is at least $p$, proving primality. There are 28,058 checked factor lists.

**[P]** Decimal floors use integer bounds for $2^{68}\log n$. Write $n=2^a u,\ 1\le u<2$. Use the first 28 odd powers of $1/3$ in $2\operatorname{atanh}(1/3)=\log2$, and the first nine odd powers of $(v-1)/(v+1)$ in $16\operatorname{atanh}((v-1)/(v+1))$, where $v=2^{-80}\lfloor2^{80}u^{1/8}\rfloor$ is found by integer square roots. The latter argument is below $1/20$. The geometric tail after the last retained term is bounded by the first omitted power divided by its exponent and by $1-z^2$, with the stated multiplier. Each scaled tail is below 1, the eighth-root rounding costs less than one scaled unit, and flooring each term costs less than 1. With $a<8192$, the total error is below $2^{18}$ scaled units. Lower and upper quotient floors must agree or exact integer powers must certify a boundary. There are no floating-point decisions.

## 9. What would close the gap?

**[P] A sufficient quantitative input, with its actual threshold.** On the primitive signed tuples of §4 for $q=3,d=1$, taken at minimum roots, suppose that for some fixed $0<\epsilon<1$ one can enforce
$$
 (1-\epsilon)h_T\le r_T+c_*K+o(K),\qquad
 c_*<(1-\epsilon)\log3,                                      \tag{4}
$$
including the structured exceptional loci, for all sufficiently large periods. Then there are only finitely many nontrivial cycles. Indeed $h_T=K\log3+o(K)$ and $r_T=o(K)$ by §3 under ABC or the two-log input. Divide (4) by $K$ and take the limit. Equality of the leading coefficients would leave no linear contradiction. An effective uniform cutoff plus a certified finite exclusion up to that cutoff would give absence. No such cutoff or finite exclusion is being asserted.

**[R] [H]** Equation (4) specifies the missing estimate. There is no independent justification for assuming it. Dropping all exceptions on general signed tuples is false even with no proper zero subsum. Repeating $x=1,a=2$ gives $h_T=K\log4,\ r_T=\log6$ and one negative term. Excluding repetitions is necessary for this strategy. A proof still has to handle the linear sections forced by the monomials. There is no canonical weakest stronger axiom identified here.

| Route | Verdict |
|---|---|
| Full product and contiguous products | **[P]** Exact cancellation to the same primitive affine triples. |
| Ordinary ABC and classical Szpiro | **[P]** Force global radical growth and constrain exceptional blocks. A fixed exponent does not exploit a surplus shrinking to zero. |
| Higher-dimensional estimates | **[P] [R]** Union truncation has the required scale. Standard exceptional-set freedom and varying dimension remain unaddressed. |
| Order data and small joint moduli | **[P]** Every residue is possible in the proved range, even under exact cross-map transfer and bounded discrepancy. |
| Polynomial ABC | **[P] [R]** The separable inequality survives on the controls. The unshifted linear map has no nontrivial polynomial cycle, and the quadratic Frobenius family is inseparable on the full turn. |
| Absence or finiteness of integer $3x+1$ cycles | **[H]** Neither is obtained. No logical independence claim follows. |

**[P] Bottom line.** The named inputs give genuine restrictions on prime reuse and height. The exact denominator and the exceptional loci still carry information that these direct inequalities do not recover. In particular the conditional global radical bound and the simultaneous transfer theorem are compatible with each other and with all the controls.

---

## Part II: Wave 203-Astra-B (`Test 507`) — Integer Pairs in a Narrow Syracuse Band & Proposed `Test 28d`

# Wave 203-Astra-B · Integer pairs in a narrow Syracuse band

## Executive verdict

**[P] A strict power saving at every fixed width above one.** Write $\lambda=\log_2 3$, $A=12$ for valuations in $\{1,2\}$ and $A=*$ for all positive valuations. Let $L_A(X,D)$ count edges of the longest true odd trajectory with distinct vertices in $[X,2^DX]$. With $h_A$ the exact strip entropy in §3, put
$$
 b_A(D)=
 \begin{cases}
 \min\{h_A(D),\frac{1999}{2000}(D-1)\},&1<D<2,\\
 h_A(D),&D\ge2 .
 \end{cases}
$$
Then
$$
 \boxed{\displaystyle L_A(X,D)\le O_D(\log X)+X^{b_A(D)/\lambda+o(1)},
 \qquad b_A(D)<D-1.}
$$
The saving near one is arithmetic. For $1<D<2$ it also bounds all starts surviving $2\log_3 X+O(1)$ steps with a sufficiently large additive constant. Just below $\log_3 X$, the actual population still attains the symbolic exponent. Two pairs with identical signed digits in one long block, each pair agreeing internally on a second long block, must have identical signed digits in the intervening short block. The proof uses an integer divisible by a large power of 3 on one side and a large power of 2 on the other. The argument uses distinct columns and extends to slowly moving corridors.

**[R] The killed walk alone cannot give this conclusion.** In bits per odd step the symbolic answer is *exactly* $D-1$ up to $D=3-\lambda$ for $12$ and $D=\lambda$ for $*$. The latter equality range was already identified by Wave 138A, Test 244. The survival radius is below one even where the word count grows exponentially.

**[P][C] Proposed Test 28d.** A sparse map with just $d=1,37$ passes $F_1,B_2$ on every path and has a distinct ray of order $j^{32}$, valuations at most 7 and positive entropy in every empirical shortcut limit. The controller is certified by a finite integer computation. Its offset cap is minimal for an interior edit under these tests. This strengthens the inverse test passed by 28c. It uses a larger alphabet than P3 and has a smaller proved entropy floor.

**[H]** The optimal duration exponents, subpower duration for any fixed $D>1$, polynomial escape under $F_2,B_1$ at cap 47, and true divergence remain unresolved. No Lean changes or claim about the truth of the frozen conjecture are made.

Here **[P]** marks proof, **[C]** finite exact calculation, **[R]** a refuted inference, and **[H]** an open question. Tags govern the argument or table following them. Logarithms are base two unless written $\ln$.

## 1. A two-prime gap lemma

**[P] Lemma 1.** Fix $q=3$ or $5$. For sufficiently large $n$ there are no integers $U,V$, other than the zero pair, satisfying
$$
 2^B\mid U,\quad q^n\mid V,\quad B=n\log_2 q+O(1),\qquad
 \max(|U|,|V|)\le q^{(1.1+o(1))n},\qquad |U-V|\le q^{(0.1+o(1))n}.                 \tag{1}
$$
This is a qualitative assertion along sequences with the displayed bounds. Here is a self-contained two-point proof.

If either entry vanishes, both vanish by size. Equality of nonzero entries contradicts coprimality and size. Otherwise the reduced denominator of $U/V$ is at least $q^{(0.9-o(1))n}$, since the common divisor divides $U-V$.

Suppose there are infinitely many exceptions. Take two, with $n_1\to\infty$ and $n_2/n_1\to\infty$. Set $s=100$, $r$ the nearest integer to $s n_2/n_1$, $N=r n_1\sim s n_2$, $t=39/50$. There exists a nonzero integer polynomial $P(X,Y)$ of bidegree at most $(r,s)$ and coefficient bound $\exp(O(r))$ such that at each of $(0,0),(1,1),(\infty,\infty)$ every local coefficient of index $i/r+j/s<t$ vanishes. At infinity expand $X^rY^sP(1/X,1/Y)$ at zero.

Indeed the number of linear equations is at most
$$
 3r\sum_{j=0}^{100}(t-j/100)_++O(1)<95r+O(1)
$$
against $101(r+1)$ unknowns. Matrix entries have size $\exp(O(r))$ by binomial expansion. For $M=\lceil\exp(Cr)\rceil$ the images of coefficient vectors in $\{0,\ldots,M\}^{101(r+1)}$ take at most $(M\exp(O(r)))^{95r+O(1)}$ values. Choose $C$ sufficiently large and subtract two vectors with equal image.

We need a derivative of negligible relative order nonzero at $(x_1,x_2)=(U_1/V_1,U_2/V_2)$. First $P(X,x_2)$ is nonzero as a polynomial. Otherwise $x_2$ is a root of a nonzero integer coefficient polynomial in $Y$ whose leading coefficient is smaller than its reduced denominator, contradicting the rational root test. Take a basis $f_1,\ldots,f_k$ from the coefficients of $P$ as a polynomial in $Y$, so $k\le101$. Their Wronskian $W$ is nonzero. Constant row operations can order the basis by distinct degrees, where the leading determinant is a nonzero Vandermonde in the degrees. Its integer coefficients have size $\exp(O(r))$, since the determinant size and the differentiation orders are bounded.

If $P(X,x_2)$ has order $h$ at $x_1$, replace a basis column by this nonzero linear combination, changing the determinant by a nonzero scalar. The order of $W$ there is at least $h-k+1$. At a rational root of multiplicity $a$, the $a$th power of its reduced denominator divides the leading coefficient, by factoring out the primitive linear factor $a$ times. Hence $h\le100+O(r/n_1)=o(r)$.

Set $Q=\partial_X^hP/h!$. It has integer coefficients of size $\exp(O(r))$. Its local indices at all three points are at least $t-h/r$ using bidegree $(r-h,s)$. At infinity a surviving monomial $X^i$ keeps reciprocal degree $r-i$. The nonzero integer
$$
 Z=V_1^{r-h}V_2^s Q(x_1,x_2)
$$
uses the **unreduced** entries. At zero every term contains enough $U_1,U_2$ factors to give divisibility by a power of 2 of size at least $q^{(t-o(1))N}$. Indeed $iB_1+jB_2\ge(t-o(1))N\log_2 q$. At infinity the same argument with $V_1,V_2$ gives a power of $q$ of size at least $q^{(t-o(1))N}$. At one, each factor $U_i-V_i$ in place of a scale-$q^{1.1n_i}$ factor saves $q^{(1-o(1))n_i}$ in the upper bound. Thus
$$
 q^{(2t-o(1))N}\le |Z|\le q^{(2.2-t+o(1))N}.
$$
The coefficient and term-count costs are $\exp(O(r))=q^{o(N)}$. This contradicts $3t=2.34>2.2$. ∎

## 2. The signed-pair bound

**[P] Theorem 2.** For $1<D<2$ the factor $1999/2000$ in the verdict holds for either alphabet, in fact for every fixed odd offset $d$ coprime to $q\in\{3,5\}$ in
$$
 2^{a_i}x_{i+1}=q x_i+d,\qquad x_i>0\text{ odd}.
$$
Use $\lambda_q=\log_2 q$ in the denominator. States may lie in a moving corridor $g(i)\le\log_2 x_i\le g(i)+D$, provided they are all comparable to $X$ and $g$ oscillates by $o(1)$ uniformly on every $O(\log X)$ interval.

### 2.1 Normalizing one layer bit

Take $n=\lceil\log_q X\rceil+c_0$, with the constant large enough that $2^{n\lambda_q-1}>4C_0 X$ for $x_i\le C_0X$. Use all length-$2n$ windows, losing at most $2n$ edges. In a window put $S_t=\sum_{j<t}a_j$. With $\epsilon=o(1)$ dominating the local oscillation and $O(n/X)$ offset error, put
$$
 \theta=\log_2 x_0-g(0)+\epsilon,\quad B_t=\lfloor\theta+t\lambda_q\rfloor,\quad
 u_t=B_t-S_t,\qquad b_t=B_{t+1}-B_t .
$$
Indices here are local. Summing $\log_2(1+d/(qx_j))$ gives
$0\le\theta+t\lambda_q-S_t\le D+2\epsilon<2$.
Consequently $u_t$ is a bit, forced to zero unless $\{\theta+t\lambda_q\}\le D-1+2\epsilon$. Split $\theta$ at all changes of $B_t$ and of this permission, including the boundary points. There are $O(n)$ cells.

Within a cell the integers $z_t=2^{1-u_t}x_t$ satisfy
$$
 2^{b_t}z_{t+1}=qz_t+d(2-u_t).                                                     \tag{2}
$$
At each fixed column the $z_t$ are distinct across windows since the $x_t$ are distinct odd numbers. Any $n$ consecutive bits determine the starting $z$ modulo $2^{\sum b}$ by (2). This modulus exceeds even the diameter of the signed difference range. Hence each such bit block identifies its row, and its **signed difference** identifies the corresponding integer difference. Conversely a difference at the right endpoint determines all preceding bit differences, one at a time modulo $q$ in (2), because $-1,0,1$ are distinct and $d$ is a unit.

Put $m=\lfloor n/10\rfloor$, $M=(D-1)n/10$. Partition the $2n$ digit positions as follows.

| Block | $C$ | $E$ | $G$ | $F$ |
|---|---:|---:|---:|---:|
| Length | $n-m$ | $m$ | $n-m$ | $m$ |
| Permitted bit positions up to $o(n)$ | $9M$ | $M$ | $9M$ | $M$ |

The last row follows uniformly from irrational rotation. For each nonzero fixed harmonic the normalized geometric sum tends uniformly to zero. Approximating interval indicators above and below by trigonometric polynomials, then using a finite grid for the endpoints, gives uniformity even for the varying arcs. An elementary approximation uses continuous piecewise-linear envelopes convolved with the nonnegative kernels $k^{-1}|\sum_{j<k} e^{2\pi i jx}|^2$, of integral one and vanishing mass outside any fixed neighborhood of zero.

### 2.2 The additional restriction on pairs

Count ordered pairs of rows agreeing on $G$. Write $\Delta$ for first row minus second. Since $\Delta G=0$, $\Delta F$ determines the integer difference at the start of $G$, and therefore $\Delta(CE)$ backwards. This gives at most $3^{M+o(n)}$ different signed pasts.

**The crucial second implication is $\Delta C\Rightarrow\Delta E$ among these pairs.** Subtract two pairs with the same $\Delta C$, using $w$ for the resulting four-term combination of $z$ and $e$ for that of $u$. On $C,G$ one has $e=0$. By (2), at the start of $E$ we have $w=q^{n-m}b$ and at its end $w=2^{B_G}a$, where $B_J$ denotes the sum of $b_t$ over block $J$. Both $a,b$ have size $O(q^m)$ by the height bound. Iteration over $E$ gives
$$
 2^{B_E+B_G}a-q^n b
 =-d\sum_{j=0}^{m-1}q^{m-1-j}2^{B_{E,<j}}e_{E,j}=O(mq^m).
$$
Here $B_{E,<j}=j\lambda_q+O(1)$ and $|e_{E,j}|\le2$. Lemma 1 gives $a=b=0$ for large $n$. Equality of the two integer differences at the end of $E$ now recovers equal signed pasts. This last step compares two separately decoded pairs. It never tries to decode five residues modulo three.

### 2.3 Counting the pairs

Write $R$ for the number of rows and $P$ for the pair count in a cell. In the following exponents suppress additive $o(n)$ errors. Cauchy–Schwarz gives $P\ge R^2 2^{-9M}$. For a fixed signed past of weight $w$ there are at most $2^{10M-w}$ pairs by injectivity of $CE$. Each nonzero sign fixes both bits. Let $H$ denote binary entropy and $w_J$ the number of nonzero signs on $J$.

| Cases | Upper bound for $\log_2 P_{\rm case}/M$ | Reason |
|---|---:|---|
| $w_E<2M/5$ | $10+H(2/5)$ | Choose the first $EG$, then flip a small subset of $E$. Both $EG$ blocks identify their rows. |
| $w_E\ge2M/5,\ w_C>M/5$ | $9.4+\log_2 3$ | At most $3^M$ signed pasts by $\Delta F$, each of weight at least $0.6M$. |
| $w_E\ge2M/5,\ w_C\le M/5$ | $9.6+9H(1/45)$ | At weight $j$ on $C$, at most $\binom{9M}{j}2^j$ choices determine the past. The $2^j$ cancels in the multiplicity bound. |

The binomial bound $\sum_{j\le pt}\binom tj\le 2^{tH(p)}$ for $p\le1/2$ follows by weighting with $p^j(1-p)^{t-j}$. Rounding and the $o(n)$ slot errors have no effect on the exponents. All three entries are strictly below $10.99$ by the integer comparisons in the replay. Thus $2\log_2 R\le19.99M+o(n)$. Summing over the cells gives the claimed exponent. ∎

**[P] Scope.** Distinctness at each column suffices. The proof also bounds a family of separate paths with distinct states at each common time. For the true two-letter graph this applies to *all* length-$2n$ survivors, by the unique inverse $(2^a y-1)/3$ with $a=1$ for $y=2\bmod3$ and $a=2$ for $y=1\bmod3$. There is no inverse for a multiple of 3. In fact the true **full-alphabet graph is also a partial bijection in every fixed band with $D\le2$**. Two incoming valuations for the same endpoint have the same parity by reduction modulo three. If the smaller predecessor is $x$, the larger one is $4^j x+(4^j-1)/3\ge4x+1$ for some $j\ge1$. They cannot both lie in the band. Thus for $1<D<2$ the signed-pair bound controls the entire length-$2n$ surviving population even in the full alphabet, including cyclic starts. At larger widths a single distinct path still supplies distinct columns.

## 3. Exact strip entropy and the crossover

**[P] Theorem 3.** For $A=12,*$ let $\mathcal W_r(D)$ consist of words for which $H_j=j\lambda_q-S_j$, including $H_0=0$, has range at most $D$. The following formulas determine the entropy for every real $D\ge1$. For $q=5,A=12$ the strip empties after $D/(\lambda_5-2)$ steps, so take $h=-\infty$ and radius zero. Otherwise define
$$
 I(u)=\{i\in\mathbb Z_{\ge0}:u+i<D\},\quad Ru=\{u+\lambda_q\},
 \qquad M(u)_{ij}=\mathbf1_{\lfloor u+\lambda_q\rfloor+i-j\in A},
 \quad i\in I(u),\ j\in I(Ru).
$$
Here $*$ denotes the positive integers. With $P_r(u)=M(u)\cdots M(R^{r-1}u)$, let $\ell_r,U_r$ be the minimum and maximum row sums over all phases and all rows. Then
$$
 \boxed{\displaystyle
 h=\lim_r r^{-1}\log_2|\mathcal W_r(D)|
 =\sup_r r^{-1}\log_2\ell_r=\inf_r r^{-1}\log_2 U_r .}                            \tag{3}
$$
For $q=3$ put $\alpha=\lambda-1,\ \beta=2-\lambda$. The closed forms and strict thresholds are
$$
 \begin{aligned}
 h_{12}(1+e)&=e &&(0\le e\le\beta), & h_{12}(1+e)&<e &&(e>\beta),\\
 h_*(1+e)&=e &&(0\le e\le\alpha), &h_*(1+e)&<e &&(e>\alpha).
 \end{aligned}                                                                  \tag{4}
$$
In both cases $h>0$ for every $D>1$. Formula (3) is a converging two-sided specification beyond the elementary pieces. A phase-independent finite matrix would generally change the walk.

**Proof of (3).** From height $u+i$ the next phase is $Ru$ and the indicated letter is forced for each next layer $j$. There is a fixed $k=k(D,q)$ for which every product of $k$ consecutive matrices is strictly positive. For tripling the two moves on layers are stay or decrease by one without a phase wrap, stay or increase by one with a wrap. The top available layer can only drop by at most one without a wrap, and rise by at most one with a wrap. From an arbitrary row, reachable layers remain an interval. Its lower end reaches zero after sufficiently many nonwraps, and its upper end reaches the top after sufficiently many wraps, staying there thereafter. Both counts grow uniformly because the wrap count is $\lfloor u+k\alpha\rfloor$. Full tripling includes these moves. At multiplier 5 the full alphabet permits immediate descent to layer zero and ascent by at least one until capped. Thus the row sums of $P_r(u)$ for a fixed $u$ differ by at most a constant factor independent of $r$, since the initial $k$-step matrix has entries between one and a fixed constant and multiplies the same remaining column of row sums.

For fixed block length $l$, decompose a long product into $l$-step products. The logarithms of the phasewise minimum and maximum row sums add as lower and upper bounds, up to a bounded remainder. They are step functions with finitely many cuts. Uniform rotation by $l\lambda_q$ makes their time averages converge uniformly to their integrals. The integrals differ by $O(1)$ independently of $l$ by the row comparison. Dividing by $l$ and letting $l$ grow proves a common uniform rate. Supermultiplicativity of $\ell_r$ and submultiplicativity of $U_r$ give the sup and inf.

The union over starting heights in the half-open strip costs only $O_D(r)$ choices of layer and phase cell, cut at $\{-j\lambda_q\},\{D-j\lambda_q\}$. For the closed strip a path can touch the exact top at most once by irrationality. Split at that visit, removing at most two incident steps with boundedly many letters. The two remaining half-open pieces and the choice of split have the same upper exponential rate. This proves (3).

**Proof of (4).** For $0\le e\le1$ the second layer is available at phases $u<e$. Without transition restrictions, this gives $e$ bits per step by rotation. In a nonwrap the only forbidden bit pair for either alphabet is $0\to1$, possible on a positive-length phase set exactly when $e>\alpha$. In a wrap, $1\to0$ requires letter 3, forbidden only for $12$, on a positive-length phase set exactly when $e>\beta$. Below the indicated thresholds every choice works. Above them select a positive density of disjoint forbidden-pair locations, each reducing four choices to at most three. This includes $D=2$. For $D=m+f>2$ with integer $m$ and $0\le f<1$, even unrestricted layer choices give
$\log_2 m+f\log_2(1+1/m)<D-1$.
Monotonicity gives positivity. ∎

**[P] Weighted radius.** The killed operator on bounded functions is
$$
 Kf(h)=\sum_{a\in A:\ 0\le h+\lambda_q-a\le D}2^{-a} f(h+\lambda_q-a).
$$
The exact reference survival from $h$ is $K^r1(h)$. Each path has weight $q^{-r}2^{h_r-h}$, so the norm growth radius is
$$
 \rho_A(D)=\lim_r\|K^r\|_\infty^{1/r}=2^{h_A(D)}/q .
$$
For full valuations let $p=1/\lambda_q$. Weight words by the probability product of $p(1-p)^{a-1}$. On the strip the weights are within a constant factor of $2^{-r\lambda_q H(p)}$, whence $h_*\le\lambda_q H(p)<\lambda_q$. In fact a fixed sufficiently long run of ones exits, so disjoint blocks give strict loss from this ceiling. For tripling and $12$ the same argument with letter probabilities $\beta,\alpha$ gives $h_{12}<H(\alpha)<1$. Directly, the unconfined reference survival is $(3/4)^r$ and the forbidden run gives $\rho_{12}<3/4$ at finite width. **[R]** No transition at $\rho=1$ separates logarithmic from polynomial duration. The count changes from zero to positive entropy at $D=1$, equivalently $\rho=1/3$ there for tripling. The true duration threshold above one is unknown.

**[P] Finite integers.** A fixed affine word $w$ has one odd starting class modulo $2^{S_r+1}$. Inductively lifting a prefix by its modulus changes the endpoint by twice an odd multiple of a free integer, which realizes the next valuation class uniquely. For each prefix write $x_j=(q^j x+Q_j)/2^{S_j}$ with $Q_0=0,\ Q_{j+1}=qQ_j+d2^{S_j}$. Intersect the real intervals
$$
 J_w=\bigcap_{j=0}^r [(2^{S_j}X-Q_j)/q^j,(2^{S_j+D}X-Q_j)/q^j].
$$
For $J_w=[l,u]$, its exact contribution is
$\lfloor(u-c_w)/2^{S_r+1}\rfloor-\lceil(l-c_w)/2^{S_r+1}\rceil+1$ for class $c_w$, and zero for the empty interval. Dividing the sum by the odd population gives exact finite survival. Splitting after $k$ letters gives a class for the middle vertex modulo $q^k 2^{1+S_r-S_k}$, by the backward congruence and Chinese remaindering. Its size is $\asymp_D q^r$ on confined short paths. Charging this modulus separately to both halves would spend the same height twice.

For $r\to\infty$ with $r=O(\log X)$ and finite $h_A(D)$ the power bound from charging each cylinder separately is
$$
 \#\mathrm{survivors}\le O_D(1)(1+Xq^{-r})\,2^{rh_A(D)+o(r)}.                       \tag{5}
$$
Indeed the physical error only enlarges the strip by $o(1)$. For any fixed word length $k$ the language stabilizes as width decreases to $D$ from above, since only finitely many letters can occur. Cut into $k$-blocks and let $k$ increase, using (3). This also proves right continuity of $h$. Optimizing (5) puts $r$ at $\log_q X+O(1)$ since $0\le h<\lambda_q$. A distinct chain gives at least $L-r+1$ surviving starts if $L\ge r$. For moving strips use the same language estimate and uniqueness per word at this horizon. This proves the symbolic half of the verdict. At width one in a fixed band, taking $r=\lceil\log_q X\rceil+O(1)$, the phase ambiguity is $O(r/X)$ and at most two indices can be ambiguous in one phase cell. Indeed indices separated by $j\le r/2$ have phase distance $\gg q^{-j}$ by the integer gap between $q^j$ and a power of two. The $O(r)$ cells therefore give $O(\log X)$ duration.

**[P] Matching lower bound up to the crossover from below.** Let $N_r$ count starts surviving $r$ steps, without a distinctness requirement. For fixed $D>1$, $q=3$, either alphabet, and $r\to\infty$ with $X/3^r\to\infty$,
$$
 N_r=(X/3^r)\,2^{r h_A(D)+o(r)} .                                               \tag{5a}
$$
For clarity, $h$ is also left continuous above one. At any fixed block length the integral of the log phasewise minimum row sum is continuous in $D$ by boundedness and pointwise stability outside finitely many cuts. Divided by the block length these integrals are lower bounds converging to $h$ by the proof of (3). This gives lower semicontinuity, hence left continuity by monotonicity.

Fix small $\delta>0$ with $D-4\delta>1$. Count words from a single fixed starting height in $[2\delta,D-2\delta)$ staying in that strip. By (3) and its uniform proof there are $2^{r h_A(D-4\delta)+o(r)}$ of them. Each admits an initial real log-height interval of radius $\delta$ about that height, of physical length $\gg_\delta X$. Every start in this interval in its odd class follows the word and stays inside the original band. Indeed up to a first exit the accumulated logarithmic error is $O(r/X)<\delta$, precluding the exit. Each class contributes $\gg_{\delta,D}X/3^r$ actual integers, and different words count disjoint starts. Let $\delta\downarrow0$ and use (5).

In particular at $r=\lfloor\log_3 X-\sqrt{\log_3 X}\rfloor$ the full symbolic exponent $h_A(D)/\lambda$ occurs in the **actual population**. At $2n=2\log_3 X+O(1)$, §2 bounds the entire population by $X^{(1999/2000)(D-1)/\lambda+o(1)}$ for $1<D<2$. Thus on each equality interval of (4) there is a strict drop even after counting integers. This comparison uses no independence beyond the initial cylinder.

### Exact entropy certificates

**[C]** Each cell lists $|\mathcal W_{12}|$, $|\mathcal W_{32}|$ and an interval for $8192h$. For $r=1024$ the lower integer is $\lfloor\log_2\ell_r^8\rfloor$ and the upper one is $1+\lfloor\log_2U_r^8\rfloor$. Full integers appear in the product table of the replay. For the exact closed word counts split at the uniquely attained minimum of $H_j$. If $p_j^\pm$ count walks from zero in $[0,D]$ with increments $\pm(\lambda_q-a)$, the answer is $\sum_{j=0}^r p_j^-p_{r-j}^+$. Power comparisons implement all cuts, including fractional widths.

| $D$ | Tripling $12$ | Tripling $*$ | Quintupling $*$ |
|---:|---:|---:|---:|
| 1 | 13, 33, [0,1] | 13, 33, [0,1] | 13, 33, [0,1] |
| 5/4 | 112, 9344, [2040,2065] | 112, 9344, [2040,2065] | 64, 6272, [2024,2065] |
| 3/2 | 392, 603648, [3794,3816] | 896, 2359296, [4088,4105] | 1216, 2359296, [4080,4113] |
| 7/4 | 792, 6258688, [4760,4782] | 2592, 80289792, [5568,5591] | 17152, 838860800, [6128,6169] |
| 2 | 1331, 33102149, [5450,5464] | 9072, 2125764000, [6776,6785] | 53248, 141733920768, [8192,8193] |
| 3 | 2981, 623817036, [6760,6781] | 84985, 1043518283775, [9174,9195] | 1788696, 2869960745453319, [11968,11976] |
| 4 | 3738, 1689482830, [7264,7290] | 303913, 21464960914075, [10288,10321] | 11807847, 622939124295620397, [14043,14059] |

**[C]** Quintupling $12$ has zero length-32 words throughout, with one length-12 word at $D=4$ and zero in the other rows. At $D=2$ the tripling duration exponents are bounded above by $5464/(8192\lambda)$ and $6785/(8192\lambda)$, respectively.

## 4. Polynomial corridors

**[P] Corollary.** Suppose an escaping true odd orbit eventually satisfies $c j^p\le x_j\le C j^p$, $p>0$, and uses alphabet $A$. Put $D=\log_2(C/c)$. Necessarily
$$
 D>1,\qquad b_A(D)\ge\lambda/p,\qquad
 \frac1p\le h_{\rm shortcut}\le h_A(D)/\lambda
$$
for every empirical shortcut parity limit. In particular if $D<2$ then
$$
 D\ge1+\frac{2000\lambda}{1999p}.
$$
For $p=32$ this strictly strengthens the Wave 202 floor. For any finite corridor the binary case needs $p>\lambda/H(\alpha)$, and the full case needs $p>1/H(1/\lambda)$.

Indeed take $[N,2N]$, $X=N^p$, $g(j)=\log_2 c+p\log_2 j$. The oscillation on logarithmic windows is $O((\log N)/N)$. The length $N$ forces the inequality by §§2–3. At $D\le1$ the zero symbolic rate alone contradicts this length. Taking widths slightly larger also covers liminf and limsup constants by passage to the limit.

For the entropy floor, use the shortcut map dividing by two once each step. The first $2N$ states are distinct and $O(N^p)$ including intervening evens. A parity block of length $r$ fixes its start modulo $2^r$ by the affine recursion. Thus $N$ windows at $r=\lceil p\log_2 N\rceil+O(1)$ are distinct for a large enough constant. Their uniform entropy is $\log_2 N$. Splitting into fixed $l$-blocks and a remainder bounds this by $\lfloor r/l\rfloor(H_l+o(1))+l$ on an empirical subsequence, since shifts by $\le r$ cost $O(r/N)$ in block frequencies. The limit is stationary by telescoping. Divide by $r$ and take the infimum over $l$. For the upper bound, each fixed odd word occurring arbitrarily late has range at most $D$ on passing to the limit. Valuations are eventually bounded, and length-$l$ shortcut windows concatenate $l/\lambda+O_D(1)$ complete codes $10^{a-1}$ with bounded end fragments. Apply (3) and the entropy bound by log support size. ∎

## 5. Test 28d with the genuine two-step inverse

**[P] Local rules.** $F_L$ means that each observed word of length at most $L$ is the true word from its actual input. $B_b$ means that inverse iteration $z\mapsto(2^a z-1)/3$ along every such word of length at most $b$, starting at its actual output, gives positive odd integers. Put $\delta_i=2^{a_i}x_{i+1}-3x_i-1$. For one step the tests are $2^{a_i+1}\mid\delta_i$ and $3\mid\delta_i$ respectively. Given the one-step tests, the second forward test requires $2^{a_i+a_{i+1}+1}\mid\delta_i$, since the genuine successor differs by $\delta_i/2^{a_i}$. The second backward test requires $9\mid\delta_i$ on the second edge since its reconstructed input differs by $\delta_i/3$. All integral inverses are positive odd. Thus with $1\le d\le47$ interior edits are precisely the following possibilities, subject to the stated letters.

| Tests | Nonzero $\delta$ | Action on an eligible input |
|---|---:|---|
| $F_1,B_2$ | 36 | $T(x)+18$ on letter 1 |
| $F_2,B_1$ | 24 | $T(x)+12$ on a genuine pair 11 |

Here $T$ is true odd tripling. Either rule may always use $T$ instead. In particular a cap below 37 cannot change an interior $F_1,B_2$ edge.

### 5.1 Finite return certificate

**[C]** Let $K=18$, $H=20$, $A_0=7$. A state is an odd residue modulo $2^K$. At a representative $x$, compute $a=v_2(3x+1)$, rejecting $a>A_0$. For each allowed action with successor $y$ form the set $Y$ of all $2^a$ odd lifts of $y\bmod 2^{K-a}$ modulo $2^K$. These are exactly the possible output classes, since adding $2^K t$ changes the image by $3\cdot2^{K-a}t$. Rejection of high valuations is also independent of the lift.

For a return set $R$ define $V_0=0$ on $R$ and $-\infty$ elsewhere. For each of the two rewards $f$ compute
$$
 V_l(x)=\max\left(V_{l-1}(x),\, f(a)+\max_{\rm action}\min_{z\in Y} V_{l-1}(z)\right),
 \qquad f_c(a)=100a-159,\quad f_e(a)=158-100a .
$$
Keep only $x\in R$ with $V_H(x)>0$, first for $f_c$ and then for $f_e$ with the updated set. Repeat until stable. Retain an earlier optimum on ties, testing the unedited edge first. The starting set is $3\bmod4$ for the first game and $7\bmod8$ for the second.

| Game | Set sizes after successive pairs of passes, including initial size |
|---|---|
| $F_1,B_2$ | 65536, 65535, 65477, 65377, 65277, 65178, 65113, 65096, 65096 |
| $F_2,B_1$ | 32768, 26808, 1479, 0, 0 |

**[P][C]** The recurrence is exact for a controller seeing only the current residue with an adversary choosing the next lift. The maximum includes stopping at an anchor. A positive score forces a nonempty block. The verifier also expands every input lift directly and evaluates the chosen policies again. The surviving first game includes residue 3. From each of its anchors it guarantees a return in $1\le k\le20$ steps, $a\le7$, with total $s$ satisfying respectively
$$
 100s-159k\ge5\quad\text{or}\quad158k-100s\ge644.                                \tag{6}
$$
**[R]** Emptiness in the second game rules out just this uniform return scheme. Any viable subset for these rules would survive every deletion by monotonicity. Lift choices on a real trajectory may also be exploited with more information or a different horizon.

### 5.2 A single escaping map

**[P] Theorem 4, using (6).** For any integer $32\le p\le2^{22}$ there is a time-independent sparse map of the first kind with $x_j\asymp j^p$. It has positive entropy in every empirical shortcut limit. We specify $p=32$ for the numerical control.

Let $M_0=2^{2048}+3$, $J=2^{30}$, $T_0=2^{20}$, $x_0=M_0$, $G_j=(1+j/J)^p$, $W_j=3^j/2^{S_j}$, $Z_j=\log_2(W_j/G_j)$. Fix an infinite binary feed $\xi$. At a block boundary $j$, use the expanding policy of (6) if
$$
 Z_j < \tau_{\lfloor j/T_0\rfloor},\qquad \tau_l=512+1024\xi_l,
$$
and the contracting one otherwise. Execute a full policy block, including when it crosses a clock boundary. The test uses only integer powers.

On 20 steps the change in $\log_2 G$ is less than 1, since $20p/J\le5/64<\ln2$. At a boundary the expansion increases $Z$ by more than 5 and at most 12. The contraction decreases it by at least $1/20$ and at most 110, by (6) and $1.58<\lambda<1.59$. Any prefix changes it by between $-110$ and 12. Thus the boundary values stay in $[0,1548]$ and all values in $[-110,1560]$. During a constant-target interval it takes at most $20(1548\cdot20+2)+40<T_0$ odd steps to enter the invariant boundary interval $[\tau_l-110,\tau_l+12]$. This allows for a straddling initial block. In particular
$$
 |Z_{(l+1)T_0}-\tau_l|\le220.                                                        \tag{7}
$$

Each edge has $d_i=1$ or $37$. Telescoping gives
$$
 Q_j=x_j/W_j=M_0+\sum_{i<j} d_i/(3W_i).
$$
It increases to a finite limit since $W_i\ge2^{-110}G_i$, proving the stated growth. To verify distinctness we use the repository's proved Wave 41 inequality
$\|h\lambda\|\ge\log_2(4/3)h^{-9}$ for $h\ge1$
(**distToInt_mul_log2_three_ge_pow_nine** in **ResonantTwistedConservationAndFejerEnergy**). This is the only two-log estimate used here. The band theorem is independent of it.

If $x_i=x_{i+h}$ then $W_{i+h}<W_i$, hence $(1+h/(J+i))^p<2^{1670}$ and $h<2^{64}(J+i)$. But
$$
 \frac{\ln(4/3)}{h^9}
 \le \ln(W_i/W_{i+h})=\ln(Q_{i+h}/Q_i)
 \le \frac{37\cdot2^{110}h}{3M_0G_i}.
$$
This is impossible since $h^{10}/G_i<2^{640}J^{10}=2^{940}$ and $\ln(4/3)>1/4$. The initial state is a unit modulo three and so are all successors. Define the chosen edges on this distinct ray and use $T$ elsewhere. The local rules prove $F_1,B_2$ globally, including paths entering the ray. Its support through $X$ is $O(X^{1/p})$ and it fixes 1. ∎

**[P] Entropy.** Use a normal feed, for instance the concatenation of all binary words by length and then lexicographic order, including leading zeros. For a fixed pattern the internal frequency in a uniform $k$-word has variance $O(1/k)$ by disjoint-block independence. Thus the exceptional fraction at each fixed tolerance tends to zero, even its total length in a partial list is $o(k2^k)$, and list boundaries cost a vanishing fraction. This proves normality since preceding levels have order $k2^k$ bits.

At sufficiently late times, for fixed sample length, the change in $\log_2G$ across the sample is less than 1. Consecutive clock readings of (7) then identify the target change from the observed $\log_2 W$ increment with error at most $441<512$. The three possible changes are $0,\pm1024$. A string of changes determines the feed substring up to its first bit. A shortcut window of length $l$ contains at least $l/(\lambda T_0)-O(1)$ whole clock intervals at late times, since $S_{i+k}-S_i=\lambda k+O(1)$ there, with the above uniform $Z$ bounds. Each 1 in the code marks an odd step. Trying the phase of the first complete odd step modulo $T_0$ costs at most $T_0$ alignments. Each feed index serves at most $O(7T_0)$ starting positions per alignment. By normality any fixed shortcut window has upper limiting frequency at most $O_{T_0}(1)2^{-l/(\lambda T_0)}$. The largest-atom bound gives entropy at least $1/(\lambda T_0)$ bits per halving. At $p=2^{22}$ this even exceeds $1/p$. No $1/20$ floor is claimed for 28d.

**[P] Consequences.** Changing an arbitrary subset of the square-indexed bits of the normal feed preserves normality by zero density. Different feeds give distinct rays by (7). Uncountably many therefore have infinitely many edits, since eventually unedited trajectories form a countable set. The hypotheses of Wave 202-B Theorem 5 hold verbatim by the unit, sparsity, positivity and bounded-offset checks above. Consequently its spatial $3^n$ laws, summable initial-period variation, zero-frequency identity $S_V(0)+\widehat\mu_V(0)=\tfrac12\ln(4/3)$, positive first-entry flux $F_R$ and $\liminf E_L\ge F_R^2$ apply. The transfer conclusion uses that theorem as an established input.

### 5.3 The missing condition for the forward test

**[P]** There is an exact change of variables on controlled walks. For an $F_2,B_1$ walk write $x_{i+1}=T(x_i)+12e_i$ and $y_i=T(x_i)$. An edit requires the letters at $i,i+1$ to be 11. Therefore
$$
 y_{i+1}=T(y_i)+18e_i,\qquad v_2(3y_i+1)=a_{i+1}.
$$
For $i\ge1$ a nonzero $e_i$ now requires the **previous** as well as the current $y$-letter to be 1. Conversely given this restricted $y$ walk, put $x_{i+1}=y_i+12e_i$. Then $T(x_{i+1})=y_{i+1}$ and the $x$ walk from index one passes $F_2,B_1$. Distinct $y$ imply distinct lifted $x$ by applying $T$. This is a walk identity, without a claim that projecting distinct $x$ always preserves distinctness. **[C]** The 28d prefix has 228 edits violating the preceding-letter condition.

**[P] A binary limitation on uniform steering.** In either game, balanced binary paths of length $r$ and $S_r=\lambda r+O(1)$ have $(\beta+o(1))r$ ones. Even allowing both choices at every one, the union of all possible input cylinders has relative odd Haar mass at most
$$
 2^{(H(\beta)+\beta-\lambda+o(1))r}.
$$
For a prescribed word and offset list the same lifting argument as in §3 gives mass $2^{-S_r}$. Count the words by the binomial bound and the edits by the number of ones. The exponent is negative already from $H\le1$ and $\lambda>3/2$. Hence no fixed open residue class supports such steering for every lift at every horizon. **[R]** Zero Haar mass does not exclude an individual positive integer. The seven-letter construction avoids that obstruction.

## 6. Exact control matrix

### Structural checks

**[P]** Every bounded-offset tripling path at high scale has the same $o(1)$ local logarithmic error on $O(\log X)$ steps. Thus the strip language is a valid geometric envelope for these controls. The integer step (2) needs a common offset. With variable $d_i$ its right side contains $d_i(2-u_i)$ and equality of layer digits no longer cancels the forcing. The reference Haar probabilities likewise describe the affine cylinders, with no general license to multiply them along a selected edited orbit.

| Control | Strip and packing test | What separates it |
|---|---|---|
| True $3x+1$ | Both theorems, both alphabets | Exact coefficient in every column |
| $3x-1,\ 3x+5$ | Same bounds on distinct large states | Same packing, wrong target inverse already modulo 3. Cycles violate distinctness. |
| $5x+1$ | Use $\lambda_5$ in both proofs. Binary duration is bounded independently of $X$. | Target discrepancy $2x$ fails $F_1$. The full strip still has exponentially decreasing reference survival. |
| 28b | Binary moving width one, polynomial | Variable forcing, first valuation failures |
| 28c P2 and P3 | Polynomial, respectively binary and ternary on the ray | Variable forcing despite $F_1,B_1$. Both fail $B_2$. |
| 28d | Polynomial with $a\le7$ on the ray | Even $F_1,B_2$ permits variable forcing |
| Mod-768 | After the first image every multiplier is at least $3/2$ | All images are $5\bmod6$ and thereafter the letter is 1. An unconditional input histogram cannot be iterated as independent draws. |

**[R]** A sign-specific conclusion from this packing principle would be unjustified. Nor does the saving exclude every polynomial corridor. The edited rays test the hypotheses, with no assertion that every one violates the numerical power bound at its own width.

### Actual windows

**[C]** Counts of failed tests among 4,096 edges and 4,095 adjacent pairs use direct forward iteration and direct integral inverse reconstruction against $3x+1$. The two halves of every 20-edge window, split after nine steps, were also checked by iterating the affine numerator with the observed offsets. The last column counts halves where replacing the offset list by all ones fails with the **native** multiplier, out of 8,154.

| Map | $S_{4096}$ | max $a$ | $F_1$ | $F_2$ | $B_1$ | $B_2$ | Changed halves |
|---|---:|---:|---:|---:|---:|---:|---:|
| True | 8054 | 11 | 0 | 0 | 0 | 0 | 0 |
| 28b | 6330 | 2 | 1410 | 3232 | 0 | 2151 | 8154 |
| P2 | 6381 | 2 | 0 | 2368 | 0 | 2067 | 8150 |
| P3 | 6381 | 3 | 0 | 2161 | 0 | 1960 | 8151 |
| 28d | 5982 | 7 | 0 | 1653 | 0 | 0 | 8076 |
| Mod-768 | 4096 | 1 | 2080 | 3113 | 0 | 2079 | 8141 |
| $5x+1$ | 8246 | 14 | 4096 | 4095 | 2726 | 3629 | 0 |
| $3x-1$ | 6436 | 4 | 4096 | 4095 | 4096 | 4095 | 8154 |
| $3x+5$ | 6502 | 5 | 1445 | 4095 | 4096 | 4095 | 8154 |

The true, P2 and P3 starts are $2^{161}-1$. The 28b start is $12\cdot2^{80}+1$. The final four starts are $1,7,17,187$ respectively. The sparse controls follow Wave 202-B §§1 and 4 with the lexicographic feed. The 28d offset counts are 2,443 genuine and 1,653 edited.

### Crossover counts

**[C]** At $X=2^{14}$ take $r=\lfloor\log_q X\rfloor$. Entries give binary survivors / all survivors / distinct surviving full words. Direct enumeration agrees with independent progression intersection. For each observed word the replay also checks the start, end and mixed middle class. At widths 1 and 2 it checks uniqueness of all in-band one-step images and of the surviving endpoints for all four affine maps. The odd populations in the four columns are $8192,24576,57344,122880$.

| Map | $r$ | $D=1$ | $D=2$ | $D=3$ | $D=4$ |
|---|---:|---|---|---|---|
| True and all sparse controls | 8 | 1/1/1 | 151/352/308 | 845/3870/1869 | 2556/17553/5223 |
| $3x-1$ | 8 | 1/1/1 | 146/360/312 | 837/3869/1860 | 2561/17551/5237 |
| $3x+5$ | 8 | 3/3/3 | 152/346/302 | 845/3870/1867 | 2567/17562/5234 |
| $5x+1$ | 6 | 0/1/1 | 0/111/111 | 3/1475/1136 | 32/8294/3702 |
| Mod-768 | 8 | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 |

**[C]** For $20\le n\le160$, both possible $B=\lfloor n\lambda_q\rfloor,\lceil n\lambda_q\rceil$ and both primes, integer Gauss reduction of $(1,2^B),(0,q^n)$ gives shortest squared length greater than $(64^2+49m^2)q^{2m}$ in all 564 cases. This checks the gap calculation for $|a|\le64q^m$, $|2^B a-q^n b|\le7m q^m$. **[P]** A reduced basis $v,w$ with $\|w\|\ge\|v\|$ and $2|\langle v,w\rangle|\le\|v\|^2$ has $\|iv+jw\|^2\ge(i^2+j^2-|ij|)\|v\|^2$. Thus the test is exact. It supplies no effective infinite cutoff for Lemma 1.

### Band maxima

**[C]** Each entry lists $D=1,2,3,4$ in order. Each pair is **binary / full**, in edges. Rows 10–24 are exhaustive. Rows 40 and 60 are sample maxima only, from $2^{17}$ deterministic SplitMix64 draws per band, seed 179 and common starts across controls. The first column of results also applies to 28b, P2, P3 and 28d. All their edits lie above the largest tested state $2^{64}$ by the initial heights and the respective lower growth bounds.

| $b$ | True and sparse | $3x-1$ | $3x+5$ | $5x+1$ | Mod-768 |
|---:|---|---|---|---|---|
| 10 | 5/5 10/11 13/19 16/27 | 8/8 10/12 14/21 18/27 | 5/5 10/11 12/26 15/38 | 2/4 4/7 5/11 6/24 | 1/1 3/4 5/6 6/7 |
| 11 | 5/5 11/13 16/20 18/36 | 7/7 10/15 18/21 18/40 | 6/6 12/14 15/23 15/35 | 2/3 4/8 5/15 7/22 | 1/1 3/4 5/6 6/7 |
| 12 | 7/7 16/16 17/25 18/41 | 7/7 12/14 14/26 23/47 | 6/6 12/13 15/23 22/36 | 2/5 4/10 6/14 7/27 | 1/1 3/4 5/6 6/7 |
| 13 | 7/7 12/15 16/25 20/36 | 7/7 12/17 23/25 23/35 | 9/9 13/14 16/26 22/40 | 3/4 5/8 6/16 7/21 | 1/1 3/4 5/6 6/7 |
| 14 | 8/8 15/20 20/29 27/51 | 8/8 17/17 18/26 20/42 | 10/10 13/16 22/32 22/36 | 3/6 5/14 6/16 8/24 | 1/1 3/4 5/6 6/7 |
| 15 | 9/9 16/21 25/33 27/46 | 9/9 15/22 19/35 26/44 | 7/7 15/17 19/29 24/47 | 3/5 5/11 6/19 8/29 | 1/1 3/4 5/6 6/7 |
| 16 | 10/10 14/18 27/36 27/50 | 9/9 17/25 26/32 26/55 | 9/9 16/20 24/30 28/50 | 3/8 5/13 7/18 8/28 | 1/1 3/4 5/6 6/7 |
| 17 | 9/9 23/23 23/42 25/53 | 11/11 16/19 24/36 25/45 | 10/10 21/22 25/38 25/48 | 3/6 5/13 7/18 8/28 | 1/1 3/4 5/6 6/7 |
| 18 | 9/9 21/24 24/37 30/57 | 11/11 20/22 24/38 26/53 | 11/11 17/22 24/40 27/57 | 3/7 6/13 7/21 9/29 | 1/1 3/4 5/6 6/7 |
| 19 | 12/12 22/26 30/40 33/52 | 10/10 21/28 23/38 29/58 | 11/11 18/25 26/50 32/53 | 3/7 6/16 8/21 9/31 | 1/1 3/4 5/6 6/7 |
| 20 | 13/13 21/27 29/42 30/66 | 12/12 22/26 29/38 31/62 | 11/11 20/26 32/41 32/63 | 3/8 6/15 8/23 9/38 | 1/1 3/4 5/6 6/7 |
| 21 | 11/11 23/24 29/43 32/65 | 13/13 25/31 30/42 34/62 | 15/15 25/28 29/41 32/61 | 3/8 6/16 8/32 9/39 | 1/1 3/4 5/6 6/7 |
| 22 | 13/13 23/30 29/52 33/67 | 15/15 24/37 27/48 32/62 | 13/13 22/36 29/48 34/60 | 3/9 6/20 8/32 10/37 | 1/1 3/4 5/6 6/7 |
| 23 | 13/13 25/25 31/54 36/65 | 14/14 26/31 32/58 35/79 | 13/13 29/35 34/49 35/65 | 3/9 6/21 9/27 10/44 | 1/1 3/4 5/6 6/7 |
| 24 | 14/14 26/32 34/50 38/80 | 14/14 25/29 32/48 43/82 | 14/14 29/32 33/53 34/70 | 3/9 6/17 9/30 10/40 | 1/1 3/4 5/6 6/7 |
| 40 | 9/9 21/26 21/35 25/53 | 11/11 17/19 20/38 21/74 | 11/11 18/25 22/39 27/51 | 3/6 5/12 7/19 8/28 | 1/1 3/4 5/6 6/7 |
| 60 | 9/9 21/22 25/36 24/60 | 13/13 16/22 23/35 28/60 | 12/12 18/20 22/35 23/49 | 3/6 6/11 7/21 7/27 | 1/1 3/4 5/6 6/7 |

**[P][C] Census method.** For each fixed affine control the scan visits every odd start in $[2^{10},2^{28})$ once. A prefix fits exactly the dyadic bands containing its minimum and maximum occupied octaves. Record the last prefix before that range changes and the last binary prefix. Stop once no four-octave test can still contain the prefix, or on leaving the whole tested range. A repetition would prevent that exit and trigger the length guard. Every winning witness was traversed again with explicit distinctness checks, and all bands through $b=13$ were independently scanned one at a time. For Mod-768 the maximum number of continuing ones is bounded by the largest $k$ with $(3/2)^k<2^D$, giving $1,3,5,6$. The full alphabet can add at most one initial step, and at $D=1$ even the first step with $a\ge3$ falls below the band by the residue table. All bounds have explicit witnesses. The deep probes use 128-bit intermediates, including the upper endpoint $2^{64}$.

**[C] Scale check.** At $b=24,D=4$ the true witnesses start at $89965833$ and $157027065$ for 38 and 80 edges. From $b=10$ to 24 the largest observed ratios $L/b$ at that width are $27/14$ in the binary column and $51/14$ in the full column, both at $b=14$. **[R]** A finite maximum, or a fixed-budget sample at a much higher scale, cannot identify the asymptotic exponent.

### Replay

**[C]** Run **bash replay.sh** beside **scan.c**, **steer.c**, **entropy.py**, **rays.py** and **audit.py**. The replay sets the virtual-memory limit to 240000 KiB, times out each compilation and program at 12 seconds and checks the cumulative wall time against 20 seconds. Compilation uses GCC with **-O2 -Wall -Wextra -Werror -std=c11** and **-lm**. It needs no network or third-party package. Products, controller policies, witnesses and tables regenerate from source. The recorded complete run returned **0 errors in 7.799 seconds**. Timings are machine-dependent.

## 7. Highest-leverage next step

**[H]** Test the following precise strengthening first for $1<D<3-\lambda$. In a common phase cell, consider $4n$ columns of distinct trajectories satisfying (2) at a single height scale. Impose the signed-past implication of §2 on **every translated cut** and at every shorter separating block length $m\le n/10$. Can such a family have $2^{\eta n}$ rows for any fixed $\eta>0$? A negative answer gives subpower duration on this interval. The first adversarial test is a positive-rate binary array satisfying all the implied difference constraints and length-$n$ injectivity. If one exists, retain the integer equations and test which arrangements of the signed differences can actually realize the required multiples.

**[P]** Lemma 1 already works uniformly for those shorter blocks by the same size bounds. The obstruction to iterating the present saving is combinatorial. After one application the bit projections need not be close to full cubes, so the next pair count cannot assume the same supply of agreeing pairs relative to the smaller family. For wider strips a second issue appears when signed layer differences cease to be uniquely recoverable modulo three. Even a subpower theorem for every fixed width would exclude all polynomial corridors while leaving escape through successively wider excursions and rapid growth to address.
