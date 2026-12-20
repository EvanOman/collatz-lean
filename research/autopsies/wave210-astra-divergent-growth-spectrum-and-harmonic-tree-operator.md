# Wave 210-Astra — Divergent Growth-Rate Spectrum ($p \le 1.080544897$ Polynomial-Ceiling Exclusion Regardless of $q$, Uniform $N(X,B;t) \ll X B^{-0.07219}$ & Stretched-Exponential $\alpha < 3/5$ Exclusion, `Test 540`) + Exact $3$-Adic Harmonic Inverse-Tree Operator $\mathcal{L}^*$, Sign-Sensitive Monotonicity & Certified Depth-25 Basin Density Enclosures (`Test 541`)

> **Wave Status:** **`[P][C][R]` Unconditional Growth-Spectrum Exclusions + Exact Sign-Sensitive Operator Monotonicity (Candidate Dossier #223 — Elimination Filter Tests 540–541)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11/Python & markdown synthesis per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `210-Astra-A` (`8.38 s`, `0` errors across `360` census cells, `8` controls & `5` paths) + `210-Astra-B` (`8.59 s`, `0` errors across all `10` tripling basins through depth `25`) under `ulimit -v 240000` and `timeout 12s`.

---

## Part I — Wave 210-Astra-A (`Test 540`): Unconditional Growth-Rate Spectrum of Hypothetical Divergent `3x+1` Trajectories, Uniform Finite-Time No-Landing Bounds & Sparse $2^{\sqrt{j}}$ Escape Control

# How slowly could a divergent tripling orbit escape?

## Results and conventions

**[P]** For the shortcut $T(2m)=m$, $T(2m+1)=3m+2$, write $U(x)=(3x+1)/2^{v_2(3x+1)}$ on odds. Denote successive odd states by $x_j$ and shortcut states by $v_t$. Nonrepetition, unboundedness and tending to infinity are equivalent for either sequence by determinism and finiteness of bounded integer sets. Inserting or deleting the intermediate even values preserves the question of divergence. The full conjecture additionally requires ruling out every other cycle.

**[P] [C]** The following exponents are rounded outwards. The count of distinct consecutive shortcut states confined to $[1,X]$ is $O(X^{0.925459})$. The count of visits anywhere on one infinite simple orbit to any interval of length $X\ge2$ is $O(X^{0.927806})$. For all $2\le B\le X$ and $t\ge K\log_2(2X)$,
$$
 N(X,B)\le N(X,B;t)\ll X B^{-0.07219},\qquad
 N(X,B;t)=\#\{1\le z\le X:\min_{0\le i\le t}T^i z>B\}.
$$
Here $N(X,B)=N(X,B;\infty)$. The constants in these three bounds are ineffective. In particular even with no lower envelope a polynomial ceiling requires
$$
 p>1/0.925459>1.080544897.
$$
These results use three different counts. Only the first uses confinement. Only the last permits arbitrary mergers. A strict margin before rounding in the first bound gives the strict inequality.

**[H]** The actual boundary of the growth spectrum, including whether the spectrum is empty, is unknown. This report does not exclude all powers or all stretched exponentials. A control with exactly polynomial escape is already present in the earlier work.

**[P]** Throughout, logs are base two except for $\ln$. A tag governs its argument or table. [P] denotes a deduction by proof, [C] a finite integer or rational certificate, [R] a refutation or limitation, [H] an unresolved assertion. Numerical theorems marked with both [P] and [C] have a proved reduction to the displayed finite calculations. No formal verification is asserted.

## 1. The counting argument

**[P]** Put $\lambda=\log 3,\ u=1/\lambda,\ h=H_2(u),\ a=u\log(u/(1-u))$, where $H_2$ is binary entropy. At time $t$ let $k_t$ count odd inputs before $t$, $b_t=\lambda k_t-t$. A word $H$ of length $l$ and weight $w$ acts by
$$
 2^l v_{\rm out}=3^w v_{\rm in}+F(H),\qquad
 F(H)=\sum_{H_i=1}2^i3^{w-k_{i+1}(H)},\qquad E(H)=3^{-w}F(H).
$$
This follows by composition, as does $E(HJ)=E(H)+2^l3^{-w}E(J)$. Each word gives one residue $-E(H)\bmod 2^l$ of its input. The two lifts after $l$ steps differ by $3^w$, proving bijectivity by induction. In particular a weight slice costs at most $2^{hl-a(\lambda w-l)}$ words, by weighting each with $u^w(1-u)^{l-w}$. For a bounded linear combination $W_t$ of rows sharing counts at cuts $s,t$, the normalized propagation error satisfies
$$
 \left|2^{-b_t}W_t-2^{-b_s}W_s\right|\ll (t-s)2^{-\min_{[s,t]}b}.
 \tag{1}
$$
Take the minimum over all rows too. Indeed each odd step adds $2^{-b_i}/3$ to the normalized state. A fixed odd offset multiplies that error by the offset.

### 1.1 A separation lemma with changing heights

**[P]** The only Diophantine input here is the [Schlickewei subspace theorem in rational form, Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf). For a fixed basis of rational linear forms at each of $\infty,2,3$ in dimension at least two, integer points with product of all the absolute values at most a fixed negative power of the maximum norm lie in finitely many proper rational subspaces. We use $|p|_p=p^{-1}$.

**[P]** Use a scale $n\to\infty$, with clocks bounded by a fixed multiple of $n$. Times, lengths and drifts in lower case in the rest of this argument are in units of $n$, with actual integer times in subscripts or powers when indicated. An upper exponent $e$ means a bound $2^{en+o(n)}$. Freeze exact weights at every cut used, at polynomial cost for a fixed number of cuts. For ordered disjoint observations at starts $s_i$, lengths $l_i$, write $u_i=b_{s_i n}/n$. Suppose integer combinations $W_i$ at their starts satisfy $2^{nl_i}\mid W_i$, and $D_i=2^{-nu_i}W_i$ have upper exponent 1. Suppose successive differences $D_{i+1}-D_i$ have upper exponent $-d_i$.

For $r$ observations suppose first that a zero anywhere implies all zero for large $n$. A sufficient separation condition is
$$
 \sum_{i=1}^r l_i>1+u_r-\sum_{i<r}\Delta_i+\epsilon,\qquad
 d_i\ge u_i+\Delta_i,\quad
 u_{i+1}\ge u_i+\Delta_i
 \tag{2}
$$
for fixed $\epsilon>0$. Then all $W_i$ vanish for sufficiently large $n$. Harmless $O(\eta)$ errors in either of the last two inequalities cost $O(r\eta)$ in the first, with absolute constants for absolute input errors.

**[P] Proof.** Write $K$ for the last count, $K_i$ for each observed count. The coordinates
$$
 Y_i=3^K D_i=3^{K-K_i}2^{ns_i}W_i
$$
are integers divisible by $3^{K-K_i}2^{n(s_i+l_i)}$. On a contrary infinite sequence take a minimal-dimensional rational subspace containing infinitely many such nonzero vectors, with every coordinate nonzero. In dimension $m$ take the earliest independent coordinate indices $i_1<\cdots<i_m$ at 3 and the latest $j_1<\cdots<j_m$ at 2. These index intervals cover all observations. Indeed prefix and suffix ranks through any index sum to at least $m+1$ since they share a nonzero functional, and greedy selection gives $i_b\le j_b$. At infinity take the first coordinate and $Y_{i_b}-Y_{i_b-1}$ for $b>1$, where the minus one means the immediately preceding observation. These are independent by triangularity in the earliest basis. The product exponent, cancelling the factors of $3^K$, is at most
$$
 1-\sum_b(s_{j_b}+l_{j_b}-s_{i_b})
    +\sum_b u_{i_b}-\sum_{b>1}d_{i_b-1}.
$$
The spans pay for all lengths. For each $b>1$, $u_{i_{b-1}}-d_{i_b-1}\le-\sum_{i=i_{b-1}}^{i_b-1}\Delta_i$, and $u_{i_m}\le u_r-\sum_{i=i_m}^{r-1}\Delta_i$. Thus the exponent is strictly negative. Projection to the earliest coordinate basis gives integer points, the three bases are fixed rational forms there, and the norm is at most $2^{O(n)}$. The theorem contradicts minimality. In dimension one the rational product formula for an integer gives a positive constant lower bound after the fixed form factors. This also covers bounded norms. $\square$

### 1.2 Sampling data blocks and a common last word

**[P]** Consider many distinct starting integers in an interval of length $2^n$. We use fixed integers $k,j\ge2$ and small $\sigma>0$. Choose $M$ disjoint data blocks of length $l=(1+\sigma)/M$, followed, possibly after another gap, by a guard of length $g$. The guard is simply a last word required to be identical within a tuple. Time starts at the first data block. Put $u_1=0$, $u_{M+1}=z$ for the guard's start, $v_i$ for data end drifts and $\Delta_i=u_{i+1}-u_i$. Here and below drifts are divided by $n$. The rows share the indicated exact counts. The geometric conditions, with tolerance $\eta$ arbitrarily small after $M,\sigma$ are fixed, are

* **[P]** On data block $i$ the drift is at least $u_i-O(\eta)$, and in the gap from its end through the next start it is at least $u_{i+1}-O(\eta)$. Include both endpoints. On the guard it is at least $z-O(\eta)$.
* **[P]** $-O(\eta)\le z\le(\lambda-1)(1+\sigma)+O(M\eta)$, and $g>z$ with fixed slack. Partition the data indices into $j$ classes so that for each class $A$,
$$
 g+\sum_{i\in A}(l+\Delta_i)>1+z+\sigma/2 .
 \tag{3}
$$

**[P]** In these conditions $u_{i+1}\ge u_i-O(\eta)$ is required too. Our selections below have this property. Constants and cut counts may depend on fixed parameters. Rounding lengths to integer clocks affects exponents by $o(1)$.

**[P] Identification.** If two rows agree on all data words, take their differences at data starts only. The binary divisibilities hold. Formula (1) gives normalized exponent at most $1$ since start differences have this bound and all intervening drifts are $\ge-O(M\eta)$. On each data block the forcing cancels exactly, so successive normalized differences have exponent at most $-u_{i+1}+O(\eta)$. A nonzero $D_i$ has exponent at least $l-u_i$ by divisibility. Hence a zero propagates both ways for small $\eta$. Apply (2) with $\Delta_i=u_{i+1}-u_i$ through the penultimate observation. It suffices that the total length exceed 1 with slack. Thus the rows coincide.

**[P] Projection.** Form ordered $k$-tuples of rows agreeing internally on the guard. Group by the $k-1$ state differences against the first member at the guard start. On data block $i$ label each tuple by the vector, for these same pairs, of
$$
 \left(f\bmod 2^{nl},\ \left\lfloor f\,2^{-nl-n(v_i-u_{i+1})}\right\rfloor\right),
 \qquad f=F(H_b)-F(H_1).
 \tag{4}
$$
The integer power in the scale may be rounded. Equal labels on any one class determine the group. To see this compare two such tuples coordinate by coordinate. The difference of differences $W$ at selected starts has the binary divisibilities by the first bin and the common weight, and at the guard by agreement within each tuple. For selected $i$, the second bin bounds the normalized forcing discrepancy across its data block by exponent $-u_{i+1}$. Through the next selected start, possibly the guard, (1) costs at most $-u_{i+1}+O(M\eta)$ again. A zero propagates backwards by $l-u_i>-u_{i+1}+O(M\eta)$. A zero before the guard forces a zero there too, since $g-z$ is strictly positive and all subsequent normalized errors have exponent at most $O(M\eta)$. Apply (2) to these selected indices and the guard, taking the original $\Delta_i$ at each selected index. The next selected height is at least $u_i+\Delta_i-O(M\eta)$. This proves the assertion by (3).

**[P]** Conversely a group allows at most $2^{O_{M,k}(\eta)n+o(n)}$ label vectors. Backward propagation by (1) gives an uncertainty of exponent $O(M\eta)$ in the unnormalized difference at each start and $v_i-u_{i+1}+O(M\eta)$ at its end. The start fixes the binary bin. For each fixed start difference the end uncertainty costs at most exponent $O(M\eta)$ in the other bin by the affine identity. This last conditional count matters when the bin scale is large.

**[P]** Let $R_i(c)$ count all ordered $k$-tuples of words on the exact weight slice of piece $i$ having vector $c$ of binary score differences. Write $E_i=\sum_c R_i(c)^j$. If there are $L$ rows and at most $D$ guard words, then
$$
 L^k D^{1-k}\le 2^{O_{M,k,j}(\eta)n+o(n)}\prod_i E_i^{1/j}.
 \tag{5}
$$
The left side follows from convexity over guard fibers. For each group and class sum the products of piece counts over its realized full label vectors in that class. Multiply these class sums to bound tuples in the group by identification. Sum over groups and apply Hölder with $j$ equal powers. Raising each class sum to power $j$ costs the stated multiplicity factor, and the vectors in that class are disjoint across groups. Forget the second bins after taking powers, using $\sum b_i^j\le(\sum b_i)^j$ for nonnegative counts. This gives (5).

### 1.3 Rectangular moments

**[P]** Let $\nu$ be the law of $E$ modulo $2^m$ for $m$ independent Bernoulli($q$) letters, $1/2<q<1$, and put
$$
 e=\sum_{c_2,\ldots,c_k}\left(\sum_x\nu(x)\prod_{b=2}^k\nu(x+c_b)\right)^j,\quad
 A=u\log(q/(1-q)),\quad C_q=-u\log q-(1-u)\log(1-q).
$$
All sums are cyclic. For $kj$ independent words in $j$ copies of $k$ rows, condition on their prefixes before each fresh chunk of $m$ bits. On a common final weight slice, equality of binary score differences is equivalently equality of differences of $E$, so we can bound its probability without imposing the final weights until the end. By concatenation, after agreement of lower digits, each next vector is a translation of the differences of $k$ independent samples from $\nu$, each multiplied by its own fixed odd unit. Hölder over copies bounds coincidence by the geometric mean of their individual $j$-power sums. For a single such law, the self-coincidence of $j$ copies says that the $j-1$ differences across copies, measured against copy one, are the same for all $k$ rows. Their laws are permutations by units of one common law. Hölder over rows gives the unscaled probability $e$. This proves the conditional bound for every history. The weight slice then gives
$$
 \frac{\log E_i}{kjn}\le l\left(C_q+\frac{\log e}{kjm}\right)-A(v_i-u_i)+o(1)
$$
by discarding a final incomplete chunk and dividing by the word probabilities. No independence of the actual orbit windows is used.

**[P]** Write $\tau=(k-1)/k$, $s=(j-1)/j$ and
$$
 F=\tau s h+C_q+\frac{\log e}{kjm}.
$$
For $g=s(1+z)+O(\sigma)$ and $\sum(v_i-u_i)\ge z-O(M\eta)$, the bound $\log D/n\le hg+O(\eta)+o(1)$ gives
$$
 \frac{\log L}{n}\le F+(\tau s h-A)z+O(\sigma)+O_{M,k,j}(\eta)+o(1).
 \tag{6}
$$
First fix $\sigma$, then $M$, then $\eta$, then let $n$ increase. The constants multiplying $\sigma$ can be taken independent of $M$.

### 1.4 Numerical certificates

**[C]** The replay gives the following outward upper bounds.

|Use|$k$|$j$|$m$|$q$|$F$ upper|
|---|---:|---:|---:|---:|---:|
|Confinement|4|6|8|3/5|0.925458677|
|General drift|3|4|11|157/250|0.927805018|

**[C]** In the second row $A>0.4766434$ and $\tau s h<0.4750$. Also $0.9499<h<0.9500$.

**[P]** Replace $\nu$ by its reflection, the input residue law. Multiply by $D=5^8$ in the first row and $D=2^{17}/q^{11}$ in the second. Round masses up to integers $b_x$ using the parity weight. Let $P=\sum b_x^k$ and $S(c)=\sum_x b_x\prod_{i=2}^k b_{x+c_i}\le P$ by Hölder. Use $d=\lceil2^{32}S/P\rceil$, $t_0=2^{38}$ and $t_i=\lceil t_{i-1}d/2^{32}\rceil$. Then
$$
 e\le(P/D^k)^j 2^{-38}\sum_c t_j(c).
$$
For four points, sort the three shifts and count permutations. For three, translate to put a largest circular gap last. Three distinct points give six orderings divided by the number of tied largest gaps, since simultaneous translation does not change the sum, and a triple cannot have rotational symmetry in a group of order a power of two. A double point gives three orderings, keeping only one representative in the antipodal tie. A triple point gives one. The largest input bound $2^m(\max b)^k$ is below $2^{63}$ in each row. The totals fit since $38+(k-1)m\le62$. Products before rescaling use unsigned 128-bit integers.

**[P]** For logs normalize to $[1,2]$, then divide the first 52 terms of $2\sum y^{2i+1}/(2i+1)$ for $y=(x-1)/(x+1)$ by the analogous evaluation at 2. At precision $2^{-152}$ the tail is below one unit, the change from rounding $y$ down is below three units by differentiation, and two floors per power propagate with ratio at most $1/9$. Including term divisions, 1000 units enclose each log numerator or denominator. Directed rational bounds suffice throughout.

## 2. From aligned rows to a growth obstruction

### 2.1 Confinement

**[P]** Consider $N$ distinct consecutive shortcut states in $[1,2^n]$. On any window of $O(n)$ of them the reciprocal sum is $O(\log n)$ by ordering the distinct integers. Consequently $\log(v_t/v_0)=b_t+O(\log n)$ on each such window by multiplying the step ratios. Constants may depend on the fixed window multiplier.

**[P]** Split into consecutive blocks of $3n$ states and color each by the bin of its minimum log height, using bins of size $\eta n$. In any sufficiently long fixed list of blocks one can select eight nonadjacent blocks of one color with no intervening block of smaller color. If the lowest color occurs at least 15 times take every other occurrence. Otherwise its deletion gives at most 15 shorter lists on fewer colors. Induction gives a finite bound on the length avoiding this selection.

**[P]** Use each disjoint list of this fixed length once. Start a row at the minimum of the first selected block, and make the next six minimum times the subsequent starts. The unused eighth minimum protects the whole guard after the seventh, even if the seventh is the last state of its block. All data and guard words fit for small $\sigma$. The selected drift heights are $O(\eta)+o(1)$ and the intervening drift stays above $-O(\eta)-o(1)$. Freeze relative times and counts at polynomial cost. These starts are distinct. In §1 take $M=j=6$, one piece per class, $g=s+2\sigma$. This satisfies (3) and the guard upper bound in (6), with $z=O(\eta)+o(1)$ and $\eta\ll\sigma$. Dividing by list length and freezing cost only $O(\log n)$ in the log count. For fewer than one list the result is immediate. Let $\eta$ then $\sigma$ tend to zero. The resulting limsup is at most $0.925458677$, proving, for some $\beta<0.925459$,
$$
 \boxed{N\ll X^\beta\quad\text{for a distinct run in }[1,X].} \tag{7}
$$
Dyadic rounding changes only constants.

### 2.2 Drift without an upper wall

**[P]** There exist $\epsilon>0$, $C<\infty$ and $\gamma<0.927806$ such that in **any** interval of length $2^n$ there are $O(2^{\gamma n})$ integer starts with $b_t\ge-\epsilon n$ through time $\lceil Cn\rceil$. Simplicity is unnecessary.

**[P]** Use $k=3,j=4$. Fix small $\sigma$ and choose $M$ large enough that $\lambda l<\sigma/4$. Take $\epsilon=\eta$ sufficiently small. Starting at zero use the first length-$l$ piece, then search from its end for the next start. Test the next $2n$ clocks. If drift drops by more than $\eta n$ move to a minimum over those clocks and repeat. Every move is to a record since the end of the last piece. At a successful test take the next data piece there, or the guard if all data are complete. A successful observation uses less than $2n$ clocks. There are at most $((\lambda-1)(1+\sigma)+\eta+o(1))/\eta$ failed tests in total, by summing the rises on the data and using the assumed lower bound. Choosing $C$ larger than twice this bound plus $2M+10$ suffices. The first piece uses the hypothesis directly. Thus all height requirements hold, including $u_{i+1}\ge u_i-\eta+o(1)$ and $u_{i+1}\le v_i$.

**[P]** Freeze starts and counts. Distribute the positive weights $l+\Delta_i\le\lambda l+o(1)$ by assigning the next one to a least loaded class. Loads differ by at most the largest weight, so each is at least $(1+\sigma+z)/j-\sigma/3$. Take $g=s(1+z)+2\sigma$ rounded up. This is below 2, exceeds $z$ with slack, and satisfies (3). Freeze guard counts too. Equation (6) now applies with negative coefficient of $z$ and $z\ge-\eta$. Choosing $\sigma$ small and then $\eta$ small gives the claimed strict bound. All uses of (1) for separation are on balanced differences, so the translate cancels.

**[P]** Let $V(L)$ be the supremum of the number of visits to an interval of length $L$ on one infinite simple shortcut orbit, uniformly over orbits and translates, taking zero for an empty family. At the first crossing below $-\epsilon n$ through $\lceil Cn\rceil$, sort by time and weight. The additive term is between zero and $t/2$, since every suffix slope into a record low is at most one. The images of each class occupy length at most $2^{(1-\epsilon)n}+O(n)$, and the fixed time shift on a simple orbit is injective. Therefore
$$
 V(2^n)\ll 2^{\gamma n}+n^2 V(2^{(1-\epsilon)n}+O(n)).
$$
Taking the upper exponent of $1+V$ gives $\rho\le\max(\gamma,(1-\epsilon)\rho)$, hence $\rho\le\gamma$. In particular
$$
 V(X)\ll X^{0.927806},\qquad \sum_t v_t^{-0.927806}<\infty, \tag{8}
$$
by strict slack and dyadic summation. The same argument works on the union of periodic states. It need not work on merging trees.

### 2.3 Effective comparison

**[P]** In a confined run, the $N-n$ available length-$n$ windows are distinct words, by the residue rule on $[1,2^n]$. Their drift sum is at least $-O(n^2)$ by telescoping log heights and bounding the corrections by $n\sum_{x\le 2^n}1/(3x\ln 2)$. Each boundary contributes at most $n^2$ in absolute value. A slice of drift $b$ contains $\ll n^{-1/2}2^{hn-ab}$ words, since the maximum atom of a $\mathrm{Bin}(n,u)$ law is $O(n^{-1/2})$ by ratios and Stirling's bounds. Summing $(1+b)_+$ over slices gives $O(2^{hn}/\sqrt n)$ and dominates $N-n-O(n^2)$. Hence effectively
$$
 N\ll 2^{hn}/\sqrt n .
$$
This excludes a big-O ceiling even at $p=1/h$. For scattered visits the same exponent $h$ as a limsup follows by the crossing proof, using just the first $n$ letters at drift $\ge-\epsilon n$, at cost $O(2^{(h+a\epsilon)n})$, then taking $\epsilon\downarrow0$.

## 3. Finite populations and moving floors

### 3.1 Effective estimates and a record argument

**[P]** For every $0\le r\le t$ and real $1\le B\le X$ the following is an effective finite bound, with $d_B=\log(1+1/(3B))$,
$$
 N(X,B;t)\le
 \left\lceil X/2^r\right\rceil
 \sum_{(\lambda+d_B)i> r-\log(X/B)}\binom ri. \tag{9}
$$
Indeed survival bounds the log correction per odd step by $d_B$. Each parity word occurs at most the indicated number of times. Enforcing the analogous inequality on every prefix only improves this. For $r\sim c\log X$, $0<c\le1$, $B=X^\theta$, the saving in the exponent of $X$ is $c[1-H_2((1-(1-\theta)/c)/\lambda)]$ when the argument exceeds $1/2$, and zero otherwise. This follows by the same binomial weighting as before. The constraint $r\le\log X$ here concerns the stated saving. The finite inequality holds beyond it.

**[R]** A power of $X/B$ in the denominator cannot hold uniformly for arbitrary short clocks. For example $T^i x\ge x/2^i$ gives $N\ge\lfloor X\rfloor-\lfloor2^t B\rfloor$. A large *total stopping time to 1* need not imply survival above $B$.

**[P]** A useful transfer holds whenever starts in $[2^m,2^{m+1})$ with $b_s\ge-\epsilon m$ through $\lceil Cm\rceil$ number $O(2^{(1-d)m})$, with fixed $0<\epsilon,d<1$. For $n=\log(2X)$, $t\ge K n$, $B\ge K n$ with $K$ sufficiently large depending on $\epsilon,C$, one has
$$
 N(X,B;t)\ll (1+n)^3 X B^{-d}. \tag{10}
$$
Starting at $y$ of octave $m$, seek the first drift below $-\epsilon m$ in that clock, restarting there. Each success is a global coefficient minimum, including with respect to every earlier intermediate time. Its additive part from the original start is at most half the elapsed time. For large $y$ the new height is at most $2^{(1-\epsilon)m+1}+O(Cm)\le2^{(1-\epsilon/2)m}$. Thus the sum of all tested clocks through the first failure is $O_{\epsilon,C}(n)$ by geometric summation, and a survivor must have such a failure above $B$. This argument can be stopped at the first landing. Heights at successful restarts never increase for large $B$.

**[P]** At failure start $y$ the relation to the original $x$ is $y=Qx+e$, $0\le e\le O_{\epsilon,C}(n)$, $Q\ge y/(2X)$ for large enough $K$. For a given elapsed clock and weight $Q$ is fixed, so there are $O((1+n)X/y)$ preimages, including the possible single endpoint. Sum over $O((1+n)^2)$ clock pairs and the geometric series of failed octaves. This proves (10) without an injectivity assumption or a product of presumed independent stage probabilities.

**[P]** The elementary choice $C=1$ permits $d=1-H_2((1-\epsilon)/\lambda)$ for $0<\epsilon<1-\lambda/2$, directly by the weight bound. In §2.2 we can take $d=0.072194$. Thus for any fixed $0<\theta<1$ the savings for sufficiently long logarithmic horizons include every $c\theta$ with $c<1-h$ effectively and $0.07219\theta$ ineffectively. The constants in (10) can be made explicit in the elementary case by testing the displayed restart inequality, using its exponential growth margin.

### 3.2 Removing the restriction on the relative sizes of the scales

**[P]** We prove the following uniform strengthening for every $0<c<d$ in (10), with $K'$ allowed to depend on all fixed parameters,
$$
 \boxed{\quad N(X,B;t)\ll X B^{-c}\quad(2\le B\le X,\quad t\ge K'\log(2X)).\quad} \tag{11}
$$
This includes $t=\infty$. A fixed-floor limit alone would not justify it. We give the smoothing details since uniformity for finite clocks matters. The method is paired geometric gaps as in the earlier density proof, related to [Tao's almost-boundedness argument](https://doi.org/10.1017/fmp.2022.8). We need a clock-sensitive estimate, and prove it here.

**[P] A residue estimate.** Let $G_i$ be independent with masses $2^{-e}$ at integers $e\ge1$, $S_i=\sum_{a\le i}G_a$ and $Y_l=\sum_{i=1}^l3^{i-1}2^{-S_i}$. Read denominators as modular inverses. Write $h_w$ for the subprobability density of $Y_l$ at clock $S_l=w$ modulo $3^{l+1}$ relative to uniform, and $\bar h_w$ for its average on each fiber modulo $3^l$. For every fixed $D>0$,
$$
 \sum_w\|h_w-\bar h_w\|_1\ll_D l^{-D}. \tag{12}
$$

**[P] Proof of the frequency input.** At a unit frequency modulo $3^{l+1}$, condition on all disjoint pair sums and any leftover gap. The splits are independent uniform. At a pair start after $i$ pairs, the balanced frequency is $t_i=\xi 2^{-S_{2i}}\bmod 3^{r-2i}$ with $r=l+1$. A sum 3 at $|t_i|>\delta3^{r-2i}$ costs a factor at most $\exp(-\delta^2/8)$ in the absolute conditional characteristic function. Indeed the phase difference multiplied by 4 has circular distance above $\delta$, and the two splits have equal weights. Other factors cost at most one.

**[P]** We show that the expected product of these factors on the first $\lfloor15r/32\rfloor$ pairs can be made smaller than any fixed $\varepsilon$ for all sufficiently large $r$, uniformly in the initial balanced unit $t$. Set $v=v_2(t)<1.6r$. First let $v\ge V$, large. Realize the gaps as waiting times for heads. With probability $1-o(1)$ the first $\lfloor9r/20\rfloor$ pairs end after toss $v+W$ for any fixed $W$, by mean 4 and variance 4 per pair. Among disjoint groups of five tosses from $v+1$ through $v+W$, the pattern 11011 produces a pair start at the first or second head with sum 3, whichever head has even index. With arbitrarily high probability at least $W/500$ groups do so for large $W$, by binomial variance.

**[P]** At toss $n=v+b$, $1\le b\le W$, the probability of a pair start indexed by $i$ is $2^{-n}\binom{n-1}{2i-1}\ll n^{-1/2}$, with total outside $|4i-n-1|\le H\sqrt n$ at most $O(H^{-2})$. In the central range $i\le .27v$ for $V$ sufficiently large. A small frequency there implies
$$
 2^b t_i=t/2^v+z3^{r-2i},\qquad
 |z|\le\delta(2^b+1),\qquad z\equiv-(t/2^v)9^i3^{-r}\pmod{2^b}.
$$
Use $9^i2^{-v}\le 2^{-.1v}$ for the size estimate. The integer $z$ is odd. For $b\le3$ there are no candidates if $\delta<1/10$. Otherwise 9 has order $2^{b-3}$ modulo $2^b$ by repeated squaring, so at most fraction $O(\delta)$ of each period works, by counting possible odd $z$ (or none when the bound is below one). Thus the probability of such a start at this toss is $O(H^{-2}+H\delta+2^W/\sqrt V)$. Choose $H$ large, $\delta$ small, then $W$ large and finally $V$ large. Markov's inequality makes more than $W/1000$ small starts arbitrarily unlikely, and $\exp(-W\delta^2/8000)$ arbitrarily small. This gives expectation below $\varepsilon/2$ in the large-$v$ case.

**[P]** When $v<V$, a run of $V+2$ pair sums 3 has fixed positive probability. While small and divisible by 8 the balanced frequency divides exactly by 8, with modulus exponent reduced by two. When small and no longer divisible by 8, the next relative size is at least $(1-9\delta)/8>\delta$ for $\delta<1/17$. So one such trial contracts expectation by a fixed factor. Take enough trials to make its power below $\varepsilon/2$, switching to the large-$v$ argument if encountered at a trial start. All these pairs fit for sufficiently large $r$. The remaining conductor exponent is at least $r/16$. Iterating with $\varepsilon<16^{-D}$ proves an $O_D(l^{-D})$ bound by induction. The same bound holds for a Fourier expectation with an indicator of any total clock because that clock is fixed by the conditioning.

**[P] Proof of (12).** Split off the last $b=\lfloor l/12\rfloor$ gaps, leaving $a=l-b$. Discard head clocks $w$ outside $[1.8a,3a]$ and $Y_a>l^{D+4}$. The first loss is exponentially small by the generating function $z/(2-z)$ on both sides of 1, the second $O(l^{-D-3})$ since $\mathbb E Y_a=a/3$. At fixed clock $w$ the integers $2^wY_a$ are distinct. Subtract $3^{a-1}$ and use the binary valuation to read off the last gap, then iterate, with the single-gap case fixed by the clock. Each word has mass $2^{-w}$. The head density modulo $3^{l+1}$ is therefore at most $l^{D+4}+3^{l+1}2^{-w}\ll l^{D+4}$. Convolve at fixed clocks with the independent tail $3^a2^{-w}Y_b$. Subtracting the fiber average keeps exactly unit frequencies, on which the tail multiplier is $O_E(b^{-E})$ for any $E$ by the preceding argument. By Parseval the resulting normalized $L^2$ norm, hence $L^1$ norm, is $\ll_E l^{D+4} b^{-E}$. Sum over $O(l^2)$ clock pairs up to total clock $3l$, discard the exponential tail, and take $E>2D+7$. Projection costs at most twice discarded mass.

**[P] Clock-sensitive transfer.** Define $f_r(s)$ as $2^{1-s}$ times the number of odd starts in $[2^s,2^{s+1})$ surviving $r$ shortcut steps above $B$. For $s$ large and $\log B\le .95s$, restricting to any prescribed residue $a\bmod 3$ and multiplying by three changes this by $O_D(s^{-D})$, uniformly in $r$. For $r\le .04s$ every start survives, giving the claim directly. Otherwise take $l=\lfloor s/1000\rfloor$ odd gaps and reverse their order in the affine formula. For clock $w\le3l$, put $Q=3^l2^{-w}$. The endpoint ranges exactly over odd integers
$$
 v\equiv Y_l+Qa\bmod 3^{l+1},\qquad
 v\in Q[2^s,2^{s+1})+Y_l .
$$
Indeed the inverse affine formula gives an integer of that residue class, and the binary word congruence with odd endpoint verifies all gaps. All preceding heights exceed the floor. The remaining test depends only on $v$ and $r-w$. Clocks above $3l$ cost exponentially little by the binary residue bijection on the first $3l$ bits and the binomial tail (the first bit is fixed odd). Drop the real translation at exponentially small normalized cost, since $Y_l\ll2^l$ and there are at most $2^{3l+1}$ words. The weight per odd $v$ after summing words is $2 h_w(v-Qa)/(Q2^s)$. Replacing $h_w$ by $\bar h_w$ costs $O(\|h_w-\bar h_w\|_1)$ by covering the interval with complete odd periods, since $Q2^s\gg3^{l+1}$. This removes dependence on $a$, proving the claim by (12) and averaging.

**[P]** Consequently for $r>.04s$ and $\log B\le .93s$,
$$
 f_r(s)=\mathbb E f_{r-G}(s+\lambda-G)+O_D(s^{-D}), \tag{13}
$$
where $G$ is one geometric gap. Terms with $G>.01s$ may be set to zero throughout this formula. Indeed the first gap $e\le .01s$ maps its inputs onto one odd residue modulo 3 on the indicated octave, up to the shift $2^{-e}$. The normalization gives coefficient $2^{-e}$, and all earlier heights exceed $B$. Apply the preceding comparison at the new scale. The omitted actual and model tails and interval endpoint errors are exponentially small. In particular the remaining budget is decremented, not reset.

**[P]** For large $B$ put $L=B^\xi$ with $0<\xi<\min(1/2,(d-c)/4)$. Up to $s\le L$ with $2^{s+1}>B$, (10) gives $f_r(s)\ll B^{-c}$ when $r\ge K(s+2)$. For $s>L$ iterate (13) until first entry at or below $L$ using independent gaps. Here are explicit controls on the accumulated errors. For $D>2$ use the bounded function $g(y)=\max(0,(L/2)^{2-D}-y^{2-D})$ above $L/2$, zero below. For $y>L$,
$$
 g(y)-\mathbb E g(y+\lambda-G)\gg_D y^{1-D}.
$$
Use the concave tangent at $y$ and $\mathbb E G=2>\lambda$. Below the clipping point the tangent error is bounded by $O_D(1+G)$ on the exponentially small tail $G>y/2$. Telescoping to any bounded stopping time before or at entry gives expected sum of the errors $O_D(L^{2-D})$, including the cost of omitted large gaps. Take $D$ sufficiently large.

**[P]** Entry occurs within $\lceil 10s\rceil$ gaps except with probability exponentially small in $s$, since the unrestricted walk then has negative mean final height of order $s$. The total clock of those gaps exceeds $30s$ also with exponentially small probability, by the same geometric generating function. Up to entry the scale never exceeds $8s$ in those steps since $G\ge1$. Thus $r\ge(40+10K)(s+2)$ ensures adequate remaining time at all tests and at entry outside those errors. One can stop the iteration early on insufficient budget or an omitted gap, bounding the discarded function by 2 for large positive scales and using zero for empty octaves. This proves the desired bound for odd starts. Sum dyadic octaves and strip initial powers of two for all starts, allowing $\log X$ additional clocks. Bounded $B$ is absorbed by a constant. This proves (11). The elementary version is effective since every choice in the smoothing argument uses only geometric, binomial and finite power bounds.

**[P]** In particular upper natural density is $\ll B^{-0.07219}$ whether or not one imports an existence theorem. In fact for fixed $B$ take $r=\infty$ in (13). Write $f=f_\infty$. Iterate $\lfloor s/4\rfloor$ times for $s$ and $s+i$ with fixed integer $i$. Total gap exceeding $.7s$ is exponentially unlikely and accumulated errors are $o(1)$. The total gap law after $m$ trials has masses $2^{-w}\binom{w-1}{m-1}$, unimodal by ratios and of maximum $O(m^{-1/2})$ by the central binomial bound. Its total variation distance from its unit shift is its maximum. Thus $f(s+i)-f(s)\to0$. Equation (13) and truncation give the same for shift $\lambda$, hence all bounded shifts uniformly by irrationality, a finite net and the modulus $O(|h'|+2^{-s})$ from changing interval endpoints for $|h'|\le1$. The oriented integral $\mathbb E\int_{s+\lambda-G}^s f(y)\,dy$ is locally absolutely continuous with integrable derivative at infinity by (13), and equals $(2-\lambda)f(s)+o(1)$ by the finite first moment. Hence $f$ converges. Summing octaves and stripping powers of two proves existence of $F_1(B)=\lim_{X\to\infty} N(X,B)/X$.

### 3.3 The finite-time transition

**[P]** For fixed $0<\theta<1$, $n=\log X$, set $\mu=1-\lambda/2$, $r_*=(1-\theta)n/\mu$. At $t=\lfloor r_*+w\sqrt n\rfloor$, for each real $w$,
$$
 \lim_{X\to\infty}N(X,X^\theta;t)/X
 =1-\Phi\!\left(\frac{2\mu w}{\lambda\sqrt{(1-\theta)/\mu}}\right), \tag{14}
$$
where $\Phi$ is the standard normal distribution function. In particular the limit at the central clock is $1/2$. Earlier and later fixed multiples of $n$ give limits 1 and 0 respectively by monotonicity. This describes a population transition, not an orbit frequency.

**[P] Proof.** Compare $f_r(s)$ with the probability for a continuous uniform start in the octave, independent of a first odd bit and subsequent fair bits, multiplying by $3/2$ at ones and $1/2$ at zeros. This model satisfies (13) with at most the exponential truncation error, by grouping at the next odd bit. For $r\le .04s$ and $\log B\le .93s$ both survive up to endpoint rounding. In the remaining boundary zone $\log B>.93s$, compare directly for $r\le\lfloor s/2\rfloor$. For each word, survival is a single real interval in the initial height. At a prefix attaining minimum slope the additive term is at most $r/2$. Therefore the exact and multiplicative survival cutoffs differ inside the octave by at most $O(2^s r/B)$ in length (if the exact test succeeds but the model fails, the multiplicative minimum lies in $(B-r/2,B]$). Each word occupies one residue modulo $2^r$ for $r\ge1$ and the total normalized rounding error is $O(2^{r-s})$. For longer budgets both survival probabilities are exponentially small by the comparison at $\lfloor s/2\rfloor$, since $\mu/2>.07$ and a binomial deviation is required even at the endpoint. Empty octaves and $r=0$ give the same comparison directly.

**[P]** Iterate while outside this boundary, taking $B=X^\theta$ and $r=O_\theta(n)$ on an initial octave at scale $s=n+O(1)$. Every nonterminal scale is $\gg_\theta n$, the number of iterations is at most $r$, and the total error is $o(1)$ by (13). Sum real octaves anchored at the upper cutoff after removing each power of two. Handle octaves and initial twos by first retaining finitely many of each, whose clock and log-height shifts are bounded, then letting the discarded geometric tails tend to zero. For the independent walk the endpoint exceeds its running minimum by a tight random variable. Indeed reversed suffix sums of positive length have a geometric exponential tail after summing over lengths, since for sufficiently small $a'>0$ the fair increment $Z$ has $\mathbb E \exp(a' Z)<1$ by its negative mean. The forced first bit costs a bounded shift. The independent identically distributed central limit theorem applies to the remaining bounded increments of mean $-\mu$ and variance $\lambda^2/4$, yielding (14).

**[P] Power tails off the transition.** For each fixed $c'>0$ with $c'\mu\ne1-\theta$, the error from the appropriate limit at $t=\lfloor c'n\rfloor$ is effectively $O(X^{-\delta})$ for some $\delta>0$. Here are details that avoid extending independent bits beyond a residue period.

**[P]** Put $l=\lfloor\theta n/4\rfloor$, $m=\lceil 10(c'+1)/\theta\rceil$. From a starting state above the floor examine the next $l$ shortcut bits. Call a block bad when some prefix has drift differing from $-\mu i$ at length $i$ by more than $\eta n$, where $0<\eta<\mu\theta/32$ is fixed. Among all starts in $[Y,2Y)$ with $Y>B/2$, the fraction is $O(l\exp(-2\eta^2 n^2/(\lambda^2 l)))$. Indeed $2^l\ll Y$ and one period gives fair bits. For completeness the centered Bernoulli moment generating function $\cosh(s/2)\le\exp(s^2/8)$ gives the two tails by exponential Markov and optimization, then sum over prefixes.

**[P]** Restart at the earliest coefficient minimum over the examined block if the floor has not been reached and the clock still needs more than that block. A good block advances by at least $l/2$ because the endpoint drift beats all values through $l/2$. Thus before the first bad block or termination there are at most $m$ examinations for large $n$. All restarts are global coefficient records. As in (10), summing over elapsed times, weights and octaves bounds the number of initial sources of any first bad block by $X$ times a polynomial in $n$ times that exponential tail. If a landing occurs inside a good block, use its first landing time, even if this precedes the proposed restart. Only clocks through the target need count as landings. For a final partial block one may inspect the whole block.

**[P]** Discard initial $x<X^{1-\eta}$. For the remaining good paths, up to and including first landing or the final time, log heights differ from $n-\mu i$ by at most $(m+1)\eta n+O(n/B)$ by concatenation and the correction bound. Choose $(m+2)\eta<|1-\theta-c'\mu|$. This precludes landing on the early side and precludes survival on the late side. The argument proves power tails for fixed separation from the transition, without identifying their optimal exponents.

## 4. What the exponents exclude

### 4.1 The envelope plane

**[P]** On a nonrepeating positive odd orbit let $a_i=v_2(3x_i+1)$, $S_j=\sum_{i<j}a_i$, $W_j=3^j2^{-S_j}$. By (8),
$$
 x_j/W_j=x_0\prod_{i<j}(1+1/(3x_i))\longrightarrow c_0\in(0,\infty),\qquad
 S_j=\lambda j-\log x_j+O(1).
 \tag{15}
$$
In particular $j\le S_j\le\lambda j+O(1)$. Intermediate shortcut heights between successive odds lie between the smaller endpoint and twice the larger. Thus upper and lower polynomial envelopes and both logarithmic exponents transfer between clocks, including a lower exponent zero. So do stretched-exponential ceilings up to a constant in the exponent.

**[P]** Write $M_J=\max_{0\le i\le J}x_i$. The shortcut prefix through $S_J$ consists of at least $J+1$ distinct states bounded by $2M_J$. Therefore
$$
 M_J\gg J^{1/\beta},\qquad
 \#\{i\le J:x_i\le J^r\}\ll J^{0.927806r}\quad(r>0).
 \tag{16}
$$
The maximum estimate holds also on every contiguous interval of $J+1$ odd states. Neither statement assumes any growth of a future minimum. The second estimate gives zero relative frequency for every $r<1/0.927806$, allowing exceptional downward excursions.

**[P]** For actual exponents let $q=\liminf\log x_j/\log j$, $p=\limsup\log x_j/\log j$. For imposed envelopes instead let $0\le q\le p$ mean $cj^q\le x_j\le Cj^p$ eventually. A floor on the whole tail from time $J$ is equivalent to the latter lower bound up to constants. The entries below state the regions ruled out by the indicated estimates, with strictness as shown.

|Input|Excluded region|Scope|
|---|---|---|
|[P] Effective confined count|$p<1/h$ and also $p=1/h$ for a big-O ceiling|Every $q$, or no floor|
|[P] Uniform survival alone|$p-0.07219q\le1$ for $q>0$|Use the slack in (11)|
|[P] Confined count (7)|$p\le 1/0.925459$|Every $q$, including zero|
|[P] Order of the bounds|$q>p$|Inconsistent even without dynamics|
|[H] Residual region for these numerical lines|$0\le q\le p$, $p>1/0.925459$|No assertion of realizability|

**[P]** For the survival line use $J$ starts in $[J,2J)$, upper cutoff $O(J^p)$ and floor half the lower bound at $J$. For actual exponents use $p+\delta,q-\delta$ and choose $\delta$ after choosing a saving slightly bigger than $0.07219$. For the confined line use (16) and strict slack. In the triangle $q\le p$ the survival line adds no further exclusion to (7). The exact analytic threshold in this argument can also be stated without rounding as $p\ge1/F$ for the first choice in §1.4 with the **exact** cyclic moment of §1.3. This is a necessary condition, not an optimality claim.

**[R]** For $q=0$ no fixed positive power of $J$ is available as a tail floor. Even $m_J=\min_{i\ge J}x_i\to\infty$ supplies no such rate. Strict future minima have no guaranteed positive time density from distinctness. They do satisfy the no-descent test, including intermediate even states, but charging every visit to such a minimum without a multiplicity bound is invalid. A sequence of long excursions followed by a single new low can have arbitrarily few right-to-left minima. The real contribution of (7) is to count the whole excursion.

**[P]** A diagonal pair of logarithmic exponents need not give a constant-width band. When $c j^p\le x_j\le Cj^p$ actually holds, $D=\log(C/c)$ must satisfy $D\ge1+\lambda/p$. Here is a short derivation. On $[J,2J]$ put $r=\lceil\log_3(C(2J)^p)\rceil+1$. Equal length-$r$ valuation words give endpoints congruent modulo $2\cdot3^r$ by the affine equation, impossible at distinct times. With $\theta_i=\log x_i-\log(ci^p)$, partial valuation sums for each word lie in
$$
 [\theta_i+t\lambda-D-o(1),\,\theta_i+t\lambda+o(1)]\quad(1\le t\le r)
$$
by the product formula and $r=O(\log J)$. The candidate integer sets change on only $O_D(r)$ cells of $\theta_i$. For $D<1$ at most one choice occurs. For $m=\lfloor D\rfloor\ge1$ there are at most $m+1$ choices, the extra choice on proportion at most $D-m+o(1)$ by uniform distribution of irrational rotation. This follows uniformly over arcs by the geometric sum formula for each nonzero Fourier mode, continuous approximation and a finite grid of endpoints. Log count per position is at most $\log m+(D-m)\log(1+1/m)+o(1)\le D-1+o(1)$. Comparing with $J-O(r)$ proves the bound.

**[P]** Even a pure polynomial ceiling forces every limiting empirical shortcut process to have entropy rate at least $1/p$. Take a uniform start among the first $J$ shortcut positions. The next $r=\lceil p\log J\rceil+O(1)$ bits identify that start by the residue bijection, so have entropy $\log J$. Divide into blocks of fixed length $l$ and apply subadditivity. Each block law differs from the empirical $l$-word law by $O(r/J)$ in total variation, hence in the limit $H_l/l\ge1/p$ for every $l$. Fixed shifts preserve each limit by the same endpoint argument. In odd time use length $\lceil p\log_3(2J)\rceil+O(1)$ words and the endpoint test. If the gaps are eventually binary, their mean tends to $\lambda$ by (15), giving $p\ge\lambda/H_2(\lambda-1)$ by concavity of binary entropy. If only a fraction $\delta=o(1)$ are larger, their entropy contribution above the flag cost is at most $\delta\log(e(\lambda+1)/\delta)=o(1)$ by comparison with the geometric law of the same conditional mean. The pooled mean is at most $\lambda+o(1)$ by (15) and nonnegativity, including window endpoints. Thus $p\ge\lambda$ in this case.

### 4.2 A resonance obstruction for subexponential growth

**[P]** A mere ceiling $\log x_j\le C j^\alpha$, $0<\alpha<1$, forces the number of length-$n$ shortcut factors to be $\gg n^{1/\alpha}$, by applying the residue test to the first $\lfloor c n^{1/\alpha}\rfloor$ starts for sufficiently small $c$. Likewise a ceiling $2^{C(\log j)^2}$ forces at least $2^{c\sqrt n}$ factors. Under $\log x_j=o(j)$, (15) gives mean odd gap $\lambda$ and shortcut odd frequency $1/\lambda$. If one assumes only $\liminf \log x_j/j=0$, the conclusion is merely $\limsup S_j/j=\lambda$. This last condition allows long stretches of positive drift.

**[P] A narrower regime can be excluded.** Fix $A>0$ and real $b$. No simple odd orbit can eventually satisfy
$$
 g(j)\le\log x_j\le g(j)+1,\qquad g(j)=b+A j^\alpha,\quad 0<\alpha<3/5 .
 \tag{17}
$$
The same holds with an extra $o(j^{3\alpha-2})$ on the upper width, and for $g(j)=b+A(\log j)^2$ with width one. This goes beyond comparing the time spent in one fixed octave with its log height.

**[P] Proof.** Use infinitely many reduced lower convergents $h/Q$ to the irrational $\lambda$, with $0<\lambda-h/Q<Q^{-2}$ by the elementary continued fraction theorem. Choose real $N$ large with $g'(N)=\lambda-h/Q$. Then $Q\ll N^{(1-\alpha)/2}$ in the power case. Set $r=\lceil 3(g(2N)+2)\rceil$ and $L=r+Q$. On $[N+L,N+9L]$ the function
$$
 f(t)=\lambda t-g(t)-ht/Q+\log c_0
$$
is strictly increasing with derivative comparable to $L N^{\alpha-2}$ by the mean value theorem. Its variation is $O(L^2N^{\alpha-2})=o(1/Q)$, since $Q r^2N^{\alpha-2}\ll N^{(5\alpha-3)/2}$ and $Q^3 N^{\alpha-2}\ll N^{-(1+\alpha)/2}$. In the log-square case $Q\ll\sqrt{N/\log N}$, $r=O((\log N)^2)$ and the same estimates hold with curvature scale $(\log N)/N^2$.

**[P]** In (15) the log error relative to $\log c_0$ is smaller than every negative power of $N$ there, by the summable tail of $2^{-g(i)}$. Thus the integer $S_j$ equals $\lfloor hj/Q+f(j)\rfloor$ except possibly within distance $o(L^2N^{\alpha-2})$ of an integer, with the analogous curvature expression in the log-square case. This includes the stated extra width because $L\gg N^\alpha$. The entire variation can encounter at most one grid point of $Q^{-1}\mathbb Z$, even allowing that tolerance. Remove the inverse image of its tolerance neighborhood, of length $o(L)$ by the derivative lower bound. A remaining interval of length at least $3L$ lies in a single grid cell. There $S_{j+Q}=S_j+h$ whenever both times fit. Hence two length-$r$ gap words agree at distance $Q$. Their distinct endpoints would differ by at least $2\cdot3^r$, exceeding the height bound through $2N$. This contradiction proves (17).

**[R]** The estimate $Q r^2 N^{\alpha-2}=o(1)$ is not furnished by the displayed convergent bound at $\alpha=3/5$. Arbitrary fixed widths greater than one and arbitrary subexponential ceilings do not force the floor coding in (17). The earlier $\log\operatorname{lcm}\gg(\log X)^{3/2}$ result has a cycle hypothesis. Even granting such an inequality on an open prefix, $\log\operatorname{lcm}\le J\log X$ permits both polynomial and stretched-exponential ceilings. Likewise a lower bound of order $\log J(\log J/\log\log J)^{1/7}$ on a circuit count is compatible with a linear number of changes. None gives a positive lower exponential speed.

## 5. Controls and falsification

### 5.1 Which sparse rays actually grow polynomially?

**[P] [C]** All four specified rays have $q=p=32$ and zero limiting exponential rate in both clocks. Here are the constructions and certificate details. On the odd ray put $2^{a_i}y_{i+1}=3y_i+d_i$, and elsewhere use the ordinary odd map. Let $G_i=(1+i/J)^{32}$. The constants below bound $2^{-l}G_i\le W_i\le2^uG_i$. Then
$$
 y_j/W_j=y_0+\sum_{i<j}d_i/(3W_i)
$$
converges to a finite positive constant, proving the growth assertions once distinctness is checked.

|Ray|Seed|$J$|$(l,u)$|Maximum offset|Gap cap|
|---|---|---:|---:|---:|---:|
|[P] 28b|$12\cdot2^{80}+1$|128|0,1|47|2|
|[P] [C] 28c P2|$2^{161}-1$|512|1,21|37|2|
|[P] [C] 28c P3|$2^{161}-1$|512|1,21|37|3|
|[P] [C] 28d|$2^{2048}+3$|$2^{30}$|110,1560|37|7|

**[P]** For 28b take $S_j=\lfloor\lambda j-\log G_j\rfloor$. Consecutive differences are 1 or 2 by $3(128/129)^{32}>2$. Round $3y_i/2^{a_i}$ strictly upward to the first integer in class 5 or 7 modulo 12 respectively. The increment is at most 12, and oddness gives the stated offset cap. The width about the smooth profile tends to at most one in the sense of eventual bands of width $1+o(1)$. This violates §4.1 for a true ray.

**[P] [C]** For 28c use $a=v_2(3y+1)$ and successor $(3y+1)/2^a+6v$, $0\le v<2^{3-a}$. At a return to $3\bmod4$, boost if $W_i<512G_i$, otherwise contract. The feed is all positive-length binary strings concatenated in order of length then lexicographically, leading zeros included. For successive feed bits use boosts 112 or 121, returning to $3\bmod4$ with least legal choices. From gap 1 the four choices cover every odd residue modulo 8, and from 2 one of two choices returns. Boosts multiply $W$ by $27/16>(515/512)^{32}$. For contractions try budgets (sum, length) in this order, taking the lexicographically first legal return and stopping at the first returning prefix with $2^s>3^k$ for P2 or $3s\ge5k$ for P3.

|Certificate|Budgets|Uncovered after each|Witnesses|
|---|---|---|---:|
|[C] P2|(5,3), (8,5), (13,8), (16,10), (21,13), (24,15), (27,17)|16, 30, 442, 214, 2116, 58, 0|26020|
|[C] P3|(4,2), (5,3), (7,4), (9,5), (10,6), (12,7)|12, 4, 6, 1, 1, 0|69|

**[P]** The recursion lifts unresolved residues modulo $4\cdot2^s$, tries the possible moves and decreases the budgets by $(a,1)$. Lifting adds a multiple of $4\cdot2^{s-a}$ to a legal successor and preserves every usable valuation. Contractions decrease the boundary ratio $W/G$. Their prefix multipliers are at least $(3/4)^{17}$ or $81/4096$ respectively, using the cap for up to four P3 steps and total sum 12 thereafter. Either times 512 exceeds $(529/512)^{32}$. The boundary ratio lies in $[1,1024)$ by induction. Inside each block $G$ changes by less than two and $1024(3/2)^{17}<2^{21}$.

**[P] [C]** For 28d allow $d=37$ only at true gap 1, with 1 always allowed through gap 7. Work on odd residues modulo $2^{18}$. Start with anchors $3\bmod4$. At horizon zero give value 0 to anchors and minus infinity elsewhere. Each new value is the maximum of the previous value and, over actions, reward plus the least previous value of any lift of the successor modulo $2^{18-a}$. These are exactly the possible lifts by oddness of 3. Alternate rewards $100a-159$ and $158-100a$, deleting anchors of nonpositive value at horizon 20. Keep earlier optima on ties and try offset 1 first. Stabilization gives 65,096 anchors including 3. The replay checks every lift of the final policy and return rewards at least 5 and 644 respectively. At a boundary expand if $\log(W_i/G_i)<512+1024\xi_{\lfloor i/2^{20}\rfloor}$ with the same feed, otherwise contract. Since $1.58<\lambda<1.59$ and $\log G$ increases by less than one over 20 steps, expansion raises this log ratio by more than 5 and at most 12, contraction lowers it by at least $1/20$ and at most 110. The boundary range stays within $[0,1548]$. Partial changes are in $[-110,12]$ by the gap cap, giving the stated envelope.

**[P] [C]** A return $y_{i+h}=y_i$ implies $W_{i+h}<W_i$, hence $h<c(J+i)$ for $c=1/32,1,2^{64}$ for 28b, both 28c and 28d respectively by the table. The [Simons–de Weger estimate from Rhin, quoted in the proof of Lemma 2.2](https://arxiv.org/pdf/math/0512006#page=11) gives $|s\ln2-h\ln3|>1/(500h^{14})$ for integer $h\ge1$ and any integer $s$. Apply it to the gap sum on the return. Multiplying the actual steps then gives
$$
 1/(500h^{14})<\ln(W_i/W_{i+h})\le d_{\max}2^l h/(3y_0G_i).
$$
But $h^{15}/G_i<(cJ)^{15}$ and the replay checks $500d_{\max}2^l(cJ)^{15}<3y_0$ in each case. Thus the prescriptions define single-valued maps. In particular no possible edit of these four maps occurs below the smallest of the bounds $2^{-l}y_0$.

**[P] A stretched-exponential control.** Replace $G_i$ in 28b by $2^{\sqrt{i+1024}-32}$ and use seed $12\cdot2^{256}+1$. Increments of the exponent are at most $1/64$, so the same rounding works. Now $G_i\le W_i<2G_i$, and $y_i/W_i$ tends to a positive constant with error smaller than any inverse power. A return would have $h<3\sqrt{i+1024}$ by the factor-two bound. For $v=\sqrt{i+1024}\ge32$ the function $v^{15}2^{-v}$ decreases by logarithmic differentiation. Hence $h^{15}/G_i<96^{15}$, giving the same contradiction. This is a sparse genuine integer map with variable offsets and order $2^{\sqrt i}$. Its width is at most one plus a superpolynomially small error after an appropriate constant shift. It is separated by (17).

**[R]** The exponent lines alone do not reject the four polynomial rays. The fixed affine score and endpoint congruence used here cease to be functions of the word when offsets vary. In particular 28c and 28d preserve the first genuine valuation, which does not preserve the whole future word. At an edited edge the discrepancy $2^a y'-3y-1$ is nonzero. A true two-letter future word requires divisibility by $2^{1+a+a_{\rm next}}$ by binary lifting, and a realizable two-letter past ending at $y'$ requires divisibility by 9 by inverse iteration. Together they require a multiple of 72, impossible for a nonzero discrepancy at most 46. The tests concern interior edges.

### 5.2 Integer measurements

**[C]** Every entry below is reconstructed from the exact state tables. Define the empirical pair on $I$ as the minimum and maximum of $\log y_j/\log j$ for $j\in I$. A cell gives the attaining index and the value truncated down to six decimals. This specifies the exact value by the indexed integer in **controls.tsv** or **integer_paths.tsv**. The rate is $\log(y_{4096}/y_0)/4096$ in bits per odd step. Natural-log rates multiply by $\ln2$. Strict suffix minima include the last state. The control window is $2048\le j\le4096$, with records counted on $0\le j\le4096$.

|Control|Shortcut clock|End bits|Records|Minimum|Maximum|Rate|
|---|---:|---:|---:|---|---|---:|
|28b|6330|246|991|2053, 19.494944|4088, 20.497456|0.039552|
|28c P2|6381|273|462|2143, 22.192987|3944, 22.777898|0.027101|
|28c P3|6381|273|411|2173, 22.112139|4060, 22.769812|0.027101|
|28d|5982|2559|882|4086, 212.742251|2083, 232.707986|0.124513|
|$5x+1$ from 7|8246|1268|1404|2082, 55.077808|4096, 105.627284|0.308769|
|$7x+1$ from 27|8329|3175|2385|2048, 138.566301|4095, 264.831511|0.773910|
|Mod-768 from 5|4096|2400|4097|2048, 109.207834|4096, 199.940781|0.585197|
|Square-root control|6452|300|509|4071, 24.932293|2052, 25.805033|0.009767|

**[P]** For Mod-768 use the residue table in **census.c**. Each row $x=r+6\cdot2^a t$ maps to $y_0+18t$ with offset $2^a y_0-3r$. The replay checks unique coverage of all 384 odd classes and images $5\bmod6$. From then on every gap is 1 and the offset is bounded. Summing the geometric correction gives exponential rate $\log(3/2)$ in either clock and polynomial exponents both infinite. For $Q=5,7$ on a divergent odd orbit the log rate at $J$ is $\log Q-S_J/J+o(1)$ by Cesàro convergence of the log corrections. **[H]** Divergence and the limiting rates of the two displayed starts are not established here. The frequently used values $\log Q-2$ require mean gap 2. Mod-768 has a periodic variable offset. It is not a constant-offset example.

**[C]** On the genuine shortcut let $g$ be the first time below the seed. Records are counted on $[0,g)$, so their density is exactly the displayed fraction. Extrema are on $2\le t<g$. Extending through the first 1 changes the minimum to zero and leaves the maximum unchanged. On that extended interval of states beginning at time zero, the only strict suffix minimum is the final 1.

|Seed|Time to 1|Odd steps|Peak at time|Glide records|Minimum|Maximum|
|---:|---:|---:|---|---:|---|---|
|27|70|41|4616 at 45|3/59|58, 0.942912|2, 5.954196|
|703|108|62|125252 at 48|3/81|80, 1.628398|2, 10.628445|
|26623|194|113|53179010 at 35|3/65|64, 2.613987|2, 15.870340|
|837799|329|195|1487492288 at 32|3/105|104, 3.027230|2, 20.846170|
|63728127|592|357|483308017730 at 41|4/376|369, 3.074964|2, 27.095351|

**[C]** All $1\le x\le2^{20}$ reach 1 under genuine tripling, with maximum shortcut time 329 and maximum shortcut peak 45119577824. Thus the infinite miss count here is exactly zero for $B\ge1$. All four sparse controls and the square-root control agree on this population since their edit seeds and lower bounds exceed that peak. The finite table below has $X=2^{20},t=40$. The box column enforces $1024<T^i x\le X$ for every $0\le i\le40$. The last column requires $T^i x\ge x$ through 40, allowing repeats. **counts.tsv** also gives $n=4,8,12,16,20$, $X=2^n$, $t=0,n,2n$ and all four floors $1,X^{1/4},X^{1/2},X^{3/4}$.

|Map|$B=1$|32|1024|32768|Box|No descent|
|---|---:|---:|---:|---:|---:|---:|
|$3x+1$|990381|856437|455480|106554|176015|5919|
|$3x-1$|1009539|837271|462583|108973|179523|6167|
|$3x+5$|1028335|851228|466615|105589|183305|6147|
|$5x+1$|1047120|1039645|977218|692743|36504|205896|
|$7x+1$|1048275|1045806|1022190|829831|4799|317523|
|Mod-768|1048555|1047902|1031809|827408|0|349528|

**[C]** Direct iteration gives least shortcut periods 3 and 11 from 5 and 17 under $3x-1$, period 27 from 187 under $3x+5$, and period 7 from both 13 and 17 under $5x+1$. In the carry-free rule below the odd returns from 1 for offset masks 13, 31 and 35 have lengths 2, 3 and 1, with the low bit encoding the constant coefficient.

**[R]** The fixed shifts $-1,+5$ retain the balanced affine proof with a constant factor in (1) and unit multiplication of binary residues. The confined log correction is still bounded in magnitude by a constant times the reciprocal on positive states. The known cycles violate simplicity, so do not refute the growth bounds. The proofs do not separate these fixed shifts from $+1$ as a full convergence argument would have to. For 5 and 7 the typical binary drift has the opposite sign, and the entropy tilt used for an upper tail at $u>1/2$ no longer applies. In the carry-free control over $\mathbb F_2[t]$ with multiplier $1+t$ and offset of constant term one, degree after dividing by $t$ never exceeds the maximum of the initial and offset degrees. Finiteness forces eventual periodicity. The integer height and rational subspace steps do not transfer to this field.

## 6. A model near the remaining boundary

**[P] A symbolic construction.** For any $p>1/h$, in particular $p=1.081$, there is a shortcut word with the following properties.

* Its prescribed real trajectory, obtained by using the indicated branch at each step, has distinct positive heights comparable to $(1+t)^p$.
* For some $1/h<d<p$, no two starts $i<j$ share $\lceil d\log(j+J)\rceil$ consecutive bits, for a fixed $J$. Thus this model clears the logarithmic repeat obstruction with slack.
* Its empirical entropy rate in every limiting process is at least $1/d$, and it has linearly many 10 transitions.
* No positive integer has this infinite parity word.

**[P] Construction.** Choose $1/d<H<h$ and a sufficiently large fixed block length $L$. Prescribe cumulative one counts at boundaries $mL$ by
$$
 K_m=\left\lfloor (mL+p\log(1+mL))/\lambda\right\rfloor .
$$
Each block weight is $uL+O_p(\log L)$ uniformly. Fix the first two bits to 10. Fix the third bit of block $m$ (zero-based) opposite to the parity at time $mL+2$ of the positive integer $m+1$ under the genuine shortcut. This diagonal rule proves the last assertion and leaves at least $2^{HL}$ choices per block by the factorial bounds for binomial coefficients. Independent uniform choices give each repeat event $E_{ij}$ of length $r_j=\lceil d\log(j+J)\rceil$ probability at most $2^{-H(r_j-2L)}$. Indeed at least $r_j/L-2$ full blocks in the later window are forced when exposed left to right. Even for overlapping windows, within each forced block the symbols are copied recursively from earlier positions.

**[P]** The following argument ensures simultaneous avoidance. Choose $1<b<dH$ and assign event weight $w_{ij}=(j+J)^{-b}$. Join events using any common block. For a fixed block starting at $t$, the sum of weights of events touching it via their earlier window is at most $\sum_{j\ge1}(L+r_j+1)(j+J)^{-b}=o_J(1)$. For the later window $j\le t+L$ and $j\ge t-r_{t+L}$. Its sum is at most $O((L+r_{t+L}+1)(t+J)^{1-b})=o_J(1)$ uniformly in $t$, since $j+J$ is then comparable to $t+J$. An event touches $O(1+r_j/L)$ blocks, so the product of $1-w$ over its neighbors is at least $\exp(-o_J(1)\log(j+J))$. For large $J$ its probability is at most its own weight times that product. For any finite subfamily this ensures positive avoidance probability. Indeed induct on the size of a conditioning set of avoided events. Remove the neighbors of the tested event from that set. Independence bounds the numerator by its original probability times the probability of avoiding the nonneighbors, while the chain rule and induction bound the denominator below by the same avoidance factor times the product over removed neighbors. The conditional probability is thus at most the weight, proving the induction and positivity. Take a diagonal subsequence of finite avoiding assignments on the finite block alphabets.

**[P]** At all times the homogeneous multiplier is comparable to $(1+t)^p$ by the boundary formula and bounded block length. For a real seed $\sqrt2$ the normalized additive correction converges since $p>1$. Different times have distinct rational multipliers by unique factorization, so rational additive terms cannot cause a repeat. The entropy proof in §4.1 now applies with $d$ using the repeat restriction. The forced 10 in every block supplies the transition count. Every finite word has an integer residue realization, consistently modulo increasing powers of two. Its inverse limit in the 2-adic integers fails to be a positive integer by construction.

**[R] Scope.** At $p=1.081$ the cumulative through-height count is $O(X^{1/1.081})$, below both numerical ceilings in this report. The example meets the scalar growth, word-count, drift, repeat and circuit lower tests. It does not provide integer endpoint congruences for the displayed real states, all translated-interval estimates, or an integer survivor. The example is a countermodel to combining those scalar and symbolic tests alone. It is not evidence for an actual escaping integer.

**[H] Remaining wall.** For arbitrary positive starts, excluding every polynomial ceiling would follow from a uniform $X^{o(1)}$ duration bound in $[1,X]$ on distinct runs. The analogous bound $O((\log X)^{1+o(1)})$ would exclude every stretched exponential with fixed exponent below one. Neither follows by repeating (5) at subsequent clocks. **[P]** On the flat profile there are at most $2^{m(k-1)}$ difference vectors, so convexity gives $e\ge2^{-m(k-1)(j-1)}$. Also $C_q\ge h$ by nonnegative relative entropy. Thus the cost $F$ of (6) is at least $h-(1-h)\tau s\ge2h-1>0$. The remaining arithmetic problem is simultaneous compatibility of many blocks with **one small positive integer lift**, beyond separated differences and their marginal moments. A $q=0$ oscillatory escape above the ceiling threshold, a sufficiently wide regular power law, and a sufficiently wide stretched exponential remain unexcluded here.

## 7. Audit and reproduction

**[P]** The proof contract is a necessary condition on simple positive trajectories of the fixed map. The only numerical inputs to (7) and (8) are the upper moments of §1.4. The order of choices is fixed $k,j,m,q$, then $\sigma,M,\eta$, then a fixed clock bound, then large $n$. The guard upper bound is imposed separately in both applications. The eighth minimum in §2.1 is needed even when the seventh lies at the last position of a block. Only (8) and its simpler variant use injectivity of a time shift on the orbit. The population proof pays explicitly for mergers.

|Node|Input and audit test|Evidence ceiling|
|---|---|---|
|Separation (2)|Nonzero coordinates, fixed bases, rank drops, strictly negative product exponent|[P] Ineffective rational subspace argument|
|Moment (5)–(6)|Whole labels on each class, conditional odd units, one common final slice, guard upper length|[P] No independence of actual blocks|
|Confinement (7)|Protected eighth block, distinct rows, no tail floor|[P] [C] Upper bound on duration|
|Scattered visits (8)|Fixed-time injectivity at a record, arbitrary translate|[P] [C] No lower bound at each time|
|Survival (10)–(14)|Time and weight multiplicity, clock-sensitive smoothing, strict floor, octave boundaries|[P] [C] Population estimates only|
|Resonance (17)|One-cell interval, curvature and denominator estimates|[P] Strict exponent and width conditions|
|Controls|Residue covers, all policy lifts, return bound, finite prefix checks|[P] [C] No infinite claim from a finite trace|

**[C]** Run **bash replay.sh** in the supplied directory. It enforces 240000 KiB virtual memory, a 12-second limit per compiler and program and a 14-second outer timeout. The sources use GCC with **-O2 -Wall -Wextra -Werror -std=c11** and **-lm**, and Python integers and rational numbers. The moment checker compares all ordered shifts directly at small precisions. The census uses checked wide integer arithmetic and includes time zero. Every row of the three tab-separated tables is regenerated and checked against a digest. The tables retain the exact heights, not just decimal estimates. For the log ratios the checker retains 60 leading bits and adds $2^{-55}$ to the lower log bound, more than the truncation and series errors combined. Reported extrema have disjoint comparison intervals. The C census independently brackets the genuine log ratios by 38 steps of fixed-point interval squaring, rejecting ambiguous bits or extrema. The replay does not certify the asymptotic proofs.

**[P] Provenance.** The width and ray constructions build on the earlier reports on width versus duration (202, Part II), the two-prime band problem (203, Part II), and complexity of nonrepeating trajectories (208, Part II). The minimum and smoothing arguments develop the no-landing dichotomy (205, Part I) and adaptive two-piece count (207, Part II). The new counting steps use multiple unequal-height observations, a partition weighted by length plus height gain, and separate confinement and population arguments. The replay adapts the earlier finite return rules, residue policy and directed log routines. No claim of priority is made.

---

## Part II — Wave 210-Astra-B (`Test 541`): Exact $3$-Adic Harmonic Inverse-Tree Operator $\mathcal{L}^*$, Spectral Radii Across Function Spaces, Sign-Sensitive Frontier Monotonicity & Depth-25 Certified Density Enclosures

# Harmonic first entries, the Syracuse density at individual points, and signed loss

## Results and scope

[P] Use odd starts and count **odd transitions** to first entry in a whole odd cycle. Write \(p_\Gamma\) for its natural basin density among all positive integers, \(\alpha=\tfrac12\log(4/3)\), and \(Z_n\) for the sum of reciprocals in layer \(n\). The answers for the unedited tripling rules \(d=1,-1,5\) are
\[
 Z_n\longrightarrow\alpha p_\Gamma,\qquad
 \Phi(n)=\sum_{x\in L_n}\frac{v_d(x)}x
 \ \longrightarrow\ \alpha p_\Gamma,\qquad
 \Phi(n+1)-\Phi(n)=\sum_{x\in L_{n+1}}\frac{d\,v_d(x)}{x(3x+d)}
 \quad(n\ge1).
\]
The sequence \(\Phi(n)\), starting at \(n=1\), is strictly increasing for positive offsets and strictly decreasing for the negative offset. This concerns the **canonical pointwise limit** \(v_d=\lim_m(\mathcal L^*)^m1\). It is finite on the transient layers. It is infinite at every negative-offset cycle vertex. It has mean one, is lower semicontinuous as an extended function, and is essentially unbounded in **every** open unit ball. There is no nonzero bounded fixed density.

[P] The main technical step below is an everywhere convergence argument. It decomposes the inverse words at failed tests, with enough untested letters left to smooth the endpoint distribution. This gives a series of nonnegative terms with sum possibly \(+\infty\), even at Haar-exceptional points. It also yields pointwise domination of every positive-depth approximation by a fixed multiple of the limit. This domination allows the limit through an infinite integer frontier. A separate simple-path estimate controls the negative sign.

[P] Define the explicit rational number
\[
 b=2^{1024},\qquad Q=101b,\qquad \eta=2^{-2\cdot 3^Q}.
\]
[C] With the analytical estimates below, depth 25 gives
\[
 \boxed{p_1^{(+)}\ \ge 2.419348\,\eta,\qquad
 p_1^{(-)}\ \le 1-0.080055\,\eta.}
\]
[R] These bounds are extremely weak. The upper bound uses the **other two** negative-offset cycles. The decreasing limit at 1 does not by itself give a computable small upper bound. The intervals overlap. No ordering of the two densities, no lower bound of \(1/2\), and no exclusion of additional components follows here.

[R] The raw first-hit constant \(\log(4/3)/3\) uses **all** starts and a different clock. Odd starts in raw time give \(\log(4/3)/6\). Using either with the proposed odd inverse recursion would misnormalize the answer. For example, the positive root has no odd first arrival at raw time 1, but has 5 at odd time 1. A first hit of a single marked member of a longer cycle also has a different boundary from first entry into that cycle.

[P] Tags govern each paragraph, display, proof or table beginning with them. [P] gives an argument, [C] an exact computation or directed enclosure, [R] a refutation or a limit of the method, and [H] an unsettled statement. Logarithms are natural unless indicated. This is an informal mathematical argument. The finite replay does not verify infinite arguments.

[P] The three starting points in the project are *Finite residue loss and harmonic first arrivals in the Collatz inverse tree*, §§2–4, *Natural density, first landings and the mass of an escaping ray*, §§4–9, and *What escapes the inverse tree of 1?*, §§5–7 and Appendices A–B. In particular the increasing positive frontier and the negative cycle divergence already appear in the last work. The law below is the one in [Tao, Lemma 1.12 and Remark 1.13](https://arxiv.org/pdf/1909.03562). The proofs here include the needed quantitative mixing and density arguments. No large external verification floor or empirical density is assumed.

## 1. Operators, clocks and boundary terms

[P] For \(q=3,5\), \(d\) an odd \(q\)-unit, use normalized additive Haar measure \(m\) on \(\mathbb Z_q\). Set
\[
 A_e x=(qx+d)/2^e,\quad
 P g(x)=\sum_{e\ge1}2^{-e}g(A_e x),\qquad
 T f(y)=\sum_{\substack{e\ge1\\2^e y\equiv d\pmod q}}
       q2^{-e}f((2^e y-d)/q).
\]
The letter \(T\) denotes \(\mathcal L^*\). The two residue series in the question are exactly its tripling case. Each \(A_e\) scales Haar volume by \(1/q\), so \(\int Tf\,g\,dm=\int f\,Pg\,dm\). Thus \(P1=1\), \(mT=m\), and \(T\) contracts \(L^1\). In general \(mP\ne m\). Multiplication of coordinates by \(d\) conjugates offset 1 to offset \(d\).

[P] For independent gaps of law \(\Pr(G=e)=2^{-e}\), set
\[
 S_i=\sum_{j\le i}G_j,\qquad W_i=q^i2^{-S_i},\qquad
 B_i=\sum_{j\le i}q^{j-1}2^{-S_j}.
\]
A reverse word from \(y\) has endpoint \(x=(y-dB_i)/W_i\). The one congruence \(y=dB_i\bmod q^i\) implies integrality at every prefix by reduction. The density \(f_i=T^i1\) is \(q^i\Pr(dB_i=y\bmod q^i)\). The \(q\)-adic series \(dB_\infty\) converges and gives the unique \(P\)-stationary probability, since the first \(i\) digits forget every starting law in \(i\) steps. Its finite densities form a martingale. This says nothing by itself about a specified integer.

[P] On positive odd integers take \(Vx=\operatorname{oddpart}(qx+d)\) where the numerator is positive. Write \(L_0=\Gamma\), \(L_{n+1}=V^{-1}L_n\) with the internal cycle edges removed, and \(\Phi_f(n)=\sum_{L_n}f(x)/x\). For a retained edge \(2^e y=qx+d\),
\[
 \frac{f(x)}x=\frac{q\,2^{-e}f(x)}y+
                 \frac{d f(x)}{x(qx+d)}.                              \tag{1}
\]
There is no extra factor. For any nonnegative test, sum the linear term on **retained** edges and add the displayed defect when finite. Equivalently use \(\Phi_{Tf}(n)\) and subtract the linear weights of all omitted edges. For unbounded tests this subtraction is only shorthand when defined. For \(d<0\) an identity of positive sums follows by moving the absolute defect to the left.

[P] In the three tripling cases, the omissions at \(n=0\) are \(\sum_{x\in\Gamma}3 f(x)/(3x+d)\) and, only for \(d=5,\ 1\in\Gamma\), \(3f(-1)/2\). The latter is the formal edge \(y=1,e=1,x=-1\). There are no omissions for \(n\ge1\). For a single marked cycle vertex one removes the edge whose **source is the mark**, at the depth of its successor. For more general positive offsets, check \(2^e y>d\) separately at every layer. Nonunits have no incoming odd edges.

[R] A weak inequality \(Tf\ge f\) for positive offset or \(Tf\le f\) for negative offset gives the corresponding weak direction on complete rows. Strictness requires positive test mass on a retained child or strict linear slack. Zero tests, a.e. inequalities evaluated at integers, and tests supported away from the tree cannot supply this conclusion. Nonunit vertices have no defect at all.

## 2. Exact radii and the finite obstruction

[P] With \(E_k\) conditional expectation on the first \(k\) digits, the finite operator used here is \(T_k=E_k T\) on \(k\)-digit inputs. Inverse division consumes one additional digit. Arbitrary representatives, minimum lifts and maximum lifts define other problems. The results for this compression and for the exact operator are
\[
\begin{array}{c|cc}
 &q=3&q=5\\\hline
 r(T_k),\ k\ge1&1&1\\
 r(T:L^1)&1&1\\
 r(T:L^2)&1&\sqrt{5/3}\\
 r(T:C),\ r(T:L^\infty)&3/2&5/2\\
 r(T:C^\beta),\ \beta>0&3^\beta\,3/2&5^\beta\,5/2 .
\end{array}                                                        \tag{2}
\]
Here \(C^\beta\) uses the supremum norm plus the difference quotient for the \(q\)-adic metric. In finite dimension \(T_k^k f=f_k\int f\), since its adjoint is the restriction of \(P\) and the forward chain forgets the starting cell. The spectrum consists of 1 and 0. The \(L^1\) norms of all powers are one.

[P] For the other rows, write \(J=2^s B_n\) at clock \(S_n=s\). It determines the word for fixed \(s,n\). Subtract \(q^{n-1}\), read the last gap as the 2-adic valuation of the remainder when \(n>1\), divide, and repeat. In one output cell the \(J\)'s are distinct in one residue modulo \(q^n\). Since \(B_n\le ((q/2)^n-1)/(q-2)\), the contribution at this clock to \(f_n\) is at most
\[
 q^n2^{-s}+(q/2)^n/(q-2).
\]
Sum to \(s=16n\). Beyond this use \(q^n\Pr(S_n>16n)\le[q(1+\sqrt2)/256]^n\), by the generating function \(z/(2-z)\). Thus \(\|T^n\|_\infty=\|f_n\|_\infty=O((n+1)(q/2)^n)\). The all-ones word at \(y_*=-d/(q-2)\) gives the matching exponential lower bound. Each \(f_n\) is locally constant, so essential and ordinary suprema agree.

[P] In \(L^2\) there is the exact norm identity \(\|T^n\|_{2\to2}=\|f_n\|_2\). On each \(n\)-cell use the conditional probability measure. Each compatible inverse word maps it to Haar, so the triangle inequality bounds the conditional norm by \(f_n\|f\|_2\). Constants attain equality. If \(l_s\) counts words per cell at clock \(s\), ordering the nonnegative \(J/q^n\) in each cell gives \(\sum_{\rm cells}l_s^2\le\sum_{\rm words}(1+2J/q^n)\) at that clock. Apply Cauchy over the first \(16n\) clocks and use the preceding tail. The sum of squared norms of the individual clock densities is at most
\[
 (q/3)^n\,\mathbb E_*\left(1+2J/q^n\right),
 \qquad \Pr_*(G=e)=3\cdot4^{-e}.
\]
In reverse order \(J/q^n\) is \(1/q\) times the sum of products of zero through \(n-1\) factors \(2^G/q\), each of mean \(3/q\). Thus the expectation is \(O(n+1)\). The diagonal alone gives \((q/3)^n\) from below. Taking \(n\)-th roots gives (2).

[P] On a common \(n\)-cell the inverse words expand distances by \(q^n\). Across cells use the supremum bound. This gives the Hölder upper radius. For the lower bound take the indicator of \(y_*\bmod q^k\) and compare outputs at \(y_*\) and \(y_*+q^{n+k-1}\). For fixed \(n\) first keep a finite set of words including all ones, with omitted weight at \(y_*\) less than \((q/2)^n/2\). For sufficiently large \(k\), every retained inverse hitting \(y_*\) exactly leaves the ball on perturbation, and every other retained inverse stays outside. The output difference is at least \((q/2)^n/2\), while the input seminorm is \(q^{\beta(k-1)}\). This proves the lower radius by the norm formula for spectral radius.

[P] No bounded nonzero pointwise \(Tf\le f,\ f\ge0\) is possible, since \(f(A_1x)\ge(q/2)f(x)\) iterates. In \(L^\infty\) the same argument works a.e. by nonsingularity. Either one-sided inequality for an integrable function forces equality a.e. by the Haar integral. Thus neither pointwise periodic inequality in the question admits a nonzero nonnegative periodic solution. The identity
\[
 Tf(y)-\tfrac12 Tf(2y)=\tfrac q2\,\mathbf1_{2y=d\bmod q} f((2y-d)/q)
\]
also shows that if \(Tf\) has precision \(k\ge1\), \(f\) has precision at most \(k-1\). In particular no \(f_k\) stabilizes. For tripling \(f_1=(0,1,2)\), while \(f_2=(0,8,16,0,11,4,0,2,22)/7\) for \(d=1\). The only normalized one-digit compressed eigenvector already fails at the next lifts.

[C] Exact cyclic summation gives these floors in millionths. The last column is the full Haar second moment. The finite eigenvalue is 1 in every row.

| \(k\) | min on units | max | \(f_k(1)\) | \(\int f_k^2\) |
|---:|---:|---:|---:|---:|
|1|1000000|2000000|1000000|1666666|
|2|285714|3142857|1142857|2142857|
|3|164589|4796580|992069|2604431|
|4|144916|7268538|927627|3068646|
|5|108033|10977777|964301|3534161|
|6|90392|16526982|955419|4000329|
|7|77101|24848599|860359|4465821|
|8|75066|37334799|774576|4931742|

[R] Quintupling is not subcritical for this operator. Its stationary probability is singular. Indeed for any \(2<c<\log_2 5\) the words with clock \(\le cn\) have probability tending to one and occupy at most \(2^{\lfloor cn\rfloor}\) cells by the binary waiting-time code. Their Haar measures are summable. The limsup is Haar null and has stationary probability one. In particular the tripling argument for an integrable density cannot simply be copied.


## 3. An explicit clock and digit estimate for tripling

[P] Here and below \(q=3\). We give details because an ineffective mixing constant would invalidate the numerical claim. By scaling, use \(d=1\). At length \(n\) and clock \(s\) let \(h_s\) be the subprobability density of \(B_n\) modulo \(3^{n+J}\), where \(J\ge0\) is fixed. We will use
\[
 \sum_s\|h_s-E_{n-1}h_s\|_1\le n^{-3}                               \tag{3}
\]
for sufficiently large \(n\), with \(n\ge b\) sufficient for \(J=0,1\). In particular \(\|f_n-f_{n-1}\|_1\le n^{-3}\). This joint estimate keeps the complete halving clock.

### Binary cancellation with a marked clock

[P] Realize the gaps as waiting times to successive ones in fair bits. For a prefix of length \(l\) containing \(j\) ones the accumulated translation is \(U/2^l\), with
\[
 U=\sum_{i=1}^j3^{i-1}2^{l-t_i}
\]
where \(t_i\) are the one positions. The remaining translation is multiplied by \(3^j2^{-l}\). For fixed \(l,j\) these \(U\)'s are distinct even modulo \(2^l\). At the last differing position the odd coefficient gives the exact valuation of the difference. For a unit frequency \(t\) modulo \(3^r\), the frequency for the remainder is the balanced lift of \(t2^{-l}\bmod3^{r-j}\). In this section a unit means \(3\nmid t\).

[P] Write \(\chi_r(z)=\exp(2\pi i(z\bmod3^r)/3^r)\) and
\[
 M(r,t)=\sum_s\left|\mathbb E\big[\mathbf1_{S_{r-J}=s}\chi_r(t B_{r-J})\big]\right|.
\]
For \(r>J,\ R=\max(2^{290},64(J+1))\) we claim \(M(r,t)\le(R/r)^{12}\). Below \(R\) use 1. In the induction one may condition on a stopped prefix before completion and pay the average of the remaining bounds, since translating the residual clock preserves its \(\ell^1\) norm. For fixed prefix length and one count the continuation, including its clock shift, is identical for all such prefixes. Thus one can average their phases **before** taking moduli. Exceptional paths can always be charged their probability, including paths reaching the last one early.

[P] First suppose the current conductor \(r'\) is at least \(0.99r\), \(r\ge R\), and the balanced frequency \(t'\) has \(s=v_2(t')\ge 2^{264}\). Then \(s<1.6r'\). Expose \(s\) bits. Their one count \(j\) is binomial. The event \(j>0.55s\) costs at most \(100/s\) by variance. On the rest, even after 128 further bits at least \(r/16\) conductor digits remain, more than \(J\). Write \(t'=2^s u\) with \(u\) odd. For the next \(L=128\) bits of one count \(a\), the phase multiplier is
\[
 \chi_{r'-j}(u U/2^L)
 =
 \exp\left(2\pi i\,\frac{uU}{2^L3^{r'-j}}\right)
 \exp\left(-2\pi i\,\frac{uU\,3^{j-r'}}{2^L}\right),
\]
where the last power is taken modulo \(2^L\). This follows by adding a multiple of \(3^{r'-j}\) to make the numerator divisible by \(2^L\). The first factor differs from 1 by at most \(2^{-100}\) since \(|u|/3^{r'-j}\le 3^j2^{-s}/2\le2^{-0.12s}\) and \(U/2^L\le(3/2)^L\).

[P] The order of 3 modulo \(2^L\) is \(2^{L-2}\) by repeated squaring starting at \(3^2-1=8\). Each residue of \(j\) modulo this period has probability at most twice the reciprocal period. Indeed a unimodal mass function of maximum \(m_0\) has progression mass at most \(1/D+2m_0\) at stride \(D\), by comparing with adjacent blocks on the two monotone sides. Here \(m_0\le2/\sqrt s\) by the central binomial bound \(\binom{2h}h/4^h\le1/\sqrt{h+1}\), obtained by induction. Thus the multiplier \(-u3^{j-r'}\) has probability at most \(8/2^L\) per residue even if we discard the bad counts. Orthogonality modulo \(2^L\) and the injection above bound the mean squared modulus of the unnormalized phase sum at count \(a\) by \(8\binom La\). Summing square roots with the bit probabilities gives at most
\[
 2^{-L}\sum_a\sqrt{8\binom La}\le\sqrt{8(L+1)/2^L}<2^{-58}.
\]
The first \(s\) bits were used only to randomize \(j\). Their own phases may be discarded by the triangle inequality. The total coefficient cost of this long trial, including the phase error and exceptional binomial probability, is less than \(2^{-56}\).

[P] For a start with \(s<2^{264}\), expose individual bits until the balanced frequency has relative magnitude at least \(1/16\). As long as it is smaller and even, division by two is literal whether or not a conductor digit is lost. When odd and small, the next balanced representative has relative magnitude at least \((1-3/16)/2\). Hence this takes at most \(s+1\) bits. At the large frequency expose two further bits, grouping 01 with 10. Their translations differ by \(1/4\), so their phase distance modulo 1 is at least \(1/64\). Their averaged modulus is at most \(1-2/64^2\), using the sine chord bound on \(1-|\cos\pi x|\). Since they have probability \(1/2\), the trial costs at most \(1-2^{-12}\). The stopping decision precedes this pair.

[P] Repeat at most \(2^{18}\) short trials, stopping at the first long start and using the long estimate once there. All short trials together consume fewer than \(r/100\) bits. The mass of branches still short after all trials is at most \(\exp(-64)\). The combined cost on branches entering a long trial is at most \(2^{-56}\) by conditioning at first entry. The coefficients used here are nonnegative after taking moduli of each grouped phase sum. They have total at most one at every split. Every retained continuation has conductor between \(r/16\) and \(r\). In the short case the conductor could remain \(r\) on an all-zero prefix. To avoid a circular induction, bound continuations at the same conductor by \(\max_t M(r,t)\), and smaller conductors by \(16^{12}(R/r)^{12}\). The exceptional probability of early completion in a long trial can be paid with the latter bound **only if it is at least one**. Otherwise use the following sharper estimate. For \(s<r/2\) completion is impossible in the long trial and the conductor always stays above \(r/16\). For \(s\ge r/2\), the binomial tail is \(\le\exp(-s/200)\) by the exponential moment \(\mathbb E e^{u(j-s/2)}=(\cosh(u/2))^s\le e^{su^2/8}\) at \(u=1/5\). Thus branches leaving fewer than \(r/16\) digits cost at most \(e^{-r/400}\le 2^{-60}(R/r)^{12}\), directly. For \(s<r/2\) the bad counts are paid by the earlier \(100/s\) bound times the continuation bound. Consequently, with \(a=(R/r)^{12}\) and \(m_r=\max_t M(r,t)\),
\[
 m_r\le 2^{-55}\max(m_r,2^{48}a)+2^{-60}a .
\]
This proves the induction, including prefixes that consume no conductor digit.

### Conversion to a joint density bound

[P] Split the \(n\) gaps into a head of length \(a=n-\lfloor n/12\rfloor\) and a tail of length \(l=n-a\). The probability that \(S_j\notin[9j/5,3j]\) is at most \(2e^{-j/200}\) by the generating function at \(9/10,11/10\). Remove bad head clocks and \(B_a>n^5\) at cost at most \(2e^{-a/200}+1/(3n^4)\), since \(\mathbb E B_a=a/3\). For each retained head clock \(s\), the spacing argument of §2 gives an output subdensity bounded by \(n^5+3^{n+J}2^{-s}\le n^5+1\), hence \(L^2\) norm at most \(2n^{5/2}\). The tail at fixed clock convolves it with the law of \(3^a2^{-s}B_l\) restricted to that clock. Above conductor exponent \(n-1\), its Fourier multiplier has modulus at most \((R/l)^{12}\le n^{-8}\) for \(J=0,1,\ n\ge b\). For fixed larger \(J\), use the largest threshold for the extra digits \(0,\ldots,J\) and sufficiently large \(n\). Parseval followed by the \(L^2\)-to-\(L^1\) bound costs at most \(2n^{-11/2}\) per clock pair. Restrict the total clock to \(\le3n\), sum at most \(9n^2\) pairs and pay twice the discarded probabilities, including the total-clock tail. This proves (3). The proof uses finite character orthogonality, with counting measure normalized to mass one.

## 4. A pointwise formula even at exceptional trits

[P] We now prove that \(v(y)=\lim_n f_n(y)\) exists in \([0,\infty]\) at **every** point, with the explicit lower bound \(\eta\) on units. More precisely it has a positive series representation giving increasing certified lower approximations. This step cannot be inferred from almost-everywhere convergence.

[P] Work first at offset 1. Call a block of length \(l\) good if its clock belongs to \([9l/5,3l]\). Its end multiplier is then \(\le2^{-l/5}\). Use a first block of length \(s_0=100b\), additionally requiring \(B_{s_0}\le2^{32}\). This extra restriction costs less than \(1/1000\) in probability, because
\[
 \mathbb E\sqrt{B_j}\le\frac1{\sqrt3}\sum_{i\ge1}
       \left(\frac{\sqrt3}{2\sqrt2-1}\right)^i<12 .
\]
Thereafter take \(b_i=b2^{\lfloor i/100\rfloor}\), \(s_{i+1}=s_i+b_i\). Thus \(100b_i\le s_i\le200b_i\). After the first block the offset at each completed block is \(\le2^{33}\). Indeed a partial new offset is \(\le2^{b_i}\) before multiplication by \(2^{-s_i/5}\), and the sum of the resulting bounds is less than one.

[P] At a starting point \(M\) sum over integral words through \(s_i\) satisfying all these tests, and set
\[
 U_i(M)=\sum W_{s_i} f_{b_i}(x_{s_i}).
\]
Choose a maximizing cell for \(U_0\) modulo \(3^Q\), breaking ties by the least representative. Its value exceeds \(0.99\) by averaging over \(M\). Each word has one admissible initial cell modulo \(3^{s_0}\) and the conditional endpoint is Haar, so the mean is precisely the retained probability. From any unit \(y\) choose the first letter \(e\) placing \(M=(2^ey-1)/3\) in this maximizing cell. The parity is fixed and \(e\le2\cdot3^Q\). Indeed \(v_3(4^j-1)=1+v_3(j)\) by cubing and then taking powers prime to 3. Thus the indicated powers sweep the units modulo \(3^{Q+1}\).

[P] For every \(M\), the distribution of endpoints of the retained prefixes of length \(s_i\), weighted by \(W_{s_i}\), has density at most \(2^{45}b_i\) modulo \(3^h\) for \(h\le3b_i\). To see this even for a noninteger \(M\), group by clock \(s\). Within each group the numerators \(2^s B_{s_i}\) are distinct, bounded by \(2^{s+33}\), and for one prescribed endpoint they occupy one residue modulo \(3^{s_i+h}\). After multiplying by \(3^h W_{s_i}\) the cost is at most \(2^{33}+1\) since \(3^h W_{s_i}\le1\). There are at most \(3s_i+1\) clocks.

[P] Appending the next good block and then \(f_{b_{i+1}}\) uses at most \(3b_i\) digits. Without restriction the function on the old endpoints would be \(f_{b_i+b_{i+1}}\). Restriction costs at most \(2e^{-b_i/200}\) in Haar \(L^1\), by averaging the removed words. By (3), the difference from \(f_{b_i}\) has norm at most \(2b_i^{-2}\), including that cost. Consequently
\[
 |U_{i+1}-U_i|\le2^{46}/b_i,\qquad
 |U_\infty-U_i|\le 2^{54}/b_i .                                      \tag{4}
\]
The same first bound compares \(U_i\) with the mass at any total length \(m\) satisfying \(s_i+b_i\le m<s_{i+1}+b_{i+1}\), if one tests just through \(s_i\) and leaves all remaining gaps free. Use \(f_{m-s_i}\) in the comparison. In particular \(U_\infty>0.98\) in the chosen cell.

[P] Here is the precise restart rule for a horizon \(n\). At a unit start test the first letter if \(n\ge1\). Every alternative to the chosen letter fails immediately. After the chosen letter, test each completed block **only when** the remaining horizon after that block is at least \(b_i\) at endpoint \(s_i\). On the first failed test, stop the trial at that endpoint and apply the same rule anew to the remaining letters. An endpoint on a nonunit has no positive-length continuation. Let \(G_n(y)\) be the full weight of words with no detected failure in one trial, including the untested end. At nonunits set \(G_n=0\) for \(n>0\), and \(G_0=1\) everywhere. On units,
\[
 G_n(y)\ \longrightarrow\ G(y)=3\,2^{-e}U_\infty(M)\ge \eta .
\]
The convergence is uniform on units by (4), and all \(G_n\) are bounded by one finite constant, using \(\|f_n\|_\infty\le2^n\) for the finite initial range.

[P] Let \(\mathcal F(y)\) consist of nonempty finite concatenations of first-failure prefixes, plus the empty word. In this definition tests are made at every listed block without a horizon. Each concatenation \(w\) is allowed in the horizon expansion once \(n\ge D(w)\), the maximum over its failure endpoints of the elapsed length plus the required delay there (zero delay for a wrong first letter). Set \(D(\varnothing)=0\). Earlier tests within a trial have smaller thresholds. Thus partitioning at successive failures gives exactly
\[
 f_n(y)=\sum_{w\in\mathcal F(y),\,D(w)\le n}W_w\,G_{n-|w|}(x_w).
\]
For fixed \(n\) this is a nonnegative partition, including a possible last failure on the final letter. Nonunit endings require separate accounting. A failed block leaves a positive delay, so its nonunit endpoint contributes zero at every allowed horizon. A wrong first letter ending at a nonunit contributes only at zero residual length and the total weight of such letters per unit-ending predecessor is at most two. Drop the former concatenations and retain the latter.

[P] If the unit-ending weights have infinite sum, Fatou's inequality and \(G\ge\eta\) give divergence to infinity. Otherwise the preceding bound permits dominated convergence, and nonunit endpoints contribute zero in the limit. Therefore, for unit \(y\),
\[
 \boxed{\displaystyle v(y)=
       \sum_{\substack{w\in\mathcal F(y)\\x_w\ {\rm unit}}} W_w G(x_w).}    \tag{5}
\]
At nonunits \(v=0\). For general tripling offset evaluate this formula at \(y/d\). Each fixed history uses only finitely many digits for eligibility. The function \(G\) is continuous by (4). Truncate the sum and use \(\max(0,U_i-2^{54}/b_i)\) in each term, taking running maxima. These are explicit, locally constant lower bounds converging to (5) by positive summation. This is an exact series, with no practical claim about the cost of its first large block.

[P] By (3) the \(f_n\) converge in \(L^1\) and a.e., since the sum of the mean absolute increments is finite. Thus (5) is a mean-one version of the stationary Radon–Nikodym density. Fatou gives \(Tv\le v\). Also \(f_n=T^{n-1} f_1\le (2/\eta)v\) for \(n\ge1\). At a point with \(Tv<\infty\), dominated convergence in the defining row now gives \(Tv=v\). If \(Tv=\infty\), Fatou already gives equality. This proves the everywhere extended eigen-equation without choosing arbitrary values on the integers.

[P] Formula (5) is lower semicontinuous. Each cylinder mean at precision \(k\) equals \(f_k\), so the function coincides with the increasing limit of its essential cell infima. Indeed lower semicontinuity gives one inequality and an infimum is no larger than the mean, giving the other in the limit. It blows up at \(y_*=-d\). In every open unit ball some admissible one-letter inverse sends a point exactly to \(y_*\), since \(3y_*+d=-2d\) is a unit and powers of two sweep all unit residues. Lower semicontinuity makes the blowup essential in each such ball. There is no uniform error tending to zero in digit precision and no continuous or Hölder version. Nor is \(v\in L^2\). In the square of \(Tv\) the diagonal integrates to \(3\sum4^{-e}\int v^2=\int v^2\), and the cross term from \(e=1,7\) is strictly positive on \(2y=4d\bmod9\), where both arguments are units. Finite energy gives a contradiction.

[P] The only integrable fixed functions are scalar multiples of \(v\) a.e., since projection after \(k\) steps forgets the initial law, also for a signed input. Haar is even the unique probability left eigenmeasure of \(T\). For a fixed \(J\)-digit test \(g\), \(T^n g\to v\int g\) at points with \(v<\infty\). To verify this, first note that \(\|T^l g-f_l\int g\|_1\le 2\|g\|_\infty l^{-3}\) for large \(l\). At clock \(s\) write \(T^l g\) as the average over endpoint cells \(a\bmod3^J\) of \(g(a)h_s(y-W_l a)\), then sum over \(s\), using offset 1 by conjugacy. Projecting \(h_s\) to \(l-1\) digits removes the shift. Equation (3) gives the bound. At the untested end of a trial this replacement uses \(m-s_i+J\) digits, possibly more than \(3b_i\), but at most \(4b_i\) for large \(i\). The histogram estimate still holds since \(3^{4b_i}2^{-20b_i}<1\). The same restart expansion now proves the assertion by domination. If \(\sigma T=\sigma\), then \(\int v\,d\sigma\le1\) by Fatou and \(|T^ng|\le(2/\eta)\|g\|_\infty v\). Integrating the limit first for 1 and then for cylinder tests gives \(\sigma=m\).


## 5. What an integer layer measures

[P] We include the argument to fix the clock and avoid applying Haar convergence to integer point masses. For a tripling rule take a fixed finite odd target set. One may change the rule at \(O(X^\sigma)\) odd inputs through \(X\), with fixed \(\sigma<1\), using positive odd images and positive clock costs. The target itself may also be sparse of this order. At \(t=\log X\) let \(F_{n,s}(t)\) be \(2/X\) times the number of successful odd starts through \(X\) with first-hit clocks \(n,s\). Extend by zero below height zero and at negative indices. Write \(D_{1,e}\) for the array shift by \((1,e)\). We claim
\[
 R(t)=F(t)-\sum_{e\ge1}2^{-e}D_{1,e}F(t+\log3-e\log2),\qquad
 \|R(t)\|_1=O((1+t)^{-3})\quad(t\ge0).                               \tag{6}
\]

[P] Compare odd inputs in a fixed cell \(r\bmod3^J\) in \([X,2X)\), normalized by \(2\cdot3^J/X\). Take \(l=\lfloor\epsilon\log_2 X\rfloor\) unedited odd steps. Retain clocks \(s\le3l\). The discarded fraction is \(O(e^{-l/200}+3^J2^{3l}/X)\). Indeed a gap word gives one odd class modulo \(2^{s+1}\) by successive inversion, and the event of too few odd steps is decided by the first \(3l+1\) parity bits. For shortcuts \(x\mapsto x/2\) on evens, \((3x+d)/2\) on odds, length \(h\) parity words biject with residues modulo \(2^h\). Lifts differing by \(2^h\) have opposite next parity since their images after \(h\) steps differ by an odd power of three.

[P] In reverse notation the odd output \(y\) lies in \(W_l[X,2X)+dB_l\) and satisfies \(y\equiv dB_l+W_l r\bmod3^{l+J}\). Conversely these conditions recover the start and valuations. Drop the translation \(O_d(2^l)\) at normalized cost \(O_{d,J}(2^{4l}/X)\), counting at most \(2^{3l}\) words and changing only endpoints. All intermediate heights are positive and large for small fixed \(\epsilon\), since after at most \(3l\) shortcuts the multiplicative term is at least \(X2^{-3l}\) and the additive error is \(O_d(2^{3l})\). Early targets and edits cost \(O_{d,J}((l+1)2^{3l}(X2^{3l})^\sigma/X)\) by at most two inverse branches per shortcut. These errors decay exponentially in \(l\) for small enough \(\epsilon\).

[P] At each clock the resulting odd output has weight \(2h_s(d^{-1}(y-W_l r))/(W_l X)\) per point. Replacing \(h_s\) by \(E_{l-1}h_s\) loses \(O(l^{-3})\) in summed absolute mass by (3), covering by whole odd periods of length \(2\cdot3^{l+J}\), much shorter than \(W_l X\). The new weight is independent of \(r\). All remaining labels and clocks are functions of \(s,y\), even if the final hit is arbitrarily late. This proves the comparison in array norm. Sum dyadic intervals down to \(\sqrt X\) for the cumulative version. For one true valuation \(e\), images occupy one odd class \(d2^{-e}\bmod3\) through \((3X+d)/2^e\), giving the factor \(2^{-e}\). Use the comparison for \(e\le(\log_2 X)/4\), charging \(O_d(1/X)\) endpoints per letter. The remaining inputs cost \(O_d(X^{-1/4})\) by divisibility, as does the model tail. This proves (6). The scalar proof works for indicators invariant except at a sparse set, uniformly with a common exceptional set.

[P] Put \(f(t)=\sum F_{n,s}(t)\), \(g(u)=f(u\log2)\). Then \(g(u)=\mathbb E g(u+\lambda-G)+O(u^{-3})\), \(\lambda=\log_2 3\). The function is bounded and its change at shift \(h,\ |h|\le1\), is \(O(|h|+2^{-u})\). Iterate \(\lfloor u/4\rfloor\) times from \(u\) or \(u+j\) for fixed integer \(j\), at cost \(O(u^{-2})+o(1)\). The chance the gap sum exceeds \(0.7u\) is exponentially small by the moment at \(11/10\). The law of \(S_m\) is \(2^{-s}\binom{s-1}{m-1}\), unimodal with maximum \(O(m^{-1/2})\) by the ratio of successive masses and the central binomial bound. Its distance in total variation from a unit shift equals that maximum. Thus \(g(u+j)-g(u)\to0\). The equation and truncation of the geometric tail give the same for shift \(\lambda\). Irrationality gives a finite arbitrarily fine net of integer combinations of \(1,\lambda\) on each compact interval. The endpoint bound gives vanishing differences uniformly there.

[P] The oriented flux \(\mathbb E\int_{t+\log3-G\log2}^t f(z)\,dz\) has integrable derivative at infinity by (6), and differs from \(\log(4/3)f(t)\) by \(o(1)\) by the shift result and finite first moment. This proves convergence to a natural density \(p\) for \(f\). Stripping initial powers of two gives the same share for all starts by truncating the geometric tail. The proof is uniform for unions of components. Hence their laws converge in total variation on the countable component set. A uniform Cauchy family eventually puts all but arbitrarily little mass on the finite support of one late law. This works equally for countable labels invariant off a common sparse set. No quantitative natural-density onset is needed.

[P] Integrate (6) over the real line. The forcing vanishes for \(t<-\log(3/2)\), so \(E_{n,s}=\int R_{n,s}\) is absolutely summable. The scalar integral up to height \(T'\) is the preceding flux. Hence \(\sum E_{n,s}=2\alpha p\). Each entry of \(\int F\) equals twice the reciprocal sum for its clocks by integration from \(\log x\) upwards. Each row is finite by induction using (6). Summing a row gives \(2Z_n-2Z_{n-1}=\sum_s E_{n,s}\), with \(Z_{-1}=0\), so \(Z_n\to\alpha p\) with finite total variation. For raw time on the constant maps project onto \(n+s\). The renewal generating function is
\[
 \left(1-\sum_{e\ge1}2^{-e}z^{1+e}\right)^{-1}
 =\frac{2-z}{2-z-z^2},
\]
whose coefficients tend to \(1/3\). For shortcut time use \(s\) and limiting coefficient \(1/2\). Convolution with summable forcing preserves these factors. Initial powers of two double the reciprocal limits. This proves the clock normalizations. Integrating the fixed-cell comparison in the proof of (6) gives \(\Phi_g(n)\to\alpha p\int g\) for every fixed cylinder test \(g\), with the cell differences absolutely summable over layers. Bounded continuous tests follow by uniform approximation.

[R] This last argument alone cannot handle (5). Replacing its values by zero on all rational points leaves the same \(L^1\) class and a.e. equation, and makes every integer layer zero.

## 6. Uniform control of products on simple paths

[P] Consider any finite segment of distinct positive odds above or equal to \(X_0=2^{22}\), following the ordinary odd rule with \(|d|\le5\). The sum of \(1/x\) over its unit vertices is less than \(8.7\). For an octave \(2^m\le x<2^{m+1}\), put \(l=m-4\), \(L(j)=\lceil1.66j\rceil+6\), \(j_l=\max\{j:L(j)\le l\}\). If the next \(j_l\) odd steps are unavailable, charge at most \(j_l2^{-m}\) for that octave since only the last \(j_l\) positions can fail this way. Otherwise at any success \(S_j\ge L(j)\), \(1\le j\le j_l\), charge
\[
 1/x\le c_j/V^j x,\qquad c_j=(1+5/(16\cdot2^j))3^j2^{-L(j)}.
\]
The additive term at \(j\) odd steps is at most \(5(3/2)^j\) in absolute value by the geometric sum, and \(x\ge16\cdot 2^{L(j)}\). For fixed \(j\) each recipient occurs at most once and is a unit. Charge only one success per source.

[P] Failure at every test requires at least \(j\) further ones in shortcut positions 2 through \(L(j)\) for every test. This is equivalent to \(S_j<L(j)\) at an odd start. Let \(P_l\) be the fair-bit fraction satisfying all these conditions. Starting at count 0, apply Pascal addition for each new bit and delete counts below \(j\) at test \(L(j)\). There are \(2^{l-1}P_l\) failing odd classes. Each class has 16 lifts in the octave, of which at most 11 are units. The total reciprocal cost is bounded by
\[
 a_m=\tfrac12 P_{m-4}\sum_{i=0}^{10}(16+i)^{-1}+j_l2^{-m}.
\]
For \(m\ge1024\) the last test implies at least \(0.59(l-1)\) ones in \(l-1\) bits. Weight binomial terms by \((59/41)^{h-0.59(l-1)}\) on this upper tail to get \(P_l\le(63/64)^{l-1}\). The cost beyond octave 1023 is at most \(64(63/64)^{1019}+1025/2^{1023}\). Beyond the last test at \(l=1019\), \(c_j\le(2/64)(24/25)^j\) by \(3^{100}<2^{159}\) and \(2^7>(25/24)^{100}\).

[C] The integer recurrence and rational summation in **path.py** give floors in millionths \(6750186,223024,8687770\) for the bounded sum \(A_*\) of costs, the bounded sum \(C_*\) of charges, and \(A_* /(1-C_*)\). In particular the path sum \(S\le A_*+C_*S\) is \(<8.7\). For minimum height at least \(2^M,\ M\ge1024\), the bound
\[
 B(M)=\frac{64(63/64)^{M-5}+(M+1)2^{1-M}}{1-0.224}                 \tag{7}
\]
suffices. Without the unit restriction use all 16 lifts in the cost, still giving a vanishing bound.

[P] A distinct infinite path has \(O(X^\sigma)\) vertices through \(X\) for some \(\sigma<1\). In octave \(2^m\) run shortcut stages from each visited \(x\) until reaching \(\le2^{m/2}\) or failing. At stage start \(z\) of rank \(h=\lfloor\log_2 z\rfloor\), stop at the first slope \(3^j/2^i\le1/2\) by time \(h\), failing if none. Success reaches \(\le3z/4\) for large \(h\), since every suffix slope at that first record is at most one and the additive error is \(\le5h/2\). At failure the parity word has more than \(5(h-1)/8\) ones. The preceding binomial test bounds such starts by \(O(2^h(63/64)^h)\) per rank. Each terminal point accounts for at most \(O(m^2)\) positions on the path, since the elapsed time is \(O(m^2)\) and repeated shortcut states imply repeated subsequent odds. Summing over ranks proves the count.

[P] Write \(p_x=3x/(3x+d)\), \(\ell_x=1-p_x\), \(H(x)=v_d(x)/x\) for positive \(x\). On any simple path the products of \(p_x\) are bounded above and below by constants independent of the path. Below \(X_0\) use distinctness and the finite harmonic sum. There are at most \(X_0+1\) high segments. On segments going uniformly to infinity (7) makes the products tend uniformly to one. All factors except possibly an initial nonunit are unit-indexed.

[C] For the ten listed cycles **low.c** verifies every odd start below \(X_0\) to first entry and charges the entire remaining transient suffix after the first low visit, including later high returns. Its unit reciprocal sum is \(<0.700\) for the positive offsets and \(<0.235\) for the negative one. The maximum odd depths by component in the order of §9 are \(222,195,205,231,180,195,275,207,153,131\). These maxima concern low starts only.

[P] Consequently for the unit factors on such paths, the product lies in \([1/24,1]\) for \(+1\), \([1/7000000,1]\) for \(+5\), and \([1,21]\) for \(-1\). Use \(\log(1+u)\le u\), and for the negative sign use \(1/(3x-1)\le(11/32)/x\) at \(x\ge11\). Every negative transient unit below 11 is excluded by the listed cycles or divisibility by three. At high vertices use \(1/(3x-1)\le X_0/(3X_0-1)/x\). The exponential comparisons are checked by a rational Taylor upper sum. An initial nonunit factor tends uniformly to one as its layer tends to infinity, since every integer belongs to at most one first-entry layer.


## 7. Passing the exact potential through the frontier

[P] Call an odd vertex transient when it is not periodic, including any point of a nonrepeating trajectory. For a transient \(y\) the full inverse rows descending from \(y\) are genuine and never repeat. The only possible extraneous branch in the three cases lies at the periodic point 1. Thus
\[
 \frac{f_m(y)}{y}
 =\sum_{V^m x=y}\frac1x\prod_{j=0}^{m-1}p_{V^jx}.                     \tag{8}
\]
This follows by multiplying \(3/2^e=p_x Vx/x\). The right side is bounded uniformly in \(m\) by §§5–6 for a first hit of \(y\). Hence \(H(y)\) is finite, at least \(\eta/y\) on units and zero on nonunits. In fact if \(h(y)=\alpha\) times the density of starts hitting \(y\), (8) bounds \(H(y)\) above and below by the corresponding product bounds times \(h(y)\). This gives \(h(y)>0\) at every transient unit.

[P] For \(n\ge1\) sum (8) over \(y\in L_n\). The result is
\[
 \sum_{x\in L_{n+m}}\frac1x\prod_{j=0}^{m-1}p_{V^jx}.                \tag{9}
\]
Fatou and the uniform bound first give \(\sum_{L_n}H<\infty\). The domination \(f_m\le(2/\eta)v_d\) from §4 then identifies the limit of (9) as \(\Phi(n)\). This order of the two arguments avoids any assumption of uniform integrability on integer points. For fixed \(n\) the products range over depths \(n+1,\ldots,n+m\). As \(n\to\infty\) their minimum vertex tends uniformly to infinity. Equations (7) and (9) now prove the asserted limit \(\alpha p_\Gamma\). The same argument works for the tree of a single transient root starting at \(n=0\).

[P] Each unit has infinitely many positive unit parents by the sweep modulo 9. Removing one cycle edge and any negative parent leaves such parents. Hence every \(L_n,\ n\ge1\), contains units. Substitution of \(Tv_d=v_d\) in (1) proves strictness at **every** \(n\ge1\) and the exact remainder
\[
 \alpha p_\Gamma-\Phi(N)
 =\sum_{n\ge N}E_v(n)
 =\sum_{j>N}\sum_{x\in L_j}\ell_xH(x).                               \tag{10}
\]
The series is absolutely convergent by its constant sign. In particular \(p_\Gamma>0\) for both signs by (9) and the product bounds. For \(+1\), a counterexample would have a unit successor in a disjoint component. Its hit density is positive by the transient result or by the cycle result. Thus \(p_1^{(+)}=1\) is equivalent to universal convergence. The density result does not decide this equality.

[P] More explicitly, for a known lower height \(2^M\) on all layers past \(N\), \(M\ge1024\), put \(u=|d|B(M)/(3-\max(0,-d)2^{-M})\). For \(d>0\) the absolute remainder is at most \((1-e^{-u})\alpha p_\Gamma\), and for \(d<0\) it is at most \((e^u-1)\alpha p_\Gamma\), by (9). The possible initial nonunit disappears in the limit in \(m\). A finite lower bound is any partial sum of absolute losses computed with certified lower potentials. For the depths actually evaluated, use the unconditional factors from §6. In particular
\[
 \alpha p_1^{(+)}/24\le\Phi_+(N)<\alpha p_1^{(+)},\qquad
 \alpha p_\Gamma^{(-)}<\Phi_-(N)\le21\alpha p_\Gamma^{(-)} .
\]
[R] Formula (7) requires a height statement about **all later layers**. Large depth alone does not certify a specified minimum. An undecided small start may make a very late first visit. Even the verified maximum depth 222 for low positive starts does not put the layers after 25 above that floor.

### Cycle boundary and global balance

[P] At negative-offset cycle points the repeated cyclic word alone gives growth by \(\prod_{\Gamma}p_x>1\) each lap. Other residues of the depth modulo the period are covered by adding the corresponding initial partial lap. Thus \(v_d=+\infty\) there. A finite nonnegative eigenfunction on that cycle must vanish there, by the same repeated inequality, hence also on its inverse tree. The descending functional in (10) uses the transient restriction of the extended density. There is no subtraction of infinite cycle terms.

[P] For a positive-offset cycle without an extraneous parent the product around it is \(<1\). Its values are finite. Indeed in the recurrence for \(f_{m+1}(y)/y\), the external input is uniformly bounded by the finite mass of \(L_1\) and the domination from §4 for \(m\ge1\). Iterate around the cycle and sum the geometric series. At \(d=5,\ y=1\), the extra input is \(3f_m(-1)/2\). To bound this, on absolute odd integers use the map \(\operatorname{oddpart}|3x-5|\) with 1 fixed. The inverse tree rooted at \(-1\) in the original ring corresponds to first hits of 1 for this rule, with the loop removed. The proof of §5 applies with base \(-5\) and the single exceptional source 1. The product estimate on the remaining points uses \(3x/(3x-5)\). In particular \(v_5(-1)\) is finite.

[P] For an explicit coarse bound on that term, apply the charging proof to all high sources, allowing low recipients. The total unit sum \(S\) before reaching 1 satisfies
\[
 (1-0.224)S\le6.751+1/5+1/7+\tfrac13\log X_0
\]
by summing the two progressions \(5,7\bmod6\) from 5 and 7 upwards using the integral test. Thus \(S<15.7\). On units \(x\ge5\), \(-\log(1-5/(3x))\le5/(3x)+25/(12x^2)\) by the power series. The total logarithm is \(<27\) using \(\sum_{j\ge5}j^{-2}\le1/4\). An initial nonunit costs \(1+o(1)\) in the depth limit. Hence \(v_5(-1)\le\alpha e^{27}\), and \((5/8)v_5(1)\le\alpha+(3/2)v_5(-1)\) by (1) and (10). This implies the coarse upper entry \(v_5(1)<2^{40}\).

[P] In general summing the cycle equations yields
\[
 \alpha p_\Gamma=
 \sum_{x\in\operatorname{Basin}_{\rm odd}(\Gamma)}\ell_xH(x)
 -\mathbf1_{d=5,\ 1\in\Gamma}\tfrac32 v_5(-1)\qquad(d>0).           \tag{11}
\]
Indeed \(\sum_\Gamma\ell_x H(x)\) is the sum of the external linear input and any phantom input. The external linear input is \(\Phi(1)-\sum_{L_1}\ell_x H(x)\). This also explains why strict increase need not start at zero. In particular for the true root \(H(1)\le4\alpha p_1^{(+)}\), whereas the level-eight value \(0.774576\ldots\) exceeds \(4\alpha\).

[P] The density of a component \(C\) is written \(\nu(C)\), with membership of even starts defined after stripping twos. For a nonrepeating ray \(y_j\) in that component, let \(A_y\) be the odd tree hitting \(y\). These sets increase along the ray. Their densities converge to the component share. In fact the first ray vertex hit, or a miss, is a countable label invariant away from the sparse ray by §6. The uniform version of §5 gives total variation convergence. Summing (10) for a transient root, starting at zero, gives
\[
 h(y)=H(y)+\sum_{x\in A_y\setminus\{y\}}\ell_x H(x).
\]
The absolute sums are bounded uniformly along the ray by the product bound and \(h(y)\le\alpha\). The sets excluding the root increase too. Thus
\[
 \alpha\nu(C)=\sum_{x\in C,\ x\ {\rm odd}}\ell_x H(x)+\mu_C,
 \qquad \mu_C=\lim_j H(y_j)\ge0 .                                     \tag{12}
\]
The limit is positive on an escaping component of the constant maps, since every unit there has positive hit density and \(H(Vx)\ge p_xH(x)\) propagates a positive value with a product bounded away from zero. For a positive-offset cycle take \(\mu_C=0\) and apply the adjustment in (11). The actual positive-integer stationary potential for \(+5\) at 1 is obtained by subtracting \((8/5)(3/2)v_5(-1)\) from \(H(1)\). Its other positive values are unchanged because 1 is fixed.

[P] For \(+1\) this proves \(\sum_{x\ {\rm odd}}v_1(x)/(x(3x+1))+\sum_{C\ {\rm escaping}}\mu_C=\alpha\) by countable additivity from §5. For \(-1\) one must instead keep the entrance boundary. For any finite collection of cycles and \(N\ge1\),
\[
 \sum_\Gamma\Phi_\Gamma(N)=\alpha\sum_\Gamma p_\Gamma+
       \sum_\Gamma\sum_{j>N}\sum_{L_j(\Gamma)}|\ell_x|H(x).
\]
For positive offsets the last sign is minus. The listed cycles need not exhaust their maps. For \(-1\) the all-odd unrenormalized cycle loss includes infinite negative terms. A comparison of two finite global defect sums across signs would therefore be invalid.

[R] These identities allocate a fixed total to components. Extra cycles take positive shares and escape can carry a positive current. Neither possibility forces a sign contradiction. Even knowing that the total loss equals \(\alpha\) for \(+1\) would still allow several cyclic components.


## 8. Finite certificates, distinct from finite eigenvectors

[P] The positive series (5) allows one-sided rational approximations in principle. For a positive-offset cycle, enumerate finite pieces of a layer \(N\ge1\) and the witnessed losses to its right in (10). Replace \(v\) by increasing lower approximations from (5) and divide by decreasing rational upper bounds for \(\alpha\). Running maxima over all stages converge to the true share by monotone summation. One may even fix \(N=1\). A finite maximum does not tell how much is left. For the negative sign obtain lower bounds by dividing a lower estimate of \(\Phi(N)\) by the upper product factor and by the upper estimate of \(\alpha\). Use disjoint basins to obtain an upper certificate for a named basin. If the minimum in later layers is certified to grow, (7) improves the product factor. It is not necessary to decide all basin memberships for the bounds below.

[P] The actual small computation uses a cheaper lower estimate. Define \(g_1=\mathbf1_{3\nmid y}\) and, for \(j=2,\ldots,12\), \(g_j=\max(g_1,Tg_{j-1})\). Then \(v\ge\eta g_j\) by induction using (5). There is no claim that \(Tg_j\ge g_j\). Retaining only positive summands, or rounding the transfer down, preserves this lower bound. Put \(g\) equal to the rounded last table. On \(x<2^{22}\) compute rounded-down
\[
 a_i=\sum_{L_i}g(x)/x,\qquad b_i'=\sum_{L_i}|\ell_x|g(x)/x .
\]
These coefficients multiply \(\eta\) in the lower estimates for \(H\). For \(d>0\) take \(c_1=\max(a_1,b'_0+b'_1)\) by the cycle equation, using just \(a_1\) at the phantom root. Then \(c_i=\max(a_i,c_{i-1}+b_i')\) for \(i\ge2\). For \(d<0\) take \(c_{26}=a_{26}\) and \(c_i=\max(a_i,c_{i+1}+b'_{i+1})\) in descending order through 1. Equation (10) gives \(\Phi(i)\ge\eta c_i\) in each case. Using \(0.14384<\alpha<0.14385\) from \(\alpha=\sum_{j\ge0}7^{-2j-1}/(2j+1)\), the share coefficients through depth \(N\) are
\[
 \max_{1\le i\le N} c_i/0.14385\quad(d>0),\qquad
 \max_{1\le i\le N} a_i/(21\cdot0.14385)\quad(d<0).                \tag{13}
\]
Only the first \(N\) layers enter (13). Summing the negative coefficients for 5 and 17 before rounding gives the complementary upper bound at 1.

### How infinite reciprocal layers are enclosed

[P] The computation also evaluates \(F_{i,k}=\Phi_{f_k}(i)\), including \(Z_i=F_{i,0}\). Set \(D_{i,k}=\sum_{L_i}|\ell_x|f_k(x)/x\), \(i\ge1\). By (1),
\[
 F_{i,k}=F_{i-1,k+1}+\operatorname{sgn}(d)D_{i,k}
                -\mathbf1_{i=1}R_k,\quad
 R_k=\sum_\Gamma\frac{3 f_k(x)}{3x+d}
               +\mathbf1_{d=5,\,1\in\Gamma}\tfrac32 f_k(-1).         \tag{14}
\]
At precision at most 14 iterate back to the cycle. Otherwise stop at \(F_{m,14}\) with \(m=i+k-14\) when \(1\le m\le11\). Beyond this range for \(F_{i,8}\) use the direct cutoff and bound the omitted weight by \(\max f_8\) times missing reciprocal mass.

[P] For each \(D_{i,k}\) the computation includes all odd \(x<X_0\) by direct forward iteration, with no intermediate height restriction. The missing amount is at most
\[
 \frac{|d|}{2}\bigl(X_0^{-1}+3^k X_0^{-2}\bigr).
\]
Indeed \(3x+d\ge2x\), and \(f_k\) has sum \(3^k\) over every full period of integers. Cover by consecutive periods starting at \(X_0\) and use the decreasing integral test. For the initial layers through 11 use a second inverse enumeration, retaining exactly those paths never above \(B_0=2^{40}\). Write \(z_m\) for its lower reciprocal sum and \(u_m\) for the number of retained unit vertices. The reciprocal mass of paths first omitted at step \(i\) is at most \(2u_{i-1}/B_0\), since each row past the first omitted child grows by at least a factor three. For \(j\le10\) further steps the vertices exceed \(2^{33}\) by the inequality \(x\ge(2y-5)/3\). Each subsequent row multiplies reciprocal mass by at most \(2(1+2^{-30})\) using (1). Hence the full missing mass at \(m\) is at most \(\sum_{i=1}^m4\cdot 2^{m-i}u_{i-1}/B_0\). Intersect this bound with (14) for \(Z_m\). For \(F_{m,14}\), add to the partial upper sum \(\max f_{14}\) times the difference between the upper \(Z_m\) and \(z_m\). The omitted part is nonnegative. This separates the small nonlinear corrections from the much larger linear tails.

[P] The table recurrence is the doubling identity of §2. The exact small tables close the cycle with denominator factor \(2^{2\cdot3^{k-1}}-1\) at each ternary level. For the larger tables use a lower integer grid of \(2^{-48}\). Back substitution starts with zero 128 doublings ahead, then sweeps the whole unit orbit, rounding down. Each step has continuation multiplier \(1/2\). For fixed previous inputs the missed tail and rounding cost at most 3 grid units after the warmup, since \(f_k\le2^k\). The preceding table error is multiplied by at most 2 in the entire row, so \(4\cdot2^k\) grid units suffice. The envelope in (13) needs only a lower bound and uses one sweep from zero before taking the maximum. At each layer the reciprocal, weighted and defect sums use \(2^{-62}\) with at most one extra grid unit per term. Table errors are charged against the corresponding reciprocal bound, or against \(|d|\) for defects since \(\sum_{x\ge1}1/(2x^2)\le1\). Cycle linear rows pay at most twice the table error per edge. Values up to \(2^{14}\) on the first grid fit in 64 bits, including the doubled recurrence before division, and products and sums use 128 bits. Through depth 26 even \(2^{22}(3/2)^{27}+5(3/2)^{27}\) is below \(2^{42}\). At the large inverse cutoff the exponent loop stops before \(2^{44}\). The \(2^{-62}\) rounding totals fit because each path ending at a given start has a unique forward history and there are at most \(2^{40}\) such starts per enumerated layer.

## 9. Numerical results and the failed shortcut

[C] The table gives full reciprocal intervals at depth 20 in units of \(10^{-9}\), the floor of a lower coefficient of \(\Phi(25)/\eta\) in those same units, and the share lower coefficient from (13) rounded down to six decimals. A coefficient of 2 means \(2\eta\). No column is a fitted asymptote.

| \(d\) | minimum | \(10^9 Z_{20}\) enclosure | \(10^9 c_{25}\) floor | share lower coefficient |
|---:|---:|---:|---:|---:|
|1|1|103462396–103480502|348023301|2.419348|
|−1|1|51103434–51107142|63350395|0.057917|
|−1|5|49894970–49899583|56086258|0.044111|
|−1|17|44809398–44818659|65376744|0.035943|
|5|1|22560971–22582902|46903262|0.326056|
|5|5|20692474–20714327|69648703|0.484175|
|5|19|71574970–71615033|244094371|1.696867|
|5|23|15308054–15347046|35801526|0.248880|
|5|187|5102898–5206458|15885760|0.110432|
|5|347|5440627–5547145|14491857|0.100742|

[C] For \(+1\), selected rows show the direction of the lower certificate. Entries after the depth are integer floors scaled by \(10^9\). The third column bounds \(|E_v(N)|/\eta\) from below. The fourth bounds the whole remaining loss divided by \(\eta\) from below, retaining contributions through depth 26. The final column bounds \(p/\eta\) from below.

| \(N\) | \(\Phi(N)/\eta\) | next loss | remaining | share |
|---:|---:|---:|---:|---:|
|1|311546177|6384665|32229771|2165771135|
|2|317930842|5102958|25845105|2210155320|
|3|325344060|7782794|20742147|2261689681|
|4|335101406|7799234|12959352|2329519683|
|5|342900640|2116253|5160118|2383737509|
|10|347141752|148703|919006|2413220386|
|15|347616168|47493|444590|2416518375|
|20|347820181|30907|240577|2417936612|
|25|348023301|37457|37457|2419348640|

[P] A relative bound avoids the tiny factor \(\eta\). For \(n\ge1\) let \(m_{n+1}\) be the least unit in the next layer. Then
\[
 \frac{\Phi(n+1)}{\Phi(n)}
 =\frac{\sum_{L_{n+1}}p_x H(x)(1+d/(3x))}{\sum_{L_{n+1}}p_x H(x)} .
\]
It lies strictly between 1 and \(1+d/(3m_{n+1})\), in either order, because there are positive weights at infinitely many units. Multiplying the endpoints gives a bound for \(\Phi(N)/\Phi(1)\). This uses the minima of the **actual infinite layers**, certified since each scan finds a unit strictly below the exhaustive cutoff.

[C] For \(+1\), \(1<\Phi(25)/\Phi(1)<1.216156\), and \(0<E_v(25)/\Phi(25)<1/1185\). The negative ratios at 25 are respectively greater than \(0.943262,0.932898,0.959797\) and less than one. The positive-five ratios at 25 are greater than one and below \(1.145491,1.216156,2.103601,1.069979,1.036984,1.026257\). These are bounds on the **canonical** changes over the stated range. A small last increment is compatible with a much larger sum over untested layers.

[C] At depth 25 the next positive defect is between \(0.000037457\eta\) and \(0.000121291\). The minimum unit in the next layer is 395. For the whole remainder the upper bound is \(0.137856250\) from §7. Those are quite different error budgets. The three negative reciprocal sums together at depth 20 are in \([0.145807803,0.145825383]\), **above** \(\alpha\). At depth 25 their sum lies in \([0.143118033,0.143883330]\). The six positive-five sums lie in \([0.140679997,0.141012908]\) and \([0.151950794,0.168033454]\) at these same depths. Neither \(Z_n\) nor its sum is the monotone quantity.

[C] A sharper refutation uses the full eight-digit test on the infinite layers. For \(+1\), \(F_{3,8}\ge0.124821881\) and \(F_{4,8}\le0.105294003\). For \(-1\) at 1, \(F_{2,8}\le0.061262637\) and \(F_{3,8}\ge0.072089759\). Both changes go the wrong way. In (14) the extra term when comparing successive \(F_{i,8}\) is the layer integral of \(f_9-f_8\). A small Haar error would give no sign control at these vertices.

[R] The finite data give genuine but wide enclosures for the canonical \(\Phi\) and \(E\). They do **not** give high-relative-precision values of those two functions, or measure how fast the actual normalized frontier approaches 1. In particular the rapid leveling of the last column in the second table describes a lower certificate only. Computing the infinite series (5) to ordinary precision at these points remains a separate problem.


## 10. Controls and where the formula changes

[P] **Constant offsets.** The conjugacy of \(T\) does not conjugate the positive integer half-lines for opposite signs. The sign in (1) survives, with the exceptional boundary already specified. Under \(+5\) the multiples of 5 form a completely invariant stratum, and \(V_5(5x)=5V_1(x)\). The 5-basin is exactly five times the true basin, with density \(p_1^{(+)}/5\). Every \(Z_n,\Phi(n),E_v(n)\) there is one fifth of the true counterpart by dilating the residue variable too. For the other five basins the sum of shares is at most \(4/5\). The three negative shares sum to at most one. Their strict positive lower bounds are consistent with other components.

[C] The cycle lengths in §9 order are \(1,1,2,7,1,1,3,3,17,17\). The negative cyclic products are \(3/2,9/8,2187/2048\). The replay checks that the dilation intervals overlap at every depth and the minimum next units scale exactly by 5. On the low census all starts resolve, including temporary excursions above the input range.

[R] **Quintupling.** The mean inverse log-growth for independent letters is \(\log(4/5)<0\). Equations (2) and the singularity proof identify the failure of the proposed spectral test. If the positive-density conclusion and summable scalar forcing of §5 both held there, the integrated forcing would be negative and the eventual nonnegative layer sum impossible. No assertion that a particular integer escapes follows.

[C] **Periodic offsets.** In the period-768 control a row \((a,y_0,r)\) sends \(r+6\cdot 2^a j\) to \(y_0+18j\). The replay uses the full rule below, with shifts \(0,192,384,576\) added to each residue in the last row.

| \(a\) | \(y_0\) | \(r\) |
|---:|---:|---|
|1|5|1,3|
|1|11|5|
|1|17|11|
|3|11|7,9,19|
|3|17|43,45|
|5|11|21,31,33,69|
|5|17|129,165,175,177|
|7|17|79,81,117,127|

[P] All images are 5 modulo 6. There the next letter is always 1 and positive offsets force growth by more than \(3/2\). Thus the odd tree of 1 has only its root, all later odd layers vanish, and the all-start tree consists of powers of two. The letter counts \(256,80,32,16\) on the 384 odd residues give mean two but an empty first unit row at 1. This invalidates the constant-offset operator already modulo 3.

[C] **Sparse controls.** The controls are the four prescribed steered rays from *Natural density, first landings and the mass of an escaping ray*, §6.1. The two finite controller checkers are adapted from the preceding inverse-tree study. Counts below are for the first 4096 steps, with a letter change measured against the true valuation at the actual input.

| test | seed | total halvings | changed offsets | changed letters |
|---|---:|---:|---:|---:|
|28b|\(12\cdot2^{80}+1\)|6330|2752|1410|
|28c P2|\(2^{161}-1\)|6381|2382|0|
|28c P3|\(2^{161}-1\)|6381|2252|0|
|28d|\(2^{2048}+3\)|5982|1653|0|

[C] For 28b the clock is rounded down from \(\log_2(3^j/(1+j/128)^{32})\) and the output rounded strictly up into 5 or 7 modulo 12 according to the letter. For 28c the action adds \(6v,\ 0\le v<2^{3-a}\) to the true successor at letter \(a\). The two contraction covers have 26020 and 69 witnesses. Expansion uses 112 or 121. For 28d only letter 1 may add 18. The 18-bit, 20-step minimax check retains 65096 return states. It checks every lift of each retained action under both scores \(100a-159,\ 158-100a\). Thus even preservation of the valuation and, in the last control, preservation of two-step integrality by the offset change 36, does not preserve the exact incoming sum.

[P] The following claims about infinite rays use exactly their defining properties. The rule follows a distinct ray \(R=(r_i)\) of odd units, \(r_i\asymp(1+i/J)^{32}\), and is unchanged off it. All \(r_i>2^{80}\). For clarity, the growth specifications on the steered multipliers \(W_i\) are \(2^{-l}(1+i/J)^{32}\le W_i\le2^u(1+i/J)^{32}\) with \((J,l,u)=(128,0,1),(512,1,21),(512,1,21),(2^{30},110,1560)\). These imply the height and count bounds by \(r_i/W_i=r_0+\sum_{h<i}d_h/(3W_h)\). The infinite-ray specification is an input to the control comparison. A finite simulation alone would not prove distinctness for all time.

[P] For \(n\ge1\), let \(L_n^V\) be the edited layers at 1 and evaluate the **true** \(H\) on them. These layers consist of precisely the true paths avoiding the ray. There are no new ray arrows entering this basin. Thus
\[
 \Phi^V(n+1)-\Phi^V(n)=
 \sum_{x\in L_{n+1}^V}\ell_xH(x)
     -\sum_{\substack{x\in R\\U_1x\in L_n^V}}p_x H(x),                \tag{15}
\]
where \(U_1\) is the unedited odd map and the coefficients on the right are unedited. For general sparse changes, add the linear input on gained arrows and subtract it on lost ones, then use the actual defect on retained and gained arrows. Positivity of the actual offset alone cannot determine the sign of (15). A change on a countable set is invisible to the Haar operator.

[P] The limit of this restricted frontier is nevertheless \(\alpha p_1^V\). Partition removed paths by the **last** ray vertex \(z\) before the true hit of 1. Its true successor then belongs to the edited basin. These transient subtrees are disjoint. At depth \(n\) the removed contribution from \(z\) is the true frontier of its subtree at depth \(n-\tau(z)\) if nonnegative, and zero otherwise. It tends to \(h(z)\) and is bounded by \(h(z)\) by (10) for a transient root. The disjoint hit densities sum to the density removed, using §5 for the countable label of this last ray point or no such hit, invariant off the sparse ray. Dominated convergence proves the claim. At least one edited component escapes with positive share. Indeed every start truly hitting \(r_0\) enters the ray in the edited rule, possibly earlier, and the unedited hit density is positive by §7. Thus \(p_1^V<1\).

[P] Here are details that also give \(p_1^V>0\) without needing to estimate the unknown individual \(H(r_i)\). From 1 take the two inverse exponents among \(8,10,12,14,16,18\) giving \(2^ey=4\bmod9\) at each \(y=1\bmod3\). These increasing parents are 1 modulo 12 and retain true letter at least 8. They avoid 28b by its output classes and the seed's letter 2, and the other controls by the caps 2, 3, 7. At \(B=2^{18j}\) there are \(2^j\) different units \(y\le B\) at depth \(j\) reaching 1 without the ray.

[P] Repeat the one-trial construction of §4 with **1000** copies per scale and \(s_0=1000b\), increasing the initial precision to \(1001b\). In the histogram bound one may replace \(2^{45}\) by \(2^{50}\), since \(s_i\le2000b_i\). All comparisons still give mass at least \(1/2\) in a maximizing initial cell for every sufficiently large horizon. Choose the initial jump from each \(y\) into that cell starting at \(e\ge\lceil\log_2(B/y)\rceil+C\), with \(C\) a sufficiently large fixed integer. Thus \(M\asymp B\), with arbitrarily large fixed lower ratio \(M/B\). Inside the first block every prefix offset is at most \(2^{32}\) by positivity, and the multiplier at most three times this. Later blocks have starting multiplier at most \(2^{-s_i/5}\), even with an untested end of length at most \(3b_i\) the internal growth is at most \(2^{3b_i}\). Consequently all post-jump vertices exceed \(B\) and the total reciprocal weight at each sufficiently large fixed depth is \(\gg1/B\) per seed, using \(x=(M-B_w)/W_w\). The first landing identifies the seed.

[P] To bound deleted words, a mark \(z>B\) fixes the prefix and the seed by the unedited deterministic first landing. Its prefix weight measured from \(M\) is at most \(M/z\). In a later block of size \(a=b_i\) we have \(z\gg B2^{197a}\). The remaining weight from the mark is \(O(2^{140a})\). Finish its block freely at cost at most \(2^{3a}\). From the next boundary take the next 60 full tested blocks if available. Each has size at most \(2a\) because doublings are 1000 copies apart. If fewer are left, including the free end costs at most \(2^{126a}\). Otherwise compare subsequent complete boundaries as in (4), starting with the boundary after those 60 blocks. The accumulated tested length \(t\) from the new start is at least 30 times the next size \(a'\) at that boundary and thereafter. Indeed the first 1000 following blocks have sizes between \(a\) and \(2a\), and after this the preceding 1000 have size at least \(a'/2\). The translation from the new start stays below \(2^{4a}\). Bound the first 1000 offsets by \(1000\cdot2^{2a}\), then use \(2^{a'-t/5}\) per later block. The endpoint histogram at precision \(3a'\) is bounded by \((3t+1)(2^{4a}+3^{3a'}2^{-t/5})\). At the first comparison boundary the trivial bound on mass with terminal \(f_{a'}\) is \(2^{122a}\). Thereafter \(t\le2000a'\) and the comparison cost in (4) is \(O(2^{4a}/a')\) per scale including all 1000 copies. Summation proves the claimed loose bound. Marks at the seed or in the first block cost \(O(1/z)\) with fixed constants by the same suffix bound from the first later block.

[P] Thus the reciprocal cost per mark is \(O(B^{-1}(B/z)^{1/10})\) uniformly in the horizon. Summation over \(O(X^{1/32})\) ray marks through height \(X\) gives \(O(B^{-1+1/32})\). This is smaller than \(2^j/B\) for large \(j\). Fix such a \(j\) and let the horizon tend to infinity. The surviving paths have a common further delay \(j\) to 1. The reciprocal limit from §5 proves positivity. This argument concerns the given high rays and does not assert that arbitrary sparse edits preserve a specified basin.

[C] All low positive starts in the replay stay below \(2^{39}\) before hitting 1, so their entire paths avoid all four controls. In particular the direct \(x<2^{22}\) columns for the true rule are valid for the base tests on all four edited trees. This finite equality alone would not have established either positive limiting share.

[R] **Carry-free control.** In \(\mathbb F_2[t]\) the odd shortcut with multiplier \(t+1\) is represented by the integer bit operation \((x\mathbin{\mathrm{xor}}2x\mathbin{\mathrm{xor}}d)/2\), and the even step by halving. At \(x=1,d=13\) it sends 1 to 7 instead of 8. Equation (1) with the real numerator \(3x+d\) is already inapplicable. The replay checks the cycles \((1,7,2)\), \((1,14,7,11)\) and \((13,26),(7,21,14),(1,16,8,4,2)\) at offsets 13, 31 and 35 respectively.


## 11. Reproduction and the remaining problem

[C] Run **bash replay.sh** in the verification directory. It rebuilds the three C programs with GCC in C11 mode, optimization level 2, all requested warnings as errors, and the math library. The shell caps virtual memory at 240000 KiB and each compilation, binary and Python process at 12 seconds. A 15-second total fails the replay. The checks use integers and rational or outward interval arithmetic. The two controller sources reuse the prior finite games. All input tables required at runtime are included or regenerated.

[C] **layers.tsv** supplies the 260 rows for \(n=0,\ldots,25\). Columns other than the map, root, depth and minimum unit are in billionths. A suffix **lo_eta** means a lower endpoint multiplied by \(\eta\) after rescaling. Ordinary upper endpoints have no such factor. For example, the canonical interval at depth 25 for the true rule is \([0.348023301\eta,0.143850000]\). The two **Z** columns cover all odd starts at that depth. **F8_cut_lo** is the lower partial sum from inputs below \(2^{22}\). **F8_lo**, **F8_hi** enclose the full eight-digit test. **absD8** encloses \(D_{n+1,8}\). **Phi** and **absE** enclose the canonical frontier and unsigned retained-edge defect. At zero the defect excludes the boundary subtraction. **rest** refers to the absolute remainder (10), used from depth 1. **p_lo_eta** is (13), with zero for the empty certificate. The final two ratio columns bound \(\Phi(n+1)/\Phi(n)\) and \(\Phi(n)/\Phi(1)\) from above for positive signs and from below for the negative sign, also in billionths. The infinite entries are intentional. **totals.tsv** gives sums over the listed cycles, with no exhaustion assumption. **expected.txt** includes exact grid diagnostics and all opposite increments certified by disjoint successive eight-digit intervals. The raw checks use the exact sums of \(\lfloor2^{60}/x\rfloor\), with one grid unit of possible error per vertex.

[R] The computation resolves the finite tests and gives unconditional intervals. It does not truncate the stationary series at eight or fourteen digits and call the result a density certificate. The guaranteed unit lower bound comes from a sweep of an enormous residue period. This is where nearly all numerical power is lost. The data supply neither a small upper error on the canonical integer values nor a decision procedure for all late arrivals.

[H] The useful remaining estimate is a practical lower bound on the stationary input to the actual positive root, or to a finite set of its transient ancestors, together with a small bound on the contribution of unresolved high paths. For instance \(H(1)>2\alpha\) would force \(p_1^{(+)}>1/2\) by (11). Determining whether \(p_1^{(+)}>p_1^{(-)}\), whether the known control cycles exhaust their maps, and whether the positive root receives the whole available current remains open in this analysis.
