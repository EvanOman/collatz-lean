# Stage-2 Referee Report

**Manuscript A.** *First passage in Collatz inverse trees: exponential growth on two clocks and two spectra of word multiplicity.*
**Manuscript B.** *The denominator spectrum of positive rational Collatz cycles.*

## 0. Verdicts

| Claim | Content | Verdict |
|---|---|---|
| **A1** | Theorem 1: shortcut base $1+1/q$, raw base $(1+\sqrt{1+4/q})/2$ for $N_m$ and $R_m$ at accessible roots; fixed-weight slices $kh(p)+o(k)$; composite-$q$ accessibility test | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |
| **A2** | Theorems 2–3: $[0,1]$ phase diagrams (2) and (3), joins $1/q$, $a_*$, $b_*$, concentration points | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |
| **B1** | Prime family $c(4^p-3^p;p,2p)\sim(4^p-3^p)/(2\sqrt\pi p^{3/2})$; uniform denominator law; aggregate law $B^{H_2(\min(c,1/2))+o(1)}$ on $B^{o(1)}$ denominators; super-polylog means for $c\ge1/2$ | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |
| **B2** | Fixed-dictionary theorem (11), including $\gcd(K,S)=1\Rightarrow b=D^{1-o(1)}$; exact census claims | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |

**What "certified" means here.** I found no broken step, no counterexample and no numerical discrepancy. Every finite claim I tested reproduced exactly. Every algebraic identity, join and reduction I checked is correct. I verified the composite-multiplier criterion independently and found it correct in a case where the naive version fails (q = 21, §1.3).

The residual risk is concentrated in one place: the entropy core of Manuscript A, namely the Rényi-rate identity (9) and the Haar-uniqueness criterion in §§3.2, 4.1 and 5.1–5.2. Theorem 1, the upper bounds in Theorem 2 and Theorem 3 all depend on it. I audited every displayed inequality there and the logical order of quantifiers. Several measure-theoretic steps, however, are written at sketch density (§1.5). I classify their expansion as a *minor* revision only because I identified no mathematical change that is needed. A referee should not read the certification of A1 and A2 as stronger than that. Manuscript A itself says the uniform lower bound and the composite extension "merit external mathematical review". That caveat is appropriate and should remain until the expanded proofs exist.

Manuscript B's Theorem 3 is certified modulo one external input, which I did not re-derive: the outside-place gcd theorem of Corvaja–Zannier and Levin, in the form of Levin–Wang, Theorem 1.13(a).

---

## 1. Manuscript A — Claim A1 (Theorem 1)

### 1.1 Reductions (§2): verified line by line

* **Score identity.** In backward order the $i$-th odd move sits at forward position $k-S_i=i_{j+1-i}$, so $2^{-k}Q(w)=\sum_i q^{i-1}2^{-S_i}=A(g)$. The forward composition gives $x=(2^km-dQ)/q^j$. Integrality is therefore equivalent to $Q\equiv2^km/d \pmod{q^j}$, which is $A(g)\equiv m/d$. Correct. The odd child $(2y-d)/q$ is automatically odd because $2y-d$ is odd. For $d=1$, positivity is equivalent to $Q<2^km$. The final-run formula $((q/2)^j-1)/(q-2)$ is correct.
* **Renewal.** $R(k)=N(k)+R(k-l)$ is correct. I checked it numerically at $q=3$, $d=1$, $m=1$ for $k\le24$ (shortcut, period 2) and $k\le32$ (raw, period 3).
* **Raw pairing (§2.1)** is a bijection onto shortcut words of length $k-j$, apart from one optional unpaired initial move. The argument that this move cannot make an inaccessible root accessible is correct. A child $c=(m-d)/q$ that was accessible would make $m/(2d)=2^{-1}(1+qc/d)$ accessible by prepending gap 1. Accessibility is invariant under multiplication by $2^{\pm1}$, because the gap-1 shift and the periodicity of 2 modulo $q^L$ realise both directions.

### 1.2 Upper bound and rate optimisation: verified, given (9)

* A fixed-root slice is at most $f_{k,j}(2^km/d)\le\max_a f_{k,j}(a)$, and the gap-embedding inequality reduces this to (9). Taking the maximum of $F$ gives $\log(1+1/q)$ at $p=1/(q+1)<1/q$. On the raw clock the maximum of $F(p)/(1+p)$ is $\log\gamma$, attained at shortcut fraction $1/(q\gamma+1)$. I checked numerically that this equals $(1-\sqrt{q/(q+4)})/2$ for $q=3,5,7,9,15,21,35$. The linear branch of $F$ never wins, which also confirms the algebra in §6.1.
* The saddle identity in §6.2, $q^{-j}\theta^{-j}(1-\theta)^{-(k'-j)}=\gamma^k$ for **every** $j$, follows from $q\gamma^2=q\gamma+1$. Verified.
* The raw variance $1/(q r^3)$ with $r=\sqrt{1+4/q}$ was rederived: $\varphi=(\gamma-1)/(2\gamma-1)$ and $d\varphi/d\gamma=r^{-2}$. The shortcut variance $q/(q+1)^2$, which is $3/16$ at $q=3$, is correct.

### 1.3 Composite-$q$ accessibility (§2.2): verified correct, including a case where the naive test fails

**The recipe.** Take $u=\operatorname{lcm}(\ell-1)$, $c_\ell=v_\ell(2^u-1)$ and $L=\max\lceil c_\ell/e_\ell\rceil$. Then $2^u\in1+\ell^{c_\ell}\mathbb Z_\ell\setminus1+\ell^{c_\ell+1}\mathbb Z_\ell$ topologically generates $1+\ell^{c_\ell}\mathbb Z_\ell$ for each $\ell$ (for odd $\ell$, raising to the $\ell$-th power raises the valuation of $x-1$ by exactly one). The factors are pro-$\ell$ for distinct primes, so the closure of $\langle2^u\rangle$ is their product. Hence $1+q^L\mathbb Z_q\subset\mathcal G$.

**Sufficiency.** Take a realising $L$-prefix with an arbitrary infinite tail, so $A_\infty$ is a unit with $A_\infty\equiv m/d \pmod{q^L}$. Then $(m/d)/A_\infty\in1+q^L\mathbb Z_q\subset\mathcal G$. Changing the first gap multiplies $A_\infty$ by $2^{-\Delta}$, and $\Delta$ can be taken positive and arbitrarily large within the needed residue class. This gives realisations at every precision. Correct.

**Necessity.** At least $L$ marks would realise $m/d$ modulo $q^L$. Hence an inaccessible root has fewer than $L$ marks, plus at most one more from the raw boundary. Counts are therefore polynomial, and pure doubling supplies a first hit at every depth, so the limit is 1. Correct.

**Independent tests.** The tests enumerate the accessible set modulo $q^L$. They check finitely that $1+q^L t\in\langle2\rangle \bmod q^{L+2}$ for every $t$ and that $L$ is minimal. They then compare against actual inverse trees for every unit root $m<q^L$ with $d=1$: accessible roots must reach $L+2$ marks, and inaccessible roots must stay below $L$ marks to depth 400.

| $q$ | $L$ | $c_\ell$ | accessible / unit roots | tree test | naive "$m\bmod q\in\langle2\rangle$" test |
|---:|---:|---|---:|---|---|
| 7 | 1 | $c_7=1$ | 3/6 | agrees | agrees |
| 9 | 1 | $c_3=1$ | 6/6 | agrees | agrees |
| 15 | 1 | $c_3=c_5=1$ | 4/8 | agrees | agrees |
| **21** | **2** | $c_3=2$, $c_7=1$ | 84/252 | agrees | **wrong on 42 roots** |
| 35 | 1 | $c_5=c_7=1$ | 12/24 | agrees | agrees |

**The q = 21 case.** Here $3\mid7-1$, so the pro-3 part of $\mathbb Z_3^\times$ is diagonally linked to the order-3 torsion of $2 \bmod 7$. The image of $\mathcal G$ in the kernel $1+21\mathbb Z/441$ is the index-3 subgroup with $t\equiv0 \pmod 3$. Every second-gap factor $1+21\cdot2^{-g}$ has $t\not\equiv0 \pmod 3$. Consequently the root $m=1$ passes the mod-21 test but is **inaccessible**.

A direct hand proof confirms this. The odd children of $2^{5+6s}$ are $(64^{s+1}-1)/21=3(1+64+\dots+64^s)$. All of them are divisible by 3 and are therefore dead ends. The tree of $21x+1$ at root 1 thus has exactly one mark, and its growth rate is 1.

The manuscript's mod-$q^L$ test handles this correctly. The **only** illustration in the text, however, is $q=7$, where $L=1$, and that example invites the false reading that the test is mod $q$. See revision A-R3.

At the accessible composite roots, the empirical 30-step growth ratios were 1.1112 for $q=9$ (prediction 1.1111), 1.0648 for $q=15$ (1.0667), 1.0525 for $q=21$ at root 11 (1.0476) and 1.0296 for $q=35$ (1.0286). These are consistent with the predictions but carry no proof weight.

### 1.4 Lower bound (§5): architecture verified

* **§5.3 construction.** I checked the following steps.
  * Headers, and the cancellation of middle headers.
  * The normal type, with $\log J=MH(u)/u+o(M)>M\log q$.
  * The covering type. The required multiplier is $\equiv1 \pmod{q^L}$ because $M-1\ge L$, so it lies in $\mathcal G$. The image of $\mathcal G$ modulo $q^{L+M}$ is $\langle2\rangle$, which gives two solutions per two periods.
  * The bound $2^n\xi^{\delta n}<Q^{-2n}$.
  * Decoding at linear precision in each prime component through the odd-numerator recursion $b_n=q^{n-1}+2^{g_n}b_{n-1}$.
  * Positivity: the block slope $2^{T}/q^{M}>1$ because $2^{1/u}>q$. All vertices stay strictly above $m$ after a fixed entrance, so subtracting subexponential errors is never needed.
  * Exact weight through a partial covering block, and padding by trailing doublings.
  * The bookkeeping $p\bigl((1-\delta)\log J/M-\log q\bigr)\to h(p)$.

  These handle both signs of $d$. When $(2y-d)/q\le0$ at small $y$ (for example $q=3$, $d=5$, $y=1$), the problem is avoided by starting above a fixed threshold. All of these steps are correct.
* **§5.2.** For production, starting at $X_0=0$ gives $D_*\equiv Y_* \pmod{Q^n}$. The output $Y_*$ is exactly uniform. Convexity gives a per-letter divergence of at most $\beta\log(1/\min r)$, and data processing then yields $Q^{-n}\sum-\log f_n=o(n)$. This is equation (14), and it is correct. For consumption, the per-group cost is the locally constant function $n\log Q-\log f_n(x)$. Unique ergodicity, with every invariant law Haar, gives a uniform time-average bound and hence $\min_xf_N=2^{-o(N)}$. The logic is correct, conditional on §5.1.
* **§5.1 and §3.2 core.** I checked the following.
  * The identity $K(n+l)-K(n)=\mathcal H(X_n \bmod Q^l\mid\sigma_0,W,L')$ and the consequence $I(X_0 \bmod Q^l;\mathcal F_0)=o(l)$.
  * The chain-rule bound (8): conditioning on $\mathcal D_i$ refines $Z_{<i}$, and $\mathcal F_n$ refines $(U_i,\mathcal D_i)$.
  * Nonnegativity of the summands, which equal $I(Z_i;U_i\mid\mathcal D_i)$.
  * The window-start entropy $\ge c/C$, uniform in $J$.
  * The CRT subgroup argument: a difference of valuation $<a$ generates an $\ell$-part of order $\ge\ell^{a(J-1)}$, which together with the complementary projection test contradicts the window deficit.
  * In the consumption chain, the visible law is constant because labels are empty, and past letters enter only through $\mathcal F_0$. The $o(l)$ information bound handles this correctly.
* **§4.1, the (9) machinery.** I checked the following.
  * The Gibbs-variational identity $\min K_n=-\log\sum\mu_n^s$.
  * Inequality (10).
  * The chain rule (11): $K_N-K_n-\mathbb EK_m=(s-1)I(Z;W\mid R)$.
  * The reduction of the middle term by $sI(Y;W)-(s-1)I(A_m;W)\ge I(Y;W)$, which gives superadditivity.
  * $d_{\rm full}\le P/(s-1)<\log q$, which forces some deficient projection.
  * $H(W\mid R)\ge3cn$ from $P<b_s$.
  * The coarseness of $\mathcal D_i$ relative to $(W,Y_{<i})$. This holds because digits below $i$ of $A_m(Y)$ depend only on the first $i$ gaps.

  All are correct.

### 1.5 Steps written at sketch density (revision, not error)

These are the steps I could verify only at the level of the argument as written, not with every measure-theoretic detail.

* **(a)** §3.2, last paragraph: the compactness lemma giving a uniform positive gain $\mathcal H(U'+V')-\mathcal H(V'\mid U')$ under approximate independence. It should be stated as a lemma over an explicit closed set of joint laws, with the quantifier order ($\epsilon\to J\to\eta\to C\to n$) made explicit.
* **(b)** §4.1, last paragraph: "Apply the window proof … in this finite setting". The near-optimality of conditional window laws holds only on average, through Markov's inequality on the excess over $P_J$. The order of limits ($J$ after $N$) must be written out.
* **(c)** §5.2: the Feller property of the Bayes visible chain on $\mathcal P(\mathbb Z_q)$ at label probabilities tending to zero. Also needed is the closedness of the consistency condition ("hidden state given visible past has law $\sigma$") under Cesàro limits.
* **(d)** §4.1: the exponential-tilt control $\mathbb E[S_n\mathbf1_E]=o(n)$ for varying near-minimisers.

None of these is wrong as far as I can determine. Each needs roughly one to two pages of expansion before the result is citable.

### 1.6 Independent numerics (A1)

All values below are exact. The first-hit sequences for $q=3$, $d=1$, $m=1$ are:

* $N^{\rm sc}(0..24)=1,1,1,1,2,3,4,5,6,8,12,18,24,31,39,50,68,91,120,159,211,282,381,505,665$.
* $N^{\rm raw}(0..32)=1,1,1,1,1,2,2,4,4,6,6,8,10,14,18,24,29,36,44,58,72,91,113,143,179,227,287,366,460,578,732,926,1174$.

The unrestricted sequences $R$ were computed independently and satisfy renewal. Further values:

* The §9 table entries $N^{\rm sc}(42)=118631$, $N^{\rm sc}(41)=89009$, $R^{\rm sc}(42)=271220$, $N^{\rm raw}(55)=255455$, $N^{\rm raw}(54)=202085$ and $R^{\rm raw}(55)=506237$ all reproduce.
* The mod-3 histogram $(39545,39546,39540)$ reproduces.
* For $5x+1$ at root 1, $N^{\rm sc}(42)=1500$ and $N^{\rm raw}(55)=4136$ reproduce.
* All eleven control periods reproduce.
* The §7.1 averaged raw $6\times6$ characteristic polynomial is exactly $x^2(x-1)(x+1)(x^2-x-\tfrac13)$, and the $2\times2$ shortcut polynomial is $(x-\tfrac43)(x+1)$.
* The four §7.2 polynomial roots agree with the table to $10^{-11}$.

### 1.7 Required revisions (A1)

* **A-R1.** Expand items (a)–(d) of §1.5 into stated lemmas with full proofs.
* **A-R2.** Theorem 1 resolves a long-standing open question: pointwise exponential growth $4/3$ of the $3x+1$ inverse tree at every root prime to 3, which lies inside the Applegate–Lagarias bracket $1.302$–$1.358$. The abstract and §1 must state precisely which published conjecture(s) are settled and in which formulation, whether as a limit, liminf or extremal version. As a consistency check, add a comparison of (9) at $\theta=1/2$ with Tao's fine-scale mixing of Syracuse variables.
* **A-R3.** Add the $q=21$ example from §1.3 to §2.2. It shows that $L>1$ can be forced and that the test modulo $q$ is insufficient.
* **A-R4.** In Theorem 1, state explicitly that $R_m$ counts only paths staying in $\mathbb Z_{>0}$ for $d>0$, and repeat the convention $\gcd(d,2q)=1$ in the theorem statement.

---

## 2. Manuscript A — Claim A2 (Theorems 2–3)

### 2.1 Derivation of (2) and (3) from (9): verified completely

* **Max fiber.** From $\max\mu\le(\sum\mu^s)^{1/s}$ with $s\to\infty$ one gets $\max\mu_j=\max(1/q,\theta)^{j+o(j)}$. Each word corresponds to a disjoint gap event of mass at least $\theta^j(1-\theta)^{k-j}$. Taking $\theta=\min(p,1/q)$ gives both upper branches of (2).
  * For $p\le1/q$, the lower bound is the average $\binom kj/q^j$.
  * For $p\ge1/q$, append $k-i$ ones to a prefix of density $1/q$. I checked that $Q(us)=q^{\mathrm{wt}(s)}Q(u)+2^{i}Q(s)$, so a collision of prefixes modulo $q^r$ persists modulo $q^j$. The exponent works out using $h(1/q)=(1-1/q)\log\frac q{q-1}$.
* **Energy.** With $\varphi=\theta(2-\theta)$, the bound $\max(1/q,\theta/(2-\theta))^j\,\theta^{-2j}(1-\theta)^{-2(k-j)}$ has three optimisers. For $\theta\le a_*$ the optimiser is $\theta=\min(p,a_*)$. For $\theta\ge a_*$ the exponent becomes $-p\log\varphi-(1-p)\log(1-\varphi)$, minimised at $\varphi=p$. The constraint $\varphi\ge a_*(2-a_*)=b_*$ is exactly where the third branch begins. Hence the upper bound is exactly $G$.
  * The lower bounds are Cauchy, the diagonal, and a common-suffix interpolation with $E_2(k,j)\ge\binom{k-i}{j-r}E_2(i,r)$. I verified that last inequality exactly for all $(k,j,i,r)$ with $k\le14$ and $q=3,5,7$.
  * The middle line passes through both endpoint values and is tangent to both branches, so it is the concave hull.

### 2.2 Joins and smoothness: exact, for every odd $q$

The following identities hold exactly in rational arithmetic for $q=3,5,7,9,15,21,35$:

* $a_*(2-a_*)=b_*$;
* $a_*/(2-a_*)=1/q$;
* $1+z_*=((q+1)/(q-1))^2$;
* $(1-a_*)/a_*=(q-1)/2$;
* $(1-b_*)/b_*=1/z_*$;
* $1/q\le a_*<b_*<1$.

As a consequence:

* $F$ is continuous and $C^1$ at $1/q$, with both one-sided derivatives equal to $-\log\frac q{q-1}$.
* $G$ is continuous and $C^1$ at $a_*$, with both derivatives equal to $-\log z_*$.
* $G$ is continuous and $C^1$ at $b_*$, with both derivatives equal to $\log(1/z_*)$.

The middle line is $\log(1+z_*)-p\log z_*$, which for $q=3$ is $2-p\log3$. **No regime degenerates for $q\ge5$ or for composite $q$**: all orderings are strict for every odd $q\ge3$.

The joins are $(a_*,b_*)=(1/2,3/4)$ for $q=3$, $(1/3,5/9)$ for $q=5$, $(1/4,7/16)$ for $q=7$, $(1/5,9/25)$ for $q=9$, $(1/8,15/64)$ for $q=15$, $(1/11,21/121)$ for $q=21$ and $(1/18,35/324)$ for $q=35$.

The concentration points of Theorem 3, $1/(q+1)$ and $(1-\sqrt{q/(q+4)})/2$, were confirmed, along with the interior mod-3 law $(0,3/7,4/7)$: with $\theta=1/4$, the probability that the first gap is odd is $4/7$.

### 2.3 Independent numerics (A2)

* For $q=3,5,7$ and all $j\le k\le14$, every slice satisfies $\sum_af=\binom kj$, $E_2\ge\max(\binom kj,\binom kj^2/q^j)$ and $\max f\ge\binom kj/q^j$. Both prefix and suffix construction inequalities hold exactly, and offsets $d$ leave $(\max f,E_2)$ unchanged.
* The §9 slice table for $q=3$ at length 20, with $j=5,7,10,13,15$, reproduces exactly in all four columns: words, occupied cells, maximum and $E_2$.
* The gap-embedding inequality $f_{k,j}(a)\theta^j(1-\theta)^{k-j}\le\mu_j(2^{-k}a)$ holds pointwise, and so does its $E_2$ analogue, for $q=3$, $j\le6$, $k\le14$ and $\theta\in\{0.25,0.5,0.6\}$. Here $\mu_j$ was computed exactly by the backward recursion $A_j=2^{-g}(1+qA_{j-1})$.
* The values of $(\sum\mu_j^2)^{1/j}$ decrease towards the predicted $\max(1/3,\theta/(2-\theta))$. For $j=6$ they are $0.362$ at $\theta=1/4$ (target $0.333$) and $0.486$ at $\theta=0.6$ (target $0.429$). Convergence is slow at $\theta=a_*$, as expected at a join. This is consistent with (9) but is not evidence for its rate.
* At $k=14$, $q=7$, the finite values of $k^{-1}\log\max f$ exceed $F(j/k)$ by up to $0.06$. This is fully explained by a bounded factor: only $3/7$ of the units modulo 7 are accessible, which adds $\log(7/3)/14\approx0.087$. It is not an exponent violation.

### 2.4 Required revisions (A2)

* **A-R5.** Make explicit that (2) and (3) inherit all of their analytic risk from (9). Every other ingredient is elementary and has been verified above.
* **A-R6.** Add a remark on $q$ for which $\langle2\rangle$ is not dense in the units ($q=7,15,21,35$). Fibers then live on a proper union of cosets. This changes only bounded factors and explains finite-size excesses over $F$.

---

## 3. Manuscript B — Claim B1

### 3.1 Prime family (4): verified completely

* For $q\mid D=4^p-3^p$, the order of $4/3$ modulo $q$ divides $p$ and is not 1, so it equals $p$. For odd $p$ this gives $q\equiv1 \pmod{2p}$. There are fewer than $2p$ such primes, and ordering them gives $\sum1/q\ll(\ln p)/p$.
* **How proper divisors are excluded.** A necklace with a prime $q\mid\gcd(Q,D)$ is an integer cycle of $T_{D/q}$ with signature $(p,2p)$, starting at $Q/q$, and distinct necklaces give distinct cycles. On such a cycle, the potential $\log_2\max(x,2d)$ gains less than $\log_2(7/4)<5/6$ per odd step and loses 1 per even step above $4d$. Each cycle therefore has at least $p/6$ states $\le4D/q$, and disjointness bounds the number of cycles by $24D/(qp)$. Summed over $q$, the relative loss is $O(\ln p/\sqrt p)$. Every step is correct.
* **Exact counts** were computed independently by enumerating all words, taking canonical rotations, removing proper powers and computing $D/\gcd(D,Q)$. I also checked that the denominator is invariant under rotation and replayed every rational cycle under $T_b$, checking the parity word and $\gcd(x,b)=1$.

| $p$ | $D$ | factorisation | exact $c(D;p,2p)$ | $(\binom{2p}p-2)/(2p)$ | other denominators |
|---:|---:|---|---:|---:|---|
| 2 | 7 | 7 | 1 | 1 | none |
| 3 | 37 | 37 | 3 | 3 | none |
| 5 | 781 | 11·71 | **23** | 25 | 2 necklaces at $b=71$ |
| 7 | 14197 | prime | 245 | 245 | none |

* For $p=17$ and $p=59$, $D$ passes a 20-base Miller–Rabin test, and $(\binom{2p}p-2)/(2p)$ equals the tabulated values $68{,}635{,}477$ and $206412709386903552066428869508701$. I did not replicate the manuscript's order certificate for $p=59$ independently; its replay reproduces.
* $H_2(1/\log_23)=0.949956$ is confirmed.

### 3.2 Uniform law, aggregate law and fluctuations

* **Fourier estimate (3).** I checked each step:
  * the orientation increment $4^i3^{K-1-\sum_{j<i}w_j}$;
  * the frequency recursion $3^{w_i}t_{i+1}\equiv4t_i$;
  * carries in $[-6,6]$;
  * injectivity of carries, which holds because $4^u>M$;
  * that a nonzero carry forces a large phase ($|t|\ge M/13$);
  * the bound $\mathbb E(Z^2e^{aN})\le1$, Jensen for $j/2\ge1$, the counting $(1+12e^{-aj/4})^u$, and Hölder across blocks.

  All are correct. The sieve to the exact denominator, with $\gcd(D,Q)=m$ expressed as $m\mid Q$ and $q\nmid Q/m$, gives the model mass $\varphi(b)/D$. It is correct at the level of the argument as written.
* **Theorem 2.**
  * Support: there are $O(L^2)$ signatures with $S\le CL$, each with $\tau(D)=B^{o(1)}$ divisors. Above that, a prefix-collision argument bounds the entire tail by $B^{2H_2(c/(C-2c))+o(1)}$. The support is therefore $B^{o(1)}$.
  * Upper exponent: per denominator, prefixes of length $\lfloor L\rfloor$ with at most $T$ ones and $L^{O(1)}$ starts each give $B^{h_c+o(1)}$. This is then multiplied by the support size. The per-$b$ bound alone would give $B^{1+h_c}$, so the support step is essential and should be said explicitly (B-R2).
  * Lower exponent: take $S=\lfloor L\rfloor$.

  All correct.
* **(7).** I checked the following.
  * $p-1\mid H$ implies $p\mid D$ because $p-1$ divides both $K=H^3$ and $S=2H^3+H$.
  * $\ln R=O(X\ln X)=o(H)$, so $\ln m\le\delta S/\ln S$ and Theorem 1 applies.
  * $K/S\to1/2$ with $H=o(\sqrt K)$, giving $\binom SK\asymp2^S/\sqrt S$.
  * Each $b$ contributes $\gg B/S^{5/2}$.
  * $\ln\ln B\asymp X^\theta$, so $a<1/\theta<32\sqrt e/15=3.5173$.

  The constant $15/(32\sqrt e)=0.28431$ matches Lichtman's shifted-prime exponent.
* **Consistency.** (4) sits a factor $\sqrt{\ln b}$ below the envelope (10), and the large means in (7) are $B^{o(1)}$. Both are consistent with the other claims.

### 3.3 Required revisions (B1)

* **B-R1.** In §2.3, add the composite-$D$ caveat. At $p=5$, $c=23<25$, so (4) is an asymptotic statement and not an identity. Add the elementary lower bound $(\binom{2p}{p}-2)/(2p)-\frac{24D}{p}\sum_{q\mid D}\frac1q$. It is vacuous for $p\le5$ (the bound is negative) and first becomes informative at $p=7$, where it gives $241.6$ against an exact $245$.
* **B-R2.** In Theorem 2, assemble the upper bound explicitly as (support size) × (per-$b$ bound).
* **B-R3.** In the sieve of §2.2, fix the order of the constants ($J$, then $\kappa J>8$, then $\delta_\epsilon$) in the statement rather than in passing.

---

## 4. Manuscript B — Claim B2

### 4.1 Theorem 3, the fixed-dictionary bound (11)

**Inputs.**

* **External, load-bearing, not re-derived here:** the outside-place gcd theorem (Corvaja–Zannier, Levin, as in Levin–Wang Theorem 1.13(a)). For coprime polynomials evaluated at $\{2,3\}$-units, the gcd away from $\{\infty,2,3\}$ is at most $\epsilon$ times the height, outside finitely many translates of proper subtori.
* **Also used:** the two-logarithm bound $\Lambda\gg K^{-\nu}$, which gives $\ln D=S\ln2+O(\ln S)$.
* **No resultant or cyclotomic input is used.** Cyclotomic structure enters only in §6.

**Audit.**

* **Minimal affine subspace.** Each exceptional translate imposes $2^{a\cdot(z-z')}3^{b\cdot(z-z')}=1$ with $(a,b)\ne0$. By unique factorisation this is a proper affine restriction, which loses only finitely many points by minimality. Correct.
* **Distinct exponent classes of the suffix monomials.** Equal classes would force an arc of length $c+tS$ with $c$ fixed. Since both the arc and its complement contain a power whose exponent grows, this is a contradiction. The argument requires fixed exponents to have been absorbed into bridges first. The text does this, but only implicitly (B-R4).
* **Uncertainty bound.** A nonzero vector supported on at most $l$ indices has a DFT with at least $e/l$ nonzero samples, by Parseval and Cauchy–Schwarz. Hence $r\ge e/l\ge e/m$. Correct.
* **Coprime case.** $\gcd(K,S)=1$ gives $\gcd(e,S_0,K_0)=1$. A monic factor of degree $d$ has constant term $(2^{S_0}/3^{K_0})^{d/e}$, so $e\mid dS_0$ and $e\mid dK_0$. This gives $\operatorname{lcm}(e/\gcd(e,S_0),\,e/\gcd(e,K_0))=e/\gcd(e,S_0,K_0)=e$, which divides $d$. So $F=2^{S_0}-3^{K_0}Z^e$ is irreducible over $\mathbb Q$. As $F\nmid R$, the two are coprime over $\mathbb Q$ and hence over $\overline{\mathbb Q}$. So $r=e$. Correct.
* **Size.** The bounds $|F_2|=O(2^{(e-r)S/e})$ and $|F_1|\ge2^{rS/e-O(\ln S)}$ hold, the fixed shift $y_1$ costs $O(1)$, and $1-A=D/2^S$. Together these give $\ln b\ge(r/e)S\ln2-o(S)$. Correct.
* **Hidden hypotheses.** None found beyond those stated: a fixed dictionary, fixed $m$, primitivity, and ineffectivity, which the manuscript states. The general coprime critical problem is correctly left open (manuscript §5.3 [H]).

### 4.2 Census spot checks

All of these were run independently, without using the authors' code.

| Claim | Independent result |
|---|---|
| Admissible $b\le10000$ | 3333 |
| $b=8431$: cycle from 23 | $(K,S)=(1136,2254)$, minimum 23, peak odd state 5,600,495, $\gcd=1$; 8431 is prime |
| $b=8431$: $K_{\min}=1136$ is **global** | The box scan of all minima $\le100000$ finds only this cycle. For $K<1136$ there are exactly 22 signatures with $S<2K$ and $8431\mid2^S-3^K$ that could hide a minimum above the box. Their largest rigorous cap is 359,722, from $M\le bK(u+v)/(6(u-v))$ and $M\le bK/(2(S-s_0))$. An extended scan of all 43,287 starts $\equiv b-2 \pmod 4$ up to the cap finds no cycle with $K<1136$. Confirmed. |
| $(94,149)$, $b=343$ | The $T_{343}$ cycle from 177,337 has $(K,S)=(94,149)$, minimum 177,337 and $\gcd=1$. $177337\cdot D=343\cdot Q$ and $D/\gcd(D,Q)=343$ exactly. The ratio $\ln343/\ln D=0.059203$ is certified by $343^{1000}>D^{59}$ and $343^{1000}<D^{60}$. $S=\lceil94\log_23\rceil$ and $\gcd(94,149)=1$. |
| §9.3 witnesses ($K=7,10,17,24,41,91,94,126,137,167$) | All ten are genuine primitive cycles with the stated $(b,S,\text{minimum})$ |
| Exact global $b_{\min}(K)$ for $K=7,10,17,24$ | An exhaustive scan of every admissible smaller $b$, up to the cap $bK/(3\Lambda_{\min})$, gives $b_{\min}=47,145,5,91$. Confirmed. |
| $b=5$ minima in box | $\{1,19,23,187,347\}$. Confirmed. |
| $b=17,19,23,25$ box counts and least $K$ | $(2,2),(1,5),(3,2),(2,4)$. Confirmed. |
| Edge exclusions | $17497\mid2^{246}-3^{155}$ and $16295\mid2^{253}-3^{159}$. Both signatures are coprime and critical. The caps 4,411,720 and 1,738,192 reproduce from $\Lambda\ge D/2^S$. |
| Ranking of coprime critical signatures with $b\le10^4$ | $(94,343)$ is the minimum at $0.0592$, followed by $(91,2231)$ at $0.0774$ and $(41,29)$ at $0.0830$ |

I also ran the authors' companion replay on a separate copy of the package. All ten reference digests matched, with "0 errors" in 5,664 ms. The global totals were **not** independently re-implemented here: 18,218 primitive cycles with minimum at most 100,000, 16,751 with $K\le167$, 0 offsets missing a primitive cycle, and the full table of $b_{\min}(K)$ for $1\le K\le167$. They rest on the authors' single C census together with its Python reconciliation, which I reproduced but did not duplicate.

### 4.3 Required revisions (B2)

* **B-R4.** Quote Levin–Wang Theorem 1.13(a) verbatim, including the definition of the outside-place gcd and its coprimality hypothesis. State in the proof that fixed exponents are absorbed into bridges before the distinct-class argument.
* **B-R5.** Supply a second, independent implementation of the global census totals, or label them as single-implementation computations.

---

## 5. Independent verification record

The verifier is a standalone, standard-library-only Python script, `verify.py`, distributed alongside this report. It ran under a 240,000 KiB virtual-memory cap with a 12-second timeout and completed in **5.6 s** with **0 failures**. It covers:

* **Inverse trees** for $q=3$, $d=1$, $m=1$: shortcut and raw, first-hit and unrestricted, to depths 24 and 32, including renewal. It also checks the depth-42 and depth-55 table values, the mod-3 histogram, the $5x+1$ rows and the eleven control periods.
* **$f_{k,j}$ histograms** for $q=3,5,7$ and $k\le14$: identities, construction inequalities and offset invariance. Also the full length-20 slice table for $q=3$, exact gap-law Rényi sums $\mu_j$ with pointwise embedding inequalities, and exact $C^1$ join identities for seven values of $q$.
* **Composite accessibility** for $q=7,9,15,21,35$: the derivation of $L$, a finite subgroup certificate, minimality of $L$, and tree-mark agreement on all unit roots below $q^L$.
* **Transfer-matrix checks**: the characteristic polynomials of §7.1 and the polynomial roots of §7.2.
* **Manuscript B**: exact $c(4^p-3^p;p,2p)$ for $p=2,3,5,7$ with cycle replay, and the table formula for $p=17,59$. Also the $b=8431$ global $K_{\min}$, the $(94,149)$ witness and ratio, the §9.3 witnesses, exhaustive $b_{\min}(K)$ for four values of $K$, and the small-offset box counts.

**Not verified by any finite means (and not claimed to be):** the limiting statement (9), the Haar-uniqueness theorem of §5.1, the Fourier and sieve asymptotics of Manuscript B, the shifted-prime input, and the gcd theorem. Their status is as stated in §§0–4.
