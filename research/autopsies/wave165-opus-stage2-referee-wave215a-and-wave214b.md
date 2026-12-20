# Stage-2 Referee Report: two manuscripts on shortcut-trajectory complexity and Collatz clock limits

**Manuscript A.** *Factor complexity and two-place rigidity for shortcut trajectories.* This is the Stage-2 repair of the earlier Theorems B (superlinear factor complexity) and C (non-morphic parity). It also adds a quantitative bound that is conditional on an effective Subspace Theorem.

**Manuscript B.** *Gaussian clocks and Brownian paths for the Collatz map.* Theorem A is a full-lifetime invariance principle. Theorem B is a Berry–Esseen bound for three clocks. Theorem C is a basin-conditioned CLT. Theorem D transfers the moving-floor results to primes and polynomials. The manuscript also has large-deviation bounds and a certified 5.2214 steps-per-bit lower bound.

**Standard.** I audited both manuscripts line by line against the four verification gaps (B-i), (B-ii), (C-i) and (C-ii) recorded in the earlier Stage-2 report. Every finite identity I could check was replayed independently. I made no edits to any source repository.

---

## 0. Verdicts

| Claim | Verdict | One-line reason |
|---|---|---|
| **A1.** Repaired Theorem B for every fixed odd $q\ge3$ and odd $d$, plus prefix families and primitive $3x+1$ cycles | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | (B-i)–(B-iv) are closed by complete arguments. The $q\ge5$ case never uses a reciprocal-sum or density input. I found no false step. |
| **A2.** Pole-free substitution-block proof of Theorem C; conditional bound $P(N,n)\gg n\min\{\log^{(5)}n,\log^{(2)}(N/n)\}$ | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | §4 proves C with no inverse of the functional system, no evaluation of rational changes of basis and no primitivity assumption. (C-ii) is bypassed, and (C-i) is no longer load-bearing. The quantitative bound is certified **only as a conditional theorem**. Its deduction from the stated input is sound, but that input has landmark strength (see §3.4). |
| **B1.** Theorems A, B, C: Brownian invariance, the $O(z^{-1/2}+B^{-d_0})$ three-clock bound, and the basin-conditioned CLT | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The clock identities are exact. The coupling, the "charge only unresolved deadlines" bookkeeping and the basin-independence mechanism are sound. **Scope of certification:** the positivity of every basin's natural density (Appendix A.3–A.4) is the one input I could reconstruct only at the level of mechanism and bookkeeping. Its strength requires the expansion in §4.6. |
| **B2.** Theorem D (prime and polynomial transfer), large deviations, Lagarias–Weiss roots, and the 5.2214/bit bound | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The transfer chain holds for polynomials, including the 2-adic derivative exceptional set and the non-uniform low bits of values such as squares. The roots and the certificate reproduce exactly. The finite-trajectory form of 5.2214 inherits the basin-positivity scope from B1. |

No counterexample or false step was found in either manuscript. The evidence behind these verdicts is in the verification record (§6): 50 independent checks, 0 failures. In addition, Manuscript A's own replay was run and reports zero errors.

---

## 1. Claim A1 — repaired Theorem B

### 1.1 The four gaps from the earlier report

| Gap | Where repaired | Audit outcome |
|---|---|---|
| **(B-ii)** Countable test family and order of extraction | §2.3 | **Closed.** The family is explicit: every finite-support word $\prod_j M_j^{e_j}$ against every $\mathcal S$-unit $u$. A zero/nonzero decision precedes each rate limit. All countably many extractions are made by one diagonal **before** any cutoff $J$, shift cube $E$ or radius $L$ is chosen. After the diagonal step, every test has an eventual truth value on every further infinite restriction. The only later restriction (the final Subspace step) cannot change an eventual identity. The earlier worry, that stabilizations made before $J$ might not survive later extraction, is resolved by this order. |
| **(B-i)** Well-defined, additive $\rho$; the unit-sum lower bound; height normalization; the $2^{O(n)}$ height | §2.1, §2.4 | **Closed.** The lower bound (3) is stated precisely: $\lvert\sum c_iu_{g_i}\rvert_\infty>2^{-\eta n}\max\lvert u_{g_i}\rvert_\infty$ for each $\eta>0$, eventually. It is proved by the Subspace Theorem in Schlickewei's form, with the reduction from $\mathcal S$-integers to primitive integers written out ($\prod_{\mathcal S}\lvert c\rvert_w\ge1$). The coordinate product is exactly 1 for units, and the replaced form saves $2^{-\eta n}\le H^{-\eta/B}$. The projective height bound $h\le n\sum\lvert e_{ij}\rvert C_j$ holds uniformly once the finitely many words are fixed. Hence $\rho(\sum)=\max\rho$ over the collected support, additivity, and $\rho(f/g)$. No unique fastest term is assumed. |
| **(B-iii)** Translation-invariant order and the "greatest per column" requirement | §2.5–2.6 | **Closed, with a better argument than requested.** After expanding along the unchanged coordinate rows, the remaining minor involves **only** the pivot column $b_*$. So only $m_*$ needs to be greatest in $\operatorname{supp}J_{b_*}$, and translation invariance of an order on $G\otimes\mathbb Q$ suffices. Two facts make $m_*$ fixed for all cutoffs. First, the Cramer inequality $\rho(c_{ib})+\alpha_{i_b}\le\alpha_i$ comes from maximizing $\rho(\det)-\sum\alpha$. Second, the real-size margin $\delta$ of (2) excludes the other summands from the top $\rho$-level of column $b_*$. I re-derived the triangularity $s'+e_*\le s+e_*\Rightarrow s'\le s$ and the nonzero diagonal. |
| **(B-iv)** Self-contained finite-language reconstruction | §3 | **Closed.** It uses only the exact match law, the Rauzy-graph branch count, forced arcs, Fine–Wilf propagation for short-arc strings, and exact rational anchors $P_D$ with the rotation identity $I_A(P_{BA})=P_{AB}$. The identity (5) is exact. The size and overshoot estimates (§3.4) are explicit, and every non-$Y_0$ term is $\le2^{-n/3}\lvert Y_0\rvert$. No recurrence or uniform-frequency assumption enters. |

**Line checks of §3.** (i) At most $An$ positions have states below $2^n$, by distinct residues mod $2^n$. (ii) Each low return costs at least $n/(3f)$ positions, giving at most $1+3fA$ passages and the bound (4). (iii) The branch count is $p_w(k+1)-p_w(k)+D_k$, so some $k\in[n/2,n)$ has at most $3A+1$ branches. (iv) An unmarked vertex cannot repeat between marks. (v) Two equal $k$-words at distance at most $bl$ give a period. Overlaps of length $k-(b+1)l\ge2bl$ make all extensions coincide, so phases are in bijection with marks. (vi) The overshoot of a periodic piece obeys $2^{L-p}\le\lvert x_{u+p}-x_u\rvert$, by distinctness. (vii) Integrality gives $\lvert\Delta M(t)x_t\rvert_2\le2^{-Rn}$. Each was reproduced or stress-tested in §6.

### 1.2 Critical check: $q\ge5$ (including $5x+1$) and primitive cycles

**How B2 is avoided.** The earlier $q=3$ argument used $\sum1/x_t<\infty$. Manuscript A never takes an infinite reciprocal sum. All analysis happens inside a single **high passage**, where every state is at least $2^{n/2}$, over at most $aRn$ steps. There the exact slope identity (6) gives $M(v)=(y/x_v)\prod(1+d/(qx_i))$, with a product within a factor $\exp(caRn2^{-n/2})\le2$ of 1.

**Sparse visits and slow growth.** States below $2^n$ are bounded in number ($\le An$) by congruence alone. Slow growth only lengthens passages, which helps. A start-dependent height is handled by $x_0\le2^{Bn}$, and the remark $x_0=2^N$ shows this hypothesis is necessary.

**Signs.** Negative offsets are covered because every factor $1+d/(qx_i)>0$ once $x_i\ge2^{n/2}>\lvert d\rvert$.

**Verdict.** I found no hidden failure for sparse visits or slowly growing orbits. The argument is uniform in odd $q\ge3$ and odd $d$. Independent checks: the match law holds on 21,480 position pairs, including the $5x+1$ orbit from 7 and $7x-3$, and the telescoping and slope-product identities hold exactly on six maps.

**Primitive cycles.** The circular extension (§7.1) is stated and proved for **primitive $3x+1$ cycles only**, via $M<(500/3)K^{15}$. Any summary saying "primitive cycles" without the qualifier "$3x+1$" overstates it. The two-logarithm bound $\lvert(k+l)\log2-k\log3\rvert>1/(500k^{14})$ is cited secondhand. I verified it on all 39 continued-fraction convergents of $\log_23$ with $K\le10^{30}$; the smallest ratio to the bound is 144. By the best-approximation property this covers all $(K,S)$ in that range. Beyond it, the bound rests on the cited source.

### 1.3 Corollary list and limitations

* **Excluded via B (complexity $O(n)$ along an unbounded sequence of $n$ is enough):**
  * $k$-automatic words for every $k\ge2$ under **any** output coding, including complemented Baum–Sweet. The uniform-morphism argument in §8 gives $p(n)\le\lvert\mathcal A\rvert^2kn$, independent of density. This removes caveat (i) of the earlier report.
  * Primitive substitution words.
  * Linearly recurrent words (Durand's return-gap bound).
  * Sturmian, episturmian and Arnoux–Rauzy words, with $p(n)\le1+(d'-1)n$.
  * Interval-exchange codings, with $p(n)\le1+(d'-1)n$, needing no minimality or connection hypothesis.
  * A single regular orbit of a rational polygonal billiard (finite direction group, injective first-hit map).
* **Correctly stated limitations:**
  * Pansiot's five orders concern pure morphic words, so B alone does not exclude $n\log\log n$, $n\log n$ or $n^2$.
  * C excludes every presentation with reachable radius $>1$, whatever its complexity.
  * Radius-one (polynomially growing) morphic words remain open, as stated in [H].
  * Coded morphic words can have other orders (the $n^{3/2}$ example).
  * Full billiard languages are cubic, so only individual orbits are covered.
  * The unrestricted LZ77 count is bounded below only logarithmically, by (20), and by $\Omega(\log\log S)$ over rotations. The Thue–Morse witness ($D_p\ge N/(2p)$ but $z=O(\log N)$) correctly separates restricted-distance from unrestricted parsing.

### 1.4 Minor revisions for A1

1. In §2.2, state explicitly that each $M_j$ is a sequence indexed by instance, and that the slopes indexed by (cutoff, position) need not agree across cutoffs.
2. Make $Y_0\neq0$ and $\lvert Y_0\rvert\ge\Delta y/2$ a displayed line of §3.4.
3. Qualify every restatement of the cycle extension with "primitive $3x+1$". Cite the two-logarithm bound to its primary source.
4. The sentence "For $q\ge5$ the upper growth constant and passage length change" should name the constants: $f=q+\lvert d\rvert+10$ and the passage bound (4).

---

## 2. Claim A2, part 1 — Theorem C by substitution blocks

### 2.1 Step audit of §4

1. **Normalization (§4.1).** Passing to a power that kills the peripheral roots of unity (Perron–Frobenius on the irreducible diagonal blocks of maximal radius) preserves the fixed point. It gives $L_j\sim Cj^e\lambda^j$, $M^j\mathbf1/L_j\to\ell$ and $M\ell=\lambda\ell$. Positivity of the $a$-row follows from reachability. **Correct.** Zero limiting weights are allowed, which is exactly what equal columns and growing zero-blocks need.
2. **$\liminf s(m)/m\ge\theta=\log2/\log q$.** This uses only $x_j\to\infty$ (distinct positive integers) and Cesàro averaging of $\log(1+d/(qx_i))$. It is valid for every odd $q\ge3$ and both signs of $d$. **Correct.**
3. **Strict drift.** The min-plus recursion for normalized minimum prefix costs is a sup-norm contraction with constant $1/\lambda$. The fixed point $m_*=(\lambda I-D)^{-1}U(b-\theta\ell)$ is $A'-\theta B'$, with algebraic vectors and $B'\ge0$. The interval minimum on $[L_j,L_{j+1}]$ tends to $A''-\theta B''$ with $B''\ge1$. If the lower density equaled $\theta$, this limit would be 0, forcing $\theta$ to be algebraic. That contradicts Gelfond–Schneider, since $q^\theta=2$ and $\theta\notin\mathbb Q$ for odd $q$. **Correct.** This yields (7) and exponential growth.
4. **Block transport (§4.2).** $Y_0=c_0+D(h^j(a))\to V$ in $\mathbb R$. Every added summand is a regrouping of original weighted terms at positions $\ge n$, so its real size is $O(2^{-\sigma n})$. The 2-adic size of $T_J$ is at most $2^{-t_J}$, and $\kappa_J\to\infty$ because $\sum_{l<L_r}\ell_{u_l}=(M^r\ell)_a=\lambda^r$. These are exactly the hypotheses of §2.2. **Correct.**
5. **Contradiction (§4.3).** $\Psi_2(w)=x_0$ by integrality. $x_0-\Psi_\infty=x_0\prod(1+d/(qx_i))>0$. Finite prefix changes act by the same invertible rational affine map in both completions. **Correct.**

### 2.2 Disposition of (C-i) and (C-ii)

* **(C-ii) bypassed.** No identity $f=Rf_0$ is ever evaluated, no rational change of basis is applied at a real point, and nothing is continued analytically. The only real-place facts used are absolute convergence of the specific prefix-weight series at $\alpha$ under (7), and the bound on regrouped blocks.
* **Singular systems are covered.**
  * Equal columns: $a\mapsto abc$, $b,c\mapsto bc$ has incidence rank 2 of 3.
  * Growing local zero-blocks: in $a\mapsto aaaab$, $b\mapsto bb$, the block $h^j(b)=0^{2^j}$ carries a lone multiplier $2^{2^j}$. It is always charged **together with its preceding prefix multiplier**, which is what makes the real bound hold.
  * No primitivity, invertibility or surjectivity of the incidence matrix is used anywhere in §4. I verified the finite facts in §6: rank 2 of 3; images double costs; minimum prefix cost at an endpoint; all prefixes have nonnegative cost, so density $\ge2/3>\log_32$; and $h^j(b)=b^{2^j}$.
* **(C-i) no longer load-bearing.** Section 5 (relative algebraic closure through purity, Riemann existence and Nullstellensatz descent) is explicitly independent of C and of §6. **I did not certify §5.** It is long and compressed, and the verdicts here do not depend on it.

### 2.3 Minor revisions for Theorem C

1. Move §5, and the [R]/[P] paragraph in §4.2 on later iterates, to an appendix marked as not used by Theorem C.
2. Make "Theorem C requires reachable radius $>1$" visible in every summary. The polynomially growing case is open.

---

## 3. Claim A2, part 2 — the conditional quantitative bound

### 3.1 The input

The manuscript imports an **effective single-hyperplane Subspace Theorem**, cited from a formalized-proof release, with explicit $D(r,R_0,t)$ and normal-vector height $4^r(r+1)^2(2+L)$. It does not rebuild the proof. I did not evaluate that input.

### 3.2 Deduction from the input

I checked the following in order, and each holds.

* **(10)**, an exact unit relation forces a pair with ratio height at most $D_*^k(10Q)^{3k}H$. The local replacement makes the product exactly $H([u_1:\dots:u_{k-1}])^{-1}$. Induction applies with $4QJ_*\le D_*(10Q)^3$. A degenerate original relation is allowed.
* **(11)**, unit sums with separated classes are not small. The height test holds because $\Xi L_0>D_*(2+Q^7J_*L_0+Q)$. Any normal vector the input supplies has small coefficients and contradicts (10).
* **(13)**, a gap in finitely many heights. Pigeonhole over $Q+1$ intervals, then Cramer with $h(z^m)=\lvert m\rvert h(z)$.
* **(16)–(17)**, the valuation-corrected order and the bounded 2-adic valuation of the pivot. Comparison with a surviving initial class works because $e_*$ is greatest under decreasing $w'$.
* **The box-doubling choice and the triangular pivot minor.**
* **The product estimate.** At least $\lvert E\rvert/2$ replacements, each saving $2^{-p^{10}n+O(p^5n)}$.
* **The lower height bound $h([X])\ge n-L_0$**, from the class of $2^n$.
* **The one-column elimination.** The term bound (15) grows by at most $2^{\xi n}$ per stage, using $\lvert B_bZ_b\rvert\le\lvert B_{b_0}Z_{b_0}\rvert$. $h(B_{b_0})$ is bounded through the least common denominator over at most $a$ primes, not by summing exponentially many unit heights.
* **Iterated logarithms.** $\log^{(2)}W=(a+2)\log_21000+O(\log a)$ and $\log^{(5)}n_0=(a+2)\log_21000+O(\log a)$. So $A\asymp a\asymp\min\{\log^{(5)}n,\log^{(2)}(N/n)\}$, as stated.

### 3.3 Verdict on the deduction

**Sound** relative to the input as stated. This holds for prefixes with $x_0\le2^{Bn}$ and distinct states, with constants depending on $q$, $d$ and $B$.

### 3.4 Required framing

* In dimension 2, a single-hyperplane effective Subspace statement of this kind yields an **effective Roth-type theorem**. That has been open for a very long time.
* The input is therefore of landmark strength. To the referee's knowledge it is not established in the refereed literature.
* Every occurrence of the quantitative bound, including §1's Theorem B statement and the §6 [P] tags, must read **"conditional on ES"**. The dependency ledger (§9.3) already does this; the body text must match it.

---

## 4. Claim B1 — Theorems A, B and C

### 4.1 Clock identities

* With $\Pr(G=e)=2^{-e}$, the drift per gap is $\gamma=2-\lambda$.
* The passage clocks are
  * $S_T=z+\lambda N_z+O_z$
  * $S_C=z+(\lambda+1)N_z+O_z$
  * $S_U=N_z$
* $\operatorname{Var}N_z\sim2z/\gamma^3$, which gives $a_J=(2,3,1)/\gamma$ and $\sigma_J^2=(2/\gamma^3)(\lambda^2,(1+\lambda)^2,1)$.
* Exact values: 70.27582710934692, 186.92891159222859 and 27.97486392262047. The height variance rate is $\lambda^2/4=2(1-\rho_0)^2/2$, and the raw rate is $2(1+\lambda)^2/\gamma^3$. All verified to 13 or more digits.

**Why "3/2 × shortcut SD" fails.** The **means** of the raw and shortcut clocks are in ratio exactly $3/2$. The **fluctuations** come only from the shared random $N_z$, with coefficients $\lambda$ and $\lambda+1$. So $\sigma_C/\sigma_T=(1+\lambda)/\lambda=1.63093$, not $1.5$: the scaled value is $12.575$ against the true $13.672$. The per-gap covariance $2\mathbf1\mathbf1^T$ for (loss, shortcut, raw) $=(G-\lambda,G,G+1)$ shows the three increments are perfectly correlated within a gap. That is the reason one $N_z$ drives all three clocks. The ratio failure itself comes from the deterministic $z$ in the means. **Minor revision:** replace "The covariance is essential" with this two-line explanation. A Monte Carlo of the independent model at $z=160$ reproduces all three means and variances within sampling error.

### 4.2 Theorem A, the path coupling

* **(3) and the cell comparison (§3.1).** The binary-period/CRT argument gives the geometric law through clock $3b$ up to $O(2^{3b-t})$. The smoothing (3) removes dependence on the residue mod 3.
* **Hybrids (§3.2).** These are built by disintegration on countable sets. Failure probabilities are unconditional, and no success-conditioning is applied to fresh bits. This gives (4) with $O(b)$ log error through $N+b$.
* **Time change.** The identity $\log T^{st}x-t+\mu st=-(\lambda/2)(A_j-2j)+o_P(\sqrt t)$ was re-derived ($\mu=1-\lambda/2$). This gives $B(s)=-\sqrt2B_0(s/2)$ with variance $s$.
* **Endpoint.** The exclusion of $1/\mu$ is correctly argued.

**Correct.**

### 4.3 Theorem B, the Berry–Esseen rate

* **Independent passage (7).** The negative-binomial atom bound is $O(n^{-1/2})$. Berry–Esseen applies to centered gaps, and the overshoot is controlled by memorylessness. **Correct.**
* **Charging only unresolved deadlines (§4.3), with no hidden $\log z$ or $z^{-1/4}$.**
  * The one-step error (8) is $O_A((1+s)^{-A})$. It is charged only at interior states, where the budget satisfies $u<K_1(s+1)$.
  * At scale bin $j\le z/2$ there are $O(j+2)$ budget bins.
  * Each (scale, budget) cell is visited with probability $O(z^{-1/2})$: the index is fixed up to $O(1)$ by the linear relation between $S_n$, $s_n$ and $n$, and then the atom bound applies.
  * The total is therefore $z^{-1/2}\sum_j(j+2)(1+j)^{-4}=O(z^{-1/2})$. Above $z/2$ the occupation is $O(1)$ per bin, contributing $O(z^{-3})$.
  * The floor term is charged once at exit by (9).
  * I found **no hidden logarithmic loss**.
* **Lattice lower bound.** The remark that $z^{-1/2}$ cannot be improved uniformly is correct.
* **Exponent $d_0=0.07219$.** This rests on Appendix B. I re-enumerated its finite moment exactly, as reported in §6.

### 4.4 Theorem C, independence from the terminal basin

* $p(t)$ satisfies the one-sided renewal equation (10). Its increments $\lambda-G$ are non-lattice with mean $-\gamma$, and the error is summable, so $p(t)\to p$. The manuscript's flux argument is valid. A citation to the one-sided renewal theorem would be shorter (minor).
* In the hybrid, the fresh start at $s_N\ge h/2$ carries the label with probability $p(s_N)=p+o(1)$, uniformly in the independent prefix.
* The macroscopic fluctuation is a functional of that prefix, so the two factor asymptotically.
* The time from height $\le B$ to the specified vertex is a finite maximum and costs $o(\sqrt t)$.
* The joint limit $\sqrt\mu\,B(1/\mu)$ has the correct sign and variance 1.

**Correct, given positivity.**

### 4.5 Empirical check up to $N=10^4$ and by octave

| Sample ($x\le10^4$) | Share | Mean | Var | KS |
|---|---|---|---|---|
| $3x+1\to1$ | 1.000 | −0.012 | 0.929 | 0.126 |
| $3x-1$, basin 1 → 1 | 0.324 | −0.767 | 0.205 | 0.500 |
| $3x-1$, basin 5 → 5 | 0.321 | −0.815 | 0.286 | 0.503 |
| $3x-1$, basin 17 → 17 | 0.355 | −0.627 | 0.504 | 0.369 |

The $3x-1$ biases look alarming at $10^4$. I tested them on random octaves from $2^{14}$ to $2^{34}$, with 40,000 starts each.

* The basin shares are stable at 0.327, 0.325 and 0.348, consistent with positive basin densities.
* For basin 1, mean$\times\sqrt L$ stays between −2.45 and −2.62. That is a **fixed offset of about 21 steps** in the clock, which vanishes like $L^{-1/2}$ after normalization.
* The basin-1 variance rises from 0.37 to 0.71.

This is the finite-size behaviour Theorem C permits. It is **not** evidence against asymptotic independence. The manuscript's census note ("the −1 conditional KS distances are larger") should quantify this offset.

### 4.6 Scope and required revisions for B1

1. **Basin positivity.** The first sentence of Theorem C asserts that every fixed cycle, including 1 for $3x+1$, has positive natural basin density. For $3x+1$ this would be a result of landmark strength. The refereed literature lower bound I know of for the count of integers below $x$ reaching 1 is $x^{0.84}$ (Krasikov–Lagarias). The proof is Appendix A.3–A.4: a pointwise, lift-uniform lower bound (25) is propagated along block lengths $4^jn_0$, and the summed reciprocal mass is $\gg\ln X$.
   * **What I checked:**
     * the transport sup-norm bound (26);
     * the removal of bad blocks inside the "exponential tail" error;
     * the precision bookkeeping ($p=101h$, $K\le202h$). This is exactly what makes the $4\times$ block growth admissible, since $h'=2h$ gives $p'=202h$;
     * integrality and oddness of reversed vertices;
     * the seed choice through 2 generating the units mod $3^k$;
     * coverage of all large depths by the length schedule.
   * **What I checked only at mechanism level:** the Fourier core (23) **at extended conductor** $r=p+k$, $k\le C\sqrt p$. The $k=O(1)$ case needed for (3) is a clock-marked variant of known fine-scale mixing for Syracuse variables. The extended case is new.
   * **Required:** restate positivity as a separate theorem, and expand A.1 at extended conductor and A.3 into a full proof. If an editor requires line-by-line reconstruction of (23) at extended conductor before accepting a landmark corollary, the positivity sentence (and only that sentence) should be marked [P-sketch]. The conditional CLT of §4.4 stands either way.
2. Expand the one-sentence derivation of (6) for very slow floors (the geometric descent "sum backwards along the geometric descent").
3. Appendix B's certified margin is tiny: $h/2+D'\le0.927805017264$ against the threshold $0.927805018$, a margin of $7.4\times10^{-10}$. It holds under the exact replay, but the text should display the margin.

---

## 5. Claim B2 — Theorem D, large deviations and constants

### 5.1 Prime and polynomial transfer (§6)

**The counted meeting estimate (11).**

* The six-row transition table is exact (20,000 random pairs).
* $Z'\le L'Z+1$ with $L'\in\{1/2,3/2\}$ equiprobable, and $\rho_a<1$ on $(0,1)$.
* The wait at level $m$ is $\ll1+v_2(m)$, since $v_2(3^m-1)\le2+v_2(m)$.
* The gambler's-ruin Green function is at most $2\min(m,j)$.
* A Lyapunov argument at level zero completes it.

**Correct.**

**Few-window approximation (§6.2).**

* The probe coordinates are independent and uniform by the odd-coefficient triangular bijection.
* The total influence is $\sum_i\sqrt{b_i/(B-u_i-b_i)}\ll\sqrt m$.
* Truncation at order $\asymp\varepsilon m$ leaves squared error $\ll1/(\varepsilon\sqrt m)$.

This is a clean Efron–Stein argument. **Correct.**

**Frequency separation (15).**

* Coordinate products are at most $\prod\lvert h_i\rvert\le Y^{\varepsilon}$.
* One replaced infinite form saves $Y^{-2a}$.
* Descent on the finitely many Subspace subspaces works, and exact cancellation is handled.

**Correct.**

**Short sums.**

* **Primes:** Dirichlet with $q\in[Y^{2a},Y^{1-a}]$, $p\ne0$ forced by the lower bound in (15), then Vaughan.
* **Polynomials:** Weyl differencing for $D!\,\mathrm{lc}(P)\theta$, with $q\ge Y^{2a}$ forced in the same way, and the divisor bound.

**Correct.**

**Polynomials specifically.** I looked for a hidden assumption and found none. The places where one could hide are all handled explicitly:

* **Non-uniform low bits.** For example, odd squares are $\equiv1\bmod8$. They are absorbed by the first block of length $\rho L$ with $\rho\to0$: the initial count error is $O(\sqrt{\rho L})$, and the sample density is bounded by $2^{2h}$ off the set where $2^h\mid P'(n)$.
* **The exceptional set where $2^h\mid P'(n)$.** It has relative size $O(2^{-h/e})$, and it is controlled by Cauchy–Schwarz against the reference second moment, never against a sup norm.
* **Constant derivatives** ($P=2^cn$). These pose no problem.
* **3-adic restrictions** ($P=3n$). These do not affect binary probes.
* **The terminal stretch.** The probe $y=\lfloor3^k2^{-t_*}P(n)\rfloor$ has point masses $O(1/Z)$ from $P'(n)\asymp Y^{D-1}$. That dominates the residual (16) by the uniform-integer theorem.

The cancellation identities $t_*+(\lambda k-t_*)/\mu-(\lambda/\mu)(k-t_*/2)=0$ and $k+(\lambda k-t_*)/\gamma-(k-t_*/2)/\mu=0$ were verified.

**Verdict.** The chain holds, and the [R] limits ("no prime basin density"; "qualitative only") are correctly stated. **Minor revisions:** several steps are single sentences and should each get a displayed estimate:

* "Such schedules exist";
* the corridor maximal inequality;
* "the probability that any $E_i>2^{L^{2/3}}$ tends to zero".

### 5.2 Large deviations (§7.1–7.2)

* The model rate $I_a(c)=c(1-H_2(q))$ and the clock substitutions are correct. The table entries $I(5)$ through $I(100)$ are verified to $10^{-12}$.
* (17)'s budget bound uses that $(L-m_*)/a+m_*$ decreases in $m_*$. This holds since $a<1$, so the worst case is $m_*=\delta L$.
* The table of floor consequences and the [R] caveats (density-zero tails need not have exponent below 1) are accurate.

### 5.3 Lagarias–Weiss roots

$I_1(c)=1$ is equivalent to $H_2(q_*)=\lambda q_*$ with $c_*=1/(1-\lambda q_*)$. The results are:

* $q_*=0.60908976792381$
* $c_*=28.88874396488766$ per bit $=41.67764765565440$ per nat, matching the classical Lagarias–Weiss constant $41.677647$
* $C$ root $46.48458232207170$
* $U$ root $17.59583835718404$

All are verified by 160-step bisection at 50 digits.

### 5.4 The 5.2214/bit lower bound

**The certificate.** My independent C replay of the value iteration reproduces it exactly: 310 iterations on the 354,294 unit states mod $3^{12}$, with $D=10^9$ and $g=552709000$.

* minimum drift slack **909**
* span **8489299685**
* **92611** odd choices among 118,098 allowed states
* all values in $[0,310D]$

So $\theta=0.552709$ is a certified average odd-inverse rate, and $1+\lambda\theta/\mu=$ **5.22141633145554** per bit ($7.53291144780755$ per nat). This exceeds Applegate–Lagarias's $6.14316$/nat and is below the reported $7.626913$/nat, as the manuscript says.

**The integer covering at equality $v=\lambda q$.** I checked it. There are at most $o(1)\cdot3^{12+k}\le o(1)\cdot3^{12}2^{vn}=o(2^{vn})$ bad integers, because $3^{12}$ is constant. The reversed vertices stay at least $2^{qn}$.

**Scope.** The **finite-trajectory** form needs $y$ in the basin of 1 with positive proportion. It therefore inherits the positivity scope of §4.6. The form allowing $\tau=\infty$ needs only Theorem A's LLN. The word "unconditional" in the abstract should carry this qualification.

---

## 6. Independent verification record

The script `verify.py` and the driver `run_all.sh` are in the accompanying verification bundle. Each section runs under a 240,000 KiB virtual-memory cap and a 12 s timeout. Heavy kernels are compiled C called from Python. **50 checks, 0 failures.**

| Section | Checks | Result |
|---|---|---|
| A §3.3 affine algebra | $I_{UV}=I_U\circ I_V$; $g_U$ and $\lambda_U$ formulas; the $P_D$ closed form with odd denominator; invariance under powers of a period; the rotation identity; $g_V=P-\lambda_VQ$ for arbitrary $\lvert V\rvert$; telescoping and the slope product (6) on real orbits of six maps ($q=3,5,7$; $d=\pm1,\pm3,5$) | pass, exact |
| A §3.1 match law | prefix agreement $=v_2(x_j-x_i)$ on 21,480 pairs, including $5x+1$ | pass |
| A §3.2 language | Rauzy branch identity on 7,175 graph orders; periodic extensions agreeing on $p+p'$ positions coincide | pass |
| A §4 and §9 substitutions | equal-column rank 2 of 3; zero-block cost doubling, endpoint minima, nonnegative prefixes, density $\ge2/3$, $h^j(b)=b^{2^j}$; block decomposition $T_J=Y_0+\sum2^{t_l}q^{-s(t_l)}Y_{u_l}$ exactly, for 7 systems × $q\in\{3,5\}$ × 2 levels | pass, exact |
| A §7.1 cycles | two-logarithm bound on all convergents with $K\le10^{30}$ (min ratio 144); circular complexity laws on 24 real $3x+d$ cycles | pass |
| B §2 clocks | three variances, $a_C/a_T=3/2$, $\sigma_C/\sigma_T=(1+\lambda)/\lambda$, rate identities, §6.5 cancellation identities | pass, 50-digit |
| B §7 and App. C constants | LW fraction and roots (T, C, U, bit and nat); 7 entries of $I(c)$; $1-H_2(1/\lambda)$; 5.2214 and 7.5329 | pass |
| B §4.2 model | Monte Carlo means and variances of the three passage clocks ($z=160$, $n=6000$) | pass (within 2–8%) |
| B §7.3 certificate | 909 / 8489299685 / 92611 / value range | pass, exact |
| B App. B finite moment | $P_3=17975924924906859$; $\sum r_4=555773465815258$; $S_{st}\le P_3$; $\sum S_{st}=(\sum b)^3$; $h/2+D'<0.927805018$ certified; side inequalities | pass, exact |
| B §6.1 meeting | transition table (20,000 pairs); $\rho_a<1$; $v_2(3^m-1)\le2+v_2(m)$ | pass |
| B Thm C empirical | 3x−1 cycle sets; CLT statistics to $10^4$; octave trend $2^{14}$–$2^{34}$ (stable shares, $L^{-1/2}$ decay of the basin-1 offset) | pass (qualitative) |

Manuscript A's own replay was also run on a copy of its files and reports zero errors.

These checks cover finite instances, constants and exact finite certificates. They do not establish the asymptotic theorems, the external inputs (Schlickewei's Subspace Theorem, the effective Subspace release, Gelfond–Schneider, Vaughan, Brun–Titchmarsh) or the extended-conductor Fourier bound (23).

---

## 7. Recommendation

* **Manuscript A.** Accept after the minor revisions in §§1.4, 2.3 and 3.4. The four gaps (B-i)–(B-iv) are closed. Theorem C is proved without poles, inverses or primitivity. The quantitative bound must be presented throughout as conditional on an effective Subspace input of landmark strength.
* **Manuscript B.** Accept after the minor revisions in §§4.1, 4.6 and 5.1–5.4. The certification of B1 explicitly excludes line-by-line verification of basin positivity at extended conductor, which must be expanded as a stand-alone theorem. The finite-trajectory 5.2214/bit statement inherits that scope.
