# Stage-2 Referee Report

**Manuscript A:** *Almost-bounded Collatz orbits on sparse sets and in translated intervals*
**Manuscript B:** *Consecutive Collatz trajectories, carry progressions and the shortest synchronizing words*

## Verdicts

| Claim | Scope | Verdict |
|---|---|---|
| A1 | A §2 merger tail (4); A §3 transfer to primes, almost primes, sums of two squares and smooth numbers | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |
| A2 | A §4 Subspace-based ternary mixing (9), (11), (12); A §5 polynomial inputs | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |
| A3 | A §6 short intervals with $H\gg X/(\log X)^{1/(2\beta)}$, $\beta=4.116201$ | **STAGE-2 REJECTED / BLOCKING GAP FOUND** (repairable by weakening the exponent) |
| B1 | B §§2–3 coalescence law, $p_{\rm eq}=1$, Hausdorff dimension, $3x-1$ boundary density | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |
| B2 | B §§4–7 bounds for $a_{\min}(L)$ and $L_{\rm fin}(X)$ | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** (the $L_{\rm fin}$ lower bound rests on a lemma that needs separate specialist review; see §B2.3) |

**What this verdict covers.** Each certification covers the argument as written in the manuscript. Both manuscripts also import an integer-density input, (2) and (3) in Manuscript A, from an earlier paper. I audited only the numerical certificate for that input, plus the parts of the appendix needed to confirm that it uses the nested-horizon search. This report does not re-referee the earlier paper. No computer check here certifies any asymptotic statement.

---

## Manuscript A

### A1. Merger tail (4) and the sparse-set transfer (6)

**§2, the state table.** I derived every entry of the table independently from $T$ on the two arms $X$ and $3^mX+b$.

- With $b$ even, the parities agree. The results are $(m,b/2)$ and $(m,(3b+1-3^m)/2)$; the second uses $3x=2x'-1$.
- With $b$ odd and $m>0$, the results are $(m+1,(3b+1)/2)$ and $(m-1,(b-3^{m-1})/2)$.
- With $b$ odd and $m=0$, the arms exchange roles when $X$ is odd, giving $(1,(1-3b)/2)$.

The companion script checks the table directly against $T$ on all $m\le6$, $|b|\le40$, $x<400$, with zero mismatches. The bound $Z'\le LZ+1$ holds with $L=\tfrac12$ when the lower-arm bit is even (and in both branches of the last row) and $L=\tfrac32$ otherwise. Hence $\rho_{1/10}=(2^{-0.1}+1.5^{0.1})/2=0.98721<1$.

**§2, the level walk.** Agreement of $j$ parities is equivalent to $(3^m-1)X+b\equiv0\pmod{2^j}$, by the parity-vector bijection. So the wait at level $m$ is geometric past $v_2(3^m-1)\le2+v_2(m)$.

- A mismatch happens exactly when $b$ is odd, which is known before the direction bit. The direction bit is the fresh Haar bit of $X$, so the embedded walk is simple and symmetric.
- The ballot estimate, weighted by $\sum_{h\le u}(1+v_2(h))\le2u$, gives a truncated excursion length $O(\sqrt n)$.
- The Hölder step is correct. With exponents $5$ and $5/4$, and inputs $\mathbb E\sum_{i<2^{j+1}}R_i^{1/2}\ll2^j$ and $\Pr(T_0\ge2^j)\ll2^{-j/2}$, the bound is $O(2^{j/5}\cdot2^{-2j/5})$, which is summable.
- The absorption path checks out: $(0,1)\to(1,2)\to(1,1)\to(0,0)$. For odd $b>1$ the reduction to magnitude $\le(3b+1)/4<b$ holds; I verified it for every odd $b\le20001$.
- The Foster–Lyapunov and Wald summation is standard.

**Verdict on (4): correct.** Exact enumeration gives $\Pr(D>s)\sqrt{s+1}/(1+h^{1/10})\le1.61$ for $h\le8$, $s\le14$.

**§3, the transfer.** This is the heart of A1, and I find it correct and unconditional.

1. $T^s(Rq+r)=3^{k_s(r)}q+T^sr$ is exact. So the time-$s$ state is constant on each pair (quotient, class).
2. The bound (6) follows from (5) by Hölder: $\#\{x\in S:T^sx\in E\}=\delta X\,\mathbb E[W1_E]\le\delta X\|W\|_m\Pr(E)^{1-1/m}$.
3. For floors $B\le X^{1/2}$, every start stays above $B$ through time $s$. So the event "miss $B$ by $r$" really is a function of $T^sx$. The integer bound (2) then applies with no loss.
4. The key new ingredient is (8): the singular factor $V(r-r')$ has bounded average over two members of the same class. The proof compares the pair $(r,r')$ with $(r+h,r')$. The total-variation cost is the fraction of $a$ whose shift $a+h$ leaves its class, which is exactly counted non-merger by time $s$. That fraction is $O(s^{-2/5})$ by (4), and averaging over $h$ in the expanded truncated product is bounded. Every step checks. An exact computation at $s=12$, $D=2$ gives $\mathbb E[1_{r\ne r'}V]=1.074$.
5. The sieve is the classical Selberg upper-bound sieve at level $D_s=Q^{1/20}$.
   - The densities are $g(p)=m/p$, or $m(p-1)/p^2$ for the two-squares sieve. Only primes $p\nmid\Delta$ with $2m<p\le z$ are sieved.
   - The remainder is $O(D_s^8)$.
   - The truncation to $e\le D_s$ keeps half the mass, by the Markov/Rankin step.
   - The almost-prime variant enumerates the at most $m(k-1)$ small prime factors.

   **No Bombieri–Vinogradov, no growing-modulus Brun–Titchmarsh and no Hardy–Littlewood or prime-tuple input appears.** There is also no hidden $\log X$ loss. The factor $\delta^{-m}$ is cancelled exactly by the sieve's $(\ln X)^{-m\alpha}$. The almost-prime $(\ln\ln X)^{m(k-1)}$ factors cancel against $\delta^m$, and repetitions cost only $e^{-0.005s}=X^{-c}$.
6. Shift invariance is never assumed for $S$. Only the residue $r$ is translated, inside the uniform class law; $S$ enters only through the sieve in $q$. That is why primes and sums of two squares need no translation-invariance property.

**Required minor revisions (A1).**

- (a) State in the theorem table that the exponent $0.07219$ depends on input (2) at $c<c_*=0.072194982$. That input is ineffective, being based on the Subspace Theorem. The effective, self-contained exponent is $0.050044$.
- (b) Cite a textbook form of the upper-bound sieve, for example Halberstam–Richert, Theorem 5.7. That lets readers check the uniformity in the coefficients $R\asymp X^{1/4}$ and $a_i<R$.
- (c) In §3.2, write the total-variation comparison explicitly as $\|\mu-\mu\circ\tau_h^{-1}\|$, with $\tau_h(a,b)=(a+h,b)$. As written, "the total variation distance from the pair $(r+h,r')$" is ambiguous.
- (d) The text says "Brun–Titchmarsh bounds the total in a reduced class" but quotes the bound for $\pi(X;q,a)$. Make it clear that it bounds counts up to $X$.

### A2. Polynomial sequences

**§4.1, estimate (9).**

- *Conditioning.* Given the pair sums, the pair contributions are independent. A sum-3 pair has phase difference $(4^{-1}t_i\bmod3^{R_i})/3^{R_i}$, so $\|t_i/3^{R_i}\|\ge1/8$ gives $|\cos|\le\cos(\pi/32)$. Correct.
- *Locating marks.* Marks are located through individual coin flips. That is legitimate, because the mark count is measurable with respect to the pair sums and dominates the count found from the flips.
- *Trial randomization.* I rechecked the four ingredients:
  - the error bound $3^{.55s+W}2^{-s-j-1}\le2^{-.1s}$;
  - the Fourier bound $2^{W+1}\cos(\pi/2^{W+1})^s$;
  - uniformity of $9^{\lfloor H/2\rfloor}$ modulo $2^W$ on the class $1\bmod8$;
  - the fresh bit at position $j-1$, with positions $j\ge5$ because the first five window flips are skipped.

  The pattern $11011$ yields a sum-3 pair at an even-numbered head in both parities. I verified this by hand.
- *Subspace step.* The forms are fixed: coordinates at $\infty$ and $2$, and $Z_1$ with the differences $Z_\nu-Z_{\nu-1}$ at $3$. The number of vectors is bounded by $C_P$. The product is at most $2^{-(1.61-\lambda)r}=2^{-0.025r}\le H^{-0.005}$, with $H\le2^{5r}$. The exclusion of each of the finitely many subspaces is correct: the valuations $v_2(Z_\nu)=a_\nu+s_\nu$ are separated by at least $W\to\infty$, so a fixed relation has a unique term of least valuation. **Degenerate subsums are handled, and ineffectivity enters only the threshold $r_0(P)$, never the dependence on $n$.**
- *The threshold $0.84$.* It is exactly what makes $2\cdot0.84>\lambda$ go through (coverage $1.63r$ against $\lambda r$). It is consistent with $(p-a)/(r-a)>0.90$ in §4.2.

**§4.2–4.3, estimates (11) and (12).** The head/tail convolution with Parseval and the $L^1$-to-$L^2$ step are correct. The rest is consistent:

- precision $p+d\le1.015p$, because $d\le l/200$ and $p\ge l/3$;
- the identity behind (12): mixing of lifts above $3^p$, not merely modulo $3^p$;
- the warning in [R] that mixing only modulo $3^p$ would not suffice, which is right.

**§5, local obstructions.** I tested $n^2$, $n^2+1$, $3n^2+2$, $8n^2+1$, $2n^2+3$ and $6n^2+6n+1$.

- Their images modulo $2^w3^b$ are strongly non-uniform. For example $8n^2+1\equiv1\pmod8$, and $3n^2+2\equiv2\pmod3$.
- **None of this breaks §5.** The 2-adic bias enters only through (13). That bound is a one-sided density bound with slack $2^{2h}$, and $h\asymp\log B$, so the slack is absorbed by choosing $\kappa=a_0/(16D)$.
- The 3-adic residue of $P(n)$ never enters. The state at a cut is $3^jz+\lfloor3^jv\rfloor+e$, with $z=\lfloor3^{k_0}P(n)/2^t\rfloor$, and the division by $2^t$ erases the 3-adic class of $P(n)$. The later ternary restrictions come from the dynamics and are exactly what (12) is built to handle.
- The Weyl estimate in §5.2 needs only a nonzero leading coefficient. It works for reducible and non-squarefree $P$.
- I checked the interpolation lemma and the $2^{2h}$ preimage bound on all six polynomials.

**Required minor revisions (A2).**

- (a) **Edge case in (13).** For $8n^2+1$, $16\mid P'(n)$ for every $n$. So for $h\le v_2(\mathrm{content}\,P')$ the bound "outside $2^h\mid P'(n)$" excludes every residue. Similarly, $2^h\mid P'(n)$ holds for no $n$ when $P=6n^2+6n+1$ and $h\ge2$. Neither breaks the proof, since $h\to\infty$ and $O_F$ absorbs the threshold. But (13) should be stated for $h>v_2(\mathrm{content}(P'))$, with that dependence recorded in $O_P$.
- (b) §5 "builds on" sections of an earlier thin-sequences paper. List exactly which statements are imported and which are reproved here.
- (c) §5.3 and §5.4 are compressed to the point where the constant bookkeeping can only be followed with effort, for example the order of choosing $C_i$, $\delta$, $A$ and $\kappa$. Expand them into a lemma chain.
- (d) State clearly that $c_P$ is ineffective.

### A3. Short intervals — BLOCKING GAP

**Broken step: §6.2, the paragraph after (19), "[Bondareva, Luchin and Salikhov, Theorem 1] gives $\|q\lambda\|\gg q^{-\beta}$, $\beta=4.116201$, by taking the constant coefficient zero and dividing by $\ln 2$."**

The cited result is the irrationality measure $\mu(\ln3)\le5.116201$. Chebyshevskii Sbornik 19(1), 2018, is titled for the irrationality measure of $\ln3$, and the standard tables list it that way. It bounds the inhomogeneous form $|q\ln3-p|$, which involves the two numbers $1$ and $\ln3$ only. The estimate needed is the homogeneous form $|q\ln3-p\ln2|$, that is, $\|q\log_23\|$. The number $\ln2$ never appears in the theorem, so there is no "constant coefficient" to set to zero.

**So the value $\beta=4.116201$, and with it the exponent $1/(2\beta)=0.12147$ in the abstract, the table and the [C] line, is unsupported.** Numerically, $\|q\lambda\|q^{\beta}\ge0.415$ over the first 30 continued-fraction convergents of $\log_23$. That is consistent with the claimed bound but proves nothing.

**What survives:**

- The **denominator criterion** (19): $q\gg a$ for some $q\le\sqrt t$ with $|q\lambda-p|\le1/R$ gives the bound $B^{-c}$.
- The proof of (19). I checked the clock-averaging count $O((1+R/q)(1+q\Delta))=O(R/a)$, the per-integer weight $O(2^{-j}R^{-1})$, the Gaussian strip summation and the recursion (18), which uses (12) with $d=1$.
- The **relative-floor row**: $B X/H$ for every translate.
- The **almost-every-location statement**.
- The translated argument uses the **nested-horizon** search, with $H_i=2+(J+1)H_{i+1}$ in (3) and in the appendix. It does not use the refuted two-unit lookahead.

**Repair.** Replace $\beta$ by any exponent valid for $\|q\log_23\|$. The manuscript's own fallback, $\|q\lambda\|\ge(2-\lambda)q^{-9}$, which is imported from the integer paper and only finitely checked in the replay, gives $H\gg X/(\log X)^{1/18}$. A published homogeneous linear-form measure in $\ln2,\ln3$ would give an intermediate exponent, but it must be cited precisely. The row in the results table and §6.2 must be corrected before certification.

---

## Manuscript B

### B1. Coalescence law

- The $(s,b)$ chain is the same table as in A §2, verified above; the $c=\pm1$ conjugation is correct. The table's first-meeting masses $0,0,1/8$ at $d=1$ are confirmed.
- I recomputed the survival numerators $S_1(a)\cdot2^a$ for $a=1,\dots,14$ exactly: $2,4,7,13,24,46,89,174,342,673,1327,2620,5180,10254$. They match the manuscript.
- **$p_{\rm eq}(d)=1$** follows from (1). The constants are generous, and the finite absorption path, using the word order $01$/$10$ for odd $b$, is valid.
- **Constant $2A(d)/\sqrt{\pi n}$.** The absolute level is a martingale away from zero, and every departure from zero adds exactly one. So $A(d)=\lim\mathbb E|K_n(x+d)-K_n(x)|$ equals the expected number of departures, by optional stopping on a nonnegative martingale. The survival of one excursion is $\Pr(>j\text{ jumps})\sim\sqrt{2/(\pi j)}$ with $j\approx n/2$, which gives $2/\sqrt{\pi n}$. The Tauberian step via $\mathbb E(B\wedge n)\sim4A\sqrt{n/\pi}$ and monotone differences is correct.
- The only delicate input is the jump-rate law (2): the mismatch rate is $\tfrac12$ while the levels are spread out. The occupation and collision argument (affine graphs at levels $s\ne s'$ meet in at most $2^{\min(l,2+\nu_2(s-s'))}$ points) is sound in outline. A fixed-seed Monte Carlo gives rate $0.5046$ over $79204$ positive-gap steps.
- **Hausdorff dimension $1$.** The masses $2^{-l}s_l$ of the killed level martingale form a consistent atomless measure on never-absorbed paths, with ball masses $\le(l+1)2^{-l}$. The mass distribution principle then gives dimension $\ge\alpha$ for every $\alpha<1$. Correct.
- **$3x-1$ boundary.** Distinct basins imply that no balanced meeting ever occurs. So the upper density is at most $S_1(n)+2^n/X\to0$. Correct.
- Finite data are consistent with slow decay. The distinct-basin fraction is $0.4236$ at $10^4$ and $0.4020$ at $10^5$ (both recomputed here), and $0.3772$ at $10^6$; the last value matches the off-diagonal sum of the manuscript's basin table.

**Required minor revisions (B1).**

- (a) Expand (2) into a full lemma, with the order of limits $n\to\infty$, $l\to\infty$, $\epsilon\to0$ stated explicitly and the uniformity in the intercept spelled out.
- (b) The abstract defines $A(d)$ as a limit of expectations, while §3.2 defines it as expected departures. State their equality as a lemma.

### B2. Synchronizing words and finite runs

**B2.1 Lower bound $(\log_26)\log_2L-O(1)$: correct.**

- Inequality (3) follows from the carry extremes $D_k$ and $2^{a-k}D_k$.
- Inequality (4) uses the input $\equiv-1\pmod{2^j}$, which has $j$ initial odd steps, among any $2^j$ consecutive inputs.
- From these, $k\ge r$ and $a-k\ge(r-1)\log_23-1$.

I recomputed the maximal run length at every depth $a\le20$, using incremental exact arrays. It matches the manuscript's table: $1,1,2,2,3,3,3,5,5,5,6,6,7,7,9,11,12,13,15,23$. So $a_{\min}(L)$ for $L=2,\dots,23$ is $3,5,8,8,11,13,15,15,16,16,17,18,19,19,20,\dots$. That is consistent with the lower bound, and both derived inequalities hold on every exact run with $a\le14$.

**B2.2 Upper bound $k_*\exp(O(\sqrt{\log k_*}))$: correct as an existence argument.**

- The biased law is only a device for proving existence, so its use is legitimate.
- Every other representative's next parity is a fair or biased function of the same bit, because each has odd slope.
- The drift potential $f$, the Chebyshev bound (5) and the merger phase are sound. The merger phase uses the fair law with the likelihood-ratio second moment $(1+\delta^2)^{2^b}\le e^{\delta}$.
- The round count $24b$ is right, since $(2^{-b/8})^{24b}H_0^2=2^{-b^2}$.
- The total depth is at most $2^{b^2+194b+10}$. I checked the requirement $h+D+2<H_0^2$ at the last round: it needs $b>193$, and $b\ge16384$ holds.
- The asymptotic constant is astronomically large, as the manuscript says.

**B2.3 Lower bound on $L_{\rm fin}(X)$: correct given the §6 Lemma, but the Lemma needs separate specialist review.**

- I compared the citation against the source. Tao's $\mathrm{Syrac}(\mathbb Z/3^n\mathbb Z)=\sum_j3^{j}2^{-a_{[1,j+1]}}$ matches $\beta_w$ exactly, and Proposition 1.14, (1.26)–(1.27), is exactly inequality (6). The hypotheses are satisfied.
- The proof structure is internally consistent:
  - the exact prefix-code decomposition $\rho_Q=\sum_wT_w\rho_{Q-s}$;
  - the per-seed transfer through the flat histogram (8), where distinct endpoints in an interval of length $2C_0/W$ are grouped by total exponent into $O(b^{2/3})$ groups;
  - the summable increments $b(b^{-6}+e^{-cb^{1/3}})$;
  - the injective map from endpoints to pairs $(x,j)$;
  - the final count $\#(A\cap[X,32X))\gg X$.

  I did not find a broken step.
- **However, this Lemma asserts positive lower natural density for the set of integers whose $3x+1$ orbit reaches $1$.** Tao's paper records the best published count as Krasikov–Lagarias, $\gg x^{0.84}$. A result of this strength cannot be accepted as an embedded lemma.

The certification of B2 is therefore conditional on these **mandatory revisions:**

- (a) Promote §6 to a standalone theorem with full proofs of (7) and (8) and of the terminal crossing step, including the constants $c_0,c_1$ and the choice of $b_0$ and $N$.
- (b) Discuss its relation to the literature on the inverse tree (Krasikov–Lagarias, Applegate–Lagarias), and explain why the per-seed histogram bound (8) avoids the obstruction those methods face.
- (c) Have it reviewed by a specialist in that area before any public claim.
- (d) The lift in §7 and the upper bound $L_{\rm fin}\ll X/\log X$ are correct and independent of (a)–(c). The pigeonhole on $k\lambda\bmod1$ gives $|T^t v-v|\ll Y/l$ inside one run, which contradicts $\tau(v)=t+\tau(T^tv)$.

---

## Verification record

**Independent script.** A standalone script `verify.py` uses only the standard library. It ran in 4.6 s under a 240000 KiB virtual-memory limit and a 12-second timeout, and **29 of 29 checks passed**. It covers:

- the A §2 table against $T$, the bound $Z'\le LZ+1$, $\rho_{1/10}$ and $\rho_{1/2}$, the absorption reduction, and exact tails for (4);
- the A §3 average (8) and the repetition mass;
- the A §5 image fractions and preimage bounds for six polynomials;
- the A §6 rational enclosure $0.12147<1/(2\beta)<0.12148$, plus an empirical, non-proof convergent check;
- the B §8 survival numerators, maximal-run table and $a_{\min}(L)$;
- the B §4 inequalities on exact runs;
- pair counts for $3x+1$ and $3x-1$ up to $10^5$;
- a fixed-seed Monte Carlo of the B §3.2 jump rate.

**Author's replay.** The author's replay also completes with 0 errors when run on a copy.

**Summary of required actions.**

- **A3 must be corrected.** Replace $\beta=4.116201$ with an exponent supported by a correctly cited homogeneous linear-form bound for $\ln2,\ln3$, or fall back to $1/18$.
- **A1, A2 and B1** need expository and dependency revisions only.
- **B2** is certified as written, but the positive-density lemma underlying the $L_{\rm fin}$ lower bound must be separated out and independently reviewed before it is relied upon.
