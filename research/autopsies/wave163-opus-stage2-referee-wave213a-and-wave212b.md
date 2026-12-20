# Stage-2 Referee Report

**Manuscript A.** *Almost-bounded Collatz orbits in natural density*: an effective power-saving tail bound $N(X,B;r)\le C_0XB^{-c}$, the natural-density-one corollary for every $f(n)\to\infty$, a refutation of a predecessor's lookahead step, and a nested-interval repair recovering $c=0.07219$.

**Manuscript B.** *Excursion peaks of the shortcut Collatz map*, Part II of a combined report: the exact $3$-adic collision-energy rate, critical excess, a tilted Fourier obstruction, the Mersenne surplus, the quadratic-peak exponent $0.356411$, and the long-clock first-drop exponent $0.92776547$.

The audit was hostile and line by line on every step named in the commission. Each specific numerical and finite-arithmetic assertion listed there was independently recomputed by a new standalone script. It runs 72 checks in 3.3 s under a 240000 KiB virtual-memory limit and a 12 s timeout, and all 72 pass. No repository file was modified.

---

## 0. Verdicts

| Claim | Verdict | One-line reason |
|---|---|---|
| **A1** (§3: clock-sensitive ternary mixing (2), clock-summed discrepancy (3), counting-measure conversion (4)–(5)) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | Every step and constant checked. Conditioning on pair sums is legitimate and every mark is $\mathcal D$-measurable. The passage to integer octaves is an exact bijection with no logarithmic weighting. One error exponent in §3.3 is misstated but harmless. |
| **A2** (§4: effective $c=0.050044$, uniform finite clock, corollary for arbitrary $f$; §5: existence of $F_1(B)$, audit of the formal inputs) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The stage, record and first-failure counting is correct, and the explicit constants verify. The corollary is correct with no monotonicity needed. The renewal-flux existence proof for $F_1(B)$ is correct but terse. |
| **A3** (§§6–7: counterexample to the predecessor's lookahead, nested-interval repair to $c=0.07219$; §10 formalization blueprint) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The 6014-bit counterexample was independently reconstructed and confirmed, with a loss of $3.78$ bits against an allowance of $1$. The nested horizons $H_i$ provably keep every search inside a protected window. The certificate $\mathcal F\le .927805017263827$ was reproduced **exactly**: $P_3$ and $\sum t_4$ match to the last digit. The blueprint has small omissions. |
| **B1** (identity (2), collision-energy rate, critical excess, support exponent, tilted Fourier obstruction) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | Identity (2) and the rank bound were verified exactly for every slice with $t\le16$. Every printed slice statistic was reproduced. The lower- and upper-bound arguments are correct. The restriction lemma behind the critical excess needs to be written out. |
| **B2** (Mersenne surplus, $0.356411$ quadratic-peak bound, $0.49144495$ horizon, the lifted witnesses, **first-drop exponent $<0.92776547$**) | **STAGE-2 REJECTED / BLOCKING GAP FOUND** (confined to the first-drop exponent and its downstream use in §5 eq. (7); **repairable**) | The §7 "rectangular estimate for long clocks" uses the same two-unit lookahead that Manuscript A §7.1 refutes. Its asserted invariant $u_i-\eta\le u_{i+1}$ is false, as the replayed counterexample shows. Importing Manuscript A's nested lookahead repairs it without changing the exponent, since the certificate value and the negative height coefficient are verified below. The Mersenne lift, the witnesses, $0.49144495$ and $0.356411$ are certified, subject to a misprinted side condition in (12). |

---

## 1. Scope and method

* **By hand.** All of Manuscript A §§1, 3, 4, 5.1, 7, together with the bookkeeping of §6.1–6.3, the separation-lemma product exponent and the Hölder/transposition step. All of Manuscript B §§2, 3, 4, the proof of (11)–(13) in §6, and §7's search and partition step.
* **By computation.** See §8, which lists all 72 checks.
* **Not independently redone.**
  * The rational $S$-adic Subspace Theorem (Schlickewei, as cited) is accepted as the external input it is.
  * Lean kernel replays were not re-run. I confirmed only that all twelve cited declarations exist under the stated namespaces, and that the three checked source files have the SHA-256 prefixes recorded in the companion audit (`9932b904…`, `ac0a7492…`, `3fa9386b…`).
  * The optimisation tables for the older two-piece schedule (Manuscript A §8; Manuscript B §7 rows $C\le1740$) and the cycle census were not re-audited. They are outside the commissioned claims.

---

## 2. Claim A1: Section 3

### 2.1 Conditioning on pair sums $\mathcal D$

* **Splits are independent and uniform.** Given $G_{2i+1}+G_{2i+2}=\sigma$, $\Pr(G_{2i+1}=a)\propto 2^{-a}2^{-(\sigma-a)}$ is constant in $a\in[1,\sigma-1]$. Distinct pairs are independent. **Correct.**
* **Phase difference of a sum-3 pair.** The pair contributes $t3^{2i}2^{-A_{2i}}(2^{-g}+3\cdot2^{-3})$ with $g\in\{1,2\}$. Only the first term varies, so the two phases differ by $t'\cdot4^{-1}\in\mathbb Z/3^{r'}$, where $t'=t2^{-A_{2i}}\bmod 3^{r'}$. Here $A_{2i}$ is a sum of earlier pair sums, so **$t'$ is $\mathcal D$-measurable**.
* **Circular distance.** If the circular distance of $4^{-1}t'/3^{r'}$ were $<\eta/4$, multiplying by 4 would give $\|t'/3^{r'}\|<\eta$, contradicting the mark. Then $|\cos\pi\delta|\le 1-2\delta^2\le e^{-\eta^2/8}$; the chord bound was checked on a grid.
* **Factorisation.** $|\mathbb E(\chi\mid\mathcal D)|$ is the product of the pair factors and every factor is $\le1$. **Correct.**
* **The pattern-count event is not $\mathcal D$-measurable, and this is harmless.** It is only a device to lower-bound the probability of the $\mathcal D$-measurable event "at least $W/1000$ marked pairs in the window". It is computed in a coupled realisation. The expected-product bound uses only $\mathcal D$-measurable factors. **Correct.**
* **Joint coefficient.** Because $A_b$ is $\mathcal D$-measurable, $|\mathbb E[\mathbf1_{A_b=w}\chi]|\le\mathbb E[\mathbf1_{A_b=w}|\mathbb E(\chi\mid\mathcal D)|]$. Summed over $w$ this is $\le$ (2). This is the decisive "joint coefficient" observation. The remark that the normalised conditional coefficient is $1$ at $w=b$ is also correct.

### 2.2 Constants in §3.1

All verified (§8 rows A3.1).

* **Clock deviation.** $4a-s-W\ge r'/10$ holds because $s<\log_2 3\,r'<1.585r'$ and $4a\ge1.8r'-4$, with $W\ll R$. Chebyshev with $\operatorname{Var}T_a=4a$ gives $400a/r'^2\le180/r'$; the computed maximum is exactly $180$.
* **Pattern count.** $\mu=\lfloor W/5\rfloor/32$ and $\mu/(\mu-W/500)^2\le 346/W<410/W$.
* **Hit probability.** $\Pr(T_i=n)=2^{-n}\binom{n-1}{2i-1}\le n^{-1/2}$. This and the inductive bound $\binom{2m}m4^{-m}\le(m+1)^{-1/2}$ were checked exactly for $n<1500$ and $m<1200$. The induction step reduces to $(2m+1)^2(m+2)\le4(m+1)^3$, which holds.
* **Window location.** "Inside" gives $i\le .27s$, hence $9^i2^{-s}\le2^{-0.144s}\le\eta$.
* **The $z$-congruence.** It is correct with $u=t'/2^s$ odd. $z$ is odd, so $z=0$ is impossible, and for $j\le3$ the bound $|z|\le9\eta<1$ forces a contradiction.
* **Order of 9.** $\operatorname{ord}_{2^j}9=2^{j-3}$ was checked for $4\le j\le60$.
* **Admissible fraction.** Brute force over $4\le j\le14$, five odd multipliers and 12 values of $\eta$ gives a worst admissible fraction of $8\eta\le32\eta$, and zero whenever $\eta(2^j+1)<1$.
* **Per-time bound.** $2^{-400P}+32\eta(2^{200P}+2/\sqrt n)+2^W/\sqrt S$ is dominated by $2^{5-300P}<2^{-280P}$, for $P=1$ and for $P=10^6$.
* **Marks.** $\eta^2W/8000=2^{500P}/8000>2^{480P}$.
* **Short trial.** A small frequency divisible by 8 divides literally, and its relative size grows by $9/8$, which only helps. Otherwise the next relative size is $\ge(1-9\eta)/8>\eta$. The cost bound $4^{-(S+2)}\eta^2/16\ge2^{-3S}$ needs $S\ge1000P+8$, which holds trivially.
* **Pair budget.** $2^{5S}(S+2)\le r/100$ since $r\ge R=2^{10S}$, and $.01r+.45r<\lfloor15r/32\rfloor$.
* **Induction.** The step gives $2^{-150P}(16R/r)^{35P}\le(R/r)^{35P}$ because $16^{35P}=2^{140P}<2^{150P}$.

### 2.3 Claim (3)

* **Clock tails.** The Chernoff factors at $z=11/10$ and $z=9/10$ are $0.99103$ and $0.98904$, both $<199/200$.
* **Head density.** Injectivity of $v\mapsto2^vY_a$ at a fixed clock is the Böhm–Sontacchi peeling: subtract $3^{a-1}$, then the $2$-adic valuation is the last gap. This gives the supremum $b^{4P}+3^{b+1}2^{-v}\le b^{4P}+1$, using $v\ge1.8a\ge1.65b>\log_23\,(b+1)$, and hence the normalised $L^2$ norm $\le2b^{2P}$.
* **Tail multiplier.** Subtracting the lift average leaves exactly the unit frequencies. There the tail character has conductor $3^{l+1}$ with a unit frequency, so (2) applies at a *fixed tail clock* by the joint-coefficient remark. The bound is $(R/(l+1))^{35P}\le b^{-20P}$ for $b\ge R^3$.
* **Totals.** Parseval, $9b^2$ clock pairs and twice the omitted mass give the displayed sum $\le b^{-3P}$. **Correct.**

### 2.4 Conversion to counts, (4) and (5)

* **No $dx/x$ weighting is used.** $f_r(t)$ is the normalised count of odd integers in the real interval $[2^t,2^{t+1})$. The cell identity follows from three facts:
  * $v=Qx+Y$ is a bijection between pairs (start $x$, word) and pairs (endpoint $v$, word) satisfying $v\equiv Y+Qa\pmod{3^{b+1}}$ and $v\in QI_t+Y$.
  * Backward integrality reduces prefix by prefix.
  * Every reversed vertex $(2^ev-1)/3$ is automatically odd, because $2^ev-1$ is odd for $e\ge1$.

  The weight per endpoint is exactly $\frac{2}{QX}h_w(v-Qa)$.
* **Lift replacement.** Replacing $h_w$ by $\bar h_w$ over complete periods of length $2\cdot3^{b+1}$ costs a factor $1+O(2^{w-t})$ times $\|h_w-\bar h_w\|_1$, so at most twice (3). The result is independent of $a$ because $Q\equiv0\pmod{3^b}$.
* **Divisibility and clock boundaries do not leak.**
  * Words with $w>3b$ have mass $\le e^{-b/200}$ by exact equidistribution of parity words over a period.
  * Every shortcut height before the clock is $\ge2^{t-3b}>B$.
  * The remaining test uses the exact budget $r-w$.
* **Non-integer octave boundaries.** Endpoint rounding costs $O(2^{-t})$, and the real translation $0\le Y\le2^b$ costs at most $(2^{b+1}+2)$ endpoints per word.
* **One-gap renewal (5).** It is exact: gap $e$ maps the odd starts bijectively onto the odd class $2^ev\equiv1\pmod 3$ in the octave scaled by $3/2^e$ and shifted by $2^{-e}$, with weight $2^{-e}$.

**Minor revisions for A1.**

1. In §3.3 the word count $\binom{3b}{b}\le2^{3b}$ times $(2^{b+1}+2)$ endpoints times $6/X$ is $O(2^{4b-t})$, not the stated $O(2^{3b-t})$. The later allowance $10^3\cdot2^{5b-t}$ absorbs it. State the correct exponent once.
2. Write "$t'\cdot4^{-1}$ in $\mathbb Z/3^{r'}$" rather than "$t'/4$".
3. State explicitly in (2) that $A_b$, and hence every clock indicator, is $\mathcal D$-measurable. This is the step that converts (2) into the joint, clock-summed coefficient bound used in (3).

---

## 3. Claim A2: Sections 4 and 5

### 3.1 Stages, records, failures

* **Offset at records (8).** The offset satisfies $0\le e_i\le i/2$ at slope records, by suffix-ratio monotonicity. It was checked exactly with integer arithmetic for all odd $x<2000$ and $i<120$.
* **Stage success.** A success is a new global slope record, by first passage below $-\epsilon m$ together with induction over stages. The landing bound $2^{(1-\epsilon)m+1}+\lceil Cm\rceil/2\le2^{(1-\epsilon/2)m}$ holds for $m\ge10^8$.
* **Inverse count (9).**
  * At the failed start $y=Qx+e$, $y>B\ge2H$ gives $Q\ge y/(4X)$.
  * The candidate interval has $\le1+2HX/y$ integers. This is $\le4HX/y$ because $y\le x+H/2<2HX$ at a record; that justification is implicit in the text.
  * There are $(H+1)^2$ clock pairs, and the dyadic reciprocal sum is bounded by (7).

  The deduction $f_r(t)\le32H^3A\frac{2^d}{1-2^{-d}}B^{-d}$ is **correct**. Only the two elapsed clocks are multiplied in, never an inverse tree.
* **(7) at $C=1$.** It is the exact word-to-residue bijection plus the binomial tail $\le2^{mH_2(v)}$, checked exactly for $m<200$.

### 3.2 Uniform finite-clock transfer (10)

* **Central event.** Iterating (5) $m=\lfloor t/4\rfloor$ times with subprobability weights, the central event $A_m\in[1.8m,2.2m]$ lands at $t'\in[.846t,.946t]\subset[.6t,.98t]$.
* **Budget.** The remaining budget is $\ge K_0(t+1)-.55t\ge K_0(t'+1)$.
* **Validity of (5).** Every intermediate argument is $\ge .4t\ge .4L$, so $B\le2^{s/4}$ and $s\ge R^5$ hold throughout.
* **Error sum.** Summed backwards it is $\le L^{2-P}/(1-.98^{P-2})$.
* **Explicit case.**
  * $3\xi=3\cdot10^{-7}<d-c=4\cdot10^{-7}$ and $(P-3)\xi=0.0999997>c$.
  * $32H^3\cdot100\le2^{100}L^3$ with $H\le4\cdot10^7L$.
  * $2^{1/25}>51/50$.
  * $1-h\in(.050044472811669,\ .050044472811670)$, computed to 60 digits as $0.0500444728116693\ldots$.
  * $1-H_2((1-10^{-7})/\lambda)=0.05004442400\ldots>.0500444$.

  **All verified.** For $C=1$ the time bound $H=2(t+1)/\epsilon$ is correct, because $\sum_k m_k\le(t+1)/(1-(1-\epsilon/2))$ already includes the failed stage. The text should say this rather than "no rounding".

### 3.3 Corollary and raw clock

* **Corollary.** $\#\{n\le X:M(n)>f(n)\}\le n_B+N(X,B)$, because $M(n)>f(n)\ge B$ forces every shortcut iterate above $B$, and shortcut iterates are a subset of raw iterates.
* **Limit order.** Take $\limsup_X$ at fixed $B$, then let $B\to\infty$. No monotonicity of $f$ is needed. **Correct.**
* **Raw clock.** The $O(\log(2n))$ raw clock follows from (1) applied on dyadic blocks with $r=K\log_2(2X)$ and at most $2r$ raw steps per shortcut witness. **Correct.**

### 3.4 Existence of $F_1(B)$ (§5.1)

* **Translation invariance.** The integer-shift estimate uses unimodality of $P_m(w)=2^{-w}\binom{w-1}{m-1}$ and is correct. Irrationality of $\lambda$ plus a finite net of combinations $j\lambda+k$, together with the endpoint modulus $|f(t+v)-f(t)|\ll|v|+2^{-t}$, gives vanishing bounded-shift differences.
* **Renewal flux.** For $J(t)=\mathbb E\int_{t+\lambda-G}^{t}f$ we have $J(t+\delta)-J(t)=\int_t^{t+\delta}(f-\mathbb E f(\cdot+\lambda-G))=O(t^{-A})$, so $J$ converges. Also $J(t)-\gamma f(t)\to0$ with $\gamma=\mathbb E G-\lambda=2-\lambda$. Hence $f(t)$ converges.
* **Octave summation.** Summing octaves and stripping powers of two is correct.

**Correct but terse.** The "integrable domination" step should display the bound $\mathbb E[(G+1)\sup_{|v|\le G+1}|f(t-v)-f(t)|]$ explicitly.

### 3.5 Audit of the formal and earlier inputs (§§2, 5.2, 5.3, 10)

* **Declarations.** All cited declarations exist in the stated modules and namespaces. The source hashes match the recorded kernel audit, whose recorded axiom closure is `propext`, `Quot.sound` and `Classical.choice`. The kernel was not re-run here.
* **Orientation.** The interface of `common_short_cylinder_minorant` (14) and its use in §5.2 are consistent with the recursion $Y(e{::}w)=2^{-e}(1+3Y(w))$, and the submeasure is on pushed-forward pairs.
* **Positivity.** The positivity construction in §5.3 is a lower bound only and is never inverted, as the manuscript says.
* **Refutations.** I agree with them: power bound $\not\Rightarrow$ positive density; logarithmic density one $\not\Rightarrow$ natural density, via the sets $[2^{j^3},2^{j^3+j}]$.

**Minor revisions for A2.**

1. Justify $H=2(t+1)/\epsilon$ in the explicit case through the geometric sum.
2. Add the one-line reason that $y<2HX$ in (9).
3. Display the domination bound in §5.1.
4. The external priority statements (Tao's remarks, the 2026 natural-density release) were not verified by this referee. They do not affect correctness.

---

## 4. Claim A3: Sections 6, 7 and 10

### 4.1 The counterexample to the predecessor's lookahead

The predecessor's step reads: test the next $2n$ clocks from a candidate, move to the minimum on failure, and assert $u_{i+1}\ge u_i-\eta+o(1)$. I reconstructed it independently at $n=1000$.

* **The word.** The word is $1^{10}$, followed by the ceiling word $\lceil t/\lambda\rceil$ for 2000 letters (built exactly with $3^k\ge2^t$ comparisons), then $0^4$, then 4000 further ceiling letters, for a total length of **6014**.
* **The lift.** The lift $x_0=-F\,3^{-w}\bmod2^{6014}$ is a 6014-bit positive integer that realises all 6014 parities. Its drift is nonnegative at every time, checked exactly.
* **The search.** Simulating the old search with block $n/100$, window $2n$ and allowance $\eta n=1$ gives starts $0\to10\to\mathbf{2014}$, so the old minimising time is 2014.
* **The failure.** The loss is $b_{10}-b_{2014}=3.777$ bits against an allowance of $1$. The violating minimum at 2014 lies beyond the window protected at 10, which ends at 2010.

**The refutation is confirmed.** Bounding the number of failed searches does not bound the size of a single drop. A drop beyond the protected window can be as large as the current height, because the only global constraint is $b\ge-\eta n$. The damage is therefore not limited to the $O(\eta)$ slack: weights $l+\Delta_i$ can become negative and backward zero-propagation, which needs $u_{i+1}>u_i-l$, fails.

### 4.2 The nested-interval repair

Set $J=\lceil2/\eta\rceil+3$, $H_{M+1}=2$ and $H_i=2+(J+1)H_{i+1}$.

* **Containment.** From block start $s_i$, the data block, at most $J$ tests and the accepted window together occupy $\le l+(J+1)H_{i+1}\le H_i$. So **every test lies inside the interval where the invariant gives drift $\ge u_i-\eta$.**
* **Termination.** Each failure drops by $>\eta n$. The available drop is $\le((\lambda-1)l+\eta)n$. Hence there are $<(\lambda-1)l/\eta+2<J$ failures, and some test is accepted.
* **Properties at the accepted start $p$.** By induction over moves, $b\ge b(p)$ on $[\text{data end},p]$, so $u_{i+1}$ is the gap minimum. Also $u_{i+1}\ge u_i-\eta$, because $p$ lies in the protected window. The invariant passes to block $i+1$ with horizon $H_{i+1}$.
* **Guard.** The guard has horizon $2>g=\tfrac34(1+z)+2\sigma$, since $z\le(\lambda-1)(1+\sigma)$ gives $g\le1.43$.
* **Partition (17).** The weights $l+\Delta_i\in(l-\eta,\lambda l+\eta]$ are positive, the greedy loads differ by $<\sigma/4+\eta$, and the smallest load plus $g$ is $\ge1+z+2\sigma>1+z+\sigma/2$.
* **Constants.** $H_1\approx2(J+1)^M$ is astronomically large but fixed before $n\to\infty$. It enters only as the clock constant $C=H_1$ and $\epsilon=\eta$ in (7). The frozen classes number $n^{O_M(1)}$.

**The repair closes the gap.**

**Separation lemma and moment bound, structural check.**

* **Product exponent.** I recomputed the exponent at $\{\infty,2,3\}$: $1-\sum_b(s_{j_b}+l_{j_b}-s_{i_b})+\sum_bu_{i_b}-\sum_{b>1}d_{i_b-1}$, using $3^{K_{i_b}}=2^{n(u_{i_b}+s_{i_b})}$. The telescoping and covering steps then give (16).
* **Hölder and transposition (§6.3).** The step is correct even though the unit multipliers differ by row *and* by copy. The first Hölder is over copies, so each self-coincidence carries only row-specific units and the translations cancel. The second Hölder is over rows of the transposed difference array.
* **Exponent (20).** The derivation from (19), with $\lambda w-nl=n(v_i-u_i)$ and $\sum(v_i-u_i)\ge z$, is correct.

**Certificate reproduced exactly.** For $m=11$, $q=157/250$, $k=3$, $j=4$:

* $P_3=17975924924906859$ (matches);
* $\sum_{a,b}t_4=555773465815258$ (matches; computed exactly with limb-split FFT correlation and the identity $\sum S=(\sum b_x)^3$);
* the certified $\mathcal F_{\rm up}=0.927805017263826\le.927805017263827$, against the true unrounded value $0.9277992307$;
* $A_q=0.4766434142>.4766434$ and $h/2=0.4749777636<.475$, so the height coefficient is $-0.00166<0$.

With $d=.072194$, $c=.07219$, $\xi=1/2\,000\,000$ and $P=150000$, both $3\xi<d-c$ and $(P-3)\xi>c$ hold. **The claim $c=0.07219$, and every $c<1-0.927805018$, uniformly for $r\ge K'\log_2(2X)$ with an ineffective $K'$, $C_0$, is established**, conditional only on the cited Subspace Theorem.

*Observation (optional improvement).* Manuscript B's parameter $q=0.62758$ certifies $\mathcal F_{\rm up}=0.9277654695<0.92776547$ (§7 below), with the height coefficient still negative ($-2.96\cdot10^{-5}$). Manuscript A could therefore state every $c<0.0722345$.

### 4.3 The formalization blueprint (§10)

The roadmap is sound and correctly separates three things:

* the qualitative theorem, for which a shortcut via `simultaneous_growing_modulus_coalescence` exists;
* the effective exponent;
* the Subspace-dependent exponent, which is conditional unless the theorem is formalised.

Missing or under-specified obligations:

1. No named lemma for the parameterized mixing estimate (2) and (3) with explicit $(R/r)^{35P}$. The blueprint says only "explicit numerals require §3".
2. No large-deviation lemma for geometric clocks ($\Pr(A_j\notin[1.8j,2.2j])\le2(199/200)^j$), which is used in (3), (4), (10) and §5.1.
3. No lemma for the record-offset bound (8) as a standalone statement. It is merged into item 2.
4. No lemma for the period-exact equidistribution of length-$(3b{+}1)$ parity words within a fixed class modulo 3. It is used in §3.3, and the existing bijection lemma covers it only after an extra lift argument.
5. The nested-lookahead selection is named (`nestedObservations`), but its two invariants should be stated as separate obligations: containment in the protected window, and minimality over the gap.
6. The Subspace Theorem is not in Mathlib. The blueprint correctly flags that treating it as a hypothesis makes the $0.07219$ result conditional.

**Minor revisions for A3.**

1. In (16) the hypothesis "$d_i,u_{i+1}\ge u_i+\Delta_i$" is tautological in the $u$-component once §6.2 defines $\Delta_i=u_{i+1}-u_i$. State (16) with an independent $\Delta_i$, or state it only for $d_i$.
2. State the failure count $<(\lambda-1)l/\eta+2$ explicitly.
3. Add blueprint items (1)–(5) above.
4. Note explicitly that $H_1$ depends on $\eta$ and $M$, so the clock constant $K'$ is ineffective as well as large.

---

## 5. Claim B1: Section 3 and the tilted Fourier obstruction

* **Identity (2).** On the weight-$k$ slice, $\sum_w Q(w)=\sum_{i=k}^t\binom ti(3^i-2^t)\le4^t$.
  * **Verified exactly for all $1\le t\le16$ and $0\le k\le t$.**
  * The Bernoulli($3/4$)$\to$Bernoulli($1/2$) proof is correct: $4^t[\Pr_{3/4}(\ge k)-\Pr_{1/2}(\ge k)]$ equals the right side.
  * The bound $\le4^t$ is immediate from $\sum_{i\ge k}\binom ti3^i\le4^t$.
* **Rank bound.** $B\le E_2\le B+2\sum E$: the scores are distinct on the slice and the class-mates' $E$ values differ by integers. **Verified exactly for all $t\le16$.**
* **Upper bounds.**
  * For $k/t\ge3/4+\epsilon$ the symmetric-mean bound is Maclaurin's inequality, $e_i/\binom ti\le(e_1/t)^i=(1-2k/3t)^i$, giving $E_2=O_\epsilon(B)$.
  * At $k=3t/4+O(1)$, $\sum E/B\asymp\sqrt t$, because the Bernoulli($3/4$) point mass is $\asymp t^{-1/2}$. Hence $E_2\ll\sqrt tB$.
* **Lower bound for $u<p<3/4$.** With the cut at $i=3t-4k$ the suffix slope is exactly $3/4$. A shared suffix of weight $a$ multiplies prefix differences by $3^a$, and Cauchy–Schwarz then gives the exponent $2t-\lambda k$, using $H(3/4)=2-3\lambda/4$. Combined with $2-\lambda p-H(p)=D(p\Vert3/4)$, verified numerically to $10^{-40}$ at 99 points, this gives the two-regime limit. **Correct.**
* **Critical excess $t^{1/4}B\ll E_2\ll t^{1/2}B$.**
  * Each term $(i,j)$ contributes $\asymp B/i$.
  * There are $\asymp\sqrt i$ values of $j$ for each $i\in[\sqrt t,2\sqrt t]$, so the total is $\asymp B\,t^{1/4}$.
  * The terms are disjoint because the cut is the unique strict drift minimum of both words.

  **Correct in outline.** The step "each restriction retains a fixed positive fraction uniformly" is a ladder-height bound for sampling without replacement. The exponential-moment-plus-Maclaurin sketch does prove it, but it should be written as a lemma with the uniformity in $j=i/2+O(\sqrt i)$ explicit. Numerically, $E_2/B$ at $k=3t/4$ is $1.43,1.56,1.63,1.68$ for $t=8,12,16,20$: increasing, but too small to separate $t^{1/4}$ from $t^{1/2}$.
* **Support exponent $H(p)$.** The rotation (cycle) lemma, $E\le t/3$ and multiplicity $\le1+t/3$ give it. **Correct.**
* **Printed slices and refutation.** $(16,12)$: $(B,\text{support},E_2)=(1820,1356,2968)$. The rows $(17,13)$, $(16,13)$, $(18,13)$ reproduce, including the maximum fibre. At $(p,k,t)=(.65,9,14)$, $L=38$, the mean $2002\cdot38/19683>3$ and there are **zero hits**. All reproduced.
* **Tilted Fourier obstruction, $2/3<p<1$.**
  * $\theta$ exists iff $p>u$.
  * $E(1^jv)=1+(2/3)^j(E(v)-1)$.
  * The Fejér kernel is nonnegative, so restricting to the conditioned event lower-bounds the *full-law* Fejér sum. The coefficient obtained is therefore of $\mu_k$ itself.
  * The lifting inequality $U_{k-1}\le\frac{2-p}{p}U_k$ follows from (4) along the orbit $h,2h,\dots$.
  * At $p=3/4$, $A=4$: $A\log(3p/2)=0.68>1/2$ and the exponent is $-3.2481\ge-13/4$. **Verified.**

**Minor revisions for B1.**

1. Put the slice indicator in the summation of (2).
2. Write out the ladder-height retention lemma behind the critical excess.
3. State that the Fejér argument bounds the coefficient of the unconditioned law $\mu_k$ at frequency $2^th$.

---

## 6. Claim B2: Mersenne surplus, quadratic peak and first drop

### 6.1 Certified components

* **Mersenne lift.**
  * $-7\equiv1\pmod8$, and $9$ generates the order-$2^j$ subgroup $1\bmod8$, so $r$ is unique modulo $2^j$. Lifting was verified for $j\le80$.
  * The first five pairs are $(1,6),(2,14),(3,30),(4,46),(5,110)$, confirmed.
  * $T^{n+3+j}(2^n-1)=(3/2)^j(3^n+7)/8-1$ was **verified by direct iteration for $j=1,\dots,10$** (up to $n\approx4000$).
  * $2^{j+1}\le n<2^{j+2}$ holds. The ratio to $3^nn^{\log_23-1}$ is $\ge0.0577\ge4/81$ in every case.

  **Certified.**
* **Lifted witnesses.** For 56589950111244158233257 (76 bits): $T^{14}x=T^{12}s$, peak $3421016137608217761204320547160943838806741432$ at time 422, 314 odd steps to the peak, first 1 at step 1068, ratio $2.0012603538>2.00126$. The 81-bit and 84-bit witnesses (ratios $1.95277370$ and $1.96336455$) and the seed ratio $2.0123102541$ also reproduce. **Certified.** As the manuscript says, these are not limsup evidence.
* **Binary horizon.** $H((2c-1)/\lambda)=0.4914449513$. **Certified.**
* **Quadratic-peak exponent.** At $p=0.06747$, $s=0.10721$, $q_*=0.03974$: $a=3.7888\ge2\lambda$, $D_*=1.4780$, $b_*=4.5947>fa=1.2254$, $b_*c/\lambda=1.696\ge1/D_*$, and $2b_*/a=2.425\ge1+1/D_*^2=1.458$. The entries of (13) are $0.3564104563$ and $0.3563730257$, both $<0.356411$. **The proof of (13) from (11) was re-derived line by line and is correct.** This includes the zero budget $s-(c/\lambda)(L_0-L)$, the tail tangent, $D\le D_*+V$, and the case $L>D$.
  * *Misprint.* The second condition of (12) is printed as $H(p)+ac/\lambda\ge1$. The tangent argument needs the tangent's value at $q=c/\lambda$, namely $H(p)+a(c/\lambda-p)=-\log_2(1-p)+ac/\lambda\ge1$, which is strictly stronger. It holds at the chosen point: $1.4991\ge1$, against $1.7548$ for the printed form. Correct (12).

### 6.2 Blocking gap: the first-drop exponent $<0.92776547$ (§7, "A rectangular estimate for long clocks")

* **The step.** Manuscript B, §7, paragraph 1: *"From each end seek a new start where the next two time units never go below the starting drift minus $\eta$. On failure move to a minimum in those two units…"*. Paragraph 2 then asserts **"$u_i-\eta\le u_{i+1}$"**.
* **Why it is false.** This is the same two-unit lookahead that Manuscript A §7.1 refutes. The search from the end of block $i$ can leave the window $[s_i,s_i+2]$ protected at the accepted start of block $i$.
* **Counterexample.** The replay in §4.1 applies verbatim. With $l=1/100$ and protected length $2$, the starts are $0\to10\to2014$ at $n=1000$, and the loss is $3.78\,\text{bits}>\eta n=1$. The construction scales to every fixed small $l$ with a zero run of length $\approx0.4ln$. Drops of any size up to the current height are possible.
* **Consequences in the proof.**
  * The later claim "conversely zero there propagates backwards by $l-u_i>-u_{i+1}+O(M\eta)$" fails.
  * "Approximate monotonicity" in the charge sum fails.
  * Positivity of the weights $l+u_{i+1}-u_i$ fails.
* **Downstream.** Eq. (7) of §5 ("Apply the sufficiently long non-descent estimate of §7 in its relaxed form") inherits the gap. The line "sufficiently large fixed $C$: $0.92776547$" in the §7 table is unproved as written.
* **Repairability.** The gap is repairable without changing the exponent. Replace the two-unit test by the nested horizons of Manuscript A §7.2 ($H_{M+1}=2$, $H_i=2+(J+1)H_{i+1}$, $J=\lceil2/\eta\rceil+3$, clock constant $K=H_1$). Every remaining ingredient was verified independently:
  * the certified $F_q$ upper bound at $q=0.62758$ is $0.927765469527840\le0.92776547$, against the true value $0.9277608862$;
  * the height coefficient $\tau s_jh-A_q=-0.0000295785$, which is negative and, as printed, $<-0.000029$;
  * the greedy partition is unchanged.

  The constant $K$ becomes $H_1$, which is fixed but much larger.

**Required for B2.**

1. Replace the §7 search by the nested lookahead and restate $K$.
2. Re-derive §5 eq. (7) from the repaired estimate.
3. Correct the second condition of (12).
4. Note that the coefficient margin $2.96\cdot10^{-5}$ is thin. It is still strict, but the order "first $\sigma$, then $M$, then $\eta$" must be stated as absorbing all $O(\sigma)+O_M(\eta)$ errors below it.

---

## 7. Consolidated revision list

| # | Location | Severity | Fix |
|---|---|---|---|
| 1 | B §7 rectangular search (and §5 eq. (7)) | **Blocking (repairable)** | Use nested horizons $H_i$ as in A §7.2; restate $K=H_1$. |
| 2 | B (12), second condition | Minor | Replace with $-\log_2(1-p)+ac/\lambda\ge1$. |
| 3 | A §3.3 endpoint error | Minor | $O(2^{4b-t})$, not $O(2^{3b-t})$. |
| 4 | A (2) | Minor | State $\mathcal D$-measurability of $A_b$; write $t'\cdot4^{-1}$. |
| 5 | A §4.1 explicit $H$ and (9) | Minor | Geometric-sum justification; $y<2HX$. |
| 6 | A §5.1 | Minor | Display the domination bound. |
| 7 | A (16) | Minor | Remove the tautological $u$-hypothesis. |
| 8 | A §10 | Minor | Add obligations for (2)/(3), the clock large-deviation bound, (8), period equidistribution, and the split nested invariants. |
| 9 | B §3 critical excess | Minor | Write out the ladder-height retention lemma. |
| 10 | A §7.3 | Optional | B's $q=0.62758$ certificate allows any $c<0.0722345$. |

---

## 8. Independent verification record

A standalone Python script was used (NumPy for exact limb-split FFT correlations, `fractions` and `decimal` at 60 digits for everything else). It ran under a 240000 KiB virtual-memory limit and a 12 s timeout: **72/72 checks passed in 3.3 s**.

| Group | Checks (all PASS) |
|---|---|
| A §3.1 constants | Per-time bound $<2^{-280P}$ (worst log₂ $=-294$ at $P=1$; $-299999994$ at $P=10^6$); $\eta^2W/8000>2^{480P}$; $16^{35P}<2^{150P}$; short-trial cost; chord bound; Chebyshev $346.02\le410$; $400a/r'\le180$ (max $180.0$); central-binomial bound $m<1200$; $\Pr(T_i=n)\le n^{-1/2}$ for $n<1500$; $\operatorname{ord}_{2^j}9=2^{j-3}$ for $j\le60$; admissible fraction $\le8\eta\le32\eta$ |
| A §3.2 | Chernoff factors $0.99103,\ 0.98904<0.995$ |
| A §4 | $1-h=0.05004447281166936\ldots$ inside the stated enclosure; $1-H_2((1-10^{-7})/\lambda)=0.0500444240>.0500444$; explicit $\xi,P,c$; $2^{100}$ bound; $c=.07219$ parameters; scalar list in §4.3; binomial count; record offsets (8) |
| A §7.1 | 6014-bit word and positive lift realise all parities; drift $\ge0$; old search $0\to10\to2014$; loss $3.777>1$; failure outside window |
| A §7.3 | $P_3=17975924924906859$; $\sum t_4=555773465815258$; $\sum S=(\sum b)^3$; $\mathcal F_{\rm up}=0.927805017263826$; $A_q=0.4766434142$; $h/2=0.4749777636$ |
| B §7 | $q=0.62758$: $\sum S$ identity; $\mathcal F_{\rm up}=0.927765469527840\le0.92776547$; coefficient $-0.0000295785$ |
| B §3 | Identity (2) and rank bound for all $t\le16$; slices $(16,12)$, $(17,13)$, $(16,13)$, $(18,13)$; $(.65,9,14)$ zero hits; $I-g=D(\cdot\Vert3/4)$ |
| B §4 | $A\log(3p/2)>1/2$, exponent $-3.2481\ge-13/4$; $2/3>u$ |
| B §2 | Lifting for $j\le80$; first five $(j,n)$; exact iteration identity for $j\le10$; surplus ratio $\ge4/81$ |
| B §8 | Three lifted witnesses (join, peak, time, odd count, first 1, ratio) |
| B §§5–6 | $0.4914449513$; all side conditions of (12) at $p=.06747$, including the corrected one; (13) entries; improvement over the horizon; $1-.92776547=.07223453$ |

**Final statement.**

* **Manuscript A** survives hostile Stage-2 audit. Its natural-density-one theorem, effective exponent $0.050044$ and repaired Subspace exponent $0.07219$ are established, subject to the minor revisions listed.
* **Manuscript B** survives except for its long-clock first-drop exponent. That exponent rests on the refuted two-unit lookahead and must be repaired by the nested scheme before the claim $<0.92776547$, and the landing estimate (7) that depends on it, can be certified.
