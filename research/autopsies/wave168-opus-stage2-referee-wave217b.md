# Stage-2 Referee Report

**Manuscript.** *Height, range and large valuations in positive tripling cycles* (Test 561): binary-cycle height exponent $1.86719$, sparse-valuation exponent $1.82707$, unrestricted exponent $1.08095$, range bounds $\liminf R>2.60$ (published input) and $\liminf R>3.25$ (preprint input), convergent-signature forcing, exact binary census and barrier constructions.

The audit was hostile and line by line on every step named in the commission. I reproduced every finite certificate independently with a new standalone script, `verify.py`. It contains its own C kernel for the $512^3$ fourth-correlation moment. All 55 checks pass in 3.7 s under a 240000 KiB virtual-memory limit and a 12 s timeout. I also replayed the manuscript's archived bundle from clean sources in a scratch copy. It regenerated all five checksummed outputs with zero errors in 8.3 s. No repository file was modified.

---

## 0. Verdicts

| Claim | Verdict | One-line reason |
|---|---|---|
| **1** (§3.2 interval estimate (10): $X\gg K^{1.86719}$ for binary cycles and the every-rank bound; §3.3 (11): $h=o(K)\Rightarrow X\gg K^{1.82707}$) | **STAGE-2 REJECTED / BLOCKING GAP FOUND** (confined to §3.2 and its downstream uses; **repairable without changing any exponent**) | §3.2 selects its data starts with the **refuted two-unit lookahead**. The invariant $\Delta_i\ge-O(\eta)$ it asserts is false, and I give an explicit counterexample row. The §3.3 sparse bound (11) uses a static minimum-colour selection with no lookahead and is **sound**. The headline binary height bound $X\gg K^{1.86719}$ can be rescued in two lines through the same §3.3 selection. The every-rank, interval and mean statements need the nested-horizon repair. |
| **2** ($X\gg K^{1.08095}$; $\liminf R>2.60$; convergent forcing for $R\le4$; conditional $\liminf R>3.25$ and $R\le4\Rightarrow h\gg K$; the `3M+2` correction) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The 0.925112 forward certificate uses confinement with no lookahead and was reproduced independently. The cited Bondareva–Luchin–Salikhov Theorem 1 **is** a linear form $h_1\ln2+h_2\ln3+h$ with $h$ free. Taking $h=0$ is legitimate, so the $2.60$ bound stands. The preprint input is correctly kept separate. The revisions concern citation wording, margins and one certificate I did not re-derive. |
| **3** (census, controls, zero 3-APs, $\beta(A)$ table, barriers $(246,390)$, $(3672,5820)$) | **STAGE-2 CERTIFIED** | Every spot check reproduces exactly: the cycles, valuations, extrema, prime counts, zero progressions, the $\beta$ curve to nine digits, both barrier cycles with 257- and 2904-bit denominators, and the full bundle replay. |

---

## 1. Claim 1

### 1.1 First check: which lookahead does §3.2 use? It uses the refuted one.

**The step.** §3.2, second paragraph: *"Take the first data piece immediately. After each piece test the next $2n$ steps from its end. If drift falls by more than $\eta n$, move to a minimum on those steps and repeat. Upon success put the next start there. … The total number of failures is at most $((2/\lambda-1)(1+\sigma)+\eta+o(1))/\eta$ … The conditions preceding (7) hold."*

This is, word for word, the two-unit lookahead that an earlier audited manuscript (*Almost-bounded Collatz orbits in natural density*, §7.1) refuted. Its Stage-2 report confirmed that refutation with a 6014-bit counterexample. The same report rejected the long-clock first-drop exponent of the excursion-peak paper for exactly this reason. The repaired search used there has nested horizons $H_{M+1}=2$, $H_i=2+(J+1)H_{i+1}$, $J=\lceil2/\eta\rceil+3$. It does **not** appear in §3.2.

**What §3.2 needs.** The hypotheses stated before (7) include **"Assume also $\Delta_i=u_{i+1}-u_i\ge-O(\eta)$"**. The partition step then asserts that the weights $l+\Delta_i$ "are positive and at most $2l/\lambda$". The backward zero-propagation used to identify a group also needs approximate monotonicity of the start drifts.

**Why the procedure does not give it.** The test accepted at start $s_i$ protects only $[s_i,s_i+2n]$. The test from the piece end $s_i+ln$ reaches $ln$ steps past that window, and every further move goes another $2n$ past it. The failure count does bound the number of moves. It does not bound the size of any single drop. The only global constraint on a row is drift $\ge-\eta n$. So a drop can be as large as all the rise accumulated on earlier pieces, up to $(2/\lambda-1)(1+\sigma)n$.

**Counterexample (verified in `verify.py`, §7).** This uses reverse binary drift with increments $\log_32-1$ for gap 1 and $2\log_32-1$ for gap 2, at $n=1000$, $\eta n=1$, and pieces of $10$ letters. Take the row
$$2^{200}\ \cdot\ (\text{balanced, flat}: t\in[200,2200))\ \cdot\ 1^{141}\ \cdot\ (\text{balanced, flat to }t=8000).$$
Its drift never falls below $0>-\eta n$, so it is an admissible row. Twenty consecutive pieces of twos raise the drift to $52.4$. The start $s_{21}=200$ is accepted, and its protected window ends at $2200$. The test from $210$ sees the run of ones beginning at $2200$ and fails. The search moves to $2210$, fails again and moves to $2342$, where the next test passes. Then
$$\Delta_{21}=u_{22}-u_{21}=-0.0524=-52.4\,\eta,\qquad l+\Delta_{21}=-0.042<0 .$$
Gap words of this kind lift to genuine integer trajectory segments by 2-adic lifting, as in the original refutation. A cycle's rows are constrained only by the global drift bound. So the asserted conditions fail for admissible rows, the greedy partition into classes satisfying (7) is unjustified, and **(10) is unproved as written**.

**Downstream items that inherit the gap.**
- The every-rank bound $1+x_{(r)}-M\gg r^{1.86719}$ (abstract, row 1).
- "$X\le K^{1.86719}$ forces $h\gg K/\log K$" (end of §3.2).
- §5.2: $(18)$ $\Lambda\ll M^{d-1}$, $H\gg KM^{1-d}$, and "$G,B\gg K^{1.86719}$ for binary cycles".
- The binary row $p=1.86719$ used in (17).

**Repairability.**
1. *Headline height bound, a two-line repair.* Run the §3.3 confinement selection on a whole binary cycle in reverse time, with $k=j=m=3$, $g=2/3+2\sigma$ and tilt $t=137/250$. The blocks are coloured by minimum drift bin and the chosen minima have no smaller colour between them. This gives $u_i$ equal up to $O(\eta)$, $z=O(\eta)$, and $v_i-u_i\ge-O(\eta)$. Then the tilt penalty $-A_t(v_i-u_i)$ is $\le O(\eta)$, and the guard has $\ge(\alpha g-O(\eta))n$ twos. Substituting into (9) gives **exactly** $F_*=4d_2/9+C_t+\log_3(e)/9$. I checked this identity numerically (`verify.py`, "repair route"). So $X\gg K^{1/F_*}=K^{1.86719}$ for binary cycles holds by a lookahead-free argument the manuscript already contains. In that route the condition $A_t>4d_2/9$ is not even needed.
2. *Interval, every-rank and mean statements.* These need the nested-horizon search in place of the two-unit test, with clock constant $C=H_1$. The remaining ingredients are certificate $F_*$, the sign of $4d_2/9-A_t$ (margin $0.0033$), the guard length $<2=H_{m+1}$ and the first-drop recursion. All of them are unchanged, so I expect the exponent $0.535563$ to survive. The containment and termination argument must still be written out for reverse odd time, where the maximal rise per step is $2/\lambda-1$.

### 1.2 The sparse bound (11): sound

- **Selection.** Blocks of $3n$ are coloured by the minimum-drift bin of mesh $\eta$. There are $O(1/\eta)$ colours, since in a confined window the drift equals normalized log-height up to $O_b(\log n)/n$. The induction is correct: either the least colour occurs $2m+3$ times, in which case alternate occurrences are taken, or the list splits into at most $2m+3$ sublists on fewer colours. This gives a window of fixed length $\cdot\, n$ that always contains $m+2$ non-adjacent same-colour blocks with no smaller colour between. Each piece of length $\le n$ that starts at a block minimum stays above that minimum: inside its block by minimality, and in the following block because that block lies between two chosen blocks. The extra block protects the guard. **No lookahead is involved.**
- **Inequality (7).** With $m=j$ and one piece per class, $g+l+O(\eta)=1-1/j+2\sigma+(1+\sigma)/j>1+\sigma/2$. Also $g>z=O(\eta)$.
- **Exponent.** For $k=j=3$ and $t=1/2$ there is no tilt, the guard costs $\le2^{gn}$, and $E_i\le14^{ln}$. Then (9) gives $\log_2K\le\frac{2g+l\log_214}{3}\,n=\frac{4+\log_214}{9}\,n$ with $n=\log_3X$. This is (11). The value is $0.5473213908<0.547322$, and $1/0.5473213908=1.8270801$.
- **Exceptional gaps.** Windows with $o(n)$ exceptional gaps form at least half of all windows, by Markov. Their positions and values cost $2^{o(n)}$, because the window's total valuation is $O(n)$. Frozen letters only lose moment saving. The guard bound needs no tilt. The argument is correct, including when the exceptional gaps carry most of the valuation.
- **Count 14.** At $t=1/2$, $e_{3,3}=2\cdot(1/4)^3-2\cdot2^{-9}=14/512$, verified by brute force over $\mathbb Z/3$ with the actual residues $-b2^{-a}$ for $b=1,-1,5,7493$.

### 1.3 The binary certificate $0.535562023$

All values were recomputed independently.
- **Reverse digit law.** It has residues $\{1,2\}$ mod 3, and $e=2(t^3+s^3)^3-t^9-s^9=0.028670013196$, which matches brute force for four offsets.
- **Constants.** $d_2=H_2(\alpha)/\lambda$; $C_t$, $A_t=0.277853>4d_2/9=0.274544$.
- **Exponent.** $F_*=0.5355620232<0.535563$, and $1/F_*=1.8671974$.
- **Tilt bookkeeping.** I re-derived it: the number of twos on a piece is $n[\alpha l+\lambda(v_i-u_i)]$, and dividing by slice probabilities gives $lC_t-A_t(v_i-u_i)$ per $9n$. The coefficient of $z$, $4d_2/9-A_t<0$, is correct.
- **Optimality (remark).** The best admissible tilt is near $t=0.5475$, where $F_*=0.535531$. The chosen $t$ is near-optimal.

### 1.4 Required for Claim 1

1. Replace the §3.2 search by the nested-horizon search and restate $C=H_1$. Alternatively, restrict (10) to what the repaired argument proves.
2. State the binary height bound separately through the §3.3 selection with $t=137/250$.
3. Re-derive the downstream items in §5.2 (eq. (18), $G,B$) and the "$h\gg K/\log K$" corollary from the repaired (10).
4. Cite the earlier refutation explicitly in §3, which currently says it "adapts" the Test 540 argument.

---

## 2. Claim 2

### 2.1 $X\gg K^{1.08095}$ (eq. (12))

- **No lookahead.** The argument uses the §3.3 confinement selection with $k=4$, $j=m=6$, $g=5/6+2\sigma$ and Bernoulli$(3/5)$ in forward shortcut time. $u=1/\lambda>1/2$, so the guard count is $\le2^{gnH_2(u)}$. A tilt toward ones only needs the piece densities of ones to be $\ge u-O(\eta)$, which minimum-selection provides.
- **Re-derived exponent.** $\frac{3gH_2(u)+\frac16\sum_i\log_2E_i/n}{4}=\frac58H_2(u)-u\log_2t-(1-u)\log_2(1-t)+\frac{\log_2e_{4,6}}{216}$.
- **Digit law.** $-E\bmod2^9$ has the input-residue law, because a length-9 parity vector is a bijection on $\mathbb Z/512$ (checked). An odd offset multiplies scores by a unit.
- **Independent moment.**
  - My C kernel enumerates sorted triples $c_2\le c_3\le c_4$ with permutation multiplicities $1,3,6$. That reduction is different from the bundle's translation orbits.
  - With exact weights it gives the true exponent $0.9250867$.
  - With the bundle's rounded weights it gives $\sum_c(S_c/P)^6=1912.99033$, against the certified upper bound $2^{-36}\cdot131459772952416=1912.99147$.
  - $P=50663895409345705$ was recomputed exactly.
  - The certified exponent is $0.9251115086<0.925112$, and $1/0.925112>1.08095$.
- **Improvement over the old exponent.** $1/0.925459=1.080545$ for the old value. The gain comes only from the new parameter choice $(k,j,d,t)$ inside the same certified confinement framework.

### 2.2 $\liminf R>2.60$: the citation is correct

I read the cited paper: Chebyshevskii Sbornik 19(1) (2018), 15–25, p. 18. **Theorem 1** states: for $h_1,h_2,h\in\mathbb Z$ with $H=\max(|h_1|,|h_2|)\ge H_0$, $|h_1\ln2+h_2\ln3+h|>H^{-\mu}$ with $\mu=4.116201$. The bound $\mu(\ln3)\le5.116201$ is only **Corollary 1**.

So the theorem is a linear form in $1,\ln2,\ln3$ with the constant coefficient free. Taking $h=0$ gives the **homogeneous** form $|S\ln2-K\ln3|>S^{-4.116201}\gg K^{-4.116201}$, since $S\le2K$. The manuscript's wording "integer coefficients $(S,-K,0)$" is accurate. It also correctly flags that the commonly quoted $5.125$ is a different statement. **This is not the inhomogeneous mis-citation the commission warned about.**

**Correction to the record.** The earlier Stage-2 report on the short-interval paper (its item A3) rejected this same citation. It held that the theorem "bounds the inhomogeneous form $|q\ln3-p|$" and that "$\ln2$ never appears". The theorem statement on p. 18 contradicts that finding: $\ln 2$ appears explicitly. That A3 rejection should be revisited. The exponent $\beta=4.116201$ for $\|q\log_23\|$ is in fact supported there too, with $H=\max(|p|,|q|)\asymp q$.

**Arithmetic of the bound.** (16) gives $\Lambda\le K^{1-\lambda/b_*+o(1)}$, and $\mathrm{LF}(4.116201)$ forces $b_*=B(D_1)\ge\lambda/5.116201$. On the branch $e\le\alpha$, $B=.816e$. So $\log_2R\ge1+\lambda/(.816\cdot5.116201)=1.379648103>\log_2(13/5)=1.378511623$, and $e=0.3796<\alpha$ confirms the branch. With Rhin's weaker homogeneous $7.616$ as a fallback, one would get only $R>2.338$.

### 2.3 Strip estimate (13) and convergent forcing

- **Two-dimensional separation (§4.1).** I recomputed the product of the forms $U,U-V$ at $\infty$ and $U,V$ at $2,3$. It is $O(T\,3^{-\delta n})$ from $3^{an}\mid w_r$, $2^{B_{\rm end}-B_s}\mid w_s$ and $|U-V|\ll T3^{s-r}$. Only fixed dimension and fixed $C,\delta$ are used. **Correct.**
- **Local inequality (15).** $j=2$: $0.814733<0.816$. $j=3$: $1.234230<1.25$. The pair cost $B(D_1)=.816(e-2z)+1.25z=.434e+.382\alpha$ for $e>\alpha$ (identity checked).
- **Convergent forcing.**
  - $B(2)=0.657456<.658$ and $\lambda/B(2)=2.41075>2$. Hence $M\ge K^{2.41}$ and $\Lambda\le K^{-1.41}$.
  - Legendre: a non-convergent reduced ratio would give $|\Lambda|\ge\ln2\,g^2/(2K)$, a contradiction.
  - So **unrestricted $R\le4$ forces an upper convergent** after reduction, eventually. No logarithmic-form input is needed. The sign is upper because $\Lambda>0$ at $+1$.
  - $R\le3$: $\lambda/(.816\alpha)=3.320480$, so $\Lambda\le K^{-2.320+o(1)}$. **Correct.**
- **Convergent bracket.** The bracket $g\ln2/(q_i+q_{i+1})<|\Lambda|<g\ln2/q_{i+1}$ is the standard bracket. **Correct.**

### 2.4 Conditional deductions from the preprint input

- **The input.** arXiv:2610.28079 (Chudnovsky, v1, 20 Oct 2026) exists. Its abstract claims an upper bound of three for ratios of logarithms of multiplicatively independent rationals. I did not see Theorem 11.1 itself, and the paper is unrefereed. The manuscript correctly keeps it as a separate, labelled input.
- **The implication.** $\mu(\log_23)\le3$ gives $\mathrm{LF}(2+\epsilon)$. **Correct.**
- **$\liminf R>3.25$.** On the branch $e>\alpha$, $1+(\lambda/3-.382\alpha)/.434=1.702454>\log_2(13/4)=1.700440$. **Correct.**
- **$R\le4$, $h=o(K)$.** $\lambda/.528=3.001823>3$ contradicts $\mathrm{LF}(2+\epsilon)$ for $\epsilon<0.0018$, so $h\gg K$. **Correct as an implication.**
- **Limit of my audit.** I checked the inequalities in §4.3 that link (14) to $.528$, namely (15) and the asymptotic bounds $\log_2A_l\le.675396(l-1)+1.348$ and $\log_2R_l\le.071+.177l$. I did **not** independently re-derive the finite tile-transfer certificate for $l<100$, whose stated slack is $>0.0157$; the bundle replay reproduces $0.015780284$. The conditional "$R\le4\Rightarrow h\gg K$" rests on that certificate. Its margin over the threshold 3 is only $0.0018$.

### 2.5 The `3M+2` correction

The original §124.8 statement is *"forces maximum at least $3m+2$ for a nontrivial positive **shortcut** cycle"*. The shortcut maximum is the even value $(3X+1)/2$, since every later division lowers the height. So $(3X+1)/2\ge3M+2$, which gives only $X\ge2M+1$, i.e. $R\ge2+1/M$ for odd states, **not** $R>3$. The manuscript's correction is right. Any downstream text that reads the $3M+2$ result as "$R>3$" for odd extrema should be corrected.

### 2.6 Required for Claim 2 (minor)

1. Quote Theorem 1 of the published paper verbatim, including $H=\max(|h_1|,|h_2|)$ and the free constant coefficient, so the homogeneous specialization is visible.
2. In §5.2, separate the binary rows that depend on (10) (Claim 1) from the certified unrestricted rows.
3. State the thin margins explicitly: $0.0018$ over 3, the slack $0.0158$ in the tile certificate, and $0.0033$ in $A_t-4d_2/9$. State also the order of limits that absorbs the $O(\sigma)+O_m(\eta)$ errors.
4. Record that the preprint's Theorem 11.1 was not checked.

---

## 3. Claim 3

All checks are exact integer computations in `verify.py` unless stated otherwise.

| Item | Result |
|---|---|
| $3x+7493$ from $27095$ | Binary, $K=18$, $S=30$, $X=75109$, gaps `122122112212212222`, $m_3=0$, 0 nonconstant 3-APs, 30 distinct primes, $\gcd(M,b)=1$. **Confirmed.** |
| $3x-8497$ from $9905$ | Binary, $K=15$, $S=19$, $X=24535$, $m_3=0$, 0 nonconstant 3-APs. **Confirmed.** |
| $3x+5$: $23\to37\to29$ | Gaps `122`, $R=37/23$, 0 nonconstant 3-APs. **Confirmed.** |
| $3x-1$: $\{5,7\}$ | Gaps `12`, $R=7/5$. **Confirmed.** |
| $\beta(A)$, $A=2,\dots,24,\infty$ | All twelve tabulated values agree to nine digits (rounded down). $\beta(2)=\lambda/H_2(\alpha)=1.618844867$. $\beta$ decreases strictly to $\beta(\infty)=\lambda/(\lambda H_2(1/\lambda))=1.052680858$. |
| Barrier $(p,l,s)=(2,41,65)$ | $(K,S)=(246,390)$. A genuine primitive binary $3x+b$ cycle, verified by exact simulation. $\text{bits}(b)=257$, $\text{bits}(D)=387$, $R=2.2140\in(2,2^{1+2r/l})$. **Confirmed.** |
| Barrier $(3,306,485)$ | $(K,S)=(3672,5820)$. Primitive binary cycle, $\text{bits}(b)=2904$, $\text{bits}(D)=5814$, $R=2.0551$. **Confirmed.** |
| Full bundle replay | Clean rebuild from archived sources in a scratch copy. All five SHA-256 outputs match, `[C] 0 errors`, 8.3 s. |

The 3-AP proof in §6 is correct and applies to the union of binary cycles of one map. Reduction mod 3 fixes the last binary gap, so a progression shares a residue and a gap, and taking predecessors shrinks the common difference. I did not independently re-implement the full $|b|\le10\,000$ search. I relied on the replay and the spot checks. As the manuscript says, the census supplies no unbounded-period conclusion.

---

## 4. Consolidated revision list

| # | Location | Severity | Fix |
|---|---|---|---|
| 1 | §3.2 search; (10) and its uses in the abstract, §3.2 end and §5.2 (18) | **Blocking (repairable)** | Use the nested-horizon search with $C=H_1$. State the binary $X$ bound through the §3.3 selection. |
| 2 | §3 preamble | Minor | Cite the refutation of the two-unit lookahead. |
| 3 | §5.1 | Minor | Quote BLS Theorem 1 verbatim. |
| 4 | §§4.3, 5.1 | Minor | State the thin margins and the order of limits. |
| 5 | §5.1 | Minor | Note that the preprint's Theorem 11.1 was not checked. |
| 6 | Earlier short-interval report, item A3 | Record correction | That rejection rests on a misreading of BLS Theorem 1 and should be revisited. |

## 5. Scope

The Subspace Theorem (Evertse's rational $p$-adic form) and the BLS theorem are accepted as external inputs. No computer check here certifies an asymptotic inequality with ineffective constants. The commissioned scope did not include the entropy recursion of §4.2 or the finite tile certificate of §4.3, and I did not re-derive either line by line. Neither half of the Collatz conjecture is affected by these findings.
