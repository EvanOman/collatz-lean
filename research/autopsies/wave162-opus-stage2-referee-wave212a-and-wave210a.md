# Stage-2 Referee Report

**Manuscript A:** *Prime support and simultaneous prime avoidance on odd Collatz orbits*
**Manuscript B, Part I:** *How slowly could a divergent tripling orbit escape?*

**Referee standard:** hostile, line-by-line, Annals/Inventiones level. No repository files were modified.

---

## 0. Verdict summary

| Claim | Verdict | One-line reason |
|---|---|---|
| **A1** Prime-support growth $\omega\gg u^{3/2}\sqrt{\log u}+h/\log h$, $\log R,P\gg(u\log u)^{3/2}+h$ | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The coding proof of (5) and the layer-by-layer height proof are correct. The only Diophantine input is Evertse's 1984 unit-equation count. There is no Baker input, no subspace input beyond that count, and no dependence on earlier uncertified results. For divergent prefixes the result holds only past a start-dependent threshold, and the statement must say so. |
| **A2** $\rho_p=1-(1+o(1))/p$; refutation of finite-CRT extinction; census | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The resolvent/Fourier proof is sound. The ceiling-word construction is verified exactly, including the stated 29-digit denominator. The census is reproduced: length 13, unique start 2,312,267. One displayed matrix ($G_5(1/2)$, row 3) contains a typo; the certified radius is unaffected. |
| **B1** Exclusion of every polynomial ceiling $p\le1.080544897$ for every $q\ge0$; $N(X,B;t)\ll XB^{-0.07219}$ | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The ceiling exclusion uses only the confinement bound (7). That bound counts whole excursions, assumes no floor, and involves no clock $t$. The moment constant $F=0.925458677$ was reproduced independently to $4\times10^{-10}$. The uniform small-$B$ range of (11) rests on a compressed Tao-type mixing lemma (12) that must be written out in full. I found no error in it. |
| **B2** Factor-two band exclusion for $\alpha<3/5$; $2^{\sqrt j}$ control; order-$j^{32}$ controls | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The proof of (17) is elementary and correct: convergents, curvature and the $2\cdot3^r$ separation. It does not depend on any earlier circuit-count exponent ($1/7$ or otherwise). The result excludes **only** width-one (factor-two) log-bands around $b+Aj^\alpha$. It is not a general stretched-exponential exclusion. The $2^{\sqrt j}$ and 28b controls were reproduced from scratch. |

No blocking gap was found. The required revisions are collected in §5.

---

## 1. Claim A1: prime support on cycles and divergent prefixes

### 1.1 Dependency audit

| Ingredient | Where used | Status |
|---|---|---|
| Evertse, *Invent. Math.* 75 (1984): at most $3\cdot7^{d+2|S|}$ solutions of $u+v=1$ in $S$-units | (3), (4), last field of the code in §2 | Unconditional published theorem. Over $\mathbb Q$ with $b$ finite primes, $|S|=b+1$ and $d=1$ give $3\cdot7^{2b+3}$, which I checked. (4) uses $b\le s+2$ (adjoin 2 and 3), giving $3\cdot7^{2s+7}$. Correct. |
| Baker / Rhin linear forms in $\log2,\log3$ | §6.2 only (minimum vs. length of a cycle) | **Not used in A1.** |
| Subspace theorem, Mahler/Ridout, circuit complexity $m(K)$ | none | **Not used.** The [R] paragraph after (5) explicitly disclaims circuit-count inferences, and I confirmed none is used. |
| ABC | §3 "Under ABC" | Clearly segregated and excluded from (1). |
| Earlier uncertified results | none | The A1 proof is self-contained apart from Evertse and the prime number theorem (PNT; or Chebyshev bounds for the $R,P$ conversions). |

### 1.2 Length term: proof of (5)

I re-derived every step of the prefix-code argument.

1. **Sampling.** If $N\ge4(H+1)$ then $N-H-1\ge N/2$ choices of $I$ are available. The source-coding bound $\log_2(N-H-1)\le\mathbb E\,\ell_I$ holds because the decoder recovers $I$: distinct states give distinct edges $(x_I,x_{I+1})$. Correct.
2. **Unary letters.** Each letter lies in at most $H+1$ windows, so the mean cost is at most $(H+1)\cdot 2C$. Correct.
3. **Return sets.** If $p\mid x_i$ and $p\mid x_{i+r}$, then $p\mid Q_{i,r}$ by (2), including $p=3$. $Q_{i,r}$ depends only on the letters, so $U_i(d)$ is computable by the decoder. Since $\mathbb E A_r\le2Cr$, the mean log of the product is $\mathbb E\log\prod_{r\le d}Q_{i,r}\ll d^2$. Jensen applied to the convex function $v\log(1+v)$ then gives $\mathbb E|U_i(d)|\ll d^2/\log d$. Correct.
4. **Far primes.** For one prime, the indices whose next occurrence is more than $d$ later are mutually more than $d$ apart. Their number is therefore at most $N/d+1$, and with at least $N/2$ choices for $I$ we get $\mu\le2s(1/d+1/N)$. Correct.
5. **Dyadic classes.** The cost $\mu\log(e\nu/\mu)$ follows from joint concavity of $k\log(v/k)$ (the perspective of $\log$). With $\mu\ll B_02^{-j}$ and $\nu\ll B_04^j$, the sum $\sum_j B_0(1+j)2^{-j}=O(B_0)$. The far class costs $(s/H)\log H=O(B_0)$ because $H=L\cdot2^J$ with $2^J\asymp\log s$. Correct. This is the step that gains the factor $\sqrt{\log\log N}$.
6. **Edge index.** The decoder knows both full supports, since every prime of $x_i$ falls in exactly one distance class. It can therefore index the edge among at most $3\cdot7^{2b+3}$ solutions. No effective enumeration is needed, because a fixed ordered list suffices. Correct.
7. **Balance.** $H=L\log s\ll B_0=s^{2/3}(\log s)^{-1/3}$ and $L^2/\log L\asymp B_0$. This gives $\log N\ll s^{2/3}(\log s)^{-1/3}$.
8. **Inversion.** (4) gives $\log s\ge\log u-O(1)$, and if $s\ge u^2$ the claim is trivial. So $\log s\asymp\log u$, and hence $s\gg u^{3/2}\sqrt{\log u}$. Numerically, $s^{2/3}(\log s)^{-1/3}/u$ stays at 0.84–0.86 for $u=10^2$ to $10^8$. The bounds $\log R\ge\log(s+1)!$ and $P\ge p_s\gg s\log s$ then give $(u\log u)^{3/2}$, as claimed.

**Exponents check:** $3/2$ on $\log N$; $\tfrac12$ on $\log\log N$ for $\omega$; $3/2$ on $\log N\log\log N$ for $P$ and $\log R$. All are as stated.

### 1.3 Height term (§3)

* $x_{i+1}+1\le\tfrac32(x_i+1)$, which gives the backward geometric floor. Telescoping into the peak gives internal letter sum $\le2(w-1)$. Correct.
* For each $p^e$, consecutive hits in the window are joined by disjoint edge intervals, and $p^e\le Q$ on each interval. This gives $(n_e-1)_+e\log p\le(w-1)\log12$. Summing $e\le\lfloor h/\log p\rfloor$ with harmonic weights gives $\sum_W v_p\log p\le h+O(w\log h)$. With $w=\lfloor h\rfloor$, $s\gg h/\log h$. Correct.
* For cycles, wrapping a window across laps (repeated states) is harmless: the pairing bound needs only positions on the unrolled orbit.
* "What if all $x_j$ share small primes?" This is irrelevant. The argument bounds each prime's *total valuation mass*, so heavy repetition of one prime is exactly what the per-prime bound forbids.
* The unconditional $\log\operatorname{lcm}\ge(c-o(1))h^{3/2}$ with $c=\tfrac23\sqrt{2/\beta}=0.682274$ checks: $\beta=\log 3+2\log\tfrac32=1.909543$, and $\max_t t-\beta t^3/6=0.682274$.

### 1.4 Edge cases and the required revision

* **Divergent prefixes are not uniform in the start.** The gap budget is $A_{N-1}\le 2(N-1)+\log_2x_0$, so $C$ is absolute only once $T\gg\log x_0$. Likewise the height window needs the peak index $\ge h$, which holds only once $h\gtrsim1.7\log(x_0+1)$. The manuscript says "eventually for every fixed divergent start" in §1 and §3, but the boxed display (1) and the problem brief read as uniform over "any" divergent trajectory. **Revision:** state (1) for prefixes as "for $T\ge T_0(x_0)$", with $T_0\asymp\log x_0$ for the length term, or give the explicit $C$-dependence.
* $X$ huge relative to $N$: the height term dominates and is proved independently. $N$ huge relative to $X$: this is impossible on a cycle or divergent prefix, since the states are distinct and so $X\ge N$.
* No circularity was found.

---

## 2. Claim A2: single-prime rate, finite-CRT refutation, census

### 2.1 $\rho_p=1-(1+o(1))/p$ (§4.2)

* **Fourier contraction (10).** Two letters send frequency $t\mapsto9t/2^{a+b}$. The orders $(1,2)$ and $(2,1)$ have phase constants $7/8$ and $5/8$, which differ by $t/4$, and the two orders are equally likely under i.i.d. letters. Within a block of $n_0=\lceil\log_4p\rceil+2$ pairs, all frequencies small would force $2^{a+b}t'=9t$ as integers, since $\delta(2^{2A_0}+9)<1$ for $\delta=2^{-2A_0-5}$. That would make $4^{n_0-1}>p$ divide $t$, so $t=0$, a contradiction. The large frequency is a stopping time measurable in the earlier pairs. The next pair is independent, and grouping by unordered pairs leaves later frequencies unchanged. The block contraction $1-c\delta^2$ with $\delta^{-1}=\operatorname{poly}(\log p)$ therefore follows. Correct for geometric letters ($A_0=O(\log\log p)$) and binary letters ($A_0=2$).
* **Short returns.** $0<Q_{0,n}<3^{j_0}2^{B_1j_0}<p$ rules out returns before time $j_0$. At time $j_0$, $Q$ determines the word: subtract $3^{j_0-1}$ and read the 2-adic valuations. So $\max_yA^{j_0}(0,y)\ll p^{-\eta}$, and double stochasticity propagates this. Correct.
* **Resolvent sign change.** On $[1-2/p,1)$, $((tI-A)^{-1})_{00}=\frac1{p(t-1)}+1+o(1)$, with no other eigenvalue of $A$ there by (10). The cofactor identity $\det(tI-A_{\hat0})=F(t)\det(tI-A)$ then places the Perron root of the killed matrix in $[1-(1+\epsilon)/p,\,1-(1-\epsilon)/p]$. Correct. Deleting the dead state $-1/3$ does not change the nonzero spectrum.
* **Independent numerics** (Collatz–Wielandt brackets, pure Python):

| $p$ | $G_p(1/2)$ | $G_p(0.37)$ | $B_p(1/2)$ | $B_p(3/5)$ | Matches table |
|---:|---:|---:|---:|---:|:---:|
| 5 | 0.835154 | 0.867034 | 0.809017 | 0.800000 | yes |
| 7 | 0.844453 | 0.830342 | 0.884646 | 0.910304 | yes |
| 11 | 0.889595 | 0.871289 | 0.880096 | 0.896001 | yes |
| 13 | 0.914089 | 0.921779 | 0.911371 | 0.910169 | yes |

  $p(1-\rho_p(G_p(1/2)))$: 1.0572 ($p=53$), 1.0255 ($p=101$), 1.0101 ($p=151$). This is monotone toward 1, as the theorem predicts.
* Joint CRT radii at cutoffs 7 and 11 reproduce .688060/.678421 and .607834/.608493. The binary brackets contain the stated values. At 35 the joint radius 0.688060 is below the product of marginals 0.705248, as stated.
* **Typo (minor).** The displayed $G_5(1/2)$ has third row $(1,2,4)/15$. The exact row for $r=4$ is $(2,4,8)/15$: it loses only the $a=4$ class, of mass $1/15$, so its row sum is $14/15$. The printed matrix has Perron root 0.748218, not the certified 0.835154, so the table was computed from the correct matrix and only the display is wrong. **Revision:** correct the display.

### 2.2 Refutation of finite-CRT extinction (§5.1)

* The loop at $-1$ under letters $1+jl$ gives the lower envelope $z^{1-\sigma}/(1-z^l)$, whose minimum is $(1+c)^{1+c}/c^c>1$. I checked this at $c=0.01$ to $1$. So no finite modulus makes the coefficient bound subunit. Correct.
* For $m=35$: $\operatorname{ord}_{35}2=12$ and $b=12$. $(K,S)=(61,97)$ satisfies $K\equiv S\equiv1\pmod{12}$, $S=\lceil\lambda K\rceil$ and $S-\lambda K=0.3173\in(1/4,3/4)$. $D\equiv-1\pmod{35}$, $Q\equiv1\pmod{35}$, and the rational state is about $11.51$ (order $K$). The reduced denominator **31282850202880064644204601069** is attained exactly by the floor word with letters $\{1,13\}$. Verified.
* **Scope:** this refutes an *inference*, namely that a finite residue test forces extinction. It is not a statement about integer orbits, and the manuscript states that correctly ([R], end of §5).

### 2.3 Census (§8.1)

A full independent scan of all odd primes below $10^7$ (sieve plus deterministic Miller–Rabin outside the box) gives a longest all-prime chain of **13**, attained **uniquely** at **2,312,267**:
2312267, 3468401, 2601301, 7621, 1429, 67, 101, 19, 29, 11, 17, 13, 5, followed by 1. The 5-rough witness 1,735,707 has length 67 and stops at a multiple of 5. Both verified. I did not independently re-run the other rows of that table, the 73-switch binary certificate, or the delay-record factorizations.

---

## 3. Claim B1: polynomial-ceiling exclusion and the finite-time count

### 3.1 The logical chain is free of $q$ and $t$

The ceiling exclusion uses **only** the confinement bound (7): $N\ll X^\beta$ for a run of distinct consecutive shortcut states in $[1,X]$. Suppose $x_j\le Cj^p$ eventually. Every shortcut state through $S_J$ is at most $2M_J$, because intermediate halvings never exceed $(3x+1)/2\le2x$. These are at least $J+1$ **distinct** states (divergence implies nonrepetition), so $J\ll(2M_J)^\beta\ll J^{p\beta}$. This forces $p\beta\ge1$.

* **No lower envelope is used.** The run is the whole prefix, so excursions arbitrarily close to $B$, or with $q=0$, are counted in full. The [R] paragraph correctly explains why a right-to-left-minimum charging argument would fail here.
* **No clock $t$ is used.** The finite-time count $N(X,B;t)$ enters only the separate "survival line" $p-0.07219q\le1$, which adds nothing inside $q\le p$ (it forces $p\le1.07781$). Uniformity in $t$ is therefore irrelevant to the headline exclusion. Where $t$ does appear, uniformity for $t\ge K'\log(2X)$ is immediate because $N(X,B;t)$ is nonincreasing in $t$. The [R] example $N\ge\lfloor X\rfloor-\lfloor2^tB\rfloor$ correctly shows that the lower restriction on $t$ is necessary.
* **No misapplied dyadic sum.** (16) applies (7) once, at scale $2M_J$.

### 3.2 The numerical threshold

* My independent reconstruction of the cyclic moment $e$ (exact law of $E\bmod2^m$, cyclic FFT correlation, $k=4$, $j=6$, $m=8$, $q=3/5$) gives $F=0.925458677$, within $3.8\times10^{-10}$ of the stated outward bound. The second row ($k=3$, $j=4$, $m=11$, $q=157/250$) gives $F=0.92779923<0.927805018$. The side constants also check: $A=0.4766434\ldots>0.4766434$, $\tau sh<0.4750$, and $0.9499<h<0.95$.
* The word-to-residue map is a bijection, as stated. The moment $e$ is invariant under unit rescaling, so the $k_i$ versus $k_{i+1}$ convention for $E$ does not matter.
* **The arithmetic in the brief is wrong, but the manuscript's arithmetic is right.** $1/0.925458677=1.0805452743$, **not** $1.080544897$. The manuscript's actual chain is $p>1/0.925459=1.0805448972>1.080544897$, which holds with a margin of only $1.8\times10^{-10}$. The threshold $1.080544897$ is therefore conservative. The sharper statement $p\le1/0.925458677=1.0805452$ is also justified by the strict margin before rounding. **Revision:** state the threshold as $p\le1/F^{\uparrow}$ with $F^{\uparrow}=0.925458677$, and stop writing "$1.080544897=1/0.925458677$" anywhere.

### 3.3 Audit of the proof of (7)

* **Separation lemma (2).** I recomputed the product of absolute values at $\infty,2,3$. With $3^{K_i}=2^{n(u_i+s_i)}$, the exponent is $1+\sum_b(u_{i_b}+s_{i_b})-\sum_{b>1}d_{i_b-1}-\sum_b(s_{j_b}+l_{j_b})$, matching the manuscript. The covering claim follows from submodularity of rank: $\#\{i_b\le t\}+\#\{j_b\ge t\}\ge m+1$, hence some $b$ has $i_b\le t\le j_b$. The forms are fixed rational forms with finitely many index choices, and the norm is $2^{O(n)}$. Schlickewei's $p$-adic subspace theorem applies. This step is correct and **ineffective**.
* **Hölder step (5).** I reconstructed it: a tuple is determined by its data words; the class sums over realized labels are disjoint across groups; there are $2^{O(\eta n)}$ labels per group; and $(\sum_{c\in g}\Pi R)^j\le|g|^{j-1}\sum(\Pi R)^j$. The bound $L^kD^{1-k}\le2^{O(\eta n)}\prod E_i^{1/j}$ follows. Correct, but stated in about six terse sentences. **Revision:** write this out.
* **Bookkeeping (6) for confinement.** With $M=j=6$, one piece per class, $z=O(\eta)$, $g=5/6+2\sigma$ and $l=(1+\sigma)/6$, condition (3) holds: $g+l=1+13\sigma/6>1+\sigma/2$. The eighth protecting block guarantees the guard fits. Then $\log L/n\le\tau sh+C_q+\log e/(kjm)+O(\sigma)$. Correct.
* **Residual risk.** I did not re-derive the conditional-coincidence step in §1.3 ("each next vector is a translation of the differences of $k$ independent samples ... multiplied by its own fixed odd unit") at full formality. It is consistent with the bijection and with the moment I recomputed, but it carries the moment estimate. **Revision:** expand it into a lemma with explicit conditioning.

### 3.4 Audit of $N(X,B;t)\ll XB^{-0.07219}$

* **(10)** (for $B\ge K\log X$) is correct. The restart-at-coefficient-minimum argument yields a deterministic failure point $y\ge B$. For fixed (clock, weight), $x$ is determined up to $O(nX/y)$ choices because $Q\ge y/(2X)$. Summing over octaves gives $n^3XB^{-d}$ with **no** independence assumption. Here $d=1-\gamma>0.072194>0.07219$ comes from §2.2, which reuses the separation lemma. Alternatively, an effective $d=1-H_2((1-\epsilon)/\lambda)$ follows from the C = 1 restart test.
* **(11)** (all $2\le B\le X$) requires the clock-sensitive 3-adic mixing estimate (12), a Tao-type statement with a fixed total clock. The recursion (13) is exact up to (12): odd $x$ with first gap $e$ maps bijectively onto the class $2^{-e}\bmod3$ of the target real octave, the normalization is $2^{-e}$, and the budget decrements. The potential function $g(y)=(L/2)^{2-D}-y^{2-D}$ controls accumulated errors by $O(L^{2-D})$, and entry at $L=B^\xi$ hands over to (10) with $L^3B^{-d}\le B^{-c}$ for $4\xi<d-c$. All of this checks. **However,** the proof of (12) (pattern 11011, valuation $v<1.6r$, orders of 9 modulo $2^b$) is a sketch of an argument whose unclocked analogue takes Tao several pages. Its consequence, a natural-density bound $\ll B^{-c}$ for orbits never dropping below $B$, is a quantitative strengthening of a known log-density theorem. That deserves a complete proof. **Required revision:** a full write-up of (12). No error was identified. The polynomial-ceiling claim does not depend on (11).

---

## 4. Claim B2: factor-two stretched-exponential band, $2^{\sqrt j}$ and order-$j^{32}$ controls

### 4.1 Proof of (17)

* **Dependencies.** The proof uses only (15), elementary continued fractions, and the congruence that equal length-$r$ gap words force endpoints $\equiv\pmod{2\cdot3^r}$. It does **not** use any earlier circuit-count exponent (the $1/7$ appears only in an [R] remark explaining what does *not* imply the result). It does not use the subspace theorem either. (15) cites (8) for convergence of $x_j/W_j$, but under hypothesis (17) we have $\sum 2^{-g(i)}<\infty$ trivially. **Revision:** say so, which makes B2 fully effective and independent of §1.
* **Steps.** Choose $N$ with $g'(N)=\lambda-h/Q$ for a lower convergent; this forces $Q\ll N^{(1-\alpha)/2}$. On $[N+L,N+9L]$, the function $f$ is increasing with variation $O(L^2N^{\alpha-2})$. The condition $Qr^2N^{\alpha-2}\to0$ holds exactly when $(5\alpha-3)/2<0$, i.e. $\alpha<3/5$. I checked the exponents numerically: $-0.025$ at $\alpha=0.59$, $0$ at $0.6$, $+0.05$ at $0.62$. The condition $Q^3N^{\alpha-2}\to0$ always holds, which covers $\alpha<1/3$, where $Q$ dominates $L$. An interval of length $1$ in $\log x_j$ fixes the integer $S_j=\lfloor y_j\rfloor$ away from the tolerance set. Removing one grid crossing leaves a run of length $\ge3L$ inside one cell, where $S_{j+Q}=S_j+h$. That gives two equal words of length $r$ at distance $Q$, so the endpoints differ by at least $2\cdot3^r$, which exceeds the height bound $2^{g(2N)+1}$. Correct. The $(\log j)^2$ variant also checks.
* **Scope (revision).** This excludes only orbits confined to a **factor-two band** around $2^{b+Aj^\alpha}$. It does **not** exclude stretched-exponential growth in general, which the manuscript concedes in [H] §1 and [R] §4.2. Any summary that calls this a "stretched-exponential $\alpha<3/5$ exclusion" without the band qualifier overstates it.

### 4.2 Controls

* **$2^{\sqrt j}$ control**, reproduced from scratch (seed $12\cdot2^{256}+1$, 4096 odd steps). Clock 6452, 300 end bits, window minimum at $j=4071$ (24.932293), maximum at $j=2052$ (25.805034; the manuscript truncates to ...033), rate 0.009767. All states are distinct, and no floor value fell within $10^{-7}$ of an integer. The return bound $500\cdot47\cdot96^{15}<3y_0$ holds ($2^{113.3}<2^{261.2}$). The unimodality threshold $v\ge15/\ln2=21.6$ is below 32, as required. Verified.
* **28b** (order $j^{32}$), reproduced from scratch. Clock 6330, 246 end bits, minimum at 2053 (19.494945), maximum at 4088 (20.497457), rate 0.039552. All states are distinct. The result is the same under every reading of the "class 5 or 7" rounding rule. Verified.
* **28c and 28d.** I verified the return-bound inequalities ($2^{150.2}<2^{162.6}$ and $2^{1534.2}<2^{2049.6}$) and the multiplier inequalities: $27/16>(515/512)^{32}$, $512(3/4)^{17}>(529/512)^{32}$, $512\cdot81/4096>(529/512)^{32}$ and $1024(3/2)^{17}<2^{21}$. I did **not** re-run the residue-cover witness tables (26,020 and 69 witnesses) or the 65,096-anchor policy for 28d. Those remain replay-certified by the authors' scripts only.
* **Rhin / Simons–de Weger constant.** $e^{-13.3\cdot0.46057}=0.00219>1/500$, so the quoted $1/(500h^{14})$ is a valid weakening.

---

## 5. Required revisions (all non-blocking)

1. **A1:** In (1), state the prefix case for $T\ge T_0(x_0)$ (or make the dependence on the gap budget $C$ explicit). Note that the height term needs the peak index to be at least $h$.
2. **A2:** Correct the third row of the displayed $G_5(1/2)$ to $(2,4,8)/15$.
3. **B1:** State the threshold as $p\le1/F^{\uparrow}$ with $F^{\uparrow}=0.925458677$ ($=1.0805452\ldots$). Remove any identification of $1.080544897$ with $1/0.925458677$. Mark the constants as ineffective.
4. **B1:** Expand the Hölder step (5) and the conditional-coincidence step of §1.3 into displayed lemmas.
5. **B1:** Give a complete proof of the clock-sensitive mixing estimate (12). Until then, the uniform small-$B$ range of (11) rests on a sketch. The range $B\ge K\log X$ (via (10)) and the polynomial-ceiling exclusion are unaffected.
6. **B2:** Qualify every summary as a *factor-two band* exclusion, and note that (17) needs neither (8) nor the subspace theorem.

## 6. Independent verification record

A standalone script (`verify.py`, pure Python plus a 60-line embedded C FFT kernel) was run section by section under `ulimit -v 240000` and `timeout 12s`. Measured cost: at most 7.5 s and at most 114 MB peak per section. All sections completed, and every assertion listed in §§1–4 printed `True`. The only discrepancy found is the $G_5(1/2)$ display typo, which the script also detects.

| Section | Content | Result |
|---|---|---|
| consts | reciprocals, $h$, $d$, exponent bookkeeping, Evertse normalization, §3 and §5.1 constants | all consistent |
| moment | exact $F$ for both certificate rows | 0.925458677 / 0.927799231 |
| perron | $\rho_p$ at $p=5,7,11,13$ (four laws), $p(1-\rho_p)$ at 53, 101, 151 | table matched; $G_5$ display typo |
| joint | CRT radii at cutoffs 7 and 11 | matched |
| census | all-prime chains, odd starts below $10^7$ | 13, unique 2312267 |
| crt | $(61,97)$ mod-35 ceiling word | denominator matched |
| controls | 28b, $2^{\sqrt j}$, return bounds, multiplier inequalities | matched |
