# Wave 213-Astra: Natural Density `1` for Almost-Bounded Collatz Orbits (Hostile Audit, Effective Proof & Wave 210A Nested-Interval Repair, `Test 552`), and Consecutive-Integer Equal-Step Coalescence, $3^k$-APs in $\{Q(w)\}$, & Shortest Synchronizing Words (`Test 553`)

> **Methodology (`docs/METHODOLOGY.md`, 0 LOC Lean):** Two major structural investigations verified by independent exact-arithmetic C11/Python replay suites (`0` errors under `240 MB` virtual-memory and `12 s` per-step caps).
> - **Part I (`Test 552`, Candidate Dossier #229A):** Maximum-rigor hostile audit & self-contained consolidation of **Natural Density `1` for Almost-Bounded Collatz Orbits** ($\lim_{X\to\infty}\frac{1}{X}\#\{n \le X : \operatorname{Col}_{\min}(n) \le f(n)\} = 1$ for every $f(n) \to \infty$, with `O(\log(2n))` raw clock): parameterized effective proof of clock-sensitive ternary mixing on counting measure yielding $N(X,B;r) \le C_0 X B^{-c}$ for every $0 < c < 0.05004447$ (with explicit constants at $c = 0.050044$); independent kernel verification of `Wave 32B` and `Wave 41A` exports (standard axioms only); **discovery of a genuine search-invariant gap in `Wave 210A` line 165** (realized by an explicit `6,014`-bit parity witness) and **complete nested-protected-interval repair in §7** recovering every $c < 1 - 0.927805018$ (`c = 0.07219`); stress-test across `34` control maps (`143` cycles), Mod-8 non-density bands, Mod-768, & sparse rays (`5.64 s` replay, `0` errors); and Lean 4 formalization blueprint (§10).
> - **Part II (`Test 553`, Candidate Dossier #229B):** Complete analysis of consecutive-integer equal-step coalescence ($T^a(x) = T^a(x+d)$): exact asymptotic survival law $\Pr(M_d > n) \sim 2 A(d)/\sqrt{\pi n}$ proving $p_{\mathrm{eq}}(d) = 1$ for every $d \ne 0$ while the nonmerging set has **Hausdorff dimension `1`**; proof that adjacent distinct `3x-1` basins have upper density `0` even though every dyadic class contains infinitely many starts in each of the three basins; sharp synchronizing-word and finite equal-stopping-time run bounds $(\log_2 6)\log_2 L - O(1) \le a_{\min}(L) \le k_* \exp(O(\sqrt{\log(2+k_*)}))$ and $\exp((\log X)e^{-O(\sqrt{\log\log X})}) \le L_{\mathrm{fin}}(X) \ll X/\log X$; and exact census (`3x-1` same-basin `622,819/10^6`, `3x+1` equal-step `735,097/10^6`, equal stopping time `477,245/10^6`, depth-28 max run `38`, direct verification of `35,654`-term run from `2^{500}+1`; `9.36 s` replay, `0` errors).

---

## Part I — Wave 213-Astra-A (`Test 552`): Almost-Bounded Collatz Orbits in Natural Density (Hostile Audit, Effective Proof, & Wave 210A Repair)

# Almost-bounded Collatz orbits in natural density

## Referee decision

**[P] The natural-density conclusion follows.** The quantitative result already follows in the elementary-exponent range from the common minorant of Wave 32 and §§4–5 of 204B. The short deduction for arbitrary diverging functions is correct. The substantial step is a comparison of *counting* measures that retains the halving clock. No upper bound for the entire inverse tree of an individual minimum is used.

**[R] The submitted chain as written is INCOMPLETE at the strongest exponent.** In 210A, line 165, a search for the next block can leave the interval protected by the previous test. The claimed lower bound on the next starting drift does not follow. Section 7 below gives a realizable counterexample to that inference and replaces the search with nested intervals. The replacement changes the allowed clock constant. **[P] With this repair the argument gives the stated $0.07219$ exponent**, including the finite-time version with some fixed sufficiently large clock constant. The earlier $0.069418102$ route is independent of that mistake.

**[P] Scope and priority.** The strengthened exponent uses a classical external theorem. The two Lean modules prove inputs. The passages to natural density below are paper proofs. [Tao, Theorem 1.3 and Remarks 1.4 and 1.16](https://arxiv.org/pdf/1909.03562) proves the logarithmic result and explicitly identifies mixing of the full random affine map as a plausible route to the upgrade. A [separate release by Lech Mazur, version 2 dated 21 July 2026](https://www.proofatlas.ai/formalizations/natural-density-log-time-collatz/) already reports the natural-density conclusion, even with a logarithmic raw clock. It is cited in 204B, line 398. No priority claim follows from this audit. That release is context only.

**[H]** Whether every positive start reaches 1 remains unresolved here. Even an arbitrarily small positive limiting proportion missing a *particular* floor is consistent with a tail estimate as that floor tends to infinity.

Tags apply to the argument or table they introduce. **[P]** means a deduction, with dependencies specified. **[C]** means an exact finite calculation, source inspection or recorded checker result. **[R]** marks a refuted inference or an incorrect reading. **[H]** marks an unproved assertion. Line numbers refer to the complete two-part reports.

## 1. Statement and quantifiers

**[P]** Write $\log=\log_2$ and use $\ln$ for the natural logarithm. Work on positive integers. The raw map $C$ sends evens to half and odds to $3x+1$. The shortcut $T$ halves evens and takes $(3x+1)/2$ on odds. On positive odds put $U(x)=\operatorname{oddpart}(3x+1)$. Define
$$
 M(x)=\min_{i\ge0} C^i x,\quad
 N(X,B;r)=\#\{1\le x\le X:\ T^i x>B\ (0\le i\le r)\},\quad
 N(X,B)=N(X,B;\infty).
$$
Real upper cutoffs include their integer endpoints. Finite clocks are rounded down. The minimum exists by well-ordering even on an escaping orbit. Deleting the even value $3x+1>x$ preserves the minimum. Every even state is followed by halvings down to its odd part. Consequently $M(x)$ is also the shortcut minimum and the minimum of the $U$-orbit from the odd part of $x$, with time zero included. A shortcut witness of length $r$ costs at most $2r$ raw steps.

**[P] Theorem.** Let $\lambda=\log 3,\ \gamma=2-\lambda,\ u=1/\lambda,\ h=H_2(u)$, where $H_2(v)=-v\log v-(1-v)\log(1-v)$. For every $B\ge1$ the ordinary limit
$$
 F_1(B)=\lim_{X\to\infty}N(X,B)/X
$$
exists. The subscript is the offset $+1$. Uniformly for $1\le B\le X$ and $r\ge K\log(2X)$,
$$
 N(X,B)\le N(X,B;r)\le C_0 X B^{-c}.                                      \tag{1}
$$
The constants depend only on the chosen exponent and proof.

* **[P]** Every $0<c<1-h$ is effective. One explicit choice at $c=0.050044$ is
$$
 P=10^6,\quad W=2^{1500P},\quad S=2^{6W},\quad R=2^{10S},
 \quad B_*=R^{10^8},\qquad C_0=2^{110}B_*^{\,c},\quad K=10^9 .
$$
The bound is deliberately very loose. No numerical information at ordinary verification heights is intended.
* **[P]** The rational $S$-adic Subspace Theorem gives $c=0.07219$ with ineffective constants. In fact the repaired argument permits each $c<1-0.927805018$. Separately the two-piece proof gives $F_1(B)\ll B^{-0.069418102}$.
* **[P]** With $p=1-F_1(1)$, the count reaching 1 is $pX+O(X(\log X)^{-1/20})$ and $p>0$. The rate and positivity are separate statements. The rate uses the specified two-logarithm bound and positivity uses the minorant, neither of which is needed for (1).

**[P] Corollary.** For any $f:\mathbb N\to\mathbb R$ with $f(n)\to+\infty$, fix $B$ and take $n_B$ such that $f(n)\ge B$ for every $n\ge n_B$. Then
$$
 \#\{1\le n\le X:M(n)>f(n)\}\le n_B+N(X,B).
$$
Divide by $X$, take the upper limit at fixed $B$, then send $B$ to infinity. The exceptional upper density is zero. The complement has natural density one since $\lfloor X\rfloor/X\to1$. There is no monotonicity assumption and no universal decay in $X$ asserted for arbitrary $f$. In fact the same argument using (1) on dyadic intervals gives an $O(\log(2n))$ raw clock outside a set of density zero.

## 2. Dependency audit

**[C]** The following is the dependency graph relevant to (1). Source names in the first column distinguish the parts of the combined reports.

| Node and lines | Predicate checked | Disposition |
|---|---|---|
| 32B, 49–55, 671–688, 736–745, 795, 1601, 1634, 2495, 2839, 4500–4516 | Positive reverse compositions, real and modular offsets, joint clock law, normalized lift minorant | [P] Correct orientation, uniform in every lift. [C] Kernel replay below. |
| 32B, 6166, 6312, 6367, 6489, 6617 | Power lower bound, raw bridge, uniqueness, period count, common terminal value | [R] The power bound alone does not imply positive density. The common value need not be 1. |
| 41A, 73–79, 5553–5555 | $\operatorname{dist}(j\lambda,\mathbb Z)\ge\gamma/\lvert j\rvert^9$ for $j\ne0$ | [P] Used for a convergence rate. No harmonic component theorem is needed. |
| 204B, 402–420, 435–467, 478–482 | Conventions, lift count, schedule, seed, local clock and positive share | [P] See §5. Mark penalties and LP optimization are unnecessary. |
| 204B, 512–531, 533–565 | Common endpoint mass, residue comparison, one gap, clock smoothing, flux and moving floor | [P] See §§3–5. |
| 204B, 569–583 | Bad starts, first coefficient record and removal of height restriction | [P] Already states the arbitrary-$f$ implication at line 573. |
| 205A, 20–31, 48–76, 80–101, 435–552 | True miss law, permanent-minimum atoms, finite height, marked Fourier estimate, renewal and explicit constant | [P] The finite-truncation identity uses the tail estimate proved by the stage argument. See also §5.4 for the explicit lower constant. The latter needs no atom decomposition. [R] Prefix-code wording at 529 needs correction. |
| 207B, 528–605, 609–665, 703–710, 807–869 | Strong interval count, two-piece collision estimate, restart, uniform transfer | [P] See §8. [R] One normalization error in the prose at 833. |
| 210A, 34–145, 163–167, 191–217, 219–260 | Rectangular moments, sampling, records and finite budgets | [R] The lookahead inference at 165 fails. [P] Repaired in §§6–7. |
| 211B, 746–763 | Contracting periodic control | [P] Almost-boundedness survives, component densities fail. |

**[P] Dependency order.** There are several proofs, not a single chain of implications. Sections 3–4 prove the effective statement without relying on 204B, on the logarithmic-density theorem or on an external predecessor bound. Section 5 checks the alternate Lean-based route, the rate in $X$, and positivity. Sections 6–7 replace the local bad-start count in §4. Section 8 checks the older two-piece alternative. Section 9 separates the relevant events and controls.

**[R]** Logarithmic density one alone cannot do this. Delete the intervals $[2^{j^3},2^{j^3+j}]$, $j\ge2$. Through the $j$-th interval the harmonic loss is $O(j^2)$ against a logarithm of order $j^3$, while at its right endpoint the retained fraction is at most $2^{-j}$. Nor can a one-stage Terras estimate simply be iterated on its exceptional set. The next distribution may concentrate there. The affine estimate below controls what a uniform octave actually sends to a specified clock and congruence class.

## 3. A counting-measure comparison with an effective cutoff

### 3.1 The last ternary digit at a marked clock

**[P]** We give a parameterized proof to make effectivity independent of the size of any implicit Lean constant. Let $P\ge1$ be an integer and define $W,S,R$ as in §1 with that $P$. Let $G_i$ be independent with $\Pr(G_i=e)=2^{-e}$ for $e\ge1$. Put
$$
 A_i=\sum_{j\le i}G_j,\qquad Y_b=\sum_{i=1}^b3^{i-1}2^{-A_i},\qquad Q_b=3^b2^{-A_b}.
$$
Denominators are inverted in ternary rings. For $r=b+1$ or $b$, and $3\nmid t$, put $\chi_r(z)=\exp(2\pi i(z\bmod3^r)/3^r)$. Then
$$
 \mathbb E\left|\mathbb E(\chi_r(tY_b)\mid\mathcal D)\right|
 \le (R/r)^{35P},                                                        \tag{2}
$$
where $\mathcal D$ consists of disjoint adjacent pair sums and any last singleton. In particular this bounds $\left|\mathbb E[\mathbf1_{A_b=w}\chi_r(tY_b)]\right|$ for each $w$.

**[R]** A bound of this size for the normalized conditional expectation at *every* clock, suggested in 207B line 833, is false. At $w=b$ all gaps equal 1 and its modulus is 1. The joint coefficient used below includes the probability of the clock. This is the distinction that prevents loss of a small denominator.

**[P] Proof of (2).** Given the sums the splits are independent and uniform, because every composition of a given total has the same probability. Each pair's second term and the entering frequency for the next pair depend only on the sums. At a fresh pair with remaining exponent $r'$, write $t'$ for the balanced unit frequency. At pair $i$, starting with $i=0$, it is $t2^{-A_{2i}}\bmod3^{r-2i}$. Mark a pair if its sum is 3 and $|t'|>\eta3^{r'}$, with $\eta=2^{-500P}$. Its two possible phases differ by $t'/4$ in the ring. Their circular distance is at least $\eta/4$ by multiplying by four. Thus the modulus costs at most $\exp(-\eta^2/8)$, by the chord bound on cosine. Other factors cost at most one.

Start a test at exponent $r'\ge R/2$. Write $s=v_2(t')<1.6r'$, and first suppose $s\ge S$. Realize the gaps as the waiting times for heads in fair coin flips. Let $T_i$ be the time of head $2i$, and $a=\lfloor9r'/20\rfloor$. The mean and variance of $T_a$ are $4a,4a$. Since $4a-s-W\ge r'/10$, the probability $T_a\le s+W$ is at most $180/r'$. Among disjoint groups of five flips at times $s+1,\ldots,s+W$, each pattern $11011$ supplies a pair start at its first or second head, whichever has even index, followed by two gaps totaling 3. The binomial count has mean $\lfloor W/5\rfloor/32$ and variance at most the mean. The probability of fewer than $W/500$ patterns is at most $410/W$ by Chebyshev.

Fix $n=s+j,\ 1\le j\le W$. For each $i\ge1$,
$$
 \Pr(T_i=n)=2^{-n}\binom{n-1}{2i-1}\le n^{-1/2}.
$$
The central binomial bound $\binom{2m}m4^{-m}\le1/\sqrt{m+1}$ follows by induction using its successive ratio. Outside $|4i-n-1|\le 2^{200P}\sqrt n$ the summed probability is at most $2^{-400P}$ by the variance of twice a binomial. Inside, $i\le.27s$ since $s\ge2^{6W}$. If the balanced frequency $t_i$ at this start is small then
$$
 2^j t_i=t'/2^s+z3^{r'-2i},\qquad |z|\le\eta(2^j+1),\qquad
 z\equiv-(t'/2^s)9^i3^{-r'}\pmod {2^j}.
$$
Indeed $9^i2^{-s}\le 2^{-.1s}\le\eta$. The integer $z$ is odd, impossible for $j\le3$. For $j>3$ the order of 9 modulo $2^j$ is $2^{j-3}$, by squaring from $v_2(9-1)=3$. The admissible fraction per period is at most $32\eta$ by counting odd integers, with zero if the upper bound on $|z|$ is below one. Counting the last incomplete period as $2^j$ candidates, the probability per time $n$ is bounded by
$$
 2^{-400P}+32\eta(2^{200P}+2/\sqrt n)+2^W/\sqrt S<2^{-280P}.
$$
Markov's inequality bounds the probability of more than $W/1000$ small starts by $1000\cdot2^{-280P}$. Otherwise, apart from the two preceding exceptional events, at least $W/1000$ marks occur. Since $\eta^2W/8000>2^{480P}$, the expected product of the factors for these $a$ pairs is at most $2^{-190P}$.

If $s<S$, test $S+2$ successive pairs. All sums equal 3 with probability $4^{-(S+2)}$. While the frequency is small and divisible by 8 it then divides literally by 8, reducing the conductor exponent by two. If small but not divisible by 8, the next relative magnitude is at least $(1-9\eta)/8>\eta$. Thus this event gives a mark. The trial costs at most $1-2^{-3S}$ in expectation, since $1-\exp(-\eta^2/8)\ge\eta^2/16$.

Starting at $r\ge R$, perform at most $2^{5S}$ short trials, switching once to the large-$s$ estimate on first encountering such a start. Short trials use at most $r/100$ pairs in total. All trial starts have exponent at least $r/2$. Including a possible long trial fits in $\lfloor15r/32\rfloor$ pairs. Conditional expectations give total expected factor at most
$(1-2^{-3S})^{2^{5S}}+2^{-190P}<2^{-150P}$.
Use this fixed prefix length and ignore unused factors there. The remaining exponent is at least $r/16$, smaller than $r$, and the extra digit count is unchanged. The next frequency is still a unit. Induct on $r$ for the expected product, using independence of future pair sums, $16^{35P}<2^{150P}$, and the trivial bound below $R$. This proves (2).

### 3.2 From a Fourier coefficient to a sum over clocks

**[P]** Give $\mathbb Z/3^{b+1}$ uniform probability measure. Write $h_w(z)=3^{b+1}\Pr(Y_b=z,A_b=w)$ and let $\bar h_w$ average the three lifts of each residue modulo $3^b$. For $b\ge R^3$ we have
$$
                  \sum_w\|h_w-\bar h_w\|_1\le b^{-3P}.                   \tag{3}
$$
Split the last $l=\lfloor b/12\rfloor$ gaps from a head of length $a=b-l$. The generating function of one gap is $z/(2-z)$. Evaluation at $9/10,11/10$ gives
$\Pr(A_j\notin[1.8j,2.2j])\le2(199/200)^j$.
For the head discard clocks outside $[1.8a,3a]$ and $Y_a>b^{4P}$, losing at most $2e^{-a/200}+b^{1-4P}/3$. Indeed $\mathbb E 2^{-G}=1/3$, hence $\mathbb E Y_a=a/3$.

At a retained clock $v$, the integers $2^vY_a$ are distinct. Subtract the last term $3^{a-1}$, take the binary valuation to find the last gap, divide by that power of two and repeat. The clock fixes the last remaining letter. There are at most $1+2^v b^{4P}/3^{b+1}$ of these integers per residue. Thus the head density has supremum at most $b^{4P}+3^{b+1}2^{-v}\le b^{4P}+1$ and normalized $L^2$ norm at most $2b^{2P}$.

At fixed head and tail clocks convolve with the independent law of $3^a2^{-v}Y_l$ at the tail clock. Subtracting the fiber average retains exactly frequencies prime to 3, by summing the three roots of unity. There the tail multiplier is at most $(R/(l+1))^{35P}\le b^{-20P}$ by (2). Orthogonality gives Parseval, hence the $L^1$ cost per pair is at most $2b^{-18P}$. Up to total clock $3b$ there are at most $9b^2$ pairs. Charge twice the omitted mass, including the total tail. The bound
$$
 18b^{2-18P}+4e^{-a/200}+4e^{-b/200}+(2/3)b^{1-4P}\le b^{-3P}
$$
proves (3). No supremum over all frequencies is summed against the size of the group.

### 3.3 Exact conversion to ordinary counts

**[P]** At real scale $t$, put $X=2^t,\ I_t=[X,2X)$ and
$$
 f_r(t)=\frac2X\sum_{\substack{x\in I_t\\x\ {\rm odd}}}
                \mathbf1_{\min_{0\le i\le r}T^ix>B}.
$$
The global bound is 4, including small or empty octaves. Write $f_{r,a}$ for the same sum restricted to $x\equiv a\bmod3$, multiplied by 3. For $t\ge R^4,\ B\le2^{t/2}$, uniformly in the remaining budget $r$,
$$
                         |f_{r,a}(t)-f_r(t)|\le t^{-2P}.                 \tag{4}
$$
Take $b=\lfloor t/100\rfloor$. For $r<3b$ every start survives and endpoint rounding suffices. Otherwise read the first $b$ odd gaps in reverse order. For a word of sum $w\le3b$, write $Q=3^b2^{-w},\,Y=Y_b$. Its exact endpoints are the odd integers
$$
 v\equiv Y+Qa\pmod{3^{b+1}},\qquad v\in Q I_t+Y.
$$
Indeed $v=Qx+Y$. Reversing $v\mapsto(2^e v-1)/3$ is integral at each prefix by reducing modulo the successive powers of 3. All vertices are positive and odd at the odd clock, so the gaps are exact. The last congruence gives $x\equiv a\bmod3$. No earlier shortcut height falls below $2^{t-3b}>B$. The remaining test at $v$ uses $r-w$. This bijection accounts for multiplicity even when different starts merge.

The discarded clocks cost at most $2e^{-b/200}+O(2^{3b-t})$ with an absolute constant. In a full period the shortcut parity words of length $3b+1$ occur once by the two-lift argument in §4. The initial odd bit is fixed, and the next $3b$ bits are fair. Fixing the cell modulo 3 just triples the period. The real translation $0\le Y\le 2^b$ moves at most $2^{b+1}+2$ endpoints per word. There are $\sum_{w=b}^{3b}\binom{w-1}{b-1}=\binom{3b}{b}\le2^{3b}$ words. **[R]** The code $10^{e-1}$ in 205A line 529 is not prefix-free. The composition count, or $0^{e-1}1$, proves what is needed.

**[P]** In the unshifted interval $QI_t$, the exact cell weight per odd endpoint before the remaining test is
$$
 \frac6X\,\frac{2^w}{3^{b+1}} h_w(v-Qa)
                =\frac{2}{QX}h_w(v-Qa).
$$
The odd residues run in complete periods of length $2\cdot3^{b+1}$, much less than $QX$. Cover by whole periods to bound the replacement by $\bar h_w$ by twice the sum in (3). The answer is now independent of $a$, since $Q$ vanishes modulo $3^b$. Average over $a$. Including both copies of the errors, an upper bound is
$4b^{-3P}+10^3(2^{5b-t}+e^{-b/200})\le t^{-2P}$.
Here and in the next estimates, $R>2^{10^6P}$ suffices for the polynomial absorptions. For example $b\ge t/101$, $101^{3P}\ll R^P$, and $e^{-x/200}\le x^{-10P}$ for $x\ge R$ by monotonicity of $x/\ln x$.

For $B\le2^{t/4},\ t\ge R^5,\ r\ge t/4$, cutting the first gap at $t/4$ now gives
$$
 \left|f_r(t)-\sum_{1\le e\le t/4}2^{-e}f_{r-e}(t+\lambda-e)\right|
                     \le t^{-P}.                                        \tag{5}
$$
Indeed a gap $e$ fills one odd cell $2^e v\equiv1\bmod3$ in the octave scaled by $3/2^e$, translated by $2^{-e}$. Its coefficient is $(3/2^e)/3$. All preceding states exceed $B$. Apply (4) at $t+\lambda-e\ge3t/4$. The omitted starting class has one binary congruence, and the endpoint and tail errors together are at most $100(t+1)2^{-t/4}$. The model tail can also be included for $r=\infty$ with this allowance. This is the bridge to counting measure. No partial summation in the reverse direction has occurred.

## 4. First failed descent and removal of the height restriction

### 4.1 What is actually counted

**[P]** Put $k_i(x)=\#\{0\le j<i:T^j x\text{ odd}\}$ and $b_i=\lambda k_i-i$. The slope after $i$ steps is $2^{b_i}$. For a binary word $H$ of length $l$, weight $w$ and zero-based indices, composition gives
$$
 2^l T^l x=3^w x+F(H),\qquad
 F(H)=\sum_{H_i=1}2^i3^{w-k_{i+1}},\qquad E(H)=3^{-w}F(H).
                                                                    \tag{6}
$$
Each word fixes the input residue $-E(H)\bmod 2^l$. Two lifts differing by $2^l$ have the same prefix and images differing by $3^w$, hence opposite next parities. Induction from the empty word gives exactly one residue for each word. In particular this is an exact count on $[2^m,2^{m+1})$, not an assumption about independent letters on long orbits.

Assume constants $0<\epsilon,d<1,\ C\ge1,\ A\ge1$ such that
$$
 \#\{y\in[2^m,2^{m+1}): b_i(y)\ge-\epsilon m\quad
                    (0\le i\le\lceil Cm\rceil)\}\le A\,2^{(1-d)m}.        \tag{7}
$$
For $C=1,\ 0<\epsilon<1-\lambda/2$, take $v=(1-\epsilon)/\lambda>1/2$. At the endpoint there are at least $vm$ ones. Each such word has Bernoulli-$v$ mass at least $2^{-mH_2(v)}$. Thus $A=1,\ d=1-H_2(v)$ work. Continuity gives every smaller target exponent below $1-h$ with a positive margin.

**[C]** The rational enclosures in the replay give
$$
 .050044472811669<1-h<.050044472811670,\qquad
 1-H_2((1-10^{-7})/\lambda)>.0500444 .
$$
In the explicit case take $\epsilon=10^{-7}, C=A=1,\ d=.0500444$.

**[P]** From the current octave $m$, run to the first drift strictly below $-\epsilon m$, or fail after $\lceil Cm\rceil$ steps. Restart on success. A successful endpoint is a new global minimum of the slope, by induction across stages. At every such record, including time zero, the original additive term $e_i$ satisfies
$$
                   T^i x=2^{b_i}x+e_i,\qquad 0\le e_i\le i/2.            \tag{8}
$$
Each odd update adds $1/2$, multiplied thereafter by the ratio of the final slope to the slope just after that update. Every such ratio is at most one. The same argument works within one stage. A success ends below
$$
            2^{(1-\epsilon)m+1}+\lceil Cm\rceil/2
                       \le 2^{(1-\epsilon/2)m}
$$
for sufficiently large $m$. For the explicit choice $m\ge10^8$ suffices since $\epsilon m/2\ge5$ and $m/2\le 2^{m/2}$. Before landing or first failure, ranks decrease geometrically. For starts in $I_t$ the full time through the failed test is at most $H=2(C+1)(t+1)/\epsilon$ for high floors. In the explicit case one can use $H=2(t+1)/\epsilon$, since there is no rounding in the length $m$.

Consider a survivor with $r\ge H$, $B\ge 2H$, and $B$ high enough for the rank bound. It must have a first failed stage starting at $y>B$ with $y<2X,\ X=2^t$. Otherwise strict descent of the positive ranks continues indefinitely. At the start of failure, (8) gives $y=Qx+e,\ Q=3^k2^{-i}\ge y/(4X)$. For a fixed $(i,k)$ all possible $x$ lie in
$$
                [(y-H/2)/Q,\ y/Q].
$$
There are at most $1+2HX/y\le4HX/y$ integers there. The clock pairs cost at most $(H+1)^2\le4H^2$. Thus, without summing an unbounded number of inverse levels,
$$
 f_r(t)\le32H^3\sum_{y>B,\ y\ {\rm fails}}\frac1y
       \le32H^3 A\,\frac{2^d}{1-2^{-d}} B^{-d}.                        \tag{9}
$$
The dyadic series starts at $m=\lfloor\log B\rfloor$. Each failed $y$ is charged only with the two elapsed clocks, including $(0,0)$ if necessary. Words and histories are not multiplied into this estimate. The actual minimum may be far below $y$.

### 4.2 A uniform finite-clock transfer

**[P]** The following geometric iteration avoids a stopping-time tail estimate at very large $X$. Fix $0<c<d$, choose $0<\xi<\min(1/2,(d-c)/3)$, and choose integer $P\ge 6$ with $(P-3)\xi>c$. Put $L=B^\xi$. For high enough $B$,
$$
             L/4\ge R^5,\qquad \log B\le L/16 .
$$
The range $t\le L$ is covered by (9) if $r\ge K_0(t+1)$, $K_0\ge\max(100,2(C+1)/\epsilon)$. Empty survival octaves $2^{t+1}\le B$ cost zero. In the explicit case $\xi=10^{-7}, P=10^6, K_0=10^8$ work for every $B\ge B_*$. Indeed $L\ge R^{10}$, $\log B/L$ decreases there and $B>4K_0(L+1)$. On relevant octaves $H\le4\cdot10^7 L$, and $2^d/(1-2^{-d})<100$, for instance by $2^{1/25}>51/50$. Hence $f_r(t)\le2^{100} B^{3\xi-d}$ in this range.

For $t>L$, take $m=\lfloor t/4\rfloor$ independent geometric gaps. Iterate (5) with the budget decremented at each step. To justify iteration only at safe arguments, discard a branch if its gap exceeds a quarter of the current scale or its partial sum exceeds $.60t$. Before either event, all arguments lie in $[.40t,2t]$, all remaining budgets exceed $K_0(t+1)-.60t$, and (5) applies. Its weights are subprobabilities. Discarding the second type of branch costs at most four times the probability of total gap exceeding $.60t$, by positivity of gaps. A discarded large gap already has its full error allowance in (5). On the central event $1.8m\le A_m\le2.2m$ the final scale $t'=t+\lambda m-A_m$ belongs to $[.60t,.98t]$, and $r-A_m\ge K_0(t'+1)$. In particular the clock has never been refreshed. With
$D(t)=\sup_{r\ge K_0(t+1)} f_r(t)$, the estimates give
$$
 D(t)\le\sup_{.60t\le s\le .98t}D(s)
     +m(.40t)^{-P}+16(199/200)^m
 \le \sup_{.60t\le s\le .98t}D(s)+t^{2-P}.                              \tag{10}
$$
The constants are uniform in $B$. For each iteration the depth is finite, as the scale falls by at least a factor .98. Sum errors backwards from the last scale above $L$ to bound the full cost by $L^{2-P}/(1-.98^{P-2})$. This proves $D(t)\ll B^{-c}$, with $D(t)\le 2^{101} B^{-c}$ in the explicit case.

Sum odd octaves ending at $X,X/2,\ldots$ and, for the included endpoint, allow one extra point. Alternatively use $[1,\lfloor X\rfloor+1)$ and divide into half-open octaves. For inputs with exact initial valuation $a$, the odd bound is applied up to $X/2^a$ with budget $r-a$. The sum of the lengths of those odd ranges is at most $2X$ before endpoint rounding, at most $4X$ after. A budget $10K_0\log(2X)$ suffices since $a\le\log X$ and the largest required octave parameter is $\le\log(2X)$. This proves (1) above $B_*$ in the explicit case. Below $B_*$ use $N\le X$. This accounts for the specified $C_0,K$.

**[P]** The original bounded-height argument of 204B uses the same record calculation with $C=1$. For the sparse positive edits there, an edit before the first drop can be counted on the unedited prefix. Through $m$ steps the additive term is $O((3/2)^m)$ and the slope before the drop is at least $2^{-\epsilon m}$. Each candidate edited state gives $O(2^{(\lambda-1+\epsilon)m})$ starts per clock pair and there are $O(2^{\lambda m/32})$ such states. The resulting polynomial times this power is absorbed by the entropy count for small $\epsilon$. An edit at a successful endpoint is charged on the next stage. This establishes the claimed sparse extension when combined with the comparison in §5. It does not grant arbitrary substitutions of offsets in the Subspace argument.

### 4.3 The constants and barrier in 205A

**[P]** The half-slope version asks for $3^j/2^\ell\le1/2$ by rank $m$. Failure requires $j>(m-1)/\lambda$ at time $m$. Weighting at $u$ costs the fixed factor $(u/(1-u))^u$ times $2^{hm}$. Alternatively use $5/8$ for a bound $2\cdot 2^{24m/25}$. The first step of a failure must be odd, and for $m\ge3$ its first odd gap is 1 or 2 since three halvings give $3/8$. A success decreases height by a factor at most $3/4$ for high floors, so the time bound is now quadratic in log-height. For $d_{\rm off}=-1,1,5$ replace (8) by $|e_i|\le5i/2$. On a starting octave with $t\le T=B^{1/300}$, the choice $H=16T^2$ covers at most $4(T+2)$ stages of length $\le T+1$ once $B$ is large. The reciprocal sum is at most $200 B^{-1/25}$. At most $30HX/y$ inputs per clock pair suffice. Including the odd normalization and $(H+1)^2\le4H^2$ gives at most $2^{28}T^6 B^{-1/25}$.

For the precise older constant write $R_1=2^{10\cdot2^{6\cdot 2^{1500}}}$. In (2) take $P=1$ and in the head of (3) use $b^{12}$ in place of $b^{4P}$. Then $2b^6$ replaces the norm bound and $b^{-20}$ bounds the multiplier. The sum is at most $b^{-10}$ for $b\ge R_1^3$, giving the cell error $t^{-8}$ and the one-gap error $t^{-7}$ for $t\ge R_1^5$. The same proofs hold with these three offsets since each is a unit modulo 3, the shift is $d_{\rm off}Y$, and the first $3b$ heights stay above the floor. For $-1$, each positive shortcut is still at least half the input.

For $t>T$ use $g(t)=(T/2)^{-6}-t^{-6}$, set to zero below $T/2$. Concavity above that point gives
$$
 g(t)-\mathbb E g(t+\lambda-G)\ \ge\
 6t^{-7}\big(\gamma-\mathbb E[G\,\mathbf1_{G>t/2}]\big)>t^{-7}.
$$
Indeed the tangent at $t$ is nonnegative at $T/2$, so clipping costs at most its slope times $G$ on this tail. The tail expectation is $(\lfloor t/2\rfloor+2)2^{-\lfloor t/2\rfloor}$. Stop the bounded submartingale $f_\infty-g$ on first entry below $T$, initially at bounded time. Entry is almost sure by the negative drift, also by the exponential clock bounds. Bounded convergence costs at most $64T^{-6}$ above the maximum at scales $\le T$. This proves the older estimate
$$
                F_{d_{\rm off}}(B)\le \min(1,R_1^{40}B^{-1/50}).
$$
Indeed $B\ge R_1^{2000}$ suffices for all the preceding conditions, and below that cutoff the power bound is trivial. The fixed-floor limit is justified next.

**[C]** The scalar checks include $3^5<2^8,\ 2^{408}<5^{125}3^{75}$ for $H_2(5/8)<24/25$, $51^{25}<2\cdot50^{25}$, $21(1-h)>1$, and $2\cdot30\cdot4\cdot200\cdot16^3<2^{28}$. The tower constants are specified by formulas. The replay checks the scalar comparisons. The inequalities for all large parameters follow by the displayed analytic estimates, without constructing the towers.

## 5. Actual natural densities and the two Lean inputs

### 5.1 Convergence on real octaves

**[P]** Let $F$ be any indicator on the positive odds satisfying $F(x)=F(Ux)$ for $x>B$. This includes any union of labels of the first odd landing at or below $B$, with a separate no-landing symbol. Write $f(t)=2^{1-t}\sum_{x\in I_t,\ x\ {\rm odd}}F(x)$. Equations (4)–(5) hold without a deadline. For any fixed $A$ and fixed $B$, they give
$$
                  f(t)=\mathbb E f(t+\lambda-G)+O_A(t^{-A}).             \tag{11}
$$
For uniformity in $B$, use $s=t-\log B$ as parameter in place of $t$, including for $b$, the gap cutoff and the error. The endpoint length is multiplied by $B$, the initial lower bound is $B2^{s-3b}>B$, and period and rounding errors only improve. Thus (11) holds for $f(\log B+s)$ with error $O_A(s^{-A})$ uniformly for all floors and labels.

Work first with fixed floor. Iterate $\lfloor t/4\rfloor=m$ steps for $t$ and $t+j$, $|j|\le t/4$ integral. Stop if the partial clock exceeds $.7t$. Its probability is at most $(11/9)^m(11/10)^{-.7t}$, exponentially small. Until then all arguments are at least $.05t$. Boundedness and increasing the local error exponent by two allow replacement by the unrestricted final expectation to any prescribed inverse power. The total clock has law
$$
              P_m(w)=2^{-w}\binom{w-1}{m-1}\quad(w\ge m).
$$
Its consecutive ratio is $w/(2(w-m+1))$, so it is unimodal with maximum $O(m^{-1/2})$ by the central binomial bound. Its total variation distance to a unit shift equals this maximum by telescoping on either side of the mode. Consequently
$$
 |f(t+j)-f(t)|\ll (1+|j|)t^{-1/2},\qquad |f(t+\lambda)-f(t)|\ll t^{-1/2}.
$$
For the latter use (11), truncating its exponential tail and applying the integer bound at $t+\lambda$. Also $|f(t+v)-f(t)|\ll |v|+2^{-t}$ for $|v|\le1$ by counting changed endpoints and the normalization. Irrationality of $\lambda$ follows from unique factorization. Thus bounded shifts have differences tending uniformly to zero, by a finite net of integer combinations of $1,\lambda$.

The quantitative refinement uses only
$$
       \operatorname{dist}(j\lambda,\mathbb Z)\ge\gamma |j|^{-9}
                    \qquad(0\ne j\in\mathbb Z).                           \tag{12}
$$
This is `Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.distToInt_mul_log2_three_ge_pow_nine`. Its input `Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_nine` takes $K>0,S\in\mathbb N$ and bounds $|S\ln2-K\ln3|$ below by $\ln(4/3)/K^9$. Take $K=|j|$, nearest integer $S\ge0$, and divide by $\ln2$.

With $Q=\lfloor t^{9/20}\rfloor$, pigeonhole $Q+1$ rotations to obtain coprime $p',q$ with $q\le Q$ and $|q\lambda-p'|\le1/Q$. Equation (12) gives $q\gg Q^{1/9}$. The first $q$ multiples of $\lambda$ approximate the permuted $1/q$-grid to within $1/Q$. Using at most $Q$ shifts by $\lambda$, an integer shift $O(Q+|v|)$, and the endpoint modulus yields
$$
          |f(t+v)-f(t)|\ll t^{-1/20}+|v|t^{-1/2},\qquad |v|\le t/8.        \tag{13}
$$
All intermediate arguments are comparable to $t$, and the compensating integer has size at most one quarter of the scale for large $t$.

Small shift differences alone do not imply convergence. Define the oriented integral
$$
                  J(t)=\mathbb E\int_{t+\lambda-G}^{t} f(v)\,dv .
$$
Boundedness and the finite first moment justify integration and expectation, including reversed intervals. Subtract at two arguments and translate the lower-end integrals. The result is the integral of the error in (11). Thus $J(t)$ has a limit with error $O_A(t^{-A})$ for every fixed $A$. By the bounded-shift result and integrable domination $J(t)-\gamma f(t)\to0$. With (13) its error is $O(t^{-1/20})$ by the second moment and the exponential tail. This proves convergence even without (12), and the claimed rate with it.

For a sharp cumulative cutoff, sum the disjoint real octaves ending at $X,X/2,\ldots$. Each has odd weight half its length with the stated normalized mean. Scales below $\sqrt{XB}$ cost $O(\sqrt{B/X})$ after normalization. Then strip initial twos by summing the corresponding odd counts at $X/2^a$, of weights $2^{-a-1}$ summing to one. Discarding $2^a>\sqrt{X/B}$ costs $O(\sqrt{B/X})$, and applying the odd cumulative estimate separately to each retained cutoff preserves the log rate. Endpoint changes cost at most $O((1+\log X)/X)$. Thus for $X/B\to\infty$, the all-start landing distribution differs from its limit by $O((\log(X/B))^{-1/20})$ in total variation, since every union of symbols has the same error bound. Component unions at floor 1 give the same argument. For countably many components the resulting laws are uniformly Cauchy on all subsets. The finite support of one late empirical law captures all but arbitrarily little of every later law, precluding loss of mass. Taking the no-landing label gives exactly $F_1(B)$. Taking the label reaching 1 proves the formula for $\pi_1(X)$.

### 5.2 Alternate comparison directly from 32B

**[C]** In `Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence` the key theorem is `common_short_cylinder_minorant`, not the final theorem about the size of the basin. Here is its full mathematical interface. Given $A\in\mathbb N,\ 0\le\theta<1$, there exist $D\ge1,C>0,h_0\ge2$ such that for every integer $h'\ge h_0$, $b=101(h')^2,\ p_b=101h'$, and integer $0\le k\le b^\theta$, there is a family $g_w$ on $\mathbb Z/3^{p_b}$. It may depend on $k$. It is nonnegative, zero on nonunits and outside $9b\le5w,\ w\le3b$. For every clock $w$ and every lift $z\bmod 3^{b+k}$,
$$
 g_w(z\bmod3^{p_b})\le 3^{b+k}2^{-w}
 \#\{\mathbf e:\ |\mathbf e|=b,\ e_i\ge1,\ \sum e_i=w,\
          Y_b\le b^D,\ Y_b\equiv z\bmod3^{b+k}\},
 \qquad \sum_w\langle g_w\rangle\ge 1-C b^{-A}.                         \tag{14}
$$
Here $\langle\cdot\rangle$ is the normalized counting mean. The theorem takes no conjectural mixing hypothesis. The recursion $Y(e::w)=2^{-e}(1+3Y(w))$ is exactly the orientation of both `realBackOffset_cons` and `backPoint_cons`.

**[P]** For each input cell $a\bmod3^k$, odd endpoint $v$ and clock $w$, apply (14) at $z=v-Qa$, $Q=3^b2^{-w}$. For a constant odd offset $d_{\rm off}$ prime to three use $z=d_{\rm off}^{-1}(v-Qa)$. The coarse residue is $d_{\rm off}^{-1}v$ since $p_b\le b$. Reduction modulo $3^i$ gives integrality of every reversed prefix, as later terms contain $3^i$. For offsets $-1,1,5$ restrict to
$$
           QX+5b^D\le v<2QX-5b^D .
$$
This ensures the input lies in $I_t$, and the endpoint dominates every partial offset. There are at least $g_w(d_{\rm off}^{-1}v)/(3^kQ)$ starts for this pair $(w,v)$. Multiplying by the input cell normalization $2\cdot3^k/X$ gives a common submeasure **on the pushed-forward pairs**, independent of the input cell. Distinct words cannot use the same start. The total common mass is at least
$$
        1-Cb^{-A}-O((b^D+3^{p_b})2^{-t+3b}).
$$
Indeed one may discard incomplete odd periods of length $2\cdot3^{p_b}$ at either end. The cost at each clock is the displayed relative error times $\langle g_w\rangle$. Averaging (14) over all lifts gives $\langle g_w\rangle\le P_b(w)$, so these means sum to at most one. The total cell mass is $1+O(3^k2^{-t})$.

Choose $b=101\lfloor\sqrt{\alpha t/101}\rfloor^2$ for small fixed $\alpha>0$, $k=\lfloor t^\beta\rfloor,\ 1/2<\beta<\theta<1$. Then $k\le b^\theta$ for large $t$, and all earlier heights exceed $B$ for $B\le2^{t/2}$. Smaller precisions follow by averaging. For $O(Y^\sigma)$ edited inputs through $Y$, the loss in one cell is
$O(3^k2^{-t+3b+\sigma(t+3b)+O(1)})$
by at most $2^i$ inverse branches at shortcut time $i$, summing $i\le3b$ to the first edit. Take $3\alpha(1+\sigma)<1-\sigma,\ 3\alpha<1/2$. One-gap smoothing must also charge the edited sources themselves, of relative size $O(2^{-(1-\sigma)t})$. For the moving floor use $t-\log B$ as before. The edit cost gains a factor $B^{\sigma-1}$.

Restoring the incomplete periods gives the mixture of normalized odd cells at scales $t'=t+\lambda b-w$ with weights $3^{-p_b}g_w(d_{\rm off}^{-1}z)$. Their sum is at most one. Each $t'$ is in $[\rho t,\rho't]$ for some $1/2<\rho<\rho'<1$, since $1.8>\lambda$. The child precision $p_b=O(\sqrt t)$ is admissible for another comparison there. For $t>B^\xi$, $B\le2^{t'/2}$ uniformly at large $B$. The resulting inequality is (10) with error $O_A(t^{-A})$ and these two contraction factors. This verifies 204B line 583. It also explains why the logarithmic error of the *limiting* law in line 561 would by itself be insufficient. The smaller, summable errors occur before taking a limit.

### 5.3 Positivity and the direction of the atom inequality

**[P]** For clarity we prove the unmarked part of 204B (2), which suffices for positivity. Fix $B\ge1$, odd unit $y\le B$, $t=\log(X/B)$ large, $|n-t/\gamma|\le\sqrt t$. Require clock $s_y=1+\lfloor\log(X/y)+n\lambda+1/2\rfloor$. Starting at $y$, reverse with $v\mapsto(2^e v-d_{\rm off})/3$. For a length $b$ block of clock $w$ give each word weight $Q=3^b2^{-w}$. The lift calculation supplies weight at least $3^{-k}g_w(d_{\rm off}^{-1}v)$ in each desired next residue modulo $3^k$. Retain fractions to attain equality separately in each clock and residue. No word contributes to two child residues.

Use (14) with $A=3,\ \theta>1/2$, taking $\theta>\beta$ too if requesting a final cell modulo $3^K,\ K\le t^\beta,\ \beta<1$. Let $b_j=4^jb_0$ with $b_0=101h_0'^2$ sufficiently large. Write $n=r_0+\sum_{j=0}^J l_j b_j,\ 1\le r_0\le b_0,\ H\le l_j\le5H$, $H\ge100$ fixed. After choosing the residue $r_0$, the $m$-digit sums fill $[H(4^m-1)/3,5H(4^m-1)/3]$ by induction and these intervals overlap for consecutive $m$. Use blocks in increasing order, requesting the next coarse precision and finally $K$. The last length is comparable to $n$. The precision inequalities hold by enlarging $b_0$ and then $t$. The total deficit is at most $5HC\sum b_j^{-3}<1/10$.

Use the $r_0$ initial steps to reach a unit $M$ maximizing the first block's total $g$, hence of mass at least $1/2$. For a unit parent, one parity of $e$ makes the inverse integral. Adding two to $e$ runs through every residue modulo $3^p$ in $3^p$ trials because $v_3(4^j-1)=1+v_3(j)$ by cubing and the geometric sum. Start the first search at $\lceil\log(B/y)\rceil+C_1$, the remaining ones at 4. Use any unit until the last search. Then $M\asymp B,\ s_0=\log(B/y)+O(1),\ Q_0=3^{r_0}2^{-s_0}\asymp y/B$. All seed parents exceed $B$. The absolute translation over the seed is at most $5\cdot 2^{-e_1}/(1-3/16)$.

Within a block the partial offset is at most $b^D$ and the multiplier at most $2^b$. A completed block has multiplier at most $2^{-b/5}$. At scale $b_j,\ j>0$, the preceding scale already contributes at most $2^{-Hb_j/20}$. Thus the further absolute translation measured at $M$ is bounded by
$25H(b_0^D+\sum_{j>0} b_j^D 2^{-Hb_j/20})$.
Choose $C_1$ last, so the translated contribution at $y$ is below $y/50$ at every prefix and $Q_0 2^{b_0}<y/(4B)$. Every later vertex therefore exceeds $B$. Finally $2^{s_y}y/3^n\in[\sqrt2 X,2\sqrt2 X]$, leaving the start in $[X,4X]$ after the translation.

The retained weight at the desired clock and cell is $Q_0 3^{-K}$ times the convolution of the first $g$-sequence at $M$ and all subsequent $\langle g\rangle$-sequences at $s_y-s_0$. This follows by summing the equal weights over the next residue at each step. The middle factors retain at least $1/2$ mass within $4\sqrt n$ of twice their total lengths, by variance $2n$ or less and the summed deficit. The first clock varies in a fixed finite set. The required last clock differs from twice its length by $O_H(\sqrt n)$, since $t-\gamma n=O(\sqrt t)$. The ratio of consecutive $P_b$ values above shows values throughout such a central window are comparable, by multiplying $O(\sqrt b)$ ratios $1+O(b^{-1/2})$. Chebyshev on an enlarged window gives a lower bound $\gg b^{-1/2}$. The defect $Cb^{-3}$ preserves it. Hence the retained weight is $\gg (y/B)3^{-K}/\sqrt t$. Each full word has weight $\asymp y/X$, so there are $\gg X/(B3^K\sqrt t)$ starts. Distinct first-landing depths are disjoint. Sum over the central depths and take $K=0$. This gives
$$
       \nu_B(y)\gg 1/B,\qquad p>0\quad\text{by taking }B=y=1 .
$$
This supplies only a **lower bound** on the count of starts. It is never inverted in (9). The passage from octaves to $\nu_B$ is justified by §5.1 before taking this limit.

### 5.4 The explicit lower constant and the use of harmonic mass

**[P]** For completeness the smaller explicit lower constant in 205A, Appendix A, can be obtained without assuming (14). Keep $R_1$ from §4.3 and write $S_1=2^{6\cdot 2^{1500}}$. For each of the offsets $d=-1,1,5$ set
$$
 \rho_k(x)=3^k\Pr(dY_k=x\bmod3^k),\qquad
 c_*=2^{-3^{R_1^4}-4}.
$$
We verify $\nu_B(y)\ge c_*/B$ for odd units $y\le B$. First, $\|\rho_k-\rho_{k-1}\|_1\le k^{-8}$ for $k\ge R_1^2$, with densities lifted to common precision. Repeat §3.2 modulo $3^k$ with cutoff $k^{10}$ and $P=1$. The tail of length $l=\lfloor k/12\rfloor$ now has multiplier at most $(R_1/l)^{35}\le k^{-16}$ by (2) at the natural conductor. The head norm is at most $2k^5$, and there are at most $3k$ retained head clocks. There is no need to prescribe a tail clock here. The omitted mass costs at most $4e^{-(k-l)/200}+2k^{-9}/3$ after projection. Truncation of the last term gives exactly the projection $\rho_{k-1}$. Summing increments gives $\|\rho_q-\rho_k\|_1\le k^{-7}$ for $q\ge k$.

Write $b_0=2^{22},\ b_i=b_0 2^{\lfloor i/100\rfloor},\ s_i=\sum_{j<i}b_j,\ C'=2^{10b_0}$. Keep blocks whose clocks lie in $[1.8b_i,3b_i]$. A terminal block can have any length in $[b_i,3b_i]$ with the same proportional test. We have $100(b_i-b_0)\le s_i\le200b_i$. For any prefix of a retained history, both the multiplier and the unsigned offset $Y$ before multiplication by $d$ are at most $C'$ since completed blocks contribute at most $2^{-s_i/5}$ before block $i$, and
$$
 \sum_i 2^{3b_i-s_i/5}\le100\sum_{j\ge0}2^{20b_0-17b_0 2^j}<C'.
$$
The bound within a block follows by summing $(3/2)^j/3$ over its possible partial length.

For a root $M$, sum the weights $Q_{s_i}\rho_{b_i}(x)$ over retained integral inverse histories of length $s_i$ ending at $x=(M-dY_{s_i})/Q_{s_i}$, and call this sum $Z_i(M)$. It is defined on residues modulo $3^{s_i+b_i}$ before any positivity test. A word of clock $w$ requires exactly one class for $M$ modulo $3^{s_i}$ and the remaining lifts give uniform endpoint residues, since the multiplier after division by $3^{s_i}$ is a power of two. Its mean contribution is $2^{-w}$. Thus $Z_i$ has mean at least $1-\sum_j 2e^{-b_j/200}>.99$.

Take $N=2000S_1$, so $b_N=b_0 R_1^2$ and $q=s_N+b_N\le R_1^3$. Pick a class with $Z_N\ge.99$. Use the unit sweep in §5.3 to reach this class at $M=(2^e y-d)/3$, searching from $e\ge\lceil\log(128 C'B/y)\rceil$. The search adds at most $2\cdot3^q$ to this lower endpoint, so
$$
                 40 C'B\le M\le 2^{2\cdot3^q+10b_0+8} B
                        \le 2^{3^{R_1^4}}B .
$$
Every retained integral prefix stays above $B$ by $(M-5C')/C'>B$.

For $i\ge N$, the weighted endpoint histogram at any precision $j\le3b_i$, expressed as density relative to uniform residues, is bounded by $2^{11b_0} b_i$. Indeed at fixed clock the multiplier $Q$ satisfies $3^j Q\le1$ by $s_i\ge100(b_i-b_0)$. The endpoint interval has length at most $5C'/Q$ because the sign of $d$ is fixed. Each endpoint determines its history by forward determinism. A residue therefore receives normalized weight at most $5C'+1$, and there are at most $3s_i+1$ clocks.

Append $r$ gaps with endpoint weight $\rho_h$, where $b_i\le r\le r+h\le3b_i$. Before retention this function on old endpoints is $\rho_{r+h}$ by splitting the reverse word. Retention costs at most $2e^{-r/200}$ in normalized $L^1$ by the same mean calculation. Relative to $\rho_{b_i}$ the cost is at most $2b_i^{-7}$. The histogram bound therefore charges at most $2^{11b_0+1}b_i^{-6}$ to the change. Use $(r,h)=(b_i,b_{i+1})$ for the next block, and $(r,h)=(n-s_i,0)$ for an arbitrary final depth $s_i+b_i\le n<s_{i+1}+b_{i+1}$. The errors from $N$ onward sum to less than $.01$ by the geometric schedule. Thus every $n\ge s_N+b_N$ has retained weight at least $1/2$.

The endpoints at a given depth contribute reciprocal mass at least $1/(4M)$, since $x\le 2M/Q_n\le2M2^{3n}$. Different depths are disjoint by the first visit to $y$ through $B$ at depth $n+1$. Through $X=2M2^{3L}$ these starts therefore contribute at least $(L-s_N-b_N+1)/(4M)$. **The ordinary density already exists by §5.1.** For a set of density $a$, summation by parts gives reciprocal mass $(a+o(1))\ln X$. Hence $\nu_B(y)\ge1/(12M\ln 2)\ge c_*/B$. This argument uses the implication from natural density to logarithmic asymptotics only after establishing the former independently.

## 6. Separation and the higher moment count

### 6.1 The external input and fixed forms

**[P]** For the improved rate we use the following classical theorem. For each $v\in\{\infty,2,3\}$ fix a basis of rational linear forms on $\mathbb Q^m,\ m\ge2$. If $\delta>0$, all nonzero integral vectors with
$$
              \prod_v\prod_{i=1}^m |L_{iv}(x)|_v\le\|x\|_\infty^{-\delta}
$$
are contained in finitely many proper rational subspaces. Here $|p|_p=1/p$. See [Schlickewei's theorem in Evertse, Theorem 11.1.2, p. 103](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2) and the rational formulation in [*Times 2, 3 mod Q*, Theorem 5, p. 379](https://publications.hse.ru/pubs/share/direct/809451625.pdf#page=379). The forms must be fixed, and the theorem supplies no effective height cutoff here.

We count rows starting in an arbitrary interval of length $2^n$. Divide times and log drifts by $n$ in this section. All clocks are at most a fixed constant times $n$. Products $nl_i,ns_i$ denote actual integer lengths and cut times after rounding. A bound of exponent $a$ means $\le2^{na+o(n)}$, with all auxiliary parameters fixed first. At any fixed number of cuts, times and odd counts through $Cn$ have polynomially many possibilities. Work in one class with these values fixed. For each balanced integer combination of a bounded number of rows with fixed coefficients summing to zero, write $W_t$ for its value at time $nt$, $D_t=2^{-b_{nt}}W_t$ when the counts agree. The translate cancels at time zero. Between common cuts $s,t$,
$$
            |D_t-D_s|\ll n\,2^{-\min b_i},                              \tag{15}
$$
where the minimum is over the segment in all participating rows and $b_i$ here is unscaled. Indeed the change in one normalized state at an odd step $i$ is $2^{-b_i}/3$, and zero at an even step. If two words agree on a block, the forcing for their difference cancels exactly there.

**[P] Separation lemma.** Take ordered disjoint observations of lengths $l_i$ at times $s_i$, starting drifts $u_i=b_{ns_i}/n$, with $2^{nl_i}\mid W_i$, where actual integer lengths and counts are understood. Suppose that a zero forces all zeros, $D_1$ has exponent at most 1, and $D_{i+1}-D_i$ has exponent at most $-d_i$. If
$$
 d_i,\ u_{i+1}\ge u_i+\Delta_i,\qquad
 \sum_{i=1}^r l_i>1+u_r-\sum_{i<r}\Delta_i                            \tag{16}
$$
with fixed positive slack in the last inequality, then all $W_i=0$ for large $n$, provided the $D_i$ are of at most exponential size. Errors bounded by $\kappa$ in the first inequalities are allowed with extra slack $2r\kappa$.

For a contrary sequence, write $K_i=k_{ns_i}, K=K_r$. The integral coordinates
$Y_i=3^K D_i=3^{K-K_i}2^{ns_i}W_i$
are all nonzero. Choose a rational subspace of minimal dimension $m$ containing such points for infinitely many $n$. Its coordinate functionals are nonzero. Use the earliest independent indices $i_1<\cdots<i_m$ at 3 and the latest $j_1<\cdots<j_m$ at 2, obtained by greedily scanning from opposite ends. For each index the prefix and suffix ranks through it sum to at least $m+1$ because their spans intersect in a nonzero functional and together span the dual. Hence the index intervals $[i_b,j_b]$ cover the observations, with $i_b\le j_b$. At infinity use $Y_1$ and $Y_{i_b}-Y_{i_b-1}$ for $b>1$, subtracting the immediately preceding observation. Triangularity in the earliest basis proves independence.

Projecting to the earliest coordinates gives integral points in dimension $m$. All three systems are fixed rational forms there. At 3 each chosen coordinate saves $\lambda(K-K_{i_b})/n$ in the exponent, at 2 it saves $s_{j_b}+l_{j_b}$, and at infinity the common $3^K$ occurs $m$ times. The product exponent is at most
$$
 1-\sum_b(s_{j_b}+l_{j_b}-s_{i_b})+\sum_b u_{i_b}-\sum_{b>1}d_{i_b-1}.
$$
The spans cover all lengths. For $b>1$, telescoping gives $u_{i_{b-1}}-d_{i_b-1}\le-\sum_{i=i_{b-1}}^{i_b-1}\Delta_i$. The remaining $u_{i_m}$ is bounded by $u_r-\sum_{i=i_m}^{r-1}\Delta_i$. This leaves a strictly negative exponent even with the indicated errors. The projected height is at most $2^{O(n)}$. For $m\ge2$ the theorem contradicts minimality, while in dimension one a nonzero integer has product over these places at least one before fixed rational factors. Bounded heights cannot evade the argument. This proves (16).

### 6.2 Encoding actual tuples

**[P]** Fix integers $k,j\ge2$, put $\tau=1-1/k,\ s=1-1/j$. Use $M$ data blocks of length $l=(1+\sigma)/M$, followed by a final block called the guard, of length $g$. The first block begins at time zero. Denote the data starting and ending drifts by $u_i,v_i$, and the guard starting drift by $u_{M+1}=z$. For now assume the following properties, up to $O(1/n)$ for integral times.

1. Throughout the data block the scaled drift is at least $u_i-\eta$, and from its end to the next start it is at least $u_{i+1}$. Also $u_i-\eta\le u_{i+1}\le v_i$.
2. The guard stays above $z-\eta$, with $z\ge-\eta,\ z\le(\lambda-1)(1+\sigma)$, and $g=s(1+z)+2\sigma>z$ with fixed slack.
3. Partition the data indices into $j$ classes so each class $A$ satisfies
$$
                  g+\sum_{i\in A}(l+\Delta_i)>1+z+\sigma/2,\qquad
                  \Delta_i=u_{i+1}-u_i.                              \tag{17}
$$
The tolerance $\eta$ will be arbitrarily small for fixed $M,\sigma$.

Two rows sharing all data words coincide. Indeed their differences at data starts have the binary divisibilities of (16) by (6). By cancellation on the shared word and (15) on the following gap, successive normalized errors have exponent at most $-u_{i+1}$. A nonzero normalized difference has magnitude at least $2^{n(l-u_i)+O(1)}$, so a zero propagates in both directions for $\eta\ll l$. The first difference is at most $2^n$. Use (16) through the last data start, with increments telescoping and total length $1+\sigma$.

Form ordered $k$-tuples agreeing internally on the guard word. Repetitions are allowed. For each tuple its group is the vector of $k-1$ guard-start differences from its first row. On data block $i$, label each such pair by
$$
 \left(f\bmod2^{nl},\ \left\lfloor f\,2^{-nl-n(v_i-u_{i+1})}\right\rfloor\right),
                  \quad f=F(H_b)-F(H_1).                               \tag{18}
$$
Here the actual length is used, and the second scale exponent may be rounded to an integer.

**[P] One class of labels fixes the group.** Compare two tuples with equal labels on that class, for a fixed pair coordinate. For their difference of differences, matching first bins gives the binary divisibility at each selected data start because the weight is common. Internal guard agreement gives guard divisibility even if the two guard words differ. Matching second bins gives normalized forcing discrepancy at most of exponent $-u_{i+1}$ on the selected block. Until the next selected start or guard, (15) costs at most exponent $-u_{i+1}+O(M\eta)$ by property 1. A zero propagates backwards since $l-u_i>-u_{i+1}+O(M\eta)$. A zero at an earlier observation forces zero at the guard since a nonzero guard difference has normalized exponent at least $g-z>0$ and subsequent accumulated errors have exponent at most $O(M\eta)$. Thus the zero condition holds. The first selected normalized difference has exponent at most 1 by (15) from time zero. In (16) take the original $\Delta_i$ for each selected index, even across skipped blocks. Property 1 bounds the next observed drift below by $u_i+\Delta_i-O(M\eta)$. Equation (17) gives the required slack. This proves the assertion.

**[P] Conversely**, for a fixed group compare any two corresponding differences. Propagating backwards from the guard using (15) gives uncertainty of exponent $O(M\eta)$ in the *unnormalized* data-start difference and $v_i-u_{i+1}+O(M\eta)$ at the end. Thus there are at most $2^{O(M\eta)n+o(n)}$ possibilities for the integer starting difference, which determines the residue bin by (6). Conditional on that difference, the end uncertainty divided by the second bin width in (18), using (6), costs only the same order. The full label multiplicity per group is $2^{O_{M,k}(\eta)n+o(n)}$.

Let $L$ be the number of retained rows, $D$ the number of guard words, $R_i(c)$ the count of $k$-tuples of data words on the fixed weight slice with binary score-difference vector $c$, and $E_i=\sum_c R_i(c)^j$. Convexity gives at least $L^kD^{1-k}$ common-guard tuples. In each group, for each class sum products of piece counts over its realized full labels. Multiply these $j$ sums to upper bound its tuples by identification. Sum over groups and use Hölder with exponent $j$. Raising each class sum to $j$ costs at most its label multiplicity to power $j-1$ times the sum of powers. The sets of class labels are disjoint across groups. Forget the real bins after taking powers, using $\sum a_i^j\le(\sum a_i)^j$. Thus
$$
             L^kD^{1-k}\le 2^{O_{M,k,j}(\eta)n+o(n)}\prod_i E_i^{1/j}.      \tag{19}
$$

### 6.3 Independent probabilities used only to count words

**[P]** Let $\nu$ be the law of $E$ modulo $2^m$ on a Bernoulli-$q$ word of length $m$, $1/2<q<1$. Put
$$
 \begin{split}
 e&=\sum_{c_2,\ldots,c_k}\left(\sum_x \nu(x)\prod_{b=2}^k\nu(x+c_b)\right)^j,\\
 A_q&=u\log(q/(1-q)),\qquad C_q=-u\log q-(1-u)\log(1-q).
 \end{split}
$$
All sums are cyclic. For $j$ copies of $k$ independent words, equality of the binary difference labels on the common weight slice is equivalent to equality using $E$, since the normalizing factor is the same odd unit. Drop the weight constraints for the probability upper bound, retaining equality in the $E$ coordinates. Condition on the prefixes before each fresh chunk of $m$ bits. Since
$E(HJ)=E(H)+2^{|H|}3^{-\mathrm{wt}(H)}E(J)$,
the next difference vectors, given agreement below, have fixed translations and row-specific unit multipliers on independent samples from $\nu$. Hölder across the $j$ copies bounds agreement by the geometric mean of their $j$-power sums. For one vector's law that sum equals the probability that $j$ independent copies coincide. Equivalently the $j-1$ differences from copy one are identical across all $k$ rows. Each row law is a unit permutation of one common vector law. Hölder across rows gives at most the unscaled probability $e$. This holds after every history, with carries included in the translations.

Iterate over complete chunks, discard the last incomplete one, and divide by the common probability of a word tuple on the desired slice. Using $\lambda w-nl=n(v_i-u_i)$ gives
$$
 \frac{\log E_i}{kjn}\le l\left(C_q+\frac{\log e}{kjm}\right)-A_q(v_i-u_i)+o(1).
$$
The guard slice has $\log D/n\le hg+O(\eta)+o(1)$ by weighting at $u$ since its drift is at least $-\eta$. Now $\sum(v_i-u_i)\ge z$ and $Ml=1+\sigma$. Hence (19) yields
$$
 \frac{\log L}{n}\le
 \underbrace{\tau s h+C_q+\frac{\log e}{kjm}}_{\mathcal F}
     +(\tau s h-A_q)z+O(\sigma)+O_{M,k,j}(\eta)+o(1).                    \tag{20}
$$
The constant on $\sigma$ is independent of $M$. No independence of actual Collatz windows has been assumed.

## 7. The failed search in 210A and its repair

### 7.1 A counterexample to the inference

**[R]** The test in 210A line 165 protects $2n$ clocks from a successful start. The test after the next data block begins later, so its last portion was never protected. Bounding the *number* of downward searches does not bound the *size* of an individual drop.

**[P]** Take $n$ a multiple of 1000, block length $n/100$, $\sigma=1/10,\ M=110,\ \eta=1/1000$. Use all ones on the first block. Next use $2n$ letters with cumulative weight $\lceil t/\lambda\rceil$ at each local integer time $t$. This is a word because the increments are zero or one. It keeps its additional drift in $[0,\lambda)$. Follow with $4n/1000$ zeros, then a new word with the same ceiling rule for as long as desired. The total drift never goes negative since $(\lambda-1)/100>.004$. The first test after the first block succeeds immediately. The test after the second block sees the entire zero run. The new minimum is its end, where the next test succeeds. The loss from the second start to the third is at least $.004n-\lambda>\eta n$ for large $n$. This construction also works with arbitrarily small fixed $l$, a zero run of length about $0.4ln$, and $\eta\ll l$. By (6) every finite prefix has a positive integral lift. No conjecture about a typical path is involved. This refutes the search invariant. The population estimate requires a separate argument.

**[C]** The replay constructs the positive lift at $n=1000$ explicitly as $-F\,3^{-w}\bmod 2^{6014}$, checks all 6014 iterated parities, nonnegative drift, the old minimizing time 2014 and a loss exceeding two bits against an allowance of one.

### 7.2 Nested lookahead

**[P]** Choose $k=3,\ j=4$. Fix $0<\sigma<1/10$, then $M$ large with $\lambda l<\sigma/4,\ l=(1+\sigma)/M$, then $0<\eta\ll l,\sigma/M^2$. Set
$$
 J=\lceil 2/\eta\rceil+3,\qquad H_{M+1}=2,\qquad
 H_i=2+(J+1)H_{i+1}\quad(i=M,\ldots,1).
$$
These are finite constants independent of $n$. Demand $b_t\ge-\eta n$ through $H_1n$. At the start of block $i$, maintain that the drift for the entire following $H_i n$ steps is at least the starting drift minus $\eta n$. This is true initially. Use $\lfloor ln\rfloor$ letters for the data. From the end, test the next $H_{i+1}n$ clocks. If any drift falls by more than $\eta n$, move to a minimum of this test and repeat. Otherwise accept this start for the next observation.

Every move is to a record since the data end. The first $J$ tests fit in the reserved interval even if every move consumes a full test. Their total possible drop is at most $((\lambda-1)l+\eta)n$ by the invariant and the maximal rise of the data block. This precludes $J$ failures. The accepted start therefore has the invariant for $H_{i+1}n$, and it is a minimum over the gap. In particular $u_{i+1}\ge u_i-\eta$ and $u_{i+1}\le v_i$. The guard has a protected interval of length $2n$. The guard start satisfies $-\eta\le z\le(\lambda-1)(1+\sigma)$. Thus $g=\tfrac34(1+z)+2\sigma<2$ and $g-z$ has fixed positive slack.

Freeze all selected times and counts, then the guard count. There are only $n^{O_M(1)}$ classes with constants depending on the fixed horizon. Assign the weights $l+\Delta_i$ greedily to a currently lightest of the four classes. The weights are positive and at most $\lambda l+O(1/n)$, so the loads differ by at most $\sigma/3$ for large $n$. Their sum is $1+\sigma+z+O(M/n)$. Even the smallest load, added to the guard, exceeds $1+z+\sigma/2$. All conditions of (17) hold. Rounding changes only $o(1)$ in the exponents. A large fixed $H_1$ increases the polynomial prefactors and the eventual clock constant, without changing the limiting exponent.

### 7.3 Certificate for the general drift bound

**[P]** Use $m=11,\ q=157/250,\ k=3,\ j=4$. The input residue distribution is the reflection of $\nu$ by (6). Reflection does not change $e$. Scale by $D=2^{17}/q^{11}$ and round each mass up to obtain $b_x=\lceil Dq^{w(x)}(1-q)^{11-w(x)}\rceil$. Define
$$
 P_3=\sum_x b_x^3,\quad S(a,b)=\sum_x b_xb_{x+a}b_{x+b},\quad
 d_{ab}=\lceil2^{32}S(a,b)/P_3\rceil,\quad
 t_0=2^{38},\quad t_i=\lceil t_{i-1}d_{ab}/2^{32}\rceil .
$$
Hölder gives $S\le P_3$. Positivity and directed rounding give
$$
                    e\le (P_3/D^3)^4\,2^{-38}\sum_{a,b}t_4 .
$$
This finite expression can be checked by direct nested sums. No search optimum is used.

**[C]** The replay sums the full $2048^2$ ordered shift pairs, identifying only $(a,b)$ with $(b,a)$. It checks $\sum_{a,b}S(a,b)=(\sum b_x)^3$, and a smaller direct enumeration checks the rounding. The values are
$$
 P_3=17975924924906859,\quad \sum t_4=555773465815258,\quad
 \mathcal F\le .927805017263827,\quad A_q>.4766434,\quad h/2<.475 .
$$
The displayed cost is an upper estimator. For all logarithms the replay normalizes the rational input to $x\in[1,2]$, puts $y=(x-1)/(x+1)$, and sums the first 52 terms $2y^{2i+1}/(2i+1)$ rounded down at denominator $2^{132}$. The remaining tail is at most $2\cdot3^{-105}/(105(1-1/9))<2^{-132}$. Adding 53 units encloses the true natural log. Divide by oppositely rounded bounds for $\ln 2$. Entropy is decreasing past $1/2$, and $C_q$ is decreasing as a function of $u$, so endpoints give directed enclosures.

**[P]** In (20) the coefficient of $z$ is negative, $z\ge-\eta$, and $0.927805018$ has strict slack over the certificate. First take $\sigma$ sufficiently small, then $M$, then $\eta$ sufficiently small for all errors and (16), then let $n$ grow. This gives (7) with $C=H_1,\ \epsilon=\eta,\ d=1-.927805018$, absorbing the finite initial ranks into $A$. Uniformity over translates follows by the same contrary-sequence argument, since only balanced differences entered. One may weaken $d$ to $.072194$. In §4 take $c=.07219,\ \xi=1/2000000,\ P=150000$. Then $3\xi<d-c$ and $(P-3)\xi>c$. This proves the repaired claim, through the finite clock and hence for the full minimum. Nothing in this proof asserts that a closed orbit or a simple escaping orbit exists.

**[P] Check on the original finite-clock transfer.** In 210A (9) the clock $r$ is integral. Survival bounds the log correction per odd input by $\log(1+1/(3B))$, so the strict binomial test there is necessary and the factor $\lceil X/2^r\rceil$ is correct. In lines 239–250, when $r\le .04s,\ \log B\le.95s$, all inputs survive, and otherwise the $3\lfloor s/1000\rfloor$ cutoff fits. For $\log B\le .93s,\ e\le .01s$ the new scale is at least $.99s$, and $.95\cdot.99>.93$. Thus the one-gap comparison applies with budget $r-e$. Lines 252–258 use a clipped concave function with exponent $2-D$, whose derivative is $(D-2)s^{1-D}$. The discarded first moment is exponentially small as in §4.3. After $\lceil10s\rceil$ gaps, failing to enter below $L$ requires a sum below $s+\lambda\lceil10s\rceil-L<1.8\lceil10s\rceil$. A sum exceeding $30s$ is above $2.2\lceil10s\rceil$ for large $s$. Both tails are exponentially small. Before entry the scale is at most $s+(\lambda-1)\lceil10s\rceil<8s$. This justifies the original clock reserve as well, with the enlarged constant in (7). Equation (10) of the present report gives an alternative that needs no random first-entry horizon.

## 8. Independent check of the two-piece exponent in 207B

**[P]** We spell out this alternative since the guard selection in §7 is unnecessary for it. In 207B the sets $A_n(t)\subseteq B_n(t)$ require non-descent and distinctness, and $A_n$ also excludes earlier sources. Neither set on its own is a sufficient exceptional set for ordinary survival. The actual proof bounds every start in an interval of length $2^n$ with $b_i\ge-o(n)$ uniformly for $i\le1740n$. In particular this covers failures of the half-slope test, including cycles and mergers.

Pass to a sequence attaining the limiting upper counting exponent $\rho$, assuming it positive. Freeze the counts at mesh spacing $\lceil\sqrt n\rceil$. There are at most $(1740n+1)^{O(\sqrt n)}=2^{o(n)}$ classes. The scaled drifts in the largest class differ uniformly by $O(n^{-1/2})$ and have slopes in $[-1,\lambda-1]$. A subsequence converges uniformly to a nonnegative Lipschitz profile $b$ starting at 0, by a diagonal subsequence on a dense countable set and the common Lipschitz bound. Freeze exact counts at any further fixed finite cuts at polynomial cost.

Use data intervals $I=[0,x), J=[r,e),\ e=r+y,\ x+y=1,\ r\ge x$, and guard $[s,s+g)$ with $s\ge e$. In this section only, write
$$
 v=b(x),\quad u_0=b(r)=\min_{[x,r]}b,\quad m_0=\min_{[r,e]}b,\quad
 w=b(e),\quad D=w-m_0,\quad \delta=u_0-m_0,\quad z=b(s)=\min_{[e,s]}b.
$$
Balance $x+u_0=y+D=g_0=(1+u_0+D)/2$. Initially $r=x$. The left side of $2x+b(x)=1+b(1)-\min_{[x,1]}b$ increases strictly and the right side does not increase. The endpoint signs give a unique root $\chi$. Always $u_0\le(\lambda-1)x,\ D\le(\lambda-1)y$, giving $x,y\in[1/(1+\lambda),\lambda/(1+\lambda)]$, $g_0\le\lambda/2<.793$. Choose $g>g_0$ arbitrarily close, before taking $n$ large. Starting from $e$ move to a minimum on the proposed guard while the terminal drop exceeds $w/N$. Nonnegativity forbids $N$ failures. Thus $b(s+g)-z\ge-w/N$ within $e+Ng$. Only the final guard uses this test.

**[P] Two-observation separation.** For balanced state combinations $X,Z$ at $a_0,s$, with initial drift $b_0$, terminal drift $z$, lengths $l,g$ of binary divisibility, and propagation error of exponent $\le z-M_0$, form $U'=3^{k_{ns}-k_{na_0}}X,\ V'=2^{n(s-a_0)}Z$. Write $L=s-a_0$. Their upper exponents are $1+L+z$, and that of their difference is $L+z-M_0$. Using both coordinates at 2 and 3, and $U',U'-V'$ at infinity, gives product exponent
$$
                         1-l-g+b_0+z-M_0 .
$$
If this is strictly negative and $l>b_0-M_0,\ g>z-M_0$, every nonzero coordinate dominates the discrepancy. Either both vanish or the ratio tends to one. The theorem of §6.1 leaves finitely many rational lines. The only possible persistent line is equality, where a nonzero common multiple of $3^{k_{ns}-k_{na_0}}2^{n(L+g)+O(1)}$ is too large when $l+g>1+b_0$. Replacing the initial exponent 1 by $\alpha>0$ replaces both corresponding thresholds by $\alpha$.

Rows sharing $I,J$ are determined up to $2^{o(n)}$ choices. Subdivide the input interval into $O(2^{\varepsilon n})$ parts, use $\alpha=1-\varepsilon$ from 0 to $r$, $l=x,\ g=y,\ M_0=u_0$. The common first piece cancels forcing and the gap minimum gives the required error by (15). Let $\varepsilon\downarrow0$. This handles equality of the total data length with 1.

Group tuples by the differences at **both** $r,s$. Use (18) with bin exponents $v-u_0,\ w-z$ on $I,J$. For equal first-piece labels the error exponent at $r$ is at most 0, and at $s$ at most $z-\min(m_0,z)\le D$. From 0 to $s$ use $M_0=\min(m_0,z)$, $g>y+D$. The initial and guard differences of differences vanish and the one at $r$ has exponent at most zero. For equal second-piece labels the error exponent at $s$ is at most zero, and separation from $r$ uses $M_0=z,\ g>x+u_0,\ y>u_0-z$. Thus either label vector occurs in at most $2^{o(n)}$ groups. Conversely the group fixes each starting difference on $J$, and fixes the initial differences up to $2^{o(n)}$ choices by (15). Propagating backwards through each gap leaves end uncertainties of exponents $v-u_0,w-z$, exactly the bin scales after division by $2^{nl}$. Hence each group has $2^{o(n)}$ labels. Cauchy–Schwarz in (19) now incurs only subexponential multiplicity losses in both directions.

**[P]** Take $k=7,j=2,\ \tau=6/7,\ c_1=\tau h/2,\ a=u\log(u/(1-u))$, where $u=1/\lambda$ as in §1. For two copies the moment in §6.3 equals $\sum_t(\sum_x\nu(x)\nu(x+t))^7$ by grouping according to the common difference across copies. Use $q_+=.6300,\ m_+=20$ on $I$ and the rising part of $J$ after a minimum, and $q_-=.6125,\ m_-=18$ on its earlier part. Freeze the count at the minimum too. The proof conditions on prefixes in the auxiliary probability space, so different biases in disjoint pieces are legitimate. Write $A_\pm=A_{q_\pm}$, and $F_*$ for the larger of the two costs in (20). The guard contributes at most $\tau(hg+a w/N)$. Letting $g\downarrow g_0$ after the rate bound gives
$$
 \begin{split}
 \rho&\le F_*+c_1(u_0+D)-A_+(v+D)+A_-\delta+\tau a w/N\\
     &\le F_*+P_0u_0-Q_0m_0-(Q_0-P_0)D,\qquad
 P_0=\max(0,c_1-A_++A_-),\quad Q_0=A_- -\tau a/N .
 \end{split}                                                            \tag{21}
$$
Increasing $P_0$ or decreasing $Q_0$ preserves the bound.

**[C]** At $N=2000$, outward rounding allows $P_0=.339416820,\ Q_0=.416528465$, with $P_0<.815 Q_0$. The upper estimators for $F_+, F_-$ lie respectively in
$$
 [.930564946287296,.930564946287297],\qquad
 [.930581897572039,.930581897572040].
$$
To reproduce these, round the masses of the reflected law up after multiplying by $2^{36}$. For the integer weights $b_i$ form $r_t=\sum b_i b_{i+t}$. Use the least $s'$ with $r_0<2^{29+s'}$, $v_t=\lceil r_t/2^{s'}\rceil,\ T_{0,t}=2^{30},\ T_{i,t}=\lceil T_{i-1,t}v_t/2^{29}\rceil$. Thus $e\le2^{7(29+s'-72)-30}\sum T_{7,t}$.

| [C] Precision | $r_0$ | $s'$ | $\sum T_{7,t}$ |
|---|---:|---:|---:|
| 20 | 16662236151036915 | 25 | 102385808311 |
| 18 | 43820723765918647 | 27 | 20585609396 |

**[P]** The exact cyclic sums can equivalently be evaluated by finite Fourier inversion of the products of opposite transform coefficients. The two primes in the replay have product exceeding $r_0$, which bounds all $r_t$ by Cauchy–Schwarz. The verifier checks primality, exact root orders, the sum identity, the direct zero coefficient and direct sample shifts. The proof needs only these two actions, not optimality of a full menu.

**[P] Restart.** If $\delta<.2264D$, then $P_0\delta\le(Q_0-P_0)D$ because $.815\cdot.2264<.185$, hence $\rho\le F_*$. Otherwise take $r'$ at the old minimum in $J$ and solve
$$
      2x'+m_0=1+b(r'+1-x')-\min_{[r',r'+1-x']}b .
$$
When $x'$ increases by $t$, the right side increases by at most $t$, using the lower slope bound, and the endpoint signs give a unique root. Since $r'\ge\chi$, evaluating at $x'=r'$ when $r'\le1$ gives a left side at least $2\chi+b(\chi)$ and a right side at most that value. Thus $x'\le r'$. If $x'<x$, subtraction gives $2(x-x')\le D-\delta$. On the added segment the height is at least $v-(\lambda-1)(D-\delta)/2\ge m_0$, since $(\lambda-1)/(\lambda+1)<.2264$. The rest up to $r'$ is already protected. This proves the next trial has $u'_0=m_0$ and end at most $e+.614$.

Put $\beta=.930581898$. The certificates allow $F_*\le\beta-5\cdot10^{-22}$. If $\rho\ge\beta-10^{-22}$, a trial cannot stop and forces $u'_0\le.815u_0-4\cdot10^{-22}/Q_0$. Initially $u_0\le(\lambda-1)\lambda/(1+\lambda)<.36$. Since $.815^{250}<10^{-22}$ and $1+.614\cdot249+.793\cdot2000<1740$, this contradicts nonnegativity within 250 trials. All horizons are fixed before the large-$n$ limit. Hence for some $\beta'<\beta$ the half-slope failures number $O(2^{\beta' n})$ on the $n$-bit octave, without requiring distinctness. Below $L=B^\xi$ the quadratic record clock of §4.3 now gives $O(L^6B^{\beta'-1})$ by the same two-clock sum. Take $6\xi<\beta-\beta'$, then $P$ sufficiently large in (10) with infinite budget. This gives $F_1(B)\ll B^{-.069418102}$, not merely a sequence of exponents tending up to it.

## 9. Minima, basins and adversarial maps

### 9.1 Why counting permanent minima alone would fail

**[P]** On the odds let $Z_B$ be the first visit at or below $B$, with value $\dagger$ if none, and let $\nu_B$ be its limiting law after stripping initial twos. For a positive integer $y$, three different events are relevant.

| [P] Event | Meaning |
|---|---|
| The orbit hits $y$ | A predecessor count at arbitrary time. For a cycle vertex this is its entire cycle basin. |
| $Z_y=y$, $y$ odd | All earlier odd states exceed $y$. The subsequent orbit may go lower. |
| $M(x)=y$ | For odd $y$ this equals $Z_y=y$ if $M(y)=y$, and is empty otherwise. Even $y$ cannot be the minimum. |

If a trajectory has several increasing future minima, their *hit* sets overlap. For example $11\mapsto19$ under $U_5$ hits both permanent minima. The sets of *exact minima* always partition. For every finite $L>B$, after passing through a finite sum,
$$
 F_1(B)=F_1(L)+\sum_{\substack{B<y\le L\\y\ {\rm odd},\ M(y)=y}}\nu_y(y).   \tag{22}
$$
A multiple of 3 has zero atom, since no positive odd image under $U$ is such a multiple and initial odd part $y$ costs $O(\log X)$ starts. Equation (1) gives $F_1(L)\to0$ independently. Only now can one pass to the infinite sum. On a single dyadic shell, for $r\ge1$, the finite count with $2^{r-1}\le M(x)<2^r$ is bounded by $N(X,2^{r-1}-1)$ when $r\ge2$, and trivially by $X$ otherwise. Thus it is $O_c(X2^{-cr})$. No estimate on the number of full preimages of each $y$ is hidden here.

**[R] A uniform individual first-landing upper bound is actually false.** There is a simple specialization of 205A, lines 109–114. Fix $n\ge2$, set $S_0=0,\ S_i=\lceil i\lambda\rceil+3$ for $1\le i\le n$, and take the unique odd $y\in[3^n,3^{n+1})$ congruent to $\sum_{i=1}^n3^{i-1}2^{-S_i}\bmod3^n$. The interval has $3^n$ odds. The increments are positive. The reversed vertices
$$
          v_i=(y-Y_i)/(3^i2^{-S_i})
$$
are integral by prefix reduction. Since $1/16<3^i2^{-S_i}\le1/8$ and $Y_i\le i/24$, they are odd and satisfy $y<v_i\le16y$. The $v_i$ for $1\le i<n$ are units and are distinct by their first landing times through $y$. Any first landing at one of them through $16y$ yields $Z_y=y$. These are disjoint events. By §5.3,
$$
                       y\,\nu_y(y)\gg (n-1)/16 .
$$
This also excludes a uniform $C X/y$ bound for arbitrary full hit sets, even on the true map. **[H]** It gives no sequence with $M(y)=y$. A uniform upper bound restricted to true permanent minima is not disproved by this example and is unnecessary.

**[P]** A separate obstruction to uniformity across *offsets* uses $d=3^a$. After $a$ odd steps every output is divisible by $3^a$, and thereafter the dynamics divided by $3^a$ is $U_1$. At any fixed word of these $a$ gaps with total $s$, input odds form one residue modulo $2^{s+1}$. The terminal value divided by $3^a$ increases by 2 along that class, and every earlier height grows without bound. Consequently the basin of the fixed odd point $3^a$ has natural density $p$, and so does the event of exact minimum $3^a$. Truncate the word sum first, since its conditional masses $2^{-s}$ sum to one, then strip initial twos. Thus $3^a p$ is unbounded as $a$ varies. This is a family counterexample, not a conclusion about the fixed offset 1.

**[P] The scale criterion in 205A.** For the unedited offsets $-1,1,5$ let $E_m$ be half-slope failures at rank $m$ and $A(B)$ the maximum of
$2^{-m}\#\{z\in E_m:M(z)>B\}$
over $B/2\le 2^m\le B^{21}$ for that map. The first odd successor of each such failure is a unit $\le4\cdot2^m$, with at most two possible parents because its gap is 1 or 2. Disjoint landings through $4\cdot2^m$ give $F_d(B)\gg A(B)$ by §5.3. Conversely, for $t\le B^\xi$ the quadratic-clock bound charges all failures in this rank range by $O(B^{6\xi} A(B)\log B)$, and higher ranks by $O(B^{6\xi-21(1-h)})$. Transfer by (10) with infinite time and $P$ arbitrarily large gives $F_d(B)\ll_\eta B^\eta(A(B)+B^{-21(1-h)})$ for any $\eta>0$. This formula retains an infinite continuation test inside $A(B)$. The baseline power bound uses the larger set of **all** failures instead, so is not circular.

For a fixed unedited map, infinitely many cycles give unbounded minima $y$ and a lower bound $\gg1/y$ at $B=y-1$. A nonrepeating orbit tends to infinity and the successor of its last odd visit below or at a sufficiently large $B$ is a unit $\le(3B+5)/2$ whose tail misses $B$. The same lower bound through that larger floor gives $F_d(B)\gg1/B$. Conversely finitely many attracting cycles covering all orbits give eventual zero. This verifies the $o(1/B)$ dichotomy for those maps without using the separate harmonic identities. In particular positive $1-p$ could come from a single other attracting cycle. A power saving strictly below exponent one does not settle this.

### 9.2 Exact populations

**[C]** Every positive start through $N=2^{22}=4194304$ was classified without prespecifying cycles. The computation follows odd orbits beyond $N$, stopping on a previously classified vertex or a repeated vertex. It recovers the entire cycle, checks its least element and period, then propagates both its identifier and the path minimum backwards. All growth and path-storage checks passed. In the table $b_m$ counts the cycle basin, $a_m$ counts starts with exact minimum $m$, and the last column is the numerator of $m\widehat p_m=m b_m/N$. All entries are finite counts.

| [C] Offset or map | $m$ | Odd period | $b_m$ | $a_m$ | $m b_m$ |
|---|---:|---:|---:|---:|---:|
| $+1$ | 1 | 1 | 4194304 | 4194304 | 4194304 |
| $-1$ | 1 | 1 | 1375171 | 1375171 | 1375171 |
| $-1$ | 5 | 2 | 1359129 | 1359129 | 6795645 |
| $-1$ | 17 | 7 | 1460004 | 1460004 | 24820068 |
| $+5$ | 1 | 1 | 590036 | 590036 | 590036 |
| $+5$ | 5 | 1 | 838860 | 838860 | 4194300 |
| $+5$ | 19 | 3 | 2085957 | 184850 | 39633183 |
| $+5$ | 23 | 3 | 388841 | 388841 | 8943343 |
| $+5$ | 187 | 17 | 135939 | 135923 | 25420593 |
| $+5$ | 347 | 17 | 154671 | 107007 | 53670837 |
| $+29$ | 1 | 1 | 333055 | 333055 | 333055 |
| $+29$ | 11 | 9 | 3688385 | 1246233 | 40572235 |
| $+29$ | 29 | 1 | 144631 | 144631 | 4194299 |
| $+29$ | 3811 | 41 | 16349 | 5615 | 62306039 |
| $+29$ | 7055 | 41 | 11884 | 11854 | 83841620 |
| Mod 8 | 1 | 1 | 23 | 23 | 23 |
| Mod 8 | 7 | 1 | 59 | 39 | 413 |
| Mod 8 | 13 | 1 | 77 | 56 | 1001 |
| Mod 8 | 19 | 2 | 1809401 | 1809382 | 34378619 |
| Mod 8 | 43 | 1 | 2384744 | 2384744 | 102543992 |

**[C]** The largest basin products at these five controls in table order have numerators $4194304,24820068,53670837,83841620,102543992$. For the additional odd offsets $1\le d\le63$ excluding $1,5,29$ the census used $N=65536$. The largest ratio across that smaller-cutoff sweep was $7420248/65536$ at $d=45,m=3123$. The companion `census.tsv` records all 143 observed cycle rows and 34 totals. It uses whitespace-separated fields. A `cycle` row gives map, cutoff, minimum, odd period, basin count, exact-minimum count and basin product numerator. A `total` row gives map, cutoff, number of cycles, maximum basin numerator, maximum exact-minimum numerator over **all** minima, count failing strict descent below the square root, count missing 187, and peak odd value. Map code zero denotes Mod 8.

**[R]** Neither $1460004/4194304$ nor $2085957/4194304$ is certified as a limiting proportion. A ratio greater than one only tests a particular constant. For $+5$, the path $11\mapsto19$ already separates hitting 19 from having minimum 19. Exactly 154656 starts miss floor 187 in that sample despite 154671 reaching the 347-cycle. The census exhausts the basins encountered from the stated ranges. It does not prove global cycle exhaustion for a constant offset or bound every finite sample by a sharp constant.

### 9.3 Contracting maps can still fail the comparison

**[P]** For the offset table $(1,43,13,7)$ on residues $1,3,5,7\bmod8$, write the odd input as $2n+1$. Every odd gap is 2, and the next odd state is $2F(n)+1$ with
$$
 F(4j+r)=3j+(0,6,3,3)_r,\qquad
          0\le F^k(n)-(3/4)^k n\le21(1-(3/4)^k)<21.
$$
The bound follows by summing the one-step errors $4F(n)-3n\in\{0,21,6,3\}$. Every orbit enters $[0,21]$, by strict decrease above 21. Thus the odd minimum is at most 43.

**[C]** The trap has fixed points $0,3,6,21$ and the 2-cycle $9,12$, and $[0,20]$ is forward invariant. For $I_L=\{L,\ldots,L+21\}$, direct calculation gives $F^{13}(I_{625})=\{21\}$ and $F^{20}(I_{1561})=\{9\}$.

**[P]** The band $(3/4)^k n\in[L,L+1)$ thus has a single eventual cycle. Its length divided by its upper endpoint tends to $1/(L+1)>0$. If the odd basin of 43 had a density, subtracting the asymptotic counts at the two band endpoints would give that same proportion along both band sequences. Instead one has proportion one and the other zero. The same contradiction applies to $19,25$. All-start density would imply odd-relative density by subtracting the count through $X/2$ from that through $X$. In fact missing floor 19 is exactly the 43 basin, since no smaller state can reach 43 and all other cycles hit $[1,19]$. Thus this fixed-floor limit also fails. Almost-boundedness nevertheless holds for every start.

**[R]** Three out of four odd classes are edited relative to $U_1$, violating the sublinear defect hypothesis. At the first step the shortcut's odd-input next parity is always even. Thus the binary word bijection already fails at length two. The first gap is deterministic, the affine offset is no longer a function of just the prescribed gaps and a single constant $d$, and there is no geometric smoothing by a unit clock shift. A common mean gap of two cannot replace (3)–(5). Indeed a deterministic shift gives no shift smoothing of a point mass.

**[C] [P]** On the Mod-768 table the 384 odd classes have gap counts $256,80,32,16$ at $1,3,5,7$, respectively. Every image is $5\bmod6$, where the gap is then 1 forever, so all starts escape by growth at least $3/2$ on subsequent odd steps. Lifting a class by 768 adds $3\cdot768/2^a$, a multiple of 6, to its odd output. Thus the check on the complete table proves the trapping assertion. This control fails the same constant-offset and sparse-defect requirements. In the separate $5x+1$ control, $\log_2 5>2$ reverses the mean drift sign and $1/\log_2 5<1/2$ invalidates the upper-tail cost.

**[C]** The largest odd state of the $+1$ census was $286185056525$. The reported lower envelopes of 28b, 28c and 28d in 204B lines 620–638 exceed this peak. The replay checks that comparison and independently generates the first 4096 arrows of 28b, with 6330 halvings, 2752 changed offsets and 1410 changed letters. **[P]** A sublinear set of edited inputs can be removed before the first edit in the comparison. Empirical absence of such edits in a small census says nothing about a particular escaping orbit at larger heights. No infinite controller certification is needed for the true map.

## 10. Formalization blueprint and verification record

### 10.1 Exact Lean interfaces already present

**[C]** The frozen `Collatz.Statement` module defines `Collatz.step`, `Collatz.iter` and `Collatz.Conjecture`. The latter quantifies over **every** positive input and asks for a hit of 1. It is a different target. The following are existing declarations, with names relative to the indicated namespaces.

| Namespace | Existing declarations | Use |
|---|---|---|
| `Collatz.Theory`, module `KrasikovLagariasAndDensity` | `countingFn`, `naturalDensityRatio`, `HasNaturalDensity`, `naturalDensityRatio_mono`, `upperNaturalDensity_union_finset`, `HasNaturalDensity.compl` | Positive inputs through $X$ via `Finset.Ioc 0 X`, ratio in $\mathbb R$, limit at infinity. |
| `Collatz.Theory`, module `SyracuseAndCircuits` | `syrExp_exact`, `syrStep_factor`, `syrStep_odd`, `syrIter_eq_iter`, `syrAffine`, `syrIter_odd` | Odd trajectory and exact raw clock. |
| `Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi` | `T`, `T_iter`, `onesCount`, `compressedCarry`, `terras_compressed_bridge`, `lagarias_parity_vector_bijection` | Raw time equals shortcut time plus odd count. The affine identity, translation and periodic bijection give (6). |
| `Collatz.Wave6.FineScale` | `fineTV` | Half the counting $L^1$ discrepancy from convolution with the uniform subgroup. |
| `Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence` | `mem_wordShell`, `backOffset_inj_on_shell`, `realBackOffset_cons`, `backPoint_cons`, `backPoint_eq_inv_two_mul_backOffset`, `coarseProjLe_val_cast`, `haarMean` | Clock, injectivity, modular orientation and normalization. |
| Same Wave 32 namespace | `jointLaw`, `jointMixError`, `joint_affine_sublinear_extra_precision` | Exact summed discrepancy in (3) at $m=N=b,\ K=1,\ \theta=0$, up to a constant depending on the requested power. |
| Same Wave 32 namespace | `common_short_cylinder_minorant`, `collatz_iter_of_wordShell_backward`, `wordShell_backward_unique`, `odd_interval_zmod_sum_ge` | (14), a raw hit at $s+n$, no double counting and the lower period sum. |
| Same Wave 32 namespace | `simultaneous_growing_modulus_coalescence`, `collatz_basin_one_superpoly_exponent` | Common endpoints for disjoint groups, respectively $\forall\varepsilon>0\ \exists c_\varepsilon>0\ \forall N\ge1,\ \pi_1(N)\ge c_\varepsilon N^{1-\varepsilon}$. |
| `Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy` | `distToInt`, `distToInt_mul_log2_three_ge_pow_nine` | Distance to the nearest integer and (12). |
| `Collatz.Wave7.Tao` | `tao_syr_iterate_eq_frozen`, `tao_theorem_1_3` | Clock correspondence, respectively a `HasLogDensity` conclusion for natural-valued thresholds. The second is not used. |

**[C]** The direct 32B imports are `Collatz.Wave6.TaoFineScaleAndMeetings`, `Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup` and `Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum`. In the minorant proof the precision exponent is enlarged to $(1+\theta)/2$, and the required mixing input is obtained from `joint_affine_sublinear_extra_precision`, not passed in as an assumption. The proof uses `stageDensity_step_bound` and `stageDensity_final_bound`. The exported closure contains `Collatz.Wave5.whiteLaplace_block_le` and `TenthBlockBound`. Its axiom list is given below. The Wave 41 file imports `Collatz.Wave40.TwistedHarmonicConservationAndMellinSpectrum`, `Collatz.Theory.EffectiveLinearFormsAndPade` and `Mathlib.NumberTheory.SumPrimeReciprocals`. Its two-logarithm input is identified in §5.1. The sibling files on ternary block separation and cyclotomic resultants do not supply a density theorem used here.

### 10.2 Remaining bridges, in proof order

**[H]** These are proposed obligations, with descriptive names only. They are not existing Lean declarations.

1. `rawMiss_iff_oddMiss` and `shortcutHit_rawBudget`. Express the complement by $\forall k,\ B<\operatorname{iter}(k,n)$, restrict to $n>0$, transport to the odd part, and take shortcut witnesses to raw time at most twice the budget. Fix the comparison with real thresholds by casting the iterate.
2. `recordCarry_le_half_clock` and `firstFailure_fiber_card`. Formalize the suffix multiplier proof (8), the first failed rank, the integer interval bound per clock pair and the reciprocal shell sum (9). Use a finite initial interval before any infinite sum.
3. `binomialDriftFailure`. Prove (7) at $C=1$ by a weighted count of the parity vectors. For the qualitative target a single rational threshold such as $5/8$, with a strictly positive drift margin, suffices.
4. `octaveCell_compare` and `gapRenewal_budget`. Convert the joint mass discrepancy to the cell sum as in (4), or use the common submeasure in §5.2. Keep both the clock and endpoint. For the finite-time claim use the actual shortcut path lengths, not just a raw endpoint identity. Prove (5) with an error uniform in the remaining budget.
5. `octaveContract` and `missCount_power`. Iterate a finite geometric-clock convolution, charge unsafe prefixes once, sum down to $B^\xi$ by well-founded induction on the geometric scale index, then sum odd ranges and initial powers of two. This gives (1) with some constants. Explicit numerals require the estimates of §3 as well.
6. `divergingThreshold_naturalDensity`. For $f:\mathbb N\to\mathbb R$ tending to $+\infty$, prove `Collatz.Theory.HasNaturalDensity` at 1 of $\{n:0<n\land\exists k,\ (\operatorname{Collatz.iter}(k,n):\mathbb R)\le f(n)\}$. Bound the complement by a finite prefix and `missCount_power`, then use `HasNaturalDensity.compl`. No claim that real thresholds are monotone is needed.
7. `octaveShift`, `orientedFlux_limit` and `fixedFloor_naturalDensity`. These extra lemmas give existence of each fixed-floor density. For the rate in $X$ add (12) and the real endpoint modulus. For $p>0$ add the inverse-block construction in §5.3.
8. `rationalSubspaceSeparation`, `nestedObservations`, `guardLabelMultiplicity` and `rectangularMomentBound`. The stronger exponent requires a proved rational Subspace Theorem or an equivalent sufficient result, (16)–(20), and a verified finite arithmetic certificate. Treating the theorem as a hypothesis would leave the Lean result conditional. The qualitative theorem and the effective exponent have no such dependency.

**[P]** A shorter route to the qualitative claim alone is to use `simultaneous_growing_modulus_coalescence` on each odd octave. For $H=\lceil2^{t+1}\rceil-\lceil2^t\rceil$ and left endpoint $\lceil2^t\rceil-1$, that theorem uses $n=101\lfloor\sqrt{\log H/1010}\rfloor^2$ and gives groups balanced modulo 3 for large $H$. Every group reaches a common odd value in at most $4n\le.41t$ raw steps for large $t$. None can touch $B\le2^{t/2}$ that early since one raw step decreases by at most a factor two. Therefore the infinite miss label is constant on each group and the unmatched starts give the inverse-power error in (4). This shortcut removes the need to formalize the endpoint comparison for the qualitative theorem. A whole proof by parity cylinders alone would still be missing this comparison.

### 10.3 Trust boundary and reproduction

**[C]** Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, was used with the existing compiled import paths and two threads. Both relevant module sources were elaborated directly with `lean`, with no output module requested. Both returned successfully. The export commands, selected records and source hashes are in `kernel-audit.txt`. The 32B file emitted a tactic suggestion about `ring_nf`, with no failed declaration. Its source has no end-of-file axiom print for the minorant. To avoid inferring axiom status from a source scan, each named root was separately exported from the pinned compiled environment using `leanexport MODULE -- MODULE.DECLARATION` and checked with `leanchecker --silent --from-export FILE`. Both kernel replays returned zero. No new Lean source was written.

| [C] Root | Result | Axioms in exported dependency closure |
|---|---|---|
| `common_short_cylinder_minorant` | Accepted | `propext`, `Quot.sound`, `Classical.choice` |
| `distToInt_mul_log2_three_ge_pow_nine` | Accepted, also printed by the module | `propext`, `Quot.sound`, `Classical.choice` |

**[C]** The frozen statement SHA-256 was `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. All four files in Waves 32 and 41 passed the repository's comment-aware scan for forbidden tokens and custom axioms. These checks cover the two exported roots. No project-wide CI pass or formal certification of this report is claimed.

**[C]** Run `bash replay.sh` in the companion directory. The replay sets the virtual-memory limit to 240000 KiB, compiles both C11 programs with `gcc -O2 -Wall -Wextra -Werror -std=c11` and `-lm`, and wraps every compiler, executable and Python invocation in a 12-second timeout. It checks the complete census against the supplied table and rejects an elapsed time of 15 seconds or more. Lean replays are separate from the finite arithmetic harness.

| [C] Check | Evidence |
|---|---|
| `census.c` | All starts at the listed cutoffs, forward paths, repeated vertices, propagated minima, cycle periods and population totals |
| `adversary.py` | Complete binary words on 15 octaves, record inequalities, 196596 reverse round trips, complete endpoint histograms at lengths 1–4, 63 reverse spike paths, both Mod-8 bands, the Mod-768 class table, a sparse prefix and the failed selection invariant |
| `moments.c` and `verify.py` | Positive integral masses, exact cyclic sums, checked orders and ranges, directed logarithms, two-piece and rectangular costs, restart and rate margins |
| First landing $\le31$ in 256 odd steps on $[2^{15},2^{17})$ | For offsets $-1,1,5$ the odd hit counts were $49152,49152,45782$, and the sums of minimum counts across the three starting residues at each $(y,n,s)$ were $13477,13430,12418$. |

**[C]** As a direct check on (8)–(9), the half-slope experiment on $3x+29$, floor 2048 and starts through 65536 found 23164 first-failure sources in 21028 groups indexed by failed state, elapsed clock and odd count. The largest group had six sources. All record inequalities and the per-group interval bound held with the offset factor 29. This tests a finite prefix and does not require an infinite miss. The nearest-integer check through 4096 is a separate finite test of (12).

**[P] Final disposition.** The original density implication is valid, with no exchange of an infinite disjoint union and a density limit. The defect affecting the strongest requested rate is the inadequate protected horizon in 210A, repaired in §7. The two wording errors in 205A and 207B have direct corrections. This verdict concerns the claims feeding the density result. It does not certify unrelated optimization records, periodic-orbit budgets, harmonic variational identities or the completeness of any numerical list of cycles. **[H]** The value of $p$, the optimal tail exponent when the tail has infinite support, and the full Collatz conjecture remain unsettled by this argument.

---

## Part II — Wave 213-Astra-B (`Test 553`): Consecutive Collatz Trajectories, Carry Progressions, and the Shortest Synchronizing Words

# Consecutive Collatz trajectories, carry progressions and the shortest synchronizing words

## Abstract

**[P]** For the shortcut map $T$, every fixed nonzero integer displacement has equal-time merger probability **one** in binary Haar measure. For each such $d$, put $M_d(x)=\inf\{a\ge1:T^a(x)=T^a(x+d)\}$ with an empty infimum equal to infinity. Then
$$
 \Pr(M_d>n)\sim \frac{2A(d)}{\sqrt{\pi n}},\qquad
 A(d)=\lim_{n\to\infty}\mathbb E\,|K_n(x+d)-K_n(x)|\in[1,\infty),
$$
where $K_n$ counts odd inputs. The set of anchors whose pair never meets has Haar measure zero and **Hausdorff dimension one**. Adjacent positive integers in distinct $3x-1$ basins have upper density zero.

**[C]** At one million adjacent pairs the last fraction is still $377181/1000000$. For $3x+1$, the counts of equal shortcut times to first reach 1, balanced meetings and arbitrary equal-time meetings are respectively $477245$, $477248$ and $735097$. The largest depth-28 cylinder run has length 38. Direct iteration checks all 35,654 members of Gao's run from $2^{500}+1$.

**[P]** Write $a_{\min}(L)$ for the shortest depth on which an entire cylinder supports $L$ consecutive inputs with one common image. Put $k_*=\lceil\log_2 L\rceil$. A choice of parity bias repeated on successively smaller families gives
$$
 (\log_2 6)\log_2 L-O(1)\le a_{\min}(L)
 \le k_*\,\exp\!\big(O(\sqrt{\log(2+k_*)})\big).
$$
In particular $\log a_{\min}(L)/\log\log L\to1$. For $L_{\rm fin}(X)$, the longest block **contained** in $[1,X]$ with one common finite first hitting time of 1, we obtain
$$
 \exp\!\left((\log X)e^{-O(\sqrt{\log\log X})}\right)
 \le L_{\rm fin}(X) \ll X/\log X .
$$
The lower bound holds with simultaneous equality of ordinary and shortcut first hitting times. It distinguishes the shortest successful depth from the depth needed for success at a typical anchor. The constants in the explicit depth construction below are large.

**[H]** The optimal orders of these bounds, a linear upper bound in $\log L$ for $a_{\min}(L)$, a fixed power lower bound for $L_{\rm fin}(X)$, and universal positive-integer termination remain unsettled here.

## 1. Conventions and provenance

**[P]** Tags govern their paragraphs, associated displays and table entries. [P] marks a paper proof or a cited standard theorem with its hypotheses specified. [C] marks exact finite evidence. [R] marks a failed implication, comparison or scope limit. [H] marks a question left open. Logarithms without subscripts are natural. Haar measure assigns mass $2^{-n}$ to each class modulo $2^n$. We use
$$
 T_{q,c}(x)=
 \begin{cases}x/2 & x\text{ even},\\ (qx+c)/2 & x\text{ odd},\end{cases}
 \qquad T=T_{3,1}.
$$
Here $q>1$ and $c$ are odd integers. The ordinary integer map $C$ omits the division on odd steps. Reaching 1 is equivalent for the two positive $3x+1$ maps. Write $\tau$ for the first shortcut hit of 1, at time zero if starting there, and $\tau_C$ for the ordinary first hit. Then $\tau_C=\tau+K_\tau$ on finite paths. Equality of two infinite hitting times is excluded from finite-run counts.

**[R] Historical scope.** [Garner (1985)](https://www.sciencedirect.com/science/article/pii/S0012365X85800200) studied equal heights and infinite families of pairs. [Gao (1993)](https://www.sciencedirect.com/science/article/pii/0012365X9390240T) treated computations, repetition and heuristics for runs. The terminology varies, as [LaDue](https://www.fq.math.ca/Papers1/56-2/ladue121517.pdf) explains. [Elia and Tucker](https://arxiv.org/abs/1511.09141) refuted a proposed pair characterization, a different question from unbounded run length. [Lagarias's 1985 survey](https://doi.org/10.1080/00029890.1985.11971528), [2010 overview](https://arxiv.org/abs/2111.02635) and [annotated bibliography](https://websites.umich.edu/~lagarias/doc/3x%2B1bib.pdf) give context. The [Halbeisen–Hungerbühler paper](https://doi.org/10.4064/aa-78-3-227-239) is about rational cycles, [Andrei, Kudlek and Niculescu](https://www.researchgate.net/publication/220198003_Some_results_on_the_Collatz_problem) discuss chain subtrees, and [Roosendaal](https://www.ericr.nl/wondrous/) documents computational records. I found no basis in these sources for attributing a proof of arbitrary runs to them.

**[R] Direct precedents.** O. J. Said Duran's 2026 manuscripts on [density-one coalescence](https://zenodo.org/records/23003524) and [arbitrary finite equal-height runs](https://zenodo.org/records/23003526) give the coupling and the power-of-two lift. The latter credits Penning, Gao and Wu and records the $2^{500}+1$ example. D. Leen's [Exact rates in Collatz synchronization](https://zenodo.org/records/23268751), Theorem A, gives the shortcut coefficient above for neighbors. [Petojević and Tamura](https://arxiv.org/abs/2611.39424), Theorem 13.19, extend the order estimate. The online manuscripts [Synchronization of growing Collatz blocks](https://rstation.ai/problems/collatz/papers/124) and [Sharp synchronization tails for growing blocks](https://rstation.ai/problems/collatz/papers/374) address typical blocks. The latter's sections 2–4 and 7 supply the class-counting, occupation and return arguments adapted below. These are recent research sources. The proofs here do not require accepting their claims on authority.

**[R] Relation to existing work.** The project manuscripts *Coalescence of Shifted Orbits and the Entire Dynamics of the Canonical Extensions*, *Real-Line Floor-Parity Dynamics and Macroscopic Shift Synchronization*, *Weighted First-Landing Protection*, and the study of synchronous algebraic coalescence already cover the carry criterion, phase comparison, inverse-tree estimates and earlier run bounds. Sections 5–7 combine a biased choice of an extreme trajectory, repeated reduction in the number of distinct images and a centered lift to terminating integers. No priority claim is made. The only specialized published input for the finite-height growth argument is [Tao, Proposition 1.14](https://arxiv.org/pdf/1909.03562#page=11), in the precise form in §6. The almost-boundedness theorem alone would not give the required lower density.

## 2. Rigidity, first meetings and stopping times

**[P]** Write $w$ in chronological order with ones at $0\le i_1<\cdots<i_k<a$, and let
$$
 Q_q(w)=\sum_{j=1}^k 2^{i_j}q^{k-j},\qquad
 T_{q,c}^a(x)=(q^k x+cQ_q(w))/2^a.
$$
Induction gives the formula. Each next binary digit toggles the next parity because the current slope in that digit is odd. Thus the word specifies exactly $x\equiv-cQ_q(w)q^{-k}\pmod{2^a}$. At fixed weight the carries are distinct.

**[P]** On a common refinement by the two words, equality at two distinct inputs implies equality of slopes $q^{k_1}/2^a=q^{k_2}/2^b$, so $a=b$ and $k_1=k_2$ for odd $q>1$. For $T$ this leaves exactly
$$
 Q_3(w_j)=Q_3(w_0)-j3^k,\qquad 0\le j<L .
$$
The residue test for $w_j$ follows by subtracting the congruences. This proves both directions for a block. For general $q,c$ and displacement $d$ the test is $c(Q_1-Q_2)=q^k d$. We call a same-time meeting with equal odd counts **balanced**. It persists, including equality of odd counts, forever.

**[R]** Modulo 3 the last odd positions need only have the same parity. $2^3-2^1=6$ already disproves equality of the positions. At a fixed time the balanced event is clopen. Its union over times is open and for the positive triple rule is dense and proper by §3.3, hence not closed. For distinct slopes equality can hold only at the rational point
$$
 x=\frac{2^a(q^{k_2}d+cQ_2)-2^b cQ_1}
 {2^b q^{k_1}-2^a q^{k_2}} .
$$
Retain it only if binary integral and in both word domains. This describes all the exceptions, a countable null set even after taking the union over all times. In particular the first equal-time shortcut meeting and the first balanced shortcut meeting agree almost surely.

**[P]** For finite positive $T$ paths, a meeting at equal times occurs exactly when the two hitting times have the same parity. Indeed the eventual cycle $1,2$ has period two and a meeting persists. If $t_i=\tau(x_i)$, $k_i=K_{t_i}(x_i)$, balanced meeting occurs exactly when
$$
 t_1-t_2=2(k_1-k_2).
$$
Compare counts at the later hit. Equality of finite $\tau$ forces a meeting no later than that hit, while a meeting before either hit forces equal $\tau$. If the paths hit at distinct times they meet at unequal times at 1. Even equal finite hits permit unequal-time meetings by adding a cycle to one path. For $C$ the corresponding phase modulus is three. For a general pair outside the finite basin, unequal-time meeting means a common forward vertex reached at differing times. Neither cylinder equality nor convergence follows.

**[C][R]** The pair $(2,3)$ has shortcut times $(1,5)$ and odd counts $(0,2)$. At time 5 both have reached the same value with two odd steps. For a different example, $1,2$ reach 1 at times 0 and 1 and never synchronize. In particular an entire balanced progression need not have equal **first** hitting times at every representative. At $x>2^a$ none of the block can hit before or at $a$ since $T^j(x)\ge x/2^j$. This restriction suffices for a synchronized block to give equal finite times if the common image reaches 1.

## 3. Exact law of the first balanced meeting

**[P]** Let $B$ be the first balanced meeting for a nonzero displacement. Orient the lower odd count first. Conditional on the low input bits seen so far the two current values have the form
$$
 X,\quad Y=q^s X+b,\qquad s\ge0,\quad b\in\mathbb Z,
$$
for $c=1$, with $X$ Haar. Indeed each current value has odd slope in the unread bits and subtracting cancels those bits. At level $s=0$ exchange to make $b\ge0$. The same assertion holds at an almost surely finite stopping time by conditioning on its finite prefixes. Starting at $(0,|d|)$, give each entry in the applicable row probability $1/2$, folding the sign at zero.
$$
\begin{array}{c|cc}
 &\text{first choice}&\text{second choice}\\\hline
 b\text{ even}&(s,b/2)&(s,(qb+1-q^s)/2)\\
 b\text{ odd},\,s>0&(s+1,(qb+1)/2)&(s-1,(b-q^{s-1})/2)\\
 b\text{ odd},\,s=0&(1,(qb+1)/2)&(1,(1-qb)/2)
\end{array}
$$
This follows by substituting each allowed parity pair. The state $(0,0)$ absorbs. The actual signed difference $(q^s-1)X+b$ alone loses the count gap and its dependence on the unread bits.

**[P]** Equivalently, let $P$ be the matrix restricted to live states, $v$ the initial point row and $\mathbf1$ the column of ones. Then
$$
 S_d(n)=vP^n\mathbf1,\quad
 \Pr(M_d=n)=vP^{n-1}(\mathbf1-P\mathbf1),\quad
 p_{\rm eq}(d)=1-\lim_n S_d(n).
$$
These are exact for every finite depth, including for $M_d$ defined without a count constraint. For $G_d(z)=\mathbb E[z^B\mathbf1_{B<\infty}]$,
$$
 G_{2^j d}(z)=(z/2)^j\sum_{\ell=0}^j {j\choose\ell}G_{q^\ell d}(z).
$$
The first $j$ parities agree, each new bit is fair and the difference scales accordingly. In particular $G_{3d}=2G_{2d}/z-G_d$ for $q=3$ and $z>0$. Negation and exchange conjugate $c=1$ to $c=-1$ at $x\mapsto-x-d$. Multiplication by the odd unit $c$ sends the $+1$ rule to $+c$ at displacement $cd$.

### 3.1 Return estimate with explicit slack

**[P]** Take $q=3$. In the next three subsections the level is $s$ and $Z=|b|/3^s$. Write $H$ for the first time the level is zero, including the present, and $\sigma$ for the remaining balanced meeting time. We prove for $n\ge1$
$$
 \Pr_{s,b}(\sigma>n)\le 2^{1150}(1+s+\sqrt Z)/\sqrt n.                 \tag{1}
$$
All constants here are chosen for ease of checking.

**[P]** At positive level the next unequal parity causes a fair unit jump in $s$. The time $W$ to that jump, counting its last step, has
$$
 \Pr(W>l)\le 2^{-(l-v)_+},\qquad v=\nu_2(3^s-1)\le 2+\nu_2(s).
$$
Indeed agreement of $l$ bits means $(3^s-1)X+b=0\bmod2^l$. The valuation follows by factoring successive differences of squares, starting with $3^2-1=8$. Whether the next jump occurs is known before its direction bit is drawn. Thus the embedded walk is simple symmetric until zero. Before exit from $(0,D)$ its expected visits to $j$ from $s$ are $2\min(s,j)(D-\max(s,j))/D$, as verified by the second difference with zero boundary and a unit source. Since $\sum_{j\le D}\nu_2(j)\le D$, the expected physical exit time is at most $8sD$. The upper exit probability is $s/D$ by the linear harmonic function. Taking $D=\lceil\sqrt n\rceil+1$ gives $\Pr(H>n)\le 32s/\sqrt n$ including the trivial case $s\ge D$. In particular $H$ is finite almost surely.

**[P]** The update gives $Z'\le LZ+1$ with $L=1/2,3/2$ according to the lower trajectory's bit, and $L=1/2$ sufficient for a mismatch at zero. Thus
$$
 \mathbb E\sqrt{Z'}\le .97\sqrt Z+1,\qquad
 \rho=(1+\sqrt3)/(2\sqrt2)<.97 .
$$
To control $Z$ at the random return, use $V=.99^s\sqrt Z$. Before $H$, the conditional expectation of $V'$ is at most $(.97/.99)V+.99^{s-1}$. Letting $D\to\infty$ in the visit formula bounds the expected sum of additive terms by
$2\sum_{j\ge1}j(3+\nu_2(j)) .99^{j-1}<2^{23}$.
Sum up to $H\wedge n$ and use Fatou. This gives $\mathbb E\sqrt{|b_H|}\le .99^s\sqrt Z+2^{23}$.

**[P]** From a live zero level take one step and wait for the next zero level. Call this an epoch. At its end the conditional mean square root of the absolute offset is at most $.97\sqrt{|b|}+2^{24}$, using the even row or the odd departure followed by the return bound. Outside $|b|\le2^{64}$ this decreases the square root by at least one. Summing stopped drift gives an expected entrance cost in epochs at most the starting square root.

**[P]** Inside this finite set there is a path of at most 1024 bits to absorption. Halve an even offset by choosing both even. For odd $b>1$ choose the order of the words $01,10$ giving the integer $(3b\pm1)/4\le5b/6$. Their starting residues are 2 and 1 modulo four. For $b=1$ the classes $4,5\bmod8$ meet in three steps. At most 500 reductions suffice since $(5/6)^{500}2^{64}<1$. Each step of this construction leaves fresh bits. Allow 1024 epochs per attempt including absorption as a frozen state. The success probability is at least $2^{-1024}$. Iterating the drift bound, the expected cost of an attempt including recovery on failure is below $2^{40}$. The expected number of epochs from level zero is therefore bounded by $2^{1100}(1+\sqrt{|b|})$ by summing over the geometric bound on attempted trials.

**[P]** Each epoch has conditional length tail at most $64/\sqrt n$ and hence mean length truncated at $n$ at most $129\sqrt n$. Whether an epoch is needed is known at its start. Summing truncated durations and using Markov's inequality gives (1) at zero, with room to spare. Splitting at $H$ and using the return moment estimate proves (1) in general. In particular **$p_{\rm eq}(d)=1$ for every nonzero integral $d$**. For a uniform refinement first run $u=\lceil100\log(2+|d|)\rceil$ fair steps. The expected absolute count gap is at most $\sqrt u$ by the second moment of the signed gap martingale. The deterministic-time moment estimate bounds $\mathbb E\sqrt{Z_u}$ absolutely. Applying (1) for $n\ge2u$ gives
$$
 S_d(n)\ll\min\{1,\sqrt{\log(2+|d|)/n}\}.
$$
For $n<2u$ enlarge the absolute constant.


### 3.2 Physical time and the tail constant

**[P]** Here is a proof of the clock correction, following the occupation argument cited in §1. Freeze the gap on hitting zero, but continue the coordinates for the purpose of looking ahead. Let $J$ count jumps through time $n\wedge H$. Uniformly for initial level one and all integer intercepts,
$$
 \mathbb E|J-(n\wedge H)/2|=o(n).                                    \tag{2}
$$
To see this, average the laws at dates $i<n$ restricted to $i<H$, dividing by $n$. Denote the resulting subprobability by $\xi$. For fixed $m$ the maximum level mass in a class modulo $2^m$ has limsup at most $C(m+1)2^{-m}$. Indeed, ignoring killing, the first $n$ jump-chain sites contribute at most $C(n2^{-m}+\sqrt n)$ visits in expectation. At jump $j$ the binomial distribution is unimodal on a lattice of span two and its largest atom is $O((j+1)^{-1/2})$ by Stirling. Summing every $2^{m-1}$-st atom on the two monotone sides gives the stated bound, also trivial for $m=0$. Multiply by $3+m$ for the waiting times and, in the zero class, add the same visit bounds for multiples of $2^{m+1},2^{m+2},\ldots$ up to $n+1$. The residual $O(\sqrt n\log(n+2))/n$ tends to zero.

**[P]** Project the two coordinates modulo $2^l$ with mass function $\pi_l$. This is a mixture of uniform affine graphs. Graphs with levels $s,s'$ intersect in at most $2^{\min(l,2+\nu_2(s-s'))}$ points, allowing infinite valuation at zero. Counting intersections in the square of the mixture gives
$$
 2^{2l}\sum\pi_l^2\le 4\sum_{m=0}^l2^m\max_u\xi(s\equiv u\bmod 2^m).
$$
Its limsup is $O((l+1)^2)$. Under product Haar the next $l$ parity words are independent across the two coordinates, so the proportion of mismatches differs from $1/2$ by more than $\epsilon$ with probability at most $2e^{-2\epsilon^2 l}$ by the independent Bernoulli bound (the centered moment generating function is $\cosh(v/2)\le e^{v^2/8}$). Cauchy–Schwarz now gives limiting upper mass $O((l+1)e^{-\epsilon^2 l})$ for that event under $\pi_l$. Replacing each indicator by its forward $l$-step average changes the sum up to $n\wedge H$ by at most $2l$ by cancellation. Take $n\to\infty$, then $l\to\infty$, then $\epsilon\downarrow0$ to prove (2).

**[P]** The same proof works for any starting level at most $D\sqrt n$ for fixed $D$, since the maximal possible level is then $n+D\sqrt n$. For a start at one the error probability in (2) for a fixed tolerance $\epsilon n$ is actually $o(n^{-1/2})$. Skip the first $\lfloor\epsilon n/4\rfloor$ dates. Survival there has probability $O_\epsilon(n^{-1/2})$. The chance the stopped level exceeds $D\sqrt n$ there is at most $1/(D\sqrt n)$ by its martingale mean. Apply the uniform estimate to the rest, then let $D\to\infty$.

**[P]** The jump count to hit zero from one has survival through $j$ jumps equal to $2^{-j}\binom j{\lfloor j/2\rfloor}$ by reflection. On $H\le n$ this count equals $J$, otherwise it exceeds $J$. Squeeze between the two jump deadlines $(1/2\pm\epsilon)n$ with the preceding error, then use Stirling and send $\epsilon$ to zero. Thus $\Pr_{1,b}(H>n)\sim2/\sqrt{\pi n}$ uniformly in $b$.

**[P]** Let $A(d)$ be the expected number of departures from zero to one before absorption. At least one occurs and the expected epoch count is finite. The drift of the absolute level is exactly the indicator of a departure, proving the limit formula in the abstract. A departure at any fixed date contributes asymptotically $4\sqrt{n/\pi}$ expected positive-level dates through $n$, conditionally on that departure. The uniform $O(\sqrt n)$ bound permits summation by dominated convergence over departure dates. The expected number of live zero-level dates is bounded. Consequently
$\mathbb E(B\wedge n)\sim4A(d)\sqrt{n/\pi}$.
Differences over $[(1-\epsilon)n,n]$ and $[n,(1+\epsilon)n]$ bound the decreasing tail on opposite sides. Sending $\epsilon$ down to zero gives the claimed equivalent. It implies infinite mean and finite positive moments precisely below order $1/2$. Also $A(2d)=(A(d)+A(3d))/2$ by the first-step formula.

**[R]** This argument does not differentiate an asymptotic equivalent to claim a local constant. Section 3's matrix gives the individual masses exactly. For example, at $d=1$ the first three masses are $0,0,1/8$. A heuristic of independent parities at every date would miss both this prefix and the waiting-time issue.

### 3.3 Exceptional sets, basins and permanent gaps

**[P]** After a fixed first departure to one, keep the positive-level process until it hits zero. On the binary tree assign each length-$l$ continuation mass $2^{-l}s_l$ with the level killed at zero. The stopped level is a nonnegative martingale starting at one, so these masses are consistent and sum to one. Each is at most $(l+1)2^{-l}$. The measure has no atoms, avoids zero forever and gives no weight to the countably many rational exceptions. For every $\alpha<1$ its ball masses are $O_\alpha(2^{-\alpha l})$. Covering the full-measure set by binary balls proves Hausdorff dimension at least $\alpha$, while the full space has dimension one by the level covers. A departure is available after $\nu_2(d)$ common steps. The argument works inside any unabsorbed prefix, starting the martingale at its current positive level and dividing by that level if necessary. Hence even allowing unbalanced meetings cannot fill a live cylinder. The balanced union is dense as it has full Haar measure. The complement of actual meeting is exactly the infinite live paths minus the rational solutions of §2.

**[P]** In any interval of $X$ consecutive integers, the fraction failing balanced meeting by $n$ differs from $S_d(n)$ by at most $2^n/X$ by complete periods. With $n=\lfloor(\log_2 X)/2\rfloor$ this is $O_d(1/\sqrt{\log X})$ in total. All different eventual basins are included among failures, for either sign. Even if some orbits never cycle one can assign them a separate label. Thus a positive limsup of basin disagreement would have implied $p_{\rm eq}(1)<1$, and is impossible. This permits several large basins with sparse boundaries. For any fixed number of consecutive inputs, a union bound also gives the same basin label throughout for density one of anchors. No inference of a unique cycle is justified. Section 6 gives positive **lower** density for each of the three specified negative-sign basins, without assuming their exhaustiveness.

**[P]** For every $m\ge2$ set $u=2^m,\ v=3\cdot2^{m-2}$. The left endpoints have $\tau(u)=m,\ \tau(v)=m+3$ since $\tau(3)=5$, while $T^2(u+1)=v+1$. At least one of the two adjacent edges at $u,v$ is permanently absent. Otherwise the common right-hand trajectory, viewed two steps apart, would have both phases. In particular a gap lies in each $[3\cdot2^{m-2},2^m]$. A single-valued description with at most one change of guess is
$$
 x_m=u-(u-v)\lim_{j\to\infty}\mathbf1\{T^{m+2j}(u+1)=1\}.
$$
The indicators increase and stabilize. If the limit is one, $v+1$ has the wrong phase for $v$. Otherwise $u+1$ cannot coalesce with $u$. **[R]** The two-candidate certificate is finite and unconditional. The selector is a limit formula, with no claimed computable stopping bound for the zero case. **[C]** The replay identifies the selected edge by actual hits for $2\le m\le256$.

**[P]** There is even a computable infinite sequence of missing edges in the following nonuniform sense. Dovetail the tests of the indicators over $(m,j)$. If infinitely many distinct $m$ give a one, enumerate the corresponding $v$ in order of discovery without repetition, taking a strictly increasing subsequence. Otherwise all $u$ past a fixed finite threshold work. This dichotomy does not identify which algorithm supplies an infinite sequence.

**[P]** On the negative ray $-2^m$ and $-5\cdot2^m$ reach different cycles, as negation gives the $3x-1$ map. Thus gaps are unbounded both ways. Every component of the adjacent-edge graph on $\mathbb Z$ is finite. Also $-1,0$ never meet whereas $-2,-1$ meet after one step. For a rational pair whose two orbits are eventually cyclic, compare cycles and the arrival times at a common marked vertex modulo its period. Equality of these phases is necessary and sufficient.

## 4. Deterministic upper bounds on a carry progression

**[P]** Let $L(a,k)$ be the longest progression of step $3^k$ at weight $k$, and $L_{\rm conf}(a)=\max_k L(a,k)$. Put $D_k=3^k-2^k$. Placing all ones first or last gives minimum $D_k$ and maximum $2^{a-k}D_k$. Thus
$$
 L(a,k)\le \min\left\{\binom ak,\ 1+\left\lfloor
 (2^{a-k}-1)D_k/3^k\right\rfloor,\ 2^{1+\min(k,a-k)}-1\right\}.             \tag{3}
$$
For the last bound, a length $2^r$ block realizes all prefixes of length $r$ including all ones and all zeros, so $k,a-k\ge r$. A length greater than $2^a$ is already excluded by the word count.

**[P]** A sharper bound uses the position of the first all-odd prefix. For $0\le j\le k$,
$$
 L(a,k)\le 2^j+\left\lfloor
 \frac{3^{k-j}D_j+2^{a-k+j}D_{k-j}}{3^k}\right\rfloor .                    \tag{4}
$$
If length exceeds $2^j$, one of its first $2^j$ terms has $j$ initial ones. Its carry is at most the numerator, by placing the residual ones as late as possible. There are at least $L-2^j$ downward steps left. One may even subtract $D_k$ in the numerator **when the block contains such a prefix**, which it does whenever $L\ge2^j$. The numerator in (4) is at least $D_k$.

**[P]** Set $r=\lfloor\log_2 L\rfloor$. For $r\ge2$, take $j=r-1$. Formula (4) gives $2^{r-1}\le1+2^{a-k}(2/3)^{r-1}$, hence $a-k\ge(r-1)\log_2 3-1$. Together with $k\ge r$ this gives the abstract's lower bound and $L_{\rm conf}(a)=O(2^{a/\log_2 6})$. The exact finite algorithm in §8 resolves every weight through 28. These inequalities are not asserted optimal at each $(a,k)$.

## 5. A short depth by steering the highest odd count

**[P] Theorem.** Let $L\ge2$, $r=128(1+\lceil\log_2 L\rceil)$,
$$
 b=\max\{16384,\lceil\sqrt{\log_2 r}\rceil\},\qquad H_0=2^{b^2}.
$$
Then $a_{\min}(L)\le2^{b^2+194b+10}$. The constant is for an elementary uniform proof. In particular the bit cost is $(\log L)^{1+o(1)}$. The same argument works for any finite shape in an interval of length $L$.

### 5.1 Reduce the number of labels

**[P]** At time $t$ define a label by the count $q_i=K_t(x+i)$ and real correction $R_i$ in
$$
 T^t(x+i)=3^{q_i}x/2^t+R_i,\qquad 0\le i<L .
$$
Thus $R_i$ starts at $i$ and follows the specified branches in the reals. Equal labels stay equal. At equal counts any difference of corrections is integral, since it is both dyadic rational and binary integral. Keep one representative per label. Write $N$ for their number and $F=\sum\sqrt{R_i}$. The integer spacing gives
$N\le4097(t+1)+F/64$
by cutting at 4096. Conditional fairness and deleting duplicates give
$\mathbb E(F'\mid\text{past})\le .97F+N/(2\sqrt2)\le .98F+4097(t+1)$.
Iteration from $F_0\le L^{3/2}$, using $.98^{128}4<1$, gives $\mathbb E(N_r+F_r)<2^{20}r$. This is the class-counting argument from [§3 of Sharp synchronization tails](https://rstation.ai/problems/collatz/papers/374). Fix one prefix with $N,F\le H_0^2$. The count range is at most $H_0$. Here and below the inequalities $2^{20}r<H_0^2$ and $h+D+2<H_0^2$ follow immediately from $r\le H_0$ and $b\ge 16384$.

### 5.2 Force a clock encounter

**[P]** In round $j$, $0\le j<24b$, assume count range $\le h=256^j H_0$, $N\le H_0^2$, $F\le H_0^4$. Choose a representative $P$ with largest count. Extend for $D=64h/\delta$ steps, $\delta=2^{-b}$. At every step choose the next binary digit so that $P$ is even with probability $p=(1+\delta)/2$. This defines a probability on finite continuations because either parity is available. Keep following the original representatives even after coincidences for estimates. Every other parity has conditional probabilities $p,1-p$ in some order. In particular all are at most $.51$. The representative count never increases.

**[P]** Compare another representative to $P$ until their counts first agree. At a positive gap $i$ the waiting time to a jump satisfies
$$
 \Pr(W>l\mid\text{past})\le .51^{(l-v)_+},\qquad v=\nu_2(3^i-1).
$$
Indeed the congruence in §3 fixes at least $l-v$ unread bits when solvable, because the lower arm is affine with odd slope in those bits. Hence $\mathbb E W\le g(i)=5+\nu_2(i)$ and $\mathbb E W^2\le 16 g(i)^2$ by geometric summation. The jump decreases the gap with probability $p$, even given the wait, since mismatch is determined before that bit. For the jump walk put $z=(1-p)/p$ and
$$
 f(0)=0,\quad f(i)-f(i-1)=p^{-1}\sum_{\ell\ge0} z^\ell g(i+\ell).
$$
The conditional mean decrease of $f$ is $g(i)$ by shifting the series. Also
$$
 f(h)\le(6h+1/\delta)/\delta\le 7h/\delta .
$$
Indeed $\sum_{i=1}^h\nu_2(i+\ell)\le h+\ell$, and the mean of $\ell$ under weights $(1-z)z^\ell$ is at most $1/\delta$. For $i\le h+D+1$ each increment is at most $(5+\log_2(i+1/\delta))/\delta\le4b^2/\delta$ by concavity, since $h+D+2\le H_0^2$.

**[P]** At jump dates, elapsed physical time plus $f$ of the gap, frozen on first equality, is a supermartingale. For the first $M=32h/\delta$ jumps each increment has conditional second moment at most $(20b^2/\delta)^2$ by the preceding bounds. Center the increments by their conditional means. Their sum has second moment at most $M(20b^2/\delta)^2$ by orthogonality. If no equality has occurred by physical time $M$, the process after $M$ jumps or earlier freezing has elapsed time at least $M$. One may continue the same bias beyond $D$ to define these jump dates. Chebyshev therefore gives
$$
 \Pr(\text{no count equality by }M)
 \le \frac{M(20b^2/\delta)^2}{(25h/\delta)^2}<2^{-b}.                         \tag{5}
$$
An initial tie costs zero. This estimate controls one comparison without any independence among comparisons.


### 5.3 Turn encounters into mergers and iterate

**[P]** Under this bias the conditional square-root multiplier for any correction is at most $.97+\delta<.98$. For the sum over the original representatives at date $t$ of this round the expectation is at most $.98^t H_0^4+50H_0^2$. Hence the chance that any correction exceeds $H_0^{24}$ by $D$ is at most $(D+1)(H_0^4+50H_0^2)/H_0^{12}<H_0^{-4}$. The chance that the final $F$ exceeds $H_0^4$ is below $1/8$ by the same expectation at $D$.

**[P]** At a first count equality by $M$ with both corrections bounded as above the ordinary integer difference is at most $2H_0^{24}$. Consider the next $n=2^b$ bits **first under the fair law** conditional only on that prefix. During the first $u=1000b^2<n/2$ steps the count gap stays at most $u$. The deterministic-time moment bound gives $\mathbb E\sqrt{Z_u}\le .97^u\sqrt2 H_0^{12}+1/.03<36$. By (1) the chance of failure to merge in $n$ steps is at most
$$
 2^{1150}(1+u+36)/\sqrt{n-u}<2^{-b/3}.
$$
The last inequality holds at $b=16384$ by comparing binary exponents, and the exponential margin thereafter increases. The biased likelihood ratio over these $n$ bits has fair second moment $(1+\delta^2)^n\le e^\delta<2$, since its factors are $1\pm\delta$, conditionally equiprobable under the fair law. Cauchy–Schwarz bounds biased failure by $\sqrt2\,2^{-b/6}$. This comparison is local to the delay after encountering the other clock. Applying it to the whole approach would be too costly.

**[P]** Combining with (5) and the large-correction exception gives failure probability at most $2^{-b/7}$ per other representative. Count the number that have not joined $P$. It bounds $N'-1$ from above. By Markov, except on a set of probability $\le2^{-b/56}$,
$$
 N'-1\le2^{-b/8}(N-1).
$$
If $N=1$ we are finished. Finally, each representative gains a count with predictable mean sum within $\delta D/2=32h$ of $D/2$. The centered increments have absolute value at most one. By convexity their conditional exponential moments at parameter $v$ are at most $\cosh v\le e^{v^2/2}$. Iterating and using Markov at $v=\pm h/D$ gives probability at most $2\exp(-h^2/(2D))$ of deviation greater than $h$. A union bound over $H_0^2$ representatives costs less than $1/8$ because $h\delta\ge 2^{b^2-b}$. The new range is at most $h+66h<256h$ off this exception.

**[P]** The three desired conclusions thus have a common finite extension. Fix one and reset the choice of the largest-count representative. After $24b$ rounds the integer excess is at most $H_0^2 2^{-3b^2}<1$. The total depth is at most
$$
 r+64\cdot2^b H_0\sum_{j<24b}256^j\le2^{b^2+194b+10}.
$$
Each extension is constructible by finite enumeration of prefixes and exact evaluation of labels. The upper bound does not prescribe an efficient search algorithm. Since $2^{b^2}=r\exp(O(\sqrt{\log r}))$ as $r\to\infty$, this proves the theorem. Inverting it and using (4) gives $\log L_{\rm conf}(a)=a^{1+o(1)}$.

**[R]** This is an extremal statement. At Haar input the all-even and all-odd prefixes of length $m=\lfloor\log_2 L\rfloor$ in the block create a gap $m$. Its embedded fair jump walk needs to hit zero, so the chance of synchronization by $t=o(m^2)$ tends to zero, for example by the martingale maximal inequality giving at most $t/m^2$. Small probability does not preclude the preceding construction.

## 6. Enough terminating sources

**[P] Lemma.** For $c=\pm1$ and each fixed positive odd $y$ prime to 3, the positive integers reaching $y$ under $T_{3,c}$ have positive lower natural density. Here is the unmarked argument adapted from *Weighted First-Landing Protection*. It avoids any hypothesis that all inputs reach the named cycles.

**[P]** Use the accelerated odd map $U(x)=\operatorname{oddpart}(3x+c)$. For a reverse word $w=(e_1,\ldots,e_s)$, $e_i\ge1$, set
$$
 A_j=\sum_{i\le j}e_i,\quad W_w=3^s2^{-A_s},\quad
 \beta_w=c\sum_{i\le s}3^{i-1}2^{-A_i}.
$$
Its endpoint $R$ from seed $M$ satisfies $M=W_w R+\beta_w$, by successive inversions $z\mapsto(2^{e_i}z-c)/3$. The congruence $M\equiv\beta_w\bmod3^s$ ensures integrality at every stage by recursion. The intermediate integers are odd and positive for positive odd input whenever integral. Their forward valuations recover the word.

**[P]** Give independent exponents probabilities $2^{-e}$ for $e\ge1$, and let $\rho_s$ be the density of $\beta_w$ modulo $3^s$ relative to uniform measure. The mean is one. By [Tao, Proposition 1.14, equations (1.26)–(1.27) and Remark 1.13](https://arxiv.org/pdf/1909.03562#page=11),
$$
 \|\rho_q-\rho_m\|_1\ll_A m^{-A}\qquad(q\ge m\ge1) .                       \tag{6}
$$
Here the norm is the uniform average on residues modulo $3^q$. These are exactly the reversed independent geometric gaps of that proposition. Multiplication by $c=\pm1$ permutes residues and their fibers, and the reduction to the first $m$ gaps is exactly the coarse density. No joint estimate with the total exponent is used.

**[P]** On residues of precision $Q$, define $T_w f(M)=W_w f(R)$ on the valid class and zero elsewhere, with $f$ of precision at most $Q-s$. Its normalized $L^1$ norm is $2^{-A_s}\|f\|_1$ by the injective affine substitution. For a prefix-free set of words of lengths at most $h$ and total probability $p$, use $Q=h+k$. Completing the set to a prefix code and conditioning on each prefix exactly decomposes $\rho_Q$ into $T_w\rho_{Q-s}$. Discard the unused words, replace each remaining density by $\rho_k$, and compare to $\rho_\ell$ by (6). For $1\le\ell\le Q$ this gives
$$
 \left\|\sum_w T_w\rho_k-\rho_\ell\right\|_1
 \le1-p+O_A(k^{-A}+\ell^{-A}).                                      \tag{7}
$$

**[P]** Choose a sufficiently large fixed $b_0$, then $b_{i+1}=b_i+\lfloor b_i/100\rfloor$ and $s_n=\sum_{i<n}b_i$. Thus $100(b_n-b_0)\le s_n\le200(b_n-b_0)$. In each block keep only words with $|A_{b_i}-2b_i|\le b_i^{2/3}$, using the sum local to the block. The discarded probability is $O(e^{-c_0 b_i^{1/3}})$ for an absolute $c_0>0$. Indeed the geometric moment generating function $e^t/(2-e^t)$ has centered log $O(t^2)$ near zero, so one can take $t$ a small multiple of $\pm b_i^{-1/3}$. Each kept block has $W\le 2^{-.3b_i}$ for large $b_0$. The cumulative real offset, including any extra partial block of length at most $2b_n$, has absolute value at most
$$
 C_0=\sum_{i\ge0}2^{2b_i-.3s_i}<\infty .
$$
This uses $|\beta|<2^{2b_i}$ for at most $2b_i$ exponents by the geometric sum with $e_i\ge1$, and composition multiplies each offset by preceding $W$.

**[P]** For full histories of $n$ kept blocks write $b=b_n$ and weight each valid endpoint $R$ by $W$. For any subcollection at a fixed seed, its histogram $H_q$ of weight per class modulo $3^q$ satisfies
$$
 3^q\max H_q\ll_{b_0} b\qquad(q\le3b).                               \tag{8}
$$
Group by total exponent, with $O(b^{2/3})$ possibilities because the block sizes grow geometrically. Within each group $W$ is fixed, the endpoints are distinct by forward determinism, and they lie in an interval of length $2C_0/W$. Thus each group costs at most $2C_0+3^q W$ after normalization. This is bounded since $3^{3b}2^{-.3s_n}$ is bounded with $b_0$ fixed. The estimate is independent of the seed.

**[P]** Let $Z_n(M)$ be the sum of the full history weights times $\rho_b(R)$. By (7) on the next block with $k=b_{n+1},\ell=b$ and by (8),
$$
 |Z_{n+1}-Z_n|\ll_{b_0} b(b^{-6}+e^{-c_0 b^{1/3}}).
$$
Choose $b_0$ with product of all block acceptance probabilities $>.99$, and then $N$ so the total error from $N$ onward is $<.05$. The mean of $Z_N$ over seeds modulo $3^{s_N+b_N}$ is at least $.99$ by the norm identity. Choose a favorable residue. It is a unit because the first term of $\beta$ is a unit and the remaining terms are zero modulo 3. We can take an arbitrarily large odd seed $M>2C_0$ in it with $U(M)=y$. Indeed $M=(2^{e+2j}y-c)/3$, with $e\in\{1,2\}$ making the quotient integral, runs through all residues modulo $3^q$ over $3^q$ consecutive $j$. This follows from $\nu_3(4^h-1)=1+\nu_3(h)$ by cubing and the binomial formula. At most one such seed is periodic, the cycle predecessor of $y$. Fix a nonperiodic one. Then $Z_n>.9$ for all $n\ge N$.

**[P]** For large real $X$ take the largest $n$ with $M(4/3)^{s_n+b_n/2}\le X$. Put $\gamma=\log_2(4/3)$, $\lambda=\log_2 3$. At each endpoint $R$, choose $\ell=\lceil\log_2(2X/R)\rceil$. Since $M/2\le WR\le2M$, this integer lies between $\gamma b/2-O(b^{2/3})$ and $1.505\gamma b+O(b^{2/3})$. Append words stopping at the first $s\le2b$ with local $A_s\ge\ell+\lceil\lambda s\rceil$, keeping excess at most $b$. The missing probability is exponentially small. Failure to cross requires a linear lower deviation at $2b$, and excessive overshoot requires some $e_i>b$. Apply (7) with $h=2b,k=b$ and comparison precision $b$ separately on each of $O(b)$ groups of common $\ell$. By (8) this changes the total by $O_{b_0}(b^2(b^{-6}+e^{-c_1 b}))=o(1)$ for some $c_1>0$. The terminal sum with density $\rho_b$ is thus at least $1/2$.

**[P]** Shorten the last exponent by $2j$, where $j$ is the integer part of half the excess. It stays positive by first crossing and the increasing threshold. Integrality is unchanged since $4\equiv1\bmod3$. The shortened source $x$ reaches $M$ and lies in $[X,32X)$ for large $X$. Indeed its terminal inverse multiplier lies in $[2^\ell,2^{\ell+2})$ and the local offset is at most $2^{2b}=o(R)$ since $R\ge(M/2)2^{.3s_n}$. The original source is $\Psi_j(x)=4^jx+c(4^j-1)/3$, and the original weight is at most $2M4^{-j}/X$ by the offset bound applied to the shortened path. Each $(x,j)$ determines the history uniquely by forward iteration to the nonperiodic seed. Writing $A$ for the odd sources reaching $y$,
$$
 \tfrac12\le \frac{2M}{X}\sum_{x\in A\cap[X,32X)}
               \sum_{0\le j\le b/2}4^{-j}\rho_b(\Psi_j(x)).
$$
For fixed $m\le b$, replacing $\rho_b$ by $\rho_m$ costs $O(Mm^{-6})$ by (6), since $\Psi_j$ permutes classes modulo $3^b$ and $3^b\le X$ eventually. Choose $m$ large so this costs $<1/4$. Now $\rho_m\le3^m$ and the geometric sum is at most $4/3$. We get $\#(A\cap[X,32X))\ge3X/(32M3^m)$. Rescale $X$ to obtain positive lower natural density, proving the lemma.

## 7. Lifting to first hits and bounding maximal runs

**[P]** For an elementary lift of any successful length-$L\ge2$ cylinder of depth $a$, write the common output on $2^a t+r$ as $3^k t+y$. There is at least one odd bit and $3\nmid y$ from the last odd location. The order of 2 modulo $3^k$ is $2\cdot3^{k-1}$ by the same cubing formula. Thus one can make $3^k t+y$ an arbitrarily large power of two, with $t>1$. This proves the qualitative result of Said Duran. The cost in bits of this particular lift can be exponential in $k$.

**[P] No full dyadic basin class for the negative sign.** On any one class modulo $2^a$ the negative-sign output has the form $3^k t+y$. If $k>0$ its residue $y$ is a unit by the last odd position, with the sign reversed. For each $z\in\{1,5,17\}$ solve $2^e z\equiv y\pmod{3^k}$ by the same order formula and take $e$ arbitrarily large. If $k=0$ there is no congruence restriction. The lifted output reaches $z$ after $e$ halvings. Thus every dyadic class contains infinitely many positive starts in **each** of the three basins, despite their vanishing boundary density. The same argument places a whole synchronized negative-sign block in any of the three basins.

**[P] A lift of linear bit cost.** Extend the successful prefix by at most $a$ more prescribed common bits to make $K_m=m/2$ at its new depth $m$. If $2k>a$ append $2k-a$ evens, otherwise $a-2k$ odds. The common image is affine with odd slope in the remaining bits, so the required continuation exists by parity coding. Write the resulting representative as $r<2^m$. Compare
$$
 x=2^m z+r,\qquad y=2^m z+u
$$
with independent uniform $u<2^m$ and high bits $z$. After $m$ steps, the count gap has mean at most $\sqrt m/2$ by the binomial variance for $u$. The two values are $3^{K_m}z+v$ with their respective counts, where $0\le v\le3^m$ since $T^m(w)+1\le(3/2)^m(w+1)$ for $w<2^m$. Their normalized offset satisfies $Z\le2\cdot3^m$. Given $u$ the value on the lower-count arm is Haar for Haar $z$.

**[P]** Run $100m$ further fair steps. The deterministic moment estimate bounds $\mathbb E\sqrt Z$ by an absolute constant, and the signed gap martingale gives expected gap at most $11\sqrt m$. Apply (1) for $Jm$ more steps. The failure probability is at most $C_2/\sqrt J$ with $C_2$ absolute, uniformly in the chosen cylinder. This balanced event depends only on the first $(100+J)m$ bits of $z$. Use $z$ uniform on $[0,2^{(100+J)m})$ instead. Then $y$ is uniform on the full dyadic interval starting at zero. By §6 the probability that it reaches 1 is bounded below by some $\eta>0$ for large $m$. Fix an integer $J$ so $C_2/\sqrt J<\eta/2$. No independence of termination and success is needed. Excluding $z\le1$ still leaves a choice with $x$ reaching 1. All $L$ inputs have one common future from depth $m$ and none has yet reached 1. They have equal finite first times on both clocks, and the block fits below $2^{(101+J)m+1}$.

**[P]** In particular the least bit length needed for a finite run is at most $O(a_{\min}(L))$. Inverting §5 gives the lower bound on $L_{\rm fin}(X)$ in the abstract. For instance, for $Y=\log X$ one can take $\log L=Y\exp(-C_3\sqrt{\log Y})$ rounded down, with $C_3$ large enough to absorb the constants. The use of (6) makes the onset non-numerical here. In particular $\log\log L_{\rm fin}(X)/\log\log X\to1$, using the trivial upper bound $X$.

**[P]** For the upper bound, consider a finite equal-$\tau$ run starting at large $Y$ and write $l=\log_2 Y$. Pigeonholing multiples of $\lambda$ modulo one gives $1\le k\le\lfloor l/10\rfloor$ and an integer $t$ with $|k\lambda-t|\le1/\lfloor l/10\rfloor$. Then $k\le t<l/4$ for large $Y$. Fix any length-$t$ word of weight $k$. The middle third of an interval of length $CY/l$ beginning at $Y$ contains its residue because $2^t\le Y^{1/4}$. That input $v$ satisfies $|T^t(v)-v|\ll Y/l$ by the affine identity and $Q/2^t\le(3/2)^t$. The implied constant is absolute for $Y$ large relative to fixed $C$. For large enough $C$ both states lie in the interval. No hit occurs by $t$, so their finite remaining times differ by $t$, a contradiction. The same proof works for ordinary first times with difference $t+k$. Small starts are handled by powers of two. This gives $L_{\rm fin}(X)\ll X/\log X$.

**[P]** Even the longest interval of possibly unbalanced equal-time meetings in $[1,X]$ is $o(X)$. Put $l=\log_2 X$, start at $y_0=2^{\lfloor l/4\rfloor}$ and choose $e_i\in[2,7]$ so $y_{i+1}=(2^{e_i}y_i-1)/3$ is a 3-unit integer. This is possible by the order of 2 modulo 9. Then $\tau(y_{i+1})=\tau(y_i)+e_i$. For $i\le l/100$ the increasing $y_i$ are below $\sqrt X$, and
$$
 \log_2 y_i-\tau(y_i)=-i\lambda+O(l\,2^{-l/4}).
$$
Let $q_X$ be the largest continued-fraction denominator of $\lambda/2$ at most $l/100$. Since $\lambda/2$ is irrational, $q_X\to\infty$. The convergent with denominator $q_X$ has error $<1/q_X^2$ (consecutive convergents straddle the irrational and have cross determinant of absolute value one by the continued-fraction recurrence), so the first $q_X$ multiples give a mesh of gaps $O(1/q_X)$ modulo one. For each prescribed phase $\epsilon$ modulo two the dyadic multiples $2^j y_i$ with $\tau(y_i)+j\equiv\epsilon\bmod2$ therefore cover the logarithmic line above $\log_2\sqrt X+2$ with gaps $O(1/q_X)$, using the display modulo two. Hence every sufficiently long interval of length $C X/q_X$ in $[1,X]$ contains both phases. This excludes a single synchronous component of that length. No claim of an optimal constant is implied.

**[P]** Finally, among pairs with equal finite shortcut times the relative fraction failing balanced merger is $O(1/\sqrt{\log X})$. Indeed such a failure is contained in the finite-deadline exception of §3.3. The denominator is $\gg X$ by §6 applied to 1, deleting the same exceptions and starts $\le2^n$ with $n=\lfloor(\log_2 X)/2\rfloor$. This also proves the analogous relative statement for equal ordinary first times. No density-one termination claim enters.


## 8. Comparisons and exact certificates

### 8.1 Control mechanisms

**[P][R]** For $3x-1$ the equal-time law is the mirror of $3x+1$. For $3x+5$ the answer at integer displacement $d$ is $\mathbf1_{5\mid d}$ by the carry test and unit multiplication. This permits isolated unbalanced meetings, for example $-4,-3$ both map to $-2$. The highest-count steering method uses the triple multiplier's contraction and equal-offset reachability. It does not distinguish the two signs and gives no obstruction to a second positive cycle.

**[P]** For $5x+1$ the answer is strictly between zero and one at every positive integer shift. To see positivity, halve even offsets. From odd $h>1$ choose the even member of $(1\pm5h)/2$ at level one, halve while even and take a downward step. The new absolute offset is at most $(5h+1)/8+1/2<h$. **[C]** At 1 the pair $909,910$ synchronizes with equal counts in 11 steps.

**[P]** For the strict upper bound, let $U=\sum_{j\ge1}2^{i_j}/5^j$ for a Haar word. Subadditivity of the quarter power and summing over time indices give
$$
 \mathbb E U^{1/4}\le\frac{5^{-1/4}}{2(1-\rho_5)}<60,\qquad
 \rho_5=(2^{1/4}+(2/5)^{1/4})/2<.993 .
$$
At index $i$, condition on its fair bit and use the independent binomial previous count. The carry equality requires $U\ge d$. After 32 initial odd steps, $U\le1/3+(2/5)^{32}U'$ with $U'$ a fresh copy. Thus the conditional probability of $U\ge1$ is at most $60(3/2)^{1/4}(2/5)^8<1/2$. Including the countable-exception qualification gives $p_{5,1}(d)\le1-2^{-33}$. This is a Haar statement and certifies no divergent positive integer.

**[P]** For $\mathbb F_2[t]$ use $f/t$ on zero constant coefficient and $((1+t)f+1)/t$ otherwise. Addition of 1 toggles the constant term, so the natural shift is XOR, distinct from successive binary encodings. In $\mathbb F_2[[t]]$ the parity bijection and fair mismatch directions persist. A positive level $s$ waits a finite time almost surely because $(1+t)^s-1$ is nonzero of finite $t$-valuation, giving the same congruence argument. For shift 1 the first return to zero level forces equality. After $a$ steps the difference numerator is divisible by $t^a$. Both carries have degree at most $a-1$ by expanding their terms, and $(1+t)^k$ has degree $k<a$ since initial bits differ. Hence the numerator vanishes. Recurrence of the jump walk gives Haar probability one. On polynomials all nonzero inputs reach 1. Degree cannot increase, and at constant positive degree an indefinitely odd orbit would satisfy $f_j+1=((1+t)/t)^j(f_0+1)$ for all $j$, impossible for a nonzero polynomial $f_0+1$. Even steps decrease degree, nonzero inputs stay nonzero, and 1 is fixed.

**[R]** Even sparse changes defeat a global inference from this law. In the accelerated odd map, changing the additions at $5,11$ to $7,7$ gives $5\to11\to5$ since $22/2=11$ and $40/8=5$. At any fixed deadline only finitely many ordinary shortcut starts see either edit, by finite branching. The limiting fixed-shift density-one conclusion survives. The project’s bounded-offset comparison therefore also rejects the proposed basin obstruction.

### 8.2 Replay methods and scope

**[P]** The offline command is `bash replay.sh` from the accompanying verification directory. It builds five C11 programs and compares their integer output byte for byte to the included `expected` tables. Every invocation is limited to 12 seconds and the shell virtual-memory limit is 240000 KiB. The checked 768-bit integer loop in `longruns.c` follows every starting value separately until the first hit, without trajectory caching. Its output records the common image in hexadecimal. The verification script independently constructs small carry sets, checks witnesses at every weight, tests exact inequalities and directly iterates the long examples. It also checks the report's data tables when the report is present. This is arithmetic verification. The infinite arguments above are paper proofs, with no assertion of machine verification.

**[P]** In `chain.c`, rows in `chain1.dat` through `chain6.dat` and `quint.dat` are $(q,d,a,F_a,C_a,U_a)$. Here $F_a$ is the number of first-hit residues at depth $a$, $C_a=2C_{a-1}+F_a$ is cumulative, and $U_a=2^a-C_a$. Thus the exact histogram is $F_a/2^a$, the survival curve $U_a/2^a$ and a finite lower bound $C_a/2^a$. Equal live states share one integer multiplicity. With $r$ steps left a future merger needs weights $i+s,i$ on the two arms, hence $q^i b=Q_X-Q_Y$. The last-position bound $Q(k)\le2^{r-k}q^k$ for $q\ge3$ permits discarding states outside $s\le r$, $-2^r\le b\le q^s2^{r-s}$. Such pruning never removes a hit by the requested horizon. State bounds are checked before multiplication, and path counts never exceed $2^{52}$ in the triple runs. Unsigned hashing is independent of the exact key comparison.

**[P]** In `ap.c` split $a=l+h$, $x=2^l j+i$. Compute $u=3^{K_l(i)}j+T^l(i)$, then $T^a(x)=3^{K_h(u\bmod2^h)}\lfloor u/2^h\rfloor+T^h(u\bmod2^h)$ and add the counts. Both half-tables use at most 14 bits of index. A left-to-right run of equal labels gives exactly a carry progression by §2. No run of length two can cross residue zero because only zero has zero weight. The two components of the packed label fit in 64 bits since $T^a(x)<3^a$ for $x<2^a$ and $a\le28$. All maxima, including ties resolved by lowest weight and then first residue, are in `ap.dat`.

**[P]** In `census.c` the roots are cycle minima. For a common root of period $p$ and $o$ odd steps per cycle, let $\Delta t,\Delta k$ be first-hit differences at that root. The exact equal-time test is $p\mid\Delta t$, the balanced test adds $\Delta k=o\Delta t/p$. First arrival at the cycle itself is counted separately. The direct 24-step test includes all inputs, even those without a classified basin. Starting at most $1000001$, the bound $(1000001+5)(5/2)^{24}$ fits within the stated unsigned arithmetic with room for the intermediate product. Beyond that test, each start follows the orbit to a marked root or known suffix, stopping unresolved before another operation if the state exceeds $2^{60}$ or after 2048 fresh steps. No overflow or cutoff is treated as escape. A previously known suffix is exact. The polynomial row uses the indicated shortcut rule. An ordinary clock obtained by adding the odd count is only an auxiliary statistic there.

**[R]** The quintuple census has many unresolved pairs. It supplies exact bounded counts, exact counts on the classified subset and lower bounds on global successes. It does not purport to classify all their eventual fates. In the polynomial XOR row the one pair with zero is disjoint, and is included in the million-pair denominator.

### 8.3 Numerical results

**[C]** The following tables are generated from the replay data. The two six-shift tables cover every depth through 48. The adjacent-pair table also gives the four extra depths through 52. The accompanying files include all cumulative counts. Each row of the first table represents both a rigorous finite lower bound for $p_{\rm eq}$ and an exact survival numerator.

**[C] Finite masses with common denominator $2^a$ in each row.**

| Shift $d$ | Depth $a$ | Merged | Surviving |
| --- | ---: | ---: | ---: |
| 1 | 52 | 2120190426604566 | 2383409200765930 |
| 2 | 48 | 102173818102936 | 179301158607720 |
| 3 | 48 | 74564278149742 | 206910698560914 |
| 4 | 48 | 83300860080177 | 198174116630479 |
| 5 | 48 | 77774747299603 | 203700229411053 |
| 6 | 48 | 65652020484985 | 215822956225671 |

**[C] First meetings and survival at shift one.**

| Depth | First | Cumulative | Surviving |
| --- | ---: | ---: | ---: |
| 1 | 0 | 0 | 2 |
| 2 | 0 | 0 | 4 |
| 3 | 1 | 1 | 7 |
| 4 | 1 | 3 | 13 |
| 5 | 2 | 8 | 24 |
| 6 | 2 | 18 | 46 |
| 7 | 3 | 39 | 89 |
| 8 | 4 | 82 | 174 |
| 9 | 6 | 170 | 342 |
| 10 | 11 | 351 | 673 |
| 11 | 19 | 721 | 1327 |
| 12 | 34 | 1476 | 2620 |
| 13 | 60 | 3012 | 5180 |
| 14 | 106 | 6130 | 10254 |
| 15 | 190 | 12450 | 20318 |
| 16 | 341 | 25241 | 40295 |
| 17 | 623 | 51105 | 79967 |
| 18 | 1148 | 103358 | 158786 |
| 19 | 2124 | 208840 | 315448 |
| 20 | 3963 | 421643 | 626933 |
| 21 | 7451 | 850737 | 1246415 |
| 22 | 14072 | 1715546 | 2478758 |
| 23 | 26699 | 3457791 | 4930817 |
| 24 | 50913 | 6966495 | 9810721 |
| 25 | 97379 | 14030369 | 19524063 |
| 26 | 186769 | 28247507 | 38861357 |
| 27 | 359164 | 56854178 | 77363550 |
| 28 | 692079 | 114400435 | 154035021 |
| 49 | 850836869693 | 262562619906915 | 300387333514397 |
| 50 | 1670413825338 | 526795653639168 | 599104253203456 |
| 51 | 3280797880277 | 1056872105158613 | 1194927708526635 |
| 52 | 6446216287340 | 2120190426604566 | 2383409200765930 |

**[C] First-hit numerators for all six shifts, each with denominator $2^a$.**

| Depth $a$ | $d=1$ | $d=2$ | $d=3$ | $d=4$ | $d=5$ | $d=6$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 3 | 1 | 0 | 0 | 0 | 0 | 0 |
| 4 | 1 | 1 | 0 | 0 | 0 | 0 |
| 5 | 2 | 1 | 0 | 1 | 1 | 0 |
| 6 | 2 | 2 | 1 | 1 | 1 | 0 |
| 7 | 3 | 3 | 2 | 2 | 2 | 1 |
| 8 | 4 | 5 | 4 | 4 | 4 | 3 |
| 9 | 6 | 8 | 7 | 8 | 6 | 5 |
| 10 | 11 | 13 | 14 | 13 | 11 | 11 |
| 11 | 19 | 25 | 27 | 24 | 21 | 23 |
| 12 | 34 | 46 | 49 | 48 | 40 | 42 |
| 13 | 60 | 83 | 92 | 88 | 75 | 83 |
| 14 | 106 | 152 | 169 | 166 | 144 | 160 |
| 15 | 190 | 275 | 308 | 312 | 273 | 297 |
| 16 | 341 | 498 | 563 | 572 | 517 | 569 |
| 17 | 623 | 904 | 1039 | 1067 | 966 | 1065 |
| 18 | 1148 | 1662 | 1914 | 1969 | 1807 | 1994 |
| 19 | 2124 | 3062 | 3549 | 3656 | 3387 | 3763 |
| 20 | 3963 | 5673 | 6614 | 6825 | 6332 | 7029 |
| 21 | 7451 | 10577 | 12356 | 12702 | 11870 | 13225 |
| 22 | 14072 | 19807 | 23182 | 23802 | 22378 | 24963 |
| 23 | 26699 | 37254 | 43705 | 44770 | 42154 | 46978 |
| 24 | 50913 | 70404 | 82622 | 84232 | 79798 | 89056 |
| 25 | 97379 | 133535 | 156876 | 159460 | 151669 | 169041 |
| 26 | 186769 | 254255 | 298759 | 302576 | 288651 | 321275 |
| 27 | 359164 | 485528 | 570303 | 575530 | 551636 | 613596 |
| 28 | 692079 | 929467 | 1092013 | 1099124 | 1056923 | 1172947 |
| 29 | 1336125 | 1784092 | 2095408 | 2102414 | 2028123 | 2247383 |
| 30 | 2583668 | 3431533 | 4028262 | 4031475 | 3903431 | 4318626 |
| 31 | 5002992 | 6611930 | 7761388 | 7750159 | 7524172 | 8306615 |
| 32 | 9701007 | 12764380 | 14975830 | 14918545 | 14525579 | 16012826 |
| 33 | 18831364 | 24676837 | 28940116 | 28777206 | 28097580 | 30919696 |
| 34 | 36594031 | 47771480 | 56011689 | 55596533 | 54406092 | 59767269 |
| 35 | 71181933 | 92605720 | 108525840 | 107538749 | 105491130 | 115730549 |
| 36 | 138581314 | 179707773 | 210534034 | 208336269 | 204804960 | 224328679 |
| 37 | 270031575 | 349115348 | 408871986 | 404036452 | 397945442 | 435298584 |
| 38 | 526578515 | 678903561 | 794778808 | 784413932 | 774077369 | 845721296 |
| 39 | 1027613844 | 1321357323 | 1546447719 | 1524624857 | 1507059586 | 1644427583 |
| 40 | 2006798034 | 2574061563 | 3011549632 | 2965784906 | 2936279271 | 3200516330 |
| 41 | 3921584878 | 5018347666 | 5869251662 | 5774577893 | 5725896200 | 6234670527 |
| 42 | 7668141740 | 9790836540 | 11447823733 | 11253018193 | 11173357710 | 12153737826 |
| 43 | 15002963695 | 19115965473 | 22344032984 | 21944574366 | 21818043324 | 23711557947 |
| 44 | 29370243602 | 37346996679 | 43640946950 | 42827523420 | 42633388484 | 46292139939 |
| 45 | 57526910624 | 73011190552 | 85292766666 | 83639136618 | 83354595651 | 90433359316 |
| 46 | 112734491839 | 142819677290 | 166795597565 | 163444549868 | 163068544232 | 176783853784 |
| 47 | 221031241437 | 279530089404 | 326371814987 | 319603531074 | 319194979657 | 345780719281 |
| 48 | 433564004317 | 547403056424 | 638969458164 | 625310808685 | 625114233993 | 676715371143 |

**[C] Surviving numerators for all six shifts, each with denominator $2^a$.**

| Depth $a$ | $d=1$ | $d=2$ | $d=3$ | $d=4$ | $d=5$ | $d=6$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 2 | 2 | 2 | 2 | 2 |
| 2 | 4 | 4 | 4 | 4 | 4 | 4 |
| 3 | 7 | 8 | 8 | 8 | 8 | 8 |
| 4 | 13 | 15 | 16 | 16 | 16 | 16 |
| 5 | 24 | 29 | 32 | 31 | 31 | 32 |
| 6 | 46 | 56 | 63 | 61 | 61 | 64 |
| 7 | 89 | 109 | 124 | 120 | 120 | 127 |
| 8 | 174 | 213 | 244 | 236 | 236 | 251 |
| 9 | 342 | 418 | 481 | 464 | 466 | 497 |
| 10 | 673 | 823 | 948 | 915 | 921 | 983 |
| 11 | 1327 | 1621 | 1869 | 1806 | 1821 | 1943 |
| 12 | 2620 | 3196 | 3689 | 3564 | 3602 | 3844 |
| 13 | 5180 | 6309 | 7286 | 7040 | 7129 | 7605 |
| 14 | 10254 | 12466 | 14403 | 13914 | 14114 | 15050 |
| 15 | 20318 | 24657 | 28498 | 27516 | 27955 | 29803 |
| 16 | 40295 | 48816 | 56433 | 54460 | 55393 | 59037 |
| 17 | 79967 | 96728 | 111827 | 107853 | 109820 | 117009 |
| 18 | 158786 | 191794 | 221740 | 213737 | 217833 | 232024 |
| 19 | 315448 | 380526 | 439931 | 423818 | 432279 | 460285 |
| 20 | 626933 | 755379 | 873248 | 840811 | 858226 | 913541 |
| 21 | 1246415 | 1500181 | 1734140 | 1668920 | 1704582 | 1813857 |
| 22 | 2478758 | 2980555 | 3445098 | 3314038 | 3386786 | 3602751 |
| 23 | 4930817 | 5923856 | 6846491 | 6583306 | 6731418 | 7158524 |
| 24 | 9810721 | 11777308 | 13610360 | 13082380 | 13383038 | 14227992 |
| 25 | 19524063 | 23421081 | 27063844 | 26005300 | 26614407 | 28286943 |
| 26 | 38861357 | 46587907 | 53828929 | 51708024 | 52940163 | 56252611 |
| 27 | 77363550 | 92690286 | 107087555 | 102840518 | 105328690 | 111891626 |
| 28 | 154035021 | 184451105 | 213083097 | 204581912 | 209600457 | 222610305 |
| 29 | 306733917 | 367118118 | 424070786 | 407061410 | 417172791 | 442973227 |
| 30 | 610884166 | 730804703 | 844113310 | 810091345 | 830442151 | 881627828 |
| 31 | 1216765340 | 1454997476 | 1680465232 | 1612432531 | 1653360130 | 1754949041 |
| 32 | 2423829673 | 2897230572 | 3345954634 | 3209946517 | 3292194681 | 3493885256 |
| 33 | 4828827982 | 5769784307 | 6662969152 | 6391115828 | 6556291782 | 6956850816 |
| 34 | 9621061933 | 11491797134 | 13269926615 | 12726635123 | 13058177472 | 13853934363 |
| 35 | 19170941933 | 22890988548 | 26431327390 | 25345731497 | 26010863814 | 27592138177 |
| 36 | 38203302552 | 45602269323 | 52652120746 | 50483126725 | 51816922668 | 54959947675 |
| 37 | 76136573529 | 90855423298 | 104895369506 | 100562216998 | 103235899894 | 109484596766 |
| 38 | 151746568543 | 181031943035 | 208995960204 | 200340020064 | 205697722419 | 218123472236 |
| 39 | 302465523242 | 360742528747 | 416445472689 | 399155415271 | 409888385252 | 434602516889 |
| 40 | 602924248450 | 718910995931 | 829879395746 | 795345045636 | 816840491233 | 866004517448 |
| 41 | 1201926912022 | 1432803644196 | 1653889539830 | 1584915513379 | 1627955086266 | 1725774364369 |
| 42 | 2396185682304 | 2855816451852 | 3296331255927 | 3158578008565 | 3244736814822 | 3439394990912 |
| 43 | 4777368400913 | 5692516938231 | 6570318478870 | 6295211442764 | 6467655586320 | 6855078423877 |
| 44 | 9525366558224 | 11347686879783 | 13096996010790 | 12547595362108 | 12892677784156 | 13663864707815 |
| 45 | 18993206205824 | 22622362569014 | 26108699254914 | 25011551587598 | 25702000972661 | 27237296056314 |
| 46 | 37873677919809 | 45101905460738 | 52050602912263 | 49859658625328 | 51240933401090 | 54297808258844 |
| 47 | 75526324598181 | 89924280832072 | 103774834009539 | 99399713719582 | 102162671822523 | 108249835798407 |
| 48 | 150619085192045 | 179301158607720 | 206910698560914 | 198174116630479 | 203700229411053 | 215822956225671 |

**[C] Maximal progression length and one starting residue.**

| Depth | Weight | Length | Residue |
| --- | ---: | ---: | ---: |
| 1 | 0 | 1 | 0 |
| 2 | 0 | 1 | 0 |
| 3 | 1 | 2 | 4 |
| 4 | 1 | 2 | 4 |
| 5 | 2 | 3 | 4 |
| 6 | 2 | 3 | 4 |
| 7 | 2 | 3 | 68 |
| 8 | 3 | 5 | 98 |
| 9 | 3 | 5 | 354 |
| 10 | 3 | 5 | 866 |
| 11 | 4 | 6 | 944 |
| 12 | 4 | 6 | 944 |
| 13 | 5 | 7 | 3988 |
| 14 | 5 | 7 | 12180 |
| 15 | 6 | 9 | 1680 |
| 16 | 6 | 11 | 10640 |
| 17 | 7 | 12 | 7088 |
| 18 | 8 | 13 | 205377 |
| 19 | 8 | 15 | 307201 |
| 20 | 8 | 23 | 614402 |
| 21 | 8 | 23 | 1662978 |
| 22 | 9 | 25 | 819202 |
| 23 | 9 | 25 | 5013506 |
| 24 | 9 | 25 | 5013506 |
| 25 | 9 | 25 | 5013506 |
| 26 | 11 | 26 | 1671169 |
| 27 | 11 | 26 | 1671169 |
| 28 | 12 | 38 | 238587248 |

**[C] Balanced Haar numerators at depth 18, denominator 262144. Dashes mark unused polynomial displacements.**

| Map | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $3x+1$ | 103358 | 70350 | 40404 | 48407 | 44311 | 30120 |
| $3x-1$ | 103358 | 70350 | 40404 | 48407 | 44311 | 30120 |
| $3x+5$ | 0 | 0 | 0 | 0 | 103358 | 0 |
| $5x+1$ | 835 | 1845 | 12010 | 1663 | 3029 | 6428 |
| Polynomial, XOR 1 | 206550 | — | — | — | — | — |

**[C] One million pairs, including both endpoints for each start from 1 through 1000000. Eventual counts use classified pairs only.**

| Map | Unresolved pairs | Same basin | Equal time | Balanced | Equal root times | Equal root times and counts |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $3x+1$ | 0 | 1000000 | 735097 | 477248 | 477245 | 477245 |
| $3x-1$ | 0 | 622819 | 547813 | 496258 | 491902 | 491902 |
| $3x+5$ | 0 | 257845 | 46610 | 0 | 0 | 0 |
| $5x+1$ | 999666 | 196 | 153 | 153 | 153 | 153 |
| Polynomial, integer successor | 0 | 1000000 | 1000000 | 999981 | 817037 | 817019 |
| Polynomial, XOR 1 | 0 | 999999 | 999999 | 999999 | 822702 | 822702 |

**[C] Direct shortcut deadline and further first-hit comparisons. Entry means equal first cycle-entry times in the same basin.**

| Map | Meet by 24 | Balanced by 24 | Entry | Both reach 1 | Equal finite times to 1 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $3x+1$ | 415129 | 415090 | 477246 | 1000000 | 477245 |
| $3x-1$ | 415369 | 415357 | 480754 | 203662 | 160999 |
| $3x+5$ | 2 | 0 | 651 | 18183 | 0 |
| $5x+1$ | 4833 | 4833 | 155 | 55 | 40 |
| Polynomial, integer successor | 804163 | 804144 | 817037 | 1000000 | 817037 |
| Polynomial, XOR 1 | 811266 | 811266 | 822702 | 999999 | 822702 |

**[C] Ordinary-clock root comparisons and maximal shortcut runs in the classified sample, allowing the final right endpoint 1000001.**

| Map | Equal ordinary first times | Equal ordinary phase | Run start | Length |
| --- | ---: | ---: | ---: | ---: |
| $3x+1$ | 477245 | 622211 | 596310 | 40 |
| $3x-1$ | 491902 | 520680 | 883541 | 56 |
| $3x+5$ | 0 | 0 | 1 | 1 |
| $5x+1$ | 153 | 153 | 851961 | 4 |

**[C] $3x-1$ basin pairs, with the left start indexing rows and ? indicating an unresolved start.**

| Root | 1 | 5 | 17 |
| --- | ---: | ---: | ---: |
| 1 | 203662 | 58325 | 65692 |
| 5 | 58150 | 200540 | 64661 |
| 17 | 65867 | 64486 | 218617 |

**[C] $3x+5$ basin pairs, with the left start indexing rows and ? indicating an unresolved start.**

| Root | 1 | 5 | 19 | 23 | 187 | 347 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 18183 | 35435 | 65881 | 12369 | 4330 | 4793 |
| 5 | 34949 | 0 | 124555 | 23377 | 8029 | 9090 |
| 19 | 66226 | 123730 | 230277 | 43066 | 15621 | 17501 |
| 23 | 12420 | 23013 | 43287 | 7813 | 2662 | 3775 |
| 187 | 4412 | 8324 | 15313 | 2614 | 755 | 1112 |
| 347 | 4800 | 9498 | 17109 | 3731 | 1133 | 817 |

**[C] $5x+1$ basin pairs, with the left start indexing rows and ? indicating an unresolved start.**

| Root | 1 | 13 | 17 | ? |
| --- | ---: | ---: | ---: | ---: |
| 1 | 55 | 36 | 5 | 4228 |
| 13 | 44 | 120 | 33 | 7130 |
| 17 | 8 | 12 | 21 | 1630 |
| ? | 4216 | 7159 | 1612 | 973691 |

**[C]** The three balanced adjacent pairs with distinct first hitting times in the positive triple sample start at 2, 4 and 5. The quintuple sample has 986678 unresolved left starts. Its direct deadline already gives 4833 successful meetings, including many pairs without a known eventual basin.

**[C] Long runs starting at $2^m+1$. The first common balanced label occurs at depth $a$ with weight $k$ and value $y$.**

| $m$ | Length | $a$ | $k$ | $y$ | Shortcut first time | Ordinary first time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 26 | 107 | 53 | 2203619904749 | 321 | 483 |
| 70 | 63 | 223 | 115 | 647671754 | 373 | 564 |
| 300 | 1023 | 1063 | 542 | 82003684570221355711634935280 | 1443 | 2164 |
| 500 | 35654 | 1488 | 726 | 9384155820326823773319785917595807161309808164604 | 2204 | 3279 |

**[C]** The first 10, 20, 50 and 100 inputs of the applicable rows are subblocks. Each step updates all distinct pairs of value and accumulated weight, merging duplicates only after exact equality. While there are multiple labels the minimum value is checked to exceed 1. The final common path is followed to its first hit. No maximality assertion is needed for these four examples.
