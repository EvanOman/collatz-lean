# Stage-2 Certified Dossier #33 — Dividing-Prime Matthews–Watts Maps and the Adelic Joining of the Binary Rational Laws (Continents 135–136)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA` (Stage-1 Wave 117A + Cross-Model Hostile Referee Certification Wave 129, errata absorbed; see the Referee Certification Record).** Paper mathematics with an exact and interval-certified computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **External dependency map (`[R]`):**
> - **(D19)** Dossier #19, [`extremal-trees-sumsets-and-quadratic-countermodels.md`](./extremal-trees-sumsets-and-quadratic-countermodels.md), Lemma 19.1 (stationary information lemma), Theorem 19.2 and §3.3 (covering and padding). **Method only**: §§5.1–5.2 below re-prove a colored, composite-prime-power version in full. **Dossier #19 carries an External-Review & Non-Looping Note: external expert review of Lemma 19.1 is recommended before the stopping-time corollary is cited as established literature.** The same recommendation applies to the information lemma (5.2) here, and hence to the **lower** halves of Theorem 5.1 (pointwise inverse growth and the record bound \(1/g\)); see erratum `E1`. The non-looping requirement of that note is met by the first-hit construction at the end of §5.2.
> - **(D15)** Dossier #15, [`late-landings-and-3adic-renyi-spectrum.md`](./late-landings-and-3adic-renyi-spectrum.md), Theorems 15.6 and 15.10 (zero `[R]`). Method for §4.2, re-proved with colors, signs and prime powers.
> - **(D23)** Dossier #23, [`orbit-height-laws-and-dirichlet-boundary.md`](./orbit-height-laws-and-dirichlet-boundary.md), §1, the discrete renewal argument (cited at Stage 1 by its Wave 112A locator "C113 §2"). Re-proved in §1 below with the nonlattice condition made explicit.
> - **(D30)** Dossier #30, [`canonical-wraps-and-rational-denominators.md`](./canonical-wraps-and-rational-denominators.md), Theorem 128.2 and §128.3 (affine-unit sieve). Unconditional there (outside that dossier's conditional block); re-proved in §10.1.
> - **(GGM)** F. Gonçalves, R. Greenfeld and J. Madrid, *Generalized Collatz maps with almost bounded orbits*, [arXiv:2111.06170](https://arxiv.org/abs/2111.06170): Def. 1.2, Thm. 1.3, (4.1), Prop. 4.1, (4.2). Used only for the existence of the \(L^1\) density and for subcritical integrability in Theorem 4.1; every other statement of §4 is proved here.
> - **(KK)** S. Kittle and C. Kogler, *Dimension of contracting on average self-similar measures*, [arXiv:2501.17795](https://arxiv.org/abs/2501.17795) (v1 preprint), Theorem 1.2 (dimension value \(\min(1,h_{\rm RW}/|\chi|)\)). **Exact dimensionality** of contracting-on-average self-similar measures is recorded in KK §1 as well established, citing D.-J. Feng (2023) ([Fen23] there); it is that input, not Theorem 1.2, that §§11–12 use (erratum `E2`).
> - **(M)** Meta-barrier catalogue: Theorem M in [`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md), the amendments in [`../../docs/STATUS.md`](../../docs/STATUS.md) (Tests 59, 64, 76, 93 and 133), and the extended labels of [`../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md`](../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md) and [Dossier #32](./coalescence-and-entire-dynamics.md).
>
> **Conditionality:** Theorems 1.1, 3.1, 4.2, all of §4.1 except the \(L^q\) membership clause, the **upper** half of Theorem 5.1, and all of Part II are proved without (D19). The \(L^q\) membership clause of Theorem 4.1 is conditional on (GGM) Prop. 4.1, as its statement says. The **lower** halves of Theorem 5.1 rest on the information lemma (5.2), whose method carries the (D19) external-review recommendation. The dimension and graph statements of §§8, 11 and 12 use (KK) and Feng's exact dimensionality.
> **Scope boundary:** permanent theory and fast-kill controls. Every integer mechanism is stress-tested against \(3x-1\), \(3x+5\), \(5x+1\), a carry-free \(\mathbb F_2[z]\) control and a sparse edited ray. Nothing here proves or refutes cycle-freeness or non-divergence. Stage-1 record: [`wave117a-c135-pdiv-matthews-watts-and-c136-adelic-joining.md`](../autopsies/wave117a-c135-pdiv-matthews-watts-and-c136-adelic-joining.md).

## Findings and scope

**[P]** The multiplier walk has exponent one exactly on \(m=p+1\). Increased by one, its exponent is the critical integrability index of the associated multiplier-adic density under the mixing input in §4. There is an exceptional parity obstruction to Haar coalescence at signed \((3,5)\). At \((3,4)\) the full inverse tree at 1 grows at rate \(3/2\) per step for either offset convention. **[P][R: (D19) method — external-review recommendation, `E1`]** The lower half of that growth statement, like every lower bound of Theorem 5.1, rests on the information lemma (5.2).

**[C]** At \((3,5)\) the exponent lies between \(0.0906546876172646\) and \(0.0906546876172647\). The corresponding independent-record power is just over 12. Positive offsets give a 60-digit shortcut peak starting at 85925. All 26 million signed inputs in the census reach a repeated state. This includes two million inputs for the binary comparison.

**[P]** On either open side of the real drift transition the Fourier transform decays faster than every inverse power of the logarithm. At fair bias the real law has a density in every finite \(L^q,\ q\ge1\). The adelic limit splits off exactly the opposite local coordinate when the drift changes sign. In the positive chamber a common source need not give a graph over either marginal. At fair bias neither coordinate determines the other.

**[R: (KK) Theorem 1.2 and Feng's exact dimensionality via (KK) §1, §8 below]** The real dimension formula uses an exponential separation result for similarities contracting on average. **[P]** The joint dimension calculation needs an additional arithmetic spacing argument.

**[H]** A full absolute-continuity classification away from fair bias, power Fourier decay, positive Sobolev regularity at fair bias, and exact worst-case integer record laws are unresolved here. **[P]** There is no implication to the truth or falsity of the frozen proposition. The target in Collatz/Statement.lean is universal eventual hitting of 1 by positive integers for the unshortened binary rule. Its omitted step following an odd input is forced even division, so shortcutting preserves that hitting event but can change maxima and clocks. This paper contains no Lean.

### Reading convention and Gate 0

[P] A tag governs its paragraph, display, proof or explicitly labeled table until superseded. [P] means a mathematical deduction, including deductions under explicitly identified inputs. [C] means a finite integer certificate. An [R: source] tag identifies a research dependency or attribution. [H] marks an unproved assertion or question. Standard elementary probability, entropy, measure theory, Fourier analysis and calculus are used in their usual forms. Logarithms are natural unless a base is displayed. \(H(t)=-t\log t-(1-t)\log(1-t)\).

[P] The first probe replaces an orbit by a residue itinerary with a multiplicative height and additive intercept. A hypothetical integer escape gives a stationary empirical law with constrained digit frequency. A blind exclusion would require a contradiction even for a singular empirical component. The second probe sends a periodic itinerary to one rational point in three completions. A positive integer cycle requires **complete** denominator cancellation at a lattice point. To exclude a marked point by counting in a slice of size \(L\) one needs a strict bound below \(1/L\) on its event probability, or a separate deterministic impossibility. An \(o(1)\) error cannot pay this cost. Both proposed global engines fail the controls in §13. The results retained here concern the exact laws and the limits of those probes.

[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2, Tests 1–159] The scope excludes another binary peak-record experiment, iteration of the parity isometry and function-field classification. Inputs from earlier waves are identified where used. The change of dividing prime, the real regularity question and the joint law are the subjects here.

# I. Continent 135 · Changing the dividing prime

## 1. Coding and the two exponents

[P] **Minimal tables (Stage 2, `M1`).** For \(i\ne0\) the offset \(r_i\) is the residue of \(-mi\bmod p\). Table P takes it in \([1,p-1]\); table S takes the least absolute representative in \((-p/2,p/2)\). For \(p=2\) the signed choice is a tie, so \((2,3)\) has only table P, and statements about "either minimal table" at \((2,3)\) mean table P. Theorem 3.1 holds for every prime \(p\ge3\) and every admissible \(m\), not only the four primes tabulated (`M5`). Write \(r_0=0,\ e_i=1_{i\ne0}\). On \(x=i+py\) the map in the question is
\[
 T(x)=m^{e_i}y+c_i,\qquad c_i=(m^{e_i}i+r_i)/p.
\]
Each branch, with normalized conditional Haar measure, maps bijectively onto \(\mathbb Z_p\) with Haar law when \(p\nmid m\). The digit at date \(j\) is \(T^j x\bmod p\). Agreement up to the first \(s\) digits is equivalent to agreement modulo \(p^s\), by induction using the unit slope on \(y\). Every nested sequence of cylinders has one point. Thus the itinerary is an onto isometry in the first-disagreement metric \(p^{-s}\), intertwines \(T\) with the shift, and sends Haar to the uniform independent product. Conversely if \(p\mid m\), the nonzero branches send conditional mass into single residues mod \(p\). On each residue the total mass would have to be \(1/p^2+j/p=1/p\) for some integer \(j\), impossible. This proves necessity even for preservation alone. For a chronological word of length \(S\), \(K=\sum e_{i_j}\), induction gives
\[
 p^S T^S x=m^K x+Q,\quad
 Q=\sum_{j=0}^{S-1}p^j r_{i_j} m^{\sum_{l>j}e_{i_l}}.
\]
Repeating the word gives exactly \(x=Q/(p^S-m^K)\), whose denominator before reduction is a unit at \(p\). The formula includes \(K=0\).

[P] Put \(a=(p-1)/p,\ \beta=m^{e_i}/p\). The drift \(\mu=a\log m-\log p\) is negative exactly for \(m^{p-1}<p^p\). Equality is impossible by coprimality. There are no omitted integers in the negative lists \(3;\ 4,5;\ 6,7;\ 8,9\) for the four primes in order, by raising the endpoints to \(p-1\). The restriction \(m>p\) is in force throughout. The moment function
\[
 f(t)=E\beta^t=\frac{1+(p-1)m^t}{p^{t+1}}
\]
is strictly convex with \(f(0)=1,\ f'(0)=\mu\) and tends to infinity. Its positive solution to \(f(t)=1\) exists uniquely exactly under negative drift. Since \(f(1)=1\) iff \(m=p+1\), strict Jensen gives negative drift there and the solution is one. For every larger admissible negative-drift multiplier \(0<\theta<1\). This holds for every prime including 2.

[P] For \(v(r)=r\log m-\log p>0\), the exact infimum of \(D_{\rm KL}(r\Vert a)/v(r)\) over Bernoulli frequencies is \(\theta\). Indeed the tilt \(r_*=a(m/p)^\theta\) has \(v(r_*)=f'(\theta)>0\), and subtracting \(\theta v(r)\) from the divergence leaves \(D_{\rm KL}(r\Vert r_*)\). This gives uniqueness and \(r_*=1-p^{-2}\) in the exponent-one family.

### Renewal argument used in both continents

[R: (D23) [Dossier #23](./orbit-height-laws-and-dirichlet-boundary.md) §1, discrete renewal argument] We include the proof to specify the nonlattice condition. [P] Let \(\nu\) be a bounded discrete step law of mean \(b>0\) whose support generates a dense additive group. For \(U=\sum_{n\ge0}\nu^{*n}\), the mass of any unit interval is uniformly bounded. After first entrance, a return \(j\) steps later has probability at most \(e^\epsilon(Ee^{-\epsilon X})^j\), \(X\sim\nu\), summable for small \(\epsilon>0\). Any sequence of translates toward \(+\infty\) therefore admits a vaguely convergent subsequence by compact exhaustion. Its limit \(V\) satisfies \(V=V*\nu\). For two atoms \(x,y\), the variation distance of \(\nu^{*n}\) from its translate by \(x-y\) tends to zero. Conditional on the positions taking these two values and on all other draws, this is bounded by twice the maximal binomial mass on the selected positions, tending to zero in mean. Applying the iterated equation to a continuous compactly supported test convolved with \(V\) gives invariance under atom differences, then under every atom by the equation itself. Hence \(V\) is constant Lebesgue measure by density. For a continuous ramp \(g\) from 0 to 1 constant outside \([-1,1]\), the compactly supported function \(g-\nu*g\) has integral \(b\), and convolving it with \(U\) gives \(g\) by telescoping and the strong law. Thus the constant is \(1/b\). This proves
\[
 (U*h)(x)\longrightarrow b^{-1}\int h
\]
for continuous tests with summable unit suprema, and also for compact Riemann-integrable tests by bracketing.

**[P] Theorem 1.1.** Put \(W=\sup_{j\ge0}\prod_{i=1}^j\beta_i\) under iid digits with negative drift. Under the tilt with weights \(\beta^\theta\), let \(L\) denote the first strict ascending ladder height of \(\sum\log\beta_i\). Then
\[
 \Pr(W>u)\sim C u^{-\theta},\qquad
 C=\frac{1-E_*e^{-\theta L}}{\theta E_*L}.
\]
Indeed the tilted drift is positive. The iid successive ladder increments lie in \((0,\log(m/p)]\). Their support contains \(h=\log(m/p)\) and \(jh-\log p\) with \(j\) least giving positivity, by starting with one zero. Their ratio is irrational by coprimality. Tilting at the first crossing of \(x=\log u\), by summing finite words, gives \(e^{\theta x}\Pr(W>e^x)=E_*e^{-\theta O_x}\) for overshoot \(O_x\). This is ladder renewal convolved with \(1_{s\ge0}E_*[e^{-\theta(L-s)}1_{L>s}]\). The kernel is Riemann integrable by monotonicity after removing the exponential. Integration gives the stated constant. In particular the tail is asymptotic despite the countable support.

[P] For independent copies \(W_n\), \(\max_{n\le N} n W_n/N^{1+1/\theta}\) has limiting CDF \(\exp[-C x^{-\theta}/(1+\theta)]\) for \(x>0\). Multiply the independent probabilities, using the uniform tail equivalent since the smallest threshold tends to infinity and the largest exceedance probability is \(O(1/N)\). The almost sure log power follows by summing the upper union bound and the lower no-exceedance bound at dyadic \(N\) with powers shifted by \(\pm\epsilon\), then interpolating. [H] This is a model for record peaks. Dependence after mergers and late parts of integer paths are outside the proof.

## 2. The stopping record and the singularity threshold

[P] Define
\[
 h(r)=H(r)+r\log(p-1)-r\log m,\quad
 c\in(0,1): h(c)=0,\quad \alpha=\log p/\log m,\quad
 g=\log p-c\log m .
\]
Strict concavity gives one positive zero. We have \(h(a)>0\) and \(h(\alpha)<0\) since \(H(r)+r\log(p-1)\) is uniquely maximal at \(a<\alpha\). Thus \(a<c<\alpha,\ g>0\). For an iid multiplier walk let the clock be first passage of \(\log n+\sum\log\beta_i\) to \(\le0\). For independent starts the maximum clock through \(N\), divided by \(\log N\), tends almost surely to \(1/g\).

[P] Indeed at \(k\sim t\log N,\ t>1/|\mu|\), put \(r_t=(\log p-1/t)/\log m\). The event of surviving through \(k\) costs at most \(N^{-tD_{\rm KL}(r_t\Vert a)+o(1)}\) by the binomial bound. For \(N/2\le n\le N\) choose the least integer weight strictly above \((k\log p-\log(N/2))/\log m\). At least \(1/k\) of the words at that weight survive. Rotate immediately after a minimum of the partial sums centered by the realized slope. The rotated sums stay above the chord and every orbit has at most \(k\) words. The binomial mass at the chosen weight attains the same exponent by factorial bounds. Now \(tD_{\rm KL}(r_t\Vert a)-1=-t h(r_t)\). Union above threshold and independence on the upper half below threshold give summable dyadic errors. Monotonicity completes the proof. For base-\(p\) logs the constant is \(\log p/g\). Section 5 gives actual successful integer record lower bounds where a covering argument applies.

[C] Enclosures from roots.txt. In columns marked ↓ the displayed decimal is a lower endpoint and one unit of its last place is added for the upper endpoint. Entries written as integers for \(\theta,E\) are exact. Here \(E=1+1/\theta,\ \delta=(\alpha-c)/(1-c)\).

| \(p,m\) | \(\theta\) ↓ | \(E\) ↓ | \(c\) ↓ | \(\delta\) ↓ | \(1/g\) ↓ |
|---|---:|---:|---:|---:|---:|
|2,3|1|2|.6090897679|.0558695676|41.67764765|
|3,4|1|2|.7729078047|.0861916260|36.85337451|
|3,5|.0906546876172646|12.0308691837525613|.6822633726|.0010789496|1812.41353094|
|5,6|1|2|.8841836586|.1214055195|39.69282580|
|5,7|.1875287464604519|6.3325157815785364|.8259668089|.0064393833|458.56494720|
|7,8|1|2|.9250994557|.1426627584|45.00468163|
|7,9|.2402670260504373|5.1620359499104875|.8841836586|.0124180746|316.44733526|

## 3. The coupled arms

### Merge probabilities on the dividing-prime integers

**[P] Theorem 3.1.** Suppose \(p\ge3\) is prime, \(p<m<p^{p/(p-1)}\) is an integer, and use either minimal table in the question. For integral \(h\) put
\[
 p_{\rm cong}(h)=\Pr_{x\sim\mathrm{Haar}(\mathbb Z_p)}
 (\exists s,t\ge0:\ T^s(x)=T^t(x+h)).
\]
Then \(p_{\rm cong}(h)=1\) everywhere except for the signed table at \((3,5)\), where \(p_{\rm cong}(h)=\mathbf{1}_{2\mid h}\). In each case where this probability is one, for fixed \(h\ne0\), the first synchronous meeting \(B\) with equal nonzero-branch counts satisfies \(\Pr(B>n)\asymp_h n^{-1/2}\).

[P] On any pair of fixed word cylinders, different slopes give at most one solution. Equal slopes force equal times and equal nonzero counts by coprimality. Thus unequal-slope exceptions have zero mass. For signed \((3,5)\) each nonzero step flips parity on integer inputs, while each zero step preserves it. Equal slopes plus agreement would give an affine identity on a cylinder containing integers, impossible at odd \(h\).

[P] Orient the current arms as \(Y=m^lX+b\), with \(l\ge0\) the difference of the counts. At ties choose \(b\ge0\). Initially \(b=|h|\). Given a finite pair history the fresh digit \(i=X\bmod p\) is uniform by full coding and the unit slope of the relation. Put \(j=m^li+b\bmod p\). Before any exchange the update is
\[
 l'=l+[j\ne0]-[i\ne0],\qquad
 b'=\big(m^{[j\ne0]}b+r_j-m^{l'}r_i\big)/p.
\]
Here \(r_0=0\). A negative \(l'\) requires exchange and sends \(b'\) to \(-mb'\) at level 1. Thus oriented intercepts remain integers. At \(l>0\), if \(p\nmid b\) there are two possible jump digits, one for each sign. Otherwise there is only holding. For the latter case let
\[
 t=\min_{i\ne0} v_p(r_{m^li\bmod p}-m^lr_i).
\]
Iterating the defining congruence \(p-1\) times yields \(p^t\mid m^{l(p-1)}-1\), since the offsets are units. Hence \(t\le v_p(m^{p-1}-1)+v_p(l)\), by binomial expansion since raising a principal unit to a prime-to-\(p\) power preserves its difference valuation and raising to \(p\) increases it by one. For \(1\le v_p(b)<t\) the valuation falls by one on every digit. For \(v_p(b)\ge t\ge1\), digit zero or a minimizing digit reaches \(t-1\) with probability at least \(1/p\). Here \(t\ge1\) follows from the branch congruences. Since a unit yields a jump with probability \(2/p\), repeated attempts cost at most \(C(1+v_p(l))\) in conditional mean. Consequently the embedded jumps form simple symmetric walk up to zero.

[P] An epoch consists of one step from level zero followed by the wait to return there. Its length \(T\) satisfies \(E(T\wedge n)\ll\sqrt n\) uniformly. Indeed, on departure from zero stop the walk from 1 at zero or \(L=\lceil\sqrt n\rceil+1\). Its upper exit probability is \(1/L\) and its expected visits to \(1\le l<L\) are \(2(L-l)/L\), by solving the linear difference equations with boundary zero and unit source at 1. Thus the truncated cost is bounded by \(1+n/L+2C\sum_{1\le l<L}(1+v_p(l))=O(\sqrt n)\).

[P] Write \(Z=|b|/m^l\). The update gives \(Z'\le L_i Z+C\), with \(L_i=m^{[i\ne0]}/p\) and the option to lower this to \(1/p\) at a zero-level exchange. By negative drift choose \(0<a<1\) with \(\rho_s=E L_i^s<1\) for \(0<s\le a\). For the additive recursion \(R'=L_iR+C\) from \(R_0=0\), subadditivity gives \(\sup_t E R_t^a<\infty\). On \(2^j\le T<2^{j+1}\), Hölder bounds the contribution to \(E R_T^{a/8}\) by \(O(2^{j/8}2^{-7j/16})\), summable. The product of the factors \(L_i^{a/8}\) is a nonnegative supermartingale. Stopping from step 1 at \(T\wedge n\) and applying Fatou bounds its expectation at \(T\) by \(\rho_{a/8}\). Hence the epoch chain at level zero, with \(V=|b|^{a/8}\), satisfies \(E V'\le\rho_{a/8}V+C'\). Outside a finite set its drift is at most \(-1\), so expected entrance time in epochs is at most \(V\) by summing stopped drift bounds.

[P] For accessibility, choose both zero while \(p\mid b\ne0\), dividing by \(p\). Otherwise choose \(i=0\), obtaining \(l=1,c=(mb+r_{b\bmod p})/p>0\). Divide \(c\) by \(p\) via both zeros until a unit \(u\) remains. Choose \(i\equiv-u/m\pmod p\), so \(j=0\) and level zero returns at \((u-r_i)/p\). Positive offsets give \(\lfloor u/p\rfloor<b\), since \(m<2p\) by \(p<2^{p-1}\) and \(p^2-m>p-1\). Signed offsets give nearest integer to \(u/p\), at most \(mb/p^2+(p^2-1)/(2p^2)<b\) for \(b\ge2\). At \(b=1\), signed \(c\in\{1,2\}\), giving zero for \(p\ge5\), and \(c=1\) for \((3,4)\). For signed \((3,5)\) and admissible shifts all balanced intercepts are even, so 1 never occurs. Thus each admissible finite-set state has a bounded-length positive-probability route to zero, with common lower bound on success. On failure the unconditional expectation of the return cost weighted by failure is bounded uniformly by iterating the drift for the common trial length. Summing geometrically shows expected epoch count \(O(1+|h|^{a/8})\). Summing truncated costs and dividing by \(n\) gives the claimed upper tail. For the lower bound choose both zeros through \(v_p(h)\) steps, then force departure and require the walk from 1 to avoid zero for \(n\) jumps. By reflection this last probability equals \(2^{-n}\binom n{\lfloor n/2\rfloor}\asymp n^{-1/2}\) by the Wallis bounds. This proves the theorem.

[P] The probability statement extends to every \(h\in\mathbb Z_p\). It vanishes off \(\mathbb Z[1/m]\), since every equal-slope identity forces \(m^K h\in\mathbb Z\). On this localization it is one, with the signed \(35\) exception requiring \(h\in2\mathbb Z[1/5]\). Indeed the same count walk returns to zero infinitely often if we keep going after meeting. Until the denominator clears, the intercept is a rational \(p\)-integer and all holding arguments use only its valuation. Each marginal separately has infinitely many active digits, so at a sufficiently late balanced date \(m^K h\) is integral. The current intercept is then an integer by its affine formula and divisibility by the elapsed power of \(p\). For signed \(35\), reducing the balanced formula modulo 2 in the localization shows that parity is preserved. Conditional freshness at the first such date finishes the proof.

## 4. What the other prime sees

[P] Use the inverse limit \(\mathbb Z_m=\lim\mathbb Z/m^n\mathbb Z\) with Haar probability and cells of radius \(m^{-n}\). In particular \(\mathbb Z_4\) is \(\mathbb Z_2\) sampled every two digits. On a Haar \(p\)-adic input the sequence of nonzero colors is uniform on \(1,\ldots,p-1\), independent of the successive waiting times including the success. On a nonzero input the next nonzero state is \((mx+r_i)/p^G\), \(G=v_p(mx+r_i)\). Conditional on the color, the first quotient is Haar and the further zero run has length \(G-1\). Hence \(G\) has positive geometric law of parameter \(a=(p-1)/p\). On the multiplier side the stationary distribution is
\[
 X=\sum_{j\ge1}m^{j-1}r_{i_j}p^{-S_j},\qquad S_j=G_1+\cdots+G_j.
\]
This follows by reading the affine updates backwards. The first \(n\) terms determine the answer modulo \(m^n\), proving uniqueness. Equivalently apply the raw maps independently, including zeros, and group initial zeros with the next active symbol in outside-in order. This is a random stationary measure. \(T\) on integers has no continuous extension as this deterministic branch rule on \(\mathbb Z_m\), since each input residue modulo \(p\) is dense there and the distinct affine formulas disagree. The product of dividing-prime Haar and this stationary law is invariant under updating both coordinates by the digit read on the dividing side, since the next dividing coordinate is fresh.

[P] For positive \(34\) (abbreviating \((3,4)\)), \(3T(x)\equiv2,1\bmod4\) on the two active branches. Valuations are exactly 1 and 0, respectively. Division by 3 preserves them. Thus valuations above one last only through initial zero steps on nonzero integer inputs. Under stationarity each valuation has mass \(1/2\), and the residues \(1,2,3\bmod4\) have masses \(1/8,1/2,3/8\), since \(\Pr(G\ {\rm odd})=3/4\). Signed \(34\) has only odd outputs on active branches. This forced low digit leaves the dividing-prime law unchanged. The positive \(34\) cycle gap is \(3^S-2^{2K}\), using precisely the logarithms 2 and 3 with coefficients \(S,-2K\) on \(\log 3,\log 2\). The sign and allowed coefficients differ from the binary gap, as do the numerator colors. For \(35\), 3 has order 4 mod 5, \(3^4-1\) has 5-valuation one, and 5 has order 2 mod 3 with \(v_3(5^2-1)=1\). Binomial lifting proves primitivity at all powers in both directions.

[R: (GGM) F. Gonçalves, R. Greenfeld and J. Madrid, *Generalized Collatz Maps with Almost Bounded Orbits*, [arXiv:2111.06170](https://arxiv.org/abs/2111.06170) (v2), Def. 1.2 (p and q need not be prime), Thm. 1.3, (4.1), Prop. 4.1, (4.2)] At the Haar bias the law just written is their random variable with \(q=m\). If \(W_n(x)=m^n\Pr(X\equiv x\bmod m^n)\), their fine-scale estimate gives \(\|W_n-W_j\|_1\ll_A j^{-A}\) for every \(n>j\ge1\). Their almost-bounded-minima theorem concerns logarithmic density. [P] All tables (the two minimal tables at each of the six pairs with \(p\ge3\), and table P at \((2,3)\)) have coprime parameters, positive \(mi+r_i\) divisible by \(p\), offsets including a unit, and strict negative drift. Inserting the forced intermediate multiple of \(p\) has no effect on the minimum. The mixing estimate gives an \(L^1\) density by completeness and matching all cylinders. It implies the same rapid decay at primitive characters of conductor \(m^n\) by subtracting \(W_{n-1}\) for characters nontrivial on the last digit. No primitive-root assumption is needed here. None of these statements says that a given integer samples this measure.

### 4.1. Tail–integrability identity for every table

**[P] Theorem 4.1.** For either minimal table and every negative-drift pair at its Haar bias, for real \(q>1\),
\[
 \lim_{n\to\infty}\frac{\log\int W_n^q}{n}
   =(\log R_q)_+,\qquad R_q=\frac{(p-1)m^{q-1}}{p^q-1},\qquad
 D_q=\min\left(1,\frac{\log((p^q-1)/(p-1))}{(q-1)\log m}\right).
\]
Here \(D_q=\lim -\log\sum_x\mu_n(x)^q/((q-1)n\log m)\), where \(\mu_n\) is the residue law. The critical index is exactly \(1+\theta\). Under the cited fine-scale bound the density is in \(L^q\) exactly for \(1\le q<1+\theta\). This argument includes the non-prime-power base 6.

[P] Write \(A_n\) for the truncated series. Each colored gap word has mass \(p^{-S_n}\). At fixed total \(S\), \(B=p^S A_n\) decodes it. Modulo \(p\), \(B=m^{n-1}r_{i_n}\) identifies the last color. For \(n>1\), subtracting that term leaves \(p^{G_n}\) times a unit at \(p\), and division continues the recursion. The total supplies \(G_1\). Thus inside each fixed total and residue, the numbers \(z=B/m^n\) are spaced by at least 1. A fiber of size \(l\) satisfies \(l^q\ll_q\sum(1+|z|)^{q-1}\) by ordering by absolute value.

[P] Counting cells and keeping diagonal word contributions give \(\int W_n^q\ge\max(1,R_q^n)\). For the reverse estimate discard \(S>Cn\), with total mass \(O(e^{-Bn})\) for arbitrarily large fixed \(B\) by the geometric exponential moment and choice of \(C\). Even its maximum density is then exponentially small. Apply the convex power inequality over at most \(Cn\) totals and use the spacing. Up to constants and an exponentially small error the upper bound is
\[
 n^{q-1}R_q^n E_*(1+|z|)^{q-1},
\]
where independent colored gaps have probabilities proportional to \(p^{-qG}\). Reversing their order gives
\[
 |z|\le\frac{\max|r_i|}{m}\sum_{j=0}^{n-1}\prod_{i=1}^j(p^{G_i}/m),\qquad
 E_*(p^G/m)^{q-1}=R_q^{-1}.
\]
Subadditivity or Minkowski bounds the expectation by a polynomial times \(\max(1,R_q^{-n})\). This proves the rates, including polynomial growth at equality. The equation \(R_q=1\) is exactly \(f(q-1)=1\), with \(R_q>1\) above the positive crossing.

[P] At equality a finite \(L^q\) density would have to split into mutually disjoint colored gap images modulo null sets. Indeed the sum of their individual weighted \(q\)-integrals is \(R_q\int W^q\), so strict convexity forbids overlap. But increasing a gap by the order of \(p\bmod m^j\) multiplies its image by a unit tending to 1. A positive Haar measure set intersects these translates in positive measure eventually, by approximation with cylinder unions. This excludes equality. Above it conditional averaging contradicts exponential growth. Below it interpolate the superpolynomial \(L^1\) differences with the polynomial critical norm to obtain summable consecutive differences. For \(0\le q<1\) the dimensions are one, since the \(L^1\) density has positive mass on a positive Haar set and the cell averages converge in \(L^1\) (for \(q=0\) count occupied cells). Shannon dimension follows by monotonicity. In particular \(D_2=1\) at \(34\) with no square-integrable density and \(D_2=\log 4/\log 5\) at \(35\). The dividing-prime uniform code has all dimensions one. Using intermediate binary levels in base 4 changes logarithmic moments by at most a constant, by grouping pairs of cells.

### 4.2. Bias and the pointwise singularity test

[R: method of (D15) [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md), Theorems 15.6 and 15.10] The following proof records how coloring, signs and prime powers enter. **[P]** Replace \(a\) by \(u\in(0,1)\) with uniform colors, write \(w(e,i)=u(1-u)^{e-1}/(p-1)\). For \(m\) a prime power the same formula for \(D_q,\ q>1\), holds with numerator
\[
 b_q=-\log\sum w^q=(q-1)\log(p-1)+\log(1-(1-u)^q)-q\log u .
\]
In particular this gives the full \(q>1\) spectrum at every bias for both \(34\) and \(35\).

[P] Here are details of the entropy argument. Write \(P_n=-\log\sum\mu_n^q\). Every conditional upper digit block given lower digits has reference law a mixture of unit-affine images of a fresh block, by conditioning on gap words. This remains true after an affine unit change. Convexity gives superadditivity, hence \(P_n/n\to P\le\min((q-1)\log m,b_q)\) by counting and diagonal terms. For reference law \(M\), alternative law \(L\), output \(Z\), the score
\(qD(L\Vert M)+(q-1)H_L(Z)\)
is at least \(-\log\sum M_Z^q\). Its excess is \(q\) times mean conditional divergence on fibers plus divergence of \(L_Z\) from normalized \(M_Z^q\). Tilt by output mass to power \(q-1\) to attain equality.

[P] Suppose both bounds strict. Split \(n+l\) symbols at \(n\), \(l=Cn\). Let \(W\) denote prefix, \(S\) its total, \(R=A_n\bmod m^n,\ U=(A_n-R)/m^n\bmod m^l,\ V=p^{-S}X'\bmod m^l,\ Z=U+V\). The reference suffix \(X'\) is independent. Under the equality tilt for \((R,Z)\) the chain rule gives
\[
 P_{n+l}=\underbrace{qD(W\Vert w^n)+(q-1)H(R)}_{A}
 +\underbrace{q E D(V|W\Vert v_S)+(q-1)H(V|W)}_{B}
 +(q-1)I(Z;W|R),
\]
where \(v_S\) is the reference scaled suffix law. Each brace is at least \(P_n,P_l\) respectively. Their excesses and the information term are \(o(n)\). Coarsening the conditioning in \(B\) to \(E_0=(R,S)\) reduces it by \(I(V;W|E_0)\), so that too is \(o(n)\).

[P] The score with identity output gives \((q-1)H(W|R)\ge nb_q-A\gg n\). Prefix likelihood relative to \(w^n\) is at most \(\exp(P_{n+l}-P_l)\). Indeed after removing \(\mu_n(R)^{q-1}\le1\), Hölder bounds the sum of \(v_S(v)\Pr_{\rm ref}(Z=U+v|R)^{q-1}\) by \(e^{-P_l}\) by the mixture property. For every fixed \(C\) the exponent is eventually at most \(((q-1)\log m+1)n\). The geometric tail then gives \(E[S1_{S>K_0 n}]=o(1)\) with \(K_0\) independent of \(C\), and \(H(S)=O(\log n)\) by comparison to a geometric distribution of the same mean. Choose \(C\) large enough that \(m^{n+l}>2n\max|r_i|p^{K_0 n}m^n\). Thus \(R,U,S\) decode the prefix in the typical range by the signed numerator bound and §4.1. The other words cost \(O(S)\) bits given \(S\). Consequently \(H(U|E_0,V)\gg n\).

[P] Cut the \(l\) upper digits into windows of a fixed large length \(J\). By the chain rule a positive fraction of positions have mean digit entropy bounded below given \(E_0\), lower \(U\) digits and all \(V\). Choose an offset modulo \(J\) placing \(\gg l/J\) such positions first in full windows. Dropping to \(\mathcal D=(E_0,U_<,V_<)\), the first digit entropy stays above a fixed positive threshold on a fixed positive fraction of environments there, independently of \(J\). Expand \(B\) by windows conditional on \(W,V_<\). Coarsening to \(\mathcal D\) retains the reference conditional law and lowers each cost by \(I(V_i;W|\mathcal D)\), summing to at most \(I(V;W|E_0)=o(n)\). Here subscripts denote windows. Each resulting conditional cost is at least \(P_J\) by the mixture property. Their total mean excess is at most \(l(P-P_J/J)+o(n)+O(J)\). For \(\Delta=\log m-P/(q-1)>0\), a \(V_i\) entropy above \(J(\log m-\Delta/2)\) costs excess at least \((q-1)J\Delta/2\). Choose \(J\) so large that these consume less than half the useful environments and \(J\Delta/2>\log m\).

[P] For independent window inputs, equality of sum entropy and second-input entropy requires invariance of the latter under every difference of first-input support points. A varying low base-\(m\) digit gives a difference generating a subgroup of order at least \(m^{J-1}\) because \(m\) is a prime power. This contradicts the second-input entropy deficit. By compactness the gain \(H(U_i+V_i)-H(V_i|U_i)\) is bounded away from zero under the two entropy restrictions and sufficiently small mutual information. The latter fails on only \(o(n)\) total window probability for fixed \(J\), by the information budget just proved. The carry is known given \(\mathcal D\). Summing the gains gives a lower bound on \(H(Z|R)-H(V|W)\) by conditioning on both lower prefixes, with all discarded gains nonnegative. This contradicts \(I(Z;W|R)=o(n)\). The proof does not assume independent tilted pieces.

[P] For \(m\) a prime power (`M7`), the exact local dimension is \(\min(1,(H(u)/u+\log(p-1))/\log m)\). Indeed the word mass and strong law bound local dimension from above, as does the ambient dimension by cell counting. For the reverse apply Markov to \(\mu_n(X)^{q-1}\) using its computed expectation, then Borel–Cantelli and \(q\downarrow1\). At \(u=c\) the density ratios are unbounded almost surely. They dominate the exponential of the centered nonconstant sum of \(\log(m w(G,i))\), whose supremum is infinite by the central limit theorem and the zero-one law. Haar mass of the set with supremum ratio above \(B\) is at most \(1/B\), by disjoint first-crossing cells. Hence this full-dimension endpoint is singular.

[R: attribution, (D15) [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md), Theorem 15.7, the binary-multiplier Div-Sing statement; the lift below replaces its Dossier #6 and #9 inputs, so no dependency is added (Stage 2, `E5`).] **[P] Theorem 4.2 (Div-Sing).** For either minimal rule, including composite \(m\), if \(|x_t|\to\infty\), every empirical cluster measure \(\nu\) of the states in \(\mathbb Z_m\) has singular mass strictly greater than \(\delta=(\alpha-c)/(1-c)\).

[P] The log increment is \(e_t\log m-\log p+o(1)\), so lower limiting active frequency is at least \(\alpha\). Lift along a subsequence to a stationary two-sided residue and state process by compactness, padding the missing past arbitrarily. The affine relations persist at every fixed date. The past has limiting active frequency \(A\) with \(EA\ge\alpha\) by the ergodic theorem. A past with \(A>0\) determines the current state modulo \(m^K\) from any past block with \(K\) active symbols. On \(A>c\) the usual type count at length \(n\) has exponential rate at most \(H(A)+A\log(p-1)<A\log m\). Thus the corresponding states belong to a **common** Haar-null set, by summing cylinder volumes over lengths on countably many closed frequency intervals with strict uniform gap. This avoids taking an uncountable union of component null sets.

[P] At \(A=c\) use disjoint blocks of any fixed length \(j\), whose frequencies exist almost surely by the ergodic theorem for the \(j\)-th power. Average single-letter active frequency is \(c\). Unless their distribution is the iid color-uniform one with bias \(c\), its entropy is strictly below \(jc\log m\) by relative entropy against that product. The multinomial count over block types, polynomially many for fixed \(j\), again gives a common null set by rational gap margins. On the remaining event all these block frequencies are the product frequencies. To justify the law on that event, instead take the shift-invariant event where this holds at **every** shifted origin. Failures at any fixed shift give the same null conclusion for the original state, since all finite affine words send Haar-null sets to null sets and their preimages are null by the constant nonzero Jacobian on their image. If the invariant event has positive mass, stationarity conditioned on it and averaging disjoint blocks give exactly the product finite-dimensional laws there. The preceding centered-walk argument applies also for composite base. Thus singular mass is at least \(\Pr(A\ge c)\), and this is strictly greater than \(\delta\). If \(\Pr(A<c)>0\), then \(E[A;A<c]<c\Pr(A<c)\), so \(\alpha\le EA<c+(1-c)\Pr(A\ge c)\). If \(\Pr(A<c)=0\), then \(\Pr(A\ge c)=1>\delta\) (`M6`). This is a necessary condition only.

## 5. Exact root growth, and an integer lower bound

**[P] Theorem 5.1, using the finite cover [C] below; lower halves [R: (D19) method, external-review recommendation, `E1`].** For \(34,35,57,78,79\) with either minimal table put
\[
 \mathcal B=\{p^{-e}r_i\bmod m:e\ge1,\ i\ne0\},\qquad
 \Lambda=1+(p-1)/m .
\]
For every positive integer \(y\) with \(y\bmod m\in\mathcal B\),
\[
 \lim_{n\to\infty}|T^{-n}(y)|^{1/n}=\Lambda.
\]
Off this set the count is one. In particular the answers at 1 are \(3/2,7/5,11/7,7/4,5/3\), respectively. For each such live target,
\[
 \liminf_{X\to\infty}\frac{\max\{\tau_y(x):1\le x\le X,\ \tau_y(x)<\infty\}}{\log X}
 \ \ge\ 1/g ,
 \qquad \tau_y(x)=\inf\{n\ge0:T^n x=y\}.
\]
[H] A corresponding worst-case upper bound is missing. For \(56\) we retain the walk result, the Haar-averaged inverse count and the Haar-bias spectrum. We make no exact pointwise inverse growth claim for it.

[P] Each inverse step is either \(py\) or \((py-r_i)/m\) when integral. The latter is positive for positive \(y\) and automatically has residue \(i\bmod p\). At most one such color is possible since the distinct offsets have diameter less than \(m\). A first active inverse after \(e-1\) plain steps requires \(y\equiv p^{-e}r_i\bmod m\), proving the dead case. For \(34\) positive this is exactly the trap \(4\mid y\). Count admissible inverse words on the completion as well, calling the count \(N_n(y)\). On integer targets distinct words give distinct predecessors by determinism.

[P] Start with multiplier-side Haar, give digit zero weight \(1/\Lambda\) and each active symbol \(1/(m\Lambda)\). A word of weight \(k\) has image a coset of index \(m^k\), hence the image density summed over words is \(\Lambda^{-n}N_n\) and \(\int N_n=\Lambda^n\), including for base 6. At fixed \(k\) discard the total-time constraint on the first \(k\) colored gaps in outside-in order. The contribution is bounded by \(W_k\) for bias \(u=(p-1)/(m+p-1)\), with \(W_0=1\). By §4.2 this law has \(D_q=1\) for all \(q>1\), since the maximal gap-color weight \(1/(m+p-1)<1/m\). Thus \(\|W_k\|_\infty\le m^{k/q}\|W_k\|_q\) gives subexponential growth by letting \(q\to\infty\). Summation proves the pointwise upper bound in Theorem 5.1.

### 5.1. A uniform inverse-word estimate

[R: proof method of (D19) [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md), Lemma 19.1, Theorem 19.2 and §3.3 (Stage-1 record [`wave110a-c105-extremal-trees-and-c106-quadratic.md`](../autopsies/wave110a-c105-extremal-trees-and-c106-quadratic.md))] We supply the stationary entropy argument, since the colored covering statement and composite prime powers require care. **External-review recommendation (erratum `E1`).** Dossier #19 recommends external expert review of Lemma 19.1, an asymptotic entropy-rigidity statement that no finite computation can test. The information lemma below is the same engine with colors, labels and prime-power bases. The recommendation therefore applies to it and to every conclusion drawn from (5.1): the pointwise lower growth bound and the record lower bound of Theorem 5.1. The upper bound of Theorem 5.1 does not use it.

[P] Fix \(M\ge4,\ Q_0=m^M\). A letter consists of \(M\) colored gaps, total \(T\), and a terminal digit \(b'\in\mathcal B\). Its initial digit \(b=p^{-G_1}r_{i_1}\bmod m\) must agree with the preceding terminal digit. Set \(D=(A_M+m^M p^{-T}b'-b)/m\) in \(\mathbb Z_m\). Writing the target \(b+mx\) and inverse endpoint \(b'+mx'\), the exact relation is \(x=D+Q_0p^{-T}x'\). Thus concatenating letters gives \(D_*=D_1+Q_0p^{-T_1}D_2+\cdots\). At fixed endpoints and total, \(D_*\) determines the word by §4.1, since intermediate digits are fixed by the next gaps. For any fixed finite alphabet, \(O(n)\) additional digits suffice for \(n\) letters. Indeed clearing denominators by a power of \(p\) and the single division by \(m\) leaves integers bounded by \(\exp(O(n))\).

[P] Suppose letters are drawn from such an alphabet depending on \(b\). A type of fixed total is first sampled with probabilities independent of \(b\). At each \(b\) and each type the conditional entropy of the letter exceeds \(\log Q_0\). One type of positive probability has at least two choices of positive mass at every \(b\) for every \(D\bmod Q_0\). Write \(R\) for this reference rule. We prove
\[
 \min_{b,x} f_{b,k}(x)=\exp(-o(k)),\qquad
 f_{b,k}(x)=Q_0^k\Pr_{R,b}(D_*\equiv x\bmod Q_0^k).                     \tag{5.1}
\]

[P] **Information lemma.** Consider a stationary process with hidden state \((b,A)\), \(A\in\mathbb Z_m\), and visible state \(\sigma\) equal to its conditional law given the visible history (all past filter states and labels, including the current filter state). Draw a letter \(W\) and finite label \(L\) using only \(\sigma,b,A\bmod Q_0\). Update \(\sigma\) by Bayes from \(\sigma,L\). In production the label includes \(T,Y=(A+D)\bmod Q_0\), and \(A'=p^T(A+D-Y)/Q_0\). In consumption the label is empty, \(D\equiv A\bmod Q_0\) and \(A'=p^T(A-D)/Q_0\). Always update \(b\) to \(b'\). Assume for every positive-probability event determined by \(\sigma_0,b_0,A_0\bmod Q_0^n\), under conditioning on the event,
\[
 H(W_{[0,n)}\mid \sigma_0,b_0,A_0\bmod Q_0^n,L_{[0,n)})\ge\eta n         \tag{5.2}
\]
with fixed \(\eta>0\). Then \(\sigma\) is Haar in \(A\) conditional on \(b\).

[P] To prove this, write \(H_j=H(b_0,A_0\bmod Q_0^j\mid\sigma_0)\). At date \(i\) condition on \(\sigma_{i-r},b_{i-r}\) and the last \(r\) letters and labels, calling the resulting law of \(A_i\) \(\lambda_i^{(r)}\). The observed choices determine the initial \(r\) digits, and their likelihood is constant inside that cell. Thus this is a unit-affine image of the remaining tail and
\(E H(\lambda_i^{(r)}\bmod Q_0^j)=H_{r+j}-H_r\).
The conditioning fields increase, so increments decrease to \(f=E H(\lambda_i\bmod Q_0)\) for the infinite-past limit \(\lambda_i\). For this full past,
\[
 -\log\lambda_0([A_0]_j)=\sum_{0\le i<j}-\log\lambda_i([A_i]_1),
\]
where \([\,]_j\) is the length-\(j\) cell. This follows by conditioning on the revealed first digit and transporting the remaining tail at each step. By the stationary ergodic theorem the normalized sum converges in \(L^1\) to an invariant variable \(F\) of mean \(f\), measurable in the past by the corresponding backward average (earlier first digits are known). Hence the normalized full-past entropies converge in \(L^1\) to \(F\) by conditioning. Also \(-n^{-1}\log\sigma_0(b_0,[A_0]_n)\to F\) in \(L^1\). Indeed the full-past versus visible log likelihood ratio has mean \(H_n-nf=o(n)\) and negative part of expectation at most one by the reverse likelihood bound.

[P] If \(F<\log Q_0\) on positive mass, choose a continuity point \(a_0<\log Q_0\) with \(\Pr(F<a_0)>0\). Use (5.2) on the event that the last visible information per digit is below \(a_0\), whose indicator converges to that of \(F<a_0\). Condition on
\(E_0=(\sigma_0,b_0,A_0\bmod Q_0^n,L_{[0,n)},b_n,\sum T_i)\).
Write \(A_n\bmod Q_0^l=U+V,\ l=Cn\), where \(V\) is the upper tail of \(A_0\) multiplied by \(p^{\sum T_i}\). The translation \(U\) is determined by the word and \(E_0\), and conversely for sufficiently large fixed \(C\) by the decoding bound. Indeed the observed \(Y\)'s have known weights from the individual visible totals in production, and there is no such term in consumption. Given \(E_0\), \(V\) is independent of the word by the constant-likelihood property. Thus on the event \(H(U|E_0)\ge\eta n-O(\log n)\) in conditional mean, while unconditionally
\[
 0\le H(U+V|E_0)-H(V|E_0)\le H_l-H_{n+l}+H_n=o(n).
\]
Here \(E_0\) determines \(\sigma_n,b_n\), and the tail entropy is \(H_{n+l}-H_n\).

[P] Apply the same window argument as in §4.2, now with independent inputs given \(E_0\). On the event, a positive fraction of length-\(J\) windows and environments have varying first \(U\) digit with entropy bounded below. At offset \(i\) the conditional entropy of the \(V\) window given lower digits and \(E_0\) is that of \(\lambda_{n+i}^{(n+i)}\bmod Q_0^J\) on the trajectory, by the unit-affine tail identity. Indeed one may also reveal the consumed letters, which fix the translation but leave the remaining tail law unchanged once the low digits are specified. Revealing the next \(i\) letters and labels along the actual trajectory specifies exactly the next \(i\) digits, with constant likelihood inside their cell.  Divided by \(J\) this is close to \(F\) in \(L^1\), uniformly in \(i\), by first choosing \(J\) large, then \(n\) large using stationarity, invariance of \(F\), and convergence for fixed \(J\). Consequently all but an arbitrarily small proportion on the event have entropy below \(J(\log Q_0-\Delta)\) for fixed \(\Delta>0\). The same prime-power subgroup argument now gives linear gain, impossible. Thus \(F=\log Q_0\) a.s., every increment is maximal and the lemma follows.

[P] **Production.** Start with \(A=0\) and known \(b\). Given the visible law let \(v\) be the normal prediction for \(Y\), \(u_0\) uniform, \(d=\|Q_0v-1\|_\infty,\ \beta=d/(d+\epsilon)\). Normally use the reference. With probability \(\beta\) correct by choosing \(Y\) independently of the hidden state with law \(u_0+(1-\beta)(u_0-v)/\beta\), then use a fair choice of two covering letters for the required digit. Skip correction if \(d=0\). This law is within \(\epsilon/Q_0\) of uniform per digit. Choose \(\epsilon\) so small that its entropy plus \(\log 2\) exceeds \(\log Q_0\). Reveal flag, type and \(Y\). Their mixture makes \(Y\) uniform given the previous visible history.

[P] The law-valued update is Feller on a compact space. Unnormalized successor measures vary continuously by clopen digit tests, and zero-mass branches have vanishing effect, including at \(d=0\). Any limit of expected occupation laws is stationary by telescoping. Such a stationary visible law admits a two-sided realization with the conditional law asserted above by starting the hidden variable from \(\sigma\) and using Bayes at each date. In (5.2) the initial cell and earlier choices fix the current low digit. By the chain rule, given the flag and type, the joint choices have entropy exceeding \(\log Q_0\) by a fixed margin, while \(Y\) costs at most \(\log Q_0\) in the label alone. Flag and type entropies cancel since their probabilities depend only on visible history, also under conditioning on the initial cell. Thus the information lemma forces conditional Haar. There \(d=0\), so the mean correction frequency tends to zero. Relative entropy of the controlled word law against the reference is \(o(k)\), by convexity and cost at most \(\beta\log(1/r_{\min})\) per step for the smallest positive reference probability \(r_{\min}\).

[P] Starting with zero carry the concatenated output modulo \(Q_0^k\) is the sum of the \(Y\)'s with weights \(Q_0^i p^{-\sum_{j<i}T_j}\). It is uniform by successive conditional uniformity. Data processing gives
\(d_k=\max_b Q_0^{-k}\sum_x-\log f_{b,k}(x)=o(k)\).

[P] **Consumption.** Fix \(k\) and use superletters of length \(k\), conditional on the prescribed cell \(A\bmod Q_0^k\), then update by consumption. Each cell has two realizations by recursive covering, so the minimum conditional entropy is positive for this fixed \(k\). The initial cell and previous choices determine the current probabilities. This proves (5.2) for base \(Q_0^k\) for every invariant law of this Feller chain, with empty label and constant visible law. The lemma gives Haar conditional on \(b\). The one-step relative entropy cost \(k\log Q_0-\log f_{b,k}(A)\) is locally constant and every invariant expectation is at most \(k\log Q_0+d_k\). The same bound holds for the limsup of expected averages uniformly in starting states, by compactness and the occupation-law argument. All \(j\) superletters together hit the prescribed initial cell, so minus log reference probability of that cell is bounded above by their relative entropy, the sum of expected costs. Thus the limsup of worst negative log density per letter is at most \(d_k/k\). Extending to lengths \(jk+r,\ 0\le r<k\), costs at most \(r\log(1/\xi_{\min})\), a constant for fixed \(k\), where \(\xi_{\min}\) is the smallest positive per-letter probability of a covering letter (Stage 2, `E4`: the Stage-1 bound \(k\log Q_0\) is false because each extra letter must hit a prescribed digit through the covering type, as in Dossier #19 §3.2; after division by \(jk\) the conclusion is unchanged). Letting \(k\to\infty\) proves (5.1).

### 5.2. Colored covering lemma

[C] With \(m=\ell^j\), take \(D_1\) such that \(p^{D_1}=1\bmod m\), \(h=v_\ell(p^{D_1}-1)\), as tabulated. The right columns give live digits for positive and signed tables.

|pair| \(\ell,D_1,h\) | P | S |
|---|---|---|---|
|34|2,2,3|123|13|
|35|5,4,1|1234|1234|
|57|7,6,1|123456|123456|
|78|2,2,4|1234567|123567|
|79|3,3,2|12345678|12345678|

[C] The final loop of probes.py verifies precisely this finite assertion. For every \(y\bmod m^3\) with live low digit, some three colors and gaps \(1\le G_i\le D_1\) give \(A_3\equiv y\bmod\ell^{h+v_\ell(y)}\). The modulus divides \(m^3\) in every row. The test enumerates the choices, stores their covered congruence classes and checks all live residues.

[P] For \(M\ge4\) set the terminal digit to 1, fix a common very large total \(T_F\), and prescribe intermediate gaps from 4 through \(M-1\) to be one, with arbitrary remaining colors. Change \(G_1\) by a multiple of \(D_1\), taking up the slack with \(G_M\). The part of \(A_M\) through \(M-1\) is multiplied by \(p^{-D_1 t}\), the last term and endpoint correction remain fixed, and both latter terms vanish modulo \(m^3\). By binomial lifting the powers of \(p^{D_1}\) fill \(1+\ell^h\mathbb Z_\ell\) at every finite level, since \(h\ge2\) for \(\ell=2\). Thus every target \(b+m x\bmod m^{M+1}\) with \(b\) live is hit, solving for \(D\bmod Q_0\). Two periods suffice for two distinct choices, and \(T_F\) can be chosen in advance larger than \(3D_1+M+2D_1 m^{M+1}\). This is a covering type of entropy at least \(\log(2Q_0)\) by assigning equal weights to two choices per digit.

[P] For \(0<r<c\) use a normal letter of total \(T_N=\lceil M/r\rceil\). Fix a compatible bounded first gap and color at each \(b\), then use all positive compositions of the remainder and all remaining colors, with final digit 1. The minimum count \(L\) satisfies
\[
 \log L=M(H(r)/r+\log(p-1))+o(M)>M\log m
\]
by the binomial formula. Use the uniform normal rule and the covering type with probability \(\xi\). After fixing \(M,T_F\), for any small \(\epsilon>0\) choose \(\xi\) with \(2\xi^\epsilon<Q_0^{-2}\). By (5.1) every prescribed cell receives at least \(Q_0^{-n}e^{-o(n)}\) mass in \(n\) letters with at most \(\epsilon n\) covers, by subtracting the binomial upper bound. Each such word costs at most \(L^{-(1-\epsilon)n}\) in probability. Choose the most numerous of at most \(n+1\) totals per target, and pad with inverse plain steps to common length \(nT_N+\lceil\epsilon n\rceil T_F\). Endpoint digits stay live. At fixed target and gaps and colors all intermediate labels are forced. Thus there are blocks with active frequency arbitrarily near \(r\) and log count per step at least \(h(r)-o(1)\), uniformly on live targets. First take large \(M\), then small \(\epsilon T_F\), then large \(n\). Repetition and padding give the lower growth bound by maximizing \(h(r)\), whose maximum is \(\log\Lambda\) at \(r=(p-1)/(m+p-1)\).

[P] To get first hits of \(y\), start the construction at a fixed \(p^j y\) larger than any member of the cycle through \(y\) if periodic, and take \(j\ge1\). Its forward path to \(y\) is forced. No further inverse path can pass through \(y\) or repeat, since that would place \(p^j y\) on a cycle returning through \(y\). For a length \(k\) extension with \(b\) active steps the log height is
\[
 k\log p-b\log m+O_{p,m,y,j}(\log(k+2)).
\]
Indeed the offset correction sums \(O(1/x)\) over distinct positive sources. Repeat the common blocks with frequencies approaching \(c\) from below. Each fixed frequency gives a path at every multiple of the block length and hence a liminf record constant at least the reciprocal of its log height rate, by using the last multiple below \((1-\epsilon)\log X\) divided by that rate. Taking limits proves Theorem 5.1. \(\square\)

[C] At depth 28 the positive and signed counts at 1 are \(32567,266410\) for \(34\) and \(8645,18159\) for \(35\). The low-digit trap affects the counts substantially despite equal growth within each pair. The direct tree check retains recurrent paths, exactly as in the theorem.

## 6. Integer comparison

[C] The full catalog is in Appendix A. For positive offsets \(34\) has cycles \(1,2,3\) and \(7,10,14,19,26,35,47,63,21\), with basin counts 33210 and 966790 through one million. In \(56,78\) only the cycle \(1,\ldots,p\) was reached from positive starts. For \(35\) positive the two minima are 4 and 8 with counts 615220 and 384780. Its peak at 85925 exceeds \(85925^{11}\), and 38543 starts beat their cube, 11873 their fourth power and 494 their sixth power. For the three positive exponent-one twins only start 1 beats its cube. The positive \(79\) sample includes period 306 with \(K=271\). The longest preperiod in the entire scan is 12310 at negative input \(-450644\) for positive \(35\) offsets.

[P] For positive offsets and \(m=p+1\), every \(1\le i<p\) goes to \(i+1\), and \(p\) goes to 1. For signed offsets in this family every \(1\le i\le(p-1)/2\) is fixed. The \(34\) example disproves uniqueness based solely on exponent one, the isometry and the two logarithm bases. [H] Whether the ordinary binary cycle is unique, or the sole observed positive basins for \(56,78\) exhaust all starts, remains undecided by this comparison.

# II. Continent 136 · Two real laws and the adelic joining

## 7. Real orientation, support and tails

[P] From now on \(p\in(0,1)\) is a **bit probability**. Set \(p_0=\log 2/\log 3\). In chronological order positions start at zero, whereas backward distances start at one. Let \(i_j\) be the positions of successive ones in the future beginning now, and \(S_j\) the distances of successive ones in the past ending immediately before now. Under two-sided Bernoulli measure put
\[
 X_2=-\sum_{j\ge1}2^{i_j}3^{-j},\qquad
 X_3=\sum_{j\ge1}3^{j-1}2^{-S_j}
\]
in the indicated completions. Finite lists mean finite sums. In the real place take the second series \(Y\) for \(p<p_0\) and the first \(Z\) for \(p>p_0\). Convergence follows from the strong law, with exponential decay per raw bit of rate \(a=|\log 2-p\log 3|\). Removing the adjacent bit \(B\) gives
\[
 Y=(B+3^B Y')/2,\qquad Z=(2Z'-B)/3^B .
\]
The prime denotes a fresh independent copy. In the forward formula the shift removes the current bit, so the same equation applies to \(X_2\). The backward formula applies to \(X_3\) with its adjacent past bit. The dual has \(Z\le-1\) since \(i_j\ge j-1\). Its correct nonnegative coordinate \(U=-1-Z\) has recursion
\[
 U=\begin{cases}2U'+1&B=0,\\ 2U'/3&B=1.\end{cases}
\]
In particular mere sign reversal of \(Y\) does not produce \(Z\). Advancing the natural extension by a digit applies the same forward affine map at each place, by shifting these series. On the expanding real side use the inverse recursion to see this.

[P] Write either nonnegative law as \(X=A X'+B_0\), with a pure contraction \(A=\rho,\ B_0=0\) of probability \(w\), and an expansion \(A=L>1,\ B_0=L-1\) otherwise. The triples \((\rho,w,L)\) are \((1/2,1-p,3/2)\) and \((2/3,p,2)\). In its own chamber (\(Y\) for \(p<p_0\), \(U\) for \(p>p_0\)) the average log slope is negative. Coupling any two initial finite random variables by the same maps and iterating the distributional equation makes the difference tend to zero in probability. Hence the stationary probability is unique. Its Lebesgue decomposition is pure since both parts are preserved in type by the affine maps and would otherwise give two different stationary probabilities upon normalization.

[P] The support contains zero by repeated contractions. It contains all \(\rho^l(L^k-1)\) because each positive-probability map preserves support. These points are dense in the positive half-line by irrationality of \(\log L/\log(1/\rho)\), from unique factorization, and density of irrational rotations with \(k,l\to\infty\). Thus the supports are \([0,\infty)\) and for the original dual \((-\infty,-1]\). There is no mass at zero in the shifted coordinate since the first expansion occurs almost surely. An atom of maximal mass would force atoms of equal mass at all its successive contraction preimages \(x\rho^{-j}\), impossible for a probability measure.

[P] For \(0<t\le L-1\), \(F(t)=\Pr(X<t)=w F(t/\rho)\). Iterating to \([L-1,(L-1)/\rho]\) gives a positive bounded multiplicatively periodic prefactor near zero, hence \(F(t)\asymp t^\gamma\) with
\[
 \gamma_Y=-\log(1-p)/\log 2,\qquad \gamma_U=-\log p/\log(3/2).
\]
This is the upper endpoint law for \(Z\) in \((-1-t,-1]\). It need not be replaced by an assumed constant prefactor.

**[P] Theorem 7.1.** The large tail is \(\Pr(X>x)\sim C_X x^{-\kappa}\), also \(\Pr(Z<-x)\sim C_U x^{-\kappa_U}\), where
\[
 (1-p)2^{-\kappa_Y}+p(3/2)^{\kappa_Y}=1,\qquad
 (1-p)2^{\kappa_U}+p(2/3)^{\kappa_U}=1,
\quad
 C_X=\frac{E[(AX'+B_0)^\kappa-(AX')^\kappa]}{\kappa E[A^\kappa\log A]}.
\]
The equations select the strictly positive roots by §1 convexity. For \(0<s<\kappa\), the series representation and subadditivity for \(s\le1\), or Minkowski for \(s>1\), give finite \(s\)-moments by \(EA^s<1\). The numerator is finite by the same bounds at \(\kappa-1\) and the mean value theorem for \(\kappa>1\), or subadditivity otherwise, and strictly positive.

[P] For completeness let \(f(x)=e^{\kappa x}\Pr(X>e^x)\) and \(d(x)\) be this expression minus the one for \(AX'\). Then \(d\ge0\) and its integral is the numerator divided by \(\kappa\) by Tonelli. We have \(f=d+\nu*f\) where \(\nu\) weights the two log slopes by \(A^\kappa\) times their probabilities. It has positive mean and generates a dense group. Iteration gives \(f=U_\nu*d\), since the remainder is \(e^{\kappa x}\Pr(A_1\cdots A_n X'>e^x)\to0\) in the original law. Averaging \(d\) over a fixed interval of length \(h>0\) gives a continuous function with summable unit suprema by integrability and bounded covering multiplicity. Section 1 gives convergence of the corresponding averages of \(f\) to \(C_X\). Monotonicity of the unweighted tail brackets \(f(x)\) between \(e^{-\kappa h}\) times the forward average and \(e^{\kappa h}\) times the backward average. Let \(h\downarrow0\). This also proves divergence of every moment of order at least \(\kappa\). \(\square\)

[P] For positive integers \(1\le k<\kappa\), set \(M_0=1\) and
\[
 M_k=\frac{(1-w)\sum_{j=0}^{k-1}\binom kj L^j(L-1)^{k-j}M_j}
                   {1-w\rho^k-(1-w)L^k}.
\]
This finite triangular formula follows by expansion and gives the moments without unknown integrals. Equivalently with the strictly lower coefficients \(a_{kj}\) multiplying \(M_j\), sum products of \(a\)'s along every strictly decreasing chain from \(k\) to zero. For \(Z\) take \((-1)^k\sum_j\binom kj M_j\). Thus \(EY=p/(1-2p)\) precisely for \(p<1/2\), \(EU=3(1-p)/(4p-3)\) precisely for \(p>3/4\), and the corresponding equality parameters have exponent one. For instance \(C_Y=1/\log(27/16)\) at fair bias, by substituting in the formula.

## 8. Dimension and the regularity boundaries

[C] The certified enclosures are
\[
\begin{split}
 0.1892896249152317&<p_1<0.1892896249152318,\\
 0.6309297535714574&<p_0<0.6309297535714575,\\
 0.9088099364197331&<p_2<0.9088099364197332.
\end{split}
\]
[P] The zeros of \(H(p)-a\) are \(p_1,p_2\), one on each side by strict concavity on each side and the endpoint signs. The positive chamber equation in bits is \(H_2(p)+p\log_2 3=1\), the other is \(H_2(p)=p\log_2 3-1\).

[P] An elementary upper bound on real Hausdorff dimension is \(\min(1,H(p)/a)\). At level \(n\) all but eventually negligible exceptional sequences have prefix probability \(\exp(-nH(p)+o(n))\), slope \(\exp(-na+o(n))\) and remaining real tail bounded by \(e^{o(n)}\) by any small positive moment and Borel–Cantelli. Using fixed tolerances then decreasing them gives the bound by covering. Strict inequality to one forces singularity.

[R: (KK) S. Kittle and C. Kogler, *Dimension of contracting on average self-similar measures*, [arXiv:2501.17795](https://arxiv.org/abs/2501.17795), Theorem 1.2; exact dimensionality via KK §1, citing Feng (2023)] Their theorem gives dimension \(\min(1,h_{\rm RW}/a)\) for finitely supported irreducible similarities on the line with negative average log slope, no common fixed point and exponential lower separation of distinct elements up to length \(n\) along infinitely many scales \(n\), in their log-slope plus translation metric. **(Stage 2, `E2`.)** Theorem 1.2 gives the dimension value only. Exact dimensionality of contracting-on-average self-similar measures is not proved there: KK §1 records it as well established and cites D.-J. Feng (2023). §§11–12 use exact dimensionality, so they rest on that input as well.

[P] Those hypotheses hold. The dimension-one representation is irreducible and zero is fixed by only the contraction in shifted coordinates. Products have slope \(3^K/2^S\) or \(2^S/3^K\), so equality of slopes fixes \(K,S\). For chronological bits the translation on the first side is \(Q/2^S\), on the inverse side \(-Q/3^K\) in the original \(Z\) coordinate, with the appropriate reversal of order and
\[
 Q=\sum_{i:\,w_i=1}2^i 3^{\sum_{j>i}w_j}.
\]
At fixed weight this integer decodes the word by recovering the least position via \(v_2\), subtracting its known contribution and iterating. Hence entropy is exactly \(nH(p)\) at time \(n\). Equal slopes force equal \((K,S)\), and then distinct translations differ by at least \(2^{-n}\), respectively \(3^{-n}\), in these coordinates. Distinct slopes of words of length at most \(n\) have ratios that are positive rationals of height at most \(6^n\), so their logs are separated by at least \(\tfrac12 6^{-n}\) by the mean value theorem (`M3`). Thus on both sides
\[
 d_R=\min(1,H(p)/a) .                                                    \tag{8.1}
\]

[P] At either entropy equality the measure is singular with full dimension. The sum of \(\log(\Pr(\text{bit})/A)\) has zero drift and nonzero variance (the expansion exceeds its probability). It reaches arbitrarily high levels almost surely by the central limit theorem and the zero-one law. At the first crossing of the positive integer \(j\) the remaining independent tail has the stationary law. With probability at least \(\Pr(X\le M)\) for infinitely many such \(j\) this tail is at most a fixed \(M>0\), by the limsup inequality. On that event the interval of radius \(M\prod A_i\) centered at the realized point has mass at least \(\Pr(X\le M)\prod\Pr(\text{bit}_i)\) at those dates. The ratio to its length is unbounded at vanishing radii. Letting \(M\to\infty\) gives probability one. Differentiation of finite measures rules out an absolutely continuous part. In particular the dimension thresholds alone cannot be labeled AC thresholds.

[P] A second obstruction is valid throughout the diagram. A finite \(L^q\) density, \(q>1\), requires
\[
 w^q\rho^{1-q}+(1-w)^q L^{1-q}<1 .                                     \tag{8.2}
\]
The non-strict inequality follows by separating branch powers. At equality all level words would have disjoint density supports almost everywhere (iterate the same identity). In fact a positive-measure bounded set where the density is positive must overlap two of its same-slope images after pulling back. To see this for these maps, one needs two words with translations arbitrarily close relative to their common slope.

[P] Take the two orders of one contraction and one expansion, followed on the **inside** by \(n\) identical expansions. Their translation difference is fixed and their slope \(\rho L^{n+1}\) tends to infinity. Continuity in measure under translation of a finite positive-measure set gives the overlap, a contradiction. In particular \(L^2\) fails for \(Y\) up through \((3-\sqrt3)/4\), and for \(U\) from \((1+\sqrt5)/4\) upward. [C] The certified bounds for these cutoffs are \([.3169872981077806,.3169872981077807]\) and \([.8090169943749474,.8090169943749475]\). [P] These are necessary tests.

[P] For a density in \(H^s(\mathbb R),\ s\ge0\), necessarily \(s<\gamma-1/2\). Choose a smooth compactly supported function \(\psi\) nonnegative on the positive half-line and at least 1 on \([0,1]\), with the first \(N>s+2\) moments zero. Add corrections supported strictly on the negative axis, using \(N\) narrow translates of a unit bump around distinct points, whose moment matrix tends to an invertible Vandermonde matrix. The \(H^{-s}\) norm of \(\psi(\cdot/t)\) is \(O(t^{s+1/2})\) by changing variables in Fourier space and using the zero at frequency zero. The normalized tests tend weakly to zero there, first on bounded frequencies by the same zero and then by density. Pairing would give \(o(t^{s+1/2})\), while §7 gives \(\gg t^\gamma\). Similarly a pointwise Fourier bound \(O((1+|\xi|)^{-\sigma})\) requires \(\sigma\le\gamma\), by integration against the rescaled Fourier test with \(N>\sigma+2\). In particular \(H^{1/2}\) fails at fair bias.
## 9. Fourier smoothing by waiting for loss of divisibility

**[P] Theorem 9.1.** On both open drift intervals, for every \(A>0\) the real characteristic function satisfies
\[
 |\phi(\xi)|\ll_{p,A}(1+\log(2+|\xi|))^{-A}.
\]
Both laws are Rajchman even in the dimension-deficient regimes.

[P] In radian convention
\[
 \phi_Y(\xi)=(1-p)\phi_Y(\xi/2)+pe^{i\xi/2}\phi_Y(3\xi/2),\qquad
 \phi_U(\xi)=(1-p)e^{i\xi}\phi_U(2\xi)+p\phi_U(2\xi/3),
\]
where \(U=-Z-1\). Pair independent maps, outermost first. For \(Y\) take two bits. Their slope is \(3^H/4\), with \(H\sim{\rm Bin}(2,p)\), and when \(H=1\) the translations \(1/4,1/2\) are equiprobable. For \(U\) take two runs \(0^{a-1}1,0^{b-1}1\) with independent geometric lengths of parameter \(p\) on the positive integers. A run of length \(a\) has translation \(2^{a-1}-1\) and slope \(2^a/3\). Thus the pair slope is \(2^H/9,\ H=a+b\), and for \(H=3\) the translations are \(2/3,1\) with equal probabilities. These regroupings exhaust the sequence almost surely.

[P] Set \(F(t)=|\phi(2\pi t/d)|\), where \(d\) is the respective translation difference \(1/4\) or \(1/3\). Write \(L=b_0^H/\ell^2\), with \((b_0,\ell)=(3,2),(2,3)\). The distinguished values \(h_0\) are 1 and 3. Conditioning on \(H\) yields
\[
 F(t)\le E[w(t,H) F(tL)],\qquad
 w(t,h)=\begin{cases}|\cos\pi t|&h=h_0,\\1&h\ne h_0.\end{cases}                 \tag{9.1}
\]
Here \(E\log L<0,\ E H>0\), \(H\) has two consecutive possible values, and \(\min L<1\). For independent copies set \(t_j=t\prod_{i=1}^j L_i\), \(W_k=\prod_{j=0}^{k-1}w(t_j,H_{j+1})\). Take \(t>0\).

[P] **Block estimate.** For each sufficiently large \(t\) we choose a finite deterministic length \(k=k(t)\ge1\) such that for \(V(t)=(1+\log^+ t)^{-A}\)
\[
 E[W_k V(t_k)]\le V(t).                                                  \tag{9.2}
\]
If \(t\) is at distance at least \(\delta=1/100\) from the integers, take \(k=1\). A fixed loss in mean dominates \(V(t_1)/V(t)\le 1+O_A(1/\log t)\), since slopes are bounded below. Otherwise let \(N\) be the nearest integer and put \(s=1+\lfloor v_\ell(N)/2\rfloor\). For bounded \(s\) take \(k=s+1\). On the event of \(s\) minimum slopes, \(N\prod_{i\le s}L_i\) has reduced denominator \(\ell\) or \(\ell^2\), while the perturbation has magnitude at most \(\delta\). Thus the next distinguished choice costs a factor at most \(\cos(\pi(1/9-\delta))<1\). This gives (9.2) uniformly for any fixed finite range of \(s\).

[P] For large \(s\), first prove that for every \(\eta>0\) some fixed \(J\) gives
\[
 \limsup_{s\to\infty}\ \sup_{t\ {\rm as\ above\ at}\ s} E W_{s+J}\le\eta . \tag{9.3}
\]
Discard the first \(s\) weights. The argument after \(s\) steps differs from
\(u b_0^{H_1+\cdots+H_s}/\ell^e\), with \(u\) a unit and \(e=1\) or 2, by at most \(\delta\prod_{i\le s} L_i\), tending to zero in probability uniformly. The next fixed \(J\) weights can therefore use the rational argument with \(o(1)\) error in expectation, by truncating their slopes and using uniform continuity.

[P] Modulo \(\ell^{e+2J}\) the random numerator tends uniformly in the initial unit to uniform on its coset of the group generated by \(b_0\). Indeed the exponent modulo the fixed order tends to uniform by finite Fourier inversion, since two consecutive values have positive probability. The group has index at most two in the units. For 2 modulo \(3^r\) the order is \(2\cdot3^{r-1}\) by cubing from \(4=1+3\). For 3 modulo \(2^r,\ r\ge3\), it is \(2^{r-2}\) by squaring from \(9=1+8\). Hence the limiting average of the nonnegative product is at most twice the average with a uniform unit numerator.

[P] In that latter experiment condition on the previous exponents and on the numerator modulo \(\ell^{e+2(j-1)}\) before step \(j\) of the extra block, \(1\le j<J\), numbering from zero. All earlier weights are known. The next two digits give a uniformly spaced grid of \(\ell^2\) phases modulo one, because the multiplier numerator is a unit. Its mean absolute cosine is at most \(1/\sqrt2\) by the mean square. The new exponent is independent. Successive conditioning therefore bounds the mean by
\((1-\Pr(H=h_0)(1-1/\sqrt2))^{J-1}\). This proves (9.3).

[P] Write \(D_0=2\log\ell,\ \lambda=E H\log b_0\in(0,D_0)\). Since \(s\le\log t/D_0+O(1)\), except with probability \(O_J(t^{-c})\) one has \(\log t_{s+J}\ge (\lambda/(2D_0))\log t\). Indeed if \(s+J\) is small relative to \(\log t\) this is deterministic, otherwise use an exponential lower-deviation bound for the sum of \(H_i\) at mean minus \(\lambda/(4\log b_0)\), by applying Markov to a small negative exponential. Thus the ratio of \(V\)'s is bounded by \((2D_0/\lambda)^A\) off this event and by \((1+\log t)^A\) everywhere. Choose \(\eta<( \lambda/(2D_0))^A/2\), then \(J\), then a sufficiently large fixed cutoff for \(s\). This gives (9.2) with \(k=s+J\) above that cutoff.

[P] Iterate (9.1) and (9.2) at these successive block ends until the argument falls below the fixed threshold. The stop is almost surely finite by the strong law on the original steps. For (9.1) the remaining term on nonstopping after \(r\) blocks is at most the probability of that event. In (9.2) retain only the stopped contribution and pass by monotone convergence. Since \(F\le1\le C V\) below threshold, \(F(t)\le C V(t)\), as required. \(\square\)

**[P] Theorem 9.2.** The fair \(Y_{1/2}\) has a density in every \(L^q,\ 1\le q<\infty\), with
\[
 \int_{\mathbb R} (1+\log(2+|\xi|))^A|\phi_Y(\xi)|^2\,d\xi<\infty
 \quad(A>0).                                                             \tag{9.4}
\]

[P] At \(\xi=2\pi 2^n v,\ 1\le v\le2\), expand the first \(n\) bits:
\[
 \phi_Y(\xi)=\sum_{k=0}^n P_k(v)\phi_Y(2\pi 3^k v),\qquad
 P_k=2^{-n}\sum_{|w|_1=k}e^{2\pi i Q(w)v}.
\]
[P] The outermost-first string is reversed in the chronological numerator, permuting the weight class. At fixed \(k\) the integer frequencies are distinct by binary decoding. Thus \(\int_1^2 |P_k|^2=4^{-n}\binom nk\). Cauchy and change of variables bound the band energy by \(2\pi(n+1)\) times the binomial \((n,1/2)\) average of \(\sup_v|\phi_Y(2\pi 3^k v)|^2\). Below \(k=n/4\) the binomial mass is exponentially small. Above it Theorem 9.1 gives every inverse power of \(n\). This proves (9.4) and the density assertion for \(q=2\) by Plancherel.

[P] For each interval of length \(2^{-n}\), condition on the remaining tail. Per weight there are at most two admissible integer numerators. Its mass is thus at most \(2(n+1)2^{-n}\). Convolution with the density of a centered uniform interval of that length has supremum \(O(n+1)\). The \(L^2\) error is \(O_A((1+n)^{-A})\) for every \(A\), by (9.4) above frequency \(2^{n/2}\) and the multiplier error \(O(2^{-n/2})\) below. Interpolating consecutive differences between 2 and infinity makes them summable for each finite \(q>2\). This proves the assertion, using probability mass for the remaining range. \(\square\)

### 9.3. A quantitative limit on this argument

[P] For other biases exactly the same orthogonality gives the band bound \(O_A((2(p^2+(1-p)^2))^n n^{-A})\), using binomial parameter \(p^2/(p^2+(1-p)^2)\). For the dual, stop after \(k\) ones and group by length \(s\ge k\), so the distinct integer frequencies on the band \(2\pi 3^k[1,3]\) have weights \(p^k(1-p)^{s-k}\), with \(\binom{s-1}{k-1}\) terms. The remaining phase sees frequency \(2\pi 2^s v\) in absolute value. Cauchy with weights \(s^{-2}\) and integration over two periods gives energy
\[
 O_A\left(n^{-A}(3p/(2-p))^n\right)\quad(n=k),
\]
since the sum of the squared weights with multiplicity is \((p/(2-p))^k\) by the negative binomial series. These give \(H^{-s}\) membership for the respective measures at and above \(s=\log(2(p^2+(1-p)^2))/(2\log 2)\) or \(s=\log(3p/(2-p))/(2\log 3)\). The first exponential factor is exactly neutral only at fair bias, and the second is strictly above one on the dual interval. The estimates leave a genuine loss in this use of orthogonality.

[H] No claim of \(L^\infty\), positive-order Sobolev regularity or polynomial Fourier decay at fair bias follows. The divisibility proof mixes to a **fixed** modulus before taking frequency to infinity. Letting the extra block grow proportionally to log frequency would require a different uniform argument. Nor does a non-Pisot observation resolve this variable-slope problem.

### 9.4. Phase ledger for the real marginals

| bias | dimension [P] using (8.1) | type and regularity |
|---|---|---|
| \(0<p<p_1\) | \(H(p)/a<1\) | [P] Singular continuous, Rajchman |
| \(p=p_1\) | 1 | [P] Singular continuous by the centered log ratio |
| \(p_1<p\le(3-\sqrt3)/4\) | 1 | [P] No square-integrable density. [H] AC versus singular unresolved here |
| \((3-\sqrt3)/4<p<p_0,\ p\ne1/2\) | 1 | [H] AC and square integrability unresolved here |
| \(p=1/2\) | 1 | [P] AC, every finite \(L^q,\ q\ge1\), all log-weighted square Fourier integrals, no \(H^{1/2}\) |
| \(p=p_0\) | inapplicable | [P] No finite series law from either direction, as shown in §10.2 |
| \(p_0<p<(1+\sqrt5)/4\) | 1 | [H] AC and square integrability unresolved here |
| \((1+\sqrt5)/4\le p<p_2\) | 1 | [P] No square-integrable density. [H] AC versus singular unresolved here |
| \(p=p_2\) | 1 | [P] Singular continuous by the centered log ratio |
| \(p_2<p<1\) | \(H(p)/a<1\) | [P] Singular continuous, Rajchman |

[P] Theorem 9.1 applies to every row with a finite law. The dual entries are for \(Z\), since translating and reflecting \(U\) preserves the stated regularity. An endpoint with full dimension and singular type rules out a rule equating full dimension to absolute continuity.

## 10. A fixed-weight joining with and without sieving

**[P] Theorem 10.1.** Sample chronological words uniformly with \(K/S\to p\in(0,1)\), optionally conditioned on \((Q,|D|)=1,\ D=2^S-3^K\). In coordinate order real, binary, ternary the diagonal \(x=Q/D\) converges in distribution as follows.
\[
 \begin{array}{c|c}
 p<p_0 &(Y(w_-),X_2(w_+),X_3(w_-))\\
 p>p_0 &(Z(w_+),X_2(w_+),X_3(w_-)).
 \end{array}
\]
Here the two half-strings are independent. Equivalently the laws are \(\mu_p^{(2)}\otimes\mathcal J_p^{(\mathbb R,3)}\) after permuting coordinates, and \(\mathcal J_p^{(\mathbb R,2)}\otimes\mu_p^{(3)}\). The paired factors are never independent. The real line itself is noncompact. No compactification is needed away from the transition.

### 10.1. The sieve, including two end conditions

[R: (D30) [Dossier #30](./canonical-wraps-and-rational-denominators.md), Theorem 128.2, §128.3, affine-unit sieve] Only the unit case is needed, repeated here to check both signs. [P] For a length \(n\) free middle with fixed weight ratio in \([\epsilon,1-\epsilon]\), any \(D_0\le e^{C n}\) positive and coprime to 6, and \(u\) a unit modulo \(D_0\),
\[
 \Pr((uQ+v,D_0)=1)=\varphi(D_0)/D_0+O_{A,C,\epsilon}(n^{-A})            \tag{10.1}
\]
for all \(A\). For \(M\ge2\) coprime to 6, uniformly in residue \(r\),
\[
 |\Pr(Q=r\bmod M)-1/M|\ll(n+1)e^{-c n/\log(2M)},\qquad
 \Pr(Q=r\bmod M)\ll(n+1)e^{-c'\min(n,\log M)} .                         \tag{10.2}
\]

[P] For the first estimate start with independent bits at the imposed ratio. Expose weights \(h_i\) of disjoint pairs \(2i,2i+1\) from the highest index down, exposing any leftover high singleton first. Mixed orientations remain independent fair coins. The differences in the numerator are \(c_i=4^i3^{\#\text{ ones to the right of the pair}}\), predictable before the current weight. For \(0<\xi<M\) the centered representatives \(r_i\) of \(\xi c_i\bmod M\) are nonzero. They satisfy \(4r_{i-1}\equiv3^{h_i}r_i\bmod M\), an equality if both magnitudes are \(<M/14\). A run of \(l\) such small representatives forces the highest one divisible by \(4^{l-1}\). Each block of \(2+\lceil\log_4 M\rceil\) pairs therefore has an opportunity with \(|r_i|\ge M/14\). At the first such predictable opportunity the mixed choice has conditional probability at least \(2\epsilon(1-\epsilon)\), and costs a factor at most \(\cos(\pi/14)\) in absolute Fourier magnitude. Discard the other factors and condition block by block. Inserting the indicator of the total weight before averaging orientations cannot increase this bound on the expectation of the absolute product. Divide by the modal binomial mass at least \(1/(n+1)\) and invert Fourier with its \(1/M\) normalization.

[P] For the second estimate expose all but the first \(l=\min(n,\lfloor\log_3 M\rfloor)\) bits. The missing weight is fixed. The prefix numerator lies in \([0,3^l)\) by comparison with all ones, and enters with unit coefficient. Thus at most one prefix is possible by fixed-weight decoding. Its independent probability is at most \((1-\epsilon)^l\). Condition as before.

[P] For primes dividing \(D_0\) up to \(n^B,\ B>A+4\), take adjacent Bonferroni truncations at order \(\lfloor\log^2 n\rfloor\) and one higher. There are \(\exp(O_B(\log^3 n))\) terms of modulus at most that size, since \(D_0\) has \(O_C(n)\) prime factors. The first estimate in (10.2) makes the total error superpolynomially small. Truncated main terms bracket the independent Euler product within \(O((1+B\log n)^j/j!)\) at order \(j\) by the harmonic bound. For primes between \(n^B\) and \(e^{n^{1/3}}\) use the first estimate individually and sum their reciprocals over the \(O_C(n)\) divisors. For larger primes use the second estimate. These bounds also justify restoring the numerical product, proving (10.1). Its main term is at least \(1/(1+\omega(D_0))\) by ordering the distinct primes, with \(\omega\) their count.

[P] Expose any prefix and suffix of combined length at most \(\eta S\) for small enough fixed \(\eta>0\). The remaining proportion is uniformly interior for every such exposure. In \(Q\) the middle numerator has unit coefficient \(2^{|\mathrm{prefix}|}3^{K_{\rm suffix}}\) and a fixed translate given the exterior and total. For \(0<K<S\), \(|D|\) is prime to 6 and exponentially bounded. Consequently the conditional unit probability divided by the unconditional one tends uniformly to one, with arbitrary polynomial precision. In particular the law of the entire two ends at these lengths has relative error \(o(1)\) under sieving. At any fixed length the unsieved law tends to independent Bernoulli ends by ordered sampling without replacement.

### 10.2. Tightness, orientation and the critical slice

[P] At the binary place \(x\) equals the first \(S\) terms by bit position of the forward series divided by \(1-2^S/3^K\). At the ternary place it equals the backward finite sum divided by \(1-3^K/2^S\). These are identities of rationals. Modulo \(2^l\) only the first \(l\) bits matter if \(l\le S\). Modulo \(3^l\) only the last \(l\) ones matter for \(K\ge l\). The latter are captured with arbitrarily high limiting probability in a sufficiently long fixed suffix.

[P] At the real place use the expression with denominator tending to 1. For the backward sum, raising the slope product of \(j\) steps to a sufficiently small power \(0<t<1\) gives expectation at most
\[
 \left(2^{-t}(1+(K/S)(3^t-1))\right)^j\le r^j,\qquad r<1.
\]
Expand the product and bound all specified-one probabilities by \((K/S)^i\) on sets of \(i\) bits. For the forward sum use zeros in the expansion to get \(((2/3)^t(1+(1-K/S)(3^t-1)))^j\le r^j\). Strict drift gives these inequalities eventually with uniform \(r\) at the given limiting slope. The translations are bounded, so subadditivity bounds the \(t\)-moment beyond length \(l\) by \(O(r^l)\). Under the sieve use the uniform relative estimate through \(\eta S\) and pay \(O(S)\) on the exponentially small remainder. This proves joint convergence by finite truncation and tightness.

[P] At \(p=p_0\) both iid real sums diverge in magnitude. The log products oscillate with unbounded positive supremum by the centered-walk argument. At successive times with nonnegative log product, fresh Bernoulli successes occur infinitely often, by conditional iteration at those stopping times. Hence infinitely many nonvanishing summands occur. For slices with positive \(D\), \(x\) dominates every fixed truncated backward sum, and for negative \(D\), \(-x\) dominates the absolute forward truncation. Taking the truncation to infinity after the slice limit shows escape in probability to the corresponding signed infinity along either sign, also under sieving. At the two local places the independent end limits persist. Alternating signs need not have a single limit in the two-ended compactification.

### 10.3. Direct tests of dependence

[P] Use the events \(A=\{X_2\text{ odd}\},\ C=\{X_3=2\bmod3\}\), and \(R=\{Y<1\}\) below transition or \(R=\{-Z<2\}\) above. In the first chamber \(C\) means that the first backward waiting time \(G\) is odd. Given \(G=g\), \(Y=2^{-g}(1+3Y')\), so \(\Pr(R|G=g)\) increases strictly by full support. Conditional on even \(G\) the distribution is that of the odd conditional \(G\) plus one, by geometric weights. Consequently \(\operatorname{Cov}(R,C)<0\), and \(A\) is independent of the pair. Above transition \(R=\{U<1\}\) forces the first forward bit to be one, so \(\operatorname{Cov}(R,A)=(1-p)\Pr(R)>0\), with \(C\) independent of the pair. Atomlessness ensures convergence for these tests. The product of all three marginal laws is therefore false at every noncritical interior bias.

## 11. When is the joining a graph?

[P] Call the source bits \(B_1,B_2,\ldots\) in the order used by the coupled pair \(J\). On the positive side this is backwards. Put \(h=H(p)\), \(a=|\log 2-p\log 3|\) and use the following local rates and dimensions:
\[
 \begin{array}{c|cc}
    & b & d_L\\ \hline
  (\mathbb R,3)&p\log 3&\min(1,h/b)\\
  (\mathbb R,2)&\log 2&h/\log 2
 \end{array}
\]
The first local dimension follows by §4.2 with dividing prime 2 and multiplier 3 (the active color is constantly 1). The second follows by isometric coding and the strong law. In both cases write \(d_R=\min(1,h/a)\) as in (8.1).

**[P] Theorem 11.1.** For either joining the pair recovers the full source almost surely. In the first chamber it is a graph over the real coordinate iff \(h\le a\), and over the ternary coordinate iff \(h\le b\). In the second chamber it is always a graph over the binary coordinate and is a graph over the real coordinate iff \(h\le a\). All graphs here are measurable modulo null sets.

[P] For the first assertion on the positive side, give the observer \(J\), the weight \(k\) of the first \(n\) bits, and the event that the remaining real tail is at most \(M\). On that event the ternary value fixes \(Q\bmod3^k\) and the real value confines \(Q\) to an interval of length \(M3^k\), since the pair is the diagonal translation \(Q/2^n\) plus \(3^k/2^n\) times the tail pair. Thus there are at most \(M+2\) prefixes by decoding, using the reversed word in \(Q\). Consequently
\[
 H(B_1,\ldots,B_n|J)\le\log(2(n+1))+\log(M+2)+n\log 2\Pr(Y>M).
\]
The left hand side equals \(nH(B_1|J)\), by the chain rule since each known initial string and the pair determine the remaining pair by affine inversion, and that pair and the remaining bits are independent of the initial string. Let \(n\) and then \(M\) tend to infinity. Zero conditional entropy gives a measurable first bit and recursion recovers all others. On the dual side binary decoding alone works.

[P] For a single coordinate \(X\) another chain rule gives \(H(B_{1:n}|X)=nH(B_1|X)\). The information in the ternary coordinate is
\(I(B_1;X_3)=p\lim_{j\to\infty}(H_j-H_{j-1})=b d_L\),
where \(H_j\) is the entropy of its reduction modulo \(3^j\). Indeed observing a zero leaves \(j\) digits of the tail visible, and observing a one leaves \(j-1\). The increments have a limit since the mutual informations increase to the full one by conditional expectation convergence. The averaged limit is fixed by exact dimension. To see entropy convergence directly, the normalized information of a sampled cell tends a.s. to the dimension times \(\log 3\), and the probability it exceeds \(t>\log 3\) is at most \(3^j e^{-tj}\). For the binary coordinate the information is \(h\).

[P] The corresponding real identity is \(I(B_1;X)=a d_R\). Here is a proof that also handles singular laws. For independent uniform noise \(V\) on \([0,1]\) set \(F(s)=I(X;X+e^{-s}V)\). It differs by at most \(\log 2\) from \(H(\lfloor e^sX\rfloor)\): the noisy value leaves at most two possible cells, and within any cell the differential entropy increase over the noise is at most \(\log 2\) by interval length. Also \(F(s)/s\to d_R\). For dyadic mesh, cell and ball log probabilities agree up to \(o(n)\) at level \(n\) almost surely, since the ratio of a cell's mass plus its two neighbors to its own has expectation at most three. Exact dimension gives the a.s. limit. The unit-cell index has finite entropy by a positive moment and comparison with a summable power law. Given the unit index there are at most \(2^n\) subcells and the previous exponential tail bound applies. This gives convergence of expectations. Meshes within a factor two differ by bounded entropy by mutual intersection counts.

[P] By conditional independence and the chain rule,
\[
 I(B_1;X+e^{-s}V)=F(s)-\sum_i p_i F(s+\log A_i).
\]
The left hand side converges to \(I(B_1;X)\). Data processing gives the upper bound and each finite continuity partition gives the lower bound in the limit, with refining partitions recovering the information. Average over \(0<s<T\). Only bounded-length boundary integrals remain on the right, with \(F(s)=d_Rs+o(s)\) at infinity and locally bounded elsewhere. This yields \(-d_R E\log A=a d_R\), as claimed. Thus an individual coordinate recovers the source exactly when its information equals \(h\). Since the pair decodes, this is equivalent to being a graph over that coordinate. \(\square\)

[P] In particular on the positive side the two graph ranges are \(p\le p_1\) and \(p\ge c_{2,3}\) within that chamber. The latter boundary is the root \(H(p)=p\log 3\) from §2. At \(1/2\) neither inequality holds. The conditional residual entropies there are \(\tfrac12\log 3\) given the real coordinate and \(\log 2-\tfrac12\log 3\) given the ternary one, per source bit. Shared randomness alone would not establish any of these distinctions.

## 12. Joint Hausdorff dimension

**[P] Theorem 12.1, using (8.1).** In the maximum of the usual real and normalized local metrics put \(f=\max(a,b),\ c_0=\min(a,b)\), and let \(d\) be the dimension of the marginal with the slower rate \(c_0\), either choice at equality. The coupled measure is exact dimensional with
\[
 \dim_H\mathcal J=\frac{h+(f-c_0)d}{f}.                                 \tag{12.1}
\]
The full three-place measure adds the dimension of the independent factor, \(h/\log 2\) below transition or \(\min(1,h/(p\log 3))\) above. In particular the fair real–ternary joining has dimension 2 and the full fair measure dimension 3. Full dimension does not imply independence.

[P] **Proof.** For small fixed \(\epsilon>0\) call a length-\(n\) prefix typical when its probability is in \(e^{-nh\pm n\epsilon}\) and its two similarity factors in \(e^{-na\pm n\epsilon},e^{-nb\pm n\epsilon}\) respectively. This holds eventually almost surely by the strong law. Use mesh \(r_n=e^{-nf}\). Restrict tail pairs to a positive-probability set \(E\) with real coordinate bounded by \(M\) in absolute value and slow projection satisfying both ball bounds \(r^{d+\epsilon}\le\mu_{\rm slow}(B(x,r))\le r^{d-\epsilon}\) at all sufficiently small radii with a uniform cutoff. Such a restriction exists by exact dimensionality. Denote by \(\nu_n\le\mathcal J\) the pushforward restricted to typical prefixes and these tails. Almost every source meets the restrictions at infinitely many \(n\) with successive such dates in ratio tending to one, by the ergodic theorem for the Bernoulli shift applied to the tail event of positive probability.

[P] Any ball of radius \(O(r_n)\) meets at most \(e^{O(\epsilon n)}O_M(n+1)\) of these prefix images. Below transition fix \(k\). The local radius fixes \(Q\bmod3^k\) up to at most \(O(1+r_n3^k)=e^{O(\epsilon n)}O(1)\) choices since the tail is integral. For each residue, real translations \(Q/2^n\) have spacing at least \(3^k/2^n\), and the bounded real tail costs only \(O_M(1+r_n2^n/3^k)\) choices. Sum over \(k\). Above transition the binary ball alone gives the bound by exact prefix decoding (\(b=\log 2>a\)). Within each prefix the slow marginal cost is at most \(\exp[-n(f-c_0)d+O(\epsilon n)]\), by centering at a point of the restriction and doubling the radius after inversion. At equality use the trivial cost one. Thus \(\nu_n\) on such a ball is at most \(\exp[-nL+O(\epsilon n)+o(n)]\), \(L=h+(f-c_0)d\).

[P] Conversely all restricted images admit a cover by at most \(\exp[nL+O(\epsilon n)+o(n)]\) balls of radius \(O(r_n)\). There are at most \(e^{n(h+\epsilon)}\) typical prefixes. For the slow projection before mapping, use a maximal separated subset at scale \(e^{-n(f-c_0+\epsilon)}\). Its disjoint smaller balls have the stated lower mass, giving the required count. The other bounded coordinate costs at most \(O_M(e^{O(\epsilon n)})\) cells by ordinary interval or local digit covering.

[P] To transfer both estimates to pointwise assertions about the **full** measure, partition the product into real mesh intervals and local cells of diameters comparable to \(r_n\). A fixed multiple of a mesh ball meets boundedly many cells. Write the two preceding bounds with error \(\pm\eta n\) for \(\eta=O(\epsilon)\) slightly enlarged. Cells of full mass above \(e^{-n(L-2\eta)}\) are at most \(e^{n(L-2\eta)}\) in number. They and their immediate bounded neighborhoods have total \(\nu_n\)-mass \(O(e^{-\eta n})\). Conversely cells of full mass below \(e^{-n(L+2\eta)}\) meeting the cover have total mass \(O(e^{-\eta n})\). Borel–Cantelli on the original source gives both local bounds at restriction dates, using a constant enlarged radius for the lower mass bound. Successive dates have ratio tending to one, so monotonicity extends the log estimates to every radius. Let \(\epsilon\downarrow0\) along a sequence. This proves (12.1), and independent dimensions add because product balls factor. \(\square\)

# III. Adversarial audit

## 13. The lattice test and the five controls

**[P] Off-critical separation.** A positive primitive binary integer cycle of length \(S\) has distinct positive states and
\[
 0<S\log 2-K\log 3
   =\sum_{\rm odd\ x}\log(1+1/(3x))
   \le (1+\log S)/3 .
\]
Thus all long primitive integer cycles lie in a shrinking critical window before a joining is examined. Negative cycles give the opposite sign with absolute bound \(O(\log S)\) by the same argument on magnitudes. Increasing exceptional representatives can escape every fixed compact set. The weak limit, even with critical escape in probability, permits an individual exceptional word. The integer diagonal is countable and null under the limiting law by atomlessness of the local prefix. The coprime sieve selects **maximal** denominator \(|D|\) while the integral event requires denominator one. Unless \(|D|=1\) these two sets are disjoint. No diagonal exclusion of new integer cycles follows. The harmonic bound already excludes a fixed noncritical slope for long primitive cycles.

[P] The tested shortcut controls use active rule \((mx+d)/2\), and halving otherwise. [C] The exact checks in probes.txt give the following witnesses, with \(Q\) computed for unit offset.

| map | start | \(S,K\) | \(D,Q\) | [P] point where a universal argument fails |
|---|---:|---|---|---|
| \(3x-1\) | 5 | 3,2 | −1,5 | Same multiplier walk and Haar code. Reflection reverses the real sign and preserves the coupled structure. |
| \(3x-1\) | 17 | 11,7 | −139,2363 | Negative unit-offset rational points become positive integers on reflection. |
| \(3x+5\) |187|27,17|5077565,189900931| Scaling both local coordinates by the unit 5 and the real one by 5 preserves dimensions and dependence. The lattice test becomes \(D\mid5Q\). The original reduced denominator is exactly 5. |
| \(5x+1\) |13|7,3|3,39| Fair log drift changes sign. The negative-drift walk and tight-intercept estimates fail at their first expectation, while exact rational coding remains. |
| \(5x+1\) |17|7,3|3,51| A positive mean log slope does not force escape of each integer. |

[P] In the carry-free control take the constant term as digit and use \(f/z\) or \(((1+z)f+b)/z\) over \(\mathbb F_2[z]\). The branch multiplier is a unit at \(z\), so the same local cylinder proof holds. The ordered positive real embedding and the carry-sensitive lattice size comparison fail. [C] XOR arithmetic gives cycles in bitmask representation \(1,7,2\) at \(b=13\), \(1,14,7,11\) at \(31\) and \(1,16,8,4,2\), \(7,21,14\), \(13,26\) at \(35\), besides the fixed point \(f=b\) in each case (`M4`; Stage 2 found no other nonzero cycle below degree 16).

[P] For the sparse control, begin at 27. Along its successive odd states choose 7 when \(x\equiv1\bmod4\) and 1 otherwise as offset. Then the next state is odd and greater than \(3x/2\). Keep the ordinary rule everywhere else. This defines a single map with at most \(O(\log X)\) edits up to \(X\), offsets in \(\{1,7\}\) and a proved escaping integer. [C] The script checks 512 consecutive steps. [P] At every fixed time horizon, predecessors of the first edit affect only \(O_t(\log X)\) starts through \(X\), since unedited heights are \(O_t(X)\) and inverse degrees bounded. The uniform affine numerator with constant \(+1\) fails exactly at the changed odd sites. There is no claim that the edited system retains the global rational joining. Its fixed-time statistics suffice to refute the local inference.

## 14. Theorem M and the two residual gaps

[R: (M) [`wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md), Theorem M; [`docs/STATUS.md`](../../docs/STATUS.md) Tests 59, 64, 76, 93 and 133; [`wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md`](../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md) (C126) and [Dossier #32](./coalescence-and-entire-dynamics.md) for the extended labels] The rows below apply the control-uniformity test to these particular arguments. [P] A uniform implication using only shared premises cannot yield a conclusion false on a control. This does not quantify over every conceivable proof.

| row | [P] audit of the two probes |
|---|---|
| F0 | The broad periodically affine family admits cycling inputs. Neither drift nor coding isolates the exact positive binary rule. |
| F1 | Profinite isometries preserve the reflected and unit-scaled information. Real sign distinguishes the reflection but leaves the positive shift. |
| F2 | Fixed-horizon densities are stable under the sparse ray, whereas hitting and unbounded peaks can change. |
| F3 | Positivity, congruence and bounded offsets coexist with that ray. Constant-offset numerator decoding cannot be relaxed to these bounds. |
| F4 | Even countably many exceptional words matter. A Haar-one meeting and a mass-one local dimension statement both allow all positive integers to be exceptional. |
| F5a | Every binary word closes rationally. Cancellation down to one is the missing requirement, and the 187 control exhibits the precise factor lost. |
| F5b | Fixed cells and fixed ranks have no uniform separating claim. Even the growing sieve windows stop short of the required full denominator. |
| F6 | Calling the missing event a diagonal intersection or asking that all starts attach to one basin would merely rephrase the required exclusion. |
| F7 | The Fourier proof bounds a real characteristic function. The modular bound (10.2) loses its savings at \(\log M\asymp S\). Neither controls a single zero residue to \(o(1/\binom SK)\). |
| F8 | Inverse entropy budgets use actual colored digits and conditioned tails. No transfer of independent typical capacities through merged or expanding deterministic trajectories is justified. |
| F9 | Equal cylinder data do not fix the global integer lift. The shift by 5 changes the integrality test and the sparse rule changes the actual numerator. |
| F10 | Tree growth counts inverse words at one target. Distinct targets may each have that rate. The attachment to a terminal component needs a separate theorem. |
| F11-NF | A product of local norms cannot supply the ordered real height, sign and integral numerator across number fields. The spacing argument uses one rational translation on both coordinates. |
| F12-GGT | Word lengths, group actions and local displacement data omit the exact lattice representative. The multiplier code preserves slopes across the offset controls. |
| F-REC | Extremes of independent trials use independence explicitly. The coalescing arms share digits and the synchronized joining shares one end. No multiplication of their marginal savings is allowed. |
| F-LOC | The weak limit uses truncation and tail control. Neither local convergence nor any fixed mesh sees the moving critical integer target with a pointwise bound. |

### Referee ledger

[P] The audit outcome for the **full proposed package** is **INCOMPLETE**. The product assertion and the universal graph interpretation have counterarguments in §§10–11. The numerical exponent premise for \(35\) fails the strict enclosure in §2. The two logical gaps to the frozen target are separate.

1. [H] Escape would require excluding the singular time averages allowed by §4.2 using a property of the exact unedited orbit. The sparse control supplies the wrong global offset along an entire escaping trajectory.
2. [H] Cycle exclusion would require a pointwise lattice constraint in the shrinking critical window, retaining sign, integer carries and the specific \(+1\) numerator. No such estimate is inferred from (10.1).

| claim | evidence and dependency | scope |
|---|---|---|
| walk and coalescence | [P] §§1–3, tilt, count recurrence and finite accessibility | Independent trials for records, shared input for mergers |
| local density and spectra | [P] §4 spacing and information estimates, [R: GGM Prop. 4.1] for density and subcritical integrability | Haar bias for all six, general bias spectrum at prime powers |
| uniform inverse growth | [P] §5 stationary information and §4.2, [C] lifting check; lower halves inherit the (D19) external-review recommendation (`E1`) | Five prime-power multipliers, both minimal tables |
| real law | [P] §§7–9, [R: (KK) Thm. 1.2] for the dimension value, [R: Feng 2023 via (KK) §1] for exact dimensionality | The fair density proof is independent of the dimension input |
| joining | [P] §§10–12 using (8.1) and exact dimensionality for the dimension and graph conclusions, [R: (D30) Thm. 128.2, re-proved in §10.1] | Marked words, both signs, optional full coprimality |
| census and finite information | [C] Appendix A | No infinite-orbit inference |

[P] Extreme zero or one strings cause no division-by-zero in the affine identities. The interior-slope sieve uses both symbols, and the critical case was treated separately. Repetitions are counted as marked words. The audits distinguish shortcuts from full steps, signed orbits from magnitudes, conditional measures from unconditioned ones, and almost sure recovery from topological graph support. No external referee or kernel certification is asserted.

# Appendix A. Reading the exact certificates

**[C] Population.** The two digits of each map label are dividing prime and multiplier. P uses least positive offsets, S uses the least absolute representatives. The last sign is that of the starting integer. Each row group covers every magnitude \(1\le n\le10^6\) once. No timeout, overflow or unfinished orbit is counted as a cycle. Every input resolved. Low and high are minimum and maximum **magnitudes** on a primitive cycle. For negative starts the signed extrema are minus high and minus low. Basin is an exact count out of one million. The gap D is unreduced. Large gaps use exact power expressions with decimal expansions in census_check.txt. A representative, table and period recover the ordered cycle.

[P] The orbit statistics use \(M=\max_{t\ge0}|T^t(\pm n)|\) including time zero and the full cycle. Delay is the number of steps to first enter the eventual cycle. First n is the least magnitude attaining the indicated maximum. The five strict columns count \(M>n^d\) at \(d=2,3,4,5,6\) respectively. The three bins are the order statistics of \(\lfloor\log_2(M/n^E)\rfloor\) at ranks 500000, 900000 and 990000. The final column counts \(M\ge n^E\). The complete histogram, all successive record witnesses, all strict counts through degree 12 and the counts of delays at least 1000, 5000 and 10000 are in census.txt.

[C] For correlations use the events \(R,A,C\) of §10.3 with real value \(Q/D\). In particular the real test is \(Q<|D|\) on the positive side and \(Q<2|D|\) on the negative side. Unit 1 restricts to the coprime subset and 0 retains the entire slice. A displayed correlation integer \(k\) means correlation in \([k,k+1]10^{-4}\). The exact correlation is
\[
 \frac{n n_{ij}-n_i n_j}{\sqrt{n_i(n-n_i)n_j(n-n_j)}}
\]
when the denominator is nonzero. The raw output slices.txt contains all singles, pairs and triple counts for every \(2\le S\le24,\ 1\le K<S\), sufficient for exact evaluation. A full real point at fixed weight distinguishes every word by itself. It would give the entropy of the other observable as mutual information, a poor finite-size test of weak independence. The declared fixed events avoid this artifact.

[P] For cell counts \(c_{ij}\), the exact mutual information in bits is
\[
 n^{-1}\left(n\log_2 n + \sum c_{ij}\log_2 c_{ij}
    -\sum c_{i+}\log_2 c_{i+}-\sum c_{+j}\log_2 c_{+j}\right)
\]
with zero terms omitted. Inclusion-exclusion recovers all eight cells. [C] The file information.txt encloses this quantity for all three pairs and for each event against the other two together. For example the following entries are lower endpoints with width \(10^{-8}\) bits.

| S,K | unit | \(I(R;A)\) | \(I(R;C)\) | \(I(A;RC)\) | \(I(C;RA)\) |
|---|---:|---:|---:|---:|---:|
|24,12|0|.01846619|.02649655|.01856241|.02659277|
|24,12|1|.01856653|.02655771|.01864610|.02663728|
|24,18|0|.16673138|.00999290|.16701574|.01027726|
|24,18|1|.16690083|.01020301|.16721466|.01051684|

[P] These are finite-slice effects. For example the exact fixed total gives residual dependence between the two ends. Neither the sign of an observed difference nor a four-size trend was used to prove convergence.

### Attractors reached [C]

| map | low | high | S | K | D | basin |
|---|---|---|---|---|---|---|
| 23P+ | 1 | 2 | 2 | 1 | 1 | 1000000 |
| 23P- | 1 | 1 | 1 | 1 | -1 | 327679 |
| 23P- | 5 | 10 | 3 | 2 | -1 | 323351 |
| 23P- | 17 | 136 | 11 | 7 | -139 | 348970 |
| 34P+ | 1 | 3 | 3 | 2 | 11 | 33210 |
| 34P+ | 7 | 63 | 9 | 7 | 3299 | 966790 |
| 34S+ | 1 | 1 | 1 | 1 | -1 | 1000000 |
| 34P- | 1 | 1 | 1 | 1 | -1 | 99986 |
| 34P- | 2 | 2 | 1 | 1 | -1 | 647094 |
| 34P- | 22 | 66 | 5 | 4 | -13 | 252920 |
| 34S- | 1 | 1 | 1 | 1 | -1 | 1000000 |
| 35P+ | 4 | 12 | 3 | 2 | 2 | 615220 |
| 35P+ | 8 | 24 | 3 | 2 | 2 | 384780 |
| 35S+ | 1 | 3 | 3 | 2 | 2 | 874580 |
| 35S+ | 4 | 12 | 3 | 2 | 2 | 125420 |
| 35P- | 1 | 1 | 1 | 1 | -2 | 1000000 |
| 35S- | 1 | 3 | 3 | 2 | 2 | 874580 |
| 35S- | 4 | 12 | 3 | 2 | 2 | 125420 |
| 56P+ | 1 | 5 | 5 | 4 | 1829 | 1000000 |
| 56S+ | 1 | 1 | 1 | 1 | -1 | 516548 |
| 56S+ | 2 | 2 | 1 | 1 | -1 | 145527 |
| 56S+ | 22 | 110 | 10 | 9 | -312071 | 337925 |
| 56P- | 1 | 1 | 1 | 1 | -1 | 132826 |
| 56P- | 2 | 2 | 1 | 1 | -1 | 488623 |
| 56P- | 3 | 3 | 1 | 1 | -1 | 209163 |
| 56P- | 4 | 4 | 1 | 1 | -1 | 45503 |
| 56P- | 57 | 285 | 10 | 9 | -312071 | 123885 |
| 56S- | 1 | 1 | 1 | 1 | -1 | 516548 |
| 56S- | 2 | 2 | 1 | 1 | -1 | 145527 |
| 56S- | 22 | 110 | 10 | 9 | -312071 | 337925 |
| 57P+ | 1 | 5 | 4 | 3 | 282 | 28107 |
| 57P+ | 6 | 150 | 11 | 9 | 8474518 | 971893 |
| 57S+ | 1 | 1 | 1 | 1 | -2 | 272409 |
| 57S+ | 3 | 15 | 6 | 5 | -1182 | 511729 |
| 57S+ | 54 | 64355 | 81 | 67 | 5^81-7^67 | 215862 |
| 57P- | 1 | 1 | 1 | 1 | -2 | 307172 |
| 57P- | 2 | 2 | 1 | 1 | -2 | 147285 |
| 57P- | 17 | 85 | 6 | 5 | -1182 | 78381 |
| 57P- | 33 | 8590 | 58 | 48 | 5^58-7^48 | 467162 |
| 57S- | 1 | 1 | 1 | 1 | -2 | 272409 |
| 57S- | 3 | 15 | 6 | 5 | -1182 | 511729 |
| 57S- | 54 | 64355 | 81 | 67 | 5^81-7^67 | 215862 |
| 78P+ | 1 | 7 | 7 | 6 | 561399 | 1000000 |
| 78S+ | 1 | 1 | 1 | 1 | -1 | 585047 |
| 78S+ | 2 | 2 | 1 | 1 | -1 | 124776 |
| 78S+ | 3 | 3 | 1 | 1 | -1 | 290177 |
| 78P- | 1 | 1 | 1 | 1 | -1 | 135995 |
| 78P- | 2 | 2 | 1 | 1 | -1 | 235685 |
| 78P- | 3 | 3 | 1 | 1 | -1 | 305480 |
| 78P- | 4 | 4 | 1 | 1 | -1 | 71772 |
| 78P- | 5 | 5 | 1 | 1 | -1 | 17075 |
| 78P- | 6 | 6 | 1 | 1 | -1 | 233993 |
| 78S- | 1 | 1 | 1 | 1 | -1 | 585047 |
| 78S- | 2 | 2 | 1 | 1 | -1 | 124776 |
| 78S- | 3 | 3 | 1 | 1 | -1 | 290177 |
| 79P+ | 3 | 6223 | 85 | 75 | 7^85-9^75 | 992937 |
| 79P+ | 10972 | 2342827676 | 306 | 271 | 7^306-9^271 | 7063 |
| 79S+ | 1 | 1 | 1 | 1 | -2 | 62756 |
| 79S+ | 4 | 28 | 9 | 8 | -2693114 | 937244 |
| 79P- | 1 | 1 | 1 | 1 | -2 | 369507 |
| 79P- | 2 | 2 | 1 | 1 | -2 | 103322 |
| 79P- | 3 | 3 | 1 | 1 | -2 | 14832 |
| 79P- | 30 | 210 | 9 | 8 | -2693114 | 479528 |
| 79P- | 183 | 301987 | 70 | 62 | 7^70-9^62 | 32811 |
| 79S- | 1 | 1 | 1 | 1 | -2 | 62756 |
| 79S- | 4 | 28 | 9 | 8 | -2693114 | 937244 |

### Peaks and delays [C]

| map | first n | max M | first n for delay | max delay | strict d=2,…,6 | bins 50,90,99 | Γ≥1 |
|---|---|---|---|---|---|---|---|
| 23P+ | 704511 | 28495741760 | 837799 | 328 | 9,1,1,1,1 | -18,-15,-11 | 9 |
| 23P- | 839429 | 39246157990 | 858341 | 345 | 0,0,0,0,0 | -18,-15,-11 | 1 |
| 34P+ | 629449 | 350943206463 | 497116 | 296 | 11,1,1,1,1 | -18,-15,-11 | 11 |
| 34S+ | 737596 | 73344557055 | 937454 | 304 | 1,0,0,0,0 | -18,-15,-11 | 2 |
| 34P- | 491732 | 91577291778 | 969812 | 326 | 5,0,0,0,0 | -18,-15,-11 | 6 |
| 34S- | 737596 | 73344557055 | 937454 | 304 | 1,0,0,0,0 | -18,-15,-11 | 2 |
| 35P+ | 85925 | 113605513101478688132721955268135539340488741519486960917054 | 825130 | 9062 | 163750,38543,11873,1966,494 | -199,-169,-131 | 1 |
| 35S+ | 905860 | 387161215654398439364221409881951948154130919809896330561703 | 864319 | 7344 | 140761,35489,9183,2079,980 | -199,-169,-131 | 1 |
| 35P- | 177685 | 18311732924543728048338045551966400096547041379652506113 | 450644 | 12310 | 209320,67617,36516,28886,20171 | -197,-162,-104 | 2 |
| 35S- | 905860 | 387161215654398439364221409881951948154130919809896330561703 | 864319 | 7344 | 140761,35489,9183,2079,980 | -199,-169,-131 | 1 |
| 56P+ | 925747 | 269153271860 | 911496 | 375 | 14,1,1,1,1 | -18,-15,-11 | 14 |
| 56S+ | 927222 | 77639399620 | 834453 | 387 | 5,0,0,0,0 | -18,-15,-11 | 6 |
| 56P- | 925752 | 269153271865 | 959124 | 342 | 25,0,0,0,0 | -18,-15,-11 | 26 |
| 56S- | 927222 | 77639399620 | 834453 | 387 | 5,0,0,0,0 | -18,-15,-11 | 6 |
| 57P+ | 781368 | 25936271382221327034097544891625125 | 946673 | 3934 | 95439,9520,354,9,1 | -94,-77,-57 | 1 |
| 57S+ | 720438 | 135609736178462983297717203077240 | 842149 | 2811 | 53637,3365,195,13,0 | -95,-79,-60 | 1 |
| 57P- | 776958 | 52310229241455973892089075610 | 849296 | 3093 | 54710,6392,567,36,0 | -95,-79,-59 | 1 |
| 57S- | 720438 | 135609736178462983297717203077240 | 842149 | 2811 | 53637,3365,195,13,0 | -95,-79,-60 | 1 |
| 78P+ | 954041 | 53269507067 | 831081 | 342 | 2,1,1,1,1 | -18,-15,-11 | 2 |
| 78S+ | 549420 | 46689568926 | 855196 | 342 | 0,0,0,0,0 | -18,-15,-11 | 1 |
| 78P- | 224424 | 31295737501 | 963183 | 323 | 22,0,0,0,0 | -18,-15,-11 | 23 |
| 78S- | 549420 | 46689568926 | 855196 | 342 | 0,0,0,0,0 | -18,-15,-11 | 1 |
| 79P+ | 871975 | 921497210663488465720980 | 673111 | 2012 | 29991,1212,29,5,4 | -74,-62,-47 | 5 |
| 79S+ | 687044 | 11778830556421241467187250 | 770123 | 2375 | 27280,1034,7,0,0 | -74,-62,-47 | 1 |
| 79P- | 542510 | 136157199408753876088964987533640086893 | 355346 | 2599 | 65067,2369,54,5,5 | -74,-60,-44 | 6 |
| 79S- | 687044 | 11778830556421241467187250 | 770123 | 2375 | 27280,1034,7,0,0 | -74,-62,-47 | 1 |

### Correlations on marked words [C]

| S | K | unit | n | RA | RC | AC |
|---|---|---|---|---|---|---|
| 12 | 6 | 0 | 924 | 2941 | -2024 | -412 |
| 12 | 6 | 1 | 720 | 2865 | -2149 | -265 |
| 12 | 9 | 0 | 220 | 3820 | -2184 | -646 |
| 12 | 9 | 1 | 192 | 3798 | -2212 | -593 |
| 16 | 8 | 0 | 12870 | 2345 | -1992 | -306 |
| 16 | 8 | 1 | 8544 | 2357 | -1977 | -379 |
| 16 | 12 | 0 | 1820 | 3953 | -1805 | -471 |
| 16 | 12 | 1 | 1152 | 3947 | -1740 | -532 |
| 20 | 10 | 0 | 184756 | 1906 | -1969 | -243 |
| 20 | 10 | 1 | 141240 | 1905 | -1971 | -243 |
| 20 | 15 | 0 | 15504 | 3966 | -1455 | -370 |
| 20 | 15 | 1 | 14120 | 3960 | -1441 | -365 |
| 24 | 12 | 0 | 2704156 | 1592 | -1946 | -202 |
| 24 | 12 | 1 | 1649136 | 1597 | -1948 | -214 |
| 24 | 18 | 0 | 134596 | 3969 | -1198 | -305 |
| 24 | 18 | 1 | 92664 | 3972 | -1211 | -302 |

# Appendix B. Verification boundary and replay

[C] Run on GNU/Linux with GCC (C11) and Python 3, from a fresh copy of the Stage-1 bundle directory `w117a/` (sources `census.c`, `slices.c`, `census_check.py`, `information.py`, `probes.py`, `roots.py`, `tables.py`, driver `replay.sh`, manifests `sources.sha256` and `outputs.sha256`). No downloads, randomness or external data are needed. The full concurrent replay succeeds under the following outer limit, with every compile and computation also individually limited.

~~~sh
(ulimit -v 240000 && timeout 12s ./w117a/replay.sh)
~~~

The driver changes to its own directory, so it is relocatable. Stage 2 ran it in place, in a fresh directory and in a directory whose path contains a space: exit 0 each time, 7/7 output digests, 3.5 s, peak resident set 43 MB, bundle unchanged. The Stage-1 manuscript digest file uses a parent-relative path and is not part of the replay (`M9`).

[C] The wrapper checks sources.sha256, compiles in a fresh temporary subdirectory, regenerates the seven outputs there from source, checks outputs.sha256 and removes only that subdirectory. The SHA-256 digests below are for the regenerated data and tables. Build executables are temporary, so compiler-specific binary layouts do not enter the certificates.

~~~text
01ce75a7fcdfa6103521db3a2b8e9586225cd695e61af735acc8f8cc124c48d8  roots.txt
dbd856e01f54f4ec3434ee6294cd6123c284c67d31bd39a4e459ae614b7a582e  probes.txt
171190a6ddc5c86cb45834d1d1fda6f32a9694e82b7ddccd4edbf7d3f6c8127b  census.txt
9a0484f422b54636c22210aa1e9b90569cc9ad0a03543565cb185a217406bf0b  census_check.txt
269529b56260b8b7db4afd121b9c99e1fc89ed1a64444ed76cc004af49178c39  slices.txt
03a215dd43c59876ac0928b3d16b2d319d23656c01fccaa890dc5f077c39b786  information.txt
f18ee22e984f10934bef6570f6a68fed0619d4d870055f5858e57375f326302c  tables.md
~~~

[P] **Arithmetic.** In roots.py every scalar is a closed interval of integers scaled by \(10^{50}\), with floor and ceiling for products and reciprocals. For the logarithm, powers of two reduce the argument to the neighborhood of \([1,2]\). Write \(z=(x-1)/(x+1)\), use \(2\sum_{j=1,3,\ldots,111}z^j/j\) and enclose the remainder by \(2(34/100)^{113}/(1-(34/100)^2)\). For the exponential on \([-5,5]\) the degree-100 Taylor remainder in absolute value is at most \(2\cdot5^{101}/101!\) by the ratio of successive terms. Both error budgets are checked with integers. Bisection accepts a sign only when zero is excluded. Convexity, concavity or the explicit quadratic equations above isolate the intended roots. Both the multiplier and integrability equations are enclosed separately.

[P] **Orbit verification.** For a positive magnitude \(x=pt+i,\ i>0\), the three active updates are \(mt+\lceil mi/p\rceil,\ mt+\lfloor mi/p\rfloor,\ mt+\lfloor(mi+\lfloor p/2\rfloor)/p\rfloor\) for positive-table positive starts, positive-table negative starts in magnitude and signed tables respectively. All preserve strict sign. Multiples of \(p\) simply divide. The C checker uses four unsigned 64-bit limbs and 128-bit products with carry-out assertions, dividing before multiplying. Below \(2^{60}\) the quotient-times-multiplier fits a word. A single 128-bit state would lose certified glides. The first loop stops at a solved state or a repeated Brent checkpoint, aborting if 200000 stored steps are exceeded. At the first return to a checkpoint the period is primitive. Shifting the two copies by that period locates the first periodic state. Every cycle member has the same maximum and delay zero, then the predecessor recurrence takes a maximum and increments delay. Induction validates memoization for each start. No floating-point comparison decides an orbit or a bin.

[P] **Histogram arithmetic.** If \(E=2\) use exact bit lengths and a normalized leading-word comparison against \(n^2\), which fits in 40 bits. Otherwise bracket \(2^{40}E\) using the rational endpoints checked in roots.py. For each base-two logarithm normalize to \([1,2)\), square, extract the factor of two and truncate downward at 63 fractional bits. The error per normalization in log units is below \(2^{-62}\) since \(1/\log 2<2\), and the successive errors discount geometrically. After 40 bits the uncomputed residual costs less than one scaled unit, so adding two units to the lower integer is safe. A coarse leading-bit table first sandwiches each input between adjacent grid points. If necessary the full 63 fractional bits are used. The code requires the outward endpoints of \(\log_2 M-E\log_2 n\) to have the same floor or aborts. The information checker uses the same downward squaring argument with 120 fractional bits and 60 extracted bits. The correlation checker uses integer square roots.

[C] The separate Python trajectory checker uses direct signed branch arithmetic and a first-visit dictionary. It replays all 597 record starts, the 26 longest-delay witnesses and all 66 cycle entries, checking \(D x=Q\) with arbitrary integers, the primitive lengths, weights, extrema and basin totals. It does not independently recount all 26 million inputs. The slice program traverses the binary word tree with \(Q\gets3Q+2^s\) on appending a one, using \(Q<3^{24}\). The independent short-slice check rebuilds the explicit sum and tests the low digits from bit positions through length 12. It checks cell consistency and the rotation identity \(n_A S=nK\) through 24. The remaining probe file checks the five controls, branch descent through 1000, modular orders, finite covers, distinct frequencies through 13, local collision data and finite inverse counts. Local residues in that check sum geometric tails exactly by cycling through the order of the dividing prime modulo \(m^n\). These are finite cross-checks of stated predicates. The infinite arguments stand on their proofs and identified references.

[P] **Conclusion.** The multiplier exponent controls both a walk maximum and a local integrability boundary. In the binary system the same rational word admits different real regularity and different dependence on the two local places as bias varies. The controls separate these statements from the required universal integer hitting assertion. **[H] Collatz.Conjecture remains open.**

## Referee Certification Record

**Verdict: `CERTIFIED WITH ERRATA`.** 0 Fatal, 5 Errata (`E1–E5`, all absorbed above), 11 Minor notes (`M1–M11`). Every theorem statement survives: Theorems 1.1, 3.1, 4.1, 4.2, 5.1, 7.1, 9.1, 9.2, 10.1, 11.1 and 12.1, the §2 record law, the sieve (10.1)–(10.2), the phase ledger of §9.4 and the control table of §13. The errata make one inherited external-review dependency explicit (`E1`), correct the source of exact dimensionality (`E2`), replace non-public and stale locators (`E3`), repair one false intermediate bound that does not affect (5.1) (`E4`) and restore priority for Div-Sing (`E5`).

**Integrity.** The frozen statement hash `9932b904…c74f` was verified, and the repository was left untouched. The bundle manifests passed 8/8 sources, 7/7 outputs and the manuscript digest. The Stage-1 replay ran under `(ulimit -v 240000 && timeout 12s …)` in place, in a fresh directory and in a path containing a space. All three runs exit 0 and reproduce every output byte-identically (3.5 s, peak RSS 43 MB), and the bundle is unchanged.

**Independent recomputation.** The referee wrote fresh C (GCC, 32-bit-limb sign–magnitude arithmetic with overflow aborts) and Python (`int`, `Fraction`, 80-digit `decimal` with bisection on certified signs) from the definitions, reusing no Stage-1 code. Every job ran under `(ulimit -v 240000 && timeout 12s …)`, the longest taking 3.3 s. There were 9 check families and about 6,000 recorded comparisons over 26,000,000 iterated orbits, with 0 discrepancies.
- **Census.** All 26 groups of \(10^6\) signed starts were iterated directly, with memoization by first drop below the start and Brent cycle detection. Cycles, basins, record chains, maxima, delays, long-delay counts, all eleven power-exceedance counts (\(d=2,\dots,12\)) and the complete \(\Gamma\) histograms agree with Stage 1: 182 of 182 fields. Borderline \(\Gamma\) floors were settled exactly.
- **Orbits and tables.**
  - The 85925 peak was confirmed: 60 digits, delay 7875, between \(85925^{11}\) and \(85925^{12}\).
  - The positive \(34\) cycle \(7,10,14,19,26,35,47,63,21\) was confirmed.
  - All 66 attractor rows were checked against \(D x=Q\) with the §1 numerator, and all 26 peak rows were checked.
  - These checks form one script of 1,161 assertions. It also covers the four depth-28 tree counts, the live digits and finite cover of §5.2 (10 tables), the five controls, the carry-free cycles, the 512-step sparse ray and the modular orders of §§4 and 9.
- **Constants.**
  - Every entry of the §2 table was recomputed, including \(\theta_{3,5}\in(0.0906546876172646,0.0906546876172647)\) and \(1/g=1812.41353094\ldots\).
  - The coincidence \(c_{5,6}=c_{7,9}\) is genuine: \(m/(p-1)=3/2\) for both pairs.
  - Also recomputed: \(r_*\), \(\Lambda\), \(p_0,p_1,p_2,c_{2,3}\), the two \(L^2\) cutoffs, \(C_Y=1/\log(27/16)\), \(EY\), \(EU\), \(\gamma_Y(1/2)=1\), the fair joint dimensions 2 and 3, and the fair residual entropies.
- **Coalescence.** The distribution of \(B\) was enumerated exactly over all residues modulo \(3^{14}\), \(5^{10}\) and \(7^{8}\) for every table and \(h=1,2,3\).
  - Signed \(35\) at odd \(h\) has meeting probability exactly 0.
  - All other cases increase, with \(\sqrt n\Pr(B>n)\) between 2.0 and 3.3 at the last depth. This is pre-asymptotic and not evidence for the rate (`M11`).
- **Local laws.** For \(34\) the exact residue masses are \(1/8,1/2,3/8\). The exact values of \(\int W_n^2\) for \(34\) (\(n\le3\)) and \(35\) (\(n\le2\)), both tables, agree with Stage 1, and growth at the critical \(q=2\) is linear for \(34\).
- **Slices.** An independent enumeration of all words through \(S=24\) reproduces every slice count: 552 rows, 6,072 integers. It also reproduces the 64 correlation integers, all 3,312 mutual-information enclosures, the 16 table entries and the rotation identity.
- **Line-by-line audit.** Two independent hostile sub-audits (Part I; Part II with Part III and the appendices) rederived every proof. Neither found a broken inference in a core argument.
- **Citations.**
  - Checked on source: (GGM) v2 (Def. 1.2 allows composite \(q\); the Thm. 1.3 hypotheses hold for every table; Prop. 4.1 is the stated \(L^1\) bound) and (KK) v1 (Theorem 1.2 hypotheses; exact dimensionality in §1 via Feng).
  - Internal inputs checked for status: (D15) and (D30) are unconditional, and (D23) is re-proved. **(D19) carries an external-review recommendation, and this dossier now inherits it (`E1`).** No input depends on Dossier #7 Theorem B or the basin-density existence result of Dossier #21.

**Absorbed errata.**
- `E1`: the lower halves of Theorem 5.1 (pointwise growth \(\ge\Lambda\) and the record bound \(1/g\)), and the Findings sentence on the \(34\) tree, rest on the information lemma (5.2). That lemma is the colored, prime-power form of Dossier #19 Lemma 19.1, for which external expert review is recommended. Tags, the ledger and the dependency map now say so. The upper half and the dead case are unaffected.
- `E2`: Kittle–Kogler Theorem 1.2 gives the dimension value only. Exact dimensionality, which §§11–12 use, is Feng (2023), as recorded in KK §1.
- `E3`: a non-public Stage-1 file name was replaced by Dossier #19 and its public autopsy, and the renewal locator is Dossier #23 §1. Wave locators were mapped to Dossiers #30 and #32 and to the public autopsies. The replay instructions were made relocatable.
- `E4`: in the consumption step of §5.1, the cost of extending to a non-multiple length is \(r\log(1/\xi_{\min})\), not \(k\log Q_0\). (5.1) is unchanged.
- `E5`: Theorem 4.2 is the multiplier-adic version of Dossier #15 Theorem 15.7. Priority is now credited, and no dependency is added.

**Minor notes.**
- `M1`: the minimal tables are now defined; \((2,3)\) has only table P.
- `M2`: "all twelve tables" is reconciled with the pairs covered by Theorem 4.1, and the GGM version is cited.
- `M3`: the Kittle–Kogler separation constants were loose but valid; they are restated.
- `M4`: the carry-free lists omitted the fixed point \(f=b\).
- `M5`: Theorem 3.1 holds for every prime \(p\ge3\). In the accessibility step, "choose both zeros" is a forced step, and the failure-retry step is terse but correct.
- `M6`: the equality case of Theorem 4.2 was garbled and is rewritten.
- `M7`: the general-bias local-dimension formula needs \(m\) a prime power.
- `M8`: in §7, the negative average log slope holds in each law's own chamber, and the atom argument uses an atom of maximal mass.
- `M9`: \(a,c,h,L,T,W,B,g\) carry several meanings. Bundle file names are Stage-1 names, not repository paths. The Stage-1 manuscript digest uses a parent-relative path.
- `M10`: the joining ledger row omitted the (D30) attribution.
- `M11`: two finite-size observations. The fair-slice correlation RA is still 0.159 at \(S=24\), with \(S\cdot\mathrm{RA}\approx3.8\), consistent with an \(O(1/S)\) fixed-weight effect. The exact merge tails are pre-asymptotic. Neither is used as evidence, which matches the manuscript's own caution.

No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **[H] `Collatz.Conjecture` remains open.**
