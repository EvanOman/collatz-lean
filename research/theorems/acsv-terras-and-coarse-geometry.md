# Stage-2 Certified Permanent-Theory Dossier #50 — ACSV and Irrational-Slope Terras Walks; Coarse Geometry of Fusion Graphs

**Continents 165–166 (Wave 125A; `Tests 194–195`) · The descent circle and the geometry of two dilations**

> **Epistemic status:** **STAGE-2 CERTIFIED WITH ERRATA ABSORBED.** An independent, hostile cross-model referee audited this dossier line by line (Wave 146). The referee replayed the original certificate bundle and found it byte-identical. Every numerical table was then recomputed with independently written exact code, every job capped at 240 MB of virtual memory and 12 s. The audit found **0 fatal errors** and absorbed **2 repairable errata (E1–E2)** and **8 minor notes (M1–M8)**; see §E and the Referee Certification Record. These are paper proofs with exact finite certificates. There is no Lean code. The frozen conjecture `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **open**.
>
> **Conditional component (E2).** The non-rationality of the unmarked inverse-tree series `B_3(z)` (§165.7), and its analogues for `5x+1`, `3x−1` and `3x+5`, need the exact growth rate `|A_k(1)|^{1/k} → 4/3` (respectively `6/5`). The **lower half** of that rate is Dossier #19 Theorem 19.A, which relies on Lemma 19.1, and the repository recommends external expert review of Lemma 19.1. Those statements are therefore marked **conditional on Lemma 19.1**. No other result in this dossier depends on Lemma 19.1.
>
> **Markers:** [P] paper proof given here; [C] exact finite computation; [R: …] cited input; [H] open or unresolved.
>
> **Dependencies:**
> - **(D19)** Dossier #19 ([`extremal-trees-sumsets-and-quadratic-countermodels.md`](extremal-trees-sumsets-and-quadratic-countermodels.md)), Theorem 19.A (extremal tree spectrum). The lower half uses §3.3 → Theorem 19.2 → **Lemma 19.1** (external review recommended); the upper half uses §4. Cited only in §165.7.
> - **(D21)** Dossier #21 ([`rotating-local-limit-and-fusion-graphs.md`](rotating-local-limit-and-fusion-graphs.md)), Theorem 110.1. Cited only in the spectral remark of §166.7.
> - **(BW)** Baker–Wüstholz (1993), as stated in F. Beukers, *Linear forms in logarithms*, Theorem 5.2.3 (printed p. 41). Cited only for the untranslated quadrant in §166.3.
> - **(S)** [`docs/STATUS.md`](../../docs/STATUS.md) Tests 93, 97, 132, 136–137 and the Theorem M rows. Cited descriptively.
> - **Autopsy:** [`wave125a-c165-acsv-terras-and-c166-coarse-geometry.md`](../autopsies/wave125a-c165-acsv-terras-and-c166-coarse-geometry.md).

[P] The principal conclusions are a natural boundary with explicit radial singularities, an elementary support obstruction to any polynomial recurrence, a forced sequence of prime-power poles for the odd-marked inverse tree, and a change from bounded to logarithmic hyperbolicity on adding the odd edges. The integer fusion spaces have asymptotic dimension three, bounded \(L_1\) distortion and Hilbert distortion of order \(\sqrt{\log\log N}\). These results hold unconditionally. The application to the *untranslated* powers grid cites one lower bound on logarithms. The fixed-root unmarked non-rationality result uses the inverse-tree growth theorem of Dossier #19 (Theorem 19.A). Its lower half rests on Lemma 19.1, for which external review is recommended, so that result is **conditional** (E2). The open carry-free bounds are stated in Sections 166.6 and 166.7.

[H] The frozen positive-integer Collatz conjecture remains open. Neither continent passed Gate 0 as a global contradiction engine. In particular I do not decide algebraicity or D-finiteness of the **fixed** inverse series at 1. No inference from a generic formal root to this particular root is used.

**Reading key.** [P] denotes an inline proof, [C] a finite exact computation in the appendix, [R: location] a specific outside input and [H] an unresolved assertion or proposal. Where an argument uses an [R] premise, [P] certifies the deduction only. No Lean file was written. All sizes below count vertices or words, without floating-point tests.

## 0. Gate 0 before analysis

[R: `Collatz/Statement.lean`, definitions `step`, `iter` and `Conjecture`] The frozen odd step is \(3x+1\). [P] We sample just after its first compulsory halving, so
\[
 T_{q,d}x=\begin{cases}x/2&2\mid x,\\(qx+d)/2&2\nmid x.\end{cases}
\]
For \(q=3,d=1\) a skipped point is even and never 1. Reachability of 1 is therefore unchanged. Time, degree, word counts and graph edges in this report refer to the sampled clock. The polynomial control CF1 uses binary encoding with bit \(i\) the coefficient of \(t^i\), even division by \(t\), odd update \(((1+t)f+1)/t\). Successor in the fusion graph always means ordinary integer successor of the label.

### Two proposed contradictions and their failure

[H] **165.** A least member of a bad basin never falls below itself. Try to encode its prefixes as a surviving word and force fewer than one admissible realisation at some horizon. The required margin is a strict count below 1, even after the bits of the starting integer run out. [P] A product below 1 alone does not imply actual descent. The affine term can compensate it, as at \(1\to2\to1\). Even the stronger coefficient-survivor test retains \(1^k\) at every depth. For each fixed odd \(q,d\), every parity prefix of length \(k\) fixes one class modulo \(2^k\). Inductively changing a lift by \(2^k\) changes the endpoint by an odd multiple of 1, toggling the next parity. The identical count series for \(3x+1,3x-1,3x+5\) cannot isolate the exceptional positive lifts. The inverse version would need the *uncovered* count below 1. An exponentially growing generation gives no coverage statement.

[H] **166.** A bad directed component is a candidate for extra ends, a separated region, or a distortion obstruction. One would need an unbounded obstruction on a bad orbit against a uniform bound on the ambient graph. [P] All tails are joined by successor edges. Replacing one fixed odd offset by another costs a bounded horizontal correction, since the two images differ by \(|d-d'|/2\). In a clipped graph, if the alternate image would overflow, first decrease the odd input by a bounded even amount, then correct at both ends. Small labels cost boundedly many successors. This works also for arbitrary bounded offsets with positive integral images, in either direction. Thus all the fixed-\(q\) intrinsic metrics here are uniformly bi-Lipschitz equivalent. The extra edges forget the directed obstruction itself.

[P][C] **Adversaries.** The cycle rows in Appendix A give \(q,d\), start, least positive period, minimum and maximum. Here \(q=0\) denotes replacing the odd numerator by the carry-free polynomial \((1+t)f+b\). Integer witnesses include both minus cycles, 187 for \(+5\), and 13 and 17 for \(5x+1\). CF1 has no such bad orbit. At fixed positive degree a string of odd steps shortens the \(t\)-valuation of \(f+1\) by one on each step, so an even step eventually lowers the degree. Offsets 13, 31 and 35 give the displayed polynomial cycles disjoint from 1. These controls have the same parity lifting proof with \(t\) in place of 2. No claim of an escaping positive integer for the unmodified \(5x+1\) is needed.

[P] **A single sparse escape.** Start above any floor at an odd \(h\). At just the successive points of the ray choose \(d=1\) or 7 so \(3x+d\equiv2\bmod4\). All images are odd and exceed \(3x/2\). Elsewhere use 1. This is a well-defined map with \(O(\log X)\) edits up to \(X\). It preserves the symbolic slope, the metric comparison and every fixed-depth parity density, since at fixed depth only boundedly many inverse branches lead to any edit and the inspected labels are \(O_k(X)\). It need not preserve a pointwise parity bijection. This is a direct control, without assuming additional mixing results about Test 28b.

[P] **Two edits.** Take \(r\equiv1\bmod3\), \(h=(4^r-1)/3,\ b=(4h-1)/3\). Since \(h\equiv r\bmod3\), both are odd integers. For large \(r\), swap the two sampled images \(T(h)=4^r/2,\ T(b)=2h\). This preserves every indegree and creates \(h\leftrightarrow 2h\), since \(T(2h)=h\). For any fixed depth \(k\), choosing \(h>2^k\) preserves the entire inverse tree at 1 to that depth, as the original levels stay below or at \(2^k\) and neither new image enters them. The offset change here is unbounded as \(r\) varies. Still the metrics compare uniformly. The new first edge is a doubling, the new second is simulated in the old graph by \(b\to b-1\to(b-1)/2\to(b-1)/2-1\to h-2\to T(h)-3\) and three successors, and either deleted edge is simulated via the unedited odd neighbour two units below and three successor steps. All these simulations respect clipping when the corresponding edge exists. [C] The replay uses \(r=52\), giving \(h>2^{71}\), and checks the clipped simulation. This construction follows the swap recorded in [R: `docs/STATUS.md`, Test 97].

[P] **Gap ledger and verdict.** (1) Coefficient descent lacks the affine carry and the infinite positive lift. (2) Inverse multiplicities lack a covering inequality at each individual label. (3) Undirected paths lack a justification for following the forward map. The controls above defeat the proposed implications at these lines. There is no winning margin, even arbitrarily far above \(2^{71}\). Both engines stop here. The rest is permanent theory, with the audit in Section M below.

[R: `docs/STATUS.md`, Tests 132, 136–137, 170–189] **Scope relative to the filter.** The growth rate and spectral gap are inputs, and the first-descent envelope is already recorded in Test 136. The results below concern its discontinuous amplitude and boundary singularities, marked inverse poles and metric distortion. In particular the tree arguments do not recompute the electrical and spin quantities of Tests 179 and 183, the arithmetic Dirichlet series of Test 180, or the topology and automorphism invariants of Tests 187 and 189.

## 165. Irrational first descent

### 165.1 Support alone obstructs holonomy

[P] Set \(a=\log_q2\), \(b=1-a\) for \(q=3,5\). Then \(0<a<1\), irrational by unique factorisation. At length \(n\) with \(j\) odd symbols the height is \(j-an\). Let \(c_{n,j}\) count first strict descents and \(c_n=\sum_j c_{n,j}\). The last step is even. Thus the sole possible \(j\) satisfies
\[
 a(n-1)\le j<an,\qquad j=\lfloor an\rfloor,\qquad u_n=\{an\}\le a.
\]
Conversely all \(j\) odd symbols followed by the evens work. Equality \(u_n=a\) occurs just at \(n=1\). The support is
\[
 \{1\}\ \cup\ \{\lceil m/a\rceil:m\ge1\}.
\]
The floor increments at \(n\ge2\) are the active places. The ceiling at \(m=0\) would incorrectly include 0. The density is \(a\) by telescoping. Both the support and its complement meet every infinite arithmetic progression.

[P] **Rotation fact used throughout.** For an irrational \(\alpha\), block averages of \(e^{2\pi i l n\alpha}\) tend to zero for nonzero integral \(l\) by the geometric sum, also on any fixed arithmetic progression. Continuous periodic functions can be uniformly approximated by convolving with \(m^{-1}|\sum_{j=0}^{m-1}e^{2\pi i j x}|^2\). Its integral is 1 and its integral off any neighbourhood of 0 tends to 0 by the same sum. Squeezing interval indicators by continuous ramps, then using step bounds, gives interval frequencies and the average formula for Riemann integrable functions.

[P] **Stride lemma.** No sequence over \(\mathbb C\) with this eventual zero pattern obeys a nonzero eventual polynomial recurrence. Indeed, a recurrence with highest shift \(s\) puts all forward shifts in the span of the first \(s\) shifts over \(\mathbb C(n)\), working modulo finite prefixes. This follows by solving for the last shift and translating the identity. Order zero is impossible. Choose \(h\) with \(0<\{ha\}=\epsilon<\min(a,b)/(s+1)\). Among the shifts \(0,h,\ldots,sh\) there is a dependence with last nonzero coefficient at \(lh\). Infinitely many \(n\) have
\[
 1-l\epsilon < \{na\} < 1-(l-1)\epsilon
\]
if \(l\ge1\). The first \(l\) slots are zeros and the last wraps into the support. The leading rational function cannot vanish infinitely often. If \(l=0\) use any active indices. This proves the claim without a zero-set theorem and without long runs of consecutive zeros.

[P] In a polynomial-coefficient ODE, extraction of coefficients yields just such a recurrence. Along each shift the falling factorials of different derivative orders are independent by degree. A nonzero operator therefore gives a nonzero recurrence. An algebraic series lies in a finite extension of \(\mathbb C(z)\) closed under differentiation by implicit differentiation of the separable minimal polynomial, so its derivatives are dependent. Consequently \(T_q(z)=\sum c_nz^n\) is **neither D-finite, algebraic nor rational**, even over \(\mathbb C(z)\). No arithmetic assertion about its radius is needed.

### 165.2 Factorisation and a uniform endpoint saddle

[P] Define \(F(x,y)=\sum c_{n,j}x^ny^j\), and \(W(O,E)=F(E,O/E)\) for odd and even weights. Write
\[
 L_\pm(x,y)=\sum_{n\ge1}\frac{x^n}{n}
   \sum_{\pm(j-an)>0}\binom nj y^j .
\]
As formal series,
\[
 (1-F)^{-1}=\exp L_-,\qquad
 1-F=(1-x(1+y))\exp L_+ .                         \tag{1}
\]
To see this, split each word at the time of its unique minimum, including time zero. The prefix is uniquely a sequence of first descents between successive strict records. The suffix is a positive meander. Thus \(1/(1-x(1+y))=(1-F)^{-1}M\) where \(M\) counts positive meanders including the empty one. In the logarithm, all nonconstant terms from the first factor have negative terminal height and those from the second have positive height. Separating the two parts proves (1). This proof also works with strict negatives and weak positives at rational slope by using the *first* minimum.

[P] Put
\[
 R=a^a b^b=2^{-H_2(a)},\quad \lambda=\log(a/b),\quad K=(2\pi ab)^{-1/2},
 \quad w_n=c_n a^{\lfloor an\rfloor} b^{n-\lfloor an\rfloor}.
\]
Here \(H_2(a)=-a\log_2 a-b\log_2 b\). Let \(p_m(v)\) be \(\binom mj a^j b^{m-j}\) when \(j=am-v\) is an allowed integer, zero otherwise. At an active \(n\), logarithmic differentiation of (1) in \(x\), and multiplication by the Bernoulli weights, gives exactly
\[
 n w_n=p_n(u_n)-
   \sum_{1\le i<n,\ u_i<u_n} w_i p_{n-i}(u_n-u_i).        \tag{2}
\]
Only the remaining block, not the initial descent, has the strict negative endpoint restriction in the logarithm. In particular \(0\le w_n\le p_n(u_n)/n\). [C] The replay checks the untilted integer version independently of the surviving-prefix DP through 64, including inactive slots and the half-slope tie convention.

[P] **Saddle calculation.** The step polynomial \(b+ae^{it}\) gives
\[
 p_m(v)=\frac1{2\pi}\int_{-\pi}^{\pi}
    [(b+ae^{it})e^{-iat}]^m e^{ivt}\,dt .
\]
This is ordinary coefficient extraction by integrating powers. The squared modulus is \(1-4ab\sin^2(t/2)\), giving a bound \(e^{-cmt^2}\) on the integrand. Near zero the logarithm of the bracket is \(-abt^2/2+O(|t|^3)\) by Taylor expansion. Replacing the integrand by the centred Gaussian on a sufficiently small fixed interval costs at most \(C\int e^{-cmt^2}(m|t|^3+|t|)\,dt=O(m^{-1})\) uniformly for \(|v|\le1\), by interpolation between the exponents. The tails are exponentially small. Squaring the Gaussian integral and integrating in polar coordinates gives \(\sqrt{2\pi/(mab)}\) for the integral before division by \(2\pi\). Hence \(p_m(v)=Km^{-1/2}+O(m^{-1})\) at compatible indices and \(p_m(v)\ll m^{-1/2}\) everywhere.

[P] **Endpoint theorem.** For \(0<u<1\) let
\[
 S(u)=1-\sum_{i:\ u_i<u}w_i,\qquad A(u)=K e^{\lambda u} S(u).
\]
The \(w_i\) sum to 1. Indeed they are disjoint first-passage probabilities. A centred walk of increments \(1-a,-a\) exits \([0,M)\) almost surely, since a block of sufficiently many consecutive zeros forces exit with uniformly positive probability. The stopped expected height is zero by summing mean-zero increments up to a bounded cutoff and taking the limit using the bounded stopped positions. The upper exit has probability at most \(a/(M+a)\), proving the assertion as \(M\to\infty\). Thus \(S=0\) for \(u>a\) and \(S\ge w_1=b\) for \(0<u\le a\).

Uniformly as \(n\to\infty\),
\[
 \boxed{\quad c_{n,j}=\mathbf 1_{j=\lfloor an\rfloor}\,
 R^{-n}n^{-3/2}\big(A(u_n)+O(n^{-1/2})\big).\quad}          \tag{3}
\]
Inactive coefficients are exactly zero. For the proof, \(w_i\ll i^{-3/2}\) by (2). Multiply (2) by \(\sqrt n\). For \(i\le n/2\), replacing the scaled kernel by \(K\) costs \(O(i/n+n^{-1/2})\), summing to \(O(n^{-1/2})\) against \(w_i\). The rest costs \(O(n^{-1}\sum_{j\le n/2}j^{-1/2})\) and the missing probability tail costs \(O(n^{-1/2})\). The remaining factor is \(w_n=c_nR^ne^{-\lambda u_n}\). This also explains why the limiting profile is not continuous. It has jumps at the dense active deficits, with the endpoint convention fixed by (2).

[P] In odd/even coordinates the saddle is \((a,b)\) on \(O+E=1\), with normal proportions \(a:b\). Indeed \(a\log O+b\log(1-O)\) has its unique maximum there by differentiation. Formula (3) is the local asymptotic on the entire occupied strip \(0<ae-bm\le a\) for \(n=m+e,\ j=m\). It includes the first-passage factor missing from a free binomial saddle. For nonzero coordinates the domain of absolute convergence, including its boundary, is
\[
 |x|\,|y|^a\le R,\qquad\text{or}\qquad |O|^a|E|^b\le R .
\]
This follows directly from the bounded deficits, the positive lower bound on the active subsequence and summability of \(n^{-3/2}\). On the coordinate axes only finitely many terms remain. In particular the exact univariate radius is \(R\) for **both** signs of \(\lambda\).

### 165.3 Every circle is a natural boundary

[P] Fix any complex \(y\ne0\) and a logarithm \(Y\) of \(y\). Set \(f(t)=F(R e^{-aY}t,y)\) and \(\mu=\lambda-Y\). Its coefficients are \(n^{-3/2}(K e^{\mu u_n}S(u_n)+O_y(n^{-1/2}))\). With \(t_l=e^{-2\pi i l a}\) the Fourier mean of the leading profile at frequency \(l\) is
\[
 C_l=K\int_0^1 e^{s u} S(u)\,du
 =K\begin{cases}
 (f(t_l)-1)/s & s=\mu-2\pi i l\ne0,\\
 \sum_i w_i u_i & s=0 .
 \end{cases}                                                     \tag{4}
\]
This follows by summing the integrals up to \(u_i\) with weights \(w_i\). Absolute convergence permits the interchange. The profile is Riemann integrable by uniform approximation with finite step sums times an exponential.

[P] In fact **at most one frequency vanishes, and none vanishes for positive real marks**. For \(\Re\mu<0\) the sum defining \(f(t_l)\) has modulus strictly below 1. At \(\Re\mu=0\) equality to 1 would require \(e^{s u_i}=1\) on the dense active set, forcing \(s=0\). For \(\Re\mu>0\), \(L_+\) converges absolutely at the evaluation point, since at each length the binomial weights above the barrier are bounded by \(O(n^{-1/2})\) times a decaying geometric series in the excess. Use the second identity of (1) by radial limits. The only possible zero is in the linear factor. In fact \(x(1+y)=b e^{as}+a e^{-bs}\) at the marked point. If this were 1, the equality would be
\[
 b+a e^{-s}=e^{-as}.
\]
Here one must check the complex phases, since a triangle bound alone does not rule out equality when \(\Re s>0\).
For fixed \(y\) there is at most one such \(l\), since \(x=R e^{-aY}t_l\) takes distinct values. For positive \(y\), take \(Y\) real. Then \(|x(1+y)|=b e^{a\mu}+a e^{-b\mu}>1\) by strict convexity in the remaining case.

[P] Rotation averaging and (3) now give the precise radial limits
\[
 \lim_{\rho\uparrow1}\sqrt{1-\rho}\,(\rho t_l) f'(\rho t_l)
       =\sqrt{\pi}\,C_l,\qquad
 f(t_l)-f(\rho t_l)=2\sqrt{\pi}\,C_l\sqrt{1-\rho}+o(\sqrt{1-\rho}).
\]
Indeed the centred sequence has partial sums \(o(n)\). Summation by parts against the decreasing weights \(\rho^n/\sqrt n\) makes its contribution \(o(\sum\rho^n/\sqrt n)\) by bounding late partial sums by \(\epsilon n\). The latter sum is asymptotic to \(\sqrt{\pi/(1-\rho)}\) by integral comparison with \(e^{-x|\log\rho|}/\sqrt x\). The coefficient error contributes only \(O(\log(1/(1-\rho)))\) to the derivative. Integrate radially for the second formula. Dense derivative blowups rule out continuation across every arc, even though the boundary values are continuous. This is a radial law, not an assertion of isolated Puiseux germs.

[P] The same stride argument proves non-holonomy for \(F\) as a multivariate series. Finite derivative span would give a nonzero equation in the length variable over \(\mathbb C(x,y)\), contrary to specialisation at any nonzero mark avoiding the finitely many degeneracies. For \(W\) restrict to \((O,E)=(yx,x)\). This is a monomial substitution with \(W(yx,x)=F(x,y)\), and D-finiteness is preserved under algebraic substitution (Lipshitz, 1989) (M3). Thus every nonzero boundary point in either coordinate system is singular for the joint series, by restriction to its radial line.

### 165.4 The two carry-free comparisons

[P][C] In the **stipulated slope \(1/2\) model**, a first descent consists of a nonnegative bridge followed by one even step. Decomposing a nonempty bridge at its first return gives \(C(s)=1+s C(s)^2\), where \(s\) counts pairs. Reflection up to the first negative point bijects bad bridges of length \(2j\) with words having \(j+1\) upward steps. Thus
\[
 F_{1/2}(x,y)=x C(x^2y),\qquad c_{2j+1}=\binom{2j}j/(j+1),\qquad c_{2j}=0.
\]
This has radius \(1/2\) at \(y=1\) from the square root in the quadratic solution, and is algebraic and non-rational since \(1-4s\) has a simple zero. These are the degree increments for a **quadratic** odd multiplier over the function field, for example \(1+t+t^2\) with constant offset 1.

[P] In **CF1 itself** the odd multiplier has degree **one**. Its sampled linear coefficient changes degree by 0 on odd and \(-1\) on even. The actual coefficient test gives \(1^{n-1}0\) alone at every \(n\), hence \(x/(1-xy)\), also realised at positive starting degrees large enough for the word. Ties cannot be silently replaced by strict inequalities. The two controls have distinct laws. The inverse and graph computations below use CF1.

### 165.5 Inverse trees, residue averages and pointwise information

[P] Use \(A_k(y)=\{x>0:T^kx=y\}\), \(B_y(z)=\sum|A_k(y)|z^k\) for a variable target. Reserve the standalone symbol \(B_3\) for the canonical \(q=3,d=1,y=1\) series. Each level counts distinct starting labels, since their forward paths are deterministic. **First-hit** levels exclude earlier visits to the root, the time-zero visit included. So the root itself is not counted again at depth \(p\) (M7). If its least period is \(p\) their series is \((1-z^p)B_y\), by the unique decomposition into first hit and complete returns. These conventions also explain which loop must be cut to get a tree. At \(y=1\) the respective periods are \(2,1,3,5,1\) in the appendix order.

[P] Mark inverse odd steps by \(v\). Write \(E(y)=2y,\ O(y)=(2y-d)/q\). The pointwise recurrence is
\[
 B_y(z,v)=1+z B_{E(y)}(z,v)+vz\,\mathbf1_{2y\equiv d\bmod q,\ 2y>d}\,B_{O(y)}(z,v).       \tag{5}
\]
Terms with failed tests are omitted. On \(\mathbb Z_q\) omit positivity to define the formal series \(U_y\). For \(d=\pm1\) formal and positive agree at positive integers for these \(q\). For \(q=3,d=5\), only \(y=1\) can send a positive branch negative, to \(-1\), and negative branches stay negative. Split a formal word at its first illegal step. That step is the odd step \(1\to-1\), and it can only be taken from the label 1. Its prefix is therefore a positive return word from 1 to 1. Such words are exactly the repetitions of the inverse cycle \(1\leftarrow2\leftarrow4\leftarrow1\), each with one odd step. Hence
\[
 U_1(z,v)=B_1(z,v)+\frac{vz\,U_{-1}(z,v)}{1-vz^3}
\]
**(E1;** an earlier draft displayed \(B_1(1+vzU_{-1})\), which already fails at \([z^2v^1]\). The corrected identity is verified coefficientwise through \(z^{26}\)). In CF1 replace \(E,O\) by \(ty,(ty+1)/(1+t)\) with the odd branch present precisely at \(y(1)=1\). For integers a nonunit has only even descendants. For CF1 a nonunit at \(1+t\) behaves the same. Counting the last inverse step gives
\[
 (1-z)B_y(z,1)=1+z\sum_{k\ge0}z^k
     \#\{x\in A_k(y):O(x)\text{ permitted}\}.
\]
The last count equals the unit count in CF1, whereas integer maps require a particular admissible residue. The appendix includes the coefficients of \(V_y(z)=\sum_k z^k\#\{x\in A_k(y):x\text{ is a unit}\}\) separately.

[P] **Exact cylinder disintegration.** Consider a formal inverse word of length \(k\) with odd positions \(1\le i_1<\cdots<i_m\le k\). Its endpoint is
\[
 q^{-m}\left(2^k y-d\sum_{l=1}^m 2^{k-i_l}q^{l-1}\right).
\]
Thus the entire path is legal iff \(y\equiv d\sum_l2^{-i_l}q^{l-1}\pmod {q^m}\), by reduction at every shorter prefix. For \(m>0\) this is a unit cylinder. Consequently at Haar measure (uniform compatible digits)
\[
 \mathbb E U_y(z,v)=\frac1{1-z(1+v/q)},\quad
 \mathbb E_{\rm unit} U_y(z,v)=
 \frac q{q-1}\frac1{1-z(1+v/q)}-\frac1{q-1}\frac1{1-z}.
\]
For the cylinder \(s\bmod q^r\), define \(B_{q,r,s}\) to be the conditional mean of \(U_y\). At \(r=0\) use the first formula. For \(r>0\) use (5) without positivity, keeping \(r\) on the even child and replacing it by \(r-1\) on the odd child, with the displayed residue updates. The finitely many even transitions at level \(r\) permute the states, so summing along their cycles gives denominators \(1-z^l\) and rational functions by induction. Pointwise coefficients stabilise for \(r\ge k\). **Every finite-resolution average is rational.** The unaveraged series need not be. If instead residues mark the *terminal labels*, a fixed word contributes its monomial to the bin given by the endpoint formula, using \(y\bmod q^{m+r}\) for terminal precision \(r\). This describes both residue conventions without assuming a finite-memory pointwise process.

[P] **A generic unit has no D-finite series.** For any fixed \(q,d\) here, \(y\mapsto U_y(z,1)\) is continuous coefficient by coefficient and is constant on no open set of units. To prove the second assertion let \(y_*=d/(2-q)\), the fixed point of \(O\). The values \(2^{-a'}y_*\), \(a'\ge0\), meet every unit cylinder. Indeed 2 has orders 2 and 4 modulo 3 and 5, respectively, and \(2^{q-1}-1\) has valuation 1 in each case. Raising \(1+q^j u\) to the \(q\)-th power raises that valuation by exactly one by binomial expansion. The resulting orders exhaust the units at all powers.

Fix such a \(y_0\) inside the cylinder. There is an infinite legal path with finitely many evens, by doubling to \(y_*\) and then using odds forever. Let \(e\) be the minimal total number of evens among such paths. For sufficiently large \(k\), no length \(k\) legal path has fewer than \(e\) evens, by extracting nested infinite subsequences of prefixes otherwise. At exactly \(e\) evens, at least one word is legal. Perturb \(y_0\) to \(y_0+q^{k-e-1}\). All words with more than \(e\) evens have unchanged legality. Those with exactly \(e\) that were legal become illegal. **No new words with at most \(e\) evens can enter for arbitrarily large \(k\).** Otherwise take a subsequence of new words converging on prefixes. The limiting path is legal at \(y_0\), has at most \(e\) evens and so uses all \(e\) in a finite prefix. Eventually the entire new word consists of that prefix and a tail of odds. It was already legal at \(y_0\), a contradiction. Thus the total count changes inside the cylinder.

A complex polynomial recurrence for an integer sequence can be taken rational by taking a rational basis of the finite-dimensional span of its rational constraint rows. There are only countably many such recurrences and finite initial integer segments determining their solutions beyond the last exceptional index. Each corresponding fibre is closed with empty interior. Avoiding them successively inside any given cylinder by nested subcylinders of increasing precision constructs a unit outside all fibres, and shows the exceptions are meagre. This is a category statement, **not** a probability-one statement. It also rules out a common finite-order polynomial recurrence for all positive unit targets for \(d=1\), by density and coefficient continuity for a common fixed starting index.

### 165.6 A pole at every prime-power order in the marked inverse tree

[P] **Theorem.** For any formal unit \(y\), \(m\ge1\), \(q=3,5\) and the offsets under consideration, put \(h_m=(q-1)q^{m-1}\). Then
\[
 f_m(y,z)=[v^m]U_y(z,v)=
 \frac{P_{m,y}(z)}{(1-z)^m(1-z^{h_m})},
 \qquad P_{m,y}\in\mathbb Z[z],\quad
 \deg P_{m,y}<m+h_m,\quad P_{m,y}(1)=1.                   \tag{5a}
\]
In particular **every nontrivial prime-power root of unity of order dividing \(h_m\) is a simple pole**. The marked series is non-D-finite in either variable over the rational function field of the other, even at the specific integer root 1. The latter conclusion also holds for each of the four positive inverse trees at 1, including \(+5\), and for the corresponding first-hit series.

[P] **Proof of the denominator.** For functions of the root define \(Sg(y)=g(2y)\) and \(Jg(y)=\mathbf1_{2y\equiv d\bmod q}g((2y-d)/q)\), with omitted invalid terms. Thus
\[
 f_0=(1-z)^{-1},\qquad f_m=z(I-zS)^{-1}J f_{m-1}.
\]
Here \(f_m\) depends only on \(y\bmod q^m\), and for \(m\ge1\) is supported on units. Use normalised averages on the units. Separate constants there from \(W_1\), the zero-mean functions of the residue mod \(q\), and \(W_r\) for \(r\ge2\), the functions mod \(q^r\) summing to zero over each set of lifts from \(q^{r-1}\). These give the whole finite space by successive conditional averaging. Extend by zero off the units. Each \(W_r\) is preserved by \(S\). Crucially,
\[
                         JW_r\subset W_{r+1}.
\]
Indeed on an eligible parent cylinder its \(q\) lifts send the child through all lifts of its lower residue, including all residues at the first level. On an ineligible one all contributions vanish. The unit constant instead maps to a function of precision 2 with unit mean \(1/q\). This follows by counting unit children among the eligible lifts. The exceptional initial \(J1\), using the constant on *all* roots, has precision 1 and unit mean \(1/(q-1)\).

On precision \(r\) units the permutation by 2 is a single cycle of length \(h_r\) by the order proof above. Its eigenvectors are the geometric progressions around this cycle, a basis by the finite geometric sum. On \(W_1\) the eigenvalues are the nontrivial \(h_1\)-st roots. At higher precision they are the \(h_r\)-th roots which are not \(h_{r-1}\)-st roots, since the latter give exactly functions factoring through the lower cycle. The nonconstant sets of eigenvalues at different levels are therefore disjoint. In a product of resolvents any nonconstant component, once generated, moves up one precision at each subsequent \(J\). Thus each nontrivial pole is simple, dividing \(1-z^{h_m}\), and no nonconstant component can return to the constant. The unit constant component is exactly
\[
 \frac{z^m}{(q-1)q^{m-1}(1-z)^{m+1}} .
\]
All other terms have at most \(m\) factors singular at 1, because at least one of the \(m\) resolvents acts on a nonconstant part. This proves the common denominator and \(P_{m,y}(1)=1\) at every unit. At infinity each \(z(I-zS)^{-1}\) is bounded on the relevant finite space since \(S\) is invertible. Hence \(f_m=O(1/z)\). Multiplication by the displayed integer denominator preserves integral Taylor coefficients, proving (5a).

[P] For a prime \(p\), the polynomial \(\Phi_{p^a}(z)=\sum_{j=0}^{p-1}z^{jp^{a-1}}\) is irreducible over \(\mathbb Q\). After translation by 1 it is a monomial modulo \(p\) by the binomial theorem, with constant \(p\). A monic factorisation would have integral coefficients and force both nonconstant factors to have constant divisible by \(p\), impossible. For the integrality assertion, clear denominators and primitive contents, observing that products of primitive integer polynomials are primitive by reduction at each prime. Thus cancellation at any primitive \(p^a\)-th root would force \(p\mid P_{m,y}(1)\), a contradiction.

[P] The new poles at primitive roots of order \(q^{m-1}\), \(m\ge2\), occur in no previous row. For the positive \(+5\) series, the correction \(vzU_{-1}/(1-vz^3)\) in 165.5 (E1) has row \(m\) built only from lower rows. Explicitly, the correction is \(z\sum_{i=0}^{m-1}z^{3i} f_{m-1-i}(-1,z)\). Its denominators \((1-z)^{m'}(1-z^{h_{m'}})\), \(m'<m\), contain no primitive \(q^{m-1}\)-st root of unity, so the new poles survive unchanged. Since its pole order at 1 is at most \(m\), the positive row also satisfies \(P'_{m}(1)=1\). Removing the root loop multiplies by \(1-z^p v^a\), with \(a\ge1\) odd steps per return, again affecting only lower rows.

An equation in \(z\), cleared of denominators and stripped of the lowest power of \(v\), would impose the same nonzero differential operator on each row with forcing from lower rows only. At a new pole avoiding its leading polynomial the highest derivative has strictly highest pole order, impossible. An equation in \(v\) gives a polynomial recurrence in \(m\) with coefficients polynomial in \(z\). Its last coefficient has bounded \(z\)-degree and is nonzero for all sufficiently large \(m\), so cannot kill the unbounded number of new poles. This proves both claims. [C] The finite resolvent check in Appendix B tests (5a) over all four formal controls.

[P] **Specialisation outside the algebraic numbers.** For each transcendental mark \(v_0\) the corresponding length series is still non-D-finite. A putative recurrence of fixed order, degree and starting index would make every full-column minor of its coefficient system vanish at \(v_0\). The entries are integer polynomials in the mark, so those minors would vanish identically. The row space over \(\mathbb Q(v)\) would then have deficient rank, giving a forbidden recurrence over that field. In this argument a recurrence implies a differential equation by summing it against powers of \(z\), replacing multiplication by the index by \(z\,d/dz\), clearing the finitely many negative powers, and differentiating away the finite initial polynomial. The highest-shift terms cannot all cancel since distinct shifts send a monomial to distinct degrees.

[P] There is also an elementary obstruction for the endpoint-marked series \(\sum_{k\ge0}z^k\sum_{x\in A_k(1)}u^x\). The unique largest endpoint is \(2^k\) by repeated doubling, since an odd inverse is strictly smaller than doubling. For CF1 an odd inverse has degree equal to the input polynomial degree, whereas doubling raises degree. Hence the coefficient polynomials have degrees \(2^k\). In any polynomial recurrence in \(k,u\) the last nonzero shift eventually has strictly largest degree in \(u\), precluding cancellation. These marked-series arguments do not extend automatically to evaluation at mark 1.

### 165.7 What the root growth theorem actually buys

[R: [`docs/STATUS.md`](../../docs/STATUS.md), Test 132; Dossier #19, Theorem 19.A. Its **lower half** uses §3.3 → Theorem 19.2 → **Lemma 19.1**, for which external expert review is recommended (E2).] The quoted input for the canonical root is \(|A_k(1)|^{1/k}\to4/3\). Only the upper half is independent of Lemma 19.1. The recorded uniform unit spectrum at \(v=1\) gives the formal rates \(1+1/q\) for \(q=3,5\). [P] For \(+5\) an upper bound follows by inclusion. For a lower bound take an even path to a unit \(2^j>1\) whose positive subtree avoids 1 when read backwards. Such a target is outside the forward cycle \(1,4,2\) for \(j\ge3\), so the formal and positive subtrees there coincide. For \(-1\) and \(5x+1\) equality with the formal count is immediate.

[P, conditional on Lemma 19.1 via Theorem 19.A] Using this growth input, \(B_3\) has radius \(3/4\) and is **not rational**. The exact radius is needed. The unconditional upper bound \(4/3\) together with a lower bound \(>1\) would not suffice, since Perron numbers (for example the plastic number \(1.3247\ldots\)) lie below \(4/3\). For nonnegative coefficients of radius \(r\), analyticity at \(r\) would imply that all derivatives at \(r\) are their nonnegative termwise sums by increasing real limits. Summing the Taylor expansion a little to the right and rearranging would give convergence beyond \(r\). Thus \(r\) is singular. If an integer series is rational, its sequence of coefficients has finite-dimensional rational shift span (clear the denominator and include the finite transient). The subgroup generated over \(\mathbb Z\) by all shifts embeds by finitely many separating coordinates in \(\mathbb Z^m\). It has an integral basis by induction on \(m\), projecting to one coordinate and adjoining a generator of the image to a basis of the kernel. Shift therefore acts by an integer matrix \(M\). Evaluation at coordinate zero of \((I-zM)^{-1}\) applied to the original sequence represents the series. Every reciprocal pole is an algebraic integer. A rational root of a monic integral polynomial is integral by clearing denominators. This excludes \(4/3\), and likewise \(6/5\). First-hit series have the same non-rationality and radius since the return factor is nonzero inside the unit circle.

[P] **Why the same argument cannot prove transcendence.** Here is even a positive-integer algebraic example of radius \(3/4\). For \(m=64\) set \(c=(m-1)^{m-1}/m^m\). Write \(c=(3/4)^{126}P(3/4)\) for a polynomial with nonnegative integer coefficients. Indeed the quotient is \(7^{63}/2^{132}\), larger than 12. Repeatedly subtract a digit in \(\{0,1,2\}\) congruent to the current dyadic rational modulo 3 and multiply by \(4/3\). The denominator loses at least two binary powers until integral and the value stays above 12. Use the final integer as last digit. Now \(Y=1+z^{126}P(z)Y^{64}\) has nonnegative integer coefficients by iteration. For real \(z\le3/4,\ z\ge0\), iteration from 1 is bounded by \(64/63\) since this is the double root at the endpoint. At \(3/4\) the limit is that root by maximising \((Y-1)/Y^{64}\), and the derivative equation is impossible there for an analytic solution, since the derivative of \(z^{126}P(z)\) is positive. Adding \(1/(1-z)\) makes every coefficient positive. The reciprocal-radius obstruction is genuinely specific to rational functions.

[C] Appendix B excludes the displayed small polynomial recurrences **starting at 0** and algebraic equations of bidegree at most \((6,6)\) for the actual \(B_3\). [H] Arbitrary degrees and late recurrences remain outside the certificate. The residual-unit theorem above cannot remove this qualification at the arithmetic root.

## 166. Coarse geometry with and without a second dilation

### 166.1 Metrics and a distance formula

[P] Work with undirected simple graphs on positive labels. \(D\) has successor and doubling edges. \(G\) adds the sampled odd edges. Subscript \(N\) means the induced graph on \([1,N]\) with its **intrinsic** metric. Hyperbolicity is the vertex four-point constant, half the largest difference between the largest and second largest of the three sums of opposite distances. Write \(X\asymp Y\) for positive two-sided constant bounds, allowing constants depending on the fixed rule. All logarithms of heights in this part use base 2.

[P] For the integer rules one can replace the odd edges by \(x\leftrightarrow qx\) with bounded distortion. From an odd \(x\) use the odd edge, double, and correct by \(|d|\). For even \(x\) first go to \(x-1\) and correct the additional \(q\). At the top choose an odd input a bounded distance **below** \(x\) to avoid overshooting, as in Gate 0. Conversely to reach \((qx+d)/2\) from odd \(x\) use \(x'=\lfloor x/2\rfloor\), multiply by \(q\) and correct by a bounded number. Decrease \(x'\) boundedly if needed and handle small inputs by successors. In particular no one-edge tripling at even vertices is assumed.

[P] Put \(h_x=\log_2 x,\ \theta_x=h_x\bmod1,\ \beta=\log_2 q,\ H=\min(h_x,h_y)\). With \(\|\cdot\|\) distance to the nearest integer, define
\[
 L(x,y)=|h_x-h_y|+
 \min_{j\in\mathbb Z}\left(|j|+
 \log_2(1+2^H\|\theta_x-\theta_y-j\beta\|)\right).           \tag{6}
\]
Use only \(j=0\) for \(D\). Then \(1+d(x,y)\asymp 1+L(x,y)\), uniformly in every clipping including infinity.

For the lower estimate take a path of length \(l\) in the replacement graph. Heights stay above \(H-Cl\). The net number of \(q\)-moves is at most \(l\) in modulus. Successors perturb log height in total by at most \(Cl2^{Cl-H}\) by the derivative of the logarithm, while doubling is invisible modulo 1. This proves \(L\ll l\) for \(l\ge1\).

For the reverse estimate take the minimising \(j\) and integer \(i\) with \(h_x-h_y=i+j\beta+\epsilon,\ |\epsilon|\le1/2\). We have \(|i|\le1+|h_x-h_y|+\beta|j|\). Divide the corresponding larger factors out on their respective sides, using floors, so the real quotients have logarithms differing by \(\epsilon\) and are both \(\le2^{H+1/2}\) (M6). Successive floors equal flooring the whole quotient, and a division by \(p=2,q\) costs at most \(p\) using successors down to a multiple. If either quotient is less than 1, both original heights are \(O(1+|i|+|j|)\) and one can route via 1. Otherwise the resulting integers differ by \(O(1+2^H|\epsilon|)\). Two integers at distance \(s\) can be connected for \(O(1+\log(1+s))\) by flooring both through enough halvings to be neighbours and reversing. The path stays within the endpoint maximum. This proves (6). In particular clipping does not produce an unbounded distortion of the ambient distance.

[P] **Dyadic model.** Send \(x\) to polar radius \(\log x\) (natural logarithm), angle \(2\pi\theta_x\) in the curvature \(-1\) plane. For polar points \((r,\phi),(s,\psi)\) the metric is given by
\[
 \cosh d=\cosh(r-s)+2\sinh r\sinh s\sin^2((\phi-\psi)/2).
\]
For example, take the hyperboloid coordinates \((\cosh r,\sinh r\cos\phi,\sinh r\sin\phi)\) with distance defined by the inverse hyperbolic cosine of the Lorentz product. This gives the formula by expansion. For \(\min(r,s)\ge1\) its right side is comparable to \(e^{|r-s|}(1+e^{2\min(r,s)}\|\frac{\phi-\psi}{2\pi}\|^2)\), and for smaller radius the angular contribution changes distance by at most 2 by routing through the centre. Taking logs gives (6) up to constants. For any target angle choose \(x\) by rounding \(2^{k+\theta}\) in its octave, with \(k\) the integer part of target radius divided by \(\log 2\). Angular error is \(O(2^{-k})\) and radial error is bounded, giving coarse surjectivity. The model is the **whole hyperbolic plane** in its upper-half-plane realisation. A single horoball would misdescribe the joined ends of successive octaves.

### 166.2 A direct uniform hyperbolicity proof for the dyadic graph

[P] Here are details to avoid using a quasi-isometry invariance theorem as a black box. Regard edges as unit intervals. For even \(n\), \(D_n\) is isometric in \(D_{n+2}\). The only possible excursion through the added pair connects \(n\) to \(n/2+1\) in three edges, replaceable via \(n/2\) in two. Thus even prefixes are isometric in \(D\), and odd prefixes attach one leaf, which does not increase the four-point constant (erase the pendant length in each sum).

[P] For completeness the following elementary stability argument works for the polar comparison. In the hyperboloid model a line is the intersection with a timelike two-plane through the origin. Orthogonal spatial rotations and the linear maps with \(2\times2\) block \(\left(\begin{smallmatrix}\cosh u&\sinh u\\\sinh u&\cosh u\end{smallmatrix}\right)\) on a time-space pair preserve the product, take any point to the origin and straighten any line through it. Along such a line distance is parameter difference. Differentiating the hyperboloid parametrisation at radius zero and translating by these maps gives the length element induced by the negative Lorentz product on tangent vectors. In polar coordinates this is \(dr^2+\sinh^2 r\,d\phi^2\), so radial segments minimise length and realise the distance formula. Relative to a straightened line the parametrisation
\((\cosh v\cosh u,\cosh v\sinh u,\sinh v)\)
gives \(dv^2+\cosh^2 v\,du^2\). Projection to the line is at \(u\), with distance \(|v|\), by taking the product with points of the line.

Join images of consecutive vertices of a graph geodesic by plane segments. For a constant \(K\ge1\) every subarc has length at most \(K(d_{\rm plane}+1)\) between its endpoints, by bounded edge lengths and (6), rounding to vertices. Take the complete line through the two endpoints, and \(R_0\) with \(\cosh R_0>2K\). On any component outside the \(R_0\)-tube, of length \(l\), the endpoint projections differ by at most \(l/\cosh R_0\). Hence \(l\le K(2R_0+1+l/\cosh R_0)\). This bounds the entire path's distance to the line by a constant \(C\). Projection covers the endpoint interval, and an overshoot of either end is bounded since the excursion starting and ending with the same projection has length at most \(K(2C+1)\). Thus the image and the plane segment are a bounded Hausdorff distance apart. Coincident endpoints are immediate from the subarc bound.

Plane triangles are uniformly thin. With sides \(A,B\) incident to a vertex, opposite side \(C'\) and angle \(\gamma\), compare points at distance \(t\le (A+B-C')/2\) from that vertex on the two sides. For \(t\le1\) their distance is at most 2. Otherwise the cosine formula bounds \(\sin^2(\gamma/2)\ll e^{C'-A-B}\), so \(\cosh\) of their distance is at most \(1+O(e^{2t+C'-A-B})=O(1)\). The two comparison lengths at the ends of a side sum to that side. Stability and (6) transfer thinness to graph triangles with a uniform constant \(D_0\), increasing it to cover edge interiors.

Finally let \((x|y)_o=(d(o,x)+d(o,y)-d(x,y))/2\). Every point of \([x,y]\) is at distance at least \((x|y)_o\) from \(o\) by triangle inequalities. At distance \(t<\min((x|y)_o,(y|z)_o)-D_0\) along \([o,y]\), thinness therefore puts the point within \(D_0\) of both \([o,x]\) and \([o,z]\). Matching equal distances to \(o\) costs at most another \(D_0\) each. Routing between \(x,z\) via these points gives \((x|z)_o\ge t-2D_0\). Taking limits (using nonnegativity for small products) gives the four-point bound \(3D_0\) by expanding products. This proves uniform hyperbolicity without using the finite census.

### 166.3 The flat survives shortcuts

[P] **Large boxes without Diophantine estimates.** For \(0\le i,j\le l\) use
\[
 x_{ij}=2^{K l+i}q^j .
\]
Edges of the parameter square cost boundedly. For any integers \(m\ne0\),
\[
 \|m\beta\|\ge c_q 2^{-C_q|m|}                              \tag{7}
\]
by comparing distinct integers \(q^{|m|}\) and the nearest power of 2 on the log scale and using the mean value theorem. In (6) a trial exponent with modulus \(>2l\) already pays the desired distance up to constants. Otherwise the angular mismatch is either zero, forcing the true difference of the \(j\)'s, or bounded below by (7) with \(|m|\le3l\). For large fixed \(K\) the latter costs \(\gtrsim l\). In the former case the height term and exponent together dominate the sum of both index differences up to constants. Absorb additive constants by distinctness. Thus the boxes are uniformly bi-Lipschitz in every containing prefix.

[R: Baker–Wüstholz (1993), as stated in F. Beukers, [Linear forms in logarithms, Theorem 5.2.3](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2) (printed p. 41, page 2 of the 6-page excerpt) (M2)] For fixed positive algebraic bases 2 and \(q\), a nonzero integer linear form in their real logarithms has modulus at least \(c(2+\max |b_i|)^{-C}\). The bases are rational, the exponents here are \(m\) and the negative nearest integer to \(m\beta\), the latter \(O_q(|m|)\). Nonvanishing follows from unique factorisation.

[P] Applying this input only to the unshifted assertion, the **entire** quadrant \(2^i q^j,\ i,j\ge0\) is uniformly bi-Lipschitz with the lattice metric. If index distance is \(l\), either the height difference is \(\gtrsim l\) or the smaller height is \(\gtrsim l\) since the sum of heights is at least \(l\). In the latter case repeat the proof with a polynomial lower bound in place of (7), losing only \(O(\log(2+l))\) inside the logarithmic cost. The finitely many small values of \(l\) use distinctness. This is a quadrant and hence gives arbitrarily large squares, not by itself a parametrisation of a full two-sided plane.

[P] **Four-point amplification.** A uniformly bi-Lipschitz lattice square of side \(l\) forces \(\delta\gtrsim l\). Here is a quantitative proof avoiding a logarithmic loss. On opposite corners \(x,z\) choose a graph geodesic midpoint vertex \(o\) to within one. Then \((x|z)_o=0\). At least one of the two perimeter arcs between them stays at distance \(\ge c l\) from \(o\) for large \(l\). Otherwise points of the two arcs close to \(o\) are within \(O(c l)\) in the square. Opposite sides are impossible and adjacent sides force them within \(O(c l)\) of the same endpoint, contradicting the midpoint distance for small \(c\). Subdivide the far arc into a bounded number \(J\) of pieces of image endpoint distance at most \(cl\) by taking parameter steps of a sufficiently small fixed fraction of \(l\). Consecutive products at \(o\) are at least \(cl/2\). The four-point inequality \((u|w)_o\ge\min((u|v)_o,(v|w)_o)-\delta\) iterated along the chain gives \(0\ge cl/2-(J-1)\delta\).

[P] Taking \(l\) a small multiple of \(\log N\) in the translated boxes, and using the diameter bound from halving, proves for **each integer rule**
\[
 \delta(G_N^+)=\Theta(\log N),\qquad \delta(G_\infty^+)=\infty .
\]
No external logarithm estimate enters these conclusions. [C] Appendix B tests the unshifted grids directly, and Appendix C gives all finite-prefix changes for \(3x+1\) and the dyadic baseline.

### 166.4 Ends, balls and the inverse-tree contrast

[P] Removing any finite set from a fusion graph, including CF1 or \(D\), leaves all sufficiently large labels connected by successors. There is exactly one infinite component and hence one end. Uniformly in the centre of each infinite graph, for integral \(r\ge1\),
\[
 2^{\lfloor r/2\rfloor}\le |B(x,r)|\le 1+5(4^r-1)/3 .
\]
The lower bound appends arbitrary bits by doubling and optionally adding 1. The upper bound counts nonbacktracking paths, since there are at most two successors in the undirected line, one forward image and two inverse images. In prefixes the same lower construction works if the entire appended block fits. Halving and bounded degree give diameter and mean pair distance \(\Theta(\log N)\), since balls of a sufficiently small multiple of \(\log N\) have size \(o(N)\). These are exponential order bounds, not a common numerical growth base asserted for all maps.

[P] **An exact dyadic base.** If \(w(n)\) is the minimum number of signed powers of 2 summing to \(n\), pairing equal powers and cancelling opposite ones gives
\(w(2n)=w(n),\ w(2n+1)=1+\min(w(n),w(n+1))\).
Neighbouring weights differ by at most one, so an odd argument can always round toward the even quotient. This gives the unique nonadjacent signed expansion (the low digit is forced modulo 4, with \(1\) terminating). Its highest exponent \(h\) satisfies \(\log_2 n=h+O(1)\) since the lower separated terms have total at most \(2^h/3\). Doublings and signed successors read the expansion at cost \(h+w(n)-1\), staying positive. Conversely a path with \(s\) successor moves and \(d\) doubling moves gives a signed representation with at most \(s+1\) terms, possibly initially with negative exponents. Pairing and cancelling below exponent zero removes all fractional terms by integrality. Also \(n\le (s+1)2^d\). Hence \(h+w(n)\le r+O(\log(2+r))\) on the radius \(r\) ball at 1. Nonadjacent digit strings with leading \(+1\) have optional final forced zero after a nonzero digit, with the remaining free part tiled by zero of cost 1 and signed nonzero followed by zero of cost 3, up to bounded initial and terminal costs. More explicitly, append a zero after the entire string, then the unique tiling starts with \(+1,0\). The total cost is \(h+2+w(n)\). The free part counts satisfy \(a_t=a_{t-1}+2a_{t-3}\), \(a_0=a_1=a_2=1\), so \(a_t\asymp \rho^t\) by induction with \(\rho^3=\rho^2+2,\ \rho>1\). This proves \(\lim |B_D(x,r)|^{1/r}=\rho\) for every fixed \(x\), by shifting the radius a fixed distance.

[P] **Trees.** Remove the returning edge to 1 in the inverse unfolding to get the first-hit tree. In an integer tree every unit \(y\) has an all-even continuation and, within bounded depth, a second continuation to a unit. Indeed choose \(i\ge0\) with \(2^{i+1}y\equiv d\bmod q\) but not modulo \(q^2\). The orders proved in 165.5 give such \(i<q(q-1)\), and one extra full period suffices for positivity. Start on a sufficiently long even stem disjoint from the root cycle after departure. For CF1, at a unit \(f\), the parity of the derivative of \(t^i f\) at 1 alternates with \(i\), so \((t^{i+1}f+1)/(1+t)\) evaluates to 1 for one of \(i=0,1\). Thus at bounded successive depths there is a binary choice of unit descendants diverging at a branch. This embeds a subdivided binary tree with uniformly bounded subdivision (choose branch points along the even stems). There are continuum many ends, with the upper bound from finite degree. The depth \(k\) truncation has \(V=\exp(\Theta(k))\) vertices. Nonunit rays explain why this is a rooted growth statement.

[P] Trees have four-point constant zero. Removing each edge separates a cut, and any two nontrivial two-versus-two splits of the same four points induced by tree edges coincide. Thus the two larger sums agree. The edge indicators along root paths give an isometry to \(\ell_1\). They also give a coarse Hilbert embedding with distance \(\sqrt d\). Trees here have asymptotic dimension one. For scale \(r\), split depths into bands of width \(4r\), grouping each band by ancestor at \(r\) levels before its lower edge (root if negative). Each group has diameter \(\le10r\), a ball of radius \(r\) meets at most one group in each of at most two bands. An infinite ray precludes dimension zero by chaining.

### 166.5 Dimension of integer fusion spaces

[P] Use the convention that dimension \(\le m\) means uniformly bounded covers of multiplicity \(\le m+1\) in which every ball of prescribed radius is contained in some member. We give details of two cover arguments used here and below.

**Height gluing.** This is a special case of the Bell–Dranishnikov Hurewicz-type theorem \(\operatorname{asdim}X\le\operatorname{asdim}Y+\operatorname{asdim}f\), with \(Y=\mathbb R\) (M4). Suppose a graph has a height changing by a bounded amount on edges. On every family of strips of fixed width, assume covers of arbitrary Lebesgue radius and multiplicity \(m+1\), with mesh uniform in the location for fixed width and radius. Then the space has dimension at most \(m+1\). Here is a proof. Rescale height to be 1-Lipschitz. For a large \(R\) use alternating strips of width \(10R\), each enlarged \(2R\) on each side. On the even strips take the indicated covers at radius \(R\), with mesh \(D\), and on odd strips at radius \(2D+2R\). In each strip use barycentric weights proportional to distance to the relative complement capped at the requested radius. Their sum before normalisation is at least that radius, and at most \(2m+2\) terms change on a pair, so the maps to the unit \(\ell_1\) simplex of cover indices have Lipschitz constant \(O_m(1/R)\). Missing complements use the cap.

On each overlap send each even index meeting it to an odd index containing its entire intersection with the overlap, possible by the mesh bound. Across the first half of the overlap move the even weights onto their selected odd indices by transferring total mass \(\tau\) in a fixed index order, with \(\tau\) varying linearly from 0 to 1. A weight transfers the length of the intersection of its cumulative interval with \([0,\tau]\). At most one weight splits, so there are at most \(m+2\) active indices. The change in each transferred mass is bounded by twice the input \(\ell_1\) change plus the change in \(\tau\), so this is uniformly Lipschitz at scale \(R\). On the second half interpolate linearly to the odd weights. All odd indices used there contain the point, so multiplicity is at most \(m+1\). Reverse the transition when crossing the other way. These estimates hold across seams on edges too, by comparing to the shared endpoint formula at the same height parameter, clamping the parameter to that endpoint (the change is \(O(1/R)\)). Each positive coordinate remains supported in its original bounded set. Some weight is at least \(1/(m+2)\) everywhere. The positive sets thus give arbitrarily large Lebesgue radii and the claimed multiplicity.

**Strip geometry.** On \([s,s+W]\) in log height, two points at distance at most \(r\) have angles differing by \(j\beta\) plus an error \(\le C_r2^{-s}\), \(|j|\le C_r\), by the path proof of (6). Conversely these conditions with any fixed constants give bounded distance depending just on the constants and \(W\). For \(D\), intervals on the circle of length comparable to \(C_r2^{-s}\), overlapping with multiplicity two and sufficient Lebesgue radius, give dimension at most one on strips.

For integer fusion, use the Euclidean flat torus
\[
  \mathbb R^2/\langle(2^s,0),(2^s\beta,1)\rangle,\qquad
  \theta\longmapsto(2^s\theta,0).
\]
The stated closeness condition implies bounded torus distance, and conversely a bounded torus distance implies the condition with possibly larger constants. Its shortest nonzero lattice length tends to infinity with \(s\), since bounded second coordinates leave only finitely many \(j\) and the slope is irrational. A shortest vector is primitive and extends to a basis by the Euclidean algorithm. Reduce the projection of the other vector along it to at most half its length in modulus. Its perpendicular component is then at least \(\sqrt3/2\) times the first length. A shear of bounded norm and bounded inverse makes the basis rectangular. Divide the rectangular torus periodically into squares or rectangles of sides between \(L\) and \(2L\) and triangulate by diagonals. The positive vertex stars of the linear barycentric coordinates have multiplicity three, diameter \(O(L)\) and Lebesgue radius \(\gtrsim L\), since a coordinate at least \(1/3\) changes at speed \(O(1/L)\). Choose \(L\) large for the desired scale, handling the bounded range of small heights by a single set per strip. Height gluing proves upper dimensions 2 and 3.

[P] **Box lower bound.** A sequence of maps of unit-mesh \(m\)-dimensional rectangular grids with uniformly bounded edge lengths and distances between images of opposite faces tending to infinity forces dimension at least \(m\). Indeed take a cover of multiplicity at most \(m\) and Lebesgue radius larger than the image diameter of any unit cell. Label each grid vertex by a set covering its whole closed grid star. On triangulating unit cells by coordinate order, each simplex uses at most \(m\) labels, all containing each of its image vertices. No label meets opposite faces. Map each label to a point of the rescaled unit cube satisfying the face conditions of its occurrences. Linear interpolation gives a face-preserving map with image a finite union of lower-dimensional simplices, impossible since it must be onto.

For the last fact, a continuous self-map of a simplex has a fixed point. On successive barycentric subdivisions label a nonfixed vertex by a coordinate strictly exceeding its image coordinate. This label belongs to its supporting face. In dimension \(m\) the number of fully labelled simplices is odd by counting incidences with facets bearing \(0,\ldots,m-1\) modulo two. Internal facets count twice, the boundary contributes an odd number by induction on the face opposite \(m\) starting with a point, and a simplex missing \(m\) contributes zero or two. Mesh tends to zero since distances of nested face barycentres contract the diameter by at most \(m/(m+1)\). A limit of fully labelled simplices gives all coordinate inequalities and hence equality. A surrounding simplex and coordinate clamping give the cube fixed-point assertion as well. To hit an interior point \(u\) under a face-preserving map \(F\), take a fixed point of \(x\mapsto\operatorname{clamp}(x+u-F(x))\). No boundary coordinate can be fixed, so \(F(x)=u\).

Apply the criterion with height levels \(k=H,\ldots,2H\), angular mesh \(2^{-2H}\) in an interval of width about \(2^{-H/2}\), and in fusion add a third coordinate \(j=0,\ldots,\lfloor\sqrt H\rfloor\) translating the angle by \(j\beta\). Realise the resulting angles by rounding \(2^{k+\{\theta+j\beta\}}\) to a positive integer. Even at wrap the height error relative to the requested octave is bounded and angular rounding error is \(O(2^{-k})\). Formula (6) bounds every edge. Height faces separate immediately. On angular faces a bounded-distance connection would give \(\|(j-j'-l)\beta\|=O(2^{-H/2})\) with \(l\) bounded. Since the third side has length \(\lfloor\sqrt H\rfloor\), (7) forces equality \(j-j'=l\), leaving angular separation \(2^{-H/2}\) against an allowed \(O(2^{-H})\). Opposite third faces likewise cannot be close. In \(D\) omit the rotation. Hence
\[
 \operatorname{asdim}D_\infty^+=2,\qquad
 \operatorname{asdim}G_\infty^+=3\quad\text{for all four integer maps}.
\]

### 166.6 Carry-free geometry requires a different argument

[P] On odd labels CF1 is the Gray map \(x\mapsto x\mathbin{\mathrm{xor}}\lfloor x/2\rfloor\). On even labels the same Gray move is simulated by going to \(x+1\), applying the odd rule and toggling the last bit, at cost at most three in the infinite graph. Write a binary word of length \(h\) **from the leading end**, as \(P(z)\bmod z^h\), constant term 1. Gray is multiplication by \(A=1+z\), invertible modulo \(z^h\). Truncating the last bit or appending a prescribed bit costs at most two via doubling. Use the augmented graph with all Gray moves, keeping successor and doubling. It is uniformly equivalent to the original at infinity. Finite intrinsic distances are bounded by a fixed multiple of ambient ones as well. Project every word to its first \(\min(h,L)\) bits for \(L=\lfloor\log_2(N+1)\rfloor\). Projected Gray edges are Gray edges, projected doublings cost at most one. For successors crossing an octave above the cap, the all-ones word of length \(L\) maps by Gray to the power of two of the same length, and other projected successors are equal or neighbours. In the full \(L\)-bit levels the Gray simulation fits. Each original endpoint in the prefix needs at most one bit removed, within the prefix. This proves the comparison, with bounded small cases absorbed. The same projection on the infinite graph is uniformly Lipschitz.

[P] **A tree of rational strings.** Work on infinite series \(P/A^i\) with polynomial \(P(0)=1,\ i\ge0\). Include undirected multiplication by \(A\), and join each finite polynomial \(P\) of degree \(t\ge1\) to \(P+z^t/A\). The latter pair represents the two binary expansions of the same dyadic endpoint. Also allow \(1\leftrightarrow 1/A\), already a multiplication edge. This graph is a tree. Multiplication lines are indexed by the core polynomial with all powers of \(A\) removed. The displayed seam leads to the core \(AP+z^t\), of degree \(t+1\), not divisible by \(A\). Conversely a nonconstant core \(Q\) has degree \(D\ge2\) and exactly one parent seam, from \(P=(Q+z^D)/A\) of degree \(\le D-2\). Contracting lines therefore gives a rooted tree with a single edge per parent relation. Truncation to \(h\) bits is Lipschitz into the augmented graph since an ordinary seam becomes a successor or equality and the exceptional seam is a Gray move.

[P] **Short paths near a rational string.** Here are explicit details controlling carries in this representation. Take endpoints of the same length \(h>100r\), with \(r\) a positive integer. A path of length at most \(r\) keeps at least \(h-r\) leading bits. A successor at fixed length changes the suffix starting at its first differing position \(t\) (zero-based from the leading bit), interchanging \(100\ldots\) and \(011\ldots\) there. At a length change by successor use the exceptional seam. On the retained \(p=h-r\) bits these operations are rational seams or equality. Doubling and its reverse do not change these bits. Gray and its inverse act by \(A^{\pm1}\).

[P] **Precision lemma.** Retain the first \(p\) bits for any \(p\) at most the smallest length along a path of length \(l\). Suppose the endpoints are truncations of tree strings \(P/A^i\) with \(i\le1\) whose degrees at infinity \(\deg P-i\) are at most \(p-8l-5\). Then the tree distance of these strings is at most \(l\). The degree at infinity changes by at most one on each tree edge, and both sides of an ordinary seam at position \(t\) have degree at infinity \(t\). Count the exceptional seam as a Gray move, which agrees on the retained bits.

Induct on \(l\). If there is no ordinary seam with \(t\le p-4l-5\), the strings agree up to a net power \(A^j,\ |j|\le l\) through index \(p-4l-5\), hence modulo \(z^{p-4l-4}\). Clear both denominators, moving negative powers to the other side. Each resulting degree is at most \(p-8l-5+2+l\), which is strictly below the precision for \(l\ge1\). For \(l=0\) use the full \(p\) bits directly. This gives equality of rational strings after the indicated power. Otherwise split at such a seam, leaving subpaths of lengths \(u,v\) with \(u+v=l-1\). On the shorter side, say \(u\), its seam endpoint has degree \(t\le p-8u-5\). By induction its tree distance from the outer endpoint is at most \(u\). Consequently \(t\le p-8l-5+u\le p-8v-5\), so the longer side also qualifies. Join the two tree paths across the seam. This induction is important because repeatedly discarding a suffix after each inverse Gray move would not justify a linear precision budget.

[P] **Linear covers.** At a fixed length \(h>200r\) call a vertex near if within \(2r\) in the augmented graph of an ordinary seam endpoint of index \(\le h-100r\), using endpoints of lengths between \(h-2r\) and \(h+2r\). Assign one such tree endpoint as its anchor. Two near vertices within \(2r\) have anchors at tree distance \(\le6r\), by the precision lemma with \(p=h-8r\). Conversely bounded tree distance \(O(r)\) gives ambient distance \(O(r)\), by truncating the tree path at length \(h\), adjusting the anchor lengths by \(O(r)\) bits and using the assigned paths. A tree cover of mesh \(O(r)\) whose \(6r\)-balls meet at most two sets therefore pulls back to a cover of the near part in which any ambient \(r\)-ball meets at most two sets. Use the band construction of 166.4.

For the other vertices a path of length at most \(2r\) starting there cannot encounter a seam of index \(\le h-100r\). Projection to the first \(h-100r\) bits thus changes by a power \(A^j,\ |j|\le2r\). The orbits are cycles of a permutation. Cover each cycle by consecutive blocks of length between \(5r\) and \(10r\), or a single short block. Any ball of radius \(2r\) on a cycle meets at most two blocks. The preimages have diameter \(O(r)\), by discarding the suffix and using Gray moves. Together these give \(r\)-ball multiplicity at most four. For \(h\le200r\) use the whole level. Thickening by \(r\) yields Lebesgue radius \(r\) and point multiplicity at most four.

A strip of width \(W\) projects to its bottom level by discarding up to \(W\) bits, at distance at most \(2W\). Using level covers at scale \(r+4W\) gives the required strip covers. Height gluing yields \(\operatorname{asdim} G_{\rm CF1}^+\le4\). For a separate quantitative conclusion, use disjoint bands of width \(4r\) and project to their bottom levels, using the ball-multiplicity version there at scale \(20r\). Each ambient \(r\)-ball meets at most two bands and at most four sets per band. Thus the whole space has covers of mesh \(O(r)\) and \(r\)-ball multiplicity at most eight. These constants are independent of clipping, by metric comparison.

[P] **A dimension refinement.** In fact the horizontal multiplicity can be reduced to three if the mesh need not be linear. Fix a large integer \(R\), take \(h>1000R\), set \(p=h-500R\), and let \(a(x)\) be distance from a length-\(h\) vertex to the set of seam endpoints of index \(\le p\) at lengths within \(10R\) of \(h\). This is 1-Lipschitz. On \(a\le 10R\) the near cover just constructed with \(r=5R\), thickened relatively, has multiplicity two, mesh \(O(R)\), and Lebesgue radius \(5R\). Every member has cardinality at most \(K_R\), independent of height, by bounded degree. On \(a\ge3R\), any two points at distance at most \(R\) project on \(p\) bits to points within \(R\) in one Gray orbit, since an intervening seam of index \(\le p\) is excluded. Use a multiplicity-two interval cover of each orbit with Lebesgue radius \(2K_R R\) and mesh \(O(K_R R)\), obtained by thickening much longer disjoint intervals, or one set on a short cycle. Its pullback has mesh bounded in terms of \(R\).

Glue the two barycentric maps as in 166.5 over \(4R\le a\le8R\), directing the transfer from near to far. For each near index split its intersection with the overlap into components for chains of steps at most \(R\). Each component projects into a single orbit interval of the far cover since a simple chain uses at most \(K_R\) points. Assign that far index on this component only. This local choice suffices. At two overlap points within distance \(r_0\le R\) all near indices present at both use the same choices, while weights of indices present at just one are \(O(r_0/R)\) by the relative near Lebesgue radius. The far map can use normalised distances on the cycles themselves, where projected distance is at most \(r_0\) for such pairs by the same path argument. The ordered mass transfer then uses at most three indices and varies by \(O(r_0/R)\) on those pairs, including across the transition endpoints by clamping as before. Taking \(R\) sufficiently large compared to any prescribed \(r_0\) gives the desired cover by positive supports. Small heights use a single bounded set. Projection of fixed-width strips to their bottom level and height gluing now give \(\operatorname{asdim}G_{\rm CF1}^+\le3\). (M5: the Stage-2 referee checked the precision lemma line by line but audited this multiplicity-three refinement only at the level of its structure. It has no finite certificate and should get one more independent reading before downstream use. The weaker bound \(\le4\) above is fully checked.)

[P] **A flat in CF1.** Choose \(h=200l+20\) and a polynomial \(P\) of degree \(\lfloor h/2\rfloor\) with constant 1, for example \(1+z^{\lfloor h/2\rfloor}\). Use the strings \(A^i P\) at lengths \(h+j\), \(0\le i,j\le l\). Moving one coordinate costs at most three. On any augmented path of length \(\le l\) the precision lemma with \(p=h-l\) forces distance at least the change in \(i\), since the strings lie on one multiplication line. Length change bounds the other coordinate. Longer paths already pay a constant fraction of the parameter distance. This gives the same \(\Theta(\log N)\) four-point order, non-hyperbolicity at infinity and dimension at least two by the box argument. [H] The present bounds \(2\le\operatorname{asdim}G_{\rm CF1}^+\le3\) leave the exact value open.

### 166.7 Uniform embeddings and Property A

[P] For clarity, \(c_p\) is the least product of the Lipschitz constants of an embedding in \(L_p\) and its inverse on the image. Fixed finite graphs may use a finite-dimensional target for the constructions below (partition any finite collection of indicator functions into atoms). The following proof gives the exact integer orders independently of the spectral comparison.

**An \(L_1\) construction for the integer graphs.** Let \(\mathbb T=\mathbb R/\mathbb Z\) with probability length. Denote by \(P_s(\theta)\) the density of uniform measure on the interval of radius \(2^{-s}\) centred at \(\theta\), \(s\ge3\). Translating its centre by \(\epsilon\) costs at most \(\min(2,2^s\|\epsilon\|)\) in \(L_1\) and disjoint intervals cost 2. For large dyadic integers \(H\), put \(J=\lfloor\eta H\rfloor\) and
\[
 M_{H,s}(\theta)=(2J+1)^{-1}\sum_{j=-J}^J P_s(\theta+j\beta).
\]
Choose a small fixed \(\eta>0\) so (7) separates all distinct shifts of index difference at most \(4J\) by more than \(20\cdot 2^{-H/4}\) for large \(H\). For \(D\) simply take \(J=0\).

At general coordinates \((h,\theta)\) include the height and the \(\ell_1\) direct sum of
\[
 \chi(h/H)\,\mathbf1_{\lceil H/4\rceil\le s\le\lfloor h\rfloor}\,
 M_{H,s}(\theta)
\]
over \(H,s\). Here \(\chi\) is piecewise linear, 1 on \([1,2]\), 0 outside \([1/2,4]\), linear on the two transition intervals. On graph vertices include also their distinct unit vectors to protect all bounded distances. Only boundedly many octave blocks are active. A height change at fixed angle costs \(O(|\Delta h|+1)\) by counting changed levels and the slopes of \(\chi\) (or summing the bounded rate between integral heights and bounded jumps). A rotation by \(\beta\) costs at most \(2/(2J+1)\) per level by telescoping. A successor changes the angle by \(O(2^{-h})\) and the costs sum geometrically. These facts give a uniform Lipschitz bound on replacement edges and hence on all original edges.

To verify separation first compare at the smaller common height \(h\), choosing \(H\le h<2H\). At the coarsest included level \(s_0=\lceil H/4\rceil\) there is at most one \(|j|\le2J\) with \(\|\theta-\phi-j\beta\|\le 2^{1-s_0}\). If none exists all densities are disjoint and the cost is \(\gtrsim H\), enough by (6) with trial 0. If such \(j\) exists, overlaps at **every** finer level are possible only along that matching. At least \(|j|\) component intervals on each side remain unmatched, costing at least \(2|j|/(2J+1)\) per level. Moreover all levels where \(2^{1-s}<\|\theta-\phi-j\beta\|\) cost 2. Their count is at least
\(\log_2(1+2^h\|\theta-\phi-j\beta\|)-O(1)\)
by the coarse match. Thus the sum controls the trial value in (6) up to constants. In the dyadic case there is only the zero match. A bounded height is harmless by the unit vectors. For unequal heights, subtract the cost \(O(|\Delta h|+1)\) of matching heights and use the separate height coordinate and the unit vectors to absorb that error. This proves
\[
 c_1(D_N^+)\asymp c_1(G_N^+)\asymp 1
\]
for the four integer rules, and gives bi-Lipschitz embeddings at infinity. The trivial lower bound is 1. The construction uses separation on a small linear range only, so (7) suffices.

[P] **Hilbert upper bounds.** For the integer graphs one may either use the strip geometry or the following direct linear covers. For ambient \(r\)-balls partition heights into bands of width \(Br\), \(B\) larger than twice the maximum edge height change. At bottom height \(s\) such a ball restricted to the band has angle differences \(j\beta+\epsilon\), \(|j|\le Cr,\ |\epsilon|\le 2^{Cr-s}\) by (6), enlarging \(C\) for pairs in the ball. In the torus construction replace \(2^s\) by \(2^{s-Cr}\). When \(s\ge K r\) with \(K\) sufficiently large, (7) makes the shortest vector longer than any required fixed multiple of \(r\). Indeed a shorter one would have second coordinate \(O(r)\) and its first coordinate would exceed that multiple by (7), including the immediate nonzero horizontal case. Use a periodic rectangular grid of side comparable to \(r\) after the bounded shear. A torus ball of radius \(O(r)\) meets a bounded number of cells, and each cell preimage has diameter \(O(r)\) by (6). Use a circle for \(D\) and a single set per band of small bottom height. This gives linear mesh and bounded \(r\)-ball multiplicity. CF1 and trees already have these covers.

Thicken such covers by \(r\), obtaining multiplicity \(M\), mesh \(Cr\) and Lebesgue radius \(r\). The vector of distances to relative complements capped at \(r\) has norm between \(r\) and \(\sqrt M r\) in Hilbert space and Lipschitz constant at most \(\sqrt{2M}\). Pairs at distance \(>Cr\) have disjoint supports. Take the orthogonal sum for dyadic \(1\le r\le\operatorname{diam}\), plus unit vectors for small distances. A scale comparable to \(d/(2C)\) separates any sufficiently distant pair by \(\gtrsim d\), and the upper constant is \(O(\sqrt{\log(2+\operatorname{diam})})\). This applies also to induced prefixes by the proved metric comparisons.

[P] **Hilbert lower bounds without an embedded-tree assumption.** Let \(X_t\) be the random label obtained by appending \(t\) independent fair bits to 1, \(0\le t\le k=\lfloor\log_2(N+1)\rfloor-1\). Consecutive distances are at most two in all graphs. For \(s\le t\), replace the last \(s\) bits independently to form \(X'_t\). Conditional on the shared prefix, the new endpoint is uniform on \(2^s\) distinct labels. Bounded degree therefore gives \(\mathbb E d(X_t,X'_t)^2\gtrsim s^2\) for all sufficiently large \(s\) by the ball bound.

For a noncontracting embedding of Lipschitz constant \(D\), let \(f_t=f(X_t)\). Let \(P_i\) be conditional expectation given the first \(i\) bits minus expectation given the first \(i-1\). They are orthogonal projections onto mutually orthogonal differences, by finite averaging. Thus
\[
 \mathbb E\|f_t-f(X'_t)\|^2=2\sum_{i=t-s+1}^t\|P_i f_t\|_{L_2}^2 .
\]
Sum after division by \(s^2\) over dyadic \(s\le t\le k\). The left side is \(\gtrsim k\log k\). The right side is at most a constant times
\[
 \sum_{i=1}^k\sum_{t=i}^k
 \frac{\|\sum_{u=i}^t P_i(f_u-f_{u-1})\|_{L_2}^2}{(t-i+1)^2}
 \ \ll\ \sum_{u=1}^k\|f_u-f_{u-1}\|_{L_2}^2\le4kD^2.
\]
Indeed the dyadic tail starting at \(t-i+1\) is \(O((t-i+1)^{-2})\). For the second bound, Cauchy–Schwarz gives \(\|\sum_{j\le n}v_j\|^2\le2\sqrt n\sum_{j\le n}\sqrt j\|v_j\|^2\), and \(\sum_{n\ge j} n^{-3/2}\le3/\sqrt j\). Sum and use orthogonality. The same argument uses one fair choice per bounded branch segment in the tree, with \(k\) replaced by a constant fraction of its depth. Consequently
\[
 c_2(D_N^+),\ c_2(G_N^+),\ c_2(G_{N,\rm CF1}^+)
   =\Theta(\sqrt{\log\log N}),\qquad
 c_2(\mathcal T_1^{(k)})=\Theta(\sqrt{\log k})=\Theta(\sqrt{\log\log V}).
\]
Each entry before the first equals sign has the indicated order. For CF1 this also proves \(1\le c_1\ll\sqrt{\log\log N}\), since a finite Hilbert configuration maps into \(L_1\) via scalar products with a standard Gaussian vector, whose expected absolute value is a fixed positive constant times the norm by rotation invariance. [H] A matching CF1 \(L_1\) order is not established here.

[P] **Property A and coarse embedding.** Normalise the capped vectors at a single scale in \(\ell_1\), and push each coordinate to a representative of its set. The resulting probability vectors are supported within \(Cr\), with \(\ell_1\) variation at most \(4M d/r\). This is Property A directly for all the infinite spaces. For a Hilbert coarse embedding take the dyadic Hilbert sum above, subtracting the vector at a base vertex at each scale and weighting scale \(2^j\) by \(1/(j+1)\). Square summability of weights ensures a Lipschitz map, and one scale gives lower compression \(\gtrsim d/\log(2+d)\) at large distances. The finite lower bounds forbid a global bi-Lipschitz Hilbert embedding.

[P] **Spectral check.** For the combinatorial Laplacian gap \(\lambda_1\), summing the scalar mean-zero Rayleigh inequality over embedding coordinates gives
\(\lambda_1(2N)^{-1}\sum_{x,y}\|f(x)-f(y)\|^2\le\sum_{xy\in E}\|f(x)-f(y)\|^2\).
Thus \(D\gtrsim\sqrt{\lambda_1}\log N\) for a noncontracting embedding. For cuts use \(|\partial S|\ge h_e\min(|S|,N-|S|)\) and integrate scalar threshold cuts to get \(c_1\gtrsim h_e\log N\). [R: `docs/STATUS.md`, Test 137, Theorem 110.1] The recorded orders are \(\lambda_1\asymp L_N\ll N^{-2/3}\) and \(h_e\asymp H_N\ll\sqrt{\log N/N}\) for canonical fusion. [P] Both resulting scales tend to zero. Expansion supplies no growing distortion bound here. Even the elementary unit-vector upper bound from diameter is \(O(\log N)\). The improvement comes from multiscale covers and the shift averages, and the lower bound from branching over time.

## M. Theorem M audit and scope of the controls

[R: `docs/STATUS.md`, Tests 53–54, 59, 64, 76–77, 93–94, 116–117, 133 and 153] The status record summarises the original M rows and names the extensions F11-NF and F12-GGT. It does not reproduce the original list of formal hypotheses verbatim. The following is a row-by-row audit of the two proposed *implications*, using the indicated failure modes, not a claim to have verified an unstated axiom scheme.

- **F0** (Tests 42, 77). [P] Neither implication invokes undecidability for variable tables. The obstructions occur already for fixed slopes, and the escape construction has an explicitly specified sparse table. There is no inference from universality.
- **F1** (Tests 53, 94). [P] Exact sign and offset blindness holds for the entire word series, including every saddle and radial limit. It does **not** hold for the positive inverse coefficients. In geometry bounded horizontal corrections compare the spaces without comparing individual directed orbits.
- **F2** (Tests 53, 59, 64). [P] Ambient analytic extensions do not enforce the positive lattice. Formula (5) exhibits a real loss when passing from formal to positive at \(d=5\). The polar and tree metrics likewise lack a directed integrality constraint.
- **F3** (Tests 54, 61). [P] Rational or variable-offset witnesses survive slope and height tests. For a word with positive \(D=2^n-3^j\) and odd symbols, its affine numerator \(Q>0\) gives the rational periodic starting value \(Q/D\), with odd denominator. Substituting into the affine composition verifies closure, and the parity lifting argument selects the prescribed word over the 2-adics. No coefficient estimate forces \(D\mid Q\). The sparse ray is a separate integer witness against bounded-offset stability.
- **F4** (Tests 93–94, 180). [P] A density or growth statement alone gives no missing-label bound. The root singularity does not supply density one of its basin. [R: Test 93 of `docs/STATUS.md`] The recorded positive-lower-density converse for the actual map makes that distinction essential. The audit does not assume density one there.
- **F5** (including F5a and the simultaneous-constraint issue in Test 60). [P] The saddle uses one terminal inequality and positivity of prefixes. It never supplies global divisibility. For example, \(100\) gives the sampled affine fixed value \(1/5\) since the iterate is \((3x+1)/8\). Its denominator is invisible to just the 2 and 3 valuations. The graph distance allows cancellation by unrelated paths.
- **F6** (Tests 61, 94, 97). [P] Assigning a finite hitting time to every label or assuming that every point appears somewhere in the inverse levels would assume the desired conclusion. Neither (1) nor (5) has that implication. A bounded distance to 1 is automatic at each fixed positive label.
- **F7** (Test 59). [P] The frequency in (4) is a rotation frequency of the **length**. It is not a character on \(\mathbb Z/D\) detecting \(Q=0\bmod D\). There is no sub-square-root cancellation estimate for that sector in this argument. The embedding energy is also independent of it.
- **F8** (Test 64). [P] The drift sign reverses at \(q=5\) since \(\log q/2-\log2\) changes sign. Both non-holonomy and the flat survive. The change of sign in (4) is handled explicitly, without positing a uniform quinary mixing law.
- **F9** (Test 76). [P] Fixing finitely many residue levels leaves arbitrarily deep choices of formal root, as 165.5 proves. Fixing finitely many inverse generations permits the two-image swap. Neither observation asserts identical pointwise inverse counts at all depths after that swap.
- **F10** (Test 93). [R: `docs/STATUS.md`, Test 93, Theorem IV] Switchable families can even share all inverse counts in the class stated there. [P] The present test needs less. The explicit swap preserves indegrees and any preassigned finite depth, while the escaping ray preserves fixed-depth densities and the integer metric comparisons. No inference is made that the exact canonical inverse sequence is preserved by these edits.
- **F11-NF** (Tests 133, 138). [P] Parity and the real multiplication ratios alone do not use unique arithmetic of the integer \(+1\) rule. The label order and ordinary carry in the integer metric do distinguish it from some field models, yet they still admit the minus-cycle control. No extension to all norm pairs is claimed.
- **F12-GGT** (Test 153). [P] The two dilation coordinates in (6) are net exponents of undirected routes. Their grid does not recover the denominator of a rational periodic point. The exact \(1/5\) example above and the bounded metric comparison make this concrete. The affine group of that earlier test is not assumed quasi-isometric to the fusion graph.
- **F-REC** (Test 116). [P] Length, odd count and endpoint deficit lie on a single strip, with exactly one possible odd count on each active row. Multiplying independent marginal rarity estimates would count the same constraint twice. The graph height and angle in (6) are also functions of a single label.
- **F-LOC** (Test 117). [P] At any fixed radius, a bounded-degree ball can notice an edited edge only from boundedly many nearby vertices. On \([1,N]\) the sparse construction affects \(O_r(\log N)\) such centres and the swap \(O_r(1)\). The global metric results go beyond fixed radius but still survive the controls that matter.

[P] **Elimination decision.** The singularity and geometry results are reusable. Neither the number of active slots, the inverse radius, nor a coarse invariant proved here excludes a second directed basin. The genuine separations are the irrational versus rational slopes, a formal versus positive branch, and one versus two effective dilation directions. No positive global bridge or Lean promotion is proposed.

## Reproduction and exact certificate logic

[C] The original certificate bundle has a replay script (`replay.sh`), the sources `counts.c`, `graph.c`, `gate.py`, `intervals.py`, `poles.py` and `series.py`, and the outputs `A`, `B`, `C` and `tree`. Running it under `(ulimit -v 240000 && timeout 12s …)`, it checks a pinned SHA-256 manifest, compiles C11 locally, regenerates all three appendix blocks, compares bytes and verifies the embedded blocks in the manuscript. The Stage-2 replay passed in 3.85 s with a 101 MB peak. The original script pins its working directory and manifest paths, so a relocated copy needs those paths edited (M1). Only the standard library is used in Python. The script names the frozen statement explicitly. Reproduction does not build Lean. The finite checks test examples and identities. The proofs supply the arguments for unbounded lengths.

[P] **Why the numerical checks are exact.**

1. `gate.py` iterates actual integers or XOR polynomials until return and checks the two edited examples. The CF1-degree row checks actual degrees and parity on one explicit word realisation for each length through 64. Its unit sums enumerate all unit roots mod \(q^6\) by legal inverse recursion at depth 6, **without** a positivity test, checking each marked count against the cylinder formula.
2. `intervals.py` reports enclosing numerator pairs with common denominator \(10^{20}\). For \(1\le x\le5,\ u=(x-1)/(x+1)\), integrating the geometric series gives \(\log x=2\sum_{j\ {\rm odd}}u^j/j\). After 259 the remainder is bounded by \(2u^{261}/(261(1-u^2))\). Evaluate \(-\log R=a\log(1/a)+b\log(1/b)\) by outward rational bounds. For \(0<x<1\), after term 45 of \(\exp x\) the tail is at most twice term 46 by the term ratios. Reciprocal bounds reverse the endpoints. The radius-control row checks the exact algebraic comparison polynomial in 165.7, giving its degree and last coefficient.
3. `counts.c` visits the inverse words at their unique labels. For CF1, a prefix XOR from the high bit divides \(2y+1\) by \(1+t\) exactly when the resulting low bit is zero, as verified by multiplying back. The independent Python procedure uses polynomial long division. Depth at most 52 bounds integer labels by \(2^{52}\), and the polynomial degrees by the depth. At most \(2^{52}\) words contribute at any level. The negative offset is compared in signed arithmetic. `series.py` checks all tree counts through 16 independently and uses integer powers for barrier comparisons. The printed grid extrema are exact minima and maxima of graph distance divided by lattice distance on all distinct pairs \(2^i q^j,\ 0\le i,j\le L\), with clipping \(N=(2q)^L\), by breadth-first search.
4. For recurrence order \(r\), degree \(t\), the matrix has columns \(k^l b_{k+j}\), \(0\le l\le t,\ 0\le j\le r,\ 0\le k\le52-r\), where \(b_k=[z^k]B_3\). For algebraicity the columns are the coefficients through 52 of \(z^jB_3^i,\ 0\le i,j\le6\). Full rank modulo the trial-division-checked prime 1000003 proves full rank in characteristic zero by a nonvanishing minor.
5. `poles.py` propagates the exact marked counts for all residue states by the even permutation and odd child, starting with the empty word. At unit 1 it multiplies row \(m\) by the denominator of (5a), checks the zero tail through the printed precision and tests the value 1. For each \(1\le j<m\), reduction modulo \(z^{q^j}-1\) gives unequal blocks of length \(q^{j-1}\), excluding divisibility by \(\Phi_{q^j}\). Rows give multiplier, offset, \(m,h_m\), number of coefficients, numerator degree, value at 1 and \(q^{m-1}\) (1 for the base case). The formal \(+5\) convention is essential here.
6. The graph census is detailed next. Breadth-first distances and direct four-subset enumeration cross-check all \(N\le60\) for the two main families. For fusion a fresh breadth-first matrix is also checked at each recorded change and power of two. The comparative rows use exhaustive quadruples on all five controls.

### Why the compressed four-point computation proves the full prefix claim

[P] Write
\[
 W(a,b;c,d)=d_{ab}+d_{cd}-\max(d_{ac}+d_{bd},d_{ad}+d_{bc}).
\]
Its nonnegative maximum is \(2\delta\). A maximiser may be chosen with both diagonal pairs mutually farthest among one-step moves. If a neighbour increases a diagonal, it adds 1 and increases each cross sum by at most 1. Repeat, strictly increasing the sum of the diagonals. Also \(W\le\min(d_{ab},d_{cd})\) by averaging the cross sums and using triangle inequalities.

For the dyadic upper bound at 2048 set \(E_{ab}=d_{1a}+d_{1b}-d_{ab}\). If \(W\ge7\), both cross sums of \(E\) are at least \(E_{ab}+E_{cd}+7\). Assume \(u=E_{ab}\le v=E_{cd}\). Unless a third vertex has both products with \(a,b\) at least \(u+4\), choose a small entry \(\le u+3\) in each of the columns \(c,d\) of the two-row cross array. If in opposite rows, their sum contradicts the bound. If in one row, both entries in the other are at least \(v+4\). Thus one of the maximal diagonals must have a third vertex passing the \(+4\) test. `graph.c` enumerates those triples and all possible fourth vertices, finding no violation. Even-prefix isometry and leaf attachment then reduce the exact early values to adding the two new vertices at a time until 6 is attained. All byte comparisons fit since routing through 1 takes at most 44 steps and each distance from 1 at most 22.

For fusion, insert \(n\) with its older neighbours. If \(k_x\) is the minimum old distance from \(x\) to these neighbours, \(d_{xn}=k_x+1\). An improved old pair must have previous distance \(>k_x+k_y+2\). If closest neighbours are \(p,q\), respectively, they are distinct and \(d_{xq}>k_x+2,\ d_{yp}>k_y+2\). The code crosses the corresponding lists for all distinct neighbour pairs and relaxes via \(n\). Distances decrease after birth. Event histories retain the exact values, with an asserted capacity and a triangular index. In each block let \(k,t\) be upper diagonal lengths at birth or block entrance and use the block-end matrix for lower cross lengths. A pair is discarded if an already present neighbour at its first possible appearance is still farther at block end than the upper diagonal. Such a pair is never maximal in this block.

Let \(B\) be a lower bound valid for **every** prefix of the block, obtained by taking the minimum of current realised lower bounds. Only \(k,t>B\) can improve a prefix. To exceed \(B\) the two cross sums must both be \(\le d_{ab}+d_{cd}-B-1\). Adding these inequalities and subtracting \(d_{ad}+d_{bd}\ge d_{ab}\) gives
\[
 d_{ac}+d_{bc}\le k+2(t-B-1).
\]
This justifies skipping whole endpoint groups. All remaining candidate pairs that pass the two optimistic cross sums are evaluated from the exact histories at **each** simultaneous prefix. There is no assumed monotonicity of hyperbolicity. The lower bounds only increase during a block. The run-length output therefore specifies all 2048 values in each family including downward jumps.

## Appendix A · Control witnesses [C]

For cycles the columns are multiplier (0 means CF), offset, start, period, minimum and maximum. The swap row gives the two source labels followed by their old images in order. The escape row gives the number of transitions and final label. Unit sums give multiplier, offset, depth and counts in increasing odd count from zero.

```text
cycle 3 1 1 2 1 2
cycle 3 -1 5 3 5 10
cycle 3 -1 17 11 17 136
cycle 3 5 187 27 187 4162
cycle 5 1 13 7 13 208
cycle 5 1 17 7 17 108
cycle 0 1 1 1 1 1
cycle 0 13 13 1 13 13
cycle 0 31 31 1 31 31
cycle 0 35 7 3 7 21
cycle 0 35 13 2 13 26
swap 6760803201217223474649083762005 9014404268289631299532111682673 10141204801825835211973625643008 13521606402434446949298167524010
escape 200 1117506622421260428967067496441601118973133320570532210997679593237
unit-sum 3 1 6 486 1458 1215 540 135 18 1
unit-sum 3 -1 6 486 1458 1215 540 135 18 1
unit-sum 3 5 6 486 1458 1215 540 135 18 1
unit-sum 5 1 6 12500 18750 9375 2500 375 30 1
CF1-degree 64
```

## Appendix B · Walks, trees, grids and intervals [C]

The first block gives length and the sole occupied odd count with its multiplicity, or a dash for an empty row. All unprinted cells are zero. The column 3 applies to all three ternary offsets. The half column is the Catalan comparator. CF1 itself has just the cell (length minus one, 1) on every row. The second block gives inverse multiplicities in the order \(3x+1,3x-1,3x+5,5x+1,\mathrm{CF1}\), each triple counting all, first-hit and all unit endpoints. The remaining rows use the certificate conventions above. Rank rows end in the certified rank. Interval endpoints are numerators over \(10^{20}\).

```text
k   3: m,c    5: m,c    half: m,c
1 0,1 0,1 0,1
2 1,1 - -
3 - 1,1 1,1
4 2,1 - -
5 3,2 2,2 2,2
6 - - -
7 4,3 3,5 3,5
8 5,7 - -
9 - - 4,14
10 6,12 4,14 -
11 - - 5,42
12 7,30 5,56 -
13 8,85 - 6,132
14 - 6,202 -
15 9,173 - 7,429
16 10,476 - -
17 - 7,715 8,1430
18 11,961 - -
19 - 8,3244 9,4862
20 12,2652 - -
21 13,8045 9,12945 10,16796
22 - - -
23 14,17637 - 11,58786
24 15,51033 10,49742 -
25 - - 12,208012
26 16,108950 11,238048 -
27 17,312455 - 13,742900
28 - 12,996158 -
29 18,663535 - 14,2674440
30 - - -
31 19,1900470 13,3991995 15,9694845
32 20,5936673 - -
33 - 14,19676358 16,35357670
34 21,13472296 - -
35 22,39993895 15,84649176 17,129644790
36 - - -
37 23,87986917 - 18,477638700
38 - 16,347993910 -
39 24,257978502 - 19,1767263190
40 25,820236724 17,1747681160 -
41 - - 20,6564120420
42 26,1899474678 18,7656026268 -
43 27,5723030586 - 21,24466267020
44 - - -
45 28,12809477536 19,32018897274 22,91482563640
46 29,38036848410 - -
47 - 20,162900330572 23,343059613650
48 30,84141805077 - -
49 - 21,722787262419 24,1289904147324
50 31,248369601964 - -
51 32,794919136728 - 25,4861946401452
52 - 22,3060338457400 -
53 33,1857112329035 - 26,18367353072152
54 34,5636545892795 23,15718332812096 -
55 - - 27,69533550916004
56 35,12732900345928 24,70407433197686 -
57 - - 28,263747951750360
58 36,38088111350198 - -
59 37,123110229387834 25,300893099500539 29,1002242216651368
60 - - -
61 38,290838337577435 26,1556678716298006 30,3814986502092304
62 39,889949312454085 - -
63 - 27,7024196582290897 31,14544636039226909
64 40,2029460152095008 - -
k   +1       -1       +5       5x+1       CF1    (all,first,unit)
0 1,1,1 1,1,1 1,1,1 1,1,1 1,1,1
1 1,1,1 2,1,2 1,1,1 1,1,1 2,1,2
2 2,1,2 3,1,3 1,1,1 1,1,1 4,2,3
3 2,1,2 5,2,4 2,1,2 1,1,1 7,3,5
4 4,2,4 7,2,5 2,1,2 2,2,2 12,5,7
5 5,3,4 10,3,7 3,2,2 3,2,3 19,7,11
6 8,4,6 13,3,9 4,2,3 3,2,3 30,11,17
7 10,5,7 18,5,12 5,3,4 3,2,3 47,17,26
8 14,6,10 24,6,16 6,3,4 4,3,4 73,26,38
9 18,8,13 32,8,21 9,5,7 6,4,6 111,38,57
10 26,12,20 42,10,27 11,6,8 7,4,7 168,57,86
11 36,18,26 56,14,37 15,9,9 8,5,7 254,86,130
12 50,24,34 74,18,50 20,11,14 10,7,9 384,130,195
13 67,31,44 99,25,67 25,14,17 13,9,11 579,195,294
14 89,39,59 133,34,89 33,18,20 16,10,13 873,294,443
15 117,50,77 178,45,117 45,25,32 18,11,15 1316,443,666
16 157,68,105 235,57,154 58,33,41 23,15,19 1982,666,999
17 208,91,138 310,75,204 79,46,52 27,17,22 2981,999,1497
18 277,120,182 410,100,274 108,63,75 32,19,26 4478,1497,2246
19 367,159,245 547,137,368 143,85,96 39,23,31 6724,2246,3369
20 488,211,326 733,186,494 189,110,122 48,30,37 10093,3369,5051
21 649,282,434 982,249,655 252,144,169 56,33,44 15144,5051,7575
22 869,381,579 1309,327,865 333,190,224 65,38,51 22719,7575,11366
23 1154,505,765 1739,430,1152 445,256,296 78,46,63 34085,11366,17052
24 1534,665,1020 2311,572,1542 595,343,399 96,57,78 51137,17052,25579
25 2039,885,1356 3083,772,2065 793,460,531 119,71,96 76716,25579,38363
26 2721,1187,1822 4117,1034,2750 1060,615,713 137,81,111 115079,38363,57540
27 3629,1590,2422 5500,1383,3668 1422,827,954 164,99,134 172619,57540,86313
28 4843,2122,3234 7338,1838,4894 1902,1109,1266 197,119,161 258932,86313,129466
29 6458,2829,4298 9776,2438,6506 2532,1472,1687 237,141,192 388398,129466,194221
30 8608,3765,5726 13026,3250,8671 3373,1951,2245 285,166,230 582619,194221,291358
31 11472,5014,7643 17355,4329,11563 4500,2598,2999 338,201,273 873977,291358,437082
32 15290,6682,10179 23127,5772,15412 6000,3468,4000 408,244,330 1311059,437082,655710
33 20374,8902,13579 30832,7705,20560 7997,4624,5314 491,294,398 1966769,655710,983634
34 27168,11878,18104 41112,10280,27412 10653,6153,7099 591,354,475 2950403,983634,1475465
35 36218,15844,24142 54830,13718,36562 14204,8204,9484 706,421,564 4425868,1475465,2213243
36 48290,21122,32183 73115,18285,48754 18939,10942,12610 842,504,673 6639111,2213243,3319895
grid 3 1 5 7776 1/5 4
grid 3 -1 5 7776 1/5 4
grid 3 5 5 7776 1/6 4
grid 5 1 4 10000 1/3 5
B3 extra 37..52 64368 85826 114435 152589 203444 271220 361615 482159 642949 857288 1143055 1524013 2032002 2709318 3612520 4816664
P-rec 5 7 48
P-rec 7 4 40
P-rec 3 10 44
alg 6 6 49
bounds 3 slope 63092975357145743709 63092975357145743710
bounds 3 radius 51764841881051130158 51764841881051130159
bounds 5 slope 43067655807339305067 43067655807339305068
bounds 5 radius 50484457537985362072 50484457537985362073
radius-control 66 5638631450891518511615
poles 3 1 1 2 12 2 1 1
poles 3 1 2 6 22 4 1 3
poles 3 1 3 18 48 15 1 9
poles 3 1 4 54 122 52 1 27
poles 3 1 5 162 340 159 1 81
poles 3 -1 1 2 12 1 1 1
poles 3 -1 2 6 22 6 1 3
poles 3 -1 3 18 48 19 1 9
poles 3 -1 4 54 122 56 1 27
poles 3 -1 5 162 340 165 1 81
poles 3 5 1 2 12 1 1 1
poles 3 5 2 6 22 3 1 3
poles 3 5 3 18 48 16 1 9
poles 3 5 4 54 122 53 1 27
poles 3 5 5 162 340 160 1 81
poles 5 1 1 4 16 4 1 1
poles 5 1 2 20 50 16 1 5
poles 5 1 3 100 212 95 1 25
poles 5 1 4 500 1014 496 1 125
```

## Appendix C · All changes through 2048 vertices [C]

A row gives family (0 dyadic, 3 canonical fusion), first size or power-of-two checkpoint, twice the four-point constant, then a maximising quadruple in diagonal order at that size. Zeros in the witness columns denote the trivial bound. The value persists until the next row of that family. Witnesses need only work at the listed size. Comparative rows give size and twice the constants in the same five-map order as Appendix B.

```text
0 1 0 0 0 0 0
0 2 0 0 0 0 0
0 4 0 0 0 0 0
0 6 2 6 4 5 3
0 8 2 6 4 5 3
0 14 3 13 9 11 7
0 16 3 13 9 11 7
0 18 4 17 12 14 10
0 26 5 25 18 21 15
0 32 5 25 18 21 15
0 50 6 49 17 41 29
0 64 6 49 17 41 29
0 128 6 49 17 41 29
0 256 6 49 17 41 29
0 512 6 49 17 41 29
0 1024 6 49 17 41 29
0 2048 6 49 17 41 29
3 1 0 0 0 0 0
3 2 0 0 0 0 0
3 4 0 0 0 0 0
3 5 1 4 3 5 1
3 8 2 8 6 7 1
3 14 3 9 6 13 4
3 16 3 16 12 14 1
3 26 4 26 5 20 16
3 32 3 20 16 27 5
3 34 4 30 26 33 28
3 56 5 55 32 51 44
3 64 5 55 32 51 44
3 71 6 71 39 62 36
3 72 5 55 32 51 44
3 78 6 77 15 59 53
3 128 6 78 16 60 52
3 143 7 103 85 143 115
3 144 6 78 16 60 52
3 158 7 150 123 157 129
3 173 8 155 127 173 141
3 239 9 215 175 239 195
3 256 9 202 165 223 183
3 371 10 273 221 371 302
3 512 10 410 331 367 301
3 557 11 439 313 557 397
3 700 12 699 494 630 587
3 845 13 755 707 843 595
3 1024 13 915 649 771 723
3 1388 14 925 435 1171 1099
3 2048 14 925 435 1171 1099
comparative 16 3 2 4 3 2
comparative 32 3 4 4 4 4
comparative 64 5 5 5 5 5
comparative 128 6 7 7 6 6
```

## E. Errata absorbed (Stage-2 referee, Wave 146)

- **E1** (repairable) §165.5–165.6. The positive \(3x+5\) split is \(U_1=B_1+vzU_{-1}/(1-vz^3)\), not \(B_1(1+vzU_{-1})\). The first illegal step can only leave from the label 1, after a cycle return word. Verified through \(z^{26}\). The pole theorem for the positive \(+5\) tree is unaffected, because the correction uses only lower rows.
- **E2** (repairable; disclosure) §165.7, abstract. Non-rationality of \(B_3\) and the analogous radii need the **exact** growth rate. Its lower half is Dossier #19 Theorem 19.A via Lemma 19.1, for which external expert review is recommended. Those statements are now marked conditional. §§165.1–165.6 and all of Continent 166 are unconditional, apart from the explicit Baker–Wüstholz input for the untranslated quadrant.
- **M1** Reproducibility: the original replay pins absolute paths and `-march=native`. A relocated copy needs the working-directory line edited.
- **M2** Baker–Wüstholz locator: Theorem 5.2.3 is on printed p. 41, which is page 2 of the cited excerpt.
- **M3** The \(W\) restriction is a monomial substitution, preserved by Lipshitz's theorem.
- **M4** Height gluing is cross-referenced to the Bell–Dranishnikov Hurewicz-type theorem.
- **M5** The CF1 multiplicity-three refinement was audited at the level of its structure only. Exact \(\operatorname{asdim}G^+_{\rm CF1}\) remains [H].
- **M6** In the proof of (6), the quotient bound is \(2^{H+1/2}\), which is immaterial to \(\asymp\).
- **M7** The first-hit convention excludes the time-zero visit to the root.
- **M8** The repository autopsy and the STATUS Test 194 row should mirror E1 and E2 at the reconciliation pass.

## Referee Certification Record

| Item | Result |
|---|---|
| Verdict | **CERTIFIED WITH ERRATA**: 0 fatal, 2 repairable errata (E1–E2), 8 minor notes (M1–M8) |
| Frozen target | `Collatz/Statement.lean` SHA-256 `9932b904…c74f`, verified |
| Original bundle | 13/13 SHA-256 OK; regenerated tables A, B, C and the tree file byte-identical; 3.85 s, 101 MB peak |
| Independent code | Fresh C11 and Python (exact `int`/`Fraction`/`Decimal`), 311 completed jobs, each under 240 MB virtual memory and 12 s |
| Gate 0 | 11 cycles, the \(r=52\) swap (\(h>2^{71}\)) with clipped simulations, the 200-step escape, unit sums mod \(q^6\), CF1 degrees to 64: Appendix A identical |
| Descent series | \(c_{n,j}\) through \(n=64\) (64/64 rows), identity (1) both factors at all 256 coefficient rows including inactive slots, Catalan comparator |
| Inverse trees | 555 counts (5 maps × all/first-hit/unit, \(k\le36\)) and \(B_3\) through \(k=52\): identical |
| Poles (5a) | Checked at **every** unit root mod \(q^m\) (1,350 roots): degree \(<m+h_m\), \(P(1)=1\), no prime-power cyclotomic factor |
| Certificates | Ranks mod 1000003 (48, 40, 44, 49); \(10^{-20}\) enclosures of \(a,R\) for \(q=3,5\); the radius-\(3/4\) algebraic example verified exactly |
| Geometry | Exact \(2\delta(G_N^+)\) for **every** \(N\le2048\) (run-length identical, including the nonmonotone steps and 14 at 2048); dyadic even-prefix isometry through 2048 and exact \(2\delta(D_{2048}^+)=6\); 41/41 witnesses; 4/4 grids; 20/20 comparative values; NAF ball ratio \(\to1.69562\) |
| Proof audit | §§0, 165.1–165.7, 166.1–166.7 and M checked line by line. The saddle, natural boundary, pole theorem, distance formula, flats, asdim \(2\) vs \(3\), \(c_1\asymp1\) and \(c_2\asymp\sqrt{\log\log N}\) were all re-derived |
