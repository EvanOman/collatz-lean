# Stage-2 Certified Dossier #44 — Information in a Forward Orbit and Equilibrium on an Inverse Tree (Continents 155–156)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 122A and Cross-Model Hostile Referee Certification Wave 140; errata `E1–E6` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains open.
>
> **External dependency map (`[R]`):**
> - **Repository input with an external-review flag (load-bearing only for the lower half of $\mathrm{br}=1+1/q$ in §156.1, `E1`):** [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md), Theorem 19.A (1), lower half, which rests on §3.3, Theorem 19.2 and the stationary information engine **Lemma 19.1**. Dossier #19 records a Wave 117 re-audit and **recommends external expert review of Lemma 19.1** before its consequences are cited as established literature. Exactly the following inherit that recommendation: the identification of $\tfrac12\ln(2q+1)$ and $\ln(\sqrt{q+1}+\sqrt q)$ as the Ising and reconstruction thresholds (the coexistence side above $\beta_c$, the reconstructible side above $\beta_{\rm rec}$, and coexistence at $\beta_{\rm rec}$ as stated), the statement $\mathrm{br}=c$ on the integer trees, and the survival of both threshold *values* under the sparse escape control. The same flag is carried by [Dossier #42](./2adic-analysis-and-electrical-networks.md) (`E2` there) and [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) (`E1` there).
> - **Unconditional in §156.1:** the flow criteria (A) and their proofs, uniqueness for $\beta<\beta_c$ and free-state extremality for $\beta<\beta_{\rm rec}$ and at $\beta_c$ (these use only the upper half, Dossier #19 §4), the Haar-Kurtz-random critical bridge and its complexity drop, the unary-ray and free-energy statements, and the certified magnetizations $m_1$. The certificate $m_1\ge0.1347>0$ at $\beta=1.0$ by itself proves coexistence for every $\beta\ge1$ on the $3x+1$ tree at root 1, and Dossier #42's depth-3 policy certificate ($\mathrm{br}>1.30$, multiplier 3) gives coexistence whenever $\tanh\beta>1/1.30$, both without Lemma 19.1. All of Continent 155, §156.2 and §156.3 are independent of Lemma 19.1.
> - **Published input (§155.1 only):** T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, Forum Math. Pi 10 (2022) e12, [arXiv:1909.03562](https://arxiv.org/pdf/1909.03562), Proposition 1.14 with (1.22), (1.26) and the oscillation definition (1.27), pp. 9–11 (checked against arXiv v7). Remark 1.13, (1.25), gives $\mathbf{Syrac}(\mathbb Z_3)$ in exactly the form $A_\infty$ used below.
> - **Other repository inputs:** [Dossier #20](./real-floor-parity-and-shift-synchronization.md) §§20.4–20.5 (real-floor graph and the register family; the register used here is specified in full below), [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md) Theorem 15.11(b) (precedent for the same use of Tao 1.14), [Dossier #28](./conway-frontier-and-tree-automorphism.md) Theorem A (slope alphabet; context only), [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) Theorem 11.1 (context only), [Dossier #42](./2adic-analysis-and-electrical-networks.md) §152.1 (paired-branch lemma, absorbed there as its `E1`), and the protocol and failure-mode taxonomy cited in place. None of these, apart from Dossier #19, is conditional or externally flagged in the cited sections.
> - **Classical context (attribution, not proof inputs; every argument below is proved inline):** R. Lyons, *The Ising model and percolation on trees and tree-like graphs*, Comm. Math. Phys. 125 (1989) 337–353; W. Evans, C. Kenyon, Y. Peres and L. J. Schulman, *Broadcasting on trees and the Ising model*, Ann. Appl. Probab. 10 (2000) 410–433; R. Pemantle and Y. Peres, *The critical Ising model on trees, concave recursions and nonlinear capacity*, Ann. Probab. 38 (2010) 184–206; J. B. Shearer, *On a problem of Spencer*, Combinatorica 5 (1985) 241–245; A. D. Scott and A. D. Sokal, *The repulsive lattice gas, the independent-set polynomial, and the Lovász local lemma*, J. Stat. Phys. 118 (2005) 1151–1261; T. D. Lee and C. N. Yang, Phys. Rev. 87 (1952) 410–419; T. Asano, Phys. Rev. Lett. 24 (1970) 1409–1411; S. A. Kurtz and J. Simon, *The undecidability of the generalized Collatz problem*, TAMC 2007, LNCS 4484, 542–553; R. Dougherty, S. Jackson and A. S. Kechris, *The structure of hyperfinite Borel equivalence relations*, Trans. Amer. Math. Soc. 341 (1994) 193–225 (`M2`).
>
> **Stage-1 autopsy:** [`../autopsies/wave122a-c155-algorithmic-info-dst-and-c156-stat-mech.md`](../autopsies/wave122a-c155-algorithmic-info-dst-and-c156-stat-mech.md). Where its summary differs from this dossier, this dossier governs (`E5`).

**Continents 155 and 156 · Paper proofs and reproducible finite certificates**

**[H]** The frozen claim remains open. No exclusion of all extra cycles or of divergence follows here. No Lean was written. [P] denotes an inline proof, [C] an exact replay result, [R] a located input and [H] an unresolved claim or a proposed step. Combined tags indicate a deduction using those inputs. Information rates use binary logarithms and thermodynamics uses natural logarithms.

**[R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), definitions `step`, `iter`, `Conjecture`] [C]** The target is eventual hitting of 1 for every positive integer. The replay checks SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. **[P]** We use the shortcut $T(2a)=a$, $T(x)=(qx+d)/2$ for odd $x$, with $(q,d)=(3,1)$ unless specified. The skipped positive even value cannot be 1, so first-hit existence is unchanged.

## Abstract and scope

**[P]** A chronological rank code bounds the information in *every* state of an injective integer orbit, including exceptional late returns. Its limiting upper information ratio is exactly the upper counting exponent of the visited set. The binary parity isometry preserves all three randomness notions considered here. **[P][R: Tao, Proposition 1.14, cited in §155.1]** In the ternary past coordinate the pushforward-random class coincides with Haar randomness restricted to units.

**[P]** Lagged orbit equivalence has the Borel degree of $E_0$, with no invariant probability and hence no Borel isomorphism to $E_0$. Periodicity after a finite prefix is $\mathbf\Sigma^0_2$-complete. Both half-density and multiplicative escape are $\mathbf\Pi^0_3$-complete. **[P][C]** For one specified high-dimensional real register the entire escape set is closed, nowhere dense and $\mathbf\Pi^0_1$-complete. **[P]** One altered progression in a fixed affine register program suffices for sharp arithmetic completeness results.

**[P][R: [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md), Theorem 19.A]** The Ising and reconstruction thresholds on the first-hit tree at 1 are $\tfrac12\ln7$ and $\ln(2+\sqrt3)$. (Stage 2, `E1`.) The lower-bound half of this identification inherits Dossier #19's external-review recommendation on Lemma 19.1; the upper-bound half is unconditional. The endpoint tests involve distinct powers of the flow. **[P]** The hard-core lattice gas is unique at every finite positive fugacity on all four integer trees considered. **[P][C]** The carry-free model admits coexistence. The sharp common independence radius of the standard tree and its ordinary integer clips is computable, with certified enclosure $[0.181837070,0.181837553]$. We give a separate two-sided procedure for the fusion graph.

**[H]** Unresolved here are vanishing information ratio on arbitrary divergent integer orbits, a positive all-time logarithmic growth exponent, the exact real negative-sign escape degree, which smoothness alternative holds for the real positive sign, the degree of boundedness for constant odd offsets, the critical endpoint decisions at integer root 1, and the exact carry-free hard-core onset. These are distinctions between the requested conclusions and the results proved below.

## Gate 0 · Two proposed contradictions

**[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3 and [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2, especially Tests 28/28b, 36, 42, 53, 150, 178–179]** The earlier Kolmogorov barrier makes the distinction between descriptive complexity of a whole trace and actual orbit growth essential.

1. **[P] Encoder A.** A fixed counterexample gives a computable stream. A divergent one gives distinct states specifiable by chronological visit rank below a dyadic cap. **[H] Gap 1.** An independent impossibility lemma would need a lower bound above $H_2(\log_3 2)b+O(\log b)$ by an unbounded margin on some states of bit length $b$, or positive linear description rate for the length-$t$ trace against $O_n(\log t)$. An extra cycle would need a growing lower bound on repeated state costs or a superlogarithmic trace cost. **[P] Kill.** Computable sparse steering produces exponential escape with one parity letter. Cycling controls have constant state cost. Full entropy of the ambient shift supplies neither lower bound.
2. **[P] Encoder B.** A missing component leaves the rooted first-hit tree together with a disjoint cycle or one-way path. **[H] Gap 2.** A counting contradiction would require the extra component to force, for example, level growth at least $(4/3+\epsilon)^k$ in the root tree infinitely often against $(4/3)^{k+o(k)}$, or a thermodynamic detector of the missing labels. **[P] Kill.** Even the infinite-tree rate survives a genuinely escaping edit. The boundary laws see only edges present in the component. No location of a spin threshold fills this gap.

**[P]** Both global engines stop at Gate 0. The remainder concerns permanent theory, separate finite tests and a red-team audit. The two gaps are failed bridges.

## 155.1 · Pointwise algorithmic information

### The parity coordinate

**[P]** Write $\Phi(x)_i=T^i(x)\bmod 2$ from $i=0$, low bits first. If two inputs differ by a number of valuation $r>0$, one update multiplies the difference by $1/2$ or $q/2$, reducing its valuation by one. The first differing parity is at $r$. Each length-$n$ map induces an injection between equal finite sets, a permutation. The inverse permutations are compatible by truncation, giving an infinite inverse. Both algorithms are uniform, even by exhaustive inversion, and $\Phi T=S\Phi$ for the left shift $S$. Equal cylinder masses give Haar preservation. This includes both signs, $d=5$, $q=5$ and formal power series with multiplier $1+z$ and divisor $z$.

**[P]** For optimal plain and prefix-free machines, postcomposing with either permutation on the output costs a fixed interpreter with program domain unchanged. Thus for $D=C,K$ and $\Psi=\Phi,\Phi^{-1}$,
$$ |D(\Psi(x){\upharpoonright}n)-D(x{\upharpoonright}n)|\le c_D .$$
Length comes from the output itself. Constructive Hausdorff and packing dimensions in the complexity convention are the liminf and limsup of $K(x{\upharpoonright}n)/n$, hence invariant. In the gale convention, composition with a prefix permutation carries lower semicomputable $s$-gales both ways since children are permuted and the sum rule is unchanged. Both limsup and eventual success are preserved. Martin-Löf tests (uniform effectively open sets of mass at most $2^{-j}$), Schnorr tests (also uniformly computable masses), and Kurtz null sets (effectively closed of mass zero) pull back effectively with unchanged masses both ways. This proves all three equivalences pointwise.

### The ternary law and an effective converse

**[P]** Let $S_i$ be the one-based position of the $i$th one in past bits $w$. Put
$$ A_\infty(w)=\sum_{i\ge1}3^{i-1}2^{-S_i},\qquad \nu=(A_\infty)_*\mu_2 .$$
An input with infinitely many ones computes $j$ digits once the $j$th one is seen. Fair independent gaps have mass $2^{-g}$ at $g\ge1$. Modulo $3^j$ reduce each gap modulo $L=2\cdot3^{j-1}$ with weights $2^{L-g}/(2^L-1)$ for $1\le g\le L$, by geometric summation. The order of 2 is $L$ since cubing $1+3^k u$ for a unit $u$ raises its difference valuation by one, starting at $4$. Thus $\nu$ is computable and supported on units. Eventually zero inputs are individually computable and nonrandom. Pulling back a $\nu$-test by enumerating finite witnesses for each requested output prefix gives a fair-bit test, since the missing domain is null. Every fair Martin-Löf random input therefore gives a $\nu$-random output. This includes $w=\Phi(x)$ at random $x$. Every unit has several possible first gaps with $2^g x\equiv1\bmod3$ and $(2^g x-1)/3$ a unit, by the order modulo 9. This choice continues forever, precluding inversion.

**[R: T. Tao, [Almost all orbits of the Collatz map attain almost bounded values](https://arxiv.org/pdf/1909.03562), (1.22), (1.26), Proposition 1.14, with the oscillation defined in (1.27), pp. 9–11 (`M1`). Also [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md) §0, Theorem 15.11(b)]** For $W_j(x)=3^j\nu(x\bmod 3^j)$, $\|W_n-W_j\|_{L^1(\mu_3)}\le C j^{-2}$ for $n\ge j\ge1$. The gap order in the finite offset can be reversed in law by independence. Averaging over high digits gives $W_j$. This uses the marginal only. The dependence in **[R: [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md), Theorem 11.1; Stage-1 record [Wave 117A autopsy](../autopsies/wave117a-c135-pdiv-matthews-watts-and-c136-adelic-joining.md) §2 (`M3`)]** provides no joint independence.

**[P]** For open $U$, approximation from within by finite unions of cylinders gives $\nu(U)\le 3^j\mu_3(U)+Cj^{-2}$. Put $j=2^m$ and use index $2j+2m$ of a Haar test. For all sufficiently large $m$ the mass is at most $2^{-m}$. A fixed shift suffices, even without a published numerical $C$. This gives a $\nu$-test covering every point failing the original test. Thus **every such output is also Haar Martin-Löf random**. Qualitative absolute continuity alone would not justify this transformation.

**[P] Converse on units.** Fix a rational $0<\eta<1$. The effectively closed set $F$ of units with $W_j(x)\ge\eta$ for every $j\ge1$ has positive Haar mass. Indeed the disjoint first bad cylinders together have $\nu$-mass at most $\eta$, and the preceding bound implies absolute continuity. On $F$, a $\nu$-test converts to a Haar test by retaining from each open enumeration only cylinders with $W_j\ge\eta$ (refine to at least one digit), then shifting indices. The mass bound follows by disjointizing via maximal retained cylinders. Every Haar random point of $F$ is therefore $\nu$-random.

Every Haar random unit hits $F$ by a forward power of 2. Use normalized Haar measure $\mu$ on units. If $V$ is clopen and depends on $j\ge1$ digits, then
$$ L^{-1}\sum_{i=0}^{L-1}\mu(V\cap 2^{-i} F)=\mu(V)\mu(F) $$
by transitivity at level $j$. Choose a rational $0<\delta<\mu(F)$. A unit avoiding $F$ forever, if in $V$, lies in the effectively open intersection of $V$ with the complements of all $L$ translates. This has measure at most $(1-\delta)\mu(V)$. Split this open set effectively into disjoint clopens by taking new differences as enumerated, and iterate on every piece starting with all units. At stage $k$ the union has mass at most $(1-\delta)^k$, furnishing a test. Multiplication by $2^i$ preserves Haar randomness by computable permutation. Finally $\nu(2^i U)\le2^i\nu(U)$ by conditioning on $i$ initial zeros. A failed $\nu$-test at $x$ would also give one at $2^i x$. Hence the random classes coincide on units. Multiples of 3 separate the global classes.

### A rank code that covers late dips

**[P]** Write $x_t=T^t(n)$ for fixed positive $n$. For $D=K,C$ the parity prefix and the entire ordered trajectory through time $t$ each cost $D(t)+O_n(1)$, since length recovers $t$. The state costs at most that. Equality up to $O_n(1)$ holds for an injective orbit, by running until that state appears. Bounded orbits are eventually periodic, giving $O_n(1)$ state cost. Self-delimit a binary integer's length by giving the length of that length in unary followed by its binary digits, then append the integer. This gives $K(t)\le\log t+2\log\log t+O(1)$ for $t\ge2$. Both dimensions of every fixed integer parity stream vanish. An exponential subsequence $x_t\ge 2^{ct}$ has cost ratio $O_n(\log t/(ct))$. A fair walk recorded by increments has a different budget. Fewer than $2^{t-u}$ strings can have cost below $t-u$ for each machine. For $u=\lceil2\log(t+1)\rceil$ these bad events are effectively open with effectively summable bounds. Their unions beyond computable cutoffs form a Martin-Löf test, giving linear cost up to logarithms on random streams.

**[P]** Suppose the orbit escapes. It is injective by determinism. Write $N_b=\#\{t:x_t<2^b\}$, $a=\log_3 2$, $h=H_2(a)=-a\log a-(1-a)\log(1-a)$ and $\beta=\log((1+\sqrt3)/\sqrt2)$. Then
$$
 N_b\ll 2^{hb},\qquad
 D(x_t)=D(t)+O_n(1)\le h\log x_t+O_n(\log\log(4x_t)),\qquad h<\beta<1 .
$$
Indeed, for $x<2^b$ having $j$ ones at positions $i_l<b$ in the next $b$ updates,
$T^b x=3^j2^{-b}(x+\sum_{l=1}^j 2^{i_l}/3^l)<2\cdot3^j$.
At most $N_{b-1}$ distinct images are below $2^{b-1}$. Therefore $N_b-N_{b-1}$ is bounded by the binomial sum over $j\ge a(b-2)$ by prefix bijectivity. Weighting by $r^{j-a(b-2)}\ge1$ gives $r^{2a}((1+r)r^{-a})^b$ for $r>1$. The unique minimum is at $r=a/(1-a)$ by differentiation, giving base $2^h$. Taking $r=\sqrt3$ gives $2^\beta<2$ by squaring. Strict separation follows also from the certified intervals below. Sum geometrically.

To encode any state give $b$ its bit length, then the **chronological** rank of this visit among all visits below $2^b$. A decoder with $n$ built in runs until that many visits have occurred. The finite cap need never be recognized as exhausted. Coding $b$ and the rank self-delimited costs $\log N_b+O(\log b)$, proving the bound even at exceptional times.

**[P] Sharp interpretation.** Put $\delta=\limsup_b b^{-1}\log N_b$. Then
$$ \liminf_t D(x_t)/\log x_t=0,\qquad
\limsup_t D(x_t)/\log x_t=\delta\le h .$$
For the liminf run to the first crossing of $2^b$, at cost $O_n(\log b)$ for a state of at least $b$ bits. The rank proof gives the upper limsup. Among $N_b$ distinct strings one needs at least $\lfloor\log N_b\rfloor$ bits. Such witnesses leave every finite set as $N_b\to\infty$, giving the reverse inequality. Thus vanishing on the entire orbit is **exactly** subpower growth of its visited set. **[H]** We have no proof of that growth condition. The rank method also gives, at every sufficiently large time,
$\log x_t\ge (D(t)-O_n(\log(D(t)+2)))/h$
by inverting the increasing upper bound. It is sensitive to simple times.

**[P]** For $t\in[2^m,2^{m+1})$ at most $O(2^m/m^2)$ times have $\log x_t<(m-2\log m)/h$, directly by $N_b$. The exceptions have finite harmonic sum and zero density. Thus $\log x_t/\log t\ge1/h-o(1)$ off this exceptional set, and the sorted states satisfy $x_{(j)}\gg j^{1/h}$. Summing $2^{1-b}N_b$ gives $\sum_t1/x_t<\infty$. None of these bounds orders the times of the exceptions. Indeed even a computable injection with $N_b=O(b)$ can take value $2^{2k}$ at $t=2^{2^k}$ and $2^{2t+1}$ elsewhere. The growth ratio there has liminf zero. **[H]** This example tests the counting inference only. For the actual rule we have no positive constant lower bound at all times for $\log x_t/\log t$, nor a claim of optimality for the density-one exponent.

### Controlled finite observations

**[P] Protocol.** For a word $w$, $p_w(k)$ counts distinct overlapping contiguous factors, without cyclic wrapping. For a tail of period $p$ after a preperiod $u$, the first $u+p+k-1$ symbols suffice for the infinite count because every later start repeats one of these phases. The exhaustive LZ76 parse uses the shortest phrase with no occurrence starting earlier, allowing a source to overlap the phrase. Count the final remainder once even if reproducible. At index $i$, length $h$ is reproducible exactly when the substring starting there occurs in the prefix ending just before index $i+h-1$ (exclusive). This initial segment of lengths can be searched by bisection.

For the finite-state block diagnostic take $M=\lfloor |w|/4\rfloor$ nonoverlapping 4-blocks aligned at zero and counts $c_j$ in lexicographic order. The reported number is the floor of
$$ \frac{10^4}{4M}\log_2\left(\frac{M^M}{\prod_{c_j>0}c_j^{c_j}}\right). $$
The counts in `info.data` specify this entropy exactly, alongside the binary words and phrase lengths. To enclose the logarithm, normalize the argument to $[1,2)$ and square, renormalizing by 2 when necessary. Each step gives one binary digit because the log doubles. The code rounds both ways on a $2^{-160}$ grid, checks that each comparison is unambiguous and stops when the full interval forces the same scaled floor. This is a finite block statistic. For eventual periodicity the asymptotic block entropy per letter vanishes as block length increases since there are at most $u+p$ factors. A finite-state encoder knowing a fixed eventual period can also encode long prescribed period blocks by a flag, escaping to the raw block on mismatch, for arbitrarily small asymptotic rate with a sufficiently large fixed block buffer.

**[P] Control definitions.** For each constant integer map iterate to first repeat, verifying cycle closure also by $x(2^S-q^K)=d\sum_j2^{i_j}q^{K-j}$ where $i_j$ indexes the $j$th one starting with $j=1$. For $3x+5$ at 187 check that the gcd of the sum with the denominator is the denominator divided by 5. In the carry-free law represent coefficients low to high as mask bits, halve by shifting and use $((1+z)x+d)/z$ on odd inputs. Enumerate cycle minima reached from masks 1 through 63.

On the separate sparse control start at 7 and use $d(x)=7$ on ray elements congruent to 1 modulo 4, $d=1$ elsewhere. At $x\equiv3\bmod4$ the natural numerator is already 2 modulo 4. Otherwise the edited numerator is 2 modulo 4. Inductively all ray states are odd and each exceeds $3/2$ times its predecessor. Hence the rule is computable by advancing to the queried height and edits only $O(\log X)$ inputs below $X$. A distinct two-edit control sets $d(5)=d(11)=7$, giving the shortcut cycle $5,11,20,10$. Neither edit needs to extend to a 2-adic isometry.

**[C]** In `info.out` the glide stops immediately before the first state below the seed, hit1 before the first 1, and full uses the actual preperiod and 32 periods. Other cycles use 64 periods. The infinite counts after the bar apply to the full stream. The last lines give length-11 prefix permutations, a binomial check and the minimum and maximum masses on unit residues of the ternary law. The label 0 as a multiplier denotes the carry-free rule here. The two largest hit1 samples have high observed 4-block rates even though the full streams have effective dimension zero. The ray has all ones and two phrases by overlap. In the line `ray edits,final bit length` the bit length is that of the state after step 2048; the last streamed state has 1201 bits (`M4`).

```text
name length ones LZ76 H4rate_x10000 p1..p8 p12 p16 | infinite p (when known)
hit1-27 70 41 14 8637 2 4 8 16 27 43 55 60 59 55 | -
glide-27 59 37 12 7597 2 4 8 15 25 37 46 50 48 44 | -
full-27 133 73 15 6796 2 4 8 16 27 43 57 65 71 71 | 2 4 8 16 27 43 57 65 71 71
hit1-703 108 62 18 8228 2 4 8 16 32 59 79 92 97 93 | -
glide-703 81 51 14 7460 2 4 8 16 29 42 54 65 70 66 | -
full-703 171 94 19 7640 2 4 8 16 32 61 83 98 109 109 | 2 4 8 16 32 61 83 98 109 109
hit1-837799 329 195 40 9414 2 4 8 16 32 61 104 161 294 314 | -
glide-837799 105 66 16 8904 2 4 8 16 31 46 61 74 93 90 | -
full-837799 392 227 41 9007 2 4 8 16 32 61 104 162 306 330 | 2 4 8 16 32 61 104 162 306 330
hit1-1152921504606846975 550 309 60 9614 2 4 8 16 32 64 127 214 462 487 | -
glide-1152921504606846975 205 129 25 8133 2 4 8 16 32 62 100 128 146 146 | -
full-1152921504606846975 613 341 62 9437 2 4 8 16 32 64 127 216 474 503 | 2 4 8 16 32 64 127 216 474 503
3x(-1)-5 192 128 3 3962 2 3 3 3 3 3 3 3 3 3 | 2 3 3 3 3 3 3 3 3 3
3x(-1)-17 704 448 5 7739 2 4 7 9 11 11 11 11 11 11 | 2 4 7 9 11 11 11 11 11 11
3x(5)-187 1728 1088 8 9385 2 4 8 16 21 26 27 27 27 27 | 2 4 8 16 21 26 27 27 27 27
5x(1)-13 448 192 4 7018 2 4 6 7 7 7 7 7 7 7 | 2 4 6 7 7 7 7 7 7 7
5x(1)-17 448 192 5 6304 2 4 5 6 7 7 7 7 7 7 | 2 4 5 6 7 7 7 7 7 7
3x(edit)-5 256 128 4 0 2 4 4 4 4 4 4 4 4 4 | 2 4 4 4 4 4 4 4 4 4
CF(1)-1 64 64 2 0 1 1 1 1 1 1 1 1 1 1 | 1 1 1 1 1 1 1 1 1 1
CF(13)-1 192 128 3 3962 2 3 3 3 3 3 3 3 3 3 | 2 3 3 3 3 3 3 3 3 3
CF(13)-13 64 64 2 0 1 1 1 1 1 1 1 1 1 1 | 1 1 1 1 1 1 1 1 1 1
CF(31)-1 256 192 4 0 2 3 4 4 4 4 4 4 4 4 | 2 3 4 4 4 4 4 4 4 4
CF(31)-31 64 64 2 0 1 1 1 1 1 1 1 1 1 1 | 1 1 1 1 1 1 1 1 1 1
CF(35)-1 320 64 4 5804 2 3 4 5 5 5 5 5 5 5 | 2 3 4 5 5 5 5 5 5 5
CF(35)-7 192 128 3 3962 2 3 3 3 3 3 3 3 3 3 | 2 3 3 3 3 3 3 3 3 3
CF(35)-13 128 64 3 0 2 2 2 2 2 2 2 2 2 2 | 2 2 2 2 2 2 2 2 2 2
CF(35)-35 64 64 2 0 1 1 1 1 1 1 1 1 1 1 | 1 1 1 1 1 1 1 1 1 1
ray7 2048 2048 2 0 1 1 1 1 1 1 1 1 1 1 | 1 1 1 1 1 1 1 1 1 1
ray edits,final bit length 1041 1202
parity11 3 1 2048
parity11 3 -1 2048
parity11 3 5 2048
parity11 5 1 2048
parity11 0 1 2048
parity11 0 13 2048
parity11 0 31 2048
parity11 0 35 2048
binomial checks b=2..256 PASS
Syracuse 1 2 1/3 2/3
Syracuse 2 6 2/63 22/63
Syracuse 3 18 1598/262143 46570/262143
Syracuse 4 54 32229341141792/18014398509481983 1616522870274070/18014398509481983
Syracuse 5 162 371291595807444959983626061708187594568142424/835143792760515953259248475837876011231961453129 264099418814260408900319939328705173381982894058/5846006549323611672814739330865132078623730171903
```

## 155.2 · Descriptive complexity

### Equal degrees and different equivalence relations

**[P]** Let $E_0$ mean eventual agreement at equal indices on binary sequences. The conjugacy identifies $E_T$ with $E_s$ defined by $\exists j,k\ S^jx=S^ky$. This is a countable Borel relation, a countable union of closed sets with countable sections. It is **bireducible with $E_0$, hyperfinite and nonsmooth, but not Borel isomorphic to $E_0$**. Here a Borel reduction preserves and reflects membership in the relation. Hyperfinite means an increasing union of finite-class Borel equivalences.

**[P]** For the easy reduction concatenate the blocks $1\,0^{2i+1+x_i}$ for $i=0,1,\ldots$. A common tail aligns the 1s, and each gap recovers both its index and its bit. This continuously reduces $E_0$ to $E_s$.

For the reverse reduction let $z$ be the lexicographically least sequence whose every prefix occurs infinitely often in $x$. Construct it greedily, extending a recurrent word by 0 if that remains recurrent and by 1 otherwise. This is Borel, and unchanged after deleting or adding any finite prefix. If $x$ is eventually periodic, its $z$ is the least rotation of the repeating tail, and equality of $z$ exactly detects equivalence on this piece. Use the sequence of symbols $(0,z{\upharpoonright}m)$ there, with $m\ge1$.

For a non-eventually-periodic sequence put $p_m$ equal to the first index at which the suffix begins with $z{\upharpoonright}m$ **and differs from $z$**. At most one suffix equals $z$, so $p_m$ is finite. These Borel indices are nondecreasing and tend to infinity, as a bounded limit would give a forbidden exact match. Use symbols
$$ (1,z{\upharpoonright}m,x[p_m,p_{m+1})) .$$
After a finite shift the selected indices shift by the same amount for all large $m$, because every discarded starting index eventually fails the test. Conversely eventual equality of symbols gives equality of tails by concatenation, including any empty intervening blocks. To ensure injectivity give one extra initial symbol containing $x[0,p_1)$, or in the periodic case a finite code for $x$. Encode every symbol in a fixed countable alphabet by a single 1 in its row of a binary array and flatten by any pairing bijection. This injectively reduces $E_s$ to $E_0$, since finitely many differing rows change finitely many bits and infinitely many differing rows change infinitely many. Pull back agreement beyond coordinate $m$ to get finite-class approximants.

If an invariant Borel classification of $E_0$ by reals separated classes, inverse images of basic open sets would be invariant under finite bit changes. Such an event is independent of every finite initial cylinder by flipping those bits, hence independent of itself by approximation with finite unions of cylinders. Its fair mass is zero or one. A countable separating base then forces one class to have full mass, impossible for countable classes. Finally fair mass is invariant under all Borel bijections between subsets with graph in $E_0$, by partition into the countably many finite flip patterns. No such probability exists for $E_s$ because both embeddings $x\mapsto0x,1x$ would have full-measure disjoint images. Isomorphism would preserve existence of this probability.

### Three exact Wadge degrees

**[P] Benchmarks.** Completeness uses continuous reductions from subsets of Cantor or Baire space, equivalently zero-dimensional Polish tests via a countable clopen base. FIN, the strings with finitely many ones, is $\mathbf\Sigma^0_2$-complete. Indeed for $\bigcup_i F_i$ with $F_i$ closed, at stage $s$ take the least $i\le s$ whose closed set still meets the current length-$s$ cylinder, default $s+1$. The guess is nondecreasing and stabilizes exactly on the union. Output a 1 on strict increases. On a general zero-dimensional space use the partition by the first $s$ clopens. Taking countably many such rows shows that **every row finite** is $\mathbf\Pi^0_3$-complete. In column $s$ output the least $i\le s$ with a 1, default $s+1$. The resulting sequence $a_s$ tends to infinity exactly in the desired case. Thus $C_3=\{a:a_s\to\infty\}$ is complete as well, by its immediate upper bound. In contrast, infinitely many ones in *each* row is only a $G_\delta$ condition.

For strictness construct universal open subsets of Cantor space squared by using parameter bits to select basic cylinders. Complement gives a universal closed set. Taking unions over countably many parameters packed into one, then complementing, gives universal sets at each successive finite level. Diagonal negation of a universal set lies in the dual class and cannot be any section. This separates the classes used here.

**[P] Eventually periodic points.** Countable, hence $\mathbf\Sigma^0_2$. Place input bits at positive square positions and zero elsewhere. Finite support gives eventual zeros. Infinite support gives infinitely many ones with unbounded gaps, impossible for eventual periodicity. This reduces FIN.

**[P] Odd frequency.** With $K_t$ the odd count (distinct from description length), $K_t/t\to1/2$ is $\mathbf\Pi^0_3$ by eventual closed tolerances $1/j$. Given $a\in\omega^\omega$, concatenate phases $s=1,2,\ldots$. In phase $s$ repeat $(10)^{a_s}1$ until the phase length is at least $s$ times the preceding total plus one. Each block has excess of ones over zeros equal to one and each partial block excess at most one. If $a_s\to\infty$, for any $\epsilon>0$ sufficiently late full blocks have excess at most $\epsilon$ times length, and there is only one partial block at any cutoff. Otherwise infinitely many dominant phases have $a_s\le M$ for some fixed $M$, giving endpoint excess fraction at least $(s/(s+1))/(2M+1)$. This continuously reduces $C_3$.

**[P] Multiplicative escape.** The set $3^{K_t}/2^t\to\infty$ is $\mathbf\Pi^0_3$ by eventual integer lower bounds. In binary log height $H$ start at 0. At stage $s$ append at least one 1 and continue with ones until $H\ge a_s$ (increment $\log_2(3/2)>0$). Append zeros while $H\ge a_s+1$ (decrement 1). The endpoint lies in $[a_s,a_s+1)$ and no intermediate height lies below both endpoints of the stage. Hence escape is equivalent to $a_s\to\infty$. Each stage is finite and uses only the current and previous input coordinates. All three reductions to the parity space compose continuously with $\Phi^{-1}$. The two $\mathbf\Pi^0_3$ predicates have the same Wadge degree even though frequency $1/2$ forces exponential decay of the multiplier.

### Real floors, coalescence and escape

**[P]** Write $F$ for the map on $[0,\infty)$ using $x/2$ on even floors and $(3x+d(n))/2$ on odd floors $n=\lfloor x\rfloor$. Work on the invariant interval $[1,\infty)$ for escape. Let $f=x-n$, $w=n\bmod 2$, $s=3^w/2$, $A_t=\prod_{j<t}s_j$. Then
$$n'=F(n)+c,\quad f'=sf-c,\quad c=\lfloor sf\rfloor,\qquad
 f_t/A_t=f_0-\sum_{j<t}c_j/A_{j+1}.$$
A carry needs an odd floor and $f\ge2/3$. For positive offsets $f/x$ is nonincreasing, and a carry reduces it by at least a factor of three since $(sf-1)/(sf)\le1/3$. For either constant sign, and also for the example below, each iterate is affine with positive slope on countably many half-open pieces. Off the countable set $D$ of points ever hitting an integer, every iterate is continuous. On this $G_\delta$ subspace,
$$E=\bigcap_{b\ge1}\bigcup_N\bigcap_{t\ge N}\{x:F^t x\ge b\}$$
is $\mathbf\Pi^0_3$. Intersecting an ambient $\mathbf\Pi^0_3$ set with this subspace and adjoining the countable $E\cap D$ keeps the same upper class. Simply treating the displayed level sets as closed on the whole line would be invalid.

**[P] Full images and orbit relations.** Start in a full cell $[n,n+1)$ with current image $[m,m+r)$, $m=n$, $r=1$. Map it to $[F(m),F(m)+sr)$. For $sr>1$ emit the first unit cell as an edge from $n$ to $F(m)$ and continue the row with the right remainder. Otherwise continue with the entire image. At positive time every current width has odd numerator over a positive power of two, so equality at the split is impossible. The edge includes its finite itinerary and is labelled by the least floor along it, endpoints included. This extends the construction in **[R: [Dossier #20](./real-floor-parity-and-shift-synchronization.md), §20.4, “The increasing graph”]**.

**[P]** For $d=-1$ on $[1,\infty)$, $A_t\to\infty$ on every orbit. Indeed
$$ A_t=(x_t/x_0)\prod_{j<t,\,w_j=1}(1-1/(3x_j))^{-1}.$$
Either $x_t\to\infty$ or some compact interval is visited infinitely often. In the latter case halving leads to infinitely many bounded odd floors, and the product diverges. A trajectory that never takes an emitted edge would remain in a right remainder sharing the excluded right endpoint of its initial cell, of initial-coordinate width at most $1/A_t$, impossible. Conversely an infinite path gives nested half-open cylinders, each ending strictly inside its parent. There is a point in the intersection by taking the supremum of left endpoints. The widths shrink to zero by the derivative bound along this point. Path to point is continuous, and the inverse is Borel by half-open testing. Escape is exactly divergence to infinity of the sequence of edge labels.

**[P]** For $d=+1$ all edges strictly increase the vertex because the slope at emission exceeds one and the accumulated offset is nonnegative. On unbounded orbits $\sup A_t=\infty$. Infinitely many carries give this by the fractional identity. After a last carry an unbounded floor path is an injective integer orbit with summable reciprocals by the shell estimate, so $x_t/A_t=x_0\prod_{j<t,\,w_j=1}(1+1/(3x_j))$ stays bounded while $x_t$ is unbounded. The same cylinder argument therefore codes exactly the unbounded orbits by infinite paths, since visiting strictly increasing vertices forces unboundedness. For the singleton assertion, if two points survived the same cylinders then their separation at every intermediate step would also be less than one, contrary to unbounded slopes.

**[P]** In either coding two orbits meet with a lag precisely when their edge sequences eventually agree with a lag. At a real meeting the two current half-open images are nested since they have the same integer left endpoint. Until the smaller one next takes an emitted full unit, the containing image stays nested after restricting to the common output floor. At that emission the two paths reset to the same full cell. The converse follows from singleton intersections. Hence the relation here reduces to binary lagged tail equivalence by numbering edges and coding edge $j$ by $10^j$. A common binary tail aligns at a future 1. The relation is countable and hyperfinite by the binary result (on paths the code is injective).

**[P]** For $-1$ this gives exactly the $E_0$ degree. On the section $x=1+z$, $0<z<1/5$, a block of $j$ expansions and one halving has inverse $z=(2/3)^j(1+2z')$ for $j=5,6$. Both inverses take $[0,1/5]$ strictly inside the section with disjoint images. The branches give precisely $j$ odd steps followed by that even step, since $1\le1+2z'<3/2$ on the coded compact set. Thus arbitrary sequences of 5 and 6 embed by contracting compositions, and a meeting synchronizes the future marked visits immediately after even steps. This continuously embeds binary lagged tail equivalence.

**[P]** For $+1$ the bounded part is smooth. Odd floors occur infinitely often on $[1,\infty)$, decreasing $f/x$ by a factor at most $3M/(3M+1)$ on an orbit bounded by $M$. Hence $f\to0$, carries cease and the floors enter an integer cycle. At its smallest member take the eventual fraction modulo multiplication by powers of the lap multiplier $q=3^K/2^S<1$ (strict by the positive accumulated offset). Record zero separately and otherwise normalize to $[q,1)$. This and the cycle distinguish exactly the meeting classes by aligning laps. The choices are Borel using the countable tests for a final carry-free periodic floor tail. Below 1 the action for either sign is halving, also smooth. For a canonical representative shrink each normalized fraction by the first nonnegative power of the lap multiplier making every fractional iterate on one lap less than one. Below 1 normalize positive points into $[1/2,1)$, keeping zero separate. These smooth pieces are hyperfinite directly by exhausting each class by finite subsets, enumerating the countable affine inverse images of all forward iterates of the representatives. On the full half-line the singleton class of zero already forbids isomorphism to $E_0$.

**[P]** For either sign the combined relation reduces to $E_0$ by assigning a distinct, infinitely repeated tag to each invariant piece and repeating every bit of a smooth complete invariant infinitely often on the smooth pieces. On $[1,\infty)$ neither relation admits an invariant probability. Indeed the doubling embedding has graph inside the relation and sends the entire domain onto $[2,\infty)$, so the first dyadic interval would be null. Its doubles cover the domain. This also rules out isomorphism with $E_0$ on the restricted domain.

**[P] Exact alternative for $+1$.** Call two different finite edge paths with common initial and terminal vertices a diamond. An infinite consecutive chain of diamonds embeds $E_0$ continuously by independent binary choices. The vertices strictly increase, so any alignment agrees on all subsequent common junctions. Otherwise every path has a tail with a unique finite route between any two of its vertices. Indeed arbitrarily late failures would give disjoint successive diamonds, joined by including the intervening path in both choices. Two such rigid tails with the same start in the same class agree everywhere, by taking arbitrarily late common endpoints. Select the rigid path of least possible starting vertex in each class. This is Borel by enumerating finite prefixes of all suffixes, testing rigidity by countably many finite routes and minimizing the start. Thus absence of an infinite chain gives smoothness. **[H]** Which case occurs for the ordinary positive sign remains undecided here.

**[P] Negative-sign escape test.** If there exist increasing vertices $v_i$ with finite routes in both directions between $v_i,v_{i+1}$ whose minimum labels tend to infinity, then $E$ is $\mathbf\Pi^0_3$-complete. On input $a\in\omega^\omega$, at $v_i$ descend to $v_{\min(i,a_i)}$, return to $v_i$, then advance. The path depends continuously on $a$ and escapes exactly for $a_i\to\infty$. **[H]** No such ladder has been established. The exact negative-sign escape degree remains open here. Even emptiness would exclude positive Mahler $Z$-numbers, since **[P]** $x=1+2u$ follows the all-odd escaping orbit $1+2(3/2)^tu$ if $u>0$ and all $\{(3/2)^tu\}<1/2$.

**[C][P]** No start of $[1,8193)$ escapes for $-1$. In real.py, the minus routine processes the initial 8192 cells, adding every emitted full cell and stopping a row as soon as the remaining image lies in a listed cell after at least one step. This closes 18,421 cells in at most 470 steps per row with 13,386 splits. (Stage 2, `E6`.) Rows are processed largest unprocessed cell first. The family size 18,421 and the maximal floor are independent of the processing order; the split count and the maximal row length are not (breadth-first gives 13,309 splits and 448 steps). The no-escape conclusion holds under every order. Every orbit in the cover keeps reentering the cover, never exceeding floor $115822410943684587303994732$ between returns. No acyclicity assumption enters this bound. The two-symbol bounded subsystem does not deliver escape hardness.

### A closed escape set of dimension above nine tenths

**[R: [Dossier #20](./real-floor-parity-and-shift-synchronization.md), §20.5, Register, Integer dynamics and Certified example; register parameters program(10,6,12,53)]** Specify the register since the dossier permits different choices. (Stage 2, `E2`.) The residue choice is stated in full in the definition below, and that statement is authoritative. Its Stage-1 source was a Wave 110B working script that is not part of the repository; the referee confirmed the residues against it and recomputed every consequence from the definition below. **[P][C]** On this choice $E$ is closed, nonempty and nowhere dense, hence $\mathbf\Pi^0_1$-complete for continuous reductions from zero-dimensional Polish spaces. On the exhibited Cantor subsystem it is the entire space.

**[P] Definition.** Write
$$r=(1,2,3,4,5,6,7,8,9,11,0),\quad v_i=(r_i+1)/64\pmod{53}\quad(1\le i\le10),\quad
 w=(12,13,14,16,17,18,19,21,22,23,24).$$
For an odd floor outside the trap below prescribe $F(n)$ modulo $(53,128)$ as follows. From $r_{i-1}$ use $(r_i,63)$, from each $v_i$ use $(w_1,1)$, from $w_j$ use $(w_{j+1},1)$ with $w_{12}=r_0$, and elsewhere use $(0,0)$. Choose the unique $d=1+6j$, $0\le j<53\cdot128$, realizing this by invertibility of 3. On the forward hull of $1,\ldots,40704$ for the baseline, use the baseline itself, with odd offsets 1 on $1\bmod4$, 7 on $3\bmod4$, except 43 at 7. Its odd outputs are even, and two steps decrease odd $n>7$, while $3,5,7$ go to $4,4,16$ in two steps. All integers in the hull reach 1. **[C]** The hull has 44,097 floors up to 61,058, with no odd floor above 40,704. **[P]** Outside it, without carries, a chain of at most 22 scripted odd steps reaches a default odd floor. Default outputs are divisible by $128\cdot53$. Subsequent odd floors remain default until the hull, and decrease between odd visits since $d\le40704<n$. Hence all integer orbits reach 1.

**[P]** A real orbit is bounded if it ever reaches a sufficiently small fraction at a given fixed floor, by following the integer itinerary until the contracting $1,2$ cycle. In the hull $f<2/3$ suffices, since odd steps are followed by even steps. An orbit with finitely many carries is bounded. With infinitely many carries the fraction-to-height ratio tends to zero, so a bounded subsequence would force capture. Thus unboundedness equals escape. This already gives $G_\delta$ escape, since the basin is a countable union of affine half-open pullbacks of the small-fraction windows.

**[P][C] Closedness requires a left-limit check.** Consider $x$ just below any integer $\ge2$. After $h$ initial halvings it has odd floor and fraction approaching $2^{-h}$ from below. If the odd floor is in the hull and $h\ge1$, capture follows. At $h=0$ in the hull the baseline carry goes to an odd floor with fraction approaching $1/2$ from below, so either capture follows there or we have reduced to an odd floor above 40,704.

For such high starts, up to the first carry the scripted chain increases height, or a default step without carry permanently contracts the fractions between successive odd visits outside the hull. At that default step the output is a multiple of $128\cdot53$ and any intervening hull entry during halvings is safe, since the first halving takes the fraction below $1/2$. After a first carry, $f/x\le 1/(3\cdot40704)$, so **any** hull entry is safe by $61059/(3\cdot40704)<2/3$. We may consequently follow the high rules until the first default without carry, stopping successfully if the hull is reached earlier.

**[C]** In real.py, trace tracks the exact limiting dyadic fraction. At each odd step multiply by $3/2$ and subtract the carry. No tie is possible because the numerator remains odd. Without carry take the prescribed residue, stopping on a default. With carry from output residue $y\bmod53$, replace $y$ by $(y+1)/2^e$ and halve the fraction $e$ times, with $e=6,1,0$ for prescribed outputs $63,1,0\bmod128$, respectively. All $32\times14$ tests for $0\le h\le13$ stop within 3,108 odd steps, including the final default. Larger $h$ need no test since $(3/2)^{23}<2^{14}$. Strict finite decisions persist on a left neighborhood. **[P]** Thus every integer has bounded germs on both sides within the domain, including the right side by integer termination. Any point ever landing on an integer has a bounded neighborhood by continuity up to its first such landing. Other bounded points enter the interior of a capture window through a continuous iterate. This proves closedness. An interval of escape could never hit an integer, so all iterates would be affine there with image length at most one. Infinite carries force unbounded slopes, a contradiction.

**[P][C]** Finally, at a sufficiently high odd root $r_0$ (above $64\cdot61059$), the inverse fraction branches
$$f=(2/3)^i(1+f'/g),\quad g=(3/2)^{12}/64>2,\quad 1\le i\le10$$
have disjoint closed images in $(0,1)$. The first carry at odd step $i$ leads via six halvings to $v_i$, then twelve carry-free odd steps reach the root residue with fraction $f'$ on the invariant set. The lap multiplies height by at least $(3/2)^i g$, and the intermediate minimum is at least one sixty-fourth of the starting height. All coded points escape. For ratios $p_i=(2/3)^i/g$, the sum of $p_i^{9/10}$ rounded down individually to millionths is $1170802/10^6$. Thus $\sum p_i^s=1$ at some $s>9/10$. Give each cylinder mass equal to its length to the power $s$ in unit coordinates. Stopping at the first length below $\rho$ gives disjoint intervals of length at least $\rho\min p_i$, so any $\rho$-interval has mass $O(\rho^s)$. Summing over an arbitrary interval cover gives the dimension lower bound. For hardness, send the all-zero sequence to a coded point, and sequences whose first 1 is at $j$ to a complement point at distance below $2^{-j}$. This continuous reduction works for every closed predicate by first flagging prefixes whose cylinders miss the predicate.

### Integer quantifiers and completeness with one exceptional residue

**[P] Normal forms.** Let $x_s=F^s(n)$ for a uniformly computable deterministic self-map of the positive integers. Use decidable matrices, or encode finite runs by their computation histories. A cycle avoiding 1 has a finite witness $n,k>0$ with $x_k=n$ and $x_j\ne1$ for $j<k$. Thus **NoNontrivialCycles** has a $\Pi^0_1$ form. For the frozen step this is precisely forbidding periodic points outside $\{1,4,2\}$, since those three form one cycle. The shortcut contracts the compulsory halving after each odd update, preserving visits to 1, boundedness and the cycle test. In particular the removed intermediate even values are twice the following states. [R: [`Collatz/Statement.lean`](../../Collatz/Statement.lean), definitions `step`, `iter`, `Conjecture`, and [`Collatz/Wave10/TwoAdicConjugacyAndTransfer.lean`](../../Collatz/Wave10/TwoAdicConjugacyAndTransfer.lean), definitions `NoNontrivialCycles`, `NoNontrivialShortcutCycles`.]

**[P]** A repeat forces eventual periodicity. With no repeat every finite initial segment of the state space receives finitely many visits, so $x_s\to+\infty$. Consequently the literal $\Pi^0_3$ boundedness formula $\forall n\,\exists B\,\forall s\;(x_s\le B)$ and the negation of existence of an escaping orbit both reduce to
$$
 \forall n\,\exists i<j\quad x_i=x_j .
$$
This is $\Pi^0_2$, as is **Conjecture** in its frozen form $\forall n>0\,\exists s\;(x_s=1)$. A specified start escapes by a $\Pi^0_1$ test, so existence of escape is $\Sigma^0_2$. All-start reach-1 is the conjunction of no cycle avoiding 1 and no escape. These are syntactic bounds for the fixed sentences. A sentence with no varying instance has a single truth value and cannot give a nontrivial complete index set.

**[P] One exceptional residue theorem.** There exists a fixed positive-integer periodic affine table $F_*$ sending every start eventually to its fixed point 1, and one fixed replacement rule. In the family obtained by replacing an entry on **one** progression modulo $2\cdot3^k$, the following degrees under computable many-one reduction hold, even for the explicit computable sequence of progressions below.

* [P] No cycle avoiding 1 is $\Pi^0_1$-complete.
* [P] All starts bounded, no divergence and all starts reaching 1 are each $\Pi^0_2$-complete. Existence of a divergent orbit is $\Sigma^0_2$-complete.
* [P] With the start supplied, reaching 1 and boundedness are each $\Sigma^0_1$-complete, and escape is $\Pi^0_1$-complete.

**[P]** Every rule is of the form $(a x+b)/d$ with slope in $\{2,3/2,1/3\}$. The integer offsets $b$ come from a fixed finite set, independent of the index. The first altered point tends to infinity. [R: [Dossier #28](./conway-frontier-and-tree-automorphism.md), Theorem A, gives the alphabet for unrestricted variable tables; its all-start clause follows the Kurtz–Simon trial-bound pattern (`M2`, `M3`).] The additional issue here is how one varying slot can validate an unbounded program number at every trial, including from arbitrary initial states.

**[P] Proof, the computation.** Enumerate machines $M_e$ by finite descriptions. Totality on inputs is $\Pi^0_2$-complete, since for any decidable predicate $D(z,i,j)$ one can produce the code searching for $j$ on input $i$ with $z$ hardwired. Nonhalting on blank input is $\Pi^0_1$-complete by searching for a violation of a universal decidable test. The converse bounds use finite simulation. A fixed interpreter on registers with increment, conditional decrement and labeled jumps suffices. To see this, the usual interpreter stores a finite transition list and simulated configuration on tape, scans the list for the current state and symbol and updates the tape, treating malformed programs by a fixed convention. A tape is two stacks with the current symbol in the control. Store each stack in a register with nonzero base-$b_0$ digits, top digit least significant, zero meaning empty. Push is multiplication and addition, pop is division with remainder or an empty read. Draining to a temporary register in groups and transferring back implements either operation, with the fixed remainder in the finite control. Inputs can be written in unary by draining copies. This builds a single finite register program for the interpreter.

**[P]** Keep three registers $E,i,b$ for the parameter, input and time allowance. Each trial starts with validation of $E$ described below. Clear scratch, copy the three registers with restoration, and simulate at most $b$ interpreter instructions on the copies. For $E=2e$ simulate $M_e(i)$ and send success to cleanup. For $E=2e+1$ simulate $M_e$ on blank input and send success to a reset of $i,b$ and all scratch to zero, restarting at validation. The mode selection can be part of the time-limited interpreter. Test for halting also at the endpoint. On timeout increase the retained $b$ by one and return to validation. The interpreter cannot touch the retained registers or the clock. From an arbitrary interior label, all initialization and reset loops drain a designated register per loop, and each further simulated instruction consumes a clock tick. Thus even a corrupted first trial exits to cleanup or validation in finite time.

**[P] Proof, the fixed table.** Pack the registers $u_j$, with $u_0=E$, into a counter $A=\prod_j p_j^{2u_j}$ for distinct odd primes $p_j$, $p_0=3$. Use a second counter $B$ as scratch. A general $A>0$ decodes by $\lfloor v_{p_j}(A)/2\rfloor$, leaving an inert factor. Increment multiplies by $p_j^2$. Conditional decrement divides if exact and otherwise restores. Drain $A$ into $B$ by multiplying by a fixed constant or counting groups with remainder in the control, then drain $B$ back, restoring the original on inexact division. All interior loops terminate from arbitrary entries because their source decreases and they have finitely many phases. At the boundaries of simulated register instructions (never inside a transfer) clear $B$ and replace zero $A$ by 1. Faithful encodings have $A\equiv1\bmod8$, a property preserved by all these square operations.

**[P]** Use $N$ labels, padding with entries mapping directly to cleanup to make $N$ a power of 3. Write each integer uniquely as
$$
 x=N(t-1)+h,\quad 1\le h\le N,\quad t=r2^A3^B,\quad (r,6)=1 .
$$
At label $h$ the two counters are the exponents, so zero tests read $t\bmod6$. Write $U,V,W$ for multiplication on $t$ by $2,3/2,1/3$ respectively. In left-to-right order $U,UV,VW,W,UVW$ implement increment of $A$, increment of $B$, positive decrement of $A$, positive decrement of $B$ and a plain jump. Use private continuation labels with ceilings on nonintegral intermediate inputs. Such stray entries reach a program label in bounded time. These rules preserve $r$ on every intended path. Label 1 alone handles cleanup by $t\mapsto\lceil t/3\rceil$ at label 1, so 1 is fixed and every cleanup reaches it. For a transition to label $j$ with $t'=(at+c)/d$ the numerator offset on $x$ is $Nc+d(j-N)-a(h-N)$. All rounding corrections are selected by $t\bmod6$. Thus every ordinary rule uses a fixed alphabet modulo $6N$.

**[P] Proof, changing one residue.** For the index $E_*\ge0$ put $Q=3^{2E_*+2}$. At a single guard label $g$ a plain jump defaults to the miss branch. Change the destination of its first $U$ to the hit continuation only when $t$ is even and $t\equiv1\bmod Q$. Both continuations finish $VW$, so $t$ is restored exactly. The two first-step rules are fixed, both of slope 2. This changes exactly
$$
 x\equiv NQ+g\pmod{2NQ},
$$
since $1+Q$ is the first positive even such $t$. The modulus is a multiple of $6N$.

**[P]** At validation require $A>0$, $A\equiv1\bmod8$, $B=0$, sending failures to cleanup. Multiply $A$ by 6 and call the guard. The **same** guard is reused. The two continuations remember hit or miss in their labels. At return reject a nonzero second counter, then inspect the current exponent $a=v_2(t)$ modulo 16 by draining and restoring it with the other counter, which must be zero on entry. Dispatch as follows.

* [P] For $a\equiv6$ and hit, double $a$ and call the guard again.
* [P] For $a\equiv12$ and hit, divide $a$ exactly by 6 and call the guard again, rejecting inexact division.
* [P] For $a\equiv2$ and miss, divide by 2 and enter the trial.
* [P] In every other case go to cleanup.

**[P]** These tests need only fixed finite control. Even from arbitrary guard entries this dispatch cannot cycle internally. Doubling residue 6 gives 12, and exact division of residue 12 by 6 gives $2\bmod8$, hence residue 2 or 10 modulo 16. A stray interior entry completes its finite transfer first.

**[P]** For a full validation the tested exponents are $6A,12A,2A$, and the trial receives the original $A$. The two hits say $r4^{3A}\equiv r4^{6A}\equiv1\bmod Q$, forcing $4^{3A}\equiv r\equiv1\bmod Q$. The miss now says $4^A\not\equiv1\bmod Q$. For positive $s$, $v_3(4^s-1)=1+v_3(s)$. Indeed a power prime to 3 preserves the valuation of the difference from 1 by the geometric sum, and cubing adds exactly one by the binomial expansion. Hence the three outcomes hold exactly when
$$
 r\equiv1\bmod Q,\qquad v_3(A)=2E_* .
$$
They validate the decoded parameter, and persist through faithful trials. With the guard left unpatched every full validation fails at once, proving global termination of $F_*$.

**[P] Proof, degrees.** An arbitrary label reaches cleanup or a full validation after finitely many steps by the draining and clock arguments. For $E_*=2e$, totality forces all surviving inputs to succeed eventually. A missing input witness gives a clean start with $r=1$ and $b=0$ whose trial bounds increase without limit. These distinct heads exclude any repeat, so the orbit escapes. Taking the same construction on a specified input proves the single-start degrees. For $E_*=2e+1$, blank nonhalting permits no noncleanup cycle because every surviving sequence of trials has increasing bounds. Blank halting gives a cycle by starting with $r=1$ and only the parameter register $E=E_*$ nonzero. Success eventually returns to exactly that clean validation state, with no visit to 1. This proves the promised reductions. All indices give finite explicit tables by expanding the modulus, with no efficiency assumption on that expansion. The upper bounds were proved above. $\square$

**[P] Constant odd offsets are a separate index problem.** On positive integers the rule $T_d(2u)=u,\ T_d(2u+1)=(3(2u+1)+d)/2$ is a self-map for odd $d\ge-1$. For $d>1$ the cycle $d\leftrightarrow2d$ avoids 1. For $d=-1$ use $5\to7\to10\to5$. Thus the parameter sets for all-start reach-1 and for no cycle avoiding 1 are each subsets of $\{1\}$, hence decidable as a matter of classical existence. This does not identify their bit at 1. For $d<-1$ positivity already fails at 1. If signed trajectories are allowed, $-d$ is a positive fixed point for those offsets, still defeating both tests.

**[P]** Write $B(d)$ for all-start boundedness at positive odd $d$. The identity $T_{cd}(cx)=cT_d(x)$ for odd positive $c$ gives $B(cd)\Rightarrow B(d)$, and $B(3d)\iff B(d)$ since the first odd update for $3d$ enters the multiples of 3. Many-one hardness at $\Pi^0_2$ for $B$ would already imply $B(1)$ by nonemptiness and exhibit the existence of some positive odd offset admitting escape by nonuniversality. [H] No exact many-one degree beyond the $\Pi^0_2$ upper bound is obtained here for $B(d)$ or no divergence. If the distinguished cycle itself changes to $\{d,2d\}$, the exclusion above no longer applies and the no-other-cycle problem has only the $\Pi^0_1$ bound here. The one-residue theorem permits other slopes and signed bounded offsets [P]. It does not give hardness for pure halving on evens with a fixed odd multiplier and variable periodic offsets. If both modulus and coefficient alphabet are bounded in advance, the entire family is finite [P].

## 156.1 · Ising order, reconstruction and the role of criticality

### Tree convention and growth input

**[P]** Keep vertices with a finite first hit of the root, including the root itself, with edges pointing to the next forward state. Suppress only the root's outgoing arrow. In the inverse direction the children are $2x$ and, when integral and positive, $(2x-d)/q$, omitting the return to the root. Depth is first hitting time. Distinct branches are disjoint by determinism. For $3x+1$ the stem starts $1,2,4,8$, and 8 has children 16 and 5. The smallest odd nonunit 3 occurs below 5. In the polynomial model the divisor is $z$ and the odd multiplier $1+z$. Standard first-hit, clip and formal word trees are different objects.

**[R: [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md) §0 Theorem 19.A (1), §§3–4 at $z=1$; lower half via §3.3, Theorem 19.2 and Lemma 19.1 (external-review recommendation, `E1`). See also [Dossier #42](./2adic-analysis-and-electrical-networks.md) §152.1 and its disclosure `E2`]** For $q=3,5$, on the formal tree of $q$-adic units the minimum and maximum live level sizes at distance $n$, over unit inputs, are both $c^{n+o(n)}$, $c=1+1/q$. An offset prime to $q$ disappears by scaling. This is the growth input to the following self-contained spin argument. In particular the upper estimate alone would not justify the use of the branching number. **(Stage 2, `E1`.)** The minimum (lower) estimate is the one resting on Lemma 19.1. Every conclusion below that uses $\mathrm{br}\ge c$ therefore carries Dossier #19's external-review recommendation, and every conclusion that uses only $\mathrm{br}\le c$ does not.

**[P]** Define $\mathrm{br}$ as the supremum of $b\ge1$ admitting a unit flow $f$ (nonnegative, $f_o=1$, conserved to children) with $f_v\le C b^{-|v|}$. This agrees with positive infimum of cut costs $\sum b^{-|v|}$ at each admissible $b$. In a finite truncation, maximal deliverable mass equals minimum cut cost by summing, for each child, the minimum of its edge capacity and what can pass below. Start with unlimited supply at the leaves. A positive uniform lower bound permits normalization and diagonal extraction. Conversely every cut crossing all rays intercepts unit flow, since arbitrarily long avoiding paths in a finitely branching tree would give an avoiding ray by successive selection.

For each integer root 1 in the four rules, sufficiently deep along the doubling stem the live subtree is intact. The finitely many possible positivity and cycle deletions have bounded depths, and doubling preserves units. Fix $1<b<c$. Choose $n$ with every live vertex having at least $b^n$ live descendants $n$ levels below. Split equally to these endpoints, repeat at block levels, and sum back along the intermediate edges. The finite stem and at most one partial block change only $C$. Conversely the live level upper estimate bounds all levels by $c^{n+o(n)}$, since each live vertex emits at most one unary ray and one sums through earlier levels. Summing the flow bound at a level gives $\mathrm{br}\le c$. Thus $\mathrm{br}=c$ on these actual trees, the lower half conditionally on Lemma 19.1 (`E1`).

**[P][C]** In the polynomial control put $t=1+z$ and retain units modulo $t^{14}$. A unit has form $1+ti$. Its main successor has index $i\oplus(2i)\oplus1$ truncated to 13 bits. When $i$ is even there is a second live successor of index $i\oplus(i\gg1)$ modulo $2^{12}$, with either top digit. These follow by multiplying by $1+t$ and dividing the adjusted odd numerator by $t$. For each of minimum and maximum over the two lifts, let $F$ add the main and eligible side weights. From ones perform $v\leftarrow v+Fv$ one hundred times. The least $F_{\min}v/v$ gives a branching lower bound by splitting in proportion to child weight, since along a path the weight ratios telescope. The greatest $F_{\max}v/v$ bounds live growth by summing weights, and nonunit rays add at most the sum of earlier levels. The intact stem exists because 1 is fixed while the powers of $z$ first hit it. See `constants.out` below for the resulting enclosures.

### Two exact flow tests, including equality

**[P]** On a tree with one or two children per vertex take unit edge coupling, zero field, finite $\beta\ge0$ and $\theta=\tanh\beta$. A Gibbs law has conditional probabilities on any finite set proportional to $\exp(\beta\sum \sigma_i\sigma_j)$ on edges touching the set with exterior spins fixed. Call a flow admissible for $(r,p)$ if
$$ \sup_{\xi}\sum_{v\in\xi,\ v\ne o}(r^{-|v|} f_v)^p <\infty , \tag{A}$$
where $\xi$ runs over rays. For $0<\theta<1$:

* Multiple Gibbs measures occur exactly for existence in (A) with $(r,p)=(\theta,2)$.
* The free state is nonextremal exactly for existence in (A) with $(r,p)=(\theta^2,1)$, equivalently finite resistance with edge resistances $\theta^{-2|v|}$.

Here is a proof. An elementary extraction used twice is the following. Suppose $0\le u_v\le M$, $u_o>0$, and
$$ u_v\le \sum_{w\text{ child}} r u_w(1-\epsilon u_w^p) $$
with $\epsilon>0$ small enough that the factors are positive. Split mass in proportion to these summands, leaving zero-mass descendants at zero. Then on a ray
$$ r^{-|v|}f_v\le (u_v/u_o)\prod_{o<w\le v}(1-\epsilon u_w^p). $$
For $p=1,2$ the sum of the $p$th powers is bounded by $1/(\epsilon u_o^p)$ by differencing consecutive products, proving (A).

**[P] Order.** The half log odds $h_v$ in a descendant tree satisfy
$$ h_v=\sum_w \phi(h_w),\qquad \phi(s)=\operatorname{artanh}(\theta\tanh s).$$
Indeed summing a child spin multiplies the ratio by $\cosh(h_w+\beta)/\cosh(h_w-\beta)$. Boundary $+$ means $+\infty$ at that level. Deeper boundaries decrease these fields since $\phi$ is increasing. At interior vertices they are bounded by $2\beta$. The limit solves the recursion and dominates every other boundary, with the negative limit giving the lower envelope. For each fixed ball one obtains the finite probabilities by weighting its outer spins with the incoming fields. This continuous operation shows convergence and the Gibbs identities pass to the limit on exterior cylinders, then to all exterior events by approximation. More explicitly, consistent finite laws give a probability by successively sampling the next spin conditionally on those already drawn. If the limiting root field is zero, all descendant fields vanish by strict positivity of $\phi$ on positive inputs. The sandwich then forces every Gibbs law to have identical ball probabilities. A positive field gives two distinct laws by spin flip, with $m_+=\tanh h_o>0$.

On $[0,2\beta]$, $\theta s(1-Bs^2)\le\phi(s)\le\theta s(1-\epsilon s^2)$ for some $B,\epsilon>0$. Indeed $\phi'(s)=\theta(1-\tanh^2s)/(1-\theta^2\tanh^2s)<\theta$ for $s>0$ and the relative cubic deficit $(\theta s-\phi(s))/(\theta s^3)$ tends to $(1-\theta^2)/3$. Compactness gives both bounds. Thus a positive solution gives (A). Conversely put $g_v=\theta^{-|v|}f_v$, $S_v=\sum_{o<w\le v}g_w^2\le A$ and $l_v=\eta g_v(1+S_v)$. Take $\eta>0$ sufficiently small that all $l_v\le2\beta$ and $B\eta^2(1+A)^3\le1$. For each child $w$ one has
$\phi(l_w)\ge\theta\eta g_w(1+S_v)$ by subtracting at most $g_w^2$ inside the parenthesis. Summation gives a subsolution dominated by every plus truncation. In particular $h_o\ge\eta$.

**[P] Reconstruction.** With free boundary the root is a fair sign and along each edge an independent sign of mean $\theta$ multiplies the parent. Multiplying the transition probabilities recovers the finite Gibbs law. Let $X_v(n)$ be the second moment of the posterior mean of $\sigma_v$ from descendants $n$ levels down, starting with a fair spin at $v$. It decreases with $n$ by conditional expectation and the Markov property. Its limit $X_v$ is positive precisely when prediction has a persistent advantage, since for $|m|\le1$, $\mathbb E m^2\le\mathbb E|m|\le\sqrt{\mathbb E m^2}$ and optimal success is $(1+\mathbb E|m|)/2$.

For two child experiments let $A,B$ be their individual parent posterior means, sampled independently from their unconditional laws. They are symmetric, each equal to $\theta$ times the child posterior. The likelihoods conditional on parent sign $\sigma$ are $1+\sigma A$ and $1+\sigma B$ relative to these laws. Thus the joint unconditional density relative to the product is $1+AB$, with posterior $(A+B)/(1+AB)$. With $p_1=\mathbb E A^2$, $p_2=\mathbb E B^2$ the combined second moment is at most
$$ 1-\mathbb E\frac{(1-A^2)(1-B^2)}{1+AB}\le p_1+p_2-p_1p_2 ,$$
where the first expression is exact and averaging the signs gives $(1-A^2B^2)^{-1}\ge1$ in the subtracted term. Use $B=0$ at unary vertices. Also the combined moment dominates either individual one by projection. With $r=\theta^2$, passing to limits gives $X_v\le r(x+y)-r^2xy$ for child values $x,y$, and $X_v\ge r\max(x,y)$. Set $u=X+X^2/2$. Then
$$ u_v\le r\sum_w u_w-\tfrac12 r(1-r)(x^2+y^2),$$
by bounding the square by $r^2(x+y)^2$. Since $u\le3X/2$, extraction proves (A) for $p=1$. Such a flow has finite energy $\sum r^{-|v|} f_v^2$, by averaging the path sum under the law on rays specified by its flows.

Conversely given finite energy, use the level estimator $Z_n=\theta^{-n}\sum_{|v|=n}f_v\sigma_v$. Its correlation moment with the root is 1. For a pair whose last common ancestor has depth $j$ the normalized pair moment is $r^{-j}\le\sum_{i=0}^j r^{-i}$. Summing gives $\mathbb E Z_n^2\le1+\sum_{v\ne o} r^{-|v|} f_v^2$. Conditional Cauchy–Schwarz yields $X_o(n)\ge 1/\mathbb E Z_n^2$. This proves the equivalence. The infimum of the energies equals wired effective resistance to infinity. At finite depth this follows by minimizing quadratic energy over the splits at each vertex (series and parallel resistances), and a bounded sequence of minimizing flows has a diagonally convergent subsequence whose limiting energy is bounded by the same bound, by restriction to each depth.

**[P] Extremality.** Conditioning the root on all spins from level $n$ outward gives the same posterior as the level alone. These conditional expectations are orthogonal projections onto decreasing closed subspaces of $L^2$. Successive differences are orthogonal, so the projections converge in mean square to the projection onto the intersection. A subsequence converges almost surely by choosing summable squared errors and using Markov's inequality. Its limsup is measurable in every exterior, hence in the tail. Thus positive $X_o$ gives a nonconstant tail variable. If $X_o=0$, every $X_v=0$ by the lower inequality above. For a fixed ball up to level $j$, the experiments from its finitely many level-$j$ spins to level $n$ have individual total variation differences between signs tending to zero (equal to the expected absolute posterior in each fair experiment). Given the ball these experiments are independent, so the variation between any two joint laws is bounded by the sum of those differences by telescoping products. Further exterior spins are obtained by a common transition kernel. Thus every tail event is independent of the ball and hence of itself by cylinder approximation. At $\theta=0$ independence and uniqueness are immediate.

A nontrivial tail event splits the law into distinct Gibbs laws by conditioning, as every local resampling leaves the event unchanged. Conversely if the law is a proper mixture, a component's bounded Radon–Nikodym derivative relative to it is measurable modulo null sets in every exterior. Indeed for a bounded test function one can first apply the common conditional resampling kernel, so integration against the derivative agrees with integration against its exterior conditional expectation. Taking a limsup of these versions gives a tail representative, constant under tail triviality. This proves the claimed equivalence with extremality.

### What the growth theorem decides

**[P]** For either test, $r\,\mathrm{br}>1$ supplies a flow with $1/r<b<\mathrm{br}$ and summable geometric bound in (A). When $r\,\mathrm{br}<1$, (A) would give $f_v\le C r^{|v|}$, impossible. Consequently the infima of the two ordered regimes are exactly
$$\beta_c=\operatorname{artanh}(1/c)=\tfrac12\ln(2q+1),\qquad
\beta_{\rm rec}=\operatorname{artanh}(1/\sqrt c)=\ln(\sqrt{q+1}+\sqrt q).$$
For $q=3$ these are $\tfrac12\ln7$ and $\tfrac12\ln(7+4\sqrt3)$, with correlations $3/4$ and $\sqrt3/2$. For $q=5$ they are $\tfrac12\ln11$ and $\ln(\sqrt6+\sqrt5)$ with correlations $5/6$ and $\sqrt{5/6}$. The polynomial control has $\tanh\beta_c=\tanh^2\beta_{\rm rec}=1/\mathrm{br}$.

* Below $\beta_c$ there is a unique Gibbs law. *(Unconditional: uses only $\mathrm{br}\le c$.)*
* Strictly between the thresholds there is coexistence and the free law is extremal. *(Extremality unconditional; coexistence uses $\mathrm{br}\ge c$, `E1`.)*
* Above $\beta_{\rm rec}$ there is coexistence and the free law is reconstructible and nonextremal. All couplings are ferromagnetic. *(Uses $\mathrm{br}\ge c$, `E1`.)*

**(Stage 2, `E1`.) Unconditional fallback.** Without Lemma 19.1, coexistence on the $3x+1$ tree at root 1 holds for every $\beta\ge1$, by the certified $m_1>0.1347$ at $\beta=1$ below and monotonicity of the plus field in $\theta$, and for $\tanh\beta>1/1.30$ on the multiplier-3 trees by Dossier #42's depth-3 policy certificate. Nonextremality holds unconditionally for $\tanh^2\beta>1/1.30$ there.

**[H]** At the exact endpoints for the prescribed integer root 1 the respective tests (A) still need evaluation. At $\beta_c$ the free law is certainly extremal (unconditionally), and at $\beta_{\rm rec}$ there is certainly coexistence (for $q=3$ unconditionally, since $\tanh\beta_{\rm rec}\cdot1.30>1$; for $q=5$ via `E1`). The stronger requested strict iff for onset would additionally require failure of (A) with $r=1/c,p=2$ on this tree.

**[P] Why the endpoint distinction matters.** Let $L_j$ be level size. Under any flow, the expected path sum in (A) is at least $\sum_j(r^{-j}/L_j)^p$ by convexity of $x^{p+1}$. On spherically symmetric trees uniform splitting realizes equality on every path. Arrange for the first $n$ generations to contain
$$ \lfloor n\log_2 c + a\log_2(1+n/n_0)\rfloor $$
binary generations and the rest unary, taking $a\ge0$ and $n_0$ large enough that each increment is 0 or 1. The level sizes are comparable to $c^n(1+n/n_0)^a$, with branching number $c$ by uniform flow and level cuts. Even uniformly over starting generations, growth has exponential rate $c$ with a polynomial upper correction. At $r=1/c$ either test succeeds exactly for $ap>1$. The choices $0,3/4,2$ give three distinct endpoint patterns with the same growth input. A proof of $L_j=O(\sqrt j\,c^j)$ for the actual tree would suffice to exclude both critical effects.

### A bridge between the two continents

**[P] Critical uniqueness and nonreconstruction at every Haar-Kurtz-random formal unit root.** Use the formal unit tree on $\mathbb Z_q^\times$, and normalize Haar on units. For $Df(x)$ the sum over live children of $f$, $\int Df=c\int f$. Doubling preserves Haar and the inverse branch against each unit output has mass factor $1/q$, by counting lifts on cylinders. Hence $\mathbb E L_j=c^j$. At critical reconstruction the truncated conductance is at most
$$ \left(\sum_{j=1}^n c^j/L_j\right)^{-1}\le n^{-2}\sum_{j=1}^n L_j/c^j $$
by Cauchy–Schwarz, with expectation at most $1/n$. Positive limiting conductance implies membership in one of countably many effectively closed null sets requiring every truncation to have conductance at least $1/k$. These tests are rational.

At critical Ising let $H_n$ be the plus field at a formal root with plus boundary at level $n$. For $n\ge1$, $0\le H_n\le2\beta_c$. With $b_n=\mathbb E H_n$, the cubic deficit and $\theta c=1$ imply
$$ b_{n+1}=c\,\mathbb E\phi(H_n)\le b_n-\epsilon b_n^3 .$$
Taking inverse squares gives $b_n=O(n^{-1/2})$, since $(1-u)^{-2}\ge1+2u$ for $0\le u<1$. The tests $\tanh H_n\ge1/k$ at every depth again define effectively closed null sets by the rational magnetization recursion at $\theta=1/c$. Each finite test depends on at most $n+1$ digits. This proves both assertions, also with dead unary branches restored by the argument below. Integer roots are computable and fail Kurtz randomness. This last quantifier prevents transferring the endpoint conclusion.

**[P] Unary rays and exact free energy.** At every finite inverse temperature a unary ray has vanishing plus message, by multiplication by $\theta$ per edge. In (A) or the finite-energy criterion a positive conserved flow cannot persist along any such ray. Deletion therefore leaves both thresholds, both endpoint decisions and $m_+$ unchanged. For a finite tree of $V$ vertices with free boundary, root sign and the $V-1$ edge products are independent coordinates of a configuration. Hence
$$ Z=2(2\cosh\beta)^{V-1},\quad V^{-1}\ln Z=\ln(2\cosh\beta)-V^{-1}\ln\cosh\beta .$$
Adding $s$ unary vertices multiplies $Z$ by $(2\cosh\beta)^s$ and increases pressure per vertex by $\ln\cosh\beta\,(1/V-1/(V+s))$. The limiting free-boundary free energy per vertex for $\beta>0$ is $-\ln(2\cosh\beta)/\beta$ with or without them. This normalization concerns free exhaustion only.

**[P] Quantitative information loss at the endpoints.** For large $m$ encode the first $m$ base-$q$ digits in a fixed computable representation (including leading zeros). Either exceptional behavior at a formal unit $x$ forces, at *every* sufficiently large $m$,
$$ C(x{\upharpoonright}m)\le m\log_2 q-\gamma\log_2 m+O_x(1),\qquad
\gamma=\begin{cases}1/2&\text{critical order},\\1&\text{critical reconstruction}.\end{cases} $$
Indeed fix $k$ witnessing the corresponding lower threshold $1/k$. At depth $m-1$ the finite rational test selects $O_k(q^m m^{-\gamma})$ residues by the preceding expectation bounds and Markov's inequality. Enumerate these residues and describe the rank in exactly $\lceil m\log_2 q-\gamma\log_2 m\rceil+B_k$ bits by padding on the left, for a sufficiently large fixed integer $B_k$. No length code is needed for a plain program. These lengths are computable by integer comparisons after squaring, and strictly increase from $m=3$ onward since $q(m/(m+1))^\gamma>2$. The decoder recovers $m$ from program length and outputs the indexed residue. This quantifies the exceptional-set cost without assuming any rate in the extremal growth input.

### Infinite plus magnetization at 1

**[P] Compressing the recursion.** Put $\theta=\tanh\beta$. Write $m_x$ for the plus magnetization at $x$ with its parent edge removed. Nonunit rays have zero infinite message. With these deleted, a fork has $x\equiv2,8\pmod9$, except for the cut at 2. The stem gives $m_1=\theta^3m_8$. For every subsequent fork set
$$
 y=(2x-1)/3,\quad a=\begin{cases}2&x\equiv2\pmod9,\\4&x\equiv8\pmod9,\end{cases}
 \quad b=1+g(y\bmod9),
$$
where $g(1),g(2),g(4),g(5),g(7),g(8)$ are respectively $1,0,1,2,3,0$. These are the first doubling times to a fork, by the residue cycle $1,2,4,8,7,5,1$. The exact recursion is
$$
 m_x=J(A,B'),\qquad J(A,B')=\frac{A+B'}{1+AB'},\qquad
 A=\theta^a m_{2^a x},\quad B'=\theta^b m_{2^{b-1}y}.
$$
Indeed each unary edge multiplies by $\theta$, and at the fork one adds the two inverse hyperbolic tangents before taking the hyperbolic tangent. The function $J$ increases in both arguments on $[0,1]^2$.

**[P] Certifying the infinite tail.** Use one interval $[l_i,u_i]$ per fork residue modulo $3^r$, counting $2\cdot3^{r-2}$ rows. The first successor has a known row. For the second take the interval hull over all three lifts from modulus $3^{r-1}$. The exponent $b$ is already determined at this precision. The congruence system treats 2 as a formal fork only for computing residues of the intact tail, where the actual label 2 cannot occur. The certificate checks every row simultaneously for
$$
 0<l_i\le J_{i,\min}\le J_{i,\max}\le u_i\le1
$$
using outward bounds on the full image of the row's child boxes. No frequency assumption is needed.

The lower bounds hold by induction from finite plus boundary. Remove the nonunit branches, decreasing the finite messages. A cutoff within a compressed path gives at least the contribution obtained by continuing that path to its next fork with the prescribed lower bound, since the cutoff message is 1. Passing to the limit gives $m_x\ge l_i$. To justify the upper bounds, set $\delta=\min l_i>0$. For both child messages in $[\delta,1]$ the sum of the two nonnegative logarithmic derivatives of $J$ in the child messages is
$$
 \frac{1-AB'}{1+AB'}\le \kappa=\frac{1-\theta^8\delta^2}{1+\theta^8\delta^2}<1.
$$
This follows by differentiating the numerator and denominator separately, since $a,b\le4$. In log coordinates first replace each child message by its maximum with the child's upper bound. Comparing the result with the recursion on upper bounds and integrating along the log segment gives $D\le\kappa D$ for $D=\sup_x(\log(m_x/u_{i(x)}))_+$ over actual forks. This finite supremum is zero. The same estimate gives an exact specification to arbitrary precision. Propagate the lower and upper bounds from $j$ fork generations in the actual tree. The root log width is at most $\kappa^j\log(1/\delta)$ before arithmetic rounding. For any fixed $j$ the expressions are continuous rational operations with denominators at least 1, so rational interval refinement makes the additional error arbitrarily small.

**[P] Rounding.** With $S=2^B$ the stored endpoints are multiples of $1/S$. For $x=2\beta\le4$, bound $e^x$ between its degree-41 Taylor sum and that sum plus $2x^{42}/42!$ by the geometric tail estimate. Applying $(z-1)/(z+1)$ certifies $\theta$ between consecutive grid values. Multiply and round out for the powers and the child contributions. For scaled contributions $p,q$, the scaled result of $J$ is $(p+q)S/(S+pq/S)$. Round the denominator up and the quotient down for a lower bound, reversing the directions for the upper bound, then cap at $S$. Intermediates are at most $2S^2+2S$, fitting unsigned 64 bits for $B=30$ and 128 for $B=54$. Label computations on the finite prefix stop at the first fork of depth at least $L$ on each path. Its depth is at most $L+3$, and its label is at most $2^{L+3}$. The initial interval iteration in `mag.c` only generates candidates. The final row checks independently establish the inequalities above.

**[C]** The file `mag.out` gives $\lfloor S\theta\rfloor$, $r$, number of rows, prefix cutoff, $S\delta$, the two inclusive endpoint numerators for $m_1$ over $S$, and their outward decimal enclosure. The near-critical first row has substantially lower precision than the others.

```text
10beta B theta_floor r rows L delta_num lo_num hi_num decimal_enclosure
10 30 817755498 16 9565938 55 298303063 144686780 144730144 [0.13475006,0.13479046]
12 54 15017786309982558 12 118098 51 13366912289910031 7945320496780341 7945320496944856 [0.441053887677,0.441053887687]
15 54 16305701351320302 9 4374 45 16757754478550175 12480209438200424 12480209438200434 [0.6927907935217150,0.6927907935217156]
20 54 17366377001617319 8 1458 35 17859770846139256 16004152191359219 16004152191359227 [0.8884089126226079,0.8884089126226085]
```

## 156.2 · Hard-core gas on first-hit trees

**[P] Theorem.** On each integer tree rooted at 1 for $3x+1,3x-1,3x+5,5x+1$, the hard-core Gibbs distribution is unique for **every** finite fugacity $\lambda>0$. With
$$\lambda_c=\inf\{\lambda>0:\text{more than one Gibbs state exists}\},\qquad \inf\varnothing=+\infty,$$
the exact answer is $+\infty$. Infinite unary rays are essential to this argument. **[P][C]** On the carry-free tree for multiplier $1+z$ and offset 1, uniqueness holds through $266/25$ and multiple states exist at 90. Thus $266/25\le\lambda_c\le90$ there. **[H]** The exact carry-free onset and the shape of the nonuniqueness set beyond onset remain undetermined here.

**[P] Boundary test.** A finite configuration has weight $\lambda^{\#\mathrm{occupied}}$ if independent and zero otherwise. A Gibbs state has these conditional weights inside each finite set subject to the outside spins. With parent vacant, the occupied-to-vacant ratio at $x$ satisfies
$$R_x=F_x((R_y))=\lambda\prod_{y\text{ child of }x}(1+R_y)^{-1}.$$
Occupation forces each child vacant while vacancy permits either state. Start lower and upper arrays at $0,\lambda$, respectively. Replace the lower by $F$ on the upper and the upper by $F$ on the lower. Antitonicity gives nested intervals by induction. Assigning all leaf ratios 0 or all $\lambda$ realizes the endpoints in the order prescribed by parity. Such ratios arise by forbidding leaf occupation or leaving leaves free. Every exterior condition gives leaf ratios in the same intervals. The limiting arrays satisfy the paired recursions by continuity and take values in $[\lambda/(1+\lambda)^2,\lambda]$.

If the limits coincide everywhere, all boundary conditions induce the same limits on every fixed finite ball. Indeed one can sum out deeper subtrees, multiplying by $1/(1+R_y)$ for each exterior child of an occupied vertex, up to a common factor. The finite probabilities depend continuously on these messages. Thus all Gibbs states agree. Existence follows by diagonal subsequence extraction on finite cylinder probabilities from increasingly deep finite trees. The limits are consistent, hence define a probability by successive sampling of single-site conditional laws in an enumeration. For each finite set and each exterior cylinder the Gibbs resampling identity passes to the limit because it involves finitely many sites. This gives the full conditional law by approximation by cylinder events. If the limiting intervals differ at the root, the same construction using the two leaf prescriptions along even depths produces distinct Gibbs states. This argument requires no factorization assumption for infinite-volume states.

**[P] Compressing integer trees.** Write $a>0$ for the solution of $a(1+a)=\lambda$, $f(v)=\lambda/(1+v)$, and
$$g(v)=f^2(v)=\frac{\lambda(1+v)}{1+v+\lambda}.$$
Powers of maps denote iteration. A unary ray sends the single message $a$. Indeed $g$ is increasing and $g(v)-v$ has the sign of $\lambda-v-v^2$, so iterations from both endpoints converge to $a$. A vertex divisible by $q$ starts such a ray.

Work beyond the finite prefix containing the cycle cut and any positivity exceptions. For $q=3,5$ the only possible nonpositive integral odd preimage in the four trees occurs at $x=1$ for $3x+5$. A branch vertex $B$ satisfies $2x\equiv d\pmod q$ and has second child $y=(2x-d)/q$. Every unit reaches a $B$ down the doubling line, and successive $B$'s on that line are $x$ and $b x$ where $b=2^{q-1}$ because 2 has order $q-1$ modulo $q$. At a $B$ the recursion becomes
$$R_x=\frac{f^{q-1}(u)}{1+Y},\quad u=R_{b x},\qquad
Y=\begin{cases} a & q\mid y,\\ f^\ell(v),\quad v=R_{2^\ell y} & q\nmid y,\end{cases}$$
where $\ell$ is the least number of doublings taking $y$ to a $B$. In the paired limits each dependency uses the appropriate endpoint according to path parity. All bounds below apply to both endpoints. Since $f^{q-1}$ is increasing, discarding the denominator and iterating down the doubling line gives $R_x\le a$ at every $B$. In particular, if $q\mid y$ or $\ell$ is odd then $Y\ge a$ and $R_x\le a/(1+a)<1$.

For positive arguments the absolute logarithmic derivative of $f$ is $v/(1+v)$. That of $g$ is
$$\frac{v}{1+v}\frac{\lambda}{1+v+\lambda}.$$
Thus the sensitivity to $u$ for $q=3$ is bounded by $u/(1+u)$. For $q=5$, two applications of $g$ give a bound $u/(2+u)$, since $g(u)<1+u$. The side factor $1/(1+Y)$ has zero derivative with respect to live messages on a unary ray. Otherwise its logarithmic sensitivity to $v$ is that of $f^{\ell+1}(v)$, at most $v/(1+v)$, and at most $v/(2+v)$ when $\ell=3$.

Assign each $B$ a positive weight $w_x$ depending on its residue. Let $D$ be the supremum of the log endpoint gaps divided by these weights on all $B$'s beyond the prefix. It is finite by the uniform positive lower bound. For each row multiply each derivative bound by its input weight and sum. If these sums are uniformly below the corresponding output weights by a fixed factor $c<1$, then the mean value inequality in log coordinates gives $D\le cD$. This proves equality on $B$'s, then on the intervening paths and back to the root. All uses of strict inequalities below are uniform for each fixed finite $\lambda$, since the argument bounds have uniform slack and there are finitely many rows.

**[P] The three $q=3$ cases.** Normalize residues by multiplying by $d^{-1}$ modulo 9. Along $x\mapsto4x$ the classes run $2\to8\to5\to2$. The side-child types are respectively $\ell=1$, $\ell=0$, and a unary ray, by reducing $(2x-d)/3$ modulo 3 after normalization. Hence classes 2 and 5 have messages below 1. Class 8 has message at most $g(R_{4x})<2$. Use weights
$$w_2=4/3,\qquad w_8=1,\qquad w_5=2/3.$$
For each input the weighted derivative is below $2/3$, and for input 5 it is below $1/3$. Row 2 therefore costs less than $2/3+2/3$, row 8 less than $1/3+2/3$, and row 5 less than $2/3$. These are exactly the three output weights.

**[P] The $q=5$ case.** Along $x\mapsto16x$ the residues modulo 25 run $3,23,18,13,8$ cyclically. The side-child types in order are $\ell=3,1,2$, a unary ray, and $\ell=0$. Classes 3, 23 and 13 are below 1. Classes 8 and 18 are below 3 because their next main inputs are below 1 and $g^2(v)<2+v$. More precisely,
$$R_{18}\le\frac{3\lambda}{3+\lambda}\frac{1+\lambda}{1+2\lambda}<3/2,$$
where subscripts here indicate classes. This uses $g(v)\ge g(0)$ for the side term and $g^2(1)\le g(2)$ in the numerator. Also
$$R_3\le\frac{\min(a,3)}{1+a}\le3/4$$
by the class 23 bound and its own side factor. Take weights in the displayed cyclic order $(1,6/5,1,3/5,1)$.

* Every side cost is below $3/4$, and for row 3 it is below $3/5$ by the $\ell=3$ bound. The exceptional input weight $6/5$ multiplies at most $1/2$ or $1/3$, respectively.
* Row 3 costs less than $(6/5)/3+3/5=1$. Row 23 costs less than $3/7+3/4<6/5$. Row 18 costs less than $(3/5)/3+3/4<1$. Row 13 costs less than $3/5$.
* In row 8, if $a\ge4$ then $R_3\le3/5$ and the cost is at most $3/13+3/4<1$. If $a\le4$, then $\lambda\le20$ and $R_8\le g^2(3/4)<g(7/4)\le220/91$. Every side cost in that regime is at most $220/311$, so row 8 costs at most $3/11+220/311<1$.

This proves uniqueness. **[C]** The routine `weights` checks both residue cycles, side types and all cleared row inequalities, allowing every possible side-input class. **[P]** The estimate based on average offspring fails because a large derivative on an edge cannot propagate independently of the next residue. In particular the unary ray contributes a factor $1/(1+a)$ every third $B$ along the $q=3$ doubling line.

**[P] Interval method and the carry-free contrast.** For integers use residues modulo $q^r$. For the polynomial map use coefficients in $s=1+z$ modulo $s^r$, encoded low coefficient first in the low bits, with numerical array size $2^r$. The main child is $zx=(1+s)x$, and the side child for unit $x$ is $(zx+1)/s$. Nonunits have only a unary continuation. Multiplication by the main multiplier determines the main residue. A side division loses one digit, so allow every lift of the resulting residue to precision $r$. Use a positive representative above the exceptional labels for integer residue calculations.

For outer enclosures start each live class at $[0,\lambda_{\max}]$ and nonunits at an enclosure of $a$. Update with the hull of all allowed side lifts, put upper inputs and the least fugacity into $F$ for a lower bound, and reverse those choices for an upper bound. Intersect with the old interval. Induction encloses all limiting messages. For a uniqueness test let $U_j$ be the resulting upper bounds and set $D_j=1$ on live classes. One iteration replaces $D_i$ by
$$\sum_{\text{child positions}}\max_{j\text{ allowed}}\frac{U_j D_j}{1+U_j},$$
taking zero for nonunits. This bounds log gap propagation as before, with $D$ initialized to the coefficient of the global sup gap. If all coefficients fall below 1 after any fixed number of iterations, the global sup gap vanishes.

For coexistence use **inner separation**. Seek $L_i<H_i$ on all unit classes, with both entries equal to $a$ on nonunits. Require
$$F_i(H)\le L_i,\qquad F_i(L)\ge H_i$$
for every lift. This time use the minimum of the side $H$ values and the maximum of the side $L$ values, respectively. Starting with $0,\lambda$ on all vertices, induction shows that the true lower sequence on the uncut descendants stays at most $L$ and the upper stays at least $H$. Nonunits straddle $a$ throughout. At root 1 of the polynomial tree the self-loop is cut and its remaining child $z$ is a unit. Strict separation there passes to the root by strict decrease.

**[C] Numerical certificates.** In `hc.c`, $S=10^{11}$. For scaled inputs $i,j$, the scaled update is $\lambda S^3/((S+i)(S+j))$, using zero for a missing child. Lower and upper bounds use floor and ceiling. Ray bounds at fixed fugacity come from integer bisection of $i(S+i)\le\lambda S^2$. All update numerators are at most $100S^3$, denominators at most $(101S)^2$, and updates use unsigned 128-bit arithmetic. The sensitivity loop rounds each summand upward, with at most 24 rounds and values bounded by $2^{24}(S+2)$ in unsigned 64-bit storage.

* **[P][C]** For $0<a\le1/2$, $2\lambda/(1+\lambda)<1$ directly bounds the log derivative row sum. For the 230 closed intervals $a\in[h/100,(h+1)/100]$, $50\le h<280$, use the corresponding fugacity intervals, $r=10$ and up to 64 outer rounds. Contraction takes at most 18 sensitivity rounds for every interval. This proves uniqueness through $a=14/5$.
* **(Stage 2, `E3`.)** The Stage-1 iteration never refreshes the stored enclosure of the zero residue class (a nonunit) after the first round, leaving it at $[0,0]$ instead of an enclosure of $a$. That class enters only through side-lift hulls. In the outward runs this widens the side interval to $[0,a_{\rm hi}]$; in the inward search it replaces a side $H$ value by $0$, which makes $F(H)\le L$ harder to satisfy. Every certificate therefore remains sound, but the printed counts are those of this looser variant. With the stated algorithm the referee obtains at most 4 sensitivity rounds on all 230 intervals and, at $r=14$, separation by pass 200–208 (depending on the search margin) with minimum separation $\approx1.1639$, against the printed $0.54704$. The referee also certified coexistence at $r=8,10,12$ ($r=6$ fails) and rechecked all 32,768 inequalities at $r=14$ in exact integers.
* **[C]** At $a=9$, $r=14$, the search starts from $0,90$ on units. It replaces $L$ by the floor of the worst scaled $F(H)$ plus $10^6$ ticks and $H$ by the ceiling of the worst scaled $F(L)$ minus $10^6$ ticks. Before accepting, it checks the displayed inequalities directly at the current arrays by adding one tick to the floor and subtracting one tick from the ceiling for the comparisons. An independent loop rechecks the requisite inequalities on each lift. The search stops on pass 410, with minimum scaled separation $54703960627$. Only the checked inequalities certify coexistence.
* **[P][C]** For root densities use up to 112 outer rounds, then the actual first-hit tree down to depth $k$, cutting the edge that would reintroduce 1 and explicitly testing positivity. Beyond that depth only regular residues remain. Convert the root ratio to $\rho_1=R_1/(1+R_1)$ by outward rounding. Equivalently the exact real is the common limit of the two finite recursions above after applying this transform. The last two columns give inclusive bounds on $10^{11}\rho_1$. The label `2+1` denotes the polynomial control. The entire block is `hc.out`.

```text
CF contract m=1024 max_iterations=18
CF separated m=16384 iterations=410 gap=54703960627
q+d r k lambda lower upper
3+1 8 36 1 38645885873 38645885875
3-1 8 36 1 36513801769 36513801771
3+5 8 36 1 37952395836 37952395837
5+1 6 46 1 38762525979 38762525981
2+1 15 28 1 41444438723 41444438725
3+1 8 36 2 51481070699 51481070701
3-1 8 36 2 45225175154 45225175155
3+5 8 36 2 48830452165 48830452167
5+1 6 46 2 51891421942 51891421944
2+1 15 28 2 56266625302 56266625305
3+1 8 36 5 68341569230 68341569232
3-1 8 36 5 51775846340 51775846341
3+5 8 36 5 59422098959 59422098960
5+1 6 46 5 69288613794 69288613796
2+1 15 34 5 74590581737 74590583449
3+1 8 36 10 79439649770 79439649772
3-1 8 36 10 53273884804 53273884805
3+5 8 36 10 63776645569 63776645570
5+1 6 46 10 80505964661 80505964665
2+1 16 34 10 85148363263 85148766918
```

## 156.3 · Sharp zero-free disks and finite censuses

**[P] Normalization.** Write $I_H(w)=\sum_A w^{|A|}$ over independent vertex sets. In $G_N$ retain shortcut edges with both ends in $[1,N]$, ignoring loops and repeated edges. Add consecutive edges for $G_N^+$. In the polynomial control order nonzero polynomials by their integer coefficient masks, use multiplier $1+z$ and offset 1. Tree truncation includes level $k$. The following radii concern complex activity, a different variable from the Ising field or temperature.

**[P] Finite disk lemma.** For any nonempty finite simple graph put
$$r(H)=\min\{s>0:I_H(-s)=0\},\qquad r(\varnothing)=\infty.$$
This minimum exists, is the exact distance to the nearest zero, and decreases under induced extension, strictly for a proper extension to a connected graph. Indeed, disjoint union means multiplication. In connected $H$ of size at least two, delete $v$. At $s=r(H-v)$ the polynomial $I_{H-N[v]}(-s)$ is positive by induction, since the closed neighborhood $N[v]$ removes at least one vertex of every component together with $v$. The identity
$$I_H(-s)=I_{H-v}(-s)-sI_{H-N[v]}(-s)$$
therefore forces a zero earlier. The singleton starts the induction. For $s<r(H)$ the quantity $b_{H,v}=sI_{H-N[v]}(-s)/I_{H-v}(-s)$ lies in $[0,1)$. Removing neighbors $u_i$ in order after $v$, put $H_i=H-\{v,u_1,\ldots,u_{i-1}\}$. Telescoping gives
$$b_{H,v}=s\prod_i(1-b_{H_i,u_i})^{-1}.\tag{Z}$$
At complex vertex activities of moduli $\le s$, use minus the activity at $v$ in the numerator instead of $s$. Induction with $|1-b|\ge1-|b|$ bounds all absolute ratios by the negative-real ones. Thus no zero occurs in the open polydisk, and the diagonal already witnesses sharpness.

**[P] Exact common radius.** For each of the five constant rules tested, the following two limits are equal and computable:
$$
R_q=\lim_{k\to\infty}r(\mathcal T_1^{(k)})=\lim_{N\to\infty}r(G_N).
$$
For integer $q=3,5$ this depends only on the multiplier among the offsets tested. Use $q=2$ as a label for the polynomial model. Here is an explicit two-sided specification. On $\mathbb Z_q$ use formal children $2x$ and, when integral, $(2x-1)/q$ after scaling labels by $d^{-1}$. On $\mathbb F_2[[t]]$, $t=1+z$, use $zx$ and $(zx+1)/t$ whenever defined. Keep distinct words even at coincident labels. Set $b_0(x)=0$ and
$$b_{h+1}(x)=F_s(b_h)(x)=s\prod_{y\text{ child of }x}(1-b_h(y))^{-1}.$$
Then
$$
R_q=\inf\{s>0:\exists h,x,\ b_h(x)\ge1\}
=\sup\{s\in\mathbb Q_{>0}:\exists v\text{ rational on a finite residue ring},\ 0\le v<1,\ F_s(v)\le v\}.
\tag{D}
$$
Stop the first test upon the first failure. In the second test check every lift of a lost digit. The following proof supplies both equalities.

**[P] Realization.** A depth-$h$ formal motif is determined by the initial $h$ digits. Each unit motif occurs in the first-hit tree, well beyond the root cut. For integers take a sufficiently large power $2^j$ in the required class after rescaling. The powers exhaust units since the order is $q-1$ modulo $q$ and $2^{q-1}-1$ has valuation one. Raising a principal unit of positive valuation of its difference from 1 to the $q$th power increases this valuation by one by binomial expansion. Large labels ensure positivity along the finitely many words. The stem of powers first hits 1 after exactly $j$ steps. No descendant here can be 1 since its forward orbit would have to reach this large stem label, outside the root cycle. For the four integer cases the cycles at 1 in shortcut order are respectively $(1,2),(1),(1,4,2),(1,3,8,4,2)$.

For the polynomial rule, ordinary powers of $z$ need not exhaust the units. Fix desired precision $h$, and powers of two $L\ge h$ and $M\ge L+h$. Start at $z^M=1+t^M$. Perform $L$ odd inverses, inserting an optional multiplication by $z^L=1+t^L$ just before step $j+1$ for $1\le j<h$. In the error $e=x-1$, an odd inverse sends $e$ to $ze/t$, and an insertion changes $e$ by $t^L(1+e)$. All states remain units since each inserted error is divided at most $L-j$ times and the initial error is divisible by $t^M$. Changing the decision at $j$ toggles precisely digit $j$ as its lowest final change, even with subsequent fixed insertions, since all remaining multipliers apart from $t^{-(L-j)}$ are units. Choose these decisions in increasing order to realize any prescribed unit. Here 1 is fixed and the stem again lies below the cut. Nonunits in both models give unary motifs and occur by taking an odd inverse from $2x\equiv1\bmod q^2$ in normalized integer labels, or from $z$ in the polynomial case. Every realized subtree occurs induced in a sufficiently large clip, since the only outgoing edge at its top leads outside the subtree. This proves the upper bounds in (D) by the finite disk lemma and (Z).

**[P] Sufficiency, including possible cycles in a clip.** For $s$ strictly below the first infimum choose $s<s'<s''$ still below it. At $s'$ the increasing iterations are bounded by $s'/s''$ by comparison. Moreover
$$0\le b_{h+1}(s')-b_h(s')\le(s'/s'')^{h+1}$$
pointwise. Indeed the formal series have nonnegative coefficients, the difference has nonnegative coefficients starting at degree at least $h+1$ by geometric expansion, and its sum at $s''$ is bounded by 1. Thus for rational $s'$ and large $h$, $v=b_h(s')$ satisfies $F_s(v)=(s/s')b_{h+1}(s')\le v$ since $v\ge s'$. Conversely any supersolution bounds all iterates. Both finite tests in (D) can be enumerated, using rational $s$ also for upper tests by monotonicity. A failure at a given real $s$ persists at larger arguments, possibly at an earlier iteration.

For any such supersolution at $s$ and any finite subgraph obtained by deleting vertices or edges, retain one original arrow for each remaining edge. Independently assign the edge $x\to y$ to $x$ with probability $v(x)$ and otherwise to $y$. A vertex gets all its incident edges with probability at least $v(x)\prod_{u\to x}(1-v(u))\ge s$ because each vertex has at most one outgoing edge and incoming arrows are among formal children. This applies on the cut tree too. For $0\le a<s$ thin each event to probability $a$ with its own independent coin. Adjacent events are incompatible, and events on an independent set use disjoint trials. Inclusion-exclusion gives $I_H(-a)$ as the probability of no events, strictly positive since all thinning coins can fail. Thus even a hypothetical long integer cycle introduces no smaller radius. This proves (D) and the limits. In particular the negative zeros closest to zero for successive tree depths converge monotonically to $-R_q$.

**[C] Two-sided certificates.** Divide the lower and upper columns by $10^9$. The last columns count iterations, including the stabilizing comparison for lower bounds.

```text
q precision lower upper lower_steps upper_steps
3 11 181837070 181837553 81 41
5 8 186872782 186872785 47 25
2 14 164048000 164238000 855 478
```

**[P] Verification of this table.** In each row of the indicated precision the even child is known and the odd child, if present, has $q$ possible last digits. For the lower endpoint take the largest child value and round each division by $1-b$ up on the indicated grid. Stabilization below 1 gives a supersolution. In the integer cases pin the one row $x_*=-1/(q-2)$ modulo the precision to $1/2$ after checking that its update is at most $1/2$. For the upper endpoint take minima and round down. These are lower bounds on all formal iterates until failure. A value $\ge1$ suffices, as does
$$b_h(2x_*)+4s>1$$
using the lower bound there. Indeed $x_*$ is its own formal odd child, so if the iterations all survived then their bounded monotone limit at $x_*$ would satisfy $b(1-b)\ge s/(1-b_h(2x_*))>1/4$, impossible. The program uses two successive divisions with intermediate values checked below scale before the next multiplication. Each numerator fits in 64 bits since it is at most $10^{18}+10^9$. The improvement over the degree-three bound $4/27$ does not rely on separating all branching vertices. The standard inverse edge $8\to5$ joins two such vertices. For comparison, degree $\Delta\ge2$ alone permits the constant nonroot bound $1/\Delta$ in (Z) at $s=(\Delta-1)^{\Delta-1}/\Delta^\Delta$, since nonroots have at most $\Delta-1$ children and the initial ratio is at most $1/(\Delta-1)$. Take a strictly smaller $s$ to ensure strictness.

**[P][C] Fusion graphs.** For the integer maps a uniform disk for $G_N^+$ has radius $0.088567402$, improving the maximum-degree-five value $256/3125$. Mark original degree-five vertices high. Such $x$ have $2x\equiv d\bmod q$ and at least three neighbors of lower degree, namely $2x,x-1,x+1$. This uses $q\nmid d$ and the five neighbors being distinct. Thus at most two high children occur at a high nonroot in (Z). Nonroot high and low bounds $H=230/1000$ and $L=194/1000$ work because
$$s=L(1-H)^3\le H(1-H)^2(1-L)^2,\qquad s/(1-H)^5<1.$$
For polynomial clips use the general degree-five value.

**[P] Sharp fusion radius as a computable real.** The limit $\inf_N r(G_N^+)$ admits two-sided approximation too. Upper tests use finite clips. For lower tests iterate (Z) from zero for $h$ rounds at rational $s'$, ordering each list by label, on the family of all finite induced subgraphs and roots. Check that the depth-$h$ values are below one and supersolutions at $s<s'$ including their child contexts. The test sees only induced balls of radius $h+1$ with deletions. For integers one can enumerate them by listing every walk template from an unknown positive root $x$ under the forward rule, its two partial inverses and the two neighboring translations. Labels are rational affine functions of $x$ on each itinerary. All domains, comparisons, identifications and possible edges reduce to finite lists of linear inequalities and congruences in one integer, decided by splitting into residue classes and intervals. Allow arbitrary deletions inside the resulting balls. Every finite pattern occurs in some sufficiently large clip before deletion. For polynomial masks the same enumeration uses binary digit strings padded by high zeros. Addition or subtraction of 1 uses a carry, and doubling, right shifting, XOR and multiplication by $1+z$ use at most one digit of memory or lookahead. The inverse condition is checked by reversing input and output in the corresponding test. To decide a pattern, guess simultaneous digits of all finitely many labels from low to high. Track the indicated local conditions, positivity and the last unequal bit in each comparison. Pad beyond the largest label to flush shifts and carries. Existence is reachability in this finite state graph. Enumerate partial walks by checking absence of an odd preimage via parity of the popcount of $zx+1$ and checking the positive endpoint for subtraction. This also enumerates all required induced balls. The lower test suffices by induction on graph size and is eventually successful for any $s$ below the limit by choosing $s',s''$ and using exactly the geometric tail estimate above in the deletion contexts. **[H]** No closed form for these radii is inferred.

#### Partition functions, Lee–Yang zeros and the algebraic census

**[P] Field and temperature.** For $m$ edges define
$$Y_H(u,y)=\sum_{A\subseteq V} u^{|\partial A|}y^{|A|},\qquad u=e^{-2\beta}.$$
The partition function with dimensionless field $h$ is $e^{\beta m-h|V|}Y_H(u,e^{2h})$. For the zero-field tree with $n$ vertices the disagreement edges and one root spin determine the configuration, giving $Y(u,1)=2(1+u)^{n-1}$. Thus the finite temperature-polynomial zeros in $u$ all equal $-1$, with multiplicity $n-1$. In field, tree polynomials conditioned on a negative or positive root obey
$$Y^-=\prod_c(Y_c^-+uY_c^+),\qquad Y^+=y\prod_c(uY_c^-+Y_c^+).$$
These formulas specify the exact polynomials at every depth without expansion.

**[P] Circle theorem in these variables.** At $0\le u\le1$ the single-edge polynomial $1+u(a+b)+ab$ cannot vanish for $|a|,|b|<1$ since $|1+ua|\ge|u+a|$ and $1+ua\ne0$. Multiply using distinct incidence variables. Contract two variables at the same vertex by replacing $A+Ba+Cb+Dab$ by $A+Dy$. This retains just the assignments that agree. For any other variables in the open unit disk the pre-contraction polynomial on $a=b$ has no zero there, so $A\ne0$ and $|D|\le|A|$ by the product of the two roots if quadratic. This proves preservation. Iterating and inserting factors $1+y$ for isolates gives the desired field polynomial. Complementation of $A$ in the subset sum gives reciprocal symmetry, hence every field zero has modulus one. On trees for $u<1$ their exact ordered arguments are the unique solutions of
$$\psi_{\rm root}(\phi)=(2j+1)\pi,\quad 0\le j<n,\qquad
\psi_v(\phi)=\phi+\sum_c g_u(\psi_c(\phi)),$$
where $g_u$ continuously lifts $\arg((u+e^{it})/(1+ue^{it}))$ starting at 0. Indeed $g'_u=(1-u^2)/|1+ue^{it}|^2>0$ and a full turn maps to one full turn by the inverse Möbius map. Thus the phases increase from 0 to $2\pi$ times the subtree size, and they are the arguments of $Y^+/Y^-$ by the recursion, whose denominators stay nonzero on the circle. At $u=1$ the polynomial is $(1+y)^n$.

**[P] Independent sets.** On trees put $E_v=\prod_c P_c$, $P_v=E_v+w\prod_c E_c$, since selecting the root forbids selecting its children. Here $P_v$ is the full independent-set polynomial and $E_v$ excludes the root. On clips enumerate every subset by adding its lowest bit to an already processed subset, testing adjacency to that vertex and increasing the cut size by its degree minus twice the number of already selected neighbors. Thus the same computation produces both $I$ and $Y$.

**[C] Selected exact output.** The first block gives root-1 trees at depth 16. The second lists $N=16$ clips with final flag 0 for ordinary and 1 for fusion. The label $2+1$ denotes the polynomial model. Columns count real roots and nonreal conjugate pairs with multiplicity. Divide lo and hi by $10^9$ for a closed interval for the *positive magnitude* of the nearest negative independence root. Z columns refer to $Y(u,1)$.

```text
tree V degree real pairs lo hi
T3+1/16 274 157 63 47 194002712 194002713
T3-1/16 235 132 64 34 196289200 196289201
T3+5/16 136 76 38 19 200277446 200277447
T5+1/16 80 45 25 10 219208724 219208725
T2+1/16 1982 1192 412 390 169630106 169630107
clip E I_degree real pairs lo hi Z_degree real pairs
3+1/16/0 12 10 10 0 243018826 243018827 12 12 0
3+1/16/1 26 7 7 0 151551305 151551306 21 5 8
3-1/16/0 13 9 9 0 252761725 252761726 12 10 1
3-1/16/1 26 7 7 0 153066604 153066605 21 7 7
3+5/16/0 12 10 8 1 267949192 267949193 11 9 1
3+5/16/1 26 7 7 0 155799333 155799334 21 7 7
5+1/16/0 11 10 10 0 237286219 237286220 10 6 2
5+1/16/1 25 7 7 0 156217216 156217218 21 5 8
2+1/16/0 15 9 7 1 217699902 217699903 15 15 0
2+1/16/1 28 7 7 0 147482002 147482003 22 8 7
```

**[C] Full exact data.** The same files cover every depth $0\le k\le16$ and clips $N=8,12,16$. The file `zerospoly.out` lists coefficients in ascending degree for T (tree $I$), I (clip $I$), Z (clip $Y(u,1)$) and Y (coefficient of $y^j$ in clip $Y$, last index $j$, expanded in $u$). The file `zeros.out` gives all census rows. For each polynomial T, I and Z of positive depth or clip size, `zeroscenters.dat` supplies an exact algebraic specification of every root. Following each tag and row count, a triple $x,y,m$ specifies the unique distinct root of that polynomial of multiplicity $m$ inside
$$\left|w-\frac{x+iy}{S}\right|<\frac{r}{S},\qquad S=2^{60},\quad r=\lfloor(S+|x|+y)/2^{36}\rfloor,$$
together with its conjugate if $y>0$. At depth zero $I=1+w$.

**[P] Why the integer checker proves isolation.** For a degree-$n$ polynomial $P$, the inequality $n|P(c)|<\delta|P'(c)|$ proves existence of a root within distance $\delta$ of $c$. Otherwise the sum of reciprocals giving $P'/P$ has modulus at most $n/\delta$. For a declared multiplicity $m>1$, verify by exact division that $Q^m$ divides $P$ for a factor among $1+w,1+2w,1+3w+w^2,1+5w+6w^2+w^3$, and apply the existence test to $Q$. This suffices for at least $m$ roots counting multiplicity. Check disjointness by squared distances, keeping each upper-half disk clear of the real axis, and verify the multiplicity sum equals degree. There is no room left for an additional root. In particular a disk on the real line contains a real root by conjugation, also for a powered factor since a nonreal conjugate pair would contribute at least $2m$. A final squared-distance test separates every nonreal independence root from the nearest negative one.

All triples are untrusted witnesses. The verifier uses exact scaled Horner evaluation or the tree product recursion with its differentiated version. At a node $P,E,P',E'$ share a common positive scale, which cancels in the test. A complex center $a+ib$ carries an absolute error bound $e$. The product with $c+id$ of error $f$ has error at most $e(|c|+|d|+f)+f(|a|+|b|)$. A right shift by $j$ in both coordinates replaces $e$ by $\lfloor e/2^j\rfloor+3$, covering the two roundings. The checker uses the upper bound $|a|+|b|+e$ for the value and lower bound $\max(|a|,|b|)-e$ for the derivative with their respective errors. Thus no numerical root finder, sign sampling, or assumption of simple roots enters the certificate.

## Control verdicts and elimination filter

**[P] Strong sparse test for both spin thresholds.** For the ray from 7, even the exact two thermodynamic threshold *values* survive at every positive 3-unit root. Care is needed here. **[R: Wave 121A Stage-1 record ([autopsy](../autopsies/wave121a-c151-2adic-analysis-and-c152-electrical-networks.md)), now [Dossier #42](./2adic-analysis-and-electrical-networks.md) §152.1, “The sparse escape control has the same integer branching number”, and its Gate 0 control definition]** (Stage 2, `E2`.) The Wave 121A Stage-1 even-parent argument treated the ordinary odd inverse $u\equiv1\bmod4$ as protected. Dossier #42 has since absorbed the repair below as its erratum `E1`, crediting this record. **[P]** This is precisely the residue eligible for editing. For example the ray begins $7,11,17$, and 17 loses its ordinary parent 26. The following paired-branch argument repairs the lower bound.

**[P]** Only finitely many new arrows can occur in a fixed first-hit tree, since their sources are on a strictly increasing ray which would have to hit the root. Removing them leaves finitely many pieces bounded above by ordinary formal growth. For the lower bound start far enough down the doubling stem to pass the finite cuts and additions, at a live label $x>128$. Among $y=2^j x$, $0\le j\le5$, one has $y\equiv2\bmod9$. Then $y,4y$ have live ordinary side children $u=(2y-1)/3$ and $4u+1$, respectively. They cannot both lie on the ray. Starting at $u>25$, three updates with offsets at most 7 give at most $(27u+133)/8<4u+1$, whereas four ray updates give more than $81u/16>4u+1$. Thus at least one side edge survives. Use it and the pure doubling line, padding each to depth eight by doubling. Both live endpoints exceed $x$ since the side path gives $(256x-2^{8-l})/3$ if the side step has position $l$. This repeats indefinitely, yielding exponentially many live vertices at levels $n$ along a subsequence.

Fix $1<b<4/3$. At each retained live vertex of such a level $n$, start the ordinary block flow above, with the same $C_b b^{-j}$ bound at relative depth $j$ for every start. Across all flows, first deletions at depth $j$ cost at most $O_y(n+j+1) C_b b^{-j}$ in total mass, where the implied constant depends on the original root. Indeed their labels are at most the root times $2^{n+j}$ and each deleted source has a unique ordinary path back up to that level before the cut. Below any retained vertex beyond the finite exceptions, a path following unchanged arrows is an actual first-hit path until its first deletion. Summing costs gives $O_{b,y}(n+1)$ against exponentially many unit flows. At least one retains positive mass. Restrict its ray law to paths avoiding the cuts, normalize, and attach the finite stem. This proves the branching lower bound by letting $b$ increase. The ordinary block flow used here is the lower half of $\mathrm{br}=c$, so this conclusion carries the Lemma 19.1 recommendation (`E1`); the paired-branch combinatorics itself is unconditional. For the two-edit control an intact deep subtree suffices. Thus the strict regimes for both spin tests agree even in the presence of actual escape or an added cycle (conditionally on Lemma 19.1, `E1`).

**[P][C] Five controls.**

* $3x-1$ has the cycles through 5 and 17. It shares the binary coding, integer branching thresholds (lower half via `E1`), hard-core uniqueness and sharp independence radius. Its real bounded section already carries the nonsmooth relation.
* $3x+5$ has the 187 cycle with a denominator defect visible away from 2 and 3. Uniform parity complexity and the thresholds for $q=3$ cannot distinguish the target.
* $5x+1$ cycles through 13 and 17. The two spin thresholds move, but the phase pattern on the open intervals and the entire positive hard-core uniqueness result persist. No divergent integer trajectory for this map is inferred from computation.
* The polynomial masks have multiple components and perfect prefix coding. The offset-1 tree admits hard-core coexistence at 90. This separates the residue contractions in §156.2, with no implication for integer reachability.
* The sparse ray actually escapes and the separate two-edit rule actually cycles. The finite checks use genuine edited arrows. Neither the LZ cost nor a limiting pressure can exclude both examples.

### Theorem M audit

**[R: [Wave 60 autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2 including F7–F8, [Wave 82 autopsy](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md) item 2, [Wave 99A autopsy](../autopsies/wave99a-theorem-m-inversion-and-f10.md) §3, [Wave 110A autopsy](../autopsies/wave110a-c105-extremal-trees-and-c106-quadratic.md) §2, [Wave 115B autopsy](../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md) Executive Summary item 2, and [Dossier #21](./rotating-local-limit-and-fusion-graphs.md) final audit F-REC and F-LOC]** These are used as audit vocabulary only. These are the scope tests used below.

**[P]** A uniform implication fails if any control satisfies its hypotheses while violating its conclusion. The controls need not refute the same implication. Applicability is checked separately.

* **F0 · Periodic rules.** A single residue can change the degree of the program family. The compiler uses general affine updates. It does not specialize to the odd-offset rule.
* **F1 · Closed local tests.** Positive integers meet every binary cylinder, including prefixes of negative integer orbits. A closed condition containing all positive integers contains the whole binary space. The Wadge classifications refer to that ambient space.
* **F2 · Finite or sparse edits.** Editing two labels defeats a robust cycle exclusion. Exact local densities and finite polynomial coefficients can change. The proof does not require their stability.
* **F3 · Bounded offsets.** Ray steering defeats a bounded-offset growth contradiction. Factoring out a common $d$ in the cycle numerator and scaling tree residues by $d^{-1}$ require constancy. The real register uses the explicitly larger bounded alphabet of Dossier 20.
* **F4 · Exceptional sets.** The whole positive cone has Haar mass zero. Even Kurtz-random critical uniqueness cannot decide the integer endpoint. Density-one time estimates leave exceptional dips.
* **F5a · Rational cycles.** The affine identity gives a rational 2-adic cycle for every periodic word, as its denominator is odd. The cost per repeated block cannot test integral cancellation.
* **F5b · Fixed rank.** A finite entropy estimate has no uniform force as block length grows. The finite residue enclosures are valid at infinity by checked inequalities. Their numerical width alone is never used to prove equality.
* **F6 · Components.** Every tree argument conditions on first hitting the selected root. Declaring the exploration exhaustive over positive labels would assume the target.
* **F7 · Spectral detection.** Polynomial zeros constrain partition functions on the chosen graph. There is no spectral estimate that singles out one integral divisibility event here.
* **F8 · Entropy and capacity.** A fair input experiment and a computable integer input have different information budgets. Even the ternary conclusion uses a specific fair marginal estimate. There is no entropy-based transport of the counting measure on a fixed orbit.
* **F9 · High lifts.** The enclosing recursions explicitly allow all lost digits. The guard compiler changes one high congruence. A fixed register alone cannot identify that choice.
* **F10 · Inverse attachments.** The recursion retains each edge inside a tree. There is no attachment assertion for unseen labels. The common sharp disk even survives the possible presence of cycles in a clip by the independent edge assignment proof.
* **F11-NF · Number fields.** Local valuation loss and parity isometry alone supply no positivity, integral descent or order structure. The shell proof uses ordinary integer intervals.
* **F12-GGT · Affine displacements.** Slope, translation and denominator cancellation are distinct. A length or a valuation at the distinguished places cannot certify the denominator test at all primes.
* **F-REC · Shared records.** Substrings of one orbit share history. No count of windows is treated as independent samples. The broadcast proof weights the product law by $1+AB$ before using joint posteriors.
* **F-LOC · Local limits.** The disk lower bound is uniform over finite motifs, with realization for sharpness. Neither that realization nor Gibbs uniqueness on a deterministic component gives an outgoing path from every label to 1.

### Red-team decisions

**[P]** Signs and conventions matter. An odd inverse must be positive, a returning root is removed exactly once, and adjacent forks exist. Upper and lower hard-core arrays exchange their order under one update. The ternary coordinate reads backward gaps. Half-open real cylinders require the left-germ computation. **[C]** Independent checks include exact forward verification of every tree edge through depth 16, all length-six input streams over $0,1,2,3$ for the height construction, the guard congruences on square-compatible exponents and the actual effects of the two edits. **[H]** No lower bound is obtained on the minimum of a hypothetical counterexample, including at $2^{71}$. The open bridges are still missing at every floor. The heavy per-root numerical checks justify enclosures only. No result is designated kernel-checked.

## Reproduction

**[C]** Run `(ulimit -v 240000 && timeout 12s ./replay.sh)` from the verification bundle. (Stage 2, `E4`.) The Stage-1 driver hard-codes the bundle directory, the statement path and the assembled manuscript path; edit those three lines when relocating. The inner pipeline (`runall.sh`, the digest check and the assembler) was verified to pass byte for byte from a relocated copy. The driver builds C11 sources with GCC (including unsigned 128-bit arithmetic and OpenMP) and uses Python 3 with standard-library modules. It checks the frozen statement, regenerates every numerical table in a fresh working directory, verifies input and output digests and compares the assembled manuscript byte for byte. Floating-point guesses do not enter the checker. The complex centers are untrusted dyadic input, independently proved to isolate all roots. The hashes below bind the exact data to the prose. A replay verifies the finite certificates, not the analytic arguments or the cited inputs.

**[P] Reading the constant certificate.** For $1\le x\le2$, $z=(x-1)/(x+1)$, integrate the geometric series for $2/(1-z^2)$ through 40 terms to enclose $\ln x$ by twice the odd power sum through degree 79 with remainder at most $2z^{81}/(81(1-z^2))$. Divide larger arguments by two, adding $\ln2$ each time. Radicals use integer square roots on a $10^{-22}$ grid. Enclose the entropy with separate lower and upper bounds for both factors of each term. The branching ratios use exact positive integers, then round outward. In the constant table beta is the shell exponent, Ising and rec are inverse temperatures, and the last two pairs are polynomial branching and critical correlation.

```text
scale=10^11 lower upper
a 63092975357 63092975358
H2(a) 94995552718 94995552719
beta 94998431347 94998431348
Ising3 97295507452 97295507453
rec3 131695789692 131695789693
Ising5 119894763639 119894763640
rec5 154448495242 154448495243
brCF 149986922415 150016403649
thetaCF 66659376953 66672479434
CF reconstruction square equals thetaCF
```

**[C]** The full real floor checks and additional consistency checks follow. The two rows labelled edits concern the growing ray from 7 and the two-edit cycle, respectively. A separate depth-24 check counts surviving unit labels and the paired-fork test checks all six live classes. `treeZ.data` contains all expanded tree temperature polynomials in increasing degree. The forward checks use coefficient masks in $z$, independently of the $1+z$-adic residue tables.

```text
minus: initial cells, closed family, splits, max steps, max floor
8192 18421 13386 470 115822410943684587303994732
register: classes, CRT period, trap size, trap max
32 13568 44097 61058
lower pressure millionths 1170802
h, start classes, sum odd lengths, longest incl final odd
0 32 2227 1344
1 32 14481 1343
2 32 4054 609
3 32 8054 830
4 32 4574 881
5 32 27973 2753
6 32 5860 3108
7 32 12604 1131
8 32 16116 923
9 32 22266 1341
10 32 4257 290
11 32 9875 737
12 32 8642 1931
13 32 11523 1127
```

```text
one-residue trials 131220
height streams 4096
fusion witness 44283701/500000000
live level 6 q,unit roots,min,max,sum 3 1458 3 10 8192
live level 6 q,unit roots,min,max,sum 5 62500 1 9 186624
forward edges checked q,d,V-1 3 1 273
forward edges checked q,d,V-1 3 -1 234
forward edges checked q,d,V-1 3 5 135
forward edges checked q,d,V-1 5 1 79
forward edges checked q,d,V-1 2 1 1981
edits up to 65536, V16, I(G16,1) 10 225 5120
edits up to 65536, V16, I(G16,1) 2 114 4940
sparse live depth 24 333
paired live forks modulo 9 PASS
```

**[C] SHA-256 manifest.**

```text
0b2b4798d56c7e57ff23ca6d084b8c855723677342e50611c1b3cd56b74da9e3  audit.out
2919312e39ade5818e9d4a2bd21a4a59376be5f01f62756f786c09b6537bb19c  constants.out
61577ff7f5e1b58a11170b69c6f1fd57f73f9c58602d1be359190df872210d06  hc.out
79430a17f76be52bed99ecf2374e1fb863764f441cdd07bced5d208c3f744626  info.out
0d53a4b50f9b29460d3de70737de3ee3750a42f0d38b959a7417942735a85fd6  mag.out
644c7cf7642aed1dab9254a61c17a5d5b2ddb8a630824b028bd04a49fad3037b  real.out
684bdaee0a6effab000d122ff0c0dcaba28d283aeee9ebbb219016e7aaa00fff  zeros.out
f491389b5642b2f04dc5f1adc901b105031b3508f766090bd69a5250f0b249c0  zerospoly.out
320beb4b80fabb25f7ceec6ff3b34f5d5206d28c0338df5bf1f01d92d8fdf243  zerosradius.out
1f49ef2ddb0a490743d1de0ce316ac5a350b98b4a40b9817139d702b33e8e2aa  zerosrows.out
fb488e1bb2010ff362884d80ebdb9ea07a7d3574bd07b1e4420e3b6fad877ec4  info.data
6f1ca9cf5994a7b08bf6876ef5614a9d541663b162334933933c6e33ac1d7a30  treeZ.data
6ef69aab69708d5c8a66f1d9e80023ff75b3fde497933999d756f049a739c183  zeroscenters.dat
```

## Referee Certification Record

**Verdict: `CERTIFIED WITH ERRATA`.** This is the cross-model hostile Stage-2 referee audit (Wave 140) of the Wave 122A Stage-1 manuscript and its verification bundle. It found **0 fatal errors**, **6 repairable errata** (absorbed above) and **10 minor notes**. New code was written from the mathematical definitions in this text, with no reuse of Stage-1 code. Independent recomputation made **2,723 named comparisons** against Stage-1 values, plus **146,097 exact referee assertions**, with **0 unexplained mismatches**. Three printed hard-core search statistics differ for an identified reason (`E3`).

**Replay and integrity.**
- The frozen statement hash, all 30 source digests and all 13 output and data digests verify. The archived bundle is byte-identical to the working bundle.
- The Stage-1 replay passes in about 5 s under `ulimit -v 240000` and `timeout 12s`. It regenerates every table and the whole manuscript byte for byte.
- From a relocated copy, the inner pipeline (all jobs, the digest check and the assembler) also passes byte for byte. The outer driver pins three absolute paths (`E4`).

**Independent recomputation.** Every job ran under `ulimit -v 240000` and `timeout 12s`.
- **§155.1 information tables and constants (640 comparisons).**
  - All 28 stream rows (length, ones, LZ76, 4-block entropy floor, factor counts) and all 20 infinite-count tails are identical.
  - The carry-free cycle minima, the sparse ray (1041 edits) and the two-edit cycle agree.
  - All eight length-11 parity permutations agree.
  - The exact ternary masses for $j\le5$ are reproduced as identical reduced fractions, and nonunits receive zero mass.
  - The binomial shell bound is reproduced exactly, using $(2+\sqrt3)^b=A+B\sqrt3$.
  - All constant brackets are reproduced at 90 digits, including $\beta-h=2.88\times10^{-5}$.
  - The carry-free branching bracket is reproduced at identical parameters.
- **§155.2 real floors and register (80 comparisons).**
  - The $3x-1$ closure gives 18,421 cells and maximal floor $115822410943684587303994732$ under five processing orders, with no width-one tie. The split and step counts match for the stated order (`E6`).
  - Both contracting section branches are verified exactly.
  - The register checks all agree:
    - the 31 scripted residues and the CRT period 13,568;
    - the hull of 44,097 floors up to 61,058;
    - chains of length 22 and default outputs $\equiv0\bmod 6784$;
    - all integers $1,\ldots,399999$ reaching 1;
    - all 42 entries of the left-germ table, with longest 3,108;
    - the pressure sum $1170802$ by exact integer tenth roots;
    - the Moran exponent $s\approx0.98329$.
  - The Dossier #20 §20.4 closure for $d=+1$ (18,031 labels) is also reproduced; it uses the opposite sign, so there is no conflict.
- **§156.1 magnetization (4 enclosures and 10 check families).** For every $\beta$ the referee enclosure lies strictly inside the claimed one. It is built from a residue subsolution, a residue supersolution with the contraction lemma, and propagation to fork depth 58 on the actual tree. An upper bound from max-map iteration, which needs no contraction lemma, agrees.

| $\beta$ | referee enclosure of $m_1$ |
|---|---|
| 1.0 | $[0.1347578357991,0.1347816822136]$ |
| 1.2 | $[0.44105388768182186,0.44105388768200196]$ |
| 1.5 | $[0.6927907935217153306,0.6927907935217153322]$ |
| 2.0 | $[0.8884089126226082013,0.8884089126226082034]$ |

- **§156.2 hard-core (292 comparisons).**
  - Cycle cuts and positivity exceptions agree.
  - The residue cycles and side types for $q=3$ ($d=1,-1,5$) and $q=5$ agree.
  - Every weighted row inequality holds, including the row-8 split, which is necessary: without it the bound is $45/44$.
  - All 20 root-density enclosures fall inside Stage-1's.
  - All 230 carry-free uniqueness intervals contract.
  - Coexistence at $\lambda=90$ is certified at $r=8,10,12,14$, with all 32,768 inequalities rechecked in exact integers.
- **§156.3 zero-free disks (1,697 comparisons).**
  - The referee radii lie inside the claimed enclosures:

| radius | referee enclosure | precision |
|---|---|---|
| $R_3$ | $[0.181837448,0.181837519]$ | $r=13$ |
| $R_5$ | $[0.186872783,0.186872785]$ | $r=9$ |
| $R_{\rm cf}$ | $[0.164088874,0.164136002]$ | $r=20$ |

  - All 535 polynomial coefficient lists in the exact data are reproduced.
  - All 85 tree nearest-root intervals check by the exact recursion (Z).
  - Real and pair counts check by exact Sturm sequences with multiplicity: 80/80 tree rows and 240/240 clip comparisons.
  - All 3,584 root witnesses, 93 of them multiple, are re-verified by an independent exact checker.
  - The fusion constant is exactly $44283701/500000000$.
  - The high-vertex structure of $G_N^+$ is confirmed for $N\le10^5$ on all four integer maps.
- **Referee self-checks (146,097 assertions).** These cover:
  - the valuation $v_3(4^s-1)=1+v_3(s)$ for $s\le20000$;
  - the validation and mod-16 dispatch logic of the one-residue compiler;
  - all 4,096 length-six height streams of the multiplicative-escape reduction;
  - the $E_0$ block code;
  - monotonicity of the Kurtz description lengths;
  - the threshold identities.
- **Paper audit.** Every proof in Continents 155 and 156 was read line by line, with no broken inference beyond the errata. This includes:
  - the ternary randomness equivalence;
  - the rank code and its sharp limits;
  - $E_s\sim_B E_0$ with non-isomorphism;
  - the three Wadge degrees;
  - the real-floor codings;
  - the closed escape set;
  - the one-residue compiler;
  - the two flow criteria, the Kurtz-random bridge and the unary-ray lemma;
  - integer hard-core uniqueness and inner separation;
  - the disk lemma, realization and edge assignment, which needs no acyclicity;
  - the circle theorem and the isolation lemma.

**Absorbed errata.**
- `E1`: the identification $\mathrm{br}=c$ on the actual trees uses the lower half of Dossier #19 Theorem 19.A, which rests on Lemma 19.1 and carries that dossier's external-review recommendation. Stage 1 did not disclose this. Now flagged at each use, with the unconditional parts and fallbacks stated in the dependency map.
- `E2`: two citations pointed to non-public Stage-1 working files: the Wave 121A manuscript and a Wave 110B script. They are replaced by Dossier #42 §152.1 (which already absorbed the paired-branch repair) and by the self-contained register specification.
- `E3`: the Stage-1 hard-core program leaves the zero residue class at $[0,0]$ after the first round. All certificates remain sound, because the defect only loosens bounds. The printed statistics (18 rounds, pass 410, gap $0.547$) belong to that looser variant. The stated algorithm gives 4 rounds, pass about 208 and gap about $1.164$.
- `E4`: the replay driver hard-codes the bundle, statement and manuscript paths. The public text uses repository-relative links and documents relocation.
- `E5`: summary drift in the Stage-1 autopsy. It states $\mathrm{br}(\mathcal T_1)=c$ and the exact thresholds without the Lemma 19.1 flag. It also asserts that $\lambda_c=+\infty$ and $R_3$ survive the sparse escape control verbatim, which no section proves; only the spin thresholds are treated, conditionally. This dossier governs.
- `E6`: the split count and maximal row length of the $3x-1$ closure depend on an unstated processing order (largest cell first). The family size, the maximal floor and the conclusion do not.

**Minor notes.**
- `M1`: Tao's oscillation is defined in (1.27); (1.26) is the bound of Proposition 1.14.
- `M2`: classical precedents are now cited as context (Lyons; Evans–Kenyon–Peres–Schulman; Pemantle–Peres; Shearer; Scott–Sokal; Lee–Yang; Asano; Kurtz–Simon; Dougherty–Jackson–Kechris). All arguments remain self-contained.
- `M3`: autopsy citations are redirected to the certified Dossiers #28, #33 and #42.
- `M4`: the ray's bit length 1202 is that of the state after step 2048.
- `M5`: the 4-block entropy diagnostic depends on alignment (period-4 cycles score 0). The binomial line and the carry-free square line are consistency checks, not certificates.
- `M6`: the carry-free branching bracket is valid but under-converged. Units modulo $t^{15}$ give $[1.49991650566,1.50009206852]$. Equality with $3/2$ remains `[H]`, as in Dossier #42.
- `M7`: wording in the register section:
  - "trap" and "hull" name the same set;
  - $r_0$ denotes both a residue and a root floor;
  - the first-carry bound $f/x\le1/(3\cdot40704)$ refers to carries above the hull;
  - the true dimension lower bound is $s\approx0.9833$.
- `M8`: in the magnetization section:
  - the width bound $\kappa^j$ should use the minimum fork count along paths;
  - max-map iteration alone already gives rigorous upper bounds;
  - $r\ge3$ is implicit.
- `M9`: in the hard-core section:
  - the range $[\lambda/(1+\lambda)^2,\lambda]$ uses at most two children;
  - each leaf prescription is applied at one fixed parity of depth;
  - "beyond the prefix" means subtrees avoiding the root and the vertex whose edge to 1 is cut;
  - the separation induction also uses $H\le\lambda$ and $L\ge0$ initially.
- `M10`: in the zero-free disk section:
  - the polynomial model has its own self-odd-child point $x_*=1$, which tightens the upper end of $R_{\rm cf}$;
  - the disk lemma's strict decrease chains through one-vertex connected extensions;
  - the supersolution of the sufficiency proof lives on residues modulo $q^{h+1}$;
  - the fusion "radius" $0.088567402$ is a zero-free lower bound;
  - a multiplicity checker must try every listed factor (in T2+1/13 two squared factors divide).

**Scope.** The following remain open `[H]`:
- vanishing information ratio on divergent integer orbits;
- a positive all-time growth exponent;
- the exact real negative-sign escape degree;
- which smoothness alternative holds for the real positive sign;
- the degree of boundedness for constant odd offsets;
- the critical endpoint decisions at integer root 1;
- the exact carry-free hard-core onset;
- closed forms for the radii;
- external review of Dossier #19 Lemma 19.1.

`Collatz.Conjecture` remains open.
