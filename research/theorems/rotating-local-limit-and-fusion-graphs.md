# Stage-2 Certified Permanent-Theory Dossier #21 — A Rotating Local Limit for Collatz Clocks, and Cuts, Widths and Layouts of Additive Fusion Graphs

> **Epistemic status:** **STAGE-2 CERTIFIED WITH ERRATA ABSORBED.** An independent hostile cross-model referee audited every statement line by line. The complete Stage-1 replay (ten stages: clock recurrence and controls, census and defect certificates, spectral certificates, spine, trees, diameters, angular profiles, box and renewal checks) passed under `ulimit -v 240000` and `timeout 12s` per job. Independently written code recomputed every table it covered (§15) with 0 mismatches. The referee found 0 fatal errors; errata E1–E5 (repairable) and M1–M10 (minor) are absorbed and listed in §14. These are paper proofs; there is no Lean. `Collatz.Conjecture` remains **open**, and no computation here verifies an infinite asymptotic.
>
> **Markers:** [P] paper proof given here; [C] bounded exact computation; [R] attributed input; [H] open. Tags on a heading or paragraph govern its subordinate statements and displays. A combined tag means the proof uses the indicated inputs.
>
> **Dependency map ([R]):**
> - **(Tao)** T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, arXiv:1909.03562: §7.1, Lemma 7.2 and Proposition 7.3, (7.7)–(7.10) ("Renewal process encounters many white points", PDF p. 35). Used, in the marked form of Dossier #7 §2, for the renewal estimate (1) of Theorem 109.2 and for (13b).
> - **(PT)** A. Petojević and S. Tamura, *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*, arXiv:2611.39424 v1, Corollary 13.41 (PDF p. 105; "merge with equal multiplication counts", `d_r = |r|/3^{v_3(r)}`). The paper notes that this also follows from Leen's admissible-offset theorem. Used **only** for the short proof of Theorem 109.1, its density-zero-edit and progression clauses (Theorem 109.1(b)), the basin cut in §6.3, and the restriction step of (13a).
> - **(D7)** Dossier #7 Theorem B ([`haar-table-natural-density-mazur.md`](haar-table-natural-density-mazur.md)): every 3-unit target of `3n ± 1` and `3n + 5` has a predecessor set of positive lower natural density. This is the **sole source of `p > 0`**. Every statement below that asserts nonconstancy of `P`, strict positivity of the constants in (8) or (13a), `P > 0`, or a positive-mass escaping family is conditional on it. To the referee's knowledge, this positivity is a repository result and is not established in the published literature.
> - **(D19)** Dossier #19 §3.3 ([`extremal-trees-sumsets-and-quadratic-countermodels.md`](extremal-trees-sumsets-and-quadratic-countermodels.md)): root-uniform homogeneous inverse blocks. Used **only** in the "Consequences of that input" paragraph of §10 and in the quintic fiber bound of §11.2. The §10 coefficient `1/(1 − p_c log_2 3) = 28.889…` (that is, `41.678… · ln N` shortcut steps) makes that corollary a strong stopping-time lower bound, and it stands or falls with (D19).
> - **(M)** Meta-barrier catalogue: Theorem M and `F0–F6` in [`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md); `F9` in [`../autopsies/wave82-thmh-cert-and-c46-w8-kill.md`](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md); `F10` in [`../autopsies/wave99a-theorem-m-inversion-and-f10.md`](../autopsies/wave99a-theorem-m-inversion-and-f10.md); the amendments in [`../autopsies/wave106b-c91-mult-threshold-and-c92-local-limits.md`](../autopsies/wave106b-c91-mult-threshold-and-c92-local-limits.md) and [`../autopsies/wave110a-c105-extremal-trees-and-c106-quadratic.md`](../autopsies/wave110a-c105-extremal-trees-and-c106-quadratic.md).
> - **Background only:** the Gaussian prefix clocks of Dossier #12 Theorem 91.2 ([`multiplicative-threshold-and-local-limits.md`](multiplicative-threshold-and-local-limits.md)) and the hitting-time CLT of Dossier #20 Part II ([`real-floor-parity-and-shift-synchronization.md`](real-floor-parity-and-shift-synchronization.md)). Neither supplies (1) or the local law (5).
> - Everything else is proved inline.
>
> **Scope boundary:** Part I is a distributional theory of the **finite-hit** subdistribution. Its mass `p` is the essential missing scalar, and nothing here shows `p = 1`. The rotating local law, the joint modular uniformity and the extremal constants hold equally for `3n − 1` and for sparse edits carrying a genuine escaping orbit (§11.1). They cannot by themselves prove convergence (§12, F2–F4). The angular-gap certificate, and hence the proved nonconstancy of `P`, concerns unedited `3n + 1` with target 1 and its hit-preserving sparse edits. Part II gives two-sided order estimates for expansion, separators, treewidth and spectral gap of the additive fusion graphs, together with crossing, layout, domination and burning results. These are sign-blind and say nothing about cycles or divergence.
>
> **Notation (M4).** Symbols are local to their part. In Part I, `h = log_2 X`, `λ = log_2 3`, `δ = 2 − λ`, and `c` is a clock period. In §5, `H = 2^{36}` and `F = 10^7`. In §6–7, `H_N`, `L_N` are the approximation minima, `l = log(2N)`, and `λ_1` is a Laplacian eigenvalue. In §8, `L = log_2 N` and `c = 5/2 − λ`. In §9, `h = ⌊N/2⌋` and `c(G_N)` is the component count. In §10, `H` and `S` are tree height and rank, and `δ` is a power saving.

---

## 0. Abstract and main theorems

**[H] `Collatz.Conjecture` remains open.** The frozen assertion concerns every positive integer, including starts omitted by the finite-time histograms below.

**[P, R]** On the basin of 1, shortcut time and odd count are jointly uniform modulo every fixed integer, in natural and logarithmic density. The standard clock is their sum. The absolute mass per joint residue is \(p/q^2\), where \(p\) is the density of the basin, positive by (D7). Taking \(p=1\) would exceed the result. First descent has a different law, with a strictly overweight class for every modulus \(q\ge2\).

**[P, R, C]** Write \(h=\log_2 X\). A marked form of Tao's Fourier estimate gives a scalar renewal equation for the whole array of first-hit counts with error \(O_A(h^{-A})\) in total variation. Its solution has a Gaussian envelope times a continuous periodic factor sampled at an irrational rotation. For unedited \(3n+1\) with target 1, a bound on the accumulated affine correction forces a gap in the angular measure for each clock. Given \(p>0\) (D7), the periodic factor is therefore nonconstant. The largest fiber and ordered collision count have asymptotic equivalents of orders \(X/\sqrt h\) and \(X^2/\sqrt h\), respectively. We give the constants as convergent profiles.

**[P]** For the additive graph with doubling alone the edge expansion, balanced separator size, treewidth and combinatorial gap have respective orders \((\log N)/N,\log N,\log N,1/N\). With odd multiplier \(a=3,5\), set \(\alpha=\log_2 a\). The corresponding orders are
\[
 H,\quad NH,\quad NH,\quad L,\qquad
 H=\min_{m\ge1}\{m\log(2N)/N+\|m\alpha\|\},\qquad
 L=\min_{m\ge1}\{m/N+\|m\alpha\|^2\}.
\]
Here \(\|\cdot\|\) means distance to the nearest integer. These are two-sided estimates, including near unusually good rational approximations. In particular **none is a uniform expander**. Fixed bounded offsets do not change the orders.

**[P, C]** We give exact natural-layout formulas, structural algorithms and finite certificates, including spectral enclosures and first-hit censuses. The clipped component of 1 has asymptotic density \(p\,\mathbb E W^{-1}\) (positive given (D7)), where \(W\) is the all-time peak multiplier of the fair parity walk. Its domination number also has a linear equivalent. Intrinsic graph crossings and the full asymptotics of several rooted invariants have narrower conclusions, specified in the ledger. All descriptions of finite graphs use the simple undirected convention unless explicitly directed.

# Part I · Clock laws (Theorems 109.1–109.3)

## 1. First descent

**[P]** Use \(T(2x)=x,\ T(2x+1)=3x+2\), and let \(\sigma\) be the first strict descent below the start, from step one. Put \(\lambda=\log_2 3,\ \beta=1/\lambda\). Every length-\(k\) parity word corresponds to one residue modulo \(2^k\). At each lift the two choices change the current endpoint by the odd integer \(3^{s}\), where \(s\) is the number of ones so far. At prefix \(i\) the real multiplier is \(3^{s_i}/2^i\) and the translation is bounded for fixed \(i\). Thus outside a finite set depending on \(k\), first drop at \(k\) requires and suffices that \(s_i>\beta i\) for \(0<i<k\) and \(s_k<\beta k\). This density argument allows finite exceptions.

**[P]** Start \(b_{0,0}=1\), set missing entries to zero and put \(a_{k,s}=b_{k-1,s}+b_{k-1,s-1}\), \(b_{k,s}=a_{k,s}1_{3^s>2^k}\), \(c_k=\sum_s(a_{k,s}-b_{k,s})\). Then
\[
 p_k=2^{-k}c_k,\quad
 d_\sigma(r;q)=\sum_{k\ge1,\ k\equiv r\bmod q}p_k,\qquad
 0\le d_\sigma-\sum_{1\le k\le K,\ k\equiv r}p_k\le2^{-K}\sum_s b_{K,s}.
\]
The tail is bounded by \(\Pr(\mathrm{Bin}(K,1/2)\ge\beta K)\), exponentially small by Markov with \(z^{s_K}\) at \(z=\beta/(1-\beta)>1\). This justifies the sum in natural density, also proving density zero for infinite descent times. Since \(p_1=1/2\), class 1 is overweight for \(q>2\), and \(p_5=1/16\) makes it strictly overweight for \(q=2\).

**[P] Sharp decay.** For \(k>1\), \(c_k>0\) if and only if \(\lfloor\beta k\rfloor>\beta(k-1)\), and then all of its mass sits at \(s=\lfloor\beta k\rfloor\). On this support \(p_k\asymp k^{-3/2}2^{-k(1-H_2(\beta))}\), with \(H_2\) binary entropy. The last bit is zero, and the first \(l=k-1\) bits have \(s=\lfloor\beta k\rfloor\) ones. At least \(1/l\) of these words stay positive after centering by \(\beta\), by rotating after the least partial sum among indices \(0,\ldots,l-1\). For the upper bound tilt to Bernoulli \(\beta\). The first third must stay above 0 and the last third, read backwards, below 1. Each has probability \(O(l^{-1/2})\). For the centered walk or its negative started at 0 or 1 stop on leaving \([0,\sqrt l]\). Exit is integrable since a sufficiently long constant-sign block forces it. Bounded overshoot and the stopped first and second moment martingales give top-exit probability \(O(l^{-1/2})\) and expected exit time \(O(\sqrt l)\). Markov handles survival to a third of the length. The independent middle needs a specified count of probability \(O(l^{-1/2})\) by Stirling. Undo the tilt at \(s=\beta l+O(1)\). Bounded support gaps give this same order for the tail beyond \(k\). For fixed \(r\ge0\) the class mass at \(q>r\) is \(p_r+O(q^{-3/2}2^{-q(1-H_2(\beta))})\), taking \(p_0=0\).

**[C]** Intervals in units of \(10^{-12}\), from residue zero. The first line bounds the tail in units \(10^{-16}\). Direct parity enumeration checks the recurrence through 16 (independently re-checked through 18 at Stage 2, together with the support criterion for \(2\le k\le768\)).

```text
K = 768    ceil(10^16 tail) = 14
2 [382931983794,382931983795] [617068016205,617068016206]
3 [28171520192,28171520193] [620430918057,620430918058] [351397561749,351397561750]
4 [112994774065,112994774066] [579885711271,579885711272] [269937209729,269937209730] [37182304934,37182304935]
5 [85010350517,85010350518] [515005318551,515005318552] [286053572896,286053572897] [45066840963,45066840964] [68863917071,68863917072]
6 [15279084704,15279084705] [536419677437,536419677438] [283641658469,283641658470] [12892435487,12892435488] [84011240620,84011240621] [67755903280,67755903281]
nonzero through 30 [(1, 1), (2, 1), (4, 1), (5, 2), (7, 3), (8, 7), (10, 12), (12, 30), (13, 85), (15, 173), (16, 476), (18, 961), (20, 2652), (21, 8045), (23, 17637), (24, 51033), (26, 108950), (27, 312455), (29, 663535)]
```

## 2. What doubling does and what it misses

**[P]** Fix a positive odd target \(r\) and the odd rule \((3x+d)/2\), \(d\in\{-1,1,5\}\). Allow changes at \(O(\log(2X))\) odd sources through \(X\), mapping to positive integers, with halving unchanged. On finite first hits of \(r\) write \((T_*,O)\) for shortcut steps and odd sources before arrival. For \(r=d=1\) these give \(\tau,\tau_{\rm odd}\), and \(\tau_C=T_*+O\) because every odd standard step has an even result. Write \(B\) for the finite-hit set. A miss contributes zero to all counting measures. All counts use starts \(1\le n\le X\).

**[P]** The clocks at \(2n\) equal those at \(n\) plus \((1,0)\), preserving misses. Thus for shortcut residues \(D_j(X)=D_j^{\rm odd}(X)+D_{j-1}(X/2)\). In the unedited positive unit case, for odd \(n>1\) the clocks at \(4n+1\) equal those at \(n\) plus \((2,0)\). Both branches use one odd input to reach their common image at dates 3 and 1. At \(n=1\) the proposed universal identity fails, since 5 takes 4 shortcuts and one odd step: its clocks are \((4,1)\), not \((2,0)\). Doubling alone allows an arbitrary assignment on odd inputs. Assigning zero there gives the nonuniform mod-\(q\) geometric law \(2^{-j-1}/(1-2^{-q})\).

**[P, R] Theorem 109.1.** Write \(p_X=|B\cap[1,X]|/X\).

- **(a) [P, R: Tao]** For \(d\in\{-1,1,5\}\) with the logarithmic edit budget, a limit \(p=\lim p_X\) exists, and each pair of clock residues modulo fixed \(q\ge2\) has mass \(p/q^2+o(1)\) after division by \(X\). This is proved by the renewal argument of §4.1 and does not use (PT).
- **(b) [P, R: PT]** For either unit sign, even with density-zero odd edits, each pair of clock residues modulo fixed \(q\ge2\) has mass \(p_X/q^2+o(1)\). This holds within any fixed progression, with the same normalization relative to its size.

For \(+5\) only (a) is asserted. The merger criterion then needs shifts divisible by 5, so the short proof below does not apply, and progressions modulo 5 can reveal phases.

**[R]** The short proof for unit signs uses [Petojević and Tamura, Corollary 13.41, p. 105](https://arxiv.org/pdf/2611.39424#page=105). The checked phrase is “merge with equal multiplication counts”. Their criterion is \(|d|/3^{v_3(d)}\mid c\) for translating binary Haar inputs by \(c\). Use \(d=\pm1,c=1\). This is a preprint input. The renewal proof of §4.1 gives the whole-interval result (a) independently of it, under the logarithmic edit budget only. Density-zero edits and all progression statements (b) rely on (PT).

**[P]** For \(q\)-th roots \(z,w\) set \(f(n)=1_B(n)z^{T_*(n)}w^{O(n)}\), interpreted as zero off \(B\). Balanced merger through each fixed date can be tested by residues since equal counts make endpoint differences independent of the common lift. Premature visits to the target or edits have density zero at fixed depth by finitely many unedited affine branches. Taking depth to infinity after the density limit gives \(f(n+1)\sim f(n)\), where \(\sim\) means Cesàro mean absolute difference tending to zero. We have
\[
 f(2n)=z f(n),\qquad f(3n)\sim f(3n+(3+d)/2)\sim(zw)^{-1}f(2n+1)\sim w^{-1} f(n).
\]
Fixed shifts and restrictions to fixed progressions preserve these errors. For \(A(X)=X^{-1}\sum_{n\le X}f(n)\), grouping consecutive blocks yields \(A(2X)=zA(X)+o(1)\), \(A(3X)=w^{-1}A(X)+o(1)\). Thus \(A(2^i3^jX)=z^i w^{-j}A(X)+o(1)\) for fixed integer exponents. Each pair of residues of \(i,j\) mod \(q\) gives a dense set of these dilations by irrationality of \(\lambda\) (pigeonhole arbitrarily small positive log increments). For a nontrivial character choose residues with multiplier different from 1 and take dilations close to 1. Since \(|A(cX)-A(X)|\le2|c-1|/\min(c,1)+o(1)\), we get \(A(X)\to0\). Finite Fourier inversion proves the assertion, including progressions by shifts. With a density limit, partial summation gives the same logarithmic densities. On unedited \(3x+5\) with target 1, \(2^{T_*}\equiv3^O n\bmod5\), so \(T_*+O\equiv\log_2 n\bmod4\) on units (discrete logarithm). This explains the progression caveat.

## 3. Marked scalar renewal

**[P, R] Theorem 109.2.** Let \(U(h)\) be the vector of counts indexed by \((T_*,O)\) on \(n\le2^h\), divided by \(2^h\). Put \(\delta=2-\lambda>0\). Write \(\mathcal S_{s,k}\) for translation of the index by \((s,k)\), extending arrays by zero. Define
\[
 (KU)(h)=\sum_{g\ge1}2^{-g}\mathcal S_{g,1}U(h+\lambda-g),\qquad R=U-KU.
\]
Then \(R(h)=0\) for \(h<1-\lambda\) and for every \(A>0\)
\[
                  \|R(h)\|_1\ll_A(1+h)^{-A}\qquad(h\ge0).                 \tag{1}
\]
The estimate allows arbitrary terminal behavior. In particular no bound on the largest finite hitting time is needed.

### 3.1. Removal of a digit with the elapsed time retained

**[R]** The external mixing estimate in (1) is [Tao, §7.1, Lemma 7.2 and Proposition 7.3, (7.7)–(7.10)](https://arxiv.org/pdf/1909.03562#page=35), “Renewal process encounters many white points”. We specialize it as in [Dossier #7](haar-table-natural-density-mazur.md), §2 (Marked Fourier Lemma). In independent gaps \(\Pr(g_i=l)=2^{-l}\), put \(S_j=\sum_{i\le j}g_i\) and \(B_j=d\sum_{i\le j}3^{i-1}2^{-S_i}\). For primitive characters modulo \(3^n\),
\[
 \left|\mathbb E[H(S_n)e^{2\pi i \xi B_n/3^n}]\right|\ll_A n^{-A},
 \quad |H|\le1,\quad 3\nmid\xi.                                      \tag{2}
\]
In characters, dyadic fractions use modular inverses. Condition on all successive pair sums and any final singleton, so the mark is fixed. For a sum 3 the two possible orders have equal probability. The ratio phase in turns is \(\xi d\,3^{2j-2}2^{1-S_{2j}}/3^n\) up to sign. When its distance from zero exceeds \(\epsilon\), the factor is at most \(\exp(-\epsilon^3)\). Equation (7.10) bounds the expected product by the stated power savings since \(3\nmid d\).

**[P]** The law of \((S_n,B_n\bmod3^n)\) changes in \(\ell^1\) by \(O_A(n^{-A})\) when its top ternary digit is independently randomized. Stop the prefix at the first \(j\) with \(S_j\ge\lambda n-C\log_2 n\). Outside probability \(O_A(n^{-A-2})\), \(j\le0.85n\), overshoot is \(\le C_1\log_2 n\), and \(|B_j|\le n^{C_2}\) as a real. The first two follow from the geometric moment generating function \(e^t/(2-e^t)\) and a union bound. For the third use \(\mathbb E(3/2^g)^\gamma<1\) for sufficiently small \(\gamma>0\) by negative log drift, and sum fractional moments of the absolute series. Choose \(C>C_1+C_2+3\).

**[P]** Group retained prefixes by \(j,S_j=s\). Their integers \(2^s B_j\) have absolute value less than \(3^n/2\) and are distinct. Indeed for an odd endpoint in the prescribed residue modulo \(3^j\), reversing the gaps gives the same odd start if the rationals agree. The forward valuations uniquely recover the gaps, also for signed integer starts. Each residue therefore carries prefix mass \(\le2^{-s}\le n^C3^{-n}\). In each group at fixed remaining sum \(s'\le4n\), convolve with the independent suffix scaled by \(3^j2^{-s}\). Its primitive Fourier coefficients are bounded by (2) at depth \(n-j\) with mark \(1_{S_{n-j}=s'}\). Randomizing the top digit deletes exactly these frequencies. Parseval and Cauchy–Schwarz bound the \(\ell^1\) error by \(O_D(n^{-D})(3^n\sum_x\pi(x)^2)^{1/2}\le O_D(n^{C/2-D})\) for prefix mass \(\pi\). Sum the polynomially many groups, taking \(D\) large. The omitted suffix sums have exponentially small probability.

### 3.2. Peeling the first gap

**[P]** First restrict \(U\) to odd starts, keeping the denominator \(2^h\), to get \(V\). Run \(b=\lfloor h/20\rfloor\) odd returns of the unedited map. Discard words of total gap \(s>3b\). The cost is exponentially small in \(h\), since the first \(3b\) binary tests after the prescribed initial odd bit see whole periods up to \(O(2^{3b-h})\), and the independent gap sum has an exponential tail. Before that horizon all unedited states are \(O(2^h 2^{3b})\). A premature target or edit costs \(O((1+h)^2 2^{3b-h})\) by counting at most two preimages per shortcut and using the first exceptional encounter. This explains why edits after this prefix can be entirely arbitrary.

**[P]** Let \(v(y)\) be the vector of a single odd start in the actual system (zero at misses). For a reversed word the endpoint satisfies \(y=3^b2^{-s}x+B_b\). Odd \(y\equiv B_b\bmod3^b\) gives integral odd inverse steps all the way back, by successive division by 3. The interval for \(y\) can be replaced by \((0,Y_s]\), \(Y_s=2^{h+\lambda b-s}\). Both endpoints move by \(O_d(1+(3/2)^b)\) since the additive terms form a geometric sum. Thus the error per word is \(O_d(1)\) lattice points of stride \(2\cdot3^b\). There are at most \(2^{3b}\) words. In \(\ell^1\), up to exponentially small error,
\[
 V(h)=\sum_{s\le3b}\sum_{u\bmod3^b}
 \Pr(S_b=s,B_b\equiv u)\,\mathcal S_{s,b}
 \frac{3^b}{Y_s}\!\!\sum_{\substack{y\le Y_s\ {\rm odd}\\y\equiv u\bmod3^b}} v(y).
\]
Each normalized vector is bounded by 2 since \(Y_s/3^b=2^{h-s}\).

**[P]** Randomize the top ternary digit jointly with the sum as above. The remaining residue is \(B_{b-1}\bmod3^{b-1}\), independent before truncation of the last reversed gap \(g_b\). Averaging over the three lifts changes \(3^b\) in the normalization to \(3^{b-1}\). This is exactly the same expansion for \(KV\), peeling off the **first forward gap**, with \(s=g_b+S_{b-1}\), the same \(Y_s\) and the same total cutoff. For clarity, in \(KV\) discard \(g_b>b/2\) at exponential cost. For smaller \(g_b\), the remaining cutoff is at least \(5b/2\), so the same tail, period, exceptional-source and rounding estimates apply at \(h+\lambda-g_b\), uniformly. The omitted randomized terms with large \(g_b\) also cost exponentially little. This proves (1) for \(V\). Since \(U(h)=\sum_{i\ge0}2^{-i}\mathcal S_{i,0}V(h-i)\) and this operation commutes with \(K\), splitting at \(h/2\) proves (1). A one-step claim of independence between the target and a residue would not justify this argument.

## 4. Solving the renewal equation

**[P]** Let \(b_k(s)=\binom{s-1}{k-1}2^{-s}\) for \(s\ge k\ge1\), zero otherwise, and \(b_0(0)=1\) with other entries zero. Then
\[
 U(h)=\sum_{k,s\ge0} b_k(s)\mathcal S_{s,k}R(h+\lambda k-s).              \tag{3}
\]
Indeed iterate the recurrence. The remainder has norm at most \(\Pr(S_k-\lambda k\le h)\to0\). For use below, Stirling gives for \(k\ge1\)
\[
 b_k(s)\le C k^{-1/2}\exp[-c\min((s-2k)^2/k,|s-2k|)],\qquad
 b_k(s)=\frac{e^{-(s-2k)^2/(4k)}+o(1)}{2\sqrt{\pi k}}
\]
in the second formula uniformly on bounded standardized ranges. To check, write \(b_k=(k/s)\binom{s}{k}2^{-s}\). On \(3k/2\le s\le3k\) the entropy deficit is quadratic about \(k/s=1/2\), with leading term \(2(k/s-1/2)^2\) in natural logs. Outside, the deficit is bounded below and absorbs polynomial factors. Consequently the renewal weights with \(s-\lambda k\) in any unit interval have bounded sum. For positive left endpoint \(u\gg1\), sum the Gaussian bound for \(k\in[u/(2\delta),2u/\delta]\) about \(u/\delta\), and exponential tails elsewhere. For \(u\le1\) large \(k\) is exponentially suppressed. This proves absolute convergence in (3).

### 4.1. Mass, joint residues and weak limits

**[P]** In (3) first restrict \(y=h+\lambda k-s\) to a compact interval with arbitrarily small uniform error by (1) and the unit-interval bound. On a compact interval \(R\) is a finite array of piecewise continuous functions (only finitely many \(g\) contribute), so its index \((i,j)\) is bounded. Restrict also to \(|k-h/\delta|\le A\sqrt h\) with error tending to zero as \(A\to\infty\). There the weights are uniformly
\[
 \frac1{\sqrt h}G((k-h/\delta)/\sqrt h)+o(1/\sqrt h),\qquad
 G(u)=\frac{\sqrt\delta}{2\sqrt\pi}\exp(-\delta^3u^2/4).
\]
For fixed residues of \(s,k\bmod q\), the \(k\)'s have spacing \(q\), and \(h+\lambda k\) is equidistributed mod \(q\) along them, uniformly in the initial phase. For each nonzero harmonic the normalized geometric sum is \(O_{q,l}(1/\text{length})\). Continuous periodic functions follow by trigonometric approximation, interval indicators by continuous bracketing. Approximating the slowly varying weight on fixed subintervals of standardized \(k\) gives the weighted assertion. Hence the sum over \(s\) in the specified class averages a compact test of \(y\) to its integral divided by \(q\). The array translation adds bounded shifts \((i,j)\), permuting the classes. This proves Theorem 109.1 for all the unrestricted logarithmic-budget cases.

**[P, R]** Write
\[
 p=\delta^{-1}\int_{\mathbb R}\sum_{i,j}R_{i,j}(y)\,dy .
\]
Since \(\int G=1/\delta\), this is the natural density of \(B\). For \(p>0\), conditional on a hit,
\[
 \frac{(T_*,O)-(2,1)h/\delta}{\sqrt h}
       \ \Longrightarrow\ (\lambda,1)Z,\qquad Z\sim N(0,2/\delta^3),
                                                                    \tag{4}
\]
independently of the limiting pair of residues. Indeed \(s=h+\lambda k-y\), and inserting a bounded continuous test gives (4). In particular \(p>0\) for unedited \(d=\pm1,5\) and odd \(3\)-unit targets by [R] [Dossier #7](haar-table-natural-density-mazur.md), Theorem B (input (D7)). The criterion asks for “a positive odd ancestor” of valuation \(v_3(r_*)\), here zero since the reset offset is \(d\). The target itself suffices, and these constant rules are Haar tables since multiplication by 3 permutes odd slots after halving. That positivity input is separate from (1)–(4). If \(p=0\), then \(P\equiv0\) and every conclusion below about nonconstancy or strict positivity is vacuous. The shortcut center is \(2\log X/\log(4/3)\). The weak limit alone would give no sharp local upper bound.

### 4.2. The local formula

**[P, R] Theorem 109.3.** Project onto a clock \(J\) according to the following table. In this section \(t\) indexes this clock, \(U_t,R_t\) denote projected arrays, and \(\xi\) is read modulo \(c\).

| \(J\) | \(m\) | \(c\) | \(\xi(h,t)\) | \(\eta(v)\) |
|---|---:|---:|---|---|
| \(T_*\) | 2 | \(\lambda\) | \(h-t\) | \(v\) |
| \(O\) | 1 | 1 | \(h+\lambda t\) | \(-\lambda v\) |
| \(T_*+O\) | 3 | \(1+\lambda\) | \(h-t\) | \(v\) |

**[P]** The following \(L^1\) periodization has a continuous representative \(P\), used throughout:
\[
 P(x)=\sum_{v\ge0}\sum_{l\in\mathbb Z}R_v(x+\eta(v)+cl),\qquad
 \int_0^c P(x)\,dx=p\delta.
\]
Uniformly over all integers \(t\),
\[
 \boxed{\sqrt h\,U_t(h)=G\left(\frac{t-mh/\delta}{c\sqrt h}\right)
                 P(\xi(h,t))+o(1).}                                     \tag{5}
\]
The error before multiplication by \(\sqrt h\) also tends to zero in \(\ell^1_t\).

**[P] Smoothed proof.** First convolve in \(h\) with any smooth compactly supported probability kernel. For the resulting residual,
\[
 \sum_v\sup_{j\le y\le j+1}|R_v^{\rm sm}(y)|\ll_A(1+|j|)^{-A}.
\]
Indeed each supremum is bounded by the kernel maximum times the integral of the absolute component over the enlarged interval. For fixed \(v,t\) the constraint in (3) gives precisely one lattice of \(y\)'s. For \(T_*+bO\), \(s=t-v-bk\) and \(y=h-t+v+(\lambda+b)k\). For \(O\), \(k=t-v\) and \(y=h+\lambda(t-v)-s\). Impose the index conditions of (3). Each unit interval has boundedly many possibilities. For \(y<h/2\) the associated \(b_k(s)\ll h^{-1/2}\), since either \(k\gg h\) or \(s-2k=h-y-\delta k\gg h\) at small \(k\). For \(y\ge h/2\) use 1 and the rapid tail. Thus after normalization by \(\sqrt h\) one can truncate \(y\), then \(v\), uniformly in \(t\). On this compact set \(k-h/\delta=(t-mh/\delta)/c+O(1)\). For bounded standardized deviations every lattice point is admissible for large \(h\), and Stirling proves (5) with \(P\) convolved by the same kernel. Outside growing standardized windows the Gaussian bound is uniform. Periodization without smoothing converges absolutely in \(L^1\) by (1).

### 4.3. Why the sharp cutoff has a continuous profile

**[P]** Write \(\xi(h,t)=h+\omega t\). On the circle of length \(c\), form the finite positive measure
\[
 \nu_h=2^{-h}\sum_{n\in B,\ n\le 2^h}\delta_{\log_2 n+\omega J(n)}.
\]
For a smooth periodic function \(f\) let \(A_f(h)=\sum_t U_t(h)f(h+\omega t)\). By the same compact truncation as in §4.1, in (3) the test becomes \(f(y-\eta(v))\) exactly, since \(y=\xi(h,t)+\eta(v)\bmod c\). Thus
\[
 A_f(h)\to\delta^{-1}\int_0^c P f,\quad
 \nu_h(f)=A_f(h)-\int_0^\infty 2^{-u} A_{f'}(h-u)\,du
 \to\delta^{-1}\int_0^c P(f-f'/\log2).                                 \tag{6}
\]
The identity is partial summation over the jumps at \(\log_2 n\). The same computation holds for continuous tests in the first limit, so \(P\ge0\) almost everywhere. Since the masses are bounded, (6) gives weak convergence to a measure \(\nu\) and the distributional equation
\[
                       dP=(\log2)(\delta\,d\nu-P\,dx).
\]
It remains to exclude atoms. This step is essential when replacing a smoothed histogram by a sharp one.

**[P]** If \(\Delta J(g)\) is the clock cost of \((g,1)\), then \(\omega\Delta J(g)\equiv\lambda-g\bmod c\) in all three rows. Consequently \(A_f(h)-\sum_g2^{-g}A_f(h+\lambda-g)=\sum_t R_t(h)f(h+\omega t)\). Partial summation as in (6) gives
\[
 |\nu_h(f)-\sum_g2^{-g}\nu_{h+\lambda-g}(f)|
       \ll_A(\|f\|_\infty+\|f'\|_\infty)(1+h)^{-A}\quad (h\ge0).           \tag{7}
\]
For \(h>H\gg1\) iterate to the first random height \(Y=h+\lambda k-S_k\le H\). This time is almost surely finite by the positive drift of \(S_k-\lambda k\). The unit-interval bound in §4 gives total error \(O_A(\|f\|_{C^1}H^{1-A})\), even counting all visits above \(H\). Boundedness justifies stopping by truncation. The geometric overshoot gives \(\Pr(Y<H/2)\ll2^{-H/2}\), by conditioning at each possible last step on crossing.

**[P]** For a proposed atom choose \(0\le f\le1\) equal to 1 there and supported within \(H^{-3}\), with derivative \(O(H^3)\). Uniformly for \(H/2\le Y\le H\), the starts with \(J>C H\) have mass \(o(1)\) by (4) for fixed sufficiently large \(C\), or by vanishing total mass if \(p=0\). For each remaining \(t\) the angular window cuts out \(O(H+1)\) intervals in \([1,2^Y]\) of total length \(O_c(2^Y H^{-3})\), summing geometric lengths. Their normalized count summed over \(t\) is \(O_c(H^{-2}+H^2 2^{-H/2})\). First let \(h\to\infty\) at fixed \(H\), then \(H\to\infty\) in (7). This proves \(\nu\) has no atoms. Integrating its distributional equation gives a continuous representative for \(P\), since the cumulative function of an atomless finite measure is continuous. If \(p>0\) the integrating factor \(2^x\) shows \(P>0\) everywhere by monotonicity of \(2^x P(x)\) and periodicity.

**[P]** Finally \(2^h U_t(h)\) is nondecreasing for fixed \(t\). Smooth over \([h-\epsilon,h]\) for a lower bound up to \(2^{-\epsilon}\), and over \([h,h+\epsilon]\) for an upper bound up to \(2^\epsilon\). Apply the smoothed result and uniform continuity, then let \(\epsilon\downarrow0\). This proves (5). The central window contains \(O_A(\sqrt h)\) bins. Outside it (4) and the integrable Gaussian envelope give arbitrarily small total mass as \(A\to\infty\), proving the \(\ell^1\) claim.

### 4.4. Exact extremal and energy consequences

**[P]** Write \(\langle f\rangle=c^{-1}\int_0^c f\). For any of the three clocks with \(p>0\), counting **ordered** collisions including the diagonal,
\[
 \mathcal M(X)\sim\frac{X}{\sqrt h}\,\frac{\sqrt\delta}{2\sqrt\pi}\max P,\qquad
 E_2(X)\sim\frac{X^2}{\sqrt h}\,
            \frac{c\langle P^2\rangle}{2\sqrt{2\pi\delta}}.              \tag{8}
\]
The maximum follows from (5) by taking a growing \(o(\sqrt h)\) window around the center. Irrational rotation by \(\omega/c\) samples every open arc uniformly in the initial phase. For the second use (5) in both norms, the weighted equidistribution argument and \(\int G^2=1/(2\sqrt{2\pi\delta})\). In particular \(E_2/X^2\) counts equal **finite** times. Including a common infinity adds \((1-p_X)^2\). Both equivalents hold with little-oh and zero leading constant when \(p=0\).

**[P, C, R: D7]** The certificate in §5 confines \(\log_2 n+\omega J(n)\) modulo \(c\) to \([-16/(25\log2),0]\) for the unedited positive unit map, a proper closed arc for every clock. Thus \(\nu\) vanishes on an open interval. Since \(p>0\) by (D7), a constant \(P\) in (6) would give a uniform positive measure, which is impossible. On that gap \(P(x)=C2^{-x}\) locally with \(C>0\). Both constants in (8) strictly exceed flat-profile predictions at the same basin mass by strict inequalities for the maximum and second moment. Also
\[
 \lim_{h\to\infty}\sum_t |U_{t+1}(h)-U_t(h)|
       =(c/\delta)\langle |P(\cdot+\omega)-P|\rangle>0
\]
by (5), slow variation of \(G\) and irrational rotation. Averaging over any growing number of consecutive bins \(o(\sqrt h)\) replaces \(P\) uniformly by its mean in (5). Thus macroscopic bimodality disappears on the weak Gaussian scale, while individual bins retain oscillations.

**[P, C]** For genuine positive hits, any one clock and \(n\) recover the other two:
\[
 T_*=\lceil\log_2(n3^O)\rceil,\qquad
 O=\lfloor\log_3(2^{T_*}/n)\rfloor
  =\lfloor\log_6(2^{T_*+O}/n)\rfloor .
\]
These follow from the correction belonging to \([0,\log 2)\), including equality at zero.

### 4.5. Which real frequencies can oscillate?

**[P, R]** Put \(e(x)=\exp(2\pi i x)\). For arbitrary **fixed real** \(\theta,\phi\) the normalized finite-hit sum of \(e(\theta T_*+\phi O)\) tends to zero unless
\[
                 (\theta,\phi)\equiv (a,-a\lambda)\pmod{\mathbb Z^2}
\]
for some real \(a\), necessarily unique. In that case the sum is
\[
 e(ah)\big(C(a)+o(1)\big),\qquad
 C(a)=\frac1\delta\int_{\mathbb R}\sum_{i,j}R_{i,j}(y)e(a(i-\lambda j-y))\,dy .
\]
Here \(C\) is continuous with \(C(0)=p\), so for positive mass genuine nonvanishing oscillations occur at small nonzero \(a\). The resonance line has no nontrivial rational pair.

**[P] Proof.** Truncate (3) as in §4.1. On resonance, \(s-\lambda k=h-y\) gives the formula immediately by the same averaging argument. Otherwise remove the factor \(e(\theta h)\). For each fixed residual index the remaining sum over \(s\), apart from the Gaussian weight and a constant phase, is \(e((\theta\lambda+\phi)k)\) times a period-one function of \(h+\lambda k\), obtained by periodizing \(R_{i,j}(y)e(-\theta y)\) on the truncated interval. A Fourier mode \(m\) then has frequency \((\theta+m)\lambda+\phi\notin\mathbb Z\), so gives a vanishing mean by geometric summation. The finitely many jumps cause no difficulty by covering them with intervals of arbitrarily small total length and using ordinary uniform rotation there. Truncate first, then remove the truncations using (1). Dominated convergence gives continuity. This argument separates the real oscillations from every fixed modular test.


## 5. Exact correction certificate and census

### A uniform defect bound and holes in the clock spectrum

**[P][C] Theorem (terminal correction).** For **every** positive start reaching \(1\) under \(3n+1\), let \(t\) count shortcut steps and \(o\) count odd sources before first arrival. Then
\[
 0\le D(n):=t\log 2-o\log 3-\log n < 16/25 < \log 2.
\]
Here and below \(\log\) is natural. No unverified convergence floor enters. The proof adapts a cycle-counting recurrence to a path with a free endpoint, adding a loss for the final steps. A finite descent certificate controls the intermediate range. The bounds on that range concern the first **halving of the starting size**, which need not coincide with the first drop.

**[P] Reduction.** Put \(x_i=T^i(n)\), \(F=10^7\), \(H=2^{36}\). Multiplying the one-step identities gives
\[
 D(n)=\sum_{i<t,\ x_i\ {\rm odd}}\log(1+1/(3x_i))
 \le\frac13\sum_{i<t,\ x_i\ {\rm odd}}1/x_i .
\]
Consider first the prefix before the first visit to \([1,H]\), of length \(l\). Its states are pairwise distinct by first arrival at \(1\). The even and odd reciprocal sums \(E,O\) over this prefix satisfy
\[
 0\le 1/x_l-1/x_0=E-\sum_{i<l,\ x_i\ {\rm odd}}
 \left(1/x_i-2/(3x_i+1)\right)\le E-O/3 .
\]
Thus its contribution to \(D\) is at most \((E+O)/4\). The multiples of \(3\) in this prefix form an initial segment of successive halvings up to and including a possible first odd source, since both the odd output and any subsequent state are then nonmultiples. Their reciprocal sum is at most \(2/H\).

**[P] Shell certificate.** Write \(A(X)\) for the number of nonmultiples in that prefix at most \(X\). For a length \(k\ge1\), a parity word determines a unique residue modulo \(2^k\). Indeed the even and odd first bits give bijections \(m\mapsto m,\ m\mapsto 3m+2\) modulo \(2^{k-1}\) for \(2m,2m+1\), followed by induction. A word with \(j\) odd bits has
\[
 T^k(x)\le 3^j(3X+2^k)/(3\cdot2^k)
 \quad(x\le X),
\]
because the sum added to \(x\) inside the factor \(3^j/2^k\) is at most \(\sum_{i<k}2^i/3\). For an integer \(0\le r\le k\) put
\[
 Y=\left\lfloor 3^r(3X+2^k)/(3\cdot2^k)\right\rfloor,\quad
 u=\left\lceil (X-H)/2^k\right\rceil,\quad v=\lceil 2u/3\rceil .
\]
For \(X\ge H\) and any \(Z\ge\max(H,Y)\),
\[
 A(X)\le A(Z)+k+v\sum_{j>r}\binom{k}{j}. \tag{D1}
\]
Discard at most the last \(k\) sources. Remaining sources with \(j\le r\) inject into the counted states at \(Z\) by index shift. Each other parity word has at most \(u\) representatives in \((H,X]\), at most \(v\) of them nonmultiples, by cycling modulo \(3\).

**[P][C] Finite part.** Take the increasing grid \(X_0=H\), then \(H+j2^b\) for \(0\le b<300\), \(8\le j\le15\) in lexicographic order of \((b,j)\), then \(H+8\cdot2^{300}\). Put \(a_0=0\). At each \(i>0\), initialize \(a_i=a_{i-1}+X_i-X_{i-1}\). Minimize it with all right sides of (D1), using the preceding upper bounds \(a_s\) at the first grid point \(X_s\ge Y\) if \(s<i\). Use \(L=\lfloor\log_2(X_i-H)\rfloor+1\), \(\max(1,L-8)\le k\le L\), \(0\le r\le k\), \(5r\ge 3k-15\), \(3r\le 2k\). Induction gives \(A(X_i)\le a_i\). Summation by parts with decreasing weights \(1/X_{i-1}\) bounds the reciprocal sum through the final point by
\[
 \sum_{i>0}\frac{a_i-a_{i-1}}{X_{i-1}}
 \ \le\ 454215277559868/2^{48}.
\]
The numerator is the sum of the individual ceilings after scaling, evaluated by the integer recurrence in the replay.

**[P] Infinite tail.** For \(k\ge302\) use \(X=H+4\cdot2^k,\ Z=H+2\cdot2^k\). Now \(H\le2^k\), so \(3^j\le 2^k/3\) implies \(T^k(x)\le (16/9)2^k\le Z\). There are at most three nonmultiples per residue. The remaining word count is at most \(\sqrt3((1+\sqrt3)/\sqrt2)^k\), by summing \(\sqrt{3^{j+1}/2^k}\binom{k}{j}\). Accordingly \(A(X)-A(Z)\le k+6(194/100)^k\), since \(\sqrt3<1733/1000\). The adjacent intervals start immediately beyond the grid. Dividing by \(2^{k+1}\) and summing gives the tail bound
\[
 303/2^{302}+100(97/100)^{302}<10120/10^6.
\]
Together these give \(E+O<163/100+2/H\).

**[C] Middle and lower certificates.** Every \(F<n\le H\) has some \(1\le j\le569\) with \(T^j(n)\le n/2\). The exact sieve partitions by \(n=2^d m+a\) with \(0\le a<2^d\), maintaining \(T^d(n)=pm+q\). At the root \((p,q)=(1,0)\). Splitting \(m=2m'+b\) gives the new pair \((p,z/2)\) for even \(z=q+pb\), \((3p,(3z+1)/2)\) otherwise. If \(2p\le2^d\) and the halving test holds at the least permitted \(m\), it holds on that class. This prunes 65,132,518,146 starts by depth 23. The remaining 436,704 classes, containing 3,576,958,590 starts, are assigned by traversal index modulo 32. On each start the program iterates exact 14-step jumps from step 23 until testing below or at half, with maximum sampled success step 569. The jump for \(x=2^{14}m+a\) is \(3^{j(a)}m+T^{14}(a)\), where \(j(a)\) counts odd bits along the 14-step orbit of \(a\), allowing \(T(0)=0\). All trie values fit unsigned 64 bits since \(p\le3^{23}\), \(q<2\cdot3^{23}\), \(pm\le 2^{36}(3/2)^{23}\). The jump table fits 32 bits by the same estimate at depth 14. Each jump input is checked below \(2^{84}\), so 128-bit output arithmetic is safe.

**[C]** For \(1\le n\le F\), start the table at zero for \(1\). Iterate each successive start to the first smaller integer, add its stored bound to \(\sum\lceil2^{40}/(3x_i)\rceil\) over odd sources before that drop, and store the result. All iterations finish, with checked arithmetic. The largest entry, first attained at \(993\), is \(252837631370 < (23/100)2^{40}\).

**[P][C] Conclusion.** At most 13 successive size halvings suffice after entering \([1,H]\), since \(H<2^{13}F\). Truncate at first entry to \([1,F]\), so every odd contribution before that entry in the middle range is at most \(1/(3F)\). Thus
\[
 D(n)<\frac{163/100+2/H}{4}+\frac{13\cdot1000}{3F}+\frac{23}{100}<16/25 .
\]
Finally \(\log 2>2/3\) by integrating the strict convexity tangent to \(1/x\) at \(3/2\) on \([1,2]\). This completes the proof.

**[P] Corollary (holes).** For a clock \(a=t,o,t+o\), respectively take \((\beta,L)=(\log2,\log3),(-\log3,\log2),(\log2,\log6)\). Then
\[
 \beta a\equiv\log n+D(n)\pmod L .
\]
On \(63X/64<n\le X\) all finite arrivals lie in an arc of length at most \(16/25+1/63<2/3<L\), starting at \(\log(63X/64)\). Thus each of the three clocks has forbidden integer bins on every such shell. Indeed \(\beta/L\) is irrational by unique factorization. The forbidden bins have uniformly bounded gaps, since finitely many forward rotations are already a net finer than the unused arc. To see this, pigeonhole two of the first sufficiently many rotations into a short subinterval. Their positive index difference rotates by a nonzero small signed distance, whose positive multiples give the required finite net.

**[P] Consequence for smooth local laws.** Let \(h_X(j)\) count the starts up to \(X\) with a given finite clock value \(j\), zero for \(j<0\). If the basin has positive upper natural density, then
\[
 \limsup_X X^{-1}\sum_j |h_X(j+1)-h_X(j)|>0 .
\]
Indeed let \(g=h_X-h_{63X/64}\). Every \(K\) consecutive bins include a zero of \(g\) for some fixed \(K\) by the net argument. Telescoping to the next zero gives \(\sum g\le K\sum_j|g(j+1)-g(j)|\). Vanishing variation for both prefix counts would force shell mass \(o(X)\). Summing over any fixed number of geometric shells and then letting their number grow gives basin size \(o(X)\), a contradiction. In particular an approximation in \(\ell^1\) to \(o(X)\) error by a unimodal histogram of height \(o(X)\) is impossible in that case. This does not exclude a weak Gaussian limit or cancellation at fixed rational frequencies.

### Exact census of total clocks

**[C] Scope and verification.** The plus sign uses the first hit of \(1\). For the minus sign we stop at the first hit of the indicated **representative** \(1,5,17\), including time zero. Earlier visits to other cycle vertices count toward the time. The shortcut cycles are \((1),(5,7,10),(17,25,37,55,82,41,61,91,136,68,34)\). The C traversal covers all starts in \([1,10^7]\) for each sign. Every start reaches one of the designated targets, with no timeout, censoring, or arithmetic overflow. The cache is seeded only at those targets. Each new start is followed to the cache and its clocks reconstructed in reverse. Integer guards check the \(3x\pm1\) operations and histogram indices. Direct uncached checks cover \(n\le65536\) and all multiples of \(997\). The emitted joint histograms at the two decimal cutoffs independently reproduce the marginal maxima, energies, and final residue counts.

**[C] Modes and collision energies.** The first column combines sign and target. Each triple gives the least maximizing time, its multiplicity, and the sum of squared fiber sizes. \(T,O,C\) denote shortcut time, odd count, and ordinary time \(T+O\). The mass column counts starts in the indicated basin.

~~~text
map        X     mass           T                        O                         C
 +1      256      256  11     13          1700   5     22          2960  21     10          1210
 +1     1024     1024  21     37         17584   7     56         29316  28     30         12692
 +1     4096     4096  31    109        221456  10    157        355888  43     87        156046
 +1    16384    16384  33    368       3044946  12    514       4773308  45    290       2131328
 +1    65536    65536  43   1262      44242572  17   1786      68545162  60    982      30798286
 +1   100000   100000  50   1853     100359464  21   2576     155058762  71   1467      69792492
 +1   262144   262144  56   4474     653507098  22   6253    1005701332  80   3599     453784356
 +1  1000000  1000000  66  15513    8932236576  29  21437   13691850690  95  12169    6196742514
 +1  1048576  1048576  58  16394    9795419726  24  22329   15017290488  82  12907    6792668966
 +1  4194304  4194304  76  60505  148346822324  34  83465  226899265302 110  47408  102805586392
 +1 10000000 10000000  82 138728  818062705930  37 190600 1249645466806 119 108812  566988922008
 -1  1000000   327679  61   8955    1446176229  26  12162    2224188671  87   7172    1010871157
 -1 10000000  3273791  77  75222  123081058229  34 101933  188284832683 111  60575   85956205415
 -5  1000000   323351  57   8640    1357308359  25  11903    2098824397  82   6934     945175811
 -5 10000000  3244985  73  72417  115414321449  33  98445  177314960301 106  58178   80226945005
-17  1000000   348970  49   7577    1358681074  21  10313    2077282198  70   5897     950066032
-17 10000000  3481224  65  67093  119841414440  29  91236  182384361458  94  52893   83753773482
~~~

**[C] Two branches and the fine peaks.** For \(T\ge10\), label the start by the vertex ten shortcut steps before \(1\). Two large classes pass through \(11\) or \(35\) there. The following quartiles are the least integer times reaching the specified cumulative proportions. The remainder includes the 32 starts of time below ten.

| \(X\) | Label | Mass | Lower quartile | Median | Upper quartile | Mode |
|---:|---|---:|---:|---:|---:|---:|
| 1000000 | 11 | 443738 | 56 | 71 | 91 | 66 |
| 1000000 | 35 | 450940 | 86 | 107 | 126 | 112 |
| 1000000 | rest | 105322 | 41 | 52 | 67 | 50 |
| 10000000 | 11 | 4448721 | 69 | 86 | 109 | 71 |
| 10000000 | 35 | 4503488 | 100 | 121 | 143 | 128 |
| 10000000 | rest | 1047791 | 53 | 67 | 85 | 66 |

**[C]** The rows below use the global mode and the modes within the two large classes, removing duplicate rows. Write \(H_t\) for the shortcut histogram. Split class \(35\) in three, into starts missing \(4616\), those visiting \(4616\) but missing \(31\), and those visiting \(31\). These are disjoint since \(31\) visits \(4616\), which visits \(35\), at remaining times \(67,25,10\). The last five columns sum to \(H_t\).

| \(X\) | \(t\) | \(H_{t-1}\) | \(H_t\) | \(H_{t+1}\) | \(11\) | \(35\) only | via \(4616\) only | via \(31\) | Rest |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1000000 | 66 | 8516 | 15513 | 11188 | 11054 | 1463 | 1842 | 0 | 1154 |
| 1000000 | 112 | 6540 | 13083 | 8561 | 2901 | 136 | 7049 | 2895 | 102 |
| 10000000 | 71 | 82821 | 117797 | 108796 | 97391 | 5257 | 5744 | 4 | 9401 |
| 10000000 | 82 | 75808 | 138728 | 99801 | 93490 | 12345 | 21587 | 93 | 11213 |
| 10000000 | 128 | 59737 | 120816 | 79113 | 32585 | 1797 | 60973 | 24336 | 1125 |

**[C]** The class medians differ by 36 and 35 steps at the two cutoffs. In each case \(11\) supplies more than two thirds of the highest bin, whereas \(35\) supplies more than two thirds of the bin at its own mode. These different conditional centers explain a broad shoulder at these scales. They do not imply that any particular smoothing will yield exactly two maxima.

**[P][C] A separate source of fine oscillation.** At \(8\cdot10^6<n\le10^7\) the small-end certificate gives
\[
 8\cdot10^6 < 2^T3^{-O}< (4/3)10^7,
\]
since \(\log(4/3)>1/4>23/100\). For each row below, write a clock \(a=qm+r,\ 0\le r<q\). The common quantity \(2^T3^{-O}\) equals \(z^r f^m b^k\) for some integer \(k\).

| Clock | \(q\) | \(m\) | \(z\) | \(f\) | \(b\) | Residues forced absent |
|---|---:|---|---|---|---:|---|
| T | 8 | 9–12 | 2 | 256/243 | 3 | 1, 3, 4, 6 |
| O | 12 | 2–4 | 1/3 | 524288/531441 | 2 | 2, 7 |
| C | 18 | 6–7 | 2 | 2048/2187 | 6 | 0, 2, 4, 5, 7, 9, 10, 12, 13, 14, 15, 17 |

**[P][C]** The three identities use \(k=5m-O,\ T-19m,\ 7m-O\), respectively. The last column excludes \(r\) if the interval between the two endpoint values of \(z^r f^m b^k\) misses the allowed open range for every \(k\). Testing \(-64\le k\le64\) suffices by monotonicity and checked endpoint bounds. The actual counts in residue order, restricted to the same clock windows, follow.

~~~text
T 28872 0 287248 0 0 247824 0 35002
O 12372 236741 0 142646 0 21936 210847 0 248695 0 54199 136754
C 0 0 0 37937 0 0 101416 0 3362 0 0 176035 0 0 0 0 61941 0
~~~

**[C] Complete modular census at \(X=10^7\).** Each row lists the map, clock, modulus, then counts from residue zero upward. The large difference between shortcut residues 0 and 4 modulo 8 on the plus map is 361244 at this cutoff. The restricted windows above show how near coincidences of powers can amplify finite discrepancies.

~~~text
+1 T  2 4988353 5011647
+1 T  3 3317061 3337502 3345437
+1 T  4 2463082 2504718 2525271 2506929
+1 T  5 1989600 2005917 1999555 2013264 1991664
+1 T  6 1650235 1670229 1670845 1666826 1667273 1674592
+1 T  8 1412163 1154420 1238698 1388304 1050919 1350298 1286573 1118625
+1 T  9 1107837 1159399 1177117 1160521 1127140 1083955 1048703 1050963 1084365
+1 T 12 804187 844302 846742 827225 834792 820815 846048 825927 824103 839601 832481 853777
+1 O  2 4966332 5033668
+1 O  3 3359237 3273047 3367716
+1 O  4 2405272 2485244 2561060 2548424
+1 O  5 1975965 2015670 2017938 1949833 2040594
+1 O  6 1767723 1734573 1660135 1591514 1538474 1707581
+1 O  8 1203822 1243891 1271456 1277039 1201450 1241353 1289604 1271385
+1 O  9 1124207 1092005 1134628 1128088 1082260 1113990 1106942 1098782 1119098
+1 O 12 784014 995854 699391 932088 660514 829964 983709 738719 960744 659426 877960 877617
+1 C  2 4993565 5006435
+1 C  3 3325705 3338680 3335615
+1 C  4 2489324 2510926 2504241 2495509
+1 C  5 2013580 1991789 1984967 2019053 1990611
+1 C  6 1662902 1668057 1660040 1662803 1670623 1675575
+1 C  8 1242372 1246800 1284339 1214755 1246952 1264126 1219902 1280754
+1 C  9 1048458 1129850 1185807 1120723 1041126 1079838 1156524 1167704 1069970
+1 C 12 825899 840243 827035 838248 830420 846128 837003 827814 833005 824555 840203 829447
-1 T  2 1637580 1636211
-1 T  3 1092479 1093552 1087760
-1 T  4 831707 840232 805873 795979
-1 T  5 658788 658103 650629 655182 651089
-1 T  6 553275 548854 539607 539204 544698 548153
-1 T  8 483160 396704 362270 479695 348547 443528 443603 316284
-1 T  9 353354 339145 330781 345760 373735 389976 393365 380672 367003
-1 T 12 280424 287311 256881 271764 268557 285481 272851 261543 282726 267440 276141 262672
-1 O  2 1623641 1650150
-1 O  3 1113899 1104274 1055618
-1 O  4 772279 804578 851362 845572
-1 O  5 611878 690514 629986 660624 680789
-1 O  6 534470 504716 489613 579429 599558 566005
-1 O  8 387788 401287 424709 423115 384491 403291 426653 422457
-1 O  9 372870 363901 355110 370752 373358 345979 370277 367015 354529
-1 O 12 313573 210185 279100 315904 248193 330868 220897 294531 210513 263525 351365 235137
-1 C  2 1637914 1635877
-1 C  3 1091904 1088826 1093061
-1 C  4 824021 812636 813893 823241
-1 C  5 671589 645341 652971 650801 653089
-1 C  6 521562 548356 575882 570342 540470 517179
-1 C  8 401176 397930 413582 397850 422845 414706 400311 425391
-1 C  9 367760 321719 328661 408960 399680 342381 315184 367427 422019
-1 C 12 255157 275273 284392 284259 277374 251280 266405 273083 291490 286083 263096 265899
-5 T  2 1619666 1625319
-5 T  3 1079742 1082121 1083122
-5 T  4 825047 833485 794619 791834
-5 T  5 644036 647489 654083 647995 651382
-5 T  6 539618 547208 545135 540124 534913 537987
-5 T  8 344672 443752 433419 322278 480375 389733 361200 469556
-5 T  9 372246 385996 382060 370542 357722 344398 336954 338403 356664
-5 T 12 271783 280130 268949 262717 277078 275948 267835 267078 276186 277407 257835 262039
-5 O  2 1621883 1623102
-5 O  3 1080092 1072274 1092619
-5 O  4 789397 824498 832486 798604
-5 O  5 685147 624252 649093 676711 609782
-5 O  6 499697 524959 574871 580395 547315 517748
-5 O  8 394140 411101 417579 401864 395257 413397 414907 396740
-5 O  9 353679 362939 358840 365378 350391 366728 361035 358944 367051
-5 O 12 214154 269470 319553 240006 319925 214639 285543 255489 255318 340389 227390 303109
-5 C  2 1625750 1619235
-5 C  3 1086032 1085314 1073639
-5 C  4 811721 807032 814029 812203
-5 C  5 664426 638486 655822 647432 638819
-5 C  6 520393 519656 539699 565639 565658 533940
-5 C  8 407327 398092 418236 397541 404394 408940 395793 414662
-5 C  9 332892 321396 365060 415072 354267 323026 338068 409651 385553
-5 C 12 260366 260882 270170 284689 281826 265200 260027 258774 269529 280950 283832 268740
-17 T  2 1734593 1746631
-17 T  3 1151982 1165530 1163712
-17 T  4 891064 880496 843529 866135
-17 T  5 695462 698906 703036 696901 686919
-17 T  6 573194 588865 584734 578788 576665 578978
-17 T  8 410975 421637 488922 362754 480089 458859 354607 503381
-17 T  9 352574 380450 404129 412857 414019 401707 386551 371061 357876
-17 T 12 299245 300600 275959 298248 283044 299356 273949 288265 308775 280540 293621 279622
-17 O  2 1760190 1721034
-17 O  3 1118298 1191457 1171469
-17 O  4 852327 902962 907863 818072
-17 O  5 678312 725006 660276 717880 699750
-17 O  6 600051 566602 535284 518247 624855 636185
-17 O  8 427860 450312 457055 406459 424467 452650 450808 411613
-17 O  9 370163 400408 392918 369230 393964 386372 378905 397085 392179
-17 O 12 351377 235342 313740 223171 279406 372544 248674 331260 221544 295076 345449 263641
-17 C  2 1739171 1742053
-17 C  3 1161495 1160749 1158980
-17 C  4 861609 868786 877562 873267
-17 C  5 693856 689723 685986 710086 701573
-17 C  6 572154 560573 566841 589341 600176 592139
-17 C  8 433904 438723 436018 452455 427705 430063 441544 420812
-17 C  9 429060 371690 343172 384980 432309 398286 347455 356750 417522
-17 C 12 276990 288810 278310 299483 296088 290118 295164 271763 288531 289858 304088 302021
~~~

**[P][C] Additive boundary in the minus control.** Basin membership is invariant across every transport edge, because \(5\) lies on a cycle. The edge boundary in the fusion graph therefore counts exactly the sign changes of the indicator between consecutive vertices. Here \(B\) denotes the number in the basin and \(b\) the boundary size. In particular the edge ratio at \(10^7\) is \(2356860/3244985\).

~~~text
       N        B        b
     256       77       94
    1024      319      294
    4096     1313     1060
   16384     5327     4440
   65536    21180    17300
  100000    32104    26054
  262144    84441    66316
 1000000   323351   245621
 1048576   339054   257228
 4194304  1359129  1001316
10000000  3244985  2356860
~~~

**[P, R]** The finite boundary data alone give no extrapolation. Section 6.3 supplies the asymptotic conclusion.

# Part II · Fusion graphs (Theorems 110.1–110.2)

## 6. Two-sided expansion, separator, width and gap estimates

**[P]** Write \(D_N^+\) for the path on \(1,\ldots,N\) with edges \(n,2n\) when available. Add in-range odd edges \(x,(ax+d(x))/2\) to obtain \(G_N^+\). Here \(a=3\) or \(5\), \(d(x)\) is odd, \(|d(x)|\le B\) fixed, and loops and duplicates are suppressed. Constants can depend on \(B\). Measure edge expansion by \(h_e=\min_{0<|S|\le N/2}|\partial_E S|/|S|\), separators by the least vertices whose removal leaves all components of size at most \(2N/3\), and gap by the first positive combinatorial Laplacian eigenvalue. Bounded degree (at most five for the constant rules) makes the normalized gap and conductance comparable by their variational definitions.

**[P] Theorem 110.1.** Put \(l=\log(2N)\). For the full graphs put \(\alpha=\log_2 a\) and
\[
 H_N=\min_{m\ge1}\{ml/N+\|m\alpha\|\},\qquad
 L_N=\min_{m\ge1}\{m/N+\|m\alpha\|^2\}.
\]
For \(D_N^+\) use the same expressions with zero rotation term. Then
\[
 h_e\asymp H_N,\qquad s\asymp {\rm tw}\asymp{\rm pw}\asymp NH_N,\qquad
 \lambda_1\asymp L_N.                                                 \tag{9}
\]
In particular for doubling these are respectively \(\log N/N,\log N,1/N\) in order of magnitude. In the full cases \(H_N\ll\sqrt{l/N}\), \(L_N\ll N^{-2/3}\) by taking pigeonhole approximations with denominators up to \(\sqrt{N/l}\) and \(N^{1/3}\), respectively. Both \(NH_N/l\) and \(NL_N\) diverge for the full cases since bounded \(m\) cannot have zero rotation error. Neither an assumption of bounded partial quotients nor a numerical power fit is used.

### 6.1. Comparison and upper bounds

**[P]** We may replace the odd edges by all in-range \(n,an\) for these estimates on energies. For \(p=1,2\) write \(E_p(f)=\sum_{\{x,y\}}|f(x)-f(y)|^p\). Each \(n,an\) is simulated by doubling, a unit move to \(2n+1\), its odd edge to within \(O_B(1)\) of \(an\), and additive moves. Near the ceiling first lower \(n\) by a fixed constant if needed, and use the path directly at bounded \(n\). Conversely move from \(2n+1\) to \(2n\), halve, multiply by \(a\), and correct by bounded additive moves, with the same end convention. Each intermediate position has one of finitely many forms \(bn+c\) with fixed positive slope and bounded offset, so lengths and edge congestion are bounded. The triangle and squared triangle inequalities prove uniform comparability.

**[P]** Order by \(\theta_n=\{m\log_2(n/N)\}\), breaking ties arbitrarily. On a shell \(Y/2<n\le Y\), an arc of length \(u\) contains at most \(C(Yu+m)\) points. The real preimage has \(O(m)\) intervals of total length \(O(Yu)\), by the bounded Jacobian after scaling. Every edge from this shell changes phase by at most \(\|m\alpha\|+O_B(m/Y)\) in circle distance (omit the rotation term for doubling alone). Thus a cut sees only edges near its threshold or the wrap at 0. Summation gives cutwidth \(O(N\|m\alpha\|+ml)\), including ties. The half cut bounds expansion. Bags of past endpoints still incident to the future, with the next vertex, give a path decomposition of width at most this cutwidth. Every tree decomposition gives a balanced separator of size at most width plus one by assigning each vertex to a containing bag and choosing a weighted centroid of the bag tree (walk toward any side over half until none remains). A component after removing that bag lies on a single side by connectedness of occurrences. Conversely a separator smaller than \(N/6\) leaves a union of components of size between \(N/6\) and \(N/2\). Take a suitable single component, the complement among survivors of one over half, or accumulate small ones. Its boundary is at most the maximum degree times the separator size. These observations transfer the lower expansion bound to all three size estimates.

**[P]** For the gap use \(e^{2\pi i\theta_n}\). Squared differences sum to \(O(N\|m\alpha\|^2+m)\) since \(\sum_{n\le N}\min(1,(m/n)^2)=O(m)\). For minimizing \(m=o(N)\), the variance sum is \(\gg N\). On the top shell two separated fixed arcs each have \(\gg N\) points by the Jacobian lower bound and \(O(m)\) rounding. Real and imaginary energies add.

### 6.2. A common scale estimate

**[P]** Work in the comparison graph. On \(\mathbb R/\mathbb Z\) with representative \(0\le t<1\), set
\[
 f_j(t)=f(\lceil N2^{t-1-j}\rceil),\quad w_j=N2^{-j},\quad j\ge0.
\]
Use the full circle, including the closing jump at the endpoints. For \(p=1,2\),
\[
 \sum_j w_j\|f_j-f_{j+1}\|_p^p+
 \sum_j\sum_{\text{jumps of } f_j}|\Delta f_j|^p\ll E_p(f).            \tag{10}
\]
Each interior jump is an additive edge. The wrap joins endpoints linked by doubling to within two additive steps, moving the lower endpoint first if necessary. For a vertical comparison write \(x=N2^{t-1-j}\). The samples \(\lceil x\rceil,\lceil x/2\rceil\) are linked by doubling to within one with the same endpoint convention. The measure \(w_j\,dt\) is comparable to \(dx\). These comparisons have bounded congestion since the shells are disjoint and once \(w_j\le1\) the remaining functions are constant. This proves (10).

**[P]** For a full graph we also have
\[
             N\|f_0(\cdot+\alpha)-f_0\|_p^p\ll E_p(f).                   \tag{11}
\]
Indeed write \(x=N2^{t-1}\) and \(b=\lfloor t+\alpha\rfloor\). The other argument is \(ax/2^b\). Halve \(b\) times and multiply by \(a\), rounding with additive moves. If the last rounded product would exceed \(N\), round the multiplicand down to \(\lfloor N/a\rfloor\). All adjustments are bounded, each path uses a bounded number of edges, and the set of \(x\)'s using any edge has bounded length since each intermediate index is within a fixed distance of a fixed positive multiple of \(x\) from a finite list.

**[P]** By telescoping (10),
\[
 \|f_j-f_0\|_p^p\ll E_p(f)/w_j,\qquad
 \sum_j w_j\|f_j-f_0\|_p^p\ll E_p(f).                                  \tag{12}
\]
For the second inequality multiply the telescoping sum by \(w_j^{1/p}\) and use the summable convolution kernel \(2^{-(j-i)/p}\) on differences weighted by \(w_i^{1/p}\) (triangle inequality in the joint sequence and circle norm). Since \((0,N]\) is partitioned by these shells, for any constant \(b\)
\[
 \sum_{n=1}^N |f(n)-b|^p\ll E_p(f)+N\|f_0-b\|_p^p.                       \tag{13}
\]

### 6.3. Lower bounds

**[P]** For expansion take the indicator of an optimal set of size \(s_0\le N/2\), let \(E=E_1(f)\), \(h'=E/s_0\). By the upper estimate \(h'\ll\sqrt{l/N}\). Formula (13) with \(b=0,1\) shows the variance \(V\) of \(f_0\) is at least \(c_0 s_0/N\). Among \(0\le j\le(\log_2 N)/4\) choose a level with total variation \(\ll E/l\) by (10). Its \(L^1\) difference from \(f_0\) is \(O(2^j E/N)=o(V)\). Hence for circle translations by \(u\),
\[
 \|f_0(\cdot+u)-f_0\|_2^2=\|f_0(\cdot+u)-f_0\|_1
             \le o(V)+C |u| E/l .
\]
Here variation bounds the integrated change since each jump is encountered over a set of measure at most \(|u|\) for small shifts. Averaging over \(0\le u\le1/M\), with \(M=C' E/(l V)\), and taking \(C'\) large, puts at least half the nonconstant Parseval mass in \(1\le|m|\le M\). Indeed the average of \(|e^{2\pi i m u}-1|^2\) is bounded below by 1 for \(|m|\ge M\). This argument also forces \(M\ge1\).

**[P]** For the full graph (11) and the triangle inequality in \(L^1\) give
\(\|f_0(\cdot+k\alpha)-f_0\|_2^2\ll k h' V\).
Average over \(1\le k\le K=\lfloor\epsilon/h'\rfloor\) with small fixed \(\epsilon>0\). Frequencies with \(\|m\alpha\|\ge 2/K\) contribute at least their squared mass by the geometric sum bound. Their total mass is less than \(V/4\). Intersecting the two frequency sets gives an integer \(1\le m\ll Nh'/l\) with \(\|m\alpha\|\ll h'\). For doubling alone the first set suffices. This proves the expansion lower bound.

**[P]** For the gap normalize the variance sum of a nonconstant minimizing \(f\) to \(N\), let \(E=E_2(f)\) now denote graph energy, and put \(e=E/N=o(1)\). Formula (13) with the mean of \(f_0\) implies its variance is bounded below. For \(0<u\le1\) choose \(j\) with \(w_j\asymp\min(N,1/u)\). In an arc of length \(u\) there are at most a constant number of jumps of \(f_j\), by the shell Jacobian and the single wrap. Cauchy–Schwarz, (10) and (12) give
\[
 \|f_0(\cdot+u)-f_0\|_2^2\ll E/w_j+u E\ll E(N^{-1}+u).
\]
At \(j=0\) the first error is actually zero. Averaging up to \(1/M\), \(M=\max(1,C'E)\), gives low frequencies of positive mass as before. If \(E\) is a sufficiently small constant, averaging over the whole circle instead contradicts the variance lower bound, so \(M\ll E\). By (11) and Parseval at least one \(1\le m\le M\) in the full case satisfies \(\|m\alpha\|^2\ll e\) since \(|e^{2\pi i x}-1|\ge4\|x\|\). This proves (9), including the doubling case by \(E\gg1\).

**[P, R] Basin cut.** On \(3x-1\) the basin of 5 has no transport boundary, since 5 is itself periodic. Its additive boundary is \(o(N)\) by the balanced merger argument of §2 applied to the hit indicator, and its size and complement are both \(\gg N\) by positivity for targets 5 and 1. Thus its conductance tends to zero, despite the large values in the finite census (boundary ratio about 0.236 at \(10^7\), which gives no evidence either way). The \(o(N)\) boundary uses (PT) alone. Formula (9) also gives a lower bound \(\gg NH_N\) on its boundary. Nothing here identifies it as an optimal cut.

## 7. Plane crossings with the order forgotten

**[P] Theorem 110.2.** The doubling graph is planar. For either full multiplier with bounded offsets,
\[
       N+(NH_N)^2\ll {\rm cr}(G_N^+) \ll N\log(2N).
\]
The upper order is attained along an infinite subsequence, so the exponent is exactly one and a linear upper bound fails. [H] The estimates do not identify the order on every intervening scale.

**[P]** Place the vertices of the doubling graph along the spiral of polar angle \(2\pi\log_2 x\) and radius \(x\), joining successive vertices by spiral arcs. Doublings run on rays between consecutive turns, meeting the spiral only at their ends. Coincident path and doubling edges need only one drawing.

### 7.1. A torus cut with a controlled return route [P]

Use the flat torus modulo the lattice generated by \((N,0),(N\alpha,1)\), of area \(N\). The preliminary position of \(n\) is \((N\log_2 n,0)\). Give each vertex a distinct generic perturbation of norm below \(1/100\) in lifted coordinates. A straight lift of each edge based at \(n\) has horizontal displacement \(O_B(N/n)\) and vertical displacement at most 2. Indeed powers of two disappear and an odd edge costs one copy of the second lattice generator and the log correction. Generic choices avoid overlaps and unintended vertex contacts. Each pair of edges has boundedly many possible intersections, since vertical displacement bounds the relevant second-generator indices and horizontal displacement is \(O_B(N)\). The same applies to self-intersections with nonzero translates.

For edges based on two dyadic shells \(Y,Z\), a meeting requires the angular difference of their base logarithms, modulo one, to be within \(O_B(1/Y+1/Z)\) of one of boundedly many \(j\alpha\). For each fixed base in the smaller shell this gives \(O_B(1+\max(Y,Z)/\min(Y,Z))\) bases in the larger shell by the log Jacobian. There are \(O_B(\max(Y,Z))\) intersections per pair of shells, thus \(O_B(Nl)\) overall.

Scale the vertical coordinate by \(l=\log(2N)\). In the resulting torus of area \(A=Nl\), the sum of lengths is \(O_B(A)\). Take a shortest nonzero lattice vector \(b\) of length \(r\ll\sqrt A\) by the same pigeonhole argument as for (9). It is primitive. Complete to a lattice basis by Bézout, reducing the second vector \(w\) along \(b\) to projection at most \(r/2\) in modulus. Then \(|w|\le A/r+r/2\ll A/r\). A random translate of the closed straight curve in direction \(b\) meets a segment of vector \(v\) on average \(|\det(b,v)|/A\) times, counting multiplicity, by integrating over the swept parallelogram. Thus there are generic translates in directions \(b,w\) meeting the drawing respectively \(S=O_B(r)\), \(T=O_B(A/r)\) times. The translates meet each other just once, away from the drawing.

Cut along the first curve. The cylinder embeds as a planar annulus and the second curve becomes an arc between its rims. Reconnect each pair of cut ends by one of \(S\) parallel lanes in a sufficiently thin strip about that arc, each lane meeting the retained drawing \(T\) times. Route rim endpoints to lane mouths inside the two complementary disks on the sphere, using chords with at most one intersection per pair per disk. Choose the point at infinity off the result. This costs \(O(S T+S^2)=O_B(Nl)\) crossings. Erasing any self-loops of the drawn arcs and uncrossing incident-edge crossings cannot increase the count. This proves the upper bound even if the shortest direction is very skew.

### 7.2. Lower bounds [P]

First there are linearly many vertex-disjoint nonplanar subgraphs. For \(i,j,k=0,1,2\), place a short integer interval around
\[
               2^i(a/2)^j(x+C k)
\]
with a fixed radius \(R\) sufficiently large compared to \(B+a\) and then \(C\) large compared to \(R\). For all large \(x\) these intervals are disjoint, by unique factorization for distinct slope pairs. Use additive paths to link successive \(k\) within a slope, and double a nearest integer or apply the odd rule to a nearest odd integer for the \(i\) and \(j\) directions. The destinations are inside the intended intervals. Contracting intervals and intervening additive paths gives the \(3\times3\times3\) grid as a minor. Its middle layer has a center adjacent to four side centers, each also incident to both connected outer layers. Contract those layers to obtain a \(K_{3,3}\) minor by retaining three side centers. This graph is nonplanar by Euler's bipartite edge bound \(e\le2v-4\), and contractions preserve planarity. Taking integer \(x\) in a sufficiently small fixed proportional subinterval of \((0,N/a^2)\) keeps different slope bands disjoint and inside the box. A sufficiently large constant spacing makes all the subgraphs disjoint. Each needs its own crossing.

We include the separator argument for the second lower bound. A connected plane graph on \(M\) vertices with nonnegative vertex masses admits a separator of \(O(\sqrt M)\) vertices leaving components of mass at most half. First, at graph radius \(r\), use a rooted breadth-first tree of height \(r\), extend the simple plane graph to a triangulation and use the complementary dual tree. Here graphs of size at most two are immediate. Triangulation can be done by maximally adding edges (a cut vertex permits joining neighbors from consecutive components, and a longer face permits a diagonal since alternating diagonals cannot both be drawn on the other side). The dual edges corresponding to nontree edges form a tree: contracting the primal tree preserves faces and makes this dual connected, and Euler gives the count. Assign each vertex's mass to one incident face. Choose a centroid face of the dual tree. Delete the three root paths to its corners. For each incident dual-tree edge the corresponding primal edge and the primal tree path between its ends form a separating simple cycle contained in the deleted vertices. The two sets of faces separated by this cycle are exactly the two dual-tree sides since no other dual-tree edge crosses it. Hence any surviving component draws mass from just one centroid branch. This uses at most \(3(r+1)\) vertices.

In general remove the lightest **by cardinality** residue of breadth-first levels modulo \(\lceil\sqrt M\rceil\), costing \(\le\sqrt M\) vertices. At most one remaining slab can have over half the mass. Contract all earlier levels to one zero-mass root and delete later levels, retaining the slab (use the original root in the first slab). The radius is at most \(\lceil\sqrt M\rceil\) by the breadth-first paths. Simplify parallel edges and loops and apply the preceding argument. The contracted root is not needed in the original slab. This proves the separator claim.

Planarize an optimal drawing, giving mass one only to original vertices. Replace each deleted intersection by the at most four original ends of its two edges. A surviving original path lifts to the surviving planarization, giving \(NH_N\ll\sqrt{N+{\rm cr}}\) by (9). Together with the linear lower bound this proves the result. Finally take unbounded reduced \(p/q\) with \(|\alpha-p/q|\le q^{-2}\), supplied by pigeonholing and reducing, and \(N=\lceil q^2\log q\rceil\). For \(1\le m<q/2\), \(\|m\alpha\|\ge1/(2q)\). For larger \(m\) the other term in \(H_N\) is \(\gg 1/q\). Thus \((NH_N)^2\gg N\log N\) on this subsequence.

## 8. Intrinsic distances and spectral certificates

### Intrinsic distance, rational shadows and exact diameters

[P] In this subsection $L=\log_2 N$, $D=D_N^+$ and $G(p,d)$ has the additional odd edges to $(pn+d)/2$ when in range. Here $(p,d)=(3,1),(3,-1),(3,5),(5,1)$. For two independent uniform vertices $X,Y$, write $d_G(X,Y)$ for their distance.

**Metric theorem [P]** (small rational checks also [C]). With $\lambda=\log_2 3$ and $c=5/2-\lambda$,
\[
\begin{split}
\operatorname{diam}D&=3L+O(1),\qquad d_D(X,Y)/L\longrightarrow 8/3\quad\text{in probability},\\
2\left(1+\frac{c}{2c+\lambda}\right)L-O(\log L)
&\le\operatorname{diam}G(3,\pm1)\le 3L+O(1).
\end{split}
\]
[P] For each of the four fusions there exists $\eta>0$ such that, with probability tending to one,
\[
(b_p-o(1))L\le d_{G(p,d)}(X,Y)\le(8/3-\eta)L,\qquad
b_3=10/\log_2 19,\quad b_5=6/\log_2 10 .
\]
Thus adding the odd edges saves a positive fraction on typical distances. [H] These bounds leave the leading worst-case constant for the full fusion unresolved.

#### The binary benchmark [P]

A greedy descent halves evens. At an odd input $>1$ round by one to the multiple of four and halve twice. The exceptional top vertex $N$ can first be rounded down if rounding up is forbidden, then halved. Ordinary packets cost $1$ for one bit or $3$ for two. After consuming $s$ bits the vertex is $x2^{-s}+O(1)$ by the geometric series for rounding, and descent to a bounded vertex costs at most $3L/2+O(1)$. This also proves the upper bound for all supergraphs.

For the reverse inequality, assign path levels by counting doublings minus halvings, keeping the level fixed at unit translations. Shift the minimum level to zero and split there at vertex $z$. If endpoint $x$ has level $a$, then $z-2^{-a}x$ on its arm is a sum of signed coins $\pm 2^{-j}$, one per unit step at level $j$. Cancel opposite coins and combine equal pairs at $j>0$ until at most one coin remains at each such level. There are none at $j>a$, since together those would have modulus strictly between zero and $2^{-a}$, yet be an integer multiple of $2^{-a}$. At least $|z-2^{-a}x|-1$ coins are at level zero. The other coins give $-x$ modulo $2^a$ after scaling by $2^a$. Each addition or subtraction of a single power of two modulo $2^a$ changes the number of adjacent bit transitions in the $a$-bit expansion by at most two, since one contiguous interval of bits flips. Negating the coins represents the positive residue $x$, to which we apply this bound.

Put $m=\lfloor L\rfloor$ and take $x=\lfloor2^m/3\rfloor$, $y=\lfloor7\cdot 2^m/12\rfloor$. Each has alternating low bits apart from $O(1)$ terminal digits. Thus the two arms need at least $(\min(a,m)+\min(b,m))/2-O(1)$ positive-level coins, with $b$ the level of $y$. The zero-level coins cost at least $|2^{-a}x-2^{-b}y|-2\ge 2^{m-\min(a,b)}/24-O(1)$ since the two mantissas have ratio $7/4$, separated from every dyadic power. The multiplicative steps cost $\ge a+b$. Writing $u=(m-\min(a,b))_+$ gives length $\ge 3m-3u+2^u/24-O(1)=3L-O(1)$.

For typical inputs, let $w(n)$ be the minimum number of signed powers of two with nonnegative exponents summing to $n$. Carrying gives
\[
w(2t)=w(t),\qquad w(2t+1)=1+\min(w(t),w(t+1)).
\]
Since adjacent weights differ by at most one, an odd integer has weight at least that of either even neighbor. Hence the greedy rounding attains $w$, counting the terminal one. With fair low bits, the even and odd packets have probabilities $1/2,1/2$. The odd case reads both bits to determine its sign. The remaining bits stay fair after the division and possible carry. Consequently $w(X)=L/3+o_P(L)$, by dividing the mean number $1/2$ of unit steps per packet by the mean length $3/2$ in bits. In detail one can use uniform integers in $[0,2^{\lceil L\rceil})$, process up to the last two or three bits, then finish in bounded cost. The independent bounded packet sums concentrate by Chebyshev at packet counts $(2/3\pm\epsilon)L$, and bracketing between them proves the claim. If a formal run reaches zero, continue taking even packets there. Restriction to $[1,N]$ changes exceptional probabilities by a bounded factor plus $O(1/N)$. The top boundary can be handled by first replacing $X$ by $\lfloor X/2\rfloor$ at cost at most two when $X>1$.

#### A small vertex on long-range geodesics [P]

For any of the graphs just defined, a path of length $\le4L$ avoiding $[1,M]$, $M=L^6$, satisfies
\[
\log_2(y/x)=i+j\log_2 p+O(L/M),\qquad |i|,|j|\le4L ,
\]
with $j=0$ for $D$. Indeed each additive correction to the log of an edge multiplier is $O(1/M)$. For any given $x$, each such interval accounts for $O(1+NL/M)$ values of $y$. The union misses almost all pairs, so a typical shortest path must visit $[1,M]$. For $D$ the two arms from typical endpoints $\ge N/L$ to a small vertex each require at least $L-O(\log L)$ multiplicative steps, using the first small vertex from each endpoint. They also require $w(x)-O(\log L)$ and $w(y)-O(\log L)$ translations. Indeed, undo the multiplicative factors on an arm. The starting vertex is a small vertex times a dyadic power plus one signed dyadic power per translation. Expand the small vertex in binary and carry all fractional powers away using integrality. This proves the typical lower bound, matching the greedy upper bound.

#### A two-prime obstruction to short routes [P][C]

For $G(3,d)$ with $d=\pm1$, write a path's cumulative affine multiplier as $2^{-E}3^{-J}$. Let its excess be
\[
C=\text{length}-E-\lambda J .
\]
Every edge adds nonnegative excess. Choose integers $s,t\ge1$ and endpoints satisfying $5x\equiv d\pmod{2^s3^t}$. Follow the same operations on the rational shadow $d k/5$, initially $k=1$. Up to and including the first prefix with $E=s$ or $J=t$, the numerator $k$ is integral and prime to $5$ in the sense $5\nmid k$. Indeed the difference between the two trajectories is $2^{-E}3^{-J}(x-d/5)$, with denominator dividing $5$, and all operations on numerators preserve nonvanishing modulo $5$. For unit translations we allow both signs.

On these numerators define $f(k)=\frac12\lfloor\log_2|k|\rfloor$ and $g(k)=\frac12\log_{3/2}W(k)$, with
\[
W(-8)=W(-4)=W(-2)=14/3,\quad W(-7)=W(-6)=W(-3)=28/9,\quad W(k)=|k+5|\text{ otherwise}.
\]
The following bounds apply whenever the new numerator is integral.

| Numerator operation | $\Delta C$ | $\Delta E$ | $\Delta J$ | Upper bound for $\Delta f$ | Upper bound for $\Delta g$ |
|---|---:|---:|---:|---:|---:|
| $k\pm5$ | 1 | 0 | 0 | 1 | 1 |
| $k/2$ | 0 | 1 | 0 | $-1/2$ | 0 |
| $2k$ | 2 | $-1$ | 0 | $1/2$ | 2 |
| $(3k+5)/2$ | $\lambda$ | 1 | $-1$ | 1 | 2 |
| $(2k-5)/3$ | $2-\lambda$ | $-1$ | 1 | 0 | $-1/2$ |

[P] For $|k|>100$, direct substitution suffices. The first column of potential bounds uses $|k\pm5|<2|k|$, $|(3k+5)/2|<2|k|$ and $|(2k-5)/3|<|k|$. For the second, the $W$ ratios of the last two operations are exactly $3/2,2/3$, while translation, halving and doubling give ratios $\le 1+5/95,\ 1/2+5/190,\ 2+5/95$. [C] For $1\le|k|\le100$ with $5\nmid k$, `diam/certificates.py` checks the table by bit lengths and exact rational comparisons of $W$ ratios.

[P] The table gives $\Delta C\ge\Delta E/2+\Delta f$ and $\Delta C\ge c\Delta J+\Delta g$. Both potentials are bounded below. Thus at the first threshold the excess is at least $\min(s/2,ct)-O(1)$. The same table gives $\Delta C\ge(\Delta E+\lambda\Delta J)/2+\Delta f$, so **no fixed finite menu of uniformly contracting words** can guarantee a cost strictly below $3/2$ per bit of multiplicative contraction on every sufficiently large input. Choose $s,t$ larger than all lengths and take arbitrarily large members of the indicated residue class. Here $f(1)=0$ and every final $f$ is nonnegative.

Set $t=\lfloor(L-10\log_2 L)/(2c+\lambda)\rfloor$ and $s=\lfloor2ct\rfloor$. In $[N/2,N]$ there are $\gg L^{10}$ choices in this class. The small-vertex argument still works, as each forbidden interval contains an $O(L/M+L^{-10})$ fraction of these candidates. Choose a pair forcing a visit to $[1,M]$. On the arm from either endpoint up to its first such visit the cumulative log drop $E+\lambda J$ is at least $L-O(\log L)$, since the last input is also above $M$. If no threshold had been met then $E+\lambda J<s+\lambda t\le L-10\log_2 L$, impossible since the drop is at least $L-1-6\log_2 L-O(L/M)$. Adding the two arm costs proves the claimed diameter bound.

#### Typical fusion distances [P][C]

For the lower bound count nonbacktracking words from a small vertex toward an endpoint $\ge N/L$. Order the available letters as doubling, forward odd, $+1$, $-1$, inverse odd, halving, indexed from zero. Their multipliers are $r=(2,p/2,1,1,2/p,1/2)$. Forbid transitions
\[
(0,1),(0,5),(5,0),(1,4),(4,1),(4,5),(2,3),(3,2).
\]
These are reversals or parity impossibilities. For $A_{ij}=r_j^a$ on allowed pairs, zero otherwise, the following positive vectors satisfy $Av\le Bv$.

| $p$ | $a$ | $B$ | $v$ |
|---|---:|---:|---|
| 3 | 4 | 19 | $(100,136,130,130,100,52)$ |
| 5 | 2 | 10 | $(100,301,275,275,100,261)$ |

[C] Direct rational multiplication is included in `diam/certificates.py`. [P] Consequently the sum of the $a$th powers of word multipliers through length $h$ is $O(B^h)$ by iterating the matrix bound. The arm from the last small vertex has multiplier $\ge 2^{L-O(\log L)}$ by the earlier log estimate in reverse orientation. Each word determines at most one endpoint given the small vertex. Thus the number of endpoints reached by arms of length $\le h$ is at most $L^{O(1)}B^h2^{-aL}=o(N)$ when $h=((a+1)/\log_2 B-\epsilon)L$. Apply to both ends.

For the upper bound use a packet code. Read ordinary greedy packets while they agree with the initial packets of the binary expansion of $-d/p$ in the 2-adic integers, stopping at the first mismatched packet (included) or upon reading all $k$ prescribed bits. A match through $k$ bits has probability $2^{-k}$. In that case replace the whole greedy word of cost $C_0$ by the odd step and $k-1$ halvings, costing $k$. The following greedy prefixes end exactly at a packet boundary.

| $(p,d)$ | $k$ | $C_0$ | mean consumed bits $\bar\ell$ |
|---|---:|---:|---:|
| $(3,\pm1)$ | 6 | 9 | $63/32$ |
| $(3,5)$ | 7 | 10 | $135/64$ |
| $(5,1)$ | 8 | 12 | $255/128$ |

[P][C] These follow by applying even division or odd rounding directly to $-d/p$, summing $3/2$ times the probability of reaching each inspected packet. On a mismatch use all inspected ordinary packets. Each codeword consuming $\ell$ bits has multiplier $p^e2^{-\ell}$ where $e$ indicates a complete match. Conditioned on a codeword, the remaining fair bits stay fair because the induced affine transformation of the unread tail has odd integral slope. Before replacement the expected cost is $4\bar\ell/3$, by conditioning on reaching each packet. After replacement charge also $\tfrac32 e\log_2 p$ for excess output bits. Expected charged cost per bit is
\[
\frac43-\frac{2^{-k}}{\bar\ell}\left(C_0-k-\tfrac32\log_2 p\right)<\frac43,
\]
as $p^3<2^{2(C_0-k)}$ in each row.

[P] Start by rounding down and halving three times at bounded cost, to put the input below $N/8$ up to equality. Stop early at any sufficiently small bounded input, finishing by ordinary operations. Thus no intermediate vertex goes out of range, since each complete codeword contracts up to a bounded additive error and the first odd step increases by at most a factor $5/2$ plus a bounded term. Otherwise run until $L-O(1)$ bits have been consumed, reserving enough for the last complete codeword. With $j$ matches the remaining value is $O(p^j)$, by the affine formula and the geometric bound on the accumulated translations (all slopes $\le 1/2$). The extra charges cover its binary descent up to $O(1)$. The same independent bounded-sums argument as for the binary benchmark gives the stated strict saving. Early stopping can only lower the charged sum up to a bounded finishing cost, by continuing the formal packet process on the remaining bits.

#### Diameter certificates [C]

Each entry gives diameter and one attaining pair. Columns correspond to the doubling graph and the four fusions, in the indicated order.

| $N$ | $D$ | $(3,1)$ | $(3,-1)$ | $(3,5)$ | $(5,1)$ |
|---:|---|---|---|---|---|
| 256 | 16 (147,203) | 11 (1,173) | 11 (1,179) | 11 (177,251) | 12 (221,195) |
| 1024 | 22 (587,811) | 16 (867,937) | 15 (717,1005) | 16 (611,861) | 17 (661,941) |
| 4096 | 28 (2347,3243) | 21 (2989,3661) | 20 (2973,3659) | 21 (2675,3765) | 22 (2381,3381) |
| 16384 | 34 (9387,12971) | 26 (9943,16237) | 26 (13331,16331) | 25 (11181,15821) | 28 (13901,15501) |
| 65536 | 40 (37547,51883) | 32 (52021,63795) | 31 (43317,62675) | 30 (56157,61341) | 33 (54701,61901) |

[P] The C certificate propagates 64 source bits simultaneously. At round zero each vertex has its own designated bit if it is a source. At each synchronous round OR the previous mask with all neighbor masks. Induction gives precisely reachability within the round number, so the first round covering every vertex by all 64 bits is the exact maximum for this group. A missing bit on the preceding round supplies a witness, checked by ordinary queue BFS. [C] All source groups are covered without gaps by `diam/replay.sh`, which also checks the potential and packet comparisons.

### Testing the angular order [C]

For \(N=2^j\), sort by the mantissa of the integer \(n^m\), breaking ties by \(n\). This implements §6.1 exactly by left-aligning the binary digits to length \(jm+1\). Test \(m=1\) for doubling, \(1,2,5,12,41,53\) for tripling and \(1,3,28,31,59\) for quintupling. The table records the smallest maximum cut among **these** orders (break ties by half cut then frequency). The columns are \(j,a,d,m\), maximum cut, half cut, and maximum cut using \(m=1\). Zero multiplier means doubling alone. Adding one to a difference array at the earlier edge rank and subtracting one at the later rank makes its prefix sums exactly the cut counts.

~~~text
8 0 0 1 15 14 15
8 3 1 2 62 58 85
8 3 -1 2 52 49 88
8 3 5 2 69 66 77
8 5 1 3 42 41 50
10 0 0 1 19 18 19
10 3 1 5 118 116 312
10 3 -1 5 135 133 316
10 3 5 5 119 114 301
10 5 1 3 63 61 151
12 0 0 1 23 22 23
12 3 1 12 279 273 1211
12 3 -1 12 237 233 1216
12 3 5 5 283 275 1197
12 5 1 3 118 117 555
14 0 0 1 27 26 27
14 3 1 12 497 489 4798
14 3 -1 12 435 431 4804
14 3 5 12 618 614 4781
14 5 1 3 310 305 2156
16 0 0 1 31 30 31
16 3 1 12 1185 1175 19137
16 3 -1 12 1110 1105 19144
16 3 5 12 1340 1336 19117
16 5 1 28 1027 1021 8549
~~~

### Certified gaps and the entire Fiedler order

**[C] Finite result.** Use the combinatorial Laplacian \(L\) of the simple graph, with \(0=\lambda_0<\lambda_1\le\lambda_2\le\cdots\). In this table D denotes the path with doubling edges, and P, M, Q add the odd edges for \(3n+1,3n-1,5n+1\), respectively, with division by two. Only in-range edges between distinct vertices count, once each. In every row \(\lambda_1\) is simple. An exact real-algebraic specification is the unique root of \(\det(tI-L)\) in
\[
   \bigl(g/10^{24},(g+1)/10^{24}\bigr).
\]
All Fiedler coordinates are nonzero and distinct. The certificates fix the entire ordering up to reversal.

**[C] Reading the cuts.** \(N=2^j\). Each pair \(s/e\) gives the smaller side size and the number of crossing edges. “Sign” cuts at zero. “Sweep” minimizes \(e/s\) among **Fiedler prefixes** with \(s\ge N/3\), using the orientation of the witness and the first minimizing prefix. The separator column gives the smaller of the two counts of vertices on one side incident to crossing edges of this sweep. The last column gives edge boundary sizes at \(N/8,N/4,N/2\), taking the better of the two ends of the Fiedler order at each size.

| Graph | \(j\) | \(g\) | Sign | Sweep | Separator | Three scales |
|:--|--:|--:|--:|--:|--:|--:|
| D | 8 | 22505952372582804042235 | 122/12 | 127/12 | 11 | 10, 12, 13 |
| D | 10 | 4982032068586927379321 | 498/17 | 511/16 | 15 | 17, 17, 17 |
| D | 12 | 1183284275786654247409 | 1998/21 | 2047/20 | 19 | 27, 27, 21 |
| D | 14 | 290228043057897243961 | 8002/25 | 8190/24 | 23 | 41, 34, 25 |
| D | 16 | 72085817403554114031 | 32024/29 | 32760/28 | 27 | 54, 39, 29 |
| P | 8 | 180161320469525394687107 | 116/45 | 128/45 | 35 | 25, 33, 45 |
| P | 10 | 64270994227406997397281 | 504/106 | 509/104 | 76 | 72, 88, 107 |
| P | 12 | 23431818081611023411210 | 2042/261 | 1938/229 | 164 | 186, 210, 264 |
| P | 14 | 7999647609828259158107 | 8191/517 | 8092/480 | 356 | 465, 473, 517 |
| P | 16 | 4436221131690499582338 | 32737/1426 | 32596/1403 | 1063 | 1419, 1413, 1425 |
| M | 8 | 176932545885572201181434 | 71/56 | 118/51 | 37 | 26, 44, 60 |
| M | 10 | 79241204667522448501102 | 497/130 | 444/109 | 79 | 69, 89, 134 |
| M | 12 | 19861284302934842111176 | 2026/213 | 1966/199 | 150 | 166, 189, 230 |
| M | 14 | 6706718448034862753026 | 8182/446 | 7968/420 | 325 | 418, 425, 445 |
| M | 16 | 3999999017131558336652 | 32736/1341 | 32640/1317 | 1027 | 1334, 1326, 1337 |
| Q | 8 | 97250373153841014028430 | 121/32 | 128/32 | 27 | 20, 24, 32 |
| Q | 10 | 22865230035467228189654 | 504/53 | 508/52 | 38 | 42, 47, 53 |
| Q | 12 | 8144099311489341835960 | 2043/119 | 2043/114 | 86 | 117, 115, 116 |
| Q | 14 | 5004393636616748520367 | 8105/364 | 8188/352 | 283 | 361, 355, 354 |
| Q | 16 | 3514743418486004407404 | 32766/1052 | 32286/1015 | 735 | 694, 1013, 1051 |

**[P] Interpretation.** Deleting all crossing endpoints on either chosen side leaves components of size at most \(2N/3\), because every surviving component lies on one side. The sweep minimum gives an upper bound on edge expansion. It does not prove global cut optimality.

**[P] Certificate lemma.** Set \(H=2^{48}\). A witness gives a permutation, an integer shift \(a\), a claimed error \(z\), and integer coordinates. In the permuted order, eliminate the integer matrix \(HL-aI\) using symmetric pivots \(d_k\). Write \(x_{ki}\) for a stored off-diagonal entry at pivot \(k<i\). In a Schur update with \(k<j\le i\), replace the exact product \(x_{ki}x_{kj}/d_k\) by
\[
   \left\lfloor 2^{-B} x_{kj}\operatorname{trunc}
             (2^B x_{ki}/d_k)\right\rfloor ,
\]
where truncation is toward zero and \(0\le B\le64\) is chosen to fit the signed quotient. If \(m_k\) entries are stored in this pivot row beyond the pivot, \(M_k\) is their maximum absolute value and \(B_k\) is the least shift used, then the resulting exact factorization is that of \(HL-aI+E\), with
\[
  \|E\|_2\ \le\ \sum_k m_k(2+\lfloor M_k/2^{B_k}\rfloor)=z .
\]
Use zero contribution for an empty row. Indeed each update errs by at most \(1+M_k/2^{B_k}\). For a given pivot the error occupies a symmetric block of order \(m_k\), so its absolute row sums are bounded by the displayed term. Reconstructing from the stored factors adds these errors in their original coordinates. Explicitly, the entry reconstructed at \(j\le i\) is the stored entry at row \(j\) (the pivot if \(i=j\)) plus the sum of the **exact** products for \(k<j\). The stored entry was computed from the input by subtracting the rounded products. Thus no amplification factors multiply the local errors. The quadratic form bound follows by \(2|u_i u_j|\le u_i^2+u_j^2\).

**[P] From inertia to isolation.** If all pivots are nonzero and exactly two are negative, the factored matrix has just two negative directions by triangular congruence. Hence \(\lambda_2\ge b=(a-z)/H\), since otherwise the first three eigenvectors span a strictly negative subspace even after adding \(E\). Center the witness vector by subtracting its mean and multiply by \(N\) to get an integer vector \(v\ne0\). Put
\[
 A=v^\top v,\quad R=v^\top Lv/A,\quad
 D=\|Lv\|^2/A-R^2,\quad d=b-R .
\]
For \(d>0\), the Rayleigh bound gives \(\lambda_1\le R<b\), proving simplicity. On constants' orthogonal complement, \((L-\lambda_1 I)(L-bI)\) is positive semidefinite by its eigenvalues. Evaluating on \(v\) gives \(D-(R-\lambda_1)d\ge0\), hence
\[
 R-D/d\le\lambda_1\le R.
\]
If \(y\) is the orthogonal projection of \(v\) onto this first positive eigenspace, then \(\|v-y\|_2^2\le AD/d^2\) by expanding \((L-RI)v\) in eigenvectors. Consequently \(\min_i v_i^2>AD/d^2\) certifies all signs and each successive squared coordinate gap above \(4AD/d^2\) certifies the corresponding strict order.

**[C] Verification.** Candidate coordinates came from shifted inverse power iteration with refinement. The replay uses only integer and rational arithmetic. The C verifier checks the permutation and reconstructs each lower-triangular row by the rounded updates. Its active-index checks require every original neighbor and every update destination to be present and still unprocessed. Signed subtractions are checked for overflow, products use signed 128-bit intermediates, and the verifier requires arithmetic right shift. All twenty witnesses have exactly two negative pivots and the stated \(z\). The independent Python pass rebuilds the edges, checks \(d>10^{-24}\), certifies both floors \(\lfloor10^{24}(R-D/d)\rfloor=\lfloor10^{24}R\rfloor=g\) and verifies every sign and adjacent rank inequality. Since both interval endpoints are nonintegral rationals and the polynomial is monic integral, neither can be a root. Sweeping the order adds the degree of each new vertex minus twice the number of its already included neighbors. The replay (§13) regenerates the rows from the integer certificates. Each compile, C run and Python run has its own resource cap.

## 9. The natural spine of the truncated graph

**[P] Conventions.** Let the odd branch be \((ax+d)/2\), with \((a,d)=(3,1),(3,-1),(3,5),(5,1)\), and the even branch be halving. Delete links leaving \([1,N]\), forget orientation, delete loops and coalesce duplicate edges. In increasing vertex order a pair of arcs crosses exactly when the endpoints strictly alternate. A stack (one page) forbids crossings, a queue forbids strict nesting, and edges sharing an endpoint do neither. Use zero stacks and queues for the edgeless graph. None of these layout minima permits reordering. Write
\[
 h=\lfloor N/2\rfloor,\qquad K=\lceil h/2\rceil,\qquad
 A_i=(i,2i)\quad(1\le i\le h).
\]
The remaining arcs are \(B=(x,y)\) with odd \(x\), \(x<y=(ax+d)/2\le N\), \(y\ne2x\). Both families have strictly increasing right endpoints.

### Exits and a bound for cycle components

**[P] Proposition.** Let \(Z_N\) count directed cycles wholly present, including fixed points and two-cycles, before simplifying the graph. Then
\[
 c(G_N)=\lceil N/2\rceil-\max\{0,1+\lfloor(2N-a-d)/(2a)\rfloor\}+Z_N .
\]
For \((3,1)\) the subtracted quantity is \(\lfloor(N+1)/3\rfloor\). Moreover with \(p=\log 2/\log a\), \(H_2(p)=-p\log_2p-(1-p)\log_2(1-p)\),
\[
 Z_N\ll 1+\frac{N^{H_2(p)}}{(1+\log N)^{3/2}}.
\]
In particular the component densities are \(1/6\) for tripling and \(3/10\) for quintupling. This leaves the actual cycle count visible in the exact remainder.

**[P] Proof.** Following arrows ends at an exit or a directed cycle. Adjacent vertices terminate at the same such object, and all its predecessors are connected. The retained odd sources are \(x=2j+1\), \(0\le j\le(2N-a-d)/(2a)\), which proves the count.

For the error bound let \(L=\lfloor\log_2 N\rfloor\ge 3\). Every length-\(L\) parity word is taken on one residue modulo \(2^L\). Indeed flipping bit \(j\) at the start preserves the first \(j\) parities and changes the iterate at time \(j\) by an odd multiple of 1, since the slope on that prefix is \(a^{s_j}/2^j\) for \(s_j\) odd steps. Thus each word has at most two representatives here. For \(a=3\) choose the minimum of every cycle, discarding at most \(L\) minima below \(L\). At each odd step the multiplier is at most \((3+5/L)/2\), so every prefix satisfies
\[
 s_j\log(3+5/L)\ge j\log 2,\qquad s_j-pj\ge -5/(3\log 3),\qquad 1\le j\le L.
\]
The second inequality uses \(s_j\le L\) and \(\log(1+u)\le u\). For \(a=5\) choose the maximum. The odd multiplier is at least \(5/2\), so \(pj-s_j\ge0\).

Here are details of the path count. Under independent bits of mean \(p\), put \(S_j=\operatorname{sgn}(p-1/2)(s_j-pj)\). The walk is centered with increments of magnitude at most one and variance \(v=p(1-p)>0\). For either sign of this walk,
\[
 \Pr(\min_{j\le m} S_j\ge -A)\ll_p (A+1)/\sqrt m,\quad A\ge0.
\]
Indeed, stop at the first value below \(-A\), at or above \(b=\sqrt m\), or at time \(m\), whichever comes first. For the resulting time \(U\), expanding the stopped sum and square using independence of the next step gives \(\mathbb E S_U=0\) and \(\mathbb E S_U^2=v\mathbb E U\). The stopped value lies in \([-A-1,b+1]\), so the upper exit has probability at most \((A+1)/(A+1+b)\). Expanding \((S_U+A+1)(b+1-S_U)\ge0\) gives \(v\mathbb E U\le(A+1)(b+1)\). Add \(\Pr(U=m)\le\mathbb E U/m\) to obtain the bound. Also any half-open unit interval has probability \(O_p(m^{-1/2})\) for \(S_m\). It holds at most one lattice point, with mass bounded by the average of \(|1-p+p e^{it}|^m\) over \([-\pi,\pi]\) by coefficient extraction. Squaring the modulus gives \(1-4v\sin^2(t/2)\le \exp(-4vt^2/\pi^2)\), proving the estimate by integration.

Fix a constant \(A\) covering the two prefix bounds. Require survival above \(-A\) and \(S_L\in[-A+r,-A+r+1)\), \(r\ge0\) integral. Use a first and last block of length \(\lfloor L/3\rfloor\). The first must survive above \(-A\). The last, read backwards with negated steps, must survive above \(-r-1\) because its partial sums are \(S_{L-j}-S_L\). These blocks are independent. Given both, the middle block must land in a specified half-open unit interval. Multiplying gives probability \(O_p((A+1)(r+2)L^{-3/2})\). Each word's reciprocal probability is \(2^{L H_2(p)}\rho^{S_L}\), with \(\rho=\min(p,1-p)/\max(p,1-p)<1\). Summing the probabilities times this weight over \(r\) proves the asserted count, including the discarded \(O(L)\) minima. \(\square\)

### Exact cut and crossing laws

**[P] Theorem.** For \((3,1)\), put \(b=\lfloor(N+1)/3\rfloor-1\). The number of edges across the cut after \(k\), \(1\le k<N\), is
\[
 C_N(k)=\min(k,h)-\lfloor k/2\rfloor+
 \min\{b+1,\lceil k/2\rceil\}-\lfloor(k+1)/3\rfloor-\mathbf 1_{k=1}.
\]
For \(N\ge5\), at \(k_*=2\lfloor h/2\rfloor+1\) this attains
\[
 \operatorname{cw}_{\rm nat}(G_N)=h+1-\left\lfloor\frac{2\lfloor h/2\rfloor+2}{3}\right\rfloor.
\]
For \(N=1,2,3,4\) the widths are \(0,1,1,1\). Define
\[
 P_d(z)=m z-dm(m+1)/2,\quad m=\max(0,\lfloor z/d\rfloor),\qquad t=\max(0,\lfloor b/3\rfloor).
\]
Then the exact number of alternating pairs is
\[
 \operatorname{cr}_{\rm nat}(G_N)=
 \left\lfloor\frac{(h-1)^2}4\right\rfloor+
 \left\lfloor\frac{(b+1)^2}4\right\rfloor+
 t(b+1)-3t(t+1)/2+P_2(h-1)-P_3(h-1).
\]

**[P] Proof.** Even edges crossing the cut have \(k/2<i\le\min(k,h)\). Odd arcs before deduplication are \((2j+1,3j+2)\), \(0\le j\le b\). Count those started minus those finished and remove the duplicated \((1,2)\) at the first cut. If this duplicate were retained, even cuts would never exceed the preceding odd cut. At odd \(k\) the formula with the duplicate is bounded by \(\min(k,h)+1-\lfloor(k+1)/3\rfloor\). The bound increases weakly up to \(h\) and decreases weakly thereafter. For even \(h\) the odd cut \(h+1\) has bound at least that of \(h-1\). At \(k_*\ge3\) the bound is achieved since \(b+1\ge \lfloor h/2\rfloor+1\) for \(N\ge5\) (check \(5\le N\le7\), then compare the floors for each residue modulo 4). This proves the maximum.

For crossings within the even family the later index \(i\) has \(\lfloor(i-1)/2\rfloor\) earlier partners. Within the odd family the later \(j\) has \(\lfloor j/3\rfloor\) earlier partners, since an earlier \(l\) must satisfy \(3l\ge2j\). These sums give the first term and the two terms involving \(t\). When \(A_i\) starts before the odd arc, alternation requires \(j+1\le i\le\lfloor(3j+1)/2\rfloor\), already within \(h\). This gives \(\lfloor(j+1)/2\rfloor\) choices, summing to the second term. When \(A_i\) starts later the range is \(2j+2\le i\le\min(h,3j+1)\), contributing \((h-1-2j)_+-(h-1-3j)_+\), where \(z_+=\max(0,z)\). Both vanish for \(j>b\) with \(j\ge1\), and \(P_d(z)=\sum_{j\ge1}(z-dj)_+\). No duplicate arc has a strict crossing. \(\square\)

**[P] Slope dependence.** With \(s=a/2\), \(u=k/N\), for all four maps
\[
 C_N(k)/N=\min(u,1/2)-u/2+\tfrac12\big(\min(u,1/s)-u/s\big)+O(1/N).
\]
This follows by the same start and end counts. Its leading term increases up to \(1/2\) and decreases thereafter. The widths are \(N/3+O(1)\) for tripling and \(7N/20+O(1)\) for quintupling. The natural crossing count divided by \(N^2\) is
\[
 \frac1{16}+\frac{s-1}{8s^3}+\frac{\min(1,s-1)}{8s^2}
 +\frac{\min(1,s-1)}{16s}+O(1/N)
 =
 \begin{cases}7/54+O(1/N)&a=3,\\239/2000+O(1/N)&a=5.\end{cases}
\]
Indeed the even-even term was computed above. For a later odd left endpoint \(z\in[0,1/s]\) in scaled coordinates, earlier odd partners have length \((1-1/s)z\) in left endpoint space, and earlier even partners have length \(\min(1,s/2)z-z/2\). Integrate with factors \(1/4,1/2\) respectively for the odd source densities. For a later even left endpoint \(z\in[0,1/2]\), earlier odd partners have length \(\min(1,2/s)z-z/s\), with factor \(1/2\). Every endpoint rounding or fixed offset changes the partner count by \(O(1)\) per source, and these linear sums differ from their integrals by \(O(N)\) before normalization.

### Exact page and queue minima

**[P] Theorem.** The stack number in the given order is \(K+\epsilon\) and the queue number is \(\mathbf1_{N\ge2}+\mathbf1_{N\ge N_2}\), with the following complete list of exceptions and thresholds.

| Odd numerator | Condition for \(\epsilon=1\), otherwise zero | \(N_2\) |
|---|---|---:|
| \(3x+1\) | \(N=5\) | 12 |
| \(3x-1\) | never | 8 |
| \(3x+5\) | \(N=12,13\) | 20 |
| \(5x+1\) | \(h=2K,\ K\equiv1\pmod5\) | 13 |

**[P] Lower bounds.** The \(K\) even arcs with \(h/2<i\le h\) pairwise cross. At \(N=5\) for \(3x+1\), \((3,5)\) crosses \((2,4)\). For the other exceptional cases \(h=2K\), an odd arc with \(x\le K\), \(y=2K+1\) crosses all \(A_{K+1},\ldots,A_{2K}\). It is \((3,7)\) for \(3x+5\), and \(x=(4K+1)/5\) for \(5x+1\), precisely integral and odd when \(K\equiv1\pmod5\).

**[P] Coloring attaining the bounds.** For \(N\ge2\) put \(P=K+\epsilon\). Assign each even arc its index modulo \(P\). Assign an odd arc \((x,y)\) the index \(i\) modulo \(P\) given by
\[
 i=\begin{cases}
 \lceil y/2\rceil& y<2x,\\
 \min(\lfloor y/2\rfloor,P+\lfloor x/2\rfloor)& y>2x.
 \end{cases}
\]
Call these cases short and long. The inequality \(i\le P+\lfloor x/2\rfloor\) also holds for short arcs. It amounts to \(y-x\le2P-1\), as \(x\) is odd. Failure with \(P=K\) would require \(x\ge4K-d\) and \(x\le (8K+2-d)/3\) for a tripling map. Thus \(2K\le1+d\). For \(d=-1\) this is impossible, for \(d=1\) it only arises at \(N=5\), and for \(d=5\) a short arc requires \(x\ge7\), giving only \(x=7,N=13\). Increasing \(P\) by one suffices there.

Two even arcs on one page cannot cross since their indices differ by at least \(P\) and \(h\le2P\). For a short arc, \(i\le x\) and \(2i\ge y\), so \(A_i\), if present, contains it. For a long arc, \(x\le2P\) from \(2x<y\le N\le4P+1\), hence \(x\le i\le y/2\), and \(A_i\) is contained in it. In either case all earlier same-page even indices are at most \(i-P\le \lfloor x/2\rfloor\). A later same-page even arc requires \(i\le P\). For short arcs \(i+P\ge y\). For long arcs with \(i=\lfloor y/2\rfloor\) the same holds unless \(y=2P+1\), \(i=P\), and \(h=2P\) is required for the later arc to exist. Then \(P=K\), and the long arc would be one of the exceptions already given an extra page (for \(3x+5\) the only long arcs are \((1,4),(3,7)\)). If the cap strictly lowered the long index to \(i\le P\), necessarily \(x=1,y=4,P=1\). The possible later arc \((2,4)\) shares its right endpoint.

Finally two odd arcs ordered by \(x<x'\) have strictly increasing indices before reduction. Each branch increases strictly and the only possible transition is long to short. If they cross then \(x'<y\) and
\[
 i'-P\le \lfloor x'/2\rfloor<\lfloor y/2\rfloor
\]
since \(x'\) is odd. This is less than \(i\) unless the earlier long index was capped. In that case, if the later arc is long then \(x'\le2P\), so \(\lfloor x'/2\rfloor<P\le i\). A long-to-short crossing is impossible, as the only mixed map \(3x+5\) has long arcs ending at most at 7 and short arcs starting at least at 7. Hence \(0<i'-i<P\) in every crossing. This proves optimality.

**[P] Queues.** The two families give two queues. A strict nest with the even arc outside exists for a given odd arc iff some integer \(i<x\) satisfies \(y<2i\le N\), hence requires \(y\le2x-3\). For tripling the first such odd source is \(x=d+6\), with \(i=x-1\), giving the displayed thresholds. The other nesting direction needs \(y\ge2x+3\), impossible for the tripling maps, and first realized for quintupling at \(x=5,i=6,y=13\). This proves the queue statement. \(\square\)

**[P] Stability and fusion.** For arbitrary odd offsets \(1\le d(x)\le D\) in the tripling rule, the same cut and crossing leading terms hold. At a cut the upper endpoint shifts by \(O_D(1)\), affecting a bounded number of sources. A crossing can change only when two endpoints of different arcs were within \(O_D(1)\), which occurs for \(O_D(N)\) pairs because each integer is an endpoint of a bounded number of original arcs. There are \(O_D(1)\) queues by partition into fixed offsets and the even family. Even the stack number is \(K+O_D(1)\). Give each odd source \(x\le D\) a separate page. For \(x>D\) use the short rule with index \(i=\lceil(3x+D)/4\rceil\) irrespective of the actual offset. Then \(i\le x,2i\ge y\), and \(i\le K+\lfloor x/2\rfloor\) for all sufficiently large \(N\) since \(x\le 2N/3\). These indices strictly increase and the short-arc coloring argument applies, even if the actual right endpoints cease to increase.

**[P]** Adding all unit edges changes neither the page number nor the natural crossing count. For \((3,1)\) it raises the natural cutwidth by one for \(N\ge4\), since a maximizing cut other than the first exists and the sole old unit edge is \((1,2)\). It gives queue number 1 for \(2\le N\le5\), 2 for \(6\le N\le11\), and 3 thereafter. Indeed the first strict nest uses \((3,6)\) around \((4,5)\), and the first triple uses \((6,12),(7,11),(8,9)\). Earlier triples are impossible since two old arcs would have to nest. Unit edges themselves take one queue. These counts concern the prescribed spine and give no lower bound for the unrestricted planar crossing number.

### Integer checks of the spine formulas

**[C]** In the table, the code \(a{+}d\) or \(a{-}|d|\) names the odd numerator. The columns are component count, directed cycle count, natural cutwidth, alternating pairs, stacks and queues. The program `layout/spine.c` independently unions endpoints, traces directed cycles, sweeps cuts, and counts crossings using a prefix-sum tree over right endpoints, processing ties in left endpoints as a batch. A stack per page verifies the coloring and an earlier-right-endpoint maximum detects nesting. Direct pair enumeration checks every \(1\le N\le224\) in all four models. The stated tripling formulas for \(d=1\) are assertion-checked there and at every tabulated size.

| \(N\) | Map | \(c\) | \(Z_N\) | Width | Crossings | Stacks | Queues |
|---:|---|---:|---:|---:|---:|---:|---:|
| 256 | 3+1 | 44 | 1 | 86 | 8344 | 64 | 2 |
| 256 | 3-1 | 45 | 3 | 86 | 8302 | 64 | 2 |
| 256 | 3+5 | 47 | 4 | 87 | 8558 | 64 | 2 |
| 256 | 5+1 | 80 | 3 | 90 | 7688 | 64 | 2 |
| 1024 | 3+1 | 172 | 1 | 342 | 135320 | 256 | 2 |
| 1024 | 3-1 | 173 | 3 | 342 | 135150 | 256 | 2 |
| 1024 | 3+5 | 175 | 4 | 343 | 136217 | 256 | 2 |
| 1024 | 5+1 | 310 | 3 | 359 | 124859 | 257 | 2 |
| 4096 | 3+1 | 684 | 1 | 1366 | 2172397 | 1024 | 2 |
| 4096 | 3-1 | 685 | 3 | 1366 | 2171715 | 1024 | 2 |
| 4096 | 3+5 | 687 | 4 | 1367 | 2176025 | 1024 | 2 |
| 4096 | 5+1 | 1232 | 3 | 1434 | 2002568 | 1024 | 2 |
| 16384 | 3+1 | 2732 | 1 | 5462 | 34787480 | 4096 | 2 |
| 16384 | 3-1 | 2733 | 3 | 5462 | 34784750 | 4096 | 2 |
| 16384 | 3+5 | 2737 | 6 | 5463 | 34802030 | 4096 | 2 |
| 16384 | 5+1 | 4918 | 3 | 5735 | 32070894 | 4097 | 2 |
| 65536 | 3+1 | 10924 | 1 | 21846 | 556716184 | 16384 | 2 |
| 65536 | 3-1 | 10925 | 3 | 21846 | 556705262 | 16384 | 2 |
| 65536 | 3+5 | 10929 | 6 | 21847 | 556774425 | 16384 | 2 |
| 65536 | 5+1 | 19664 | 3 | 22938 | 513211630 | 16384 | 2 |

### A carry-free separation in coefficient order

**[P] Theorem.** Identify a polynomial over \(\mathbb F_2\) with its binary coefficient mask. Keep even halving and use \(((1+t)x+b)/t\) on odds with a fixed odd mask \(b\), in particular \(13,31,35\). Retain only links in \([1,N]\). In this specific natural order the queue number is \(\Theta_b(N^{\log_2\varphi})\), \(\varphi=(1+\sqrt5)/2\). Along \(N=2^{L+1}-1\) for all sufficiently large \(L\),
\[
 \operatorname{cw}_{\rm nat}=3\cdot 2^{L-2},\qquad
 \operatorname{cr}_{\rm nat}=\frac7{48}N^2+O_b(N).
\]
Thus even a strict layout separation from this control still leaves all three integer tripling rules in the same leading class.

**[P] Proof.** Denote bitwise XOR by \(\oplus\). On odd inputs the output is \(G(x)\oplus\lfloor b/2\rfloor\), where \(G(x)=x\oplus\lfloor x/2\rfloor\). For each sufficiently high shell \([2^j,2^{j+1})\) the leading bit is preserved and the next bit flips. No high odd arc duplicates an even one, since doubling changes shells. Two opposite odd arrows would force \(\lfloor x/4\rfloor=\lfloor b/4\rfloor\) by applying the formula twice. Low exceptions affect only a bounded set of arcs.

Set \(m=j-2\), \(M=2^m\). In half \(H\in\{0,1\}\) the odd sources are \(2^j+H2^{j-1}+2z+1\), \(0\le z<M\). Ignoring the bottom bit, their destinations within the other half have ordered indices
\[
 P_H(z)=G(z)\oplus c\oplus (H2^{m-1}),\qquad c=\lfloor b/4\rfloor.
\]
Here \(c<2^{m-1}\) and the indices are distinct since Gray digits determine the input successively from the top bit. Within one source half every decreasing subsequence gives a strict nest. Conversely, grouping by length of the longest decreasing subsequence ending at each index gives increasing subsequences, each one a queue.

Let \(U_m,V_m\) be longest increasing and decreasing lengths of \(G(z)\oplus c\) on \(0\le z<2^m\). Its lower block is the previous sequence, the upper block is its reverse shifted up by \(2^{m-1}\), by the bit formula. Hence
\[
 U_m=U_{m-1}+V_{m-1},\qquad V_m=\max(U_{m-1},V_{m-1}).
\]
The opposite leading bit in \(P_1\) makes its decreasing length \(U_m\). Eventually \(V_m=U_{m-1}\), so both lengths are \(\Theta_b(\varphi^m)\) by induction comparing with the sequence \(\varphi^m\). Distinct high shells reuse queues, all even arcs need one more, and the largest complete high shell has size comparable to \(N\) even for a partially filled last shell. This proves both queue bounds.

For a full last shell the cut at \(k=3\cdot2^{L-1}-1\) meets all \(2^{L-1}\) odd arcs in it and \(2^{L-2}\) even arcs. Moving right decreases or preserves both counts. Moving left by \(d\) inside the shell loses at least \(\lfloor d/2\rfloor\) odd sources from its first half and gains only \(\lfloor d/2\rfloor\) even arcs. In an earlier high shell there are at most \(2^{L-2}\) odd and \(2^{L-1}\) even crossings. Bounded low cuts cannot compete.

For alternating pairs, the sum of lengths of all odd arcs in a high shell is \(4M^2+O(M)\), since each half sends \(M\) sources to a permutation of the opposite half at two-unit resolution. For each odd arc \((l,r)\) ordered by size, \(r<2l\). Earlier-starting even partners number \((r-l)/2+O(1)\), by counting even endpoints strictly inside. Later-starting ones number \(r-l-1\) below the last shell and zero in it, because \(i\le\lfloor N/2\rfloor\) is required. Consequently the mixed contribution is
\[
 2(2^{L-2})^2+6\sum_{j=j_0}^{L-1}(2^{j-2})^2+O_b(N)=N^2/16+O_b(N)
\]
for a fixed sufficiently high starting shell \(j_0\).

Within each source half odd-odd crossings are increasing pairs of \(P_H\). The four blocks contribute \(2\binom{M/2}{2}\), since each smaller sequence occurs with its reverse. Only \(P_0\) contributes increasing pairs between its blocks, namely \(M^2/4\). Thus the total is \(M^2/2-M/2\).

For opposite source halves, order agrees when \(z-P_1(w)\) and \(P_0(z)-w\) have the same sign, up to \(O(M)\) ties after ignoring bottom bits. Fix the top bits of \(z,w\). If equal, the first sign is fixed and the second compares two independent uniform lower blocks. If different, the second sign is fixed and the first compares uniform lower blocks. In either case half the pairs qualify up to ties, giving \(M^2/2+O(M)\). Odd-odd pairs thus contribute \(\sum_{j=j_0}^{L}(2^{j-2})^2+O_b(N)=N^2/48+O_b(N)\). Adding the even-even \(N^2/16+O(N)\) and the mixed term proves the formula. \(\square\)

**[C]** The second program in the same replay, `layout/gray.c`, checks the cut formula and both subsequence recurrences, enumerates crossings by the endpoint sweep and verifies the smallest size by direct pairs. The last two columns are decreasing lengths in the two halves of the last shell, each a lower bound on the full queue number.

| Mask | \(N\) | Width | Crossings | Half 0 | Half 1 |
|---:|---:|---:|---:|---:|---:|
| 13 | 511 | 192 | 37645 | 13 | 21 |
| 13 | 2047 | 768 | 609357 | 34 | 55 |
| 13 | 8191 | 3072 | 9777485 | 89 | 144 |
| 13 | 32767 | 12288 | 156550477 | 233 | 377 |
| 13 | 131071 | 49152 | 2505250125 | 610 | 987 |
| 31 | 511 | 192 | 37616 | 13 | 21 |
| 31 | 2047 | 768 | 609328 | 34 | 55 |
| 31 | 8191 | 3072 | 9777456 | 89 | 144 |
| 31 | 32767 | 12288 | 156550448 | 233 | 377 |
| 31 | 131071 | 49152 | 2505250096 | 610 | 987 |
| 35 | 511 | 192 | 37480 | 13 | 21 |
| 35 | 2047 | 768 | 609192 | 34 | 55 |
| 35 | 8191 | 3072 | 9777320 | 89 | 144 |
| 35 | 32767 | 12288 | 156550312 | 233 | 377 |
| 35 | 131071 | 49152 | 2505249960 | 610 | 987 |

## 10. Rooted structure and two covering invariants

**[P] Conventions and exact recursions.** Orient every retained arrow toward its image. In each cyclic component erase the outgoing arrow of the least cycle vertex to define a rooted spanning tree. A sink is already a root. Write \(H,S\) for maximum height in edges and maximum Horton–Strahler number over those trees. Subscript \(1\) restricts to the component of 1. The original simple graph is used for domination \(\gamma\) and burning \(b\). At \(1\leftrightarrow2\) the cut removes only a duplicate edge, so \(H_1\) is the largest shortcut hitting time among starts whose trajectory to 1 stays in the box. In particular this component need not be the unrestricted basin intersected with the box.

**[P]** Scan the trees from children to parents. At a leaf take \((H,S)=(0,1)\). Otherwise take one plus the greatest child height, and the greatest child rank increased by one only when two children attain it. These are exactly the recursive definitions, with possible children \(2x,(2x-1)/3\) subject to integrality, range and deleted arrows. In particular
\[
 \tfrac13\log_2 N-O(1)\le S_1\le S\le\lfloor\log_2(N+1)\rfloor .
\]
Indeed rank \(s\) requires at least \(2^s-1\) vertices by induction. For the converse use branch vertices \(y\equiv2,8\bmod9\), starting at \(8\). Both children are units modulo 3. From each child double to the next branch vertex, which takes at most three doublings by cycling through \(1,2,4,8,7,5\bmod9\). Give types \(2,8\) weights \(1,2\). On the even side the next branch equals \(4y\) or \(16y\) respectively, increasing weighted size by a factor 8. On the odd side at most two doublings give weighted size \(<16y/3\), and in the three-doubling case the destination is type 2 with the same bound. All intervening labels stay below the maximum of the two branch sizes. Thus \(j\) successive splits per path fit for \(16\cdot8^j\le N\). The two subtrees cannot meet by determinism and the absence of a return to 8. Suppression of unary paths preserves the lower bound on rank.

**[P] Domination.** On a tree label vertices in postorder. A vertex is selected if it has a waiting child, covered if it has no waiting child but has a selected child, and waiting otherwise. Select also a waiting root at the end. Each waiting vertex then has a selected parent or is itself selected. To prove minimality mark one waiting child as witness for each selection and mark the root for the final extra selection. Distinct witnesses have distance at least three. Indeed, before the root adjustment, a selected, covered or waiting subtree root has nearest internal witness at distance at least \(1,2,3\) respectively by induction. A new waiting-child witness lies at distance at least three from prior witnesses in its own and its siblings' subtrees. Each closed neighborhood therefore covers at most one witness.

**[P]** For exact domination with extra cycles, remove all cycle edges, retaining each cycle vertex as root of its hanging tree. At each vertex minimize the number selected for each of the states selected, covered by a child but unselected, or waiting for a parent. Enumerate the child states, sum their costs plus the selection bit, allow waiting children only under a selected parent, and for an unselected vertex require a selected child exactly in the covered state. Impossible states cost infinity. These rules partition all feasible subtree assignments. At sinks exclude waiting. On cycles minimize the sum of root costs over states with each waiting root next to a selected cycle vertex. This suffices since the only inter-tree edges are cycle edges.

#### A computable domination density with a power saving

**[P]** For a fixed shortcut odd branch \((ax+d)/2\), \(a=3,5\), \(d\ge-1\) odd and prime to \(a\), there are computable constants \(\Gamma_a\) independent of \(d\), and some \(\delta>0\), such that
\[
 \gamma(G_N)=\Gamma_a N+O_{a,d}(N^{1-\delta}).
\]
Changing \(e\) outgoing arrows adds at most \(2e\) to the error. Deleting one edge can increase domination by at most one, by adding the formerly dominated endpoint if needed. Reversal gives the assertion for insertion.

**[P] Proof.** Call \(y\) deep if it ends a length-\(h\) walk of retained arrows, allowing repetition. For \(2^h\le N\) their number is \(O_{a,d}(N\rho^h)\) for some \(\rho<1\) at \(h\le(\log_2 N)/8\). Indeed, each parity word occurs on one class modulo \(2^h\) since adding \(2^j\) at input flips parity at step \(j\) without changing earlier bits. For \(a=3\) the number of inputs with \(K>3h/5\) odd steps is at most \(2N[(1+s)/(2s^{3/5})]^h\) with \(s=3/2\), by summing \(s^K\). The others end below \(N(3^{3/5}/2)^h+O_d((3/2)^h)\) by affine iteration. For \(a=5\) the analogous lower tail \(K<9h/20\) uses \(s=9/11\), and all remaining retained walks start below \((N+O_d((5/2)^h))(2/5^{9/20})^h\) by the same affine estimate, including negative offsets. The tail and contraction bases are strictly below one, and \((5/2)^h/N\le(5/512)^h\) in this range. All cycle vertices are deep. Deleting one arrow per cycle costs at most this many in domination, and away from deep vertices the greedy selection indicator in the cut forest depends only on the inverse tree through depth \(h\) and the sink bit. Indeed deletion affects only a cycle vertex and vertices reachable forward from it.

**[P]** Here is a finite rational rule. Sample \(u\) uniformly in \((0,1]\), \(z\) uniformly modulo \(a^h\), and an independent fair bit \(p\). Grow the inverse tree through depth \(h\) using
\[
 (2u,2z)\quad(2u\le1),\qquad
 (2u/a,(2z-1)/a)\quad(2z\equiv1\bmod a).
\]
One digit of precision may be discarded at each step. Use the sink bit \(p=1,\ u>2/a\). Allow any of the three greedy states at depth \(h\), propagate sets of possible states and average the minimum and maximum selection indicators at the root, including the waiting-root rule. Denote the two rationals by \(L_h,U_h\). The integrals are finite sums over breakpoints \(a^i/2^j\in(0,1]\) for \(0\le i\le j\le h\), plus \(2/a\).

**[P]** For actual root \(y\), use \(u=y/N,\ z=y/d\bmod a^h,\ p=y\bmod2\). The congruences are exact. After \(j\) inverse steps with \(i\) odd choices the label is \(2^jy/a^i+O_d(2^j)\) by iteration. Thus the box tests agree outside \(O_d((h+1)^2a^h)\) roots, accounting also for the lower endpoint and the sink threshold. On each interval the \(2a^h\) residue classes each have rounding error at most one. The same estimates test mere existence of a depth-\(h\) walk, so at fixed \(h\), passing to the limit in the deep bound gives \(U_h-L_h=O(\rho^h)\). Increasing depth only narrows the brackets under the natural coupling. Hence they converge to a common computable value \(\Gamma_a\). For \(h=\lfloor(\log_2 N)/8\rfloor\), the total error \(O_{a,d}(N\rho^h+(h+1)^2a^h)\) is a power saving. This proof uses the inverse geometry without assuming independence between statuses at distinct children.

**[C]** Direct integer interval summation in *trees/density.c* separates the multipliers. Both numerator endpoints share the displayed denominator, using mesh \(1/(a2^h)\).

| \(a\) | \(h\) | lower | upper | denominator |
|---:|---:|---:|---:|---:|
| 3 | 11 | 936159444 | 963973224 | 2176782336 |
| 5 | 8 | 482756250 | 537300000 | 1000000000 |

#### Exact disconnected burning

**[P]** In \(k\) rounds the ignitions give balls of radii \(k-1,\ldots,0\). Conversely any cover by such balls burns the graph in at most \(k\) rounds. If a planned center is already burning, its eventual ball is contained in an earlier fire's reach, so ignite any still-unburned vertex instead. No fire moves between components. Consequently \(b\ge c\), with equality precisely when component radii in increasing order indexed from zero satisfy \(r_i\le i\). Indeed one ignition per component is then necessary, and assignment of the available radii by sorted order is optimal by swapping inversions.

**[P][C] Theorem.** For every \(N\ge1\), with \(c=c(G_N)\) counting all components including possible unknown cycles,
\[
 b(G_N)=c+\mathbf1_{\{N\in B\}},\quad
 B=\{2,5,6,20,56\}\cup[8,18]\cup[26,42]\cup[44,48]\cup[50,54],
\]
where the intervals contain integers only.

**[P] Proof for \(N\ge2048\).** There are at least \(N/6-1\) sinks, the odd integers in \(((2N-1)/3,N]\). Among these at least \(N/9-2\) are isolated since residues \(1,3\bmod6\) admit no odd preimage and doubling exits. In any of the rooted spanning trees a diameter path consists of at most two simple directed segments. Let \(t\) be its edge length and \(K\) its count of odd sources. After the first odd step in each segment no multiple of 3 appears. Except for at most one last source per segment, two steps fit. Thus apart from at most four exceptions, odd sources are 3-units and are either \(1\bmod4\) below \(2N/3\), or \(3\bmod4\) below \(4N/9\) since the next step is again odd. Each condition uses two classes modulo 12, giving
\[
 K\le 5N/27+8.
\]
Telescoping logarithms along the two segments, using distinct sources, \(\log_2 3<8/5\) and \(\ln 2>2/3\) (integrate the tangent line to \(1/x\) at \(3/2\) on \([1,2]\)), gives
\[
 t\le K\log_2 3+2\log_2 N+\frac{1+\ln N}{3\ln2}
 <8N/27+14+\tfrac52\log_2 N .
\]
A tree of diameter \(t\) has radius \(\lceil t/2\rceil\). Indeed project a vertex onto a diameter path, where its off-path distance cannot exceed the shorter distance to an endpoint. A central vertex realizes the bound, and the endpoints force it. Adding back any deleted edge can only reduce radius. Thus each component has radius at most \(4N/27+8+\tfrac54\log_2 N\le N/6-5\le c-4\), by substitution at 2048 and monotonicity of the difference. This handles the four largest radii. The fifth largest and smaller are at most \(N/10\), since radius \(r\) needs at least \(2r\) vertices by the same spanning-tree argument. Positive radii have sorted indices at least the isolate count, which exceeds \(N/10\). This proves equality.

**[C] Proof for \(1\le N<2048\).** The exhaustive integer check *trees/full.c* deletes the outgoing arrow of 1, verifies that the rooted traversal reaches all \(N\) vertices, and computes diameters as the maximum of the two child diameters and the sum of the two descending arm lengths. The sorted test fails exactly on \(B\). On each failure the program verifies a \(c+1\) cover by testing two balls in one component using all-pairs integer distances and fitting the remaining single-ball radii by sorted order. This yields both inequalities independently of unverified trajectories beyond the box.

#### Height and burning inside one component

**[P] A disjoint path bound.** Put \(\alpha=\log_a 2\), \(\eta=H_2(\alpha)\), where \(H_2\) is binary entropy in bits. For either multiplier \(a=3,5\) above, a family of \(m\) simple directed segments with distinct sources and total edge length \(t\) satisfies
\[
 t=O_{a,d}\big(N^\eta/\sqrt{\log N}+m\log^2 N\big).
\]
Indeed, if \(K\) counts odd sources, logarithmic telescoping gives \(K-\alpha t=O_{a,d}(m\log N)\), using \(|\log(1+d/(ax))|\ll_{a,d}1/x\). Put \(L=\lceil\log_2 N\rceil\) for \(N\ge2\). Slide a length-\(L\) parity window along each segment. The windows are all distinct by the parity bijection. Their count \(W\) differs from \(t\) by \(O(mL)\), and \(\sum_w(K_w-\alpha L)=O_{a,d}(mL^2)\), since deleting boundary contributions costs \(O(L^2)\) per segment. With \(\varepsilon=\operatorname{sgn}(\alpha-1/2)\),
\[
 W\le O_{a,d}(mL^2)+
 \sum_{j=0}^L {L\choose j}\big(1+\varepsilon(j-\alpha L)\big)_+
 =O_{a,d}(mL^2+2^{\eta L}/\sqrt L).
\]
For the last estimate, from the first contributing index nearest the center the successive binomial coefficients toward the tail decrease with ratio bounded away from one for large \(L\). The linear weight is summable against this geometric decay. The first coefficient at \(j=\alpha L+O(1)\) is \(O(2^{\eta L}/\sqrt L)\). In the binomial distribution with parameter \(\alpha\), the next \(\lfloor\sqrt L\rfloor\) probabilities have ratios \(1+O(L^{-1/2})\) and so are each comparable to the first, whose probability is therefore \(O(L^{-1/2})\). Dividing out the Bernoulli weights gives the estimate.

**[P]** In particular for the original map
\[
 H\ll N^\eta/\sqrt{\log N},\qquad
 b_1\ll N^{\eta/2}/(\log N)^{1/4}.
\]
For the second bound, in the rooted tree greedily pick vertices pairwise at distance \(>2r\) until maximal. If their number is \(\le r\), balls of radius \(2r\) cover, giving \(b_1\le3r\). Otherwise at least \(r\) of them have depth at least \(r\) because at most one can be shallower. The first \(r\) steps toward the root are disjoint across them, forcing \(r^2\ll N^\eta/\sqrt{\log N}+r\log^2 N\). Choosing \(r\) just above a sufficiently large constant times \(N^{\eta/2}/(\log N)^{1/4}\) precludes this case. Also \(b_1^2\ge H_1+1\), since a ball of radius \(j\) meets a longest root path in at most \(2j+1\) vertices.

**[P]** These path bounds survive \(O(\log N)\) edited arrows by splitting the family at edited sources, introducing \(O(\log N)\) extra segments and restoring the removed edges in the length count. In particular \(b=c\) eventually for all the stated integer controls with such edits. The unedited graphs have a positive proportion of isolated vertices, since odd \(x>2N/a+O_d(1)\) with \(2x\not\equiv d\bmod a\) and \(x>N/2\) suffice. Each edit affects at most three vertices' isolation. Component radii are \(o(N)\) by the path bound on spanning trees, so the sorted criterion applies. The special small set \(B\) was proved only for the original map.

**[P] Elementary lower bound.** The binary subdivision above already implies \(b_1\gg\log N\) without inverse-count inputs. Indeed take one bottom vertex below each of the \(2^j\) prefixes at split depth \(j=\lceil 2\log_2 h\rceil\) of a height-\(h\) subdivision. Distances exceed \(2(h-j)\), so \(h-j\) ignitions cannot cover them for large \(h\).

**[R] Stronger input (D19).** [Dossier #19](extremal-trees-sumsets-and-quadratic-countermodels.md), §3.3, root-uniform homogeneous blocks. For \(0<p<p_c\) with \(H_2(p_c)=p_c\log_2 3\), every 3-unit has at least \(D\) length-\(\ell\) inverse paths to units with exactly \(v\) odd steps, where \(v/\ell\) may be made arbitrarily close to \(p\) and \((\log_2 D)/\ell\ge H_2(p)-p\log_2 3-o(1)\). Here \(p_c\) denotes the positive solution, and the same \((\ell,v,D)\) work at every unit. This cited block input is stronger than knowing the cardinality exponent at tilt one.

**[P, R: D19] Corollary (conditional on (D19)).** Numerically \(p_c=0.60908977\ldots\) and \(1/(1-p_c\log_2 3)=28.8887\ldots\). Because \(H_1\) is at most the largest shortcut stopping time among \(n\le N\), the height clause below asserts that this maximum is at least \((28.8887-o(1))\log_2 N=(41.6776-o(1))\ln N\). This is a strong statement, and it rests entirely on (D19).
\[
 |G_N^{(1)}|=N^{1-o(1)},\qquad \gamma_1=N^{1-o(1)},\qquad
 \liminf_{N\to\infty}\frac{b_1}{\log_2 N}
 \ \ge\ \frac{1}{1-p_c\log_2 3}.
\]
Start at 4 and iterate \(D\ge2\) chosen paths at every block. Each congruence-admissible inverse is positive on the integers since \((2x-1)/3\), when integral, is positive. No path returns to 4, so prefixes define a genuine tree with no identification after splitting. Fix a block, with \(W=2^\ell/3^v>1\) since \(p_c<\log_3 2\) by strict entropy loss there. Each full block ends at most at \(W\) times the entering label, and partial blocks increase by at most \(2^\ell\). Thus \(h=\lfloor\log_W(N/(4\cdot2^\ell))\rfloor\) levels of blocks fit. At \(p=1/2\), \(\log_W D\) approaches one, so counting \(D^h\) leaves proves the order exponent. Degree at most three gives \(\gamma_1\ge |G_N^{(1)}|/4\). For the burning bound take \(j=\lceil2\log_D h\rceil\) and one leaf per depth-\(j\) block prefix. Pairwise distances exceed \(2(h-j)\ell\), so for large \(h\) even \((h-j)\ell\) ignitions are insufficient. First send \(N\) to infinity at fixed block, then approximate \(p\) arbitrarily well and let \(p\uparrow p_c\). The same lower coefficient holds for \(H_1\), since \(H_1\ge h\ell\).

#### Exact one-tree burning recurrence and finite checks

**[P]** For a subtree with a given set of available radii, maximize the following integer state allowing unused radii. If fully covered, record the largest residual radius reaching its root. Otherwise record \(-1-d\), where \(d\) is the greatest depth still uncovered. In the latter case every internal fire reaches the root with residual strictly less than \(d\), since otherwise no such vertex would be uncovered. A future external fire covering that depth subsumes all outward effects of these internal fires. Thus on moving a child up an edge subtract one from its state, and at a common root combine two states by
\[
 J(v,w)=
 \begin{cases}\max(v,w)&v+w\ge-1,\\
 \min(v,w)&v+w<-1.
 \end{cases}
\]
Two negative states leave the larger uncovered depth. Opposite signs resolve by whether the nonnegative reach covers that depth. Both nonnegative states give the greater reach. The operation is monotone in each argument and order of combination is immaterial, since all that matters is the greatest reach versus the greatest outstanding depth. Include \(-1\) for the root itself, and optionally combine with a radius placed there. Maximize over disjoint allocations. At the tree root, state \(\ge0\) with radii \(0,\ldots,k-1\) tests \(b_1\le k\).

**[P]** The faster implementation keeps only nondominated pairs of required radii and achieved state. Any requirement may be increased or supplemented. For colliding requirements one may take the least distinct sorted assignment by moving each duplicate to the first free larger integer. This gives the coordinatewise least sorted majorant since the \(i\)-th assignment in increasing order must be at least its request and one more than the preceding assignment. Higher masks are generated by shifting a set bit into a vacant next position or introducing bit zero, which realizes all allowed upgrades by moving the largest requirements first. A singleton radius at least the subtree height dominates any assignment using it as largest radius. At the root of a subtree multiple centers coincide harmlessly, with only their largest radius needed.

**[P]** For independent verification fix a deepest uncovered vertex and branch on the radius \(r\) used there. Its center can be the ancestor \(r\) steps up (or the root if closer). Indeed every remaining descendant of that ancestor has distance at most \(r\) from it, and any path from a feasible center to an outside vertex passes through the ancestor. Remove the ball and recurse. A set of more remaining vertices than remaining balls, mutually farther apart than twice the largest remaining radius, certifies failure. For larger instances replacing every radius by the maximum gives a necessary test with no branching, and processing the actual radii in decreasing order gives a sufficient test.

**[C]** The traversal checks that every vertex is reached from the sinks and 1 in each listed box. *trees/fast.c* tests both consecutive decision thresholds for every exact \(b_1\), *trees/burn.c* checks the uncompressed recurrence through \(N=2048\), and *trees/trees.c* independently branches through 512. Bracket entries are certified ranges. The full-graph \(b\) uses the theorem above.

| \(N\) | \(H\) | \(S\) | \(\gamma\) | \(b\) | vertices at 1 | \(H_1\) | \(S_1\) | \(\gamma_1\) | \(b_1\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|8|6|1|4|3|7|6|1|3|3|
|16|7|2|8|5|10|7|2|4|3|
|32|14|2|13|7|24|14|2|8|5|
|64|18|3|30|12|41|18|3|16|6|
|128|23|3|56|22|83|23|3|29|8|
|256|25|3|112|44|138|25|3|47|9|
|512|33|4|222|86|264|33|4|90|12|
|1024|51|4|445|172|440|37|4|153|14|
|2048|55|5|886|342|810|46|5|272|17|
|4096|76|5|1779|684|1600|63|5|546|21|
|8192|109|7|3556|1366|5090|109|7|1741|[26,38]|
|16384|122|7|7112|2732|9802|122|7|3348|[31,45]|
|32768|126|7|14216|5462|19437|126|7|6645|[39,54]|
|65536|141|8|28426|10924|38591|141|8|13175|[46,63]|
|262144|187|9|113742|43692|156085|187|9|53324|[64,87]|

**[H]** The leading asymptotics of \(H_1,b_1\) and the sharp rank coefficient remain open.

### A box correction for the component of 1 [P, R]

For \(3x+1\) one can sharpen the size exponents above to limits. The issue is that paths to 1 may leave the box. Let \(u\) be uniform on \((0,1]\), \(Z\) independently uniform on the ternary integers (all finite residues uniform), and independently let \(S_j\) here count ones in \(j\) fair bits, \(S_0=0\). Put
\[
 W=\sup_{j\ge0}3^{S_j}/2^j .
\]
It is finite almost surely since for sufficiently small \(s>0\), \(\rho=(1+3^s)/2^{1+s}<1\) by differentiation at zero and the sum of expected \(s\)-powers is finite. Write \(g(u,Z)\) for the limiting selection bit in the domination calculation of §10, now with the sink flag forced off. The inverse tree is almost surely finite by the deep bound there. Then
\[
 \frac{|G_N^{(1)}|}{N}\longrightarrow p\,\mathbb E W^{-1},\qquad
 \frac{\gamma_1}{N}\longrightarrow p\,\mathbb E[1_{uW\le1}\,g(u,Z)] .
                                                                    \tag{13a}
\]
Both are strictly positive, the second by the closed-neighborhood bound using degree three. Thus the ratio of domination to component size has a limit independent of the unknown \(p\).

**[P] Uniform control of late exits.** Let \(L=\log_2 N\), and let \(e_N(y)\) indicate that \(y\) hits 1 but exceeds \(N\) before hitting, counting the initial state. Set
\(A_N(h)=2^{-h}\sum_{y\le2^h}e_N(y)\).
For some \(s>0\),
\[
         A_N(h)\ \le\ o_{N\to\infty}(1)+C2^{-s(L-h)},\qquad 0\le h\le L, \tag{13b}
\]
with uniform little-oh. To prove this, let \(K_0\) be \(K\) without clock translations. For \(0\le h\le L\) the residual \(R_N=A_N-K_0A_N\) satisfies
\[
 |R_N(h)|\ll_D (1+h)^{-D}+2^{-s(L-h)} .
\]
Indeed repeat §3 on odd starts with terminal label \(e_N\). It propagates exactly until the first exit or hit. In \(3b\) shortcuts with \(b=\lfloor h/20\rfloor\), the affine additions are \(O((3/2)^{3b})\le N/2\) for large \(h\). Exit therefore requires a prefix multiplier exceeding \(2^{L-h-1}\). The fair probability is \(O(2^{-s(L-h)})\) by summing the \(s\)-moments just computed. Conditioning on an initial odd bit costs at most two, and replacing fair words by integers costs \(O(2^{3b-h})\). The same proof applies to the shortened expansion in \(K_0\) with starting log size at most \(h+1\). Small \(h\) or \(L-h\le1\) needs only boundedness. Summing over initial halvings is valid for \(h\le L-1\) since they cannot leave the box.

**[P]** For all real \(h\), \(R_N(h)\) vanishes below \(1-\lambda\), is bounded by 2, and is eventually zero on each fixed compact interval since each finite collection of successful paths is bounded. Thus for \(h\ge1-\lambda\),
\[
 |R_N(h)|\le r_N(h)+C 2^{s(h-L)}
\]
where \(\sum_{j\ge-1}\sup_{[j,j+1]} r_N\to0\). Take the positive part after subtraction of the exponential, and apply dominated convergence with \(D=3\). Iterate as in (3). The \(r_N\) terms cost \(o(1)\) uniformly by the renewal unit-interval bound. The exponential terms cost at most \(C2^{s(h-L)}\sum_{k\ge0}(\mathbb E 2^{s(\lambda-G)})^k\), where \(G\) is one geometric gap. Decrease \(s>0\) if necessary so this expectation is less than one by \(\mathbb E G=2\). This proves (13b).

**[P]** We now show that exits occurring only after a growing initial word have vanishing mass among all starts that hit 1. First discard initial halving counts exceeding a fixed \(I\), at cost \(\le 2^{-I}\). For each remaining \(i\) follow the odd part for \(b\) odd returns with \(b\) fixed as \(N\to\infty\). Discard untypically small or large gap totals \(s'\notin[(2-\delta/2)b,(2+\delta/2)b]\) with limiting cost exponentially small in \(b\). An exit still to come on a successful path requires the terminal \(e_N\) to be 1, unless the hit already occurred, which costs \(o_N(1)\) for a bounded prefix. Use the exact interval expansion in §3.2 at \(h=L-i\), with rounding cost \(o_N(1)\) at fixed \(b\). Randomize the high digits down to a fixed precision \(J\le b\), retaining the total. This costs \(O_D(\sum_{l>J} l^{-D})\) by §3.1. Indeed after each removal the remaining residue is that of the shorter prefix and the omitted gaps add an independent sum to its clock, a convolution contracting total variation. The cutoff on totals can be applied **after** this comparison. In a retained residue the normalized \(e_N\) sum is bounded above by
\[
 3^J A_N(L-i+\lambda b-s')\le3^J(o_N(1)+ C2^{-s\delta b/2})
\]
by dropping both residue and oddness restrictions. First take \(N\to\infty\), then \(b\to\infty\), then \(J\to\infty\) and \(I\to\infty\). This proves the tail assertion since these prefixes take at most \(I+3b\) shortcuts.

**[P, R] Completion.** For a fixed shortcut horizon \(j\) the no-exit test is \(u\max_{i\le j}3^{S_i}/2^i\le1\) up to \(O_j(1)\) integer endpoints by the affine formula. Under uniform starts the binary word, scaled location and any fixed ternary residue converge jointly to the independent variables above by the parity bijection and CRT. Restricting to \(B\) multiplies this law by \(p\) by the progression result of §2 and interval subtraction. A premature hit does not cause a later exit from the cycle for \(N\ge2\). The late-exit estimate proves the first limit by sending \(j\) to infinity. In the component of 1 every in-box incoming child belongs to the component. Apart from its single root adjustment and the negligible deep set, the selection bit thus equals the same truncated inverse-tree test as on the whole graph with the sink flag off. This is a finite union of interval and congruence tests at each fixed depth. Apply the joint law just proved, then let the depth grow using the deep bound. This proves the second limit.

**[C] Box and residual check.** For \(N=2^j\) the columns below give \(N\), the clipped component size, the number of starts whose **first** exit before 1 is later than \(j\), \(3N\|R(j)\|_1\) for the joint clock array, and
\[
 \sum_{w\in\{0,1\}^j}\left\lfloor\frac{2^{32}}{\max_{0\le i\le j}3^{S_i(w)}/2^i}\right\rfloor .
\]
The latter divided by \(2^{32}N\) gives the finite fair-word inverse-peak expectation to within \(2^{-32}\) from below. The omitted infinite supremum can only lower that expectation. No extrapolation of either column is needed for (13a). The C program stores times, odd counts and path maxima by first descent for all \(n\le3N/2\), checking every start. In the residual numerator each start through \(N\) contributes 3, and each through \(\lfloor 3N/2^g\rfloor\) contributes \(-1\) at its translated index. The signed total is 2 since \(3N\) has two set bits. The finite peak products fit in 64 bits by \(6^{22}<2^{64}\).

~~~text
256 138 36 258 730928675980
1024 440 225 586 2854418578942
4096 1600 1017 1310 11232348474421
16384 9802 506 2726 44381990112915
65536 38591 2333 5744 175811821435508
262144 156085 6315 12898 697278933915594
1048576 624808 20515 25062 2771877969724003
4194304 2496072 72198 48816 11030725770066108
~~~

# Part III · Controls, falsification and remaining gaps

## 11. What survives changing the map

### 11.1. Constant signs, offsets, and an escaping map with the same fine structure

**[P, R]** Equations (1)–(8) apply without sign change in the Gaussian parameters to each of the three known representative basins for \(3x-1\), and to targets 1 and 187 for \(3x+5\). The latter target is a 3-unit. The fixed-time descent densities are also identical for all three tripling rules, since the slopes and parity bijections agree. The negative sign and the shifted map already dispose of any attempted uniqueness inference.

**[P, R, C] Strong sparse counterexample.** Choose a large odd \(x_0\). At each \(x_i\) use \(d_i=1\) for \(x_i\equiv3\bmod4\) and \(7\) otherwise, and let \(x_{i+1}=(3x_i+d_i)/2\). Keep the original map elsewhere. Every successor is odd and exceeds \(3x_i/2\). There are \(O(\log(2X))\) edits with a constant independent of \(x_0\). Every finite hit of 1 is an original hit with unchanged clocks, since meeting the ray precludes it. For each fixed \(h\) the count arrays agree with the originals once \(x_0\) exceeds every visited value on the finitely many successful paths in that box. The domination in (1) is uniform in this family by the proof. Dominated convergence in the mass formula gives \(p_{\rm edit}\to p\) as \(x_0\to\infty\), with \(p>0\) by (D7). Hence for sufficiently large starts all three sharp equivalents with their own positive constants, uniform modular laws, the same gap in angular support, nonconstant profiles, the fine variation obstruction and (9) hold **with a genuine escaping orbit**. For fixed clock, the profiles even converge uniformly to the original. Indeed the residuals converge in integrated \(\ell^1\), so the profiles converge in \(L^1\). The functions \(2^xP(x)\) are nondecreasing. Convergence in \(L^1\) to a continuous limit for monotone functions implies uniform convergence on interior compact intervals by bracketing between neighboring interval averages. Use periodicity to include endpoints.

**[P]** Conversely editing just \(d(5)=d(11)=7\) creates the shortcut cycle \(5,11,20,10\). Quantitative conclusions about an unrestricted bounded-offset map require care. Even the first-return gap process can fail, as choosing the odd-preserving offset at **every** odd \(x>1\) sends every such odd to infinity. With 1 left unchanged only powers of two hit 1, so \(\mathcal M_T=\mathcal M_C=1\), \(\mathcal M_O=\lfloor\log_2 X\rfloor+1\), and the conditional odd clock is concentrated at zero. The two advancing clocks are uniform conditionally by counting exponents. The graph bounds still apply.

### 11.2. Quintic growth

**[P]** On \(5x+1\), the first-drop recurrence of §1 with 5 substituted for 3 still counts each finite coefficient crossing in density. There is now a positive surviving probability in the independent infinite word model. Indeed the log multiplier has positive mean, so with a small negative exponential tilt the product of the tilted factors is a nonnegative supermartingale. After a long run of odd bits the probability of ever falling below 1 in multiplier is at most the negative power of the accumulated multiplier by stopping. This argument by itself gives no positive density of infinite integer trajectories. For starts in \([1,X]\) the first \(l=\lfloor\log_2 X\rfloor\) tests have each word at most twice. Outside \(o(X)\) exceptions the odd count is \(l/2+o(l)\), by the binomial tail, and \(n\ge X^{1-o(1)}\) (take slack \(l^{-1/4}\) in the exponents). Therefore \(T^l(n)\ge X^{(\log_2 5)/2-o(1)}\). A hit before \(l\) would have stayed in the bounded cycle of 1. Since subsequent steps decrease size by at most a factor of two, almost all finite hits, with exceptions measured against **all** starts, have \(T_*\ge(1+\tfrac12\log_2 5-o(1))\log_2 X\). Both the negative-drift iteration and the spare digit length \(j<0.85n\) of §3 fail for this multiplier.

**[P, R]** A quantitative opposite bound for the quintic is available in **each joint residue class**. For \(0<u<1/\log_2 5\) with \(H_2(u)>u\log_2 5\), put
\[
 \kappa(u)=\frac{H_2(u)-u\log_2 5}{1-u\log_2 5}.
\]
There is a single joint fiber of size \(\ge X^{\kappa(u)-o(1)}\) in every prescribed pair of residues modulo a fixed \(q\). Use [R] the homogeneous blocks of [Dossier #19](extremal-trees-sumsets-and-quadratic-countermodels.md) §3.3 (D19), now at prime 5, just as in §10. From 16, which feeds into the cycle through 1 and is outside it, iterate a fixed block of length \(\ell\), with \(v/\ell\) near \(u\), branching at least \(D\) on every unit and \((\log_2 D)/\ell\) approaching the numerator from below. The integer inverse odd step is positive whenever integral. All block-end labels after \(k\) blocks are at most \(16(2^\ell/5^v)^k\), have identical clocks, and are distinct by deterministic forward paths. To correct the odd count append fewer than \(q\) inverse odd steps, before each doubling a common number of times so that \(2^{g}y\equiv 6\bmod25\) for the current label \(y\), \(1\le g\le20\). This uses \(2^{10}\equiv-1\), \(2^4\not\equiv1\bmod25\), so 2 has order 20. One such operation produces the unit \((2^g y-1)/5\). Choose the largest common residue group at each stage, losing a factor at most 20 per stage. Finally use fewer than \(q\) doublings to correct shortcut time. These bounded losses and size factors are absorbed by leaving a constant multiplicative reserve in \(X\) and then improving the fixed block. This proves the assertion in the logarithmic exponent sense. In particular it lower-bounds all three maxima and its square lower-bounds their energies. [H] This leaves the upper order and limiting relative frequencies on the quintic basin unresolved.

### 11.3. Polynomial arithmetic

**[P, C]** Use the coefficient convention of §9 and write \(z\) for the polynomial variable. For fixed mask \(b\in\{1,13,31,35\}\) put \(d=\deg b\). A degree \(D>d\) loses exactly one degree at an even step, none at an odd step. On consecutive odd steps \(x+b\) is multiplied by \((1+z)/z\), so a run starting at this degree has length at most \(D\) by the \(z\)-valuation. Thus degree reaches \(d\) in \(O((D+1)^2)\) steps. The box through \(d\) is invariant. Both \(z\) and \(1+z\) are units modulo the indicated nonconstant masks, so \(\gcd(x,b)\) is preserved. Direct iteration in the finite boxes in the replay shows that exactly the units hit 1. The complete degree \(D\ge d\) hit counts are therefore \(2^D\) times respectively \(1,7/8,15/16,21/32\), by division with remainder (13 and 31 are irreducible, 35 is the polynomial product of 7 and 13, or count units directly). For mask 1 the degree argument ends at the unique nonzero constant. No nonzero source maps to zero since \(1+z\) does not divide these offsets.

**[P]** For all four masks this proves \(\mathcal M\gg X/(\log X)^2\), \(E_2\gg X^2/(\log X)^2\) for each clock, by the time bound and Cauchy–Schwarz using the highest complete shell. Also \(T_*-O=D+O_b(1)\) on that shell and every sufficiently high shell, so joint modular uniformity for **all** \(q\) is false. Indeed the bounded terminal box allows at most \(2^{d+1}\) differences at fixed degree. A uniform relative limit on prefixes would imply one on full shells by subtraction, impossible for larger \(q\). For mask 1 the exact identity \(T_*-O=D\) forces standard-clock parity to be degree parity, giving subsequential even proportions \(2/3,1/3\) at the ends of even and odd shells. For 13 and 35, \(1+z=z^5\bmod b\), of the form needed to give \(z^{T_*-5O}\equiv x\bmod b\). The orders of \(z\) are 7 and 21 respectively by direct powering. [H] These statements leave finer marginal asymptotics open.

### 11.4. Independent control runs

**[C]** Each mask row restricts to degree 14 and reports hits, the three maxima in shortcut, odd, standard order, the even standard count, and multiplicities of \(T_*-O-14\). All nonzero masks through degree 14 are checked against the gcd criterion. Integer rows use \(1\le n\le16384\) and a 200-step horizon to 1. Columns give hits, proved repetitions avoiding 1, unresolved starts, maximum shortcut multiplicity among hits, and even shortcut hits. The ray starts at 109. Its first 300 vertices suffice here since the reachable upper bound after 200 steps is \((16384+7)(3/2)^{200}\), less than \(109(3/2)^{300}\). The marked rows give offset, accepted starts and occupied joint cells at six odd returns with total gap at most 16 among 65536 successive odd inputs. Every depth through six is checked using an independent residue recursion and exact binomial multiplicities. Cycle rows give multiplier, offset and the shortcut cycle without its repeated end. Unresolved starts are never counted as escapes.

~~~text
mask 1 16384 M [1521, 1521, 1521] evenC 16384 defects [(0, 16384)]
mask 13 14336 M [1252, 1251, 726] evenC 8704 defects [(-2, 1), (-1, 5631), (0, 8703), (1, 1)]
mask 31 15360 M [1418, 1408, 727] evenC 8081 defects [(-3, 3504), (-2, 3301), (-1, 3773), (0, 4780), (1, 2)]
mask 35 10752 M [969, 1000, 788] evenC 8925 defects [(-4, 3047), (-3, 1823), (-2, 4750), (-1, 4), (0, 1128)]
plus 16384 0 0 368 8133
minus 5346 11038 0 211 2720
offset5 2328 14056 0 83 1143
quintic 346 640 15398 15 174
edit 998 15386 0 51 489
ray 9966 0 6418 356 4976
marked 1 58651 2589
marked -1 58651 2589
marked 5 58651 2589
cycle 3 5 [187, 283, 427, 643, 967, 1453, 2182, 1091, 1639, 2461, 3694, 1847, 2773, 4162, 2081, 3124, 1562, 781, 1174, 587, 883, 1327, 1993, 2992, 1496, 748, 374]
cycle 5 1 [13, 33, 83, 208, 104, 52, 26]
cycle 5 1 [17, 43, 108, 54, 27, 68, 34]
~~~

## 12. Theorem M and elimination filter

**[P]** The soundness test is elementary. A proof using only assertions that still hold after replacing the system by a countermodel, and rules valid in that countermodel, would also prove the conclusion there. Thus one must identify a nontransferring premise. The labels below follow [R] the meta-barrier catalogue (M). This is a classification of the present inferences, without a claim of impossibility for a future argument combining additional data.

| Class | [P] Test of the proposed inference |
|---|---|
| F0 | General piecewise affine dynamics includes the minus cycles. The first-drop law even agrees exactly in density. |
| F1 | The finite parity bijection applies to either sign. The real correction uses positive integers, but only on successful paths. |
| F2 | Sparse edits preserve the distributional mechanism. Section 11.1 gives an escaping family whose profiles tend uniformly to those of the unedited system. A stable strict margin on those profiles cannot prove termination. |
| F3 | Bounded offsets preserve the geometric estimates. Allowing dense changes can destroy the clock laws outright. Sparse changes already defeat a global implication from them. |
| F4 | The local law is a finite-hit subdistribution. Its mass is the essential missing scalar. On the unedited map even a missed start yields a missed 3-unit by following the path until after an odd step, and all its predecessors miss. (D7) positivity then rules out \(p=1\). Thus establishing full mass would suffice, but (1) does not establish it. |
| F5a | The real word identity holds on rational starts with defined parities. The integer interval counting and sieve use integrality. Neither extrapolates to exclude a rational or integer cycle. |
| F5b | No estimate uniform in circuit rank is being inferred from a finite list of words. |
| F6 | The component formula leaves \(Z_N\) intact. Detecting \(Z_N=1\) for every large box would already require an exclusion of all additional cycles. It would still allow escape. |
| F7 | Primitive Fourier cancellation is used together with prefix injectivity and Parseval in a probability norm. Small spectral gaps of the fusion graph place no pointwise exclusion on a single path. |
| F8 | The prefix stopping threshold in §3 needs \(\log_2 3<2\). For 5 the available digit capacity fails. No independence over different arms is used. |
| F9 | A finite register cannot certify the high lift of an offset. The actual graph does record that lift, but the estimates of (9) discard bounded corrections. |
| F10 | A histogram retains a target and loses attachment information for every missed branch. The ray leaves every successful orbit unchanged on the surviving set. Exact path recursions retain more information but require the entire finite input. |
| F-REC | Joint time and odd count on one orbit are retained together. No product approximation of the ternary records of two proportional starts occurs. Squaring counts uses independent sampling of the two starts. |
| F-LOC | Canonical crossings and the spectral comparison are global. Local tree information does suffice for the leading domination constant. Neither route distinguishes all the tripling controls. |
| F11-NF | The real order, integer interval widths and coefficient carries are extra structure beyond two prime norms in a ring. The method makes no conclusion for arbitrary norm-\((2,3)\) rings. It already fails as a proof of termination over ordinary positive integers with the changed offsets. |

**[P]** The decisive distinction about F4 is direction. If \(p=1\) and \(x\) misses 1, then every forward iterate misses 1. There is a first odd input after a finite halving chain and its successor is prime to 3. Further halving if needed gives an odd 3-unit with a positive-density predecessor set, disjoint from the basin of 1 because 1 is periodic. This is the contradiction. Conversely full convergence trivially gives \(p=1\). This observation is used only to delimit what remains.

### Elimination and open-gap ledger

| Proposal | Status and decisive check |
|---|---|
| Doubling forces uniformity | [P] Rejected alone by the geometric example. Balanced shift comparison plus both dilations works, as does the joint renewal proof. |
| A persistent rational bias in any fixed clock modulus on the positive basin | [P, R] Excluded. The irrational real phase yields finite resonances, not a limiting rational bias. |
| A plain Gaussian local law on that basin | [P, R, C] Excluded in all three clocks by the proper support arc. The weak Gaussian and the modulated local law survive. |
| Super-Gaussian-order spikes | [P, R] Excluded by (5)–(8), even for sparse edits. Relative to a flat profile the constant does increase in the positive case. |
| Expansion after adding the odd edges | [P] Excluded uniformly by (9). The orders depend on two different approximation minima. A popcount threshold misses downward jumps from long carries, and misses the much smaller angular separators already present for doubling. |
| Read off convergence from separators, spine or burning | [P] Rejected by the minus and sparse controls. The linear part of the number of components mainly counts exits. Burning eventually returns that very component count. |
| Promote an engine against a hypothetical exceptional orbit | [P] Rejected. A ray need not violate any of the proved scaling laws. There is no positive contradiction margin to formalize. |

**[H] Open gaps, in order of relevance to the frozen question.**

1. Determine the mass \(p\) at the positive target. Neither a Gaussian scale nor a modular cancellation estimate fixes the integral of the signed forcing. Establishing the full mass would close the pointwise gap by the positivity implication, with no analogous conclusion for just one basin of the minus control.
2. Determine whether the defect phase measure has a density, and obtain effective profile approximations. Atomlessness and exact integral expressions do not supply numerical asymptotic constants or a rate uniform in growing moduli. The quintic and carry-free bounds of §11 leave unresolved marginal questions there.
3. Find the worst-case leading diameter coefficient for full fusion, the order of the unrestricted crossing count at scales with exceptional approximations, and asymptotic equivalents for the one-component invariants beyond the bounds in §10. The finite tables certify individual boxes, with intervals explicitly shown where the one-tree burning optimum was not computed.

## 13. Reproduction and dependency notes

**[C]** The Stage-1 bundle consists of the following:
- C programs for the clock census, the low table and the 32 sharded middle-range bridge certificates;
- the integer spectral verifier with its twenty witness files (permutations, shifts, error bounds, integer coordinates) and an independent rational Python checker;
- the spine and carry-free layout programs;
- the tree, burning and domination-density programs;
- the sharded diameter program with the potential and packet checks;
- the box and renewal residual program, and the angular-profile script.

One shell driver dispatches every compiler invocation, compiled program and Python program as a separate job under `ulimit -v 240000` and `timeout 12s`. Its output is compared byte-for-byte with the tables printed here. No build of the proof library is involved. The replay expects Linux, a GNU-compatible C compiler with 128-bit integers, Bash, standard Unix utilities and Python 3 with modular inverses. The spectral witnesses are inputs, including permutations. Discarding their proposed eigenvalues and recomputing the rational tests, inertia, signs and rank gaps proves the finite results independently of the floating-point proposal stage. Each integer clock shard checks its own path arithmetic, and only the sum of their disjoint coverage is used. Every driver must resolve paths relative to its own directory (E5).

**[R] Source boundaries.** The two online inputs (Tao), (PT) are linked in the dependency map and at their uses in §§2–3. The merger corollary is used only for Theorem 109.1(b), the progression extension, the basin cut and the restriction step of (13a). The joint renewal argument uses Tao's white-point bound. The unedited positivity input is (D7), quoted in §4.1. (D19) supplies only the homogeneous-block enhancements marked in §§10–11. The marginal CLT of Dossier #20 is background; it does not supply (1) or the local conclusion. All other external characterizations are methodological context.

## 14. Errata absorbed (Stage-2 referee)

- **E1** (repairable) The dependence of every nonconstancy and positivity conclusion on `p > 0`, hence on (D7), is now explicit in the dependency map, the abstract, §4.1, §4.4 and §11.1. If `p = 0` then `P ≡ 0`.
- **E2** (repairable) The §10 height and burning consequences are restated as a corollary conditional on (D19). The coefficient `1/(1 − p_c log_2 3) = 28.889…` is recorded, together with its reading as a stopping-time lower bound of `41.678… · ln N` shortcut steps.
- **E3** (repairable) Theorem 109.1 is split. Part (a) is the logarithmic edit budget for `d ∈ {−1, 1, 5}`, by renewal, without (PT). Part (b) covers density-zero edits and progressions for unit signs, via (PT). The former sentence claiming that the renewal proof gives the unrestricted result independently overstated (a). The `+5` clause is restricted to (a), because the short proof needs shifts divisible by 5.
- **E4** (repairable) The angular-gap certificate, and therefore the proved nonconstancy of `P`, is scoped to unedited `3n + 1` with target 1 and to hit-preserving sparse edits. No certificate is claimed for `3n − 1` or `3n + 5`.
- **E5** (repairable) Absolute paths are removed from the text. Two Stage-1 drivers changed into a fixed absolute directory; a copied bundle therefore executed in, and overwrote, the original. Drivers must resolve paths relative to themselves. The Stage-1 document check tested only one path prefix; the public text has been checked for all absolute paths.
- **M1** (minor) §2: 5 has clocks `(4,1)`, one odd step, not two.
- **M2** (minor) §1: the support statement is rewritten as "`c_k > 0` iff `⌊βk⌋ > β(k−1)`, with all mass at `s = ⌊βk⌋`".
- **M3** (minor) Abstract: "every modulus" becomes "every modulus `q ≥ 2`".
- **M4** (minor) A local-scope notation note is added for the reused symbols `L, H, h, c, λ, δ`.
- **M5** (minor) Internal labels are replaced by repository-relative links (dependency map, (M)). The reference to an unlinked cycle-counting recurrence is removed, since §5 is self-contained. The author line is removed.
- **M6** (minor) §1 `[C]` records the Stage-2 extension of the enumeration check to `k ≤ 18`.
- **M7** (minor) Ledger: an internal process label in the last-but-one row is removed; the row now reads "Rejected".
- **M8** (minor) The Stage-1 bundle note said no precompiled binaries were needed but shipped binaries. The replay recompiles them, so this is harmless.
- **M9** (minor) §6.3: the basin cut now states that its `o(N)` boundary uses (PT) alone, and that the finite ratio is uninformative.
- **M10** (minor) §13 is rewritten without paths, and §§14–15 are added.

## 15. Stage-2 verification record

**Replay.** The full Stage-1 driver and the document check passed on a copy of the bundle: ten stages in 103 s, every job capped at 12 s and 240000 KiB. The logged certificate values are reproduced:
- weight numerator `454215277559868/2^48`, tail ceiling `10118` millionths;
- middle sieve `65,132,518,146` pruned and `3,576,958,590` remaining starts in `436,704` classes, worst step `569`;
- final bound `164394168223571/257698037760000 < 16/25`.

**Independent referee code** (written without reference to the Stage-1 sources). There are 15 job groups, each at most 12 s and 240000 KiB, about 45 s in total. Together they make about `1.6·10^7` identity checks and about 2,100 table-entry comparisons, plus exhaustive small-`N` sweeps over about 15,000 graph instances, with 0 failures.
- **First descent.** Exact big-integer recurrence to `K = 768`: all 40 interval endpoints for `q = 2,…,6`, the tail constant `14`, the nonzero list through 30, and the support criterion for `2 ≤ k ≤ 768`. Direct dynamics on large lifts match `c_k` for `k ≤ 18`. On the support, `p_k k^{3/2} 2^{k(1−H_2(β))}` lies in `[0.427, 0.834]` for `50 ≤ k ≤ 768`.
- **Census.** A memoized census over four basins reproduces 17 mode rows, 96 modular rows, the boundary table and the restricted windows. Exact rational interval tests reproduce the forced-absent residue sets. The identities at `2n` (`5·10^6` cases) and `4n+1` (`1.25·10^6`), and clock recovery (`10^7` starts), have 0 failures. `max_{n≤10^7} D(n) = 0.22565`.
- **Shell certificate.** An independent implementation of the (D1) grid recurrence reproduces the weight numerator exactly and confirms the tail and the final bound.
- **Graphs.**
  - All-pairs BFS diameters for `N ≤ 16384` (20 values); all 25 attaining pairs, including `N = 65536`.
  - The angular cut table, byte-identical.
  - Lanczos Fiedler values for 12 graphs (`N ≤ 4096`), agreeing with the certified `g/10^{24}` to about 14 digits with residual `≤ 1.3·10^{-12}`.
  - Maximum degree 5.
  - The spine table (20 rows) and the carry-free table (15 rows).
  - For all four maps and `2 ≤ N ≤ 3000`: the explicit `K+ε` page coloring is proper, `(K+1)`-cliques exist exactly at the listed exceptions, and the queue thresholds are 12, 8, 20, 13.
  - The `(3,1)` cut, width and crossing formulas for `2 ≤ N ≤ 3000`, and the unit-edge claims for `2 ≤ N < 160`.
- **Trees.** The tree table (15 rows); exact `b_1` for `N ≤ 256`; the sorted burning criterion fails for `N < 2048` exactly on `B`; the box and residual table (8 rows, signed total 2).
- **Diameter certificates.** Two-prime potentials on 138,667 integral transitions (`|k| ≤ 20000`); both transfer certificates `Av ≤ Bv`; the packet table; all control cycles.
- **Not independently re-run.** These rest on the passing replay: the 3.58·10^9-start middle sieve (contributing at most `4.4·10^{-4}` to the final bound), exact `b_1` for `512 ≤ N ≤ 4096`, the inertia and Fiedler-order certificates with the sweep, sign and separator columns, and the `N = 65536` diameters beyond their attaining pairs.
