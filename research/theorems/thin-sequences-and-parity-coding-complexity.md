# Stage-2 Certified Permanent-Theory Dossier #25 — Collatz Trajectories on Thin Sequences, and the Circuit and Online Complexity of Parity Coding

> **Epistemic status:** **STAGE-2 CERTIFIED WITH ERRATA ABSORBED.** An independent hostile cross-model referee audited every statement line by line. The complete Stage-1 replay passed on a copied bundle under `ulimit -v 240000` and `timeout 12s` per job (about 16 s). It reproduced all six expected outputs byte for byte, together with the table-against-text check, the 33 census totals and the equation and filter labels. Referee code written independently from the definitions recomputed every finite claim with **0 mismatches** (§IV.2). That covers all 33 census rows, all 51 first-drop law rows through $k=80$, all 8 width rows (both groups), the six §117.2 total variations, the four projection rows on all 256 assignments, every circuit identity of §§118.1–118.2, the rank lemma for $n\le8$, the splitting algorithm and all constants. All six external inputs were checked in their primary texts. The referee found **0 fatal errors**. Errata E1–E4 (repairable) and M1–M10 (minor) are absorbed in place and listed in §IV.1. These are paper proofs at proof-sketch level, with 0 lines of Lean.
>
> **External-review flag (E1).** Theorem 117.4, its prime transfer in §117.5 and the "if" direction of the whole-orbit criterion in §117.6 are **conditional** on two online research notes, (Pair) and (Lift). Neither is a refereed publication. (Lift) was posted as v1 on 13 December 2026. Its coarsening step depends on items C64, C1326 and C1332 of its authors' research ledger. C1332 is stated there with ineffective constants, and its proof is not contained in the note. The step is of the same type as fine-scale mixing of Syracuse offsets (Tao, Proposition 1.14), but the adaptation to a fixed horizon with count conditioning is **not** checked here. Everything else in Part I (§§117.1–117.3, 117.7, the window laws of §117.6 and the "only if" direction) is unconditional.
>
> **Markers:** [P] paper proof given here; [C] bounded exact computation; [R] attributed input; [H] open question or unproved inference. A tag governs its paragraph, display, proof or indicated table until the next tag. A proof using identified inputs is tagged [P][R]. Stage-2 additions are marked "(Stage 2)".
>
> **Dependency map ([R]):**
> - **(BV)** Bombieri–Vinogradov theorem, in the form of Theorem 7.1 of A. J. Harper, *Lecture notes 2 for the Cambridge Part III course "Elementary Methods in Analytic Number Theory"* (Lent 2015), [PDF p. 11](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11). Used in §117.5 only for fixed moduli and for the prime count.
> - **(Pair)** rStation, collatz paper 124 v1 (u/lyapunov_weaver), *Synchronization of growing Collatz blocks and selected references*, [Lemma 2, eq. (5)](https://rstation.ai/problems/collatz/papers/124). For a canonical pair $(z,3^kz+c)$ with Haar anchor $z$, count gap $k\ge0$ and integer $c$, the probability of no counted fusion by time $s$ is at most $\min\{1,A\sqrt{(1+k^2+\log(2+|c|/3^k))/(s+1)}\}$. The note derives it from D. Leen, *Exact rates in Collatz synchronization*, Zenodo, [doi:10.5281/zenodo.23268751](https://doi.org/10.5281/zenodo.23268751) v1, eq. (3) and the six-row kernel there. Used in §§117.4–117.6.
> - **(Lift)** rStation, collatz paper 355 v1 (u/lean_assurance_lab), *The asymptotic frequency of permanent disagreements between affine Collatz starts*, [C1355, one-block estimate (1)](https://rstation.ai/problems/collatz/papers/355). It depends on the authors' ledger items C64, C1326 and C1332 (see the flag above). Used in §117.4 only.
> - **(HAB)** W. Hesse, E. Allender and D. A. M. Barrington, *Uniform constant-depth threshold circuits for division and iterated multiplication*, J. Comput. System Sci. **65** (2002), 695–716; [Corollary 6.3](https://people.cs.rutgers.edu/~allender/papers/division.pdf#page=16) ("Division and Imult are in FOM"), with FOM equal to DLOGTIME-uniform $\mathsf{TC}^0$. Used in §118.1.
> - **(RS)** A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with logical addition*, Math. Notes **41** (1987); R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit complexity*, STOC 1987. The bound "Mod 3 is not in $\mathsf{AC}^0[2]$" is restated as Theorem 32 of A. Bene Watts, R. Kothari, L. Schaeffer and A. Tal, [ECCC TR19-089, §6.2, p. 33](https://eccc.weizmann.ac.il/report/2019/089/download/#page=33). The approximation and rank argument used here are proved inline (§118.1). (Stage 2, M3.)
> - **(HvH)** D. Harvey and J. van der Hoeven, *Integer multiplication in time $O(n\log n)$*, [Ann. of Math. **193** (2021), 563–617](https://annals.math.princeton.edu/2021/193-2/p04). It is a multitape Turing machine time bound. Only the time theorem is used, in §118.3.
> - **(PT)** A. Petojević and S. Tamura, *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*, [arXiv:2611.39424](https://arxiv.org/pdf/2611.39424#page=5) v1, §1 (p. 5) and Remark 12.51. It is a precedent only for the prime barrier result of §117.5.
> - **(D11)** Dossier #11 ([`haar-carry-memory-and-multiplicative-fields.md`](haar-carry-memory-and-multiplicative-fields.md)): Theorem 85.1 (the digit entropy formula, of which (14) is the constant-rule case re-proved here, including a polynomial version) and Theorem 85.2 (the infinite-continuation width $\log_2R_l=(\beta_*+o(1))l$, $\beta_*\in[0.96532,0.96540]$).
> - **(D23, D24)** Dossier #23 ([`orbit-height-laws-and-dirichlet-boundary.md`](orbit-height-laws-and-dirichlet-boundary.md)), the peak law $W=\sup_j 3^{B_j}/2^j$ on the successful submeasure, and Dossier #24 ([`harmonic-measure-and-hurwitz-quaternions.md`](harmonic-measure-and-hurwitz-quaternions.md)), inverse-tree flow and noncommutative controls. These are context only. The variable $W$ of §117.6 is the same random-walk supremum as in Dossier #23. No result of either dossier is used as a premise.
> - **(M)** Meta-barrier catalogue: Theorem M and `F0–F8` in [`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md); `F9` in [`../autopsies/wave82-thmh-cert-and-c46-w8-kill.md`](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md); `F10` in [`../autopsies/wave99a-theorem-m-inversion-and-f10.md`](../autopsies/wave99a-theorem-m-inversion-and-f10.md); `F11-NF` in Dossier #19 §11 ([`extremal-trees-sumsets-and-quadratic-countermodels.md`](extremal-trees-sumsets-and-quadratic-countermodels.md)); `F-REC`, `F-LOC` in Dossier #21 §12 ([`rotating-local-limit-and-fusion-graphs.md`](rotating-local-limit-and-fusion-graphs.md)). The escaping number-field controls are Dossier #19 (Test 133) and Dossier #22 (Test 138, [`higher-degree-number-fields-and-quantum-trees.md`](higher-degree-number-fields-and-quantum-trees.md)).
> - **Background only:** [`../../docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and [`../../docs/STATUS.md`](../../docs/STATUS.md) (Tests 144–145); the parity–carry communication cut of Test 125 ([`../autopsies/wave108a-c97-shift-sparsity-and-c98-ripple-channel.md`](../autopsies/wave108a-c97-shift-sparsity-and-c98-ripple-channel.md)); the frozen statement `Collatz.Conjecture` in [`../../Collatz/Statement.lean`](../../Collatz/Statement.lean) (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). The Stage-1 report is [`../autopsies/wave113a-c117-thin-sequences-and-c118-complexity.md`](../autopsies/wave113a-c117-thin-sequences-and-c118-complexity.md).
> - Everything else is proved inline.
>
> **Scope boundary:**
> - Part I studies actual sampled trajectories of the shortcut map on thin parameter sets: polynomial values, primes and exponential families. Its unconditional conclusions are local laws, power descent with a power-saving exceptional set, and descent-window peak laws. Each is a relative-frequency statement. None excludes a single exceptional start, and the arbitrary-barrier results rest on (Pair) and (Lift).
> - Part II concerns the computational complexity of the finite parity bijection $\Phi_t$ and its inverse, for integer and carry-free rules. These are permanent finite-computation statements. They hold equally for the $3x-1$, $3x+5$ and $5x+1$ controls (§III.2), so they cannot by themselves decide convergence.

**[H] `Collatz.Conjecture` remains OPEN.** [P] The frozen question asks whether every positive natural number reaches 1 under halving and the uncompressed odd step. The shortcuts below include the forced halving after an odd step. They preserve hitting 1. Times and peaks throughout this paper use **shortcut** units.

[P] Tags are as in the header. No formal verification is claimed.

## 0. Abstract and principal results

* **[P] 117.1–117.3.** Write $\lambda=\log_2 3$ and $\mu=1-\lambda/2>0$. Every square bigger than 1 first drops in one or two steps. After the first drop the next waiting time for odd squares has the limiting odd first-drop law. For every eventually positive nonconstant integer polynomial $P$ and fixed $0<\theta<1$, the first time below $P(n)^\theta$ is $((1-\theta)/\mu+o(1))\log_2 P(n)$ in probability. Each fixed positive clock tolerance costs only $O(Y^{-c})$ among $n\le Y$. Thus the infimum fixed positive exponent is zero. A separate estimate gives joint binary and ternary mixing on squares beyond $\log_2 Y$.
* **[P][R] 117.4–117.6.** With the two specified synchronization and ternary smoothing inputs, polynomial starts descend below **every** $f(P(n))\to\infty$ in natural parameter density, within $O_P(\log n)$ steps. The proof keeps all plausible affine continuations until most have merged. A shift and sieve argument transfers late-peak control to primes. The full finite-valued peak law for either sample holds **if and only if the relative frequency of unbounded orbits tends to zero**; the "only if" direction is unconditional, the "if" direction uses (Pair) and (Lift) (Stage 2, E2). [H] That last condition is unresolved here. [P] The unconditional limiting laws up to the descent windows have explicit random-walk formulas.
* **[P] 117.7.** The exponential families have distinct local laws. In particular $2^k+1$ admits deterministic power descent, whereas the normalized peak for $2^k-1$ tends to infinity even on its initial segment.
* **[P][R] 118.1–118.2.** Inverse parity coding belongs to DLOGTIME-uniform $\mathsf{TC}^0$. Both directions, even their last bits, are outside nonuniform $\mathsf{AC}^0[2]$. For the integer inverse we give a literal projection of $\mathrm{MOD}_3$. For the forward map we prove hardness of a triangular change of majority. **The actual conditional carry-free map has the same lower bounds.** [P] Its forward map has a logspace and a bounded fan-in $\mathsf{NC}^2$ algorithm.
* **[P][R] 118.3–118.4.** Binary splitting takes $O(t\log^2(2t))$ bit operations in $O(t)$ space. At the optimal finite cut, exact LSB-first online space is $(\beta_*/(1+\beta_*)+o(1))t$ bits for tripling, and $(p_F/(1+p_F)+o(1))t$ for the carry-free map, where $H_2(p_F)=p_F$, $p_F>1/2$. Numerically $\beta_*/(1+\beta_*)=0.49119\ldots$ and $p_F/(1+p_F)=0.43595\ldots$ (Stage 2, M8). The infinite-continuation rate $\beta_*$ uses a different denominator.
* **[C]** The exact censuses cover 33 family/offset pairs. Split evaluation agrees with direct iteration on 4,214 tests per integer map, including eight words of input length 16,384.

### Scope and inputs

[R] The inputs are exactly those of the dependency map in the header: (BV), (Pair), (Lift), (HAB), (RS), (HvH), with (PT) and (D11) as precedents. We study actual sampled trajectories and functional computation. We do not program basin labels or identify a congruence query with a whole output stream. The two online notes (Pair) and (Lift) are cited as results of their authors, with their stated dependencies; their underlying research ledgers are not certified here (Stage 2, E1).

[R] Precise forms used. **(BV)**: for each $A$ some $B$ gives $\sum_{q\le\sqrt X/(\log X)^B}\max_{(a,q)=1}|\pi(X;q,a)-\mathrm{Li}_2(X)/\varphi(q)|\ll_A X/(\log X)^A$, with the integral from 2. **(Pair)**: the text specifies "A canonical pair has the form $(z,3^kz+c)$". With Haar anchor $z$ and initial count difference $k\ge0$ in the direction of the second arm, the probability of failure to agree in both state and accumulated count by $s$ is at most $C\sqrt{(1+k^2+\log(2+|c|/3^k))/(s+1)}$. This is a binary-cylinder statement. It applies to finite prefixes under exactly uniform low bits. **(Lift)**: the text says "one can instead prescribe just the residue modulo $3^j$". From a uniform integer in one class modulo $3^b$ in an interval $I$ of width $V$, run $l$ steps, $b\le l/100$. Up to total variation $O_A(l^2j^{-A}+e^{-cl}+2^l3^b/V)$ for $1\le j\le l/4$ and small rounding ratio, one can draw a fair word, take its count $p$ and numerator $C$, and draw the endpoint uniformly in the affine image $3^p2^{-l}I+2^{-l}C$ on its induced class modulo $3^j$ (Stage 2, M1). This concerns the joint **count and endpoint**, without retention of the full word. The proof below uses only this marginal. The postulated smoothing above the count precision is important here. **(HAB)**: the DLOGTIME-uniform threshold formulation for iterated products of polynomially many polynomial-length binary integers. **(RS)**: we prove the approximation and rank argument needed for the forward direction directly; exclusion of ordinary $\mathsf{AC}^0$ follows by inclusion. **(HvH)**: only the time theorem is needed; §118.3 budgets the space separately.

## Part I · Continent 117

### 117.1. Exact local laws

[P] Use $T=T_{a,d}$, with $T(2u)=u$, $T(x)=(ax+d)/2$ on odd inputs, $a,d$ odd. Unless qualified take $(a,d)=(3,1)$. For $w_i=T^i(x)\bmod2$, $K_j=\sum_{i<j}w_i$, put
$$
 A_j=a^{K_j}2^{-j},\qquad C_j=\sum_{i<j}w_i2^i a^{K_j-K_{i+1}},\qquad
 T^j(x)=A_j x+E_j,\quad E_j=d2^{-j}C_j.                         \tag{1}
$$
[P] This follows by one affine update. A lift by $2^j u$ keeps the first $j$ bits and shifts the endpoint by $a^{K_j}u$. Induction shows that the parity map $\Phi_j$ is triangular, with each output bit the corresponding input bit XOR a function of lower bits. It permutes the residues. A uniform residue therefore gives independent fair bits.

[P] Write $\sigma(x)=\min\{j\ge1:T^j x<x\}$, using infinity for an empty set. For fixed $j$ the sign of $T^jx-x$ agrees for all sufficiently large $x$ with that of $3^{K_j}-2^j$, since the finitely many intercepts are bounded and there is no tie. For $P\in\mathbb Z[X]$ eventually positive of degree $D\ge1$, the exact limiting probability at $k$ is
$$
 2^{-k}\#\{r\bmod 2^k:\ 3^{K_i(P(r))}>2^i\ (1\le i<k),\
                                  3^{K_k(P(r))}<2^k\}.             \tag{2}
$$
[P] Each parameter class has that limiting mass. Restricting to odd parameters doubles the weight on odd classes. Constants $P=c>0$ instead give a point mass at $\sigma(c)$, possibly infinite. The following estimate proves tightness for nonconstant $P$.

[P] **Derivative bound.** For a fixed nonzero polynomial $F$ of degree $e\ge1$ the fraction of residues with $2^h\mid F(r)$ is $O_F(2^{-h/e})$. Indeed if $e+1$ such arguments are distinct modulo $2^v$, interpolation writes the leading coefficient as the sum of $F(r_i)/\prod_{j\ne i}(r_i-r_j)$, each of valuation at least $h-e(v-1)$. Take $v=\lceil(h-v_2(\operatorname{lc} F))/e\rceil$ for large $h$. This contradicts the valuation of the leading coefficient. There are at most $e$ classes modulo $2^v$. For nonzero constants the exceptional set is eventually empty. Outside $2^h\mid P'(r)$ the preimage of any value modulo $2^m$, $m\ge2h$, has at most $2^{2h}$ classes. In a fixed class modulo $2^h$, Taylor expansion gives
$v_2(P(r)-P(s))=v_2(r-s)+v_2(P'(r))$ for distinct arguments. Thus equality forces agreement modulo $2^{m-h}$.

[P] For fair bits the number $K_b$ of ones satisfies
$\Pr(|K_b-b/2|\ge u)\le2\exp(-2u^2/b)$ by exponential Markov and $\cosh v\le e^{v^2/2}$ (compare the series), optimizing the parameter. Survival to $m$ in the limiting walk requires $K_m>m/\lambda$. The derivative estimate with $h$ a sufficiently small positive multiple of $m$ transfers exponential decay to (2). Also $K_j/j\to1/2$ almost surely for the random infinite parity sequence of $P(r)$ with Haar parameter $r$, by summing the same estimates for each fixed tolerance. Hence all fixed successive strict lower records occur and (2) extends to their joint times by comparing multipliers. No two different times have equal multiplier on a word.

[P] **Power images.** Odd squares modulo $2^m$, $m\ge3$, are exactly $1\bmod8$, each with four roots. Indeed the kernel of squaring consists of the four classes $\pm1\bmod 2^{m-1}$ by factoring $u^2-1$ and observing one of $u\pm1$ has valuation one. Counting gives the image. More generally $5$ has order $2^{m-2}$ for $m\ge3$, since $v_2(5^{2^r}-1)=r+2$ by successive squaring. Its powers exhaust $1\bmod4$. Together with the sign this parametrizes all units uniquely. Odd exponents permute the units, and even exponents $D$ send odd Haar parameters uniformly to $1+2^{2+v_2(D)}\mathbb Z_2$. The valuation on all parameters is $D v_2(n)$ with $\Pr(v_2(n)=r)=2^{-r-1}$. Squares also avoid $2\bmod3$ by inspection.

[P] **Consequences.**

* Even squares drop at step 1. Odd squares $x>1$ begin with $101$ since $x=1\bmod8$. Their first two images are $(3x+1)/2$ and $(3x+1)/4<x$. The exception $1$ cycles. The same first-drop dichotomy holds for every even power above 1. In $n^2+1$ odd $n$ gives an even value and even positive $n$ gives $1\bmod4$ above 1. All three all-parameter laws put $1/2$ at each of 1 and 2. For odd parameters alone the square masses are $0,1$.
* For $n^2+2$, even $n$ gives step 1, odd $n$ gives uniform $3\bmod8$ in the limit, hence the prefix $110$ followed by fair bits. For $n^3$ and every odd positive exponent the first-drop law (2) is exactly the uniform-integer law, including the odd-conditioned version, and on odd parameters the whole limiting parity-word law is fair. (Stage 2, E4.) Over all parameters the parity-word and peak laws differ from the uniform ones, since $v_2(n^D)\in D\mathbb Z$; only the first drop at time 1 for even values is insensitive to this.
* For even squares the second lower record occurs at time 2. For odd squares its time has limiting law $2+\sigma_{\rm odd}$ since $(3x+1)/4$ is uniform on odd binary integers in the limit. In particular the next bit is 1. Secondary records are not forced to occur on the next step.

[C] In the table all probability columns have denominator $10^{12}$. A range means the two inclusive integer endpoints. The square columns are exactly $(500000000000,500000000000)$ and $(0,1000000000000)$ at times $(1,2)$ for all and odd parameters respectively, then zero. The second column is the uniform count over $2^k$. Unlisted times through 20 have mass zero. The replay includes every nonzero row through 80.

~~~text
k uniform-count uniform odd n²+2

1 1 500000000000 0 500000000000
2 1 250000000000 500000000000 0
4 1 62500000000 125000000000 250000000000
5 2 62500000000 125000000000 125000000000
7 3 23437500000 46875000000 31250000000
8 7 27343750000 54687500000 31250000000
10 12 11718750000 23437500000 11718750000
12 30 7324218750 14648437500 6835937500
13 85 10375976562..10375976563 20751953125 9277343750
15 173 5279541015..5279541016 10559082031..10559082032 4516601562..4516601563
16 476 7263183593..7263183594 14526367187..14526367188 6042480468..6042480469
18 961 3665924072..3665924073 7331848144..7331848145 2960205078..2960205079
20 2652 2529144287..2529144288 5058288574..5058288575 2002716064..2002716065
~~~

[P] The recurrence used here starts with one empty path. Append both bits to every surviving path, combine by odd count, and remove a child at the first strict inequality in (2). On a prescribed prefix retain just its indicated bit and multiply the count at depth $k$ by $2^{\min(k,\text{prefix length})}$. This gives the exact rational before outward rounding.

### 117.2. A square mixing window beyond the parameter length

[P] Let $L=\log_2 Y$. For fixed $0<\eta<1/6$ put $m=\lfloor(2/3-\eta)L\rfloor$. On odd $n\le Y$, the parity bits at positions $m+1,\ldots,2m-1$ of $n^2$ have total variation $O(Y^{-c_\eta})$ from a fair word. One can multiply the expectation difference against any one bounded suffix test by arbitrary weights of modulus at most one on the parameter classes modulo $2^m$, in the sense of (3) below. This does not assert joint independence of two full words.

[P] Write $n=a+2^m j$ with odd $1\le a<2^m$ and keep $H=\lfloor Y/2^m\rfloor$ complete periods. The discarded fraction is $O(1/H)$. Put $y_a=T^m(a^2)$, $k_a=K_m(a^2)$ and $N=2^{m-1}$. Modulo $2^m$ the endpoint is $y_a+2a3^{k_a}j$. With its parity fixed, the next endpoint modulo $N$ is $z_a+D_a j$, where $z_a=T(y_a)$ and $D_a=a3^{k_a+(y_a\bmod 2)}$. The slopes reduce to any $2^r\mid N$ with density at most $m+2$ relative to odd units, by splitting the exponent. For $|g|,|w|\le1$, normalized finite Fourier expansion gives
$$
 \left|\mathbb E_a w(a)\left(\mathbb E_{0\le j<H}g(z_a+D_aj)-\mathbb E_{\mathbb Z/N}g\right)\right|
 \ll (m+2)(1+\log N)\sqrt N/H .                                  \tag{3}
$$
[P] Indeed a nonconstant character of order $q$ has average in $j$ bounded by $\min(1,1/(2H\|u/q\|))$ with $u$ odd after multiplication by the slope. Averaging over the odd units gives $O((1+\log q)/H)$ by the harmonic sum. The sum of absolute Fourier coefficients is at most $\sqrt N$ by orthogonality and Cauchy–Schwarz. The right side saves a power. Apply the parity permutation to the residue. For all parameters discard $v_2(n)>\eta L/10$ and condition on $v_2(n)=v$. There are $2v$ forced zeros, then an odd square with parameter cutoff $Y/2^v$. The same estimate with the original $m$ and the shorter cutoff still saves a power. For example the common subwindow from position $m+1+2\lfloor\eta L/10\rfloor$ through $2m-1$ is fair up to that error, provided it is nonempty.

[P] **Ternary thermalization.** In either of the fair windows of length $B$ just proved, stop $b$ steps before its end. If $B-b-2s\ge\epsilon L$ for fixed $\epsilon>0$, the terminal state modulo $2^b$ and $3^s$ has joint law, within $O(Y^{-c})$ in total variation,
$$
 \mathrm{Unif}(\mathbb Z/2^b)\ \otimes\
 \mathcal L\!\left(\sum_{i=1}^s3^{i-1}2^{-(G_1+\cdots+G_i)}\bmod3^s\right),
 \qquad \Pr(G_i=r)=2^{-r},\quad r\ge1,                              \tag{4}
$$
with independent gaps. The unused $b$ bits encode the binary residue. Reading earlier fair bits backwards to successive ones yields the independent gaps, except for a probability exponentially small by the binomial bound. Formula (1) kills the input and all earlier contributions modulo $3^s$. This is the stationary affine law, since prepending an independent fair step prepends the same gap process. It is not uniform on all residues, as zero modulo 3 is absent for $s\ge1$. A hitting test using only bits in the segment can likewise be counted on one fair word. For joint residue tests, require enough preceding ones to erase the input at every queried ternary precision and enough following bits for the binary precisions. Charge any failed requirement to the exceptional probability. No independence at overlapping times is needed.

[P] The *whole* first $t$ bits on $n\le Y$ occupy at most $Y$ words. Their total variation from uniform is at least $1-Y/2^t$. No quadratic-sum estimate can extend full-word uniformity past that obstruction. The distinction between a suffix and a whole word matters even when powers of the starting value are the only target.

### 117.3. Power descent by real rescaling

[P] **Theorem.** On $Y\le n<2Y$, put $x=P(n)\asymp Y^D$ and $\tau_\theta(x)=\inf\{j:T^jx<x^\theta\}$. For each fixed $0<\theta<1$ and $\epsilon>0$,
$$
 \Pr\left(\left|\frac{\tau_\theta(x)}{\log_2 x}-\frac{1-\theta}{\mu}\right|>\epsilon\right)
 \ll_{P,\epsilon,\theta}Y^{-c},\quad c>0.                          \tag{5}
$$
[P] We prove a stronger path estimate and give two versions of its key arithmetic step.

[P] **Square collision bound.** For a quadratic $P(n)=An^2+Bn+C$, $A>0$, $0<\alpha\le1$, $N=2^b$, the number of pairs with equal $\lfloor\alpha P(n)\rfloor\bmod N$ is
$$
 \ll_{P,\xi}Y+Y^\xi(Y^2/N+1/\alpha)\qquad(\xi>0).
$$
Indeed $d'=P(n)-P(u)$ obeys $|\alpha d'-jN|<1$ for $O(1+\alpha Y^2/N)$ candidate $j$, each giving $O(1/\alpha)$ candidates. Nonzero $d'=(n-u)(A(n+u)+B)$ has $O_{P,\xi}(Y^\xi)$ representations by factoring. For fixed $\rho>0$ the divisor bound follows by absorbing $r+1$ into $p^{\rho r}$ at all large primes and paying a bounded factor at each remaining prime. Zero differences are diagonal for large $Y$. Thus when $N\le\alpha Y^2$ and $N\le Y$, a bad subset of relative size $\delta$ catches $O_{P,\xi}(Y^\xi\sqrt\delta)$ of the parameters by Cauchy–Schwarz. This already permits the block argument below for squares even at clocks longer than $2L$.

[P] **Polynomial estimate.** For fixed $\rho>0$, if $Y^{-D+\rho}\le\alpha\le Y^{-\rho}$ then the fractional part of $\alpha P(n)/2^b$ puts at most $C/Q$ mass in *each* interval of length $1/Q$, for $2^b\le Q\le Y^\nu$ and sufficiently small $\nu=\nu(D,\rho)>0$. The constants are uniform in the location, $\alpha,b,Q$. In particular one may refine each residue cell by a further $Y^{o(1)}$ factor when $2^b\le Y^{\nu/2}$.

[P] Here are details of the exponential-sum estimate. Write $e(u)=\exp(2\pi i u)$. For $1\le h\le Q$, the absolute leading coefficient of the phase, multiplied by $D!$, is $\gamma=D!h\alpha\operatorname{lc}(P)/2^b$ between $Y^{-D+3\rho/4}$ and $Y^{-3\rho/4}$ if $\nu$ is small. For $D=1$ geometric summation gives a power saving. For $D\ge2$, pigeonhole the fractional multiples of $\gamma$ to obtain coprime $a,q$ with $1\le q\le R=\lfloor Y^{D-\rho/2}\rfloor$ and $|q\gamma-a|\le1/R$. Here $a\ne0$, so $q\gg Y^{3\rho/4}$. For normalized sum $S$, repeated differencing gives
$$
 |S|^{2^{D-1}}\ll_D Y^{-1}
 +Y^{-D}\sum_{1\le u_1,\ldots,u_{D-1}\le 2Y}
 \min(Y,\|\gamma u_1\cdots u_{D-1}\|^{-1}).
$$
[P] To see this, square the interval sum, grouping pairs by difference. Bound the zero difference separately. At each repeat, square the average of absolute differenced sums by Cauchy–Schwarz, then group by the next difference on the intersected interval. Each stage contributes one normalization $Y^{-1}$ for its differences, leaving a normalized interval sum. After $D-1$ stages the phase is linear with the indicated slope up to sign, giving the displayed geometric bound. The product has $O_{D,\xi}(Y^\xi)$ representations by the same divisor argument, replacing $r+1$ by $\binom{r+D-2}{D-2}$. In any interval of $\lfloor q/2\rfloor$ consecutive products the frequencies are separated by $1/(2q)$, by the rational approximation. Summing by distance to zero gives $O(Y+q\log(2q))$ per interval. Thus $|S|^{2^{D-1}}\ll_{D,\xi}Y^\xi(1/q+1/Y+q/Y^D)$ after absorbing a logarithm. This is $O(Y^{-\rho/4})$ for small $\xi$ (reduce $\rho$ below $1/2$ first). Finally the kernel $F_Q(v)=Q^{-1}|\sum_{j=0}^{Q-1}e(jv)|^2$ is at least $4Q/\pi^2$ within $1/(2Q)$ of zero and has Fourier coefficients bounded by one. Its translated mean is $1+O(Q\max |S|)$, bounded after decreasing $\nu$. This proves the estimate.

[P] **Path proof.** Fix $0<\delta<D$ and consider times through $t_*=\lfloor(D-\delta)L/\mu\rfloor$. We prove, for every fixed tolerance $\zeta>0$, outside $O(Y^{-c})$,
$$
 |K_t-t/2|\le\zeta L,\qquad |E_t|\le Y^\zeta,\qquad
 |\log_2 T^t x-(\log_2 x-\mu t)|\le (2+\lambda)\zeta L             \tag{6}
$$
simultaneously (take $\zeta<\delta/(4+2\lambda)$, shrinking it if necessary). Use a first block of length $\lfloor L/2\rfloor$ or stop earlier. Split the remainder into blocks of at most $\lfloor\nu L/2\rfloor$, using $\rho<\min(\mu/8,\delta/4)$ in the polynomial estimate. At a post-initial cut $t$, if earlier deviations total at most $\zeta L$ then $\alpha=3^{K_t}2^{-t}$ lies in its allowed range, after also taking $\lambda\zeta<\mu/8$.

[P] For block $i$ call a fair word bad when some prefix count misses its mean by more than $\eta_i L$. Its probability is $O(Y^{-c_i})$ for some $c_i>0$ by the binomial estimate and a union bound. In a good block every subinterval slope is at most $2^{2\lambda\eta_i L}$ and its additive term at most $O(L)2^{2\lambda\eta_i L}$, since (1) sums the subsequent slopes times $1/2$. At full block endpoints the slope is $\le1$ for sufficiently small $\eta_i$ (no such requirement on the last partial block). Choose the finitely many tolerances **backwards**. Make their sum $<\zeta/(10+10\lambda)$, and for each $i$ ensure $3\lambda\sum_{h<i}\eta_h<c_i/3$. This is feasible since each $c_i$ is fixed before choosing earlier tolerances.

[P] For the first block the derivative bound at $h$ a sufficiently small positive multiple of $L$ transfers the bad probability with a power saving, since the parameters have at most twice uniform residue mass. For a later cut, good earlier blocks give
$T^t x=\lfloor\alpha P(n)\rfloor+e$ with $|e|\le Y^{3\lambda\sum_{h<i}\eta_h}$ for large $Y$. Take a union over every such integer $e$ and at most $t+1$ counts. For each, the polynomial estimate applied with $Q=2^b$, $b$ the block length, bounds the bad fraction by $O(Y^{-c_i})$. The square collision bound works as well with the indicated loss and a sufficiently small $\xi$. This reasoning never conditions a fair law on the unknown actual count. The finite union saves a power. Composing affine maps gives (6), since the main term is at least a constant times $Y^{\delta-\lambda\zeta}$ and the accumulated errors obey the displayed bounds. Comparing the path with $x^\theta$ on either side of the proposed time, taking $\delta<D\theta/2$ and then sufficiently small $\zeta$, proves (5). Dyadic decomposition down to $\sqrt Y$ and discarding smaller parameters gives the stated version up to $Y$.

[P] Single-block sampling alone would give the exponent $1-\mu/D$ at length $L$. The proof above uses small real coefficients after that initial sampling. It does not require initial residues beyond the available parameter entropy. The same proof of (5) works for fixed $d=-1,5$ with $a=3$, using absolute intercepts and the positive main term. No optimum for a uniform exponent in the exceptional probability is asserted.


### 117.4. Descent below arbitrarily slow barriers

[P][R] **Theorem (Pair and Lift).** For every eventually positive nonconstant $P\in\mathbb Z[X]$ and every $f(x)\to\infty$, all but $o(Y)$ parameters $n\le Y$ satisfy $T^j P(n)<f(P(n))$ for some $j\le C_P\log(2n)$. There is a choice of such a descent window in which, after the initial $\lfloor L/2\rfloor$ steps on an octave, the probability of any further visit above the start tends to zero. The bound is relative to the parameter population. The proof does not transfer a density-one result by taking a square root of its exceptional count.

[P] A family of real random variables is tight here if, for every error tolerance, a fixed bound suffices outside that error for all sufficiently large $Y$. Set $t_0=\lfloor L/2\rfloor$, $t_1=\lfloor(D-1/2)L/\mu\rfloor$. At $t_0$, both $(K_{t_0}-t_0/2)/\sqrt L$ and $E_{t_0}$ are tight. Indeed use the derivative bound with large **fixed** $h$, then fair bits with a fixed density factor. Under fair bits the count has variance $t_0/4$, and for $0<\gamma<1$,
$$
 \chi=\tfrac12((1/2)^\gamma+(3/2)^\gamma)<1,\qquad
 \mathbb E |E_j|^\gamma \le 2^{-\gamma}\sum_{i\ge0}\chi^i .
$$
[P] This follows from concavity and (1). By (6) with $\delta=1/2$ there is no return above the start on $[t_0,t_1]$ except on a power-small set. We need the stronger tightness at $t_1$.

[P][R] **A simultaneous estimate for affine candidates.** Let $J\le C\sqrt L$, fix $0\le v<1$ and integer $M\ge1$. With $z$ Haar binary, consider
$$
       X_{j,e}=3^jz+\lfloor3^j v\rfloor+e,\qquad 0\le j\le J,\quad |e|\le M ,
                                                                    \tag{7}
$$
with initial counts $j$. Partition by equality of state and accumulated count after $s$ steps, and write $N_s$ for the number of classes. The partition is measurable on the low $s$ bits of $z$. Indeed the shifted state depends on the remaining lift with slope $3^{j+K_s}$, equal when the counts are equal. Classes can merge but cannot split. List the arms lexicographically. Within a level adjacent arms have shift one. At a level change the second start is three times the first plus an integer of magnitude at most $4M+2$. The first start in each comparison is Haar. By Pair, counting failures between successive entries,
$$
             \mathbb E N_s\le 1+O_{C,M}(\sqrt{L/(s+1)}).             \tag{8}
$$
[P][R] For $b\asymp L$, uniformly through $b$ the largest absolute centered *increment* in count from time zero, over all arms, is tight in units $\sqrt L$. To prove it, split time at $1,2,4,\ldots$, truncating the last interval at $b$. At a cut $s$ retain one representative per class. Conditional on exposed bits, each has a fresh Haar lift since its multiplier is odd. A fair walk of length $\le s$ has probability at most $2\exp(-2u^2/s)$ of a maximum absolute centered displacement $\ge u$. For the upper tail, stop the nonnegative exponential martingale $e^{r(K_i-i/2)}/\cosh(r/2)^i$ at the first crossing or the horizon, take expectations by finite conditioning and optimize $r=4u/s$. Reflect for the lower tail. Thus on $[s,2s]$ the probability any representative exceeds $B\sqrt{s\log(eb/s)}$ is at most $2\mathbb E N_s(s/(eb))^{2B^2}$. Here $e$ inside the logarithm is Euler's number. The sum tends to zero as $B\to\infty$ by (8) and the geometric series. The sum of the thresholds is $O(B\sqrt b)$ by the same dyadic split. This proves the assertion without a $\sqrt{\log L}$ loss.

[P][R] Also the maximum over (7) of the absolute residual
$$
  T^b(X_{j,e})-3^{j+K_b(X_{j,e})}2^{-b}(z+v)                         \tag{9}
$$
is tight. Interpret it by canceling the $z$ term algebraically, or use any ordinary integer lift. It is constant on a fused class. At $s=\lfloor b/2\rfloor$ the residuals are polynomially bounded in probability, by the fractional moment bound, the initial error $M+1$, and a union bound over $O_M(1+J)$ arms. The expected class count there is bounded. Conditional on those bits the last segment for each representative has an exponentially small slope except with exponentially small probability and uniformly bounded $\gamma$-moment for its own intercept. Use a union bound with (8) on this segment. It contracts the inherited polynomial bound to $o(1)$ and adds a tight residual. All bounds are uniform in $v$ and use only $b$ low bits for the random part of (9).

[P][R] **Induction to the lower scale.** Partition $[t_0,t_1]$ into a fixed number of integer blocks of comparable length $b\asymp L$, sufficiently short that $b\le\nu L/2$ in the polynomial estimate with $\rho<\min(\mu/8,1/8)$. Suppose the two tightness assertions at the left endpoint $t$ hold. Except for an arbitrarily small error, the count is in $[k_0,k_0+J]$ with $k_0=\lfloor t/2-C\sqrt L\rfloor$, $J=\lceil2C\sqrt L\rceil+2$, and $|E_t|\le M-1$. Put
$$
 \alpha=3^{k_0}2^{-t},\quad \alpha P(n)=z+v,\quad z=\lfloor\alpha P(n)\rfloor,\quad
 u=\lfloor3^Jv\rfloor.
$$
[P] The actual start of the next block belongs to (7). The integer $\lfloor3^j v\rfloor$ is determined by $u$. Each pair $(z\bmod 2^b,u)$ occupies one interval of length $1/(2^b3^J)$ in the fractional part of $\alpha P(n)/2^b$. The polynomial estimate applies since $\log_2\alpha=-\mu t+O(\sqrt L)$, so this joint law is bounded by a constant times the independent uniform law. Use that domination **before** selecting the true candidate. Within a fixed $u$ cell, taking its left endpoint for $v$ changes the residual by at most $3^{K_b}2^{-b}$, tight uniformly by the simultaneous count estimate. Formula (9) for the selected arm with the actual $v$ equals the new $E_{t+b}$. Hence both tightness assertions propagate. There are only finitely many cuts, so choosing the error tolerances successively proves them at $t_1$.

[P][R] **Leaving the polynomial sequence.** Use the same $k_0,J,M,\alpha,z,v,u$ at $t_1$. Put $Z=\alpha Y^D=2^{L/2+O(\sqrt L)}$. The values of $z$ lie in $[c_1 Z,c_2 Z]$ for fixed $0<c_1<c_2$ depending on $P$. Now the *whole* pair $(z,u)$ is dominated by a fixed multiple of the independent uniform distribution on that integer interval and the $3^J$ cells. Indeed $\alpha P'$ is comparable with $Z/Y$ there and each cell has at most $1+O(Y/(Z3^J))$ preimages. Use this comparison to bound a **union** of bad events among candidates, with no conditioning on which one occurs.

[P][R] In the comparison law expose $u$ and $s=\lfloor10^{-6}L\rfloor$ low bits of $z$. Their distribution is within a bounded factor of uniform, so (8) gives bounded expected representative count. The first $s$ steps from any candidate stay below $2^{0.6L}$ for large $L$ by (1) or $T(x)+1\le(3/2)(x+1)$. Conditional on the exposed data each representative endpoint is uniform on the consecutive members of one progression modulo $3^{j+K_s}$ in an interval. This follows by letting the high quotient vary by one at a time. Its interval has width comparable to $Z3^{j+K_s}/2^s$, lower endpoint positive and comparable to its width. To see the latter, the initial displacement from $3^j z$ is bounded by $3^J+M=2^{o(L)}$ before applying the common multiplier $3^{K_s}2^{-s}$, and subsequent translation is $O((3/2)^s)$, negligible even against $Z2^{-s}$. One can take the affine image of the original real interval. Its log width $H$ satisfies $0.49L<H<0.51L$, and $j+K_s\le J+s\le\lfloor H/10\rfloor/100$ eventually.

[P][R] **Iteration of Lift.** At width $2^H$ take $l=\lfloor H/10\rfloor$, $j'=\lfloor\sqrt l\rfloor$ and $A=10$. The one-block comparison costs $O(H^{-2})$ since $b'\le l/100$ for the entering exponent $b'$. Discard counts outside $[0.48l,0.52l]$ at exponentially small cost. On the retained branches the log width $H'=H-l+\lambda p$ is between $0.95H$ and $0.995H$ at large $H$, the interval proportions are unchanged and $j'\le\lfloor H'/10\rfloor/100$. At every step the comparison keeps the progression residue and count, sufficient to restart with the prescribed uniform law. Total variation errors add by conditioning on the comparison branches, or by maximal coupling of the endpoint kernels. The sum through the first crossing of $H_*\to\infty$, $H_*\le\sqrt L$, is $O(H_*^{-2})$ by geometric decrease. Time is $O(L)$. Between cuts actual paths from the retained intervals are bounded by $(3/2)^l$ times their starting value plus the same order, hence are below $2^{0.7L}$ for large $L$. A bounded expected number of representatives costs a bounded factor in this union bound. At the last cut the endpoint is at most a fixed multiple of $2^{H_*}$. Take $H_*$ no larger than half the binary logarithm of $\inf_{Y\le n<2Y} f(P(n))$. Send $Y$ to infinity and then the tightness error to zero. Summing octaves gives the theorem. The proof also works for the linear polynomial $P(n)=n$.

[H] The import in Lift is a substantive fine-scale estimate. It rests on the authors' ledger items C64, C1326 and C1332, not certified here; its coarsening is of the type of fine-scale mixing of Syracuse offsets (Stage 2, E1). Marginal mixing modulo $3^p$ alone would leave the next $b'$ trits uncontrolled. Without the imported estimates, (5), (6) and the square suffix law are independent conclusions.

### 117.5. Prime sampling

[P][R] BV gives the odd uniform law for any fixed prefix, since every odd progression modulo $2^k$ has asymptotic proportion $1/2^{k-1}$ among primes and the prime 2 is negligible. It also gives $\pi(X)\sim X/\log X$ from $q=1$ by elementary integration. Hence $\sigma(p)$ has exactly the odd law by fixed-time convergence and its unit total mass. Applying (5) with $P(n)=n$ and dividing an exceptional count by the number of primes proves (5) for primes, after decreasing $c$. In particular the exponent $1-\mu/2$ obtainable from single-block sampling at level $1/2$ is no barrier for primes (Stage 2, M2). No GRH input occurs.

[P] BV controls a sum of maxima. For one growing $q=2^k$ bounding the variation by summing that maximum over the classes introduces a factor $\varphi(q)$. The resulting $\varphi(q)(\log X)^{1-A}$ need not vanish for power-sized $q$. The claimed blanket variation estimate does not follow from this inequality. Even an estimate of square-root size per class would need that multiplication before giving a variation assertion. For sparse bad sets of starts a power saving already absorbs prime thinning. Editing just the primes costs order $X/\log X$, which can change their first steps completely. That observation concerns perturbed maps.

[P][R] We record a stronger transfer for **late visits**, which do not come with a power saving in 117.4. [P] The following elementary sieve bound suffices. In a length-$N$ interval of indices $j$, $a+2^r j$ takes positive prime values at most $O(N/\log N)$ times, uniformly for $r\ge0$ and integer $a$. To prove it use the odd squarefree integers $d\le z=N^{1/10}$, put $G=\sum_d1/\varphi(d)$, and define
$$
 y_l=\mu_{\rm Mob}(l)/(\varphi(l)G),\quad
 c_d=d\sum_{d\mid l}\mu_{\rm Mob}(l/d)y_l .
$$
[P] Here $\mu_{\rm Mob}$ is the Möbius function. Inversion gives $c_1=1$, $\sum_{l\mid d}c_d/d=y_l$ where the last sum runs over multiples $d$ of the fixed $l$. Thus primes above $z$ are counted by a majorant $(\sum_{d\mid a+2^r j} c_d)^2$. Its sum is
$N\sum_{d,e}c_dc_e/[d,e]+O((\sum |c_d|)^2)=N/G+O(z^4)$
by $\gcd(d,e)=\sum_{l\mid d,e}\varphi(l)$ and $|c_d|\le d$. Each odd modulus has a single index class. The smaller primes contribute at most $z$. Finally $G\gg\log z$ since odd squarefree numbers have positive lower density by removing odd square multiples (the sum of $1/k^2$ over odd $k\ge3$ is $<1/2$, by comparison with the integral and the initial term), and summing reciprocals by parts. This proves the bound.

[P][R] Let $p$ be uniform on primes of $[Y,2Y)$, $h$ independent uniform on $1,\ldots,\lfloor Y^\kappa\rfloor$, $0<\kappa<1/4$, and $s=\lfloor L/4\rfloor$. For each $h$ the failure of counted fusion of $p,p+h$ at $s$ is a union of binary classes. The sieve bound on each class and BV for the total count dominate this probability by a constant times Haar probability. Pair bounds the latter by $O(\sqrt\kappa+L^{-1/2})$. Meanwhile each integer $p+h$ has probability $O(1/(\kappa Y))$ by the same sieve on the interval of possible primes. Hence any event on the trajectory **from time $s$ on**, defined with common octave thresholds and exceptional on $o(Y)$ integers in $[Y,3Y]$, costs $O(\sqrt\kappa)+o_\kappa(1)$ on primes. First let $Y$ grow, then $\kappa\downarrow0$. In particular 117.4 transfers, still conditional on (Pair) and (Lift) (Stage 2, E2), with a common slowly growing target, and no late elevation to $Y$ between $s$ and the low cut, using (6) for ordinary starts and covering $[Y,3Y]$ by two octaves. For the latter application take common thresholds below $Y$ and impose the late bound relative to $Y$, permitted since (6) is power-below $Y$ from $s$ onward up to $t_1$.

[R] An independent statement of the arbitrary-barrier conclusion for primes is in [Petojević and Tamura, §1, p. 5 and Remark 12.51](https://arxiv.org/pdf/2611.39424#page=5), “for almost all primes, rough Chen primes, and sums of two squares”. Their sums-of-two-squares population differs from the single-square sample here.


### 117.6. What the peak law means

[P] Put $M_h(x)=\max_{0\le j\le h}T^j x$, $M(x)=\sup_{j\ge0}T^j x$. Let $W=\sup_{j\ge0}3^{B_j}/2^j$, with $B_j$ the count in $j$ fair bits. For a prescribed initial word $v$ of length $l$, define
$$
 W[v]=\max\left(\max_{0\le j<l}3^{K_j(v)}/2^j,\ (3^{K_l(v)}/2^l)W\right).
$$
[P] Thus $W_{\rm odd}=W[1]=3W/2$ in law. These are exact distributions. For instance $\Pr(W\le u)$ for $u\ge1$ is the limit of the survival count divided by $2^h$ obtained by killing a path when $3^{K_j}>u2^j$. The error at depth $h$ is at most $u^{-\gamma}\chi^{h+1}/(1-\chi)$ by summing fractional moments of the slopes. For $u<1$ the probability is zero. For $\gamma=1/2$, $\chi=(1+\sqrt3)/(2\sqrt2)<97/100$ by squaring, so this even gives a rational truncation bound. The random-walk peak is finite almost surely.

[P] For odd squares and for all squares respectively, the exact limiting variables are
$$
 V=W[101]=\max(3/2,9W/8),\qquad
 W_{\rm sq}=\max(1,4^{-R}V),\quad\Pr(R=r)=2^{-r-1},\quad R\perp V.      \tag{10}
$$
[P] This follows by conditioning on the parameter valuation and the odd square cylinder. In particular the first peak need not be final, since the next two fair ones can lift $9/8$ above $3/2$. For general $P$ take the supremum of the slopes on the Haar-parameter parity sequence of (2). The derivative bound ensures tightness. Primes use $W_{\rm odd}$.

[P][R] These are unconditional weak limits for $M_h(x)/x$ through the initial half-parameter window (quarter window for primes), and through the longer deterministic windows of (6) beyond that initial window, for fixed positive terminal exponent. For any fixed number of steps this follows from (1) and fixed residue sampling. To control all later steps in the first window, bound the slope from step $r$ onward by one except for the exponential binomial tail, transferring with the derivative estimate using first a fixed large $h'$ in place of $h$ there, then $r\to\infty$. For primes use the binary-class sieve with the whole quarter window. The additive term divided by $x$ tends uniformly to zero there since $E_j\le(3/2)^j-1$. For a strict no-return assertion one can replace one by $2^{-\mu j/2}$ at the same tail cost. Equation (6) controls the remaining steps, with ordinary exceptional counts absorbing prime thinning.

[P][R] **Whole-orbit criterion.** (Stage 2, E2: the "if" direction below uses Theorem 117.4 and hence (Pair) and (Lift); the "only if" direction is [P] and unconditional.) Let $U$ denote the unbounded starts in the sample. Then for either the polynomial or prime sample the full ratios converge weakly to the finite law just given **exactly when** the sample fraction of $U$ tends to zero. More precisely, outside $U$, the probability measured in the original sample that the peak after the initial window exceeds the start is $o(1)$. To prove this, let $B(m)$ be the largest peak among the finitely many bounded starts $\le m$, zero for an empty set. Choose an integer $m(Y)\to\infty$ so slowly that $B(m(Y))<Y^{1/2}$, for instance the largest admissible $m\le\sqrt Y$. The low cut of 117.4 can be chosen below $m(Y)$, with no large intervening visit. For primes use the same argument on shifted integers from 117.5, and transport the common future. A bounded orbit stays bounded after that cut, so its residual peak is at most $B(m(Y))$. This proves the assertion. Removing a vanishing fraction costs nothing for weak convergence. Conversely any weak limit supported on finite ratios forces the mass at infinity to vanish by tightness. The argument does not assert statistical independence of a prefix and boundedness.

[H] Even the case of vanishing escape fraction along the squares is not supplied by reaching arbitrarily slow growing barriers. A small start reached this way could itself be unbounded. No unconditional statement $M(p)/p\Rightarrow W_{\rm odd}$, or its square analogue for the infinite supremum, is taken as an input.

### 117.7. Exponential starts

[P] Now $1\le k\le K$, $K\to\infty$. Set $b=\lfloor c\log_2 K\rfloor$, $0<c<1$. The units generated by 5 are uniform on $1\bmod4$ through $b$ bits within variation $O(2^b/K)$, by the order calculation. The 3-power period is also $2^{b-2}$ for $b\ge3$, since $v_2(3^{2^r}-1)=r+2$ for $r\ge1$ by squaring from 9. Its image is the union $1,3\bmod8$ by size. The following laws refer to the first $b$ steps except where a longer window is indicated.

* [P] $\sigma(5^k)=2$ for every $k\ge1$ and the peak ratio tends in law to $W[10]=\max(3/2,3W/4)$. After two steps the binary law is fair. For $3^k-1,3^k+1$ the first drop is 1. Their limiting local peak laws are equal mixtures over the two residues $0,2\bmod8$ and $2,4\bmod8$ respectively. For each residue $r$ use $W[\Phi_3(r)]$. Indeed translation preserves the uniform classes just computed. In these three families the log of the final ratio in base 2 is $-\mu b+o_{\Pr}(b)$ by concentration after a fixed prefix, and the additive terms are negligible after omitting $k\le\sqrt K$. On the same typical set even maximal halving gives $T^b x\ge x/2^b>x^\theta$ for every fixed $\theta<1$ and sufficiently large $K$. Thus these period calculations alone cannot prove power descent.
* [P] For $3^k-1$ the stripped valuations are 1 for odd $k$ and $2+v_2(k)$ otherwise. For $3^k+1$ they are 2 for odd $k$ and 1 otherwise. Factor the odd-power quotient as an odd sum and use the preceding squaring calculation. The odd part for the minus sign with odd $k$ and the plus sign with even $k$ is uniform in $1\bmod4$ in the limit. For the plus sign with odd $k$ it is uniform on all odds. For the minus sign with even $k$, condition on the valuation $s\ge3$ and use uniformity of $3^k-1$ on $8\mathbb Z_2$ in that half of the sample. Its odd part is again uniform on odds. After the forced halvings these are exactly the two local laws $10$ then fair, or $1$ then fair.
* [P] For $x=2^k-1$, $T^j x=3^j2^{k-j}-1$ for $0\le j\le k$ by induction. Thus the peak ratio diverges deterministically and $\sigma>k$ (infinite at $k=1$). More precisely $\sigma\ge k+\lfloor\log_2((3^k-1)/(2^k-1))\rfloor+1$ by the halving bound. After $k$ steps apply the preceding minus law. The maximum through $k+b$ divided by $3^k-1$ converges to that minus local law. The first $k$ bits here are all ones.
* [P] For $x=2^k+1$ the first drop is 2 for $k\ge2$ and 4 for $k=1$. Repeated pairs give $T^{2j}x=1+3^j2^{k-2j}$ for $0\le j\le\lfloor k/2\rfloor$. The peak through these pairs is at step 1 for $k\ge2$, since the even-time states strictly decrease and their odd-step images increase with the input. This supplies the deterministic exponent $\lambda/2+o(1)$; it is an exception to any blanket exponential-family barrier. The terminal states are $3^{k/2}+1$ or $2\cdot3^{(k-1)/2}+1$ according to parity.

[H] A fixed-power bound across the remaining three periodic families or the post-run Mersenne tail, and a general late-peak theorem for them, are not deduced here.

### 117.8. Census of actual forward paths

[C] Rows use parameter ranges 1 through 100,000 for the first five families, primes through $10^7$, and exponents 1 through 2,000. Signs on the bases indicate addition or subtraction of one after exponentiation. The offset column uses slope 3. Columns $s_1,\ldots,s_4$, $s_+$ and $s_\infty$ count first drops at 1 through 4, later finite, and never. The next columns count a second strict lower record, a hit of 1, equality $M=x$, $M\ge2x$ and $M\ge10x$. The three records, each with the first attaining parameter after @, are maximum finite first drop, maximum time to the marked cycle minimum, and maximum $\lfloor\log_2(M/x)\rfloor$. The last column partitions by cycle minimum.

~~~text
family d N s1 s2 s3 s4 s+ sinf second hit1 self 2x 10x sigma@i minTime@i logPeak@i cycles

sq 1 100000 50000 49999 0 0 0 1 99999 100000 43356 25996 5252 2@3 477@92099 13@2803 1=100000,
sq -1 100000 50000 0 0 0 49999 1 99998 32806 30677 59765 16114 216@54981 510@72961 18@67377 1=32806,5=32573,17=34621,
sq 5 100000 50000 49999 0 0 0 1 99999 13601 47705 8937 1825 2@3 405@81594 17@16007 1=13601,5=20000,19=50226,23=8985,187=3359,347=3829,
sq+1 1 100000 50000 50000 0 0 0 0 99999 100000 34897 12682 2494 2@2 447@55897 15@21385 1=100000,
sq+1 -1 100000 50000 0 0 0 49998 2 99996 32718 2 72459 27782 226@59392 510@72961 21@59392 1=32718,5=32420,17=34862,
sq+1 5 100000 50000 49999 0 0 0 1 99997 10526 34960 20002 4011 2@4 554@36661 16@13854 1=10526,5=40000,19=37388,23=6926,187=2410,347=2750,
sq+2 1 100000 50000 0 0 25000 25000 0 100000 100000 10413 57610 6099 151@63867 452@59780 15@21385 1=100000,
sq+2 -1 100000 50000 50000 0 0 0 0 100000 32647 19318 26726 7561 2@1 446@19744 17@65536 1=32647,5=32631,17=34722,
sq+2 5 100000 50000 0 0 0 49996 4 99993 17681 21265 60243 16227 184@85835 495@97204 20@71627 1=17681,19=61923,23=11490,187=4106,347=4800,
cube 1 100000 50000 24999 0 6250 18750 1 99999 100000 45835 34688 6640 180@52959 609@61683 15@3903 1=100000,
cube -1 100000 50000 25000 0 6250 18749 1 99999 32593 45878 34652 6607 203@49981 543@91950 14@43359 1=32593,5=32557,17=34850,
cube 5 100000 50000 24999 0 6250 18750 1 99999 13913 45866 34653 6595 167@94467 546@95613 19@26563 1=13913,5=20000,19=49899,23=9176,187=3164,347=3848,
four 1 100000 50000 49999 0 0 0 1 99999 100000 49237 11975 2372 2@3 721@55699 12@7897 1=100000,
four -1 100000 50000 0 0 0 49999 1 99999 32274 42888 53380 22032 205@19379 787@91631 15@26999 1=32274,5=33242,17=34484,
four 5 100000 50000 49999 0 0 0 1 99999 14079 49230 11842 2430 2@3 631@65995 16@60645 1=14079,5=20000,19=49998,23=9011,187=3201,347=3711,
prime 1 664579 1 332180 0 83039 249359 0 664578 664579 1 432574 82162 219@9309983 415@9973919 21@9947513 1=664579,
prime -1 664579 1 332398 0 83139 249039 2 664574 217145 1 432673 82885 186@6104929 387@3759257 19@3276773 1=217145,5=216065,17=231369,
prime 5 664579 1 332179 0 83120 249272 7 664564 116508 0 433605 83400 276@7694683 450@8427271 20@5201159 1=116508,5=1,19=413592,23=76380,187=27291,347=30807,
2- 1 2000 0 0 0 1 1998 1 1999 2000 0 2000 1996 7689@1973 17574@2000 1169@1995 1=2000,
2- -1 2000 0 1999 0 0 0 1 1998 579 1 3 0 2@2 9622@2000 2@5 1=579,5=963,17=458,
2- 5 2000 0 0 0 1997 0 3 1996 192 0 2000 2 4@4 7598@1997 4@2 1=192,5=500,19=1080,23=186,187=17,347=25,
2+ 1 2000 0 1999 0 1 0 0 2000 2000 0 5 2 4@1 10120@2000 5@7 1=2000,
2+ -1 2000 0 1 0 0 1997 2 1997 792 0 1999 1995 7982@1978 17252@2000 1171@2000 1=792,5=692,17=516,
2+ 5 2000 0 1998 0 0 0 2 1998 192 0 4 1 2@3 7600@1999 4@1 1=192,5=500,19=1080,23=186,187=17,347=25,
3- 1 2000 2000 0 0 0 0 0 1999 2000 1591 203 36 1@1 15574@1943 8@997 1=2000,
3- -1 2000 2000 0 0 0 0 0 1999 789 897 492 93 1@1 15252@1975 10@1881 1=789,5=703,17=508,
3- 5 2000 2000 0 0 0 0 0 1999 326 1602 218 48 1@1 15713@1999 15@339 1=326,5=500,19=972,23=150,187=35,347=17,
3+ 1 2000 2000 0 0 0 0 0 2000 2000 1385 324 58 1@1 15574@1943 11@1675 1=2000,
3+ -1 2000 2000 0 0 0 0 0 1999 792 700 606 116 1@1 15252@1978 10@540 1=792,5=692,17=516,
3+ 5 2000 2000 0 0 0 0 0 1999 323 1413 311 54 1@1 15713@1989 9@1199 1=323,5=500,19=983,23=148,187=34,347=12,
5 1 2000 0 2000 0 0 0 0 2000 2000 0 603 127 2@1 23521@2000 13@398 1=2000,
5 -1 2000 0 0 0 500 1499 1 1998 672 0 2000 348 111@1705 23073@1955 14@1676 1=672,5=630,17=698,
5 5 2000 0 1999 0 0 0 1 1999 0 0 604 127 2@2 23409@1991 13@399 5=2000,
~~~

[P][C] The C program uses checked-capacity little-endian limbs. A 128-bit intermediate holds each small multiplication with carry. Each orbit continues to the first marked minimum and then through a complete return to that same integer. This certifies the future, including the peak and both lower records. An unrecognized orbit or a capacity failure would stop the job by assertion. None did. The prime sieve removes multiples beginning at each prime square. The powers are formed by multiplication, and all peak comparisons use integers. No asymptotic inference uses these rows.

## Part II · Continent 118

### 118.1. Inversion, last bits and uniform circuits

[P] Throughout, inputs are $t$ bits, LSB indexed by zero, leading zeros allowed. For a bit word $w$, $|w|$ denotes Hamming weight. For the four fixed pairs $(3,1),(3,-1),(3,5),(5,1)$ put $\Psi_t=\Phi_t^{-1}$. By (1),
$$
     \Psi_t(w)=-dC_t a^{-K_t}
        =-d\sum_{i<t} w_i2^i a^{-K_{i+1}}\pmod {2^t}.                \tag{11}
$$
[P][R] **Uniform upper bound.** By HAB, $\Psi_t$ is in DLOGTIME-uniform $\mathsf{TC}^0$. In detail compute $a^{K_t}$ and each suffix product by selecting factors $a$ or 1 with the specified bits. Use $a^{K_t}=1+u$, with $u$ even, so the inverse is $\sum_{j=0}^{t-1}(-u)^j\bmod2^t$. Make $t$ parallel copies of iterated multiplication padded with ones. Compute $C_t$ with another parallel product and sum layer. Signed quantities can be computed throughout modulo $2^t$, using two's complements. To implement a sum via products if desired, pack each of $t$ inputs $v_i<2^t$ as $1+2^{2t}v_i$ and take the block at offset $2t$ in their product modulo $2^{4t}$, which contains the exact sum for $t\ge2$. The case $t=1$ is direct. Subtraction uses bit complement and addition, and the final product uses (11). Sizes are polynomial, and the number of dependent arithmetic layers is bounded. Index comparisons, component copies and fixed shifts by a wire index are direct bit-index tests and additions of $O(\log t)$-bit indices, taking logarithmic time. One may pad component sizes to powers of two with zero bits and identity factors. This gives the claimed uniformity without a table of hardwired modular inverses.

[P] **A triangular majority lemma.** Let $n=2m+1$, and let $w_i=x_i\oplus g_i(x_0,\ldots,x_{i-1})$ be arbitrary. No polynomial-size constant-depth circuit over unbounded AND, OR, XOR and NOT computes $\mathbf1_{\sum_i w_i>m}$, even with an error fraction at most $1/2-\epsilon$ under the uniform distribution on inputs, for fixed $\epsilon>0$ and large $n$ (Stage 2, M6).

[P] Proof. A multilinear polynomial over $\mathbb F_2$ of degree $\le r$ vanishing on the pullback of the weight ball $\{|w|\le r\}$ is zero. For $0\le r<n$, write it as $A+x_{n-1}B$. On every prefix of transformed weight $\le r-1$ both endings occur, so $B$ vanishes there and induction gives $B=0$. Now $A$ vanishes on the shorter ball of radius $r$. For $r=0$ it is constant and for $r\ge n$ the ball is the cube. Uniqueness of multilinear representations follows by taking differences in the last bit inductively. The same conclusion holds for the upper ball by complementing transformed bits.

[P] Suppose a polynomial $p$ of degree $d=o(\sqrt n)$ approximates the pulled-back majority. If it errs on fewer than $\sum_{i\le m-d}\binom{n}{i}$ points, a nonzero multilinear $q$ of degree at most $m-d$ vanishes on all errors by dimension. Then $pq$ and $(1+p)q$, reduced by $x_i^2=x_i$, vanish on the lower and upper balls respectively. Each has degree at most $m$, contradicting $q\ne0$. The dimension fraction is $1/2-o(1)$ since the largest binomial probability is $O(n^{-1/2})$ (the $\lfloor\sqrt n\rfloor$ terms next to the center are within constant factors by the successive ratios).

[P] For completeness the approximation step is the Razborov–Smolensky construction. Replace an OR on bits by $1+\prod_{i=1}^r(1+L_i)$ where the $L_i$ are independent uniform linear forms on its inputs. This errs on any fixed input with probability at most $2^{-r}$. Complement for AND, and implement XOR and NOT exactly. A first-error union bound for $S$ gates gives at most $S2^{-r}$ error. With $r=\lceil\log_2(Sn)\rceil+1$ and fixed depth $D$ one choice achieves average error at most $1/n$ relative to the circuit, of degree at most $r^D=o(\sqrt n)$ when $S$ is polynomial. The dimension argument proves the lemma.

[P] **Integer forward last bit.** Take $n$ odd, $r=\lceil\log_2(n+1)\rceil+2$ and $x<2^n$. For $u=0,1$ the $r$ parity bits after the first $n$ on input $x+2^n u$ are
$$
        \Phi_r(y+a^K u\bmod2^r),\qquad y=T^n(x),\quad K=|\Phi_n(x)|.
$$
[P] A lookup on $O(\log n)$ bits is an $\mathsf{AC}^0$ disjunctive normal form of polynomial size. Thus two lookups and a difference give $a^K\bmod2^r$. Both 3 and 5 have order $2^{r-2}>n$ for $r\ge3$ by the earlier squaring argument. Another lookup recovers $K$, hence the forbidden triangular majority. Every individual queried bit reduces to a last bit by truncating the input above that bit and padding its **low** end with zeros, which delays the trajectory. All queries can therefore use one common length $n+r$ or any larger polynomial length. This proves the nonuniform lower bound for the last bit and hence for the full forward map. In fact a polynomial-size family on any unbounded sequence of lengths would contradict the dimension argument there by taking the largest suitable odd $n$.

[P] **Integer inverse last bit, short proof.** For an arbitrary $n$-bit word $w$, append $r$ zeros, then compare with the same extension having bit $n$ toggled to one. Divide the difference modulo $2^{n+r}$ by $2^n$. Formula (11) gives $-d a^{-|w|-1}\bmod2^r$. The top $r$ bits of the two answers suffice since the lower bits coincide. Again lookups and low-end padding compute majority, or $\mathrm{MOD}_3$, from last-bit queries. This proof applies for every fixed odd $d$.

[P][R] **A literal inverse projection.** The inverse also has a one-call $\mathrm{MOD}_3$ reduction. For $m$ source bits choose $\eta=1/(100m)$, $H=(100m)^2$, $L_0=64\lceil\log_2(4H)\rceil$. Make an inverse word of polynomial length $t$ with ordered ones numbered $s=1,2,\ldots$. The $s$th one can move between positions $j_s$ and $j_s+1$. Its normalized contribution change in $\mathbb R/\mathbb Z$ is
$$
                 \Delta_s=-d\,2^{j_s}(a^{-s}\bmod2^t)/2^t .
$$
[P] Place enough initial fixed ones to ensure $a^s>|d|H$ at every movable pair. For each source bit and each harmonic $1\le h\le H$ reserve $L_0$ separate pairs. Give each such $s$ a disjoint segment of length $3s+4$ in increasing order. Append a buffer of $5+\lceil\log_2(2|d|H)\rceil$ positions, fixing all but the last five to zero. All unused positions in the segments are fixed to zero. This fixes $t$ before choosing positions.

[P] At the start $j$ of its segment write $b=t-j$. An inverse $v_s$ of $a^s$ in $[0,2^b)$ satisfies $v_s/2^b=A/a^s+1/(a^s2^b)$ with $\gcd(A,a)=1$. Hence $\|h\Delta_s\|\ge1/(2a^s)$ there, using the size of $s$ and the buffer. Advancing the position doubles the phase. Until its distance is at least $1/8$ the distance doubles too, so some allowed position has $\|h\Delta_s\|\ge1/8$ with room for its neighbor. This uses $\log_2 a<3$.

[P] For each source bit separately take a random subset of its assigned changes, by independent fair inclusion. The sum $Z$ has $|\mathbb E e(h Z)|\le\cos(\pi/8)^{L_0}\le1/(4H)$ at every $1\le h\le H$ by the reserved group (use $\cos(\pi/8)<15/16$). Thus $\mathbb E F_{H+1}(Z-1/3)\ge1/2$ by Fourier expansion. Outside distance $\eta$ the kernel is at most $1/(4(H+1)\eta^2)<1/2$ by the sine formula. Fix a subset with error $<\eta$. At its pairs put $(1-x_i,x_i)$, leaving all other pairs at $(1,0)$. Each block has fixed count. The normalized inverse value is therefore its baseline plus $|x|/3$ with circular error at most $m\eta$. Choose the last five word bits so the all-zero-source baseline lies in $[3/4,3/4+1/32)$. This is possible by the triangular permutation on the remaining five positions. Their contribution does not depend on the source since the preceding count is fixed. The last inverse bit is now one exactly at weights divisible by three, using the three centers $3/4,1/12,5/12$ and the stated margins. This is a nonuniform literal projection. RS gives the lower bound independently.

[P] Multiplication by $2^{2m}$ delays the forward output. Even spacing alone also fails as a direct last-bit test. At width five the weight-two inputs $5=1+4$ and $17=1+16$ have $T^4(5)=1$ and $T^4(17)=10$, of opposite parities. The forward proof uses multiple queries and the triangular lemma. [H] A one-call literal forward mod-three projection remains unresolved here.

### 118.2. The conditional carry-free map

[P] Let $z$ be the polynomial variable, $U=1+z$ and $d\in\mathbb F_2[z]$ with constant coefficient 1. The actual map divides by $z$ on even polynomials and sends an odd $x$ to $(Ux+d)/z$. Interpret the masks $1,13,31,35$ in binary: bit $i$ of the integer mask is the coefficient of $z^i$ (Stage 2, E3). For example 13 is $1+z^2+z^3$ and 35 is $1+z+z^5$. Multiplication by $d$ intertwines $T_1,T_d$ and is invertible and linear modulo $z^t$. Thus the parity map for $d$ is the one for 1 precomposed by division by $d$. All these series operations are modulo the precision in use.

[P] At $d=1$ the first three bits are
$$
 x_0,\quad x_1+x_0,\quad x_2+x_0x_1+x_1+x_0
$$
over $\mathbb F_2$, by substitution. The mixed term refutes affinity. An affine permutation has affine inverse, so neither direction is affine. Multiplying by $U$ only on odd inputs is the nonlinear operation. An always-multiply rule $(Ux+x_0d)/z$ has a different even branch.

[P] **The inverse.** Exactly as in (11),
$$
     \Psi_t^{\rm ff}(w)=d\sum_{i<t}w_i z^i U^{-K_{i+1}}\pmod{z^t}.
$$
[P] The coefficient $[z^J]U^{-1-S}$ is $\binom{S+J}{J}\bmod2=\mathbf1_{S\,\&\,J=0}$. Indeed the negative-binomial identity follows from multiplying $S+1$ geometric series. Factoring $(1+z)^{S+J}$ by binary powers shows the coefficient is one exactly when every bit of $J$ occurs in $S+J$, equivalently when addition has no carry by considering the first carry. Prefix counts by parallel threshold comparisons, coefficient lookup and XOR give a uniform $\mathsf{TC}^0$ circuit. In detail, compare the count to every possible integer using majority gates padded with constants, test equality by neighboring comparisons, then use the bitwise disjointness test and the finitely many shifts for $d$. Parity of a list is likewise a union of its odd count tests.

[P] Choose a fixed power of two $B>\deg d$. Repeat each input bit $B$ times and append $B-1$ ones. For the resulting length $i$ and count $S=B|x|+B-1$, toggle the next bit between 0 and 1 and pad above by zeros. The XOR difference at index $i+J$ is $[z^J]dU^{-1-S}$. Set $J=B2^r$. All terms from $d_h$, $1\le h\le\deg d$, vanish since $J-h$ meets one of the low ones of $S$. The output is the complement of bit $r$ of $|x|$. Recovering the count via $O(\log n)$ such queries contradicts the majority lemma. This covers even a single last output by padding as before.

[P] **Forward computation and hardness.** For $d=1$ and $\deg x<n$, write $[\,\cdot\,]_{\ge n}$ for discarding the first $n$ coefficients and shifting down by $n$. In the analogue of (1) each numerator offset term has degree at most $n-1$. Thus
$$
      T^n(x+z^n u)=Y_K+U^K u,\qquad
      Y_k=[U^k x]_{\ge n},\qquad K=|\Phi_n^{\rm ff}(x)|.              \tag{12}
$$
[P] For every $k\le n$ in parallel form $u_k=U^{-k}Y_k\bmod z^{n+1}$. This is linear preprocessing over $\mathbb F_2$. Query the next $n+1$ parity bits for lifts $u_k$ and $u_k+U^{-k}$, truncated to the same precision. Accept $k$ if the two suffixes are all zeros and all ones. The correct candidate works since $T_1(1)=1$. Conversely the suffix permutation forces endpoints 0 and 1 modulo $z^{n+1}$, hence $U^{K-k}=1$ there. For $r\ne0$ the first nonconstant term of $U^r$ is at degree $2^{v_2(|r|)}$ by Frobenius and inversion. Thus $K=k$. These queries and XOR gates recover triangular majority, proving the forward last-bit lower bound. For general $d$ multiply the input to the oracle by $d$, truncated, to query the $d=1$ map.

[P] Formula (12) also gives $w_j=[z^j]U^{K_j}x$. Compute the transition table $k\mapsto k+[z^j]U^k x$ for every $j,k\le t$ (pad unused states with identity). Each entry is a parity of selected bits by binary expansion of $k$. Compose tables in a balanced tree using a parallel equality test and selection for each possible intermediate state. This takes polynomial size and depth $O(\log^2 t)$ with bounded fan-in, or $O(\log t)$ with unbounded AND and OR and an initial balanced XOR layer. Separate copies for all prefix products give every output bit. Counters suffice for a logspace simulation, recomputing each linear form. For fixed $d$, division by $d$ can be done by its fixed-length coefficient recurrence, or by XOR with the inverse-series coefficients (generated by the same recurrence in constant state). These descriptions also give logspace-uniform circuits. This is a positive parallel result for the carry-free rule, with no strict separation from the integer map inferred.


### 118.3. Evaluation in quasilinear time

[P] **No ordinary derivative lift.** In the binary integers write $\Psi$ for the inverse limit of (11). If $w=w_{<l}+2^l v$, then
$$
 \Psi(w)=\Psi(w_{<l})+2^l a^{-K_l}\Psi(v).
$$
[P] Suppose $\Psi$ had derivative $D$ at $w$. Compare $w$ with $w_{<l}+2^l u$ for $u=0,1,3$. Differentiability gives errors $o(2^{-l})$ in binary absolute value for the affine approximation, even when a comparison coincides with $w$. Subtract the $u=0$ equation and divide by $2^l$. This forces $a^{-K_l}\Psi(1)\to D$ and $a^{-K_l}\Psi(3)\to3D$. But $\Psi(3)-3\Psi(1)=2d(a-1)/a^2\ne0$ and multiplication by $a^{-K_l}$ preserves its absolute value. Contradiction. Both maps are isometries, so a derivative of $\Phi$ would be a unit and its reciprocal would be a derivative of $\Psi$ by substitution. This excludes ordinary differentiable Newton precision doubling at every point. It excludes no general circuit technique.

[P] **Binary splitting.** For $0\le x<2^t$ return $(w,K,y,p)$ with the word packed LSB first, $y=T^t(x)$ and $p=a^K$. Use direct steps at a fixed small size. Otherwise let $l=\lfloor t/2\rfloor$, $r=t-l$ and execute

~~~text
(u,h,y,p) = solve(x mod 2^l,l)
v         = y + p floor(x/2^l)
(w,k,z,q) = solve(v mod 2^r,r)
return (u + 2^l w, h+k, z + q floor(v/2^r), p q)
~~~

[P] The two lifts in (1) prove correctness by induction. Since $a,d$ are fixed, $O(t)$ bits suffice for every intermediate by the step recurrence, including multipliers. At a node of size $j$ there are a bounded number of $O(j)$-bit products, additions and splits. If multiplication cost $M(j)$ has nondecreasing $M(j)/j$ and $M(Cj)=O_C(M(j))$, the time is $O(M(t)\log(2t))$ by levels. For Karatsuba the three products of the two halves and their sums recover the cross term by two subtractions, yielding $O(t^{\log_2 3})$ for multiplication and the same order for the split algorithm by geometric summation. A depth-first traversal keeps $O(t)$ bits over the active path since sizes halve. With linear-space products this includes all scratch space. The usual dense implementation that scans a full array at each step takes quadratic time, including on the all-ones trajectory from $2^t-1$ for $3x+1$ (here “all-ones” refers to the first $t$ parity bits).

[P][R] **Simultaneous space and time with HvH.** In a multitape Turing machine, the model of HvH (Stage 2, M4), the cells visited by a time-$O(j\log(2j))$ routine cost at most that many bits. Use chunks of at most $B=\lceil t/\log_2(2t)\rceil$ bits for every large product. Apply HvH to all pairs of chunks separately. Sum shifted partial products by diagonals, accumulating one diagonal in $O(B+\log t)$ bits before writing its low $B$ bits and carrying the rest. Each diagonal has $O(1+j/B)$ terms and the carry is bounded by the same order times $2^B$ up to a constant. For $j\ge B$ this costs $O((j/B)^2 B\log(2B))$ time per product and $O(t)$ workspace shared across calls. At level $i$ with node sizes $O(t/2^i)$ the large-product costs sum to $O(t^2\log(2B)/(2^i B))$, totaling $O(t\log^2(2t))$. For smaller products use HvH directly at cost $O(t\log(2t))$ per level. Even scanning the entire input to a large product per chunk pair costs $O(t)=O(B\log(2B))$ per pair. This proves the simultaneous bounds, including the output. Materializing $t$ parity bits uses $\Omega(t)$ output space.

[P] **Parallel status.** The recursive right argument depends on the left result. This schedule does not give polylogarithmic depth. There is nevertheless a useful equivalence under polynomial-size parallel reductions. Given $\Phi$ one evaluates (1) in uniform $\mathsf{TC}^0$ with its word supplied.

[P] For an input $x<2^j$, set $y=T^j(x)$ and recover its parity simply as the low bit of that endpoint. To recover $w_j$ on the original long input $N$, apply this to $x=N\bmod2^j$ and XOR the result with bit $j$ of $N$ by the odd lift multiplier. Bit zero is given. All queries run in parallel. Thus forward parity and exact endpoints are equivalent for $\mathsf{NC}$ membership (including the usual logspace-uniform interpretation, since constant-depth majority can be simulated by balanced bounded-fan-in addition trees). [H] Integer forward membership in $\mathsf{NC}$ and any hardness for $\mathsf P$ under small reductions remain unresolved here. Neither the derivative argument nor a streaming lower bound separates $\mathsf P$ and $\mathsf{NC}$.

[C] The replay compares all four split components against direct iteration and powering, with entire parity words compared as integers. It exhausts lengths 1 through 11 and uses 15 further lengths through 16,384. The eight final inputs are zero, one, the full mask, the floor of $2^t/3$, the residue $-d/(a-2)$ forcing all odds, and three deterministic generated inputs. The implementation uses native arbitrary-precision arithmetic for each product and does not benchmark the HvH bound.

~~~text

3 1 ok 4214 tests. K,bits at t=16384 [(0, 0), (8192, 1), (16384, 25969), (1, 1), (16384, 25969), (8204, 12997), (8276, 13117), (8326, 13193)]
3 -1 ok 4214 tests. K,bits at t=16384 [(0, 0), (16384, 1), (8192, 12985), (8193, 12985), (16384, 1), (8279, 13116), (8261, 13094), (8116, 12860)]
3 5 ok 4214 tests. K,bits at t=16384 [(0, 0), (5462, 3), (5462, 8658), (5462, 8656), (16384, 25969), (8038, 12734), (8161, 12935), (8115, 12858)]
5 1 ok 4214 tests. K,bits at t=16384 [(0, 0), (6554, 2), (8192, 19022), (16384, 38041), (16384, 38041), (8250, 19150), (8111, 18833), (8131, 18876)]
~~~

### 118.4. How many bits must an online evaluator remember?

[P] **Model.** A deterministic levelled branching program reads once in the specified order. In the LSB-first model it emits each corresponding parity bit on its transition, with no access to prior output. The level index is free. State cost is log width, rounded up for whole bits. In the communication version Alice has the first $l$ bits and has emitted their outputs. Bob must compute the remaining $s=t-l$ outputs after her one message. We count the worst-case width of a fixed-length message. Infinite continuation means that the remaining length has no upper bound. These are ordered models. No unrestricted-order branching-program lower bound is meant.

[P] For $x<2^l$ write $y=T^l(x)$, $k=K_l(x)$. The exact finite width at the cut is
$$
 Q(l,s)=\#\{(y\bmod 2^s,a^k\bmod 2^s):0\le x<2^l\},              \tag{13}
$$
with $Q(l,0)=1$. Indeed the suffix output is $\Phi_s(y+a^k u)$, so equality of functions implies equality of intercept and slope by testing $u=0,1$ for $s\ge1$. Conversely these two residues suffice. Prefixes with the same residual function have the same next output for each next input and the same next residual by restriction. Merging them at every layer therefore realizes the widths simultaneously. Distinct functions need distinct messages. Infinite width $R_l$ counts the untruncated pairs since $a^k$ distinguishes $k$. Replace $2,a,+$ by $z,U,$ polynomial addition for the carry-free analogue. The order of $U$ modulo $z^s$ is $2^{\lceil\log_2 s\rceil}$ by Frobenius, including $s=1$.

[P] **Exact recurrence.** Begin with $\mathcal S_0=\{(0,1)\}$. For each $(y,p)\in\mathcal S_l$ and bit $b$ form $v=y+bp$ and insert $(T(v),p a^{v\bmod 2})$ in $\mathcal S_{l+1}$, deduplicating. For polynomials take $v(0)$ and $U$ instead. This enumerates precisely all pairs by the lift formula, so reducing each coordinate gives exact counts at any finite cut. For carry-free $y$ one has $\deg y<\max(k,\deg d)$ with $\deg0=-\infty$. Indeed $U^k x$ has degree $<k+l$, and every translated numerator term has degree at most $\deg d+l-1$. In particular $O(1)$ online bits would require a bounded number of these residuals, an assertion refuted sharply below.

[R] **Dossier check.** Theorem 85.1 of Dossier #11 (*Finite-Haar Memory*) is the digit entropy formula of which (14) is the constant-rule case (Stage 2, M5). Theorem 85.2 there defines $R_l$ by “the distinct continuation functions” on unbounded inputs and gives $\log_2 R_l=(\beta_*+o(1))l$ for the tripling rules here, $\beta_*\in[0.96532,0.96540]$. Test 125 treated a related congruence query. We give a common proof of the entropy input for the constant rules, including the polynomial version, to justify the exact finite-width comparison.

[P] **Digit entropy lemma.** Use one of the following arithmetic settings. For integers put $\pi=a\in\{3,5\}$, $b=2$, $q=a$ and $d\ne0$ as above. For polynomials put $\pi=U$, $b=z$, $q=2$ with residue digits in $\mathbb F_2$. In each case $\pi$ is prime, $b$ is a unit at $\pi$ and the digit group is cyclic of prime size $q$. Entropies are in bits, $H_2(p)=-p\log_2 p-(1-p)\log_2(1-p)$. Conditional on exactly $k$ ones in a uniform length-$l$ word with $k/l\to p\in(0,1)$,
$$
 H(y\bmod\pi^k\mid K_l=k)=
       \big(\min(H_2(p),p\log_2 q)+o(1)\big)l .                    \tag{14}
$$
[P] We detail the entropy argument because the two residue systems have different carries. We use the chain rule, obtained by substituting joint probability as marginal times conditional probability in $-\sum p_i\log_2 p_i$. Conditioning lowers entropy by concavity of that sum, with strict concavity for distinct probability vectors. The upper bound by log support follows by averaging all permutations. These facts suffice for finite alphabets. Countable instances below follow by truncation or summation of absolutely convergent geometric tails.

[P] Take independent geometric gaps $\Pr(G=g)=p(1-p)^{g-1}$ for $g\ge1$, $S_i=\sum_{j\le i}G_j$, and in the $\pi$-adic digit ring form
$$
 X=\sum_{i\ge1}d\pi^{i-1} b^{-S_i}=A_n+\pi^n b^{-S_n}X',
$$
where $A_n$ is the first $n$ terms and $X'$ is an independent copy. These are the reverse distances of ones, the last bit at distance 1. Write $H_j(X)=H(X\bmod\pi^j)$, $h_j=H_{j+1}(X)-H_j(X)$. Conditioning on the first gap gives $h_{j+1}\ge h_j$, since thereafter a fixed translation and multiplication by a unit preserve every prefix entropy and the initial factor $\pi$ shifts by one digit. Thus $h_j\uparrow h\le\log_2 q$. Also $H_n(X)\le nA$, where $A=H_2(p)/p$ is one gap's entropy by the geometric series. Hence $h\le A$.

[P] Fix a sufficiently large integer $C$. At precision $Cn$ and given $S_n$, $A_n$ determines the gaps whenever $S_n\le C_0 n$, for fixed $C_0>1/p$ and $C$ sufficiently large relative to $C_0$. Indeed $b^{S_n}A_n$ is an integer of magnitude at most $|d|n a^n2^{S_n}$ or a polynomial of degree $\le\deg d+n+S_n$. Its residue therefore identifies it for large $n$. Equal numerators would give the same preimage of endpoint zero for the length-$S_n$ word by (11) or its polynomial form, hence identical words and gaps. The tail $S_n>C_0n$ costs $o(n)$ in information because the information of a gap vector is $O_p(n+S_n)$ and the geometric generating function $pu/(1-(1-p)u)$ gives exponential tails by Markov at $u>1$ near 1. Also $H(S_n)=O(\log n)$ by comparison with a geometric variable of mean $n/p$ (the inequality $-\sum p_i\log p_i\le-\sum p_i\log q_i$ follows from $\log v\le v-1$). Consequently
$$
 H_{Cn}(A_n\mid S_n)\ge nA-o(n).
$$

[P] Suppose $h<\min(A,\log_2 q)$. The sum over $n\le j<Cn$ of the entropies of digit $j$ of $A_n$ given its lower digits and $S_n$ is at least $(A-h)n-o(n)$, since $X=A_n\bmod\pi^n$. Put $Z=\pi^n b^{-S_n}X'$. Conditional on $S_n$ the summands $A_n,Z$ are independent. With their respective lower prefixes exposed the new digits remain independent, and the carry into their sum is known. For each fixed $S_n$, the expected conditional digit entropy for $Z$ is $h_{j-n}\le h$ by the unit property. With conditional probability at least $1-2h/(h+\log_2 q)>0$ it is at most $(h+\log_2 q)/2$. Summed over $j$, the probabilities that the corresponding conditional entropy of the $A_n$ digit exceeds a sufficiently small fixed $\epsilon>0$ are $\gg n$, by the preceding lower bound and the digit capacity. These two events are independent given $S_n$.

[P] On their intersection convolution increases entropy over that of the $Z$ digit by a uniform positive amount. Indeed the convolution is a mixture of translates. Equality in concavity would make the second law invariant under a nonzero difference in the first support, hence uniform by primality. Compactness on the two closed entropy ranges gives a positive minimum gain. Elsewhere the gain is nonnegative. Knowing both lower prefixes and $S_n$ supplies at least as much information as the lower sum prefix. Thus
$H_{Cn}(X)\ge H_n(X)+H_{(C-1)n}(X)+\Omega(n)$, contradicting $H_j(X)=hj+o(j)$. This proves $h=\min(A,\log_2 q)$.

[P] To pass to exact weight, take a length-$B$ Bernoulli($p$) word read backwards with count $K$. Let $e_B(k)$ be the entropy of its reverse sum modulo $\pi^k$ given $K=k$ and $c_B(k)=\min(k\log_2 q,\log_2\binom{B}{k})$. The reverse sum at that precision equals $X\bmod\pi^k$ on extending the word by fresh bits. Then
$$
 H_{\lfloor pB\rfloor}(X)\le H(K)+\mathbb E e_B(K)+
       (\log_2 q)\mathbb E|K-\lfloor pB\rfloor|.
$$
[P] The first and last costs are $O(\log B)$ and $O(\sqrt B)$. Also $\mathbb E c_B(K)\le\min(pB\log_2 q,BH_2(p))$ by conditioning the word on $K$. Hence $\mathbb E(c_B-e_B)=o(B)$ and $\mathbb E e_B/B\to\min(p\log_2 q,H_2(p))$. For a uniform exact-weight length-$l$ word cut into reverse blocks of length $B$, condition on all block counts. The blocks are then independent and uniform within their counts. Given the earlier full blocks the next $k_i$ digits are a known translate and unit times the new block's sum, and later blocks vanish at that precision. Conditioning on earlier full blocks can only lower the chain-rule contribution. Each block count converges in law to $\mathrm{Bin}(B,p)$ for fixed $B$ by sampling without replacement. Ignore the last partial block, take $l\to\infty$ and then $B\to\infty$. This proves the lower bound (14). The matching upper bound follows from support and $\binom{l}{k}\le2^{lH_2(k/l)}$ by the binomial formula. Formula (1) identifies the reverse sum with $y\bmod\pi^k$. This completes the proof.

[P] **Widths.** For tripling set $p_*>1/2$ by $H_2(p_*)=\lambda p_*$, $\beta_*=\lambda p_*$. For the polynomial system set $p_F>1/2$ by $H_2(p_F)=p_F$, $\beta_F=p_F$. Both crossings are unique by strict decrease on the right half. For these two systems, with $\beta$ the corresponding value,
$$
 \log_2 R_l=\beta l+o(l),\qquad
 \log_2 Q(l,s)=\min(\beta l,s)+o(l+s),\qquad
 \max_{l+s=t}\log_2 Q(l,s)=\frac{\beta}{1+\beta}t+o(t).             \tag{15}
$$
[P] Indeed the integer endpoints satisfy $|y|=O_d(a^k)$ by (1), bounding the translated terms by a geometric sum over odd ranks. Polynomial endpoints satisfy the degree bound above. For a fixed $k$ the number of pairs is at most $\min(\binom{l}{k},O_d(q^k))$. Maximizing the exponent over $p$ gives the indicated crossing. Equation (14) at that slice proves the matching lower bound since the entropy cannot exceed the logarithm of the number of endpoints. At the finite cut, (13) gives the extra upper bound $(l+1)2^s$. For a lower bound take $l'=\min(l,\lfloor s/\beta\rfloor)$, pad with $l-l'$ initial zero bits, and use weight $k=\lfloor p_* l'\rfloor$ or $\lfloor p_F l'\rfloor$. The resulting endpoints number $2^{\beta l'+o(l')}$ and each residue modulo $2^s$ or $z^s$ loses at most a bounded factor by the endpoint size bounds. If $l'$ stays bounded the claimed additive error is automatic. Maximizing at $s\sim\beta l$ proves (15), or take subsequences of cut proportions for the upper bound.

[P] In particular the proposed $\beta_* t$ lower bound for a **finite** $t$-bit online stream is false. Width at the cut just before the end is at most $2(t+1)$ and even the best cut gives the smaller constant (15). With unbounded future length the dossier's rate per past bit is valid. For a width-only nonuniform machine residual indexing is free in the transition table. A uniform implementation retaining the endpoint and count has $O(t)$ bits, with no claim of an efficient optimal compressor.

[P] For quintuple $a=5$ the same lemma at $p=1/2$ gives $\log_2 R_l=l+o(l)$. Take the unique $p_5\in(0,1/2)$ with $H_2(p_5)=p_5\log_2 5$ (the quotient $H_2(p)/p$ decreases strictly by differentiation), and $\beta_5=p_5\log_2 5$. The same padding proof yields finite state bits at least $(\beta_5/(1+\beta_5)-o(1))t$ and at most $t/2+O(\log t)$ by (13). [H] The sharp finite rate for 5 is not determined by this squeeze.

[P] **Reverse order.** If inputs arrive MSB first but outputs must begin with $w_0$, nothing can be emitted before the final input because $w_0=x_0$. The $2^{t-1}$ high prefixes require different states, by bijectivity with a common last bit. Exactly $t-1$ bits suffice before the final transition if it can emit the entire answer. If all output is postponed until a separate post-input state, there must be $2^t$ such states and $t$ bits suffice. Strict synchronous output in this order is impossible for $t>1$. For either input order a machine that must hold the entire answer until the end is governed by the permutation bound. These distinctions also apply to the polynomial rules.

[C] The two groups of nine values below give $R_l$ for even $l=2,\ldots,18$ and maximum finite width for even $t=2,\ldots,18$. A slope of 0 denotes the conditional polynomial system. The recurrence was independently checked against every full suffix truth table for $l+s\le9$. Integer powers compare $n^n$ with $m^m(n-m)^{n-m}q^m$ to bracket $p_F,p_*,p_5$ respectively in $(7729,7730)/10000$, $(6090,6091)/10000$, $(4233,4234)/10000$.

~~~text
a d  R2 ... R18 ; maxQ2 ... maxQ18

3 1 4 12 38 127 438 1535 5425 19275 68835 ; 1 3 6 11 28 63 148 288 575
3 -1 4 12 38 127 438 1535 5425 19275 68835 ; 2 4 6 12 29 63 149 288 575
3 5 4 14 42 133 446 1545 5437 19291 68855 ; 1 4 8 15 38 74 149 284 561
5 1 4 16 61 237 924 3613 14172 55727 219628 ; 2 2 6 13 41 93 183 374 757
0 1 3 8 21 55 148 399 1083 2982 8269 ; 2 3 6 11 25 43 80 147 283
0 13 4 11 24 58 151 402 1086 2985 8272 ; 2 4 8 16 27 46 90 164 295
0 31 4 16 30 64 157 408 1092 2991 8278 ; 1 3 8 21 29 50 95 163 295
0 35 4 16 43 78 171 422 1106 3005 8292 ; 1 3 7 22 38 57 109 176 312
~~~

## Part III · Controls, elimination filter and replay

### III.1. Independent finite checks

[C] For odd $1\le n<2^L$, the following are exact total variations (unreduced fractions; the rows use $m=\lfloor(2/3-\eta)L\rfloor$ with $\eta=1/12,1/15,1/18$, so they illustrate the definitions and do not test the asymptotic power saving; Stage 2, M7) from uniform for the whole indicated binary suffix, and from (4) for the endpoint at $2m-2$ modulo $4$ and $9$. Columns contain $L,m,2m-2$ followed by numerator and denominator pairs. The suffix starts at $m+1$ and ends before $2m$. For the joint test the last two bits are reserved. Modulo 9 the gap weights for $j=1,\ldots,6$ are $2^{6-j}/63$ by geometric summation and the order of 2. The script checks the affine slope and translation against direct iteration for every parameter.

~~~text
12 7 12 0 4096 120960 65028096
15 9 16 1008 32768 4127760 520224768
18 11 20 8112 262144 26659080 4161798144
~~~

[C] Independent small inverse projections use eight variables, 16 adjacent swap pairs per variable in order starting at position zero, and five final free bits. Each row gives $a,d,t$, the five-bit tuning integer and eight 16-bit subset masks in decimal. Every pair starts with $(1,0)$, and a selected pair moves its one when that input is one. All 256 assignments of each row were checked directly by (11).

~~~text
3 1 261 13 51912 38428 30447 60781 19622 3531 24526 60727
3 -1 261 8 1 49061 54317 55024 52825 65442 32431 59145
3 5 261 13 1 62077 6000 54195 38167 19892 63613 64246
5 1 261 8 22008 9968 345 65361 43347 48128 52334 28914
~~~

[C] Further tests cover all 512 nine-bit inputs per rule for inversion and count recovery, power images through 15 bits, both valuation formulas through exponent 2,000 and the two $2^k\pm1$ identities through 200. The finite polynomial cycle lists from starts 1 to 63, in (minimum binary mask, period) form, are $(1,1)$ for offset 1, $(1,3),(13,1)$ for 13, $(1,4),(31,1)$ for 31, and $(1,5),(7,3),(13,2),(35,1)$ for 35. Integer cycle checks include the periods below. The steering test generated 512 increasing odd edges starting from 109, ending at a 307-bit integer.

### III.2. Five control families

[P] **Candidate mechanism and required margin.** If there is any missed positive start, take the least one $x_0$. No iterate can fall below $x_0$, since that would put it in the basin of 1. In particular (2) and its exact small-start counterparts exclude every square above 1 and every $n^2+1$, $n\ge1$, as a least failure. This encoder is restrictive only on its specified families. An impossibility theorem based on a count would need a strict bound below **one** candidate in every sufficiently high shell together with the lower range covered, or a proven positive lower mass of the relevant witnesses in the very same exceptional event. No such margin occurs. Complexity of the permutation over *all* inputs supplies no corresponding lower mass of non-descenders.

| Control | Dynamics and exact witnesses | Complexity and decisive test |
|---|---|---|
| $3x-1$ | [P][C] The cycles from 5 and 17 have periods 3 and 11. Odd squares now start with two odd steps since $3x-1=2\bmod4$ for $x=1\bmod4$. (5) still holds. | [P] Inverse $\mathsf{TC}^0$, both last bits hard, splitting and (15) persist. Multiplication by $-1$ on binary integers conjugates the two signs. Sign-blind cycle exclusion fails. |
| $3x+5$ | [P][C] The 187 and 347 cycles both have period 27 (Stage 2, M10). Odd squares above 5 still drop at step 2. Multiplication by 5 embeds the ordinary positive rule, and (5) still holds. | [P] The same circuit and memory results persist. Any route using the first odd-square drop plus these resources alone accepts this control. |
| $5x+1$ | [P][C] The 13 and 17 cycles both have period 7. The fair log slope is $\tfrac12\log_2 5-1>0$, invalidating the negative-drift and fractional-moment steps. | [P] HAB, the order test, projection and splitting persist. Equation (14) proves linear state bits. No claim of a particular divergent positive integer is needed. |
| Conditional $\mathbb F_2[z]$ | [P][C] Division by $z$ replaces halving. The offset masks give the cycles above. There is no ordered real lower-record argument. | [P] Nonlinear branch choice survives without integer carries. Both last bits remain hard, yet (12) permits parallel evaluation and (15) gives a strictly different rate. |
| Bounded offsets | [P][C] For odd $x$ take $d(x)=1$ at $3\bmod4$, 7 at $1\bmod4$. Then $3x+d(x)=2\bmod4$ and the shortcut remains odd and exceeds $3x/2$. Using this change only on the forward ray from 109 needs $O(\log X)$ marked sources up to $X$. | [P] The dense steering rule already loses the parity permutation at length two, since both odd classes give $11$. The same failure occurs at length two on the sparse rule by comparing 109 with 3. No uniform inversion theorem for arbitrary tables follows. |

[P] In the last row the changes satisfy the prescribed $1\bmod6$ and size restrictions. On the sparse ray, every fixed finite path statistic of ordinary starts has the same limiting distribution as before: for a fixed number of steps the first edited state is $O(X)$ from inputs $\le X$, and each unedited backward level has at most twice as many sources as its target set. This gives $O_h(\log X)$ affected starts. The same conclusion holds on fixed-degree polynomial parameters and primes after using the appropriate input bound, eventual injectivity and the prime count. It need not hold for exponential sequences.

### III.3. Theorem M audit

[R] The class names follow the meta-barrier catalogue (M) of the header, Dossier #12 ([`multiplicative-threshold-and-local-limits.md`](multiplicative-threshold-and-local-limits.md)) and the number-field controls of Dossiers #19 and #22. [P] The logical principle used here is that a conclusion false in a control cannot follow solely from premises shared with that control. Different conclusions can require different controls. A second cycle alone does not refute absence of divergence.

| Class | Result of applying the filter |
|---|---|
| F0, periodically linear systems | [P] Even a periodic bounded-offset table can force every odd start to grow. No uniform termination inference survives. |
| F1, closed local information | [P] The parity permutation sees every word, and unit rescaling by $d$ conjugates the constant-offset rule with that for 1 on binary integers. The inverse formula and circuit classification retain no order condition on a single missing positive orbit. |
| F2, stability under edits | [P] The ray preserves fixed-window limiting laws. Even a finite change $d(5)=d(11)=7$ creates the shortcut loop $5,11,20,10,5$. |
| F3, bounded offsets | [P] Constant $d$ is essential to (1) with a common $C_j$ and to the lifting arguments. The explicitly growing odd ray rules out a bounded-offset extension of the global claim. |
| F4, exceptional mass | [P] A power-small proportion may contain individual witnesses. A failure of reaching 1 need not be a failure of reaching a growing threshold. In particular a predecessor basin does not automatically supply a positive fraction of never-dropping starts. |
| F5a, rational word identities | [P] Repeating any word gives the binary rational solution $dC_t/(2^t-a^{K_t})$ from (1), with odd denominator and the required word by (11). Integer positivity and divisibility are extra conditions. |
| F5b, fixed rank | [P] No finite circuit count, finite word table, or finite test of exponent values is extrapolated to unbounded rank. |
| F6, equivalence and components | [P] The whole-peak criterion explicitly retains the unknown unbounded mass. Even its vanishing would be a relative-frequency conclusion. |
| F7, termwise cancellation | [P] The estimates use either averaged slopes or genuinely small real leading coefficients. They estimate blocks, with no pointwise detection of a missing residue at the entropy scale. |
| F8, entropy and capacity | [P] The proof of (14) takes the minimum of two capacities. The sign change at slope 5 prevents importing negative-drift descent by parity bijectivity. |
| F9, blindness to lifts | [P] A prescribed finite set of residues cannot replace the actual endpoint in the real comparison. The term $\lfloor\alpha P(n)\rfloor$ and its bounded displacement are essential. |
| F10, inverse attachments | [P] A state histogram or limit law does not attach every backward edge to the component of 1. The split algorithm retains an exact finite path but does not decide its infinite fate. |
| F-REC, shared records | [P] In (7) all arms see the same $z$. Only conditional one-arm bounds and sums of failure probabilities are used. The product in (4) uses disjoint bits of one fair segment. |
| F-LOC, local limits | [P] Remote steering is invisible at fixed radius. The late-visit proof uses additional real-scale transport and still leaves the mass at infinity. |
| F11-NF, number-field extensions | [P] The polynomial rescaling theorem uses genuine ordered integer intervals, real size, and the exact rational slopes. Norm data at 2 and 3 alone give none of those comparisons. [R] The escaping norm controls are Dossier #19 (Test 133) and Dossier #22 (Test 138). |

### III.4. Elimination filter and open gaps

| Proposed inference | Decision and boundary |
|---|---|
| Square sampling stops at $\log_2 Y$ | [P] Rejected for descent by (5), and for suffix mixing by (3). Whole-word variation still has the support obstruction. |
| Arbitrarily slow descent proves reach-one | [P] Rejected as a uniform implication. The fixed barrier cannot be interchanged with a growing one. [P][R] The growing-barrier conclusion uses Pair and Lift. |
| BV by itself gives growing-modulus variation at level $1/2$ | [P] The stated maximum-error argument loses a factor of the modulus. Counting atypical starts and the shift sieve suffice for the prime results here. |
| The full peak is always given by the local walk | [H] The precise remaining hypothesis is zero relative mass of unbounded orbits. The unconditional law concerns the specified windows. |
| Exponential starts are all governed by binary periods | [P] Rejected by deterministic opposing runs for $2^k\pm1$. |
| An unconditional carry-free versus integer $\mathsf{AC}^0[2]$ separation | [P] Rejected. The conditional multiplier preserves hardness. The online constants do separate these tasks. |
| Infinite continuation yields $\beta_* t$ bits at finite horizon | [P] Rejected by exact residual merging. The sharp constant is $\beta_* /(1+\beta_*)$. |
| A sequential right subcall proves parallel hardness | [P] Rejected as an inference about other algorithms. [H] A polylogarithmic-depth integer evaluator or a meaningful parallel hardness reduction is still missing. |

[H] **Ranked gaps for a global engine.** (1) A mechanism must force a least missed positive start, or enough equally obstructed points, into a tested family. Neither accessible powers nor sparse sequences do this. (2) It must persist at the fixed terminal set and distinguish its actual integer attachments for exactly $+1$. (3) For a peak-based route, vanishing escape frequency on thin samples would still need a pointwise upgrade and a separate exclusion of other bounded cycles. The complexity results are permanent finite computation statements. They supply none of these three implications.

### III.5. Bounded replay

[C] The Stage-1 bundle consists of one C census program, five Python scripts (`split.py`, `widths.py`, `laws.py`, `audit.py`, `extras.py`), their six expected outputs, a table-against-text checker and a POSIX replay driver (Stage 2, M9). The driver compiles with `gcc -std=c11 -Wall -Wextra -Werror -O3`, runs `census` for rows 0–10 and offsets $1,-1,5$, runs the split check for $(a,d)\in\{(3,1),(3,-1),(3,5),(5,1)\}$ and the four scripts, compares each output byte for byte with its expected file, and then checks the manuscript tables and the internal census totals. Every child runs under `ulimit -v 240000` and `timeout 12s`. The C compiler must support unsigned 128-bit intermediates. The Python scripts use integer operations only.

[P] The row indices of `census` in order mean square, square plus one, square plus two, cube, fourth power, prime, $2^k-1$, $2^k+1$, $3^k-1$, $3^k+1$, $5^k$. Numerical counts are finite evidence. The arguments for asymptotic statements are the proofs above.

## Part IV · Stage-2 referee record

### IV.1. Errata absorbed

| ID | Class | Location | Correction |
|---|---|---|---|
| E1 | Repairable | Header, scope, §117.4 | Stage 1 cited (Pair) and (Lift) with display names and named only C1332 as a dependency of (Lift). The checked sources are rStation collatz papers 124 v1 and 355 v1, cited here by author handle as in Dossier #20. (Pair) Lemma 2 (5) imports Leen's Zenodo estimate. (Lift) C1355 (1) depends on ledger items C64, C1326 and C1332, and C1332 carries ineffective constants. Both statements were checked verbatim, and their hypotheses ($b\le l/100$, $1\le j\le l/4$, small rounding ratio, integer canonical states with $k\ge0$) hold at every use in §117.4. An external-review flag is added. |
| E2 | Repairable | Abstract, §117.5, §117.6 | The "if" direction of the whole-orbit criterion and the prime transfer of Theorem 117.4 inherit (Pair) and (Lift). Stage 1 tagged them [P][R] but stated the equivalence as a single result. The "only if" direction (tightness) and the window laws are unconditional. Both points are now stated explicitly. |
| E3 | Repairable | §118.2, §118.4 table, §III.1 | "Coefficient zero first" was ambiguous. Under the string reading, masks 13 and 35 denote $1+z+z^3$ and $1+z^4+z^5$, and the max-$Q$ group of the table changes (13: `2 4 8 16 27 46 90 164 295`; 35: `2 3 8 23 38 57 110 173 297`). The table, the cycle lists and Stage 1 all use the reading where bit $i$ of the integer mask is the coefficient of $z^i$, now stated with examples. |
| E4 | Repairable | §117.1, consequences | "For $n^3$ … the law is exactly the uniform-integer law" holds for the first-drop law (2), with all and with odd parameters, and for the odd-parameter word law. It fails over all parameters for the full parity-word and peak laws, because $v_2(n^D)\in D\mathbb Z$. The scope is narrowed. Census row `cube` is consistent with both forms. |
| M1 | Minor | Scope, (Lift) | The endpoint interval in (Lift) is the affine image $3^p2^{-l}I+2^{-l}C$. The translation is $O((3/2)^l)$, negligible against the width in §117.4, so the iteration is unchanged. |
| M2 | Minor | §117.5 | An unclear sentence about "$1-\mu/2+\epsilon$" is rephrased: single-block sampling at level $1/2$ is no barrier for primes. |
| M3 | Minor | (RS) | ECCC TR19-089 (Bene Watts, Kothari, Schaeffer and Tal) restates Smolensky's theorem as its Theorem 32. The primary Razborov and Smolensky references are added. |
| M4 | Minor | §118.3 | HvH is a multitape Turing machine bound, and the space accounting now names that model. |
| M5 | Minor | §118.4 | Lemma (14) is the constant-rule case of Dossier #11 Theorem 85.1, now cited. The re-proof is kept for the polynomial setting. |
| M6 | Minor | §118.1 | "Uniform error bounded away below 1/2" is made precise as an error fraction at most $1/2-\epsilon$ under the uniform input distribution. |
| M7 | Minor | §III.1 | The total variations are unreduced fractions (for example $1008/32768=63/2048$). The rows use $\eta=1/12,1/15,1/18$ and illustrate definitions only. |
| M8 | Minor | Abstract | Decimal values $\beta_*/(1+\beta_*)=0.491193\ldots$, $p_F/(1+p_F)=0.435954\ldots$ and $\beta_5/(1+\beta_5)=0.495708\ldots$ are recorded (computed by the referee to 50 digits). |
| M9 | Minor | Title, scope, §III.5 | Internal wave labels and machine-specific paths are replaced by dossier and autopsy references, and the replay is described generically. |
| M10 | Minor | §III.2 | Both the 187 and the 347 cycles of $3x+5$ have period 27. |

[P] (Stage 2) Items checked with no change needed: every proof step of the derivative bound, the power images, (3), the Weyl-differencing estimate and the Fejér step, the path argument (6) with its backward choice of tolerances and union over integer displacements, the square collision bound, the pair and level-change offsets $|c|\le4M+2$ in (7), the domination steps of §117.4, the Selberg weights of §117.5 ($c_1=1$, $\sum c_dc_e/[d,e]=1/G$, $|c_d|\le d$), both directions of the whole-orbit criterion, the $2^k\pm1$ identities, the triangular majority lemma and the Razborov–Smolensky degree budget, both last-bit reductions with $r=\lceil\log_2(n+1)\rceil+2$, the literal projection constants ($\cos(\pi/8)<15/16$, $(15/16)^{64}<1/2$, $1/(4Q\eta^2)<1/4$, centers $3/4,1/12,5/12$ with margin $m\eta=1/100$), the carry-free reductions, the non-differentiability identity $\Psi(3)-3\Psi(1)=2d(a-1)/a^2$, the $O(t\log^2(2t))$ budget, and every inequality in the proof of (14) and (15). No quantifier-order, edge-case ($n=0,1$; $D=1$; $p=2,3$; $t,s=1,2$) or sign error was found.

### IV.2. Stage-2 verification record

[C] The referee code was written from the definitions in this text, without reusing Stage-1 programs. Each job ran under `ulimit -v 240000` and `timeout 12s`.

| Block | Independent recomputation | Checks |
|---|---|---|
| Census §117.8 | Own C program with checked 128-bit arithmetic for the 18 polynomial and prime rows. Own big-integer program, in 600 bounded chunks, for the 15 exponential rows. Each orbit is followed to a cycle element and then through one full turn. | 33/33 rows identical |
| First-drop laws (2) | Direct enumeration of $n\bmod2^{22}$ for $n$, $n^2$, $n^2+1$, $n^2+2$, $n^3$, $n^4$ with an exact slope test. A separate exact rational DP over counts with forced prefixes $1$ and $110$. Outward rounding to $10^{-12}$. | 13/13 printed rows; 51/51 rows through $k=80$; cube law = uniform law through 22 |
| Widths (13), (15) | Brute force over all $x<2^l$ for $R_l$ and every cut for $\max Q$. The residual truth tables equal the pair counts for $t\le10$, all 8 rules. Endpoint bounds $\lvert y\rvert\le(1+\lvert d\rvert)a^k$ and $\deg y<\max(k,\deg d)$ hold exhaustively. | 8/8 rows; 520 cut checks; 196,592 endpoints |
| Circuits §§118.1–118.2 | (11) and its carry-free analogue exhaustive at $t=12$ and $t=11$. The first three carry-free bits; the Lucas identity for $S<64$, $J<128$; forward two-query count recovery for $n=5,7,9$; inverse toggle identity; the carry-free $B$-repeat reduction; the forward query reduction (12) for $n\le6$; $w_j=[z^j]U^{K_j}x$. | 47,496 |
| Projection rows §III.1 | All 4 × 256 assignments. The word is built from the masks, inverted, and checked by **forward** iteration. The last inverse bit equals $[\lvert x\rvert\equiv0\bmod3]$. | 1,024 |
| Triangular lemma | Full column rank over $\mathbb F_2$ of the degree-$\le r$ evaluation matrix on the lower and upper pulled-back balls, for random triangular maps and for the actual $3x+1$ and carry-free maps, $n\le8$, all $r$. | 390 |
| §117.2 | Exact suffix and joint ($\bmod 4$, $\bmod 9$ against (4)) total variations for $L=12,15,18$. | 6/6 |
| Splitting §118.3 | Own recursive splitting against direct iteration. Exhaustive for $t\le11$ with base size 1. Random and extremal inputs at 21 lengths through 16,384, including the printed $(K,\text{bits})$ data. | 4 × (4,094 + 242) + 20 |
| Constants and controls | $p_F,p_*,p_5$ by bisection to 50 digits and by the exact integer brackets; $\beta_*\in[0.96532,0.96540]$; $\chi_{1/2}<97/100$; odd-square images and orders of 3 and 5 for $m\le15$; valuations through 2,000; $2^k\pm1$ identities, $\sigma$ bound and terminal states through 200; control cycles; the loop $5,11,20,10,5$; the 307-bit steering ray; the carry-free cycle lists. | 31 groups |

[C] Total: 0 mismatches. The Stage-1 replay separately reproduced all six outputs and the table check. The external inputs were checked in their primary texts: (BV) p. 11; (HAB) p. 16; (RS) TR19-089 p. 33; (HvH) journal page; (Pair) Lemma 2 (5); (Lift) C1355 (1) with its "Depends on" list; (PT) pp. 5 and 69.

**[H] `Collatz.Conjecture` remains OPEN.** Nothing in this dossier excludes a divergent orbit or a nontrivial cycle.
