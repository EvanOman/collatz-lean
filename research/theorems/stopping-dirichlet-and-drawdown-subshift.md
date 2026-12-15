# Stage-2 Certified Permanent-Theory Dossier #27 — Bivariate Stopping-Time Dirichlet Series $F_\sigma(s,z)$, $F_\tau(s,z)$, and the Bounded-Drawdown Subshift $X_M$: Natural Boundaries, Tauberian Laws and Thermodynamic Formalism

> **Epistemic status:** **STAGE-2 CERTIFIED WITH ERRATA ABSORBED.** An independent hostile cross-model referee audited every statement line by line. The complete Stage-1 replay passed on a copied bundle under `ulimit -v 240000` and `timeout 12s` per job (about 8 s), once the manuscript was placed where the manifest expects it (E1). It reproduced all eleven outputs byte for byte, together with the frozen statement digest. Referee code written independently from the definitions recomputed every finite claim with **0 mismatches** across 6,504 checks (§IV.2). These include all 1200 first-drop and survivor counts, the enclosure (2), the ladder identity through order 400, every moment bracket for $k\le25$ and $j\le80$, a second certificate for the zero-free residue factor, all 246 rows of the hitting-time census, the frequency staircase and all seven 11-digit entropy brackets (with a different tail bound), and a stress test of the integer rank argument on 28 further offsets. No theorem, constant or table changed. The eight errata (§IV.1) concern sources, dependency versions, declared conditionality and tags.
>
> **Markers:** [P] paper proof given here; [C] bounded exact computation; [R] attributed input; [H] open question or unproved inference. A tag governs its paragraph, including displays, or a whole labeled proof until the next tag. A proof using identified inputs is tagged [P][R]. An implication proved from [H] does not certify [H]. Stage-2 additions are marked "(Stage 2)".
>
> **Dependency map ([R]):**
> - **(Sch)** Yu. Bilu, *The many faces of the Subspace Theorem [after Adamczewski, Bugeaud, Corvaja, Zannier…]*, Séminaire Bourbaki 967, Astérisque **317** (2008), 1–38, [Theorem 2.3 (Schlickewei)](https://numdam.org/item/AST_2008__317__1_0.pdf). Used only in §123.3.
> - **(Rh)** G. Rhin, inequality (8), as quoted in J. C. Lagarias and K. Soundararajan, *Benford's law for the 3x+1 function*, J. London Math. Soc. **74** (2006), [arXiv:math/0509175](https://arxiv.org/abs/math/0509175), (5.11): $|u_0+u_1\ln2+u_2\ln3|\ge C\max(|u_1|,|u_2|)^{-7.616}$. Gives the two-log exponent $A=7.616$ used in §§123.2, 123.6, 123.7 and 124.5 (Stage 2, E4).
> - **(Tao)** T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, Forum Math. Pi **10** (2022) e12, [arXiv:1909.03562](https://arxiv.org/pdf/1909.03562#page=35), §7.1, Lemma 7.2 and Proposition 7.3, (7.10) (PDF p. 35 of v7). Used in §123.10 through its marked form.
> - **(DLMF)** [NIST DLMF §25.11(i), (iv), (vi), (25.11.17)](https://dlmf.nist.gov/25.11). Hurwitz zeta pole and parameter derivative, §123.5.
> - **Internal, Stage-2 certified:** Dossier #7 Theorem B ([`haar-table-natural-density-mazur.md`](haar-table-natural-density-mazur.md)), positivity of the basin density; Dossier #19 ([`extremal-trees-sumsets-and-quadratic-countermodels.md`](extremal-trees-sumsets-and-quadratic-countermodels.md)), extremal growth $L_*,U_*$; Dossier #21 ([`rotating-local-limit-and-fusion-graphs.md`](rotating-local-limit-and-fusion-graphs.md)), Theorem 109.2, §2(a), §4 and the §5 bound $\Delta<16/25$; Dossier #23 ([`orbit-height-laws-and-dirichlet-boundary.md`](orbit-height-laws-and-dirichlet-boundary.md)), Theorem 114.1; Dossier #24 ([`harmonic-measure-and-hurwitz-quaternions.md`](harmonic-measure-and-hurwitz-quaternions.md)), Theorem 115.6 and §5.1; the CSR dossier ([`csr-continuation-equidistribution.md`](csr-continuation-equidistribution.md)), context for §123.3; Test 89 ([`../autopsies/wave95-c62-stern-brocot-and-thm88ap.md`](../autopsies/wave95-c62-stern-brocot-and-thm88ap.md)), Christoffel exclusion, context for §124.8.
> - **Background only:** [`../../docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and [`../../docs/STATUS.md`](../../docs/STATUS.md) (Tests 148–149); the frozen statement `Collatz.Conjecture` in [`../../Collatz/Statement.lean`](../../Collatz/Statement.lean) (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). The Stage-1 report is [`../autopsies/wave114b-c123-stopping-dirichlet-and-c124-drawdown-subshift.md`](../autopsies/wave114b-c123-stopping-dirichlet-and-c124-drawdown-subshift.md).
> - Everything else is proved inline.
>
> **External-review flag (Stage 2, E3):** Statements that use the **positivity** $p>0$ of the natural density of the basin of 1 rest on Dossier #7 Theorem B. These are the divergent boundary at $q=1$ in §123.9, the resonance consequence and the closed form of (18) in §123.11, and Theorem M, F4. For $3x+1$, Theorem B would supersede the published $X^{0.84}$ lower bound of Krasikov–Lagarias. Dossier #7 recommends external expert review before citing it as established literature, and the same caution applies here. **Existence** of $p$ (Dossier #21; re-derived in §123.10) rests on Tao's estimate through the same single-scale architecture.
>
> **Scope boundary:**
> - Part I studies population transforms of first-descent and hitting times: their absolute domains, continuation, natural boundaries, summatory asymptotics and exact tail criteria. No singularity of a population transform excludes a single exceptional integer.
> - Part II classifies the bounded-drawdown subshift by width: finite type, non-soficity, ground states, pressure, rates and the wide-strip constant. It also proves an integer height bound for positive $3x+1$ cycles. Symbolic admissibility is not integer realizability, as the escaping edited ray shows.

**[H] `Collatz.Conjecture` remains OPEN.** [P] The frozen question asks whether every positive natural number reaches 1 under halving and the uncompressed odd step. This dossier gives no proof of convergence, makes no kernel claims and excludes neither a divergent orbit nor a nontrivial cycle.

[C] The SHA-256 of `Collatz/Statement.lean` is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.

## 0. Findings and scope

- [P][R] **123.1–123.5.** The normalized Hurwitz cylinders have a meromorphic natural boundary, as does their first moment. A ladder factorization connects the unmarked counting function to Dossier #23 (Theorem 114.1). A residue equidistribution argument transfers the boundary to the Hurwitz weights. The proposed separate radii for the Taylor terms count a power of two twice.
- [P][R] **123.6–123.8.** For actual integers the first omitted period cancels the leading boundary amplitude in the damped regime. There is continuation through the open predicted strip for every nonzero $|z|\le1$, with a nonzero simple-pole residue. The count error there is little-oh of the natural cylinder scale when its power is positive. [H] The undamped *first moment* requires a new estimate on late successful starts. We give necessary and sufficient tail tests, including boundary membership for absolute convergence. An explicit universal exponent for those tails is unresolved.
- [P][R] **123.9–123.11.** The exact convex convergence test for the total clock uses finite cut spheres. It includes the nonunit rays, gives an evaluated half-line of the spectrum and recovers the collision exponent for $q>1$. On the real axis the basin transform has a full expansion from a renewal defect. A weighted defect gives the next coefficient of the time transform under a tail assumption. [H] A real double-pole equivalent alone does not establish a complex pole.
- [P][R] **124.1–124.7.** There is one transition from finite type to non-sofic, at $\log_2 3$. The frequency graph is a countable step function with genuine jumps. At the threshold the ground measure is Sturmian. At every larger finite width the selected ground measure has positive entropy. We give an exact renewal pressure, rates and the leading strip constant.
- [P] **124.8.** Positive offsets preclude literal membership of a periodic parity sequence in any finite-width shift. The corrected inequality gives symbolic height bounds. A separate order argument with integer arithmetic forces maximum at least $3m+2$ for a nontrivial positive shortcut cycle of minimum $m$.
[R] Scope was checked against `docs/METHODOLOGY.md` and `docs/STATUS.md` sections 1–2 through Test 147; this dossier is registered as Tests 148–149 (Stage 2, E8). In particular the old unmarked basin transform is Test 79, the real Christoffel extremum is Test 89, clock laws are Test 136 and the rational-cycle zeta and collision spectrum are Tests 141–142. We use no conjecture from the simultaneous Conway or tree-automorphism program. Dossier numbers below identify the exact inputs. Internal certified results are explicitly distinguished from external theorems.

### 0.1. Clock and gate

[P] We use $T_d(2u)=u,\ T_d(2u+1)=3u+(3+d)/2$ for $d=1,-1,5$. Thus the odd rule at an **odd argument** $x$ is $(3x+d)/2$. In particular the expression $(3u+2)/2$ at $2u+1$ would not even be integer-valued. For $+1$ each shortcut suppresses just the forced halving after an odd step, preserving hitting 1. Set $\sigma(n)=\inf\{j\ge1:T^j n<n\}$, $\tau(n)=\inf\{j\ge0:T^j n=1\}$, $B=\{\tau<\infty\}$, $A_k=\{\tau=k\}$. Empty infima are infinite. The $\sigma$ sums omit 1 and all failures, the $\tau$ sums include 1 with weight 1, also at $z=0$. Write

$$
 \lambda=\log_2 3,\quad a=\lambda-1,\quad c=1/\lambda,\quad
 \mu=1-\lambda/2,\quad \eta=H_2(c),\quad D=2^\eta,\quad R=1/D,
 \quad q=\Re s,\quad \rho=\log_2|z|,\quad \nu=\eta+\rho.
$$

[P] Explicitly, the two functions and first moments use

$$
 F_\sigma(s,z)=\sum_{n\ge2,\,\sigma(n)<\infty} z^{\sigma(n)}n^{-s},
 \quad F_\tau(s,z)=\sum_{n\in B}z^{\tau(n)}n^{-s},
 \quad Z_\sigma(s)=\sum_{n\ge2,\,\sigma(n)<\infty}\sigma(n)n^{-s},
 \quad Z_\tau(s)=\sum_{n\in B}\tau(n)n^{-s}.
$$

[P] $H_2$ is binary entropy in bits. Logarithms written $\ln$ are natural. $z=0$ is treated directly. Prime factorization gives irrationality of $c$. Unless specified, subscript $d$ is suppressed. Both first moments are formal $z$-derivatives at 1, with analytic differentiation only when justified.

[P] **Gate-0 specification.** A hypothetical obstruction to convergence gives a missing basin or an infinite parity trajectory. Neither a singularity in a population transform nor the admissibility of a word forces an impossibility for that witness. The respective missing inequalities would have to control a single exceptional integer despite averaging, or separate integer realizability despite symbolic feasibility. There is no positive separation margin from either family alone. The final tables test all proposed inferences. The work below is structural theory.

## Part I · Continent 123 (Test 148) — First-drop and hitting-time transforms

### 123.1. The two populations of words

[P] Write $K_j$ for the ones in the first $j$ bits, indexed from position 0. Every word of length $k$ corresponds to exactly one residue modulo $2^k$. The two lifts at the next stage change the endpoint by $3^{K_k}$, toggling its parity. With $i_t$ the position of the $t$-th one,

$$
 2^j T^j n=3^{K_j} n+d Q_j,\qquad
 Q_j=\sum_{t=1}^{K_j}2^{i_t}3^{K_j-t}.
 \tag{1}
$$

[P] Let $A^+_k$ count paths strictly above $K_j=cj$ through time $k$, with $A^+_0=1$. Let $N_k=|\mathcal R_k|$ count first crossings below at $k$. Then

$$
 N_k=2A^+_{k-1}-A^+_k,\qquad
 N_k>0\iff k=1\ \text{or}\ \lfloor ck\rfloor>c(k-1).
$$

[P] The last bit is zero, with $K_k=\lfloor ck\rfloor$. For supported $k>1$ the preceding walk is precisely the positive slice at that weight. On the support $N_k\asymp D^k k^{-3/2}$, and $A^+_k\asymp D^k k^{-3/2}$ at **all** positive lengths. This is the distinction in Dossier #21, §1 ([`rotating-local-limit-and-fusion-graphs.md`](rotating-local-limit-and-fusion-graphs.md)).

[P] **Proof of the estimates.** Use independent Bernoulli-$c$ bits. A path ending at excess $h=K_n-cn$ has probability $D^{-n}(c/(1-c))^h$. Any fixed central binomial atom at $h=O(1)$ is comparable to $n^{-1/2}$ by Stirling, and the maximum atom is $O(n^{-1/2})$. Either centered walk or its negative started at $x\ge0$ survives above zero to $n$ with probability $O((1+x)/\sqrt n)$. Indeed stopping at the first nonpositive value or $n$ bounds the surviving height expectation by $x+1$. At height $\ge b\sqrt n$ use this bound, below it use the maximal atom for the second half times $(b\sqrt n+1)$ times the first-half survival. Choose $b$ small so the recursive coefficient for large $n$ is below $1/\sqrt{2}$ and induct, enlarging the constant for small $n$. Splitting into thirds and reversing the last third now bounds the positive endpoint atom by $O((1+h)n^{-3/2})$ for $h>0$. The two survival events involve disjoint bits and the middle atom fills the remaining displacement. Conversely at any fixed positive central excess at least $1/n$ of words are positive by rotating after a minimum of partial sums. Summing the geometrically weighted upper bound and using the first central atom proves both assertions, with $n=k-1$ for first drops. In particular $\sum N_k2^{-k}=1$.

[C] `counts.tsv` gives all counts and exact cumulative first moments through 1200. The first 16 $N_k$ and the depth-80 value are

$$
 1,1,0,1,2,0,3,7,0,12,0,30,85,0,173,476,\qquad
 N_{80}=52028134169251235063 .
$$

[C][P] With $K=1200$ the enclosure is

$$
 \boxed{3.4926518521864<\sum_{k\ge1}kN_k/2^k<3.4926518521865.}
 \tag{2}
$$

[P] The live counts propagate by appending either bit and killing when $3^j<2^k$ at weight $j$. Under fair bits the survivor probability at $n$ is at most $(11/8)^n(4/7)^{cn}$ by Markov at $7/4$. Since $c>63/100$, set $r=(11/8)^{100}(4/7)^{63}<1$. For $n=K+100l+i,\ 0\le i<100$, the bound is at most $r^{12+l}$, so even the looser factor $7/4$ used in the tail sum is safe. Use $K\Pr(\sigma_{\rm coeff}>K)+\sum_{n\ge K}\Pr(\sigma_{\rm coeff}>n)$ for the omitted first moment. [H] Equating (2) with an empirical untrimmed mean requires a separate tail argument.

### 123.2. Exact corrections and the two meanings of absolute convergence

[P] For each prefix word put $I_j(n)=1$ if $(2^j-3^{K_j})n>d Q_j$ and zero otherwise. On the residue of a word of length $k$, define $J_k(n)=I_k(n)\prod_{j<k}(1-I_j(n))$ (positive $j$ only). Let $C_k(n)$ indicate $n\bmod 2^k\in\mathcal R_k$. Then

$$
 \begin{split}
 F_\sigma^{\rm cyl}(s,z)&=\sum_{k\ge1}(z2^{-s})^k
     \sum_{r\in\mathcal R_k}\zeta(s,1+r/2^k),\\
 F_\sigma&= F_\sigma^{\rm cyl}+E,\qquad
 E=\sum_{k\ge1}z^k\left[
 \sum_{\substack{r\in\mathcal R_k\\r\ge2}}r^{-s}
 +\sum_{n\ge2}(J_k(n)-C_k(n))n^{-s}\right].
 \end{split}\tag{3}
$$

[P] This is coefficientwise initially for $q>1$. At fixed $k$ the second inner sum is finite. Formula (1) gives its endpoints by rational inequalities, including equality cases. There is a stronger splitting

$$
 F_\sigma=F_\sigma^{\rm cyl}+L(s,z)+P_0(s,z),\qquad
 L=\sum_{k\ge1}z^k\sum_{2\le n<2^k}J_k(n)n^{-s},
 \tag{4}
$$

where $P_0$ is a **finite** Dirichlet polynomial in both marks, the $J-C$ differences for $n\ge2^k$.

[R] **(Rh)** We use Rhin's linear-forms inequality (G. Rhin, *Approximants de Padé et mesures effectives d'irrationalité*, Séminaire de Théorie des Nombres, Paris 1985–86, Progress in Math. **71**, Birkhäuser 1987, 155–164, inequality (8)), as quoted in J. C. Lagarias and K. Soundararajan, *Benford's law for the 3x+1 function*, J. London Math. Soc. **74** (2006), [arXiv:math/0509175](https://arxiv.org/abs/math/0509175), (5.11): $|u_0+u_1\ln2+u_2\ln3|\ge C\max(|u_1|,|u_2|)^{-7.616}$ for integers not all zero. (Stage 2, E4: this replaces a slide citation that could not be retrieved. Matveev's theorem, Izv. Math. **64** (2000), Corollary 2.3, gives the same qualitative bound.) With $u_0=0$ and nonzero coefficients $j,-K$, the form is nonzero by unique factorization and $K\le j$. Hence $|j\ln2-K\ln3|\gg j^{-A}$ with the explicit $A=7.616>1$. The case $K=0$ is immediate. This also yields $\|nc\|\gg n^{-A}$, with $\|\cdot\|$ distance to the nearest integer.

[P] At the first mismatch of actual and coefficient descent the previous prefixes have $3^{K_i}\ge2^i$, hence $Q_j/3^{K_j}\le K_j/3$. A mismatch forces $n|2^j/3^{K_j}-1|\le |d|j/3$. The two-log bound forces $n\ll_d j^{A+1}$. Any $J_k-C_k$ discrepancy has such a witness $j\le k$. This proves (4), including earlier negative-offset crossings and later positive-offset crossings. It strengthens the use of the same intercept observation in the CSR dossier ([`csr-continuation-equidistribution.md`](csr-continuation-equidistribution.md)), Theorem 6b. It says nothing comparable about all $n<2^k$.

[P] **Cylinder domains.** For $z\ne0$ the absolute domain of the original sum over $k\ge1$, $r\in\mathcal R_k$ and $m\ge1$, where $m$ indexes periods, is exactly

$$
                         q>1,\quad q\ge\nu .                       \tag{5}
$$

[P] The first included period already gives the lower bound in $k$, and the sum over $m$ is uniformly bounded after scaling for $q>1$. At equality use $k^{-3/2}$. Failure of $q>1$ is seen on the even integers. With continued Hurwitz functions as summands, the absolute domain in $(k,r)$ is instead $s\ne1,\ q\ge\nu$. The lower bound follows from §123.3 and the nonzero integral in §123.5, even if residues are summed before taking absolute values. At $s=1$ the regularized function $(s-1)F^{\rm cyl}$ has the same closed inequality. A factor $k$ for the moment makes $q>\nu$ strict in each version. At zero mark both unmarked first-drop transforms vanish identically by specialization.

### 123.3. A slice lemma for the residue moments

[P][R] **Theorem.** On the nonempty slices, $r/2^k$ with $r$ uniform on $\mathcal R_k$ tends to uniform measure on $[0,1]$. In particular $M_{k,j}/N_k\to1/(j+1)$ for each fixed integer $j\ge0$. This is consistent with the positive-prefix Weyl and fixed-continuation results in [`csr-continuation-equidistribution.md`](csr-continuation-equidistribution.md), Theorems 3, 3′ and 2′ (there partly modulo a Ridout hypothesis). Here is a direct proof with the terminal weight fixed.

[R] The only Diophantine input here is [Bilu, *The many faces of the Subspace Theorem*, Theorem 2.3 (Schlickewei)](https://numdam.org/item/AST_2008__317__1_0.pdf). For two independent algebraic linear forms at each of the places $\infty,2,3$, integer pairs with product of the six absolute values below a fixed negative power of their maximum norm lie on finitely many proper subspaces.

[P] **Proof.** Fix a nonzero integer frequency $h$. Use the Bernoulli-$c$ law conditioned on first crossing at $k$, an event of probability $\asymp k^{-3/2}$ on the support. The conditional measure is uniform. Formula (1) gives

$$
 r=-d\sum_{w_i=1}2^i3^{-K_i-1}\pmod{2^k}.
$$

[P] Here and in the phase below a negative power of 3 denotes a modular inverse. Swapping $10$ and $01$ at $i,i+1$ changes the Fourier phase in turns up to sign by

$$
 \theta_i= hd\,3^{-K_i-1}/2^{k-i}\pmod1 .
$$

[P] This depends only on the past. With probability $1-o(1)$ under conditioning, $|K_i-ci|\le k^{2/3}$ simultaneously, by exponential binomial bounds before conditioning. On such paths every fixed positive-proportion interval $[b,e]$ in the middle third has an $i$ with $\|\theta_i\|\ge1/6$ for all large $k$. Otherwise the centered representatives satisfy $3^{w_i}\theta_{i+1}=2\theta_i$ as real numbers throughout (the difference is integral of modulus $<1$). Set $p=2^{k-e}\theta_e$, $X=3^{K_e+1}p$, $Y=X-hd$. Then $p$ is integral and $2^{k-b}\mid Y$ by the equalities back to $b$. Neither coordinate vanishes for large $k$, and $H=\max(|X|,|Y|)\le2^{k+o(k)}$ tends to infinity. Take $(X-Y,Y)$ at infinity and $(X,Y)$ at the two finite places. Their product is at most

$$
 |hd|H\,2^{-(k-b)}3^{-K_e-1}\le 2^{-(e-b)+o(k)}.
$$

[P] The forms have nonzero determinants. Each resulting line meets $X-Y=hd$ in at most one point, a contradiction.

[P] Divide the middle third into $J$ disjoint blocks of comparable length for fixed $J$. Pick the first such $i$ in the first half of each block. Require $K_i-ci>B_k=\lceil k^{1/10}\rceil$ and between $B_k/4$ and $3B_k/4$ ones in the next $B_k$ positions, starting with $i$, or skip this block. The probability of any skip tends to zero. Window counts follow from binomial concentration. For the height bound, at any interior position and permitted height $x$ the joint cost before conditioning is $O((1+x)^2 k^{-3})$ by the endpoint bound of §123.1 forward and backward from the penultimate bounded height, removing the last zero. For the backward bound the same thirds proof works with a bounded initial height. Summing over $O(k)$ positions and heights up to $B_k$ and dividing by the conditioning probability costs $O((1+B_k)^3/\sqrt{k})$.

[P] Given the prefix at the predictable site and the count in the window, all its permutations are equiprobable when eligible. Every ordering stays positive and leaves the endpoint fixed. The first two bits are mixed with probability at least $3/8$. Flipping each eligible mixed pair preserves the selection rules, the terminal event, and all other selected phases. Averaging the Fourier character over the resulting commuting flips bounds its magnitude in expectation by $\mathbb E[(\sqrt3/2)^m]$ where $m$ counts those mixed pairs. Conditioning successively from the last block (earlier indicators are already measurable) bounds this by $(1-\tfrac38(1-\sqrt3/2))^J+o_J(1)$, with additive error at most the sum of skip probabilities. Let $J$ grow. Vanishing of fixed nonzero harmonics gives uniform distribution by trigonometric approximation, then interval bracketing and uniform discrepancy by a fixed fine grid. This proves the theorem.

[C][P] `moments-01.tsv` contains exact rational endpoints for **every** $1\le k\le80,\ 0\le j\le80$ for $d=1$. Through 19 these are exact by enumeration. Above 19, set $B_0=8192$ and round down each fractional contribution $(-2^i3^{-t}\bmod 2^k)/2^k$ in the residue formula to a multiple of $1/B_0$. A cyclic histogram is propagated at each surviving weight. A one rotates the histogram by the rounded addend, a zero retains it if admissible. Stop before the forced last zero, retaining the required weight $K$. The histogram at bin $i$ implies a fractional value in $[i,i+K]/B_0$ modulo 1, enclosed by $[0,1]$ on wrap. Orders $9$–$80$ group 16 bins and extend the right endpoint by 15. All lane sums fit in 80 bits since at most $2^{79}$ prefixes are represented. No random sampling enters. The same endpoint rule applies to higher $j$. For $d=-1,5$ the phase proof uses the fixed nonzero multiplier $d$, so the limiting moment law is unchanged. The finite residue tables themselves depend on $d$.

### 123.4. Ladder singularities and a zero-free residue factor

[P] Put $G_j(w)=\sum_{k\ge1}M_{k,j}w^k$, $M_{k,0}=N_k$ (including the zero residue). Let $B_n=\sum_{l>cn}\binom nl$. Then

$$
 \boxed{1-G_0(w)=(1-2w)\exp U(w)},\qquad U(w)=\sum_{n\ge1}B_n w^n/n .
 \tag{6}
$$

[R] In Dossier #23, Theorem 114.1 ([`orbit-height-laws-and-dirichlet-boundary.md`](orbit-height-laws-and-dirichlet-boundary.md); odd offsets, per its erratum E6), $\exp U$ is the negative-offset positive rational-cycle zeta at zero tilt. The factor $1-2w$ and the marked transfer below are essential. We supply the needed singularity calculation.

[P] **Proof of (6).** Retain Laurent weight $u^{K_n}$ as well as $w^n$. Cut any word at its unique minimum of $K_j-cj$, including time zero. The left piece reversed is strictly negative in all nonempty prefixes, the right strictly positive. The full generating function $1/(1-w(1+u))$ is the product of these two meander series. Formal logarithms preserve the respective strict cones since they are closed under addition. The positive cone of the log is thus exactly the log of the positive meander series. Set $u=1$ to get $\sum A^+_nw^n=\exp U$. Apply the count recursion. This proof does not require tie-breaking at a rational slope.

[P] Write $t=\ln(c/(1-c))>0$, $v=c(1-c)$ and $w_m=R\exp(-2\pi i mc)$ for integral $m$. The tilted binomial law gives

$$
 \sqrt n\,B_nR^n=f(\{cn\})+o(1),\qquad
 f(x)=\frac{e^{-t(1-x)}}{(1-e^{-t})\sqrt{2\pi v}} .
$$

[P] Indeed sum the tilted probabilities above $cn$ with weights $e^{-t(l-cn)}$, use Stirling on fixed offsets and dominate the rest by the maximal-atom bound times a geometric tail. The Fourier integral $\hat f(m)=1/(\sqrt{2\pi v}(t-2\pi i m))$ never vanishes. Irrational rotation averages converge to integrals, first for harmonics by geometric summation and then for piecewise continuous functions by bracketing. Partial summation against $r^n/\sqrt n$ gives

$$
 \lim_{r\uparrow1}\sqrt{1-r}\,(w\partial_w)G_0(rw_m)
 =-(1-2w_m)e^{U(w_m)}\sqrt\pi\,\hat f(m)=:L_m\ne0 . \tag{7}
$$

[P] Here $w\partial_w$ acts at the displayed argument. The constant uses $\sqrt{1-r}\sum r^n/\sqrt n\to\sqrt\pi$ by a Riemann sum. $U$ converges absolutely on the circle, and $R>1/2$. This fractional derivative blowup at a dense set forbids meromorphic continuation through any arc. Each $G_j$ has the same radius $R$ and the same conclusion with $L_m/(j+1)$ by §123.3 and the summable-order bounds in §123.1. In particular $G_0$ is neither algebraic nor D-finite, since a nonzero polynomial-coefficient linear differential equation has only finitely many possible finite singular points, and algebraic functions satisfy such equations by finite-dimensionality over the rational function field.

[P][C] **Extra pole check.** $G_0(w)/w$ has positive real part on $|w|\le R$. We detail an interval certificate so the simple-pole statement includes complex marks even just outside the unit disk. [C] `residue.py` gives $0.517648<R<0.517649=:R_+$, $0.9499555<\eta<0.9499556$, and $\sum_{n\le400}B_n R_+^n/n<1.81$. Logs are enclosed via the odd-power expansion of $2\operatorname{arctanh}((x-1)/(x+1))$ with the first omitted term divided by $1-((x-1)/(x+1))^2$ as upper remainder.

[P] For Bernoulli-$c$ a bound for $n>400$ uses the binomial mode $l=\lfloor(n+1)c\rfloor$, $p=l/n\in(0.62,0.65)$. Stirling's inequalities give atom at most $e^{1/(12n)}/\sqrt{2\pi n p(1-p)}<1/\sqrt n$ since the likelihood is maximized at $p$. Thus the omitted tail of $U(R)$ is at most $(1-e^{-t})^{-1}\cdot2/\sqrt{400}<0.25$. Consequently $e^{U(R)}<8$ and $G_0(R)/R<2+7(2-1/R_+)<2.48$.

[C][P] The polynomial $V=\sum_{k=0}^{63}N_{k+1}w^k$ has $V(0.517648)>2.22$. On $|w|=R_+$ its real part as a polynomial in $x=\cos\theta$ exceeds $0.41$ at every $j/4096$ in $[-1,1]$ by exact scaled Chebyshev recurrence. Its derivative is bounded by $\sum k^2N_{k+1}R_+^k$ since $|\sin k\theta|\le k|\sin\theta|$. Half a grid gap costs less than $0.04$. By the harmonic minimum principle $\Re V>0.37$ throughout, and the absolute tail at $R$ is below $0.26$. This proves the check.

### 123.5. Hurwitz geography

[R] [NIST DLMF §25.11(i), (iv), (vi), especially (25.11.17)](https://dlmf.nist.gov/25.11) gives the simple pole of residue 1 and the parameter analyticity and derivative formulas used here. [P] With $u=r/2^k$ the Taylor expansion about parameter 1 has $j$-th term $\binom{-s}{j}\zeta(s+j)u^j$. Removable products are evaluated by limits. Thus the putative factor $G_j(z2^{-s-j})$ must be replaced by $G_j(z2^{-s})$. One safe interpretation of the rearrangement is

$$
 F_\sigma^{\rm cyl}(s,z)=
 \lim_{b\uparrow1}\sum_{j\ge0} b^j\binom{-s}{j}\zeta(s+j)G_j(z2^{-s}).
$$

[P] For $0<b<1$ there is uniform Taylor convergence on $bu\in[0,b]$, then dominated convergence in the cylinder domain by compactness of the parameter interval. No unregularized interchange at $u\uparrow1$ is needed.

[P][R] **Theorem.** The continued cylinder function is jointly meromorphic for $|z2^{-s}|<R$ with just the possible divisor $s=1$. Its residue is $P_\sigma(z)=G_0(z/2)$, nonzero for $0<|z|<2R$. Every fixed nonzero $z$ has the entire line $q=\nu$ as a meromorphic natural boundary. The same is true at $q=\eta$ for $Z_\sigma^{\rm cyl}=\partial_z F_\sigma^{\rm cyl}(s,1)$, whose pole at 1 has residue (2).

[P] **Proof.** Regularize the kernel as $H(s,u)=(s-1)\zeta(s,1+u)$. It and its $s$-derivatives are bounded on compact $s$ sets uniformly for $0\le u\le1$. Its integral is 1 by integrating the original series when $q>1$ and continuing. Local normal convergence proves the interior assertion, and the regularized series converges continuously even on the finite boundary. By §123.3 its slice mean is $1+o(1)$ locally uniformly in $s$. Uniformity follows from compactness of the family of continuous test functions. The derivative of the mean is bounded. At any $s_0$ with $z2^{-s_0}=w_m$, approach along $s=s_0-\log_2 r$. Multiplying $r\,d/dr$ of the regularized sum by $\sqrt{1-r}$ gives $L_m$ in the limit. Terms differentiating the kernel contribute $o(1)$ and the error from the mean costs $o(1)$ by $\sqrt{1-r}\sum r^k k^{-1/2}=O(1)$. The regularized function is bounded there, so a meromorphic extension would have to be holomorphic, impossible with this derivative. The points are dense on the line by irrationality, including all the imaginary translates. For the cylindrical moment the same computation applies directly to its value with an extra factor $k$, giving a nonzero fractional blowup, incompatible even with a pole. The proof also works in the $z$ variable at fixed $s$ after regularization. At $|z|=2R$, $s=1$ is on the boundary, so a nonzero radial residue limit there is not an isolated meromorphic pole.

### 123.6. The actual absolute domain from finite shell counts

[P] A boundary test is important here. An abscissa given by a root limit alone would leave equality ambiguous. For $k\ge1$, $1\le l<k$ let

$$
 b_{kl}=\#\{2^l\le n<2^{l+1}:J_k(n)=1\}.
$$

[P] These are finite arithmetic data, computable from (1) by a length-$k$ scan without an oracle for eventual descent. Put

$$
 d_k(q)=\max_{1\le l<k} b_{kl}2^{-ql},\qquad
 B_\sigma(q)=-\limsup_k k^{-1}\log_2 d_k(q)
$$

with empty maxima zero and $\log 0=-\infty$. For the equality test define

$$
 D_j(q,\rho)=\sum_{2^j\le k<2^{j+1}}\sum_{1\le l<k} b_{kl}\,2^{k\rho-ql}.
$$

[P] **Exact characterization for $z\ne0$.** Require $q>1$ and $q\ge\nu$. Intersect this with

$$
 \rho<B_\sigma(q)\quad\text{or}\quad
 [\,\rho=B_\sigma(q)\ \text{and}\ \sup_J\sum_{j=0}^J D_j(q,\rho)<\infty\,].
 \tag{8}
$$

[P] Indeed (4) is a disjoint split apart from finitely many terms. On a shell $n^{-q}$ is within a factor $2^{|q|}$ of $2^{-ql}$. There are at most $k$ shells in the maximum, so the root test and monotone summation prove both directions. The domain is convex in $(q,\rho)$ by Hölder. For $q>1$ the separate $q\ge\nu$ constraint is redundant because $b_{k,k-1}\sim N_k/2$ on the support by §123.3 and (4)'s intercept bound. Thus $0\le B_\sigma(q)\le q-\eta$. For $|z|\le1$ the actual absolute domain reduces exactly to $q>1$.

[P] More information is contained in the height of the smallest late successful start. Write $\gamma=\liminf k^{-1}\log_2\min\{n\ge2:\sigma(n)=k\}$ with empty minimum infinite. Then for $q>1$,

$$
 (q-\eta)\gamma\le B_\sigma(q)\le q\gamma,\qquad
 \lim_{q\to\infty} B_\sigma(q)/q=\gamma .
$$

[P] Indeed on shell $l$, $\sigma>l$ requires a positive coefficient prefix or one of $O(l^{A+1})$ small discrepancies. Hence $\sum_{k>l}b_{kl}\ll D^l l^{-3/2}$. Use this bound above the smallest possible shell at each $k$. Conversely along minima with exponent $<1$ the late terms include those minima, and for $\gamma=1$ use $B_\sigma(q)\le q-\eta$. In particular a single positive exponential tilt anywhere in the actual absolute domain is equivalent to a logarithmic upper bound for **finite** first descents, with no assertion about failed starts.

[P] For $0<|z|\le1$ the same shell estimate gives absolute convergence of $L$ at $q=\nu$, holomorphy to its right and continuity up to the line. Thus the actual $F_\sigma$ continues throughout $q>\nu$ with the exact pole in §123.5. At $|z|<1$ the first omitted period actually cancels the principal cylindrical boundary term. On supported slices the normalized $J_k$-measure of $n/2^k$ for $2\le n<2^k$ has limiting integral $1/(1-s)$ against $u^{-s}$ near the line $q=\nu<\eta$. To see uniform integrability, at distance $i=k-l$ from the top shell bound its normalized contribution by

$$
 C\,2^{-(\eta-q)i}(k/l)^{3/2}.
$$

[P] Split at $i=k/2$ and sum. The omitted $n=1$ is harmless. Unsupported slices contribute at most polynomially many exceptions of polynomial height, exponentially negligible after division by $D^k k^{-3/2}$. Consequently $(s-1)L$ has radial derivative limit $-L_m$ in the normalization of §123.5. The argument with derivatives of $u^{-s}$ costs just a logarithm. At $z=1$ there is a still simpler identity

$$
 F_\sigma(s,1)=\zeta(s)-1-\sum_{\substack{n\ge2\\ \sigma(n)=\infty}} n^{-s}.
 \tag{9}
$$

[P] If every start descends the right side continues globally. By induction that premise for $d=1$ would prove the conjecture. [H] No impenetrability claim for the actual series follows. Nor does cancellation of one radial coefficient establish analytic continuation to the left.

[P] For $|z|>1$ the precise extra issue is the abscissa of $L$. At real positive mark $u>1$ set

$$
 g(u)=\limsup_{l\to\infty}l^{-1}\log_2 \sum_{k>l} b_{kl}u^k .
$$

[P] With $\log_2 0=-\infty$, each inner sum is mathematically finite but requires information on eventual success. It dominates the first late shell along a subsequence, hence $g(u)\ge\eta+\log_2 u$. If $g(u)$ is finite, $L$ converges absolutely above it, giving continuation there with the stated pole whenever $g(u)<1$. This is a sufficient region for complex marks of that modulus as well. If $g(u)>\nu$ is finite, positivity forces a singularity of $L$ at that real abscissa. Indeed analyticity in a neighborhood lets one expand just to the right with radius crossing the abscissa. The Taylor coefficients in the leftward direction are nonnegative log moments, and monotone summation then gives convergence past the abscissa. If $g(u)=+\infty$ there is no initial half-plane of absolute convergence. [H] Equation (8) is a finite-data criterion with limits, not an evaluated universal curve for $u>1$. An asserted strip free of extra singularities for all growing marks would require new control here.

### 123.7. Mellin sums, oscillation test and the actual derivative

[P] For coefficients $a_n$ put $S(X)=\sum_{n\le X}a_n$. We use the exact Mellin–Perron pair $F(s)=s\int_1^\infty S(X)X^{-s-1}\,dX$ and inverse integral of $F(s)X^s/s$ on a right vertical line, with half weight at ties. For example insert a Gaussian factor $\exp(\epsilon s^2)$, interchange by absolute convergence and integrate the inverse Gaussian in $\ln X$ to obtain the smoothed step. Let $\epsilon\downarrow0$ by domination. We evaluate the sharp cut directly, which avoids any unproved uniform vertical growth or contour shift. All sums below count full endpoints.

[P][R] Put $l=\lfloor\log_2 X\rfloor$ and $S_z(X)=\sum_{2\le n\le X,\,\sigma<\infty}z^{\sigma(n)}$. For fixed $0<|z|\le1$,

$$
 S_z(X)=X P_\sigma(z)+
 \begin{cases}
 o_z(X^\nu l^{-3/2})&\nu>0,\\
 O_z(1)&\nu\le0 .
 \end{cases} \tag{10}
$$

[P] **Proof.** The incomplete period through $X$ at length $k$ differs from $XN_k/2^k$ by $o(N_k)$ on the support from uniform discrepancy, with integer endpoints absorbed. Through horizon $l+J$ the total extra cost of intercept corrections and deleting 0,1 is polynomial in $l+J$ (per-length cost $O(1+k^{A+1})$). For fixed $J$ and $\nu>0$, geometric summation gives error $o_J(X^\nu l^{-3/2})$ on this prefix. For the remaining starts, subtract the unweighted prefix from all starts, **keeping failures**. The result is bounded by

$$
 O(X^\eta l^{-3/2}2^{-(1-\eta)J})+o_J(X^\eta l^{-3/2}).
$$

[P] Multiply by $|z|^{l+J}$, add the analogous model tail, then let $J$ grow. When $\nu\le0$, $\sum N_k|z|^k<\infty$ and polynomial correction costs are summable with this weight at every length. This proves (10), excluding a nonvanishing $X^\eta$ secondary oscillation on the unit circle.

[P] The cylinders behave differently. At real $0<z<2R$ and $0<\nu<1$ their summatory function satisfies

$$
 S_z^{\rm cyl}(X)=X P_\sigma(z)
 -\sum_k z^k N_k\min(1,X2^{-k})+o(X^\nu l^{-3/2}).
 \tag{11}
$$

[P] Count $m\ge1$ by subtracting one whole period for $k\le l$ and using zero for $k>l$. The subtracted term is $\asymp X^\nu l^{-3/2}$ by bounded support gaps and the two geometric tails. It cannot be asymptotic to a fixed constant times that scale. Otherwise after differentiating the Mellin integral at $s=s_0+\delta$ at a nonreal resonant $s_0$, the constant-scale term contributes $O(1)$ by oscillation of $\int_1^\infty y^{-1/2}e^{-(\delta+i\Im s_0)y}dy$, and the little-oh costs $o(\delta^{-1/2})$. This contradicts (7) and §123.5. For the cylindrical first moment substitute $k$ for $z^k$, $\nu=\eta$ and $l^{-1/2}$ for $l^{-3/2}$ in (11) and the error, using the **undifferentiated** Mellin integral for the same oscillation argument.

[P] For the actual first moment let $S^{(1)}$ count finite times with their full weights. Define

$$
 Y(X)=\sum_{\substack{2\le n\le X\\ l<\sigma(n)<\infty}}\sigma(n).
$$

[P] Then, writing $E_1$ for (2),

$$
 S^{(1)}(X)-E_1 X
 =Y(X)-X\sum_{k>l} kN_k2^{-k}+o(X^\eta l^{-1/2}).       \tag{12}
$$

[P] This follows from the prefix discrepancy estimate weighted by $k$. The model tail is $O(X^\eta l^{-1/2})$. With a logarithmic successful-record bound $\sigma(n)\ll\log(2n)$ use the horizon $l+J$ in the same proof and then send $J\to\infty$ to obtain $o(X^\eta l^{-1/2})$ for the **whole** error. With $\sigma(n)=n^{o(1)}$ on successes the error is $O_\epsilon(X^{\eta+\epsilon})$ for every $\epsilon>0$. Both are conditional.

[P] **Growing marks and boundary differentiation.** Write $Y_z(X)=\sum_{2\le n\le X,\ l<\sigma(n)<\infty}z^{\sigma(n)}$. For $1<|z|\le 2R$ the same incomplete-period proof gives the unconditional decomposition

$$
 S_z(X)-XP_\sigma(z)
 = Y_z(X)-X\sum_{k>l}N_k(z/2)^k+o_z(X^\nu l^{-3/2}).
$$

[P] If $|z|<2R$ the model tail costs $O_z(X^\nu l^{-3/2})$, and at equality its absolute bound is $O(X/\sqrt l)$. Thus for $1<u<2R$, $g(u)=\nu$ is necessary and sufficient for $S_u(X)-XP_\sigma(u)=O_\epsilon(X^{\nu+\epsilon})$ for every $\epsilon>0$. Use the dyadic endpoint for necessity and sum the shell bounds for sufficiency, exactly as in §123.8. When $g(u)$ is finite the same argument gives $O_\epsilon(X^{g(u)+\epsilon})$ error at every complex mark of modulus $u<2R$ with $u>1$. For real $u>2R$ one has $S_u(X)/X\to\infty$ by keeping any finite prefix, taking its density and then letting the prefix grow. In fact its upper log-growth exponent is $g(u)$ by shell summation and the lower bound from late starts, since $g(u)\ge\nu>1$. The latter argument also gives the upper log-growth exponent $\max(1,g(u))$ for every $u>1$ (meaning $\limsup \ln S_u(X)/\ln X$). Indeed the early part is bounded by the model partial sum times $X$ plus $O_u(X^\nu)$, and even starts give linear growth.

[P] There is an additional boundary check at $|z|=1$. By (10), the Mellin transform of $S_z(X)-XP_\sigma(z)$ is absolutely integrable with measure $X^{-\eta-1}dX$. On approaching $s_0$ on the line horizontally, the derivative of the pole-subtracted transform is $o((\Re s-\eta)^{-1/2})$ by integrating the little-oh in (10) with one factor $\ln X$. Thus the leading fractional derivative singularities cancel there too, without differentiating the integer series in $z$.

### 123.8. Precisely what is missing for the strip of $Z_\sigma$

[P] Set $W_l=\sum_{k>l} k b_{kl}$ and $\omega=\limsup l^{-1}\log_2 W_l\ge\eta$. The inequality follows from the $k=l+1$ subsequence. The following are equivalent.

1. [P] $\omega=\eta$.
2. [P] $S^{(1)}(X)=E_1 X+O_\epsilon(X^{\eta+\epsilon})$ for every $\epsilon>0$.
3. [P] The ordinary moment series has an initial absolute half-plane and continues to $q>\eta$ with just the simple pole of residue $E_1$ at 1.

[P] For 1 implies 2 bound $Y(X)$ by $\sum_{j\le l}W_j$ and use (12). For 2 implies 1 use (12) at $X=2^{l+1}-1$. For 1 implies 3 differentiate coefficientwise in (4) as a formal marking, then use absolute shell convergence of the positive late derivative for $q>\eta$. For 3 implies 1 subtract the cylindrical moment and finite polynomial. The late Dirichlet series would be holomorphic for $q>\eta$, so its real abscissa cannot exceed $\eta$ by the positivity argument in §123.6. At $\omega=1$ the condition on the residue matters. Equivalently 2 implies 3 directly by the Mellin integral.

[H] The equality $\omega=\eta$ is not proved here. Fixed post-horizon statistics, even at every fixed additional length, leave $W_l$ unbounded by that argument. For example one abstract start per selected shell with time $2^{2l}$ changes all fixed-horizon counts by at most one per shell and ruins the mean estimate. This is a logical countermodel to inference from counts, not an orbit claim. The natural boundary of $Z_\sigma$ itself and any genuine further oscillations of its summatory function remain unresolved. In particular the numerical value (2) must not be used to assert the pole without 1 or equivalent tail information.

### 123.9. Total time and exact convex convergence tests

[P] Put $Z_k(q)=\sum_{v\in A_k,\,3\nmid v}v^{-q}$ and $H_k(q)=\sum_{v\in A_k}v^{-q}$. These are finite data from the unit-rooted cut tree. At $v$ append $2v$ and, if an odd integer $>1$, $(2v-d)/3$. Delete any edge back to 1. A nonunit has only the doubling child. Paths do not merge by determinism of the forward map. If $J_k^*(q)$ counts the weight of nonunit **odd** children at depth $k$, then

$$
 H_k=Z_k+\sum_{j=1}^k 2^{-(k-j)q}J_j^*,\qquad
 0\le J_j^*\le C_{d,q}Z_{j-1}.
$$

[P] The inequality uses comparability of a positive odd child and parent and the fact that the parent is a unit. The unit levels contain $2^k$. Thus the full series of absolute values converges exactly when the unit series does, since the latter requires $\rho<q$ and the intervening geometric sum is then finite. In particular the boundary is included precisely as follows. Define

$$
 b_\tau(q)=\liminf_k -k^{-1}\log_2 Z_k(q),\qquad
 C_j(q)=\sum_{2^j\le k<2^{j+1}}2^{k b_\tau(q)} Z_k(q).
$$

[P] The radius in $z$ is $2^{b_\tau(q)}$. All $\rho<b_\tau(q)$ are inside, all $\rho>b_\tau(q)$ outside, and equality is inside iff $\sup_J\sum_{j=0}^J C_j(q)<\infty$. The condition at $\rho=q$ always fails. This gives an exact countable test using positive finite polynomials. Equivalently, with $n_{kl}$ the number of depth-$k$ units in $[2^l,2^{l+1})$,

$$
 b_\tau(q)=-\max_{(x,h)\in\mathcal S}(h-qx),
 \quad \mathcal S=\{\text{limit points of }(l/k,\ k^{-1}\log_2 n_{kl})
            \text{ as } k\to\infty,\ n_{kl}>0\}.                 \tag{13}
$$

[P] All children are at most twice the parent, so $0\le l\le k$. There are just $k+1$ bins and replacing a weight by its dyadic endpoint costs a bounded factor. Compactness proves (13). The curve is concave, nondecreasing and 1-Lipschitz. The entire domain including convergent boundary points is convex by Hölder.

[P] For $q>1$ and $b=\liminf k^{-1}\log_2\min_{v\in A_k,\,3\nmid v}v$,

$$
 (q-1)b\le b_\tau(q)\le qb,\qquad b_\tau(q)/q\to b
 \quad(q\to\infty).
$$

[P] Sum the ordinary $q$-tail above the least vertex for the first inequality and use that vertex alone for the second. Thus positive $b_\tau$ at any $q>1$ is equivalent to $b>0$ and to $\tau(n)=O(1+\log n)$ on successful starts. Nonunits obey the same lower height exponent by the one odd step and initial halvings, or by convergence of the full series at a positive mark exponent. If $b=0$, the entire $q>1$ curve is zero and the boundary converges. At $q=1$, $H_k(1)\le1+k\ln2$ gives $b_\tau(1)\ge0$.

[P][R] (Stage 2, E6) Conversely $b_\tau(1)\le0$ by the upper half of (14) below, since $L_*(3)=2$. The boundary at $q=1,\ \rho=0$ diverges because the basin has positive lower natural density, which is imported from Dossier #7 Theorem B (see §123.10 and the External-Review Flag).

[R][P] Dossier #24, Theorem 115.6, equation (12) ([`harmonic-measure-and-hurwitz-quaternions.md`](harmonic-measure-and-hurwitz-quaternions.md)), identifies the **same** $\liminf$ for $+1$ with $-k^{-1}\log_2 M_k(q)$ in the liminf, $M_k(q)=\sum_{A_k}m(v)^q$ for normalized cone masses. Thus the collision radius is also the full hitting-transform radius. No identification of boundary summability from equality of exponential rates is warranted.

[R] A further evaluation uses the uniform extremal unit-tree result of Dossier #19, equation (1), sections 3.3–4 ([`extremal-trees-sumsets-and-quadratic-countermodels.md`](extremal-trees-sumsets-and-quadratic-countermodels.md); Lemma 105.1 and Theorem 105.2 for the lower bound). We state the imported result so this part is separable. For unit roots in $\mathbb Z_3$, counting all unit inverse words with weight $t^K$, the limiting $k$-th roots of the minimum and maximum are, respectively,

$$
 L_*(t)=\sup_{0\le f\le p_c} 2^{H_2(f)-\lambda f}t^f,\qquad
 U_*(t)=\max(1+t/3,t),
$$

where $p_c$ is the positive root $H_2(f)=\lambda f$. Dossier #19 is Stage-2 certified with errata. It is imported here, not re-proved.

[P][R: Dossier #19] (Stage 2, E5) Both inequalities and the boxed evaluation below depend on the imported $L_*,U_*$. For all three integer offsets

$$
 q-\log_2 U_*(3^q)\le b_\tau(q)\le q-\log_2 L_*(3^q),
 \qquad
 \boxed{b_\tau(q)=q-\log_2(1+3^{q-1})\quad(q\le\log_3(3/2)).}     \tag{14}
$$

[P] Indeed along a cut path with $K$ odds, $v=2^k3^{-K}\prod_{\rm odd}(1+d/(3x))^{-1}$. The sources are distinct positive integers, so the log of the correction is $O_d(\log(k+1))$. Its fixed real powers are subexponential. Upper-bound the word sum by the maximum, using division by the unit $d$ in $\mathbb Z_3$. For the lower bound start at 8 after three doublings. It is outside the forward cycle of 1 for each offset. No unit inverse path from 8 can visit 1 or turn nonpositive (for $+5$ the only positive parent admitting a nonpositive odd child is 1). Thus the full minimum applies there, with a fixed depth shift. The unconstrained optimizing frequency is $t/(3+t)$, below $p_c$ for $t\le3/2$. This proves (14). [P] (Stage 2, M7) Dossier #24, (14) already gives the upper bound $q-\log_2(1+3^{q-1})$ for the decay exponent when $q\le1+\log_3(p_c/(1-p_c))$. The new content of (14) is the matching lower bound from $U_*$, hence an exact value on $q\le\log_3(3/2)$. [C] (Stage 2) At $q=0$ the census growth $(|U_{40}|/|U_{30}|)^{1/10}$ is $1.3340,1.3335,1.3339$ for $+1,-1,+5$, consistent with $4/3$; this is not a proof. [H] The entire intervening and high-tilt spectra and general boundary summability are not thereby evaluated. In particular a finite census cannot decide $b>0$.

[C] `tau.tsv` tabulates $k=0,\ldots,40$ for all three offsets, full and unit slices, with exact counts, sum of vertices, minimum and directed bounds at $q=1,2$ in units $10^{-25}$. For each vertex the lower contribution is $\lfloor10^{25}/v^q\rfloor$ and the upper adds one. Here are depth 40 and the cumulative $q=2,z=1$ bounds through that depth, with both endpoints scaled by $10^{25}$.

| [C] $d$ | $\lvert A_{40}\rvert$ | minimum | lower | upper |
|---|---:|---:|---:|---:|
| $+1$ | 66763 | 283 | 16354103745434046705474527 | 16354103745434046705741551 |
| $-1$ | 57678 | 969 | 15072908913421958484816448 | 15072908913421958485047324 |
| $+5$ | 34587 | 823 | 13522588547566000198293039 | 13522588547566000198431422 |

### 123.10. The marked renewal input and its Mellin defect

[P][R] The following argument uses Dossier #21, Theorem 109.2, (1) ([`rotating-local-limit-and-fusion-graphs.md`](rotating-local-limit-and-fusion-graphs.md), §3), projected to the shortcut clock. (Stage 2, E3) Existence of the limit $p$ below is already certified in Dossier #21, §2(a), and $p>0$ for $d=\pm1,5$ in its §4. The derivation here is a consistency proof in the scalar shortcut normalization and carries the same dependence on Tao's estimate. We include the reduction and proof to specify exactly what kind of error can be differentiated. Let

$$
 U_j(h)=2^{-h}\#\{n\le2^h:\tau(n)=j\},\qquad (S U)_j=U_{j-1}
$$

with negative indices zero and $U=0$ for $h<0$. Define

$$
 D(h)=U(h)-\tfrac12 S U(h-1)-\tfrac12 S U(h+\lambda-1).
 \tag{15}
$$

[P] From here through §123.11 $D(h)$ denotes a vector, distinct from the scalar $2^\eta$. It vanishes below $1-\lambda$. For every fixed $A>0$,

$$
 \|D(h)\|_1\ll_A (1+h)^{-A}\quad(h\ge0).
 \tag{16}
$$

[P] In fact write $KU(h)=\sum_{g\ge1}2^{-g}S^gU(h+\lambda-g)$, $V U(h)=\tfrac12 S U(h-1)$. Then $D=(1-V)(U-KU)$. This step replaces geometric gaps by a two-term operator **without** assuming independence of the terminal target and parity.

[R] The external estimate used in proving (16) is [Tao, *Almost all orbits of the Collatz map attain almost bounded values*, §7.1, Proposition 7.3, (7.10)](https://arxiv.org/pdf/1909.03562#page=35). It bounds the expected exponential of minus $\epsilon^3$ times the number of sum-3 gap pairs at white sites by $O_A(n^{-A})$ for a sufficiently small fixed $\epsilon$ and primitive frequency. The following details explain the marked application.

[P][R] Take independent gaps $\Pr(g=l)=2^{-l}$ for $l\ge1$, $s_j=\sum_{i\le j}g_i$, $B_j=d\sum_{i\le j}3^{i-1}2^{-s_i}$ in reversed order. For any bounded mark $|f|\le1$,

$$
 |\mathbb E f(s_n)e^{2\pi i \xi B_n/3^n}|\ll_A n^{-A},\qquad 3\nmid\xi ,
$$

where dyadic denominators are inverted modulo $3^n$. Condition on pair sums and the final singleton, fixing the mark. The two sum-3 orders have phase difference $\xi d\,3^{2j-2}2^{1-s_{2j}}/3^n$ up to sign, exactly the white-site test with unit multiplier $d$. The conditional factors are independent, with modulus at most $\exp(-\epsilon^3)$ at these white sites. Apply (7.10).

[P] **Removing the top digit.** The joint law of $(s_n,B_n\bmod3^n)$ changes by $O_A(n^{-A})$ in $\ell^1$ upon uniformly resampling the top ternary digit. Stop the prefix when $s_j\ge\lambda n-C\log_2 n$. Except for $O_A(n^{-A-2})$ probability, $j\le0.85n$, overshoot $\le C_1\log_2 n$, and $|B_j|\le n^{C_2}$ as a real number. The gap generating function $u/(2-u)$ gives the first two bounds by exponential moments and a union bound. For the third, $\mathbb E(3/2^g)^\gamma<1$ for small $\gamma>0$ by negative log drift, so the absolute partial sums have bounded $\gamma$ moments by subadditivity. Choose $C>C_1+C_2+3$. Within a retained group $(j,s_j=s)$ the integers $2^s B_j$ have modulus below $3^n/2$ and are distinct. If two agree, take an odd terminal integer in the common congruence modulo $3^j$ and reverse the gaps. The same odd source results, and its forward valuations recover the gaps. Thus each prefix residue mass is at most $2^{-s}\le n^C3^{-n}$.

[P] For each remaining gap sum $\le4n$ convolve this prefix mass $\pi$ with the suffix scaled by $3^j2^{-s}$. On primitive frequencies the suffix bound just proved applies at depth $n-j$ with that sum indicator. Top-digit averaging deletes precisely those frequencies. Parseval and Cauchy–Schwarz bound the $\ell^1$ error by $O_L(n^{-L})(3^n\sum\pi^2)^{1/2}\ll_L n^{-L+C/2}$. Sum over polynomially many groups with $L$ large. Larger gap sums have exponentially small probability.

[P] **Peeling.** Restrict $U$ first to odd starts, denoting the result by $U^o$ with unchanged normalization. Take $m=\lfloor h/20\rfloor$ odd returns. Total gap $s>3m$ has exponentially small mass by the gap generating function and the parity bijection through $3m+1$ bits. A premature visit to 1 costs $O(2^{3m-h})$ by inverse branching. For any reversed word the endpoint is $y=3^m2^{-s}x+B_m$. Odd $y\equiv B_m\bmod3^m$ gives integral inverse steps by successive division by 3. The positive-source range can be replaced by $0<y\le Y_s=2^{h+\lambda m-s}$ at cost $O_d(1)$ lattice points per word of stride $2\cdot3^m$, since the endpoint translation is $O_d((3/2)^m)$. There are at most $2^{3m}$ words. Let $v(y)$ be the unit vector at its successful clock, zero on misses. Up to exponentially small $\ell^1$ error,

$$
 U^o(h)=\sum_{s\le3m,u\bmod3^m}
 \Pr(s_m=s,B_m\equiv u) S^s
 \frac{3^m}{Y_s}\!\!\sum_{\substack{y\le Y_s,\ y\ {\rm odd}\\y\equiv u\bmod3^m}}v(y).
$$

[P] Each normalized inner vector is bounded by 2 because $Y_s/3^m=2^{h-s}$. Resampling the top digit leaves $B_{m-1}\bmod3^{m-1}$ and the independent last reversed gap. Averaging the three lifts changes the normalization to $3^{m-1}/Y_s$. This is exactly the expansion of $KU^o$ with $m-1$ returns, peeling the first forward gap. For gap $>m/2$ discard its exponentially small mass. Otherwise the remaining cutoff is at least $5m/2$ and the same exponential tail and rounding estimates apply. Finally $U(h)=\sum_{l\ge0}2^{-l}S^lU^o(h-l)$ commutes with the peeling operator in the sense of convolution. Splitting at $h/2$ gives (16).

[P] **Consequences without clock moments.** Put $u(h)=\sum U_j(h)$, $d_0(h)=\sum D_j(h)$. Bounded translates of $u$ at heights tending to infinity are precompact locally in the uniform norm by the count estimate $|u(h+t)-u(h)|\ll |t|+2^{-h}$ for $|t|\le1$. Each limit $v$ satisfies $v(x)=(v(x-1)+v(x+a))/2$. Iterating and comparing binomial probabilities shifted by one gives $v(x+\lambda)=v(x)$ since the total difference is at most twice the maximal binomial atom. Then 1 is also a period, forcing a constant. Integrating (15) from $-\infty$ to $H$ shows the same constant for every subsequence,

$$
       p=\lim_{h\to\infty}u(h)=\mu^{-1}\int d_0(h)\,dh.
$$

[R] Positivity $p>0$ for these three offsets is imported from Dossier #7, Theorem B ([`haar-table-natural-density-mazur.md`](haar-table-natural-density-mazur.md)), equivalently Dossier #21, §4. **External-review flag (Stage 2, E3):** for $3x+1$ this is a positive lower natural density of the basin of 1, superseding the published $X^{0.84}$ bound of Krasikov–Lagarias. Dossier #7 itself recommends expert review before citation as established literature. Every statement below that uses $p>0$ inherits this flag. The constant-offset maps are finite Haar tables since the odd-slot map has invertible multiplier 3 after halving. The target 1 is its own positive odd ancestor of valuation $v_3(d)=0$. All three maps preserve positive integers.

[P] Moreover successful $\tau(n)/h$ concentrates at $1/\mu$ in the $2^{-h}$ counting measure up to $2^h$. Indeed iterate (15) to obtain $U(h)=\sum_{r\ge0}S^r\mathbb E D(h-Y_r)$ for the walk of steps $1,-a$ with equal probabilities. The remainder vanishes by positive drift. Its expected number of visits to any unit interval is uniformly bounded, by stopping at first entry and summing $\Pr(Y_j\in[-1,1])$, exponentially small for large $j$ by exponential moments. Thus (16) permits restriction to $h-Y_r$ in a fixed compact interval with arbitrarily small error. There $D$ has bounded clock support because only finitely many starts occur. For $|r-h/\mu|>\epsilon h$, visits to the compact interval have vanishing summed probability by the same exponential bounds (split at $2h/\mu$). This proves concentration without any moment assertion.

### 123.11. Abelian limits, a Tauberian converse and the next term

[P] For any set $B$, write $H(y)=\sum_{\ln n\le y,\ n\in B}1/n$. Then

$$
 tF_\tau(1+t,1)\longrightarrow p\quad(t\downarrow0)
 \quad\Longleftrightarrow\quad H(y)/y\longrightarrow p .
$$

[P] Natural density $p$ implies the right side by partial summation. For the displayed implication from right to left integrate $t^2\int_0^\infty e^{-ty}H(y)dy$. Conversely the measures $e^{-x}dH(Yx)/Y$ have integrals against $e^{-jx}$ tending to $p/(j+1)$ for all integers $j\ge0$. Push by $e^{-x}$ into $[0,1]$ and approximate continuous functions by polynomials. The limit is $p$ times Lebesgue measure. Test against $e^x1_{x\le1}$ by continuous bracketing to obtain the claim. Without a logarithmic density the Abel limit cannot exist, and its lower and upper limits are bounded between the corresponding logarithmic extremal densities by the positive kernel.

[P][R] On the actual three basins one can do better. Let

$$
 L_0=\ln2,\quad A_0=\mu L_0,\quad
 B_0=\tfrac14((\ln2)^2+(\ln(3/2))^2),\quad
 \phi(t)=\tfrac12(2^{-t}+(3/2)^t)=1-A_0t+B_0t^2+O(t^3),
$$

$$
 R_i(t)=(1+t)L_0\int_{\mathbb R}2^{-th}
        \sum_{j\ge0} j^i D_j(h)\,dh\quad (i=0,1;\ j^0=1).
$$

[P] For $i=0$ this is smooth up to $t=0$ from $\Re t\ge0$ by (16). Taking the Mellin transform of (15) gives $(1-\phi(t))F_\tau(1+t,1)=R_0(t)$ and $R_0(0)=A_0p$. Thus

$$
 F_\tau(1+t,1)=p/t+C_B+O(t),\qquad
 C_B=(R'_0(0)+p B_0)/A_0 .                                  \tag{17}
$$

[P] This gives all further finite-order terms by Taylor division. On the imaginary axis $\phi(it)=1$ only at zero by irrationality, so the pole-subtracted transform has smooth boundary values locally everywhere on that line. [H] Smooth boundary values need not be holomorphic across the boundary.

[P] **Joint boundary values.** In fact with $R(t,z)=(1+t)L_0\int 2^{-th}\sum_j z^jD_j(h)\,dh$ the exact two-variable equation is

$$
 (1-z\phi(t))F_\tau(1+t,z)=R(t,z)\qquad(\Re t>0,\ |z|\le1).
$$

[P] The right side is jointly continuous up to $\Re t=0, |z|\le1$ and has every one-sided $t$ derivative there by (16). At $t=iy$ the only possible failures of a finite continuous boundary value are

$$
 y=2\pi m/\ln3,\qquad z=\exp(iy\ln2),\qquad m\in\mathbb Z .
$$

[P] Indeed equality in the triangle inequality forces both phases to coincide. At such a pair with $t=iy+x$, $x\downarrow0$, the limit of $x F_\tau(1+iy+x,z)$ is $R(iy,z)/A_0$. If that numerator vanishes, divisibility along the fixed mark gives a smooth one-sided value in $t$. Near $(0,1)$, for real $t\downarrow0$ and $0\le z\uparrow1$, the joint equivalent is $A_0p/(1-z+A_0t)$. Neither step differentiates a continuous function in the boundary mark.

[R][P] One extra nonvanishing consequence for $+1$ uses the **imported** uniform terminal correction theorem, Dossier #21, §5 (Test 136; [`rotating-local-limit-and-fusion-graphs.md`](rotating-local-limit-and-fusion-graphs.md)), together with $p>0$ from Dossier #7 Theorem B (flagged). That theorem gives $0\le\Delta(n)=\tau(n)\ln2-K_{\tau(n)}\ln3-\ln n<16/25$ for all successful starts. Its separate large finite certificate is not rerun here. At the displayed resonance the phase in the integer series is $e^{iy\Delta(n)}$. The positive measures with masses $x n^{-1-x}$ at $\Delta(n)\bmod\ln3$ on the circle have total mass tending to $p>0$ and Fourier limits $R(iy,z)/A_0$. Any subsequential weak limit is supported in a proper closed arc. It cannot have only finitely many nonzero Fourier coefficients, since then by trigonometric approximation it would have a trigonometric-polynomial density vanishing on an open arc, hence zero. Thus infinitely many distinct marked pairs have a nonzero radial singularity. This does not give a dense set of singularities in a fixed $s$ slice.

[P] **Exact leading-order tail criterion.** Set $u_n=\ln n$ and $C=1/A_0$. Then

$$
 \lim_{t\downarrow0}t^2 Z_\tau(1+t)=Cp
 \iff
 \lim_{M\to\infty}\limsup_{t\downarrow0}
 t^2\!\sum_{\substack{n\in B,\ n\ge2\\\tau(n)>M u_n}}\tau(n)n^{-1-t}=0 .
 \tag{18}
$$

[P] For each fixed $M>C$, the truncated left side with $\tau(n)\le M u_n$ tends to $Cp$. By §123.10, $\tau(n)/u_n$ concentrates at $C$ on successes (remove $n\le2^{(1-\epsilon)h}$ first). Bounded truncation therefore gives summatory mass $CpX+o(X)$ for the ratio. Integrate against $(\ln x)x^{-1-t}$ by parts. The leading integral is $Cp/t^2$ and the error is $o(t^{-2})$ by splitting at a fixed large cutoff. Positivity proves (18), and gives the unconditional lower limit at least $Cp$, allowing infinity. [P][R] Equivalently $\sum_{n\le X,n\in B}\tau(n)/n\sim(Cp/2)(\ln X)^2$, using $p>0$ (Dossier #7 Theorem B, flagged). [P] For the converse and forward Tauberian directions repeat the preceding measure proof dividing by $Y^2$ with limiting density $Cp\,x e^{-x}dx$ before pushing forward. The moments are $Cp/(j+1)^2$.

[H] A convenient sufficient hypothesis for the next coefficient is $\tau(n)\le C_1(1+\ln n)^r$ on successes for fixed $r,C_1$. More generally assume the transform of the moment exists for every $t>0$ and $\int(1+|h|)\sum_j j|D_j(h)|\,dh<\infty$. The polynomial-in-log hypothesis implies both by bounded clock support at each $h$ and (16).

[P] Under either sufficient hypothesis, applying the clock weight to (15) yields $(1-\phi)Z_\tau=\phi F_\tau+R_1$. The shifted clock contributes exactly one extra copy of $F_\tau$. Division using (17) gives

$$
 \boxed{Z_\tau(1+t)=\frac{p}{\mu\ln 2}\,t^{-2}
 +\left(\frac{C_B+R_1(0)}{A_0}
           +p\left(\frac{B_0}{A_0^2}-1\right)\right)t^{-1}
 +O(1).}                                                     \tag{19}
$$

[P] The coefficient includes the terminal defect, which cannot be inferred from $p$ alone. An exponential moment in $h$ of both absolute defect norms (with weights 1 and $j$ respectively) in addition to existence on the right suffices for genuine meromorphic continuation near 1 by the same identities. [H] Neither that exponential decay nor the needed first-moment integrability follows from (16). Even changing a clock at $n=2^j$ to $2^{2j}$ preserves every fixed bounded-statistic limit and can destroy convergence for $1<s\le2$. This example illustrates the logical gap only.

## Part II · Continent 124 (Test 149) — Bounded drawdown

### 124.1. The reset representation and the exact sofic threshold

[P] In this part take $H=M/\lambda$ and normalize drawdown in units of $\lambda$. For a word with letters $w_i$ put

$$
 y_i=\sup_{j\le i}\sum_{r=j}^{i-1}(c-w_r),\qquad
 y_{i+1}=\max(0,y_i+c-w_i),\qquad e_i=(w_i-y_i-c)_+ .
 \tag{20}
$$

[P] Membership is precisely $0\le y_i\le H$ for all $i$. Each forbidden finite block defines an open cylinder, so the shift is closed and invariant. It contains all ones. A finite word belongs to its language iff the recursion begun at zero stays below or at $H$, since all violations are witnessed by subintervals and padding on both sides by ones is allowed. Starting at zero is most permissive by monotonicity. A **reset** is a strict reflection $e_i>0$. Between resets the phase $\{y_i\}$ advances by $c$ modulo 1. The average drift in the question is $\lambda\int e_0$ by stationarity. If $H<c$ only ones occur. For $H\ge c$ an isolated zero is legal.

[P] Suppose $H<1$. Define $N=\min\{n\ge1:\{nc\}>H\}$, finite by irrational rotation. No run of $N$ steps from zero can avoid a reset. From any other legal initial height such a run need not have the same phase, but some uniform length $L$ forces reset or rejection. Indeed the translates of the open gap $(H,1)$ cover the phase circle, and a finite subcover suffices. Thus the state after any legal $L$-block is determined by the block alone. Starting lower than the true state can only lower each state, and a reset of the larger state synchronizes both. If every $(L+1)$-window is legal, successive last-$L$ states are therefore consistent and bounded. This gives a finite forbidden list and proves finite type. At $M=1$ a zero must be followed by at least two ones before another zero because $00$ and $010$ incur losses 2 and $3-\lambda$. Two ones fully recover one unit. These are the entire minimal forbidden list.

[P] For $H\ge1$ every invariant measure has frequency at least $c$ by (20). The coding $w_i=\lfloor t+(i+1)c\rfloor-\lfloor t+ic\rfloor$ stays in the strip with lift $\{t+ic\}$ and has frequency $c$. It attains a supremal normalized loss exactly 1 by density of the forward rotation from phases arbitrarily close to zero. In a finite labeled graph presenting a subshift, minimum average letter weight equals the minimum cycle mean, rational for binary weights. Indeed erasing cycles leaves a path of bounded length and a minimizing cycle can be repeated. This excludes soficity at **every** $H\ge1$.

[P] There is also a direct follower-set witness. From zero all $x=\{nc\}$ are reachable in the bottom unit band. For reachable $x<x'$ we need a legal suffix from $x$ that would exceed $H$ from $x'$. Ascend from $x$ using zeros until the next such step would exceed $H$, then keep the lift rotating in $[H-1,H)$ by choosing zero for the nonwrapping and one for the wrapping move (at $H$ take one). From that first upper-band visit the lift is dense there and never reflects strictly. Starting higher preserves the difference until rejection. A visit above $H-(x'-x)$ separates the two followers. This gives infinitely many distinct follower sets, while below threshold finite memory was proved above. There is no intermediate strictly sofic phase.

### 124.2. The exact step graph and all its ground orbits below threshold

[P] From zero and before the first reset, at $H<1$ the only possible height at time $j$ is $\{jc\}$. At any $n\le N$ a reset is possible exactly when $\{nc\}\ge c$, including $n=1$. Indeed the last bit must be one and $\{(n-1)c\}+c<1$. At $n=N$ this holds since $H\ge c$ unless $N=1$. Every such choice has a unique preceding word, yielding loop lengths

$$
 \mathcal L_H=\{1\le n\le N:\{nc\}\ge c\},\qquad
 K_n=\lceil nc\rceil,\qquad u_n=K_n-nc=1-\{nc\}.
$$

[P] The loss discarded at the reset is $u_n$. The last length $N$ has strictly smallest $u_n$ and hence strictly smallest $K_n/n$ among these lengths. Every bi-infinite path splits between resets with bounded gaps. Consequently

$$
 \boxed{\alpha_{\min}(M)=
 \begin{cases}
   \lceil Nc\rceil/N,& M<\lambda,\\
   c,& M\ge\lambda .
 \end{cases}}                                                  \tag{20a}
$$

[P] If an invariant measure gives positive probability to a shorter loop, the strict per-loop gap raises its average. Thus equality below threshold forces precisely the uniform orbit measure of the $N$-loop. For $j<N$ we have $\lfloor j\lceil Nc\rceil/N\rfloor=\lfloor jc\rfloor$ because $j u_N/N<u_j$. Therefore this is exactly a lower mechanical rational word, or lower Christoffel word. The fraction is reduced, since an earlier denominator with the same quotient would have smaller upper error.

[P] Explicitly let $n_1=1,n_2,\ldots$ be the successive strict records of $\{nc\}$ and set $m_0=0$, $m_r=n_r-\lambda\lfloor n_rc\rfloor$. On $[m_{r-1},m_r)$ the frequency is $\lceil n_rc\rceil/n_r$. These are the successive best upper **second-kind** approximations, including intermediate fractions when they set records. This description by integers needs no continued-fraction convention. $m_r\uparrow\lambda$, and the values decrease strictly to $c$. This is a discontinuous staircase, unlike a continuous Cantor function.

| [P][C] interval for $M$ | minimizing frequency |
|---|---:|
| $[0,1)$ | $1$ |
| $[1,3-\lambda)$ | $2/3$ |
| $[3-\lambda,11-6\lambda)$ | $7/11$ |
| $[11-6\lambda,19-11\lambda)$ | $12/19$ |
| $[19-11\lambda,84-52\lambda)$ | $53/84$ |
| $[84-52\lambda,569-358\lambda)$ | $359/569$ |
| $[569-358\lambda,1054-664\lambda)$ | $665/1054$ |

[C] The comparison in `controls.py` ranks $2^n/3^{\lfloor nc\rfloor}$ by cross multiplication through $n=3000$. The second plateau orbit is $(011)^\infty$ up to translation. At every endpoint the newly allowed height is included.

### 124.3. Above threshold the minimizing measures form a strip system

[P] For the proofs use nats temporarily. Write $b=\beta\lambda\ln2$ and $\mathcal P=(\ln2)P_M$ so the potential is $-b(w_0-c)$. Ground means minimizing frequency. A ground measure for $H\ge1$ has $e_i=0$ almost surely by (20), and conversely any stationary lift with $y_{i+1}=y_i+c-w_i\in[0,H]$ gives a ground measure. A bounded lift automatically implies every block inequality. The fractional part $t$ of $y$ rotates by $c$ and has uniform law (all nonzero Fourier coefficients vanish). At $H=1$ this leaves a single lift almost everywhere and the unique Sturmian measure, of entropy zero since its length-$n$ words are given by at most $n+1$ generic phase intervals.

[P] For general $H\ge1$ put $Tt=\{t+c\}$, $I_t=\{0,\ldots,\lfloor H-t\rfloor\}$, $\delta(t)=\lfloor t+c\rfloor$ and use finite rectangular matrices

$$
 A(t)_{ij}=1_{\{j=i+\delta(t)-w,\ w\in\{0,1\}\}},\quad
 i\in I_t,\ j\in I_{Tt}.                                      \tag{21}
$$

[P] This records $y=t+i$. All products of sufficiently large fixed length $l_0$ are positive uniformly in phase. From a level above zero choose ones until attaining level zero (height decreases by $1-c$ each step), then hold that level by $w=\delta(t)$. Backward from a prescribed endpoint of positive level use zeros until level zero (height decreases by $c$), then hold. These operations take bounded time, can be joined at level zero and never leave the strip.

[P] Normalize $A(t)\cdots A(T^{n-1}t)\mathbf1$ by coordinate sum. Its limit $v(t)$ exists uniformly with exponential error and all coordinates uniformly positive. To verify this, a block with entries in $[1,K]$ maps normalized positive vectors into a compact positive cone after renormalization. For two unnormalized inputs, ratios of output coordinates between the two images are weighted averages of the input ratios with weights containing a common probability mass at least $1/K$ (the normalized denominator vector divided by $K$). Thus oscillation of ratios shrinks by $1-1/K$ per block, and minimum ratios do not decrease. Compare two different terminal conditions after the rightmost full block, rescale once there and iterate leftward. This proves the assertion including varying fiber sizes.

[P] Define $g(t)$ by $A(t)v(Tt)=e^{g(t)}v(t)$ and $h_0=\int_0^1g(t)dt$. Every sufficiently long prescribed-entry path count satisfies

$$
 (A(t)\cdots A(T^{n-1}t))_{ij}\asymp_H \exp S_n g(t),
 \quad S_n g(t)=\sum_{r=0}^{n-1}g(T^rt).
 \tag{22}
$$

[P] Apply the eigenvector identity and use the final positive block to compare entries in each row. The function $g$ has bounded variation on the circle. Its finite-product approximations are piecewise constant on $O_H(n)$ intervals (include values at discontinuities), with successive differences $O_H(\theta^n)$ in sup norm for some $\theta<1$. The sum of variations of differences is finite. Hence $S_n g/n\to h_0$ uniformly, by interval bracketing for irrational rotation. If $H>1$ there is an open interval of phases with at least two levels. Its visits have bounded gaps by compactness. In sufficiently long fixed blocks select an interior visit at least $l_0$ from both ends. Either of two levels can be used there in a path from zero level to zero level. Concatenation gives $h_0>0$.

[P] **Unique selection among ground measures.** The probabilities

$$
 Q_{ij}(t)=A(t)_{ij}v_j(Tt)e^{-g(t)}/v_i(t)
$$

have a unique stationary law over the uniform rotating phase. Indeed products of $l_0$ steps have a uniform positive lower bound on entries by (21)–(22), so row distributions started arbitrarily far in the past contract to a unique consistent law. These kernels attain entropy $h_0$ in nats. To see maximality and uniqueness, condition on phase and past levels through the current level. Conditional entropy of the next level is at most its mean negative log $Q$ by nonnegativity of relative entropy, with equality only at the displayed transitions. The log $v$ terms telescope, leaving $\int g$. Here conditioning on the entire phase gives exactly the entropy rate. For detail, a finite interval partition of the phase has at most linearly many joined atoms and contributes zero rate. The joint entropy rate with levels is the conditional level entropy rate given the phase partition process. This follows by the entropy chain rule, bounding from above by conditioning each interior site on fixed past levels and a fixed two-sided window of phase cells, then letting both windows grow. The reverse bound conditions on the full phase and past. Refining interval partitions recovers the exact phase. Projection to letters preserves this rate because the letters and starting level and the itinerary of the phase cut at $1-c$ determine all levels, and these extras cost $O_H(\log n)$ bits on a block. Conversely levels and that phase cut determine letters. Every minimizing measure admits the lift (20). This proves uniqueness of the entropy maximizer among them.

[P] There are other minimizers for every $H>1$, including the zero-level Sturmian process. The selected one has entropy $h_0/\ln2>0$ in bits. Compactness and upper semicontinuity of entropy on binary shifts (the infimum of normalized block entropies) already imply that all equilibrium measures converge weakly to this maximizer at zero temperature. Indeed comparison with a maximal-entropy ground measure forces convergence of drift to its minimum and limits to have at least the ground entropy.

### 124.4. A scalar equation for all finite temperatures

[P] Let $C_n$ count words giving first strict reset from zero at time $n$. Below threshold it is $1_{n\in\mathcal L_H}$. For $H\ge1$,

$$
 C_n=1_{\{\{nc\}\ge c\}}\,
   (A(0)A(c)\cdots A(T^{n-2}0))_{00} ,                         \tag{23}
$$

where the product has length $n-1$, empty entry 1. Just before reset the height must be $<1-c$, hence on level zero with phase $\{nc\}-c$. The total excess of ones over $nc$ on such a loop is always $u_n=1-\{nc\}$. At $H=1$, the zero initial phase has two possible levels, but only level zero is used at the start and subsequent phases are nonzero, so $C_n=1$ on the support.

[P] The exact pressure in nats is the unique root $p_b$ of

$$
 \boxed{\sum_{n\ge1} C_n \exp(-n p_b-bu_n)=1 .}                   \tag{24}
$$

[P] In the infinite case $p_b>h_0$. By (22), $C_n\asymp_H\exp S_n g(0)$ for large supported $n$. Along denominators $q_j$ of upper continued-fraction convergents of $c$, $0<u_{q_j}<1/q_j$. The discrepancy $|S_{q_j}g(t)-q_j h_0|$ is bounded uniformly: compare the orbit with the translated rational grid, each point displaced at most $1/q_j$. The comparison arcs have bounded multiplicity, and the grid integration error in the sum is at most a constant times the variation. These convergent facts follow from the continued-fraction recursion $q_{j+1}=a_{j+1}q_j+q_{j-1}$ and determinant $\pm1$ of neighbors, which bracket $c$ on alternating sides. Thus at $p=h_0$ infinitely many summands are bounded below for fixed $b$, while above $h_0$ the sum converges locally exponentially. Strict decrease proves existence and uniqueness. Below threshold use the finite sum directly.

[P] **Verification of the variational formula and uniqueness.** The weighted word count from zero has ordinary generating series in a formal length variable $x$

$$
 \frac{\text{weighted series of no-reset tails including the empty word}}
      {1-\sum C_n e^{-bu_n}x^n}.
$$

[P] This follows by the unique decomposition at resets. No-reset tails are bounded in length below threshold. Above it their exponential growth rate is $h_0$ by (22), because the weight is bounded between $e^{-|b|H}$ and $e^{|b|H}$. Thus the count has exponential rate $p_b$ by the radius formula and submultiplicativity (splitting a legal word gives legal factors). Relative entropy against normalized word weights bounds every invariant variational value above by $p_b$.

[P] Assign each individual reset word probability $\pi(w)=\exp(-p_b|w|-bu_{|w|})$. Concatenate independent such words, bias the word covering the origin by its length, and choose the origin uniformly in it. This gives an invariant process, since the weight of each position is the ordinary word probability divided by the mean length. The tails are exponential. Its reset boundaries are intrinsic: a sufficiently long string of ones synchronizes the state from anywhere and occurs almost surely unboundedly far in the past since the length-one word has positive probability. The forward recursion thereafter recovers every boundary.

[P] For completeness the entropy accounting also rules out a second equilibrium. For any stationary process on the component with recurring strict resets, condition at a boundary and let $m$ be the resulting mean return length. Partitioning sites by the preceding boundary shows boundary density $1/m$ and gives the stationary reconstruction just described with the actual stationary word process. Boundary conditioning is invariant under the next-boundary map by partition into return lengths and translation. Recurrence holds in both directions almost surely on the union of boundary translates, since a last or first boundary has zero probability by stationarity. The entropy per site is the conditional entropy of the next word given past words divided by $m$. Indeed the boundary indicator is determined by the letter past through (20). Split the conditional information of a word into successive letter informations until its first reset, a prefix code. At each site the past words and partial prefix specify the entire past of letters and conversely on this component. Sum the nonnegative informations and use the position decomposition. The one-word entropy is finite by finite mean and binary coding. Relative entropy against $\pi$ now bounds conditional word entropy by $p_b m+b\mathbb E u_{|w|}$, with equality precisely for independent words of law $\pi$. A component with no strict resets has zero drift and entropy at most $h_0$ above threshold, and is impossible below. Taking mixtures cannot increase the bound (the component indicator costs at most one bit). This proves (24), attainment and uniqueness. At $H<c$ the deterministic length-one case is included.

[P] Local exponential summability and a strictly negative derivative with respect to $p_b$ in (24) give analytic pressure at every finite real temperature. The derivative $-p'_b=\mathbb E_\pi u_n/\mathbb E_\pi n$ is the frequency excess over $c$. For $M\ge1$ there is no finite freezing. Below $\lambda$ and at least 1, the length-one loop and minimizing loop coexist at every finite temperature. Above or at $\lambda$ all reset loops have positive excess.

### 124.5. Rates of approach

[P] Below threshold with $N>1$, put $s_*=u_N/N$ and $\Delta=\min_{n\in\mathcal L_H,n<N}(u_n-ns_*)>0$. Inserting $p_b=-bs_*+r$ in (24) gives

$$
 r\sim N^{-1}\#\{n<N:n\in\mathcal L_H,\ u_n-ns_*=\Delta\}\,e^{-b\Delta}.
$$

[P] Indeed $1-e^{-Nr}$ is exactly the sum of the shorter terms, first forcing $r\to0$ then giving the stated equivalent. Both drift excess over the minimum and error on every fixed block are $O(e^{-b\Delta})$ by the length-biased construction. Outside the shorter loops and their fixed neighborhoods the phase within the minimizing loop is uniform up to this error.

[P][R] For $H\ge1$, put $r_b=p_b-h_0$. There are positive finite exponents $d_1,d_2$ depending on the fixed strip and the two-log bound such that for large $b$

$$
                   b^{-d_2}\ll r_b\ll b^{-d_1}.                \tag{25}
$$

[P] This gives polynomial envelopes rather than a fitted power law. The exact rate is encoded by (23)–(24). At $H=1$ in particular the equation is $\sum_{\{nc\}\ge c}e^{-nr_b-b(1-\{nc\})}=1$.

[P] **Proof.** By §123.2, $\|nc\|\gg n^{-A}$, so consecutive convergent denominators satisfy $q_{j+1}\ll q_j^A$. Take the largest denominator $q_j\le\sqrt n$, hence $q_j\gg n^{1/(2A)}$. Splitting the orbit into such grid blocks and a remainder bounds $|S_ng-nh_0|\ll_H n^{1-\kappa}$ uniformly, $\kappa=1/(2A)$. Let $N'=\lfloor b^{1/(A+1)}\rfloor$. For $n\le N'$, $bu_n\gg N'$ overwhelms the discrepancy. For $n>N'$ test $r=C(N')^{-\kappa}$ with sufficiently large $C$ so the tail is bounded by $\sum_{n>N'}O(e^{-rn/2})=o(1)$. This gives the upper bound. For the lower bound take $J$ consecutive upper convergents with denominators starting just above $b$. At $r=0$ each corresponding summand is at least $c_H>0$ by the bounded grid discrepancy. Choose $J>e/c_H$. At $r=1/q_{\rm last}$ the sum still exceeds 1. Iterating the denominator bound shows $q_{\rm last}\ll_H b^{A^{2J+2}}$. This proves (25). The drift excess has polynomial envelopes too by convexity, comparing $p_b$ to $p_{b/2}$ from above for the magnitude of the derivative and to $p_{b^L}$ from below with $Ld_1>d_2$.

[P] **Block convergence.** The probability of a reset at a random site is $1/\mathbb E_\pi n=O(1/N')$, since words of length $\le N'$ have exponentially small total probability by the same argument. Conditional on length $n$, interiors are uniform paths of (21) between fixed endpoints. The conditional law of a fixed interior block differs from the stationary rotating Markov law at that phase by $O_H(\theta^{d})$, where $d$ is its distance to the nearer end, for some $\theta<1$. Indeed the product of the $Q$ probabilities telescopes to a constant for fixed endpoints. Uniform contraction of rows gives exponential forgetting of the left endpoint, and comparison of the probabilities to reach the right endpoint gives the same error at the other end because these probabilities are uniformly positive for long products. For a fixed block the stationary probability as a function of phase has bounded variation: truncate both the past row law and future eigenvector products at distance $m$, obtaining step functions with $O_H(m)$ cuts and exponentially small uniform error. Averaging along the loop now costs $O_H(n^{-\kappa})$ by the grid argument, including $O(1/n)$ from end sites. Length bias gives $O_H((N')^{-\kappa})$ for each fixed cylinder (constants may depend on its length). Even the one-letter error cannot decay exponentially by the drift lower bound. These are weak convergence rates. [H] We do not infer an exact power asymptotic for the irrational slope.

### 124.6. Entropy certificates

[P] In bits $h_{\rm top}=p_0/\ln2$. For $M<1$ this is zero. At 1, $\rho_1=\exp(p_0)$ satisfies $\rho_1^3=\rho_1^2+1$ from loop lengths 1 and 3. At $3-\lambda$, the lengths are $1,3,6,9,11$ and $\rho$ is the unique positive solution of $\sum_{n\in\{1,3,6,9,11\}}\rho^{-n}=1$. At $\lambda$ equation (24) specializes to the infinite exact series in §124.5 with $b=0$.

| [C] $M$ | lower entropy | upper entropy |
|---|---:|---:|
| $1$ | 0.55146308974 | 0.55146308975 |
| $3-\lambda$ | 0.64127102074 | 0.64127102075 |
| $\lambda$ | 0.64316395319 | 0.64316395320 |
| $2$ | 0.73181640055 | 0.73181640056 |
| $3$ | 0.81456209529 | 0.81456209530 |
| $4$ | 0.85746755813 | 0.85746755814 |
| $5$ | 0.88234158958 | 0.88234158959 |

[P][C] **Certificate method.** `entropy.py` works with $2^M$ rational. In the unreflected strip of **original** width $M$, starting at multiplicative height $x$, a length-$n$ path of weight $j$ ends at $x2^n/3^j$. Drop upper exits, count strict lower exits as reset loops, and keep the rest by weight with integer multiplicity. Let $v_N$ be the number still alive from $x=1$ after $N=768$. Let $B$ be the maximum live count over all initial heights for a block of $m=64$ steps. It suffices to try 1 and all $3^j/2^n$ in the strip with $n\le m$, since each word allows an intersection of closed intervals and a maximum occurs at a lower endpoint. For $t=1/\rho$, $Bt^m<1$, the omitted loop tail is bounded above by

$$
 v_N t^N\frac{\sum_{i=0}^{m-1}2^i t^{i+1}}{1-Bt^m}.
$$

[P] Each full block costs at most $B$, the partial block at most $2^i$, and the exiting letter is forced. This transfer bound certifies the infinite shift without a floating eigenvalue calculation. The finite sum uses integer Horner steps rounded down and up in units $10^{-24}$, proving opposite strict signs at two rational $\rho$ values. The logarithm uses the atanh bounds in §123.4. `entropy.tsv` records both kinds of brackets.

### 124.7. A sharp large-width eigenvalue law

[P] In original units the unreflected drawdown increments are $1,-a$. Define

$$
 t_*=\ln(a)/\lambda<0,\qquad
 \Lambda(t)=e^t+e^{-at},\qquad \Lambda(t_*)=2^\eta .
$$

[P] The last equality follows by normalizing these weights. Their probabilities at the minimum are $a/(1+a),1/(1+a)$, of mean increment zero and variance $\sigma_*^2=a$. The exact large-width result is

$$
 \boxed{\eta-h_{\rm top}(X_M)=\frac{\pi^2(\lambda-1)}{2\ln 2}\,M^{-2}
                         +O(M^{-3}).}                            \tag{26}
$$

[P] The variance is in the numerator, with a base-conversion factor. Reflection is not free after centering the walk.

[P] **Proof.** Let $\mathcal Lf(y)=1_{y+1\le M}f(y+1)+f(\max(0,y-a))$ on $[0,M]$. Then $\mathcal L^n1(0)$ counts legal words and dominates the corresponding count from any initial height. For small $\theta>0$ set

$$
 t_\theta=\lambda^{-1}\ln\frac{\sin(a\theta)}{\sin\theta}
       =t_*+O(\theta^2),\qquad
 L_\theta=e^{t_\theta}\cos\theta+e^{-a t_\theta}\cos(a\theta).
$$

[P] On the whole line $f(y)=e^{t_\theta y}\sin(\theta(y+B))$ is an exact eigenfunction of the unreflected two-translate operator of eigenvalue $L_\theta$ by cancellation of the cosine coefficient in the sine addition formula. For $B=0,\ \theta=\pi/M$, outside values at attempted exits are nonpositive and $f(0)=0$. Thus $\mathcal L f\ge L_\theta f$, and evaluation at an interior point yields a lower bound on exponential growth from zero.

[P] For the reverse bound choose a fixed $B>a+2/|t_*|$ and $\theta=\pi/(M+B+1)$. The function is strictly positive on the compact strip. Outside the top edge up to $M+1$ it is nonnegative. On $[-a,0]$ it is decreasing for large $M$ since its log derivative is $t_\theta+\theta\cot(\theta(y+B))<0$. Hence replacing a negative argument by zero only lowers its value. This gives $\mathcal L f\le L_\theta f$ and the reverse growth bound by comparison with the positive minimum. Finally

$$
 \ln L_\theta=\ln\Lambda(t_*)-a\theta^2/2+O(\theta^4)
$$

by $\Lambda'(t_*)=0$ and the variance calculation. Both choices of $\theta$ give (26).

[P] **Temperature dependence of the wide-strip limit.** Put $b'=\beta\ln2$. At fixed $b'>t_*$ the same law (26) holds with $P_M(\beta)$ in place of entropy by giving the two transitions weights $e^{b'},e^{-ab'}$ and replacing the exponent of the test function by $t_\theta-b'$. At $b'=t_*$ one obtains one quarter of the coefficient of $M^{-2}$. Indeed replace sine by cosine, using $t_\theta-b'=\kappa_0\theta^2+O(\theta^4)$ with $\kappa_0=(1-a^2)/(6\lambda)$. For the upper bound take $B>a+|\kappa_0|+2$ and $\theta=\pi/(2(M+1+B))$, and for the lower take $B<-|\kappa_0|-2$ and $\theta=\pi/(2(M+B))$. The log derivative on $[-a,0]$ is $(\kappa_0-y-B)\theta^2+O_B(\theta^4)$, negative and positive respectively. The signs of the top exterior values give the required comparisons.

[P] For $b'<t_*$ the limit in nats is $\ln\Lambda(b')$. The full word sum is an upper bound. For a lower bound take arbitrary blocks of length $n$ of net nonpositive drawdown. Their concatenations have interval losses at most $2n$ by discarding complete interior blocks. Under the normalized tilted weights their probability tends to one because the mean drawdown $\Lambda'(b')/\Lambda(b')$ is negative. Let $M\ge2n$ and then let $n$ grow. This limiting change of regime is distinct from finite-width freezing. The union over widths need not contain a typical sequence for the limiting pressure.

### 124.8. From words to positive trajectories

[P] Let a shortcut trajectory have odd-step additive terms $d_i$ and positive states. The exact logarithmic balance on $[i,j)$ is

$$
 \log_2(x_j/x_i)=\lambda K_{ij}-(j-i)+
             \sum_{\substack{i\le r<j\\w_r=1}}\log_2(1+d_r/(3x_r)).
 \tag{27}
$$

[P] For $d=+1,+5$ on a cycle with $K$ ones in $S$ steps, $\lambda K-S<0$. Repeating the cycle makes the symbolic deficit unbounded. **No such periodic word belongs to any $X_M$ of finite width**, even for the trivial $1,2$ cycle. The correction in (27) grows linearly over repeated laps. For a divergent positive orbit with finite log drawdown $M$, every two-sided limit of translates far down the orbit lies in $X_M$: fixed-length defects vanish for bounded offsets. This follows since a divergent deterministic positive orbit escapes every finite set. The initial one-sided itinerary need not obey the exact symbolic bound. If the total positive defect is bounded by $E$, its finite blocks instead lie in the language of $X_{M+E}$. For $d=-1$ the sign gives membership at the actual width directly.

[P] **Symbolic lower bounds.** For $m=\min x_i$, $R_x=\max x_i/m$, put $\lambda_m=\log_2(3+\max(d,0)/m)$. Equation (27) forces the cycle into the shift with slope parameter $\lambda_m$ and width $\log_2 R_x$. For any $n\ge1$ some interval has $\le\lfloor nK/S\rfloor$ ones by averaging over starting positions, so

$$
 \log_2 R_x\ge\sup_{n\ge1}\big(n-\lambda_m\lfloor nK/S\rfloor\big).
 \tag{28}
$$

[P] Since $S\le\lambda_m K$, subtracting a period cannot decrease the expression. One period suffices (also allow zero). This is sharp given only frequency and the upper multiplier since a rational mechanical word realizes every minimum window count. For $d>0$, $K/S<c$, so every record $n_r$ of §124.2 gives

$$
 \log_2 R_x\ge m_r-\lfloor cn_r\rfloor\log_2(1+d/(3m)).
 \tag{29}
$$

[P] Thus the lower limit is at least $\lambda$ as $m\to\infty$ by taking fixed records first. For $d=-1$, (20a) applies unchanged. Frequency $2/3$ first appears at 1 and $7/11$ first at $3-\lambda$. All these are lower bounds in the shortcut clock. The full uncompressed orbit contains those points.

[C][P] Exact controls from `controls.txt` follow. The last column is the largest symbolic factor $2^n/3^{K_{ij}}$ among cyclic blocks of at most one period, before correcting for offsets.

| [C] rule and minimum | $S,K$ | $R_x$ | lower bound for $R_x$ from (28) | one-lap factor |
|---|---:|---:|---:|---:|
| $3x-1$, 5 | 3,2 | 2 | 2 | 2 |
| $3x-1$, 17 | 11,7 | 8 | $8/3$ | 8 |
| $3x+5$, 187 | 27,17 | $4162/187$ | $2^{19}(187/566)^{11}$ | $16384/729$ |

[P] In particular the ratios compared to the critical multiplicative value 3 are $2/3,8/3,4162/561$ respectively. For the last cycle the uncorrected one-lap factor even exceeds the actual ratio. The threshold concerns availability of zero-drift measures, not a predicted value for a cycle.

[P] **Integer rigidity beyond (29).** Suppose a primitive positive $+1$ shortcut cycle has maximum $<3m+2$. Its minimum $m$ is odd, all evens are at least $2m$, and every odd is below $2m$ because the next possible odd $2m+1$ maps to $3m+2$. Thus in sorted order the $K$ odds come first. The images of the evens precede the images of the odds: an even $x<3m+2$ has $x\le3m+1$, with equality impossible since its image would equal $T(m)$, violating injectivity on the cycle. Both branches preserve order internally. On ranks $0,\ldots,S-1$ the map is therefore rotation by $-K$ modulo $S$. Primitivity gives $\gcd(K,S)=1$.

[P] The rank itineraries at adjacent ranks 0 and 1 differ in exactly two letters per period. At a date when the lower rank equals $K-1$, the pair reads $10$ across ranks, and one step later it reads $01$ since the lower rank becomes $S-1$. Elsewhere parity is equal. Start at that date, giving two rotated words with prefixes $10$ and $01$ and identical tails. In (1) their $Q$ values differ in absolute value by $3^{K-1}$. Both are divisible by $2^S-3^K$, coprime to 3, forcing $2^S-3^K=1$. If $S\ge3$, reduction modulo 8 is impossible as $3^K\equiv1,3\bmod8$. For $S=2$ only $K=1$ occurs and the cycle is $1,2$. There is no positive fixed point for this rule. Therefore

$$
              \boxed{\max x_i\ge3m+2\quad\text{on every nontrivial positive }+1\text{ cycle}.}
$$

[P] The arithmetic step is separate from the symbolic inequality. [R] Wave 95, Test 89 ([`../autopsies/wave95-c62-stern-brocot-and-thm88ap.md`](../autopsies/wave95-c62-stern-brocot-and-thm88ap.md), sections 1–2) already records Christoffel determinant coprimality and the real extremal result (Theorem 88A+). The new connection here is the sorted shortcut rank criterion. The two-letter argument gives the coprimality consequence directly. (Stage 2, E7) With a fixed other offset $d$ satisfying $3\nmid d$ the divisibility $\lvert2^S-3^K\rvert\mid d\,3^{K-1}$ instead gives $\lvert 2^S-3^K\rvert\mid \lvert d\rvert$ when that same rank ordering holds. [C] (Stage 2) Over all positive cycles reached from starts $\le40000$ for the 28 offsets $|d|\le41$ with $3\nmid d$, every cycle in this sorted rank order (39 cycles) satisfies the divisibility. [P] The modular obstruction to the negative sign does not apply, and for variable offsets the common-tail difference need not have this form.
## Part III · Controls, elimination filter and replay

### III.1. Gate-0 controls

[P] Two proposed global implications are being tested. The first would turn a population transform or its residue into exclusion of every exceptional start. The second would turn a symbolic feasibility condition, entropy or drift into exclusion of an integer cycle or an escape. A third, narrower claim is the height bound in §124.8. It is not a convergence implication.

| Control | 123, transfer and failure of global inference | 124, transfer and precise distinction |
|---|---|---|
| $3x-1$ | [P][C] Same first-drop counts in density, same (2), same cylinder boundary, positive basin of 1, and cycles at 5 and 17. Actual late terms and basin masses need not coincide. | [P][C] Same symbolic language. The offset makes losses larger, so the actual width suffices. The 5 cycle has $2^S-3^K=-1$. The positive-sign divisibility conclusion fails. |
| $3x+5$ | [P][C] Same viable slices, pole and count law (10), and (17) with its own $p$. The cycle through 187 is outside the basin of 1. Dilation $n\mapsto5n$ embeds the ordinary dynamics with target 5. | [P][C] Same homogeneous strip, positive defect. The 187 cycle fails literal infinite repetition in every finite strip. Integrality would only require divisibility of $5Q$. Even the 1 cycle has $2^3-3=5$. |
| $5x+1$ | [P][C] The parity lift persists, but $c$ becomes $1/\log_2 5<1/2$. The fair multiplier walk has positive drift. Its survival has positive probability by starting with many ones then bounding ruin with a small negative exponential supermartingale. The tripling renewal and descent conclusions cannot simply be substituted. Cycles at 13 and 17 are explicit. | [P] Recursion (20) still works after the slope change. The zero-drift tilt changes sign, so the wide-strip entropy at zero temperature parameter $\beta=0$ tends to 1 by the positive-drift block argument. The negative-drift hypothesis in (26) matters. |
| Carry-free $\mathbb F_2[z]$ | [P][C] With masks for coefficients, divide evens by $z$ and send odds to $((1+z)x+d)/z$. Unit multiplication gives the same binary lift count. The mask cycles at $d=13,31,35$ are $1,7,2$ and $1,14,7,11$ and $1,16,8,4,2$. No real Hurwitz weighting by an affine integer intercept follows. | [P] One may feed the bits to (20), but there is no ordered positive multiplier $3/2$ or sorted-rank argument in this ring. |
| $O(\log X)$ bounded-offset edits | [P][C] From 27 follow the odd ray with $d(x)=7$ at ray points congruent to 1 modulo 4 and $1$ elsewhere. Each next state is odd and exceeds $3x/2$, hence the edit budget and escape. Any fixed finite prefix census changes on $O_k(\log X)$ starts by bounded inverse branching up to the first edit. Uniform long-horizon cylinder formulas for edited starts are not presumed. | [P][C] The infinite ray has parity all ones, in every $X_M$, even at zero width. It preserves the positive sign and bound on the defect per step. It violates constant-offset arithmetic, and it directly disproves any proposed obstruction from symbolic membership alone. |

[C] For the first three integer controls and the three masks, plus ordinary $+1$, `controls.py` verifies all 4096 distinct 12-bit words per rule. The first 512 ray steps contain 257 noncanonical choices. The integer control scan below is through **500 steps only**, over $2\le n\le65536$. An unresolved member is not classified as infinite. (Stage 2, M12) For $+5$ the eleven starts without observed descent are $3,5,7,11,19,23,123,171,187,259,347$; for $-1$ they are the cycle minima $5,17$. A discrepancy compares capped outcomes using a separate missing symbol.

| [C] $d$ | finite by cutoff | largest observed first descent | sum of observed times | differences from coefficient cutoff |
|---|---:|---:|---:|---:|
| $1$ | 65535 | 135 | 227799 | 0 |
| $-1$ | 65533 | 130 | 228870 | 0 |
| $5$ | 65524 | 157 | 228786 | 14 |

### III.2. Theorem M audit

[R] We apply the control-uniformity principle in [`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, with F7–F8 there, F9 from Wave 82 Test 76, F10 from Wave 99A Theorem IV (Test 93), F-REC from Dossier 12 Theorem 91.1, F-LOC as used in Wave 111B Test 139, and F11-NF from Tests 133 and 138. The principle rules out a derivation from premises shared with a countermodel. It does not assert identical values of all transforms.

| Class | [P] audit of the potential inference |
|---|---|
| F0, periodically linear maps | The renewal proof uses the fixed tripling multiplier and units. General parity coding supplies neither its estimates nor a convergence theorem. |
| F1, closed local information | Every finite binary prefix lifts. Even the entire symbolic shift need not contain a positive integer with a given infinite word. The final integral divisibility check in §124.8 uses more. |
| F2, finite or sparse edits | The fixed-depth frequencies survive the ray construction. A growing marked derivative need not be continuous under such edits. |
| F3, bounded offsets | The ray has only offsets 1 and 7. Sign and size alone cannot close the orbit argument. Constant $d$ enters (1) and the two-rotation subtraction. |
| F4, exceptional sets | First-descent density one coexists with multiple cycles. For basin density the separate predecessor-positivity input matters ([R] Dossier #7, flagged). If $p=1$ for $+1$, any omitted 3-unit would have a positive-density predecessor set outside the basin by Dossier 7 Theorem B, a contradiction. Every other start eventually visits a 3-unit. Neither (17) nor (19) evaluates $p$. |
| F5a, rational cycles | The block bound and ordering work over positives. Divisibility by $2^S-3^K$ uses integral points and eliminates only the ordered sector. |
| F5b, nonuniform parameters | Each entropy statement fixes $M$ except (26) and its stated extensions. Fixed extra horizons in (10) cannot grow with records by fiat. |
| F6, equivalent targets | Setting the failure series in (9) to zero already demands the desired descent. The late-time criteria concern successes and are not a proof by reformulation. |
| F7, termwise Fourier or sieve | Fixed-mode equidistribution controls a normalized sum. No termwise sub-square-root estimate isolating an exceptional integer is used. |
| F8, entropy and capacity | The transfer uses actual gaps and the negative mean. A high entropy rate does not imply an injective transport law. The quintupling control changes drift. |
| F9, lift blindness | The barrier word depends only on multipliers. Specific residue representatives and the finite intercept inequalities depend on the integer lift. |
| F10, inverse-edge pairing | (13) retains actual cut-tree vertex sizes. Even all successful levels can omit the off-basin attachment pattern. The convergence argument cannot discard that pattern. |
| F-REC, shared records | The filtration in §123.3 is one conditioned word. No product law is assumed for arithmetic companions or different clocks on one start. |
| F-LOC, local limits | Fixed local or renewal laws cannot differentiate an unbounded mark without (18) or a substitute. The escaped ray is invisible at fixed depth in density. |
| F11-NF, norm analogues | The strip sees real scalar increments. Norm drift and local parity data would not provide real sorted positive ranks, an ordered minimum, or integer height comparisons in all embeddings. |

### III.3. Elimination filter and gap ledger

| Route | Result |
|---|---|
| Separated Taylor radii for the normalized moments | [P] Rejected. All orders have the same argument. The averaged Hurwitz kernel is the correct transfer. |
| Cylinder boundary forces the same integer boundary | [P] Rejected as an inference. The first-period amplitude cancels for damped marks. Equation (9) exposes the missing set at 1. |
| Fixed-depth convergence controls untrimmed clocks | [P] Rejected. The two explicit tail tests are (12)–§123.8 and (18). |
| $X_1$ non-sofic, or $010$ legal there | [P][C] Rejected. Exact finite-type range $M<\lambda$, with a countable sequence of changes below the transition. |
| Sturmian selection for every $M\ge\lambda$ | [P] Rejected strictly above threshold by the positive-entropy strip lift. No finite-temperature freezing at a nontrivial width. |
| Positive cycles lie literally in $X_M$ | [P] Rejected by repeated laps. Use (27)–(29) instead. |
| Surviving structural results | [P][R][C] Cylinder singularity law, integer summation and tail decompositions, marked Mellin expansion, reset pressure, selection and rates, sharp entropy constant, and integer height rigidity. |
| Gap 1 | [H] Evaluate the late successful spectrum (8), especially $\omega$ and the behavior of the actual transforms on and beyond their candidate lines. |
| Gap 2 | [H] Control untrimmed successful hitting times, evaluate $b$ and the unsolved portions of (13), and distinguish a real asymptotic from complex continuation. |
| Gap 3 | [H] Exclude the remaining arithmetically realizable high-span cycles or escaping rays. There is no winning margin against the five controls from these population and strip results alone. |
### III.4. Bounded replay

[C] (Stage 2, E1) The Stage-1 bundle consists of `descent.py`, `residue.py`, `moments.py`, `tau.py`, `controls.py`, `entropy.py` and `audit.py`, a driver `replay.sh`, and two manifests. `sources.sha256` covers the manuscript, the frozen statement and the programs; `results.sha256` covers the eleven outputs (`counts.tsv`, `moments-01.tsv`, `tau.tsv`, `entropy.tsv`, `mean.txt`, `descent.txt`, `residue.txt`, `tau.txt`, `controls.txt`, `entropy.txt`, `audit.txt`). The driver checks the source digests, verifies the frozen statement, regenerates every table and checks the output digests. The source manifest expects the manuscript in the parent directory of the bundle and the frozen statement at the repository path `Collatz/Statement.lean`, so a copied bundle must reproduce that layout. Every computation uses Python integer or rational arithmetic. Each job runs under a 240000 KiB virtual-memory limit and a 12-second wall timeout. No package installation, numerical library, Lean invocation or repository write is needed.

[C] `audit.py` checks the formal log-derivative recurrence $k A^+_k=\sum_{j=1}^k B_j A^+_{k-j}$ through 80, the grid bounds against direct enumeration at 20 and 21 for orders 0, 1, 2, 3, 8, 9, 40, 80, and length-12 counts by two independent language tests. In the order of the entropy table these counts are 129, 273, 275, 649, 1394, 2162 and 2941. The finite replays do not verify any asymptotic theorem by extrapolation.

## Part IV · Stage-2 referee record

### IV.1. Errata absorbed

| ID | Class | Location | Correction |
|---|---|---|---|
| E1 | Repairable | §III.4, replay manifest | The Stage-1 manifest addressed the manuscript in the bundle's parent directory and the frozen statement by a machine path, so a copied bundle failed its first digest check until both were placed. §III.4 now states the layout and describes the replay generically. No output changed. |
| E2 | Repairable | §§123.1, 123.4, 123.9–123.11 | Dossiers #19, #21, #23 and #24 were cited as candidate dossiers through unpublished Stage-1 manuscripts. All four are Stage-2 certified; the published theorem files are now cited. |
| E3 | Repairable | §§123.9–123.11, Theorem M F4, status block | Existence of $p$ is already certified in Dossier #21 (§2(a), Theorem 109.2), and positivity in Dossier #7 Theorem B and Dossier #21 §4. Dossier #7 carries an external-review flag. Uses of $p>0$ tagged bare [P] or left implicit are now [P][R], and the flag is propagated. |
| E4 | Repairable | §123.2, two-log bound | The cited slide source could not be retrieved for verification. The bound now cites (Rh) as quoted in Lagarias–Soundararajan (5.11), giving the explicit $A=7.616$; Matveev (2000) is noted as an alternative. No argument changed. |
| E5 | Repairable | (14) | The boxed evaluation depends on $L_*$ and $U_*$ from Dossier #19. It is now tagged [P][R: Dossier #19], and the outdated phrase "not independently recertified" is removed. |
| E6 | Repairable | §123.9, $q=1$ | One [P] paragraph mixed an elementary bound with an imported positivity claim. It is split: $b_\tau(1)\ge0$ [P]; $b_\tau(1)\le0$ via (14) [P][R]; divergence on the boundary [P][R: Dossier #7]. |
| E7 | Repairable | §124.8, last paragraph | The fixed-offset divisibility $\lvert2^S-3^K\rvert\mid\lvert d\rvert$ needs $3\nmid d$; the argument gives divisibility of $d\,3^{K-1}$. The hypothesis is inserted and a 28-offset stress test is recorded. |
| E8 | Repairable | Preamble | The scope baseline is updated: this dossier is registered as Tests 148–149, with a link to the Stage-1 report. |
| M1 | Minor | §§123.3, 123.10 | These proofs are compressed sketches: skip-probability bookkeeping and the joint top-digit removal. They are correct in outline, and a fuller write-up would need no new input. |
| M2 | Minor | §123.7, (11) | The oscillation argument showing that the subtracted term is not asymptotic to a constant multiple of its scale is terse. The conclusion stands. |
| M3 | Minor | Notation | Symbols are reused: $D$ ($=2^\eta$; the vector $D(h)$), $B$ ($B_n$, $B_m$, $B_0$, the shift $B$), $H$ (width; $H(y)$; $H_k$), $A$ (two-log exponent; $A^+_k$, $A_k$, $A_0$, $A(t)$), $M$ (width; $M_{k,j}$), $R$ (radius; $R_i$, $R_x$), and $b=\beta\lambda\ln2$ in §§124.3–124.5 versus $b'=\beta\ln2$ in §124.7. Meanings are fixed by section, and nothing is renamed to avoid regressions. |
| M4 | Minor | §§123.1, 123.4 | The atom bound is applied at the binomial mode and dominates every atom; it is not a per-$l$ bound. |
| M5 | Minor | §123.9 | $H_k(1)\le1+k\ln2$ is weaker than Dossier #24's bounded unit-level sums. Either suffices. |
| M6 | Minor | §123.4 | Independent margin: the head of $U(R)$ to $n=600$ is below $1.8304$ and the tail below $0.1968$, so $U(R)<2.0271<\ln8$. |
| M7 | Minor | (14) | The relation to Dossier #24 (14) is stated in §123.9. |
| M8 | Minor | §124.8 | The sorted-rank conclusion is a new route to the already certified Christoffel exclusion (Test 89). The text says so. |
| M9 | Minor | §124.7 | The comparison functions are valid from $M\ge2$, not only for large $M$. At $M\le5$ the leading term does not predict the certified entropies (effective width about $M+2.9$ at $M=5$); no such claim is made. |
| M10 | Minor | (Tao) | The current arXiv version is v7; Proposition 7.3 begins on PDF p. 35. |
| M11 | Minor | §123.3 | Grid moment brackets above $k=19$ are valid containments but loose (width about $0.012$ at $k=80$, $j=1$). |
| M12 | Minor | §III.1 | The non-descending $+5$ starts in the 500-step census are listed. |

[P] (Stage 2) Items rederived with no change needed: recurrence (1) and the residue formula with the swap phase $\theta_i$; the ballot estimates of §123.1 and the block-Markov tail $r=(11/8)^{100}(4/7)^{63}$; (3), (4) and finiteness of $P_0$; the cylinder domain (5) and its Hurwitz form via $\int_0^1\zeta(s,1+u)\,du=1/(s-1)$; the Subspace product bound $|hd|H2^{-(k-b)}3^{-K_e-1}\le2^{-(e-b)+o(k)}$ with $H\le2^{k+o(k)}$; the flip bound $(\sqrt3/2)^m$; the meander proof of (6); $\hat f(m)$ and (7); $G_0(R)/R=1/R+(2-1/R)e^{U(R)}$; cancellation of the boundary amplitude through $\int_0^1u^{-s}\,du=1/(1-s)$; Landau's theorem in §§123.6 and 123.8; (10), (11), (13) and the sandwich bounds; $D=(1-V)(U-KU)$ and the peeling normalization $3^m/Y_s=2^{s-h}$; Choquet–Deny and $\mu p=\int d_0$; $\phi'(0)=-A_0$, $\phi''(0)/2=B_0$, (17), the resonance set and (19); (20)–(25), including $J>e/c_H$ (here $c_H$ already contains $e^{-bu_n}$); $\Lambda(t_*)=2^\eta$, the variance $a$, $\ln L_\theta=\ln\Lambda(t_*)-a\theta^2/2+O(\theta^4)$ and $\kappa_0=(1-a^2)/(6\lambda)$; (27)–(29) and the rank argument with its mod-8 exclusion.

### IV.2. Stage-2 verification record

[C] The referee code was written from the definitions in this text, without reusing Stage-1 programs. Each job ran under `ulimit -v 240000` and `timeout 12s`. Arithmetic was exact integer or rational. Transcendental constants used correctly rounded 45–60-digit decimal arithmetic with margins above $10^{-25}$.

| Block | Independent recomputation | Checks |
|---|---|---|
| §123.1, (2) | DP on (length, weight); $N_k=2A^+_{k-1}-A^+_k$; support criterion; head to 1250 plus a block-Markov tail with multiplier $27/20$ | 2400 + 17 + 1299 + 1 |
| (6) | $kA^+_k=\sum B_jA^+_{k-j}$ from binomial $B_n$ | 400 |
| §123.3 | $\mathcal R_k$ by 2-adic lifting of actual iterates, forward-checked; exact moments against every bracket | 2025 (+6 sanity) |
| §123.4 | $R,\eta$; zero-free certificate by a degree-100 θ-grid at $R_+$: $\Re V>0.4108$, tail $<0.1838$, so $\Re G_0(w)/w>0.227$ on $\lvert w\rvert\le R$ | 2 + 1 |
| §123.9 census | Inverse BFS with forward re-verification; counts, sums, minima for both slices; cumulative $q=2$ brackets | 246 + 3 (+3 sanity) |
| §III controls | First-descent census to 65536; cycle bounds (28); edited ray; carry-free masks | 12 + 3 + 1 + 3 |
| §124.8 | Sorted-rank divisibility on 28 offsets | 39 |
| §§124.1–124.2 | Length-12 languages by subinterval test; forbidden list at $M=1$; records of $\{nc\}$; reset-loop graphs at three points per plateau | 7 + 1 + 7 |
| §124.6 | Entropy brackets with a sine-supersolution tail bound for the killed walk (in place of block maxima); all seven nested inside the stated 11-digit brackets | 7 |
| §124.7 | Rigorous sine brackets contain the certified entropies at $M=2,\dots,5$; the decreasing condition holds; $(\eta-h)M^2$ brackets converge to $\pi^2a/(2\ln2)=4.1646$ | 12 |
| §124.3 sanity | Killed-walk growth $0.262,0.616,0.750,0.816$ bits at $M=2,\dots,5$, and $0$ at $M\le\lambda$ (numerical, not a proof) | 7 |

[C] Total: 6,504 checks, 0 mismatches. The Stage-1 replay separately reproduced all eleven outputs and both manifests. External inputs: (Sch) Theorem 2.3 and (Tao) Lemma 7.2, Proposition 7.3 and (7.10) were checked in their primary texts. (Rh) was checked as quoted by Lagarias–Soundararajan, consistent with Dossier #26. (DLMF) is standard. Internal inputs were checked against the published dossiers for scope and hypotheses: $d=1,-1,5$ give bijective Haar tables with $v_3(r_*)=0$ for Dossier #7, and only odd offsets are used for Dossier #23.

**[H] `Collatz.Conjecture` remains OPEN.** Nothing in this dossier excludes a divergent orbit or a nontrivial cycle.
