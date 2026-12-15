# Stage-2 Certified Permanent-Theory Dossier #26 — Noisy Collatz: Stochastic Zero-Noise Selection, and the $\mathbb Z_2\times\mathbb T$ Skew Product: Ergodic and Benford Resonance Theory

> **Epistemic status:** **STAGE-2 CERTIFIED WITH ERRATA ABSORBED.** An independent hostile cross-model referee audited every statement line by line. The complete Stage-1 replay passed on a copied bundle under `ulimit -v 240000` and `timeout 12s` per job (about 8 s), once the manuscript was placed where the manifest expects it (E1). It reproduced all five expected outputs byte for byte, with the table-against-text check and the frozen statement digest. Referee code written independently from the definitions recomputed every finite claim with **0 mismatches** across 845 checks (§IV.2). These include all 355 drift cells, all 144 direct-matrix entries for both placements, both free-cost matrices, every tree weight, the 70 finite-comparison floors, the 28 access rows, all 24 discrepancy brackets and every constant of Theorem 120.7. Both external papers were checked in their primary texts. The referee found **0 fatal errors**. Errata E1–E4 (repairable) and M1–M9 (minor) are absorbed in place and listed in §IV.1. These are paper proofs at proof-sketch level, with 0 lines of Lean.
>
> **Markers:** [P] paper proof given here; [C] bounded exact computation; [R] attributed input; [H] open question or unproved inference. A tag governs its paragraph, display, proof or indicated table until the next tag. A proof using identified inputs is tagged [P][R]. Stage-2 additions are marked "(Stage 2)". All logarithms in drift calculations are base two unless written $\ln$. Write $e(t)=\exp(2\pi it)$.
>
> **Dependency map ([R]):**
> - **(DP)** A. Doumas and V. G. Papanicolaou, *A randomized version of the Collatz 3x+1 problem*, [arXiv:1503.03658](https://arxiv.org/abs/1503.03658), §2, (2.1) and (2.5). Odd-clock model with four equiprobable offsets $1,3,5,7$; the pair $1,3$ is named before (2.5). Precedent only for §2.
> - **(LS)** J. C. Lagarias and K. Soundararajan, *Benford's law for the 3x+1 function*, J. London Math. Soc. **74** (2006), [arXiv:math/0509175](https://arxiv.org/abs/math/0509175): Proposition 3.2, (3.5) (Erdős–Turán, $D\le\frac1{K+1}+3\sum_{k\le K}\frac1k|\frac1N\sum e(ky_n)|$), and Lemma 5.3, (5.11). Used in §9.
> - **(Rh)** G. Rhin, *Approximants de Padé et mesures effectives d'irrationalité*, Séminaire de Théorie des Nombres, Paris 1985–86, Progress in Mathematics **71**, Birkhäuser (1987), 155–164, inequality (8), as quoted in (LS) (5.11): $|u_0+u_1\log2+u_2\log3|\ge C\max(|u_1|,|u_2|)^{-7.616}$ with an unspecified $C>0$. Used in §9 only for the guaranteed exponent $1/7.616$ (Stage 2, E4).
> - **(KG)** H. Kesten, *Random difference equations and renewal theory for products of random matrices*, Acta Math. **131** (1973), 207–248; C. M. Goldie, *Implicit renewal theory and tails of solutions of random equations*, [Ann. Appl. Probab. **1** (1991), 126–166](https://doi.org/10.1214/aoap/1177005985), Theorem 2.3 (only $A$ independent of $X$ is required). Equation (1) is this constant. A self-contained derivation is kept in §3 (Stage 2, E3).
> - **Context only (proved inline here):** Foster–Lyapunov drift and Harris recurrence (S. Meyn and R. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., chs. 11 and 14); the Markov chain tree formula and Freidlin–Wentzell graph asymptotics (M. Freidlin and A. Wentzell, *Random Perturbations of Dynamical Systems*, ch. 6); Ostrowski expansions and Erdős–Turán–Koksma bounds (L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences*, ch. 2); Kac's return-time lemma.
> - **Internal:** Dossier #9 ([`divergent-orbit-atoms-complexity-hankel.md`](divergent-orbit-atoms-complexity-hankel.md), Theorem 9.4) and Continent 99, Theorem 99.4 ([`../autopsies/wave108b-c99-haar-drift-zsigmondy-and-c100-mult-primes.md`](../autopsies/wave108b-c99-haar-drift-zsigmondy-and-c100-mult-primes.md) §1.1), checked for scope, used in §11.1; Wave 31B Pillar 3 summability ([`../wave31/31b-divergent-summability-and-affine-defects.md`](../wave31/31b-divergent-summability-and-affine-defects.md)), re-derived in §7; Wave 45A ([`../wave45/45a-sparse-mixing-test28b-harmonic-rigidity-and-crossing-cut.md`](../wave45/45a-sparse-mixing-test28b-harmonic-rigidity-and-crossing-cut.md)), context for §4; Theorem M and classes F0–F11-NF, F-REC, F-LOC as catalogued in [`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md) and Dossier #25 §III.3 ([`thin-sequences-and-parity-coding-complexity.md`](thin-sequences-and-parity-coding-complexity.md)); the carry-free control `ffStepB_certified_nontrivial_cycles` in [`../../Collatz/Wave22/FunctionFieldCollatzAndCarryBarrier.lean`](../../Collatz/Wave22/FunctionFieldCollatzAndCarryBarrier.lean).
> - **Background only:** [`../../docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and [`../../docs/STATUS.md`](../../docs/STATUS.md) (Tests 146–147); the frozen statement `Collatz.Conjecture` in [`../../Collatz/Statement.lean`](../../Collatz/Statement.lean) (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). The Stage-1 report is [`../autopsies/wave113b-c119-stochastic-selection-and-c120-skew-product.md`](../autopsies/wave113b-c119-stochastic-selection-and-c120-skew-product.md).
> - Everything else is proved inline.
>
> **Scope boundary:**
> - Part I studies **noisy** additive Collatz chains at fixed noise and their zero-noise selection. Its recurrence and escape results hold on certified noise intervals or under explicit randomization hypotheses. Its selection results are exact ratios on named cycles **conditional on the existence of stationary probabilities**, together with an unconditional finite-time window. No statement transfers a noisy equilibrium to deterministic attraction. The $3x-1$ control and an explicit edited countermodel refute that inference.
> - Part II classifies invariant lifts of the parity skew product, computes its fiber spectra and typical-start discrepancy, and builds resonant and edited examples. It does not decide whether a single divergent $3x+1$ orbit, if one existed, could have a critical or non-Benford cluster.

**[H] `Collatz.Conjecture` remains OPEN.** [P] The frozen question asks whether every positive natural number reaches 1 under halving and the uncompressed odd step. Nothing in this dossier excludes a divergent orbit or a nontrivial cycle.

[C] The SHA-256 of `Collatz/Statement.lean` is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [P] Its step sends an odd \(x\) to \(3x+1\). Throughout this paper
\[
 T_{a,d}(x)=\begin{cases} x/2&2\mid x,\\ (ax+d)/2&2\nmid x,\end{cases}
 \quad T=T_{3,1},\qquad \lambda=\log_2 3,\quad \alpha_*=\lambda^{-1}.
\]
The shortcut contracts exactly the forced halving. Hitting 1 from every positive integer is equivalent for these two deterministic clocks. Their sampled measures and perturbations need not agree. All costs, periods and time averages below refer to the shortcut unless specified.

## 0. Findings and scope

* [P,C] Uniform convergence of the actual noisy residues to Haar is impossible for additive tripling, for **every** interior noise probability. Even so, a 14-bit upper bound with a fresh adversarial missing bit proves positive Harris recurrence for pre- and post-addition on \([.08,.91]\) for \(+1\) and \([.08,.92]\) for \(+5\). A two-offset model with deterministic even steps also works. Quintupling escapes on \([.17,.83]\). [H] The unrestricted small-noise recurrence question for ordinary tripling survives.
* [P] With fair parity noise the random-multiplier phase boundary is exact, including the null case. The cumulative stationary tail has an exact equivalent, with index 1 for tripling. Without parity noise a common negative two-state orbit defeats **every** uniform finite-block negative log-drift proof of that form.
* [P,C] For minus one the invariant probability is elementary. For plus five the conditional weights on all six named cycles and even the leading orders of the suppressed weights are determined for the infinite chain whenever stationary probabilities exist. [H] One excursion-length estimate is missing for unconditional selection. A finite tree cannot supply it.
* [P] On the skew product, the full ergodic classification needs both a coboundary and a nonzero Fourier mean. Every ergodic lift of positive odd density has an **absolutely continuous** circle marginal. The critical Sturmian graphs have a two-valued density. There is a countable exact resonance locus, and a sparse edited integer escape with genuinely nonuniform mantissas.
* [P,R] For uniform integer starts on a full large dyadic block, mean interval discrepancy at length \(L\) is comparable to \(L^{-1/2}\) plus ordinary rotation discrepancy at length \(\lfloor L/2\rfloor\). This gives an exact exponent in terms of the irrationality exponent. [H] Neither typical starts nor full-word complexity decide the cluster law of a single putative escape. **Collatz remains open.**

### 0.1. Gate 0 · Two interfaces before extrapolation

[P] **119.** Encode a putative extra basin by the cost to enter it and the occupation time after entry. To infer global attraction from a selected measure one would need every bad basin to force a nonvanishing share, e.g. a verified entrance probability \(\gtrsim\epsilon^r\) times residence \(\gg\epsilon^{-r}\) per return to the good set. Recurrence at fixed noise supplies neither factor. The minus control kills that implication immediately. We retain the stochastic theorems and the exact excursion test.

[P] **120.** The encoding is a high-odd-density invariant lift with uniform odd-time phases. A contradiction by equidistribution would require a forced nonzero harmonic bounded below by a fixed positive constant and a vanishing upper bound on the same harmonic. Both uniform and nonuniform lifts exist even at zero drift. The rotation and discrepancy engines classify these possibilities. They supply no such forced separation. The detailed five-control and Theorem M audits are in §12.

[R] The baseline is [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) sections 1–2 and [`docs/STATUS.md`](../../docs/STATUS.md) sections 1–2 through Test 145 (Dossier #25); this dossier is Tests 146 and 147 (Stage 2, E2). To avoid overlap, Wave 73, C35A, §2 (Test 67) already rejects higher-rank rigidity of a single skew product. Its rational periodic-point argument must distinguish a real affine coordinate from the *additive angle here*, which cannot close after a positive number of odd steps. Wave 27B, Pillar 3 concerns MSB carries. Wave 29, Test 17 concerns the odd-clock mirror. Wave 112A, C113 concerns peak laws. The sampled variable here is occupation at every shortcut step. We do not use the thin-sequence or circuit and streaming results of Dossier #25.

---

## Part I · Continent 119 (Test 146)

### 1. What a finite residue matrix can represent

[P] Let \(J_h x=x+h\) for \(h=0,1\), with probabilities \(1-\epsilon,\epsilon\). For the symmetric model use \(J_hx=\max(1,x+h)\) and probabilities \(1-\epsilon,\epsilon/2,\epsilon/2\) for \(0,+1,-1\). This specifies holding at the lower boundary. Write \(D\) for the deterministic step kernel and \(J\) for the mixed jump, acting on row laws from the right. Pre is \(JD\), post is \(DJ\). If \(X_t\) is pre and \(Y_t=J_{h_t}X_t\), then \(X_{t+1}=T_{a,d}(Y_t)\) and \(Y\) is post. Stationary probabilities correspond bijectively by
\[
 \pi_{\rm post}=\pi_{\rm pre}J,\qquad\pi_{\rm pre}=\pi_{\rm post}D .
\]
Bounded displacement preserves tightness, moment finiteness and escape. Total variation between the paired stationary laws is at most \(\epsilon\). Consequently **the placement of the same independent noise cannot change a zero-noise winner**.

[P] From any pre state choose the even input repeatedly, giving \(x\mapsto\lceil x/2\rceil\) until 1. At 1 a positive jump gives a self-loop. For post one can first move to \(T_{a,d}(x)\) and use the same choices shifted by one step, hitting 1 after a pre step to 1 and a zero jump. Return periods in the closed class are 1 by inserting the pre self-loop. Thus any invariant probability is unique and supported on the class accessible from 1. Indeed every state has a finite path to 1, so stationarity gives positive mass to 1, and a closed class can have no incoming mass in equilibrium. Positive Harris recurrence below means almost-sure entry from everywhere and a positive recurrent class, with an irreducibility measure supported there. We do not assume communication of all positive integers.

[P] **Access lemma.** In fact the positive constant-offset additive chains here have full communication. For pre noise always choose the odd input instead. For fixed odd \(a\ge3\) and positive bounded offsets the resulting ray \(y_j\) from 1 satisfies
\[
 y_{j+1}=(a/2)y_j+O(1),\qquad
 \log_2 y_j=c+j\log_2(a/2)+O((2/a)^j).
\]
Indeed the scaled values increase to a finite positive limit with a geometric remainder. The logarithms are dense modulo one on every tail by irrational rotation. To target any integer \(m>1\), choose \(j\) large so that \(y_j\in((m-1)2^s,m2^s]\) for some \(s\ge0\). Then \(s\) even choices hit \(m\). The hit cost is at most \(j+s\). Quantitatively, put \(w=\log_2(m/(m-1))\), choose \(j_0\) so the error is \(<w/8\) and \(y_j>m\) thereafter, and use any rotation convergent denominator \(Q>8/w\). Among \(Q\) indices starting at \(j_0\) a rotated rational grid has a point within \(1/Q\) of the target midpoint, with perturbation at most \(1/Q+w/8<w/2\). This proves the bound with \(j<j_0+Q\) and \(s=\lceil\log_2(y_j/m)\rceil\). For post start a pre trajectory at the deterministic image of the initial state and finish with zero displacement. For minus one the absorbing class prevents full communication.

[P] **Proposition 119.1 (exact lift).** For one-sided addition let \(M=2^L,\ L\ge1\), \(F_h=T_{a,d}J_h\) or \(J_hT_{a,d}\) in ordinary function notation. The true rectangular matrix is
\[
 B_L(u,v)=\sum_{h=0}^1 p_h\,{\bf1}_{F_h(u)\equiv v\bmod M},
 \qquad u\bmod 2M,\quad v\bmod M.
\]
A row law at depth \(L+n\) evolves by \(B_{L+n-1}\cdots B_L\). The square **Haar lift** is
\[
 P_L(r,v)=\tfrac12\{B_L(r,v)+B_L(r+M,v)\}.
\]
Each fixed branch has \(F_h(u+M)\equiv F_h(u)+M/2\bmod M\) since its multiplier is odd. There is no consistent tower of square Markov factors. At \(L\ge2\) the two output atoms would have to be opposite and equally likely to hide the missing bit. Post atoms differ by 1, and for pre the gap changes by 2 as an even input advances by 2, so this cannot hold for all rows. At \(L=1\) fair post does give a uniform row. The square matrix is doubly stochastic and \(P_L^L\) has all entries \(1/M\). To see this, condition on any noise word. An input uniform on a residue cylinder is sent to the uniform cylinder one bit shorter, since the affine slope numerator is odd. In particular at each step the higher bits conditional on the low \(L\) bits are fair for a mixture of uniform \(L\)-cylinders. After \(L\) steps no fixed bits remain. This proves both assertions, and invariance of 2-adic Haar. Clamping at 1 has no such literal 2-adic extension. The unrestricted signed translations have the same lift calculation.

[C] For \(a=3,d=1,L=2\) the successive atom pairs for \(u=0,\ldots,7\) are
\[
 \text{pre }(02,21,11,12,20,03,33,30),\qquad
 \text{post }(01,23,12,12,23,01,30,30).
\]
Here \(02\) means atoms at 0 and 2 with their respective noise weights. `checks.py` checks both lifts through depth 8 on all four maps and verifies the full parity permutation for three fixed noise words per depth.

[P] **Proposition 119.2 (no uniform forgetting).** For either additive tripling chain, \(d=1,-1,5\), there is no common limit on every fixed residue depth uniformly over integer starts. Even uniform Cesàro convergence of all depths to a common law is impossible.

[P] **Proof.** For any finite horizon the residue probabilities extend continuously to \(\mathbb Z_2\). Density and integration against invariant Haar force the proposed limit to be Haar. Uniform Cesàro convergence of parity alone to \(1/2\) would then give a fixed long block with expected slope-log sum \(\le -c<0\) for every start, since \(\lambda/2<1\). For pre the branch probability is \(\epsilon+(1-2\epsilon)\Pr(X_t\text{ odd})\), for post it is the state parity probability. Bounded intercepts give negative log drift outside a finite set by §2, hence an integer stationary probability. Starting in this law gives its own residue marginals forever. Haar gives every singleton mass zero, a contradiction. This argument rules out the whole tower even when the branch coin itself is fair. It does not preclude uniform upper bounds on the **mean** branch density below \(\alpha_*\). \(\square\)

### 2. A finite certificate with an adversarial missing bit

[P,C] **Theorem 119.3.** The following are sufficient closed intervals. The offset row uses \(\zeta=1,3\) with probabilities \(1-\epsilon,\epsilon\) only when odd. Pre and post rows use one-sided \(+1\) noise.

| Map | Noise | Certified interval | Conclusion from every positive start | Largest block used |
|---|---|---|---|---:|
| \(3x+1\) | pre, post | \([.08,.91]\) | positive Harris, some positive power moment | 85 |
| \(3x+5\) | pre, post | \([.08,.92]\) | same | 168 |
| \(3x-1\) | pre, post | \([.37,.91]\) | absorption into the class of 1 | 97 |
| \(3x+\zeta\) | offset | \([.15,.83]\) | positive Harris, some positive power moment | 37 |
| \(5x+1\) | pre, post | \([.17,.83]\) | a.s. exponential escape | 71 |

[P] **Certificate proof.** For tripling charge one for an odd branch, for quintupling one for an even branch. Set \(M=2^{14}, S_0=10^7\), \(u_0=0\). For each probability cell \([\ell,h]/1000\) of width .01, for \(j=r,r+M\) and choices \(i=0,1\) write
\[
 b_i(j)=S_0\,\text{charge}_i(j)+u_t(F_i(j)\bmod M).
\]
Use the pre maps, or the offset maps \(T_{3,1+2i}\). Put
\[
 u_{t+1}(r)=\max_{j=r,r+M}\ \max_{p=\ell,h}
 \left\lceil\frac{(1000-p)b_0(j)+p b_1(j)}{1000}\right\rceil.
\]
Induction bounds the expected \(t\)-step charge by \(u_t(r)/S_0\) for **every** lift. The extra bit can be chosen anew after each history, before the next random draw. Linearity covers the entire probability cell. Let \(M_t=\max u_t\). Stop at positive gap
\[
 G_t=\begin{cases}1000tS_0-1585M_t & a=3,\\1321tS_0-2321M_t & a=5.\end{cases}
\]
The integer comparisons \(3^{1000}<2^{1585},\,5^{1000}>2^{2321}\) give a strict expected log margin \(\delta=G_t/(1000S_0)\) per block in the stated direction.

[C] `drift.c` verifies 355 cells, \(t\le200\). The minimum gaps by row are \(11245670,14500000,12365520,31314385,4699000\). Every accumulated entry is at most \(tS_0\) by induction. Intermediate products including the gap are below \(10^{14}\). The emitted columns are multiplier, baseline offset, offset-model flag, two probability numerators, length, charged maximum and gap. The last column is asserted positive for every cell. (Stage 2) An independent referee recursion with upward-rounded floating arithmetic and an exact-$\lambda$ comparator certifies all 355 cells, with largest blocks 84, 168, 97, 37, 71. The value 85 above reflects the integer comparator $1585/1000>\lambda$ (M1). The intervals are sufficient, not sharp: the cells adjacent to the four pre-noise rows fail, the 3x−1 failure below .37 having the proven cause in the boundary check below, while the offset and quintupling rows also certify $[.14,.15]$, $[.83,.84]$ and $[.16,.17]$, $[.83,.84]$ (M2).

[P] **Explicit Foster bound.** A realized block satisfies \(X_t=Ax+B\), \(A\ge2^{-t}\), \(|B|\le B_t=5\sum_{j<t}(5/2)^j\). Thus for
\[
 x\ge R=\left\lceil 2^t B_t\max(2,8/\delta)\right\rceil
\]
the absolute error between \(\log_2(X_t/x)\) and \(\log_2 A\) is at most \(\delta/2\) by \(|\log_2(1+y)|\le4|y|\) for \(|y|\le1/2\). For negative drift the absolute log ratio there is at most \(H=3t+2\). Take \(s=\min(1/H,\delta/(8H^2))\). From \(e^z\le1+z+2z^2\) for \(|z|\le1\), the conditional expectation of \((X_t/x)^{s/\ln2}\) is at most \(1-s\delta/4\). This gives a geometric bound on the time to the finite set at block epochs by iterating the killed expectation, and a finite expected sum of this power before entry. From the finite set bounded-length attempts to hit 1 have uniformly positive probability, and failures restart at bounded height. The geometric trials have finite expected total cost, including intermediate times by bounded affine growth. Normalizing the expected occupation before return to 1 gives the invariant law by telescoping. Regeneration and the self-loop give aperiodic convergence (alternatively couple independent copies upon simultaneous entry to a finite box using the sum of their power bounds and synchronized paths to 1). For the offset chain, an odd \(x>3\) admits a numerator divisible by 4, giving a smaller odd part. At 3 use \(3\to5\to8\to4\to2\to1\). The reachable 3 has a self-loop. For post apply the exact shifted coupling in §1. For positive drift all intercepts are nonnegative. Subtracting block conditional means leaves bounded martingale differences with vanishing time average (exponential Markov bound by the same Taylor inequality and summation). The liminf log growth per step is at least \(\delta/t\). \(\square\)

[R] Doumas and Papanicolaou, [A Randomized Version of the Collatz \(3x+1\) Problem, §2, equations (2.1) and (2.5)](https://arxiv.org/pdf/1503.03658), work on the odd clock with four equiprobable offsets \(1,3,5,7\). They explicitly distinguish the pair \(1,3\) before (2.5). The two-offset certificate here uses the shortcut clock and its own proof.

[P] **Boundary check.** For pre minus one, starting at \(1\bmod 2^t\) shadows the fixed state 1 for \(t\) branch decisions under every noise word. The mean odd fraction is exactly \(1-\epsilon\). So for \(\epsilon\le1-\alpha_*\) strict uniform finite-block log contraction of the leading multiplier is impossible even though a stationary probability exists. For ordinary tripling, starting at \(-1\bmod2^t\), an unbroken noiseless prefix yields expected odd count at least \(\sum_{j=1}^t(1-\epsilon)^j\). No fixed block can work down to zero. [H] These obstructions do not decide recurrence at arbitrarily small fixed \(\epsilon>0\).

### 3. Criticality, tails and parity

[P][R] **Theorem 119.4 (independently randomized parity).** Choose \(a_t=3,5\) independently with probabilities \(1-q,q\), \(d=1\), and use independent fair pre-addition. Equivalently one may use the shifted post chain. Set
\[
 q_c=\frac{2-\log_2 3}{\log_2 5-\log_2 3}.
\]
For \(q<q_c\) there is positive Harris recurrence, at equality null recurrence of the accessible closed class with a.s. entry, and for \(q>q_c\) a.s. exponential escape. In the recurrent positive case let \(\kappa>0\) be the unique positive solution
\[
 2^{-1-\kappa}\{1+(1-q)3^\kappa+q5^\kappa\}=1 .
\]
For either placement of the noise,
\[
 \Pr_\pi(X>u)\sim C u^{-\kappa},\quad
 C=\frac{\mathbb E[(AX+B)^\kappa-(AX)^\kappa]}
 {\kappa\,\mathbb E[A^\kappa\ln A]}>0. \tag{1}
\]
Use pre-stationary \(X\) and its next-step slope \(A\) and intercept \(B\) in this formula. The finite positive moments are exactly \(0<\gamma<\kappa\). This holds also for fixed \(a=3,d=5\) with \(\kappa=1\). For ordinary fair tripling \(\kappa=1\) and \(C=(1+\pi_{\rm pre}(\mathrm{even}))/(2(\tfrac34\ln 3-\ln2))\).

[P] **Proof of phase behavior.** The branch is a fresh fair bit even conditional on the entire past. Hence \(A\) is independent of \(X\) and successive slopes are iid, with masses \(1/2,(1-q)/2,q/2\) on \(1/2,3/2,5/2\). The intercept \(B\) can depend on \(X,A\), is uniformly bounded and nonnegative, and is positive on odd branches. Negative mean log gives power drift as above for any \(0<\gamma<\kappa\), by strict convexity of \(\mathbb E A^\gamma\) and the uniform \(O(1/x)\) error after division by \(x^\gamma\). Positive mean log gives escape by the strong law applied to the product lower bound.

[P] At equality put \(y=\ln x,\ Z=\ln A\). Then \(y'=y+Z+O(e^{-y})\), \(\mathbb EZ=0\), \(\mathbb EZ^2>0\). The drift of \(\ln(1+y)\) is
\[
 -\frac{\mathbb EZ^2}{2(1+y)^2}+O((1+y)^{-3}+e^{-y}),
\]
strictly negative above a finite threshold. Stop on leaving the interval between that threshold and the level \(y=H\) (Stage 2, M3: in terms of \(x\) this is height \(e^H\)). This takes finite mean time, since a long enough run of even choices suffices inside any fixed interval. The supermartingale bound makes upper exit probability \(O(1/\ln(1+H))\). Sending \(H\) to infinity and using the paths to 1 proves recurrence. A stationary law would have zero mean increment in \(\ln X\) by truncating the observable and using bounded increments. But \(\mathbb E\ln(1+B/(AX))>0\) gives strictly positive mean. This proves the null assertion.

[P] **Proof of (1).** Here \(0<\kappa\le1\) since \(\mathbb EA\ge1\). Define
\[
 f(t)=e^{\kappa t}\Pr(X>e^t),\quad
 g(t)=e^{\kappa t}\{\Pr(AX+B>e^t)-\Pr(AX>e^t)\}.
\]
Stationarity gives \(f=g+P*f\), with \(P(dz)=\mathbb E[A^\kappa{\bf1}_{\ln A\in dz}]\) and mean \(\eta>0\). The integral \(I=\int g=\mathbb E[(AX+B)^\kappa-(AX)^\kappa]/\kappa\) is finite by subadditivity and positive. Iteration gives \(f=U*g,\ U=\sum_{n\ge0}P^{*n}\). Indeed for \(0<r<\kappa\) the residual at depth \(n\) is bounded by \(e^{(\kappa-r)t}\mathbb EX^r(\mathbb E A^r)^n\).

[R] (Stage 2, E3) Equation (1) is the implicit renewal theorem of Goldie (Theorem 2.3 in the dependency map), which requires only that \(A\) be independent of \(X\); no independence of \(B\) is needed. Here \(A\perp X\), \(\mathbb E A^\kappa=1\), \(\ln A\) is non-arithmetic, and the integrability condition is the finiteness of \(I\). [P] For completeness we give a self-contained derivation of the renewal step. The measure \(U\) has uniformly bounded mass on unit intervals. After first entry the expected additional visits are bounded by \(\sum_{n\ge1}\Pr_P(S_n\le1)<\infty\) for the walk of law \(P\), by exponential Markov with a small negative parameter. Hence \(f\) has uniformly bounded integrals on unit intervals. Its monotone tail factor gives \(f(t-h)\ge e^{-\kappa h}f(t)\) for \(h\ge0\), hence boundedness. Smooth \(f,g\) by a nonnegative smooth compactly supported probability kernel, obtaining \(F,G\). All translates of \(F\) are uniformly bounded and equicontinuous, \(G\to0\) at \(+\infty\). Every locally uniform limit of translates to the right is bounded continuous and satisfies \(H=P*H\).

[P] For any two atoms \(z_i,z_j\), the variation distance between \(P^{*n}\) and its shift by \(z_i-z_j\) tends to zero. Condition on the other draws and the number from the pair. The latter tends to infinity and the conditional binomial mass function has variation against a unit shift equal in TV to its largest atom, tending to zero by the elementary factorial estimate. Iterating \(H=P*H\) gives invariance under each difference, then under one atom by harmonicity. The group generated by \(-\ln2,\ln(3/2)\) is dense, so \(H\) is constant. Integrate \(F-P*F=G\) from \(-\infty\) to \(t\) (finite there by \(f(s)\le e^{\kappa s}\)). Along any such subsequence
\[
 I=\lim\sum_zP(z)\int_{t-z}^{t}F(v)\,dv=\eta H .
\]
Thus all smoothed limits equal \(I/\eta\). Kernels supported separately on \([0,h]\) and \([-h,0]\) and monotonicity of the tail bound the limsup and liminf of \(f\) by \(e^{\pm\kappa h}I/\eta\). Send \(h\downarrow0\). Bounded displacement transfers the equivalent to post. Tail integration gives the endpoint divergence. For \(d=1,a=3\), conditioning on the parity of \(X\) gives \(\mathbb EB=(1+\Pr(X\text{ even}))/2\). \(\square\)

[P] **Masses versus tails.** For constant tripling and one-sided pre noise a positive equivalent \(\pi(n)\sim c n^{-\beta}\) at every integer is impossible. On residue classes without an odd predecessor stationarity gives \(\pi(n)=(1-\epsilon)\pi(2n)+\epsilon\pi(2n-1)\), forcing \(1=2^{-\beta}\). For post take a class for which neither \(n\) nor \(n-1\) has an odd predecessor, with even parents \(2n,2n-2\). Summability excludes \(\beta=0\).

[P] For any one-sided stationary pre tripling chain with \(d=1,5\), write \(p_-=\min(\epsilon,1-\epsilon),\ p_+=1-p_-\). All-odd runs already give \(\Pr(X\ge (3/2)^k)\ge p_-^k\), excluding exponential and stretched-exponential tails. A stronger sandwich uses
\[
 R_p(s)=2^{-s}(1-p+p3^s).
\]
If \(R_{p_+}(s)<1\), the \(s\)-moment is finite by power drift. If \(R_{p_-}(s)\ge1,\ s>0\), a finite moment contradicts strict growth in expectation due to the positive odd intercept. All these tests transfer to post. [H] For biased noise they need not meet. The exact general exponent, existence of a regular variation equivalent, and the remaining moment endpoints are unresolved here.

[P] **Why multiplier-only criticality is different.** Without the independent parity choice the Haar calculation still gives the indicated mean log under Haar. But for every \(q\) the two negative inputs \(-1,-2\) form a closed set. From \(-1\), tripling fixes it and quintupling gives \(-2\), which halves back. The stationary odd mass is \(1/(1+q)\), with log drift
\[
 \frac{\log_2 3-1+q(\log_2 5-\log_2 3-1)}{1+q}>0
\]
by both endpoints. Any fixed number of decisions is reproduced at arbitrarily large positive lifts. The all-even word is likewise forced on multiples of \(2^t\). Hence no uniform negative or positive log-slope block certificate works for that unmodified model. [H] These finite shadows prove neither escape nor recurrence there. In particular \(q_c\) in Theorem 119.4 is **not established** for the multiplier-only model.

[P] **Parity-preserving is not a phase classification.** The fair pair \(1,3\) randomizes the following bit at an odd step, even though it leaves even inputs alone. The pair \(1,5\) does not randomize that bit, yet may alter the next one. Two different offsets at a given odd step with a common later fixed noise sequence cannot have identical infinite parity futures. If their outputs differ by \(2^v\) times an odd integer, equal branch choices reduce \(v\) by one at every step until the parities differ. A deterministic infinite itinerary with infinitely many odd choices therefore has probability zero under fresh nondegenerate iid two-offset noise (sketch, Stage 2 M7: for each finite number of odd steps the itinerary fixes the choices successively using their later parity tests when the offset difference has valuation one in the numerator, or by the valuation argument for a fixed two-offset pair since subsequent differences have larger valuation than the decaying first one). This does not exclude escape along other itineraries. Conversely §4 gives parity-flipping transience.

### 4. Escape controls at fixed noise

[P] **Proposition 119.5.** For every bounded odd offset table \(1\le d(x)\le47\), including sparse edits, pre and post tripling are positive Harris recurrent when \(p_+<\alpha_*\). The power bound \(R_{p_+}(s)<1\) uses no spatial frequency assumption. At fair noise (1) also applies by exactly the same intercept proof. If the orbit is a strictly increasing all-odd edited ray with increasing map along the ray, the chance of taking its exact prescribed transitions forever under one-sided pre noise is zero, since at each ray state the positive jump halves an even input. For arbitrary rays, identical tracking and escape are logically distinct.

[P] **A fat counterexample.** On every odd \(z\) choose the smallest \(d\in\{1,7,\ldots,43\}\) making \(3z+d\equiv2\bmod8\). Thus every multiplicative odd step lands at a state \(1\bmod4\). For pre addition, immediately after such a step the next branch is odd unless a hit occurs. If that hit occurs the even branch yields an odd state, so two consecutive even branches require two hits. From then on the conditional probability of an odd branch is at least \(\epsilon\) for \(\epsilon\le1/2\). The conditional expected number of even steps between odd branches is at most \(\epsilon+\epsilon^2/\epsilon=2\epsilon\), with uniformly bounded second moment for fixed noise. The first odd branch occurs a.s. The centered gaps have vanishing sample mean by the martingale strong law (sum the centered terms divided by their indices in \(L^2\), apply the maximal inequality on dyadic tails and partial summation). The geometric bound also makes the unfinished gap sublinear a.s. The liminf odd density is at least \(1/(1+2\epsilon)\), so escape is exponential whenever \(0<\epsilon<(\lambda-1)/2\). Shift coupling gives the same post conclusion. This supplies a genuine interval of noisy transience and a separate interval of recurrence in a single table, without assuming monotonicity between them.

[R] Wave 45A, [`research/wave45/45a-sparse-mixing-test28b-harmonic-rigidity-and-crossing-cut.md`](../wave45/45a-sparse-mixing-test28b-harmonic-rigidity-and-crossing-cut.md), Pillars 1 and 3 distinguish the mod-768 fat example and the **polynomial** Test 28b ray \(r_j\asymp(1+j/128)^{32}\). Its stated enumeration scale is different from a logarithmic edit count. Below we give a separate exponentially growing \(O(\log X)\)-edit control, as in the F3 class of Wave 60, §2. [H] We do not infer small-noise recurrence for every sparse table or the particular polynomial table from their spatial sparsity.

### 5. Finite rare-event graphs with infinite-state meaning

[P] **Definitions.** Let \(A\) be the union of the named shortcut cycles, indexed by minimum. Let \(\tau=\inf\{t\ge1:X_t\in A\}\). The direct edge \(i\to j,\ i\ne j\), uses a uniform initial phase on \(C_i\) and records \(X_\tau\in C_j\), forbidding intermediate visits to **any** named cycle. A hit means a nonzero noise draw, even if clamped. Let \(d_{ij}\) be the minimum hits on such a path and \(c_{ij}\) its phase-averaged path count, with a factor \(2^{-d_{ij}}\) for symmetric signs. Free passage costs \(D_{ij}\) allow intermediate cycles. They are shortest-path distances for \(d\), since rotating around a cycle costs zero. A raw count of arbitrary zero-cost waits has no rate interpretation. The first-return convention fixes this ambiguity. Rates are per step on the trace, with physical time recovered in §6.

[P,C] **Lemma 119.6.** For the entries below, the direct probability is \(c_{ij}\epsilon^{d_{ij}}+O(\epsilon^{d_{ij}+1})\) from a uniform phase, with the same equivalent from phases \(1/|C_i|+O(\epsilon)\). Infinite cost means impossible. The table is shared by pre and post for the specified boundary convention, as checked separately.

[P] **Proof and reproducibility.** Start a breadth-first search at all cycle states in the source with weight 1. Fire one hit, then run the zero map up to the first named state. Every intermediate off-cycle state is a possible launch of the next hit. Add counts on equal-cost arrivals. Discard a launch reached earlier at lower cost, since replacing the prefix would shorten every subsequent direct path. Following the deterministic suffix beyond that launch has also been covered at the lower cost. Zero arms are checked to terminate or to join an already verified arm. An exhausted frontier proves impossibility. For every finite required cost \(d\), the finitely many histories up to that cost have bounded deterministic arms, including nonminimal histories by the same suffix argument. Thus the probability of requiring another hit before return is \(O(\epsilon^{d+1})\), even if the resulting longer excursion never returns. Each minimal history contributes its sign weight times \(\epsilon^d(1-\epsilon)^b\) for a fixed number \(b\) of zero draws. No statement on excursion *length in expectation* enters this estimate. \(\square\)

[C] **Direct matrices.** An entry \(k:c\) is cost and coefficient. The diagonal is suppressed. The minus order is \(1,5,17\), lengths \(1,3,11\). The plus-five order is \(1,5,19,23,187,347\), lengths \(3,2,5,5,27,27\). Full phases occur in `checks.txt`. The search in `graph.py` uses no height cutoff. Its depth cap is checked for completion.

~~~text
3x-1     + only                         symmetric
 1       -       inf     inf            -       inf     inf
 5       1:1     -       2:1/3          1:5/6   -       2:1/12
17       1:2/11  1:5/11  -              1:3/11  1:9/22  -

3x+5     + only
  1      -       1:1/3   1:1/3   2:1/3   inf     inf
  5      2:1     -       1:1     2:1/2   inf     inf
 19      1:1/5   1:2/5   -       2:6/5   3:2/5   3:6/5
 23      2:9/5   1:1/5   1:4/5   -       3:2/5   3:6/5
187      1:1/9   1:5/27  1:4/9   1:4/27  -       1:1/9
347      1:1/27  1:5/27  1:16/27 1:1/9   1:2/27  -

3x+5     symmetric
  1      -       1:1/6   1:1/3   2:1/6   5:7/48  5:19/48
  5      1:1/2   -       1:1/2   2:1/8   5:9/64  5:31/64
 19      1:1/5   1:2/5   -       1:1/10  3:3/8   2:1/20
 23      1:1/10  1:1/5   1:7/10  -       3:3/10  2:1/20
187      1:7/54  1:5/27  1:1/2   1:1/9   -       1:2/27
347      1:1/27  1:1/6   1:16/27 1:7/54  1:2/27  -
~~~

[C] **Free quasipotentials.** For minus the free costs are the displayed off-diagonal costs. For plus five they are

~~~text
+ only                symmetric
0 1 1 2 4 4           0 1 1 2 4 3
2 0 1 2 4 4           1 0 1 2 4 3
1 1 0 2 3 3           1 1 0 1 3 2
2 1 1 0 3 3           1 1 1 0 3 2
1 1 1 1 0 1           1 1 1 1 0 1
1 1 1 1 1 0           1 1 1 1 1 0
~~~

[P] The distinction matters even in a six-cycle problem. One-sided direct passage from 1 to 187 is impossible, while free passage costs four hits. Paths counted here are allowed to cross deterministic basin boundaries before hitting a cycle. A first change of basin label is a different stopping rule.

### 6. What the arborescences select

[P] **Minus one.** For every interior \(\epsilon\), pre has the absorbing state 1 and hence unique invariant probability \(\delta_1\). For post the two rows at 1 and 2 agree, giving exactly \((1-p)\delta_1+p\delta_2\) with \(p=\epsilon\) or \(\epsilon/2\) respectively. This uses access from every state, not a claim of almost-sure access for every parameter. The zero-noise winner is 1 despite the other cycles.

[P,C] **Theorem 119.7 (plus five, infinite-state trace).** Along any sequence \(\epsilon\downarrow0\) admitting invariant probabilities, let \(w_i=\pi_\epsilon(C_i)/\pi_\epsilon(A)\). Then \(w_i=b_i\epsilon^{v_i-5}(1+O(\epsilon))\) with the following values.

| Root | \(v_i\), plus only | \(b_i\), plus only | \(v_i\), symmetric | \(b_i\), symmetric |
|---|---:|---:|---:|---:|
| 1 |5| \(1/6\) |5| \(126/337\) |
| 5 |5| \(5/18\) |5| \(147/674\) |
| 19 |5| \(5/9\) |5| \(125/337\) |
| 23 |6| \(31/36\) |5| \(25/674\) |
| 187 |7| \(66/241\) |6| \(297/195460\) |
| 347 |7| \(168/241\) |6| \(8019/390920\) |

[P] **Proof.** The normalized restriction of a stationary law to \(A\) is invariant under the return kernel. Indeed in a stationary two-sided sample split visits at time 0 according to the last earlier visit to \(A\). A first visit ever has probability zero by disjointness of its translates. The same argument for last visits gives return a.s. from the restricted law. Finite positive paths in the table and access to 1 show all these phases have positive mass. Around any named cycle, \(\pi(Tx)\ge(1-\epsilon)\pi(x)\). The phase distribution conditional on the cycle is thus uniform with relative error \(O(\epsilon)\), even on a rare cycle. Average the return matrix over these actual phase laws. This gives a stochastic matrix \(Q\) with stationary row \(w\), without claiming that successive cycle labels are Markov. Lemma 119.6 applies entrywise.

[P] For completeness the weight of root \(i\) is proportional to the sum over trees directed toward \(i\) of \(\prod Q_{xy}\) on their edges. To verify balance, add an outgoing edge from root \(i\) to a different vertex. It creates one directed cycle through \(i\). Removing the incoming edge to \(i\) gives a tree rooted at its former predecessor with that edge marked. The reversible correspondence equates total outward and inward weight. Irreducibility implies uniqueness by the maximum principle for harmonic functions. The least summed edge cost is \(v_i\). Summing products of \(c_{xy}\) on all minimizing trees gives \(B_i\), with \(b_i=B_i/\sum_{v_j=5}B_j\). Positivity prevents cancellation. [C] The two lists of \(B_i\) in the stated order are
\[
 (241/1215,241/729,482/729,7471/7290,44/135,112/135),
\quad (203/486,1421/5832,3625/8748,725/17496,11/6480,11/480).
\]
`graph.py` enumerates outgoing choices at each nonroot and checks reachability of the root. \(\square\)

[P] **An unconditional order of limits.** Start in \(A\), take \(N\epsilon\to\infty,\ N\epsilon^2\to0\). The empirical state law converges in probability in total variation to the mixture of uniform cycles with \(v_i=5\) and weights \(b_i\). In fact all one-hit arms from \(A\) return within a fixed \(H\) if further hits are suppressed. The probability of a pair of hits within \(H+1\) steps is at most \(N(H+1)\epsilon^2\). Off this event, off-cycle time is at most \(H\) times the hit count, hence \(o_P(N)\), and on-cycle phase counts differ within each cycle by at most twice the hit count plus two. For each phase and sign, observed hit counts differ from the corresponding noise probability times phase visits by \(o_P(N\epsilon)\) by martingale variance \(\le N\epsilon\). Summing actual intercycle changes gives net imbalance at most two per label, including any unfinished arm. Dividing by \(N\epsilon\) shows every limiting weight vector annihilates the generator with off-diagonals \(c_{ij}{\bf1}_{d_{ij}=1}\) and zero row sums. The table gives one closed communicating class in either case. Its unique stationary vector is exactly the cost-5 tree vector. Compactness of the finite simplex gives the stated convergence. This is a finite-time selection theorem even if the infinite chain has no equilibrium at small noise.

[P] **The missing scalar.** Write \(\rho_\epsilon=\pi_\epsilon(\cdot\mid A)\). By partition into excursions (equivalently sum the events of a last visit \(k\) steps ago),
\[
 \pi_\epsilon(A)^{-1}=\mathbb E_{\rho_\epsilon}\tau=1+\mathbb E_{\rho_\epsilon}(\tau-1). \tag{2}
\]
For plus five let \(E\) be a second hit before return, counting a hit on the returning step. A single hit costs at most \(H\) steps in its absence and \(\Pr(E)=O(\epsilon^2)\). On the stationary existence hypothesis, full concentration on \(A\) is equivalent to
\[
 \mathbb E_{\rho_\epsilon}[(\tau-1){\bf1}_E]=o(1). \tag{3}
\]
A bound \(o(\epsilon^{-2})\) for the mean remaining hitting time from the finitely many second-hit exit states suffices, with returning states assigned zero. If all sufficiently small parameters have stationary probabilities, these are tight, and there are no other deterministic cycles, concentration follows as well. Indeed any weak limit is deterministic-invariant by the uniform \(O(\epsilon)\) kernel perturbation, and a probability on a countable deterministic system is supported on periodic points by recurrence of its atoms. [H] Neither tightness nor the cycle census nor (3) is assumed proved. The weights therefore settle the ratios and the observation window, not the unconditional stationary limit on \(\mathbb N\).

[C] **Finite comparison with exact arithmetic.** Take \(H_0=A\) together with all states on all deterministic one-hit arms, for both placements and both signs on plus five. It has 910 states and maximum 32800. Redirect every exit to 1. `finite.py` eliminates one state \(x\) at a time with remaining transition update \(p_{ij}\gets p_{ij}+p_{ix}p_{xj}/(1-p_{xx})\), restores its weight by the incoming equation, normalizes, and checks all 910 original stationary equations exactly. The full rational **cycle totals and complement** are in `finite.txt`. The entries here are floors in millionths in phase-group order.

~~~text
placement   law     k    C1     C5     C19    C23   C187 C347  outside A
post        +       1   168663 132289  87683  51210  122   69  559961
post        +       4   203145 212932 332246  27092   64   21  224496
post        +       8   171478 271687 532237   2797    1    0   21797
pre         +       1   190260 152051 143282  63977  584  283  449558
pre         +       4   180773 222570 358768  31202  325   79  206280
pre         +       8   167840 273667 536542   3227    3    1   18715
post        sym     1   277414 108361  40814  28342   12    7  545047
post        sym     4   358778 166111 251755  37652   31   19  185651
pre         sym     1   271889 105229  70222  33726  299  115  518517
pre         sym     4   341167 174082 275893  40256   65   46  168487
~~~

[P] Here \(\epsilon=2^{-k}\). Redirection preserves the one-hit generator but can alter higher-order coefficients. These are **finite comparison laws only**. The exact minus laws above are checked at \(k=1,4,8,16\).

#### 6.1 A barrier to reading off the conjecture

[C] `access.py` closes \(\{1,2\}\) under deterministic steps, then one additional hit and deterministic closure, seven times for ordinary tripling. Each new arm must meet the previously verified set without a repetition. Counts at seven hits for pre plus, pre symmetric, post plus, post symmetric are respectively \(13783,35823,15312,40854\). Maxima are \(15289316\) for plus and \(197632628\) for symmetric.

[P] Hence \(D(\{1,2\},C)\ge8\) for any hypothetical additional cycle or even its deterministic basin. The access lemma makes the cost finite for a specified cycle. In reverse, from a minimum \(m\) a pre path of even choices reaches 1 using at most \(\lceil\log_2 m\rceil\) hits. For post start at the phase just before \(m\) and shift that path, appending a zero jump. No ordering of these costs in general follows. With \(A=\{1,2\}\), the analog of (3) uses the eighth hit. In particular \(\Pr(\tau\text{ includes eight hits})=O(\epsilon^8)\), and a uniform \(o(\epsilon^{-8})\) bound for the remaining expected return time after hit eight would suffice. The same elementary pair-counting argument with eight hits in bounded span gives concentration of occupation starting in \(A\) if \(N\to\infty,\ N\epsilon^8\to0\). Indeed arms with at most seven hits have uniformly bounded duration until return or the eighth hit. The union bound for the exceptional event is \(O(N\epsilon^8)\), and the expected fraction spent on ordinary detours is \(O(\epsilon)\).

[P] An invariant limit supported on 1 and 2 can ignore a deterministic component. Here is an exact shortcut countermodel for the inference. Change \(T(3)\) to 2, and set \(d(5)=d(11)=7\). Then \(5\to11\to20\to10\to5\) persists, but \(\{1,2\}\) is closed for pre one-sided noise with rows \((\epsilon,1-\epsilon)\) and \((1-\epsilon,\epsilon)\). Its unique stationary law is uniform for every interior parameter, and post has the same limit. The edit at 3 has negative offset. For a positive-offset obstruction to the *unique-winner implies no other cycle* principle, the plus-five trace already shows suppressed deterministic cycles, and the minus chain proves the implication false without a tightness assumption on any other chain. [H] No theorem transferring a selected equilibrium to deterministic attraction on the exact \(+1\) table is supplied by these data.

---

## Part II · Continent 120 (Test 147)

### 7. The joint limit and its clocks

[P] Put \(b(x)=x\bmod2\), \(\mathbb T=\mathbb R/\mathbb Z\), \(S(x,\theta)=(Tx,\theta+\lambda b(x))\). The parity itinerary is an isometric homeomorphism onto the one-sided binary shift with distance \(2^{-\text{first disagreement}}\). Indeed the inverse branches \(g_0(y)=2y,\ g_1(y)=(2y-1)/3\) each halve 2-adic distances and have disjoint images covering the space. Nested cylinders prove the claim and identify Haar with fair product measure.

[P] **Theorem 120.1 (escape encoding).** Let \(n_j=T^jn_0\to\infty,\ \theta_j=\{\log_2 n_j\}\), and \(K_N=\sum_{j<N}b(n_j)\). The exact identity
\[
 \log_2 n_N=\log_2 n_0+\lambda K_N-N+E_N,\qquad
 E_N=\sum_{j<N} b(n_j)\log_2(1+1/(3n_j)) \tag{4}
\]
gives \(E_N=o(N)\). The one-step angle error tends to zero. For any continuous test function, uniform continuity and telescoping the true successive values show that each empirical weak limit \(\nu\) is \(S\)-invariant. Its marginal \(\mu\) is \(T\)-invariant and
\[
 p=\mu(b)\ge\alpha_*,\qquad \int [(\lambda-1)b-(1-b)]\,d\mu=\lambda p-1\ge0.
\]
The exact Fourier version for any continuous \(f\) and integer \(m\) is
\[
 \int f(x)e(m\theta)\,d\nu
 =\int f(Tx)e(m\theta)e(m\lambda b(x))\,d\nu . \tag{5}
\]
The bound is on the cluster average. Separate ergodic components need not individually inherit it from this proof.

[P] **A stronger error statement.** In (4) the errors actually sum. In a shell \([2^h,2^{h+1})\) there are no repeated states. The next \(h\) branch bits are different words for different states of that shell. If \(K\le c h\) with \(1/2<c<\alpha_*\), the state \(h\) steps later is \(\le C3^{ch}\). Indeed its initial-value contribution is \(<2\cdot3^K\) and the intercept sum is bounded by \(3^K\sum_{i\ge1}2^{-i}\) after expanding the affine recurrence from the last step. Distinct visit times have distinct endpoints. The other words number at most \(2^{hH_2(c)}\) by weighting bits with probabilities \(c,1-c\), where \(H_2\) is binary entropy. Dividing by \(2^h\) gives a summable geometric bound. Hence \(\sum_j1/n_j<\infty\), and \(\lambda K_N-N\to+\infty\). This last conclusion still allows \(o(N)\) drift.

[R] This is a short rederivation of the summability input from Wave 31B, [`research/wave31/31b-divergent-summability-and-affine-defects.md`](../wave31/31b-divergent-summability-and-affine-defects.md), Pillar 3, `divergent_shortcut_reciprocal_tail_bound` and `divergent_odd_reciprocal_summable`. It does not extend by the same word count to arbitrary edited tables or to quintupling.

[P] **Extra 3-adic coordinate.** Append \(z\in\mathbb Z_3\) with \(z'=(3^{b(x)}z+b(x))/2\), a continuous factor update. The empirical diagonal \(z_j=n_j\) obeys it exactly. Over a stationary two-sided history with positive ergodic odd frequency, backward compositions of length \(k\) have diameters \(3^{-\sum_{i=-k}^{-1}b_i}\) and nested images. Their intersection fixes the current \(z\) uniquely. A stationary one-sided law has a unique stationary history law by shifting every finite window to nonnegative indices. Thus each positive-frequency ergodic lift here has exactly one extension by \(z\), a factor of the history process, with unchanged circle distribution. The same proof applies with constant unit offset by changing the additive term. At the all-even component the contraction disappears and uniqueness is not asserted.


### 8. Fiber spectrum and mixing

[P] On \(L^2(\mathrm{Haar}\otimes d\theta)=\bigoplus_{m\in\mathbb Z}H_m\), \(H_m=L^2(\mathrm{Haar})e(m\theta)\), the Koopman and Hilbert adjoint operators are
\[
 U_m f(x)=z^{b(x)} f(Tx),\qquad
 L_m f(y)=\tfrac12[f(g_0 y)+\bar z f(g_1 y)],\qquad z=e(m\lambda).
\]
The conjugate is required by the Hilbert pairing. The positive-sign transfer in a bilinear Fourier convention is \(L_{-m}\). Let \(a_m=(1+\bar z)/2\). Its modulus is \(|\cos(\pi m\lambda)|\), strictly between 0 and 1 for \(m\ne0\), since \(2^r=3^s\) has no positive solutions.

[P] **Theorem 120.2 (spectra).** On the full complex Hölder space \(C^\gamma\), norm sup plus \(\gamma\)-seminorm for the stated ultrametric, \(\gamma>0\) including Lipschitz \(\gamma=1\),
\[
 \sigma(L_m)=\{w:|w|\le2^{-\gamma}\}\cup\{a_m\},\qquad
 \sigma(U_m)=\{w:|w|\le2^\gamma\}.
\]
On \(L^2\) both spectra are the closed unit disk. On the space \(V_r\) of functions of the first \(r\ge1\) bits, \(L_m\) has characteristic polynomial \(w^{2^r-1}(w-a_m)\). The union of all \(V_r\) has algebraic transfer spectrum \(\{0,a_m\}\). The forward operator maps \(V_r\) to \(V_{r+1}\) and on the union has algebraic spectrum \(\mathbb C\). This union alone is not a Banach space.

[P] **Proof.** \(L_mU_m=I\), \(U_m\) is an \(L^2\) isometry and \(L_mV_r\subset V_{r-1}\). These give the finite spectra by the filtration, with the inverse outside the two eigenvalues compatible across levels. On the Hölder quotient by constants the seminorm contracts under \(L_m\) by \(2^{-\gamma}\). This is a complete norm there by choosing representatives vanishing at one point. The triangular decomposition with constants and a Neumann series give the upper inclusion. For a nonzero first-bit function \(h\in\ker L_m\), the series \(\sum_{n\ge0}w^nU_m^n h\) converges in \(C^\gamma\) for \(|w|<2^{-\gamma}\), since \(\|U_m^n\|=O(2^{n\gamma})\) by splitting pairs according as the first \(n\) bits agree. It is an eigenvector of \(L_m\) with eigenvalue \(w\), nonzero by applying \(I-U_mL_m\). On \(L^2\) the same series works for \(|w|<1\) and adjoint duality gives the other disk.

[P] To show the larger forward disk, suppose \(U_m h-wh=f\) for a first-bit function \(f\) outside the line spanned by \(U_m1-w\). Compare two sequences with the same arbitrary prefix of length \(n\) and arbitrary tails \(x,y\). Iterating the difference equation through that prefix gives
\[
 |h(x)-h(y)|\le |w|^n[h]_\gamma 2^{-n\gamma}.
\]
When \(|w|<2^\gamma\), \(h\) is constant, impossible. For locally constant \(h\) the right-hand difference vanishes for long prefixes at any \(w\). Closure and the norm bound complete the proof. \(\square\)

[P] **Exact cylinder rate.** For \(f\in V_r\) and \(n\ge r\),
\[
 L_m^n f=a_m^{n-r}\,2^{-r}\sum_{|w|=r}\bar z^{\#1(w)} f(w).
\]
In particular \(\langle U_m^n g,f\rangle=\langle g,L_m^n f\rangle\) with the first slot linear. This is an equality including cancellations. At \(m=0\) centered correlations vanish after \(r\). At nonzero frequency constant base functions attain the rate \(|a_m|^n\). Cylinder trigonometric polynomials are dense, so the product is mixing. No single exponential rate below 1 works uniformly across all frequencies. At a convergent \(p_k/q_k\) of \(\lambda\), if \(\Delta_k=|q_k\lambda-p_k|\le1/2\),
\[
 2\Delta_k^2\le 1-|a_{q_k}|\le\tfrac12\pi^2\Delta_k^2,\qquad
 (q_{k+1}+q_k)^{-1}<\Delta_k<q_{k+1}^{-1}.
\]
The second pair follows by substituting the next complete quotient in the convergent formula with determinant \(\pm1\). Thus the correlation time is of order \(q_{k+1}^2\). This differs from the occupation resonance scale below.

### 9. Typical integers, exact oscillations and continued fractions

[P] Use interval discrepancy \(D(P)=\sup_I|P(I)-|I||\) over half-open circular intervals. Let \(D_n^\lambda\) be the discrepancy of \(0,\lambda,\ldots,(n-1)\lambda\) modulo one. For uniform integer starts in \([2^L,2^{L+1})\), \(D_L^{\rm int}\) uses the actual first \(L\) shortcut logarithms including the seed. The same bounds apply to any consecutive block of \(2^L\) integers with lower endpoint at least \(2^L\).

[P,R] **Theorem 120.3.** With \(n=\lfloor L/2\rfloor\), as \(L\to\infty\),
\[
 \mathbb E D_L^{\rm int}\asymp D_n^\lambda+L^{-1/2},\qquad
 D_L^{\rm int}=D_n^\lambda+O_P(L^{-1/2}). \tag{6}
\]
More precisely the mean absolute difference is \(O(L^{-1/2})\). If \(\mu_0=\mu(\lambda)\) denotes the conventional irrationality exponent for \(|\lambda-p/q|\), then
\[
 \liminf_{L\to\infty}\frac{-\log\mathbb E D_L^{\rm int}}{\log L}
   =\min\{1/2,1/(\mu_0-1)\},\qquad
 \limsup_{L\to\infty}\frac{-\log\mathbb E D_L^{\rm int}}{\log L}=1/2 . \tag{7}
\]
Here \(O_P\) is boundedness in probability under the specified sampling. There is no assertion about a single fixed positive seed as \(L\to\infty\).

[P] **Step 1.** The first \(L\) parity bits \(B_j\) are independent fair bits by the isometry. Temporarily ignore the seed phase, a common rotation, and set \(Z_j=e(m\lambda K_j)\). Equation (4) and \(n_i\ge2^{L-i}\) give \(|E_j|\le C2^{j-L}\). Dropping the last \(\lceil3\log_2 L\rceil\) terms costs \(O((\log L)/L)\) in discrepancy. On the rest bracketing an interval by its enlargement and shrinkage costs \(O(L^{-3})\). No independence of the actual seed phase is needed.

[P,R] **An explicit Erdős–Turán form.** For the ideal phases, \(z=e(m\lambda),\ a=(1+z)/2\), direct pair counting gives
\[
 V_m(L)=\mathbb E\left|\sum_{j<L}Z_j\right|^2
 =L+2\Re\sum_{h=1}^{L-1}(L-h)a^h
 =L+2\Re\frac{a^{L+1}-a}{(1-a)^2}. \tag{8}
\]
In the last step \(\Re(a/(1-a))=0\). Here \(a=(1+z)/2\) is the complex conjugate of \(a_m\) of §8, with the same modulus (Stage 2, M4). In particular the fluctuation baseline is \(L\) for a fixed nonzero frequency. For any \(H\ge1\),
\[
 \mathbb E D_L^{\rm int}\le \frac{2}{H+1}+
 \frac{6}{L}\sum_{m=1}^H\frac{\sqrt{V_m(L)}}m
 +\frac{2}{L}\sum_{m=1}^H6\pi\sum_{j<L}C2^{j-L}.
 \tag{9}
\]
One may take \(C=1/(3\ln 2)\) from the geometric sum. The last term follows from \(|e(u)-e(v)|\le2\pi|u-v|\). The constants in the first two terms are deliberately enlarged. Alternatively use Step 1 to replace the last term by \(O(\log L/L)\) independent of \(H\). [R] The discrepancy inequality and the two-log input are checked in Lagarias and Soundararajan, [*Benford's law for the 3x+1 function*, Proposition 3.2, (3.5), and Lemma 5.3, (5.11)](https://arxiv.org/pdf/math/0509175). For a conservative interval version one may also use the usual majorant bound \(1/(H+1)+2\sum_{m\le H}(1/(H+1)+1/(\pi m))|\widehat P(m)|\) with enlarged constants. We use the printed Rhin estimate (Rhin, inequality (8), as quoted in their (5.11); Stage 2, E4), not a claim of the best available exponent.

[P] **Step 2, removing a logarithmic loss.** Extend the iid bits. Each phase \(j\lambda\) in order is held for \(G_j\) trials up to and including the next 1. These iid geometric variables have mean 2, variance 2. Replace time \(L\) by the end of \(n\) complete runs. The number of inserted or deleted observations has mean \(\le1+\sqrt{2n}\). For each interval \(I\), the complete-run centered count differs from \(2\sum_{j<n}({\bf1}_I(j\lambda)-|I|)\) by
\[
 \sum_{j<n}(G_j-2)({\bf1}_I(j\lambda)-|I|).
\]
Sort the \(n\) phases once. The \(G_j-2\) in this deterministic order are still independent. The supremum is bounded by four times the largest absolute partial sum, of mean at most \(2\sqrt{2n}\) by the \(L^2\) maximal inequality. For clarity, stopping at first crossing \(u\) gives \(u\Pr(M\ge u)\le \mathbb E(|S_n|{\bf1}_{M\ge u})\) by conditioning, and integration and Cauchy–Schwarz give \(\|M\|_2\le2\|S_n\|_2\). Divide by \(L\), accounting for \(|2n-L|\le1\). Step 1 proves the mean difference bound.

[P] **Step 3, matching lower bound.** At \(m=1\),
\[
 \sum_{j<L}Z_j=2\frac{1-Z_L}{1-z}-\sum_{j<L}(2B_j-1)Z_j.
\]
The martingale sum has second moment \(L\) and fourth moment \(O(L^2)\). Indeed for either real coordinate the conditional fourth-power recursion adds at most \(6S_j^2+1\), by symmetry. Interpolation gives mean absolute value \(\gg\sqrt L\). The boundary term is bounded, and the sum of the actual phase errors is \(O(1)\). Integration by parts bounds a first harmonic in modulus by \(2\pi D\). Thus \(\mathbb ED_L^{\rm int}\gg L^{-1/2}\). Combined with Step 2 this proves (6) even when the rotation discrepancy nearly vanishes.

[P] **Step 4, Ostrowski bounds.** Use the continued-fraction recurrence \(q_{i+1}=a_{i+1}q_i+q_{i-1}\), ignoring a duplicate initial 1 when convenient. Greedily expand \(n=\sum b_i q_i\), \(0\le b_i\le a_{i+1}\). Each block of length \(q_i\) lies within \(1/q_{i+1}\) of a rotated rational grid, term by term. Its unnormalized interval error is bounded by 4, including endpoints. Thus
\[
 D_n^\lambda\le\frac4n\sum b_i,\qquad
 D_n^\lambda\ge\frac{|\sin(\pi n q_i\lambda)|}
 {2\pi q_i n|\sin(\pi q_i\lambda)|}. \tag{10}
\]
The lower bound is the exact geometric sum and integration by parts. In particular \(n=\lfloor q_{i+1}/4\rfloor\) gives \(\gg1/q_i\).

[P] To see the exponent relation without an extra approximation hypothesis, convergents minimize \(\|k\lambda\|\) for \(1\le k<q_{i+1}\) at \(q_i\) once past the initial duplicate. Express the integer pair in the unimodular basis of two consecutive convergents \(i,i+1\). With nonzero second coefficient, the denominator bound forces opposite signs, so the signed errors add in magnitude. With zero second coefficient the assertion is immediate. The displayed bounds on \(\Delta_i\) now give \(\tau=\mu_0-1=\limsup\log q_{i+1}/\log q_i\). For each \(s>\tau\) one has \(q_{i+1}\ll_s q_i^s\), hence \(b_i\ll_s\min(q_i^{s-1},n/q_i)\). Summing on either side of \(n^{1/s}\) using at least Fibonacci growth gives \(D_n^\lambda\ll_s n^{-1/s}\). Together with (10) on the resonant subsequence and \(D_{q_i}^\lambda\le4/q_i\), this proves (7). For the printed Rhin bound take \(u_0=0,\ u_1=-p,\ u_2=q\) in (5.11), with \(p\) nearest to \(q\lambda\). Then \(|q\lambda-p|\gg q^{-7.616}\), so \(\mu_0\le8.616\), \(\tau\le7.616\), and \(q_{i+1}\ll q_i^{7.616}\) by the bounds on \(\Delta_i\). The same digit sum works at \(s=7.616\) with an unspecified constant. In particular \(\mathbb E D_L^{\rm int}\ll L^{-1/7.616}\). This exponent is a guaranteed bound, not an identification of \(\mu_0\). \(\square\)

[P] **Sharp resonance scale for typical samples.** When \(q_{i+1}/q_i^2\to\infty\) on a subsequence, \(L=2\lfloor q_{i+1}/4\rfloor\) has \(D_L^{\rm int}\gg1/q_i\) with probability tending to one by (6). No assumption that such a subsequence exists for \(\lambda\) is used. The length \(q_{i+1}\) here comes from coherent rotation sums rather than the \(q_{i+1}^2\) correlation decay of §8.


### 10. Complete ergodic classification

[P] **Theorem 120.4 (the missing Fourier mean).** Let \(\mu\) be an ergodic \(T\)-invariant probability. Define
\[
 \mathcal H_\mu=\{m\in\mathbb Z:\ \phi_m(Tx)=e(m\lambda b(x))\phi_m(x)
 \text{ for some measurable }|\phi_m|=1\ \mu\text{-a.e.}\}.
\]
This is a subgroup. If it is trivial, the only lift is \(\mu\otimes d\theta\), ergodic. Otherwise write it as \(h\mathbb Z,\ h>0\), choose \(\phi=\phi_h\), and let \(c\) range over the unit circle. All ergodic lifts, without duplication for this choice of \(\phi\), have conditional law uniform on the \(h\) solutions of
\[
 e(h\theta)=c\,\phi(x). \tag{11}
\]
They are non-Benford exactly when
\[
 \exists\, j\in\mathbb Z\setminus\{0\}:\quad \int\phi(x)^j\,d\mu(x)\ne0. \tag{12}
\]
Equivalently some nonzero twisted frequency has an invariant base vector with nonzero mean. The ordinary point spectrum of the base without twisting does not in general answer this question.

[P] **Proof.** An ergodic lift projects to an ergodic base. For any lift over an ergodic base put \(F_m(x)=\mathbb E[e(m\theta)\mid x]\). Invariance implies
\[
 F_m(Tx)=\mathbb E[e(m\lambda b(x))F_m(x)\mid Tx].
\]
The variables before and after projection have the same \(L^2\) norm since \(\mu\) is invariant. Equality for orthogonal projection implies \(F_m(Tx)=e(m\lambda b(x))F_m(x)\) a.e. Its modulus is constant by ergodicity. Thus each nonzero conditional coefficient gives a solution. Ratios of solutions at the same frequency are invariant, and products and conjugation show the subgroup assertion. This proof handles the noninvertible shift directly.

[P] In the trivial case all nonconstant coefficients vanish. Otherwise the quotient \(e(h\theta)/\phi(x)\) is invariant, hence constant for an ergodic lift. Coefficients outside \(h\mathbb Z\) vanish and those at \(jh\) equal \(c^j\phi^j\) conditionally. Fourier uniqueness gives exactly (11). Conversely the conditional probabilities in (11) are carried to one another by the cocycle, so give invariant lifts. Any invariant decomposition would still project to \(\mu\) by its ergodicity and stay on the same level set, where the conditional coefficients already give uniqueness. This proves ergodicity, also in the trivial case. Integrate the coefficients to obtain (12). The subgroup criterion characterizes failure of ergodicity of the **product**. It alone does not characterize nonuniform projected marginals. \(\square\)

[P] **Theorem 120.5 (return-time formula).** Let \(\nu\) be an ergodic lift with \(p=\mu(b)>0\). On the section \(b=1\) the normalized angle distribution is Lebesgue. If \(r\) is the number of steps until the next odd state, let \(R(t)\) be its conditional mean at section angle \(t\). Then
\[
 \frac{d\nu_{\mathbb T}}{dt}(u)=p\,R(u-\lambda)\quad\text{a.e.},\qquad
 \int R=1/p. \tag{13}
\]
In particular the density is at least \(p\), the interval discrepancy is at most \(1-p\), and neither singular nor atomic projected laws are possible at positive ergodic odd density. At \(p=0\) the base is \(x=0\) and ergodic circle laws are point masses.

[P] **Proof.** Take \(f=1\) in (5). For \(m\ne0\), \((e(m\lambda)-1)\int b e(m\theta)d\nu=0\), proving the assertion on the section even without ergodicity. In a stationary history partition times by the most recent strictly earlier odd visit. Such visits exist a.s. in the positive ergodic case. A section visit at \(t\) contributes the **next** \(r\) samples, all at \(t+\lambda\), including the next odd visit. Summing this identity against tests gives (13) by nonnegative summation, and testing 1 gives the mean. The lower bound on density yields the discrepancy bound by writing the projection as \(p\,dt\) plus a positive measure of mass \(1-p\). At zero density all itinerary bits vanish. \(\square\)

[P] For nonergodic laws the restriction to histories with an odd visit is still covered by the same partition, the rest being an all-even component with arbitrary invariant angle law. Thus a singular part in a cluster can only come from the all-even component. Positive *average* drift does not by itself exclude that component.

#### 10.1 An explicit counterexample to the coboundary-only test

[P] On successive odd visits use the rotation \(t\mapsto t+\lambda\), starting with \(t\) uniform. Independently at each visit, if \(t\in I=[0,1/2)\) choose gap \(r=1,2\) with equal probabilities. Outside \(I\) choose \(r=1,3\) with probabilities \(3/4,1/4\). In both cases the mean is \(3/2\). Build the stationary tower with one level per shortcut, putting bit 1 at level 0 and zero elsewhere, assigning equal level mass above the base law and normalizing by \(3/2\). The angle is \(t\) at level 0 and \(t+\lambda\) at the remaining levels. The resulting measure pushes to an ergodic lift with \(p=2/3>\alpha_*\). Indeed a rotation times an iid shift is ergodic: expanding an invariant function in rotation characters gives shift eigenfunctions, and independence of disjoint cylinders gives mixing of the shift by density, hence no nonconstant eigenfunctions. Tower invariants restrict to base invariants.

[P] The future word determines the angle. At an odd visit, the closure of \(\{j\lambda\bmod1:r_j=2,\ j\ge0\}\) equals \(\overline I-t\) a.s. Each open subarc inside has infinitely many rotation visits and independent probability \(1/2\) to mark each. Use a countable basis. This translated semicircle uniquely identifies \(t\) measurably. At an even level use the next odd visit, which has the current angle. Hence \(h=1\), since \(e(\theta)\) is a measurable function of the itinerary. Nevertheless (13) gives constant density 1. All ergodic lifts here are rotations of this graph, all Benford. This refutes the proposed iff even on the relevant side of the drift threshold.

### 11. Sturmian resonances and what integers can realize

[P] **Theorem 120.6 (exact slope locus).** For irrational \(0<\alpha<1\) use the mechanical word
\[
 b_j(t)=\lfloor t+(j+1)\alpha\rfloor-\lfloor t+j\alpha\rfloor,\quad
 t\in[0,1),\qquad t'=\{t+\alpha\}.
\]
Push Lebesgue measure through this coding and the inverse parity map to obtain \(\mu_\alpha\). On its support times the circle, unique ergodicity fails exactly when
\[
 \exists\,m\ge1,\ k,\ell\in\mathbb Z:\quad
 m\lambda\alpha=k+\ell\alpha,
 \qquad\text{equivalently}\qquad
 1/\alpha\in\mathbb Q+\mathbb Q\lambda . \tag{14}
\]
Here \(k\ne0\) and the coefficient of \(\lambda\) in the reciprocal is nonzero. All ergodic lifts in that case are non-Benford. For \(0<\alpha\le1\) rational the periodic coding has a unique lift on its support, uniform in angle. These assertions restrict without modification to \([\alpha_*,1]\).

[P] **Proof.** The cumulative word sums give \(\lfloor t+n\alpha\rfloor\). The cutpoints \(1-\{n\alpha\}\) are dense, determining \(t\) with endpoint sides retained. On the closure of the word coding there is a continuous real-valued intercept \(t\in[0,1]\) with 0 and 1 separated. Indeed any converging sequence of words can have only one limiting real intercept, as a strict intermediate cutpoint separates two different candidates. The shift identity \(t'=t+\alpha-b\) holds by continuity in this model. Modulo 1 this is a factor to irrational rotation, with only countably many split points, each of measure zero under the unique rotation probability. Rotation uniqueness follows by Fourier coefficients. This proves base unique ergodicity and measurable isomorphism. Coding by \([0,\alpha)\) instead of \([1-\alpha,1)\) is a translated convention.

[P] Since \(b=\alpha+t-t'\), the change of angle \(\theta\mapsto\theta+\lambda t\) gives constant increment \(\lambda\alpha\). The equation for frequency \(m\) now asks for a rotation eigenfunction of eigenvalue \(e(m\lambda\alpha)\). Expanding in integer characters of \(t\) gives precisely (14), with no further condition on \(m\lambda\). No step-function coboundary theorem is needed. In original coordinates a solution is
\[
 \phi_m(t)=e((\ell-m\lambda)t)=e(-kt/\alpha).
\]
Its integral over \([0,1]\) is nonzero since \(\ell-m\lambda\) is irrational. Theorem 120.4 now gives all lifts. In the nonresonant case it gives uniqueness among all invariant probabilities. In the resonant case (11) gives a continuous family of level sets with \(h\) sheets, where \(h\) is the least positive resonant \(m\). At rational slope, after a period with \(r>0\) ones the return angle rotates by the irrational \(r\lambda\), forcing uniformity at each phase. \(\square\)

[P] **Critical case.** At \(\alpha=\alpha_*\), \(h=k=1,\ell=0\). The graphs
\[
 \theta=c-\lambda t\bmod1,\qquad c\in\mathbb T
\]
are continuous on the split support. They are invariant because \(\lambda b=1+\lambda(t-t')\). The projected density at \(u\) is
\[
 \lambda^{-1}\big(1+{\bf1}_{[0,\lambda-1)}(\{c-u\})\big)
\]
up to null boundaries, by wrapping a uniform interval of length \(\lambda\). Its discrepancy is \((\lambda-1)(2-\lambda)/\lambda\). A mixture can restore uniformity. Here it does so only for Haar mixing of \(c\), since every nonzero Fourier coefficient of the single graph's projection is nonzero. In particular the answer for a critical base cluster depends on the joint lift.

[P] **Positive entropy with a critical Sturmian factor.** Start with the two-sided critical word. At each occurrence of \(10\) swap it to \(01\) independently with small probability \(\eta>0\). Such pairs are disjoint. With \(s_j\) the indicator of a swap starting at \(j\), the new bit is \(b'_j=b_j-s_j+s_{j-1}\). Put \(\theta'_j=-\lambda t_j-\lambda s_{j-1}\) modulo one. This obeys the new cocycle, has the original odd density, and has nonzero first circle harmonic for small \(\eta\) by continuity at zero. Ergodicity follows from the rotation times iid argument. The entropy rate is positive: conditional on the original intercept, all interior swap choices can be read from the output pair at the known positions. Its block entropy is bounded below by the expected number of interior \(10\)'s times the positive binary entropy of \(\eta\).

[P] The original intercept is even a measurable factor of the **one-sided** altered base. For fixed initial \(t\), the conditional mean of \(b'_j\) is a step function \(g(t+j\alpha_*)\), differing uniformly from the original indicator by at most \(\eta\) (Stage 2, M6). Its first Fourier coefficient is nonzero for small \(\eta\). The centered errors times \(e(-j\alpha_*)\) have vanishing average a.s., by splitting even and odd indices into independent bounded families conditional on \(t\). Rotation averaging gives
\[
 \lim_{N\to\infty}N^{-1}\sum_{j<N}b'_j e(-j\alpha_*)=
 e(t)\int_0^1g(v)e(-v)\,dv .
\]
Hence \(t\), and a.e. the original Sturmian word, are recovered. This is an invariant-measure construction, not a positive-integer start.

#### 11.1 Single-orbit tests

[P] If the successive odd times of a divergent ordinary orbit are \(t_i\), let \(r_i=t_{i+1}-t_i\). From (4) their phases equal \(c+i\lambda+o(1)\) modulo one for a fixed \(c\) after choosing the odd index origin. Consequently their discrepancy tends to zero with the rotation bound (10) plus the initial discarded fraction and twice the largest remaining phase error. At **all** times the precise remaining criterion is different. Sum over times \(t_i+1,\ldots,t_{i+1}\), truncating the last block to the observation window. Write \(r_{i,N}\) for the retained lengths. For each \(m\ne0\) the observed coefficient differs by \(o(1)\) from
\[
 \frac{e(m(c+\lambda))}{N}\sum_i r_{i,N} e(mi\lambda). \tag{15}
\]
Indeed (4) has convergent total correction, so after omitting a fixed initial portion the phase error is uniformly small, even in a very long block. A nonzero limiting harmonic is equivalent along the cluster subsequence to a nonzero weighted limit. Ostrowski cancellation applies to the unit weights, but not automatically to (15). For example, summation by parts bounds the absolute sum by \(2(\max_i r_{i,N}+\sum_i|r_{i+1,N}-r_{i,N}|)/|1-e(m\lambda)|\). A sublinear numerator would suffice. No such estimate follows from (4).

[R] Dossier 9, [`research/theorems/divergent-orbit-atoms-complexity-hankel.md`](divergent-orbit-atoms-complexity-hankel.md), **Theorem 9.4**, states \(P_{\rm br}(L)/L\to\infty\) for escape with bounded odd offsets recorded in the word, and \(P(L)/L\to\infty\) for parity on finite Haar tables. Wave 108B, C99, **Theorem 99.4**, in [`research/autopsies/wave108b-c99-haar-drift-zsigmondy-and-c100-mult-primes.md`](../autopsies/wave108b-c99-haar-drift-zsigmondy-and-c100-mult-primes.md) §1.1 and its Wave 108B manuscript §99.4, gives the analogous **pair** complexity for \(2x_{j+1}=q_jx_j+r_j\) with a finite alphabet of positive odd \(q_j\), integer \(r_j\), and \(|x_j|\to\infty\). These statements were checked for scope, not re-proved here. The ordinary and quintuple fixed tables each have two distinct pairs determined by parity. Neither theorem counts only factors of positive limiting frequency.

[P] In particular an exactly Sturmian tail is excluded there. A zero-density set of defects can preserve all empirical block frequencies while changing complexity completely. For an explicit symbolic check, overwrite a critical mechanical word near positions \(2^{j^2}\), for large \(j\), with \(j^2\) ones followed by the \(j\)-th word in length-lexicographic enumeration of finite binary words. The resulting word contains every word and has the same limiting frequencies of each fixed block. Its excess \(\lambda K_N-N\) tends to infinity since each long run gains \((\lambda-1)j^2\), a replacement of \(O(\log j)\) bits costs \(O(\log j)\), and untouched mechanical intervals have bounded excess in absolute value. This example is symbolic only. In particular it need not satisfy shell bounds for an integer escape.

[P] A further restriction is available. If an empirical subsequence converges to the ergodic critical base, every fixed positive-fraction prefix of that subsequence converges to the same base: any two limiting pieces are invariant and their convex combination is the ergodic limit. Applying this on a fine mesh and using bounded increments in (4) yields \(\max_{j\le N}\log n_j=o(N)\) along the subsequence. Thus a logarithmic edit budget up to that maximum would allow only \(o(N)\) edited steps on a nonrepeating escape. This rules out a positive-density steering explanation for such a critical cluster, without ruling out the cluster.

[H] For an actual divergent \(3x+1\) orbit it remains open here whether the critical base or a non-Benford joint cluster can occur. The \(5x+1\) skew analogue uses \(\log_2 5\), and (5), (11)–(14) carry over with that change. The mere drift of Haar supplies no divergent integer example. Formula (15) for a quintuple escape needs the analogous summability or another control of accumulated errors. We make no assertion of it from the tripling proof.

#### 11.2 A logarithmically edited integer escape with nonuniform mantissas

[P] **Theorem 120.7.** Put \(\beta=2-\lambda\in(0,1/2)\), \(r_j=1+\lfloor(j+1)\beta\rfloor-\lfloor j\beta\rfloor\). Start at the odd \(x_0=10001\). At each \(x_j\) choose the smallest \(d_j\in\{1,7,\ldots,43\}\) for which \(3x_j+d_j\equiv2^{r_j}\pmod{2^{r_j+1}}\), and set \(x_{j+1}=(3x_j+d_j)/2^{r_j}\). Use \(d=1\) elsewhere, with ordinary even halvings. Such choices exist since \(r_j+1\le3\) and the eight offsets \(1+6k\), \(0\le k<8\), meet every odd class modulo 8 (Stage 2, M5).

[P] For any \(l\) consecutive odd steps the total gap is at most \(l(1+\beta)+1\). Therefore
\[
 x_{j+l}/x_j\ge 2^{l(2\lambda-3)-1}.
\]
For \(l\ge6\) this exceeds 1 (equivalently \(3^{12}>2^{19}\)). For \(l\le5\) equality of endpoints would require
\[
 |2^{\sum r}-3^l|x_j
 \le43\sum_{i=0}^{l-1}3^{l-1-i}2^{\sum_{u<i}r_{j+u}}.
\]
For \(l=1,2,3,4,5\) the maximal sums of gaps are \(2,3,5,6,8\) respectively. At \(l=2,4\) the multiplier is already \(>1\). At \(l=1,3,5\) a return requires the maximal sum, giving positive denominators \(1,5,13\). Bounds on the respective additive numerators are \(43,\ 43(9+12+8),\ 43(81+108+72+96+64)\), by the same prefix ceilings. Each quotient is below 2000, whereas every \(x_j\ge x_0/2\). Thus odd states never repeat. The prescription is a function, and exponential growth from the initial state gives \(O(\log X)\) edits up to \(X\).

[P] The accumulated log correction converges absolutely by the lower bound. Odd phases are \(c+j\lambda+o(1)\), hence uniform. The next \(r_j\) shortcut phases are \(c+(j+1)\lambda+o(1)\), with \(r_j=1+{\bf1}_{[1-\beta,1)}(\{j\beta\})\). Since \(\beta\equiv-\lambda\bmod1\), rotation averaging gives full-time density
\[
 \frac{1+{\bf1}_{[1-\beta,1)}(\{c+\lambda-u\})}{1+\beta}.
\]
Its interval discrepancy is \(\beta(1-\beta)/(1+\beta)>0\). The parity word has odd positions \(j+\lfloor j\beta\rfloor=\lfloor j(1+\beta)\rfloor\). It is a mechanical coding up to endpoint convention, with resonant slope \(\alpha=1/(3-\lambda)>\alpha_*\) satisfying (14). Indeed the count before integer \(n>0\) is \(\lceil n/(1+\beta)\rceil\).

[P] In parity-shift coordinates, recoding each future by the ordinary inverse parity isometry gives an \(S\)-invariant cluster by the vanishing local angle error. For the raw edited integer coordinate in \(\mathbb Z_2\), the first-coordinate update is edited on the orbit. Ordinary \(S\)-invariance of its raw cluster is **not** implied. The circle limit just proved is for the actual integer values in either description. Superlinear complexity of the full offset-pair word is compatible with its Sturmian parity projection.


#### 11.3 Exact numerical witnesses

[C] `checks.py` encloses \(\lambda\) between consecutive multiples of \(10^{-36}\), lower numerator \(1584962500721156181453738943947816508\). For \(\ln x\) it sums \(2\sum_{i<90}v^{2i+1}/(2i+1)\), \(v=(x-1)/(x+1)\), bounding the remainder by \(2v^{181}/(181(1-v^2))\). Both endpoints yield the printed convergents. For \(\pi\) it uses \(16\arctan(1/5)-4\arctan(1/239)\), obtained by tangent addition and the first-quadrant choice, with alternating rational bounds. Bounding the cosine on the reduced half-quadrant by degrees 22 and 24 gives these consecutive-integer enclosures.

| \(p_k/q_k\) | Lower numerator for \(10^{15}\lvert a_{q_k}\rvert\) | Upper |
|---|---:|---:|
| \(65/41\) | 998650694716245 | 998650694716246 |
| \(84/53\) | 999955215096843 | 999955215096844 |
| \(485/306\) | 999989266952417 | 999989266952418 |
| \(1054/665\) | 999999980426471 | 999999980426472 |

[C] Both rational endpoints give the same critical mechanical floors through 20000 steps, ending at 12618 ones. The script verifies the rotation remainder identity at both endpoints. For actual integers it normalizes each mantissa and obtains 32 binary log-fraction bits by repeated squaring with outward rounding at 144 bits, checking every decision. For sorted angles \(u_i,\ 0\le i<n\), the exact interval discrepancy is
\[
 \max_i((i+1)/n-u_i)+\max_i(u_i-i/n).
\]
[P] This is the range of the centered distribution function including one-sided limits. Replacing all \(u_i\) by their lower grid endpoints costs at most one grid spacing in that range, as the two errors have opposite signs.

[C] Each displayed integer \(v\) encloses \(10^6D\) in \([v,v+1]\). The first four rows use shortcut lengths in the header. Edited rows use that many complete odd gaps or odd visits respectively. The lengths are chosen from the tripling denominators for comparison, without assuming quintupling resonance at those same denominators.

| Map and start | 41 | 53 | 306 | 665 |
|---|---:|---:|---:|---:|
| \(3x+1,\ 27\) |126356|119444|782201|899248|
| \(3x-1,\ 17\) |339666|352552|363897|366001|
| \(3x+5,\ 187\) |163932|220734|228565|230948|
| \(5x+1,\ 7\) |236680|182799|77581|79741|
| Edited, all times |192528|188108|176050|174145|
| Edited, odd only |38206|24153|5408|3041|

[C] At 1330 odd gaps the control uses 830 nondefault offsets, covers 1881 shortcut times, and has discrepancy brackets \([173239,173240]\) and \([2226,2227]\) in the same units. These finite observations verify the two clocks and do not prove a limiting law for an unedited integer.

---

## Part III · Controls, elimination filter and replay

### 12. Gate 0 and Theorem M

[P,C] **Five controls.** The two candidate global implications are (A) noisy attraction or a selected equilibrium forces deterministic attraction, and (B) a high-density skew limit, its mixing theory or the complexity bound forbids a divergent integer. Each row identifies what can and cannot be carried over.

| Control | A · stochastic test | B · skew test and failure of inference |
|---|---|---|
| \(3x-1\) | Unique invariant limit at 1 for all tested mechanisms of §5, yet two other explicit cycles. Even the uniform block argument fails near zero by shadowing 1. | The \(2\)-adic sign conjugacy preserves parity, so the spectra and abstract resonances are unchanged. A finite deterministic cycle has persistent angle errors, hence it is not a divergent example of (5). |
| \(3x+5\) | Coexisting stable trace weights, with other cycles vanishing conditionally. The six-cycle clock discards the scalar (2). | Multiplication by 5 on \(\mathbb Z_2\) identifies the parity bases and preserves the skew increment. Positive real dilation preserves log phase up to rotation. This misses the extra integer cycles. |
| \(5x+1\) | The certified drift reverses on \([.17,.83]\), with the same missing-bit issue. No transfer from Haar to the unnoised start follows. | Replace \(\lambda\) by \(\log_2 5\). Fair density now exceeds the drift threshold. The subcritical shell argument breaks at \(c>1/2\), while rotation resonance survives. |
| Carry-free \(\mathbb F_2[t]\) | With multiplier \(1+t\) the degree ceiling survives addition of a constant bit. Degree is not the real log increment used in the Foster proof. | Low-bit inversion remains exact, but a real mantissa clock is absent. [C] XOR arithmetic gives periods \(3,4\) at 1 for offsets encoded by \(13,31\) and periods \(2,3,5\) at \(13,7,1\) for offset 35. |
| Logarithmic edits | Fair parity noise returns even on the escaping table of §11.2. Sparse spatial support allows infinitely many changed orbit decisions. The fat example of §4 even escapes with small parity noise. | The explicit edited escape realizes non-Benford full time and Benford odd time. Variable offsets break identification of raw low bits with the ordinary future itinerary. The projected real inference alone fails. |

[R] The carry-free comparison is checked against [`Collatz/Wave22/FunctionFieldCollatzAndCarryBarrier.lean`](../../Collatz/Wave22/FunctionFieldCollatzAndCarryBarrier.lean), `ffStepB_certified_nontrivial_cycles`. The nomenclature below follows Wave 60, [`research/autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, Tests 76 and 93 (Wave 82 Steering Lemma and Wave 99A Theorem IV), Dossier 12, Theorems 91.1 and 92.1–92.4 on records and local limits, and Tests 133 and 138 for the number-field extension. [P] Theorem M is the soundness principle that premises shared by a countermodel cannot alone yield the statement it falsifies. An inapplicable class is not counted as a new obstruction.

| Class | [P] Exact scope of the audit |
|---|---|
| F0 | A general piecewise-affine theorem has no sign or deterministic-orbit guarantee. The proof uses particular slopes and independent fresh draws. |
| F1 | Uniform cylinder propagation and the abstract skew classification pass to unit offsets. A residue lift can even reproduce negative integer behavior at arbitrary finite horizons. |
| F2 | A finite edit in §6.1 leaves a selected good equilibrium with another component. The sparse example preserves the fair-noise drift inequality. |
| F3 | The positive bounded alphabet supports both the prescribed growing ray and the fat noisy escape. Constant \(+1\) is used for the true parity conjugacy and shell count, neither of which forces an individual lift. |
| F4 | Equation (6) bounds typical finite orbit segments. A discrepancy statistic is not the density of the basin of 1. The density-to-attraction converse recorded in Test 93 cannot be invoked on it. |
| F5a | Each periodic parity word has a rational affine fixed point, by solving \((2^S-3^K)x=Q\). Rotation of the log fiber by \(K\lambda\) does not detect integrality of that point. |
| F5b | Fixed depths certify averaged inequalities by a worst-lift induction. No fixed number of circuits or fixed-rank family exhausts all deterministic paths. |
| F6 | Recasting tightness as (2) by itself proves no bound. The new information is the exact finite-cost law and the first unresolved excursion term. |
| F7 | Character calculations yield exact correlations and averages. Individual cancellation does not bound a single integrality class or rule out the resonant graphs. |
| F8 | Entropy is not a substitute for a coupling of integer orbits to iid signs. §10.1 and §11 give lifts with hidden factors, and quintupling reverses Haar drift. |
| F9 | The drift code maximizes over missing bits. Knowing just the low offset residue cannot recover the integer output. For instance \(d(5)=65\equiv1\bmod64\) gives \(5\to40\to20\to10\to5\). |
| F10 | Direct trace costs retain actual paths and attachments between named roots. Their normalization loses incoming residence outside \(A\). A cycle histogram cannot replace that missing information. |
| F-REC | Phase, odd count and return lengths are from a single trajectory. Formula (15) keeps the dependence. The independent geometric variables in (6) are used only under the complete-block sampling hypothesis. |
| F-LOC | Every finite residue matrix resampling high bits mixes in bounded time. Its inverse-limit inference fails by Proposition 119.2. Short experiments cannot control the exceptional excursions of (3). |
| F11-NF | Local norms \(2,3\) in a number field do not give a single positive ordered height with bounded real intercept and the dyadic integer shell bound. No extension to such fields or exclusion from their local data is claimed. |

#### 12.1 Elimination filter and ranked gaps

| Status | Route | Disposition |
|---|---|---|
| [P] Killed | Finite-residue Haar mixing proves uniform noisy forgetting | The missing input bit and an integer stationary law contradict it. |
| [P,C] Killed | Parity flipping alone determines the phase | Two offsets recur on an interval. A positive fat edit escapes with flipping. |
| [P] Killed | Haar multiplier threshold transfers directly without parity noise | A common two-state negative shadow has strictly positive drift for every \(q\). |
| [P,C] Killed | A selected winner excludes deterministic alternatives | The minus control and the finite signed edit directly contradict the inference. |
| [P] Killed | Every measurable resonance forces a nonuniform projection | Constant conditional mean roof in §10.1. |
| [P] Killed | Positive entropy or superlinear complexity excludes Sturmian weak limits | Random swaps preserve the factor. Zero-density insertions preserve frequencies. |
| [P,C] Retained | Worst-lift drift, trace asymptotics and occupation windows | Uniform interval certificates and genuine finite-cost expansions, with their quantifiers intact. |
| [P,R] Retained | Spectral and discrepancy laws, graph classification and sparse escape | Exact statements in sections 8–11. No proof of deterministic attraction. |

1. [H] **Small noise.** Find a recurrence or transience argument for the remaining parameters on the fixed integer maps. A block length independent of \(\epsilon\) fails at zero. The biased tail index and the unrandomized-parity multiplier phase diagram are unresolved here.
2. [H] **Selection.** Prove existence down to zero and a bound on the expected occupation following a second hit on plus five or an eighth hit on plus one. One cannot infer either estimate from a minimum tree, a finite redirection or a small exit probability.
3. [H] **Integer realization.** Control the weighted sums (15), or the actual return-time factors of a single hypothetical escape, by information using integer carries and the global fixed offset together. Neither a Sturmian cluster nor its exclusion has been established on the ordinary divergent orbit.

[P] These are gaps in the present arguments. The results are independent stochastic and dynamical theorems with explicit limits on their application. None closes the frozen conjecture or either global half.

### 13. Bounded replay

[C] The Stage-1 bundle consists of one C program (`drift.c`), four Python generators (`access.py`, `graph.py`, `checks.py`, `finite.py`), their five expected outputs with SHA-256 digests, a table-against-text checker (`audit.py`) and a POSIX replay driver (Stage 2, E1). The driver checks the manifest and the frozen statement digest, compiles with `gcc -std=c11 -Wall -Wextra -Werror -O3`, regenerates every output in an isolated temporary subdirectory, compares each byte for byte and by digest, and checks the manuscript tables. Every child runs under `ulimit -v 240000` and `timeout 12s`; the full replay takes about 8 s. The manifest addresses the manuscript in the parent directory of the bundle and the frozen statement inside the checkout, so a copied bundle must keep that layout. The computations need only a C11 compiler, the Python 3 standard library and ordinary shell utilities. No random sampling, download, Lean invocation or checkout write is used.

| [C] Evidence | Scope |
|---|---|
| `drift.c` → `drift.txt` | 355 complete parameter cells, integer drift margins |
| `graph.py` → `graph.txt` | all direct cost/count matrices, free costs, minimizing trees |
| `access.py` → `access.txt` | seven-hit deterministic closures with cycle detection |
| `finite.py` → `finite.txt` | exact finite redirected probabilities and full balance checks |
| `checks.py` → `checks.txt` | lift tests, cycle and control checks, minus equilibria, rational log and cosine enclosures, exact prefix discrepancy brackets |
| `audit.py` | verifies manuscript tables against regenerated outputs and checks complete probability-cell coverage |

[P] The digest protects the specific artifacts, not the truth of an extrapolation. All numerical bounds cited here use integers or rationals. Costs and weights concern the named sets as defined, without a global assumption about unseen cycles.

## Part IV · Stage-2 referee record

### IV.1. Errata absorbed

| ID | Class | Location | Correction |
|---|---|---|---|
| E1 | Repairable | §13, replay manifest | The Stage-1 manifest addresses the manuscript in the parent directory of the bundle and the frozen statement by a machine path. A copied bundle therefore failed its first digest check until the manuscript was placed beside it. §13 now states the required layout and describes the replay generically. No output or table changed. |
| E2 | Repairable | §0.1 baseline | "`docs/STATUS.md` … through Test 143" predated Dossier #25 (Tests 144–145). The baseline now runs through Test 145, and this dossier is registered as Tests 146 and 147. |
| E3 | Repairable | §3, Theorem 119.4 | The renewal step was motivated as avoiding "an independence assumption on $B$", implying the published theorem did not apply. Goldie's implicit renewal theorem (Theorem 2.3) needs only $A\perp X$, which holds here, and its constant is exactly (1). Kesten and Goldie are now cited as (KG). The theorem is tagged [P][R], and the self-contained derivation is retained. |
| E4 | Repairable | §9, Step 4 | The exponent 7.616 entered only through (LS) (5.11). Its primary source, Rhin's inequality (8), is now named. The derivation $|q\lambda-p|\gg q^{-7.616}\Rightarrow\mu_0\le8.616$, $\tau\le7.616$, $q_{i+1}\ll q_i^{7.616}$ is written out. |
| M1 | Minor | §2 | The largest block 85 for $3x+1$ reflects the integer comparator $1585/1000$. An exact-$\lambda$ comparator needs at most 84. |
| M2 | Minor | Theorem 119.3 | The intervals are sufficient, not sharp. The adjacent cells fail for the pre-noise $3x\pm1$ and $3x+5$ rows (below .37 for $3x-1$, for the proven reason in the boundary check). The offset and quintupling rows also certify $[.14,.15]$, $[.83,.84]$ and $[.16,.17]$, $[.83,.84]$. |
| M3 | Minor | §3, null case | The exit bound $O(1/\ln(1+H))$ refers to the level $y=H$ of $y=\ln x$; this is now stated. |
| M4 | Minor | (8), §8 | $a=(1+z)/2$ in (8) is the conjugate of $a_m=(1+\bar z)/2$; same modulus. |
| M5 | Minor | Theorem 120.7 | Existence of the offsets is now justified directly: $r_j+1\le3$ and $\{1+6k\}_{k<8}$ meets every odd class modulo 8. |
| M6 | Minor | §11 | The perturbation bound $2\eta$ is sharpened to $\eta$. |
| M7 | Minor | §3 | The parenthetical probability-zero argument for a fixed itinerary is marked as a sketch. |
| M8 | Minor | (9) | The factor $6\pi m/m$ is written $6\pi$. |
| M9 | Minor | Title, §13 | Machine-specific paths and internal labels are replaced by dossier, autopsy and repository references. |

[P] (Stage 2) Items checked with no change needed: the pre/post bijection and the TV bound $\epsilon$; the access-lemma constants; the non-factor argument at $L\ge2$; Proposition 119.2; every Foster constant ($R$, $|\log_2(1+y)|\le4|y|$, $s=\min(1/H,\delta/8H^2)$, $e^z\le1+z+2z^2$); the integer gap constants $3^{1000}<2^{1585}$, $5^{1000}>2^{2321}$; the minus-one shadowing threshold $1-\alpha_*$; $q_c$, $\kappa\in(0,1]$, $\mathbb EB=(1+\Pr(\text{even}))/2$ and the constant $C$; the null-recurrence contradiction; the masses-versus-tails classes; the $\{-1,-2\}$ drift; the fat escape bound $2\epsilon$ and the threshold $(\lambda-1)/2$; Proposition 119.5; the return-kernel and phase-uniformity proof of Theorem 119.7; the window argument; (2), (3) and the $\{1,2\}$ countermodel; the shell summability count; both spectral inclusions on $C^\gamma$; the cylinder rate and the convergent bounds; Steps 1–4 of Theorem 120.3 and both exponents in (7); Theorems 120.4–120.6; §10.1; the critical density; the swap cocycle; the summation-by-parts bound; and all of Theorem 120.7.

### IV.2. Stage-2 verification record

[C] The referee code was written from the definitions in this text, without reusing Stage-1 programs. Each job ran under `ulimit -v 240000` and `timeout 12s`.

| Block | Independent recomputation | Checks |
|---|---|---|
| Theorem 119.3 | Own C recursion on depth-15 states with a maximum over the missing bit, IEEE upward rounding, exact-$\lambda$ comparator; plus the ten adjacent cells. | 355/355 cells; 10 boundary probes |
| Proposition 119.1 | Exact rational $P_L$ for $(3,1),(3,-1),(3,5),(5,1)$, pre and post, $L\le5$: stochastic, doubly stochastic, $P_L^L\equiv1/M$, $P_L^{L-1}$ not uniform; the $L=2$ atom table; non-factor rows. | 40 + 16 + 6 |
| Lemma 119.6 | Own level-by-level minimum-hit path counting with discard of lower-cost revisits, exhausted-frontier impossibility and arm termination, for both placements and both noise laws. | 144/144 entries; pre = post in 4/4 tables |
| Free costs, Theorem 119.7 | Floyd–Warshall; brute-force enumeration of all arborescences in exact rationals; stationary vector of the cost-1 generator. | 72 + 36 + 2 |
| §6 comparison | Hull rebuilt from its definition (910 states, maximum 32800); stationary laws by the subtraction-free GTH algorithm. | 70/70 floors |
| §6.1 | Frontier closure with deterministic verification of every new state. | 28/28 size and maximum rows |
| Controls | Edited loop and $\{1,2\}$ rows; F9 loop; carry-free periods. | 8 |
| Constants | $q_c$, $\kappa$, $\{-1,-2\}$ drift, fat-table residues; Monte Carlo sanity check of $C$ in (1) (5.661 predicted, 5.669 observed at $u=10^3$; not a proof). | 8 |
| §8 | Explicit matrices of $L_m$ on $V_r$, $m=1,2,5$, $r\le5$: trace $a_m$, $L_m^r$ rank one onto constants, cylinder-rate formula. | 15 |
| §§8–9, 11.3 | 70-digit enclosures: $\lfloor10^{36}\lambda\rfloor$; continued fraction and convergents; $10^{15}|a_q|$ floors; convergent inequalities; (8) against direct sums. | 1 + 4 + 4 + 12 + 3 |
| Discrepancy and Theorem 120.7 | Exact sorted-angle discrepancy; edited orbit from 10001 through 1330 odd visits (no repetition, 830 nondefault offsets, 1881 shortcut times); the $l\le5$ constants. | 24 + 2 + 2 + 3 |

[C] Total: 845 checks, 0 mismatches. The Stage-1 replay separately reproduced all five outputs and the table check. External inputs: (DP) §2, (2.1), (2.5) and (LS) Proposition 3.2 (3.5), Lemma 5.3 (5.11) were checked in their primary texts. (Rh) was checked as quoted by (LS). (KG) Theorem 2.3 was checked through published restatements.

**[H] `Collatz.Conjecture` remains OPEN.** Nothing in this dossier excludes a divergent orbit or a nontrivial cycle.
