# Stage-2 Certified Dossier #56 — Quantum Information and Optimal Transport for the Parity Permutation: Operator Entanglement, Simultaneous MPO Thresholds, Linear Choi Magic and Modular Channels; Exact Ollivier–Ricci Curvature, Fixed-Code Displacement and Affine Transport Thresholds (Continents 179–180)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 128A; cross-model hostile referee certification Wave 152; `0` fatal errors, errata `E1–E5` and minor notes `M1–M12` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work (0 lines). `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **open**. Nothing here proves or disproves it, and no numerical floor (including $2^{71}$) improves. Both proposed global contradiction engines are **eliminated at Gate 0** (**Tests 206 and 207**). Stage-1 autopsy: [`../autopsies/wave128a-c179-quantum-info-and-c180-optimal-transport.md`](../autopsies/wave128a-c179-quantum-info-and-c180-optimal-transport.md).
>
> **Prior-art crosswalk (`E2`). Read this before citing any item below as new.**
> - **Cayley girths 10 and 12** (§180.1) are already certified in [Dossier #48](./diophantine-geometry-and-affine-group.md) §164.3 (shortest relator `AAbaBABaab` at \(q=3\); girth 12 for every odd \(q\ge5\); Test 191), in [Dossier #49](./permuton-braids-and-free-prob-connes.md) Theorem 168.3, and are reused in [Dossier #55](./unramified-padic-and-percolation-bootstrap.md) §178.2. The word counts 20 and 48 below are consistent with that relator list (one class of 20 at \(q=3\), two classes of 24 at \(q=5\)). What is new here is the curvature consequence \(K=(-1,-1/2,-1)\).
> - **The fixed-code tree of \(\Phi\)** (§180.2) re-proves material of [Dossier #28](./conway-frontier-and-tree-automorphism.md) §122.3: the fixed-count table (identical through \(n=20\)), **Theorem K** (fixed integers exactly \(0,-2^j\); additional fixed rationals with 3-power denominators exactly \(2^j/3\)) and **Theorem N** (\(\log_2F_n=o(n)\), so the fixed set of every integer law has upper box and Hausdorff dimension **zero**). The bound \(\dim\le\log_2(6)/3\) proved below is therefore **strictly weaker** than the certified value and is kept only as a self-contained three-step argument. [Dossier #34](./peak-extremes-and-parity-dynamics.md) §6 already gives the triangular isometry \(\Phi\) and the fixed-count recursion. New here: the corrected displacement coefficient \(2^p-1\), the exact values and enclosures of \(D_p^{(2)}\), the 64-level counts and the baselines.
> - **The non-Clifford widths 3, 4, 3, 3, 3** (§179.3) follow from the algebraic-normal-form degrees of [Dossier #34](./peak-extremes-and-parity-dynamics.md) Theorem 134.5 (a permutation is affine iff every coordinate has degree at most one; the first width with degree \(\ge2\) is 3, 4, 3, 3, 3 in map order). The referee checked that the two derivations agree.
> - **Affine transport** (§180.2): convergence iff \(b<\log_q2\), uniqueness, \(m(s)=(1-b+bq^s)2^{-s}\), its unique positive root, the moment range below \(\kappa\), \(\kappa=1\) for fair tripling, and the \(\mathbb Q_3\) and \(\mathbb Z_5\) comparisons are in [Dossier #54](./furstenberg-chaos-and-rcwa-groupoids.md) §175.1 (with [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) Theorem 7.1). The exact snowflake coefficient \(\rho(\alpha)^t\) for \(0<\alpha\le1\) is [Dossier #36](./optimal-transport-and-continued-fractions.md) §139. New here: the sharp coefficient for \(r>1\), strict failure exactly at \(r=\kappa\) without a tail theorem, and a single initial law attaining the exponential rate.
> - **Modular channels** (§179.4): the one-step singular values \(|\cos(\pi j/n)|\), the gap \(1-\cos(\pi/n)\) and the vanishing of the full absolute gap for period \(>1\) appear in [Dossier #47](./info-geometry-and-tree-groups.md) §162.2 for the classical adjoint; the "\(AB\) and \(BA\) differ by a translation" argument is used there and in Dossier #36. New here: the complete Hilbert–Schmidt block decomposition of the quantum channel, \(\dim\operatorname{Fix}=1+\tau\), the peripheral census and the certified gap table.
> - **Modular graphs** (§180.1): fixed points, shared edges and triangles of \(S_p\) as explicit rational residues are in [Dossier #51](./holomorphic-dynamics-and-boolean-coding.md) §170.6, the six defects in Dossier #54 §175.5. [Dossier #36](./optimal-transport-and-continued-fractions.md) Theorem 139.3 computes Ollivier curvature of the **directed modular kernel** (\(-1\) for \(m\ge13\), \(-1/2\) for \(5,7,11\)); that kernel differs from the simple-graph measures used here.
> - **Empirical transport** (§180.2): [Dossier #49](./permuton-braids-and-free-prob-connes.md) Theorem 167.1 already gives \(D_t\ll(1+\log t)t^{-1/4}\) for the four integer permutons, from which \(C_1\to1/3\) and \(C_2\to1/\sqrt6\) follow at the same rate. The direct covariance proof below is self-contained and also covers CF1.
> - **Volume-law exponents** (§179.2): the exact width \(\beta/(1+\beta)\) is the carry capacity of [Dossier #11](./haar-carry-memory-and-multiplicative-fields.md) (header Theorem 11.2 = body Theorems 85.1–85.2, \(\beta_*=H_2(p_*)=\lambda p_*\)) and the read-once branching-program exponent of [Dossier #25](./thin-sequences-and-parity-coding-complexity.md) (C118, §118.4). The pressure inputs are [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md) Theorem 15.6 and [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md) §4.
> - **New relative to the repository:** C179: the congruence Gram formula for all operator Schmidt coefficients, the operator Rényi rates, the simultaneous approximate MPO threshold \(\lambda/(2+\lambda)\) and its exponential-accuracy interpolation, the linear Choi stabilizer-Rényi lower bounds (\(>3/4\) integers, \(>13/12\) CF1) with the \(T\)-count consequence and sparse-edit stability, the channel block decomposition, the peripheral census and the 87-row gap certificate, and the ramified Kraus lift. C180: the exact local dual and degree-four matching formulas, the tree and smoothed inverse-tree means, the raw-sphere equivalence, the all-prime \(S_p\) classification, the exact fusion limits, the CF1 oscillation, the corrected displacement and the sharp affine \(W_r\) threshold.
>
> **External dependency map (`[R]`, `E3`).**
> - **Load-bearing, imported through the repository:** the inverse-tree means of §180.1 use [Dossier #12](./multiplicative-threshold-and-local-limits.md) Theorem 92.4 and its corollary. These inherit **(Merge)** — Dossier #10 Theorem 10.2a, i.e. Petojević–Tamura, arXiv:2611.39424, Cor. 13.41, as recorded in Dossier #12 — and the basin-positivity input [Dossier #8](./weighted-protected-inverse-tree.md) Theorem 1. The growth \(Z_j=(4/3)^{j+o(j)}\) is [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md) Theorem 19.A (stated there as \(|T^{-k}(1)|^{1/k}\to4/3\); its \(W_n\) unit-vertex path counts are the "unit cone" below). Every other statement is independent of these inputs.
> - **Standard tools, re-derived or used in textbook form:** Leone–Oliviero–Hamma stabilizer Rényi entropy, *Phys. Rev. Lett.* 128, 050402 (2022) (the convention \(M_2\) below and its additivity); operator Schmidt rank equals the minimal exact MPO bond (Zanardi-type operator entanglement); the Gowers–Cauchy–Schwarz inequality for the \(U^3\) box form (proved inline); Fannes–Audenaert continuity (proved inline); Y. Ollivier, *J. Funct. Anal.* 256 (2009) 810–864; Y. Lin, L. Lu, S.-T. Yau, *Tohoku Math. J.* 63 (2011) 605–627; D. P. Bourne, D. Cushing, S. Liu, F. Münch, N. Peyerimhoff, *SIAM J. Discrete Math.* 32 (2018) 1408–1424 (the idleness function is linear on \([1/(\max(d_u,d_v)+1),1]\); hence \(\kappa_{\rm LLY}=2\kappa_{1/2}\) on every edge of the degree-\(\le5\) graphs here, which every table satisfies); Kantorovich–Rubinstein duality and successive-shortest-path min-cost flow; Newton identities and the Schur–Cohn/Jury reduction (proved inline as "two disk tests"); Machin's formula; Fekete's lemma; GKSL/Kraus form; Kesten (1973), Goldie (1991) and Vervaat (1979) for perpetuities (comparison only; no tail theorem is used).
>
> **Corrected numerical summary (`E5`).** Where these differ from summaries elsewhere in the repository, they take precedence.
> - The **primal min-cost-flow** cross-check of Stage 1 covers **42 clippings and 9 modular graphs**. The 12,288-row clipping table is produced by the local dual formula. The Stage-2 referee independently recomputed the histograms by an exact primal solver (see the Referee Certification Record).
> - The **raw inverse-tree sphere and ball means** converge **if and only if** \(Z_{j+1}/Z_j\to4/3\). Convergence of that ratio is **not** proved (`[H]`).
> - Only \(3+\) has infinitely many \(\mathbb Z_2\)-fixed points among the five laws; the families \(0,-2^j,2^j/3\) are exhibited, but their **exhaustiveness is not claimed** (`[H]`). Rational fixed points are classified in Dossier #28 Theorem K; the fixed set has dimension zero (Dossier #28 Theorem N).
> - The \(T\)-count bound applies to **exact** unitary Clifford+\(T\) circuits with clean returned stabilizer ancillas, without measurement or postselection, and is not claimed sharp (`M4`).
> - "\(3+,3-,3d5\) all equal" refers to the three **limiting mean** triples, not to the graphs or the finite-\(N\) histograms.


**Continents 179 and 180 · Two Gate 0 eliminations (Tests 206 and 207)**

**Research verdict [P].** Neither proposed engine excludes an exceptional positive orbit. The frozen conjecture remains open. All proofs here are paper arguments. [C] denotes finite exact computation, [R: source] an input or convention imported from named work, and [H] an unresolved step or a conjecture. [P][C] means the proof uses a specified finite check. No kernel verification is claimed.

## Gate 0 · proposed implications and falsification

**[P] Target and normalization.** The frozen target ([`Collatz/Statement.lean`](../../Collatz/Statement.lean)) asks whether every positive integer reaches 1 under halving on evens and \(3x+1\) on odds. Write \(T=T_{q,d}\) for the shortcut with odd branch \((qx+d)/2\). For \(3+\) this only deletes the forced even step, which cannot skip a first hit of 1. An avoiding orbit either repeats, giving an extra cycle, or eventually leaves every finite interval. The integer rules in order are \((3,1),(3,-1),(3,5),(5,1)\). For CF1 replace 2 by \(z\), 3 by \(1+z\), and addition by XOR in \(\mathbb F_2[z]\), with the constant coefficient as parity. Binary displays have the constant or earliest digit at the low end. A cycle of the map, a cycle of an undirected graph, a fixed parity code and a stationary state are four different conditions.

### Q · a low-complexity coherent return

**[H] Proposed encoder.** A periodic counterexample gives a repeating branch word and a computational-basis return under its modular product at every admissible prime. An escaping start gives compatible basis trajectories at all depths. Try to promote the return or the persistence of these trajectories to a pure coherence outside the noiseless algebra, or to a restriction forcing sublinear cut entropy or magic of the full parity unitary.

**[H] Required margin and gaps.** (1) For periodic returns of length \(n\) repeated \(j\) times one would need a component of size \(\gg(jn)^{-C}\) surviving the averaged evolution, against \(O((jn)^{p^2}\rho^{jn})\) on the decaying space at fixed \(p\), \(\rho<1\) (or any slightly larger rate below 1). Escape needs such persistence along unbounded depths. (2) Alternatively derive \(o(t)\) full cut entropy against a positive linear lower bound, or an analogous sublinear bound on magic against the linear lower bound of §179.3. (3) Show why the promotion requires integral carries *and* the precise global \(+1\) lift.

**[P] Rejection at gap 1 and gap 2.** The specified path has weight \(2^{-jn}\), and a computational projector even stays in the diagonal sector. Its centered expectation can decay by cancellation. Every input column of every permutation here is a product stabilizer output, irrespective of the operator entanglement or the Pauli fourth moment. A fixed word defines just one residue among \(2^t\). Even an entire period gives at most its period many length-\(t\) columns. Thus the suggested promotions do not follow. For \(q\) fixed the modular channels for all unit offsets are exactly conjugate by scaling. The primitive-channel premise fails even on the target.

### W · a strictly decreasing potential

**[H] Proposed encoder.** A cycle supplies a unit conserved flow on the shortcut edges. An escaping orbit supplies arbitrarily long unit paths starting at one vertex. Seek a nonnegative Kantorovich potential \(f\) with \(f(x)-f(Tx)\ge\epsilon>0\) outside the target, from curvature or transport contraction. The winning margin would be \(n\epsilon\) against zero on a cycle or against \(f(x_0)\) on an escaping path.

**[P] Gap ledger and rejection.** (1) Local edge-optimal dual potentials are separately optimized and have no built-in common orientation. The tree and Cayley computations below even give nonpositive generic curvature. (2) Random-branch contraction gives no prescribed-branch drift. The odd branch alone expands real distances by \(q/2\), while the even branch preserves 3-adic distances. (3) A global strict descent function would already imply hitting by telescoping. Conversely finite first-hit time itself has unit drift wherever positive. No construction of a common bounded-below potential follows from the marginal costs. The ordinary Wasserstein distance between a uniform distribution and its permutation is zero. A positive displacement of a particular coupling has a different meaning.

### Executable controls for both engines

**[P][C]** The first certificate checks the words, ray and lift witnesses for the following obstructions. None has a positive separation margin at the proposed floor.

| Control | Q | W |
|---|---|---|
| \(3-\), cycles through 5 and 17 | conjugate modular averages and the same rank exponent as \(3+\) | reflection on the real line preserves transport rates, extra cycles forbid strict descent |
| \(3d5\), cycle through 187 | same modular channel up to scale at common primes, same leading tripling entropy rates in the orders proved below | positive dilation preserves rates, even the limiting fused means coincide |
| \(5+\), cycles through 13 and 17 | same basis-column obstruction, phase structure given by the same group formula | fair log drift changes sign, so the fair stationary argument does fail here. At bias \(1/(q+1)\) even first moments contract and these cycles persist |
| CF1 | triangular bijection and nonlinear magic survive without integer carries | fixed codes and local transport exist without real ordered drift. CF1 itself has the loop at 1. With polynomial offsets 13, 31, 35, cycles through 1 of periods 3, 4, 5 survive bijectivity |
| two edited odd slots | invisible to any prescribed bounded start/depth test by moving the slots far enough | changes only boundedly many local curvature entries, yet adds a high cycle |
| sparse escaping ray | same finite-test obstruction and Haar-a.e. code, despite escape | changes \(O(\log X)\) edges in a box, with vanishing change of mean curvature |

**[P] Exact witnesses.** For \(r\equiv1\bmod3\) put \(h=(4^r-1)/3,\ b=(4h-1)/3\). Then \(h\equiv1\bmod3\), both slots are odd, and swapping their images gives \(h\to2h\to h\). Use \(r=82\) for \(h>2^{71}\). This is a slot permutation, without a bounded-offset assertion. For an odd starting point \(x_0=h\), independently set \(d_i=1\) on \(x_i\equiv3\bmod4\) and 7 otherwise, \(x_{i+1}=(3x_i+d_i)/2\). Every successor is odd and larger than \(3x_i/2\). Use the ordinary rule off the ray. This control has bounded offsets and at most \(1+\log_{3/2}(X/x_0)\) selected sites for \(X\ge x_0\). The additional bounded control \(d(5)=d(11)=7\) gives \(5\to11\to20\to10\to5\). Each changed edge affects only boundedly many radius-two probes because the modified graphs still have bounded degrees. In the adic extension, countably many sites and all their finite preimages are null. Edited rules need not induce a congruence permutation or even a well-defined modular branch. No spectral equality of such nonexistent channels is used.

**[P] Stronger simultaneous check.** Let \(M\) be a product of admissible odd primes, \(D=1+2^L M\) with \(L\) arbitrarily large. Then \(D,2D\) form a positive shortcut cycle for \(3x+D\). The modular matrices at those primes agree entry by entry with \(3+\). All parity permutations to depth \(L\) agree since at most one bit of congruence is lost per step. The finite unitaries, their full Pauli data and all associated coupling costs therefore agree exactly. The graph means for fixed tripling offsets need not be inferred from this check. [R: Test 97 (slot swap), Test 28b (sparse bounded-offset ray; compare [Dossier #36](./optimal-transport-and-continued-fractions.md) §15) and the simultaneous-lift control of [Dossier #47](./info-geometry-and-tree-groups.md), F9 row (Tests 188–189), in the project filter for the control families (`E4`).] The printed lift witness is \(D=1+2^{80}\cdot5005\), \(5005=5\cdot7\cdot11\cdot13\) (`M10`). The argument makes no impossibility claim against a new method using the unbounded joint arithmetic data.

### Permanent results and limits of the arguments

| Section | Result |
|---|---|
| 179.1–2 [P] | A congruence Gram matrix gives every Schmidt coefficient. For tripling and CF1 the exact bond exponent is \(\beta/(1+\beta)\) versus \(\lambda/(2+\lambda)\) at any fixed nonzero overlap below one. Here \(\lambda=\log_2 3,1\) respectively and \(\beta\) is the entropy crossing. An explicit curve interpolates between the two accuracies. |
| 179.2 [P][H] | For \(5+\) the register projection has linear entropy in every proportional cut. The proof gives exact saturation ranges and bounds elsewhere. It leaves some leading constants unresolved. |
| 179.3 [P][C] | The first non-Clifford widths are \(3,4,3,3,3\). Choi magic grows at least linearly. Sparse controls still pass the linear magic, Shannon and purity tests, even under arbitrary permutation completion. |
| 179.4–5 [P][C] | The fixed dimension is \(1+\tau\). No prime channel is primitive. Of 87 admissible pairs, 37 have phases other than 1 and 25 have phase \(-1\). The table separates decay after removing the peripheral space from continuous-time decay. |
| 180.1 [P][C][R: D12, D19 for tree sampling] | In order \(0,1/2,\mathrm{LLY}\), the Cayley triple is \((-1,-1/2,-1)\). Non-lazy mean curvature is \(-1/3\) on the bare clippings, \(-2381/3960\) for every tripling offset and \(-634/1275\) for quintupling. CF1 has a continuous nonconstant profile. |
| 180.2 [P][C] | Empirical costs approach \(1/3,1/\sqrt6\). The corrected fixed-count coefficient is \(2^p-1\). Only \(3+\) has infinitely many adic fixed points among these maps. The real stationary transport threshold is strict, with a sharp exponential rate and infinite distance at criticality from finite-moment starts. |

The final appendix gives the exact data, including all 450 cuts through 12 qubits. The graph companion table covers every clipping through 2048.

## 179 · The parity permutation as an operator

### 179.1 · Exact finite spectrum [P]

Work in the residue ring modulo \(\pi^j\) where \(\pi=2\) or \(z\), and write \(Q=q\) or \(1+z\). Let \(F_j\) be the low-first parity code and \(K_j\) its number of ones. The code is triangular with unit diagonal. Indeed changing an input by \(\pi^i\) times a unit leaves its first \(i\) letters alone and changes the parity at step \(i\), since the unit has been multiplied by a product of units. This also proves bijectivity, Haar preservation and isometry on the inverse limit. The notation \(\Phi\) below denotes this forward code. Its inverse has the same displacement and finite fixed counts by change of variables.

Write \(t=s+r,\ A=2^s,\ B=2^r,\ N=AB\). For \(x=a+\pi^s b\) with low representative \(a\), induction gives
\[
 T^s x=T^s a+Q^{K_s(a)}b,\qquad
 F_t(x)=F_s(a)+\pi^s F_r(c_a+u_a b)
\]
where \((c_a,u_a)=(T^s a,Q^{K_s(a)})\bmod\pi^r\). Index the distinct pairs by \(i\), with fibers \(I_i\), sizes \(m_i\). Define Hilbert–Schmidt unit vectors
\[
 L_i=m_i^{-1/2}\sum_{a\in I_i}|F_s(a)\rangle\langle a|,\qquad
 V_i=B^{-1/2}\sum_b |F_r(c_i+u_i b)\rangle\langle b|.
\]
The \(L_i\) are orthonormal. Distinct \(V_i\) need not be orthogonal or independent. Evaluation at 0 and 1 distinguishes their labels when \(r>0\). Put \(v_{ij}=\min(r,\operatorname{ord}_\pi(u_i-u_j))\), including infinite valuation at zero. Then
\[
 Z_{ij}=2^{v_{ij}}\,{\bf1}_{\pi^{v_{ij}}\mid c_i-c_j},\quad
 G_{ij}=\frac{\sqrt{m_i m_j}}{N} Z_{ij}.
\]
Indeed the inner product of the right vectors is \(Z_{ij}/B\), from solving a single linear congruence. \(G\) is the trace-one reduced Gram matrix. This covers \(s=0\) and \(r=0\) as well.

**Closed spectral formula.** Take the distinct positive roots \(\lambda\) of \(\det(XI-G)\), with multiplicities. For each root use any orthonormal basis \(w\) of the image of \(\prod_{\mu\ne\lambda}(G-\mu I)/(\lambda-\mu)\), where \(\mu\) ranges over the other distinct roots including zero when present. All entries can be taken real. Then
\[
 \frac{U_t}{\sqrt N}=\sum_{\lambda,w}\sqrt\lambda
 \left(\sum_i w_i L_i\right)\otimes
 \left(\lambda^{-1/2}\sum_i w_i\sqrt{m_i/A}\,V_i\right).
\]
Multiplication by the Gram matrix proves orthonormality on the right and annihilates the zero space. This is an algebraic formula including degeneracies, with no diagonalization of a \(4^t\)-entry operator needed. In particular
\[
 R=\operatorname{rank}Z=\deg_X\det(I+XZ),\quad
 \mathcal P=\frac{\sum_{ij}m_i m_j Z_{ij}^2}{N^2},\quad
 S_0=\log_2 R,\quad S_2=-\log_2\mathcal P,\quad
 S_1=-\sum_\lambda\lambda\log_2\lambda .
\]
Here and below eigenvalue sums repeat multiplicities. Linear entropy is \(1-\mathcal P\). The minimal exact open-boundary MPO bond at this cut is \(R\). Contracting a bond gives at most its dimension many simple tensors and successive reshaping and rank factorization, retaining the full column space at each step, attains all cut ranks simultaneously.

**[C]** Already at \(3+,t=6,s=4\), six transitions give rank five and purity \(9/32\). The table uses exact fraction-free symmetric elimination on \(Z\). At each nonzero pivot the next entries are the pivot times the trailing entries minus the outer product, divided by the previous pivot (initially one), with divisibility checked. This is a positive multiple of a Schur complement. A zero diagonal forces a zero residual row by positivity. The program separately verifies every high permutation fiber, and through seven bits counts every overlap directly.

### 179.2 · Volume laws and the cost of forgetting the slope

**[P] Notation and results.** In this section all logarithms are binary. Write
\(r=t-s,\ s=\lfloor\theta t\rfloor,\ u=r/s\), with \(0<\theta<1\). Rates below multiply \(s\), so to get the requested rate per qubit multiply by \(\theta\) and use \(u=(1-\theta)/\theta\). Put \((b,\pi,Q)=(2,q,q)\) for integers and \((z,1+z,2)\) for CF1. Set \(\lambda=\log Q\), let \(h\) be binary Shannon entropy, and put
\[
 f(p)=\min(h(p),\lambda p),\qquad
 A_a(Q)=\frac{a}{a-1}\big[1-\log(1+Q^{-(a-1)/a})\big]\quad(a>1).
\]
For each tripling offset and CF1 one has \(S_a^{\rm op}=sL_a(u)+o(t)\), where
\[
\begin{aligned}
 L_0&=\min(u,\beta),\quad \beta=\max_p f(p),\\
 L_a&=\max_{0\le p\le1}\left[\min(u,f(p))-\frac{a}{1-a}(1-h(p))\right] &&(0<a<1),\\
 L_1&=\min(u,\lambda/2),\\
 L_2&=\begin{cases}\min(u,A_2(3))&\text{tripling},\\
                    \min(u,B_2)&\text{CF1}.\end{cases}
\end{aligned}
\]
Here \(B_2\) is an exact supremum of explicit finite sums given below. In particular
\(\log(4/3)\le B_2\le A_2(2)<1/2\). The same tripling formula with \(2\) replaced by \(a\) holds for \(1<a\le 2\). The CF1 formula extends with \(B_a\) to every finite \(a>1\).

**[P] Relation to classical widths.** \(\beta=h(p_*)=\lambda p_*\) at the unique crossing above \(1/2\) for tripling and CF1. Thus the largest log bond over cuts is \(\beta t/(1+\beta)+o(t)\). The upper bound is uniform by the finite support estimates below, and one maximizing proportion supplies the lower bound. This recovers the [Dossier #11](./haar-carry-memory-and-multiplicative-fields.md) carry capacity for tripling and the C118 ([Dossier #25](./thin-sequences-and-parity-coding-complexity.md)) finite-horizon read-once branching program exponent for both systems. The von Neumann rate has a different coefficient determined by the fair slice. The collision rate is smaller still. None of these equalities requires orthogonality of *different* slopes.

**[P] Pinching lemma.** Let \(X\) be uniform over \(s\)-bit inputs, \(K\) the parity count and \(Y=T^s X\). Up to \(O_a(\log(s+1))\) bits, the operator entropy is the ordinary Rényi entropy of
\[
 (K,Y\bmod b^r).
\]
Indeed, on the high side the normalized reduction is the mixture of projectors on normalized transition operators. Within each fixed \(K=k\) the distinct intercepts give orthogonal vectors. Write the reduction as \(\sum_k D_k\), with subnormalized positive summands. Its rank lies between the largest summand rank and their sum. Its von Neumann entropy is between the average within-slice entropy and that average plus \(H(K)\). To see these inequalities, entropy is concave by taking a mixture eigenbasis and applying scalar concavity to the diagonal probabilities, whose entropy is at least the spectral entropy by double stochasticity. For the upper bound the ensemble Gram matrix has the same nonzero spectrum and diagonal equal to the joint probabilities. For \(a>1\), \(\operatorname{tr}(\sum D_k)^a\) is at least the largest \(\operatorname{tr}D_k^a\) by the min-max principle and at most \((s+1)^{a-1}\sum\operatorname{tr}D_k^a\) by scalar convexity in a mixture eigenbasis followed by convexity under taking diagonals. For \(0<a<1\) the diagonal of the ensemble Gram matrix gives the upper bound \(\sum\operatorname{tr}D_k^a\), while the largest summand still gives a lower bound.

**[P] Shannon input, with proof.** Given \(k/s\to p\in(0,1)\), the uniform weight-\(k\) slice satisfies
\[
 H(Y\bmod \pi^k\mid K=k)=s f(p)+o(s).
\]
We give the constant-rule argument underlying [Dossier #11](./haar-carry-memory-and-multiplicative-fields.md), Theorem 11.2 (numbered Theorems 85.1–85.2 in its body) and C118, §118.4 ([Dossier #25](./thin-sequences-and-parity-coding-complexity.md)) (`E4`). Let \(G_i\) be independent geometric gaps of parameter \(p\) starting at 1, \(S_i=\sum_{j\le i}G_j\), and form the \(\pi\)-adic random series
\[
 X_*=\sum_{i\ge1}d\pi^{i-1} b^{-S_i}=A_n+\pi^n b^{-S_n} X_*'
\]
with the first \(n\) terms in \(A_n\) and an independent copy in the tail. This is the offset obtained reading parity bits in reverse, the last step at distance 1. Write \(H_j\) for the entropy of the first \(j\) digits of \(X_*\). Conditioning on one gap gives nondecreasing increments \(H_{j+1}-H_j\) since the tail is translated, multiplied by a unit and shifted one digit. Their limit \(v\) is at most both \(\lambda\) and the gap entropy \(g=h(p)/p\).

Given \(S_n\le C_0 n\), the residue \(A_n\bmod\pi^{Cn}\) and \(S_n\) recover the gaps for a fixed sufficiently large integer \(C\). Clearing the denominator gives a numerator of magnitude at most \(|d|nQ^n2^{S_n}\) or degree at most \(n+S_n\). This identifies the numerator uniquely at that precision. Equal translations at equal count and length give the same preimage of zero under the prescribed affine composition. Back substitution is valid in the \(b\)-adic ring and forces every required parity, proving injectivity. For \(C_0>1/p\) the exceptional information is \(o(n)\), by the geometric moment generating function and the linear bound on word information in \(n+S_n\). Also \(H(S_n)=O(\log n)\) by comparison to a geometric law of the same mean.

If \(v<\min(g,\lambda)\), the digits of \(A_n\) in positions \([n,Cn)\) have at least \((g-v)n-o(n)\) bits conditional on the lower digits and \(S_n\). A positive fraction of digit-environment pairs thus have conditional entropy bounded below. Conditional on \(S_n\), the other summand is independent, and its digit entropy averaged over its lower digits is at most \(v\) at each position. With uniformly positive probability its conditional digit entropy is at most \((v+\lambda)/2\). Exposing both lower prefixes fixes the carry. Independent convolution on a prime-sized digit group strictly increases entropy over this second law whenever these two bounds hold. Equality by strict concavity would force invariance under a nonzero translation, hence uniformity. Compactness makes the gain uniform. Summing by the chain rule gives \(H_{Cn}\ge H_n+H_{(C-1)n}+\Omega(n)\), impossible.

For a Bernoulli length-\(m\) reverse block with random count \(J\), let \(e_m(j)\) denote its offset entropy modulo \(\pi^j\) given \(J=j\). Extending by independent bits gives
\[
 H_{\lfloor pm\rfloor}\le H(J)+\mathbb E e_m(J)+\lambda\mathbb E|J-\lfloor pm\rfloor|.
\]
Thus \(\mathbb E e_m(J)/m\to f(p)\) by the support and word entropy upper bounds. Cut a uniform exact-weight word into reverse blocks of length \(m\), conditioning on all block counts. Given prior full blocks the next block contributes its own number of digits, up to translation and unit multiplication. The blocks are independent given counts, and each hypergeometric count converges to \(J\) at fixed \(m\). First send \(s\) and then \(m\) to infinity. Support gives the reverse inequality, proving the claim.

**[P] Projection.** Since \(|Y|\le C_d Q^k\) for integers by geometric summation over reverse odd ranks, and \(\deg Y<k\) for CF1 (zero has degree \(-\infty\)), reduction modulo \(b^r\) costs at most \((\lambda k-r)_++O(1)\) bits. In particular for every \(p\) with \(h(p)\ge\lambda p\), the projected slice entropy is \(s\min(\lambda p,u)+o(t)\). The matching upper support bound on every slice is \(2^{s\min(f(k/s),u)+O(1)}\). This proves the rank and Shannon claims, the latter by concentration of \(K/s\) at \(1/2\). For \(0<a<1\), ordinary slice Rényi entropy lies between Shannon and log support. Summing the powers over slices uses \(\Pr(K=k)=2^{-s(1-h(k/s))+O(\log(s+1))}\), by bounding the modal binomial probability at parameter \(k/s\) between \(1/(s+1)\) and 1. The maximum displayed above can be taken in \([1/2,p_*]\), where the bounds agree.

**[P] CF1 pressure formula.** For \(a>1\), form the rational subprobabilities
\[
 w_{n,k}(j)=2^{-n}\#\{x<2^n: K_n(x)=k,\ T^n x\equiv j\pmod{\pi^k}\},
 \qquad B_a=\sup_{n\ge1}\frac{-a}{(a-1)n}\log\sum_{k=0}^n\|w_{n,k}\|_a .
\]
Here and below a polynomial input uses its coefficient mask. This gives a one-sided finite-block formula independent of the cut. Concatenating two reverse parity words, the first \(k\) residue digits come from the outer block with count \(k\). Conditional on the full outer word the next digits are a translate and unit multiple of the inner residue. The triangle inequality in each first-residue fiber bounds the joint norm by the product of the two block norms. Sum over all count splits to get submultiplicativity of \(\sum_k\|w_{n,k}\|_a\). Dividing a long word into equal blocks with a bounded remainder now gives convergence to the displayed supremum for the negative normalized logarithm. Replacing the sum of norms by the norm of the concatenated vector costs a polynomial factor. Because \(\deg Y<k\), this gives the unrestricted endpoint entropy rate.

For CF1, \(Y\) consists exactly of the coefficients of \((1+z)^k x\) at positions \(s\) and above, shifted down by \(s\). Every translation term before division has degree less than \(s\). For fixed \(k\), that linear projection of *unrestricted* inputs onto positions \(s,\dots,s+\min(k,r)-1\) has full row rank by the leading coefficient. Restricting to the slice can only decrease the unnormalized counts. Thus for \(k\ge r\), all projected probabilities at fixed \(k\) are at most \(2^{-r}\). For \(k<r\) no information is lost. Summing powers gives the lower bound \(\min(u,B_a)\), while deterministic coarse graining and support give the upper bound. In particular at \(a=2\) the unrestricted classical pair collision probability is at most \(\mathbb E2^{-K}=(3/4)^s\). Conversely, on each slice uniform spreading over \(2^k\) places minimizes the power sum. Summing, or applying Hölder to the weighted binomial law, gives \(B_a\le A_a(2)\). [H] The finite-block formula does not identify \(B_2\) with its upper endpoint. A cyclic prime-power argument would require an additional step in characteristic two.

#### Integer collision law and the quintuple projection problem

**[P] A weighted pressure identity.** For either integer multiplier, write \(m_{s,k}(y)\) for the *count* at the actual endpoint. For fixed \(a>1,c>0\),
\[
 \frac1s\log\sum_{k,y}c^k m_{s,k}(y)^a\longrightarrow
 P_a(c)=\max\{\log(1+c),\ a\log(1+c^{1/a}Q^{-(a-1)/a})\}.
\]
This is a fixed-length transform of the geometric-gap theorem of [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md), Theorem 15.6 and [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md), §4. We include the argument so the dependence on the residue group is explicit.

For the preceding random series with geometric parameter \(p\), let \(\mu_j\) be its \(j\)-digit law and
\[
 P_j^*=-\log\sum\mu_j^a,\qquad b_a=-\log\frac{p^a}{1-(1-p)^a}.
\]
We claim \(P_j^*/j\to P=\min((a-1)\lambda,b_a)\). After any prefix of residue digits the remaining law is a mixture of affine unit images of a fresh law. Convexity gives superadditivity, hence a limit equal to the supremum by division into blocks. Counting and retaining diagonal gap terms give the claimed upper bounds.

Suppose the limit is strictly smaller than both. For any reference law \(M\), finite output \(Z\) and tilted law \(L\ll M\),
\[
 aD(L\Vert M)+(a-1)H_L(Z)\ge -\log\sum M_Z^a .
\]
Indeed the excess is \(a\) times the mean conditional divergence on fibers plus the divergence of \(L_Z\) from the normalized power law. Use the equality tilt proportional to the reference output probability raised to \(a-1\), at precision \(N=Cn\), with \(C\) a sufficiently large fixed integer. Take \(W\) the first \(n\) gaps, \(S=S_n\), \(R=A_n\bmod Q^n\), \(m=N-n\),
\[
 U=(A_n-R)/Q^n\bmod Q^m,\quad V=2^{-S}X_*'\bmod Q^m,\quad Z=U+V\bmod Q^m .
\]
Entropies and expectations in the next argument use the tilt. Let \(v_S\) be the reference law of \(V\) given \(W\). Splitting the divergence and entropy at the first \(n\) digits gives
\[
 P_N^*=\underbrace{aD(L_W\Vert M_W)+(a-1)H(R)}_{A\ge P_n^*}
 +\underbrace{a\mathbb E D(L_{V|W}\Vert v_S)+(a-1)H(V|W)}_{B\ge P_m^*}
 +(a-1)I(Z;W|R).
\]
All three excesses are \(o(n)\) by the common limit. Replacing \(W\) by \(E=(R,S)\) in \(B\) saves \(I(V;W|E)\) and still costs at least \(P_m^*\), so this information too is \(o(n)\). The same variational inequality on \(W\) gives \((a-1)H(W|R)\ge nb_a-A\).

For decoding, \(dL_W/dM_W\le 2^{P_N^*-P_m^*}\). Indeed at fixed \(W\) the expectation of the output weight is bounded by Hölder between \(v_S\) and the conditional reference law of the upper digits given \(R\), both with power sum at most \(2^{-P_m^*}\). For all large \(n\) the ratio is bounded by \(2^{((a-1)\lambda+1)n}\), independently in exponent of the fixed \(C\). Thus the geometric exponential tail permits choosing \(C_0\) first so that the tilted first moment restricted to \(S>C_0n\) decays exponentially. On that event word information costs \(o(n)\) by the reference cross-entropy bound. Choose \(C\) for the earlier decoding argument. We get \(H(S)=O(\log n)\) and
\(H(U|E,V)\ge (b_a-P)n/(a-1)-o(n)\).

Now cut the upper digits into fixed-length \(J\) windows with two possible partial ends. A positive fraction of digit positions have mean conditional entropy of the \(U\) digit given \(E,U_{<},V\) bounded below. An offset modulo \(J\) puts good starts in at least a fixed fraction of the windows. Thus for a fixed positive fraction of window-environment pairs the first \(U\)-digit has entropy at least some \(\epsilon>0\) given \(\mathcal D=(E,U_{<},V_{<})\), by conditioning on less and using bounded digit entropy. Fractions and \(\epsilon\) are independent of \(J\).

Expand \(B\) by these windows. For a window of length \(j\) each conditional cost is at least \(P_j^*\), since the reference conditional law is a mixture of affine unit images. One can use \(\mathcal D\) in place of \((W,V_{<})\), decreasing the mean cost by \(I(V_i;W|\mathcal D)\) for window \(i\). These decreases sum to at most \(I(V;W|E)=o(n)\) by the chain rule. Write \(\delta=\lambda-P/(a-1)>0\). Any full window where conditional \(V_i\) entropy exceeds \(J(\lambda-\delta/2)\) pays at least \((a-1)J\delta/2\) over \(P_J^*\). Because \(B=mP+o(n)\) and \(P_J^*/J\to P\), take \(J\) large so fewer than half the preceding good fraction can be lost to this event. For this fixed \(J\), \(I(U_i;V_i|\mathcal D)\) also tends to zero on average.

For independent window laws, the first-digit entropy bound for \(U_i\) and the deficit bound for \(V_i\) imply a uniform positive entropy gain in \(U_i+V_i\) over \(V_i\). A support difference of \(U_i\) is a unit and generates the **cyclic** group modulo \(Q^J\). Compactness and continuity preserve a positive gain over \(H(V_i|U_i)\) for sufficiently small mutual information. The contribution is always nonnegative by conditioning on \(U_i\). Applying the chain rule with the lower carry fixed gives
\[
 I(Z;W|R)\ge\sum_i\big[ H(Z_i|\mathcal D)-H(V_i|U_i,\mathcal D)\big]=\Omega_J(n),
\]
a contradiction. This proves the gap pressure claim.

For fixed \(k\), the Bernoulli word probability \(p^k(1-p)^{s-k}\) times the residue counts is dominated entrywise by \(\mu_k\), since the word can be extended. Grouping actual endpoints by residue only increases the power sum. Take
\[
 x=\max\{(1+c)^{1/a}-1,\ c^{1/a}Q^{-(a-1)/a}\},\qquad p=x/(1+x).
\]
Then \(x^a 2^P\ge c\), so each weighted slice contributes at most \((1+x)^{as}2^{o(s)}\), uniformly in \(0\le k\le s\). Conversely retaining diagonal words gives \((1+c)^s\), and spreading uniformly over at most \(O(Q^k)\) endpoints gives the other term by Hölder and the binomial theorem, up to polynomial factors. This proves the identity.

**[P] Projection bound.** Write \(L_a^{\infty}=(a-P_a(1))/(a-1)=\min(1,A_a(Q))\). For either integer multiplier,
\[
 \min\left(L_a^{\infty},\ u-\frac{P_a(Q^{a-1})-a}{a-1}\right)-o(1)
 \ \le\ S_a^{\rm op}/s\ \le\ \min(L_a^{\infty},u)+o(1).
\]
Indeed each projected fiber merges at most \(O(1+Q^k/2^r)\) endpoints. Hölder bounds the increase in the power sum by that multiplicity to power \(a-1\), giving exactly the two pressures. For \(Q=3\) and \(1<a\le2\), \(1+3^{a-1}\le2^a\) by log-convexity and equality at both endpoints. Also \(1+3^{-(a-1)/a}\ge 2^{1/a}\) by arithmetic-geometric mean and \(\sqrt3<2\). Thus the bounds coincide as stated.

**[P] Quintuple bounds.** For \(Q=5\) let \(p_5<1/2\) solve \(h(p_5)=\lambda p_5=\beta_5\), uniquely by strict decrease of \(h(p)/p\). The preceding estimates give
\[
\begin{array}{rcl}
 \min(u,\beta_5)-o(1)&\le S_0^{\rm op}/s\le&\min(u,1)+o(1),\\
 [1-(\lambda/2-u)_+]_+-o(1)&\le S_1^{\rm op}/s\le&\min(u,1)+o(1),\\
 [\min(A_2(5),u-\log(3/2))]_+-o(1)&\le S_2^{\rm op}/s\le&\min(u,A_2(5))+o(1).
\end{array}
\]
The first two follow by using the crossing and fair slices, respectively. For rank the fair slice gives the additional lower bound in the Shannon row. The last follows from \(P_2(5)=\log6\) and \((1+1/\sqrt5)^2>2\). Thus the three exact large-\(u\) rates are \(1,1,A_2(5)\) once \(u\ge\max(\lambda/2,A_2(5)+\log(3/2))\), and the rank law is also exact at \(u\le\beta_5\).
[H] These bounds alone leave the intermediate quintuple projection problem open. Entropy modulo \(5^k\) cannot simply be identified with entropy modulo \(2^r\). For instance the fair slice starts with essentially one bit of entropy per input bit and projection to fewer than that many bits necessarily loses linear entropy.

**[P] Stronger quintuple projection by fixing the suffix.** In the same per-\(s\) normalization one has
\[
 \liminf S_1^{\rm op}/s\ge\min(1,2u/\lambda),\qquad
 \liminf S_a^{\rm op}/s\ge\min(L_a^\infty,\gamma_a u),\quad
 \gamma_a=\frac{\log(2^a-1)}{(a-1)\lambda},\qquad a>1 .
\]
In particular \(\gamma_2=\log 3/\log 5\), giving linear growth even at arbitrarily small fixed \(u>0\). Combining the bounds, the exact order-two rate is \(A_2(5)\) throughout
\(u\ge A_2(5)\log 5/\log 3\).
For the rank, only \(\beta_5<u<\lambda/2\) remains between the two proved regimes. Since \(S_0\ge S_1\ge S_2\), the three entropies all grow linearly at every fixed proportion. The corresponding exact maximum log bond divided by \(t\) has lower limit at least \(\beta_5/(1+\beta_5)\) and upper limit at most \(1/2\), by optimizing the lower and upper rank bounds.

Set \(L=\lfloor r/\lambda\rfloor\). Slices \(k<L\) lose \(O(1)\) bits by projection and are controlled by the unrestricted estimate. For \(k\ge L\), split after the first \(L\) ones at length \(m\) (take \(m=0\) if \(L=0\)). Fix \(m,k\) and the entire remaining suffix word. That suffix fixes \(Y\bmod 5^{k-L}\). Thus \(Y\bmod 2^r\) determines \(Y\) up to \(O(1)\) possibilities by coprimality and \(|Y|=O(5^k)\). Exact \(Y\) in turn determines the prefix endpoint modulo \(5^L\) by the affine suffix equation and cancellation of \(5^{k-L}\). Indeed the actual prefix endpoint differs from the one on the low \(m\) input bits by a multiple of \(5^L\). Each such residue allows only \(O(1)\) low-input endpoints by the size bound.

Consequently the projected subprobability vector of this fixed suffix has \(\ell^a\) norm at most
\[
 C_a 2^{-(s-m)} \left(\sum_y(2^{-m}m_{m,L}(y))^a\right)^{1/a}.
\]
To see this, each low-input prefix word paired with the fixed suffix gives one input, so the counts from any one prefix endpoint may split across the projected outputs. Splitting decreases the sum of powers and each output merges only boundedly many endpoints. There are at most \(2^{s-m}\) suffixes, giving cancellation by the triangle inequality. Use the pressure at \(c=2^a-1\). Since \(2^a-1\le5^{a-1}\) by \(\log(2^a-1)\le 2(a-1)\) (the tangent at 1), one has \(P_a(c)=a\). Thus the displayed sum inside parentheses is at most \(2^{o(s)}c^{-L}\), uniformly in \(m\le s\). Summing the polynomially many length and count choices proves the lower bound. Letting \(a\downarrow1\) proves the order-one assertion by monotonicity and \(\lambda/2>1\).

[H] These arguments do not establish equality of the nonsaturated quintuple bounds. They require no Diophantine hypothesis.

#### A sharp simultaneous approximation threshold [P]

There is also an operational distinction between the two rates. For tripling and CF1, take *any fixed* \(0<\eta<1\). Among normalized matrix product operators of squared Hilbert–Schmidt overlap at least \(\eta\) with the normalized permutation, the minimum possible maximum bond dimension \(D_\eta(t)\) satisfies
\[
 \lim_{t\to\infty}\frac{\log D_\eta(t)}{t}
 =\frac{\lambda}{2+\lambda}.
\]
The approximant need not be unitary. The upper bound even allows overlap tending to one. In particular the distinction between exact and approximate width persists when demanding a single simultaneous approximation across every cut.

Retain exactly the matrix entries whose parity word obeys \(|K_j-j/2|\le t^{2/3}\) for every prefix length \(j\). The omitted mass tends to zero by the fair-bit binomial tail bound and a union bound. Explicitly, \(\cosh(v/2)\le e^{v^2/8}\) by comparing series, so the exponential moment method gives at most \(2t e^{-2t^{1/3}}\) for the omitted fraction. After normalizing, squared overlap equals the retained fraction. At cut \(s\), all retained low prefixes with the same \(K\) and \(Y\bmod b^r\) use the same high operator, including all future acceptance tests, because the high transition and running total determine every future parity. Thus its rank is bounded by
\[
 (t+1)\min(2^r,C2^{\lambda s/2+\lambda t^{2/3}}).
\]
Successive rank factorizations attain the cut ranks simultaneously (choose bases for the spaces of right continuations, which upon fixing one more site restrict into the next such space). Maximizing gives the claimed upper bound.

At \(s=\lfloor 2t/(2+\lambda)\rfloor\), the exact normalized reduction has entropy \(r+o(t)\) and rank at most \((s+1)2^r\). Any rank-\(D\) normalized approximant of squared overlap \(\eta\) or greater forces mass \(w\ge\eta\) on the top \(D\) eigenvalues, by projecting onto its high support and applying Cauchy–Schwarz. If \(D\) is smaller than the rank then entropy is at most \(1+w\log D+(1-w)(r+\log(s+1))\) by splitting into the top \(D\) and the remainder. It follows that \(\log D\ge r-o(t)\) in either case. For quintupling, the identical argument at \(r/s\to\lambda/2\), using the retained-input support bound \(2^s\) and \(S_1^{\rm op}=s+o(t)\), gives \(\liminf t^{-1}\log D_\eta(t)\ge 2/(2+\lambda)\), with upper limit at most \(1/2\) by exact width.

**[P] Exponential accuracy.** For tripling and CF1 the full interpolation is explicit. For \(\delta>0\) let \(p_\delta=p_*\) if \(\delta\ge(1-\beta)/(1+\beta)\). Otherwise define \(p_\delta\in(1/2,p_*)\) by
\[
 \frac{1-h(p_\delta)}{1+\lambda p_\delta}=\delta .
\]
Then
\[
 \lim_{t\to\infty}\frac{\log D_{1-2^{-\delta t}}(t)}t
 =\frac{\lambda p_\delta}{1+\lambda p_\delta}.
\]
Indeed retain the entries satisfying \(j(1-h(K_j/j))\le\delta t+3\log(t+1)\) at all positive prefix lengths. The modal binomial bound and the union bound give omitted fraction at most \(2^{-\delta t}\). The same continuation argument bounds the log-width rate by the maximum of \(\min(1-\theta,\theta f(p))\) over \(\theta(1-h(p))\le\delta\), using compactness to drop the vanishing slack. One need only consider \(1/2\le p\le p_*\), since \(1/2\) dominates smaller \(p\) and \(p_*\) dominates larger \(p\). Optimizing the cut gives
\(\min(\lambda p/(1+\lambda p),\delta\lambda p/(1-h(p)))\), interpreting the second term as infinite at \(1/2\). The first increases and the second decreases since \(1-h(p)+ph'(p)=1+\log(1-p)<0\) on the open interval. This proves the upper rate and uniqueness in the definition.

For the lower bound choose \(1/2<p<p_\delta\), \(\theta=1/(1+\lambda p)\) and \(k=\lfloor ps\rfloor\). Its slice has mass \(2^{-t\theta(1-h(p))+o(t)}\), exponentially larger than the total error budget. The high support projection of an approximant must therefore retain \(1-o(1)\) of this conditional slice, since the high reduction is a positive mixture. The slice entropy is \(r+o(t)\) by the Shannon argument and its rank is at most \(2^r\). The preceding entropy split forces \(\log D\ge r-o(t)\). Let \(p\uparrow p_\delta\) to conclude.

### 179.3 · Clifford threshold and fourth Pauli moment [P][C]

Use Hermitian representatives \(P_{a,b}=i^{a\cdot b}X^aZ^b\) with integer overlap in the phase. Applying both sides to computational kets gives, for \(F=F_t\),
\[
 \frac{\operatorname{tr}(P_{c,e}^{\dagger}UP_{a,b}U^\dagger)}N
 =\frac{i^{a\cdot b-c\cdot e}}{N}
 \sum_{x:F(x\oplus a)=F(x)\oplus c}
 (-1)^{b\cdot x+e\cdot F(x)} .
\]
This matrix is real orthogonal by preservation of the trace inner product. A permutation Clifford must send each \(X^a\) to a Pauli, so each XOR derivative of \(F\) is constant. Conversely an affine permutation sends \(X\) masks by its linear part and \(Z\) masks by the inverse transpose, up to signs. All five maps fix zero. Nonadditivity survives projection from every larger width. The first failing widths in map order are \(3,4,3,3,3\) (consistent with the ANF degrees of [Dossier #34](./peak-extremes-and-parity-dynamics.md) Theorem 134.5, `E2`), with complete smaller-width pair checks and explicit witnesses below. CF1 still has a parity-dependent multiplication.

**[P] Magic convention.** For the normalized Choi vector \(\psi=N^{-1/2}\sum_x|x,F(x)\rangle\), set
\[
 M_2=-\log_2\left(N^{-2}\sum_{P\ {\rm on}\ 2t\ {\rm qubits}}
 |\langle\psi,P\psi\rangle|^4\right).
\]
These expectations are transfer entries up to transposition signs. The logarithm's argument is at most one by orthogonality, with equality precisely for signed permutations of Paulis.

Write \(G=\{(x,F(x))\}\) in the additive binary vector space, \(H_v=G\cap(G+v)\), and \(E(H)=\#\{(a,b,c,d)\in H^4:a+b+c+d=0\}\). Character orthogonality in the fourth moment gives
\[
 2^{-M_2}=N^{-4}\mathcal B,\qquad
 \mathcal B=\sum_v E(H_v).
\]
Equivalently \(\mathcal B\) counts all ordered affine binary cubes in \(G\), including degenerate cubes. A base and two directions come from the quadruple, the last direction is \(v\).

**[P][C] Fast evaluation.** Triangularity gives the translation symmetry \((2^{t-1},2^{t-1})\). Pass to the quotient by that line, multiplying the cube count there by 16 for the four independent lifts. Representatives use low-half inputs and the full output. The zero-direction term in this quotient equals \(\sum_v |H_v|^2\) by double counting pairs, now using quotient sets. For each remaining nonempty direction the input component is nonzero. Pick representatives of the \(m\) pairs of \(H_v\) by clearing the lowest set input bit of that component. Their differences need no further reduction. With \(n_j\) the multiplicities of nonzero unordered differences among representatives,
\[
 E(H_v)=8\left(m^2+4\sum_j n_j^2\right).
\]
The representative set has \(m\) ordered pairs with zero difference and \(2n_j\) at difference \(j\), then each zero-sum quadruple lifts eight ways. The bound \(\mathcal B\le N^4\le2^{48}\) follows from the choice of four input coordinates. Each nonzero difference among at most 1024 representatives occurs at most 512 times. The independent small test enumerates bases and three directions directly through \(t=5\). The integer printed is \(\mathcal B\), hence each magic entry equals \(4t-\log_2\mathcal B\).

#### A linear magic lower bound at every width [P][C]

The finite cube computations imply an asymptotic resource theorem. Define \(b_l\) as the maximum of \(2^{-M_2}\) for all \(l\)-digit permutations
\(x\mapsto F_l(c+u x)\), with \(u\) a unit and operations in the corresponding ring. Then
\[
 b_{j+l}\le b_j b_l,\qquad
 \lfloor t/l\rfloor\log_2(1/b_l)\ \le\ M_2(U_t)\ \le\ 2t.
\]
The last inequality counts input cubes with two directions zero. In particular the results through length seven give, for every integer rule here,
\[
 M_2(U_t)\ \ge\ \lfloor t/7\rfloor\log_2(2^{28}/6452224),
 \qquad \liminf M_2(U_t)/t>3/4.
\]
For tripling replace 6452224 by 5828608. For CF1 there is an exact limit
\[
 \lim M_2(U_t)/t=\sup_{l\ge1} M_2(U_l)/l
 \ \ge\ (48-\log_2 31737069568)/12>13/12.
\]
The finite comparisons use \(6452224^4<2^{91}\) and \(31737069568<2^{35}\).

**Proof.** For eight nonnegative functions \(f_\omega\) on a finite binary vector space, the average of \(\prod_{\omega\in\{0,1\}^3}f_\omega(z+\omega\cdot h)\) over uniform \(z,h_1,h_2,h_3\) is bounded by the geometric mean of the eight averages using a single function at every corner. Indeed fix two directions. Averaging over the base and the third direction makes the two opposite face bases independent. Apply Cauchy–Schwarz to the resulting product of face averages over the remaining directions. This replaces the two faces by two copies of one face, separately for each choice, under a square root. Repeat on the other two axes to obtain the claimed eighth roots.

Use graph indicators for the eight functions. The probability that the images of a random input cube, each corner evaluated with its assigned function's graph, form an affine cube is this average times \(2^{4l}\). The four output parameters are uniquely forced by the base and its three adjacent corners whenever the event holds. The same multiplier occurs in the eight equal-function experiments. Condition on the four low input parameters of a \((j+l)\)-digit cube. The low output must itself form an affine cube, an event of probability at most \(b_j\). At each corner the remaining high map is again of the required form by the affine transition formula, including the carry of \(c+u x\) out of the low digits. The high input parameters are still independent uniform, so the eight-function bound gives conditional probability at most \(b_l\). This proves submultiplicativity. In CF1 the input coordinate change is itself binary affine and preserves cube counts. Thus \(-\log_2 b_l=M_2(U_l)\) there, and division into equal blocks plus a remainder proves the limit.

**[C] Sharp block constants.** For integer lengths 4 through 7 the second magic table maximizes over the entire affine family, printing an attaining pair \(c,u\). It suffices to vary both modulo \(2^{l-1}\). Adding that high bit to \(c\) flips the high output bit and adding it to \(u\) adds the low input bit to the high output bit. Both are affine transformations on the graph by triangularity. For a fixed multiplier all odd offsets give identical maxima because \(F_{q,d}(d x)=F_{q,1}(x)\) modulo each power of two. The CF1 rows need only the identity input change. The bound is uniform even across registers carrying different affine parameters at all eight corners.

**[P] Circuit consequence.** Any exact unitary Clifford and \(T\) circuit with clean returned stabilizer ancillas needs at least \(\lceil M_2(U_t)\rceil\) individual \(T\) or \(T^\dagger\) gates. Prepare the Choi state from Bell pairs, for which the normalized fourth moment equals one by direct Pauli evaluation. Adding stabilizer ancillas prepared by Clifford circuits preserves this value by multiplicativity. Clifford operations permute the Pauli entries up to sign. A single \(T\) gate leaves the \(I,Z\) entries fixed and rotates each matching \(X,Y\) pair. The sum of two fourth powers after rotation is at least half the square of the conserved sum of squares and hence at least half its previous value. Thus each gate increases the entropy by at most one bit. The conclusion concerns exact circuits without measurements or postselection.

#### Sparse controls preserve the operator laws [P][C]

This gives a quantitative Gate-0 obstruction even if one insists on a genuine permutation for a finite quantum experiment. For either tripling edit in Gate 0, retain every \(t\)-bit input column whose first \(t\) shortcut steps avoid the selected sites. On these inputs the ordinary and edited codes agree. Match the remaining inputs arbitrarily to the unused outputs. This surrogate is explicitly a permutation completion. No assertion of congruence compatibility or equality to the edited code on discarded inputs is necessary.

**Theorem.** Uniformly over every such completion, the von Neumann entropy changes by \(o(1)\) bits, and the ratio of operator purities tends to 1 at every proportional cut. The lower magic rate still exceeds \(3/4\) bits per qubit. In particular the positive volume laws in these orders cannot detect the planted cycle or escape by a failure of linear growth.

**Proof.** For the unedited map any target has at most three preimages two steps back. If there are two immediate predecessors then the target is \(2\bmod3\) and its double cannot branch. Thus at depth \(j\) there are at most \(2\cdot3^{\lfloor j/2\rfloor}\) preimages. Up to first contact, the trajectory from \(x<2^t\) stays below \(2\cdot3^t\), by iterating \(y\mapsto(3y+1)/2\) as an upper bound. There are only \(O(t+1)\) relevant sites. Summing the geometric series gives a discarded fraction
\[
 \epsilon_t=O((t+1)2^{-\gamma t}),\qquad \gamma=1-\tfrac12\log_2 3.
\]
The normalized vectorizations differ by at most \(\sqrt{2\epsilon_t}\) in Euclidean norm. The half trace distance \(\delta\) of either reduction is at most this much. For pure vectors this follows by computing the two eigenvalues of the projector difference in their span. Partial trace cannot increase the trace norm since the positive and negative parts remain positive with unchanged traces. If the reductions differ by \(\rho-\sigma=\delta(\tau_+-\tau_-)\) with states \(\tau_\pm\), apply the two entropy bounds for mixtures to the common state
\((\rho+\delta\tau_-)/(1+\delta)=(\sigma+\delta\tau_+)/(1+\delta)\).
On dimension \(D\le4^t\) this bounds the entropy difference by \(\delta\log_2D+(1+\delta)h(\delta/(1+\delta))=o(1)\).

For a reshaped normalized vector \(X\), \(\mathcal P^{1/4}=\|X\|_4\) is the fourth Schatten norm. Its triangle inequality follows by expanding \((X+Y)^*(X+Y)\) in Hilbert–Schmidt norm and using \(\|X^*Y\|_2^2=\operatorname{tr}(XX^*YY^*)\le\|X\|_4^2\|Y\|_4^2\). Thus fourth roots of purity differ by at most the Frobenius error \(\sqrt{2\epsilon_t}\). With \(A=A_2(3)\) from §179.2, the baseline satisfies
\[
 S_2^{\rm op}/t\le A/(1+A)+o(1)<7/17+o(1)<2\gamma+o(1).
\]
Indeed \(1/\sqrt3>15/26,\ 128\cdot41^{20}>52^{20}\) give \(A<7/10\), and \(4^{17}>128\cdot3^{17}\). The error is exponentially smaller than the baseline fourth root, proving the ratio assertion.

For magic, split the completed graph indicator into the retained and replacement sets. Expand its eightfold cube count. The eight-function bound above yields
\[
 (2^{-M'_2})^{1/8}\le (2^{-M_2})^{1/8}+\sqrt{\epsilon_t}.
\]
Indeed a cube in the replacement set has four independent input vertices to choose from at most \(\epsilon_t2^t\) points, and those four determine the entire cube. Retained cubes are bounded by the original count. Thus the new lower rate is at least the smaller of \(4\gamma\) and \(\log_2(2^{28}/5828608)/7\), both strictly above \(3/4\). No analogous continuity of **exact** rank is presumed.

### 179.4 · All-prime channel decomposition [P]

Take a prime \(p\nmid2qd\). Put \(H=\langle 2,q\rangle\le\mathbb F_p^\times,\ h=|H|,\ \tau=(p-1)/h,\ o=\operatorname{ord}_p q,\ e=h/o\). Here \(\tau\) denotes the index called \(t\) in the channel question. The permutations are \(A(x)=x/2,\ B(x)=(qx+d)/2\). The average \(\mathcal E\) of their conjugations is completely positive, trace preserving and unital by its Kraus operators \(U_A/\sqrt2,U_B/\sqrt2\). Its generator \(\mathcal E-I\) is in Lindblad form with those same jumps since the sum of the effects is the identity. Its semigroup is the Poisson mixture \(e^{-t}\sum_{j\ge0}t^j\mathcal E^j/j!\).

Let \(P\) be the forward classical average on kets, \(P_0\) its restriction orthogonal to constants. The generated affine group is the full translation group extended by \(H\). Indeed \(AB\) and \(BA\) differ by the nonzero translation \(-d/4\), generating the additive group, and removing translations leaves both slopes. Equality in the norm bound for an average of two isometries forces the two images equal, by expanding the squared norm of their difference. Hence a unit-modulus eigenvector of \(P\) transforms by a common scalar under both, so is translation invariant by the commutator. Only constants qualify. In particular \(\rho(P_0)<1\).

**Block decomposition.** Up to unitary equivalence on Hilbert–Schmidt space,
\[
 \boxed{\displaystyle\mathcal E\simeq P\ \oplus\
 P_0^{\oplus(p-1)}\ \oplus\
 \bigoplus_{C\in\mathbb F_p^\times/H}\ \bigoplus_{\chi\in\widehat H}
 [\lambda_\chi]},\qquad
 \lambda_\chi=\tfrac12\{\chi(2^{-1})+\chi(q/2)\}.
\]
This preserves even the Jordan structure. Write \(E_{y,\Delta}=|y+\Delta\rangle\langle y|\). The diagonal \(\Delta=0\) is \(P\). The other vectors go to the average of \(E_{a y+b,a\Delta}\) for the two branches. On transforming \(y\) to the orthonormal Fourier basis with entries \(p^{-1/2}\zeta^{ky}\), \(\zeta=\exp(2\pi i/p)\), the pair \((k,\Delta)\) goes to \((k/a,a\Delta)\) with factor \(\zeta^{-kb/a}\). For \(k\ne0,\Delta\ne0\) each fixed nonzero \(k\Delta\) gives exactly one copy of \(P_0\), by comparison with the same transform on the diagonal. Within this copy the frequency cosets of \(H\) are themselves invariant, giving the irreducible group blocks. Indeed translations separate the individual frequency lines by Fourier projection and slopes permute them transitively within each coset. For \(k=0\), the operators \(S_\Delta=\sum_y E_{y,\Delta}\) move by pure multiplication. Taking \(\sum_{g\in H}\overline{\chi(g)}S_{cg}\) in the coset \(cH\) gives the displayed eigenvalue. This accounts for \(p^2\) dimensions. The pure difference walk alone misses the nonconstant \(y\) modes.

**Fixed algebra and phases.** Thus
\[
 \operatorname{Fix}\mathcal E
 =\operatorname{span}\{I,\ \sum_{\Delta\in C} S_\Delta:\ C\in\mathbb F_p^\times/H\},
 \qquad \dim=1+\tau.
\]
Each of the \(\tau\) coherent sums is off-diagonal. In the ket Fourier basis this is the diagonal algebra of functions constant on the frequency orbits \(\{0\}\) and the \(\tau\) cosets. This follows by Fourier transforming the shifts, or by the equivalent commutant condition from equality in the norm bound. Its minimal projections have ranks \(1,h,\ldots,h\). Even \(\tau=1\) leaves the pure uniform state fixed in addition to the maximally mixed state. **No such channel is primitive.**

The peripheral condition is \(\chi(q)=1\). Since \(H/\langle q\rangle\) is cyclic of order \(e\) generated by the class of 2, every \(e\)-th root occurs with multiplicity \(\tau\), plus the extra diagonal copy at 1. Total dimension is \(1+\tau e\). Contraction precludes peripheral Jordan blocks. In particular \(-1\) occurs exactly for even \(e\), for instance \(q=3,p=11\). Fourth roots occur at \(q=3,p=13\). The discrete reversible algebra is larger than the fixed algebra when \(e>1\). It consists of circulants with coefficients constant on the \(\langle q\rangle\)-cosets, including the singleton zero. The channel permutes its Fourier projections. Here “reversible” means all powers preserve Hilbert–Schmidt norm. The decaying blocks are orthogonal to this space and tend to zero, proving maximality. Equivalently the multiplicative-domain identities for every power hold there by the common conjugation action, and imply norm preservation by tracing. For the continuous semigroup only the fixed algebra survives since \(\Re\lambda<1\) for every other eigenvalue. The uniform ket line is the sole common invariant line of both permutation unitaries by the commutator. Coherent fixed operators need not give a multidimensional pure noiseless subspace.

**Gap dictionary.** [Compare [Dossier #47](./info-geometry-and-tree-groups.md) §162.2 for the classical singular values \(|\cos(\pi j/n)|\), `E2`.] Put \(g=1-\rho(P_0)\), \(g_L=1-\max\Re\sigma(P_0)\). The strict off-diagonal decay gap after removing the peripheral space, and the continuous gap after removing fixed points, are respectively
\[
 g_Q=\min\{g,1-\cos(\pi/o)\},\quad
 g_{QL}=\min\{g_L,1-\max_{\chi\ne1}\Re\lambda_\chi\}.
\]
If \(o=1\) omit the cosine term. This follows from \(|\lambda_\chi|=|1+\chi(q)|/2\), with every \(o\)-th root attained. On the complement of the fixed algebra alone the discrete modulus gap is zero if \(e>1\), and \(g_Q\) otherwise. On the entire traceless space it is always zero, as is the Lindblad gap there if zero modes are counted. These are asymptotic spectral rates. In particular the presence of fixed off-diagonal modes rules out complete decoherence.

**[C] Phase census.** There are 37 cases with \(e>1\), including 25 with \(-1\), among the 87 admissible rows. Write \(2=g_0^u,\ q=g_0^v\) for a primitive generator. Then \(\tau=\gcd(u,v,p-1)\), \(e=\gcd(h,v/\tau)\). Cyclicity follows since a finite subgroup of a field has an element of order its exponent (combine maximal prime-power orders), and the polynomial of that degree bounds its size. The checker also enumerates the subgroup directly. It computes real parts as half sums of cosines at \(2\pi j(-u/\tau)/h\) and \(2\pi j(v-u)/(\tau h)\).

**[P][C] Outward cosine arithmetic.** Use \(\pi=16\arctan(1/5)-4\arctan(1/239)\), by the tangent double-angle and subtraction formulas with the reduced angle in \((0,\pi/2)\). Taking 22 alternating terms gives error at most \(20/(45\cdot5^{45})<10^{-30}\). Reduce each cosine argument by symmetry to \([0,\pi]\) and floor at scale \(10^{26}\). Argument error costs less than two units there. Generate the absolute Taylor terms through degree 46 by multiplying each by \(x^2/((2j)(2j-1))\) and flooring. From term 2 on the multipliers are at most \(10/12\), and from term 3 on at most \(1/3\), so each term error is below three units. The Taylor remainder is below one unit since \(10^{24}10^{26}<48!\). Two hundred units cover the sum, angle and averaging errors, also after taking a maximum. Rounding out to scale \(10^{12}\) yields the printed intervals.

#### Directed classical gaps by two disk tests [P][C]

Let \(P\) denote the classical transition matrix, with the trivial eigenvalue 1 deleted when taking the maxima below. The certified gaps are
\[
 g_{\rm mod}=1-\max|\lambda|,\qquad
 g_{\rm ct}=1-\max\Re\lambda .
\]
The latter is the spectral decay exponent for \(P-I\). These are spectral quantities. A Jordan block may add a polynomial factor in time. [C] For all 87 admissible pairs with \(5\le p\le199\) the enclosures have width \(3\cdot10^{-12}\). Both minima occur uniquely at \((q,p)=(5,7)\), with both gaps in \([141196200162,141196200165]\cdot10^{-12}\). The two gaps can differ substantially. At \((3,5)\) they lie respectively in \([190983005624,190983005627]\) and \([499999999998,500000000001]\), both times \(10^{-12}\).

**[P] Integral polynomial.** On functions put \(D=2P\), transposing if needed. Its powers start with the identity and satisfy
\[
 (D^{k+1})_{x,y}=(D^k)_{A(x),y}+(D^k)_{B(x),y}.
\]
For \(1\le k<p\) take \(t_k=\operatorname{tr}(D^k)-2^k\). The monic polynomial for the remaining eigenvalues of \(D\) has descending coefficients \(c_0=1\) and \(j c_j=-\sum_{i=1}^j c_{j-i}t_i\), by logarithmic differentiation of the reversed characteristic polynomial. Strip zero roots, which pass both tests at positive thresholds. Call the result \(H(X)=\sum_{i=0}^n c_i X^{n-i}\).

The trace code uses four unsigned base-\(2^{52}\) limbs. Lower limbs are normalized every 12 additions in depth and when a new limb opens. After normalization each is below \(2^{52}\), so 12 doublings give at most \(2^{64}-2^{12}\) before incoming carry, at most \(2^{12}-1\). The top limb needs no reduction before its next opening, since each entry is at most \(2^k\) and all limbs are nonnegative. Depth is at most 198. Trace additions split each limb before summing, with each subtotal bounded by \(199(2^{52}+2^{12})\). Thus neither unsigned wrap nor loss at the top is possible.

**[P] Simultaneous certification principle.** For a proposed radius or abscissa \(r>0\), test strict disk stability (every root has modulus below one) on the following real polynomials.
\[
 H(2rz)/(2r)^n,\qquad
 \left(\frac{z-1}{4r}\right)^n H\left(\frac{4rz}{z-1}\right).
\]
The first maps each classical eigenvalue to \(\lambda/r\), the second to \(\lambda/(\lambda-2r)\), whose modulus is below one precisely for \(\Re\lambda<r\). The latter has no extraneous zero at 1. The test verifies a positive leading coefficient so no degree is lost. For a real polynomial \(V\) of degree \(m>0\) with leading and constant terms \(a,b\), stability requires \(|b|<a\) when \(a>0\), by the root product. Under that inequality replace it by
\[
 \big(V(z)-(b/a)z^m V(1/z)\big)/z .
\]
This preserves strict stability in both directions. On the circle the reversed polynomial has the same modulus. Any circle root persists, and in its absence continuously turning on the subtracted term preserves degree and avoids circle roots, hence preserves the count inside before removing one zero at the origin. The count assertion follows by continuity of root multisets, or directly by taking convergent subsequences of the bounded root tuples and factoring the limiting polynomial. The new leading coefficient is positive. This proves the recursion down to degree zero.

**[P] Integer enclosure check.** In each test the coefficients are scaled by \(U=2^B\) with a common absolute error at most \(E\). Initialize by repeated floor division to form \(U/f^i\), with \(f=2r\) or \(4r\), verified \(f\ge1\). The error before multiplying by \(c_i\) is at most \(i\). For the half-plane form the binomial transform \(z^n\sum_i(c_i/f^i)(1-z^{-1})^i\), i.e. each new coefficient is a signed sum with weights \(\binom{i}{j}\) for \(i\ge j\). Its error grows by at most \(2^{n+1}\).

Now \(a,b\) denote stored leading and constant coefficients. An inequality is used only if \(a>E\) and \(a-|b|\) has magnitude greater than \(2E\). For the positive case take \(k=\lfloor Ub/a\rfloor\), \(w=E(U+|k|)\), and \(u\) the largest absolute stored coefficient. The true reflection ratio differs from \(k/U\) by at most \((a+w)/(U(a-E))\), by bounding its numerator after cross multiplication. Replace opposing coefficient pairs by \(x-\lfloor ky/U\rfloor\) and discard the last entry. The next error is bounded by
\[
 1+\big(w+(u+E)(a+w)/(a-E)\big)/U.
\]
The checker takes the floor of this bound and adds one. Every comparison must resolve. Candidate endpoints serve only as search hints. A fresh stability proof above and instability proof below each extremum certify every printed interval independently of the search.

### 179.5 · A nonunitary prime-power comparison [P]

For \(m=3^k,\ q=3,\ 3\nmid d\), the single matrix \(|x\rangle\mapsto|B(x)\rangle\) is not isometric. The choice of a quantum lift matters. Split its columns into three intervals \(I_j=[jm/3,(j+1)m/3)\) and use Kraus operators \(U_A/\sqrt2,\ \sum_{x\in I_j}|B(x)\rangle\langle x|/\sqrt2\) for \(j=0,1,2\). Each restriction is injective. The effects sum to \(I\), while \(\mathcal E(I)=I/2+3\Pi_{\mathrm{im} B}/2\). The diagonal follows the original affine kernel.

Filter off-diagonal matrix units by increasing \(3\)-valuation of their difference. The \(A\) term preserves a layer, the \(B\) term either vanishes or raises the valuation by one. At the last layer coincident images require distinct intervals, so no off-diagonal term enters the diagonal. The diagonal blocks of this triangular operator are permutation matrices divided by two. On the classical Fourier modes use the adjoint kernel on functions. The \(A\) term permutes frequencies by halving, the \(B\) term multiplies frequency by \(3/2\) with a phase and hence strictly lowers the conductor of nonconstant modes. Modulo constants the diagonal blocks again are half permutations. Thus the eigenvalue 1 is simple, all remaining eigenvalues have modulus \(1/2\), and both gaps equal \(1/2\) (permutation blocks have eigenvalue 1 before scaling). Existence of the stationary density follows by finite Cesàro averaging. It is diagonal, unique and supported on units, since each step moves a nonunit into the closed unit class with probability \(1/2\). There are no peripheral coherences for this lift. For unit \(q=5\) modulo \(3^k\) the nonunitary premise no longer applies.

## 180.1 · Graph transport and curvature

**[P] Conventions.** Take simple, undirected graphs, remove loops, merge parallel edges, give each edge length one and use
\(m_x^\alpha=\alpha\delta_x+(1-\alpha)\sum_{y\sim x}\delta_y/d_x\).
Write \(K=(\kappa_0,\kappa_{1/2},\kappa_{\rm LLY})\) [R: Ollivier 2009; Lin–Lu–Yau 2011], with
\(\kappa_\alpha=1-W_1(m_u^\alpha,m_v^\alpha)\) on edges and LLY the limit of \(\kappa_\alpha/(1-\alpha)\) at 1. The directed transition probabilities of the modular channel are a different kernel. A curvature of the bare tree always uses the degrees in that tree, even when we sample only a finite set of edges.

### An exact local formula [P]

For \(u\sim v\) put \(a=d_u,b=d_v\), \(X=N(u)\setminus\{v\},\ Y=N(v)\setminus\{u\}\), \(D_{ij}=d(i,j)\) for \(i\in X,j\in Y\). For \(k=-1,0,1\) form
\[
 C_k=\max_f\left\{
 \frac{\sum_{i\in X} f_i}{a}-
 \frac{k+\sum_{j\in Y}\max(-1,k-d(u,j),\max_{i\in X}(f_i-D_{ij}))}{b}
 \right\},
\]
where \(f_i\in\{k-1,k,k+1\}\), \(|f_i|\le d(i,v)\). Omit empty maxima. Then
\[
 W_1=\max_k\{\alpha k+(1-\alpha)C_k\},\qquad
 \kappa_{\rm LLY}=1-C_1.
\]
Only the cross distances matter. The row and column distances to the opposite endpoint are 1 on shared neighbors and 2 otherwise. A cross distance is 0 for equality, 1 for adjacency, 2 for a common neighbor if neither earlier condition holds, and 3 otherwise.

**Proof.** On a finite metric support the transport minimum equals the maximum of the signed mass against 1-Lipschitz functions. Indeed use both arcs of each pair with distance costs, allowing transshipment. Path decomposition and the triangle inequality turn any feasible flow into a coupling of no greater cost after restoring common mass. At an optimum the residual graph, including reversed positive-flow arcs with negative cost, has no negative cycle by augmentation. Distances to a new zero-cost sink are a feasible potential, with equality along every positive-flow arc by its reverse. They are integral for integer distances. Normalize by \(f(v)=0\), let \(f(u)=k\). The trial row entries need not satisfy mutual constraints. To see why this is harmless, observe that the column values in the formula are the maximum of cones from the rows and endpoints. This maximum is 1-Lipschitz and agrees with the endpoints by the row conditions. Its values on the rows are **at least** the trial values. Thus even the extension by these same cones already attains at least the trial objective, and every feasible potential gives a trial objective at least as good. This proves equality. The line with slope parameter \(k=1\) wins near 1. The formulas also give \(|K_i|\le 2\) by the diameter bound on cross distances and \(-1\le C_1\le3\) (use the indicator of \(u\) for the lower bound).

For two degree-four endpoints an independent matching formula is useful. Let \(M_r\) minimize the cost of a matching of size \(r\) in the \(3\times3\) matrix \(D\). Then
\[
 \kappa_0=1-\tfrac14\min(1+M_3,2+M_2),\qquad
 2\kappa_{1/2}=\kappa_{\rm LLY}=(5-M_3)/4.
\]
At zero idleness match the four equal atoms according as \(v\) goes to \(u\) or elsewhere. For \(\alpha\ge1/5\) cancel common mass including at the endpoints. Every common row-column atom can be matched to itself by the triangle inequality. Remaining off-endpoint atoms have distance 2 to the opposite endpoint. Matching a row to \(v\) and \(u\) to a column costs 4 per unit, at least the direct pair plus \(u\to v\). Thus the cost is \(\alpha-(1-\alpha)/4+(1-\alpha)M_3/4\). Equal masses admit an optimal permutation since a minimum-cost doubly stochastic matrix of smallest support has no alternating cycle (perturb around it), and a doubly stochastic matrix with acyclic support is a permutation by peeling leaves.

### Tree values and the meaning of a mean [P]

On a tree write \(c=1/a+1/b\), \(r=1-\alpha\). The mass crossing each edge has absolute net value fixed by either component. Sending only these net flows is feasible by conservation and optimal. There is cost \(r(2-c)\) on side edges and \(|1-rc|\) on the central edge. Hence
\[
 K=\big(-2(1-c)_+,\ c-1,\ 2(c-1)\big).
\]
The positive inverse tree \(\mathcal T_1\) cuts the shortcut arrow out of 1. Its root has degree **one**, 2 has degree two, and elsewhere degree equals \(2+\mathbf 1_{x\equiv2\pmod3}\) by testing \((2x-1)/3\). Accordingly the pairs \((1,2),(2,2),(2,3),(3,3)\) give respectively
\((0,1/2,1),(0,0,0),(-1/3,-1/6,-1/3),(-2/3,-1/3,-2/3)\).

**[P][R: [Dossier #12](./multiplicative-threshold-and-local-limits.md), Theorem 92.4 and corollary, including its merger and basin-density inputs, i.e. (Merge) via Dossier #10 Theorem 10.2a and positivity via [Dossier #8](./weighted-protected-inverse-tree.md) Theorem 1; see the External dependency map, `E3`]** Under ordering by the child label \(x\le X\), the limiting mean is
\((-1/3,-1/6,-1/3)\). With **both** labels required to lie in the box the mean is \((-14/45,-7/45,-14/45)\). In fact the cited input says precisely that the basin has a positive density \(p\) and its counts in every fixed congruence class modulo \(m\) up to \(sX\) are \(psX/m+o(X)\) for fixed \(s>0\). The proportion of branching children is \(1/3\) in both samplings. The parent branches for odd children and for even children congruent to 1 modulo 3 apart from bounded exceptions. This gives \(1/2+1/6=2/3\) in the first sampling, and \((1/3+1/6)/(1/2+1/3)=3/5\) in the second since odd children are clipped at \((2X-1)/3\). Sum the two proportions and multiply by \((-1/3,-1/6,-1/3)\). No assertion \(p=1\) enters.

**[P][R: [Dossier #19](./extremal-trees-sumsets-and-quadratic-countermodels.md), Theorem 19.A, stated there as \(|T^{-k}(1)|^{1/k}\to4/3\); the "unit cone" below is its unit-vertex path count]** There is also an intrinsic depth mean. Write \(Z_j\) for the number at depth \(j\) and \(B_j=Z_{j+1}-Z_j\) for its branching count. For \(j\ge 2\) the sphere mean is exactly
\[
 (-1/3,-1/6,-1/3)\,(B_j+2B_{j-1})/Z_j.
\]
The cited unit-cone estimate gives \(Z_j=\lambda^{j+o(j)}\), \(\lambda=4/3\). For the lower bound use the intact unit cone at 4, for the upper bound sum the unit counts plus at most one exit to a forced doubling ray from each earlier unit. A canonical smoothing is to give every edge at depth \(j\) weight \(w_j=t^j/j!\). Its limiting mean as \(t\to\infty\) is
\[
 (-5/18,-5/36,-5/18).
\]
Indeed set \(F(t)=\sum_j Z_j t^j/j!\). Bounding \(Z_j\) between constant multiples of \((\lambda\pm\epsilon)^j\) proves \(\log F(t)=\lambda t+o(t)\). The depth under weights \(w_j Z_j/F(t)\) satisfies \(j/t\to\lambda\) with exponentially small fixed-deviation tails. Apply the exponential Markov bound with moment generating function \(F(te^a)/F(t)\) and small positive and negative \(a\). The upper tail also has negligible first moment after scaling, by the same estimate with a slightly reduced exponent. Shifting indices gives
\[
 \frac{\sum w_j Z_{j+1}}{F(t)}=\mathbb E[j/t]\to\lambda,\qquad
 \frac{\sum_{j\ge1} w_j Z_{j-1}}{F(t)}=\mathbb E[t/(j+1)]\to1/\lambda .
\]
The multiplier of the basic curvature vector tends to \(\lambda+1-2/\lambda=5/6\).

**[P] Exact boundary of the raw-depth question.** Both the raw sphere and raw ball mean converge if and only if \(a_j=Z_{j+1}/Z_j\to4/3\). Indeed sphere convergence means \(a_j-2/a_{j-1}\to c\). With \(A=\limsup a_j,B=\liminf a_j\) in \([1,2]\) this gives \(A=c+2/B, B=c+2/A\). If unequal, \(AB=2\) and \(c=0\), forcing the geometric growth rate \(\sqrt2\) by multiplying consecutive ratios in pairs. Thus the ratios converge and their limit is forced by growth. Sphere convergence implies ball convergence by averaging. For the converse the last sphere occupies a uniformly positive fraction of the ball. To see this, let \(U_j\) count vertices prime to 3. For \(j\ge2\), each such vertex has at least two unit descendants at depth \(j+6\). Besides six doublings, choose one inverse odd step after \(i\in\{0,\ldots,5\}\) doublings with \(2^{i+1}x\equiv4\pmod9\), then finish with doublings. Such \(i\) exists since 2 has order six modulo 9. Hence \(U_{j+6}\ge2U_j\) and \(U_j\) is nondecreasing. Every nonunit follows a forced doubling ray after leaving a unit. Thus \(Z_j\le\sum_{i\le j}U_i=O(U_j)\) and \(\sum_{i\le j}Z_i=O(Z_j)\). Subtract consecutive weighted ball totals to recover sphere convergence. **[H]** The ratio limit itself is not established here. No single sampling convention is implicit in a mean on an infinite tree.

### Affine Cayley and modular graphs [P][C]

Use \(A(x)=x/2,B(x)=(qx+d)/2\) and their inverses. On the affine group over the rationals use the ordinary undirected Cayley graph. On \(\mathbb F_p\), \(p\nmid2qd\), let \(S_p\) be the simple orbit graph. Scaling by \(d\) reduces to \(d=1\). The Cayley girths are exactly 10 and 12 for \(q=3,5\) [prior art: [Dossier #48](./diophantine-geometry-and-affine-group.md) §164.3, Test 191, relator `AAbaBABaab`; `E2`]. An exhaustive certificate composes cyclically reduced words through length 12. For a current affine expression \((ax+b)/c\) and next letter \((hx+j)/r\), replace the triple by \((ha,hb+jc,rc)\). Count \(a=c,b=0\), skipping inverse neighbors also across the closing seam. A shortest reduced identity has no shorter repeated-vertex segment. The first positive counts are 20 and 48 respectively. Since the girth exceeds 5 and the graph is 4-regular, the degree-four matching formula applies with all cross distances equal to 3. Consequently every Cayley edge has
\[
 \boxed{K=(-1,-1/2,-1)}.
\]
In particular \(-1/2\) is the **half-lazy** value. The non-lazy coupling travels distance 2 on average.

**[P] All-prime classification.** An edge of \(S_p\) is exceptional in any of the three coordinates exactly when it touches a vertex of degree below four or belongs to a simple cycle of length 3, 4 or 5. All three coordinates then strictly increase. For a defect, comparison with the tree of the endpoint degrees gives the claim by identifying vertices and allowing shortcuts, which cannot raise transport cost. In the regular case the matching formula gives strict improvement in every coordinate iff some entry of \(D\) is below 3. A shared neighbor is a triangle, adjacency gives a square and a common neighbor gives a pentagon unless a shorter case already holds. Conversely a cycle of those lengths shortens a cross distance.

Here is an explicit residue parametrization, also covering small primes. For each of the four letters \(g\), take solutions of \(gx=x\), and for distinct letters \(g,h\) of \(gx=hx\). Take all incident edges there. For each reduced cyclic word of lengths 3 through 5, use the triple above and take
\[
 x=b/(c-a)\pmod p
\]
when the denominator is nonzero, every residue when both denominator and numerator vanish, and none otherwise. Keep its path edges only for distinct successive vertices up to the return (all vertices before return pairwise distinct). Take the union. This is an exact list without graph search, since a simple cycle lifts to a cyclically reduced letter sequence. It gives \(O_q(1)\) exceptional edges uniformly in \(p\), since no such word is a rational identity and the all-residue alternatives involve only finitely many primes. The same finite data and the local formula give each exceptional value. In the prime tables “defect” counts all edges at defective vertices, “remaining short” counts exceptional edges left over.

### Integer fusion, exact limiting curvatures [P][C]

Start with the interval path \(1,\ldots,N\) and add in-range doubling edges to obtain \(D_N^+\). In \(G_N^+\) add in-range odd shortcut edges. These graphs have degree at most five, since only one of an even halving or odd forward step applies. The limits of the means in the order \((0,1/2,{\rm LLY})\) are
\[
\begin{array}{c|ccc}
 D^+&-1/3&-5/48&-5/24\\
 3+,3-,3d5&-2381/3960&-1163/3960&-1163/1980\\
 5+&-634/1275&-1153/5100&-1153/2550 .
\end{array}
\]
In particular the equality between \(+1\) and \(+5\) holds in all three means. It does not posit equality of the underlying graphs.

**Proof and rational quadrature.** Anchor edges at \(x\) as path steps to the right, doublings or odd forward arrows. Duplications and loops affect only boundedly many anchor values, by distinct slopes or intercepts. Probe from the anchor with at most three steps from
\[
 x\pm1,\quad 2x,\quad x/2,\quad (qx+d)/2,\quad (2x-d)/q
\]
using only valid neighbors, omitting both odd operations for the bare graph. The last term is automatically odd if integral. This probe suffices for the cross distances by the formula above, including any common neighbor. Every affine expression produced has slope \(2^i q^j\), \(|i|,|j|\le3\), and constant term of magnitude below 50 by three substitutions. Take \(L=(2q)^3\), with \(q=3\) for the bare graph. The integrality tests are determined by \(x\bmod L\) since all denominators divide \(L\). Distinct slopes differ by at least \(1/L\), so for large \(x\) equalities are exactly affine identities. Only a bounded number of anchors fall near the lower or upper clip thresholds. In \(x/N\) the limiting interior cuts occur at \(h/L\) where \(h=2^a q^b\le L\), \(a,b\ge0\), by taking reciprocal slopes. Include 0 and 1.

For consecutive cut numerators \(l,h\) each residue \(r\) has asymptotic mass \((h-l)/L^2\) with count error \(O_q(1)\). Sample it exactly with \(U=10^6L,\ N=2UL,\ x=U(l+h)+r\), \(0\le r<L\). The distance from any threshold in the input label is at least \(U-L\), ample even after multiplying by the least slope \(1/L\). Sum the curvature of **all** anchored edges with these masses, then divide by the edge density \(3/2\) or \(3/2+1/q\), from counting anchors. This is the finite sum evaluated by the certificate. The error in any finite-size mean is \(O_q(1/N)\). Replacing curvature by any bin indicator gives the same rule for the entire limiting histogram.

### Carry-free fusion has a nonconstant continuous profile [P][C]

With masks in ordinary integer order, use \(H(x)=x\mathbin{\rm xor}\lfloor x/2\rfloor\) on odd inputs and insert the inverse neighbor \(H^{-1}x\) precisely when odd. The inverse computes running XORs from the top. For each dyadic mantissa \(1\le s\le2\), the mean at \(N=s2^J-1\) converges to a rational vector \(P(s)\). There is a unique continuous extension, \(P(1)=P(2)\), and the convergence is uniform in real \(s\) with floor rounding. Each coordinate has a nondegenerate interval of cluster points. In particular, no single limiting mean exists. The non-lazy cluster interval even contains the common integer tripling value.

**Proof.** The leading bit of \(H^{\pm1}\) stays fixed and the bit just below it flips. Thus gray edges within full high shells are distinct from doubling edges and path duplicates occur at most at a half boundary. Reverse gray collisions imply \(H^2x=x\), hence \(x<4\). In the full cutoff \(s=1\) the edge density is 2, and at \(s=3/2\) it is \(11/6\) since the partial top shell contains no gray edges. Changes to \(O(J)\) boundary edges do not affect these limits.

Here are the exact cylinder rules used to compute the limits. Condition on a high shell and a fixed number of top bits of the anchor. For large shells every probed label in a three-step neighborhood has top bits obtained by shifting its leading position by \(i\), the net number of doublings minus halvings, and applying the signed power \(H^j\) given by the net number of forward gray moves. Use enough top bits to decide the dyadic cutoff. Unit steps preserve this high data except for carries, handled below. All shells at least four positions below the top need no clipping, since the probe changes shell by at most three. Bounded shells have vanishing mass.

At precision \(m\ge5\) use the unique decomposition
\[
 x=r\mathbin{\rm xor} H^3(2^{m+3}E),\qquad 0\le r<2^{m+3}.
\]
Indeed the upper bits starting at position \(m+3\) determine \(E\) triangularly, then the lower bits determine \(r\). In large shells with prescribed top bits, \(r\) is uniform and independent of the free bits of \(E\). At the next precision the two equally weighted children have representatives \(r\) and \(r\mathbin{\rm xor}H^3(2^{m+3})\).

Run the probe on the small integer \(r\) with the separate high clipping test. At net exponents \((i,j)\), the actual label has form
\[
 y\mathbin{\rm xor} H^{3+j}(2^{m+3+i}E),
\]
where \(y\) is the small computed label. The second term has at least \(m+i-j\) low zero bits. This relation is preserved because shifts commute on these high terms, \(H\) and its inverse are XOR-linear, and \(3+j\ge0\). At each vertex whose neighbors are needed, discard the cylinder as unresolved if the low \(m+i-j\) bits of \(y\) are all zero or all one. Otherwise unit steps do not carry or borrow beyond that block. Thus even oddness of the *inverse* gray neighbor is tested correctly. For fixed \(m\), all computed low labels are bounded independently of the shell, justifying the top-bit rule.

Two labels with the same exponents agree iff their small labels agree. With different \(i\) they have different shells. With equal \(i\) and distinct \(j\), an accidental equality is negligible. Indeed the difference of the two powers of \(H=1+R\), \(R\) right shift, is a nonzero polynomial in \(R\). Factor out the lowest right shift. The remaining polynomial has constant term 1 and is invertible on finite masks, so the original operator has bounded kernel size independent of the shell. Prescribing a difference therefore gives vanishing probability. All these probes have bounded length and there are finitely many at each precision.

The unresolved mass tends to zero. Up to the first failure, a probe of length at most two is an injective partial map of the actual labels. For each word, the failed image is confined to at most two residue classes modulo \(2^{m+i-j}\) in a range of length \(O(2^J)\), giving \(O(2^{-m})\) limiting mass after summing the fixed word list. This proves convergence of the normalized edge counts and bin counts by arbitrarily accurate cylinder approximations. The degree bound and locality imply that increasing \(N\) by 1 alters only a bounded number of edge contributions, within two steps of the inserted vertex or incident to a changed endpoint. Thus the means vary by \(O(1/N)\) per increment. Finite dyadic nets give the asserted continuous profile and uniform convergence, and the intermediate value theorem gives every intermediate subsequential value.

For rationality, each bin predicate on a labelled edge and cutoff is recognized by a finite automaton on equally padded binary strings. Addition of one, doubling, and the adjacent-bit XOR relation use bounded memory. Reverse the reading direction if necessary by reversing transitions, exchanging initial and final states and taking the subset automaton. Boolean combinations and projection of auxiliaries use products and subset determinization. This suffices since neighborhood lists and all equalities or adjacencies in the rule have bounded size, and every witness lies in the box. Use ordered endpoints \(u<v\) to count once. The strings for a fixed dyadic cutoff \(s2^J-1\) consist of a fixed prefix followed by ones. Counting accepted endpoint pairs by transition matrices therefore gives a rational generating function for the normalized bin counts with divisor \(2^J\). If its coefficients converge, their limit is the value after multiplying by \(1-z\) and taking \(z\uparrow1\) by the geometric series and a tail bound. This is rational by cancellation. Dividing by the positive total edge density proves the claim.

**[C] Separation.** For \(s=1,3/2\), take the shell index relative to \(J\) in \(\{\le-4,-3,-2,-1,0\}\). For each second bit the masses in units of \(1/16\) or \(1/24\) are respectively \(1,1,2,4,8\), omitting shell 0 except for bit 0 at \(s=3/2\). Starting at \(m=5\), refine only unresolved cylinders through \(m=24\). Charge every missing edge either extremal bound \(\pm2\), using the known edge density. The terminal table gives disjoint rational intervals for each coordinate. In the first coordinate the two enclosures lie strictly on opposite sides of \(-2381/3960\).

### Reading the graph certificates [C]

The word counts are by length 1 through 12. In all histogram rows the three pipe-delimited fields are in order \(0,1/2,{\rm LLY}\). Each pair \(h:c\) means exactly \(c\) edges of curvature \(h/120\), since the degrees are at most five and their common multiple is 60. Empty fields have no edges. Each \(S\) row uses \(d=1\), covering every allowed offset by scaling. The clipping transcript selects powers of two from 8 through 2048 plus five additional carry-free cutoffs. The full separate table contains **every** \(N=1,\ldots,2048\) for each of the six families. It is regenerated by inserting each final edge at the larger endpoint, reevaluating only at labels within two steps of either endpoint in the final graph, and accumulating histogram differences. These are all possible change points by the distance rule. Degree-four pairs are cross-checked by both the dual and matching formulas. The rational means and cylinder enclosures are already in curvature units.

**[P][C] Independent primal check.** Rebuild 42 clippings and nine modular graphs from the forward arrows, find all distances by breadth-first search, and solve the bipartite transport problem directly in units of 1/600 at idleness 0, 1/2 and 9/10. At 9/10 the line for \(k=1\) must win since each trial expectation is at most 3 and \(C_1\ge-1\). Multiply that curvature by ten for LLY. [R: Bourne–Cushing–Liu–Münch–Peyerimhoff 2018: the idleness function is linear on \([1/(\max(d_u,d_v)+1),1]\), so \(\kappa_{\rm LLY}=10\kappa_{9/10}=2\kappa_{1/2}\) on every edge here, as all tables show (`M3`).] The primal routine augments along a shortest source-to-sink path with reverse arcs for existing flow. Initially there is no negative cycle. At each augmentation, shortest-path distances make every reachable residual arc have nonnegative reduced cost and every new reverse arc have reduced cost zero. No new reachability is created, so no negative cycle appears. A lower-cost flow of the same value would yield a negative cycle in the residual graph by decomposing the difference into cycles. This proves optimality and supplies a check independent of the local maximization code.

## 180.2 · Displacements and the transport threshold

### Empirical transport on the interval [P]

For \(N=2^t\), define \(C_j^j=N^{-1}\sum_{x<N}|x/N-F_t(x)/N|^j\) for \(j=1,2\). These are costs of the prescribed graph coupling. Unconstrained optimal transport of the two equal marginals costs zero. Replacing \(N\) by \(N-1\) in the coordinates changes each root cost by at most \(1/N\).

Here is a direct quantitative proof for all five maps using only the high affine transition [R: C167 for the earlier permuton problem; [Dossier #49](./permuton-braids-and-free-prob-connes.md) Theorem 167.1 already gives the same rate \(D_t\ll(1+\log t)t^{-1/4}\) for the four integer maps, `E2`]. Choose integers \(1\le l<r<t\), \(s=t-r,\ h=r-l\ge3\), and put
\[
 B_0=\begin{cases}
 (2+r)\sqrt{2/\sqrt{s+1}+2^{2-h}}&\text{integers},\\
 l\sqrt{2/\sqrt{s+1}+1/h}&\text{CF1}.
 \end{cases}
\]
Then
\[
 |C_1-1/3|\le 2B_0+4\,2^{-l},\qquad
 |C_2^2-1/6|\le 2B_0+8\,2^{-l}.
\]
Thus \(C_2\to1/\sqrt6\) with root error at most \(\sqrt6\) times the displayed bound. With \(l=\lceil\log_2(t)/4\rceil\), choose \(r=4l+3\) for integers and \(r=\lfloor\sqrt t\rfloor\) for CF1 once admissible. Both rates are \(O((1+\log t)t^{-1/4})\).

**Proof.** In the split \(a,b\), replace both coordinates by their top \(l\) digits. They are the tops of \(b\) and \(F_r(c_a+u_a b)\). Each is marginally uniform on the \(l\)-grid. For any two threshold indicators \(f,g\) of those top digits consider their covariance, with \(g\) already composed with \(F_r\). Use normalized Fourier coefficients on the additive group of the \(r\)-digit ring. For each input character \(\xi\ne0\), orthogonality over uniform \(b\) leaves a coefficient of \(g\) at a frequency obtained from \(-\xi\) by the dual action of \(Q^{-K_s(a)}\), times a phase of modulus one. No independence of \(c_a\) from \(K_s(a)\) is required.

The input indicator is an initial or final interval of complete \(2^h\)-blocks. Every surviving nonconstant frequency has conductor exponent \(j>h\), meaning the smallest \(j\) for which it kills the ideal of multiples of \(\pi^j\), where \(\pi=2\) or \(z\). Indeed averaging over the low block kills all nontrivial characters of conductor at most \(h\). Its orbit length under the dual multiplier is the order of \(Q\) modulo \(\pi^j\), since the image of multiplication by \(Q^m-1\) is the ideal of its valuation. For integers the order is \(2^{j-2}\) for \(j\ge3\) and \(Q=3,5\), by checking the square modulo 16 and then squaring to increase valuation by one at each step. For CF1 the order is \(2^{\lceil\log_2 j\rceil}\) by Frobenius and the first nonzero term for an odd exponent.

The distribution of \(K_s\) is fair binomial. Its probability in one residue modulo \(D\) is at most \(1/D+2/\sqrt{s+1}\). Partition its histogram into consecutive \(D\)-blocks padded with zeros, and bound the excess over each block average by the variation on that block. Total variation of the sequence is twice the maximum atom. That atom is at most \(1/\sqrt{s+1}\) by induction using consecutive even central coefficients and the intervening odd row. Cauchy–Schwarz and Parseval therefore bound the averaged absolute coefficient of \(g\) by the indicated square root in \(B_0\). For integers the nonconstant Fourier \(\ell^1\) norm of \(f\) is at most \(2+r\), by the geometric sum bound \(1/(2\min(k,2^r-k))\) at frequency \(k\). For CF1 decompose the interval into at most \(l\) prefix cylinders for a proper interval starting at zero, passing to the complement for a final interval. Each cylinder is an affine subspace indicator of Fourier norm one. Thus every such covariance has magnitude at most \(B_0\).

For the absolute difference use \(x+y-2\min(x,y)\), and for the square use \(x^2+y^2-2xy\). Integrating the common-threshold indicators for the minimum and two thresholds for the product costs at most \(2B_0\) relative to the product grid. Rounding each of the two couplings costs at most \(2\cdot 2^{-l}\) for the first loss and \(4\cdot 2^{-l}\) for the second. The independent continuous integrals are \(1/3,1/6\), by integrating over the two triangles of the unit square. This proves the estimates.

### The adic fixed tree and the corrected displacement [P][C]

[Prior art, `E2`: [Dossier #28](./conway-frontier-and-tree-automorphism.md) §122.3 (fixed-count table, Theorem K, Theorem N) and [Dossier #34](./peak-extremes-and-parity-dynamics.md) §6 (isometry and fixed-count recursion). The counts below agree with Dossier #28 through \(n=20\).]

On \(\mathbb Z_2\) use Haar probability and \(|2|_2=1/2\). For CF1 use the identical digit metric on \(\mathbb F_2[[z]]\). Write \(V=\operatorname{ord}_\pi(x-\Phi(x))\) with \(\infty\) allowed, \(a=2^{-p}\), \(p>0\), and \(\pi=2\) or \(z\). If \(N_k\) counts fixed codes of length \(k\), then \(\Pr(V\ge k)=2^{-k}N_k\). Summing \(1-a^V=(1-a)\sum_{k=1}^V a^{k-1}\) gives
\[
 \boxed{\displaystyle D_p^{(2)}=1-(1-a)\sum_{k\ge1} a^{k-1}2^{-k}N_k
       =1-(2^p-1)\sum_{k\ge1}2^{-(p+1)k}N_k.}
\]
The proposed second coefficient \(1-2^{-p}\) misses a factor \(2^p\). The identity map would give \(1-a\) instead of zero with that coefficient. All five maps have \(V\ge1\). With \(H_n\) the expression stopped at \(n\), the rigorous enclosure is
\([H_n-a^n2^{-n}N_n,H_n]\), by monotonicity of the survival probabilities. The certificate rounds outward at scale \(2^{80}\) using \(n=64\).

**Fixed-code recursion.** Keep \(x<2^k\) with \(F_k(x)=x\) and its pair \(c=T^k x,\ u=Q^{K_k(x)}\). For a new digit \(b\) the next parity equals \(c+b\bmod\pi\), so both children survive exactly when \(c\) is even, otherwise neither does. Surviving states become \((T(c+ub),uQ^b)\). Start at \((0,1)\). This is exhaustive at every depth. The first twelve levels are also checked by scanning every input.

**Classification by map.** Since \(\Phi(\pi x)=\pi\Phi(x)\), any nonzero fixed point reduces to an odd one. For \(3-,5+\), the odd ancestor 1 has odd carry \((q+d)/2\) and dies before depth two. In particular \(-1\) under \(5+\) has first two parities \(1,0\), since \(T(-1)=-2\). The CF1 ancestor also has odd carry, \(T(1)=1\). For all three only zero survives forever (the second length-\(k\) fixed code is the shifted prefix \(2^{k-1}\), `M11`), \(N_k=2\) for \(k\ge1\), and \(D_p^{(2)}=a/(2-a)\). For \(3d5\) the odd fixed representatives at depths one through four are
\[
 \{1\},\quad\{1,3\},\quad\{1,5\},\quad\{5,13\}.
\]
Both last carries are odd. Hence again only zero survives, \(N_k=2\min(k,4)\), and \(D_p^{(2)}=1-(1-a)(1-(a/2)^4)/(1-a/2)^2\).

For \(3+\) the fixed set is infinite. In addition to zero, all \(-2^j\) and \(2^j/3\) for \(j\ge0\) are fixed. Indeed \(T(-1)=-1\), and \(T(1/3)=1\) has ensuing orbit \(1,2,1,2,\ldots\), giving code \(1+2/(1-4)=1/3\). The fixed set is closed, of Haar measure zero and has upper box dimension at most \(\log_2(6)/3<1\). At a surviving node with odd \(K\) the two new carries \(c/2,(3(c+u)+1)/2\) differ by an odd number since \(u\equiv3\bmod4\). Hence at most two grandchildren survive. At even \(K\) one child has odd count and the other has even count, giving at most six great-grandchildren. Thus \(N_{k+3}\le6N_k\) and the dimension claim follows by cylinder covering. This self-contained bound is weaker than [Dossier #28](./conway-frontier-and-tree-automorphism.md) Theorem N, which gives upper box and Hausdorff dimension **zero** (`E2`). [H] Exhaustiveness of the two nonzero families is not assumed. [C] The level-64 count is 3854, counting finite prefixes only.

**[P][C] Selected values.** For the pair \((D_1^{(2)},D_2^{(2)})\), the rules \(3-,5+,\mathrm{CF1}\) give \((1/3,1/7)\) and \(3d5\) gives \((11/96,37/1792)\). For \(3+\) the pair lies in
\[
 10^{-14}\big([9337550350618,9337550350619]\times[1825061502162,1825061502163]\big).
\]
The appendix retains the narrower dyadic enclosures.

**[P] Baselines.** For a uniform random permutation of the \(2^n\) leaves, a uniform input and its image are independent after averaging over permutations. The limiting expected cost is \(1-(1-a)\sum_{k\ge1}a^{k-1}2^{-k}=1/(2-a)\). The same holds for a random rooted-tree automorphism with independent fair swaps. Conditioning the root digit to agree gives \(a/(2-a)\) since the remaining digits for a fixed input are uniform. Three rules exactly match this latter baseline, \(3d5\) lies strictly below it and \(3+\) lies strictly lower still by the first four counts and monotonicity of \(N_k\) from the doubling identity. All lie below the unrestricted baseline. The optimal coupling of Haar measure to itself costs zero.

### Exact contraction and critical failure for affine transport [P]

[Prior art, `E2`: the stationary law, uniqueness, \(m\), its root, the moment range below \(\kappa\), \(\kappa=1\) at fair tripling and the \(\mathbb Q_3\)/\(\mathbb Z_5\) remarks are [Dossier #54](./furstenberg-chaos-and-rcwa-groupoids.md) §175.1 (with [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) Theorem 7.1); the snowflake coefficient for \(r\le1\) is [Dossier #36](./optimal-transport-and-continued-fractions.md) §139. New: the coefficient for \(r>1\), strict failure at \(r=\kappa\), and a single law attaining the rate.]

Let \(b\) be the bias for branch 1, \(0<b<1\). A fresh pair \((A,B)\) equals \((1/2,0)\) or \((q/2,d/2)\) with probabilities \(1-b,b\). Let \(\mathcal T\) send a law to the law of \(AX+B\) with independent \(X\). Use the convention
\[
 W_r(\mu,\nu)=\big(\inf_{\text{couplings}}\mathbb E|X-Y|^r\big)^{1/r},\quad
 m(r)=\mathbb EA^r=(1-b+bq^r)2^{-r}.
\]
For \(0<r<1\) the genuine metric is \(W_r^r\), transport for the snowflake distance. All rates for the cost itself are the \(r\)-th powers of the rates for this root convention. Allow infinite costs. Assume \(q=3,5\), \(d\ne0\).

**Real stationary law.** For \(b<\log_q2\), the product \(P_n=A_1\cdots A_n\) decays exponentially almost surely. Indeed the success count \(K_n/n\to b\) since the exponential Markov bounds obtained from \((1-b+be^t)^n\) are summable for either fixed deviation (choose \(t\) small of the appropriate sign). Thus
\[
 X_*=\sum_{j\ge1} P_{j-1}B_j,\qquad P_0=1,
\]
converges absolutely. Splitting the first summand proves stationarity. Reversing independent pairs in a finite iteration shows convergence in distribution from every initial law, since the initial term \(P_n X\) tends to zero in probability. This proves uniqueness. Strict convexity of \(m\), \(m(0)=1,\ m'(0)=b\log q-\log2<0\) (natural logs here) and growth at infinity give exactly one positive root \(m(\kappa)=1\).

**Necessary and sufficient moments.** For \(0<r<\kappa\), subadditivity of the \(r\)-power for \(r\le1\), or the \(L^r\) triangle inequality for \(r\ge1\), bounds the stationary moment by a convergent geometric series (respectively in \(m(r)\) or \(m(r)^{1/r}\)). Conversely all summands have the same sign, so the stationary identity, if that moment is finite, implies
\[
 \mathbb E|X_*|^r=\mathbb E|AX_*'+B|^r
 >m(r)\mathbb E|X_*|^r
\]
using independence and strict increase on the event \(B\ne0\). This excludes equality at the critical point without any tail theorem. Starting from any finite-\(r\)-moment law, the iterates at finite times still have that moment. Their distance to the stationary law is infinite when \(r\ge\kappa\), by \(|y|^r\le\max(1,2^{r-1})(|x|^r+|x-y|^r)\).

**Sharpness.** For \(r<\kappa\) synchronous coupling gives
\[
 W_r(\mathcal T^n\mu,\nu_{\mathbb R})\le m(r)^{n/r}W_r(\mu,\nu_{\mathbb R}).
\]
This is also the two-input inequality with \(\nu_{\mathbb R}\) replaced on the two sides by \(\mathcal T^n\nu,\nu\). At fixed \(n\), take \(\mu=\delta_R\) and let \(R\to\infty\). Dividing coordinates by \(R\), the initial pair converges to \((\delta_1,\delta_0)\) in the respective transport topology, the terminal pair to \((\mathcal L(P_n),\delta_0)\), by coupling and the finite moments of the translation sum and stationary variable. The limiting ratio is \(m(r)^{n/r}\), proving exact optimality even against the stationary target. The triangle inequality used here follows by gluing two couplings conditionally on their middle variable and applying the ordinary \(L^r\) inequality or subadditivity for the cost. The same dilation with two point masses shows that the global two-input coefficient remains \(m(r)^{n/r}\) even above threshold.

There is even a single initial law realizing the sharp **exponential** rate for each \(r<\kappa\). Give a nonnegative \(R\) density proportional to \(x^{-1-r}(\log x)^{-2}\) for \(x\ge e\), and start with the sign of \(d\) times \(R\). Write \(Y_n\) for the resulting iterate and \(Z\) for a stationary comparison variable. On \(R\ge\exp(n^2)\), \(|Y_n|\ge P_n R\ge H_n=2^{-n}\exp(n^2)\), hence
\[
 \mathbb E[|Y_n|^r{\bf1}_{|Y_n|\ge H_n}]\ \ge\ c\,m(r)^n/n^2.
\]
In any coupling the part of this moment where \(|Z|\ge |Y_n|/2\) is at most \(2^r\mathbb E[|Z|^r{\bf1}_{|Z|\ge H_n/2}]\), superexponentially small by any moment strictly between \(r\) and \(\kappa\). On the remainder the cost is at least \(2^{-r}|Y_n|^r\). This proves the matching \(n\)-th root lower bound. A universal pointwise equality for each starting law would fail, for example for the stationary law itself.

For fair tripling \(m(1)=1\), so \(\kappa=1\) and \(W_1(\delta_0,\nu_{\mathbb R})=\infty\). Every \(0<r<1\) contracts in the stated convention. For fair quintupling the negative-drift hypothesis fails. Fair real tripling has multiplier of mean one, while the affine translation contributes \(d/4\) to the conditional mean increment. Martingale criticality here refers to the multiplicative product.

**3-adic comparison.** For \(q=3\) all biases \(0<b<1\) give \(|P_n|_3=3^{-K_n}\to0\) almost surely. The same series converges in \(\mathbb Z_3\) for integral \(d\) since the terms tend to zero, and the same argument proves uniqueness. Synchronous coupling yields \(W_1\) contraction by \((1-b+b/3)^n\), sharp for the two-input coefficient even on \(\mathbb Z_3\). Indeed at fixed \(n\) let \(S\) be the finite set of images of 0. Start the other law at \(3^L\) with \(3^{-L}\) smaller than every positive distance between distinct elements of \(S\). Each image has its same-word center in \(S\) as its unique closest point, at distance \(3^{-L-K_n}\). Thus no coupling can improve the synchronous cost. For sharpness on the full field one can send \(|x|_3\to\infty\) at fixed \(n\) against the stationary law, since the shifts stay integral. On the compact ring the same-word coupling need not be optimal for arbitrary initial points. In particular the uniform exponential upper bound applies to \(\nu_n=\mathcal T^n\delta_0\). For \(q=5\) the 3-adic linear parts are both units and this reasoning instead gives contraction over \(\mathbb Z_5\).

## Theorem M audit

**[R: project methodology ([`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md), [`docs/STATUS.md`](../../docs/STATUS.md)), filter Tests 53, 59, 64, 76, 93, 133, 138, 153 (Test 97 is a control, not a filter row), the F11 row from Test 108 / [Dossier #10](./nilsequence-disjointness-and-haar-escape.md), and [Dossier #21](./rotating-local-limit-and-fusion-graphs.md) §12 and [Dossier #22](./higher-degree-number-fields-and-quantum-trees.md) §15.3 for the row conventions (`E4`).] [P]** The rule applied here is model-relative. A uniform implication is refuted by one object in its domain satisfying its premises and violating its conclusion. This does not disprove a narrower implication using genuinely new premises.

| Filter | 179 · quantum | 180 · transport |
|---|---|---|
| F0 · piecewise affine scope | Isometric coding even holds for the minus control with positive cycles. | An affine random system and deterministic parity selection have different trajectories. |
| F1 · closed local data | Scaling by a unit exactly intertwines the modular channels. The adic permutation admits negative inputs. | A sign reflection preserves rates. Positive dilation preserves the real contraction coefficient. |
| F2 · finite or sparse edits | Move the swapped pair or the ray past any finite test. Haar-a.e. agreement does not guarantee congruence descent. | Bounded-radius mean changes vanish with the edit density. The high cycle and escaping ray remain. |
| F3 · bounded offsets | A bounded alphabet of offsets can encode a choice at every visited odd site. Fixed-\(d\) unitary formulas have no such guarantee. | The \(1,7\) rule enforces growth on the ray despite the two unchanged slopes. |
| F4 · exceptional sets | A length-\(n\) prescribed product enters the average with weight \(2^{-n}\). A specified periodic sequence is Haar-null. | Neither empirical coupling convergence nor a stationary moment controls all prescribed orbits. |
| F5a · rational words | A periodic shortcut word with \(k\) ones and length \(n\) gives an affine rational fixed point with denominator dividing \(2^n-q^k\). The denominator is odd, so an adic branch solution is automatic by back substitution. | Word drift identities still apply on such rational solutions. The positive integral lift is the missing test. |
| F5b · bounded complexity | The cut formulas are uniform, but a finite rank or magic table imposes no bound on the period to check. | Solving every local transport problem does not bound the length of a deterministic circuit. |
| F6 · equivalence | The commutant counts orbits of the modular affine **group**, losing the forced selector. An exact projector onto all missing integer components would require the unresolved information. | First-hit time would be a unit descent potential. Its finiteness on every positive start is exactly the issue. |
| F7 · termwise spectral test | The Pauli matrix has norm-one columns. Fourth moments average those columns, and modular gaps discard even the nondecaying phases. | Fourier cancellation is averaged over the low prefix. No termwise control at a fixed arithmetic target follows. |
| F8 · entropy and capacity | Even volume-law entanglement coexists with product output for every basis input. Quintupling forces a separate projection estimate. | Fair quintupling lacks the negative real drift, yet a changed bias restores contraction and leaves its deterministic cycles intact. |
| F9 · unseen lifts | The constant \(D\) control fixes all prescribed finite parity matrices and modular channel experiments. | It fixes finite permutation costs. Its dilation changes absolute real scale without changing the contraction exponent. |
| F10 · switched attachments | Modulus data and trace aggregates omit the attachment of the exceptional integer branch. The argument asserts no equality of complete marked graphs. | A remote ray changes the fate of starts entering it. A vanishing perturbation of curvature frequencies can miss that change. |
| F11 · finite Haar registers | A parity permutation does not recover an arbitrary offset history. No finite joint Haar table realizing the edited ray has been assumed. | The stationary coupling uses fresh random bits, not a deterministic register construction. |
| F11-NF · norm analogues | Local norm data alone omit the positive ordered embedding. The finite Gram argument only needs a chain of residue ideals. | The real proof uses order and a constant sign. It makes no implication for arbitrary norm-\((2,3)\) rings. |
| F12-GGT · affine geometry | The group forgets branch admissibility and simultaneous denominator cancellation. The commutator argument even works for the cyclic controls. | Cayley curvature is identical in the two multipliers here. It cannot select the integer lift among rational affine returns. |
| F-REC · repeated records | The same affine product drives all modular images and repeated period tests. The block copies in the channel are exact repeats. | The two coordinates in one graph coupling are dependent. The proof bounds their covariance instead of multiplying marginal probabilities. |
| F-LOC · local limits | Increasing the register width in an aggregate statistic does not mark a fixed escaping trajectory. | A radius-two transport calculation is exact locally. Mean convergence remains compatible with remote changes of component structure. |

### Red-team conclusions

**[P][C]** The false implications are isolated by concrete checks. Affine labels can be dependent, the identity and the uniform projector are always fixed, and the eigenvalue \(-1\) can occur even at index one. The non-lazy Cayley claim fails on every edge. In the fixed-code calculation both the coefficient of the survival series and the odd \(5+\) ancestor matter. In the affine system the nonzero additive term forces strict failure at equality of the multiplicative moment. The clipped graphs use simple edges while the directed kernel retains both choices even when they agree. None of these replacements establishes a global contradiction.

**[H] Remaining limits.** The full intermediate-cut quintuple entropy constants are not proved here. The CF1 collision constant is specified by a convergent pressure formula. An elementary evaluation of that constant remains separate. A raw sphere mean for the inverse tree would need additional control beyond its established growth exponent. No implication from either engine to the absence of cycles or divergence survives Gate 0.

**[R: scope and prior work, corrected `E2`, `E4`.]** C112 ([Dossier #22](./higher-degree-number-fields-and-quantum-trees.md)) studied quantum walks on \(G_p\) and inverse trees. C161 ([Dossier #47](./info-geometry-and-tree-groups.md) §161.3) used the Bakry–Émery \(\Gamma_2\) curvature of the **symmetrized** adjoint \(Q=P^*P\) (value \(-1/2\), again a half-lazy coincidence), not a directed Ollivier operator. C162 (Dossier #47) studied tree-automorphism groups and the \(\operatorname{Aff}(\mathbb F_p)\) Plancherel and sector mixing, including the singular values reused in §179.4. C167–168 ([Dossier #49](./permuton-braids-and-free-prob-connes.md)) treated permutons, braids and the affine girth. C170 and C171 ([Dossiers #51](./holomorphic-dynamics-and-boolean-coding.md) and [#52](./extremal-graphs-and-optimal-stopping-hjb.md)) studied Boolean codes, graph codes of \(G_N^+\) and \(S_p\), and chromatic and Tutte statistics. C175–176 ([Dossier #54](./furstenberg-chaos-and-rcwa-groupoids.md)) treated real stationary laws, graph rigidity and a reversible extension. Further overlaps are listed in the prior-art crosswalk at the top: Dossiers #28, #33, #34, #36, #48 and #55. The objects new here are a normalized operator vector, its Pauli coefficients, simultaneous conjugation on matrix units, graph-distance transport on the simple graphs, a fixed-code displacement and a biased affine transport operator above order one.

## Replay and certificate appendix

**[C] Replay (`E1`).** The verification bundle is self-locating: the entry point resolves its own directory, takes the repository root as its only argument (read only for the frozen statement), locates the manuscript relative to the bundle, and keeps all temporaries in a fresh subdirectory of the bundle. Run from the bundle directory

```sh
(ulimit -v 240000 && timeout 12s ./replay.sh <repo-root>)
```

The script verifies SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` on `Collatz/Statement.lean` and checks `SHA256SUMS`. It compiles the three C11 programs with `-O3 -Wall -Wextra -pedantic`, runs the Python standard-library calculations with assertions, compares every regenerated certificate with its stored bytes and reconstructs the entire Stage-1 manuscript for byte comparison. Only integer, bit and rational arithmetic enter the certificates. The endpoint proposals in `gaps.seeds` are untrusted search hints. Each interval is proved anew from path counts, and a wrong hint fails closed (`M1`). The Stage-1 driver used absolute paths, so a relocated copy with a tampered source still passed by verifying the original location. The path-free driver detects source, certificate, table, prose and output-changing script tampering in relocated copies (referee-verified). A manifest-consistent edit that only weakens an assertion without changing any output is not detectable by any self-replay; the independent Stage-2 recomputation is the defence (`M2`).

### Table guide [C]

- The control rows give the shortcut period and number of odd steps. CF offsets are coefficient masks. The ray line counts actual offset changes and gives the final bit length.
- Fixed counts are exhaustive for every length from 1 through 64. Each pair of scaled displacement bounds is a closed interval divided by \(2^{80}\).
- At each \(t=1,\ldots,12\), read cuts \(s=0,\ldots,t\) left to right. An entry `classes:rank:purity` contains the number of affine labels, exact operator Schmidt rank and \(\mathcal P=2^{-S_2^{\rm op}}\). Empirical cost numerators use denominators \(2^{2t}\) for \(C_1\) and \(2^{3t}\) for \(C_2^2\). The first cube table gives \(2^{4t-M_2}\).
- Each modular row lists \(q,p,1+\tau,e\) and four gap intervals \(g,g_Q,g_L,g_{QL}\). An entry `l+w` denotes \([l,l+w]\cdot10^{-12}\). The peripheral phases are all \(e\)-th roots, with multiplicities given in §179.4. The full peripheral dimension follows as \(1+(\mathrm{fix}-1)e\). The \(q=5,p=5\) pair is excluded by the unit hypothesis. For offset 5 also omit \(p=5\).
- The second cube table gives worst-case counts over every admissible affine input change, followed by an attaining intercept and slope. The independent Pauli check sums the transfer formula directly. The channel check expands all affine products through length eight. A product with \(f\) fixed points contributes \(f^2\) to the matrix-unit trace before dividing by \(2^n\). The same trace is computed from the diagonal, its nonconstant copies and the difference walk, where a product of slope one fixes all \(p-1\) nonzero differences. The ramified check tests column separation and valuation increase within every Kraus interval.
- All graph coordinates use the legend in the graph section. `curv.full` contains the 12,288 full histogram rows. Its digest is part of the reproduced appendix. The manuscript includes all prime rows, selected clippings and the full limit calculations.

### Controls, fixed codes, operator spectrum and costs [C]

```text
Gate 0   q d start shortcut-period odds
3 1 1 2 1
3 -1 5 3 2
3 -1 17 11 7
3 5 187 27 17
5 1 13 7 3
5 1 17 7 3
CF 1 1 1 1
CF 13 1 3 2
CF 31 1 4 3
CF 35 1 5 1
swap 7794675399098148897086319107820176104831640229205 10392900532130865196115092143760234806442186972273
ray 256  edits,digits2 123 313
lift 6050673727171219019404410881
k  fixed 3+ 3- 3d5 5+ CF1
1 2 2 2 2 2
2 4 2 4 2 2
3 6 2 6 2 2
4 10 2 8 2 2
5 16 2 8 2 2
6 22 2 8 2 2
7 30 2 8 2 2
8 44 2 8 2 2
9 58 2 8 2 2
10 68 2 8 2 2
11 80 2 8 2 2
12 96 2 8 2 2
13 122 2 8 2 2
14 144 2 8 2 2
15 162 2 8 2 2
16 182 2 8 2 2
17 200 2 8 2 2
18 212 2 8 2 2
19 228 2 8 2 2
20 254 2 8 2 2
21 286 2 8 2 2
22 324 2 8 2 2
23 360 2 8 2 2
24 398 2 8 2 2
25 434 2 8 2 2
26 470 2 8 2 2
27 520 2 8 2 2
28 580 2 8 2 2
29 642 2 8 2 2
30 692 2 8 2 2
31 744 2 8 2 2
32 798 2 8 2 2
33 854 2 8 2 2
34 908 2 8 2 2
35 962 2 8 2 2
36 1016 2 8 2 2
37 1084 2 8 2 2
38 1152 2 8 2 2
39 1236 2 8 2 2
40 1328 2 8 2 2
41 1408 2 8 2 2
42 1490 2 8 2 2
43 1586 2 8 2 2
44 1692 2 8 2 2
45 1808 2 8 2 2
46 1898 2 8 2 2
47 1980 2 8 2 2
48 2072 2 8 2 2
49 2174 2 8 2 2
50 2282 2 8 2 2
51 2398 2 8 2 2
52 2520 2 8 2 2
53 2644 2 8 2 2
54 2768 2 8 2 2
55 2882 2 8 2 2
56 3010 2 8 2 2
57 3128 2 8 2 2
58 3222 2 8 2 2
59 3314 2 8 2 2
60 3414 2 8 2 2
61 3520 2 8 2 2
62 3632 2 8 2 2
63 3742 2 8 2 2
64 3854 2 8 2 2
map p D*2^80 lower upper
3+ 1 112884057108141989383841 112884057108141989383842
3+ 2 22063639723491061782957 22063639723491061782958
3- 1 402975273204876391568725 402975273204876391568726
3- 2 172703688516375596386596 172703688516375596386597
3d5 1 138522750164176259601749 138522750164176259601750
3d5 2 24961079980882410415250 24961079980882410415251
5+ 1 402975273204876391568725 402975273204876391568726
5+ 2 172703688516375596386596 172703688516375596386597
CF1 1 402975273204876391568725 402975273204876391568726
CF1 2 172703688516375596386596 172703688516375596386597
map t  first xor failure u v F(u) F(v) F(u^v)
3+ 3 1 2 5 2 3
3- 4 1 2 15 14 9
3d5 3 1 2 1 2 7
5+ 3 1 2 3 6 1
CF1 3 1 2 7 6 5
map t   s=0..t: classes:rank:purity
3+ 1 1:1:1 1:1:1
3+ 2 1:1:1 1:1:1 1:1:1
3+ 3 1:1:1 2:2:5/8 2:2:5/8 1:1:1
3+ 4 1:1:1 2:2:17/32 3:3:7/16 2:2:25/32 1:1:1
3+ 5 1:1:1 2:2:65/128 3:3:25/64 4:4:13/32 2:2:73/128 1:1:1
3+ 6 1:1:1 2:2:257/512 4:4:73/256 5:5:35/128 6:5:9/32 2:2:305/512 1:1:1
3+ 7 1:1:1 2:2:1025/2048 4:4:265/1024 7:7:95/512 8:8:23/128 7:6:69/256 2:2:1105/2048 1:1:1
3+ 8 1:1:1 2:2:4097/8192 4:4:1033/4096 7:7:335/2048 11:11:31/256 11:11:161/1024 8:6:473/2048 2:2:4385/8192 1:1:1
3+ 9 1:1:1 2:2:16385/32768 4:4:4105/16384 7:7:1295/8192 12:12:103/1024 18:18:361/4096 13:13:983/8192 8:6:865/4096 2:2:16673/32768 1:1:1
3+ 10 1:1:1 2:2:65537/131072 4:4:16393/65536 7:7:5135/32768 12:12:391/4096 21:21:1041/16384 28:28:1991/32768 15:14:3305/32768 8:6:795/4096 2:2:65761/131072 1:1:1
3+ 11 1:1:1 2:2:262145/524288 4:4:65545/262144 7:7:20495/131072 12:12:1543/16384 21:21:3825/65536 36:36:5111/131072 44:40:5989/131072 16:14:87/1024 8:6:24825/131072 2:2:262193/524288 1:1:1
3+ 12 1:1:1 2:2:1048577/2097152 4:4:262153/1048576 7:7:81935/524288 12:12:6151/65536 21:21:14961/262144 37:37:18103/524288 63:63:13205/524288 57:46:1139/32768 16:14:42439/524288 8:6:49363/262144 2:2:1048937/2097152 1:1:1
3- 1 1:1:1 1:1:1
3- 2 1:1:1 2:2:1/2 1:1:1
3- 3 1:1:1 2:2:1/2 2:2:1/2 1:1:1
3- 4 1:1:1 2:2:1/2 4:4:5/16 2:2:5/8 1:1:1
3- 5 1:1:1 2:2:1/2 4:4:17/64 5:5:21/64 2:2:17/32 1:1:1
3- 6 1:1:1 2:2:1/2 4:4:65/256 6:6:61/256 6:5:33/128 2:2:73/128 1:1:1
3- 7 1:1:1 2:2:1/2 4:4:257/1024 7:7:181/1024 8:8:21/128 7:6:265/1024 2:2:17/32 1:1:1
3- 8 1:1:1 2:2:1/2 4:4:1025/4096 7:7:661/4096 12:12:57/512 11:11:625/4096 8:6:29/128 2:2:17/32 1:1:1
3- 9 1:1:1 2:2:1/2 4:4:4097/16384 7:7:2581/16384 12:12:201/2048 19:19:1409/16384 13:13:481/4096 8:6:859/4096 2:2:65/128 1:1:1
3- 10 1:1:1 2:2:1/2 4:4:16385/65536 7:7:10261/65536 12:12:777/8192 21:21:4129/65536 29:29:977/16384 15:14:1641/16384 8:6:3175/16384 2:2:16433/32768 1:1:1
3- 11 1:1:1 2:2:1/2 4:4:65537/262144 7:7:40981/262144 12:12:3081/32768 21:21:15265/262144 36:36:2537/65536 44:40:2987/65536 16:14:695/8192 8:6:24819/131072 2:2:65545/131072 1:1:1
3- 12 1:1:1 2:2:1/2 4:4:262145/1048576 7:7:163861/1048576 12:12:12297/131072 21:21:59809/1048576 37:37:9033/262144 63:63:6595/262144 57:46:2281/65536 16:14:2653/32768 8:6:197457/1048576 2:2:262225/524288 1:1:1
3d5 1 1:1:1 1:1:1
3d5 2 1:1:1 1:1:1 1:1:1
3d5 3 1:1:1 2:2:5/8 2:2:5/8 1:1:1
3d5 4 1:1:1 2:2:17/32 4:4:5/16 2:2:17/32 1:1:1
3d5 5 1:1:1 2:2:65/128 4:4:17/64 7:6:7/32 2:2:65/128 1:1:1
3d5 6 1:1:1 2:2:257/512 4:4:65/256 8:8:9/64 8:6:27/128 2:2:257/512 1:1:1
3d5 7 1:1:1 2:2:1025/2048 4:4:257/1024 8:8:33/256 11:11:15/128 8:6:53/256 2:2:1049/2048 1:1:1
3d5 8 1:1:1 2:2:4097/8192 4:4:1025/4096 8:8:129/1024 14:14:43/512 15:14:49/512 8:6:203/1024 2:2:4105/8192 1:1:1
3d5 9 1:1:1 2:2:16385/32768 4:4:4097/16384 8:8:513/4096 14:14:163/2048 24:24:115/2048 15:14:181/2048 8:6:1567/8192 2:2:16393/32768 1:1:1
3d5 10 1:1:1 2:2:65537/131072 4:4:16385/65536 8:8:2049/16384 14:14:643/8192 24:24:415/8192 38:36:89/2048 16:14:173/2048 8:6:6265/32768 2:2:65545/131072 1:1:1
3d5 11 1:1:1 2:2:262145/524288 4:4:65537/262144 8:8:8193/65536 14:14:2563/32768 24:24:1615/32768 42:42:131/4096 51:45:1187/32768 16:14:2695/32768 8:6:24749/131072 2:2:262225/524288 1:1:1
3d5 12 1:1:1 2:2:1048577/2097152 4:4:262145/1048576 8:8:32769/262144 14:14:10243/131072 24:24:6415/131072 42:42:485/16384 74:74:2739/131072 61:46:1047/32768 16:14:41867/524288 8:6:3081/16384 2:2:1048801/2097152 1:1:1
5+ 1 1:1:1 1:1:1
5+ 2 1:1:1 2:2:1/2 1:1:1
5+ 3 1:1:1 2:2:1/2 2:2:5/8 1:1:1
5+ 4 1:1:1 2:2:1/2 2:2:5/8 2:2:17/32 1:1:1
5+ 5 1:1:1 2:2:1/2 3:3:7/16 3:3:13/32 2:2:73/128 1:1:1
5+ 6 1:1:1 2:2:1/2 4:4:19/64 6:6:29/128 4:4:39/128 2:2:257/512 1:1:1
5+ 7 1:1:1 2:2:1/2 4:4:67/256 8:8:77/512 9:8:11/64 4:4:143/512 2:2:1033/2048 1:1:1
5+ 8 1:1:1 2:2:1/2 4:4:259/1024 8:8:269/2048 13:13:55/512 13:11:9/64 4:4:561/2048 2:2:4105/8192 1:1:1
5+ 9 1:1:1 2:2:1/2 4:4:1027/4096 8:8:1037/8192 16:16:143/2048 25:25:17/256 16:12:461/4096 4:4:2061/8192 2:2:16393/32768 1:1:1
5+ 10 1:1:1 2:2:1/2 4:4:4099/16384 8:8:4109/32768 16:16:527/8192 31:31:81/2048 41:38:793/16384 16:12:51/512 4:4:8289/32768 2:2:65897/131072 1:1:1
5+ 11 1:1:1 2:2:1/2 4:4:16387/65536 8:8:16397/131072 16:16:2063/32768 31:31:285/8192 54:54:1721/65536 56:44:647/16384 16:12:12679/131072 4:4:32991/131072 2:2:262193/524288 1:1:1
5+ 12 1:1:1 2:2:1/2 4:4:65539/262144 8:8:65549/524288 16:16:8207/131072 31:31:1101/32768 59:59:5081/262144 93:93:1163/65536 62:44:18203/524288 16:12:49747/524288 4:4:131139/524288 2:2:1048745/2097152 1:1:1
CF1 1 1:1:1 1:1:1
CF1 2 1:1:1 2:2:1/2 1:1:1
CF1 3 1:1:1 2:2:1/2 2:2:5/8 1:1:1
CF1 4 1:1:1 2:2:1/2 3:3:7/16 2:2:5/8 1:1:1
CF1 5 1:1:1 2:2:1/2 3:3:25/64 4:4:13/32 2:2:5/8 1:1:1
CF1 6 1:1:1 2:2:1/2 3:3:97/256 5:5:37/128 6:6:87/256 2:2:17/32 1:1:1
CF1 7 1:1:1 2:2:1/2 3:3:385/1024 5:5:133/512 8:8:219/1024 7:6:69/256 2:2:265/512 1:1:1
CF1 8 1:1:1 2:2:1/2 3:3:1537/4096 5:5:517/2048 8:8:747/4096 11:11:41/256 8:6:241/1024 2:2:65/128 1:1:1
CF1 9 1:1:1 2:2:1/2 3:3:6145/16384 5:5:2053/8192 8:8:2859/16384 12:12:135/1024 17:17:1/8 8:6:869/4096 2:2:1033/2048 1:1:1
CF1 10 1:1:1 2:2:1/2 3:3:24577/65536 5:5:8197/32768 8:8:11307/65536 13:13:483/4096 19:19:195/2048 25:22:807/8192 8:6:817/4096 2:2:1025/2048 1:1:1
CF1 11 1:1:1 2:2:1/2 3:3:98305/262144 5:5:32773/131072 8:8:45099/262144 13:13:1875/16384 21:21:333/4096 30:30:2267/32768 29:22:675/8192 8:6:6323/32768 2:2:16385/32768 1:1:1
CF1 12 1:1:1 2:2:1/2 3:3:393217/1048576 5:5:131077/524288 8:8:180267/1048576 13:13:7443/65536 21:21:1275/16384 34:34:7391/131072 43:43:843/16384 31:22:2387/32768 8:6:49867/262144 2:2:16385/32768 1:1:1
map t   sum|x-F|  sum(x-F)^2
3+ 4 32 192
3+ 8 17480 2014208
3+ 12 5535096 11202707456
3+ 14 88755736 722945900544
3- 4 104 928
3- 8 25600 3512832
3- 12 5643520 11687010304
3- 14 90153752 742801178624
3d5 4 56 448
3d5 8 22704 2976768
3d5 12 5682768 11629150208
3d5 14 90217344 740086710272
5+ 4 72 480
5+ 8 21176 2625024
5+ 12 5581240 11407515648
5+ 14 89364920 731147108352
CF1 4 100 992
CF1 8 22272 3210752
CF1 12 5425888 11405352960
CF1 14 87586448 729326518272
```

### Choi magic [C]

```text
map t cubes (= 2^(4t-M2))
3+ 1 16
3+ 2 256
3+ 3 1408
3+ 4 14464
3+ 5 94336
3+ 6 673408
3+ 7 3498112
3+ 8 19007104
3+ 9 93011584
3+ 10 468554368
3+ 11 2206716544
3+ 12 10309895296
3- 1 16
3- 2 256
3- 3 4096
3- 4 22528
3- 5 123904
3- 6 778240
3- 7 3893248
3- 8 21735424
3- 9 104406016
3- 10 508742656
3- 11 2360209408
3- 12 10924208128
3d5 1 16
3d5 2 256
3d5 3 1408
3d5 4 14464
3d5 5 83584
3d5 6 512128
3d5 7 2734720
3d5 8 15028864
3d5 9 76561024
3d5 10 383796352
3d5 11 1872565888
3d5 12 8739329152
5+ 1 16
5+ 2 256
5+ 3 1408
5+ 4 14464
5+ 5 94336
5+ 6 587392
5+ 7 3283072
5+ 8 17415808
5+ 9 84678784
5+ 10 402461824
5+ 11 1932938368
5+ 12 8997473920
CF1 1 16
CF1 2 256
CF1 3 1408
CF1 4 11776
CF1 5 80896
CF1 6 541696
CF1 7 3506176
CF1 8 22294528
CF1 9 138747904
CF1 10 855064576
CF1 11 5222907904
CF1 12 31737069568
map length max-cubes c u (attaining affine input change)
3+ 4 22528 0 3
3+ 5 145408 0 3
3+ 6 885760 0 3
3+ 7 5828608 3 5
3- 4 22528 0 1
3- 5 145408 0 5
3- 6 885760 0 29
3- 7 5828608 2 5
3d5 4 22528 0 3
3d5 5 145408 0 7
3d5 6 885760 0 15
3d5 7 5828608 15 25
5+ 4 22528 0 3
5+ 5 145408 0 3
5+ 6 1401856 7 13
5+ 7 6452224 1 13
CF1 4 11776 0 1
CF1 5 80896 0 1
CF1 6 541696 0 1
CF1 7 3506176 0 1
CF1 8 22294528 0 1
CF1 9 138747904 0 1
CF1 10 855064576 0 1
CF1 11 5222907904 0 1
CF1 12 31737069568 0 1
```

### Modular channel [C]

```text
q p fix e  Cmod Qdecay Creal Qreal    (lo+width in 10^-12)
3 5 2 1 190983005624+3 190983005624+3 499999999998+3 499999999998+3
3 7 2 1 286139366389+3 133974596215+1 286139366389+3 286139366389+3
3 11 2 2 330795729030+3 190983005625+1 499999999998+3 499999999998+3
3 13 2 4 330727652586+3 330727652586+3 377301602005+3 377301602005+3
3 17 2 1 299754884126+3 19214719596+1 340211068837+3 340211068837+3
3 19 2 1 311901319342+3 15192246987+1 326117745266+3 249999999999+2
3 23 3 1 271972339062+3 40507026385+1 328582978242+3 328582978242+3
3 29 2 1 319477616303+3 6287790106+1 374975100445+3 200791142979+1
3 31 2 1 275542536025+3 5478104631+1 285857737854+3 249999999999+2
3 37 2 2 326477337651+3 15192246987+1 326477337651+3 133974596215+1
3 41 2 5 330153357826+3 76120467488+1 331077812093+3 212263203556+1
3 43 2 1 268562652333+3 2796202818+1 294679681819+3 210468696177+1
3 47 3 1 296433820604+3 9314053963+1 350693591771+3 350693591771+3
3 53 2 1 314640799469+3 1824445776+1 354544635378+3 89763865830+1
3 59 2 2 316801942090+3 5862042845+1 316801942090+3 148165757311+1
3 61 2 6 323465472879+3 48943483704+1 342322446502+3 69726350423+1
3 67 2 3 338112821095+3 10178558119+1 380344809294+3 116009103997+1
3 71 3 1 256586733760+3 4025706004+1 306807483998+3 220137663750+1
3 73 3 3 243803336861+3 34074173710+1 243803336861+3 124573901934+1
3 79 2 1 323541966648+3 811001828+1 323541966648+3 40260870313+1
3 83 2 2 304410543051+3 2934198816+1 329463343448+3 106463970955+1
3 89 2 1 317814924266+3 637174343+1 357572380564+3 84462512643+1
3 97 3 1 300135908931+3 2141076761+1 312075493805+3 184506843151+1
3 101 2 1 271337972386+3 493439634+1 288268584872+3 24564794071+1
3 103 2 3 326740068453+3 4265823704+1 326843575835+3 42277335455+1
3 107 2 2 302738388443+3 1756268235+1 302738388443+3 29684218887+1
3 109 2 4 299419518069+3 6761642258+1 315194155370+3 74583421601+1
3 113 2 1 317709186630+3 393373616+1 332222276781+3 52659461102+1
3 127 2 1 311695288126+3 310817999+1 311695288126+3 30153689607+1
3 131 2 2 307841369283+3 1167773167+1 307841369283+3 69599053143+1
3 137 2 1 297985096701+3 266791888+1 325961732053+3 60931804480+1
3 139 2 1 291417413076+3 259115158+1 296760005336+3 33449299732+1
3 149 2 1 280466128592+3 225283825+1 295380159799+3 66302387436+1
3 151 2 3 314880258886+3 1973271571+1 314880258886+3 64567522412+1
3 157 2 2 316901244725+3 811001828+1 347252518183+3 36137441608+1
3 163 2 1 314297057673+3 188029551+1 316050808605+3 61014072696+1
3 167 3 1 303567422639+3 716245183+1 314256836706+3 81411638287+1
3 173 2 1 289840569297+3 166801818+1 289895092218+3 49250097105+1
3 179 2 2 331324485048+3 622937738+1 338096034492+3 8078804938+1
3 181 2 4 290871102136+3 2435949740+1 292551885183+3 58199100344+1
3 191 3 1 284618836082+3 546742659+1 293429260035+3 53728521480+1
3 193 3 6 275357173367+3 19214719596+1 275357173367+3 52634167614+1
3 197 2 1 305983149098+3 128454200+1 324396052317+3 40646614415+1
3 199 2 1 301160149181+3 125872326+1 313017908374+3 29289164561+1
5 7 2 1 141196200162+3 133974596215+1 141196200162+3 141196200162+3
5 11 2 2 330795729030+3 190983005625+1 499999999998+3 499999999998+3
5 13 2 3 255388575702+3 255388575702+3 255388575702+3 255388575702+3
5 17 2 1 319234286726+3 19214719596+1 499999999998+3 184506843151+1
5 19 2 2 248146516391+3 60307379214+1 297464354308+3 280153689607+1
5 23 2 1 333208692581+3 10178558119+1 373745203251+3 99626746777+1
5 29 2 2 249208470068+3 25072087818+1 286406397510+3 188255099070+1
5 31 3 5 345505215737+3 345505215737+3 345972149576+3 345972149576+3
5 37 2 1 299907689374+3 3805301908+1 389018062482+3 208759884763+1
5 41 3 1 303765266581+3 12311659404+1 359511239507+3 301598876666+1
5 43 2 1 253272079073+3 2796202818+1 254581494877+3 210468696177+1
5 47 2 1 276566996934+3 2331230809+1 279208383238+3 177264784716+1
5 53 2 1 282445216800+3 1824445776+1 282445216800+3 129390188865+1
5 59 2 2 287167611285+3 5862042845+1 287198154182+3 74502433339+1
5 61 2 2 315841081965+3 5478104631+1 318895307725+3 48943483704+1
5 67 2 3 298078933072+3 10178558119+1 318326372649+3 91398309164+1
5 71 3 7 277485619404+3 190983005625+1 306670647950+3 194239870197+1
5 73 2 1 310191711988+3 951778418+1 314850158233+3 124573901934+1
5 79 3 1 296832286372+3 3242691865+1 313193030768+3 160112691926+1
5 83 2 1 290263433230+3 733818949+1 290263433230+3 36454092033+1
5 89 3 1 266134923834+3 2547885389+1 316548689138+3 124557235907+1
5 97 2 1 315140503897+3 535412523+1 323743769884+3 47667593542+1
5 101 2 4 335198594643+3 7885298685+1 346867795863+3 77555079413+1
5 103 2 1 297077435473+3 474280286+1 308295508621+3 27318744950+1
5 107 2 1 283526908340+3 439163491+1 283526908340+3 56415734338+1
5 109 2 4 308149736562+3 6761642258+1 332150886454+3 8442044358+1
5 113 2 1 303550208602+3 393373616+1 306352121133+3 32077382936+1
5 127 4 1 235382324195+3 2796202818+1 235382324195+3 235382324195+3
5 131 2 2 301112031432+3 1167773167+1 308303851525+3 19775891561+1
5 137 2 1 308794011891+3 266791888+1 308794011891+3 57213138884+1
5 139 2 2 307294642500+3 1036326353+1 307294642500+3 74309157461+1
5 149 2 4 309049987427+3 3602511457+1 313267651926+3 60519281339+1
5 151 3 1 296202441493+3 877169901+1 297181457815+3 58935690614+1
5 157 2 1 267881756995+3 202771015+1 267881756995+3 21003959968+1
5 163 2 3 295435748786+3 1691841728+1 308365577714+3 66661244548+1
5 167 2 1 325045083862+3 179077330+1 342967439857+3 48229593644+1
5 173 2 1 293788450506+3 166801818+1 293863246566+3 28113971589+1
5 179 2 2 313069026883+3 622937738+1 315784922956+3 52037847025+1
5 181 2 12 282494575968+3 21852399266+1 283910148624+3 22448260355+1
5 191 3 5 289965013921+3 13638696597+1 300923405650+3 54182758299+1
5 193 2 1 277924141072+3 133862090+1 277924141072+3 47667593542+1
5 197 2 1 301891806267+3 128454200+1 308365815905+3 37018641962+1
5 199 3 3 304596287430+3 4528077426+1 346867737358+3 28987034714+1
rows nontrivial-phases minus-one 87 37 25
```

### Independent checks [C]

```text
Pauli fourth moments and cubes agree: 25 checks
quantum and split traces agree: 696 checks
ramified Kraus injectivity and layers: k=1..5
independent primal transport: 42 clippings and 9 modular graphs
```

### Graph spectra and means [C]

Full clipping table SHA-256  `5c141f6126159eab1d6263f487d6a461c4a7bc3cb1b15ce484488b3e445261a4`

```text
words q=3 0 0 0 0 0 0 0 0 0 20 0 120
words q=5 0 0 0 0 0 0 0 0 0 0 0 48
S q p edges defect-edges remaining-short-edges | k0 | kHalf | LLY
S 3 5 5 5 0 | 0:5 | 20:2 40:1 60:2 | 40:2 80:1 120:2
S 3 7 10 10 0 | -30:1 0:1 30:2 40:5 60:1 | -15:1 0:1 20:1 35:1 45:1 50:3 60:2 | -30:1 0:1 40:1 70:1 90:1 100:3 120:2
S 3 11 18 13 5 | -50:2 -30:1 -20:1 0:8 10:1 20:1 30:2 40:1 60:1 | -20:2 0:3 5:1 15:6 25:1 30:2 40:1 45:1 50:1 | -40:2 0:3 10:1 30:6 50:1 60:2 80:1 90:1 100:1
S 3 13 22 13 9 | -60:1 -50:1 -30:3 -20:1 -10:1 0:11 20:1 30:1 40:1 60:1 | -30:1 -15:2 -10:1 0:8 10:1 15:2 20:5 45:1 50:1 | -60:1 -30:2 -20:1 0:8 20:1 30:2 40:5 90:1 100:1
S 3 17 30 12 18 | -100:1 -70:1 -60:1 -40:2 -30:4 -20:2 0:12 30:7 | -50:1 -35:1 -30:1 -20:2 -15:4 -5:1 0:9 5:1 15:6 20:1 30:3 | -100:1 -70:1 -60:1 -40:2 -30:4 -10:1 0:9 10:1 30:6 40:1 60:3
S 3 19 34 13 21 | -100:1 -90:2 -70:1 -60:2 -30:6 -20:1 0:12 30:5 40:2 60:2 | -50:1 -45:2 -35:1 -30:2 -15:6 0:10 15:5 20:1 30:4 40:1 60:1 | -100:1 -90:2 -70:1 -60:2 -30:6 0:10 30:5 40:1 60:4 80:1 120:1
S 3 23 42 13 27 | -120:2 -100:1 -90:4 -80:1 -60:8 -40:3 -30:10 0:11 30:1 60:1 | -60:2 -50:1 -45:4 -40:1 -30:8 -20:3 -15:10 0:6 15:3 20:1 30:2 60:1 | -120:2 -100:1 -90:4 -80:1 -60:8 -40:3 -30:10 0:6 30:3 40:1 60:2 120:1
S 3 29 54 13 40 | -120:1 -100:2 -90:2 -80:1 -70:3 -60:14 -30:16 -20:3 0:10 30:2 | -60:1 -50:2 -45:2 -40:1 -35:3 -30:12 -15:16 -5:2 0:11 15:4 | -120:1 -100:2 -90:2 -80:1 -70:3 -60:12 -30:16 -10:2 0:11 30:4
S 3 31 58 13 44 | -120:1 -100:2 -90:5 -70:3 -60:20 -50:2 -40:2 -30:13 -20:1 0:2 30:6 60:1 | -60:1 -50:2 -45:5 -35:3 -30:16 -20:3 -15:14 0:6 10:1 15:4 30:1 45:2 | -120:1 -100:2 -90:5 -70:3 -60:16 -40:3 -30:14 0:6 20:1 30:4 60:1 90:2
S 3 37 70 13 56 | -120:1 -100:2 -90:18 -70:3 -60:12 -40:3 -30:12 -20:1 0:17 30:1 | -60:1 -50:2 -45:18 -35:3 -30:11 -20:2 -15:11 0:18 15:3 30:1 | -120:1 -100:2 -90:18 -70:3 -60:11 -40:2 -30:11 0:18 30:3 60:1
S 3 41 78 13 61 | -120:4 -100:3 -90:15 -80:1 -70:1 -60:17 -50:1 -40:2 -30:22 -20:1 0:7 30:4 | -60:4 -50:3 -45:15 -40:1 -35:1 -30:16 -20:3 -15:20 -5:1 0:9 15:4 30:1 | -120:4 -100:3 -90:15 -80:1 -70:1 -60:16 -40:3 -30:20 -10:1 0:9 30:4 60:1
S 3 43 82 13 62 | -120:7 -100:3 -90:17 -80:1 -70:3 -60:20 -50:1 -40:1 -30:19 -20:1 0:6 30:3 | -60:7 -50:3 -45:17 -40:1 -35:3 -30:20 -20:2 -15:16 0:10 15:3 | -120:7 -100:3 -90:17 -80:1 -70:3 -60:20 -40:2 -30:16 0:10 30:3
S 3 47 90 13 73 | -120:4 -100:2 -90:27 -70:2 -60:18 -50:1 -40:4 -30:21 0:10 30:1 | -60:4 -50:2 -45:27 -35:2 -30:18 -20:5 -15:18 0:11 15:2 30:1 | -120:4 -100:2 -90:27 -70:2 -60:18 -40:5 -30:18 0:11 30:2 60:1
S 3 53 102 13 76 | -120:13 -100:3 -90:31 -80:2 -70:1 -60:22 -40:3 -30:22 0:2 30:2 60:1 | -60:13 -50:3 -45:31 -40:2 -35:1 -30:22 -20:3 -15:20 0:4 15:2 45:1 | -120:13 -100:3 -90:31 -80:2 -70:1 -60:22 -40:3 -30:20 0:4 30:2 90:1
S 3 59 114 13 84 | -120:17 -100:7 -90:30 -80:2 -60:31 -40:1 -30:19 0:5 30:2 | -60:17 -50:7 -45:30 -40:2 -30:31 -20:1 -15:18 0:6 15:2 | -120:17 -100:7 -90:30 -80:2 -60:31 -40:1 -30:18 0:6 30:2
S 3 61 118 13 80 | -120:25 -100:3 -90:28 -70:4 -60:33 -40:3 -30:19 0:2 30:1 | -60:25 -50:3 -45:28 -35:4 -30:31 -20:3 -15:20 0:3 15:1 | -120:25 -100:3 -90:28 -70:4 -60:31 -40:3 -30:20 0:3 30:1
S 3 67 130 13 86 | -120:31 -100:3 -90:35 -70:2 -60:34 -40:3 -30:16 0:5 30:1 | -60:31 -50:3 -45:35 -35:2 -30:33 -20:3 -15:17 0:5 15:1 | -120:31 -100:3 -90:35 -70:2 -60:33 -40:3 -30:17 0:5 30:1
S 3 71 138 13 89 | -120:36 -100:5 -90:36 -80:2 -70:2 -60:27 -40:1 -30:20 0:8 30:1 | -60:36 -50:5 -45:36 -40:2 -35:2 -30:26 -20:1 -15:18 0:10 15:2 | -120:36 -100:5 -90:36 -80:2 -70:2 -60:26 -40:1 -30:18 0:10 30:2
S 3 73 142 13 92 | -120:37 -100:3 -90:45 -80:1 -70:4 -60:23 -40:2 -30:22 0:2 30:3 | -60:37 -50:3 -45:45 -40:1 -35:4 -30:23 -20:2 -15:20 0:4 15:3 | -120:37 -100:3 -90:45 -80:1 -70:4 -60:23 -40:2 -30:20 0:4 30:3
S 3 79 154 13 97 | -120:44 -100:5 -90:44 -80:1 -70:2 -60:36 -40:2 -30:13 0:6 30:1 | -60:44 -50:5 -45:44 -40:1 -35:2 -30:36 -20:2 -15:13 0:6 30:1 | -120:44 -100:5 -90:44 -80:1 -70:2 -60:36 -40:2 -30:13 0:6 60:1
S 3 83 162 13 101 | -120:48 -100:7 -90:45 -80:2 -60:35 -40:1 -30:18 0:6 | -60:48 -50:7 -45:45 -40:2 -30:35 -20:1 -15:18 0:6 | -120:48 -100:7 -90:45 -80:2 -60:35 -40:1 -30:18 0:6
S 3 89 174 13 105 | -120:56 -100:7 -90:55 -80:2 -60:32 -40:1 -30:16 0:3 30:2 | -60:56 -50:7 -45:55 -40:2 -30:30 -20:1 -15:18 0:3 15:2 | -120:56 -100:7 -90:55 -80:2 -60:30 -40:1 -30:18 0:3 30:2
S 3 97 190 13 98 | -120:79 -100:4 -90:48 -80:1 -70:2 -60:29 -50:1 -40:2 -30:20 0:4 | -60:79 -50:4 -45:48 -40:1 -35:2 -30:29 -20:3 -15:20 0:4 | -120:79 -100:4 -90:48 -80:1 -70:2 -60:29 -40:3 -30:20 0:4
S 3 101 198 13 110 | -120:75 -100:7 -90:62 -80:2 -60:27 -40:1 -30:17 0:6 30:1 | -60:75 -50:7 -45:62 -40:2 -30:27 -20:1 -15:16 0:6 15:2 | -120:75 -100:7 -90:62 -80:2 -60:27 -40:1 -30:16 0:6 30:2
S 3 103 202 13 100 | -120:89 -100:5 -90:54 -80:1 -70:2 -60:27 -40:2 -30:18 0:4 | -60:89 -50:5 -45:54 -40:1 -35:2 -30:26 -20:2 -15:18 0:5 | -120:89 -100:5 -90:54 -80:1 -70:2 -60:26 -40:2 -30:18 0:5
S 3 107 210 13 101 | -120:96 -100:7 -90:54 -80:2 -60:27 -40:1 -30:17 0:5 30:1 | -60:96 -50:7 -45:54 -40:2 -30:27 -20:1 -15:17 0:5 15:1 | -120:96 -100:7 -90:54 -80:2 -60:27 -40:1 -30:17 0:5 30:1
S 3 109 214 13 115 | -120:86 -100:7 -90:62 -80:2 -60:38 -40:1 -30:14 0:3 30:1 | -60:86 -50:7 -45:62 -40:2 -30:37 -20:1 -15:15 0:3 15:1 | -120:86 -100:7 -90:62 -80:2 -60:37 -40:1 -30:15 0:3 30:1
S 3 113 222 13 118 | -120:91 -100:7 -90:68 -80:2 -60:28 -40:1 -30:21 0:4 | -60:91 -50:7 -45:68 -40:2 -30:28 -20:1 -15:21 0:4 | -120:91 -100:7 -90:68 -80:2 -60:28 -40:1 -30:21 0:4
S 3 127 250 13 119 | -120:118 -100:7 -90:67 -80:2 -60:35 -40:1 -30:18 0:2 | -60:118 -50:7 -45:67 -40:2 -30:35 -20:1 -15:18 0:1 15:1 | -120:118 -100:7 -90:67 -80:2 -60:35 -40:1 -30:18 0:1 30:1
S 3 131 258 13 120 | -120:125 -100:7 -90:69 -80:2 -60:34 -40:1 -30:19 0:1 | -60:125 -50:7 -45:69 -40:2 -30:34 -20:1 -15:19 0:1 | -120:125 -100:7 -90:69 -80:2 -60:34 -40:1 -30:19 0:1
S 3 137 270 13 125 | -120:132 -100:7 -90:70 -80:2 -60:39 -40:1 -30:19 | -60:132 -50:7 -45:70 -40:2 -30:39 -20:1 -15:19 | -120:132 -100:7 -90:70 -80:2 -60:39 -40:1 -30:19
S 3 139 274 13 127 | -120:134 -100:7 -90:77 -80:2 -60:35 -40:1 -30:16 0:2 | -60:134 -50:7 -45:77 -40:2 -30:35 -20:1 -15:16 0:2 | -120:134 -100:7 -90:77 -80:2 -60:35 -40:1 -30:16 0:2
S 3 149 294 13 128 | -120:153 -100:7 -90:84 -80:2 -60:24 -40:1 -30:19 0:4 | -60:153 -50:7 -45:84 -40:2 -30:24 -20:1 -15:19 0:4 | -120:153 -100:7 -90:84 -80:2 -60:24 -40:1 -30:19 0:4
S 3 151 298 13 129 | -120:156 -100:7 -90:79 -80:2 -60:33 -40:1 -30:19 0:1 | -60:156 -50:7 -45:79 -40:2 -30:32 -20:1 -15:20 0:1 | -120:156 -100:7 -90:79 -80:2 -60:32 -40:1 -30:20 0:1
S 3 157 310 13 129 | -120:168 -100:5 -90:80 -80:1 -70:2 -60:34 -40:2 -30:16 0:2 | -60:168 -50:5 -45:80 -40:1 -35:2 -30:34 -20:2 -15:16 0:2 | -120:168 -100:5 -90:80 -80:1 -70:2 -60:34 -40:2 -30:16 0:2
S 3 163 322 13 134 | -120:175 -100:5 -90:86 -80:2 -70:2 -60:31 -40:1 -30:16 0:4 | -60:175 -50:5 -45:86 -40:2 -35:2 -30:31 -20:1 -15:16 0:4 | -120:175 -100:5 -90:86 -80:2 -70:2 -60:31 -40:1 -30:16 0:4
S 3 167 330 13 131 | -120:186 -100:7 -90:78 -80:2 -60:39 -40:1 -30:16 0:1 | -60:186 -50:7 -45:78 -40:2 -30:39 -20:1 -15:16 0:1 | -120:186 -100:7 -90:78 -80:2 -60:39 -40:1 -30:16 0:1
S 3 173 342 13 140 | -120:189 -100:7 -90:90 -80:2 -60:36 -40:1 -30:16 0:1 | -60:189 -50:7 -45:90 -40:2 -30:36 -20:1 -15:16 0:1 | -120:189 -100:7 -90:90 -80:2 -60:36 -40:1 -30:16 0:1
S 3 179 354 13 127 | -120:214 -100:5 -90:80 -80:2 -70:2 -60:31 -40:1 -30:18 30:1 | -60:214 -50:5 -45:80 -40:2 -35:2 -30:31 -20:1 -15:18 15:1 | -120:214 -100:5 -90:80 -80:2 -70:2 -60:31 -40:1 -30:18 30:1
S 3 181 358 13 137 | -120:208 -100:7 -90:83 -80:2 -60:39 -40:1 -30:17 0:1 | -60:208 -50:7 -45:83 -40:2 -30:39 -20:1 -15:17 0:1 | -120:208 -100:7 -90:83 -80:2 -60:39 -40:1 -30:17 0:1
S 3 191 378 13 138 | -120:227 -100:7 -90:90 -80:2 -60:34 -40:1 -30:16 0:1 | -60:227 -50:7 -45:90 -40:2 -30:34 -20:1 -15:16 0:1 | -120:227 -100:7 -90:90 -80:2 -60:34 -40:1 -30:16 0:1
S 3 193 382 13 131 | -120:238 -100:7 -90:80 -80:2 -60:35 -40:1 -30:17 0:2 | -60:238 -50:7 -45:80 -40:2 -30:35 -20:1 -15:17 0:2 | -120:238 -100:7 -90:80 -80:2 -60:35 -40:1 -30:17 0:2
S 3 197 390 13 130 | -120:247 -100:7 -90:76 -80:2 -60:38 -40:1 -30:19 | -60:247 -50:7 -45:76 -40:2 -30:38 -20:1 -15:19 | -120:247 -100:7 -90:76 -80:2 -60:38 -40:1 -30:19
S 3 199 394 13 135 | -120:246 -100:7 -90:85 -80:2 -60:33 -40:1 -30:19 0:1 | -60:246 -50:7 -45:85 -40:2 -30:33 -20:1 -15:19 0:1 | -120:246 -100:7 -90:85 -80:2 -60:33 -40:1 -30:19 0:1
S 5 7 8 8 0 | -80:1 0:1 40:5 60:1 | -40:1 20:1 40:1 50:4 90:1 | -80:1 40:1 80:1 100:4 180:1
S 5 11 18 13 5 | -50:2 -30:1 -20:1 0:8 10:1 20:1 30:2 40:1 60:1 | -20:2 0:3 5:1 15:6 25:1 30:2 40:1 45:1 50:1 | -40:2 0:3 10:1 30:6 50:1 60:2 80:1 90:1 100:1
S 5 13 22 13 9 | -90:1 -60:1 -30:2 -20:1 0:6 10:2 30:4 40:2 60:3 | -45:1 -30:1 -15:2 0:5 15:3 20:2 30:5 45:2 60:1 | -90:1 -60:1 -30:2 0:5 30:3 40:2 60:5 90:2 120:1
S 5 17 30 13 17 | -90:1 -60:3 -40:1 -30:11 -20:3 0:7 10:1 30:2 40:1 | -45:1 -30:1 -20:1 -15:7 -5:3 0:8 15:6 30:2 60:1 | -90:1 -60:1 -40:1 -30:7 -10:3 0:8 30:6 60:2 120:1
S 5 19 34 13 21 | -60:7 -50:2 -40:2 -30:11 -20:1 0:6 10:1 30:3 40:1 | -30:5 -20:1 -15:9 -5:1 0:9 15:6 20:1 30:1 60:1 | -60:5 -40:1 -30:9 -10:1 0:9 30:6 40:1 60:1 120:1
S 5 23 42 14 28 | -100:1 -90:3 -70:3 -60:4 -50:2 -40:2 -30:13 -20:2 0:9 30:2 60:1 | -50:1 -45:3 -35:3 -30:3 -20:3 -15:10 -5:2 0:13 15:2 30:1 45:1 | -100:1 -90:3 -70:3 -60:3 -40:3 -30:10 -10:2 0:13 30:2 60:1 90:1
S 5 29 54 14 38 | -120:2 -90:1 -70:2 -60:13 -50:1 -30:15 -20:4 0:10 30:4 60:2 | -60:2 -45:1 -35:2 -30:13 -20:1 -15:14 -5:4 0:5 15:7 20:1 30:2 45:1 60:1 | -120:2 -90:1 -70:2 -60:13 -40:1 -30:14 -10:4 0:5 30:7 40:1 60:2 90:1 120:1
S 5 31 58 13 43 | -120:2 -100:1 -90:8 -70:2 -60:10 -50:1 -40:3 -30:17 -20:1 0:10 30:3 | -60:2 -50:1 -45:8 -35:2 -30:8 -20:3 -15:15 -10:1 -5:1 0:14 15:2 30:1 | -120:2 -100:1 -90:8 -70:2 -60:8 -40:3 -30:15 -20:1 -10:1 0:14 30:2 60:1
S 5 37 70 14 52 | -120:4 -100:1 -90:17 -70:3 -60:13 -50:2 -40:2 -30:15 0:8 30:5 | -60:4 -50:1 -45:17 -35:3 -30:13 -20:4 -15:15 0:6 15:5 20:1 30:1 | -120:4 -100:1 -90:17 -70:3 -60:13 -40:4 -30:15 0:6 30:5 40:1 60:1
S 5 41 78 14 60 | -120:4 -100:3 -90:18 -80:1 -70:3 -60:21 -40:1 -30:14 -20:1 0:9 30:2 60:1 | -60:4 -50:3 -45:18 -40:1 -35:3 -30:18 -20:1 -15:14 -5:1 0:11 15:3 45:1 | -120:4 -100:3 -90:18 -80:1 -70:3 -60:18 -40:1 -30:14 -10:1 0:11 30:3 90:1
S 5 43 82 14 62 | -120:6 -100:2 -90:20 -70:1 -60:18 -50:1 -40:1 -30:23 -20:1 0:8 30:1 | -60:6 -50:2 -45:20 -35:1 -30:18 -20:1 -15:21 -5:1 0:8 10:1 15:3 | -120:6 -100:2 -90:20 -70:1 -60:18 -40:1 -30:21 -10:1 0:8 20:1 30:3
S 5 47 90 14 70 | -120:6 -100:2 -90:22 -80:1 -70:4 -60:24 -30:17 -20:2 0:10 30:1 60:1 | -60:6 -50:2 -45:22 -40:1 -35:4 -30:21 -15:19 -5:2 0:10 15:2 30:1 | -120:6 -100:2 -90:22 -80:1 -70:4 -60:21 -30:19 -10:2 0:10 30:2 60:1
S 5 53 102 14 74 | -120:14 -100:2 -90:21 -80:2 -70:4 -60:32 -30:17 0:9 30:1 | -60:14 -50:2 -45:21 -40:2 -35:4 -30:31 -15:17 0:9 15:2 | -120:14 -100:2 -90:21 -80:2 -70:4 -60:31 -30:17 0:9 30:2
S 5 59 114 14 76 | -120:24 -100:3 -90:31 -80:1 -70:2 -60:25 -50:2 -40:1 -30:20 0:3 30:1 60:1 | -60:24 -50:3 -45:31 -40:1 -35:2 -30:24 -20:2 -15:22 0:3 15:1 30:1 | -120:24 -100:3 -90:31 -80:1 -70:2 -60:24 -40:2 -30:22 0:3 30:1 60:1
S 5 61 118 14 87 | -120:17 -100:4 -90:40 -80:2 -70:4 -60:18 -30:26 0:7 | -60:17 -50:4 -45:40 -40:2 -35:4 -30:17 -15:26 0:5 15:3 | -120:17 -100:4 -90:40 -80:2 -70:4 -60:17 -30:26 0:5 30:3
S 5 67 130 14 93 | -120:23 -100:2 -90:43 -80:2 -70:6 -60:30 -30:16 0:6 30:1 60:1 | -60:23 -50:2 -45:43 -40:2 -35:6 -30:29 -15:16 0:7 15:1 30:1 | -120:23 -100:2 -90:43 -80:2 -70:6 -60:29 -30:16 0:7 30:1 60:1
S 5 71 138 14 99 | -120:25 -100:4 -90:53 -80:2 -70:4 -60:24 -30:20 0:3 30:3 | -60:25 -50:4 -45:53 -40:2 -35:4 -30:23 -15:20 0:4 15:3 | -120:25 -100:4 -90:53 -80:2 -70:4 -60:23 -30:20 0:4 30:3
S 5 73 142 14 86 | -120:42 -100:3 -90:32 -80:1 -70:4 -60:33 -50:1 -40:1 -30:16 0:9 | -60:42 -50:3 -45:32 -40:1 -35:4 -30:33 -20:2 -15:16 0:8 15:1 | -120:42 -100:3 -90:32 -80:1 -70:4 -60:33 -40:2 -30:16 0:8 30:1
S 5 79 154 14 87 | -120:53 -100:2 -90:48 -80:1 -70:4 -60:18 -50:2 -40:1 -30:16 0:6 30:3 | -60:53 -50:2 -45:48 -40:1 -35:4 -30:18 -20:2 -15:15 0:8 15:2 30:1 | -120:53 -100:2 -90:48 -80:1 -70:4 -60:18 -40:2 -30:15 0:8 30:2 60:1
S 5 83 162 14 84 | -120:64 -100:3 -90:41 -80:1 -70:4 -60:23 -50:1 -40:1 -30:16 0:4 30:4 | -60:64 -50:3 -45:41 -40:1 -35:4 -30:23 -20:2 -15:16 0:4 15:4 | -120:64 -100:3 -90:41 -80:1 -70:4 -60:23 -40:2 -30:16 0:4 30:4
S 5 89 174 14 101 | -120:59 -100:3 -90:54 -80:1 -70:3 -60:32 -40:1 -30:16 -20:1 0:3 30:1 | -60:59 -50:3 -45:54 -40:1 -35:3 -30:32 -20:1 -15:16 -5:1 0:2 15:2 | -120:59 -100:3 -90:54 -80:1 -70:3 -60:32 -40:1 -30:16 -10:1 0:2 30:2
S 5 97 190 14 108 | -120:68 -100:4 -90:57 -80:2 -70:4 -60:32 -30:18 0:4 30:1 | -60:68 -50:4 -45:57 -40:2 -35:4 -30:32 -15:18 0:4 15:1 | -120:68 -100:4 -90:57 -80:2 -70:4 -60:32 -30:18 0:4 30:1
S 5 101 198 14 106 | -120:78 -100:2 -90:51 -80:2 -70:6 -60:41 -30:12 0:4 30:2 | -60:78 -50:2 -45:51 -40:2 -35:6 -30:40 -15:13 0:4 15:2 | -120:78 -100:2 -90:51 -80:2 -70:6 -60:40 -30:13 0:4 30:2
S 5 103 202 14 110 | -120:78 -100:3 -90:65 -80:1 -70:3 -60:27 -40:1 -30:20 -20:1 0:2 30:1 | -60:78 -50:3 -45:65 -40:1 -35:3 -30:27 -20:1 -15:19 -5:1 0:3 15:1 | -120:78 -100:3 -90:65 -80:1 -70:3 -60:27 -40:1 -30:19 -10:1 0:3 30:1
S 5 107 210 14 118 | -120:78 -100:3 -90:65 -80:1 -70:4 -60:38 -50:1 -40:1 -30:16 0:2 30:1 | -60:78 -50:3 -45:65 -40:1 -35:4 -30:38 -20:2 -15:16 0:2 15:1 | -120:78 -100:3 -90:65 -80:1 -70:4 -60:38 -40:2 -30:16 0:2 30:1
S 5 109 214 14 107 | -120:93 -100:4 -90:57 -80:2 -70:4 -60:34 -30:17 0:2 60:1 | -60:93 -50:4 -45:57 -40:2 -35:4 -30:34 -15:16 0:3 30:1 | -120:93 -100:4 -90:57 -80:2 -70:4 -60:34 -30:16 0:3 60:1
S 5 113 222 14 112 | -120:96 -100:4 -90:62 -80:2 -70:4 -60:34 -30:17 0:2 60:1 | -60:96 -50:4 -45:62 -40:2 -35:4 -30:33 -15:17 0:3 30:1 | -120:96 -100:4 -90:62 -80:2 -70:4 -60:33 -30:17 0:3 60:1
S 5 127 250 14 127 | -120:109 -100:4 -90:76 -80:2 -70:4 -60:34 -30:17 0:4 | -60:109 -50:4 -45:76 -40:2 -35:4 -30:34 -15:16 0:4 15:1 | -120:109 -100:4 -90:76 -80:2 -70:4 -60:34 -30:16 0:4 30:1
S 5 131 258 14 125 | -120:119 -100:4 -90:73 -80:2 -70:4 -60:34 -30:20 0:2 | -60:119 -50:4 -45:73 -40:2 -35:4 -30:34 -15:20 0:2 | -120:119 -100:4 -90:73 -80:2 -70:4 -60:34 -30:20 0:2
S 5 137 270 14 123 | -120:133 -100:4 -90:68 -80:2 -70:4 -60:38 -30:19 0:2 | -60:133 -50:4 -45:68 -40:2 -35:4 -30:38 -15:19 0:2 | -120:133 -100:4 -90:68 -80:2 -70:4 -60:38 -30:19 0:2
S 5 139 274 14 131 | -120:129 -100:3 -90:81 -80:1 -70:4 -60:34 -50:1 -40:1 -30:17 0:3 | -60:129 -50:3 -45:81 -40:1 -35:4 -30:34 -20:2 -15:17 0:3 | -120:129 -100:3 -90:81 -80:1 -70:4 -60:34 -40:2 -30:17 0:3
S 5 149 294 14 124 | -120:156 -100:4 -90:71 -80:2 -70:4 -60:37 -30:18 0:1 30:1 | -60:156 -50:4 -45:71 -40:2 -35:4 -30:37 -15:18 0:1 15:1 | -120:156 -100:4 -90:71 -80:2 -70:4 -60:37 -30:18 0:1 30:1
S 5 151 298 14 119 | -120:165 -100:2 -90:69 -70:5 -60:34 -50:1 -40:2 -30:20 | -60:165 -50:2 -45:69 -35:5 -30:34 -20:3 -15:20 | -120:165 -100:2 -90:69 -70:5 -60:34 -40:3 -30:20
S 5 157 310 14 129 | -120:167 -100:4 -90:81 -80:2 -70:4 -60:32 -30:19 0:1 | -60:167 -50:4 -45:81 -40:2 -35:4 -30:32 -15:19 0:1 | -120:167 -100:4 -90:81 -80:2 -70:4 -60:32 -30:19 0:1
S 5 163 322 14 136 | -120:172 -100:4 -90:86 -80:2 -70:4 -60:32 -30:20 0:2 | -60:172 -50:4 -45:86 -40:2 -35:4 -30:32 -15:20 0:2 | -120:172 -100:4 -90:86 -80:2 -70:4 -60:32 -30:20 0:2
S 5 167 330 14 130 | -120:186 -100:4 -90:80 -80:2 -70:4 -60:32 -30:21 0:1 | -60:186 -50:4 -45:80 -40:2 -35:4 -30:32 -15:21 0:1 | -120:186 -100:4 -90:80 -80:2 -70:4 -60:32 -30:21 0:1
S 5 173 342 14 127 | -120:201 -100:2 -90:82 -80:2 -70:6 -60:28 -30:21 | -60:201 -50:2 -45:82 -40:2 -35:6 -30:28 -15:21 | -120:201 -100:2 -90:82 -80:2 -70:6 -60:28 -30:21
S 5 179 354 14 119 | -120:221 -100:1 -90:72 -80:1 -70:4 -60:31 -50:1 -40:3 -30:19 0:1 | -60:221 -50:1 -45:72 -40:1 -35:4 -30:31 -20:4 -15:19 0:1 | -120:221 -100:1 -90:72 -80:1 -70:4 -60:31 -40:4 -30:19 0:1
S 5 181 358 14 130 | -120:214 -100:3 -90:80 -80:1 -70:4 -60:36 -50:1 -40:1 -30:15 0:3 | -60:214 -50:3 -45:80 -40:1 -35:4 -30:36 -20:2 -15:14 0:4 | -120:214 -100:3 -90:80 -80:1 -70:4 -60:36 -40:2 -30:14 0:4
S 5 191 378 14 116 | -120:248 -100:1 -90:70 -80:1 -70:4 -60:32 -50:1 -40:3 -30:17 0:1 | -60:248 -50:1 -45:70 -40:1 -35:4 -30:32 -20:4 -15:17 0:1 | -120:248 -100:1 -90:70 -80:1 -70:4 -60:32 -40:4 -30:17 0:1
S 5 193 382 14 137 | -120:231 -100:4 -90:89 -80:2 -70:4 -60:34 -30:17 0:1 | -60:231 -50:4 -45:89 -40:2 -35:4 -30:34 -15:16 0:2 | -120:231 -100:4 -90:89 -80:2 -70:4 -60:34 -30:16 0:2
S 5 197 390 14 131 | -120:245 -100:2 -90:82 -80:2 -70:6 -60:34 -30:18 0:1 | -60:245 -50:2 -45:82 -40:2 -35:6 -30:34 -15:18 0:1 | -120:245 -100:2 -90:82 -80:2 -70:6 -60:34 -30:18 0:1
S 5 199 394 14 129 | -120:251 -100:4 -90:81 -80:2 -70:4 -60:33 -30:16 0:3 | -60:251 -50:4 -45:81 -40:2 -35:4 -30:33 -15:14 0:5 | -120:251 -100:4 -90:81 -80:2 -70:4 -60:33 -30:14 0:5
family N | k0 | kHalf | LLY
D 8 | -30:1 -20:1 0:6 30:1 40:1 | 0:3 10:1 15:1 20:1 30:2 35:1 40:1 | 0:3 20:1 30:1 40:1 60:2 70:1 80:1
D 16 | -60:1 -50:3 -40:2 -30:3 -20:8 0:3 30:1 40:1 | -30:1 -20:2 -15:4 0:11 20:1 30:1 35:1 40:1 | -60:1 -40:2 -30:4 0:11 40:1 60:1 70:1 80:1
D 32 | -60:3 -50:15 -40:4 -30:3 -20:16 0:3 30:1 40:1 | -30:3 -20:14 -15:4 0:21 20:1 30:1 35:1 40:1 | -60:3 -40:14 -30:4 0:21 40:1 60:1 70:1 80:1
D 64 | -60:7 -50:39 -40:8 -30:3 -20:32 0:3 30:1 40:1 | -30:7 -20:38 -15:4 0:41 20:1 30:1 35:1 40:1 | -60:7 -40:38 -30:4 0:41 40:1 60:1 70:1 80:1
D 128 | -60:15 -50:87 -40:16 -30:3 -20:64 0:3 30:1 40:1 | -30:15 -20:86 -15:4 0:81 20:1 30:1 35:1 40:1 | -60:15 -40:86 -30:4 0:81 40:1 60:1 70:1 80:1
D 256 | -60:31 -50:183 -40:32 -30:3 -20:128 0:3 30:1 40:1 | -30:31 -20:182 -15:4 0:161 20:1 30:1 35:1 40:1 | -60:31 -40:182 -30:4 0:161 40:1 60:1 70:1 80:1
D 512 | -60:63 -50:375 -40:64 -30:3 -20:256 0:3 30:1 40:1 | -30:63 -20:374 -15:4 0:321 20:1 30:1 35:1 40:1 | -60:63 -40:374 -30:4 0:321 40:1 60:1 70:1 80:1
D 1024 | -60:127 -50:759 -40:128 -30:3 -20:512 0:3 30:1 40:1 | -30:127 -20:758 -15:4 0:641 20:1 30:1 35:1 40:1 | -60:127 -40:758 -30:4 0:641 40:1 60:1 70:1 80:1
D 2048 | -60:255 -50:1527 -40:256 -30:3 -20:1024 0:3 30:1 40:1 | -30:255 -20:1526 -15:4 0:1281 20:1 30:1 35:1 40:1 | -60:255 -40:1526 -30:4 0:1281 40:1 60:1 70:1 80:1
3+ 8 | 0:3 10:2 20:2 30:2 60:3 | 5:2 15:2 30:2 40:3 45:3 | 10:2 30:2 60:2 80:3 90:3
3+ 16 | -40:1 -36:1 -32:1 -30:6 -24:1 -20:2 -8:1 0:6 10:2 12:1 24:1 36:2 60:1 | -15:5 -12:3 0:5 5:3 8:1 10:1 12:1 15:1 20:1 24:2 30:1 40:1 45:1 | -30:5 -24:3 0:5 10:3 16:1 20:1 24:1 30:1 40:1 48:2 60:1 80:1 90:1
3+ 32 | -100:1 -90:3 -84:1 -80:2 -78:1 -70:3 -66:3 -64:2 -60:6 -54:3 -50:3 -42:2 -40:6 -30:4 -20:4 -18:2 0:3 10:2 12:1 24:1 36:2 60:1 | -50:1 -45:3 -42:1 -40:2 -39:1 -35:3 -32:2 -30:7 -27:3 -21:1 -20:9 -18:1 -15:4 -12:1 -3:2 0:7 5:2 12:1 15:1 24:2 40:1 45:1 | -100:1 -90:3 -84:1 -80:2 -78:1 -70:3 -64:2 -60:7 -54:3 -42:1 -40:9 -36:1 -30:4 -24:1 -6:2 0:7 10:2 24:1 30:1 48:2 80:1 90:1
3+ 64 | -132:5 -120:4 -108:1 -100:4 -88:1 -84:13 -80:1 -78:4 -72:2 -70:6 -66:2 -64:5 -60:16 -54:3 -50:5 -48:1 -42:2 -40:9 -30:10 -20:7 -18:2 0:4 10:2 12:1 24:1 36:2 60:1 | -66:5 -60:4 -54:1 -50:4 -44:1 -42:13 -40:1 -39:4 -36:2 -35:6 -32:5 -30:16 -27:3 -24:1 -21:1 -20:14 -18:1 -15:10 -12:1 -3:2 0:10 5:2 12:1 15:1 24:2 30:1 40:1 45:1 | -132:5 -120:4 -108:1 -100:4 -88:1 -84:13 -80:1 -78:4 -72:2 -70:6 -64:5 -60:16 -54:3 -48:1 -42:1 -40:14 -36:1 -30:10 -24:1 -6:2 0:10 10:2 24:1 30:1 48:2 60:1 80:1 90:1
3+ 128 | -144:4 -132:11 -120:10 -112:1 -108:1 -100:6 -90:1 -84:45 -80:4 -78:4 -72:2 -70:15 -66:2 -64:10 -60:37 -54:3 -50:11 -42:2 -40:21 -30:15 -20:15 -18:2 0:3 10:2 12:1 24:1 36:2 60:1 | -72:4 -66:11 -60:10 -56:1 -54:1 -50:6 -45:1 -42:45 -40:4 -39:4 -36:2 -35:15 -32:10 -30:37 -27:3 -21:1 -20:32 -18:1 -15:15 -12:1 -3:2 0:18 5:2 12:1 15:1 24:2 40:1 45:1 | -144:4 -132:11 -120:10 -112:1 -108:1 -100:6 -90:1 -84:45 -80:4 -78:4 -72:2 -70:15 -64:10 -60:37 -54:3 -42:1 -40:32 -36:1 -30:15 -24:1 -6:2 0:18 10:2 24:1 30:1 48:2 80:1 90:1
3+ 256 | -144:11 -132:30 -120:15 -112:1 -108:1 -100:15 -88:1 -84:109 -80:6 -78:4 -72:2 -70:27 -66:2 -64:21 -60:80 -54:3 -50:21 -48:1 -42:2 -40:42 -30:31 -20:28 -18:2 0:4 10:2 12:1 24:1 36:2 60:1 | -72:11 -66:30 -60:15 -56:1 -54:1 -50:15 -44:1 -42:109 -40:6 -39:4 -36:2 -35:27 -32:21 -30:80 -27:3 -24:1 -21:1 -20:63 -18:1 -15:31 -12:1 -3:2 0:31 5:2 12:1 15:1 24:2 30:1 40:1 45:1 | -144:11 -132:30 -120:15 -112:1 -108:1 -100:15 -88:1 -84:109 -80:6 -78:4 -72:2 -70:27 -64:21 -60:80 -54:3 -48:1 -42:1 -40:63 -36:1 -30:31 -24:1 -6:2 0:31 10:2 24:1 30:1 48:2 60:1 80:1 90:1
3+ 512 | -144:25 -132:64 -120:32 -112:2 -108:1 -100:27 -90:1 -84:237 -80:14 -78:4 -72:2 -70:58 -66:2 -64:42 -60:165 -54:3 -50:43 -42:2 -40:84 -30:58 -20:58 -18:2 0:3 10:2 12:1 24:1 36:2 60:1 | -72:25 -66:64 -60:32 -56:2 -54:1 -50:27 -45:1 -42:237 -40:14 -39:4 -36:2 -35:58 -32:42 -30:165 -27:3 -21:1 -20:127 -18:1 -15:58 -12:1 -3:2 0:61 5:2 12:1 15:1 24:2 40:1 45:1 | -144:25 -132:64 -120:32 -112:2 -108:1 -100:27 -90:1 -84:237 -80:14 -78:4 -72:2 -70:58 -64:42 -60:165 -54:3 -42:1 -40:127 -36:1 -30:58 -24:1 -6:2 0:61 10:2 24:1 30:1 48:2 80:1 90:1
3+ 1024 | -144:54 -132:132 -120:62 -112:5 -108:1 -100:53 -88:1 -84:493 -80:28 -78:4 -72:2 -70:112 -66:2 -64:85 -60:336 -54:3 -50:85 -48:1 -42:2 -40:171 -30:116 -20:113 -18:2 0:4 10:2 12:1 24:1 36:2 60:1 | -72:54 -66:132 -60:62 -56:5 -54:1 -50:53 -44:1 -42:493 -40:28 -39:4 -36:2 -35:112 -32:85 -30:336 -27:3 -24:1 -21:1 -20:256 -18:1 -15:116 -12:1 -3:2 0:116 5:2 12:1 15:1 24:2 30:1 40:1 45:1 | -144:54 -132:132 -120:62 -112:5 -108:1 -100:53 -88:1 -84:493 -80:28 -78:4 -72:2 -70:112 -64:85 -60:336 -54:3 -48:1 -42:1 -40:256 -36:1 -30:116 -24:1 -6:2 0:116 10:2 24:1 30:1 48:2 60:1 80:1 90:1
3+ 2048 | -144:110 -132:270 -120:125 -112:10 -108:1 -100:103 -90:1 -84:1005 -80:58 -78:4 -72:2 -70:228 -66:2 -64:170 -60:677 -54:3 -50:171 -42:2 -40:342 -30:228 -20:228 -18:2 0:3 10:2 12:1 24:1 36:2 60:1 | -72:110 -66:270 -60:125 -56:10 -54:1 -50:103 -45:1 -42:1005 -40:58 -39:4 -36:2 -35:228 -32:170 -30:677 -27:3 -21:1 -20:513 -18:1 -15:228 -12:1 -3:2 0:231 5:2 12:1 15:1 24:2 40:1 45:1 | -144:110 -132:270 -120:125 -112:10 -108:1 -100:103 -90:1 -84:1005 -80:58 -78:4 -72:2 -70:228 -64:170 -60:677 -54:3 -42:1 -40:513 -36:1 -30:228 -24:1 -6:2 0:231 10:2 24:1 30:1 48:2 80:1 90:1
3- 8 | 0:6 30:1 40:4 | 0:2 15:2 20:1 30:1 35:1 40:2 60:2 | 0:2 30:2 40:1 60:1 70:1 80:2 120:2
3- 16 | -60:1 -56:1 -50:3 -40:5 -30:2 -20:3 -18:1 -12:1 0:4 12:1 30:2 40:1 48:1 | -30:1 -24:1 -20:5 -15:2 -10:1 -3:1 0:7 3:1 12:1 15:1 20:1 30:1 35:1 36:1 40:1 | -60:1 -48:1 -40:5 -30:2 -20:1 -6:1 0:7 6:1 24:1 30:1 40:1 60:1 70:1 72:1 80:1
3- 32 | -88:1 -80:1 -78:1 -72:1 -66:2 -64:1 -60:7 -56:1 -50:3 -48:2 -42:3 -40:6 -30:10 -20:5 -18:2 -12:1 0:4 30:2 40:1 48:1 | -44:1 -40:1 -39:1 -36:1 -32:1 -30:8 -24:4 -20:8 -18:2 -15:10 -3:2 0:10 3:1 20:1 30:1 35:1 36:1 40:1 | -88:1 -80:1 -78:1 -72:1 -64:1 -60:8 -48:4 -40:8 -36:2 -30:10 -6:2 0:10 6:1 40:1 60:1 70:1 72:1 80:1
3- 64 | -120:1 -108:2 -102:1 -100:4 -90:2 -84:7 -80:2 -78:4 -72:3 -70:9 -66:5 -64:5 -60:19 -54:2 -50:5 -48:2 -42:4 -40:9 -30:9 -20:8 -18:2 -12:1 0:4 30:2 40:1 48:1 | -60:1 -54:2 -51:1 -50:4 -45:2 -42:7 -40:2 -39:4 -36:3 -35:9 -32:5 -30:20 -27:3 -24:3 -20:14 -18:3 -15:12 -3:2 0:11 3:1 20:1 30:1 35:1 36:1 40:1 | -120:1 -108:2 -102:1 -100:4 -90:2 -84:7 -80:2 -78:4 -72:3 -70:9 -64:5 -60:20 -54:3 -48:3 -40:14 -36:3 -30:12 -6:2 0:11 6:1 40:1 60:1 70:1 72:1 80:1
3- 128 | -144:2 -132:7 -120:11 -112:1 -108:2 -102:1 -100:5 -88:1 -84:35 -80:4 -78:7 -72:3 -70:14 -66:6 -64:10 -60:39 -54:2 -50:11 -48:3 -42:4 -40:20 -30:17 -20:15 -18:2 -12:1 0:4 30:2 40:1 48:1 | -72:2 -66:7 -60:11 -56:1 -54:2 -51:1 -50:5 -44:1 -42:35 -40:4 -39:7 -36:3 -35:14 -32:10 -30:42 -27:3 -24:4 -20:31 -18:3 -15:19 -3:2 0:18 3:1 20:1 30:1 35:1 36:1 40:1 | -144:2 -132:7 -120:11 -112:1 -108:2 -102:1 -100:5 -88:1 -84:35 -80:4 -78:7 -72:3 -70:14 -64:10 -60:42 -54:3 -48:4 -40:31 -36:3 -30:19 -6:2 0:18 6:1 40:1 60:1 70:1 72:1 80:1
3- 256 | -144:9 -132:25 -120:17 -112:1 -108:2 -102:1 -100:13 -84:99 -80:8 -78:7 -72:3 -70:31 -66:6 -64:21 -60:82 -54:2 -50:21 -48:2 -42:4 -40:42 -30:30 -20:29 -18:2 -12:1 0:4 30:2 40:1 48:1 | -72:9 -66:25 -60:17 -56:1 -54:2 -51:1 -50:13 -42:99 -40:8 -39:7 -36:3 -35:31 -32:21 -30:85 -27:3 -24:3 -20:63 -18:3 -15:32 -3:2 0:32 3:1 20:1 30:1 35:1 36:1 40:1 | -144:9 -132:25 -120:17 -112:1 -108:2 -102:1 -100:13 -84:99 -80:8 -78:7 -72:3 -70:31 -64:21 -60:85 -54:3 -48:3 -40:63 -36:3 -30:32 -6:2 0:32 6:1 40:1 60:1 70:1 72:1 80:1
3- 512 | -144:23 -132:59 -120:33 -112:3 -108:2 -102:1 -100:25 -88:1 -84:227 -80:15 -78:7 -72:3 -70:56 -66:6 -64:42 -60:167 -54:2 -50:43 -48:3 -42:4 -40:86 -30:59 -20:57 -18:2 -12:1 0:4 30:2 40:1 48:1 | -72:23 -66:59 -60:33 -56:3 -54:2 -51:1 -50:25 -44:1 -42:227 -40:15 -39:7 -36:3 -35:56 -32:42 -30:170 -27:3 -24:4 -20:129 -18:3 -15:61 -3:2 0:60 3:1 20:1 30:1 35:1 36:1 40:1 | -144:23 -132:59 -120:33 -112:3 -108:2 -102:1 -100:25 -88:1 -84:227 -80:15 -78:7 -72:3 -70:56 -64:42 -60:170 -54:3 -48:4 -40:129 -36:3 -30:61 -6:2 0:60 6:1 40:1 60:1 70:1 72:1 80:1
3- 1024 | -144:51 -132:129 -120:63 -112:5 -108:2 -102:1 -100:51 -84:483 -80:30 -78:7 -72:3 -70:116 -66:6 -64:85 -60:338 -54:2 -50:85 -48:2 -42:4 -40:171 -30:115 -20:114 -18:2 -12:1 0:4 30:2 40:1 48:1 | -72:51 -66:129 -60:63 -56:5 -54:2 -51:1 -50:51 -42:483 -40:30 -39:7 -36:3 -35:116 -32:85 -30:341 -27:3 -24:3 -20:256 -18:3 -15:117 -3:2 0:117 3:1 20:1 30:1 35:1 36:1 40:1 | -144:51 -132:129 -120:63 -112:5 -108:2 -102:1 -100:51 -84:483 -80:30 -78:7 -72:3 -70:116 -64:85 -60:341 -54:3 -48:3 -40:256 -36:3 -30:117 -6:2 0:117 6:1 40:1 60:1 70:1 72:1 80:1
3- 2048 | -144:108 -132:266 -120:126 -112:10 -108:2 -102:1 -100:102 -88:1 -84:995 -80:58 -78:7 -72:3 -70:227 -66:6 -64:170 -60:679 -54:2 -50:171 -48:3 -42:4 -40:341 -30:230 -20:228 -18:2 -12:1 0:4 30:2 40:1 48:1 | -72:108 -66:266 -60:126 -56:10 -54:2 -51:1 -50:102 -44:1 -42:995 -40:58 -39:7 -36:3 -35:227 -32:170 -30:682 -27:3 -24:4 -20:512 -18:3 -15:232 -3:2 0:231 3:1 20:1 30:1 35:1 36:1 40:1 | -144:108 -132:266 -120:126 -112:10 -108:2 -102:1 -100:102 -88:1 -84:995 -80:58 -78:7 -72:3 -70:227 -64:170 -60:682 -54:3 -48:4 -40:512 -36:3 -30:232 -6:2 0:231 6:1 40:1 60:1 70:1 72:1 80:1
3d5 8 | -12:2 0:3 24:2 30:2 40:3 | 0:1 6:2 24:1 30:3 32:1 35:2 40:1 60:1 | 0:1 12:2 48:1 60:3 64:1 70:2 80:1 120:1
3d5 16 | -54:2 -40:2 -32:1 -20:6 -8:1 -6:1 0:2 6:1 10:2 16:1 24:2 30:1 40:4 | -27:2 -20:1 -12:1 -3:1 0:10 12:1 15:3 20:3 24:1 30:1 32:1 60:1 | -54:2 -40:1 -24:1 -6:1 0:10 24:1 30:3 40:3 48:1 60:1 64:1 120:1
3d5 32 | -100:1 -84:1 -78:1 -70:2 -64:1 -60:5 -54:2 -50:3 -48:1 -40:3 -32:2 -30:13 -24:1 -20:7 -18:1 -6:2 0:3 6:1 24:2 30:1 40:2 | -50:1 -42:1 -39:1 -35:2 -32:1 -30:4 -27:2 -24:1 -20:6 -15:13 -12:3 -3:3 0:10 10:1 12:1 15:1 24:1 30:1 32:1 60:1 | -100:1 -84:1 -78:1 -70:2 -64:1 -60:4 -54:2 -48:1 -40:6 -30:13 -24:3 -6:3 0:10 20:1 24:1 30:1 48:1 60:1 64:1 120:1
3d5 64 | -144:1 -132:1 -120:1 -112:1 -108:2 -100:2 -96:1 -90:3 -84:8 -80:3 -78:6 -70:8 -64:5 -60:14 -54:4 -50:6 -42:1 -40:11 -32:1 -30:14 -24:1 -20:9 -18:1 -6:2 0:2 6:1 24:2 30:1 40:2 | -72:1 -66:1 -60:1 -56:1 -54:2 -50:2 -48:1 -45:3 -42:8 -40:3 -39:6 -35:8 -32:5 -30:11 -27:4 -20:17 -15:18 -12:2 -3:3 0:11 12:1 15:1 24:1 30:1 32:1 60:1 | -144:1 -132:1 -120:1 -112:1 -108:2 -100:2 -96:1 -90:3 -84:8 -80:3 -78:6 -70:8 -64:5 -60:11 -54:4 -40:17 -30:18 -24:2 -6:3 0:11 24:1 30:1 48:1 60:1 64:1 120:1
3d5 128 | -144:1 -132:8 -120:9 -112:1 -108:5 -100:8 -96:1 -88:1 -84:37 -80:3 -78:6 -70:12 -66:3 -64:10 -60:35 -54:4 -50:12 -48:1 -42:1 -40:22 -32:1 -30:22 -24:1 -20:16 -18:1 -6:2 0:2 6:1 24:2 30:1 40:2 | -72:1 -66:8 -60:9 -56:1 -54:5 -50:8 -48:1 -44:1 -42:37 -40:3 -39:6 -35:12 -32:10 -30:36 -27:4 -24:1 -20:34 -15:25 -12:2 -3:3 0:18 12:1 15:1 24:1 30:1 32:1 60:1 | -144:1 -132:8 -120:9 -112:1 -108:5 -100:8 -96:1 -88:1 -84:37 -80:3 -78:6 -70:12 -64:10 -60:36 -54:4 -48:1 -40:34 -30:25 -24:2 -6:3 0:18 24:1 30:1 48:1 60:1 64:1 120:1
3d5 256 | -144:7 -132:26 -120:19 -112:2 -108:4 -100:13 -96:1 -84:100 -80:7 -78:6 -70:30 -66:4 -64:21 -60:78 -54:4 -50:22 -42:1 -40:41 -32:1 -30:36 -24:1 -20:31 -18:1 -6:2 0:2 6:1 24:2 30:1 40:2 | -72:7 -66:26 -60:19 -56:2 -54:4 -50:13 -48:1 -42:100 -40:7 -39:6 -35:30 -32:21 -30:81 -27:4 -20:63 -15:38 -12:2 -3:3 0:33 12:1 15:1 24:1 30:1 32:1 60:1 | -144:7 -132:26 -120:19 -112:2 -108:4 -100:13 -96:1 -84:100 -80:7 -78:6 -70:30 -64:21 -60:81 -54:4 -40:63 -30:38 -24:2 -6:3 0:33 24:1 30:1 48:1 60:1 64:1 120:1
3d5 512 | -144:22 -132:60 -120:34 -112:2 -108:4 -100:27 -96:1 -88:1 -84:228 -80:14 -78:6 -70:55 -66:4 -64:42 -60:163 -54:4 -50:44 -48:1 -42:1 -40:85 -32:1 -30:65 -24:1 -20:59 -18:1 -6:2 0:2 6:1 24:2 30:1 40:2 | -72:22 -66:60 -60:34 -56:2 -54:4 -50:27 -48:1 -44:1 -42:228 -40:14 -39:6 -35:55 -32:42 -30:166 -27:4 -24:1 -20:129 -15:67 -12:2 -3:3 0:61 12:1 15:1 24:1 30:1 32:1 60:1 | -144:22 -132:60 -120:34 -112:2 -108:4 -100:27 -96:1 -88:1 -84:228 -80:14 -78:6 -70:55 -64:42 -60:166 -54:4 -48:1 -40:129 -30:67 -24:2 -6:3 0:61 24:1 30:1 48:1 60:1 64:1 120:1
3d5 1024 | -144:50 -132:129 -120:65 -112:5 -108:4 -100:52 -96:1 -84:484 -80:29 -78:6 -70:115 -66:4 -64:85 -60:334 -54:4 -50:86 -42:1 -40:170 -32:1 -30:121 -24:1 -20:116 -18:1 -6:2 0:2 6:1 24:2 30:1 40:2 | -72:50 -66:129 -60:65 -56:5 -54:4 -50:52 -48:1 -42:484 -40:29 -39:6 -35:115 -32:85 -30:337 -27:4 -20:256 -15:123 -12:2 -3:3 0:118 12:1 15:1 24:1 30:1 32:1 60:1 | -144:50 -132:129 -120:65 -112:5 -108:4 -100:52 -96:1 -84:484 -80:29 -78:6 -70:115 -64:85 -60:337 -54:4 -40:256 -30:123 -24:2 -6:3 0:118 24:1 30:1 48:1 60:1 64:1 120:1
3d5 2048 | -144:107 -132:267 -120:126 -112:9 -108:4 -100:106 -96:1 -88:1 -84:996 -80:56 -78:6 -70:226 -66:4 -64:170 -60:675 -54:4 -50:172 -48:1 -42:1 -40:340 -32:1 -30:236 -24:1 -20:230 -18:1 -6:2 0:2 6:1 24:2 30:1 40:2 | -72:107 -66:267 -60:126 -56:9 -54:4 -50:106 -48:1 -44:1 -42:996 -40:56 -39:6 -35:226 -32:170 -30:678 -27:4 -24:1 -20:512 -15:238 -12:2 -3:3 0:232 12:1 15:1 24:1 30:1 32:1 60:1 | -144:107 -132:267 -120:126 -112:9 -108:4 -100:106 -96:1 -88:1 -84:996 -80:56 -78:6 -70:226 -64:170 -60:678 -54:4 -48:1 -40:512 -30:238 -24:2 -6:3 0:232 24:1 30:1 48:1 60:1 64:1 120:1
5+ 8 | -8:1 0:4 20:2 24:2 40:1 48:2 | 0:1 15:2 20:2 30:4 39:1 40:1 60:1 | 0:1 30:2 40:2 60:4 78:1 80:1 120:1
5+ 16 | -50:1 -48:2 -40:2 -32:1 -30:4 -24:2 -20:5 0:3 20:1 24:1 40:1 48:2 | -24:2 -20:1 -15:5 -12:3 0:6 5:1 10:1 15:1 30:2 39:1 40:1 60:1 | -48:2 -40:1 -30:5 -24:3 0:6 10:1 20:1 30:1 60:2 78:1 80:1 120:1
5+ 32 | -90:1 -84:1 -70:1 -60:10 -54:1 -50:6 -40:3 -30:11 -24:2 -20:8 -18:1 0:2 20:1 24:1 40:1 48:2 | -45:1 -42:1 -35:1 -30:8 -27:1 -20:8 -15:11 -12:2 -3:1 0:12 15:1 30:2 39:1 40:1 60:1 | -90:1 -84:1 -70:1 -60:8 -54:1 -40:8 -30:11 -24:2 -6:1 0:12 30:1 60:2 78:1 80:1 120:1
5+ 64 | -132:1 -120:2 -112:1 -108:2 -100:3 -84:4 -78:5 -72:1 -70:1 -64:5 -60:21 -54:2 -50:12 -42:1 -40:8 -30:10 -24:2 -20:19 -18:1 0:1 20:1 24:1 40:1 48:2 | -66:1 -60:2 -56:1 -54:2 -50:3 -42:4 -39:5 -36:1 -35:1 -32:5 -30:19 -27:2 -20:18 -18:1 -15:12 -12:2 -3:1 0:22 15:1 30:1 39:1 40:1 60:1 | -132:1 -120:2 -112:1 -108:2 -100:3 -84:4 -78:5 -72:1 -70:1 -64:5 -60:19 -54:2 -40:18 -36:1 -30:12 -24:2 -6:1 0:22 30:1 60:1 78:1 80:1 120:1
5+ 128 | -144:2 -132:4 -120:7 -112:1 -108:2 -100:6 -84:20 -78:5 -72:1 -70:1 -64:7 -60:54 -54:2 -50:24 -42:1 -40:15 -30:16 -24:2 -20:39 -18:1 0:1 20:1 24:1 40:1 48:2 | -72:2 -66:4 -60:7 -56:1 -54:2 -50:6 -42:20 -39:5 -36:1 -35:1 -32:7 -30:52 -27:2 -20:36 -18:1 -15:18 -12:2 -3:1 0:43 15:1 30:1 39:1 40:1 60:1 | -144:2 -132:4 -120:7 -112:1 -108:2 -100:6 -84:20 -78:5 -72:1 -70:1 -64:7 -60:52 -54:2 -40:36 -36:1 -30:18 -24:2 -6:1 0:43 30:1 60:1 78:1 80:1 120:1
5+ 256 | -144:4 -132:15 -120:13 -112:3 -108:2 -100:10 -84:54 -78:5 -72:1 -64:14 -60:109 -54:2 -50:51 -48:2 -42:1 -40:34 -30:27 -24:2 -20:76 -18:1 0:2 20:1 24:1 40:1 48:2 | -72:4 -66:15 -60:13 -56:3 -54:2 -50:10 -42:54 -39:5 -36:1 -32:14 -30:107 -27:2 -24:2 -20:77 -18:1 -15:29 -12:2 -3:1 0:85 15:1 30:2 39:1 40:1 60:1 | -144:4 -132:15 -120:13 -112:3 -108:2 -100:10 -84:54 -78:5 -72:1 -64:14 -60:107 -54:2 -48:2 -40:77 -36:1 -30:29 -24:2 -6:1 0:85 30:1 60:2 78:1 80:1 120:1
5+ 512 | -144:8 -132:39 -120:24 -112:5 -108:2 -100:20 -84:121 -78:5 -72:1 -64:30 -60:223 -54:2 -50:102 -42:1 -40:66 -30:57 -24:2 -20:152 -18:1 0:2 20:1 24:1 40:1 48:2 | -72:8 -66:39 -60:24 -56:5 -54:2 -50:20 -42:121 -39:5 -36:1 -32:30 -30:221 -27:2 -20:152 -18:1 -15:59 -12:2 -3:1 0:169 15:1 30:2 39:1 40:1 60:1 | -144:8 -132:39 -120:24 -112:5 -108:2 -100:20 -84:121 -78:5 -72:1 -64:30 -60:221 -54:2 -40:152 -36:1 -30:59 -24:2 -6:1 0:169 30:1 60:2 78:1 80:1 120:1
5+ 1024 | -144:18 -132:80 -120:49 -112:10 -108:2 -100:42 -84:254 -78:5 -72:1 -70:1 -64:61 -60:454 -54:2 -50:204 -42:1 -40:133 -30:106 -24:2 -20:307 -18:1 0:1 20:1 24:1 40:1 48:2 | -72:18 -66:80 -60:49 -56:10 -54:2 -50:42 -42:254 -39:5 -36:1 -35:1 -32:61 -30:452 -27:2 -20:306 -18:1 -15:108 -12:2 -3:1 0:339 15:1 30:1 39:1 40:1 60:1 | -144:18 -132:80 -120:49 -112:10 -108:2 -100:42 -84:254 -78:5 -72:1 -70:1 -64:61 -60:452 -54:2 -40:306 -36:1 -30:108 -24:2 -6:1 0:339 30:1 60:1 78:1 80:1 120:1
5+ 2048 | -144:36 -132:166 -120:99 -112:21 -108:2 -100:82 -84:520 -78:5 -72:1 -70:1 -64:122 -60:917 -54:2 -50:408 -42:1 -40:265 -30:208 -24:2 -20:615 -18:1 0:1 20:1 24:1 40:1 48:2 | -72:36 -66:166 -60:99 -56:21 -54:2 -50:82 -42:520 -39:5 -36:1 -35:1 -32:122 -30:915 -27:2 -20:612 -18:1 -15:210 -12:2 -3:1 0:677 15:1 30:1 39:1 40:1 60:1 | -144:36 -132:166 -120:99 -112:21 -108:2 -100:82 -84:520 -78:5 -72:1 -70:1 -64:122 -60:915 -54:2 -40:612 -36:1 -30:210 -24:2 -6:1 0:677 30:1 60:1 78:1 80:1 120:1
CF1 8 | -24:1 0:2 24:3 30:2 40:2 48:1 60:1 | -12:1 20:2 28:2 30:1 35:1 39:1 40:1 45:1 55:1 60:1 | -24:1 40:2 56:2 60:1 70:1 78:1 80:1 90:1 110:1 120:1
CF1 16 | -56:1 -50:2 -48:1 -42:1 -30:1 -24:1 -20:2 -10:1 0:5 6:1 12:2 16:1 20:2 24:1 30:1 36:1 40:2 48:1 60:1 | -24:1 -20:2 -15:2 -12:1 -10:1 0:4 5:1 12:2 15:2 18:1 20:3 24:1 25:1 28:1 30:2 40:1 50:1 60:1 | -48:1 -40:2 -30:2 -24:1 -20:1 0:4 10:1 24:2 30:2 36:1 40:3 48:1 50:1 56:1 60:2 80:1 100:1 120:1
CF1 32 | -90:1 -70:1 -66:4 -64:1 -60:6 -54:1 -50:10 -48:3 -42:2 -40:3 -30:3 -24:3 -20:4 -12:2 -10:1 0:4 6:2 12:2 24:1 30:2 36:1 40:1 48:2 | -45:1 -35:1 -32:1 -30:4 -27:2 -24:5 -20:10 -15:7 -12:3 -10:1 -3:1 0:8 3:1 5:3 12:3 18:1 20:1 24:1 28:1 30:3 36:1 40:1 | -90:1 -70:1 -64:1 -60:4 -54:2 -48:5 -40:10 -30:7 -24:3 -20:1 -6:1 0:8 6:1 10:3 24:3 36:1 40:1 48:1 56:1 60:3 72:1 80:1
CF1 64 | -100:1 -96:1 -90:4 -88:1 -84:1 -72:7 -70:15 -66:15 -60:19 -54:3 -50:13 -48:4 -42:6 -40:6 -30:3 -24:4 -20:2 -12:2 -10:1 0:5 6:1 12:2 16:1 24:1 30:1 36:1 40:2 48:2 | -50:1 -48:1 -45:4 -44:1 -42:1 -36:4 -35:15 -30:26 -27:6 -24:9 -20:12 -15:11 -12:7 -5:2 -3:1 0:10 3:1 12:2 18:1 20:2 24:1 28:1 30:2 36:1 40:1 50:1 | -100:1 -96:1 -90:4 -88:1 -84:1 -72:4 -70:15 -60:26 -54:6 -48:9 -40:12 -30:11 -24:7 -10:2 -6:1 0:10 6:1 24:2 36:1 40:2 48:1 56:1 60:2 72:1 80:1 100:1
CF1 128 | -120:4 -108:1 -100:4 -96:5 -90:13 -88:1 -84:17 -78:3 -72:21 -70:37 -66:29 -60:37 -54:3 -50:23 -48:7 -42:7 -40:11 -30:3 -24:4 -20:1 -12:2 -10:1 0:8 6:1 12:2 24:1 30:2 36:1 40:1 48:2 | -60:4 -54:1 -50:4 -48:5 -45:13 -44:1 -42:17 -39:3 -36:16 -35:37 -30:48 -27:11 -24:14 -20:23 -18:2 -15:18 -12:7 -3:1 0:15 3:1 12:2 18:1 20:1 24:1 28:1 30:3 36:1 40:1 | -120:4 -108:1 -100:4 -96:5 -90:13 -88:1 -84:17 -78:3 -72:16 -70:37 -60:48 -54:11 -48:14 -40:23 -36:2 -30:18 -24:7 -6:1 0:15 6:1 24:2 36:1 40:1 48:1 56:1 60:3 72:1 80:1
CF1 256 | -120:12 -108:5 -100:8 -96:18 -90:29 -88:1 -84:55 -78:10 -72:44 -70:74 -66:52 -60:80 -54:4 -50:48 -48:8 -42:8 -40:22 -30:3 -24:6 -12:2 -10:1 0:7 6:1 12:2 16:1 24:1 30:1 36:1 40:2 48:2 | -60:12 -54:5 -50:8 -48:18 -45:29 -44:1 -42:55 -39:10 -36:35 -35:74 -30:99 -27:19 -24:19 -20:46 -18:2 -15:36 -12:9 -3:1 0:17 3:1 12:2 18:1 20:2 24:1 28:1 30:2 36:1 40:1 50:1 | -120:12 -108:5 -100:8 -96:18 -90:29 -88:1 -84:55 -78:10 -72:35 -70:74 -60:99 -54:19 -48:19 -40:46 -36:2 -30:36 -24:9 -6:1 0:17 6:1 24:2 36:1 40:2 48:1 56:1 60:2 72:1 80:1 100:1
CF1 511 | -120:27 -108:13 -100:17 -96:47 -90:57 -84:130 -78:26 -72:90 -70:154 -66:101 -60:165 -54:4 -50:95 -48:9 -42:7 -40:43 -30:5 -24:6 -20:1 -12:2 -10:1 0:9 6:1 12:1 24:1 30:2 36:1 40:1 48:2 | -60:27 -54:13 -50:17 -48:47 -45:57 -42:130 -39:26 -36:73 -35:154 -30:200 -27:36 -24:28 -20:91 -18:2 -15:68 -12:9 -3:1 0:28 3:1 12:2 15:1 20:1 24:1 28:1 30:2 36:1 40:1 | -120:27 -108:13 -100:17 -96:47 -90:57 -84:130 -78:26 -72:73 -70:154 -60:200 -54:36 -48:28 -40:91 -36:2 -30:68 -24:9 -6:1 0:28 6:1 24:2 30:1 40:1 48:1 56:1 60:2 72:1 80:1
CF1 512 | -120:28 -108:13 -100:16 -96:47 -90:57 -88:1 -84:130 -78:26 -72:90 -70:153 -66:101 -60:165 -54:4 -50:95 -48:10 -42:7 -40:43 -30:4 -24:6 -20:1 -12:2 -10:1 0:10 6:1 12:2 24:1 30:2 36:1 40:1 48:2 | -60:28 -54:13 -50:16 -48:47 -45:57 -44:1 -42:130 -39:26 -36:73 -35:153 -30:200 -27:36 -24:29 -20:91 -18:2 -15:67 -12:9 -3:1 0:29 3:1 12:2 18:1 20:1 24:1 28:1 30:3 36:1 40:1 | -120:28 -108:13 -100:16 -96:47 -90:57 -88:1 -84:130 -78:26 -72:73 -70:153 -60:200 -54:36 -48:29 -40:91 -36:2 -30:67 -24:9 -6:1 0:29 6:1 24:2 36:1 40:1 48:1 56:1 60:3 72:1 80:1
CF1 767 | -132:16 -120:20 -112:8 -108:52 -102:8 -96:52 -90:29 -88:16 -84:191 -78:34 -72:145 -70:63 -66:86 -64:63 -60:178 -54:4 -50:110 -48:10 -42:7 -40:21 -30:4 -24:6 -20:255 -12:2 -10:1 -8:1 0:12 6:1 12:1 24:1 30:1 36:1 40:1 48:2 | -66:16 -60:20 -56:8 -54:52 -51:8 -48:52 -45:29 -44:16 -42:191 -39:34 -36:120 -35:63 -32:63 -30:214 -27:20 -24:37 -20:108 -18:2 -15:51 -12:9 -3:1 0:277 3:1 12:2 20:1 24:1 28:1 30:2 36:1 40:2 | -132:16 -120:20 -112:8 -108:52 -102:8 -96:52 -90:29 -88:16 -84:191 -78:34 -72:120 -70:63 -64:63 -60:214 -54:20 -48:37 -40:108 -36:2 -30:51 -24:9 -6:1 0:277 6:1 24:2 40:1 48:1 56:1 60:2 72:1 80:2
CF1 1023 | -120:60 -108:29 -100:32 -96:104 -90:117 -84:284 -78:57 -72:185 -70:307 -66:196 -60:336 -54:5 -50:192 -48:10 -42:8 -40:85 -30:5 -24:7 -12:2 -10:1 -6:1 0:11 6:1 12:1 24:1 30:1 36:1 40:1 48:2 | -60:60 -54:29 -50:32 -48:104 -45:117 -42:284 -39:57 -36:152 -35:307 -30:403 -27:68 -24:45 -20:181 -18:2 -15:134 -12:10 -3:2 0:44 3:1 12:2 15:1 20:1 24:1 28:1 30:2 36:1 40:1 | -120:60 -108:29 -100:32 -96:104 -90:117 -84:284 -78:57 -72:152 -70:307 -60:403 -54:68 -48:45 -40:181 -36:2 -30:134 -24:10 -6:2 0:44 6:1 24:2 30:1 40:1 48:1 56:1 60:2 72:1 80:1
CF1 1024 | -120:60 -108:29 -100:32 -96:104 -90:117 -88:1 -84:284 -78:57 -72:185 -70:306 -66:196 -60:336 -54:5 -50:192 -48:11 -42:8 -40:86 -30:4 -24:8 -12:2 -10:1 0:9 6:1 12:2 16:1 24:1 30:1 36:1 40:2 48:2 | -60:60 -54:29 -50:32 -48:104 -45:117 -44:1 -42:284 -39:57 -36:152 -35:306 -30:403 -27:68 -24:46 -20:182 -18:2 -15:133 -12:11 -3:1 0:43 3:1 12:2 18:1 20:2 24:1 28:1 30:2 36:1 40:1 50:1 | -120:60 -108:29 -100:32 -96:104 -90:117 -88:1 -84:284 -78:57 -72:152 -70:306 -60:403 -54:68 -48:46 -40:182 -36:2 -30:133 -24:11 -6:1 0:43 6:1 24:2 36:1 40:2 48:1 56:1 60:2 72:1 80:1 100:1
CF1 1535 | -132:32 -120:44 -112:16 -108:109 -102:16 -96:114 -90:59 -88:33 -84:406 -78:73 -72:296 -70:121 -66:165 -64:126 -60:363 -54:5 -50:224 -48:11 -42:8 -40:43 -30:4 -24:8 -20:510 -12:2 -10:1 -8:1 0:10 6:1 12:1 16:1 24:1 30:1 36:1 40:2 48:2 | -66:32 -60:44 -56:16 -54:109 -51:16 -48:114 -45:59 -44:33 -42:406 -39:73 -36:247 -35:121 -32:126 -30:431 -27:36 -24:62 -20:219 -18:2 -15:101 -12:11 -3:1 0:538 3:1 12:2 20:3 24:1 28:1 30:2 36:1 40:2 | -132:32 -120:44 -112:16 -108:109 -102:16 -96:114 -90:59 -88:33 -84:406 -78:73 -72:247 -70:121 -64:126 -60:431 -54:36 -48:62 -40:219 -36:2 -30:101 -24:11 -6:1 0:538 6:1 24:2 40:3 48:1 56:1 60:2 72:1 80:2
CF1 2047 | -120:124 -108:61 -100:63 -96:221 -90:233 -84:591 -80:1 -78:121 -72:375 -70:618 -66:389 -60:677 -54:5 -50:383 -48:12 -42:7 -40:171 -30:6 -24:8 -20:1 -12:2 -10:1 0:11 6:1 12:1 24:1 30:2 36:1 40:1 48:2 | -60:124 -54:61 -50:63 -48:221 -45:233 -42:591 -40:1 -39:121 -36:310 -35:618 -30:808 -27:133 -24:79 -20:363 -18:2 -15:261 -12:11 -3:1 0:78 3:1 12:2 15:1 20:1 24:1 28:1 30:2 36:1 40:1 | -120:124 -108:61 -100:63 -96:221 -90:233 -84:591 -80:1 -78:121 -72:310 -70:618 -60:808 -54:133 -48:79 -40:363 -36:2 -30:261 -24:11 -6:1 0:78 6:1 24:2 30:1 40:1 48:1 56:1 60:2 72:1 80:1
CF1 2048 | -120:124 -108:61 -100:64 -96:221 -90:233 -88:1 -84:591 -78:121 -72:375 -70:617 -66:389 -60:677 -54:5 -50:383 -48:13 -42:7 -40:171 -30:5 -24:8 -20:1 -12:2 -10:1 0:12 6:1 12:2 24:1 30:2 36:1 40:1 48:2 | -60:124 -54:61 -50:64 -48:221 -45:233 -44:1 -42:591 -39:121 -36:310 -35:617 -30:808 -27:133 -24:80 -20:363 -18:2 -15:260 -12:11 -3:1 0:79 3:1 12:2 18:1 20:1 24:1 28:1 30:3 36:1 40:1 | -120:124 -108:61 -100:64 -96:221 -90:233 -88:1 -84:591 -78:121 -72:310 -70:617 -60:808 -54:133 -48:80 -40:363 -36:2 -30:260 -24:11 -6:1 0:79 6:1 24:2 36:1 40:1 48:1 56:1 60:3 72:1 80:1
family | edges per vertex | mean k0 kHalf LLY
D 3/2 -1/3 -5/48 -5/24
3+ 11/6 -2381/3960 -1163/3960 -1163/1980
3- 11/6 -2381/3960 -1163/3960 -1163/1980
3d5 11/6 -2381/3960 -1163/3960 -1163/1980
5+ 17/10 -634/1275 -1153/5100 -1153/2550
CF1 partial flag | lost mass | k0 [lo hi] kHalf [lo hi] LLY [lo hi]
CF1 0 9/16777216 -4875185809/8053063680 -4875167089/8053063680 -4610954201/16106127360 -4610916761/16106127360 -4610944841/8053063680 -4610926121/8053063680
CF1 1 23/50331648 -3994847007/7381975040 -3994831487/7381975040 -164044499/671088640 -1804473969/7381975040 -1804485609/3690987520 -1804477849/3690987520
```

## Referee Certification Record

- **Verdict.** `STAGE-2 CERTIFIED WITH ERRATA` (Wave 152 cross-model hostile refereeing of Candidate Dossier #56; Stage-1 Wave 128A, Continents 179–180, Tests 206–207). **0 fatal errors, 5 errata (`E1–E5`), 12 minor notes (`M1–M12`).**
- **Integrity.**
  - The frozen statement digest `9932b904…c74f` was verified, and 35/35 manifest digests were verified.
  - The Stage-1 replay exits 0 in about 6 s under the 240 MB / 12 s cap. It regenerates all 7 certificates and reassembles the manuscript byte-identically.
  - The Stage-1 driver was **not** relocation-safe (`E1`): a relocated copy with a tampered C source printed PASS because the driver verified the original location. The path-free driver passes cleanly in two fresh locations. With the manifest re-hashed each time, it detects a certificate digit, a 12,288-row table byte, a manuscript prose edit, an assertion change and an output-changing script edit. It also rejects an unhashed source edit and a wrong repository root. A perturbed search seed fails closed (`M1`). An edit that only weakens an assertion, without changing any output, passes. That is inherent to self-replay (`M2`).
- **Independent recomputation.** The referee wrote clean-room C11 and standard-library Python code from the definitions alone, without opening any Stage-1 source. Every job ran under `(ulimit -v 240000 && timeout 12s …)` and exited 0. The checks span 40 families: about 22,000 exact row-level and value-level comparisons, plus 22.2 million edge-level curvature evaluations. There were **0 unexplained mismatches**.
  - **C179, operator spectrum.** All 450 cuts (classes, exact Schmidt rank, purity) reproduce from an exact Gram matrix with Fraction elimination. Bijectivity of \(F_t\) was confirmed through \(t=14\), and the costs reproduce on all 20 rows.
  - **C179, Clifford and magic.** Non-Clifford widths \(3,4,3,3,3\) and all five witnesses reproduce. The cube counts \(2^{4t-M_2}\) reproduce on 60/60 rows. They were confirmed by brute force from the definition for \(t\le7\), and against the full Pauli fourth-moment sum for \(t\le6\).
  - **C179, block maxima.** The maxima reproduce on 50/50 entries, with the full maximization over all \(c\) and odd \(u\) at \(l=7\). They are \(5828608\) for tripling and \(6452224\) for \(5+\), and every printed attaining pair attains its maximum. The constants were checked by 11 exact integer comparisons.
  - **C179, channels.** \(\dim\operatorname{Fix}=1+\tau\) holds on 87/87 pairs by orbit counting. The peripheral dimension \(1+\tau e\) holds on 87/87 by counting orbits of the normal closure of \(A^{-1}B\). The census is \(37\) rows with \(e>1\) and \(25\) with \(e\) even.
  - **C179, block decomposition.** The decomposition was confirmed as an exact trace identity for \(n=1..p^2\) at all 17 pairs with \(p\le31\), which fixes the full spectrum.
  - **C179, gaps.** All 348 gap values lie strictly inside their printed intervals. They were computed by a Hessenberg and Francis QR code in long double and binary128, with the two precisions agreeing to \(3.5\cdot10^{-18}\) and power sums matching exact traces to \(2\cdot10^{-24}\). The minima are unique at \((5,7)\).
  - **C179, ramified lift.** Kraus completeness, \(\mathcal E(I)\), simple eigenvalue 1 and all other moduli equal to \(1/2\) were checked exactly for \(k=1..5\).
  - **C180, Cayley and trees.** The Cayley girths 10 and 12 and the word counts reproduce, and \(K=(-1,-1/2,-1)\) holds on 56 sampled edges. All tree values reproduce.
  - **C180, prime graphs.** All 87 \(S_p\) rows (16,527 edges) reproduce, with zero violations of the exceptional-edge iff and of strict increase.
  - **C180, clippings.** All 59 printed clipping rows and **all 12,288** rows of the full table were recomputed with an exact primal min-cost-flow solver. Their normalized digest equals the printed SHA-256. A second solver (Fractions, BFS distances, cycle cancelling) reproduces 286 rows, and \(\kappa_{\rm LLY}=10\kappa_{9/10}=5\kappa_{4/5}=2\kappa_{1/2}\) holds on every edge (`M3`).
  - **C180, fusion limits.** Exact totals at \(N=kL^2\) (up to \(5\cdot10^6\)) are exactly affine in \(k\) and return the claimed densities and all five limit triples (`M9`). The CF1 means at \(J\le24\) extrapolate into all six printed enclosures, on opposite sides of \(-2381/3960\).
  - **C180, fixed codes and displacement.** The fixed counts reproduce through \(k=64\) for all five laws (brute force through \(k=12\)), and the families \(-2^j,\ 2^j/3\) are fixed. \(N_{k+3}\le6N_k\) holds through 64. The exact values \((1/3,1/7)\) and \((11/96,37/1792)\), the \(3+\) enclosures (width \(<10^{-34}\)), the decimals and the baselines all reproduce.
  - **C180, Gate-0 controls.** All ten control cycles, the swap witness, the ray (123 edits, 313 bits) and the lift \(D=1+2^{80}\cdot5005\) reproduce.
- **Dependency audit.**
  - Every internal `[R]` citation was located. The repaired anchors are listed in `E4`.
  - Prior-art overlaps with Dossiers #28, #33, #34, #36, #47, #48, #49, #51, #54 and #55 are recorded in the crosswalk (`E2`).
  - The tree means inherit (Merge) and D8 through Dossier #12 (`E3`).
  - No contradiction with the Elimination Filter or any certified dossier was found. The Cayley word counts agree with the relator list of Dossier #48, and the fixed counts with Dossier #28.
- **Absorbed errata.**
  - `E1` A path-free, relocatable replay. The Stage-1 driver falsely passed a tampered relocated copy.
  - `E2` A prior-art crosswalk. The fixed-set dimension bound \(\log_2 6/3\) is superseded by dimension zero (Dossier #28 Theorem N). The girths, the fixed-point families, the non-Clifford widths, the \(r\le1\) transport coefficients and the classical channel singular values were already certified. The "untouched continents" framing is withdrawn.
  - `E3` An external dependency map, including the inherited (Merge) and D8 chain for the inverse-tree means and standard literature citations: Leone–Oliviero–Hamma, Ollivier, Lin–Lu–Yau, and Bourne–Cushing–Liu–Münch–Peyerimhoff.
  - `E4` Citation repairs:
    - Dossier #11 Theorem 11.2 is numbered Theorems 85.1–85.2 in its body, and C118 is in Dossier #25.
    - The lift control belongs to Dossier #47 (Tests 188–189), and Test 97 is a control, not a filter row.
    - F11 comes from Test 108 / Dossier #10.
    - The scope paragraph now describes C161 correctly as Bakry–Émery \(\Gamma_2\) of the symmetrized adjoint, and C162 completely.
  - `E5` A corrected summary. The primal cross-check covered 42 clippings and 9 modular graphs at Stage 1. The raw sphere mean is an iff with the ratio limit open. Exhaustiveness of the fixed-point families is not claimed. The \(T\)-count bound carries its scope conditions. "All equal" refers to the limiting means.
- **Absorbed minor notes.**
  - `M1` Seeds fail closed.
  - `M2` A self-replay cannot detect an assertion-only weakening.
  - `M3` LLY equals twice the half-lazy value, by idleness linearity.
  - `M4` The \(T\)-count bound (at most one bit per \(T\) gate) is valid but not sharp.
  - `M5` The §179.2 entropy-rate proofs (Shannon input lemma, weighted pressure identity, quintuple projections) are compressed. They were read at sketch level.
  - `M6` \(P\) has exact zero eigenvalues in 57/87 pairs. The zero-root stripping step in the gap certificate is therefore needed, and it is harmless.
  - `M7` The "two disk tests" are the Schur–Cohn/Jury reduction.
  - `M8` Notation overloads: \(\pi\) is both the uniformizer and the number \(\pi\). \(H\) is the subgroup, the polynomial \(H(X)\) and the gray map. \(P\) is the classical kernel, a Pauli string and the pressure \(P_a\). \(t\) is the width and the channel time, and \(\tau\) is the index.
  - `M9` The exact fusion limits rest on the rational-quadrature argument. The referee's affinity check is strong evidence at five points per family, not an independent proof. The CF1 enclosures were confirmed numerically, not by re-running the cylinder certificate.
  - `M10` The lift parameters are \(L=80\) and \(M=5005\).
  - `M11` For the four laws with finite fixed sets, \(N_k\) counts shifted prefixes \(2^{k-j}\cdot(\text{odd fixed code})\). Only 0 is a genuine \(\mathbb Z_2\) fixed point.
  - `M12` Public-repository hygiene: no absolute paths, Stage-1 file names or internal labels.
  - Autopsy and STATUS wording (`E2` and `E5` there) is referred to the maintainers' reconciliation pass.
- **Residual trust.**
  - The paper proofs were read by the referee, with no kernel check.
  - The analytic entropy-gain steps of §179.2, and the claim that the Jordan structure is preserved by the channel block decomposition (verified here only as a spectral identity), were read as proofs, not recomputed.
  - The inverse-tree means are conditional on the repository's (Merge) and D8 inputs.
  - The intermediate quintuple constants, the CF1 collision constant \(B_2\) and the inverse-tree ratio limit remain open (`[H]`).
