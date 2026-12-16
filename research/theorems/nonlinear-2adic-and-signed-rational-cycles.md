# Stage-2 Certified Dossier #37 — Nonlinear 2-Adic Isometric Shifts and the Two Signs of Rational Collatz Cycles (Continents 143–144)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA` (Stage-1 Wave 119B + Cross-Model Hostile Referee Certification Wave 133, errata `E1–E3` absorbed; see the Referee Certification Record).** Paper mathematics with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
>
> **External dependency map (`[R]`):**
> - **(AKY)** V. Anashin, A. Khrennikov and E. Yurova, *Ergodicity criteria for non-expanding transformations of 2-adic spheres*, [§2, Theorems 2.1–2.2](https://arxiv.org/pdf/1205.0615). Terminology and the finite-permutation criterion only. Checked on source. Theorem 143.1, including its Mahler-coefficient form, is proved in full here.
> - **(Sub)** Schlickewei's \(p\)-adic Subspace Theorem in the form of J.-H. Evertse, [*The p-adic Subspace Theorem*, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf), with \(r=n=2\) and places \(\{\infty,2\}\). Used only in Theorem 143.2, which is therefore ineffective. Checked on source. Hypotheses: forms in general position with algebraic coefficients, here \(X,Y\) at \(\infty\) and \(X-\xi Y,Y\) at 2.
> - **(Lag)** J. C. Lagarias, *The set of rational cycles for the 3x+1 problem*, Acta Arith. **56** (1990), 33–53, §3.2: the two-logarithm bound (20). This is the only Diophantine input to the upper halves of Theorems 144.3–144.5. The locator was not reopened at Stage 2 because the host refuses automated access (`M2`). The inequality is a standard consequence of Baker's theory; compare (BW) in [Dossier #36](./optimal-transport-and-continued-fractions.md).
> - **Repository inputs (`E3`).**
>   - [Dossier #30](./canonical-wraps-and-rational-denominators.md) (Stage-1 Wave 115A), §§128.2–128.5 and §128.6: the fixed-weight sieve (its Theorem 128.2 is the sign-free source of (15)) and the plus-side multiplicity constructions. **Dossier #30 contains a conditional block (§127.6) resting on Dossier #7 Theorem B, which carries an External-Review Flag.** Everything imported here lies in its unconditional Part II.
>   - [Dossier #32](./coalescence-and-entire-dynamics.md) (Stage-1 Wave 116A), §§1–2: the mismatch clock. **Dossier #32 §5 is conditional on an external-review recommendation (D21).** The imported §§1–2 are explicitly unconditional there.
>   - The Theorem M table of [Dossier #21](./rotating-local-limit-and-fusion-graphs.md) (rows F-REC, F-LOC), the [Theorem M autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, and [`docs/STATUS.md`](../../docs/STATUS.md) Tests 59, 64, 76, 93, 94, 116, 117, 133, 138, 153, 155, 158 and 167. Audit vocabulary and scope only. Dossier #21's external-review recommendation (existence of the basin density, its §§4.1–4.2) is not used.
>
> **Conditionality:** none beyond the published inputs above. Theorem 143.2 uses (Sub). The upper halves of Theorems 144.3, 144.4 and 144.5 use (Lag). Theorems 143.1, 143.3, 143.4, 144.1 and 144.2 are unconditional. Theorem 143.4 is a paper proof with one finite transition-graph certificate. **No statement depends on a flagged repository result.**
>
> **Scope boundary:** permanent theory and fast-kill controls. Part I concerns isometric nonlinear deformations of the binary shift and their real dynamics. Part II concerns rational cycles of \(x\mapsto(3x\pm d)/2\) counted by exact denominator. Every mechanism is tested against \(3x-1\), \(3x+5\), \(5x+1\), a carry-free \(\mathbb F_2[z]\) control and sparse edits. Both proposed Gate-0 implications are killed. Nothing here proves or refutes cycle-freeness or non-divergence of the \(3x+1\) map. Stage-1 record: [`wave119b-c143-nonlinear-2adic-and-c144-signed-rational-cycles.md`](../autopsies/wave119b-c143-nonlinear-2adic-and-c144-signed-rational-cycles.md).
>
> **Notation note:** \(T_g\) is the perturbed binary map in Part I and \(T_{\epsilon d}\) the affine shortcut in Part II. \(A,R,J,G,V\) are masks in Part I, while \(A_\epsilon(X)\) is a cumulative offset count in §9. \(D=2^S-3^K\) and \(G=|D|\) in Part II. Each meaning is fixed within its part.

[H] **The integer Collatz conjecture remains open.** The target is the universal assertion in `Collatz/Statement.lean` that every positive natural number reaches 1. [P] In the original problem one may combine an odd step with its forced halving without changing this target. All lengths below count these shortcut steps. A primitive cycle is an orbit of least period, counted once up to rotation. Primitivity of a word and coprimality of its numerator with an offset are separate conditions.

[P] Tags apply to the statement, proof paragraph, display or table they introduce. [P] indicates a mathematical argument, [C] a finite computation and [H] a question, limitation or conjecture. Named external inputs have [R: source and locator] tags, inherited by the results explicitly invoking them. These are paper proofs, with the finite part of one theorem checked by exhaustive integer arithmetic. There is no new Lean code. Write \(\log\) for the natural logarithm, \(\ell=\log_2\), \(v=v_2\), \(v(0)=\infty\), and \(H_2(u)=-u\ell u-(1-u)\ell(1-u)\).

## Results at a glance

* [P] The isometric shift criterion admits **every** compatible perturbation \(2g\) of the odd branch \(3y+2\). It specifies parity histories exactly. Descent in the usual order needs a separate argument.
* [P] With the Subspace Theorem input in §2, both polynomial families have only finitely many bounded odd cores. For large odd inputs, **three odd returns suffice for a power gain even in degree two**. This gives doubly exponential growth in the return count and exponential growth in elapsed time. [H] The proof is ineffective in general.
* [P] Two bitwise minus maps terminate in exactly two cycles each. Their plus counterparts have exact simple-walk height increments despite opposite signs of their one-step spatial drifts. [P][C] Both valuation maps have almost sure synchronous coalescence at **every integral shift** and multiple positive cycles. The proof keeps the information still hidden in long alternating parity suffixes.
* [P] Divisor convolution is exact at every period, also as a nonnegative sum without cutoff. For \(\rho=1/\ell3,\ \eta=H_2(\rho)\), the two cumulative exact-denominator exponents at period \(\le\beta\ell X\) are \(1,\eta\), for every fixed \(\beta\ge1\). The upper bounds use the two-log input in §8. The key negative-side estimate reads a prefix from the cycle minimum at the scale of the reduced denominator.
* [P] With period bounded instead by \(\beta\ell q\), the negative inverse-denominator series converges for every \(\beta\ge1\). For \(\beta>1\) the positive sum grows faster than **every fixed power of \(\log X\)**. A single gap with many simultaneously realizable cancellations suffices. Both cumulative offset counts have exponent **one** at the global cutoff. [H] Convergence of the global negative harmonic weight remains unresolved.
* [C] The entropy is \(0.9499555271883306\ldots\), giving \(\delta_0=1-\eta=0.0500444728116693\ldots\). The small-\(q\) reversal is local. In the direct census the minus sign leads at 18 of the 337 admissible denominators, among them \(1,23,77,139,311\). The plus sign leads at 307, with 12 ties, and wins the full sample (Stage 2, `E1`).

[R: project scope, [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2 and Tests 94, 138, 153, 155, 158 and 167; [Dossier #30](./canonical-wraps-and-rational-denominators.md) §§128.2–128.5; [Dossier #32](./coalescence-and-entire-dynamics.md) §§1–2. All imported statements are unconditional there] The positive fixed-weight sieve and the affine mismatch clock are prior ingredients. The direct scan extends the signed-domain coverage of the positive-start census of [Dossier #30](./canonical-wraps-and-rational-denominators.md) §128.6. We give the requisite arguments below to expose their ranges. The new uses concern delayed nonlinear offsets, the negative chamber, the minimum-prefix bound and weighted sums. The polynomial dynamics here are on ordinary integers, distinct from polynomial rings in positive characteristic. Neither a Syracuse operator spectrum nor a single-bit damage process is used.

## Gate 0 | Two proposed implications

[P] **I.** A second integer cycle supplies two different terminal orbits. A divergent orbit supplies a path avoiding every fixed finite set eventually, by determinism. A proposed obstruction would force any such defect to have positive probability in the Haar meeting experiment or positive density in a fixed-time descent test. The available upper bound on the Haar failure probability for the valuation examples is zero. A winning lower bound would have to be strictly positive. The cycle examples below defeat this inference even with the same spatial drift and stopping law. The sparse control separately tests fixed-time descent against escape.

[P] **II.** A second positive integer cycle gives a primitive word of length \(S\), weight \(K\), positive raw gap \(D=2^S-3^K\), and full cancellation \(D\mid Q\) in §6. At fixed \(S,K\) one orbit costs \(S\) marked words. A winning upper bound on exceptional marked words after removing the known orbit would be \(<S\) for every relevant slice. A power gap between *totals across denominators* does not supply that bound. Even adding one orbit to a fixed fiber changes an eventual cumulative count by only one. The cycle encoder has no divergent-orbit implication.

[H] **Gap ledger.** (1) A pointwise transfer from an exceptional integer to positive detected mass, using the actual integer carries and constant \(+1\), is missing. (2) There is no uniform exclusion at the single large modulus \(D\) where the desired gcd is \(D\). (3) No bound here controls the tail of periods at a fixed denominator. [P] Both proposed proofs stop at Gate 0. The following results stand independently of those implications.

# I. Continent 143

## 1. The binary shift and its exact coefficient test

[P] Give binary sequences distance \(2^{-j}\) at first differing position \(j\), indexed from zero. Use the same distance on \(\mathbb Z_2\) via low bits first. A compatible function is 1-Lipschitz for this distance. Let \(T(2y+i)=f_i(y)\), \(i=0,1\), and put \(\Phi_T(x)_j=T^jx\bmod2\). The integer restrictions on \(f_i\) matter only when passing to an integer orbit. Merely taking nonnegative arguments to integers does not guarantee positive invariance.

**Theorem 143.1 [P].** The following conditions are equivalent.

1. \(T\) is isometrically conjugate to the one-sided full binary shift.
2. \(\Phi_T\) is such a conjugacy. It carries normalized Haar to fair product measure.
3. Both branches are isometries onto \(\mathbb Z_2\), equivalently compatible and permuting every \(\mathbb Z/2^r\), equivalently compatible and Haar preserving.
4. In each branch the output bit at \(j\) is \(y_j\oplus h_j(y_0,\ldots,y_{j-1})\), with arbitrary Boolean \(h_j\).
5. For each branch written \(f(y)=\sum_{k\ge0}a_k\binom yk\), one has
\[
 a_0\in\mathbb Z_2,\qquad a_1\in1+2\mathbb Z_2,\qquad
 2^{1+\lfloor\ell k\rfloor}\mid a_k\quad(k\ge2).
\]

[P] **Proof.** An isometry onto the sequence space permutes the two first-bit balls. On either ball the shift doubles all distances, hence \(f_i\) preserves distances. This gives injections and therefore permutations at every finite level. Compatible inverse residues give surjectivity. Equal cylinder weights give Haar preservation, and conversely a compatible map preserving Haar must give each target residue exactly one source residue. Within a fixed lower prefix the two possible next bits must be bijectively permuted, precisely condition 4. Conversely that bit test preserves every first difference. Two inputs first differing at \(j>0\) have images first differing at \(j-1\). Thus \(\Phi_T\) preserves distances. Prefix maps are bijections by equal finite cardinalities, and nested input residues realize every infinite word. The shift identity is immediate. In particular \(T\) preserves Haar although it is two-to-one.

[P] For the coefficient assertion, Newton interpolation on \(0,1,\ldots\) gives \(a_k=\Delta^kf(0)\) by triangular inversion. A compatible function has \(2^{\lfloor\ell k\rfloor}\mid a_k\) for \(k\ge1\). Indeed these divisibilities suffice termwise by Vandermonde and
\(\binom{h}{j}=(h/j)\binom{h-1}{j-1}\) for \(1\le j\le k\), first on integers and then by continuity. For necessity subtract all earlier terms inductively. The remaining compatible function vanishes at \(k-2^{\lfloor\ell k\rfloor}\) and takes value \(a_k\) at \(k\). This proves the divisibilities, hence uniform convergence, and density identifies the series with \(f\). Now an isometry satisfies
\[
 v(f(u)-f(w)-(u-w))\ge v(u-w)+1
\]
because two binary units have even difference. Thus \(f=f(0)+y+2h(y)\) with compatible \(h\). Conversely this form is an isometry by strict ultrametric dominance. Applying the compatible coefficient test to \(h\) proves 5 in both directions. \(\square\)

[R: Anashin, Khrennikov and Yurova, *Ergodicity criteria for non-expanding transformations of 2-adic spheres*, §2, [preprint](https://arxiv.org/pdf/1205.0615)] The terminology and the finite-permutation criterion (their Theorem 2.1) belong to the established theory of compatible maps. Their Theorem 2.2 characterizes compatibility in the van der Put basis. The Mahler form of condition 5 is Anashin's criterion and is proved in full above. [P] No ergodicity assumption on either single branch is involved.

**Corollary [P].** In the rest of Part I take
\[
 T_g(2y)=y,\qquad T_g(2y+1)=3y+2+2g(y).
\]
For any \(\mathbb Z_2\)-valued \(g\) the criterion is exactly compatibility of \(g\). Sufficiency follows because \(2(g(u)-g(w))\) has strictly smaller binary norm than \(3(u-w)\) for \(u\ne w\). Conversely subtract \(3(u-w)\) from the difference of the isometric branch values. The same unit argument gives divisibility by \(2^{v(u-w)+1}\). This proves necessity without assuming continuity of \(g\) first.

[P] Every length-\(t\) parity word occurs on exactly one residue modulo \(2^t\). In particular \(K_t=\sum_{j<t}\Phi_T(x)_j\) is binomial \((t,1/2)\) under Haar, and the formal stopping clock \(\inf\{j\ge1:3^{K_j}<2^j\}\) has the classical parity law. Actual descent \(\inf\{j\ge1:T^jx<x\}\) uses real order and does not follow from isometry. For instance \(g(y)=-y\) sends every odd \(2y+1>3\) below itself in one step. The valuation maps will recover the actual fixed-horizon law in a spatial limit.

## 2. Polynomial branches and a three-return growth theorem

[P] Take an integer \(c\ge1\), with \(g=cy(y-1)\) or \(g=cy^d,\ d\ge2\). Set \(d=2\) for the first family. For odd \(n>0\), let \(F(n)\) be the next odd value and \(\operatorname{odd}(a)=a/2^{v(a)}\) for \(a>0\). Then \(F(n)=\operatorname{odd}(P(n))\), where
\[
 P(n)=c(n-1)(n-3)+3n+1
 \quad\text{or}\quad
 P(n)=c(n-1)^d+2^{d-2}(3n+1).
\]
The odd-step output is \(P(n)/2^{d-1}\) and the time to the next odd input is \(v(P(n))-d+2\).

[R: Schlickewei's \(p\)-adic Subspace Theorem as stated in J.-H. Evertse, [*The p-adic Subspace Theorem*](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf), Theorem 1.1, \(r=n=2\)] For a fixed algebraic \(\xi\in\mathbb Z_2\) and every \(\epsilon>0\), only finitely many positive integers \(y\) satisfy \(|y-\xi|_2\le y^{-1-\epsilon}\). Indeed take forms \(X,Y\) at infinity and \(X-\xi Y,Y\) at 2. Both pairs are independent and the product at the primitive point \((y,1)\) is at most \(y^{-\epsilon}\). A proper rational subspace contains at most one such point.

**Theorem 143.2 [P], using the preceding input.** For each fixed polynomial there are \(\gamma>0\) and \(N\) such that
\[
 F^3(n)\ge n^{1+\gamma}\qquad(n>N,\ n\text{ odd}).
 \tag{1}
\]
In degrees \(d\ge3\), \(F(n)\ge n^{d-1-o(1)}\) already. In either family the bounded positive starts consist of the powers-of-two multiples of a finite set of odd integers. All other orbits tend to infinity.

[P] **Proof.** The odd branch in \(y\) is an isometry with unique binary root \(\xi\), algebraic because the branch is polynomial. Hence \(v(P(n))=d-1+v(y-\xi)\) with \(y=(n-1)/2\). The input gives \(v(P(n))\le(1+o(1))\ell n\), proving the one-return estimate in every degree. Only the quadratic endpoint needs more.

[P] Write \(P(n)=A n^2+B n+C\), with \(B\) odd and \(C\ne0\). If (1) fails, take \(n_0=N\to\infty\) with \(n_j=F^j(N)\) and \(n_3\le N^{1+o(1)}\). The lower bound just proved, applied forward and then read backwards from \(n_3\), gives \(n_j=N^{1+o(1)}\) for \(0\le j\le3\). For \(i<3\) write \(2^{v(P(n_i))}=Q u_i\), where \(Q\) is the least of those powers. Then \(Q=N^{1+o(1)}\) and \(u_i=N^{o(1)}\). Since \(P(x)-P(y)=(x-y)(A(x+y)+B)\) on odd arguments with second factor odd, \(n_1=N+aQ,\ n_2=N+bQ\) with \(|a|,|b|\le N^{o(1)}\). The case \(a=0\) forces \(N\mid C\). Subtracting \(P(N)=Qu_0(N+aQ)\) from \(P(N+aQ)=Qu_1(N+bQ)\) gives
\[
 (2Aa+u_0-u_1)N+(Aa^2+u_0a-u_1b)Q+Ba=0.
\]
[P] The coefficient of \(N\) cannot vanish since \(0<|Ba|<Q\). Thus \(N=\lambda Q+\mu\) with rational numerators and denominators of size \(N^{o(1)}\). Substitute into both equations and clear denominators. The resulting integer polynomials of degree at most two vanish at \(Q\), and all coefficients have size \(N^{o(1)}<Q\). Successive reduction modulo \(Q\) makes every coefficient zero.

[P] In particular \(P(\mu)=0\). For \(cy^2\) the discriminant is \(9-16c<0\). For the other family it is \((2c-7)^2-40\), a square only at \(c=7,9\) by factoring the difference of squares into same-parity factors of 40. Since \(\lambda\ne0\) by size and \(v(\lambda Q)\to\infty\) by its small height, \(\mu\) is the odd binary root. The linear and quadratic coefficients require
\[
 P'(\mu)\lambda=u_0\mu,\qquad A\lambda^2=u_0(\lambda+a),
 \qquad P'(\mu)(\lambda+a)=u_1\mu.
\]
Thus \(u_1/u_0=A\mu/P'(\mu)\). At \(c=7,\mu=11/7\) this is negative. At \(c=9,\mu=7/3\) it is \(7/3\). Neither is a power of two. This proves (1).

[P] Define \(H=\max\{n\ge1\text{ odd}: F^3(n)\le n\}\), finite and nonempty since \(F(1)=1\). Above \(H\) the third iterates strictly increase to infinity. Intermediate odd returns also tend to infinity by the one-return estimate. All intermediate shortcut values are at least the smaller adjacent odd value. Consequently the exact bounded set is
\[
 \left\{2^a n:\ a\ge0,\ n\text{ odd},\quad F^j(n)\le H
       \ \text{for }0\le j\le\lceil H/2\rceil\right\}.
 \tag{2}
\]
Indeed confinement through the indicated time forces a repeated odd state. Conversely crossing the threshold entails escape. There are \(O_{c,d}(\log X)\) bounded starts up to \(X\) for each fixed polynomial. \(\square\)

[P] **Effective special cases.** In the first family at \(c=7\), \(P=(n-2)(7n-11)\). For \(n\ge3\) odd the second factor is \(3\bmod7\), never a power of two. Hence \(F(n)\ge3(n-2)>n\) for \(n>3\), and \(F(3)=5\). At \(c=9\), \(P=(3n-7)(3n-4)\) gives \(F(n)\ge3n-4>n\) for odd \(n\ge3\). In both cases only powers of two are bounded.

[P] **The proposed threshold on the integer itself is false.** At \(c=1\) in the first family the cycle \(3,5,12,6\) has length **four**. Also \(13\to80\to40\to20\to10\to5\). All their dyadic lifts are bounded. The three odd cores \(3,5,13\) alone account for \(19+18+17=54\) such starts through \(10^6\). Even arbitrarily large odd inputs can decrease at one odd return. Take the increasing distinct positive truncations \(n<2^r\) of the odd binary root of \(n^2-n+4\), which is not an ordinary nonnegative integer. Then \(F(n)\le(n^2-n+4)/2^r<n\) for \(n>4\). [C] Through \(10^6\) the only odd \(n\) satisfying \(F^3(n)\le n\) are \(1,5,13\). [H] This is not an effective global evaluation of \(H\). In particular a full list of bounded cores for \(c=1\) remains unresolved here.

### Which clock measures escape?

[P] On an escaping orbit put \(L_j=\ell n_j\) at odd returns. Eventually \(L_{j+3}\ge(1+\gamma)L_j\) and \(L_{j+1}\ge L_j/2\). Each of the three residue classes grows geometrically in \(L_j\). Summing backwards gives \(\sum_{i\le j} L_i=O(L_j)\), since \(L_{j-1},L_{j-2}\le4L_j\) eventually. The waiting times are \(O(L_i)\). At any date \(t\) between returns \(j\) and \(j+1\) the logarithm is at least \(L_j/2\) eventually. Thus \(\ell T^t(n)\gg t\) for all sufficiently late dates, while \(\ell\ell F^j(n)\ge j\ell(1+\gamma)/3-O_n(1)\).

[P] **Spatial double-exponential window.** For any fixed \(D_0\ge1\) and \(0<\alpha<1/(2D_0)\), all but \(o(X)\) starts \(n\le X\) satisfy
\[
 \ell\ell T^t(n)\ge\alpha t\quad(0\le t\le D_0\ell X).
\]
[P] Take \(L=\lfloor\ell X\rfloor\), \(t_0=\lfloor\ell L\rfloor\) and discard \(n<2^{L/2}\). Choose \(0<\epsilon<1/2-D_0\alpha\). Except on \(o(X)\) starts we have \(K_t\ge(1/2-\epsilon)t\) simultaneously for \(t_0\le t\le L\). At any such date the bad fraction is at most twice the fair binomial tail by covering the starting interval with complete residue periods. By (18) this is at most \(2(t+1)2^{-t(1-H_2(1/2-\epsilon))}\), summable with tail tending to zero. Write \(U_t=\ell T^t(n)\). An odd step gives \(U_{t+1}\ge2U_t-C_0\) for a fixed constant, and an even step loses one. After division by \(2^{K_{t+1}}\), the cumulative loss through \(L\) is \(O(t_0)+O(\sum_{t\ge t_0}2^{-(1/2-\epsilon)t})=o(L)\). Hence \(U_t\ge(L/3)2^{K_t}\) up to \(L\). For \(t<t_0\) the factor \(L/3\) alone exceeds \(2^{\alpha t}\) eventually. For \(t_0\le t\le L\) use the odd-count bound. Beyond \(L\), even losing one per step leaves \(U_t\ge (L/4)2^{(1/2-\epsilon)L}\) throughout the stated window.

[H] A fixed-start bound \(\ell\ell T^t(n)\gg t\) for all large **ordinary** times on a positive-density set would need more. The argument supplies no uniform bound on the mean waiting time over an infinite escaping orbit.

## 3. Bitwise phases and the meaning of a drift

[P] Use the masks
\[
 A(y)=y\mathbin{\&}(2y),\quad R(y)=y-A(y)=y\mathbin{\&}(y\oplus2y),
 \quad J(y)=y\mathbin{\&}(4y),\qquad G(y)=y\oplus2y=3y-2A(y).
\]
All are compatible by dependence on bits at or below the output bit. The right-shift mask \(y\mathbin{\&}(y\gg1)\) takes \(1,3\) to \(0,1\). It fails even modulo 2. Since \(0\le A,R,J\le y\), the negative choices keep every odd output at least \(y+2\). Write \(A+\) for \(T_A\), \(A-\) for \(T_{-A}\), and likewise for the other masks.

**Theorem 143.3 [P].** The maps \(A+,R+\) admit the respective heights
\[
 h_A(n)=\lceil\ell(n/3)\rceil,\qquad h_R(n)=\lfloor\ell n\rfloor.
\]
For both,
\[
 h(T^tn)-h(n)=2K_t-t,\qquad
 |\ell(T^tn/n)-(2K_t-t)|<1.                                      \tag{3}
\]
All cycles are balanced. For \(A-\) every positive orbit reaches \(1\leftrightarrow2\) or the fixed point 7. For \(R-\) the alternatives are \(1\leftrightarrow2\) and the fixed point 3. In both minus cases \(O((1+\ell n)^2)\) steps suffice.

[P] **Proof for the plus signs.** Even inputs decrease either height by one. Let \(n=2y+1\), \(B=2^{\lfloor\ell n\rfloor}\). For \(A+\) check \(1,3\) directly. If \(B\ge4\) and \(n<3B/2\), then \(B/2\le y<3B/4\), so the top digit cannot contribute to \(A\) and \(A\le y-B/2\). Thus \(3B/2<T(n)<3B\). If \(n>3B/2\), then \(A\ge B/2\) and \(3B<T(n)<6B\). These are exactly the next height intervals. The use of the ceiling assigns 3 to the correct interval. For \(R+\), \(T(n)=2y+G(y)+2\). For \(n\ge3\), \(B\le G(y)<2B\) by the leading bit, so \(2B\le T(n)<4B\). Also \(T(1)=2\). This proves (3) by telescoping, since each height differs from a translated logarithm by a rounding error in a half-open unit interval.

[P] For \(A-\), \(T(n)=G(y)+2\) on odds. An odd input of \(r\ge2\) bits stays in the same shell or overflows to \(2^r,2^r+1\). The first overflow goes to 1 by halving. For \(r\ge4\) the second has the next four values
\[
 3\cdot2^{r-1}+2,\quad3\cdot2^{r-2}+1,\quad
 5\cdot2^{r-3}+2,\quad5\cdot2^{r-4}+1<2^{r-1}.
\]
Absent overflow the first even value drops a shell upon halving. By isometry, the length of an initial run of ones is exactly \(v(n-7)\), since 7 has the all-ones itinerary. For \(n\ne7\) in a shell with \(r\ge4\) this is at most \(r\). The inputs through 7 go directly or via \(3\to5\to8\) to the asserted alternatives. Summing the shell costs proves the bound.

[P] For \(R-\) the odd output is \(y+2A(y)+2\). For dyadic \(B\ge4\) the interval \([1,3B)\) is invariant. Below \(2B\) use \(T(n)\le(3n+1)/2\). At odd \(2B+z<3B\) the mask omits the top bit of \(y\), giving \(T(n)\le B+(3z+1)/2<3B\). Starting in \([B,2B)\), the first even occurs after \(v(n-3)\) odd steps by the fixed point 3 and the coding theorem. Halving takes it below \(3B/2\). An odd \(B+z\) there has \(T(n)\le B/2+(3z+1)/2\le5B/4-1\). Any further odd input still at least \(B\) in this smaller range maps below \(B\) by the same estimate. An even input also drops. This proves the shell bound, with the three smaller inputs immediate. \(\square\)

[P] On uniform \(m\)-bit starts, (3) gives an exact simple symmetric height walk up to \(m-1\) steps. In particular the spatial mean of \(\ell(T^tn/n)/t\) has absolute value at most \(1/t\) for \(m>t\). For either height, almost every positive integer in natural density eventually goes below its starting height. The upper density of failures is at most the fair-walk probability of avoiding \(-1\) through any fixed \(t\), which is \(2^{-t}\binom{t}{\lfloor t/2\rfloor}\) by reflection. [H] Neither this density statement nor (3) decides escape or exhausts the cycles for the plus signs.

### One-step spatial means

[P] Haar on \(\mathbb Z_2\) does not assign a usual real magnitude to a typical point. In fact Haar-almost every point is outside \(\mathbb Z\). To specify the real log statistic, take the uniform representatives \(1\le n<2^m\) and let \(m\to\infty\). This is also the limit on individual complete dyadic shells. With the terminating expansion at dyadic rationals, for \(1\le u<2\) write \(u=\sum_{i\ge0} b_i2^{-i}\) and set
\[
 a_s(u)=\sum_{i\ge0}b_i b_{i+s}2^{-i},\qquad
 M_A=a_1,\quad M_J=a_2,\quad M_R=u-a_1.
\]
The exact answer for mask \(M\) and sign \(\epsilon\) is
\[
 \mathcal D(M,\epsilon)=\frac12\int_1^2
           \ell\!\left(\frac{3+2\epsilon M(u)/u}{4}\right)\,du .       \tag{4}
\]
Indeed half the inputs are even with log ratio \(-1\). Rescale \(y\) in the odd branch by its leading power of two. The mask rescales digitwise, the additive constants give a uniformly vanishing error on large shells, and truncating the digit sum has uniformly small tail. This proves Riemann convergence. Combining shells gives the same limit. For \(A-\), the extra leading bit of \(G(y)\) doubles the shell scale, but its trailing bit is constrained. Given the leading bit of \(y\), each next bit of \(G\) is the XOR of the previous and current input bits. This gives uniform successive bits down to the last free input bit. Thus \(G(y)/(2B_y)\) and \(y/B_y\), \(B_y=2^{\lfloor\ell y\rfloor}\), have the same limiting uniform distribution on \([1,2]\). The mean odd log ratio tends to zero and \(\mathcal D(A,-)=-1/2\).

[C] **Certified intervals in bits per step** from (4), using \(8192\) cells. The \(A-\) interval independently encloses the exact value.

| mask | plus | minus |
|---|---:|---:|
| \(A\) | \([-0.037054,-0.036975]\) | \([-0.500107,-0.499954]\) |
| \(R\) | \([0.012095,0.012170]\) | \([-0.608168,-0.607949]\) |
| \(J\) | \([-0.025822,-0.025678]\) | \([-0.526961,-0.526658]\) |

[P] In particular \(A+\) has negative one-step spatial mean, and \(R+\) has positive one-step spatial mean, yet both have zero limiting mean rate in the order of limits of (3). Successive real mantissas cannot be replaced by fresh uniform samples. [H] No global basin classification for the \(J\) maps is inferred from (4).

## 4. Valuation offsets, true sublinearity and stopping laws

[P] Put \(V(y)=2^{v(y)}\) for \(y\ne0\), \(V(0)=0\), and write \(V\pm\) for the two signs. If the valuations are equal the outputs agree. Otherwise the difference of the outputs has the smaller valuation, equal to \(v(u-w)\). This includes comparison with zero. The proposed minimum with \(2^{\lfloor v/2\rfloor}\) fails compatibility already at \(0,2\). For \(y>0\), \(1\le V(y)\le y\) and \(V(y)/y=1/\operatorname{odd}(y)\). For any \(\epsilon>0\), at most \(O_\epsilon(\log X)\) inputs through \(X\) have ratio at least \(\epsilon\), by counting the allowed odd parts. Powers of two have ratio one.

**Uniform sublinearity is rigid [P].** If a compatible integer-valued function \(g\) on nonnegative integers satisfies \(|g(n)|=o(n)\) in ordinary absolute value, then it is periodic with period a power of two. Indeed \(\max_{0\le n<2^{k+1}}|g(n)|=o(2^k)\) by splitting off a fixed initial segment. Thus \(g(2^k+r)-g(r)\), divisible by \(2^k\), is zero for \(0\le r<2^k\) and all large \(k\). Strip the leading bits successively. Conversely a compatible periodic function is bounded. In particular an unbounded compatible \(o(n)\) example in this uniform sense is impossible.

[P] **Spatial stopping law.** For every fixed \(t\), on uniform \(1\le n\le X\),
\[
 \max_{0\le j\le t}\left|\frac{T^j(n)}n-\frac{3^{K_j}}{2^j}\right|
 \longrightarrow0\quad\text{in probability}
 \tag{5}
\]
for both \(V\) signs. The ordinary one-step ratio lies between \(1/2\) and \(5/2\). Up to time \(t\) all values are between \(2^{-t}n\) and \((5/2)^t n\). At a given date any value has at most \(2^t\) predecessors because each branch is injective. The exceptional inputs above and any fixed bounded region therefore affect \(o(X)\) starts. Outside them the odd ratio differs from \(3/2\) by \(O(\epsilon)+o(1)\), giving (5) by multiplication and then \(\epsilon\downarrow0\). Bounded logs also give convergence of the mean log ratio per step to \(\frac12\ell(3/4)\). Since \(3^k\ne2^j\) for \(j\ge1\), (5) transfers every fixed-time first-descent event to the fair parity law. Its limiting tail tends to zero by the negative drift, so the set never descending has density zero.

[P] This recovers the real asymptotic stopping law without an exact affine numerator. On odd \(x\ne1\), the offset in \((3x+d(x))/2\) is \(1\pm 2^{v(x-1)+1}\), with \(d(1)=1\). On finite paths the affine expansion still works **with these individual offsets**. No single constant can work at \(x=1,3\). For the accelerated odd map of the original shortcut an odd-to-odd jump with total exponent \(a\) has output \(2^{-a}\bmod3\). At \(x=3\) the two deformed outputs are 7 and 3 with \(a=1\), giving \(1,0\bmod3\) instead of 2. This locates the failure of the usual ternary translation formula.

[P] A genuinely uniform bounded variant also separates the stopping data from uniqueness. Replace \(V(y)\) by \(V(y)\mathbf1_{v(y)<r}\), zero at 0. It is compatible by the same valuation test and periodic modulo \(2^r\). For \(r\ge2\) both signs retain \(1\leftrightarrow2\), the minus fixed point 3 and the plus orbit \(3,7,13,24,12,6\) with their respective signs. Thus even imposing ordinary \(o(y)\) does not repair the uniqueness implication.

## 5. Almost sure coalescence with delayed offsets

**Theorem 143.4 [P][C].** For either valuation sign and every \(h\in\mathbb Z\),
\[
 \Pr_{x\sim{\rm Haar}}\{\exists t\ge0:\ T^t(x)=T^t(x+h),\
                 K_t(x)=K_t(x+h)\}=1.
 \tag{6}
\]
In particular the possibly asynchronous \(p_{\rm cong}(1)\) is one. The only finite input is the transition-graph certificate in §5.4. [H] No rate is asserted. In a Stage-2 simulation of the chain (8) with fair bits, only about a third of shifted \(V+\) pairs and under half of \(V-\) pairs were absorbed by time \(4\cdot10^4\), consistent with heavy-tailed returns (9).

### 5.1. Revealing an offset at the correct time

[P] On each arm, at date \(t\) use the length-\(t\) past. For a past odd at \(i<t\), \(v(x_i-1)\) is the common parity-prefix length with the trajectory \(1,2,1,2,\ldots\), by isometry. Its perturbation in the next state is \(\epsilon 2^{v(x_i-1)}\), \(\epsilon=\pm1\), interpreted as 0 at equality. Call the term pending if the common prefix lasts to date \(t\) exclusive. All pending indices are the ones in the maximal alternating suffix starting at a 1. They predict the same next parity. Let \(a\) be their number with positive sign after a 1, negative after a 0, and zero if none.

[P] Define the baseline \(U_t\) by composing with the actual past parities and omitting precisely the still pending perturbations. Each omitted term contributes a multiple of 2 at date \(t\), since the divisions after its insertion number \(t-i-1\). Thus \(U_t\bmod2\) is the true parity \(r\). If the prediction fails now, every pending term resolves with valuation \(t-i\). Their contributions at date \(t\) add to \(\epsilon\,2\sum_{j<|a|}3^j=\epsilon(3^{|a|}-1)\). If the prediction holds, they remain pending. Set
\[
 d(a,r)=(3^{|a|}-1)\mathbf1_{\{a>0,r=1\}\,\cup\,\{a<0,r=0\}},
 \qquad
 A(a,r)=
 \begin{cases}1+\max(-a,0)&r=1,\\-\max(a,0)&r=0.\end{cases}
\]
Then the exact update, initialized at \((x,0)\), is
\[
 U'=\big(3^r(U+\epsilon d(a,r))+r\big)/2,\qquad a'=A(a,r).             \tag{7}
\]
A new odd contribution is pending immediately. The formula uses only exposed bits. On a fixed prefix cylinder the baseline is affine in the initial point with slope \(3^{K_t}/2^t\), hence conditionally Haar. The two past words are determined by the same \(t\) input bits since the shift is integral. This conditional Haar statement also holds at finite stopping times for this filtration.

### 5.2. Balanced returns

[P] Orient the two baselines as \(Y=3^m X+b\), where the arm with more odds is \(Y\), \(m\ge0\) is the count difference and \(b\in\mathbb Z\). Initially \(m=0,b=h\). Write \(i,j\) for the memories of \(X,Y\). The next \(X\)-bit \(r\) is fair and \(s=r\oplus(b\bmod2)\) is the \(Y\)-bit. Exchange arms before updating if \(m=0,r=1,s=0\), negating \(b\). With \(l=m+s-r\ge0\),
\[
 2b'=3^s(b+\epsilon d(j,s))+s-3^l(3^r\epsilon d(i,r)+r),
 \quad m'=l,\quad (i',j')=(A(i,r),A(j,s)).
 \tag{8}
\]
The numerator is even by the parity relation. If \(m=b=0,\ i=j\), all future parities agree, so the true current values coincide by Theorem 143.1.

[P] At \(m>0\) a mismatch changes \(m\) by a fair unit step. A common run has conditional expected duration \(O(1+v(3^m-1))\), uniformly in the other state variables. To see this, the first adjacent equal pair in the \(X\)-bits has bounded mean waiting time by fairness. Either a mismatch has intervened or such a common pair \(00\) or \(11\) has synchronized the memories by (7). After synchronization a further common run of length \(u\) forces the current baseline difference \((3^m-1)X+b\) to vanish modulo \(2^u\), as identical corrections cancel and multipliers are odd before halving. Its probability is at most \(\min(1,2^{v(3^m-1)-u})\). Here \(v(3^m-1)=1\) for odd \(m\), and \(2+v(m)\) for even \(m\) by factoring repeated squares. Mismatch dates therefore exist almost surely at positive level. Which bit wins is still fair, since whether the date is a mismatch is predictable before the bit is drawn.

[P] Starting at zero let \(T_*\) be the first return to zero after at least one physical step, including a hold. Uniformly in the initial state,
\[
 \Pr(T_*>n)\ll n^{-1/4}.                                              \tag{9}
\]
Indeed after departure the jump chain is simple symmetric walk from 1 stopped at zero. Its survival through \(k\) jumps is \(2^{-k}\binom{k}{\lfloor k/2\rfloor}=O(k^{-1/2})\) by reflection and the central binomial estimate. The latter bound follows also by comparing the central coefficient with its \(\lfloor\sqrt{k}\rfloor\) nearest neighbors via consecutive ratios. The first \(k\) jumps or earlier killing cost \(O(k\log(2k))\) in expectation since levels are at most \(k+1\). Use Markov's inequality with \(k=\lfloor\sqrt n\rfloor\). This bound does not assume independent holding times.

### 5.3. Tightness at the random return dates

[P] Put \(Z=|b|/3^m\) and \(E_a=3^{|a|}\). From (8),
\[
 Z'\le LZ+4(E_i+E_j),\qquad L=3^r/2
\]
when no initial exchange is needed. At a level-zero mismatch take \(L=1/2\) in either orientation. Thus for \(\theta=1/4\), the conditional mean of \(L^\theta\) is at most \(\lambda_0=(2^{-\theta}+(3/2)^\theta)/2<1\) by strict concavity. Each memory satisfies \(E_{a'}\le3+3E_a I_a\) where \(I_a\) indicates a correct prediction by a nonempty memory, of conditional probability at most \(1/2\).

[P] Here are details for stopping this estimate despite the potentially long excursions. By subadditivity, the vector \((Z^\theta,E_i^\theta,E_j^\theta)\) is bounded coordinatewise after one step by a nonnegative random linear map of the old vector plus \((0,3^\theta,3^\theta)\). The first row has coefficients \(L^\theta,4^\theta,4^\theta\), and the other two have the single entries \(3^\theta I_i,3^\theta I_j\) with the appropriate exchange. In the weighted sum \(W=Z^\theta+C(E_i^\theta+E_j^\theta)\) the homogeneous part has conditional expected norm at most \(\lambda<1\) times the previous norm **for any nonnegative past-measurable vector**. Take \(C\) large since \(3^\theta/2<1\).

[P] Iterate the dominating linear recursion on the actual path, splitting into the homogeneous evolution \(H_t\) from the initial vector and the forced evolution \(R_t\) from zero, denoting their weighted norms by the same letters. Then \(W_t\le H_t+R_t\), \(\sup_t E R_t=O(1)\), and \(E H_{T_*}\le\lambda W_0\) by stopping the nonnegative supermartingale from time one, truncating and applying Fatou. For \(\nu=1/10\), Hölder and (9) give
\[
 E[R_{T_*}^{\nu};\,2^j\le T_*<2^{j+1}]
 \ll 2^{j\nu}2^{-j(1-\nu)/4}.
\]
Indeed bound the first moment on that event by the sum of the deterministic moments in the block before applying Hölder. The series converges. Therefore
\[
 E W_{T_*}^{\nu}\le \lambda^\nu W_0^\nu+O(1).
\]
At balanced dates the sublevel sets are finite. Outside a sufficiently large such set the expected decrement is at least one, so summing the drift up to first entrance gives almost sure entrance in finitely many returns. Restarting gives repeated opportunities, unless already absorbed.

### 5.4. Accessibility and the finite certificate

[P] The following steering argument reduces arbitrary balanced states to a fixed finite list. Use an even \(b\) to prescribe \(00\). For odd \(b\), orient and choose \((r,s)=(0,1)\), going to level one. There choose \(00\) while the intercept is even, except that at \(b=0\) with both memories zero choose \(11\). This exceptional step makes \(b'=-1\). Two consecutive \(00\)'s clear all memories, after which nonzero even intercepts simply halve. At odd intercept prescribe \(10\), returning to zero.

[P] Each such excursion ends with a positive memory on one arm and a nonpositive one on the other. From a balanced pair of these signs, orient the positive memory as \(Y\) when \(b\) is odd. If only a nonpositive memory and a zero remain, orient the zero as \(Y\). The departure \(01\) then gives memories \(0,1\), regardless of the old magnitudes. Return gives \(1,-1\) or \(1,0\), also after the exceptional \(11\). A common \(00\) at balance sends a positive and a nonpositive memory to a nonpositive one and zero, and a second \(00\) clears both. Starting from arbitrary signs, an odd departure gives the stated sign pattern on return, or two consecutive balanced \(00\)'s clear everything. Thus after finitely many steps one can stay, up to exchange, in the list of balanced memory pairs
\[
 (0,0),\quad(-1,0),\quad(1,0),\quad(1,-1).
\]
[P] In this list a balanced \(00\) gives \(|b'|\le |b|/2+2\). An odd departure gives \(|b_1|\le(3|b|+9)/2\). Subsequent \(00\)'s from \(0,1\) at level one halve the intercept with at most one correction of magnitude 1 when the negative memory clears. The exceptional \(11\) resets the intercept to \(-1\). The closing \(10\) adds at most \(7/2\) to half the absolute intercept by (8). Hence a full return gives \(|b'|\le3|b|/4+8\). In particular we reach \(|b|\le80\). A bound on the number of steps uniform over the original infinite set is unnecessary.

[C] **Finite graph.** Identify balanced \((b,i,j)\) with \((-b,j,i)\), keeping \(b>0\) or \(b=0,i\le j\). Start from the displayed four pairs and every \(-80\le b\le80\). Close under both choices in (8), dropping edges outside \(m\le3, |b|\le300, |i|,|j|\le3\). Reverse breadth-first search from all \(m=b=0,i=j\) gives the following exact counts in `merge.py`.

| sign | seeds | reached | can reach a target in the box | seeds missed | largest seed distance |
|---|---:|---:|---:|---:|---:|
| \(+\) | 564 | 5843 | 5583 | 0 | 11 |
| \(-\) | 564 | 6151 | 5959 | 0 | 12 |

[P] A retained path is legal in the full graph. The dropped edges are immaterial for existence. Each balanced state in the finite recurrent set from §5.3 consequently has a finite path of positive probability to absorption. By finiteness there is a common positive lower bound for success within a common finite number of returns. Repeat after a failed trial and reentry to that set. The failure probabilities tend to zero geometrically in the number of trials. This proves (6). \(\square\)

[P] **Barrier.** Almost sure coalescence, exact parity coding, negative spatial log drift, and the fixed-horizon descent law coexist with the mutually disjoint positive cycles in §10. The restriction to integral shifts in (6) matters for the integer intercept. A Haar-null exception can include all ordinary integers.


# II. Continent 144

## 6. Exact cycles through all offsets

[P] For odd \(d\ge1\), \(T_{\epsilon d}\) in Part II means the affine shortcut with odd branch \((3x+\epsilon d)/2\) and even branch \(x/2\), \(\epsilon=\pm1\). This notation is separate from the perturbation subscript of Part I. Count only strictly positive cycles. Write \(N^\epsilon(d)=N^\epsilon_{\rm cyc}(d)\) for their number. For admissible \(q\), meaning \((q,6)=1\), write \(C^\epsilon(q)\) for those at offset \(\epsilon q\) whose vertices are coprime to \(q\). Extend \(C\) by zero at inadmissible arguments. The subscript \(\le L\) means least period at most \(\lfloor L\rfloor\).

**Theorem 144.1 [P].** If \(d=3^e d_0\) with \((d_0,6)=1\), then
\[
 N^\epsilon_{\le L}(d)=N^\epsilon_{\le L}(d_0)=\sum_{q\mid d_0} C^\epsilon_{\le L}(q),
 \qquad
 C^\epsilon_{\le L}(d_0)=\sum_{q\mid d_0}\mu(d_0/q)N^\epsilon_{\le L}(q).
 \tag{10}
\]
The forward formula holds without a cutoff in \(\mathbb N_0\cup\{\infty\}\). The inverse holds without a cutoff whenever the quantities subtracted are finite, in particular if \(N^\epsilon(d_0)<\infty\). In general use the limit of the **whole finite sum** on the right.

[P] **Proof.** For \(p^a\Vert d\) with \(p\ne3\), the truncated valuation \(\min(a,v_p(x))\) is invariant. For \(p=3\) it increases by one at every odd step until saturated and then stays saturated. Every positive cycle has an odd vertex, so every vertex is divisible by \(3^e\). Thus \(b=(x,d)\) is constant on the cycle and \(q=d/b\) is admissible. Division by odd \(b\) preserves parity and intertwines the rules, giving a coprime cycle at \(q\). Conversely multiply such a cycle by \(d/q\). This preserves least period and partitions the cycles by \(q\). There are finitely many cycles of bounded period by the word formula below. Inversion follows by summing \(\sum_{r\mid n}\mu(r)=\mathbf1_{n=1}\), the expansion of \((1-1)^{\omega(n)}\) for \(n>1\). Monotonicity gives the forward limit.

[P] **Word dictionary.** Mark a starting vertex and record \(S\) parities \(w\), with ones at \(0\le i_1<\cdots<i_K<S\), \(K>0\). Put
\[
 D=2^S-3^K,\qquad Q(w)=\sum_{j=1}^K2^{i_j}3^{K-j},\qquad G=|D|.
\]
Composition gives \(Dx=\epsilon dQ\). For the ordinary rational \(+1\) map the marked solution is \(Q/D\). It indeed has the specified itinerary. For one left rotation \(w'\) and first bit \(b\), \(2Q(w')=3^bQ(w)+bD\) by expansion. Reducing modulo 2 gives the right parity since \(D\) is odd. The rotated solutions thus realize the complete orbit. All have the sign of \(D\), and \(q=G/(G,Q)\) is constant under rotation since \(G\) is coprime to 6. Multiplying the absolute rational orbit by \(q\) gives the positive coprime integer cycle with sign \(\operatorname{sgn}D\). Conversely divide by \(q\) and reflect for the minus sign. The all-zero word gives only zero. The length-one word 1 gives the negative rational fixed point \(-1\).

[P] Repetition of a shorter word gives the same marked rational point by uniqueness, and conversely a smaller period forces a repeated word. If \(w\) is a proper power, its reduced denominator is at most the smaller gap of its root, strictly below \(G\) by factoring the difference of powers. Consequently \((G,Q)=1\) implies least period \(S\). The exact denominator condition for any divisor \(q\mid G\) is
\[
 (G,Q)=G/q.
 \tag{11}
\]
This is a test on the numerator as well as on the raw powers.

[P] **Multiplicative lower bounds and their hypothesis.** If \(b(q)\le C^\epsilon(q)\) are nonnegative lower bounds, summing them over any subset of divisors gives a lower bound for \(N^\epsilon(d)\). Specifically, if every divisor of \(a=\prod p^{e_p}\mid d_0\) is realized, the bound is \(\prod_{p\mid a}(e_p+1)\). If each realization has multiplicity at least \(M\), multiply by \(M\). With only prime witnesses the direct bound is \(C^\epsilon(1)+\sum_{p\mid a}C^\epsilon(p)\). The claim of \(2^{\omega(a)}\) from prime witnesses alone requires more than convolution. For instance at cutoff 6, \(C^+_{\le6}(7)=C^+_{\le6}(11)=1\), \(C^+_{\le6}(1)=1\), yet \(N^+_{\le6}(77)=3\). Indeed the first two come from \((S,K)=(4,2),(6,2)\), the latter with \(G=55\) and gcd 5, and every positive gap at this cutoff is below 77. [C] The short counts are also checked by §10. [H] This finite example does not disprove the unrestricted implication for these particular dynamics. [P] Below we construct unconditional product bounds by exhibiting the whole required family of divisors simultaneously. [C] The positive census also supplies \(N^+(d)\ge\tau(d_0)\) whenever \(d_0\le1009\), where \(\tau\) counts divisors.

## 7. The negative chamber without a two-log input

**Theorem 144.2 [P].** For \(S\to\infty\), \(p=K/S\) in a compact subinterval of \((0,1)\), and \(G=3^K-2^S>0\), the exact number **at that period and weight** contributing to \(C^-(G)\) is
\[
 \frac{\binom SK}{S}\left(\frac{\varphi(G)}G+O_A(S^{-A})\right)
 \qquad(A>0).
 \tag{12}
\]
In particular
\[
 \liminf_{X\to\infty}\frac{\log\max_{q\le X}C^-(q)}{\log X}\ge\eta,\qquad
 \liminf_{X\to\infty}\frac{\log\sum_{q\le X}C^-(q)}{\log X}\ge\eta.
 \tag{13}
\]
The bounds hold already through period \(\lfloor\ell X\rfloor\). For \(B^-(X)=\#\{q\le X:C^-(q)>0\}\),
\[
 \log\log B^-(X)\ge(\log2-o(1))\frac{\log\log X}{\log\log\log X}.
 \tag{14}
\]
All three assertions admit elementary proofs. In (12) other slices of the same denominator are not being counted.

### 7.1. Prescribed cancellation with either sign

[P] The following proof includes the fixed-weight argument to make the uniformity at the chamber boundary explicit. For a uniform word of weight \(K\) with \(\epsilon\le K/S\le1-\epsilon\), let \(G\le e^{cS}\) be **any** positive integer coprime to 6. For fixed \(0<\zeta<1/2\) and every \(m\mid G,\ \log m\le S^{1/2-\zeta}\),
\[
 \Pr((Q,G)=m)=\frac1m\left(\frac{\varphi(G/m)}{G/m}
             +O_{A,c,\epsilon,\zeta}(S^{-A})\right).
 \tag{15}
\]
In particular neither the sign of the gap nor distance from \(\rho\) enters the constants.

[P] Start with independent bits of bias \(p=K/S\). At this bias the total weight \(K\) has modal probability at least \(1/(S+1)\), by the binomial ratios. Work at modulus \(M\ge2\) coprime to 6. Group positions \((2i,2i+1)\), exposing any high singleton and then pair weights \(h_i\) from high to low positions. Given weights, mixed pairs have independent fair orientations. Interchanging the two bits changes \(Q\) by exactly \(\pm c_i\), \(c_i=4^i3^{H_i}\) with \(H_i\) the number of ones strictly to the right of the pair. Earlier contributions depend only on weights to their right. Thus for any \(0<\xi<M\) the conditional Fourier modulus is a product of \(|\cos(\pi\xi c_i/M)|\) over mixed pairs.

[P] Write \(r_i\) for the centered residue of \(\xi c_i\), nonzero because \(c_i\) is a unit even when \(\xi\) is not. It is known before drawing \(h_i\). The relation \(4r_{i-1}\equiv3^{h_i}r_i\bmod M\) becomes equality if both absolute values are \(<M/14\), since \(4+9<14\). A run of \(l\) such small residues forces divisibility of the highest-index one by \(4^{l-1}\). Hence every block of \(2+\lceil\log_4 M\rceil\) pairs contains a large residue. At the first such position in the reveal order, the conditional chance of a mixed pair is \(2p(1-p)\). Retaining only that attenuation per block costs a factor at most \(1-2p(1-p)(1-\cos(\pi/14))<1\) in conditional expectation. Iterating over blocks bounds the expected product. The total-weight indicator is measurable with the weights, so inserting it before orientation averaging and then taking absolute values costs at most the reciprocal modal mass upon conditioning. Normalized Fourier inversion gives, uniformly in \(r\),
\[
 \left|\Pr(Q=r\bmod M)-1/M\right|
 \le C(S+1)\exp(-c_1 S/\log(2M)).
 \tag{16}
\]

[P] For larger \(M\) instead expose the suffix after \(l=\min(S,\lfloor\log_3 M\rfloor)\) bits. We have \(Q=3^{K_{\rm suf}}Q_{\rm pre}+2^l Q_{\rm suf}\). The prefix numerator is in \([0,3^l)\) by comparison with all ones. At fixed prefix weight it determines the prefix uniquely by reading the least one from the binary valuation, subtracting its known term and repeating. Total weight fixes that prefix weight. A congruence thus permits at most one prefix per suffix, of independent probability at most \((1-\epsilon)^l\). Conditioning as above gives
\[
 \Pr(Q=r\bmod M)\le C(S+1)\exp(-c_2\min(S,\log M)).
 \tag{17}
\]

[P] Require \(m\mid Q\) and exclude \(mp\mid Q\) for every prime \(p\mid G/m\), including primes already in \(m\). For \(p\le S^B,\ B>A+4\), use the two neighboring Bonferroni truncations at orders \(\lfloor(\log S)^2\rfloor\) and one higher. These inequalities follow pointwise from the alternating partial sums of \((1-1)^j\) at a point in \(j\) excluded events. Each intersection has modulus \(md\), where \(\log d=O_B((\log S)^3)\), and there are at most \(\exp(O_{B,c}((\log S)^3))\) terms since \(G\) has \(O_c(S)\) prime factors. In (16), \(S/\log(2md)\gg S^{1/2+\zeta}\) eventually. The errors remain smaller than \(S^{-A}/m\) in aggregate. Modulus one is exact. For the main terms \(1/(md)\), the numerical product's truncation error is at most \(m^{-1}(\sum_{p\le S^B}1/p)^l/l!\) at the first omitted order \(l\), by the same inequalities for independent events of probabilities \(1/p\). The sum is \(O_B(\log S)\) even by comparison with all integers. The factorial makes this error superpolynomially small, using \(\log l!\ge l\log l-l\).

[P] For \(S^B<p\le\exp(S^{1/2-\zeta/2})\) use (16) at \(mp\). The sum of the main terms is \(O_c(S^{1-B}/m)\), and the other errors are negligible after multiplication by \(m\). For larger primes use (17) at \(p\) alone, which saves \(\exp(-c_3 S^{1/2-\zeta/2})\) up to polynomial factors. The omitted numerical Euler factors change the product by at most \(O_c(S^{1-B})\). This proves (15). If the distinct prime factors are listed increasingly, the \(j\)-th is at least \(j+1\), so every product \(\varphi(G/m)/(G/m)\) here is \(\gg_c1/(S+1)\) by telescoping. Taking \(m=1\), using (11) and dividing by the \(S\) rotations proves (12). For other \(m\), at most \(\sum_{i\le S/2}2^i\) repeated words need to be removed.

### 7.2. Every large scale, including the endpoint

[P] For any weight the elementary binomial bounds are
\[
 (S+1)^{-1}2^{SH_2(K/S)}\le\binom SK\le 2^{SH_2(K/S)} .
 \tag{18}
\]
These follow from the same modal probability argument, with endpoints by inspection. At fixed limiting \(p>\rho\) the exponent of (12) relative to \(G\) is \(H_2(p)/(p\ell3)\) for \(p<1\). To reach \(\eta\) at every large \(X\), take
\[
 S=\lfloor\ell(X/9)\rfloor,\qquad K=\lceil\rho S\rceil+1.
\]
Then \(2\cdot2^S\le G<8\cdot2^S\le X\), so \(G\asymp X,\ S\le\ell G\) and \(K/S\to\rho\) from above. Equations (12) and (18) prove (13) directly. Alternatively a fixed \(p>\rho\) followed by \(p\downarrow\rho\) suffices with a suitable choice of \(S\). There is no loss of uniformity near \(\rho\).

### 7.3. Many divisors with simultaneous multiplicity

[P] We give one construction for (14) and the stronger weighted result in §9. Let \(k=k_n\) be the product of the first \(n\) primes at least 5. For the negative chamber set \(a=n,\ b=\lceil\rho n\rceil+1,\ U=3^b,\ V=2^a\). For the positive chamber set \(a=2,\ b=1,\ U=4,\ V=3\). In both cases \(V/U\le3/4\), \(S=ak,\ K=bk,\ G=U^k-V^k\). Choose \(n\) maximal with \(U^k\le X\) in the chosen family. Then
\[
 \log k\sim n\log n,\qquad n\sim \frac{\log\log X}{\log\log\log X}.
\]
Indeed \(4^t/(2t+1)\le\binom{2t}t\le(2t)^{\pi(2t)}\), since each prime power contribution to the binomial coefficient is at most \(2t\) by the factorial valuation formula. Thus the \(j\)-th prime is \(O(j\log(2j))\). The lower bound \(j+1\) and summation give the first equivalent. Apply it also at \(n+1\) and use \(\log\log U=O(\log n)\) to get the second.

[P] Fix \(0<\alpha<1/2\). For each divisor \(d\mid k\) consisting of exactly \(\lfloor\alpha n\rfloor\) of the primes, \(d\le k^{\alpha+o(1)}\). There exists a prime \(r_d\) of order exactly \(d\) for \(U/V\) modulo \(r_d\), for all sufficiently large \(n\). To prove this let \(D_j=U^j-V^j\), \(W_d=\prod_{j\mid d}D_j^{\mu(d/j)}\). A prime \(r\mid D_d\) is odd and prime to 6. If its order is \(e\), then \(v_r(D_{el})=v_r(D_e)+v_r(l)\). This follows by factoring a prime-to-\(r\) power difference, whose geometric factor is a unit, and expanding an \(r\)-th power by the binomial theorem, which adds exactly one valuation. Taking the divisor sum shows that \(v_r(W_d)\) equals \(v_r(D_d)\) for \(e=d\), equals 1 for \(d/e\) a positive power of \(r\), and is zero otherwise. For the latter two cases this follows by writing \(v_r(l)=\sum_{j\ge1}\mathbf1_{r^j\mid l}\) in the Möbius sum. Hence \(W_d\) is integral and would be at most \(d\) without an order-\(d\) prime. But
\[
 \log W_d\ge\varphi(d)\log U-\sum_{j\ge1}|\log(1-(3/4)^j)|
 \ge\varphi(d)\log U-12.
\]
Here \(\varphi(d)\ge 2^{\lfloor\alpha n\rfloor}\) dominates \(\log d\). This proves the assertion.

[P] The \(L_0=\binom n{\lfloor\alpha n\rfloor}\) chosen primes are distinct, all dividing \(G\). For **every** product \(m\) of a subset,
\[
 \log m\le L_0 k^{\alpha+o(1)}\log U\le k^{\alpha+o(1)}.
\]
Choose \(0<\zeta<1/2-\alpha\) in (15). The weight fractions tend to \(\rho\) or \(1/2\), with entropies greater than \(1/2\), so the entire bound on repeated words is negligible even after allowing for \(m\) and the totient loss. Uniformly over the \(2^{L_0}\) products, \(q=G/m\) is realized with
\[
 C^\epsilon_{\le S}(G/m)
 \ \ge\ c_4\frac{\binom SK}{m S^2}.                                  \tag{19}
\]
These denominators all divide \(G\), which gives the unconditional product bound \(N^\epsilon_{\le S}(G)\ge2^{L_0}\) and its multiplicity refinement by summation. Moreover \(\ell q\sim S\) for each sign in this construction. For the minus sign (19) is at least \(q^{\eta-o(1)}\). Taking two logarithms of the support size gives \(\log L_0+O(1)=nH_2(\alpha)\log2+o(n)\) by (18). Letting \(\alpha\uparrow1/2\) after taking the liminf proves (14). \(\square\)


## 8. The sharp exponents at logarithmic period

[R: J. C. Lagarias, [*The set of rational cycles for the 3x+1 problem*](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf), Acta Arith. 56 (1990), 33–53, §3.2, inequality immediately preceding (3.3), Baker–Feldman] For \(1\le K\le S,\ S\ge2\),
\[
 |S\log2-K\log3|\ge c S^{-C}                                         \tag{20}
\]
for absolute positive constants. The powers are distinct since 2 and 3 are multiplicatively independent. This is the sole external Diophantine input for the upper estimates below. The locator was not reopened at Stage 2 (the source host refuses automated access). The inequality itself is a standard consequence of Baker's theory of linear forms in two logarithms, as in the (BW) entry of [Dossier #36](./optimal-transport-and-continued-fractions.md).

**Theorem 144.3 [P], using (20).** Write \(e_+=1,\ e_-=\eta\). For each fixed \(\beta\ge1\) and \(L=\lfloor\beta\ell X\rfloor\),
\[
 \sum_{q\le X}C^\epsilon_{\le L}(q)=X^{e_\epsilon+o(1)},\qquad
 \max_{q\le X}C^\epsilon_{\le L}(q)=X^{e_\epsilon+o(1)}.               \tag{21}
\]
For fixed \(\beta>1\),
\[
 \limsup_{q\to\infty}\frac{\log C^\epsilon_{\le\beta\ell q}(q)}{\log q}
 =e_\epsilon                                                         \tag{22}
\]
with \(\log0=-\infty\). The minus assertion holds also at \(\beta=1\). The plus count on this individual diagonal is identically zero at \(\beta=1\).

[P] **Proof.** For an admissible \(q\), let \(x\) be the least integer vertex of a positive cycle at offset \(\epsilon q\). Multiplication of the step ratios gives
\[
 S\log2-K\log3=\sum_{z\ {\rm odd\ on\ cycle}}\log(1+\epsilon q/(3z)).
\]
For plus, the right side is at most \(Kq/(3x)\). For minus all odd outputs are positive. If \(x\le q\) the desired upper bound on \(x\) is automatic. If \(x>q\), use \(-\log(1-u)\le u/(1-u)\) to bound the absolute sum by \(Kq/(3x-q)\). In fact a minus minimum must satisfy \(x\ge q\), since the next vertex is at least \(x\). Thus in all cases
\[
 x\le c_5 q(1+L)^{C+1}\qquad(S\le L),                                \tag{23}
\]
including period one directly. Distinct cycles at fixed \(q,\epsilon\) have distinct minima. This already gives the plus bound.

[P] **Minimum-prefix bound for the minus sign.** Starting at \(x\), for every \(t\ge1\), including times past the first period, the marked prefix satisfies
\[
 2^t x\le 2^t T_{-q}^t(x)=3^{K_t}x-qQ_t<3^{K_t}x.
\]
The first step must be odd, so \(Q_t>0\). Hence \(K_t>\rho t\) at every prefix. Take \(t\) such that \(2^t\) is the next power strictly above the right side of (23). The parity map is bijective modulo \(2^t\) for this fixed odd offset. It therefore distinguishes all allowed minima. Since \(\rho>1/2\), (18) gives
\[
 C^-_{\le L}(q)\le\sum_{k>\rho t}\binom tk
 \le(t+1)2^{\eta t}
 \ll (1+\log(q(2+L)))q^\eta(1+L)^{(C+1)\eta}.                        \tag{24}
\]
Reading the word at a fixed fraction of the **period** instead would not give this uniform denominator exponent. The minus correction has the sign needed for the strict prefix bound. With a plus correction this implication fails.

[P] By (11) the entire period-\(\le L\) support lies among divisors of at most \(L^2\) nonzero gaps of size at most \(3^L\). Each has \(2^{o(L)}\) divisors uniformly. Indeed, for any fixed \(\epsilon'>0\), \(j+1\le p^{\epsilon' j}\) for primes \(p\ge2^{1/\epsilon'}\) and smaller primes cost only a fixed factor each. Multiply and let \(\epsilon'\downarrow0\). Thus the support size is \(X^{o(1)}\). Combining with (23)–(24) gives the upper halves of (21) and (22).

[P] For minus use §7.2. For plus take \(S=\lfloor\ell X\rfloor,\ K=\lfloor S/2\rfloor\), so \(q=2^S-3^K\sim2^S\). Equations (15) and (18) at \(m=1\) give \(C^+_{\le S}(q)\ge2^{S-o(S)}\). Here \(S/\ell q\to1\), sufficient for \(\beta>1\). But every positive gap is strictly below \(2^S\), so \(S\le\ell q\) is impossible on the plus side. This proves all claims. \(\square\)

**Separation [P].** At the global cutoff, division in (21) gives
\[
 \frac{\sum_{q\le X}C^+_{\le L}(q)}{\sum_{q\le X}C^-_{\le L}(q)}
       =X^{\delta_0+o(1)},\qquad \delta_0=1-H_2(1/\ell3)>0.
\]
At fixed length \(S\), summing over all denominators on each side gives a more precise order. The minus count is \(\Theta(2^{\eta S}S^{-3/2})\), the plus count is \(\sim2^S/S\). Indeed at \(k=\lfloor\rho S\rfloor+1\) the binomial coefficient is \(\Theta(2^{\eta S}/\sqrt S)\). To see the factor \(\sqrt S\), the modal probability for bias \(k/S\) is bounded below by a constant times \(S^{-1/2}\) by variance concentration within \(\sqrt S\), and above by comparing the \(\sqrt S\) neighbors by consecutive ratios. Differentiability of entropy near \(\rho\) absorbs the rounding. The subsequent ratios are uniformly at most a fixed constant below one, with \(\binom S{j+1}/\binom Sj\le c_6<1\) for \(j\ge k\) and large \(S\). Remove \(O(2^{S/2})\) repeated words and divide by \(S\). Thus the slice ratio is \(\Theta(\sqrt S\,2^{\delta_0 S})\), not a literal finite factor \(2^{\delta_0 S}\).

## 9. Harmonic weights and average order on odd offsets

[P] Distinguish the two cutoffs by writing
\[
 W_\epsilon(X)=\sum_{q\le X}\frac{C^\epsilon_{\le\beta\ell X}(q)}q,
 \qquad
 W_\epsilon^{\rm loc}(X)=\sum_{q\le X}\frac{C^\epsilon_{\le\beta\ell q}(q)}q.
\]
A superscript “loc” always fixes the period window separately at each denominator, including \(q=1\), whose individual window is empty.

**Theorem 144.4 [P], using (20) for upper bounds.** For every fixed \(\beta\ge1\),
\[
 W_-^{\rm loc}(\infty)<\infty,\qquad
 W_-^{\rm loc}(\infty)-W_-^{\rm loc}(X)=X^{-\delta_0+o(1)}.            \tag{25}
\]
For fixed \(\beta>1\),
\[
 \log\log W_+^{\rm loc}(X)
 \ge(\log2-o(1))\frac{\log\log X}{\log\log\log X},\qquad
 W_+^{\rm loc}(X)=X^{o(1)}.                                          \tag{26}
\]
The same positive lower bound holds for \(W_+(X)\) even at \(\beta=1\). Both global weights are \(X^{o(1)}\).

[P] **Proof.** On \(Y<q\le2Y\) the local minus sum is at most \(Y^{-1}(2Y)^{\eta+o(1)}\) by (21). Sum dyadically with any fixed small exponent slack. For the matching lower bound take \(S=\lceil\ell X\rceil,\ K=\lceil\rho S\rceil+1\). Then \(X<q=3^K-2^S\le16X\), \(S\le\ell q\), and (12) gives \(q^{\eta-o(1)}\) cycles. This proves (25).

[P] In the positive construction of §7.3, \(S=2k,\ K=k\), \(2^S\le X\), and every selected denominator has \(\ell q\sim S\) uniformly. Each is admitted by the local cutoff for \(\beta>1\). By (19),
\[
 \frac{C^+_{\le S}(G/m)}{G/m}
 \ge c_4\,\frac{\binom S{S/2}}{G S^2}\gg S^{-3}
\]
independently of \(m\). Sum over \(2^{L_0}\) products. Since \(L_0=\exp(nH_2(\alpha)\log2+o(n))\) dominates \(\log S=O(n\log n)\), the same double-log lower bound as (14) follows. In particular \(\log W_+^{\rm loc}(X)/\log\log X\to\infty\), stronger than divergence on the central windows alone. For the global upper bounds apply (23) divided by \(q\) on the \(X^{o(1)}\) possible denominators. The local weights are dominated by the global ones. The global weights are bounded below by a positive constant for large \(X\) from \(q=1\). \(\square\)

**Theorem 144.5 [P], using (20).** For \(L=\lfloor\beta\ell X\rfloor,\ \beta\ge1\), the precise convolution summation is
\[
 \begin{split}
 A_\epsilon(X)&=\sum_{\substack{d\le X\\d\ {\rm odd}}}N^\epsilon_{\le L}(d)\\
 &=\sum_{q\le X} C^\epsilon_{\le L}(q)
       \left\lfloor\frac{\lfloor X/q\rfloor+1}{2}\right\rfloor
 =\frac X2 W_\epsilon(X)+O(X^{e_\epsilon+o(1)}).
 \end{split}                                                        \tag{27}
\]
In particular \(A_+(X)=X^{1+o(1)}\) and \(A_-(X)=X^{1+o(1)}\). For the negative sign one has the stronger moving main term
\[
 A_-(X)=\frac X2\,\mathcal H_-(L)+O(X^{\eta+o(1)}),\qquad
 \mathcal H_-(L)=\sum_{q\ge1} C^-_{\le L}(q)/q.
 \tag{28}
\]
For either sign \(A_\epsilon(X)\asymp X W_\epsilon(X)\). Thus even the positive global **mean per odd offset** exceeds every fixed power of \(\log X\) eventually.

[P] **Proof.** Every odd multiple \(d/q\) is allowed, including multiples of 3. Counting such multiples in (10) gives the floor in (27), with absolute rounding error at most \(1/2\) per cycle. For real \(u\ge1\) the number of positive odd integers through \(u\) is between \(u/3\) and \(u\). This gives the two-sided comparison even where a rounding estimate alone is inconclusive. Every odd \(d\) has at least the scaled \(q=1\) cycles once \(L\ge11\), ruling out a sublinear cumulative minus law. Finally (24) and the same \(2^{o(L)}\) support bound over **all** gaps give
\[
 \sum_{q>X} C^-_{\le L}(q)/q \le X^{\eta-1+o(1)}
\]
because \(\log q=O(L)\) on the support. This proves (28).

[P] For offsets built by convolution of the **local** counts \(C^\epsilon_{\le\beta\ell q}(q)\), the same floor formula and (25) yield the minus main term \((X/2)W_-^{\rm loc}(\infty)+O(X^{\eta+o(1)})\). This local convolution does not impose a common period bound on a whole offset. The global negative average instead tends, in the extended sense, to \(\sum_{q\ge1}C^-(q)/q\) after division by the number of odd offsets. This follows by monotonicity of \(\mathcal H_-\) in (28). The global weight \(W_-\) has the same extended limit. 

[H] Finiteness of that last unrestricted series, a fixed constant in (28), and a finer equivalent for the positive harmonic weight are not established. A local dyadic estimate cannot be applied uniformly to \(q\ll X\) with the larger period cutoff \(\beta\ell X\). Even one infinite fixed fiber would make the unrestricted series infinite. The exponential separation is for the specified rational counts. It gives neither an unrestricted cumulative upper law nor a power gap for total offsets.


# III. Certificates and adversarial audit

## 10. Exact finite populations

### 10.1. Nine nonlinear maps

[C] For each map the starting interval is \(1,\ldots,10^6\). A basin count means observed entrance on the specified cycle, including starting vertices. A crossing means the trajectory reached the stated cut before a cycle was certified. It carries **no** permanent escape label. \(P\) here means \(g=y(y-1)\). The numbers following each minimum in parentheses are its period and hit count.

| map | cycles reached | certified basin data | crossings |
|---|---:|---|---:|
| \(V+\) | 5 | 1 (2, 20), 3 (6, 158514), 9 (11, 464921), 15 (7, 352360), 33 (9, 24185) | 0 |
| \(V-\) | 4 | 1 (2, 310270), 3 (1, 382019), 39 (3, 167859), 771 (38, 139852) | 0 |
| \(A+\) | 9 | 1 (2, 206), 7 (8, 296779), 27 (8, 86082), 121 (6, 9415), 1641 (60, 524441), 4351 (34, 78441), 55241 (160, 2267), 61977 (12, 2218), 14476311 (18, 1) | 150 at \(2^{4096}\) |
| \(A-\) | 2 | 1 (2, 892752), 7 (1, 107248) | 0 |
| \(P\) | 2 | 1 (2, 20), 3 (4, 54) | 999926 at \(2^{60}\) |
| \(R+\) | 19 | largest basin 395 (66, 746708) | 0 |
| \(R-\) | 2 | 1 (2, 394095), 3 (1, 605905) | 0 |
| \(J+\) | 6 | largest basin 15 (25, 899880) | 0 |
| \(J-\) | 10 | largest basin 7 (4, 711280) | 0 |

[C] The full table is in `census.csv`. The \(R+\) scan found a period-378 orbit with minimum \(62600647572158741005795563800883\), reached by 11 starts. The nontrivial \(V+\) orbit at 3 and the \(V-\) orbit \(39,57,78\) can be checked directly. Both valuation signs have more than one positive cycle even though every shifted pair in (6) has Haar meeting probability one. [H] This does not decide whether either valuation map has a divergent positive orbit, whether there are additional basins beyond the tested starts, or the eventual fates of the indicated crossings.

[P] **Algorithm.** Trace deterministic paths with a slow and a double-speed pointer, caching only resolved destinations. For nonnegative integers below \(2^{60}\) the linear-size products fit unsigned 64 bits, and \(P\) uses a 128-bit product before clipping at the cut. A clipped value is absorbing only in the search. A pointer collision below the cut implies a cycle, whose minimum is obtained by one lap. For \(A+,R+\) each distinct first exit has its own label. The second pass continues from that **exact** value, using base-\(2^{64}\) limbs with a guard limb and a doubling-interval cycle detector. A carry is retained at each limb and the previous high bit supplies the shifted mask. A wider result is recorded as a crossing. A return to the starting range uses its already computed label. Memoized high-state links use full limb equality, and an entry under construction is excluded. A cycle too large for a small minimum label is retraced with unbounded Python integers. The directed links are followed to terminal labels with a check for unresolved loops. Every reported cycle is retraced from its minimum and its least period and odd count checked independently. The initial cut table is an intermediate result. The final table includes the continuation pass.

### 10.2. Both signs at small denominators and offsets

[C] The direct scan takes all 337 admissible \(q\le1009\) and all \(1\le x\le100000\) coprime to \(q\), **30,732,207 starts per sign**. It stops at a certified cycle, a prior resolved destination, or exit from the positive half-line. Negative and zero inputs cannot subsequently enter a positive minus cycle. There were 30,443,639 such exits on the minus side and none on the plus side. No trajectory in this scan remained undecided.

[P] Define \(\widehat C(q)\) as the number of distinct cycles reached from these starts, and \(C_M(q)\) as the number with minimum \(\le M=100000\). These are lower bounds on \(C\). The second is exact for its minimum restriction since it includes every possible minimum. Define \(\widehat N(d)=\sum_{q\mid d}\widehat C(q)\), a count of scaled observed orbits. For a common bound on the actual integer minimum at offset \(d\), use instead \(N_M(d)=\sum_{q\mid d} C_{\lfloor Mq/d\rfloor}(q)\), where the subscripts in this sentence bound **minimum**, not period. This follows by multiplying each minimum by \(d/q\). In particular \(N_M\) need not be invariant under multiplication of \(d\) by 3.

[C] Exact totals and sign comparisons. The \(C\) rows use the 337 denominators, and the \(N\) rows use all 505 odd offsets.

| population | plus | minus | plus leads | minus leads | equal |
|---|---:|---:|---:|---:|---:|
| \(\widehat C\) | 1230 | 355 | 307 | 18 | 12 |
| \(C_M\) | 1227 | 355 | 307 | 18 | 12 |
| \(\widehat N\) | 3831 | 2569 | 297 | 148 | 60 |
| \(N_M\) | 3814 | 2427 | 299 | 146 | 60 |

[C] Examples, with \(C=0\) by extension for nonadmissible offsets. The maximum observed plus multiplicity is 52 at 499. The minus maximum is 136 at 311. All 337 denominators occur for plus, 48 for minus. The only three extra plus cycles beyond the minimum cap have \(q=551\) and minima \(120665,141305,199345\).

| \(d\) | \(\widehat C^+\) | \(\widehat C^-\) | \(\widehat N^+\) | \(\widehat N^-\) | \(N_M^+\) | \(N_M^-\) |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 3 | 1 | 3 | 1 | 3 |
| 3 | 0 | 0 | 1 | 3 | 1 | 3 |
| 5 | 5 | 0 | 6 | 3 | 6 | 3 |
| 7 | 1 | 0 | 2 | 3 | 2 | 3 |
| 11 | 2 | 1 | 3 | 4 | 3 | 4 |
| 13 | 9 | 0 | 10 | 3 | 10 | 3 |
| 17 | 2 | 2 | 3 | 5 | 3 | 5 |
| 23 | 3 | 8 | 4 | 11 | 4 | 11 |
| 77 | 1 | 3 | 5 | 7 | 5 | 7 |
| 139 | 1 | 35 | 2 | 38 | 2 | 38 |
| 311 | 2 | 136 | 3 | 139 | 3 | 139 |
| 499 | 52 | 0 | 53 | 3 | 53 | 3 |
| 551 | 6 | 0 | 12 | 5 | 8 | 5 |
| 933 | 0 | 0 | 3 | 139 | 3 | 43 |
| 1001 | 2 | 0 | 22 | 7 | 22 | 7 |
| 1009 | 2 | 0 | 3 | 3 | 3 | 3 |

[C] The sharp minus spike at 311 includes the near-critical slice \(3^{12}-2^{19}=7153=23\cdot311\), also visible at 23. The minus cycles at 1 have minima \(1,5,17\). [H] A zero in a sampled count is not a nonexistence theorem for the unrestricted fiber.

### 10.3. Complete word slices

[C] Let \(P_\epsilon(S)\) count all primitive cycles of length \(S\) across exact denominators of sign \(\epsilon\), and \(U_\epsilon(S)\) the subset with no cancellation. The census has no height cutoff.

| \(S\) | \(P_+\) | \(P_-\) | \(U_+\) | \(U_-\) |
|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | 0 | 1 |
| 2 | 1 | 0 | 1 | 0 |
| 3 | 1 | 1 | 1 | 1 |
| 4 | 2 | 1 | 2 | 1 |
| 5 | 5 | 1 | 5 | 1 |
| 6 | 6 | 3 | 5 | 3 |
| 7 | 14 | 4 | 13 | 4 |
| 8 | 26 | 4 | 23 | 4 |
| 9 | 42 | 14 | 41 | 13 |
| 10 | 82 | 17 | 72 | 16 |
| 11 | 135 | 51 | 121 | 50 |
| 12 | 271 | 64 | 238 | 50 |
| 13 | 546 | 84 | 497 | 84 |
| 14 | 915 | 246 | 814 | 217 |
| 15 | 1853 | 329 | 1679 | 319 |
| 16 | 3652 | 428 | 3178 | 384 |
| 17 | 6429 | 1281 | 5870 | 1106 |
| 18 | 12808 | 1724 | 11568 | 1443 |
| 19 | 22637 | 4957 | 20469 | 4481 |
| 20 | 45487 | 6890 | 38784 | 6477 |
| 21 | 90410 | 9448 | 82791 | 8869 |
| 22 | 163293 | 27264 | 148447 | 21478 |
| 23 | 326419 | 38303 | 298832 | 35478 |
| 24 | 645920 | 52950 | 566584 | 42052 |
| **sum** | **1320954** | **144065** | **1180035** | **122532** |

[P] **Enumeration check.** Generate binary prefixes by copying the bit one current period back or raising a copied zero to one, resetting the candidate period to the full prefix length on a raise. At a leaf retain only full period and positive weight. Start with a zero sentinel at index zero, suffix comparison length zero and candidate period one. The recursion maintains that every proper suffix is lexicographically at least the prefix of the same length, with equality exactly at borders. To justify the rule, a prefix with smallest period \(p\) has longest proper border of length \(n-p\). Copying its next bit extends that border. The shorter borders require no larger bit, since their following bits are compared inside the longer border using the suffix property. Raising strictly breaks all borders and makes all these comparisons strict. With \(p=n\) the empty border plays the same role. A retained word is strictly smaller than every proper nonempty suffix in the first differing bit, hence is the unique least rotation of a primitive necklace. Completeness is independently checked at every \(S,K\) by
\[
 \binom SK=\sum_{r\mid(S,K)}(S/r)\,P(S/r,K/r)
\]
where \(P(s,k)\) counts the retained primitive necklaces of that weight. The identity partitions all marked words by repetition count, so these checks would also detect any missing necklace. The numerator is updated by \(Q\mapsto3Q+2^i\) at each one. Up to 24 all powers and numerators are at most \(3^{24}<2^{39}\).

[C] Exactly 506 plus and 300 minus necklaces here have \(q\le1009\). In **every** \((S,K,\epsilon)\) slice those counts agree with the direct census restricted to these periods. The counts at \(q=1\) through period 24 are 1 and 3. The observed length-24 ratio is \(645920/52950\), to be compared with the order in §8.

## 11. Five executable controls and Theorem M

[C] The checks in `verify.py` include the following five families. [P] The last column identifies which implication fails or which hypothesis changes. The controls are separate experiments.

| control | [C] witness | [P] scope of failure |
|---|---|---|
| \(3x-1\) | \(5,7,10\) and a length-11 orbit at 17, besides 1 | Negation on \(\mathbb Z_2\) preserves the binary shift data. The sign of \(D\) selects the other real chamber. Haar or parity information cannot select the positive integer fiber. |
| \(3x+5\) | cycles of minima \(1,5,19,23,187,347\), the last two of period 27 | The multiplier is unchanged. At 187, \(G/(G,Q)=5\), so \(G\mid5Q\) while \(G\nmid Q\). Coprimality and the exact global offset matter. |
| \(5x+1\) | minima \(1,13,17\), periods \(5,7,7\) | Binary coding persists. Replacing 3 by 5 changes the logarithmic drift and moves the entropy threshold below \(1/2\). The contraction factor in §5.3 no longer follows. Cycles alone do not prove escape. |
| Carry-free \(\mathbb F_2[z]\) | mask 13 gives the cycle \(1,7,2\) besides the fixed point 13, mask 31 gives \(1,14,7,11\) besides 31, and mask 35 gives cycles at \(1,7,13,35\). Every mask \(b\) fixes \(b\). All three parity tables are bijective through 10 bits. | Use \(f/z\) at constant term zero, \(((1+z)f+b)/z\) otherwise, storing coefficients as bits with XOR addition. The minimum inequality and ordered integer sizes in (23)–(24) have no such interpretation. |
| Sparse \(O(\log X)\) edits | 512 odd steps from each seed 27 and 1009 separately, 257 changed arrows each, final bit lengths 305 and 310 | Along that ray take \(d(x)=7\) at \(1\bmod4\), otherwise 1. Each successor \((3x+d(x))/2\) stays odd and exceeds \(3x/2\). Edit only this growing ray. Every fixed-time spatial statistic of the unedited path changes on at most \(O_t(\log X)\) starts by counting preimages before the first edit. The affine numerator with globally fixed \(+1\) is lost, as is the general claim of exact cylinder compatibility. |

[R: project audit taxonomy, [Theorem M autopsy](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, [`docs/STATUS.md`](../../docs/STATUS.md) Tests 59, 64, 76, 93, 116, 117, 133, 138 and 153, and the F-REC and F-LOC rows of the Theorem M table in [Dossier #21](./rotating-local-limit-and-fusion-graphs.md). Audit vocabulary only] Theorem M applies by soundness to premises shared by a specified comparison class. [P] A valid uniform implication cannot have a counterexample within that class. Failure of a uniqueness argument does not by itself refute a finiteness or no-escape argument.

| class | [P] audit of the proposed engines |
|---|---|
| F0 | General periodically affine branches allow the cycling controls. The bounded valuation truncation in §4 is itself periodically affine. Growth in §2 instead uses an integer polynomial with special coefficients. |
| F1 | A closed local condition on positive integers persists on their profinite closure. The shift criterion and binary inverses do not detect real positivity or divisibility by the entire varying gap. |
| F2 | Fixed-horizon spatial tests tolerate sparse changes. The ray above destroys universal descent while preserving those limits. Exact continuity is a separate premise. |
| F3 | Bounded offsets even in \(1\bmod6\) permit the ray. Exact evaluation of \(Q\) in (11) depends on using the same offset at every odd step. |
| F4 | Zero Haar mass of failed meetings and density zero of never descending coexist with separate positive cycles. An exceptional integer does not supply macroscopic probability by itself. |
| F5a | Every nonzero parity necklace has rational closure with the appropriate sign. The sieve most easily produces \(q=G\), at the opposite gcd extreme from \(q=1\). |
| F5b | A fixed period or bounded number of runs cannot control arbitrarily large periods. The factor \((1+L)^{C+1}\) in (23) was retained and only absorbed at the specified logarithmic scale. |
| F6 | Counting components at \(d=1\) or asking for a single basin would restate an unresolved step. The convolution's \(q=1\) summand remains a free input to the aggregate estimates. |
| F7 | Small-modulus cancellation in (16) is not cancellation of the coherent error at full modulus \(G\). The residue bound (17) need not beat the mass of a single orbit. |
| F8 | Haar-uniform binary words are used at the input. No uniform transport through a higher-entropy ternary or quintuple image is assumed. Even the real position of a shifted parity code need not stay spatially uniform. |
| F9 | Equal local parity behavior permits different integer lifts. The corrected heights and the valuation fixed point use actual integer representatives. Lifting a residue test alone cannot supply them. |
| F10 | The placement of incoming arrows matters. Neither marginal inverse counts nor (6) identify the basin of a single ordinary integer. The disjoint valuation cycles witness this gap. |
| F11-NF | The real minimum, integer heights in the three-return argument, and the single rational numerator in (23) use the ordered rational setting. The two local norm scales in a general number field are insufficient premises. |
| F12-GGT | Translation lengths and data at 2 and 3 miss the full product of denominator primes. Formula (11) demands all those factors at once. Conjugating the affine action locally does not decide integrality. |
| F-REC | The two coupled histories share every newly exposed bit. The proof at (8) uses conditional fairness of a single bit. Likewise the mixed-pair sieve conditions on weights before multiplying orientation factors. No independent recursive subtrees are assumed. |
| F-LOC | Fixed-depth convergence gives (5) in its stated order of limits. It gives no control at an arbitrary late landing. The difference between the two period windows in §9 is another failure of changing limits without a tail estimate. |

[P] **Referee verdict.** The new obstructions are exact for the proposed packages of premises. They provide no positive exclusion margin for a second \(+1\) cycle or an escaping integer, at \(2^{71}\) or any other verification floor. The closest-chamber lower bounds deliberately choose a gap comparable to the full scale, while the upper estimate reads a prefix at the reduced scale. Neither test singles out an integer at which cancellation is complete. [H] The two unresolved global cases in the original conjecture remain the nontrivial positive cycle and the unbounded positive orbit.

## 12. Reproduction and error control

[C] From the Stage-1 verification bundle directory run `(ulimit -v 240000 && timeout 12s ./replay.sh)`. The digest check covers the Stage-1 manuscript under its archived file name in the parent directory, so that file must accompany the bundle (Stage 2, `M4`). The driver uses a C11 compiler with 128-bit integer support and standard Python 3. It checks the manuscript and source digests, compiles with warnings as errors, regenerates all nine data files, checks the manuscript tables against them and verifies their SHA-256 digests. Each job has its own 12-second cap under the virtual memory limit. The paths and affine scan run concurrently. The output tables contain integers only.

| file | [C] certificate |
|---|---|
| `maps.csv`, `edges.csv`, `census.csv` | initial cut, exact continuation graph, final basin and crossing counts |
| `starts.csv`, `cycles.csv`, `offsets.csv` | all signed input totals, cycle minima with lengths, weights and hits, divisor sums and scaled minimum bounds |
| `words.csv` | all 300 weight slices including zero primitive counts |
| `verified.txt` | reverse-search statistics, cylinder and coefficient checks, delayed recurrence, cycle and control traces, population checks |
| `bounds.txt` | outward rational bounds on the entropy, drift and digit integrals |

[P] **Rounding certificate.** The constants use
\[
 \log x=2\sum_{j=0}^{N-1}\frac{z^{2j+1}}{2j+1}+E,\qquad
 z=(x-1)/(x+1),\qquad 0\le E\le\frac{2z^{2N+1}}{(2N+1)(1-z^2)}
\]
for \(x\ge1\), by integration of the geometric series. The entropy uses 36 terms with rational endpoints, enclosing each factor separately. For (4) split \([1,2)\) into cells \([x/M,(x+1)/M)\), \(M=8192\). At shift \(s=1,2\), retain only the known mask bits at positions at least \(s\) in the scaled integer, giving \(r\). The ratio of mask to input lies between \(r/(x+1)\) and \(\min(x,r+2^s)/x\). Reverse endpoints for the minus sign. The log routine inverts arguments below one, so \(0\le z\le3/5\). With scale \(2^{46}\) it rounds \(z\) and successive powers down. The power error in scale units is at most \(1+3j\) at term \(j\) by the product rule for errors of numbers in \([0,1]\). Twice the accumulated error including integer divisions for 20 terms is below 2000 units, with a further allowance for the displayed geometric tail. Final decimal endpoints are rounded outwards.

[C] The frozen target hash observed was `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. The scripts also verify all nine branch permutations modulo 4096, all length-10 parity tables, the first 127 coefficient divisibilities, the two height identities through 65536, and the delayed baseline against direct iteration on 4096 starts for 24 dates per sign. The replay also checks the divisor inversion, the prime-product counterexample at period six and the strict prefix bound on every observed minus minimum. These tests supplement the proofs. The replay requires no repository edits.

## Referee Certification Record (Stage 2, Wave 133)

**Verdict: `CERTIFIED WITH ERRATA`.** 0 fatal errors, 3 repairable errata (`E1–E3`, all absorbed above), 10 minor notes (`M1–M10`). The audit comprised 38 independent checks, all passing, besides the Stage-1 replay.

**Replay and integrity.**
- The frozen [`Collatz/Statement.lean`](../../Collatz/Statement.lean) hash matches.
- All 9 source digests and all 9 output digests verify.
- The full Stage-1 replay passes in 6.4 s under `ulimit -v 240000` with a 12 s cap. It regenerates every data file byte for byte, also after relocating the bundle together with the archived manuscript.

**Independent recomputation.** The referee wrote fresh C11 and Python code from the definitions, without Stage-1 code. Every job ran under `ulimit -v 240000` and `timeout 12s`.
- **Nine maps, \(10^6\) starts each.** Bignum to \(2^{4096}\), with distinguished-point memoization. All 68 census rows are identical, including every hit count. \(V+\) has cycles \(1,3,9,15,33\) and \(V-\) has \(1,3,39,771\). \(A+\) has 9 cycles and 150 crossings at \(2^{4096}\). \(R+\) has 19 cycles, including the period-378 orbit with a 32-digit minimum. \(P\) has 999,926 crossings at \(2^{60}\).
- **Signed scan.** 337 admissible denominators, 30,732,207 starts per sign, 30,443,639 minus exits, 0 undecided. All 1,585 cycle rows (minimum, period, weight, hits) are identical. Every §10.2 total, win count, maximum, support count and example row matches, including \(1230\) vs \(355\) cycles.
- **Theorem 144.1, checked directly.** Iterating \(T_{\pm d}\) for every odd \(d\le1009\), multiples of 3 included and with no coprimality filter, gives exactly the convolution \(N_M(d)\) on all 505 offsets (3,814 and 2,427).
- **Necklaces.** Words were enumerated by minimal rotation, independently of the Stage-1 border recursion. All 300 \((S,K)\) slices are identical, giving \(1{,}320{,}954\) vs \(144{,}065\) primitive cycles and \(1{,}180{,}035\) vs \(122{,}532\) uncancelled ones. The Möbius binomial identity holds in every slice. The 506 and 300 necklaces with \(q\le1009\) agree with the direct census in every \((S,K,\epsilon)\) slice.
- **2-adic layer.**
  - The Mahler criterion of Theorem 143.1(5) holds through \(k=256\) for all nine branches. The right-shift mask fails it, and 20 random triangular-form isometries pass it.
  - Every branch permutes \(\mathbb Z/2^r\) for \(r\le12\), and parity coding is bijective at length 14.
  - The height identities (3) hold exactly: the step identity for \(n<2^{17}\), and the two-sided inequality for \(n<2^{13}\), \(t\le60\).
  - \(A-\) and \(R-\) terminate for \(n<2^{17}\) within \(0.60(1+\ell n)^2\) steps.
  - At \(c=1\), only \(1,5,13\) satisfy \(F^3(n)\le n\) among odd \(n\le10^6\).
  - Square discriminants occur only at \(c=7,9\), with ratios \(-11/3\) and \(7/3\).
  - The bounded valuation variants keep their cycles for \(r=2,\ldots,8\).
- **Theorem 143.4.**
  - The baseline (7) equals direct iteration minus the explicit pending terms on 4096 starts × 24 dates, and its memory equals the signed pending count.
  - The coupled recursion (8), with exchange, matches two independent baselines on 2048 pairs × 30 dates.
  - The one-step inequalities of §5.3 hold on \(10^6\) brute-forced states, and \(\lambda_0<0.974\) by rational brackets.
  - The §5.4 steering policy reaches the certified seed set from all 97,281 balanced states tested per sign, with no violation of \(|b'|\le3|b|/4+8\).
  - The reverse-BFS certificate, reimplemented from (8), reproduces 564/564 seeds, 5843/5583 states and distance 11 for \(V+\), and 6151/5959 states and distance 12 for \(V-\).
- **Constants.** Independent integer interval logarithms give \(\rho\), \(\eta=0.94995552718833063481\ldots\), \(\delta_0=0.05004447281166936518\ldots\) and \(\tfrac12\ell(3/4)\). All six drift enclosures, at 8192 cells, lie strictly inside the printed intervals, so the signs \(\mathcal D(A,+)<0<\mathcal D(R,+)\) are confirmed. Exact shell means at \(m=26\) agree.
- **Controls and lemmas.**
  - All five controls reproduce: \(3x-1\); \(3x+5\), with \(G/(G,Q)=5\) at 187 and 347; \(5x+1\); the three \(\mathbb F_2[z]\) masks; and the sparse rays, with 257 edits and bit lengths 305 and 310.
  - The rotation identity, the itinerary of \(Q/D\), and the bound \(q<G\) for proper powers all hold through \(S\le12\).
  - \(N^+_{\le6}(77)=3\).
  - The cyclotomic constant is \(4.16\le12\).
  - The scale lemmas of §§7.2 and 9 hold over a wide range of \(X\).

**Proof audit.** Every proof was re-derived line by line:
- the Newton/Vandermonde coefficient argument and the unit-difference step of Theorem 143.1;
- the Subspace application, the two-equation elimination and the rational-root case analysis of Theorem 143.2;
- all interval cases of Theorem 143.3;
- the pending-term bookkeeping, LTE valuations, the return tail (9), the Hölder/Fatou tightness argument and the steering argument of Theorem 143.4;
- the valuation invariants of Theorem 144.1;
- the pair-switch Fourier attenuation, the prefix-uniqueness bound and the Bonferroni/large-prime sieve of Theorem 144.2;
- the minimum-prefix argument and divisor-support bound of Theorem 144.3;
- the dyadic and construction arguments of Theorems 144.4–144.5.

No step failed.

**Absorbed errata.**
- `E1`: the abstract listed \(1,23,139,311\) as the denominators where the minus sign leads. In fact it leads at 18 of 337, including \(77\), which appears in the §10.2 table. The bullet now gives the full count with examples.
- `E2`: public hygiene. An internal author label, an absolute temporary replay path and bare wave labels were replaced by bundle-relative replay instructions and repository-relative dossier links.
- `E3`: dependency flags. The imports from Dossiers #30 and #32, and the audit vocabulary from Dossier #21, lie outside those dossiers' conditional or external-review blocks. The dependency map now says so.

**Minor notes.**
- `M1`: the \(\mathbb F_2[z]\) cycle lists for masks 13 and 31 omitted the trivial fixed point \(b\). It is now stated.
- `M2`: the Lagarias locator for (20) was not checked on source because the host refuses automated access. The bound is classical.
- `M3`: AKY §2 states the van der Put form of compatibility. The Mahler form of Theorem 143.1(5) is Anashin's criterion and is proved here.
- `M4`: the Stage-1 replay needs the sibling Stage-1 manuscript under its archived name.
- `M5`: Theorem 143.4 is qualitative. Simulated absorption is slow (about 33% for \(V+\) and 46% for \(V-\) by \(t=4\cdot10^4\)), and this is now recorded as [H].
- `M6`: the printed drift intervals are conservative. Tighter independent enclosures lie inside them.
- `M7`: the abstract restricted the negative convergence to \(\beta>1\), while Theorem 144.4 holds for \(\beta\ge1\). This is aligned.
- `M8`: (15) is the sign-free fixed-weight sieve of Dossier #30 Theorem 128.2, re-proved for uniformity at the chamber boundary.
- `M9`: in the census, the maps \(V\pm\), \(A-\), \(R\pm\) and \(J\pm\) never exceed four 64-bit limbs on \([1,10^6]\). Only \(A+\) needs the \(2^{4096}\) cut.
- `M10`: the odd-root truncations in §2 can repeat between consecutive \(r\) (e.g. \(r=37,38\)). The word "distinct" covers this.

No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **[H] `Collatz.Conjecture` remains open; neither direction is established here.**
