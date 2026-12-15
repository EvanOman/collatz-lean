# Stage-2 Certified Permanent-Theory Dossier #22 — Higher-Degree Number Fields, Periodic Polynomial Words, and Quantum Transport on Inverse Trees

> **Epistemic status:** **STAGE-2 CERTIFIED WITH ERRATA ABSORBED.** An independent hostile cross-model referee audited every statement line by line. The complete Stage-1 replay passed under `ulimit -v 240000` and `timeout 12s` per job, reproducing all 20 result digests. It covered 74 quartic global tests, 36 ternary census shards, and the modular characteristic, support and mixing certificates. Independently written code also recomputed every table and certificate it covered (§18), with 0 mismatches. Those checks included exact class-group certification of all 93 relevant fields and exact Berlekamp–Massey support certificates at all 167 primes. The referee found 0 fatal errors. Errata E1–E5 (repairable) and M1–M10 (minor) are absorbed and listed in §17. E1 adds the four mixed-signature quartic fields that Stage 1 left unresolved. These are paper proofs; there is no Lean. `Collatz.Conjecture` remains **open**, and no computation here verifies an infinite asymptotic.
>
> **Markers:** [P] paper proof given here; [C] bounded exact computation; [R] attributed input; [H] open question or unproved inference. A tag governs the block that follows it, including its formulas, proof steps and attached tables, until replaced. A combined tag means the proof uses the indicated inputs. Decimal endpoints are rationals. Stage-2 additions are marked "(Stage 2)".
>
> **Dependency map ([R]):**
> - **(Ni)** D. Nichols, *Analogues of the 3x+1 Problem in Polynomial Rings of Characteristic 2*, [arXiv:1610.02545](https://arxiv.org/abs/1610.02545) (2016), published in *Experimental Mathematics* ([doi:10.1080/10586458.2016.1227734](https://doi.org/10.1080/10586458.2016.1227734)). Two parts are used.
>   - Theorem 2.2 (PDF p. 6): for odd `m ∈ F_2[t]` with divisor `π = t` and offset `+1`, finite degree-drop stopping time has density 1 when `deg m ≤ 2`.
>   - §2.2.2 (PDF p. 15): an empirical remark for `m = t^2+t+1`, "all observed lambdas were multiples of 4".
>
>   **Benchmark only**; no proof below uses it.
> - **(Nam)** P. T. Nam, *Functional Analysis II*, lecture notes, Winter 2020–2021, §2.2, Spectral theorem ([PDF p. 13](https://www.math.lmu.de/~nam/LectureNotesFA2021.pdf#page=13)): "any self-adjoint operator is unitarily equivalent to a multiplication operator". The notes assume separable Hilbert spaces (p. 11), which holds for every `ℓ^2` of a countable vertex set used here. Used for the spectral resolution of bounded self-adjoint adjacency operators in Part II.
> - **(D14)** Dossier #14, Theorem 94.3 ([`shift-ideals-and-inverse-branch-cstar.md`](shift-ideals-and-inverse-branch-cstar.md)), resting on T. Katsura, Trans. Amer. Math. Soc. 356 (2004), [arXiv:math/0207252](https://arxiv.org/abs/math/0207252).
>   - Content: for `σ = ±1` and multiplier 3 on `ℓ^2(ℕ_{>0})`, the generator identification `S_i^{(+)} ↦ S_i^{(−)}` extends to a `*`-isomorphism, isometric at every matrix level.
>   - Used **only** for sign-blindness of fixed `*`-polynomials in the uncut inverse branches (§15.1), where an independent proof is also given.
>   - It does not cover multiplier 5 or cut trees.
> - **(D19)** Dossier #19 §4 and §8.2 ([`extremal-trees-sumsets-and-quadratic-countermodels.md`](extremal-trees-sumsets-and-quadratic-countermodels.md)), with Dossier #15 Theorem 15.6 ([`late-landings-and-3adic-renyi-spectrum.md`](late-landings-and-3adic-renyi-spectrum.md)) for the base case `q = 3`.
>   - These supply the window method for Rényi exponents and its split-case transfer to quadratic orders.
>   - Theorem 111.2 adapts that machinery. Dossier #19 makes **no** claim in the ramified case, so the ramified half of (1) rests on the inline argument of §2.
> - **(D17)** Dossier #17, Theorem 17.14 ([`mahler-popcount-and-level-additive-energy.md`](mahler-popcount-and-level-additive-energy.md)): all-depth labeled-tree root invisibility for odd offsets in `{1,7,…,43}`, with colour given by the odd part mod 3. This is the model for the exact rooted comparison of §15.1 and the F10 row; the comparison itself is verified inline.
> - **(D18)** Dossier #18 §6 ([`extremal-records-and-modular-cutoff.md`](extremal-records-and-modular-cutoff.md)): the random branches `x/2, (3x+d)/2` stated before display (9), and the directed cutoff of Theorem G. **Background only.** That cutoff is not applied to the walk `e_x ↦ e_{2x} + e_{(3x+1)/2}` of §13.
> - **(M)** Meta-barrier catalogue:
>   - Theorem M and `F0–F8` (including `F5a/F5b`): [`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md);
>   - `F9`: [`../autopsies/wave82-thmh-cert-and-c46-w8-kill.md`](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md);
>   - `F10`: [`../autopsies/wave99a-theorem-m-inversion-and-f10.md`](../autopsies/wave99a-theorem-m-inversion-and-f10.md);
>   - `F11-NF`, defined for quadratic orders: Dossier #19 §11;
>   - `F-REC` and `F-LOC`: as used in Dossier #21 §12 ([`rotating-local-limit-and-fusion-graphs.md`](rotating-local-limit-and-fusion-graphs.md)), with content from Dossier #12, Theorems 91.1 and 92.1 ([`multiplicative-threshold-and-local-limits.md`](multiplicative-threshold-and-local-limits.md)). §15.3 states both definitions explicitly.
>
>   The extension of F11-NF to all degrees `n ≥ 3` is new here (Theorem 111.7).
> - **Background only:** the methodology and status filter [`../../docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and [`../../docs/STATUS.md`](../../docs/STATUS.md) through Test 137 (Dossier #21); Dossier #20 ([`real-floor-parity-and-shift-synchronization.md`](real-floor-parity-and-shift-synchronization.md)); the frozen statement `Collatz.Conjecture` in [`../../Collatz/Statement.lean`](../../Collatz/Statement.lean). The Stage-1 report is [`../autopsies/wave111b-c111-higher-fields-polys-and-c112-quantum-walks.md`](../autopsies/wave111b-c111-higher-fields-polys-and-c112-quantum-walks.md) (Tests 138–139).
> - Everything else is proved inline. External class-group computations (Stage 2, E1) are labelled `[C]` and name the certification used.
>
> **Scope boundary:**
> - Part I classifies number fields with norm-`(2,3)` elements that contract **in mean** at every place. It proves **actual** escape only through the separation criterion of Theorem S, and actual norm growth only in probability (Theorem D).
> - The polynomial results count and construct cycles. They decide neither escape nor universal periodicity.
> - Part II concerns adjacency operators and quantum walks on inverse trees and on `F_p`. These are sign-blind or sparse-edit-stable in the precise senses of §15, and none of them can by itself decide the frozen statement.
>
> **Notation.** Symbols are local to their part.
> - In Part I, `π, m, d` are the binary prime, ternary prime and offset; `e = v_m(3)`; `θ = m/π^2`.
> - In §§5–8, `π, m` are polynomials.
> - In Part II, `A` is an adjacency operator, `ρ_q` the multiplier-`q` tree norm, and `r(z)` the free-ray root.
> - In §§13–14, `U, V` are the modular permutations, and `B` a directed compression.
> - The circle constant is written `π_circ` wherever `π` is also in use.

---

## 0. Abstract and main theorems

**[H] `Collatz.Conjecture` remains OPEN.** The target is that every positive integer reaches 1 under the ordinary halving and \(3x+1\) rule. [P] On positive integers the shortcut joins an odd step to the compulsory halving of its even output. The omitted even output cannot be 1, so reaching 1 is unchanged. All other rings and graph walks here are comparison systems.

[P] The sign of a linear norm drift, recurrence of a symbolic walk and transport of a quantum amplitude each answer a different question. We separate them by constructing escaping number-field orbits, counting polynomial cycles of tightly constrained degree, and proving coexistence of ballistic transport and a localized state on the inverse tree.

* **[P][C] Number fields (Theorems 111.1–111.8).**
  - *Classification.* Up to field isomorphism, exactly nine cubic and 49 totally complex quartic fields admit norm-\((2,3)\) elements with negative fair log drift at every place. (Stage 2) Exactly four further quartic fields of signature \((2,1)\) do, so the complete quartic answer is 53 fields.
  - *Class numbers.* All these rings of integers are principal. The classification is of fields admitting that extra drift condition. We also give a local and principal-ideal criterion for existence of the norms alone.
  - *Pure cubic.* No unit twist balances all places. From 1, twists \(k\le-2\) escape by disjoint last-gap disks.
  - *Every degree.* In every degree at least three there are escaping examples even with full primitive orders and the unramified Rényi law.
  - *Untwisted cubic.* Theorem D proves positive actual norm growth in probability up to a controlled horizon.
* **[P] Polynomials (Theorems 111.9–111.13).**
  - For \(m=t^2+t+1,\ d=1\) in characteristic two, degree width two permits just one nonzero cycle. Width three permits exponentially many primitive cycles along the powers of two.
  - For \(m=1+t^2\) in characteristic three every balanced signed word of length \(2\cdot3^k\) is realized.
  - Explicit cycle families also exist for both irreducible binary cubic multipliers with quadratic divisor.
* **[P][C] Trees (Theorems 112.1–112.5).**
  - Equations (3) and (4) give convergent algebraic descriptions of essential spectrum and norm, with error bounds.
  - The multiplier-three norm is in \((2.53,2.54]\), the multiplier-five norm in \((2.50,2.51]\). (Stage 2) The sharper enclosures \((2.53,2.5351]\) and \((2.5005,2.5023]\) are also certified.
  - On the plus tree the zero eigenspace has infinite dimension, the root's mean return probability is at least \(1/49\), and \(d_Q(t)=\Theta(|t|)\).
  - There is pure absolute continuity near \(\pm1\).
  - Formula (Q) gives the exact limiting velocity measure on each fixed bare ray.
* **[P][C] Modular and open quantum walks (Theorems 112.6–112.11).**
  - Both symmetric spectral edge gaps are \(\Theta((\log p)^{-2})\).
  - Every eigenspace delocalizes on a density-one set of sites.
  - All 167 primes from 5 through 1009 have exact characteristic and spectral support certificates.
  - Finite propagation excludes sublogarithmic worst-start uniform mixing.
  - Exact directed pseudospectra are given by polynomial inequalities (5), with additional explicit threshold tables.
  - Open boundaries admit exponentially accurate end-localized pseudomodes.
* **[H] Outstanding questions.** This does not decide:
  - escape of 1 in the untwisted cubic;
  - escape of a polynomial in the critical binary map;
  - all remaining point energies of the tree;
  - a single asymptotic velocity for the entire tree.

  The final ledger distinguishes these questions from the original integer conjecture.

# Part I · Arithmetic dynamics beyond the quadratic models (Theorems 111.1–111.13)

## 1. The local package and what ramification costs (Theorem 111.1)

[P] In a ring of integers \(O\) let \(\pi,m\) have absolute norms 2 and 3 and let \(d\) be a unit. Use
\[
 Tz=\begin{cases}z/\pi & z\in\pi O,\\ (mz+d)/\pi&z\notin\pi O.\end{cases}
\]
The index of a principal ideal is the absolute determinant of multiplication. Both ideals are therefore prime. At \(\pi\) the residues are 0 and 1. Two inputs on the same branch lose exactly one power of \(\pi\) in their difference. Thus length-\(s\) words label \(O/\pi^sO\) bijectively by counting. Intersecting nested congruences gives an isometry of the completion onto binary sequences at distance \(2^{-j}\) for first disagreement \(j\), hence onto \(\mathbb Z_2\) as a metric probability space. This need not identify rings. For ones at \(0\le A_0<\cdots<A_{K-1}<s\), composition gives
\[
 (\pi^s-m^K)z=d\sum_{j=0}^{K-1}m^{K-1-j}\pi^{A_j}.
\]
This is sufficient for a return in \(O\), since the denominator is a \(\pi\)-unit, the right side forces the correct starting class by reduction modulo \(\pi^s\), and norms exclude zero denominator. The fair mean log absolute **linear** norm is \(\frac12\log(3/4)\).

[P] Write \(e=v_m(3)\), with valuation by successive exact division. Every unit has additive order \(3^{\lceil j/e\rceil}\) modulo \(m^j\), by factoring rational integers at 3. Thus additive cyclicity at all levels is equivalent to \(e=1\), without global splitting. If also \(\pi\equiv-1\bmod m,\ v_m(\pi^2-1)=1\), the multiplicative order is \(2\cdot3^{j-1}\). Indeed cubing a principal unit with difference of valuation \(t\) gives valuation \(\min(e+t,3t)\) unless tied, and prime-to-3 powers preserve positive valuation.

## 2. A Rényi transfer theorem (Theorem 111.2) [P, R]

[P] For independent gaps \(G_i\) with \(w_g=p(1-p)^{g-1}\), \(g\ge1,\ 0<p<1\), put \(S_i=\sum_{j\le i}G_j\). The series \(X=d\sum_{i\ge1}m^{i-1}\pi^{-S_i}\) converges in the \(m\)-adic completion with law \(\pi^{-G_1}(d+mX')\) for an independent copy \(X'\). This reads blocks of \(G_i-1\) divisions and an odd branch backwards from the last block. For \(a>1\) let
\[
 P_j=-\log\sum_x\Pr(X\bmod m^j=x)^a,\qquad
 b=-\log\frac{p^a}{1-(1-p)^a}.
\]
Then
\[
 \min\{b,(a-1)\log(3)/e\}\le\lim_j P_j/j\le\min\{b,(a-1)\log 3\}. \tag{1}
\]
The unramified formula holds in every degree. Even with ramification the word exponent is exact for \(b\le(a-1)\log(3)/e\). We give the argument, adapting the window method of Dossier #19 §4 (D19), whose base case is Dossier #15 Theorem 15.6. That machinery supplies the variational formula, superadditivity, prefix decoding and window selection. Dossier #19 §8.2 treats only the split case. The one new ingredient for ramified \(m\) is the subgroup-entropy bound in the last paragraph of this section: a unit generates an additive subgroup of order \(3^{\lceil J/e\rceil}\) modulo \(m^J\).

[P] Write \(H,D,I\) for entropy, relative entropy and mutual information, using natural logs. The chain rules follow by expanding logarithms and \(D\ge0\) by \(-\log t\ge1-t\). For reference input \(r\), output \(Y\), its negative log power sum is the minimum over tilted laws \(u\) of \(aD(u\Vert r)+(a-1)H_u(Y)\). The excess equals divergence of the output to its normalized power law plus \(a\) times conditional divergence on fibers. Equality tilts by reference output mass to power \(a-1\). For finite blocks these minimizers have bounded likelihood ratio and finite entropy. Given lower digits, the next block is a mixture of translates of unit multiples of a fresh series, by splitting at the lower length. Convexity gives \(P_{n+l}\ge P_n+P_l\). Counting cells and grouping words give both upper bounds. Division into fixed blocks and a remainder yields \(P_j/j\to P=\sup P_j/j\).

[P] Suppose \(P\) strictly below both lower thresholds. Take \(n\) prefix gaps \(W\) of total \(S\), followed by \(l=Cn\) more for a fixed large integer \(C\). Write the prefix as \(R+m^nU\) with fixed representatives for its low \(n\) digits. Above them the output is \(Z=U+V\bmod m^l\), with \(V=\pi^{-S}X'\bmod m^l\) of reference law \(v_S\) given \(W\). Under the minimizing tilt for \((R,Z)\), the score splits as
\[
 P_{n+l}=
 \underbrace{aD(W\Vert w^n)+(a-1)H(R)}_A+
 \underbrace{a\,\mathbb E D(V|W\Vert v_S)+(a-1)H(V|W)}_B+
 (a-1)I(Z;W|R).
\]
Hidden suffix fibers keep their reference conditionals. Thus \(A\ge P_n,B\ge P_l\), both excesses and the information term being \(o(n)\). Coarsening \(B\) to conditioning on \(E=(R,S)\) decreases it by \(I(V;W|E)\), still leaving at least \(P_l\). Also \((a-1)H(W|R)\ge nb-A\) by identity output.

[P] The tilted prefix likelihood ratio is at most \(\exp(P_{n+l}-P_l)\). Indeed the conditional expectation of the reference output mass to power \(a-1\) given a prefix is at most \(e^{-P_l}\) by Hölder, since both \(v_S\) and the conditional upper mixture have power sum at most \(e^{-P_l}\). For every fixed \(C\) this ratio is eventually at most \(\exp(((a-1)\log3+1)n)\). A geometric exponential moment gives \(\mathbb E[S1_{S>Kn}]=o(1)\) for fixed large \(K\) independent of \(C\), and \(H(S)=O(\log n)\) by comparison with a geometric of mean \(1+\mathbb ES\). For \(S\le Kn\), multiply the prefix by \(\pi^S/d\). The numerator satisfies \(B_i=m^{i-1}+\pi^{G_i}B_{i-1}, B_1=1\). Subtracting \(m^{i-1}\) and taking \(\pi\)-valuation decodes \(G_i\) for \(i>1\), then \(S\) gives \(G_1\). All conjugates are bounded by \(\exp(O_K(n))\), so a nonzero difference cannot be divisible by \(m^{n+l}\) for sufficiently large fixed \(C\), by integer norm. Thus \(R,U,S\) decode the prefix except on the tail where at most \(S\log2\) nats are lost given \(S\). Hence \(H(U|E,V)\ge c n\) for some \(c>0\).

[P] Divide the upper digits into length-\(J\) windows with two possible partial ends, using representatives from fixed base-\(m\) digits. By the chain rule a fixed proportion of digit positions have positive conditional entropy bounded below given \(E,U_<,V\), where \(<\) denotes preceding digits. Pick an offset modulo \(J\) retaining this proportion among window starts up to vanishing end losses. Conditioning on less information increases average entropy. Thus with \(\mathcal D=(E,U_<,V_<)\), a fixed fraction of windows and environments has first-digit entropy of \(U_i\) above a fixed positive threshold, since one digit costs at most \(\log3\). Constants are independent of \(J\).

[P] Split \(B\) by the chain rule. The reference per window is the conditional upper mixture given \(S,V_<\) (unit scaling permutes cylinders), so the score is at least \(P_J\), even after coarsening \(W,V_<\) to \(\mathcal D\). The sum of mean excesses is at most \(l(P-P_J/J)+o(n)+O(J)\). An environment with \(V_i\) entropy above \(J(P/(a-1)+\log(3)/e)/2\) costs excess at least a fixed multiple of \(J\). Fix \(J\) large enough that these consume less than half the useful fraction. Also \(\sum_i I(U_i;V_i|\mathcal D)\le I(W;V|E)=o(n)\) by replacing \(U_i\) by \(W\) and dropping \(U_<\) in the first entropy. Thus on a fixed positive fraction both entropy conditions hold with laws arbitrarily near independence as \(n\) grows, by finite-dimensional compactness.

[P] In each environment the known carry is a translation. At independence, \(H(U_i+V_i)>H(V_i)\), since equality by strict concavity forces invariance of \(V_i\) under a difference of \(U_i\) values that is a unit. Its additive subgroup forces entropy at least \(\lceil J/e\rceil\log3\). Compactness gives a fixed positive saving near independence for \(H(U_i+V_i)-H(V_i|U_i)\), always nonnegative by conditioning. Summing these gains costs at most \(H(Z|R)-H(V|W)=I(Z;W|R)\), since the known lower inputs determine the lower sum and \(W,V_<\) determine \(\mathcal D,U_i\). This contradicts \(o(n)\), proving (1).

## 3. Number fields with negative mean at every place

**[P] Two distinct classification problems.** In a ring of integers \(\mathcal O_K\), requiring elements of *absolute* norms 2 and 3 means that for each \(\ell=2,3\) some unital map \(\mathcal O_K\to\mathbb F_\ell\) has principal kernel. Indeed the determinant of multiplication gives the index of a principal ideal, and a unital ring of prime order is a field. In a PID it suffices to test the multiplication table modulo these primes. For a power integral basis this reduces to a linear factor at each prime. Signed norms, when relevant, require the corresponding sign of the generator. The explicit monogenic examples below have positive norms.

**[P] Subfield obstruction.** Both absolute norms descend to every subfield by taking products over extensions of embeddings. An imaginary quadratic subfield must be \(\mathbb Q(\sqrt{-2})\). Indeed the norm-two element has integral trace of absolute value below \(2\sqrt2\), giving possible discriminants \(-8,-7,-4\). In the last two fields reduction modulo a norm-three element would give a square root of \(-7\) or \(-1\) in \(\mathbb F_3\). Consequently no totally complex biquadratic field works, as it has two distinct imaginary quadratic subfields. In particular \(\mathbb Q(\sqrt{-2},i)=\mathbb Q(\zeta_8)\) fails at 3, and \(\mathbb Q(\sqrt{-2},\sqrt{-3})\) fails at 2 since it contains a root of \(X^2+X+1\).

### 3.1. A finite classification in each degree (Theorem 111.3)

**[P] Theorem 111.3.** Call a pair *contracting in mean* if
\[
 |\sigma(m)|<|\sigma(\pi)|^2
\]
for all embeddings. In each degree \(n\) there are only finitely many such pairs up to field isomorphism and \((\pi,m)\mapsto(u\pi,u^2m)\) for units \(u\). The following criterion is exact.

1. List the integer polynomials \(P(X)=4X^n+\cdots\pm3\) with all roots strictly in the open unit disk. Their interior coefficients satisfy \(|[X^j]P|<4\binom nj\).
2. Put \(K=\mathbb Q(\theta)\) for a root and \(I=\{x\in\mathcal O_K:\theta x\in\mathcal O_K\}\). Keep precisely the cases where \(I=\pi^2\mathcal O_K\) for an element of absolute norm two. Take \(m=\theta\pi^2\). Equivalently, some **principal** index-two ideal \(M\) must satisfy \(\theta M^2\subseteq\mathcal O_K\).

**[P] Proof.** \(P=\operatorname{Norm}_{K/\mathbb Q}(\pi^2 X-m)\) is integral with the indicated coefficients and roots. Conversely every polynomial listed is primitive and irreducible. In any factorization into positive-degree integer factors each leading coefficient in absolute value strictly exceeds the absolute constant term by the root condition. The two leading coefficients would both have magnitude two, forcing constant term of magnitude one in each. Thus \(\theta\) generates the field, with absolute norm \(3/4\). When \(M=(\pi)\) passes, \(I\supseteq M^2\) has index dividing four. The covolume identity \([\mathcal O_K:\theta I]=(3/4)[\mathcal O_K:I]\) forces equality \(I=M^2\). The square of a ratio of two such generators is a unit, hence so is the ratio by integrality of it and its inverse. This proves the criterion and finiteness.

**[P] Signature restriction.** No totally real field of degree at least three works. For real roots \(r_i\), the positive integer \(|P(1)P(-1)|\) is at most
\[
16\prod_i(1-r_i^2)\le16\big(1-(3/4)^{2/n}\big)^n<1.
\]
The bound uses arithmetic and geometric means twice. For degree two equality is forced and the roots must be opposite. Contraction in mean also descends under relative norms, so a totally imaginary field with this property has no real quadratic subfield, since the relative norm of \(m\) there is totally positive.

**[P] Exact root test.** For real coefficients, leading \(L\), constant \(c\), degree \(s>0\), first require \(|c|<|L|\), then replace \(P\) by \((LP-cX^sP(1/X))/X\). The strict disk condition is equivalent to success down to a constant. On the unit circle the two polynomials \(P,X^sP(1/X)\) have equal modulus. Boundary roots are therefore preserved, and in their absence varying the second coefficient continuously from zero to \(-c\) keeps the number of interior roots fixed, before removing one zero. Indeed the leading coefficient stays nonzero, and near any parameter value the multiset of roots varies continuously, as is seen by bounding all roots by one plus the largest absolute monic coefficient and taking convergent subsequences in the factorization.

### 3.2. The complete cubic answer (Theorem 111.4)

**[P][C] Theorem 111.4.** Up to changing the sign of \(m\) and the preceding equivalences there are exactly **nine** cubic pairs contracting in mean. Their fields are distinct and all nine rings of integers are PIDs. Write \(P=4X^3+aX^2+bX+3\), \(r=4\theta,\ s=4\theta^2+a\theta\). The displayed triple divided by \(d_0\) is \(\pi\) in the basis \(1,r,s\). For the census choose \(m=-\theta\pi^2\) to have positive norm. The discriminant column is the field discriminant.

| [C] \(a,b\) | discriminant | triple | \(d_0\) | high | pending | distinct cycles | observed periods |
|---|---:|---|---:|---:|---:|---:|---|
| −4,−2 | −300 | 4,−1,0 | 2 | 0 | 10 | 6 | 1,7,11,17,18,104 |
| −1,−1 | −3643 | 704,−197,215 | 1 | 24 | 99 | 2 | 1,8 |
| −1,0 | −3876 | 65,−15,18 | 1 | 3 | 121 | 1 | 1 |
| 0,0 | −972 | 4,1,0 | 2 | 0 | 113 | 4 | 1,2,6 |
| 0,1 | −244 | −8,−1,2 | 4 | 0 | 121 | 2 | 1,21 |
| 1,1 | −411 | 0,−1,−1 | 3 | 0 | 35 | 10 | 1,2,6,17,55,64,69,127 |
| 1,2 | −3592 | 77282,−16446,20583 | 1 | 71 | 53 | 1 | 1 |
| 4,4 | −492 | 4,1,0 | 2 | 0 | 104 | 6 | 1,2,7,8,17 |
| 5,5 | −1363 | 2,1,−1 | 1 | 0 | 123 | 2 | 1,2 |

**[C] Census convention.** For each row, the 125 starts have coefficients in \([-2,2]^3\) in the integral basis printed by `fields.py`, including zero. High means a coefficient reached absolute value \(2^{256}\) or larger by time 256. Pending means neither that event nor a repeat by then. The two offsets \(\pm1\) give identical counts by negation. The code tests divisibility by \(\pi\) using the integral matrix of \(2/\pi\) modulo two, and detects equality of entire triples. Changing \(\pi\) by a unit can alter finite dynamics even when the mean criterion is identical.

**[P][C] Completeness certificate.** The disk test gives 19 choices. The ten rejected \((a,b)\) are
\[
 (-3,-3),(-3,-2),(-3,-1),(-2,-2),(-2,-1),(-2,0),
 (2,2),(2,3),(3,3),(6,6).
\]
The following details justify the finite searches, including negative answers.

* **[P] Maximal order.** The lattice spanned by \(1,r,s\) is an order by \(r^2=4s-ar,\ rs=-br-12,\ s^2=-bs-3r-3a\). Its discriminant \(D\) equals that of \(r\) divided by 16, since \(r^2=4s-ar\). The full ring lies inside the trace dual of this order by integrality of traces, so the index is finite, and its square divides \(D\) by change of basis. If \(h^2\) is the largest square divisor of \(|D|\), test all triples modulo \(h\) divided by \(h\) for integrality by the characteristic polynomial. This recovers every coset. The basis determinant is checked against the coset count.
* **[P] Exhaustion without a regulator estimate.** A norm-one unit with real absolute value or reciprocal \(U>1\) suffices. A putative \(\pi\) of norm two can be multiplied by a unit to place its real value in \([1,U]\), without affecting integrality of \(\theta\pi^2\). On \(4^j\le\pi^+\le4^{j+1}\) the complex absolute value is at most \(\sqrt{2}/2^j\). For any integral basis \(B_i\) and trace-dual \(C_i\), each coordinate therefore satisfies
\[
 |\operatorname{Tr}(\pi C_i)|\le4^{j+1}|C_i^+|+2^{1-j}\sqrt{2|N(C_i)|/|C_i^+|}.
\]
  **[C]** The program finds a unit during enumeration and covers all shells up to its certified bound, ending by \(j=15\) in every case. Basis changes are integer shears and permutations. Their quality is irrelevant because all dual inequalities are recomputed. Bisection encloses the unique real root to width \(2^{-540}\) in \([-1,1]\), using derivative bounds \(4,8+|a|\) for \(r,s\). All square-root bounds use upward integer rounding.
* **[P] PID certificate.** Write \(D_K\) for the field discriminant and \(\pi_{\rm circ}\) for the circle constant. For any nonzero integral ideal \(J\), its embedding lattice has covolume \(2^{-r_2}\sqrt{|D_K|}[\mathcal O_K:J]\), by changing each conjugate pair into real and imaginary coordinates in the embedding determinant. In signature \((1,1)\), the body \(|x|+2|z|\le R\) has volume \(\pi_{\rm circ}R^3/6\) by disk integration. If this exceeds eight covolumes, two points of the half-sized body agree modulo the lattice by integrating its translates over a fundamental cell. Their difference gives \(0\ne y\in J\) with \(|N(y)|\le(R/3)^3\). Taking \(R\) down to threshold gives
\[
 [J:y\mathcal O_K]\le 8\sqrt{|D_K|}/(9\pi_{\rm circ}).
\]
  If every maximal ideal of index up to this bound is principal then \(J\) is principal. Indeed, while the finite quotient \(J/(y)\) is nonzero, a minimal nonzero submodule is simple, hence isomorphic to \(\mathcal O_K/\mathfrak p\) by mapping 1 to a generator. If \(\mathfrak p=(v)\), its preimage in \(J\) lies in \((y/v)\) and equals it by comparing indices. Replace \(y\) by \(y/v\) and repeat.
* **[P][C] Small ideals.** A maximal ideal of index \(p^3\) equals \((p)\). For index \(p^2\), its image modulo \((p)\) is one-dimensional over \(\mathbb F_p\). The annihilator has index \(p\). If generated by \(v\), the original ideal equals \((p/v)\) by inclusion and index. It thus suffices to enumerate ring maps to \(\mathbb F_p\) for \(27p\le8\sqrt{|D_K|}\), using \(\pi_{\rm circ}>3\). The program checks the multiplication table and finds an element of norm \(p\) in every kernel on the nine retained rows, which generates it by index. All required primes are at most 17.

### 3.3. Totally complex quartics (Theorem 111.5)

**[P][C] Exact local classification.** Modulo \(X\mapsto-X\), there are 109 strict disk candidates \(4X^4+aX^3+bX^2+cX+3\). All have positive discriminant and hence no real roots, since four real roots were excluded above and each complex pair changes the sign of the squared Vandermonde. There are also eight with constant \(-3\), necessarily of mixed signature \((2,1)\), since a negative root product forces an odd number of negative real roots. These are resolved in §3.5. Of the 109, **74** admit an index-two ideal \(M\) with \(\theta M^2\subseteq\mathcal O_K\), each unique. The global test below resolves these 74 candidates.

**[P] Local test proof.** Start with the order spanned by \(1,r,s,\theta(s+b)\), where \(r,s\) are as above with the quartic \(a\). Closure under products follows by reducing with \(P(\theta)=0\). Adjoin any integral half-combination of a basis with coefficients zero or one, other than the zero combination, replacing one contributing basis element. Integrality is tested on the characteristic polynomial by power traces, using \(k e_k=\sum_{i=1}^k(-1)^{i-1}e_{k-i}\operatorname{Tr}(x^i)\) from differentiating \(\prod_\sigma(1+T\sigma(x))\). Each enlargement halves the index in the full ring. At termination the lattice has odd index, since an even quotient would have an element of order two by pairing inverses. Thus its basis gives a basis modulo two. Products are identified modulo two by testing whether the difference divided by two is integral. Enumerate the unital maps to \(\mathbb F_2\). For a kernel, the tested generators \(2,B_i-\chi(B_i)\) for basis elements other than 1 span an odd-index sublattice of the full kernel. Testing integrality of \(\theta\) times every pairwise product suffices because \(4\theta\) is integral and multiplication by an odd index clears the remaining lattice discrepancy.

**[P][C] Two explicit PIDs for dynamics.** Use the following power integral bases.
\[
\begin{array}{c|c|r|c}
 f(\pi)=0&m&D_K&\operatorname{Norm}(\pi^2X-m)\\\hline
 \pi^3-5\pi^2+4\pi-2&\pi^2-\pi+1&-244&4X^3+X-3\\
 \pi^4+\pi^3-\pi^2-2\pi+2&\pi^2-1&1384&4X^4-8X^3+9X^2-7X+3
\end{array}
\]
Both pass the strict disk test. The cubic has no rational root. The quartic equals \((X^2+X/2-1)^2+3X^2/4-X+1>0\), and two monic quadratic factors would have positive constants 1 and 2 with linear coefficients of sum 1 and product \(-4\), impossible. The cubic power basis is maximal by the cubic classification and its computed discriminant. The quartic could have index two only, giving discriminant 346, impossible since any integral basis discriminant is zero or one modulo four. Indeed writing the embedding determinant as the difference of its even and odd permutation sums, their sum and product are rational algebraic integers by symmetry under permuting embeddings.

**[P][C]** For the quartic, integrating in two polar coordinates gives volume \(\pi_{\rm circ}^2 R^4/96\) for \(2|z|+2|w|\le R\). The preceding lattice proof with sixteen covolumes and norm bound \((R/4)^4\) gives index at most \(3\sqrt{1384}/(2\pi_{\rm circ}^2)<7\). Modulo 2 the polynomial factors as \(X^2(X^2+X+1)\). The index-two ideal is generated by \(\pi\), the index-four maximal ideal by \(2/\pi^2=1-\pi-\pi^2+2/\pi\), integral since \(2/\pi=-\pi^3-\pi^2+\pi+2\), and zero at the quadratic residue root. Modulo 3 and 5 the only linear roots are respectively \(-1,3\), giving ideals generated by \(m,\pi^3+\pi^2-1\) by direct norm computation. This proves the PID assertion. In both examples \(-1\) is a simple root modulo 3 and \(3\parallel f(-1)\). Thus the chosen ternary prime is unramified and \(\pi\) has order \(2\cdot3^{k-1}\) modulo \(m^k\). Indeed the simple root lifts uniquely modulo successive powers of 3 by changing its next digit, inducing a surjection onto \(\mathbb Z/3^k\) killing \(m^k\), hence an isomorphism by size. Its square differs from 1 by exactly one factor of 3, and cubing adds exactly one such factor by binomial expansion.

### 3.4. Completing the quartic PID filter

[P][C] Here is a global test for every surviving totally complex quartic polynomial. The input order is the four-element basis already given, with discriminant that of \(4\theta\) divided by \(4^6\), since its basis determinant relative to the powers of \(4\theta\) is \(1/64\). For every prime \(p\) whose square divides this discriminant, repeat the preceding saturation with denominator \(p\). Normalize the first nonzero coefficient other than the constant to 1, allowing all residues at later coordinates and at the constant. A pure fraction of 1 cannot be integral. An index divisible by \(p\) would supply such a coset by taking an element of order \(p\) in the finite quotient (or by a singular change of basis modulo \(p\)). Thus one obtains the full ring, with the discriminant divided by \(p^2\) per step. The code checks the final basis determinant and integral multiplication table.

[P] Take \(M=\lfloor\sqrt{|D_K|}/6\rfloor\), sufficient by the quartic lattice argument and \(\pi_{\rm circ}>3\). For each prime \(p\le M\), let \(n_j\) count maximal ideals of index \(p^j\). In the algebra \(O/pO\) compute \(d_k=\dim\ker(F^k-I)\) for Frobenius \(F\) and \(1\le k\le4\). Then
\[
 d_k=\sum_{j=1}^4 n_j\gcd(j,k).
\]
Indeed reduction onto the product of residue fields is surjective by comaximality, and the kernel consists of nilpotents. To see the latter, any nonnilpotent has a nonzero idempotent power by eventual periodicity, and some maximal ideal contains one minus that idempotent, thus misses the original element. A single high Frobenius power kills the finite kernel. Fixed points in the product lift uniquely by applying a large multiple of \(k\) iterates to any lift, since the difference after \(k\) steps lies in that kernel. In a field of size \(p^j\), every element satisfies \(X^{p^j}=X\) by permuting the nonzero elements by multiplication. The simultaneous fixed elements of \(F^j,F^k\) are those fixed by \(F^{\gcd(j,k)}\) by the Euclidean algorithm. The latter polynomial splits with simple roots because it divides \(X^{p^j}-X\). This gives the formula. In particular \(n_4=(d_4-d_2)/2,\ n_3=(d_3-d_1)/2,\ n_2=d_2-d_1-n_4\), with \(n_1\) by subtraction.

[P] For each needed \(p^k\le M,\ k<4\), a generator must have norm \(p^k\). A candidate's multiplication image modulo \(p\) must have codimension \(k\), then its ideal contains \(pO\) by comparing indices. Keep distinct such images in row-reduced form. In increasing degree remove those contained in smaller-degree maximal ideals already found. If the preceding counts are complete, every survivor is maximal since any proper overideal sits in a maximal ideal of smaller index. Index \(p^4\) itself can only give the principal maximal ideal \(pO\). Equality of the required counts proves PID, without any exhaustion assumption. A deficit proves failure only after the following exhaustion.

[P] In the two complex embeddings, any unit with larger modulus \(1<U\le2^l\) lets us multiply a possible generator by its powers to place the first modulus in \([1,2^l]\). In dyadic shell \(2^j\le|z_1|\le2^{j+1}\), \(|z_2|\le\sqrt M\,2^{-j}\). Search in a basis obtained by integer shears and swaps, weighting the second complex coordinate by \(2^{2j}\). The resulting Euclidean radius is at most \(2^j\sqrt{4+M}\). A unit located anywhere in the enumeration suffices, since its modulus bound retrospectively certifies the shells already searched.

[P][C] **Exact enclosures in `quartic.py`.** All approximants use integer pairs with scale \(Q=2^{1800}\). Newton iteration only proposes centers \(z\). Direct substitution certifies \(|z|<2,\ |P(z)|<2^{-1644},\ |P'(z)|>10^{-5}\), with upper-half-plane centers separated from one another and the real axis by at least \(10^{-5}\). Each disk of radius \(2^{-1600}\) contains a root. Indeed \(w\mapsto w-P(w)/P'(z)\) has Lipschitz constant below \(1/2\) there by \(|P''|<1000\) on \(|w|\le3\), and moves the center less than half the radius. Iteration is Cauchy and gives a fixed point. Conjugates complete the four roots. Substitution in the displayed basis, with each Gaussian multiplication rounded by less than \(2/Q\), gives error below \(2^{-1580}\) in each basic embedding entry by the triangle inequality (degrees at most three and coefficients at most 23). For unit tests with numerator coordinates below \(2^{100}\), the added \(2^{330}\) in scaled modulus bounds covers this error and integer square root rounding. The test requiring the smaller approximate squared modulus below \(1/2\) certifies a nontorsion unit.

[P] With common basis denominator \(d\), let \(A\) be the integer embedding matrix of the current basis numerators at scale \(Q\) with the shell weighting. The asserted coefficient bound \(2^{80}\) makes its entrywise error below \(e/2\) for \(e=2^{300+2j}\). If \(h\) is the integer coordinate row sought, then
\[
 \|hA\|_2\le R+4e\|h\|_\infty,\qquad R=dQ2^j(\lfloor\sqrt{4+M}\rfloor+1).
\]
For inverse column lengths \(c_i\) computed by cofactors let \(L_i=1+\lfloor c_iR\rfloor,\ L=\max L_i\). The check \(8e L\max c_i<1\) first implies \(\|h\|_\infty<2L\), then \(|h_i|<c_iR+1\), so the enumerated boxes suffice. Sign reversal leaves the ideal unchanged. In the output, a negative verdict requires \(j+1\ge l\), and the tuple records the first deficient prime, degree, needed count and found count. The sentinel 99999 on positive rows means that unit closure was unnecessary.

[P][C] **Result.** Of 74 local candidates, exactly **49** are PIDs. For all 25 others the first deficit is at index two. For each element \(x/d\) of norm 2 examined, the script also directly tests integrality of \(\theta(x/d)^2\) by the characteristic polynomial. This succeeds in all 49 positive cases and never on the exhaustively rejected rows, including the two cases with a different principal norm-two ideal. Thus these are **all** totally complex quartic fields with both norms and negative linear mean at every place, even without a PID hypothesis. The list gives \(b,c\) for each \(a\) in \(4X^4+aX^3+bX^2+cX+3\) up to the sign convention above.

| [C] \(a\) | allowed \((b,c)\) |
|---:|---|
|0| \((-5,1),(-4,0),(-4,1),(-3,1),(-1,1),(0,1),(1,1),(2,1),(4,0)\) |
|1| \((-4,0),(-4,1),(-3,0),(-3,1),(-3,2),(-2,1),(-1,0),(-1,1),(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(6,1)\) |
|3| \((-1,2),(0,2),(1,2),(1,3),(2,3),(3,2),(4,2),(4,3),(5,2),(5,3)\) |
|4| \((2,3),(4,3),(4,4),(5,3),(5,4),(6,3)\) |
|5| \((3,4),(4,4),(4,5),(6,5)\) |
|7| \((7,6),(8,6),(9,6)\) |
|8| \((9,7),(10,7)\) |

[P][C] The only repeated field discriminant is 3072, at \((0,\pm4,0)\). These fields too are distinct. In a common field the squares of the two generators \(\theta\) would be \((1\pm\sqrt{-2})/2\) and \((-1\pm\sqrt{-2})/2\). Either their ratio is \(-1\) or their product is \(-3/4\). This would introduce \(i\) or \(\sqrt{-3}\), both excluded above. Thus the number of fields equals the number of rows counted with their individual pairs.

[C] (Stage 2) Among the 25 rejected local rows, exactly two have **some** principal prime of norm two other than \(M\), namely \((a,b,c)=(1,-2,2),(4,3,4)\). This was checked independently with PARI/GP `bnfisprincipal` on every norm-two prime, and agrees with the statement above.

[C] `quartic.txt` gives the generator numerator and denominator in the original order basis, and `qcount.txt` gives per-field dynamics with \(m=\theta\pi^2\), \(d=1\) (the offset, distinct from the basis denominator). From \([-1,1]^4\) in each computed integral basis, 1,332 of 3,969 starts reached coefficient magnitude \(2^{256}\), 2,302 remained undecided at step 256 and 335 repeated, representing 70 cycles including the 49 zeros. Multiplication by \(2/\pi\) uses the adjugate of multiplication by \(\pi\), checked against twice the identity. The odd branch adds the image of 1 before halving. The two signs again correspond by negation. A different unit choice below illustrates the dependence on the actual generators.

### 3.5. Mixed-signature quartics (Stage 2, erratum E1)

**[P][C] Theorem 111.5′.** Modulo \(X\mapsto-X\), exactly four quartic polynomials \(4X^4+aX^3+bX^2+cX-3\) satisfy the criterion of Theorem 111.3. Their fields have signature \((2,1)\), class number one, and pairwise distinct discriminants.

| [C] \((a,b,c)\) | polynomial | \(D_K\) | \(h\) |
|---|---|---:|---:|
| \((0,0,0)\) | \(4X^4-3\) | \(-1728\) | 1 |
| \((1,0,-1)\) | \(4X^4+X^3-X-3\) | \(-415319\) | 1 |
| \((3,1,-2)\) | \(4X^4+3X^3+X^2-2X-3\) | \(-303727\) | 1 |
| \((4,0,-4)\) | \(4X^4+4X^3-4X-3\) | \(-8624\) | 1 |

[C] The eight constant-\(-3\) strict disk candidates were enumerated with the interior bound of Theorem 111.3. Strictness of the disk condition was tested by numerical roots plus an exact gcd with the reciprocal polynomial. Each field was computed in PARI/GP from the monic model \(4^3P(Y/4)\) of \(4\theta\). The class groups are unconditional, since `bnfcertify` returns 1. The other four candidates fail:
- \((1,1,0)\) and \((3,0,-3)\) admit the index-two ideal \(M\) but have \(h=2\) with \(M\) non-principal;
- \((2,0,-2)\) and \((2,1,-1)\) admit no index-two \(M\) with \(\theta M^2\subseteq\mathcal O_K\).

[P] Distinct discriminants give distinct fields, and the signature separates them from the totally complex list. Hence **the complete quartic answer is \(49+4=53\) fields**. Here "contracting in mean at every place" includes the two real places, where \(|\theta|<1\) is the strict disk condition at a real root. No dynamics census is claimed for these four fields.

## 4. The pure cubic and a separation criterion for actual escape (Theorems 111.6–111.8)

**[P] Theorem 111.6 (pure cubic).** Let \(a^3=2,\ a>0,\ \omega^2+\omega+1=0,\ \omega\ne1\). The field has one real place \(+\) and one complex pair represented by \(c:a\mapsto a\omega\). The power discriminant is \(-108\). Possible index primes are 2 and 3 by the change of basis determinant. At 2 the generator \(a\) has Eisenstein polynomial, and at 3 so does \(1+a\) with polynomial \(X^3-3X^2+3X-3\). Indeed for a monic Eisenstein generator \(b\) of degree \(r\) assign \(\sum c_i b^i\) weight \(\min_i(r v_p(c_i)+i)\) in degrees \(<r\). The minimum is unique, and in reducing \(b^r\) only the constant term preserves weight. This proves multiplicativity and the ultrametric sum inequality, so no element of negative weight is integral by its monic equation. An integral combination divided by \(p\) with some numerator coefficient prime to \(p\) would have negative weight. Thus \(O=\mathbb Z[a]\). The cubic lattice bound above gives quotient index below 3, and the only index-two ideal is \((a)\). Thus \(O\) is a PID.

[P] Here \(\epsilon=a-1\) has inverse \(1+a+a^2\). For a positive real unit \(1<u<1+a+a^2<4\), the complex modulus is \(u^{-1/2}\). Fourier inversion on the three conjugates bounds each power coefficient times \(a^i\) in modulus by \((u+2/\sqrt u)/3<5/3\), so all coefficients belong to \(\{-1,0,1\}\). The norm
\[
 N(A+Ba+Ca^2)=A^3+2B^3+4C^3-6ABC
\]
gives only \(1,a-1,1+a+a^2\) of norm \(+1\) there [C]. Thus there is no intermediate unit. Scaling any positive unit into the half-open interval by a power proves fundamentality. Both 2 and 3 have only one residue root, with total ramification by the displayed Eisenstein relations. Thus with \(\pi=a\) and positive norm the choices are \(m_k=(1+a)\epsilon^k\). Simultaneous unit rescaling preserves drift, though it need not conjugate maps.

[P] Put \(M=m_k^+,\ B=|m_k^c|^2=3/M\). The real and complex signs are those of \(M/a^2-1\) and \(B/a^4-1\). These ratios are strictly monotone in opposite directions. Thus **no integer twist** gives two negative signs. At \(k=0\) both complex branches contract since \(B=1-a+a^2<a^2\). For \(d=\pm1\) put \(R=1/(a-\sqrt B)\). The positive part of the excess over \(R\) decreases at least geometrically with factor \(\max(1,\sqrt B)/a\). The disk is invariant and every orbit eventually enters any larger disk.

[C] Entries are floors in millionths, from \(12599210498948<10^{13}a<12599210498949\), verified by cubing.

| \(k\) | \(M\) | \(B\) | \(M/a^2\) | \(B/a^4\) | real, complex signs |
|---:|---:|---:|---:|---:|:---|
|−2|33451096|89683|21072870|35590|+,−|
|−1|8694644|345039|5477282|136929|+,−|
|0|2259921|1327480|1423661|526810|+,−|
|1|587401|5107243|370039|2026810|−,+|
|2|152677|19649209|96181|7797793|−,+|

[P] Here \(e=3\), \(v_m(a^2-1)=1,\ a^6-1=3\). Thus the orders modulo \(m^j\) are 2 for \(j=1\) and \(6\cdot3^{\lceil j/3\rceil-1}\) thereafter by the cube rule. [C] Direct division through 12 gives \(2,6,6,18,18,18,54,54,54,162,162,162\). [H] Unrestricted equality with the unramified spectrum does not follow from (1).

### 4.1. Theorem S (Theorem 111.7). A contracting embedding that remembers the last gap

[P] Work in any degree, \(d=1\), and choose an embedding with \(P=|\pi|>1\). Suppose the closed disk of radius \(D\ge1\) is invariant, \(M=|m|\) at that embedding, and the disks
\[
 D_g=\pi^{-g}\{1+w:|w|\le MD\},\qquad g=1,2,\ldots
\]
are pairwise disjoint and omit 1. Then **the orbit from 1 leaves every finite set**. Indeed zero cannot first occur since \(m\) cannot divide 1, and repeated division of a nonzero integer eventually stops. Between odd states the map is \(z\mapsto\pi^{-g}(1+mz)\). The last gap and then the previous odd state are unique in the disk. A repeat therefore cancels backwards to equality of the initial state 1 with a later one, impossible. Any orbit repeat would give an odd repeat. Finiteness of lattice points in a bounded Minkowski box proves escape in height.

[P] A sufficient condition with \(D=1\) is \(M<(P-1)/(P+1)\), by radial separation. For the pure cubic \(k\le-2\) use the complex place and \(D=21/20\). We have \(M<3/10,\ P>1259/1000,\ 1+MD<PD\). The centers have three directions spaced by \(120^\circ\). Different directions are disjoint because the half-angle subtended is \(\arcsin(MD)<30^\circ\). In one direction successive center moduli have ratio \(1/2\), and \(MD<1/3\) gives disjointness. On the positive real direction the largest disk ends at \((1+MD)/2<1\). This proves escape from 1 for all those twists, with \(|z_t^+|\to\infty\) since the complex component is bounded. Negation handles \(d=-1\) from \(-1\). No positive rate was used.

[P] **Every degree \(n\ge3\) also admits an escaping example with the full unramified local package.** In degree 3 use the PID of discriminant \(-244\) above. Its real generator lies in \((4,5)\) by substitution. The element \(1-2\pi+2\pi^2\) has absolute norm 1 by reduction and real value above 1. Multiply \(m\) by a sufficiently high inverse even power of this unit. All local conditions on \((m)\) and \(\pi\) persist and radial separation holds.

[P] For \(n\ge4\) use
\[
 f(X)=\begin{cases}
 X^n-2& n\text{ odd},\ 3\nmid n,\\
 X^n-2+2X^2-2X^4& n\text{ odd},\ 3\mid n,\\
 X^n+2-2X-2X^j& n\text{ even},\quad j=2\text{ unless }n\equiv2\bmod3,\text{ then }j=4 .
 \end{cases}
\]
They are irreducible by reduction modulo 2 (a proper monic factorization forces 4 to divide the constant), with \(f(1)=-1,\ f(2)>0\). Let \(\pi\) be a real root in \((1,2)\). Then \(\pi-1\) is a unit and \(f(-1)=\pm3,\ 3\nmid f'(-1)\) by substitution. Thus \(\pi,1+\pi\) have norms 2 and 3. In the whole ring of integers \(v_{1+\pi}(3)=1\), since \(f(\pi)-f(-1)\) divided by \(1+\pi\) reduces to \(f'(-1)\). Also \(v_{1+\pi}(\pi^2-1)=1\). Take \(m=(1+\pi)(\pi-1)^{2h}\) with \(h\) large. This proves the assertion by radial separation, with no class number assumption for \(n\ge4\). In particular F11-NF, extended here from the quadratic orders of Dossier #19 §11 to all degrees \(n\ge3\), has escape witnesses in every higher degree, with a PID witness already in degree three.

### 4.2. Theorem D (Theorem 111.8). Actual norm growth on a controlled horizon at \(k=0\)

[P] Bounded complex modulus gives only an **upper** comparison with real size. For instance \(\epsilon^{-j}\) has norm 1 and unbounded real size. If complex coordinates converged to \(-1\) for \(d=1\), the even branch could occur only finitely often by continuity, since it moves \(-1\). An all-odd tail is exactly the fixed point by parity coding. Even long initial drops are possible, as on \(a^j\). These checks rule out inferring a uniform exponential norm law from the disk.

[P] Fix \(d=1\), \(m=1+a\), and choose uniformly among integers of this field with
\[
 X\le z^+\le 2X,\qquad |z^c|\le1.
\]
For fixed \(0<\delta<1\), put \(n=\lfloor(1-\delta)\log_2 X\rfloor\). In probability,
\[
 \frac1n\log\frac{(T^nz)^+}{z^+},\quad
 \frac1n\log\frac{|N(T^nz)|}{|N(z)|}
 \ \longrightarrow\ \tfrac12\log(1+a)-\log a>0 .
\]
In contrast the linear norm rate tends to \(\frac12\log(3/4)\).

[P] To count each residue modulo \(a^n\), divide the region by \(a^n\), then multiply by \(\epsilon^j\) for an integer \(j\) balancing its length and radius within a fixed factor. This works because their ratio changes by \(\epsilon^{3/2}\) at each increment. Both dimensions are now comparable to \((X/2^n)^{1/3}\). Each translate of the fixed lattice therefore counts volume divided by covolume with relative error \(O((2^n/X)^{1/3})\) uniformly, by tiling with bounded fundamental cells and bounding the boundary layer by the difference of cylinders expanded and contracted by their diameter. Hence the first \(n\) bits have total variation \(o(1)\) from independent fair bits. The same count at \(n=0\) with any fixed smaller positive radius shows that \(\log|z^c|/n\to0\) in probability by first choosing the radius small. On the real side \(z_j^+\ge X/a^n\) through step \(n\), so the accumulated additive log correction is \(O(na^n/X)=o(1)\). The odd fraction tends to \(1/2\) by the binomial variance.

[P] To treat the final complex value, replace the initial complex input by 0 at error at most \(\rho^n\), \(\rho=\max(1,\sqrt B)/a<1\). Under the fair word law reverse the order of the letters, leaving their joint law unchanged. Evaluating the resulting nested affine maps with the first letter outermost converges uniformly as the length grows, by the invariant disk and geometric contraction. Its limit distribution has no atoms. Otherwise the finite set of atoms of maximum mass would be permuted by each branch, since both inverse images of each maximum must be maxima in the mixture. A strict contraction can permute only a singleton, whereas the fixed points are \(0,-1\). Consequently the probability of exponentially small final modulus tends to zero by first testing a fixed small disk and shrinking it. This gives the second assertion by \(N(z)=z^+|z^c|^2\).

[P] There is a separate pointwise fact. For every nonrepeating orbit at \(k=0\) the real absolute value goes to infinity, by the disk and lattice discreteness. For each fixed \(B_0\ge1\), visits to \(|N(z)|\le B_0\) have density zero. On such visits the complex component tends to zero. If some bounded gap recurs infinitely, take a fixed intervening word on a subsequence. An all-even gap is possible, so one must distinguish **runs** of small norm. For each fixed lag \(l\), two sufficiently late small-norm visits at that lag must have only zeros in between, since a word containing an odd digit has nonzero translation by the unique lowest power of \(\pi\). An all-even stretch divides the integer norm by 2 per step and has length at most \(\lfloor\log_2 B_0\rfloor\) starting at such a visit. Thus the visits form bounded clusters with gaps tending to infinity **between clusters**, and norm tends to infinity in natural density.

[P] For comparison, in every all-place contracting-in-mean example, in increasing coefficient cubes a density-one set eventually reduces the maximum conjugate modulus by any prescribed fixed factor \(\eta\in(0,1)\). Fix a large block length first. All words near frequency \(1/2\) contract at all places by at least a factor \(\eta/2\) in the sense of an upper multiplier bound. Offsets for this finite list are bounded. Residue classes have equal asymptotic densities by tiling. The exceptional binomial tail tends to zero as the fixed block length grows, after taking the lower density. [H] Neither this nor Theorem D justifies iterating a fresh random-word assumption on a specified orbit.

### 4.3. Exact field census

[C] `nfscan.c` uses power coefficients in \([-12,12]^3\) (15,625 starts) or \([-5,5]^4\) (14,641). The two last rows use the displayed monogenic examples. Both signs \(d=\pm1\) were run and agree by negation. Stop at first repeated vector, a coefficient of absolute value at least \(2^{51}\), or time 4096. The time-only column is zero throughout. Entries in the last column give period followed by count of starts, including zero. Distinct counts include zero.

| multiplier or discriminant | height cutoff | last cutoff time | distinct cycles | period and starts |
|---|---:|---:|---:|---|
| \(k=-2\) | 15624 |55|1|1 × 1|
| \(k=-1\) | 15624 |79|1|1 × 1|
| \(k=0\) | 14224 |312|7|1 × 276, 3 × 392, 4 × 224, 7 × 509|
| \(k=1\) | 15268 |335|3|1 × 1, 2 × 100, 18 × 256|
| \(k=2\) | 15575 |125|2|1 × 1, 6 × 49|
| \(-244\) | 251 |778|6|1 × 1, 13 × 8861, 25 × 2218, 220 × 263, 396 × 4031|
| \(1384\) | 0 |0|8|1 × 1, 2 × 447, 7 × 10547, 11 × 2973, 12 × 344, 17 × 329|

[C] Multiplication reduces by the defining polynomial \(f\). For numerator coefficients \(b_i\) division by \(\pi\) gives top coefficient \(h=-b_0/f_0\) and lower coefficients \(b_i+h f_i,\ i=1,\ldots,n-1\). Signed overflow traps are enabled, hashes use unsigned wraparound with full vector comparison. `nfscan.txt` records a representative per cycle. For instance at \(k=0,d=1\) the period-four start is \(1+a+a^2\). A separate arbitrary-precision 10,000-step run from 1 gives the following counts.

| [C] \(k\) | odd steps | bit length of max coefficient | bit length of absolute norm |
|---:|---:|---:|---:|
|−2|5012|22046|22047|
|−1|4984|12217|12216|
|0|5063|2622|2622|
|1|5000|1|1|
|2|5026|7463|14928|

[H] In particular escape of 1 at \(k=0\) and global eventual periodicity in either all-place mean-contracting monogenic example remain undecided here. [P] Both examples already disprove uniqueness of the nonzero cycle under the all-place condition by finite witnesses [C].

## 5. Polynomial dynamics and a sharp width transition (Theorem 111.9)

**[R] Prior benchmark (Ni).** Daniel Nichols, [*Analogues of the \(3x+1\) Problem in Polynomial Rings of Characteristic 2*](https://arxiv.org/abs/1610.02545), Theorem 2.2, covers density-one first descent for odd binary multipliers of degree at most two, with divisor \(t\) and offset \(+1\). For \(m=t^2+t+1\) his §2.2.2 reports, as an empirical observation on the trajectories with period not a power of two, “all observed lambdas were multiples of 4.” The arguments below are independent. In particular we distinguish a first descent, a return to a small set, and a genuine infinite escape.

**[P] Coding convention.** Let \(\pi\) be irreducible over \(\mathbb F_p\), coprime to \(md\), with \(m\) nonconstant. Write \(c=[mf/d]_\pi\), represented in degrees below \(a=\deg\pi\). Use \(T(f)=f/\pi\) when \(c=0\), otherwise \(T(f)=(mf-cd)/\pi\). This specifies the correction where the binary constant rule alone is ambiguous. The first \(L\) digits \(c\) correspond bijectively to residues modulo \(\pi^L\). Indeed the first digit determines the residue and on a shared digit the difference is multiplied by a unit divided by \(\pi\). Induction gives equality of common prefix length and \(\pi\)-valuation of the difference. Thus the completed map has the full one-sided shift coding, with independent uniform digits for uniform compatible residues. For binary \(\pi=t\), \(m(0)=d(0)=1\), this is exactly parity isometry.

**[P]** For a word of length \(S\), with \(K\) nonzeros at zero-based times \(A_j\) in increasing order, set
\[
 C=\sum_{j=0}^{K-1} c_{A_j}m^{K-1-j}\pi^{A_j}.
\]
Multiplication of the step equations gives \(\pi^S T^S f=m^K f-d C\). Thus the unique periodic point in the completion with this repeated word is
\[
 f=d C/(m^K-\pi^S).
\]
Indeed the denominator is a unit locally, and the point exists by the compatible residues above. This gives the binary plus-sign formula and the **if and only if** polynomial divisibility test. Symbolic and state primitive periods coincide. Furthermore any orbit on polynomials either repeats or its degree tends to infinity, because every bounded-degree set is finite.

### 5.1. The critical binary map

**[P]** In this subsection \(m=t^2+t+1,\ \pi=t,\ u=1+t\). For \(d=1\), every nonzero polynomial remains nonzero and degree changes by exactly \(+1\) on ones and \(-1\) on zeros. For any binary \(d(0)=1\), multiplication by \(d\) embeds the \(d=1\) system into the \(d\) system by direct substitution. In fact for \(d=m\) every orbit enters that copy, since a nonzero start reaches an odd state by stripping powers of \(t\), and its next state is a multiple of \(m\).

**[P] First descent at a moving threshold.** For uniform polynomials of degree exactly \(D\), the first \(D\) digits are independent fair bits. Hence for \(1\le b\le D\) the chance of avoiding degree \(D-b\) through time \(D\) is exactly
\[
 2^{-D}\sum_{-b<j\le b}\binom{D}{(D+j)/2},
\]
taking nonintegral indices as zero. Indeed paths to \(j>-b\) that touch \(-b\) correspond by reflection after first touch to paths ending below \(-b\). Subtract, then use symmetry. For \(b=o(\sqrt D)\) this tends to zero since the central mass is \(O(D^{-1/2})\). For even \(D=2h\) that mass is \(\prod_{j=1}^h(1-1/(2j))\le(h+1)^{-1/2}\) by taking logs, and a further step cannot increase the maximum. For \(b/\sqrt D\to\infty\) the hitting probability tends to zero by the same reflection and the second moment \(D\). The fair walk on **infinite digit streams** therefore hits every fixed negative level almost surely and returns to zero infinitely often by symmetry and restarting after each finite return. Its mean first return is infinite since its probability of no return in \(2h\) steps is the central mass (condition on step one and apply the formula with \(b=1\)). This mass is at least \(1/(2h+1)\). Polynomials form a countable Haar-null subset. [H] Neither density-one return to constants nor the existence of a polynomial escaping for this \(m,d=1\) follows here.

**[P] Period rigidity.** Each nonzero cycle at \(d=1\) has length \(2K\) with exactly \(K\) ones. Write \(H=2^{v_2(K)}\). Then
\[
 \min_{\rm cycle}\deg f\le H-2.
\]
Rotate to the minimum. Then \(A_j\le 2j\) since partial height changes are nonnegative, so \(\deg C\le2K-2\). The denominator \(m^K+t^{2K}\) has degree \(2K-H\) by first expanding at the odd exponent \(K/H\) and then taking the \(H\)-th power. This proves the bound, in particular \(4\mid 2K\), and forces \(v_2(K)\to\infty\) along distinct cycles, since bounded minima allow only finitely many cycles.

**[P]** A single cyclic one-run occurs precisely for \(K=2^k,\ k\ge1\), with start \(u^{K-2}\) and word \(1^K0^K\), attaining equality. Indeed \(C=(m^K+t^K)/(m+t)\), \(m+t=u^2\), and \(m+t^2=u\). For \(K/H=L>1\), integrality would require \(m^L+t^{2L}\mid m^L+t^L\), by taking out the common Frobenius power. The divisor is prime to \(t\), so would divide \(t^L+1\), impossible by degree \(2L-1>L\). More generally \(E(f)=u^2 f^2\) satisfies \(T^2 E=E T\) at \(d=1\), doubling each digit. This follows by substituting \(00\) or \(11\), with correction for \(11\) equal to \(m+t=u^2\). Mixed primitive periods double because cyclic runs all double and a period must preserve their boundaries. These families embed for every \(d(0)=1\).

## 6. Theorem P (Theorem 111.10) — constant degree width and exponential multiplicity

**[P]** Define width as maximum minus minimum degree over a nonzero cycle at \(d=1\). The unique cycle of width at most two has period four. Already at width **three**, for every \(K=2^k,\ k\ge3\), the number of distinct primitive cycles of length \(2K\) is at least
\[
 \frac{2^{M_k}-1}{2K},\qquad
 M_k=\begin{cases}\lceil K/12\rceil& k\text{ odd},\\
                   \lceil K/48\rceil& k\text{ even}.
       \end{cases}
\]
The lower bounds at width three persist for every offset above, by embedding.

**[P] Proof, narrow side.** Rotate a cycle of width at most two so that every consecutive pair is \(10\) or \(01\) (start at the middle height, or either height for width one). Let \(q=t^2/m\) and \(E(q)=\sum e_jq^j\) where \(e_j=1\) for \(01\) and zero otherwise. The cycle formula gives
\[
 f=1/u+R(q),\qquad R(q)=(1+q)E(q)/(1+q^K).
\]
Indeed \(C/m^{K-1}=\sum q^j+u E(q)\) and \(1+q=u/m\). Over the algebraic closure every finite value \(q\ne1\) has a finite preimage, by solving \(t^2=q m(t)\). Thus \(R\) cannot have a pole there. At \(q=1\) its pole is at most simple since \(t=1\) is a simple preimage. As \(R\) is bounded at infinity, it is \(a+b/(1+q)\) over \(\mathbb F_2\). Cancellation at \(t=1\) requires \(b=1\), giving \(f=t+a\). Both options lie on \(1\to 1+t\to t^2\to t\to1\).

**[P] Proof, construction.** Index \(K\) pairs cyclically from zero. Allow markers \(1100\) at designated even pair indices \(j\in J\), consuming pairs \(j,j+1\). Fill remaining pairs by \(10\) or \(01\). These words have relative heights in \([-1,2]\). Relative to two default \(10\) pairs, replacing them by \(1100\) changes \(C/m^{K-1}\) by
\[
 q^j(t+t^2)/m=u q^{j+1} B,\qquad B=1/t .
\]
Hence \(C/m^{K-1}=(1+q)^{K-1}+u(E+\sum_{j\in J}q^{j+1}B)\), taking \(e_j=0\) on consumed pairs. As the cycle denominator is \(u^K\), it suffices to arrange
\[
 E+\sum_{j\in J}q^{j+1}B\equiv (1+q)^{K-2}\pmod{u^K}.
\]
Indeed \(u=m(1+q)\) and \(1+m\) is divisible by \(u\). Now \(B^2+B=1+q^{-1}\), so successive squaring and telescoping give
\[
 B\equiv1+\sum_{a=0}^{k-1}(1+q^{-2^a})\pmod{u^K}
\]
since \(B^K\equiv1\). Work with these Laurent polynomials modulo \(q^K+1\), which vanishes modulo \(u^K\). The target \((1+q)^{K-2}\) has ones just at the even indices. A marker contributes a one at its own even position, contributes \(1+k\bmod 2\) at the next position, and toggles the odd positions \(j+1-2^a\) for \(1\le a<k\). Therefore the consumed positions agree with the target exactly when for each \(j\in J\)
\[
 \#\{a:1\le a<k,\ j+2^a\bmod K\in J\}\equiv1+k\pmod2.
\]
Set the other \(e_i\) to cancel any remaining discrepancy.

**[P]** For odd \(k\), choose any nonempty subset of the multiples of six in \([0,K/2)\). Forward differences within this interval are divisible by three and wrapped differences exceed \(K/2\). For even \(k\), take any nonempty union of the triples
\[
 \{x-2,x,x+K/2\},\qquad x=2+12s,\quad s\ge0,\quad x<K/4.
\]
Within each half the only forward powers of two are the steps \(x-2\to x\). Indeed larger differences divisible by 12 or congruent to \(2\bmod4\) cannot be powers of two. Between halves a forward difference lies strictly between \(K/4\) and \(3K/4\), so the only possible power is the antipodal \(K/2\). Each triple thus gives exactly one allowed outgoing step per member. The numbers of independent choices are \(M_k\) in the respective cases, since for even \(k\), \(K/4\equiv4\bmod12\).

**[P]** The marker set is recovered at the aligned \(11\) pairs and is never invariant by the shift \(K/2\) (in the even case use the unpaired \(x-2\)). A proper period would divide \(2K\) at the primitive level and hence force invariance under shift \(K\) in letters. All constructed words are therefore primitive and distinct. Divide by at most \(2K\) rotations. Width must be three by the narrow side. \(\square\)

## 7. Two expanding systems (Theorem 111.11)

**[P] Ternary quadratic.** Take \(\pi=t,\ m=1+t^2,\ d=1\) in \(\mathbb F_3[t]\). Here \(c=f(0)\). Each nonzero state changes degree by \(+1\) or \(-1\), giving mean \(1/3\) for uniform digits. As before every nonzero cycle has \(S=2K\) and minimum at most \(2\cdot3^{v_3(K)}-2\), since the denominator has degree \(2K-2\cdot3^{v_3(K)}\). For \(K=3^k\) this denominator is **one**, so every balanced word, including every independent choice of signs, is realized by a polynomial. Such periodic polynomials are dense in the \(t\)-adic completion, since any finite digit prefix can be completed to a balanced word for large \(K\). With \(F(K)=\binom{2K}K 2^K\), the number of primitive cycles at length \(2K\) is
\[
 \frac{F(K)-\mathbf1_{k>0}F(K/3)}{2K}
\]
where the subtracted term is omitted for \(k=0\). Indeed a repeated word must be repeated a number of times dividing \(K\), hence is a triple repeat if imprimitive.

**[P]** Even the narrowest possible width, one, has exponential multiplicity. Rotate to a minimum, so the digits alternate nonzero, zero. Write \(f=a(X)+t b(X)\), \(X=t^2\). After each such pair \(b\) is multiplied by \((1+X)/X\), forcing \(b=0\) by repeated polynomiality. Meanwhile \(a\) evolves by \(I+S_0\), where \(S_0(a)=(a-a(0))/X\). On bounded degrees a sufficiently large power \(3^j\) gives \(I+S_0^{3^j}=I\). Thus the only possible width-one primitive periods are \(2\cdot3^k\), and all occur. For \(K=3^k\) there are exactly \((2^K-\mathbf1_{k>0}2^{K/3})/K\) such cycles, by the same triple-repeat test on the signs and dividing by \(K\) minimum rotations. This gives coexistence of positive digit drift with arbitrarily long cycles of minimal width.

**[P] Binary quadratic divisor and cubic multiplier.** Use \(d=1,\ \pi=t^2+t+1\). The irreducible cubics are \(m=t^3+t+1\) and \(m'=t^3+t^2+1\), by the no-root test. They are conjugate by \(t\mapsto t+1\), preserving the divisor and the degree-below-two representative space. The nonzero states have degree increments \(-2\) on zero digits and \(+1\) otherwise, hence mean \(1/4\). A nonzero cycle must have \(S=3r,\ K=2r\). Rotate to a degree minimum. Now \(3j-2A_j\ge0\), so \(\deg C\le6r-2\). The denominator has degree \(6r-2^{v_2(r)}\) because \(m^2+\pi^3\) has degree five, and at odd powers the remaining factor in the difference of powers has nonzero top term. Hence the minimum degree is at most \(2^{v_2(r)}-2\).

**[P]** For \(m\) this bound is attained for **every** \(r=2^k,\ k\ge1\) by \(f=(1+t)^{r-2}\). Encode a polynomial by its binary mask (bit \(i\) gives the coefficient of \(t^i\)). The base cycle \(1,3,4,15,21,7\) has correction word \(211200\), by division. Under \(E(f)=(1+t)^2f^2\) digits undergo the substitution
\[
 0\mapsto00,\qquad1\mapsto12,\qquad2\mapsto33,\qquad3\mapsto21 .
\]
For a nonzero digit \(c\mapsto ab\) one checks \(ma+\pi b=(1+t)^2c^2\) in polynomial arithmetic. Reducing \(m^2 E(f)-ma-\pi b=\pi^2 E(Tf)\) modulo \(\pi\) forces the first correction \(a\), and division by \(\pi\) forces the second \(b\). The zero case follows by squaring a multiple of \(\pi\). Thus \(T^2E=ET\). The single cyclic nonzero run of length \(2r\) followed by \(r\) zeros proves primitivity and the indicated minimum. Conjugating gives the starts \(t^{r-2}\) for \(m'\).

**[H]** Positive digit drift alone supplies no escaping polynomial for these two expanding examples. Whether an orbit escapes in each specified system is unresolved by these arguments.

**[C]** The companion script \(\mathtt{polyproof.py}\) checks the marker construction by exact division, parity and first return, verifies both cubic families through period \(768\), and evaluates the ternary total-count formula. The larger marker rows use selected subsets as indicated in the script.

| [C] Binary \(k\) | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| independent choices | 1 | 1 | 3 | 2 | 11 | 6 | 43 | 22 | 171 |
| distinct starts checked | 1 | 1 | 7 | 3 | 2047 | 63 | 4 | 3 | 4 |

| [C] Ternary period | 2 | 6 | 18 | 54 |
|---|---:|---:|---:|---:|
| primitive cycles | 2 | 26 | 1,382,960 | 4,839,144,190,076,194,356,224 |

## 8. A degree gap for ternary cycles and finite polynomial censuses (Theorem 111.12)

**[P] Ternary period theorem.** For \(\pi=t,m=t+1,d=1\) in \(\mathbb F_3[t]\), every orbit is eventually periodic. Zero and the two nonzero constants are fixed. Every other periodic state has primitive period \(3B\) for some \(B=3^k,\ k\ge0\). For each such period the degrees that occur are **exactly**
\[
2B,2B+1,\ldots,3B-1.
\]
For \(s=3^j\le B\), the number of nonzero periodic **states** of degree \(<2B+s\), including smaller periods, is
\[
\big(2^{B/s}+2\cdot 3^{B/s}\big)^s.
\]

**[P] Proof.** Write \(S f=(f-f(0))/t\). A zero constant term forces \(S\) and strictly lowers nonzero degree. Otherwise the step is \(L=I+S\) and preserves degree. Thus orbits stay in a finite set and nonzero cycles use only \(L\). Since \(L^{3^r}=I+S^{3^r}\), the linear period in degree \(D\) is the least power of three greater than \(D\). The nonzero periodic states of degree \(<3B\) correspond to length-\(3B\) streams
\(a_i=(L^if)(0)\) with all entries \(\pm1\), indexed cyclically. Indeed, with \(E\) the forward shift and \(\Delta=E-I\), one has
\((\Delta^j a)_i=(L^i S^j f)(0)\). Evaluating at zero index recovers the coefficient of \(t^j\), so the linear map on all streams is bijective by equal dimension. The least \(j\) with \(\Delta^j a=0\) is \(D+1\).

**[P]** Set \(b=\Delta^{2B}a=(I+E^B+E^{2B})a\), a stream of length \(B\) extended periodically. Each triple sums to zero precisely when all three signs agree. Thus \(b=0\) is equivalent to period dividing \(B\). Otherwise the degree is at least \(2B\). Each nonzero \(b\) of difference order \(r\) lifts to such an \(a\) of difference order \(2B+r\), because each triple sum can take any value independently. All \(1\le r\le B\) occur by taking the stream from \(t^{r-1}\) under the same linear correspondence at length \(B\), with zeros allowed in \(b\). For the count, \(\Delta^s b=0\) says precisely that \(b\) repeats after \(s\) positions. Each prescribed triple sum admits two sign triples if zero and three otherwise. Summation over the \(s\) independent entries gives the displayed count. In particular at \(B=9,s=3\) it gives \(238328\). Subtracting the numbers of shorter-period streams gives \(2,6,504,237816\) nonzero states of exact periods \(1,3,9,27\), respectively, in the degree-20 box.

**[C] Binary census.** Codes are integers with bit \(i\) denoting the coefficient of \(t^i\). Each row partitions all \(2^{21}\) starts of degree at most 20, including zero, into hitting zero, reaching a nonzero cycle, or reaching degree 125 first. The last three columns count distinct nonzero cycles reached before this cutoff, how many of these meet the starting box, and their maximum primitive period. Cycles not meeting the starting box are included in the maximum.

| [C] \(\pi,m,d\) | Zero | Nonzero cycle | Degree 125 | Cycles | Meet box | Max period |
|---|---:|---:|---:|---:|---:|---:|
| 2,7,1 | 1 | 1,998,653 | 98,498 | 52,999 | 9,770 | 1,664 |
| 2,7,3 | 1 | 1,926,822 | 170,329 | 52,810 | 9,854 | 1,792 |
| 2,7,5 | 1 | 1,842,005 | 255,146 | 49,796 | 10,883 | 1,792 |
| 2,7,7 | 22 | 1,986,593 | 110,537 | 26,623 | 2,728 | 1,664 |
| 7,11,1 | 1 | 145,739 | 1,951,412 | 5,775 | 716 | 384 |
| 7,13,1 | 1 | 145,739 | 1,951,412 | 5,775 | 716 | 384 |

**[P]** The last two rows agree by \(t\mapsto t+1\), which fixes \(\pi\), permutes the cubic multipliers, and commutes with taking the reduced representative under that substitution. For \(d=m=7\), the first nonzero branch maps into \(m\mathbb F_2[t]\) and the dynamics there is multiplication by \(m\) of the \(d=1\) dynamics on the quotient variable. The only nonzero starts eventually hitting zero are \(t^j\), yielding 21 additional hits. Indeed only \(1\) can map to zero on the odd branch, and the \(d=1\) quotient dynamics cannot reach zero from nonzero states.

**[C]** The C loop in `polycount.c` stores coefficients in unsigned 128-bit words. Before a step the degree is at most 124, so the product has degree at most 127. Division by code 7 uses the quotient obtained by multiplying the reversed high coefficients by \((1+x)/(1+x^3)\), via successive XOR shifts. The code checks the step by polynomial identities on the entire starting box. It memoizes outcomes in that box and compares full words on hash collisions along paths. The path-length guard aborts on overflow and never fired. The verifier `polycount_check.py` merges cycles by their least code and replays each until first return, including a separate long division for code 7. The degree-125 column is censored. It makes no assertion of divergence.

**[C] Ternary quadratic census.** For \(m=1+t^2,\pi=t,d=1\) all \(3^{21}-1=10{,}460{,}353{,}202\) nonzero starting polynomials of degree at most 20 were tested through step 54. Counts below are of starting states, since an entire cycle need not lie in the box.

| [C] \(n\) | \(T^n f=f\) | Primitive period \(n\) |
|---:|---:|---:|
| 2 | 4 | 4 |
| 6 | 160 | 156 |
| 18 | 23,458,592 | 23,458,432 |
| 54 | 32,167,296 | 8,708,704 |

**[C]** At step 54 the degree fell for 106,655,390 starts, stayed equal for 85,120,912 and rose for 10,268,576,900. The count of nonzero-constant steps ranged from 17 to 52, totaling 375,965,234,436. This measures a finite horizon only.

**[P] Verification principle.** The update is \(Sf\) or \(Sf+tf\). Independent changes of sign on the even and odd exponent classes commute through a step with their roles swapped. Thus the branch counts and even-time return flags are constant on the classes obtained by normalizing the first nonzero coefficient of each parity to 1. The two masks for coefficients \(+1,-1\) use 64 positions. No lost bit can affect a branch decision in time, since reaching index 64 from index at most 20 takes at least 44 steps and returning to zero takes another 64. If there are \(K\) nonzero-constant steps in \(n\) steps, the degree changes by \(2K-n\). Only \(2K=n\) can give a return, and then the entire path is within degree \(20+27\), so equality is tested exactly. Periods must be even, hence the divisors of 54 to consider form the displayed chain.

**[C]** The 36 sequential shards of `polycount3.c` weight each normalized parity by 1 for the zero vector and 2 otherwise. The verifier checks the masses of all shards and compares the row with zero even support against direct coefficient iteration on all \(3^{10}\) odd supports. `sh polycount.sh` rebuilds the tables, and `sh polycount.sh check` checks the saved records.

### 8.1. Sharp runs from half-line adjacency (Theorem 111.13)

**[P]** For the same ternary quadratic map and every \(n=3^k\ge9\), the maximum number of consecutive initial steps with nonzero constant term among all starts of degree \(\le n-3\) is exactly \(n\). In particular no polynomial can have an eventually uninterrupted run of expanding steps.

**[P] Proof.** Write \(e_j=t^j\). The nonzero branch is the half-line adjacency \(A=S+t\), where \(t\) means multiplication. The injection \(e_j\mapsto z^{j+1}-z^{-j-1}\) intertwines \(A\) with multiplication by \(z+z^{-1}\). Frobenius gives \(A^ne_0=e_n-e_{n-2}\). Thus by symmetry the constant term of \(A^nf\) is zero in the stated degree range.

**[P]** Conversely, on polynomials of degree \(<n\) prescribe \(y_i=(A^if)(0)\) for \(0\le i<n\). This map is triangular with diagonal 1. Its inverse is
\[
f_j=\sum_{h=0}^{\lfloor j/2\rfloor}(-1)^h\binom{j-h}{h} y_{j-2h},
\]
since \(e_{j+1}=Ae_j-e_{j-1}\) for \(j\ge1\) with \(e_1=Ae_0\), and Pascal's identity gives the stated coefficients by induction. Choose all \(y_i=\pm1\), imposing only \(f_{n-2}=f_{n-1}=0\). These constraints involve disjoint parities. Each has at least two nonzero coefficients, using \(h=0,2\) for \(j=n-2\) and \(h=0,1\) for \(j=n-1\). Their signed contributions can therefore be paired with opposite signs, using one triple of equal signs for an odd number of terms. The resulting start realizes the bound. More precisely if the support sizes are \(a,b\), the number attaining the bound is \(2^{n-a-b}Z_a Z_b\), where \(Z_r=(2^r+2(-1)^r)/3\). Indeed each nonzero coefficient just permutes signs and the zero-sum count satisfies \(Z_0=1, Z_{r+1}=2^r-Z_r\), by appending the unique compensating sign to each nonzero sum.

**[C]** The script `polycount_run.py` constructs and iterates witnesses for \(n=9,27,81,243\), and directly exhausts all \(3^7\) starts at \(n=9\), finding 48 maximizers.

# Part II · Spectra and transport (Theorems 112.1–112.11)

## 9. Geometry, essential spectrum and radius (Theorem 112.1)

[P] Use the shortcut \(T(x)=x/2\) for even \(x\), \((qx+d)/2\) otherwise. Count one undirected edge per arrow in the **full** graph, so adjacency is \(A=B+B^*\), \(Be_x=e_{T(x)}\). In the rooted basin cut only the arrow out of the named cycle vertex. The plus cycle consists of two arrows, leaving a single edge after cutting. In particular the plus root has degree **one**. Maximum degree counting multiplicity is three, so the adjacency on \(\ell^2\) is bounded self-adjoint by the row and column sum bound. We use the basic spectral theorem in the form that a bounded self-adjoint operator has real spectral resolution. [R] See (Nam): Phan Thành Nam, [*Functional Analysis II*, §2.2](https://www.math.lmu.de/~nam/LectureNotesFA2021.pdf#page=13), “unitarily equivalent to a multiplication operator.” The notes work on separable Hilbert spaces, as is every \(\ell^2\) of a countable vertex set here. Below, the distance from a real \(s\) to the spectrum is the infimum of \(\|(A-s)f\|\) over unit vectors, by integrating the squared multiplier and testing spectral intervals. Essential spectrum means that every open neighborhood has infinite-dimensional spectral projection. Equivalently there are weakly null unit vectors with residual tending to zero, by projecting away from any interval with finite-dimensional projection in one direction and choosing successive orthogonal vectors in shrinking intervals in the other.

[P] **Theorem T (Theorem 112.1).** The following gives the exact spectrum of every full component for \(q=3,d=\pm1\), and separately \(q=5,d=1\), by converging finite algebraic sets with explicit uniform error. It is also the essential spectrum of each of their cut cycle trees. The \(3x+5\) basin rooted at 5 is exactly the scaled plus tree. Write \(S_q\) for the common set at fixed multiplier. Then
\[
 [-2,2]\subset S_q=-S_q,\qquad
 \|A_{\rm cut}\|=\|A_{\rm full}\|=\rho_q=\max S_q,
 \qquad 2.53<\rho_3\le2.54,\quad 2.50<\rho_5\le2.51. \tag{2}
\]
The rational brackets use [C] below. An exact real-number prescription with error tending to zero follows. It does not assume \(S_q\) is an interval.

[P] Form a **formal cone** to depth \(R+1\) from each residue \(x\bmod q^{R+1}\). Attach \(2x\) always and \((2x-1)/q\) when integral, losing one digit of precision per step. Keep words separate even at repeated labels. Let \(C\) be its adjacency. Define the real function
\[
 b_R(s)=\min_{\rm cones}\ \min_{\|f\|=1,\ \operatorname{supp} f\subset\{\text{levels }1,\ldots,R\}}\|(C-s)f\|.
\]
These squared minima are least eigenvalues of explicit Gram matrices of rectangular restrictions. Then
\[
 \operatorname{dist}(s,S_q)\le b_R(s)\le
 \operatorname{dist}(s,S_q)+6\sin\frac{\pi}{2(R+1)}.                 \tag{3}
\]
Thus \(S_q=\bigcap_{R\ge1}\{s:b_R(s)\le6\sin(\pi/(2(R+1)))\}\), each set lying in that same error neighborhood of \(S_q\). For the radius alone, let \(c_R\) be the maximum ordinary norm of cones of depth \(R-1\) including their roots. An independent faster exact formula is
\[
 c_R\le\rho_q\le c_R/\cos(\pi/(R+1)),\qquad R\ge2 .                 \tag{4}
\]

[P] **Proof.** Normalize labels by \(d^{-1}\) modulo powers of \(q\). Every component contains a unit, since stripping powers of two leads to an odd vertex whose image is a unit. Far down a doubling ray of units one is off any cycle. Every unit residue occurs infinitely often on the ray, since 2 has orders \(2,4\) modulo 3,5 and \(2^{q-1}-1\) is divisible by \(q\) exactly once. Binomial expansion lifts the orders by factors \(q\). Thus every unit cone occurs arbitrarily far away. A nonunit cone is a path obtainable on a bare ray, since a unit with \(2x\equiv1\bmod q^2\) has a nonunit odd child. These arguments apply beyond the cut as well. Transfer of vectors on levels 1 through \(R\) preserves the full residual, including leakage at both ends. Copies can be placed outside any given finite set. Bare rays also give \([-2,2]\) by taking longer and longer normalized segments of \(e^{ik\theta}\) at \(2\cos\theta\), with only boundedly many boundary errors before normalization.

[P] For the converse, lift the full graph to vertices \((x,j)\), \(j\in\mathbb Z\), with parent \((T(x),j-1)\). A finite unit test vector can be repeated on a long interval of heights with normalization by the square root of its length, changing its residual norm by \(o(1)\) by the two boundary layers. The lift is a forest, since in an undirected cycle a highest vertex would have two parents. Multiply a lifted test vector \(f\) by all translates of the sequence \(w_i=\sqrt{2/(R+1)}\sin(i\pi/(R+1))\) for \(1\le i\le R\), zero elsewhere. Squared norms sum to 1. The sum of squares of successive weight differences is \(4\sin^2(\pi/(2(R+1)))\) by the sine recurrence. Thus the square-sum norm of the commutators applied to \(f\) is at most three times its square root, by Cauchy–Schwarz at each vertex and degree at most three. The triangle inequality in the direct sum selects a window with residual ratio at most the original plus that error. Splitting its support by ancestor one level above the window separates even the leaking residuals. Some piece attains this ratio. This proves (3), first for the full spectrum, then essential equality by escaping copies. The same argument with quadratic forms gives (4), since the sum of localized Rayleigh numerators is precisely \(\cos(\pi/(R+1))\langle f,Af\rangle\) by the adjacent product sum. The lower bound follows by copying whole cones. Symmetry follows in (3) by alternating signs.

[P] Cutting one arrow changes adjacency by finite rank, which vanishes in norm on weakly null sequences, and cannot increase the norm by entrywise domination and taking absolute values. This proves the asserted identities, also for the disjoint union of all full components. For the simple full plus graph identifying the two parallel edges, essential spectrum and norm persist by the same reasoning. No cut root has an edge eigenvalue at \(\pm\rho_q\) in its tree. Indeed the absolute value of an extremizer is also an extremizer and is strictly positive by connectedness and the equation at zeros. Restoring the deleted arrow strictly increases its Rayleigh quotient, a contradiction.

[P][C] **Short numerical certificate for (2).** Work modulo \(q^5\). For a target \(\lambda\) assign each residue \(x\) a weight \(h_x>0\) satisfying
\[
 1/h_x+h_{2x}+
 {\bf1}_{q\mid2x-1}\max_{qy\equiv2x-1\bmod q^5}h_y\le\lambda .
\]
This bounds any cone form by applying \(2|uv|\le h_y|u|^2+|v|^2/h_y\) on each parent-child edge with child type \(y\). Iterate the reciprocal of \(\lambda\) minus the two child terms from zero, rounding **up** to multiples of \(10^{-12}\). The fixed vectors satisfy the inequalities. For the reverse test use the formal fixed label \(-1/(q-2)\) of the odd inverse. Each vertex of its arbitrarily long spine carries a side cone rooted at twice the label. On that cone to depth 23 compute the root resolvent at \(\lambda_0\) by \(h=1/(\lambda_0-\sum h_{\rm child})\) with absent terms zero and rounding **down**. If a true subtree has norm at least \(\lambda_0\), extending a finite connected nonnegative tree strictly increases the norm (extend its positive top vector with a small positive leaf value). Otherwise the Schur complement recurrence is valid by positive definiteness and the rounded value is a lower bound. Eliminating the side cones leaves diagonal \(\lambda_0-h\) on the spine in \(\lambda_0 I-A\), and the constant spine vector has negative form for a sufficiently long spine if \(h>\lambda_0-2\).

| [C] \(q\) | upper \(\lambda\) | iterations | lower \(\lambda_0\) | \(10^{12}h\) rounded recursively |
|---:|---:|---:|---:|---:|
|3|2.54|151|2.53|537681167503|
|5|2.51|132|2.50|502984251398|

[C] (Stage 2 remark) Both certificates were re-verified independently.
- *Upper side.* The weight inequalities were checked in exact rational arithmetic at \(\lambda=2.54,2.51\). Iterating at \(\lambda-10^{-7}\) and verifying exactly at \(\lambda\) succeeds even at depth \(R=4\).
- *Lower side.* An independent spine-plus-side-cone witness was used, with exact downward-rounded \(LDL^t\).
- *Sharper enclosures.* The same two tests give
  \[
   2.53<\rho_3\le2.5351,\qquad 2.5005<\rho_5\le2.5023 .
  \]
  The upper ends come from bisection on the exact upper certificate at \(R=5\). The lower end for \(q=5\) uses a spine of length 120 with side cones of depth 26; the resulting matrix is exactly not positive definite at \(2.5005\).

The bracket (2) stands as stated.

[P] Finally there is an exact, potentially noneffective point-spectrum test on the cut or full graph. Let \(m_j(v)\) count closed walks of length \(j\) at \(v\). For \(|s|\le3\) form
\[
 a_v(s)=\lim_{l\to\infty}\sum_{j=0}^{2l}m_j(v)[X^j]\,(1-(X-s)^2/36)^l.
\]
This decreasing sequence of real numbers lies in \([0,1]\) and tends to the spectral mass at \(s\) by bounded convergence. The point set is exactly the union over vertices of \(\{s:a_v(s)>0\}\) since the projection is detected by some coordinate. This formula alone does not decide which points occur. We next exhibit a nontrivial atom and exclude two open intervals.

## 10. Embedded states and a forbidden interval for eigenvalues (Theorem 112.2)

[P] On the \(3x+1\) tree cut at the root's outgoing arrow, **zero is an embedded eigenvalue of infinite multiplicity**. There are no finitely supported eigenvectors. An open neighborhood of each of \(1,-1\) has **no** point spectrum. The conclusions extend to the full plus graph and to the specified \(3x-1\) trees and \(3x+5\) tree at \(5\).

[P] **Geometry.** Work first on a clean descendant cone, separated from any cycle or cut edge. For offset \(d=\pm1\), write each vertex in normalized residues \(x/d\bmod 9\). Divide the \(5\)-rooted \(3x+5\) tree by 5 outright. Nonunits have only the doubling child. A unit of residue \(1\bmod 3\) has just the doubling child and will be called a pass vertex. At the remaining units there are two children. Classify these branch vertices by residues
\[
 A=2,\qquad B=8,\qquad C=5\pmod9.
\]
Two doublings go through a pass vertex to the next branch type in the cyclic order \(A,B,C\). The odd child of \(A\) is a pass vertex, that of \(B\) a branch vertex, that of \(C\) the start of a bare ray. For \(\lambda\in[-2,2]\) every square-summable eigenfunction vanishes on every bare ray and its attachment \(C\). Indeed the free recurrence has two distinct unimodular roots, or a double root at the endpoints. No nonzero solution is square summable, by averaging its squared modulus in the first case and by the affine formula in the second. The equation at the first ray vertex kills the attachment.

[P] **Zero.** Set branch and bare-ray values zero. At an \(A\) with incoming value zero give its two pass children \(+1,-1\). Continue downwards, negating the incoming value at each branch and dividing the result equally among its pass children. All equations hold, including those at pass vertices. On each arm the next split is at most three pass vertices away. Generation \(j\ge1\) after the initial split therefore costs at most \(3\cdot 2^j(2^{1-j})^2\) in squared norm. There are infinitely many disjoint cones of this kind, for instance by taking odd side cones at successive \(A\)'s of a single doubling ray and going down to the next \(A\) inside each. Finite support is impossible for any eigenvalue on a rooted leafless tree, since the equation at a child of a deepest nonzero vertex would fail. For the full plus graph take the maximal label \(x\) in a finite support. At \(2x\), the other possible neighbors are \(4x\) and \((4x-1)/3>x\) for \(x>1\), leaving a nonzero term from \(x\) alone. For \(x=1\) the cycle identification still gives a nonzero coefficient.

[P] In the plus tree the missing odd child of \(2\) permits the starting values
\[
 f(1)=1,\quad f(4)=-1,\quad f(16)=1,\quad f(64)=-1 .
\]
The first split is at \(128\). Continue by the same rule, setting other unconstrained side cones to zero. Now \(\|f\|^2\le4+3\sum_{j\ge1}2^{-j}=7\). Thus the atom at zero in the root spectral measure has mass at least \(1/7\), by orthogonal projection. The Cesàro mean of the return probability is at least \(1/49\). Indeed, integrating the exponential of the difference of two independent spectral variables and using bounded convergence gives exactly the sum of squared atomic masses.

[P] **Exclusion near \(1\).** Treat real and imaginary parts separately. Group each \(A\) with its next \(B\) and \(C\) by doubling, and each unpaired \(B\) with its next \(C\). Skip any remaining \(C\). At an initial \(A\) or unpaired \(B\) of a group, let \(p\) be the incoming parent's value and \(s\) the vertex value. Give it the positive quadratic weight
\[
 L_A(p,s)=p^2+\tfrac65 ps+s^2,\qquad L_B(p,s)=\tfrac45 p^2+2s^2 .
\]
The weight sum is finite because degrees are bounded. We show the sum at specified successor groups exceeds the initial weight unless all group variables vanish. No successor is counted twice.

[P] Put \(x=\lambda^2\), with \(\lambda\ne0\). At a pass vertex the value is the sum of its two neighbors divided by \(\lambda\). In an \(A\)-group let \(e\) be the value at its \(B\), \(u\) the value at the branch reached through the odd pass child of \(A\), and \(j\) that at the odd child of \(B\). Substitution gives
\[
 u=(x-2)s-e-\lambda p,\qquad j=((x-2)e-s)/\lambda .
\]
The zero at \(C\) and its bare child force the next \(A\) to have data \((-e/\lambda,-e)\). The other two possible successors have data \(((s+u)/\lambda,u)\) and \((e,j)\). Their types, in that order, are \((A,C),(C,A),(B,B)\) according as the normalized \(A\)-label \(2+9n\) has \(n=0,1,2\bmod3\), by reducing \(2(2(2+9n)-1)/3\) and \((8(2+9n)-1)/3\) modulo 9. Drop any \(C\) successor, whose value vanishes.

[P] At \(\lambda=1\) the differences of successor weight sum and initial weight are as follows. In the first row \(j=0\), hence \(e=-s\). In the second \(u=0\), hence \(s=-p-e\). In the third eliminate \(p=-s-e-u\).
\[
\begin{array}{c|c}
(A,C)&(16s^2-22sp+11p^2)/5\\
(C,A)&(16e^2+2ep+p^2)/5\\
(B,B)&(10s^2+25e^2+9u^2+16se+4su-10eu)/5
\end{array}
\]
All forms are positive definite. The third numerator has leading principal minors \(10,186,1164\). For an unpaired \(B\) of value \(s\), the next \(A\) has data \((-s/\lambda,-s)\), and the odd child has data \((s,(x-1)s/\lambda-p)\). At \(\lambda=1\) the corresponding differences for odd-child types \(A,B,C\) are respectively
\[
 (p^2-6ps+11s^2)/5,\qquad
 (6p^2+10s^2)/5,\qquad 6s^2/5\quad(p=0).
\]
Each remains positive definite for all \(\lambda\) sufficiently near 1. Indeed use \(j=0\) to eliminate \(e=s/(x-2)\) in the first row, \(u=0\) to eliminate \(s=(e+\lambda p)/(x-2)\) in the second, and the formula for \(u\) to eliminate \(p\) in the third. For a \(C\) child of an unpaired \(B\) eliminate \(p=(x-1)s/\lambda\). All coefficients are continuous there, with finitely many tests.

[P] Summation over the groups in a clean cone forces every weight to be zero. Each retained successor is reached along its unique parent chain, so the sum of successor weights is at most the total weight. The skipped side cones at \(C\)'s do not affect the inequality. Branch values therefore vanish, as do intervening pass values. A cone starting at an unpaired \(C\), a pass vertex or a bare ray has the same conclusion by the equations above. Changing signs on alternate levels treats a neighborhood of \(-1\). In a rooted tree all descendants beyond any exceptional cut are clean and the equations propagate zero back to the root. On a full component without a cycle all descendant cones are clean. On a cyclic component all cycle labels are units modulo 3, since the cycle includes an odd step whose image is a unit and both branches preserve units. Every cycle vertex with an outside child is forced to vanish. Cycle vertices without outside children have only a doubling child on the cycle. Two such vertices cannot be consecutive, since doubling interchanges unit classes modulo 3. Each single remaining vertex between zeros therefore vanishes for \(\lambda\ne0\), also for a two-cycle counted with either one or two edges.

[H] This leaves open the rest of the point spectrum, in particular possible bound states in \(2<|\lambda|<\|A\|\). A finite truncation's eigenvectors do not decide this question.

[P] The multiplier-five control also has infinitely many square-summable zero modes. The branches on a unit doubling ray are \(y\equiv3\bmod5\), four edges apart. Every fifth such branch is \(3\bmod25\) since 2 has order 20 there. At such a site the extra child is \(1\bmod5\), hence another branch is reached along this arm after four edges in total. Use these sites to split. Put zero at all branches. Along each selected length-four path from branch to branch put values \(u,0,-u\) in the interior. Choose outgoing values to cancel the incoming amplitude, dividing equally at a split, and leave all unused descendant cones zero. Begin at a split with opposite amplitudes. At most five length-four paths run between successive splits, so each arm costs at most ten times its initial squared amplitude. The same geometric sum and disjoint-cone construction apply. This gives a localization feature shared even across the strict edge separation (2).

## 11. Transport on bare rays

### 11.1. An exact ballistic law on each bare ray (Theorem 112.3)

[P] Use \(A\) again for adjacency. On any connected graph of maximum degree \(\Delta<\infty\) with an attached bare ray, fix a starting vertex \(o\) off the ray. Write \(v\) for the attachment vertex, \(n=1,2,\dots\) for the successive ray sites, \(\psi(t)=e^{-itA}e_o\), and
\[
 F(z)=\langle e_v,(z-A)^{-1}e_o\rangle .
\]
With \(F_+\) denoting the weak local \(L^2\) limit from the upper half-plane in \((-2,2)\), the exact speed law on this ray is
\[
 \lim_{t\to\infty}\sum_{n\ge1}|\psi_n(t)|^2\,h(n/t)
 =\frac{2}{\pi}\int_0^\pi
 h(2\sin k)\sin^2 k\,|F_+(2\cos k)|^2\,dk                    \tag{Q}
\]
for continuous \(h\) supported on a compact subset of \((0,\infty)\), and also for \(h(s)=s\). The latter limit is **strictly positive**. In particular replacing \(n\) in the first moment by \(\operatorname{dist}(o,n)=n+\operatorname{dist}(o,v)\) does not change the limit. For the whole graph,
\[
 0<\liminf_{|t|\to\infty}\frac{d_Q(t)}{|t|}
 \le\limsup_{|t|\to\infty}\frac{d_Q(t)}{|t|}\le\Delta .
\]
This coexists with positive mean return on the plus tree.

[P] **Resolvent on the ray.** Write \(G_{ab}(z)\) for matrix entries of \((z-A)^{-1}\). For \(z=E+i\eta,\eta>0\), the square-summable recurrence gives
\(G_{no}=r(z)^n F(z)\), where \(r+r^{-1}=z,\ |r|<1\). For \(E=2\cos k,\ 0<k<\pi\), the upper boundary value is \(e^{-ik}\). The identity
\[
 \frac{\eta|r|^2}{1-|r|^2}|F|^2
 \le \eta\sum_a|G_{ao}|^2=-\Im G_{oo}
\]
follows from the spectral theorem. The prefactor is \(-\Im r\), by the quadratic equation, and \(\int_{\mathbb R}-\Im G_{oo}(E+i\eta)\,dE=\pi\) by integrating the Poisson kernel against the probability measure at \(o\). Thus \(F\) is uniformly bounded in \(L^2\) on each compact interior interval as \(\eta\downarrow0\).

[P] The weak limit there is unique. Indeed \(F(z)=\int (z-y)^{-1}d\mu(y)\) for the finite real signed spectral measure between \(v,o\). Against a smooth compactly supported real test \(\phi\), its imaginary part tends to \(-\pi\int\phi\,d\mu\) by substitution \(E=y+\eta u\) and dominated convergence. For the real part subtract \(\phi(y)\) on \(|E-y|\le1\) inside the integral, contributing zero by oddness and leaving a uniformly bounded integrand on that interval. Dominated convergence again applies, giving the distributional limit. Density of smooth tests and the uniform \(L^2\) bound give weak convergence. In particular \(\int_0^\pi 2\sin^2 k\,|F_+(2\cos k)|^2\,dk\le\pi\) by weak lower semicontinuity and exhaustion. Also \(F_+\) cannot vanish almost everywhere on any open interval of the band. Otherwise \(\mu\) vanishes there by the imaginary-part test, so \(F\) extends analytically through the interval and vanishes there. Analytic continuation and expansion near infinity would give \(\langle e_v,A^j e_o\rangle=0\) even at \(j=\operatorname{dist}(v,o)\), contradicting the shortest path count.

[P] **Propagation.** Take a real smooth cutoff \(\chi\) compactly supported in the band interior. The same imaginary-part test on \(G_{no}\), using the uniform convergence of \(r^n\) on this support for each fixed \(n\), gives the mixed spectral measure there with density \(-\Im(e^{-ink}F_+(E))/\pi\). Hence the ray amplitudes for \(\chi(A)\psi(t)\) are the sum of two Fourier integrals
\[
 \int_0^\pi e^{-2it\cos k}
 \left[a(k)e^{-ink}+\overline{a(k)}e^{ink}\right]dk,
 \qquad
 a(k)=\frac{i}{\pi}\chi(2\cos k)\sin k\, F_+(2\cos k).
\]
The second integral tends to zero in squared sum over \(n\ge1\). For smooth interior amplitudes integrate by parts twice using \(2t\sin k+n\gg t+n\) on the support, and then approximate in \(L^2\) using Parseval.

[P] For the first integral write \(b_n(t)\) for its values on all integers \(n\), extending \(a\) by zero to the circle. Parseval gives
\[
 \sum_{n\in\mathbb Z}|b_n(t)|^2 e^{i\xi n/t}
 =2\pi\int_{-\pi}^{\pi}\overline{a(k)}a(k+\xi/t)
 e^{2it(\cos k-\cos(k+\xi/t))}\,dk
 \longrightarrow 2\pi\int_{-\pi}^{\pi}|a(k)|^2e^{2i\xi\sin k}\,dk
\]
by continuity of translations in \(L^2\) and uniform Taylor expansion. Fourier inversion for smooth compactly supported \(h\), followed by uniform approximation, gives (Q) with the cutoff factor \(\chi^2\) on the right, since the extension of \(h\) by zero ignores \(n\le0\).

[P] **Removing the cutoff.** The contribution of any fixed spectral region \(|E|\ge2+\epsilon\) decays geometrically in \(n\), uniformly in \(t\). In fact the same imaginary-part test yields \(d\mu_{no}=r(E)^n d\mu\) there, since \(r(E)\) is real analytic with \(|r(E)|<1\). On compact subsets the error from replacing \(r(E+i\eta)^n\) by \(r(E)^n\) for each fixed \(n\) is \(O_n(\eta)\) times an integral of \(|F|\) bounded by \(O(\log(2/\eta))\) from its Cauchy representation. Any spectral atom at \(\pm2\) vanishes on the ray by the free recurrence. The remaining edge strips \(0<||E|-2|<\epsilon\) have root spectral mass tending to zero, so the norm of their wave contribution tends to zero uniformly in time. Taking \(0\le\chi\le1\) equal to 1 on \([-2+\epsilon,2-\epsilon]\), and using Cauchy–Schwarz on the left and dominated convergence on the right, proves (Q).

[P] For \(D_M=\min(\operatorname{dist}(o,\cdot),M)\) the commutator \([A,D_M]\) has norm at most \(\Delta\) by its absolute row and column sums. Integrating the derivative of \(e^{itA}D_Me^{-itA}e_o\) and letting \(M\to\infty\) gives \(\|\operatorname{dist}(o,\cdot)\psi(t)\|_2\le\Delta|t|\). Thus speeds above \(L\) cost at most \(\Delta^2/L\) in the rescaled first moment, and speeds below \(\epsilon\) at most \(\epsilon\). Approximation proves (Q) for \(h(s)=s\). The nonvanishing just proved makes its limit positive. Complex conjugation treats negative time.

[P] The plus tree has such a ray at \(32\) with child \(21\). In the controls, on a doubling ray of units, \(2\) generates the units modulo \(9\) and modulo \(25\) (orders \(6,20\) by direct powering). One can arrange \(2y\equiv d\bmod q^2\) for \(q=3,5\) far from the cut, producing the bare child \((2y-d)/q\).

[H] Formula (Q) treats each fixed ray. Exchanging a limit with the infinite sum over all rays or discarding transport on the remaining branching part would require additional control. Existence and value of a single limiting velocity for the whole graph, and the full pointwise long-time return law, remain open here.

### 11.2. Pure absolute continuity near the two excluded energies (Theorem 112.4)

[P] The strict inequalities yield **purely absolutely continuous spectrum on intervals about \(1,-1\)** on the cut \(3x+1\) tree and its stated multiplier-three control trees. Remove every bare ray, retaining its attachment. Let \(D\) be adjacency on the remaining core, and \(P\) the coordinate projection onto the set of attachments. At \(\lambda=1\) we claim
\[
 \|f\|^2\le K\big(\|(D-\lambda)f\|^2+\|Pf\|^2\big).             \tag{F}
\]

[P] For a group above, take a real vector \(z\) of values on the finite paths from the incoming parent through the group to its specified successors, including skipped \(C\) endpoints. Let \(Rz\) list the residuals of the core equations at the group branch vertices and intervening pass vertices, and the values at all \(C\)'s in the group and its endpoints. On the linear space \(Rz=0\), the successor weight difference \(Q(z)\) is positive definite. Indeed all other coordinates are determined by the free variables in each row, since pass values are the sums of neighbors at \(\lambda=1\). Thus \(Q(z)+K_1\|Rz\|^2\ge c\|z\|^2\) for some \(K_1,c>0\), by compactness of the unit sphere (otherwise take \(K_1\to\infty\) along a violating sequence). Only finitely many group shapes occur. Each core vertex belongs to boundedly many groups since their diameters are bounded. They cover the clean core apart from possibly initial vertices. A skipped \(C\) endpoint has only a pass child with next vertex \(A\), so that pass child occurs as an incoming parent in the next group.

[P] Summing, the \(Q\)-terms have nonpositive total. This proves (F) with an additional term \(K\|\mathbf1_S f\|^2\) on the right for a finite initial set \(S\) accounting for the root and cut. The estimate holds for complex values by separate summation. If (F) failed without that term, unit vectors with residuals and \(Pf\) tending to zero would have a subsequence converging on \(S\), hence Cauchy in norm by the estimate on differences. Their norm-one limit would extend by zero on the rays to an eigenfunction, already excluded. Alternating signs give the other energy.

[P] With \(r(z)\) as in (Q), elimination of the rays gives the core compression of \((z-A)^{-1}\) as
\[
 (z-D-r(z)P)^{-1}.
\]
Indeed each first ray value is \(r(z)\) times its attachment value for a source on the core. At \(\lambda=\pm1\) the upper branch has \(\Im r(\lambda)<0\). The operator \(\lambda-D-r(\lambda)P\) is bounded below, since for a sequence of unit approximate null vectors the imaginary part of its quadratic form would force \(\|Pf\|\to0\), contradicting (F). The same holds for its adjoint. The range is closed and dense, so the operator is invertible. The upper quadratic root extends analytically through either energy, and the inverse does too by geometric expansion.

[P] Thus on a common open neighborhood of each energy every diagonal entry of the upper resolvent extends analytically from above. For a ray site \(n\) its entry is the free Dirichlet entry plus \(r(z)^{2n}\) times its attachment's core resolvent entry, by solving once with the free ray source and once with the induced core source. The free entry equals \(r(z)(1-r(z)^{2n})/(1-r(z)^2)\) by the second-order recurrence. The imaginary-part test used for (Q) gives absolutely continuous diagonal spectral measures there. A spectral projection on a Lebesgue-null subset therefore kills every coordinate vector and is zero.

## 12. Finite spectra and certified quantum dynamics on the rooted trees (Theorem 112.5)

[P] In this section \(P,M_1,M_5,M_{17},B,F\) mean respectively \((q,d,r)=(3,1,1),(3,-1,1),(3,-1,5),(3,-1,17),(3,5,5),(5,1,1)\). Cut the single directed arrow **out of** \(r\), keeping the other arrows in the cycle. From \(y\) add \(2y\) and, when positive and integral, \((2y-d)/q\), omitting \(r\). Each nonroot has a unique parent by parity. Since the root cycle has been cut there is no repetition. In \(B\), multiples of 5 give only multiples of 5 as children. Dividing by 5 identifies the entire rooted tree with \(P\).

[P] Write \(A_k\) for the adjacency through depth \(k\). The following recursion specifies its **whole algebraic spectrum**, including multiplicities. For a descendant subtree at \(v\) let \(p_v=\det(XI-A_v)\) and \(q_v=\prod_{w}p_w\) over children. Then
\[
 p_v=Xq_v-\sum_{w}q_w\prod_{u\ne w}p_u .
\]
Indeed a nonidentity move of \(v\) in a nonzero determinant term must be a transposition with a child, since longer cycles are absent. At a leaf \(p_v=X,q_v=1\). To isolate the largest root it suffices to test \(xI-A_k>0\). Leaf elimination gives pivots \(a_v=x-\sum_w1/a_w\). A nonpositive pivot after positive eliminations rules out positive definiteness, and all positive pivots suffice by completing squares. Bipartiteness pairs eigenvalues by sign, so this tests the norm.

[P] A separate lower bound \(L_k\) uses root Lanczos on the \(k+1\) vectors \(u_j=A^j e_r\), \(0\le j\le k\). They are independent by their outermost layers. The tridiagonal compression has diagonal zero by parity and squared off-diagonals \(\beta_j=h_j/h_{j-1}\), where
\[
 P_0=1,\quad P_1=X,\quad P_{j+1}=XP_j-\beta_jP_{j-1},\qquad
 h_j=\|P_j(A)e_r\|^2=\langle u_j,P_j(A)e_r\rangle .
\]
Indeed moving \(A\) to the other factor kills pairings with indices below \(j-1\) by induction, and the pairing at \(j-1\) equals \(h_j\) by monicity. Subtracting the stated multiple gives orthogonality. Compression to these vectors is identical for \(A_k\) and \(A\), since all vector supports are in the ball. Its largest eigenvalue \(L_k\) is a lower bound by the Rayleigh quotient. The leading determinants start with \(1,x\) and obey \(D_{j+1}=xD_j-\beta_j D_{j-1}\). Their positivity tests positive definiteness by the same elimination argument.

[C] Each entry \(s\) for \(L_k\) or \(\|A_k\|\) denotes the closed interval \(10^{-9}[s,s+1]\). The last five columns give norms, omitting the duplicate \(B=P\). The replay file `treecalc.tsv` gives all six sizes and Lanczos bounds at every depth. [P] The exceptional value \(M_1,k=4\) is exactly 2 since the tree is a center with three length-two arms, and values \(3,2,1\) by distance from the center give a positive eigenvector. Dividing coordinates by this vector bounds the induced maximum norm by 2.

| \(k\) | \(L_k(P)\) | \(P\) | \(M_1\) | \(M_5\) | \(M_{17}\) | \(F\) |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1902113032 | 1902113032 | 2000000000 | 2060820128 | 2101002989 | 1902113032 |
| 5 | 2105603440 | 2119165782 | 2101002989 | 2135779205 | 2225696231 | 2028523488 |
| 6 | 2216354930 | 2216354930 | 2151430055 | 2200739362 | 2306092672 | 2074313293 |
| 7 | 2258901170 | 2263857037 | 2208933055 | 2277511874 | 2346492249 | 2092815835 |
| 8 | 2283435339 | 2287457670 | 2259579832 | 2326859379 | 2371824086 | 2111478905 |
| 9 | 2298123732 | 2304941195 | 2297460218 | 2352344747 | 2391131870 | 2132798182 |
| 10 | 2314757813 | 2326121812 | 2326182979 | 2364142973 | 2410372566 | 2147639678 |
| 11 | 2336252788 | 2359026062 | 2348181812 | 2372284483 | 2426773546 | 2161899750 |
| 12 | 2366420985 | 2390532501 | 2363546060 | 2378875537 | 2440775601 | 2182085347 |
| 13 | 2389530736 | 2411120150 | 2376093380 | 2385194604 | 2450047138 | 2198181312 |
| 14 | 2405379244 | 2422332307 | 2388518652 | 2391981216 | 2455454114 | 2219526869 |
| 15 | 2414675944 | 2428008707 | 2400329249 | 2403697554 | 2458147937 | 2236019195 |
| 16 | 2421559450 | 2431719609 | 2409546889 | 2423147656 | 2459815859 | 2244430961 |
| 17 | 2426439549 | 2434374752 | 2416956944 | 2436938305 | 2461047618 | 2250334441 |
| 18 | 2430416570 | 2436378172 | 2422518922 | 2445837900 | 2462060386 | 2256604055 |
| 19 | 2433217503 | 2437950799 | 2426619684 | 2451405774 | 2462820415 | 2263323416 |
| 20 | 2435400354 | 2439187635 | 2429897544 | 2455126429 | 2463395885 | 2268413876 |
| 21 | 2436964207 | 2440203748 | 2432928046 | 2457521852 | 2463834604 | 2295127643 |
| 22 | 2438261886 | 2441049745 | 2436198995 | 2459041504 | 2464179423 | 2308245493 |
| 23 | 2439272164 | 2441814396 | 2440686038 | 2460053819 | 2464470361 | 2316884591 |
| 24 | 2440174746 | 2442541897 | 2448828780 | 2462940986 | 2464734958 | 2324771506 |
| 25 | 2440933819 | 2443306924 | 2460591810 | 2468483475 | 2464988582 | 2334102233 |
| 26 | 2441656929 | 2444228172 | 2470748062 | 2471926756 | 2465248536 | 2341884598 |

[C] The size at depth 26 is \(4760,4117,7477,11325,4760,495\) in the stated six-tree order. The C program uses outward integer division on a \(10^{18}\) grid for the pivots, clips a nonpositive lower endpoint to zero as an inconclusive bound, and checks both ends of each bracket. In the exceptional case the original bracket has width \(2\cdot10^{-9}\). Independent sparse three-term Lanczos modulo \(1000000007\) checks every rational \(\beta_j\) through 26 against the value recovered from the integer moments in Python. The prime is checked by trial division. The modular computation provides a consistency test only. For depth 36, walk entries are at most \(3^{36}<2^{64}\). Nonnegative Gram sums weighted by distance are at most \(36\cdot3^{72}<2^{128}\) since each walk vector has coordinate sum at most \(3^j\). The pivot numerators fit in unsigned 128 bits, and positive pivot endpoints are at most \(3\cdot10^{18}\). Reciprocal terms exceeding the current endpoint are compared before narrowing.

### 12.1. Root dynamics without a reflecting wall

[P] Put \(J(v)=\operatorname{dist}(r,v)\), \(\psi=e^{-itA}e_r\), \(R(t)=|\psi_r|^2\) and \(d_Q(t)=\sum_v J(v)|\psi_v|^2\). For any real \(t\), the amplitude at \(v\) is \(\sum_{j\ge0}(-it)^j u_j(v)/j!\). This exact representation converges in the norm weighted by \(1+J\), since the \(j\)-th vector is supported through depth \(j\) and \(\|A\|\le3\) by Cauchy–Schwarz on neighbors. For finite \(t\) the following intervals control the infinite tree directly.

[P] For \(s=3|t|\) and \(n\ge1\) put \(b_n=2(s/2)^n/n!\). Interpolation of \(e^{-itx}\) at the \(n\) zeros of \(T_n(x/3)\), with \(T_n(\cos\theta)=\cos(n\theta)\), has uniform error at most \(b_n\) on \([-3,3]\). The monic node polynomial is \(2(3/2)^nT_n(x/3)\) by the cosine recurrence. At any nonnode, rotate the scalar error to be real, take real parts and subtract the interpolant and a multiple of the node polynomial to obtain \(n+1\) zeros. Repeated Rolle gives the claimed error by the \(n\)-th derivative bound \(|t|^n\). The scalar estimate applies to the root vector by diagonalizing finite balls and passing to the limit, justified termwise for the exponential by \(\sum s^j/j!\). A degree-\((n-1)\) polynomial cannot propagate to layer \(n\), so \(\Pr_\psi(J\ge n)\le b_n^2\).

[P] To compute with rationals take the Taylor polynomial through degree \(T=150\) and reduce it modulo the monic node polynomial for \(n=D+1,\ D=36\). The remainder \(p\) interpolates that Taylor polynomial. Taylor's integral remainder applied first to the exponential and then to its \(n\)-th derivative bounds the vector error by
\[
 E=\frac{s^{T+1}}{(T+1)!}
  + b_{D+1}\left(1+\frac{s^{T-D}}{(T-D)!}\right).
\]
For \(v=p(A)e_r\) the return probability error is at most \(E(2+E)\), by differencing squared norms of projections. For the distance use \(\min(J,D)\) with norm \(D\), then sum the missing tail probabilities. Thus for \(s<2(D+2)\),
\[
 \left|d_Q(t)-\langle v,Jv\rangle\right|
 \le D E(2+E)+\frac{b_{D+1}^2}{1-(s/(2D+4))^2}.
\]
[P] In evaluating these finite forms one needs only \(\langle e_r,u_i\rangle\) and \(\langle u_i,Ju_j\rangle\). Opposite parity products vanish, so the code uses real coefficients for the even powers and the coefficients of \(-i\) for odd powers. All these moments are exact on the depth-36 ball.

[C] The following pairs are \(R(t),d_Q(t)\) on the infinite tree. Entries \(s\) mean \(10^{-9}[s,s+1]\), except that the distance at \(t=5\) means \(10^{-9}[s,s+6]\).

| \(t\) | \(P=B\) | \(M_1\) | \(M_5\) | \(M_{17}\) | \(F\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 332636806, 858639468 | 331225438, 868146302 | 373032545, 952313781 | 373058747, 952943319 | 332637089, 858610211 |
| 2 | 850566, 2537851097 | 6802252, 2606982808 | 65257380, 2757066186 | 67067536, 2796431950 | 840246, 2525149524 |
| 3 | 1662135, 4368011967 | 122573737, 4092662696 | 126941943, 4242280303 | 158265300, 4325422659 | 1239368, 4207046962 |
| 4 | 62941842, 5851695049 | 137718035, 5400516116 | 60255474, 5671744743 | 140968224, 5703038937 | 84127987, 5532774313 |
| 5 | 79456403, 7258312218 | 53966755, 6871605019 | 6097767, 7140672075 | 55931617, 7147680877 | 138783101, 6935001506 |

[C] The replay driver `treecalc.sh` writes `treecalc.tsv`. The tab-separated `R` rows are tree index \(0,\ldots,5\), depth, size, lower grid endpoint for \(L_k\), then lower endpoint for the norm. The `Q` rows are tree index, time, then both endpoints for the return and both for distance. [H] These finite times alone give no asymptotic velocity.

## 13. The modular walk and the meaning of mixing

[P] Work over \(\mathbb F_p\) for primes \(5\le p\), with multiplicities, counting both orientations of loops. The directed matrix in this part sends \(e_x\) to \(e_{2x}+e_{(3x+1)/2}\). The comparison with Dossier #18 (Test 131) needs care. The earlier random branches were \(x/2,(3x+1)/2\), as stated in Dossier #18 §6 before (9) (D18). Reversing the first permutation preserves the **undirected** adjacency, but changes the directed sum. We give an independent logarithmic diameter bound, and do not apply that directed cutoff to the altered walk.

### 13.1. Both edges of the symmetric modular spectrum (Theorem 112.6)

[P] Put \(Ue_x=e_{2x}\), \(Ve_x=e_{(3x+1)/2}\) on \(\mathbb F_p\), \(A=U+V+U^*+V^*\), retaining loops and multiplicities. Write \(4=\lambda_1\ge\lambda_2\ge\cdots\ge\lambda_p\). Then
\[
 4-\lambda_2\asymp (\log p)^{-2},\qquad
 4+\lambda_p\asymp (\log p)^{-2}.
\]
The commutator \(UVU^{-1}V^{-1}\) translates by \(1/2\), so the graph is connected and constants exhaust the top eigenspace. For a mean-zero unit vector \(f\) and \(s=\pm1\),
\[
 \|(U-s)f\|^2+\|(V-s)f\|^2=4-s\langle f,Af\rangle=E.
\]
The same bounds apply to inverses. Every translation is a word of even length at most \(6\lceil\log_2 p\rceil\). Indeed, construct the numerator of the half-integer by binary Horner recursion, conjugating by \(U\) to double and using the commutator to add the digit. Telescoping bounds its displacement by length times \(\sqrt E\). The mean squared displacement over translations is 2 by orthogonality to constants. This gives both lower bounds.

[P] For the matching upper bounds let \(L=\lfloor\log_6(p)/2\rfloor\) and use normalized Fourier modes with frequencies \(k=2^i3^j\), \(1\le i,j\le L\), all distinct for large \(p\). Give them coefficients proportional to
\[
 s^i\sin(\pi i/(L+1))\sin(\pi j/(L+1)).
\]
Under \(U^*,V^*\) the lattice shifts are \((1,0),(-1,1)\), and the second shift includes phase \(e^{2\pi i(k/2)/p}\) since \(k\) is even. All translated frequencies still fit below \(p\) for large \(p\). The phase error in norm is at most \(\pi/\sqrt p\). A zero-extended normalized sine has squared one-step difference \(2-2\cos(\pi/(L+1))\), by the sine addition formula. Both shifts contribute the desired sign, and the diagonal shift costs at most twice the one-step norm difference. Thus \(E=O(L^{-2})\), as required. In particular the small nonzero inherited phase scale for a walk with discriminant \(A/4\) and phases \(\pm 2\arccos(\lambda/4)\) is \(\Theta(1/\log p)\) modulo \(2\pi\).

### 13.2. Spatial delocalization for almost all sites (Theorem 112.7)

[P] Let \(E_\lambda\) denote the *entire* orthogonal spectral projector. Uniformly over eigenbases,
\[
 \frac1p\sum_x\max_\lambda (E_\lambda)_{xx}\to0,\qquad
 \frac1p\sum_j\sum_x |\psi_j(x)|^4\to0.
\]
In fact, outside \(o(p)\) sites even the largest squared coordinate over all unit eigenvectors tends uniformly to zero. This also bounds \(p^{-1}\operatorname{tr}\overline M\) by a quantity tending to zero.

[P] Work first in the rational affine group generated by the same two formulas. This group consists of \(g(x)=a(x+b)\) with \(a=2^i3^j\), \(b\in\mathbb Z[1/6]\). Indeed the commutator gives translation by \(1/2\), so we can remove the offset of \(V\), obtain pure multiplications by 2 and 3, then conjugate translations. On this group use left moves by the four generators, with adjacency \(A_\infty\). There is no nonzero finitely supported eigenfunction. Among support points maximize \(2i+j\). The unique move with maximal increase is \(U\) (increase 2), so at the image of a maximizing point the eigenvalue equation would force that point's coefficient to vanish. Take boxes \(F\) given by \(|i|,|j|\le L\), \(b=k/6^{L+1}\), \(|k|\le6^{3L+2}\). Their one-step enlargements \(F^+\), including \(F\), satisfy \(|F^+|/|F|\to1\). Indeed left multiplication alters each exponent by at most one and shifts \(b\) by \(0,1/(3a)\) or \(-1/(2a)\), changing the integer index by at most \(6^{2L+1}\).

[P] For each fixed radius the words in its ball give distinct values on all but a bounded number of sites modulo sufficiently large \(p\), after identifying words giving the same rational affine map. Distinct maps can coincide at most once, and only finitely many primes collapse any fixed pair of maps. Thus we may take radii tending to infinity sufficiently slowly with \(o(p)\) exceptional sites. Suppose along a sequence of good roots \(x\) a projector diagonal is at least \(\eta>0\), and pass to a subsequence with eigenvalue tending to \(\lambda\in[-4,4]\). For fixed \(m\), set
\[
 Q_m(z)=(1-(z-\lambda)^2/64)^m.
\]
The diagonal of \(Q_m(A)\) at each \(gx\), \(g\in F^+\), is the same as at \(x\) for sufficiently large \(p\), by word counting (right translation preserves left moves). It has limit inferior at least \(\eta\) by positivity and the spectral expansion. The full compression to \(F^+x\) likewise stabilizes for fixed \(m\). Its matrix is a positive contraction. Pass to a subsequential limit as \(m\to\infty\). Each column belongs to the kernel of the rectangular matrix \((A_\infty-\lambda I)_{F,F^+}\), because \(\max_{[-4,4]}|(z-\lambda)Q_m(z)|\to0\) and every neighbor of \(F\) was included. The rows are independent, since dependence would give a finitely supported eigenfunction. Thus \(\eta|F^+|\le\operatorname{tr}\le |F^+|-|F|\), impossible for large boxes. Finally, both the fourth-power sum at a site and the sum of squared projector diagonals there are bounded by its largest projector diagonal, since the masses sum to one.

[H] This leaves open uniform decay on the exceptional sites and equidistribution against arbitrary bounded vertex observables. Vanishing inverse participation ratio alone does not imply the latter.

### 13.3. Exact prime census, spectral support and mean mixing (Theorem 112.8)

[P] Let \(H=\langle 2,3\rangle\subset\mathbb F_p^\times\). Write \(r=2\) if \(|H|\) is odd and \(r=1\) otherwise. The nonzero Fourier modes split into invariant blocks indexed by cosets of \(H\). If \(|H|\) is odd, \(-1\notin H\), so complex conjugation pairs disjoint blocks, forcing each nonconstant eigenvalue to have multiplicity at least two. Thus at most \(d=1+(p-1)/r\) eigenvalues are distinct.

[C] **All 167 primes from 5 through 1009 attain this ceiling.** There are 144 simple spectra and 23 with all nonconstant eigenvalues double. Every eigenvector has full support in each simple case. In all the double cases except 23, *every* spectral projector has strictly positive diagonal everywhere. Of course at each site some vector in any double eigenspace vanishes there. At 23 the exact sets of zero projector diagonals are \(\{0,7,9,11,13,14,17,21,22\}\) for \(-2\) and \(\{4,8,12,15\}\) for \(2\), with no others. A \(-2\) eigenvector has signs \(+1\) on \(2,5,6,20\), \(-1\) on \(1,3,10,19\), zero elsewhere.

[C] Write \(\det(zI-A)=(z-4)f(z)^r\). The file `modcert_char.txt` stores \(p,r\), first probe index, \(g\), then all coefficients of \(f\) in descending order. Thus the exact algebraic gap is 4 minus its largest root. Here \(g<10^9(4-\lambda_2)<g+1\). The smallest gap in range occurs at 857.

| [C] \(p\) | 5 | 11 | 23 | 47 | 101 | 257 | 509 | 601 | 857 | 1009 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(r\) |1|1|2|2|1|1|1|2|1|1|
| \(g\) |1146645683|1090829717|857642944|744519683|646881500|536518173|470256876|436092618|404838039|411681634|

[C] The top gap misses close internal pairs. For \(p=509\), \(10^{15}\lambda_3\) lies strictly between 3529743123314223 and the next integer, and \(10^{15}\lambda_2\) between 3529743123406156 and the next integer. [P] For these two eigenmodes the time-averaged cross-phase has real part at least \(1/2\) up to \(T=10^{10}\), by \(\cos u\ge1-u^2/2\). This statement concerns coherence of modes. A site-mixing lower bound would also need their overlaps.

[P] **Certificate argument.** Over trial-division primes \(2^{28}<q<5.01\cdot10^8\), start with a coordinate vector \(v_0\). Use symmetric Lanczos
\[
 v_{j+1}=Av_j-\alpha_jv_j-\beta_jv_{j-1},\qquad
 \alpha_j=\frac{v_j^tAv_j}{v_j^tv_j},\quad
 \beta_j=\frac{v_j^tv_j}{v_{j-1}^tv_{j-1}},\quad \beta_0=0.
\]
Symmetry gives orthogonality by induction. Earlier terms vanish against \(Av_j\) by the preceding three-term relations, and the last two cancel explicitly. [C] The first \(d\) squared norms are nonzero and \(v_d=0\) in every retained run. [P] This proves independence over the rationals by lifting a nonzero minor, hence the ceiling is attained. The monic minimal polynomial \(h=(z-4)f\) is integral since it divides the monic integer characteristic polynomial over the rationals (equivalently take its square-free part and apply the primitive polynomial product rule, which follows by reducing modulo each prime). Its reduction must be exactly the monic recurrence polynomial at step \(d\), by independence. The coefficient bound \(5^d\) follows from multiplying the linear factors with roots of absolute value at most 4, so CRT with modulus larger than \(2\cdot5^d\) suffices. In C, blocks of 32 products fit in 64 unsigned bits. Reciprocal reduction uses the high half of a 128-bit product with \(\lfloor2^{64}/q\rfloor\), underestimating the quotient by at most one.

[P] Horner interval checks bound \(f\) and its derivative at the lower root endpoint, with at least one strictly negative, and all Taylor coefficients at the upper endpoint strictly positive. This traps the largest root since all coefficients would be nonnegative at or above it. Directed integer rounding is valid at these positive arguments. At 509 all Taylor coefficients of degree at least two are positive even at the lower endpoint, so strict convexity and the two sign changes certify the ordering. The predictor has no role in the certificates.

[P] For the support check, compute the polynomial vector \(L(z)=h(z)(zI-A)^{-1}v\) by coefficient recursion starting from a fixed integer probe \(v\). A missing spectral component at site \(i\) forces \(L_i\) to vanish at that eigenvalue since \(L(\lambda)=h'(\lambda)E_\lambda v\). Any rational common monic factor survives reduction modulo \(2^{31}-1\) by monicity and integrality. The gcd degrees over that prime bound the number of missing components above. [C] They are zero except the thirteen degree-one cases listed at 23. Direct evaluation of \((h(z)/(z\mp2))(A)e_i\) there resolves the exceptions.

[P] **Mean mixing in rational form.** For \(0\le j,k<d\), let \(G_{jk}=\sum_{h(\lambda)=0}\lambda^{j+k}\), counting each root once. Let \(a_j=(A^j)_{xy}\). Then
\[
 \overline M_{xy}=a^tG^{-1}a.
\]
Indeed the Vandermonde matrix \(D_{j\lambda}=\lambda^j\) gives \(G=DD^t\), \(a=D((E_\lambda)_{xy})_\lambda\). Time averaging drops exactly the cross terms between distinct eigenvalues. Power sums are the coefficients of \(h'/h=\sum_\lambda(z-\lambda)^{-1}\) at infinity. Thus the stored polynomials and the four moves specify every entry without root approximation. [C] Full matrices for all nine primes through 31 appear in `modcert_mix.txt`, with symmetry, row sums and the lower bound \(1/p^2\) checked. At 5 the result is
\[
 \frac{1}{16825}
 \begin{pmatrix}
 6101&2256&3096&3906&1466\\
 2256&4871&4501&1981&3216\\
 3096&4501&4566&2826&1836\\
 3906&1981&2826&7126&986\\
 1466&3216&1836&986&9321
 \end{pmatrix}.
\]

[C] The replay driver `modcert.sh` shards both finite-field stages and the integer gap computation, applying the time and memory limits separately to every executable.

### 13.4. Local propagation, time averaging and hitting (Theorem 112.9)

[P] Specify four directed arcs **out of** each vertex using the two labeled arrows and their reverses, with an involution interchanging reverses even on loops. On arc space let \(K e_x\) be the unit uniform vector on outgoing arcs at \(x\), \(L e_x\) the corresponding incoming vector. Use the Szegedy step
\[
 W=(2LL^*-I)(2KK^*-I),\qquad K^*L=D=A/4.
\]
If \(Dv=\mu v\), the span of \(Kv,Lv\) is invariant, with \(WKv=2\mu Lv-Kv\), \(WLv=(4\mu^2-1)Lv-2\mu Kv\). Hence for \(|\mu|<1\) its phases are \(\pm2\arccos\mu\), including a double \(-1\) at \(\mu=0\). The constant line and the orthogonal complement of the two ranges are fixed. There is no \(-1\) eigenvalue of \(D\) by the translation bound. Orthogonality between the different two-planes gives the entire spectrum with multiplicities. In particular \(K^*W^jK=T_{2j}(D)\) by the quadratic recurrence and the first two terms, where \(T_i(\cos s)=\cos(is)\). Equal phases from different planes must be grouped before taking squared moduli. For the vertex distribution obtained by reading the tail of the final arc, the exact Cesàro matrix is
\[
 M^W_{yx}=\sum_{\zeta\in\sigma(W)}
 \|\Pi_y\,\prod_{\xi\ne\zeta}(W-\xi I)/(\zeta-\xi)\ K e_x\|^2 ,
\]
with \(\Pi_y\) projection onto the four outgoing arcs and the product over distinct other eigenvalues (each denominator belongs to its factor). This follows by summing a geometric progression. Equivalently project the input density matrix orthogonally onto the kernel of \(X\mapsto WX-XW\) in the trace inner product, then take its trace against \(\Pi_y\). This is a rational finite linear system since \(W,K\) are rational.

[P] **Finite propagation theorem.** Balls of radius \(r\ge1\) have size at most \(1+4(3^r-1)/2\) by breadth-first exploration. The translation words above bound diameter from above, giving \(\Theta(\log p)\). Starting in \(K e_x\), \(W^j\) has no tail beyond distance \(2j\). For the continuous walk starting at \(x\),
\[
 \|{\bf1}_{\mathrm{dist}\ge r}\exp(-itA)e_x\|
 \le\sum_{j\ge r}(4|t|)^j/j!\le2\,(4e|t|/r)^r
 \quad (4|t|\le r/2).
\]
Indeed smaller powers cannot propagate, the tail ratios are at most \(1/2\), and integration of \(\log x\) gives \(r!\ge(r/e)^r\). Take \(r=\lfloor(\log_3 p)/2\rfloor\) and \(|t|\le r/(8e)\). Uniformly for these times, variation distance from uniform is \(1-o(1)\), by testing that ball. The same holds for any averaging law supported on those times, and for the discrete walk at \(2j<r\). A prescribed far vertex cannot receive constant probability there. This proves the requested \(\Omega(\log p)\) locality obstruction for a localized start. It makes no assertion about an oracle search starting in a prepared global state.

[P] **Which mixing time?** Neither finite unitary has a finite eventual instantaneous mixing time to uniform for any tolerance below \(1-1/p\) in total variation. Simultaneous returns arbitrarily close to identity follow by partitioning the finite phase torus into small boxes and subtracting two powers in one box. If return indices stay bounded one gets an exact period and its multiples. The continuous average generally has a different target too. For each site \(\overline M_{xx}=\sum_\lambda (E_\lambda)_{xx}^2\ge1/p\), with equality only for \(p\) equal masses. Equality everywhere would make the adjacency diagonal constant by the spectral expansion, contradicted by loops only at 0 and \(-1\). For averaging **to its own limit**, an explicit upper time for CTQW total variation error \(\eta\) is \((p-1)/(\eta\Delta)\), \(\Delta\) the least separation of distinct eigenvalues. Each cross term costs at most \(2/(T\Delta)\), and summing over sites uses Cauchy–Schwarz on each pair of projected initial states, then \((\sum\|E_\lambda e_x\|)^2\le p\). For \(W\) replace \(p\) by \(4p\) and \(\Delta\) by minimum chord distance between distinct phases. The exact finite-average kernels use \((1-e^{-iT\delta})/(iT\delta)\) or \((1-z^J)/(J(1-z))\) in place of deleting cross terms. [H] The top gap does not determine a sharp averaged mixing scale.

[C] The arc calculation from 0 after four \(W\) steps is shown below. The denominator for return is \(262144\), for total variation it is \(262144p\). Each reflection computes the sum on a four-arc fiber divided by two minus each old entry. `gauntlet.txt` contains steps 1, 2, 4, 6 with exact norm checks.

| \(p\) | occupied sites | return numerator | TV numerator |
|---:|---:|---:|---:|
|5|5|81920|566272|
|11|11|55648|873520|
|23|23|520|1593872|
|31|31|18792|1885588|
|101|101|5032|7863152|
|1009|971|3760|162850068|

[P] **Monitored hitting.** For an exact alternative to a one-time position measurement, test a unit target \(v\) after each step of \(U=W\) or \(U=e^{-iA/2}\) (vertex target \(e_y\) or coherent port \(K e_y\)). Define \(Q=I-vv^*, C=QU\). For unit start \(f\), survival at time \(j\) is \(\|C^jf\|^2\), the hit probability by then is its complement, and the exact expected step count is
\[
 \begin{cases}
 f^*Xf,& f\in\mathcal B=\operatorname{span}\{U^jv:j\ge0\},\\
 +\infty,&\text{otherwise},
 \end{cases}\qquad X-C^*XC=I\quad\text{on }\mathcal B.
\]
The orthogonal complement is invariant and never detected. On \(\mathcal B\) a unit-modulus eigenvector of the contraction \(C\) would be an eigenvector of \(U\) orthogonal to \(v\), impossible there. Triangularization gives geometric decay up to polynomial factors, hence the unique solution \(X=\sum_{j\ge0}(C^*)^jC^j\) by telescoping. Summing survival proves the formula. The total detection probability equals \(\|\operatorname{proj}_{\mathcal B} f\|^2\). The time-half phases have no accidental collisions since the spectral width divided by two is less than \(2\pi\). In the 144 simple, full-support cases all vertex pairs therefore have finite expectation. In the double cases the average eventual detection probability from uniformly sampled vertices is \(\dim\mathcal B/p\le (p+1)/(2p)\), by trace. More generally the sum of first-detection probabilities at any one step over orthonormal initial states is at most one, by the contraction bound on the target row. Thus even without dark states the worst-start monitored time for fixed success probability is \(\Omega(p)\).

[C] For \(U=W,\ v=K e_0\), exact eventual detection from \(K e_1\) at \(p=5,7,11,13,23\) is respectively \(1,1,31/81,3546159809/6729024923,437/1062\). The cyclic dimensions are \(9,13,11,13,21\). `detect.py` forms the Gram matrix \(G_{ij}=(T_{2|i-j|}(D))_{00}\) and stops when projecting the next vector has squared norm 1. Projection for site \(x\) uses \(b^tG^{-1}b\) with \(b_i=(T_{2i}(D))_{0x}\), by the normal equations. These numbers refer to a single coherent port, distinct from testing a whole outgoing fiber.

## 14. Non-Hermitian pencils and open boundaries

### 14.1. Exact pseudospectra (Theorem 112.10)

[P] Use column convention and closed \(\epsilon\)-pseudospectrum, \(\epsilon\ge0\). In the modular case let \(B=U+V\). On \([1,N]\) we distinguish two natural compressions, denoted \(B_a\) and \(B_t\). The first keeps arrows \(x\to2x\) and, if integral, \(x\to(3x+d)/2\). The second keeps the single shortcut arrow \(x\to T(x)\). Discard arrows leaving the box. This distinction matters because on an interval there is no modular inverse of 2. Set \(H=rB+r^{-1}B^t,\ r=e^\gamma>0\) using whichever matrix is indicated.

[P] The following finite polynomial inequalities specify the **whole** region at every precision, including all primes under study. For \(J=B\) or \(H\), put \(X=xI-J\),
\[
 G=X^tX+y^2I+iy(X^t-X),\qquad s_j=\operatorname{tr}(G^j),\qquad
 c_0=1,\qquad c_k=k^{-1}\sum_{j=1}^k(-1)^{j-1}c_{k-j}s_j.
\]
For size \(n\),
\[
 \boxed{\quad \sigma_\epsilon(J)=
 \bigcup_{h=0}^{n-1}\left\{x+iy:
 \sum_{k=0}^{n-h}\binom{n-k}h c_k(-\epsilon^2)^{n-k-h}\le0\right\} .\quad} \tag{5}
\]
The traces are explicit sums over closed walks with diagonal and two-step terms, and involve only the given arrows. Indeed \(G=(zI-J)^*(zI-J)\), and logarithmic differentiation of \(\prod(1+\lambda_i(G)t)\) gives the recursion. The tests are the coefficients of \(\det((t-\epsilon^2)I+G)\) below its leading term. They are all positive exactly if the shifted eigenvalues are all positive, since the polynomial has real roots and positive coefficients forbid a nonnegative root. This proves (5), also at multiple singular values. It gives a compressed semialgebraic answer, without expanding every bivariate polynomial into monomials.

[P] **Origin and outer tip on the modular graphs.** The cycle lengths of \(U^*V\) are 1 once and \(\ell=\operatorname{ord}_p(3/4)\) repeated \((p-1)/\ell\) times, since the affine map \((3x+1)/4\) translates to multiplication by \(3/4\). Factoring \(B=U(I+U^*V)\), each length-\(j\) cycle contributes singular values \(2|\cos(\pi k/j)|\), \(0\le k<j\), by the finite Fourier basis. Thus the origin threshold is 0 for even \(\ell\) and \(2\sin(\pi/(2\ell))\) otherwise. The \(3/4\) here replaces the earlier directed walk's 3. At real \(x\ge b\), where \(b=2\) for \(B\), \(b=2(r+r^{-1})\) for \(H\), the threshold is exactly \(x-b\) by the norm bound and the constant eigenvector. All these values are independent of unit offset. The constant vector is also the unique top real eigendirection, since equality at the positive top forces agreement under both permutations, which generate translations. There is no distinguished open endpoint on this modular graph. Nonnormality alone provides no proof of boundary accumulation. For example \(B^*B,BB^*\) have different diagonal enhancements at the coincidence source 1 and coincidence target 2. The commutator for \(H\) scales by \(r^2-r^{-2}\).

[C] Among all 167 primes, 113 have zero threshold for \(B\) at 0. The other 54 have the sine value above. The rows of `pseudo0.txt` record \(p,\ell,\dim\ker B,\#\) distinct directed pairs. Examples \((p,\ell,\dim\ker B)\) are \((5,4,1),(7,2,3),(11,5,0),(23,11,0),(31,30,1),(997,83,0),(1009,504,2)\).

[C] Selected least singular values at four probes follow. A positive entry \(a\) denotes \(10^{-6}[a,a+1]\), a zero is exact. The deformation uses \(r=2\). On modular rows both signs agree. On interval rows the sign is specified. `pseudo.txt` includes both signs for all sizes tested. The code clears denominators before the Gaussian-integer trace recursion, shifts the determinant by integer Horner arithmetic, then bisects using (5).

| graph | operator | 0 | 1 | \(i\) | \(1+i\) |
|---|---|---:|---:|---:|---:|
| 5 | \(B\) |0|0|440586|473800|
| 5 | \(H\) |662526|591320|923388|844582|
| 11 | \(B\) |618033|0|457967|250063|
| 11 | \(H\) |1059401|513441|991501|375885|
| 23 | \(B\) |284629|0|162404|170591|
| 23 | \(H\) |422080|298772|299183|205940|
| 31 | \(B\) |0|23332|5597|126525|
| 31 | \(H\) |40201|52453|54879|110542|
| interval 31, \(a,+\) | \(B\) |0|188590|188590|481814|
| interval 31, \(a,-\) | \(B\) |0|0|253207|524866|
| interval 31, \(a,+\) | \(H\) |0|0|348263|385797|
| interval 31, \(a,-\) | \(H\) |0|0|423441|440570|
| interval 31, \(t,+\) | \(B\) |0|0|96476|421113|
| interval 31, \(t,-\) | \(B\) |0|0|157062|445433|
| interval 31, \(t,+\) | \(H\) |0|0|84479|96462|
| interval 31, \(t,-\) | \(H\) |0|0|145898|183363|

### 14.2. Theorem H (Theorem 112.11). Boundary states, pseudomodes and a sign-sensitive defect

[P] In the two-arrow interval \(B_a\) is strictly increasing along edges for \(d=1\), so has spectrum \(\{0\}\). For \(d=-1\) the loop at 1 supplies eigenvalue 1 and all other eigenvalues are zero for \(N\ge2\). For \(B_t\) the nonzero eigenvalues are the roots of unity from the cycles entirely inside, counting one copy of each corresponding cyclic spectrum. Order the other vertices by time to exit or reach the cycles for a triangular remaining block. Thus the modular sign conjugacy fails on positive intervals.

[P] On a finite directed chain indexed \(j=0,\ldots,L-1\) with arrows to the right, \(H\) is conjugate to ordinary adjacency by \(\operatorname{diag}(r^j)\). Its right eigenvectors are \(r^j\sin((j+1)k\pi/(L+1))\), with eigenvalues \(2\cos(k\pi/(L+1))\), by the sine recurrence. For \(r>1\) their normalized mass \(s\) sites back from the right end is at most \((s+1)^2r^{-2s}\), by comparing to the last entry and using the sine addition formula inductively. Thus the isolated open chain has a genuine uniform skin effect. This gauge also works on an oriented tree by assigning integer heights increasing by one along arrows. A directed cycle obstructs it for \(r\ne1\), since multiplying the required ratios around a cycle cannot give 1.

[P] On the **actual** interval with both arrows there is a ray \(3,6,\ldots,3\cdot2^{L-1}\le N\) of maximal such length. No odd arrow points into it, and only its first site has another outgoing edge. For \(r>1\) and every \(z\) strictly in the ellipse
\[
 (\Re z/(r+r^{-1}))^2+(\Im z/(r-r^{-1}))^2<1 ,
\]
put amplitudes \(u_s\) at distance \(s\) from the high end, \(u_{-1}=0,\ u_0=1,\ r u_{s+1}=zu_s-r^{-1}u_{s-1}\). The roots of \(r w^2-zw+r^{-1}=0\) are both strictly inside the unit disk. They are there at zero and can cross only on the displayed boundary by substitution of a unit root. Thus \(|u_s|\le(s+1)\rho^s\) with \(\rho<1\) the larger root modulus, by the geometric divided difference (also for a repeated root). Extending by zero leaves residual \(O_r((L+1)\rho^{L-1})\) only at the low end and its outside neighbor. This gives exponentially accurate boundary pseudomodes in chain length, uniformly on compact subellipses, for both signs. For \(B_a\) alone the same proof uses \(u_s=z^s,\ |z|<1\), with exact residual zero when \(z=0,L>1\). For \(B_t\) the ray orientation reverses, and transposition preserves singular values of \(zI-J\) (conjugate the adjoint). This transfers the threshold upper bounds using the transposed ray, including its possible single incident edge at the bottom.

[P] There are also exact compact zero modes on the **finite** two-arrow interval. Choose odd multiples \(x\) of 3 with \(4N/9+2<x<N/2\) and \((3x+d)/2\) odd. This occupies a residue class modulo 12, so there are \(N/216+O(1)\) choices. Both children \(2x,(3x+d)/2\) are terminal and have no other incoming arrow by residue and parity. The difference of their coordinate vectors is killed by \(H\) for every \(r\). The pairs are disjoint and the same states exist at \(r=1\). These states reflect boundary truncation. [H] The chain formula and the attached-ray pseudomodes do not prove that most right eigenvectors of the whole interval matrix concentrate at an endpoint.

# Part III · Controls, falsification and remaining gaps

## 15. Control audit and elimination filter

### 15.1. Operators that forget sign, and observables that retain it

[P] For the modular walk with offset \(d\), the permutation \(x\mapsto d'd^{-1}x\) carries both labeled arrows to the corresponding arrows with offset \(d'\) whenever both are nonzero modulo the prime. It preserves every spectral and singular datum of the directed, symmetric and deformed matrices, also pseudospectra by (5). Relabeling arcs intertwines \(K,L,W\), so site probabilities, detection laws and matrix entries correspond **at the relabeled sites**. An arbitrary fixed site need not be preserved. At \(p=5\) the offset 5 leaves 0 isolated. For multiplier 5 at 5 the odd map collapses, and even when invertible the relative multiplier changes. For example at 7 the relative multipliers \(3/4,5/4\) have orders 2 and 6 respectively. The kernels have dimensions 3 and 1. [C] The sign and unit-offset transports are checked at every applicable prime by `gauntlet.py`.

[R] (D14) Dossier #14, [*Shift ideals and inverse-branch \(C^*\)-algebra*](shift-ideals-and-inverse-branch-cstar.md), Theorem 94.3, which rests on Katsura’s theory of topological-graph algebras, states of the two signs of multiplier three that the “generator identification” extends to a star isomorphism and is “isometric at every matrix level.” This refers to the uncut inverse branches. [P] In particular spectra and resolvent norms of their fixed star polynomials agree in the two full representations, since inverses and norms are preserved. For concrete operators this last statement also follows from the proof of (3). Lift a finite approximate minimizing vector as there, now for a polynomial of fixed word length \(b\). Every word moves height by at most \(b\), and commutation through the window by telescoping the factors gives a constant times \(b/(R+1)\) in the square-sum estimate, since each separate branch or adjoint has norm at most one. Split by ancestor \(b\) levels above the support window, so no output cones overlap. A word of length at most \(b\) never needs the parent of this ancestor. Transfer the resulting finite labeled cone to the opposite sign. If the incoming label of the ancestor itself is tested, the test needs an additional step, so one may always use \(b+1\) instead. This proves equality of minimum moduli in both directions, and likewise for adjoints. A bounded operator is invertible exactly when it and its adjoint are bounded below, by the closed-range and dense-range argument. No rooted vector state is transported by this reasoning. Even the tree return rows at time one separate plus and minus.

[P] **Effect of sparse changes.** On \([1,N]\), changing \(s\) outgoing shortcut arrows changes at most \(s\) columns and hence the symmetric or deformed rank by at most \(2s\). A rank-\(r\) perturbation changes a Hermitian eigenvalue counting function by at most \(r\), by intersecting a subspace below any threshold with the kernel of the difference and reversing roles. The same proof with \(\|(J-z)f\|\) gives the singular-value counting bound at each shift. For bounded offsets the degrees are uniformly bounded by counting at most one incoming odd source per offset plus the even source. Thus normalized empirical laws and normalized traces of fixed continuous functions of the Hermitian matrix agree asymptotically for \(s=O(\log N)\). For any fixed radius only \(O_R(s)\) roots see an altered neighborhood. Taylor approximation uniformly on bounded times therefore also preserves limiting **averages** of local return probabilities. This is the scope of F-LOC here. It does not control individual smallest singular values, distinguished roots, outliers, or long-time limits.

[P] **Exact rooted comparison.** The following explicit test follows the all-depth root-invisibility construction of Dossier #17 Theorem 17.14 (Test 129), which separates classes by the odd part modulo 3. For odd \(x\) write \(U(x)\) for the odd part of \(3x+d(x)\). In class 2 modulo 3 choose \(d(5)=25\), and elsewhere in this class choose the unique \(d\in\{1,7,\ldots,43\}\) giving \(3x+d\equiv8\bmod16\). The eight offsets run through the odd residues modulo 16. This class stays in itself, drops strictly for \(x\ge11\), and fixes 5. In the other classes for \(x>19\) choose the unique \(d\in\{1,7,13,19\}\) giving \(3x+d\equiv4\bmod8\). Then \(U(x)<x\) and \(U(x)\equiv1\bmod3\). On \(1,3,7,9,13,15,19\) take offsets \(1,7,43,37,25,19,7\), respectively, giving 1. This map is globally bounded orbit by orbit. Change only the ray starting at 5, choosing 1 or 7 so \(3x+d\equiv2\bmod4\). The odd successor remains in class 2 and grows by a factor exceeding \(3/2\), so the changed sources number \(O(\log X)\) up to \(X\). An even start first strips powers of two. Consequently the basin at 1 and **every arrow inside it** are identical. All operators restricted to that basin, their quantum dynamics at every time, and all their boundary-value data agree. [C] `controls.py` checks the descent and separation on the first 100,000 labels and finds 23 edited odd sources there. The comparison is between two offset models. No assertion that either is a sparse modification of the standard map is needed.

### 15.2. Five controls

| control | exact witness | consequence for the proposed inference |
|---|---|---|
| \(3x-1\) | [C] Shortcut periods 1, 3, 11 at 1, 5, 17, with 1, 2, 7 odd steps | [P] Equality of modular walks up to relabeling and equality of full spectra cannot imply a unique positive cycle. This witness alone says nothing about divergence. |
| \(3x+5\) | [C] At 187 the period is 27 with 17 odd steps and peak 4162. | [P] The scaled 5-tree and all modular unit-offset data miss the extra cycle. |
| \(5x+1\) | [C] Periods 5, 7, 7 at 1, 13, 17. | [P] Local propagation still costs logarithmic time for bounded degree. The infinite-tree edge separates multipliers by (2), without separating signs. [H] No integer escape is inferred. |
| carry-free | [C] For binary multiplier mask 3, offsets 13, 31, 35 give cycles from 1 with masks \((1,7,2),(1,14,7,11),(1,16,8,4,2)\). | [P] Exact parity coding is consistent even with exponential multiplicity at bounded width in the critical case. The Frobenius identity used there fails over the integers by the cross term. |
| bounded offsets | [P] The preceding pair agrees on the entire rooted component. The smaller edit \(d(5)=d(11)=7\) gives the odd cycle \(5,11\). | [P] Component data cannot give no-divergence. Empirical spectral stability also misses a change at finitely many arrows. |
### 15.3. Theorem M audit and elimination ledger

[P] The rule used here is model-relative soundness. If a proposed deduction is uniform in a specified class, one member satisfying all its hypotheses and violating the proposed conclusion refutes that deduction. It does not refute a stronger premise peculiar to the target. The class names below follow the meta-barrier catalogue (M) of the dependency map: Theorem M and F0–F8 from the original meta-barrier autopsy, F9 and F10 from their autopsies, F11-NF from Dossier #19 §11. **F-REC** (repeated arithmetic records) is the class of arguments that treat equal arithmetic records under different offsets, primes or clocks as independent evidence; its content is Dossier #12 Theorem 91.1. **F-LOC** (local limits) is the class of arguments that upgrade equality of local weak limits or fixed-time averaged laws to a global statement; its content is Dossier #12 Theorem 92.1. Both are used with these meanings in Dossier #21 §12. The two candidates were (i) to use negative linear norm plus local entropy to exclude a height escape and (ii) to infer uniqueness or exhaustiveness of a basin from spectral transport and localization. Their proposed margins would have to be respectively a strictly negative **actual** log growth bound on every unbounded trajectory and a positive lower detection bound for any missing component against zero observed contribution at the root. The first has escape countermodels. The second has exactly invisible components.

| class | decision and scope |
|---|---|
| F0, uniform piecewise-affine rules | [P] Reject a universal boundedness implication. Even the one-branch rule \(x\mapsto2x\) escapes. No undecidability result is required. |
| F1, closed local data | [P] Reject sign separation by unit-offset modular spectra or parity cylinders. Keep site labels and the positive boundary when a question actually depends on them. |
| F2, edit stability | [P] Reject control by stable empirical laws. The rank estimate survives changing the basin structure. Extremal singular values require separate analysis. |
| F3, bounded offsets | [P] Reject a no-escape claim uniform over allowed offsets by the explicit growing class-2 ray. |
| F4, exceptional sets | [P] Theorem D is a statement in probability. One prescribed sequence of starting points can cost vanishing mass. No implication about every orbit is licensed. |
| F5a, rational word identities | [P] Every word has a local fixed point in the fraction field by the cycle equation. Integral divisibility is an additional test, used essentially in Theorem P. |
| F5b, fixed rank or bounded complexity | [P] Keep only uniform estimates such as (3). A finite cone computation alone cannot decide the point spectrum. |
| F6, component equivalences | [P] Detecting connectivity by a projection with one coordinate per component would already require the missing global information. Root restrictions omit it. |
| F7, termwise spectral bounds | [P] The propagation lower bound uses the vanishing of low walk powers and a norm tail. It gives no termwise cancellation claim at a single arithmetic target. |
| F8, entropy versus capacity | [P] The denominator-prime entropy is capped by the number of cells, and the expanding ternary polynomial system has dense periodic points. Digit drift cannot replace orbitwise information. |
| F9, blindness to integer lifts | [P] Fix any finite set of moduli. Take odd \(x>1\) with \(3x\equiv-1\) modulo the power of 2 required, and for the odd part choose \(x\) so \((2^j-3)x\equiv1\) there. This is possible with arbitrarily large \(j\) divisible by all relevant odd unit orders of 2, since \(2^j-3\equiv-2\) on the odd part. Take \(j\) also at least the binary precision. Then \(d'=(2^j-3)x>0\) agrees with 1 at all tested moduli but has the odd fixed point \(x\) after stripping powers of two. This control uses unrestricted lifts. |
| F10, loss of attachments | [P] The rooted comparison uses the stronger all-depth labeled-tree obstruction of Dossier #17 Theorem 17.14. It concerns rooted observables, without alleging equality of all unrooted spectra for those edits. |
| F-REC, repeated arithmetic records | [P] Modular conjugacies can give exactly the same record under relabeling. No product of independent tests is inferred from different offsets, primes or arithmetic clocks. |
| F-LOC, local limits | [P] Fixed-time averaged laws survive sparse edits, as proved above. Equality of weak limits cannot be upgraded to the absence of remote components. |
| F11-NF (extended here to all degrees \(n\ge3\)) | [P][C] Reject boundedness from the algebraic and full unramified package by Theorem S, with PID at degree three. Even requiring negative means at every place fails to give nonzero cycle uniqueness in either displayed monogenic example. Escape with that additional requirement is a separate question. |

### 15.4. Open gap ledger

1. [H] **Arithmetic.** Control long, highly biased blocks on a single integral orbit. In particular, prove or exclude escape from \(1\) in the untwisted pure cubic, and determine whether all-place mean contraction implies periodicity for the classified examples. Separation in Theorem S requires a different inequality. The ramified part of (1) also leaves a genuine range of exponents undecided.
2. [H] **Polynomial.** Determine polynomial escape or universal eventual periodicity in the critical binary and two expanding settings. The marker theorem establishes exponential cycle counts along a sequence. It gives neither density-one attraction nor a positive escape probability.
3. [H] **Spectral.** Classify additional point energies, especially outside the free band, simplify the computable set (3) if possible, and control the sum over moving rays for a global limiting velocity. Determine uniform delocalization at the exceptional modular sites and sharp averaged mixing rates after specifying the measurement. A proof for positive integers would still require an invariant sensitive to the exact attachment of every positive vertex under the fixed integer offset 1.

[P] The new positive results concern the auxiliary dynamical systems and operators. No estimate here supplies a new implication proving convergence of all positive integers in the frozen statement.

## 16. Reproduction and dependency notes

**[C] Stage-1 bundle components.**

| section | sources and outputs |
|---|---|
| Norms, local tests, cubics | `fields.py` → `fields.txt`, `nfarith.py` → `nfarith.txt`, `nfscan.c` → `nfscan.txt` |
| Quartic global test and dynamics | `quartic.sh`, `quartic.py` → `quartic.txt`, `qcount.sh`, `qcount.py` → `qcount.txt` |
| Polynomial constructions and censuses | `polyproof.py` → `polyproof.out`, `polycount.sh` → `polycount_summary.txt` and raw cycle and shard files |
| Tree bounds and walk | `bound.py` → `bound.txt`, `treecalc.sh` → `treecalc.tsv` |
| Modular spectrum | `modcert.sh` → `modcert_char.txt`, `modcert_gaps.txt`, `modcert_full.txt`, `modcert_exception.txt`, `modcert_split.txt`, `modcert_mix.txt` |
| Dynamics and controls | `gauntlet.py`, `detect.py`, `controls.py` → like-named text files |
| Pseudospectrum | `pseudo.py` → `pseudo0.txt` and `pseudo.txt` |

**Drivers.**
- They use only POSIX shell utilities, a GCC-compatible compiler with 128-bit integers, and Python 3 standard-library arithmetic.
- Every compiler invocation, compiled program and Python invocation is separately wrapped in `(ulimit -v 240000 && timeout 12s …)`.
- `verify.sh` checks the 20 recorded result digests. `replay.sh check` rebuilds the smaller calculations and checks the saved large tables. `replay.sh` regenerates every result, including all 74 quartic searches, the 36 ternary shards and the modular CRT and support certificates, and ends with the digest check.
- The checksums are for reproducibility; the mathematical tests are in the indicated programs.
- Every driver must resolve paths relative to its own directory (E2).

**[P] Single pseudospectral probe.** `pseudo.py` takes the following arguments, in order:
1. the kind: `p`, `a` or `t` (modular, two-arrow interval or shortcut interval);
2. the size, multiplier and offset;
3. the numerator and denominator of \(r\) (use `0 1` for the directed matrix alone);
4. the real and imaginary numerators and a common denominator for \(z\);
5. the numerator and denominator of \(\epsilon\).

It prints the determinant coefficients of (5) for the Gram matrix scaled by the **square** of the printed scale, together with the closed membership decision. For example, `pseudo.py p 23 3 1 0 1 0 1 1 1 6` tests \(p=23,\ z=i,\ \epsilon=1/6\) in the directed case and reports membership. Use small matrices for this direct trace implementation; the all-prime origin formula avoids a dense trace computation.

**[R] Source boundaries.**
- The two online inputs (Ni) and (Nam) are linked in the dependency map and at their uses in §§5 and 9. (Ni) is a benchmark only.
- (D14) is used only for the sign-blindness statement of §15.1, which is also proved independently there.
- (D19)/(D15) supply the shared machinery of Theorem 111.2.
- (D17) and (D18) are models and background for §§13 and 15.1.
- The arguments require neither an assumed classical cutoff nor a presumed inverse-tree growth exponent. In particular the operator answers are independent of whether the positive integers form one component.

## 17. Errata absorbed (Stage-2 referee)

- **E1** (repairable) *Mixed-signature quartics.* Stage 1 identified eight constant-\(-3\) quartic candidates of signature \((2,1)\) but never resolved them. Four pass the criterion, all with certified class number one (§3.5, Theorem 111.5′), so the quartic answer is 53 fields. The abstract and §3.3 now say so. Every Stage-1 statement was already restricted to "totally complex" and remains true.
- **E2** (repairable) *Replay paths.* The Stage-1 drivers changed into, and set their temporary directory to, a fixed absolute directory. The assembler wrote to an absolute output path, and the document check tested only one path prefix. A copied bundle would therefore execute in, and overwrite, the original. The public text now carries no paths. Drivers must resolve paths relative to themselves (§16).
- **E3** (repairable) *Meta-barrier provenance.* F-REC and F-LOC were used without a defining source. They are now defined in §15.3, with content from Dossier #12 Theorems 91.1 and 92.1 and usage in Dossier #21 §12. The extension of F11-NF from quadratic orders (Dossier #19 §11) to all degrees \(n\ge3\) is marked as new (Theorem 111.7, ledger). The catalogue sources are linked in (M).
- **E4** (repairable) *Rényi transfer dependency.* Theorem 111.2 is tagged [P, R]. Its shared machinery is attributed to Dossier #19 §4, with Dossier #15 Theorem 15.6 as base. The single new ramified ingredient, the subgroup-entropy bound \(\lceil J/e\rceil\log3\), is stated in §2. Dossier #19 §8.2 makes no ramified claim, so the ramified half of (1) rests on §2 alone. The undecided ramified range stays in the ledger.
- **E5** (repairable) *Non-public pointers.* Stage-1 pointers to internal reports and test numbers now resolve to public sources:
  - the earlier random branches → Dossier #18 §6, before (9);
  - the window method → Dossier #19 §4;
  - the all-depth labeled-tree obstruction and its "residue separation" → Dossier #17 Theorem 17.14, which separates by odd part mod 3;
  - the meta-barrier sources → the linked autopsies in (M);
  - the methodology and status filter now runs through Test 137 (Dossier #21) instead of stopping at Test 135.
- **M1** (minor) The Nam citation now gives the title *Functional Analysis II* (Winter 2020–2021) and the resolving URL, and notes the separability hypothesis.
- **M2** (minor) The Nichols citation now links the abstract page and the published version. It states the theorem's setting (divisor \(t\), offset \(+1\), \(\deg m\le2\)) and the empirical nature of the §2.2.2 remark.
- **M3** (minor) Dossier #14 Theorem 94.3: its scope (multiplier 3, \(\sigma=\pm1\), uncut) and its dependence on Katsura are stated.
- **M4** (minor) Theorem T: the Stage-2 sharpened enclosures are recorded as a remark after the certificate table. Bracket (2) is unchanged.
- **M5** (minor) §3.3: the "two cases with a different principal norm-two ideal" are identified, \((1,-2,2)\) and \((4,3,4)\).
- **M6** (minor) Absolute paths inside the text, in the replay commands and in the per-section driver references, are removed.
- **M7** (minor) Script names now appear only as bundle components (§16 and the [C] paragraphs).
- **M8** (minor) Theorem numbers 111.1–111.13 and 112.1–112.11 and section numbers are added. Theorem 111.5′ is the Stage-2 addition.
- **M9** (minor) The Stage-1 heading and internal wave labels are replaced by a link to the Stage-1 autopsy, and the title is aligned with the dossier file name.
- **M10** (minor) The reading convention moves into the Markers block, and the "Context checked" paragraph becomes the dependency map. §§16–18 are added.

## 18. Stage-2 verification record

**Replay.** The Stage-1 replay was run on a path-isolated copy of the bundle, with every job capped at 12 s and 240000 KiB.
- Digest check: 20/20.
- Quick replay: passed in 39 s.
- Full regeneration: passed in 326 s. It covered 74 quartic jobs, 36 ternary shards, the modular CRT and support stage and all tables, and reproduced all 20 digests.
- The single pseudospectral probe of §16 reports membership.

**Independent referee code** was written without reference to the Stage-1 sources.
- *Scale.* About 24 job groups, each at most 12 s and 240000 KiB. They make about \(1.1\cdot10^8\) elementary checks and about 1,350 table-entry comparisons, with **0 failures**.
- *Number fields* (PARI/GP).
  - Cubic enumeration: 19 disk candidates, and the rejected set equals the listed ten. The 9 kept fields have distinct discriminants and \(h=1\). The four rejected locals have \(h=2,5,3,2\).
  - Quartic \(+3\): 109 candidates, all of signature \((0,2)\); 74 local; exactly 49 with \(h=1\), and that list equals the table. The 3072 pair is non-isomorphic.
  - Quartic \(-3\): eight candidates, all of signature \((2,1)\), four passing (§3.5).
  - `bnfcertify` returns 1 on all 93 relevant fields.
  - Explicit fields: every stated identity, valuation, order, unit and real-root location for \(D_K=-244\), \(1384\) and \(-108\).
  - The higher-degree family for \(4\le n\le15\).
- *Field dynamics.*
  - The cubic census: 9 rows, all columns.
  - The field census: 7 rows, both offsets.
  - The 10,000-step table: 15 entries.
  - The twist table: 25 entries, and the \(10^{13}a\) bracket.
  - Theorem S margins: \(M=0.29947\), \(\arcsin(MD)=18.3^\circ\), no overlaps among disks with \(g\le60\).
  - The \(k=0\) contraction \(0.9145\) and drift \(0.17662\).
  - The three small norm-one units.
  - A Rényi sanity run (field \(-244\), \(a=2\), \(j\le7\)), consistent with (1) but not probative.
- *Polynomials.*
  - The reflection formula for \(D\le11\).
  - Period rigidity on 179 cycles; the unique width-\(\le2\) cycle.
  - Theorem P markers for \(3\le k\le8\) (36 words) and the \(M_k\) row.
  - The ternary primitive counts, and the census rows for \(n=2,6,18\) (bitsliced enumeration).
  - The ternary period theorem in degree \(<10\) and the count \(238328\).
  - Sharp runs at \(n=9\): 48 maximizers.
  - The binary cubic families for \(r\le256\).
  - All 36 entries of the binary census, over \(2^{21}\) starts per row.
- *Trees.*
  - Depth-26 sizes.
  - Norm and Lanczos table: 138 entries.
  - Return and distance table: 50 entries.
  - Exact upper certificates and independent lower witnesses (§9 remark).
  - The plus-tree zero mode to depth 33 (\(\|f\|^2=6.73\le7\)).
  - The quadratic-form table near \(\pm1\), re-derived symbolically.
  - A numerical test of (Q).
- *Modular walk.*
  - Gap floors and \(r\) at all 167 primes.
  - Exact Berlekamp–Massey over \(\mathbb F_{2^{61}-1}\) at every site of every prime. This confirms the ceiling, the 144/23 split, and full projector support except exactly the 13 listed sites at 23.
  - The \(-2\) eigenvector at 23.
  - The 509 pair.
  - The \(p=5\) mixing matrix.
  - The Szegedy arc table (18 entries).
  - Exact detection probabilities and cyclic dimensions.
  - The origin-threshold census (113/54) with all seven examples.
  - The pseudospectral probe table (64 entries).
- *Controls.*
  - The \(3x-1\), \(3x+5\), \(5x+1\) and carry-free witnesses.
  - The edited cycle \(5\leftrightarrow11\).
  - The rooted comparison: 23 edited sources up to \(10^5\), 0 descent violations.
  - The F9 example (\(x=8385877,\ j=120\)).
  - The Theorem H zero-mode count and pseudomode decay.

**Not independently re-run.** These rest on the passing replay:
- the quartic dynamics census (3,969 starts);
- the ternary \(n=54\) census row;
- marker rows \(k\ge9\);
- the internal root-enclosure arithmetic of the Stage-1 cubic and quartic searches, whose conclusions were confirmed independently by PARI/GP;
- the CRT reconstruction of the modular characteristic polynomials, whose conclusions were confirmed independently by exact Berlekamp–Massey and floating-point scans.
