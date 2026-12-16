# Stage-2 Certified Dossier #43 — First Descent on Arithmetic Sets and Obstructions to String Termination Proofs (Continents 153–154)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 122B and Cross-Model Hostile Referee Certification Wave 139; errata `E1–E4` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) **remains open**. Nothing here proves or disproves it.
>
> **External dependency map (`[R]`):**
> - **Published input (load-bearing only for §153.2):** W. D. Banks and I. E. Shparlinski, *Sums with the Möbius function twisted by characters with powerful moduli*, Trans. Amer. Math. Soc. 373 (2020) 249–272 (arXiv:1801.10276), Corollary 3.3. The statement was checked against the arXiv v1 text (p. 6).
> - **Classical input (load-bearing only for §153.3):** the Siegel–Walfisz theorem (Montgomery–Vaughan, *Multiplicative Number Theory I*, Corollary 11.21). Its constants are ineffective.
> - **Definitional input (§154.2 only):** Geser, Hofbauer and Waldmann, *Match-Bounded String Rewriting Systems*, NASA/CR-2003-212685, Definition 2 and Lemma 5 (printed p. 11).
> - **Repository inputs:** protocol and scope only ([`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md), [`docs/STATUS.md`](../../docs/STATUS.md)) and the failure-mode taxonomy cited at the end. None is conditional or externally flagged in the cited sections.
>
> **Stage-1 autopsy:** [`../autopsies/wave122b-c153-first-descent-analytic-nt-and-c154-string-rewriting.md`](../autopsies/wave122b-c153-first-descent-analytic-nt-and-c154-string-rewriting.md). Where its summary differs from this dossier, this dossier governs (`E3`).


**[P] Main results.** Arbitrary bounded observables of first descent are orthogonal to Möbius and Liouville with a stretched-exponential saving. The prime law doubles every odd-input mass. The square contribution to its prime race has a specific sign. For total times the even dilation has the opposite effect from cancellation. On the rewriting side we give a dimension-independent obstruction to a single nonnegative real matrix rank losing a fixed amount on each binary Collatz step. The proof uses ternary residue refinement, two Laurent coefficients and biased parity words. The unary obstruction needs only one matrix power.

**[H] Scope.** The asserted pole of the untrimmed first moment, its full Laurent constant and the exact meromorphic boundary of the general unshifted transforms are unresolved here. So are unrestricted higher-dimensional base-six matrix ranks and general relative proof strategies. No conclusion of global convergence or nonconvergence follows. The binary proof is a paper result. It was re-derived line by line in the Stage-2 audit, but it is neither kernel-verified nor externally peer reviewed.

**[R: project inputs]** The fixed target is the positive-integer hit of 1 in [`Collatz/Statement.lean`](../../Collatz/Statement.lean). The protocol is [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3 and the scope filter is [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2, through Test 177. In particular Test 148 already covers a *shifted* cylinder transform and records cancellation for the integer transform. We use no claimed boundary theorem from it. We separate the actual first representatives in the question and test exactly which information their omission loses. No earlier continent is proposed again as a global engine.

**[C] Reproducibility.** The Stage-1 bundle (`census.c`, `sim.c`, `matrix.c`, `controls.py`, `law.py`, `rewrite.py`, `check.py`, and data files `glides.tsv`, `hist.tsv`, `ladder.tsv`, `rules.tsv`) regenerates every numerical block below in under 4 s under a 240 MB memory cap and a 12 s timeout per job. A SHA-256 manifest covers code, exact data, manuscript sources and assembled text. The replay needs the manuscript beside the bundle and a path to the frozen statement (`E4`). Every block was also recomputed by independent Stage-2 code (see the Referee Certification Record). The statement digest is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. Zero Lean lines were written. [P] denotes an inline mathematical argument, [C] an exact finite check, [R] an identified input and [H] an unproved claim or limitation.

## Gate 0 and load-bearing gaps

[P] A least missed positive start h must stay at least h forever, since a smaller positive iterate would already hit 1. Conversely no descent from h>1 excludes a hit. Use T, compressing each odd raw step with its forced even successor. The two candidate implications concern this same witness.

1. **Analytic probe.** The witness contributes one unit to every no-drop count through X≥h. [H] The needed upper bound is o(1) for the count excluding 1, or another estimate below this single unit. [P] Probability decay in a period of length 2^k spends the available k bits once. Fixed-horizon laws and character cancellation still allow a missed singleton. A planted cycle or the sparse ray survives. The weighted first moment even omits infinite times.
2. **Rewrite probe.** A missed start gives an infinite valid reduction. [P] A global nonnegative rank losing at least one per sweep would bound any t sweeps by its initial value, beaten by t→∞. [H] Supply such a rank or an equivalent well-founded invariant sensitive to the exact integer dynamics. A local swap alone supplies no such rank. Controls with cycles or escape contradict universal descent. A no-go for a certificate format does not prove an infinite reduction.

[P] Neither proposed route has a winning margin using its available estimates. Stop both as global engines. The remaining work tests analytic statements and termination methods as permanent theory and negative results only.

### Five executable controls

[C] Each integer row gives multiplier, offset, chosen cycle vertex, period, odd steps and maximum. Zero in the multiplier column selects the polynomial control. Each map also realizes all 1024 parity words at depth ten. The `edits bits` line counts the offset-7 edits and the bit length after 512 steps of the sparse ray (control 5). The last four lines certify the rational periodic points.

```text
q d root period odd peak
3 1 1 2 1 2
3 -1 1 1 1 1
3 -1 5 3 2 10
3 -1 17 11 7 136
3 5 1 3 1 4
3 5 5 2 1 10
3 5 19 5 3 76
3 5 23 5 3 58
3 5 187 27 17 4162
3 5 347 27 17 5098
5 1 1 5 2 8
5 1 13 7 3 208
5 1 17 7 3 108
0 13 1 3 2 7
0 13 13 1 1 13
0 31 1 4 3 14
0 31 31 1 1 31
0 35 1 5 1 16
0 35 7 3 2 21
0 35 13 2 1 26
0 35 35 1 1 35
edits bits 245 303
1 -1
10 1
100 1/5
110 -5
```

[P] On integer controls the odd step is $(qx+d)/2$, and the even step is $x/2$. Composition on a word of length $S$ with $a$ ones forces $(2^S-q^a)x=dU$, where at a one in position $i$ we update $U\leftarrow qU+2^i$ starting from zero. The code checks this and $5\gcd(U,2^S-3^a)=2^S-3^a$ at 187.

1. [P] For $3x-1$ the positive cycles at 5 and 17 refute a pointwise deduction from common limiting first-descent laws. Changing the sign removes the positive additive correction. For fixed depth the main slope still determines descent at sufficiently large starts.
2. [P] For $3x+5$ even positivity and the same slopes survive, including the bounded-observable argument below. The cycle at 187 misses 1. The exact carry starts differ.
3. [P] For $5x+1$ the odd-count threshold is below half, so the contracting fair drift estimate fails. The cycles at 13 and 17 still test any proposed universal rank.
4. [P] With binary mask $d$ and variable $z$, replace the odd numerator by $(1+z)x+d$ over $\mathbb F_2[z]$ and divide by $z$. Even inputs divide directly. Toggling coefficient $j$ changes parity at time $j$ by the unit constant term, preserving the prefix bijection. The extra cycles rule out prefix bijectivity alone. The ordered integer multipliers and real logarithmic growth used below do not transfer.
5. [P] Starting at 7, choose 1 or 7 as the odd offset so $3x+d\equiv2\pmod4$, using 1 elsewhere. The next point is odd and exceeds $3x/2$. Thus the prescription is consistent, escapes and changes only $O(\log X)$ values below $X$. Separately changing just 5 and 11 to offset 7 gives the cycle $5,11,20,10$. Through fixed depth $k$, the first changed step can only occur at a preimage of a changed point below $O_k(X)$, with at most $2^k$ preimages at each depth under the unedited map. Fixed-depth densities survive. Even the quantitative argument below survives with an added $O(2^k(\log X+k)/X)$ error, since all pre-edit values are $O(2^k(X+1))$. The sparse rule lacks the fixed affine digit transducer.

[P] These are failures of global implications. A proof that certain orders cannot certify termination is consistent with both terminating and cycling controls.

## 153.1 • Where a first-descent transform is defined

[P] Write $C$ for the frozen raw map and $T$ for its shortcut. An odd step in $T$ represents two in $C$. The intermediate odd image $3n+1$ cannot be a first descent or a first hit of 1 before those of the shortcut path. We count first descent $\sigma$ on the shortcut and put $\sigma(1)=\infty$. For $a_j$ odd inputs in the first $j$ steps set
$$
 K=\inf\{j\ge1:3^{a_j}<2^j\},\quad
 \rho=\log_3 2,\quad \eta=H_2(\rho),\quad D=2^\eta.
$$
Here $H_2(t)=-t\log_2 t-(1-t)\log_2(1-t)$. The value of an empty infimum is infinity. The slope statistic has $K(1)=2$. Flipping bit $j$ after fixing the lower bits preserves the first $j$ parities and changes the $j$th iterate by an odd multiple of $3^{a_j}$. Thus length-$k$ words biject with residues mod $2^k$. Put $R_k=\{1\le r\le2^k:K(r)=k\}$, $N_k=|R_k|$, $p_k=N_k2^{-k}$ and $S_k=\Pr(K>k)$ under fair bits, $S_0=1$.

### Counting and the exception ledger

[P] The admissible exits have $\lceil\rho k\rceil>\lceil\rho(k-1)\rceil$ and end in zero with $a_k=\lfloor\rho k\rfloor$. On those levels $N_k\asymp D^k k^{-3/2}$ and at all positive levels $2^k S_k\asymp D^k k^{-3/2}$. Here is a proof. Tilt bits to success probability $\rho$ so $a_j-\rho j$ is a centered bounded walk. Survival on either side of a boundary starting at distance $t\ge0$ for $n$ steps costs at most $O((1+t)/\sqrt n)$. For $t<\sqrt n$, stop on leaving $[0,\sqrt n]$. The upper-exit probability is at most $(t+1)/\sqrt n$ by the first moment and bounded overshoot. The expected exit time is $O((t+1)\sqrt n)$ by the second moment minus variance times time. Both identities follow first for bounded stops and then by passage to the limit, since a sufficiently long run of identical steps forces exit in each independent block. Markov's inequality gives the claim.

[P] To end at height $t\ge0$ while surviving, the first third must survive, the reversed last third must stay below height $t$ in its partial sums, and the middle must realize a particular count. Its maximal atom is $O(n^{-1/2})$ by the binomial ratio and Stirling bounds. Independence gives $O((1+t)n^{-3/2})$. Each word at height $t$ has tilted probability $D^{-n}(\rho/(1-\rho))^t$. Summing proves the upper bound. For the lower bound take count $\lceil\rho n\rceil$. Each rotation class contains a surviving shift, obtained by starting at a minimum of the centered partial sums before the end. There are at most $n$ rotations, and the binomial coefficient is $\asymp D^n/\sqrt n$ by Stirling. Append zero at the next supported exit to get the exit lower bound. The single-bit case is immediate. Also $S_k\le(D/2)^k$ by replacing each surviving tilted word probability by $D^{-k}$. Thus $\sum p_k=1$, with no assertion about every positive integer.

[P] Always $K\le\sigma$. At a first slope exit $k$ with $a$ odd inputs,
$$
 T^k n=3^a2^{-k}(n+u),\qquad
 u=\sum_{i<k,\ i\ {\rm odd\ input}}2^i3^{-a_i-1}\le k/3 .
$$
This follows by adding the offset at each odd step, using all earlier slope inequalities. A mismatch forces $n(2^k-3^a)\le 3^a k/3$, hence $n\le k2^k/3$. Put $L=\lfloor\log_2(X/\log_2 X)\rfloor$ for large $X$. Through $L$, there are at most $O(\sum_{k\le L}(k+1)N_k)$ such starts. Above $L$, there are at most $(X+2^L)S_L$ survivors. Together
$$
 E(X)\ll X^\eta(\log X)^{1-\eta-3/2}=X^\eta(\log X)^{-\eta-1/2}.
$$
This also bounds actual infinite descents through $X$ by the same expression (use slope survivors for $K=\infty$). It counts starts, with no factor measuring the delay.

[P] The literal sum allowing $\infty$ is unsuitable. In $D_{\sigma,\mathrm{per}}$ take only finite $K$ and include 1. The actual $D_{\sigma,\mathrm{fin}}$ takes finite $\sigma$ on $n\ge2$. Here $E$ as a set denotes the starts $n\ge2$ where $K(n)\ne\sigma(n)$ and $E(X)$ its count through $X$. Their coefficientwise difference is $-2$ at 1 and on $E$ is $\sigma 1_{\sigma<\infty}-K$ with an omitted term interpreted as zero. This gives no absolute bound for the first moment from $E(X)$ alone. For $|z|\le1$ the analogous difference is holomorphic for $\Re s>\eta$, even absolutely convergent at $\eta$ by summing shells. For $|z|<1$ and $K=k$ at a mismatch one also gains $|z|^k$, with $n\le k2^k/3$. In particular the difference converges locally absolutely for $\Re s>\eta+\log_2|z|$ by the per-level count. The all-zero marking gives identically zero.

### Exact convergence tests versus meromorphic continuation

[P] For $s\ne1$ set
$$
 H_k(s)=2^{-ks}\sum_{r\in R_k}\zeta(s,1+r/2^k),\qquad
 L_k(s)=\sum_{r\in R_k}r^{-s}.
$$
For the two weight choices the series in the question have the following common form wherever absolutely justified,
$$
 D_{w,\mathrm{per}}(s)
 =\sum_{k\ge1}w_k 2^{-ks}\sum_{r\in R_k}\zeta(s,r/2^k)
 =\sum_{K(n)<\infty} w_{K(n)}n^{-s}.
$$
The last equality partitions each progression into its first member and all later periods, initially for $\Re s>1$ with absolute summability. The proposed Hurwitz block before weighting is exactly $H_k+L_k$. Every integer in the second part is a distinct first representative. For weights $w_k=k$ or $z^k$ write $H_w,L_w$ for the respective weighted sums. On compact sets the shifted zeta after removal of $1/(s-1)$ is bounded uniformly for $1\le a\le2$. For instance subtract the integral tail of $(x+a)^{-s}$ and integrate the periodic sawtooth remainder by parts repeatedly using its bounded periodic mean-zero primitives. After $m$ integrations the integrand is bounded on compact sets by a constant times $(x+a)^{-\Re s-1-m}$, giving continuation to any fixed left edge. The boundary terms are holomorphic except the initial integral $a^{1-s}/(s-1)$. This also gives analyticity in the positive shift by local complex neighborhoods.

[P] Consequently $H_w$ is meromorphic for $\Re s>\nu$, where $\nu=\eta$ for $k$ and $\nu=\eta+\log_2|z|$ for nonzero $z$. The only possible pole there is simple at 1 with residue $\sum w_k p_k$ when $\nu<1$. For $0<|z|\le1$ this residue is nonzero. The first term has magnitude $|z|/2$, the rest at most that much, with equality requiring the $k=2$ and $k=5$ phases both opposite to the first, which is impossible.

[P] Here are sharp absolute tests for the **individual unshifted Hurwitz summands** off the pole. For $0<|z|\le1$ the exact abscissa is $\nu$, with convergence also on the line. Indeed on a shell $2^l\le r<2^{l+1}$ the terms with $k>l$ number at most $2^l S_l$ since their lower $l$ bits survive. For $k=l$ the only possibility is $r=2^k$, which occurs only at 2. The resulting bound is summable even at equality. The shifted sum has the same upper test by the exit counts.

[P] For sharpness put $a=r/2^k$. A dyadic interval of width $2^{-m}$ contains at most $2^{k-m}S_{k-m}$ such points up to an endpoint, by fixing the high bits and counting the low ones. For fixed $m$, large supported $k\ge2m$ thus give proportion $O(D^{-m})$ per interval. Remove a small initial interval and then small neighborhoods of the finitely many zeros of $a\mapsto\zeta(s,a)$ on the remaining compact set. This function is not identically zero by the shift identity $\zeta(s,a)-\zeta(s,1+a)=a^{-s}$. The removed proportion can be made less than half. The remaining terms have absolute value bounded below before multiplication by $2^{-ks}$. This proves divergence below $\nu$ and, for the $k$ weight, at $\eta$ since supported levels have bounded gaps. The same lower argument works for the shifted zeta. It proves nothing about cancellation in continued sums.

[P] More generally let
$$
 W_l(w)=\sum_{2^l\le r<2^{l+1},\ r\in R_k\ {\rm for\ some}\ k}|w_k|,\qquad
 \omega(w)=\limsup_{l\to\infty} l^{-1}\log_2 W_l(w)
$$
with empty mass assigned log $-\infty$. This is the absolute abscissa of $L_w$, by the root test, with endpoint test $\sum_l2^{-l\omega}W_l<\infty$ when finite. One has $\omega\ge\nu$ by retaining a fixed fraction with $a$ bounded below on supported levels, in a bounded number of shells. Hence the individual Hurwitz abscissa is exactly $\omega$ in all cases. For $\omega>\nu$ use absolute convergence of the shifted part above $\nu$ to transfer divergence. This determines the abscissa even if $\omega=+\infty$. At $\omega=\nu$ use the preceding lower argument below the line. The endpoint for exponential weights is the shell test, while for the moment at $\omega=\eta$ it diverges. The original integer Dirichlet series has absolute abscissa $\max(1,\omega)$ by positivity of absolute coefficients and the even starts. For $|z|>1$ a finite $\omega$ is equivalent to $K(n)=O(\log(2n))$ on finite successes. Necessity follows from each first representative, sufficiency from a polynomial bound, and non-first representatives already satisfy the logarithmic bound.

[P] If $\omega$ is finite, continuation to $\Re s>\omega$ follows with only the indicated pole when $\omega<1$. For the moment weight $w_k=k$ the following are equivalent: (i) $\omega(k)<1$; (ii) $D_{\sigma,\mathrm{per}}$ has an initial half-plane of convergence and continues meromorphically to a half-plane $\Re s>\sigma_0$ with $\sigma_0<1$, holomorphic there except for a simple pole at 1 whose residue is exactly $\sum_k kp_k$, i.e. with the polar part of $H_k$. **[Erratum E2]** The residue condition cannot be dropped. With an arbitrary simple pole at 1, $L_k$ could itself have a pole at 1 with $\omega(k)=1$, and the Landau argument below gives no contradiction. For necessity subtract $H_k$ summed with weight $k$. A nonnegative Dirichlet series with finite real abscissa cannot extend holomorphically through that point. Indeed expand leftward from a nearby real point of convergence. All Taylor terms for a positive left displacement are nonnegative, and exchanging the sums would imply convergence past the abscissa if a disk crossed it. This also explains why an unspecified additional pole cannot simply be discarded.

[P] In particular for $z=1$ the full series equals $\zeta(s)-\sum_{K(n)=\infty} n^{-s}$ initially. If there are finitely many omitted starts it continues to the whole plane. If their exponent of convergence is $\eta$, the omitted series is finite on the real boundary by $S_l$ and singular there by positivity, hence nonmeromorphic there. This would give exact half-plane abscissa $\eta$, without implying a natural boundary. [H] Neither alternative is established. Even for $z=1$ the individual absolute test cannot decide this question. The general exact meromorphic abscissae, additional poles and natural boundaries remain open here.

### A test of what the periodic data can prove

[P] There is a deterministic model with exact halving, the very same parity-tree counts, and even the same weak slice limits whenever those exist, but **no** initial half-plane for its parity-slope moment. For $j=4,8,16,\ldots$ put $n_j=2^j-1$. The disjoint cylinders $x\equiv n_j\pmod{2^{j+1}}$ have prefix $1^j0$, since $T^j n_j=3^j-1$. In each choose a positive $m_j$ with that prefix, then at least $2^{j^2}$ further ones followed by enough zeros for a first slope drop. The finite parity bijection supplies it. On this cylinder XOR by $n_j\mathbin{\mathrm{xor}} m_j$, fixing other odd inputs. Extend by $U(2^a x)=2^a U(x)$ for odd $x$ and fix zero. The unchanged low bits defining each cylinder make $U$ an involutive isometry at all dyadic levels, permuting positive integers.

[P] The conjugate $U^{-1}TU$ halves evens. Its parity words from $n$ are the original ones from $U(n)$. Thus its parity-defined $K$ has identical counts but $K(n_j)\ge2^{j^2}$. This defeats the moment weight $w_k=k$ and every exponential weight $z^k$ with $|z|>1$, since no half-plane of convergence survives. **[Erratum E1]** It does *not* affect weights with $0<|z|\le1$, whose exact abscissa $\nu$ is determined by the counts alone and is therefore unchanged. To check weak slice stability, a fixed finite set of masks moves normalized odd residues by $o(1)$. For $k>j$ the fraction of exit words starting $1^j0$ is at most $1/(j-1)$, by moving the zero to each position from 3 through $j+1$ (one-based). These injections preserve strict survival there since $3^2>2^3$, and subsequent counts are unchanged. Sum over the dyadic tail of $j$. Larger masks fixing all $k$ bits have no effect. Even starts exit at once. This model changes the affine odd rule. It falsifies the inference from periodic data, not the desired analytic assertion about $T$.

### Certified constants and their exact scope

[P] For the shifted moment set $E=\sum k p_k$, $E_2=\sum k^2p_k$. The constant of $\zeta(s,1+x)$ at 1 is
$$
 \gamma-\sum_{m\ge1}x/(m(m+x))\in[\gamma-1,\gamma]\qquad(0\le x\le1)
$$
by termwise subtraction of the ordinary zeta, with the bound by telescoping at $x=1$. The ordinary constant is $\gamma=\lim(H_N-\log N)$ by subtracting the integral. Thus
$$
 (\gamma-1)E-(\ln2)E_2\le C_H\le\gamma E-(\ln2)E_2.
$$
Under $\omega(k)<1$ the **full** constant is $C_H+\sum_{k,r\in R_k}k/r$. The finite sum through $r<2^{19}$ gives a lower bound. [H] For an illustrative two-sided interval assume $K(n)\le32\log_2(2n)$ on all finite successes. [P] The omitted part is then at most $32\sum_{l\ge19}(l+2)S_l$. For $z=1$ the full constant unconditionally lies between $\gamma-\sum_{l\ge19} S_l$ and $\gamma$ once all smaller starts have been verified.

[C] In this block the first number after a label is a denominator, then the two numerators. The prefix row gives the inclusive cutoff, count of first representatives, their maximum time and number of mismatches for $n\ge2$. The mean rows refer to limiting distributions. `fullLowerPart` encloses the shifted constant plus just that prefix. Its upper endpoint is **not** an upper bound on the full moment constant. `conditional32` uses exactly the additional assumption above.

```text
rho 10000000000000 6309297535714 6309297535715
eta 10000000000000 9499555271883 9499555271884
mean 10000000000000 34926518521864 34926518521865
prime 10000000000000 59853037043728 59853037043729
sqfree 10000000000000 43235358029152 43235358029153
second 10000000000000 542107724601629 542107724601837
gamma 1000000 576727 577704
shiftConstant 1000000 -39054389 -35558325
prefix 524287 late 16742 max 173 mismatch 0
lateMass 1000000 24897357 24897358
z1Constant 1000000 173976 577704
conditional32 1000000 -14157031 468083779
fullLowerPart 1000000 -14157031 -10660967
```

[P] The check uses a Pascal recursion dropping entries below the first $a$ with $3^a>2^k$ at each depth, through 1400. Since $\eta<19/20$ and $(97/100)^{20}>1/2$, the remaining $p_k$ are bounded by $(97/100)^{k-1}$. Summing this geometric majorant and its first two moments bounds every displayed tail. Logs use $2\sum_{j\ge0}y^{2j+1}/(2j+1)$, $y=(x-1)/(x+1)$, bounding from power 101 by $2y^{101}/(101(1-y^2))$. The harmonic approximation at 1024 has error below $1/1024$ by integral comparison. The finite prefix sums floor each summand in units of $10^{-12}$ and add one unit per term for the upper end. No numerical zeta evaluation is used.

[P] In particular $D_{\sigma,\mathrm{per}}$ has the indicated residue **if** it has the specified simple-pole continuation. There is no unconditional two-sided enclosure for its finite part in this argument. Even the very precise rational mean interval measures a different quantity. The constant for $D_{1,\mathrm{per}}$ in the table concerns the unweighted count, not the derivative in the marking variable.

## 153.2 • Multiplicative weights

**[R: Banks and Shparlinski, [Sums with the Möbius function twisted by characters with powerful moduli](https://arxiv.org/pdf/1801.10276#page=6), Trans. Amer. Math. Soc. 373 (2020) 249–272; Corollary 3.3, arXiv v1 p. 6]** Put $L=\log X$, $H=L^{4/7}(\log L)^{-3/7}$. For odd residue classes and powers of two $q\le\exp(c_2L^{3/5}(\log L)^{-4/5})$ the maximum absolute Möbius sum is $\ll X\exp(-c_2 H)$ for some absolute $c_2>0$.

[P] **Uniform bounded-observable estimate.** For $a=\mu$ or $\lambda$,
$$
 \sup_{\|g\|_\infty\le1}\left|X^{-1}\sum_{n\le X}a(n)g(\sigma(n))\right|
 \ll \exp(-cH)
$$
for some absolute $c>0$, allowing arbitrary values at infinity and even $X$-dependent tests. In an odd class write $\lambda(n)=\sum_{h^2\mid n}\mu(n/h^2)$, verified on prime powers. Odd $h$ are invertible. Up to $h\le X^{1/4}$ apply the quoted bound at $X/h^2$ and sum $h^{-2}$. The rest cost $O(X^{3/4})$. Thus both estimates hold with an exponent constant $c_0>0$ for $q\le\exp(O(H))$, since the allowed log modulus divided by $H$ tends to infinity. For even inputs the observable is constant. Möbius on $2m$ is minus Möbius on odd $m$ and zero otherwise. For Liouville split into odd parts times $2^j$, applying the odd estimate through $2^j\le\sqrt X$ and bounding the remaining tail geometrically. Decrease $c_0$ if necessary.

[P] Truncate the slope test on odd starts to $K\le k$, setting it to zero thereafter. Its period $2^k$ costs at most $2^k\exp(-c_0 H)$ after normalization. The error is bounded by $(1+2^k/X)2^{-(1-\eta)k}+2E(X)/X+O(1/X)$. Take $k=\lfloor c_0 H/((2-\eta)\ln 2)\rfloor$. This gives any $c<c_0(1-\eta)/(2-\eta)$. At the smaller cutoff $2^k\asymp(\log X)^A$ the tail alone gives $O((\log X)^{-A(1-\eta)}(\log\log X)^{-3/2})$. These rates specify exponents, with no assertion of a numerical optimal constant.

### The exact dilation resonance

[P] Let $\tau$ on either clock mean first hit of a specified **odd** root, with weight zero on misses. For nonzero phase $z$ of modulus one let $O_a(Y,z)$ denote the sum of $a(m)z^{\tau(m)}$ on odd hits up to $Y$. Then
$$
 S_\lambda(X,z)=\sum_{j\ge0}(-z)^j O_\lambda(X/2^j,z),\qquad
 S_\mu(X,z)=O_\mu(X,z)-zO_\mu(X/2,z).
$$
Indeed every leading factor 2 costs one step on either clock, even on misses in the zero extension. Complete multiplicativity gives the first identity, and square factors kill the higher Möbius terms. At $z=-1$ both add, with $F(2n)=F(n)$ for Liouville. These identities also go backwards. The Liouville odd sum is $S_\lambda(X,z)+z S_\lambda(X/2,z)$, and the Möbius odd sum is $\sum_{j\ge0}z^j S_\mu(X/2^j,z)$. Thus for every $\alpha>0$, $O(X^\alpha)$ for either full sum is equivalent to the same bound for its odd sum, by a geometric series. Dilation alone forces no bias.

[C] The table gives the sums at one million, together with earlier checkpoints for the target. Columns are odd offset, cutoff, root, clock, hit count, the Liouville and Möbius sums at $-1$, then real and imaginary Liouville sums at $i$. Divide by the cutoff for the requested average, or by the hit count within a basin. Each clock stops at the first hit of the *chosen vertex*, not entry into its cycle. `census.out` includes both earlier checkpoints for every basin and the largest raw intermediate values. All starts were classified.

```text
d X root clock N lambdaSign muSign lambdaI_re lambdaI_im
1 10000 1 T 10000 -166 23 -26 -46
1 10000 1 C 10000 114 103 -110 52
1 100000 1 T 100000 -440 -116 118 34
1 100000 1 C 100000 52 144 -362 -30
1 1000000 1 T 1000000 -2730 -1544 -368 -436
1 1000000 1 C 1000000 798 926 576 762
-1 1000000 1 T 327679 -109 46 -465 -78
-1 1000000 1 C 327679 -2335 -1254 -546 51
-1 1000000 5 T 323351 -507 -135 429 492
-1 1000000 5 C 323351 -1969 -1159 496 335
-1 1000000 17 T 348970 176 267 -437 -149
-1 1000000 17 C 348970 -442 439 118 252
5 1000000 1 T 140991 913 655 -92 -203
5 1000000 1 C 140991 -149 -523 251 178
5 1000000 5 T 200000 492 -130 -51 45
5 1000000 5 C 200000 -254 -552 296 -154
5 1000000 19 T 496421 293 400 -103 -242
5 1000000 19 C 496421 2871 270 484 -77
5 1000000 23 T 92970 -648 -272 99 -133
5 1000000 23 C 92970 150 152 48 -22
5 1000000 187 T 32530 14 -12 -120 226
5 1000000 187 C 32530 -180 52 -13 -59
5 1000000 347 T 37088 246 81 89 -97
5 1000000 347 C 37088 -440 -163 38 76
```

[C] At a million the target shortcut sign sum is $-2730$, or $-2.730\sqrt X$, against $798$ on the raw clock. The shortcut fourth-root sum has squared modulus $368^2+436^2<X$. The minus map raw basin at 1 gives $-2335$ and the shifted raw basin at 19 gives $2871$. [H] This finite range does not distinguish an asymptotic root bound from a slowly varying excess or bias. The signs are sensitive to the clock and the target.

## 153.3 • Prime, squarefree and almost-prime laws

**[R: [Siegel–Walfisz theorem](https://mathworld.wolfram.com/Siegel-WalfiszTheorem.html), displayed formula for $\pi(x;q,a)$, citing Montgomery and Vaughan, Corollary 11.21; constants ineffective]** For fixed $A$, reduced classes modulo $q\le(\log x)^A$ have prime count $\operatorname{Li}(x)/\varphi(q)+O_A(x\exp(-c\sqrt{\log x}))$. Only fixed moduli are needed for the limits.

[P] For each fixed $k$, the slope residues differ from actual exits only at finitely many starts through that depth. Even starts exit at 1, so every $R_k$ for $k\ge2$ consists of odd classes. Thus the prime law has mass zero at 1 and $2p_k$ thereafter. In fact total variation from that law is $O_B((\log X)^{-B})$ for every fixed $B$. Use the period $2^k\asymp(\log X)^A$ for the truncated slope law. Sum the progression errors over all classes, charge the prime 2 separately, and bound the remaining probability by $2S_k$ plus the summed errors. The possible mismatches through $k$ lie below $k2^k$, negligible relative to $\pi(X)$. Take $A>B/(1-\eta)$.

[P] For squarefree starts, each odd residue mod $2^k$ has density $2^{-k}\sum_{h\ {\rm odd}}\mu(h)/h^2$ among all integers. Use $1_{\rm sf}(n)=\sum_{h^2\mid n}\mu(h)$, CRT, and an $O(\sqrt X)$ count error including the tail. Removing the factor $1-1/4$ from the full positive Euler product gives mass $4/(3\cdot2^k)$ per odd class among squarefrees. Thus mass $1/3$ is at 1 and $4p_k/3$ at each later time.

[P] Let $P_r$ mean exactly $r\ge1$ prime factors with multiplicity, fixed. We supply the counting argument to specify all dependencies. Put $L_2=\log\log X$. The reciprocal sum on $\Omega(m)=h$ up to $X$ is asymptotic to $L_2^h/h!$ for fixed $h\ge1$. Indeed $\sum_{p\le X}1/p=\log\log X+O(1)$ by partial summation of the quoted theorem. Expand the $h$th power, bounding the repeated-prime contribution for $h\ge2$ by $O_h((1+L_2)^{h-2})$ using $\sum p^{-2}<\infty$. Distinct tuples divide by $h!$. For a lower bound restrict every prime to $X^{1/h}$. Requiring odd $m$ leaves the same leading term by deleting 2. For $h=0$ the sum is one.

[P] Weight the count of $n$ by $\log n=\sum_{p^a\mid n,\ a\ge1}\log p$. Terms with $a\ge2$ cost $O(X)$ by convergence of $\sum_p\log p/(p(p-1))$ and are absent for $r=1$. For an odd target class mod a fixed power of two, the $a=1$ sum ranges over odd $m$ with $\Omega(m)=r-1$ and primes $p\le X/m$ in one reduced class. For $m\le\sqrt X$ the prime log-weight sum is uniformly $(1+o(1))X/(m\varphi(q))$ by partial summation. Larger $m$ contribute $o(X L_2^{r-1})$ by the reciprocal asymptotics at both cutoffs and the all-prime bound $\sum_{p\le y}\log p=O(y)$. Without a class restriction the same argument omits $\varphi(q)$ and the odd condition. Removing the log weight by partial summation gives total $\sim X L_2^{r-1}/((r-1)!\log X)$ and fraction $1/\varphi(q)$ in each odd class. In particular the even fraction vanishes. The prime law therefore holds for every fixed $r$, also for the at-most-$r$ convention by dominance of the top term.

[P] Each limiting law sums to one, so the finite-coordinate limits imply tightness, including the point at infinity. Their **distributional means** are $E$, $2E-1$ and $(4E-1)/3$ for ordinary, prime or fixed-almost-prime, and squarefree sampling respectively. [H] Convergence of the unbounded empirical means requires separate tail control. For example a single infinite value in a sample makes the literal mean infinite.

[P] **Prime-square contribution to the race.** For fixed $k\ge2$ let $a_k=2p_k$, let $\pi_k$ count primes by actual exit time, and let $J_k$ count prime powers by that time with weight $1/h$ on $p^h$. Use $J$ without the time restriction. Odd squares are 1 mod 4, precisely the odd slope class exiting at 2. For any fixed $k$ possible discrepancies are finite. Higher powers contribute $O(X^{1/3}\log X)$ by direct counting. Consequently
$$
 \pi_k-a_k\pi=J_k-a_k J+
 \tfrac12(a_k-1_{k=2})\pi(\sqrt X)+O_k(X^{1/3}\log X).
$$
This identifies a negative square correction at 2 and a positive one on later supported levels (coefficients $-1/4$, $1/16$, $1/16$, $3/128$ at $k=2,4,5,7$). **[Erratum E3]** The identity fixes the sign of this correction term only. It establishes no bias of the complete race. [H] The sign density of the complete race does not follow from this identity. At $10^6$ the prime $k=7$ scaled difference below is even negative.

[C] Below, the sample is $2\le n\le10^6$. For each of $\sigma,\tau_T,\tau_C$ the triple is sum, maximum and smallest maximizer. The second block gives the observed count, denominator of the sample, limiting fraction $a/b$ and $b\cdot\mathrm{count}-a\cdot\mathrm{sample}$. All bins are in `hist.tsv`.

```text
group N sumS maxS argS sumT maxT argT sumC maxC argC
all 999999 3484856 176 626331 87826478 329 837799 131434424 524 837799
prime 78498 468563 164 270271 7129624 272 875681 10708130 431 875681
sqfree 607925 2622815 176 626331 54915728 329 837799 82387477 524 837799
Omega2 210035 1044709 173 381727 19007149 329 837799 28529226 524 837799
```

```text
group k count total mass_num mass_den scaled_diff
all 2 249999 999999 1 4 -3
all 4 62500 999999 1 16 1
all 5 62500 999999 1 16 1
all 7 23439 999999 3 128 195
prime 2 39175 78498 1 2 -148
prime 4 9838 78498 1 8 206
prime 5 9827 78498 1 8 118
prime 7 3652 78498 3 64 -1766
sqfree 2 202635 607925 1 3 -20
sqfree 4 50666 607925 1 12 67
sqfree 5 50662 607925 1 12 19
sqfree 7 18992 607925 1 32 -181
Omega2 2 84407 210035 1 2 -41221
Omega2 4 21000 210035 1 8 -42035
Omega2 5 21042 210035 1 8 -41699
Omega2 7 7957 210035 3 64 -120857
```

[P] The census builds the smallest prime factors and uses $\lambda(pm)=-\lambda(m)$ and $\mu(pm)=-\mu(m)$ unless $p\mid m$, when it is zero. For each start it computes the raw odd image before dividing, adding both clocks, and reuses only earlier completed paths at strictly smaller labels. On the target that first reuse is exactly the first descent. Overflow and unresolved-path guards are checked. The phase sums are independently reassembled by odd parts using the displayed identities.

## 154.1 • Three string systems and their domains

[P] These are original systems using the allowed self-contained unary alternative. $Z$ here names that alternative, with no attribution of its rules to Zantema. Each rule is a literal substring replacement. $L,R$ delimit an idle word, $I$ locks the left end, and $b$ travels back. We use $\ell_B$ for ordinary base-$B$ digit length. The halting string is $L1R$ or $LaR$ in unary. We prove deletion-minimality for the specified protocols. [H] No absolute minimum over all alphabets, representations or simulators is claimed.

### Unary $Z$

[P] The eight rules on $La^nR$ are
```
Laa → Iah      haa → ah        hR → bR       haR → taaR
 ab → ba        at → taaa      Ib → L         It → L
```
The right-moving $h$ has written one $a$ per consumed pair. With $m=\lfloor n/2\rfloor$, exactly $m$ pair rules fire, counting launch. Even input returns $m$ symbols unchanged. For odd input the unmatched symbol supplies two output symbols and the $t$ return triples the $m$ written ones, giving $3m+2$. Closing and unlocking each cost one, for a total $2m+2$.

### Positional systems $R_B$, $B=2,6$

[P] Write $[n]_B$ **low digit first**, with no high zero and $[0]_B$ empty. Valid strings are $L[n]_BR$ for $n\ge1$. Set $h=B/2$. State $c_{m,i}$ has $m=h$ or $3h$, $0\le i<m$. The following schemes specify every rule. Letters $d,e$ in the schemes denote individual digits.

* [P] For $d\ne1$ launch $Ld\to I c_{m,i}$, with $(m,i)=(h,d/2)$ if even and $(3h,(3d+1)/2)$ if odd. For 1 use $L1e\to I c_{3h,2}e$ for each digit $e$. This lookahead protects the halt.
* [P] For each state and digit use $c_{m,i}e\to f c_{m,j}$ where $me+i=Bj+f$, $0\le f<B$. Close with $c_{m,i}R\to[i]_B bR$, except for $(3h,0)$ where there is no rule.
* [P] Return by $d b\to b d$ and $I b\to L$.

[P] After removing $d$ from $n=d+By$, the desired value is $my+i$. Each transition writes precisely its next digit and leaves the same expression in the remaining high part with the new carry. The bound $me+i\le mB-1$ proves closure. For odd inputs with another digit the final high nonzero digit forces carry at least one. A single odd digit greater than one also has nonzero carry. For even inputs the last high digit produces a positive value, so a zero final carry requires no extra high digit. This proves canonical output and the safety of omitting one close. There are $(2B-1)+2B^2+(2B-1)+B+1=2B^2+5B-1$ rules. In `rules.tsv` the states are letters beginning at `j`, in increasing $i$ within each of the two successive $m$ blocks.

[P] At every valid nonterminal stage exactly one redex exists, since the token has a single direction and no idle marker is present during a sweep. Each macrostep costs $\ell_B(n)+\ell_B(Tn)+2$ rules, counting launch, $\ell_B(n)-1$ transitions, close, one return per output digit and reset. Thus, writing $n_j=T^j n$ and $t=\tau_T(n)$, the requested costs for finite hits are
$$
 d_Z(n)=\sum_{j<t}(2\lfloor n_j/2\rfloor+2),\qquad
 d_B(n)=\sum_{j<t}(\ell_B(n_j)+\ell_B(n_{j+1})+2).
$$
Starts with no hit have infinite cost in the sense of nontermination. These are start-specific costs. The conventional worst-case complexity over all words of bounded length is a different function. On $2^l$, unary cost is $2^{l+1}-2+2l$ and binary cost $l^2+4l$ by summation. This is exponential versus quadratic in the common bit parameter, with different initial representation sizes.

### Arbitrary strings

[P] **For each of the three systems, all-string termination is equivalent to valid termination, hence to the frozen conjecture.** Markers $L,I,R$ keep their order and positions relative to the cells of nonmarkers they separate. Each serves only one side. A right-moving token can turn exactly once at $R$, a left-moving one can disappear only at $I$, and tokens cannot pass one another. A launch places a new right-moving token first and locks the marker. It cannot unlock until that token makes a complete round trip. Any other tokens already in the cell block such a trip because they cannot disappear past it. In a cell with finitely many launches there are only finitely many token lifetimes. Each motion consumes a digit from the remaining side and writes behind. More explicitly, a digit lineage never crosses the same directed pass twice, as a token moves past its descendants and cannot reverse except by starting a new pass at the endpoint. Even the unary rules branch at most threefold per pass. Finitely many passes therefore give finitely many digit descendants and moves. Thus an infinite reduction requires infinitely many completed launches in one cell bounded by a left marker and $R$, with digits alone between them at those launches.

[P] In unary that already gives a positive input. In a radix cell an all-zero word shortens by one digit per sweep to the empty stuck word. For a positive numeral of length $l$ padded by at least one high zero, a completed sweep has length $\max(l-1,\ell_B(Tn))$. This follows from writing $l-1$ digits and the residual carry. A missing odd close can only stop the computation. Thus either the length shrinks or the result is canonical. An infinite reduction reaches a canonical positive cell, proving the assertion. The same reasoning applied to a repeating finite loop implies a genuine nontrivial positive cycle, and such a cycle gives a loop. There is no independent malformed-loop obstruction in these encodings. [H] Existence of a loop or of an infinite reduction is not decided.

[C] `rewrite.py` constructs the induced graph on all strings of length at most four by placing every rule in every fitting context. It topologically deletes vertices, omitting isolated vertices from the working graph. The last column is the number left among incident vertices. Literal one-step tests cover all retained rules on unary starts through 49 and positional starts through 1000, with per-sweep match heights also checked. Since each of those valid computations has a unique redex at each stage, deleting any retained rule breaks that simulation.

```text
radix rules alphabet words<=4 incident edges Kahn_residue
1 8 7 2801 1049 680 0
rule coverage 1 8 8 -
2 17 10 11111 6142 4237 0
rule coverage 2 17 17 -
6 101 22 245411 167147 127833 0
rule coverage 6 101 101 -
```

[C] `sim.c` represents the tape by the processed and unprocessed sides of the head, using run lengths for unary. It checks each distinct edge against a raw odd step followed by its forced division or a single even step. The table shows exact costs and the maximum shortcut vertex. `glides.tsv` contains every start through 10000. `check.py` independently unfolds their raw paths and verifies every sum.

```text
n tauT tauC maxT unary binary base6
1 0 0 1 0 0 0
2 1 1 2 4 5 4
3 5 7 8 30 37 22
27 70 111 4616 40714 1282 627
703 108 170 125252 1776836 2831 1285
9663 118 184 13557212 102371704 3657 1631
10000 23 29 10000 22324 359 177
distinct 15870 visits 567644 costs 2584504800 11259199 5396935
```

## 154.2 • What pumping does and does not exclude

[P] The all-one binary step has $m=3$, $i=2$, so $3\cdot1+2=5$ gives $c_{3,2}1\to1c_{3,2}$. On $2^{N+1}-1$ the output is $3\cdot2^N-1$ with low word $1^N01$. The swap changes the string and moves the token. It is strictly oriented even by $c(x)=2x$, $1(x)=x+1$. The rational $-1/3$ maps to zero, not to a two-cycle. The control block gives the actual fixed points for the four periodic words, using parity of a rational with odd denominator. A periodic input in a completion need not be a finite loop.

[P] **Simplification orders.** In low-first order the binary step $3\to5$ inserts a zero into $11$. In base six the 26-step path $27\to167$ changes $34$ to $534$. Unary $3\to5$ inserts two letters. A strict context-compatible order with the subterm property on unary terms makes a proper supersequence larger by successive insertions. Thus no such order or compatible weak simplification order with strict payment on the path can orient it downwards. This covers direct KBO with admissible weights (a zero-weight unary symbol must be maximal), LPO and RPO by their subterm clauses, and expansive interpretations. For strictly increasing unary maps of $\mathbb N$ into itself, $f(x)\ge x$ by induction. For real interpretations preserving a fixed gap $\delta$, $f(k\delta)\ge k\delta$, so a nonnegative-coefficient polynomial cannot be constant, must have slope at least one if linear, and dominates the identity for all sufficiently large arguments if nonlinear. Test a sufficiently large argument for the finite path. This excludes ordinary direct scalar polynomial interpretations. Matrices with every digit linear part entrywise at least the identity are likewise excluded. A single protected coordinate need not imply such expansiveness.

[P] **General orders.** An arbitrary well-founded context-closed strict order compatible with the rules exists exactly in the terminating case. Necessity follows by descent. For sufficiency take the transitive rewrite relation itself, which is strict and well-founded in that case and is closed under both contexts. Its definition need not be an effective comparison algorithm. Thus a blanket impossibility for this order class would disprove convergence for the systems just defined.

[P] **Match heights and RFC.** Use the convention that every output letter receives one plus the minimum redex height, initially zero. Every full sweep touches all input symbols including both markers, so the global minimum increases by at least one per sweep. Starts $2^j-1$ have $j$ initial odd steps for $j\ge2$, since their successive values are $3^i2^{j-i}-1$. They give unbounded match heights. The same is true on right-hand sides of forward closures. Start from the right side of a launch and continue extending at the right edge as a token consumes new digits, then supply the final $R$ and return. For the guarded launch first consume the retained lookahead internally. For unary supply pairs then the last unmatched symbol and $R$ together when necessary. Hence the idle word after the first step belongs to RFC and still has $j-1$ such sweeps. This excludes match-boundedness on RFC and also the stronger marker-based RFC criterion, since a reachable word with nonnegative heights dominates starting that word from zero.

**[R: Geser, Hofbauer and Waldmann, [Match-Bounded String Rewriting Systems](https://ntrs.nasa.gov/api/citations/20040046918/downloads/20040046918.pdf#page=15), NASA/CR-2003-212685, Definition 2 and Lemma 5, printed p. 11]** The closure used here contains rule right sides, their ordinary descendants, and extensions replacing a nonempty proper left-side prefix at the right edge by the whole corresponding right side.

[P] **Unary matrices.** For a nonnegative affine matrix rank homogenize to obtain $f(n)=uA^n v$. Let $D$ be the least common multiple of $1,\ldots,\dim A$. In $A^D$ each vertex on a cycle has a positive self-edge by repeating a simple cycle. Thus each cyclic irreducible block is primitive, since connecting paths can be padded to every sufficiently large length. For $f(Dt-1)=uA^{D-1}(A^D)^{t-1}v$, the supported-block resolvent argument in the binary proof gives eventual zero or $c t^a r^t(1+o(1))$, $c,r>0$, $a$ a nonnegative integer. Indeed on a primitive stochastic block a positive power strictly reduces the range of a nonconstant real vector, so constants are the only peripheral mode. The maximal supported radius gives the only dominant pole and partial fractions give the formula. The sequence thus converges if bounded and otherwise its value at $3t$ eventually exceeds that at $2t$. But $T(2Dt-1)=3Dt-1$, contradicting a fixed gap in either case. Even a single strict odd-sweep rule suffices for large $t$. If only an even-specific rule pays, bounded rank on this subsequence is impossible as well. Every infinite path has infinitely many evens since the run of odd steps exhausts the power of two dividing $n+1$. Finite hits require at least $\log_2 n$ even steps since odds increase. Thus the weak odd inequality forces boundedness precisely where the even payments require unboundedness. Every unary rule falls under one of these cases.

## A binary obstruction for nonnegative matrices

**[P] Proposition (single scalar rank; Stage-2 certified paper proof).** Let $w(n)$ be the ordinary most-significant-first binary word, without leading zeros. No finite nonnegative real vectors and matrices give
$$
 f(n)=u M_{w(n)} v,\qquad f(n)\ge f(Tn)+\delta\quad(n>1),\qquad \delta>0.
$$
Here $M_w$ denotes a product in reading order. More generally the proof needs only weak decrease and a mean at least $c l$ on all sufficiently large length-$l$ shells for $F$ defined below. The displayed strict inequality suffices even if imposed only for $3\nmid n$. Throughout this proof “unit” means an integer prime to three. It uses the mismatch between binary and ternary place values. This is an unformalized paper proof, re-derived line by line in the Stage-2 audit.

### 1. Remove exponential growth

[P] Suppose there is such a rank. Use the product automaton with the unit test modulo three to represent $F(n)=1_{3\nmid n} f(n)$, adjusting the vectors and matrices. All forward iterates of a unit are units. The inequality would force a hit by nonnegativity, and $Tn\ge n/2$ gives $F(n)\ge\delta\log_2 n$ on units. For each positive integer $p$, tensor the representation to compute $F^p$. Write $\ell(n)=|w(n)|$ and $M(t)=\sum F(n)^p t^{\ell(n)}$. Its radius $R$ is positive and at most $1/2$. Indeed finite matrices give at most exponential growth and units already give the upper bound for the radius.

[P] Keep the first bit 1 separate. In the directed graph of positive entries of the sum of the two matrices, trim states not on accepting paths. The series is a finite sum over chains of strongly connected components, with within-component factors $(I-tS)^{-1}$ for the corresponding diagonal blocks $S$ of the sum, and single-edge factors between components. By the Perron theorem for an irreducible nonnegative matrix, a critical block (spectral radius $1/R$) has a simple pole with positive rank-one leading matrix. The radius is set by the largest supported spectral radius, and the pole order is the maximum number of critical components on a path, since all contributing leading products are positive. Fix such a chain and a particular positive prefix of value $x>0$ ending at the entry state of its first critical block. It retains a positive limiting fraction of $M(t)$ as $t\uparrow R$, by the same pole count.

[P] A nonempty closed walk there acts on the growing integer by $g(y)=2^h y+b$, $b\ge0$. Its return preserves the tracked residue of $x$ modulo three, so $3\mid g(x)-x$. Repeat twice if needed so $2^h\equiv1\pmod3$. For $a=v_3(g(x)-x)\ge1$,
$$
 v_3(g^r(x)-x)=a+v_3(r).
$$
Indeed the geometric sum has this latter valuation $v_3(r)$ by reducing modulo three for a unit exponent and factoring each cubing step, whose factor $1+u+u^2$ has valuation one for $u\equiv1\pmod3$. Thus the loop orbit fills the coset of $x$ modulo $3^a$ in every refinement $3^k$, $k\ge a$.

[P] Lift the critical block to residues mod $3^k$. Every digit acts by a permutation. The part reachable from the fixed entry is irreducible, since a return path closes in the base and a power of that closed walk restores the entry residue. Fibers have equal size by injections both ways and all edge maps are bijections of fibers. They are unions of complete cosets mod $3^a$, by inserting the loop before any path. Both Perron vectors lift by repetition over the fibers. Consequently the normalized leading exit weight is uniform within each fiber, hence uniform among higher refinements. This remains true down the rest of the chain. To see this even through further critical blocks, the subspace of row distributions uniform among refinements is invariant under every edge. An error with one fewer pole at the first block cannot regain that pole since the downstream path weights summed over all residues are unchanged.

[P] Append a bounded number of zero bits to move a unit class mod $3^a$ to $-1$. This is possible since 2 has order $2\cdot3^{a-1}$ there by the same geometric-sum calculation. Doubling cannot reduce the rank, and both the multiplicity and the length penalty are bounded independently of $j$. The preceding positive fraction thus gives a lower limiting fraction $c_p3^{-j}$ of the total weight at $m\equiv-1\pmod{3^{j+1}}$ for every $j\ge a$. Here and below such a lower fraction means at least that amount. Each such $m$ has the distinct unit preimage
$$
 n=2^j(m+1)/3^j-1
$$
by $j$ odd steps, with $n>1$ and $\ell(n)\le\ell(m)-j\log_2(3/2)+1$ (use $m+1\le2^{\ell(m)}$). Comparing Abel weights gives $1\ge c_p3^{-j}R^{1-j\log_2(3/2)}$. Hence $R\ge3^{-1/\log_2(3/2)}$ for every $p$. If even a subsequence had $F(n)\ge(1+\epsilon)^{\ell(n)}$, a high tensor power would contradict this conclusion.

[P] Return to $F$ and trim after its initial 1. In every expression $u M_{w(q)}$, first use the row $u M_1$ restricted to the retained states and then apply the remaining digit matrices. All within-component digit products are uniformly bounded. Otherwise some entry followed by a fixed positive return path would produce a diagonal entry greater than one, giving exponential growth by repetition between supported entrance and exit paths. Summing over the finitely many component chains and polynomially many cut positions gives polynomial growth of all products in word length.

### 2. Two Laurent coefficients and ternary refinement

[P] For clarity, the finite Perron facts just used follow by taking $t\uparrow1/r$ for a cyclic irreducible block of spectral radius $r>0$. The vector $(I-tS)^{-1}\mathbf1$ diverges in norm by comparison with the absolute value of an eigenvector of eigenvalue of modulus $r$. A normalized limit is a nonnegative $r$-eigenvector, strictly positive by irreducibility. Apply this also to the transpose. Diagonal conjugation after scaling makes the matrix stochastic. The maximum principle makes its fixed space one-dimensional and bounded powers preclude a Jordan block there. These facts give the claimed resolvent pole.

[P] Now call a component critical if its block of $P=(M_0+M_1)/2$ has spectral radius one. All radii are at most one by the polynomial bound. Form the row
$$
 U(t)=\sum_{q\ge1}u M_{w(q)}q^{-1-t}.
$$
It has a Laurent expansion at zero. In detail, at length $l$, factor the weight as $2^{-l(1+t)}(q/2^l)^{-1-t}$. Expand the last factor by telescoping its values on initial binary truncations of lengths $1,\ldots,l$. The first term is bounded, the increments are $O(2^{-i})$ at truncation length $i$ locally uniformly near zero. Summing free suffixes gives a common right factor $(I-2^{-t}P)^{-1}$, with a holomorphic left row since the prefix products grow polynomially. On the positive real axis, the weight is comparable to $2^{-l(1+t)}$. Thus the order of each entry is at most the largest critical count on paths to that state, and the scalar $U(t)v$ has order exactly the largest critical count $d+1$ on a supported path, by the positive chain argument. The unit lower bound (or the stated mean condition) forces $d\ge1$. Write
$$
 U(t)=t^{-d-1}U+t^{-d}V+O(t^{1-d}).
$$
Then $Uv>0$, $UP=U$ and $VP=V+(\ln2)U$, by multiplying by the common denominator on the right.

[P] **Finite refinement lemma.** There exists $A\ge1$ such that for every fixed $a\ge A$, the polar part of
$$
 3^a\sum_{n\equiv b\ (3^a)} F(n)n^{-1-t}
$$
depends only on $b\bmod3^A$. To prove it, in every critical component choose two distinct closed words of equal length at one vertex. Such words exist because the total weight back at that vertex over lengths has a pole for the averaged matrix, whereas one word per length would give a summable $O(2^{-l})$. The two affine permutations on residues have a quotient which is a nonzero translation by the difference of their digit values. Choose $A$ larger than its 3-valuation for every component. In each irreducible lift the fibers are then unions of whole classes mod $3^A$ by the translation and path transport. On the subspace of row weights summing to zero within every such class at each state, the lifted average has no eigenvalue one. Indeed every residue permutation preserves this subspace, and the complementary subspace of uniform refinements. Within a critical component the lift splits into irreducible components by the return-path argument and each left fixed vector is uniform on its fibers. Subcritical lifts still have radius below one by summing over residues. The block triangular resolvent on the zero-sum subspace is therefore holomorphic at zero. Applying the same initial-truncation expansion to the lift proves the lemma. No uniform estimate as $a\to\infty$ is required.

[P] Write $C_b,B_b$ for the leading and second coefficients at powers $-d-1,-d$ in the normalized series of a unit class mod $3^A$. They are finite, $C_b\ge0$, and some $C_b>0$. For a fixed length $k$, take the $k$ low input bits $r$ (zero-padded, read MSB first), a unit input class $b$, and the resulting parity word. Let $s$ count odd steps, $m=T^k n=\alpha n+\beta$, $\alpha=3^s/2^k$. The output class $b'$ modulo $3^A$ is obtained by the prescribed parity maps from $b$. The progression of $n$ with these two conditions maps bijectively, up to a finite initial segment, onto one progression of step $3^{A+s}$. For $n>2^k$ no early 1 intervenes. In normalized sums the output side therefore has coefficients
$$
 C_{b'},\qquad B_{b'}+(\log\alpha)C_{b'}.
$$
Indeed $2^k3^A\alpha^{1+t}=3^{A+s}\alpha^t$ and the additive shift gives a holomorphic error by the polynomial bound. The input sums also have Laurent expansions by splitting off the fixed suffix and lifting the prefix modulo $3^A$.

[P] The input leading coefficient is at least $C_{b'}$, and in fact equal. Average uniformly over $r$ and in a stationary law on unit classes for the fair parity chain. The chain is irreducible by repeated even moves, so the stationary law has full support (average iterates of any starting distribution and use irreducibility). The parity word is fair for each fixed starting class by the dyadic bijection and CRT. The averaged leading coefficients on both sides are identical by stationarity. Thus every individual leading inequality is equality. This step is essential before comparing second coefficients.

[P] Average those second inequalities over unit classes with weight $3^{-A}$ each. For the input use $n=2^k q+[r]_2$ and replace the weight by $(2^k q)^{-1-t}$ with a holomorphic error for $q\ge1$. Since $F$ vanishes on nonunits this yields
$$
 V M_r v-k(\ln 2) U M_r v
 \ \ge\ 3^{-A}\sum_{b\ {\rm unit}} \big[B_{b'}+(s\ln3-k\ln2) C_{b'}\big]. \tag{B}
$$

### 3. A biased input with fair interior windows

[P] Set $k=5j$. Generate the first $j$ parity bits fairly, followed by $4j$ independent parity bits with odd probability $9/10$. Invert to the low binary word $r$. Its last $j$ letters in reading order are exactly fair. Every prescribed bit has conditional probability at least $1/10$ given the earlier generated lower bits, by the two possible lifts. At a uniformly chosen cut the surrounding fixed binary window tends to fair independent bits. Here is the detail for the biased part.

[P] Take $K$ consecutive bits ending at the high edge of that window. Given earlier parity bits with odd count $s_0$, this chunk as an integer mod $2^K$ is $a+3^{-s_0}Y$, with $a$ fixed and $Y$ the independent inverse biased parity word of length $K$. This follows from the affine formula on the preceding cylinder. For fixed $K$, $s_0$ modulo the order of 3 tends to uniform as the preceding length grows, since each nontrivial Fourier coefficient of the Bernoulli sum decays geometrically. For a fixed nonzero frequency $h$ and $K>v_2(h)+3$, the orbit of $h3^{-s_0}$ has size at least $2^{K-v_2(h)-3}$ by repeated squaring of $9=1+8$. With the probability Fourier transform, orthogonality thus bounds the limiting mean squared conditional Fourier magnitude by
$$
 2^{3+v_2(h)}((9/10)^2+(1/10)^2)^K .
$$
The phase from $a$ has absolute value one. Let $K$ grow after taking the preceding-length limit. Equivalently, the real fraction formed from bits downwards from the high edge differs from the $K$-bit fraction by at most $2^{-K}$. Its limiting nonzero fixed Fourier coefficients vanish. Trigonometric approximation on the circle then gives uniform interval probabilities, hence the fixed top bits are fair. Cuts within bounded distance of the joins have vanishing proportion.

### 4. Why normal windows suffice for these two coefficients

[P] We give the averaging argument explicitly since individual matrices need not mix. Partition states by the maximum number of critical components still visitable on a path to acceptance, counting the present component. The row $U$ is supported at levels at most one, $V$ at levels at most two, by concatenation of supported paths in the pole count. These levels can only decrease. Use the two blocks $H$ (level two) and $J$ (levels zero and one). On their union write
$$
 M_e=\begin{pmatrix} A_e&D_e\\0&B_e\end{pmatrix}.
$$
Each diagonal family has at most one critical component on any path within it. Write $\bar A,\bar B$ for their fair averages. Then $V_H\bar A=V_H$ and $U_J\bar B=U_J$.

[P] For either diagonal family, every fixed finite moment of the norm of a product on any consecutive interval is bounded uniformly in its length, under the word laws above or fair digits. To verify this, within a subcritical component use the equivalent norm $\|x\|'=\sup_w\|M_w x\|$ for its restricted products, including the empty word. Each letter is nonexpanding and some fixed word contracts by a factor below one, since the nonnegative average products tend to zero. In disjoint trials of that word from low to high bits its conditional probability is bounded below. Iterated conditioning gives exponential decay of every positive norm moment there. In a critical component the products are uniformly bounded. Expand along component chains, apply Hölder to the finitely many segment factors, then the triangle inequality in $L^p$ for $p\ge1$. Summing the exponentially decreasing bounds over subcritical lengths costs a constant, since at most one remaining length is then free and it is determined by total length. This proves the assertion including intervals meeting a join.

[P] For either family $G$, and any left fixed row $a$ of its fair average, $aG_w$ under fair digits is an $L^2$-bounded reverse-reading martingale when new letters are prepended. It is Cauchy in $L^2$ by orthogonality of increments. In particular for every fixed word $b$,
$$
 \mathbb E_{w\ {\rm fair}, |w|=K}\|(aG_b-a)G_w\|^2\longrightarrow0.
$$
Conditioning on those extra letters costs at most $2^{|b|}$. Choose a finite basis of the span of the rows $aG_b-a$ from this very set. For an arbitrary preceding segment $b$, its coordinates in that basis have bounded second moments by the preceding paragraph. Cauchy–Schwarz therefore allows replacing $aG_{bw}$ by $aG_w$ in mean when the last $K$ digits become fair, first passing to the long-word limit then $K\to\infty$. No independence from $b$ is needed. Uniform higher moments upgrade the mean error to an $L^2$ error by interpolation. This applies both to a uniformly located cut and to a suffix ending with the fair low pad. In particular
$$
 \mathbb E\,U M_r v=Uv+o(1).
$$

[P] Expand $V M_r v$ at the transition from $H$ to $J$. The contributions without this transition are $O(1)$ in mean. Divide the remaining sum by $k$, equivalently choose a uniform letter and index it 0. The summand is
$$
 X D_{e_0} Y_1,\qquad X=V_H A_{\rm preceding},\quad Y_i=B_{e_i}\cdots B_{e_{\rm last}}v_J .
$$
The preceding approximation replaces $X$ by $V_H A_{e_{-K}}\cdots A_{e_{-1}}$ with vanishing limiting mean error in the summand. We justify precisely the possible dependence of $Y_1$ on these letters.

[P] Along a subsequence take a joint local limit of the digit sequence and the suffix vectors at all integer distances from the cut. Such limits exist by the uniform moment bounds, finite-dimensional tightness and diagonal extraction. One may pad outside the word with zeros, since any fixed distance reaches an endpoint with probability tending to zero. The limit is stationary by uniform choice of cut, its digits are iid fair by §3, and $Y_i=B_{e_i}Y_{i+1}$ holds almost surely. Moments needed for expectations pass by uniform integrability. Write $Z_i=\mathbb E[Y_i\mid(e_t)_{t\in\mathbb Z}]$. It satisfies the same recursion, and $Z_i$ depends only on digits at and after $i$. Indeed approximate $Z_{i+n}$ in $L^2$ by its conditional expectation on a fixed two-sided window centered there. The error after left multiplication by the intervening product is small in $L^1$ uniformly in $n$ by Cauchy–Schwarz and the fair product bound. Take $n$ larger than the window and then increase the window. This proves future measurability by closure in $L^1$.

[P] Thus with $y=\mathbb E Y_i$, one has $\bar B y=y$. Every left fixed row $a$ of $\bar B$ satisfies $ay=a v_J$ by the suffix martingale approximation at the fair low pad (a cut too close to the end has vanishing probability). This identifies $y$ uniquely, since the powers of $\bar B$ are bounded, so the eigenvalue one is semisimple and the left fixed rows separate right fixed vectors. These statements include an empty fixed space. The limiting expectation with the truncated row is now $V_H\bar D y$, where $\bar D=(D_0+D_1)/2$, by independence of fair past, present and future in the conditional-mean calculation. It is the same for fair and biased words. This proves, using $VP^k=V+k(\ln2)U$,
$$
 \mathbb E\,V M_r v=V P^k v+o(k)=Vv+k(\ln2)Uv+o(k).
$$

### 5. Contradiction

[P] The left side of (B) has expectation $o(k)$. On the right, $s$ has mean $41j/10$ and variance $O(j)$, so $s\ln3-k\ln2$ equals a strictly positive linear function of $j$ up to $O(\sqrt j)$ in mean absolute deviation. The mean of $C_{b'}$ is bounded below by a positive constant. Indeed the biased chain on unit classes is irreducible by the even moves and has an odd self-transition at $-1$. Paths through that state, padded with that loop, give a common length with every transition probability positive. This proves the bound since at least one $C_b>0$. The $B_b$ are bounded on this fixed finite set. Hence the right side grows at least linearly, a contradiction. This finishes the proposition.

[P] Homogenize affine interpretations by adding a last constant coordinate and transpose products to reverse the binary convention. Absorb the endmarkers, initial nonnegative argument and observed coordinate into the two vectors. The proposition excludes every such single real or natural nonnegative rank with a uniform scalar drop per simulated step, including weak microsteps with one fixed-gap payment per step. It does not require strictness of each local rule.

### 6. One strictly decreasing binary rule is enough

[P] For this system, suppose the rank is weak everywhere and loses $\delta$ on even one fixed rule, in all string contexts. This implies the shell mean condition in the proof. Indeed, for $2^l\le n<2^{l+1}$, consider each $0\le j\le l/3$. No hit has yet occurred. Every launch, digit transition and return-digit rule occurs on some prescribed finite **low-bit** pattern of a sufficiently long input. For launches and outgoing transitions take the finite prefix witnessing the rule and extend the high end. For a return across a digit use even inputs with that digit as the next bit. The reset and even close occur on all even inputs. For an odd close the carry is 1 or 2 according as the output bit length equals or exceeds the input bit length. Both occur on open subintervals of the normalized input mantissa in $(1,4/3)$ and $(4/3,2)$ respectively, away from endpoints and for sufficiently large inputs.

[P] Fix any length-$j$ parity prefix. The low pattern of $T^j n$ selects one lift modulo $2^{j+h}$ for $h$ prescribed bits, since its affine numerator has odd slope factor. Require also $3\nmid n$. Within the dyadic shell the resulting two progressions modulo $3\cdot2^{j+h}$ are equidistributed up to bounded count errors on every interval. Where a mantissa restriction is needed, $T^j n=3^{a_j}2^{-j}(n+u)$ with $0\le u\le2^j$ by the unrestricted offset sum. In log base two the normalized shell covers a full unit interval up to $O(2^{j-l})$ error, uniformly in the prefix. A fixed interior mantissa interval consequently retains a positive fraction of the shell length, in at most two pieces. Summing the progression errors over $2^j$ prefixes costs $O(2^j)$, negligible. Thus a positive fraction of the shell, uniformly for each such $j$, pays for the specified rule. Summing over $j$ gives the required linear lower bound on the shell average of $F$. The radius bound for every tensor power follows from that same average by convexity.

[P] Therefore **no first rule-removal step** on the full binary system can use a single finite nonnegative affine matrix interpretation whose scalar evaluation is weakly decreasing on all rewrites and pays a uniform positive amount on the removed rule in every context. This includes all dimensions and singular matrices. A change of system, semantic labeling or dependence on selected contexts need not have this property.

### 7. The two-coordinate obstruction at radix six

[P] **Base six, arbitrary coefficients in dimensions one and two.** Consider a nonnegative affine interpretation with one scalar output coordinate, weak on all rules and with a uniform positive loss on each completed step. For an unprefixed suffix $m$ let $v_m$ be the column evaluating $[m]_6R$ at the fixed argument. Evaluating a common low-digit prefix including $L$ gives a row $u$ with nonnegative entries and a constant that cancels in differences. For a fixed row consider
$$
 (u(v_1-v_2),\ u(v_6-v_8)).
$$
The four prefix choices empty, 1, 2 and 5 force all four open quadrants, by the signed paths below. In one or two dimensions the image of the nonnegative orthant under this linear map is generated by at most two rays and lies in a closed half-plane through the origin. Indeed take a normal perpendicular to one generator and choose its sign on the other. Such a half-plane misses an open quadrant. This contradiction needs no restriction on entry size or integrality and no invertibility.

[C] The last four rows of the first block give these witnesses. For scale $a$ and offset $b$, a positive entry $t$ for $(x,y)$ means $T^t(ax+b)=ay+b$ before or at the first hit of 1. A negative entry gives the reversed path of that length. Thus the two entries give precisely the signs of the differences for that prefix.

## 154.3 • Extremal weights, controls and finite searches

[P] **Max-plus and min-plus.** Consider a finite scalar path evaluation, the maximum or minimum of sums of fixed real edge weights including endpoints, finite on all valid words and bounded below there. Its absolute value is $O(1+|w|)$. In a full sweep from $2^j-1$ the first $j$ odd steps visit values at least $2^j-1$, so both positional costs are $\Omega(j^2)$ within those steps. In unary the last value $3^j-1$ alone forces a cost of order $3^j$ over the odd segment. Thus a fixed drop per rule is impossible in every dimension for all three systems.

[P] For **max-plus on binary words** even a weak global rank paying on a single rule is impossible. Restrict the automaton to canonical unit inputs as in the binary proof. The shell mean lower bound forces a positive maximal cycle mean $\lambda$ on supported paths, since deleting cycles gives the upper bound $\lambda l+O(1)$ at length $l$. Take a path through a maximizing cycle and pump it. Its values are at least $\lambda l-O(1)$. After the initial 1 the prefix entering that cycle is positive. The loop calculation of §1 above, doubling the cycle if necessary, makes the resulting label after the fixed suffix fill a unit coset at every higher ternary precision. Append a fixed bounded number of zeros to send the coset to $-1$ at its base precision, using weak monotonicity under doubling. For each $j$ choose a sufficiently long such pumped label $m\equiv-1\pmod{3^{j+1}}$. Its rank is still at least $\lambda\ell(m)-O(1)$ with a constant independent of $j$. The shorter unit preimage from §1 has at least that rank, contradicting its upper bound as $j$ increases.

[P] In **unary max-plus**, a fixed gap per odd simulation contradicts pumping as well. The maximum rank at $2Dt-1$ must tend to infinity for a per-step rank. On an optimizing path there must then be a positive simple cycle, by cycle deletion, and one of its vertices lies on the path. Insert copies totaling $Dt$ extra letters at that vertex. The longer word has larger rank. More generally if payments are confined to odd-specific rules one must justify divergence on this subsequence. At $2Dt-1$ take $t$ a growing power of two. The initial odd run grows without bound and includes the paying rule at every large odd input. For an even-specific rule the even-payment argument above gives divergence, and weak monotonicity on the odd step is already contradicted. Here $D$ is a common multiple of all simple cycle lengths.

[P] **Two-dimensional certificates.** A triple $(p,h,c)$ denotes the map of $\mathbb N^2$ given by $(x,y)\mapsto(x+py+c,y+h)$, composing outer letters first in the written product, so the rightmost acts first. A larger first constant and no smaller slope or second shift suffice for strictness, preserved by all contexts. Give $I,R,b$ and every digit respectively
$$
 (0,0,0),\ (0,1,0),\ (1,1,1),\ (2,1,2).
$$
For pure floor halving in binary, keep the same launch guards but send both to the copy state $j=c_{1,0}$. Use only this state, its close and the same return and reset. Assign $L=(1,0,0)$ and $j=(3,1,1)$. For launch the first constants before any common suffix are 3 versus 1, with equal slopes. In a carry swap the gain is $3-2$, in a return swap $2-1$, at close $3-2$ and at reset $1-0$. This also admits unit-weight KBO by length then unary lexicographic precedence $L>I$ and $j>\text{digits}>b$. On valid inputs it removes the low digit at every step until 1.

[P] For either positional Collatz system take $L=(8,4,100)$ and every outgoing state $(7,3,30)$ with the other assignments unchanged. Launch dominates even before a common suffix. Each outgoing swap gains $7-2\cdot3=1$, each return gains one, and closing emits at most two digits, with right-hand slope at most 5, second shift at most 4 and first constant at most 16 versus 37. This strictly orients the entire system **minus reset**. The reset increases the interpretation, so this is not a weak orientation of the full system. A sweep can be paid for in dimension two.

[C] The first block checks these assignments, finite versions of the isometry construction (using $j^2$ extra ones for the demo), the ternary lifts and the biased parity distribution. The parity rows are depth, total integer weight and weighted odd count. The next block enumerates all ordered pairs of zero-one ordinary matrices of the indicated dimension for digits $0,1$ in binary or $1,5$ in base six. It uses homogeneous products, not a search over unrestricted affine constants. A pair survives a path if some entry of the starting product exceeds its counterpart in the final product, necessary for arbitrary nonnegative boundary vectors. The first paths (with the arrow denoting one or more steps) are $3\to5$ and $47\to283$. The next column intersects all path tests in `matrix.c`. The final column requires a single common pair of nonzero zero-one boundary vectors for strict scalar inequalities on all paths. Dimension counts the full homogeneous size. The finite tests neither prove the real-matrix theorem nor resolve larger base-six systems.

```text
system rules strict failed_lhs
half 9 9 -
2 17 16 Ib
6 101 100 Ib
mask_demo 4 16 32
mask_demo 8 64 115
mask_demo 16 256 432
parity 5 20000 82000
parity 10 400000000 3280000000
parity 15 8000000000000 98400000000000
histograms and glides pass
scale offset signed_steps_1_2 signed_steps_6_8
1 0 -1 3
6 1 4 -2
6 2 -9 -2
6 5 1 60
```

```text
B d pairs survive_first survive_all binary_ends
2 1 4 1 0 0
2 2 256 93 0 0
2 3 262144 117811 16115 0
6 1 4 0 0 0
6 2 256 66 0 0
6 3 262144 134880 11796 0
```

[H] Unrestricted nonnegative base-six affine matrices in dimension at least three are unresolved. The refinement proof needs multiplication by the radix to permute residues modulo every $3^a$, which fails at six. The strict-microstep min-plus argument does not cover all partial payments, and a base-six max-plus payment only on a boundary remains outside the general argument. Dependency pairs, relative match bounds, argument filtering, context restrictions, and transformed or lexicographic systems require checking their own hypotheses. No impossibility for all such frameworks is asserted.

## Stage-1 adversarial audit and elimination filter

[P] **Signs and boundaries.** First slope exit uses strict inequality. Powers of 2 and 3 cannot tie at positive depth. The initial 1 contributes to the slope moment alone. The root used in the phase identity must be odd. Möbius vanishes on multiples of four and reinforces the first doubling. The all-one carry is 2. A swap can decrease. In the Laurent comparison the sign of $\log\alpha$ is positive on expansion because input weights are expressed in terms of the image. Leading equality is established before taking second coefficients. The prefix at the first critical loop is positive and its class is tracked. Component products are bounded only within the specified blocks or in the stated moment norms.

[P] **Dependencies and replacement.** The first-descent exceptions are controlled by elementary integer separation, without a floor assumption. The direct exit-slice lower test uses dyadic occupancy rather than a spacing conjecture. In the binary argument fixing the parity length before expanding the Dirichlet series avoids requiring a uniform spectral gap for growing ternary moduli. No independence of biased binary digits is assumed. The conditioning step at a random cut uses the future-measurability argument precisely because an arbitrary endpoint vector may retain correlations.

**[R: project taxonomy]** See [`wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2 (F0–F8), [`wave82-thmh-cert-and-c46-w8-kill.md`](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md) §2 (F9), [`wave99a-theorem-m-inversion-and-f10.md`](../autopsies/wave99a-theorem-m-inversion-and-f10.md) §3 (F10), [`wave110a-c105-extremal-trees-and-c106-quadratic.md`](../autopsies/wave110a-c105-extremal-trees-and-c106-quadratic.md) §2 (Continent 106 only), [`wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md`](../autopsies/wave115b-c125-combinatorics-ramsey-and-c126-affine-ggt.md) (F12-GGT), and the final audit of [`rotating-local-limit-and-fusion-graphs.md`](./rotating-local-limit-and-fusion-graphs.md). [P] Theorem M is applied as a soundness test. A conclusion false on a control cannot follow uniformly from shared premises.

* [P] **F0.** Periodically linear integer rules include the minus cycles. Rewriting a map does not force its termination.
* [P] **F1.** Every finite parity prefix lifts, including prefixes of the negative fixed point. A closed local condition on a dense positive cone cannot select just that cone.
* [P] **F2.** The two-edit cycle preserves all fixed-depth densities. There is no strict stable margin against one missed start.
* [P] **F3.** Bounded positive offsets include the escaping ray. A fixed carry table uses the exact offset, whereas its existence alone is shared with cycling controls.
* [P] **F4.** A vanishing exceptional fraction leaves every individual exception in play. Limiting means and full moments are distinct issues.
* [P] **F5a.** Periodic words supply rational points through an odd denominator, including $1/5$. This gives no automatic positive integrality.
* [P] **F5b.** The binary proof fixes an arbitrary finite representation before selecting its residue precision. It needs no uniform bound on the dimension, yet does not cover an infinite-state rank.
* [P] **F6.** Valid termination encodes precisely a hit of 1. The reduction order defined by all descendants would require that fact first.
* [P] **F7.** Parseval for a fixed digit window proves a distributional statement. No termwise estimate is used to detect a singleton.
* [P] **F8.** Tilted parity weights are an auxiliary experiment. No transport of positive starts to a uniform ternary law is presumed. The fair drift changes sign at multiplier 5.
* [P] **F9.** Tracking finite lifts cannot recover unbounded first representatives. In the binary rank proof the finite refinement lemma comes from the assumed matrices and is not a property of arbitrary orbit data.
* [P] **F10.** The census keeps basin labels. The analytic first-descent law loses inverse attachment information, including after sparse edits.
* [P] **F11-NF.** The ordered integer comparison, ordinary carries and actual dyadic intervals do not follow from two norm identities over a number field.
* [P] **F12-GGT.** The logarithmic displacement measures the slope, leaving divisibility of the translation by the cycle denominator unchecked.
* [P] **F-REC.** Joint parities and carries share a record. The Fourier calculation conditions on the prefix and the random-cut proof conditions on the entire digit process.
* [P] **F-LOC.** Local simulators are exact on their specified domain. Neither a bounded loop search nor fair windows at typical cuts decide every infinite trajectory.

### Disposition

[P] **Eliminate** the pole inference from cylinder counts, any automatic cancellation from doubling, the swap-as-loop argument, direct simplification orders, full match/RFC bounds and the specified nonnegative unary and binary matrix ranks and the base-six affine ranks of dimensions one and two with a gap per step. **Retain** the multiplicative estimates, the limiting arithmetic laws, the rank obstruction and the three exact simulations as unformalized results. [H] To improve the analytic result one needs weighted control of late successful integers, then continuation or a singularity argument for the combined transform. To settle the remaining order questions one needs an obstruction surviving noninvertible base-six residue shifts or an actual full-system interpretation. Neither gap is a proof of the Collatz conjecture. It remains open.

## Referee Certification Record

**Verdict: `CERTIFIED WITH ERRATA`.** This is the cross-model hostile Stage-2 referee audit (Wave 139) of the Wave 122B Stage-1 manuscript and its verification bundle. It found **0 fatal errors**, **4 repairable errata** (absorbed above) and **12 minor notes**. New code was written from the mathematical definitions with no reuse of Stage-1 code. It recomputed every displayed numerical panel and added hostile stress tests of the binary obstruction. In total that is 236 counted assertions (87 self-checks, 140 Stage-1 panel comparisons, 6 bounded-length cycle searches and 3 exhaustive rank searches), all passing with 0 unexplained mismatches. Every job ran under a 240 MB memory cap and a 12 s timeout.

**Replay and integrity.**
- The frozen statement hash and all 32 manifest entries verify.
- The Stage-1 replay passes in 3.6 s and regenerates every panel and the whole manuscript byte for byte.
- A relocated copy passes when the manuscript sits beside the bundle and fails otherwise. The statement path is fixed (`E4`).

**Independent recomputation.**
- **Census and dilation (§153.2).** A new sieve and Brent-cycle census reproduces:
  - all 66 resonance rows for $3x+1$, $3x-1$ and $3x+5$ (all roots, $X=10^4,10^5,10^6$, both clocks);
  - the raw peaks;
  - the four group rows;
  - all 16 histogram counts.
- **First descent (§153.1).**
  - $\sigma=K$ for every $2\le n\le10^6$, beyond the Stage-1 range $2^{19}$.
  - First representatives below $2^{19}$: 16742, maximum 173, mass $24.8973579$.
  - The exact law through depth 1400 reproduces $E=3.4926518521864\ldots$, $2E-1$, $(4E-1)/3$, $\rho$, $\eta$, the $\gamma$ enclosure, the shifted constant, `z1Constant`, `fullLowerPart` and `conditional32`.
  - The supported levels are exactly the jumps of $\lceil\rho k\rceil$.
  - $S_k\le(D/2)^k$ for $k\le1400$.
  - The ballot ratios stay in $[0.43,0.83]$ and $[4.43,10.88]$.
- **U-model.**
  - $T^j(2^j-1)=3^j-1$ is verified.
  - The mask demos give $K(m_j)=32,115,432$.
  - Involution, 2-adic isometry, bijection mod $2^k$, halving of evens and parity conjugacy are all verified.
  - The exit-word fraction is at most $1/(j-1)$.
- **String systems (§154.1).**
  - The rules built from the text equal the Stage-1 table, with 8/17/101 rules.
  - There is a unique redex at every step on 22,468 single-sweep edges and on 840 literal full runs.
  - All 10,000 cost rows are identical.
  - Every rule is used on valid inputs.
  - The Kahn panels are identical, and **no cycle exists** among all 23,235,755 strings of length $\le8$ (unary), $\le7$ (binary) and $\le5$ (base six).
- **Certificates and witnesses.**
  - Halving 9/9, $R_2$ 16/17 and $R_6$ 100/101 strict, with the reset $Ib$ not weak.
  - All four base-six quadrant witnesses are reproduced.
  - The first-path matrix survivors (1/93/117811 and 0/66/134880) are reproduced.
  - Full scalar ranks $uM_wv$ with $f(n)\ge f(Tn)+1$ on $2\le n\le200$ were tested over 27,591,556 nonnegative integer candidates (0/1 entries in dimension 3, entries $\le3$ in dimension 2). There are **zero survivors**, and every candidate fails by $n\le9$.
- **Stress tests of the binary obstruction.**
  - The 3-adic loop valuation, the order of 2 mod $3^a$, and the $j$-odd-step preimage with its length bound are confirmed.
  - In the biased region, binary digits are locally fair: density 0.5005, pattern densities $1/4$ and $1/8$, and 4-bit $\chi^2=8.45$ on 15 df. The odd-count drift is $(41/10)\ln3-5\ln2=1.0386>0$.
  - Every one of the 17 binary rules fires at every early step on at least 17% of a dyadic shell (§6).
  - The line-by-line re-derivation covers the refinement lemma, inequality (B), the level decomposition, the martingale and local-limit transfer, and the final contradiction. It found no gap.
- **External inputs.**
  - Banks–Shparlinski Corollary 3.3 was checked verbatim (arXiv v1, p. 6; published in Trans. Amer. Math. Soc. 373, 2020).
  - The Siegel–Walfisz formula was verified.
  - Geser–Hofbauer–Waldmann Definition 2 and Lemma 5 were located on printed p. 11.
  - No cited repository input carries an external-review or conditional flag.

**Absorbed errata.**
- `E1`: the U-conjugate model was said to defeat "every Dirichlet weight". It defeats the moment weight and every weight $z^k$ with $|z|>1$. For $0<|z|\le1$ the abscissa $\nu$ depends only on the counts and is unchanged.
- `E2`: the continuation equivalence now states the residue condition (residue exactly $\sum_k kp_k$, on a half-plane $\Re s>\sigma_0$, $\sigma_0<1$). An unspecified simple pole at 1 is not enough.
- `E3`: summary drift in the Stage-1 autopsy. It misdefined $E(X)$ as $\#\{\sigma>L\}$, and it described the prime-square identity as explaining a bias of the full race. The identity fixes only the sign of the square-correction term. The race sign density remains `[H]`.
- `E4`: the replay hard-codes an absolute statement path and the manuscript's sibling location. The public text now uses repository-relative links and documents the relocation condition.

**Minor notes.**
- `M1`: the Geser–Hofbauer–Waldmann locator is printed p. 11.
- `M2`: Banks–Shparlinski is cited from arXiv v1; the published numbering was not re-checked.
- `M3`: the Siegel–Walfisz constants, and hence the $O_B$ constants of §153.3, are ineffective.
- `M4`: $(\log X)^{1-\eta-3/2}=(\log X)^{-\eta-1/2}$, and the ballot asymptotics are compressed but standard.
- `M5`: §1 (positive limiting fraction) and §4 (joint local limit) of the binary proof are compressed but correct.
- `M6`: the all-string argument is compressed and supported by the bounded-length cycle search.
- `M7`: symbols $E,D,U,V,H,K$ are reused locally, and $D_{\sigma,\mathrm{per}}$ is weighted by the slope time $K$.
- `M8`: the 512-step ray parameter was unstated.
- `M9`: the U-model's weak-slice claim is only outlined and is not load-bearing.
- `M10`: the $P_r$ laws converge slowly; the finite table is far from the limit.
- `M11`: the referee's second-moment enclosure is slightly tighter than Stage-1's; both are valid.
- `M12`: the max-plus, min-plus, unary-matrix and RFC arguments are compressed but were re-derived without a gap.

**Scope.** The following remain open `[H]`:
- the untrimmed pole and the full Laurent constant;
- exact meromorphic boundaries;
- the race sign density;
- base-six nonnegative matrix ranks in dimension $\ge3$;
- labelled, relative or context-restricted termination frameworks.

`Collatz.Conjecture` remains open.
