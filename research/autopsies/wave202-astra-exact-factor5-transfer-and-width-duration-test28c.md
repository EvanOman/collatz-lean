# Wave 202-Astra (`Tests 502–503`, Candidate Dossier `#204`): Global Cycle & Divergence Wall Breakouts — Exact Cross-Map Factor-5 Word Transfer ($Q(Y)=5Q(X)$), Unconditional Width-vs-Duration & Entropy Floor Killing Sparse Test 28b, and Sharper Exact-First-Valuation Barrier `Test 28c`

**Combined Breakout Verdict: `[P][C][R][H]` — Major Unconditional Positive Orbitwise Theorem + Two Sharper Global Barriers (`0` Independent Replay Errors Across All Controls).**

- **Part I — Wave 202-Astra-A (`Test 502` — Global $d=1$ Cycle Wall):** Proves exact integer cross-map word transfers $Q(Y)=5Q(X)$ via six explicit $(12,19)$ / $(17,27)$ tiles, matching the rooted arithmetic of the real `3x+5` `187`-cycle at arbitrary finite precision away from $2, 3$ (both coprime $\gcd(K,S)=1$ and repeated $b=D^{o(1)}$ with explicit surviving primitive cyclotomic factor $R=\Phi_r(U,V)$), plus exhaustive `(17, 27)` census of all `5,311,735` rooted words (`3,103` transfers, `2,479` denominator gains, `0` complete absorptions; `7.05 s` exact replay, `0` errors).
- **Part II — Wave 202-Astra-B (`Test 503` — No-Divergence Wall Beyond Sparse Test 28b):**
  1. **Unconditional Positive Theorem (`[P]`):** Any nonrepeating true `3x+1` trajectory stays in a fixed factor-2 octave $[X, 2X]$ (or slowly moving width $D \le 1$ band) for at most $O(\log X)$ odd steps (and $\le O(\log X) + X^{(D-1)/\lambda + o(1)}$ for $D \ge 1$), forcing asymptotic log-width $\ge 1 + \lambda/p$ and empirical shortcut-parity entropy $\ge 1/p$ bits/halving on any polynomial-order escaping orbit $x_j \asymp j^p$ — **unconditionally killing Sparse Test 28b's width-1 growth mechanism!**
  2. **Sharp Two-Sided Edge Test (`[P]`):** For $1 \le d \le 47$ ($d \equiv 1 \bmod 6$), interior $(F_2, B_2)$ forces the exact $+1$ edge (sharp cap $D = 1 + 2^{L+1} 3^b$).
  3. **Sharper Barrier `Test 28c` (`[P][C]`):** Explicit sparse escaping maps (`P2`, `P3`) with $d \in \{1, 13, 25, 37\}$ that match the **exact true first valuation $v_2(3x+1)$ at every positive odd integer** ($F_1, B_1$ globally), achieve positive empirical entropy $> 1/20$ bits/halving (`P3`), and preserve all spatial Tao $3^n$-laws, summable variation, canonical transfer, positive attenuation, $(1/2)\log(4/3)$ zero-frequency conservation, positive flux $F_R > 0$, and Fejér energy lower bound (`4.75 s` exact replay, `0` errors).
- **Lean Budget:** `0` LOC Lean (pending Stage-2 refereeing before selective formalization of Theorem 2 & Test 28c).

---

## Part I: Wave 202-Astra-A (`Test 502`) — Exact Changes of Valuation Word Across the Factor Five

# Wave 202-Astra-A | Exact changes of valuation word across the factor five

## Executive verdict

- **[P]** At a fixed signature there are distinct ordered valuation words $A,B$ with **$Q(B)=5Q(A)$ as integers**. The positive rational $3x+5$ and $3x+1$ orbits then meet at the same value. We construct pairs that meet again at least once every 17 odd steps. They have bounded letters, strict Raney rotations, and minima growing faster than the odd period along the sequences below.
- **[P]** Given any fixed finite precision away from 2 and 3, the construction can reproduce the rooted arithmetic of the genuine 187 cycle at that precision. The reduced denominators are exactly $5b,b$, with $b>1$ coprime to all prescribed primes. One version has coprime signatures. A different version has $b\to\infty$ but $b=D^{o(1)}$, with an explicit cyclotomic factor that survives in full. **We do not obtain both strengthenings in the same sequence.**
- **[R]** Even exact cross-map coincidences at positive density, the fixed-prime data above and cancellation of $D^{1-o(1)}$ together do not force integrality. Conversely, forbidding an exact change of word on the grounds of ordered exponents, integer carries or large orbit minima alone is false.
- **[C]** At $(17,27)$, among 5,311,735 odd-rooted words, 3,103 admit exact multiplication of the numerator by five. Of these, 2,479 remove a factor five from the denominator. **None** removes the last factor. All 34 roots with denominator five belong to the 187 and 347 cycles.
- **[H]** Whether the remaining denominator can be one in a nontrivial positive unit-offset cycle is open. The results give a counterexample family to a class of arithmetic tests. They neither prove nor disprove the Collatz conjecture or its no-nontrivial-cycles part.

Here [P] denotes a mathematical proof, [C] a finite exact computation, [R] a refuted inference and [H] an open hypothesis. No formal verification is claimed.

## 1. What must be absorbed

For a word $w=(a_0,\ldots,a_{K-1})$ of positive integers let $A_i=\sum_{j<i}a_j$, $S=A_K$, and write
$$
 D=2^S-q^K,\qquad Q(w)=\sum_{i<K}q^{K-1-i}2^{A_i},
 \qquad b(w)=\frac{|D|}{\gcd(D,Q(w))}.
$$
Here $q=3$ unless specified. A root is a choice of starting odd step. A primitive word is not a proper power. A strict Raney root has $K A_i<iS$ for $0<i<K$. The critical upper signature has $3^K<2^S<2\cdot3^K$.

**[P] Rotation and exactness.** Put $Q_j=Q(\mathrm{rot}^j w)$. Direct expansion gives
$$
 2^{a_j}Q_{j+1}=qQ_j+D,\qquad
 Q(uv)=q^{|v|}Q(u)+2^{S(u)}Q(v).
 \tag{1}
$$
Every $Q_j$ is odd. Both $2$ and $q$ are units modulo $|D|$, so $\gcd(D,Q_j)$ is independent of $j$, including prime powers. The unique rooted solution is $x_j=dQ_j/D$, by composing the steps once. For odd $d$ of the sign of $D$ this is an odd positive integer cycle exactly when $b\mid |d|$. Indeed the reduced denominator is the same everywhere, and oddness of $x_{j+1}$ makes the prescribed valuation exact. In a cycle coprime to its offset, $b=|d|$. Odd acceleration loses no positive cycles since a positive even integer cannot be halved forever.

For the 187 cycle we have
$$
 D_* = 5\,077\,565=5\cdot71\cdot14303,\qquad
 M_* = D_*/5=1\,015\,513,\qquad Q_* = 187M_*=189\,900\,931.
$$
Thus $71\cdot14303$ is the absorbed part. The remaining factor is visible at **every** rotation. Equation (1) also shows why multiplying $K$ separate gcd estimates cannot yield $K$ independent savings.

**[P] Exact change of word.** Write $A\to B$ if the signatures agree and $Q(B)=5Q(A)$. At $D>0$ the two offset maps then have the identical rational initial value $5Q(A)/D=Q(B)/D$ and return to it. More generally each pair of corresponding blocks with this identity gives identical affine maps on its input, since the endpoint is $(3^k x+dQ)/2^s$. The interior orbits need not agree. The denominator relation is
$$
 b(B)=b(A)/\gcd(5,b(A)).
 \tag{2}
$$
If $b(A)=5$, a transfer gives an actual positive unit-offset cycle. Conversely, two cycles of the indicated maps through one common odd integer with the same $(K,S)$ give such a transfer. This converse requires both the common point and the signature. There is no argument here that a hypothetical unit-offset cycle must have a partner.

**[P] Exact membership test.** For $z=Q(w)$ with $K>1$,
$z- q^{K-1}=2^{a_0}Q(\mathrm{tail}(w))$.
Reject a nonpositive or odd difference. Otherwise strip its exact power of two and subtract that exponent from the remaining sum. Reject insufficient remaining sum. At length one require $z=1$ and assign the entire remaining positive sum to the last letter. Induction proves uniqueness and sufficiency. Testing $5z$ therefore enforces all the ordered exponent and carry constraints in one integer computation.

## 2. A paired construction with exact carries

The following result goes beyond the separate projection tests in Waves 41 and 43. It compares two **different maps** using actual integer numerators before taking residues. For the large-cancellation part we use the primitive-mode construction of Wave 41B. The paired blocks, simultaneous choice of strict roots and residue prescription are essential here.

### 2.1 Six pairs [P]

Digits within each entry are individual valuations. Each row has $Q(Y)=5Q(X)$.

| Pair | $X$ | $Y$ | $Q(X)$ |
|---|---|---|---:|
| $E_0$ | `111111114124` | `121213222111` | 611825 |
| $E_1$ | `111112122124` | `121312222111` | 658481 |
| $P_{-1}$ | `11111121511111152` | `12123222111113121` | 264738371 |
| $P_0$ | `11111133211111152` | `12122311411121121` | 293291843 |
| $P_1$ | `11111122331111232` | `12125111211113121` | 321845315 |
| $P_2$ | `11111152111111152` | `12122134111121121` | 350398787 |

These finite identities follow by starting at $(z,h)=(0,0)$ and replacing it by $(3z+2^h,h+a)$ at each digit. The two signatures are $(12,19),(17,27)$. The $E$-difference is $6^6$, a unit at every prime of $D$. The $P$-progression has step $t=28553472=2^8 3^8\cdot17$. Equation (1) preserves the exact transfer under arbitrary concatenation. At a common boundary one may even choose either offset for the next entire block and get the same next boundary value.

### 2.2 Uniform geometry and tunable residues [P]

Take any $(\ell,s)$ with $1.584<s/\ell<1.586$. These terminating decimals denote exact rationals. The determinant $12\cdot27-17\cdot19=1$ gives positive counts
$$
 a=27\ell-17s,\qquad c=12s-19\ell
$$
of $E$ and $P$ blocks. Start with one $P_i$. At block boundaries use the discrepancy $H(j)=A_j-j s/\ell$. Append an $E$ when $H>0$ and a $P_{-1}$ otherwise, until the counts are exhausted. This never requests an unavailable type since the remaining increments must sum to $-H$, and the two types have opposite signs. Boundary values lie between $19-12s/\ell$ and $27-17s/\ell$, hence in $[-0.032,0.072]$. Either choice of $E$ is allowed. Denote the resulting four paired long blocks by $L_i$, always using the **same** suffix.

Here are upper bounds on the within-block discrepancy measured from the block start. They follow by maximizing $1000 A_j-1584 j$ over the displayed digits.

| Block | $1000H_X$ | $1000H_Y$ |
|---|---:|---:|
| Either $E$ | 0 | 1744 |
| $P_{-1}$ | 72 | 2328 |
| $P_0,P_1$ | 160 | 3080 |
| $P_2$, excluding $j=8$ | 72 | 2744 |

At $j=8$ in $P_2$ the two sums are 13 and 16, so the discrepancies exceed $0.312,3.312$ respectively. All within-block discrepancies are at least $-4.690$, by the same calculation using 1586. Thus in any concatenation of $L_i$'s containing $L_2$ exactly once, **both** global maxima are unique at that same position. Rotating there makes both words strict Raney, hence primitive, since a repeated word would tie at the repeat boundary. Taking the original cut just before the unique $P_2$, the relation after rotation is
$$
                  8Q(Y')=5Q(X')-3D .
 \tag{3}
$$
Indeed the two length-eight prefix numerators are 8225 and 16549, with $16549-5\cdot8225=-3\cdot2^{13}$. Apply the prefix version of (1). The unrotated transfer remains available at every original tile boundary.

Discrepancy range is less than 9, even after cyclic rotation since a rotation only translates the periodic discrepancy sequence. Thus at any root in an upper critical word, $2^{A_i}3^{-i}\ge 2^{-9}$. In particular $Q_j/D\ge K3^K/(1536D)$. Taking $D/3^K\to0^+$ makes the minimum divided by $K$ tend to infinity on both sides.

Finally, changing one $E_0$ to $E_1$ in the common suffix adds $6^6 2^u 3^v$ to the $X$-numerator of each long block, where $u$ is the preceding sum and $v$ the number of following letters. For a modulus $N$ prime to 6 each change is a unit. The subset sums of $N-1$ such changes cover the whole cyclic group. Indeed adjoining a unit translates the current nonempty set and takes its union with the original. Unless already full, the size increases because a unit generates the group. Thus if $a\ge N-1$, any residue can be prescribed, with at least $2^{a-N+1}$ suffix choices per residue by freely fixing all other switches first. For $L_i$ the four $X$-numerators have the form
$$
                         q_0+\tau i,\qquad \tau=t\,3^{\ell-17}.
 \tag{4}
$$
The switches move $q_0$ and leave $\tau$ fixed.

## 3. Matching the 187 cycle at arbitrary fixed precision

**Theorem [P].** Fix any positive integer $m$ prime to 6. Put $N=mD_*^2$. There are arbitrarily large upper critical pairs $X\to Y$ of Section 2 satisfying
$$
 D\equiv D_*,\qquad Q(X)\equiv Q_*,\qquad Q(Y)\equiv187D_*\pmod N.
 \tag{5}
$$
Moreover $b(X)=5b(Y)$, $b(Y)>1$, and $\gcd(b(Y),mD_*)=1$. Their common rational starting value is congruent to 187 modulo $m$, using the reduced denominator. All letters are at most five. The strict rotations and lower bound in Section 2 apply, and $D/3^K\to0^+$. There are two choices of sequence.

1. $\gcd(K,S)=1$. One can force an extra divisor of $b(Y)$ above any prescribed bound.
2. $\gcd(K,S)=r\to\infty$. One has $b(Y)\to\infty$ and $\log b(X)/\log D\to0$, with the complete surviving primitive cyclotomic factor identified below.

**Scope.** At the prescribed primes, $v_p(D)=v_p(D_*)$ whenever $p\mid mD_*$. The entire $D$-part there is absorbed by $Y$, and $X$ misses exactly one five. This holds at all rotations by (1). Equation (5) fixes the higher precision values at the common root. It does not assert equality of the whole higher precision rotation vectors to those of a 17-letter word.

### 3.1 Elementary approximation with congruences [P]

Let $\alpha=\log_2 3$, irrational by unique factorization and in $(1.584,1.585)$ by $2^{1584}<3^{1000}<2^{1585}$. For any modulus $L$ and primitive residue pair $(k_0,s_0)$, meaning $\gcd(k_0,s_0,L)=1$, there are coprime $(\ell,s)$ in that residue class with $\ell\to\infty$ and $s-\alpha\ell\to0^+$.

To see this, bracket $\alpha$ by $1/1,2/1$, replacing the endpoint on the same side as each mediant. The endpoint vectors, with denominator first, remain unimodular. Both endpoints move infinitely often, as repeated addition of a fixed endpoint makes the moving slope tend to that fixed slope. Their errors tend to zero since the interval width is the reciprocal of the product of denominators. Just after an upper update, write $v$ for the upper vector and $u$ for the lower. The denominator of $v$ is larger. Solve $Av-Bu\equiv(k_0,s_0)\pmod L$. Choose $1\le B\le L$. For primes dividing both $B,L$, primitivity already forces $A$ to be a unit. At the other primes dividing $B$, impose $A\equiv1$ by the Chinese remainder theorem. Choose $B<A\le B+L B$ by periodicity. Thus $\gcd(A,B)=1$ and $Av-Bu$ is primitive, has denominator at least that of $v$, and has positive error tending to zero because the coefficients are bounded in terms of $L$.

### 3.2 Coprime construction [P]

Choose $L$ a common exponent for 2 and 3 modulo $ND_*$. Such an exponent exists by finiteness of the unit group. To guarantee a genuine missing prime, first enlarge $m$ by all primes above 3 up to the desired bound, recomputing $N,L$. The positive integer
$$
                       2^{27+17L}-3^{17}
$$
is bigger than $D_*$ and congruent to it modulo $ND_*$. Its valuations at the primes of $N$ agree with those of $D_*$, so it has a prime divisor $p\nmid 6N$ beyond the bound. Enlarge $L$ to a multiple $L'$ also fixing 2 and 3 modulo $p$. Use Section 3.1 with residue $(17,27+17L)$ modulo $L'$, which is primitive since $\gcd(17,27)=1$.

Take the single long block $L_2$ at $(\ell,s)=(K,S)$. Its number $a$ of switches tends to infinity. Prescribe $Q(X)\equiv Q_*\pmod N$ and $Q(X)\equiv1\pmod p$ using Section 2. Then $p\mid D$ and $p\nmid Q(Y)$. We have (5) and the claimed missing prime. At 5 the valuations of $D,Q(X)$ are 1 and 0, so (2) gives the factor five. At every prime of $mD_*$, $D$ divides $Q(Y)$ locally by (5). Finally $Q(Y)-187D\equiv0\pmod{mD_*^2}$, which permits division by $D$ locally modulo $m$. This proves the first version.

### 3.3 Many repeated signatures, with only primitive nonconstant modes [P]

We give the factor calculation to specify exactly where this stronger cancellation stops. Take arbitrarily large odd squarefree $r$ with
$$
 r\equiv1\pmod L,\qquad \varphi(r)/r\to0,\qquad
 r/p>p-1\ \ (p\mid r),\qquad r>17,
 \tag{6}
$$
where $L$ is the original common exponent modulo $ND_*$.

**Existence in (6).** Take all primes up to $Z$ outside the finite set dividing $6L$. From their residues modulo $L$, repeatedly extract nonempty groups of product 1 until fewer than $L$ remain. Such a group exists in any list of length at least $L$ by comparing partial products including the empty one. Let $r$ be the product of the extracted primes. The product of $(1-1/p)^{-1}$ over all primes up to $Z$ dominates the harmonic sum through $Z$ by geometric expansion. Removing the fixed exceptions and fewer than $L$ more primes costs a bounded factor. Hence $\varphi(r)/r\to0$. There are arbitrarily large $Z$ for which the full prime product exceeds $Z^{L+4}$. Otherwise the number of primes through $Z$ is eventually $O_L(\log Z)$, forcing convergence of $\sum_p1/p$ by summing over dyadic intervals, contrary to the preceding product divergence since $-\log(1-1/p)\le2/p$. On this subsequence $r>Z^2$ eventually, proving (6).

For each $r$ use Section 3.1 with $(17,27)\bmod L$ and take $\ell$ sufficiently large that $a\ge N-1$ and $0<s-\alpha\ell<1/r^2$. Write
$$
 U=2^s,\quad V=3^\ell,\quad \Delta=U-V,\quad
 (K,S)=(r\ell,rs),\quad D=U^r-V^r,\quad H=D/\Delta.
$$
The upper critical condition and $D/3^K\to0$ follow. Also $U,V$ agree with $2^{27},3^{17}$ modulo $ND_*$ and $U^r,V^r$ do too. Therefore $\Delta(H-1)\equiv0\pmod{ND_*}$. As $\Delta\equiv D_*\pmod{ND_*}$, this gives $H\equiv1\pmod N$.

For $0\le j<r$ set
$$
 c_j=\sum_{\epsilon=\pm1}\prod_{p\mid r}
 \big(\mathbf{1}_{j\equiv0\bmod p}-\mathbf{1}_{j\equiv\epsilon\bmod p}\big).
$$
The values are in $\{-1,0,1,2\}$ and only $j=0$ gives 2, since the two products can both be nonzero only there. Concatenate $L_{c_j}$ in order on both sides. By (4),
$$
 Q(X)=q_0 H+\tau T,\qquad
 T=\sum_{j<r} c_j U^j V^{r-1-j}.
 \tag{7}
$$
Since $H\equiv1\pmod N$, the same $E$ switches in every block prescribe (5) without changing $T$. The local and rotation conclusions now follow exactly as above.

**Primitive factor.** Let $R=\Phi_r(U,V)$ be the homogenized cyclotomic polynomial. We prove
$$
 \frac{D}{R}\mid T,\qquad \gcd(R,Q(X))=\gcd(R,Q(Y))=1,\qquad
 \boxed{\displaystyle b(X)=R\,\frac{\Delta}{\gcd(\Delta,q_0)},\quad b(Y)=b(X)/5.}
 \tag{8}
$$
Here $\Phi_e(z)$ is the monic product over complex roots of exact order $e$. It is integral by induction and monic division in $z^e-1=\prod_{d\mid e}\Phi_d(z)$, and $\Phi_e(U,V)=V^{\varphi(e)}\Phi_e(U/V)$.

Let $\omega(r)$ count distinct prime factors of $r$. Write $C(z)=\sum c_jz^j$ and let $m_p$ be 1 modulo $p$ and 0 modulo the other prime factors of $r$. For $z^r=1$ the Chinese remainder expansion gives
$$
 zC(z)=(z+(-1)^{\omega(r)})\prod_{p\mid r}(1-z^{m_p}).
 \tag{9}
$$
Indeed the two products before multiplying by $z$ are $\prod(1-z^{m_p})$ and $\prod(1-z^{-m_p})$, with $\sum m_p\equiv1\bmod r$. At every proper-order complex root some factor vanishes. At every primitive root none does. Thus $(z^r-1)/\Phi_r(z)$ divides $C$ by monic division. Homogenizing to degree $r-1$ proves $D/R\mid T$.

If a prime $p\mid R$, then $p\nmid 6$. The order of $z=U/V$ modulo $p$ is $r$ when $p\nmid r$, since $z^r-1$ as a polynomial has distinct roots in that characteristic. If $p\mid r$, write $r=ph$. The identity $\Phi_h(Z^p)=\Phi_h(Z)\Phi_{ph}(Z)$ follows by sorting the complex roots, since $p\nmid h$. Reduction modulo $p$ then forces $\Phi_h(z)=0$, hence order $h$ by separability. This contradicts (6). Consequently $p\ge r+1$, so $p\nmid5\tau$, $p\nmid\Delta$, $p\mid H$, and (9) gives $p\nmid T$. This proves both coprimalities. Writing $T=(D/R)J$ in (7), with $R\mid H$, gives
$$
               Q(X)/D=q_0/\Delta+\tau J/R.
$$
The denominators $\Delta,R$ are coprime, and no prime of $R$ cancels. This proves (8).

Finally $V^{\varphi(r)}\le R\le(U+V)^{\varphi(r)}$. For the lower bound use $|U/V-\zeta|\ge|1-\zeta|$ at each primitive root and $|\Phi_r(1)|\ge1$. Also $D=\Delta H\ge V^{r-1}$ and $U<2V$. Hence
$$
 \frac{\log b(X)}{\log D}
 \le\frac{\log(2V)+\varphi(r)\log(3V)}{(r-1)\log V}\longrightarrow0 .
$$
The lower bound on $R$ proves divergence of $b(Y)$. This proves the theorem.

**[R] Precise limit.** For any fixed prime precision away from 2 and 3, (5) matches the genuine rooted data on the left and a locally integral unit-offset return at 187 on the right. Every discrepancy in divisibility between the two words at the full $D$ is accounted for by **one five**. Yet an uncontrolled factor remains on both sides. In the second sequence even the full nonconstant block Fourier support consists just of primitive modes, by (9). The statement concerns the displayed blocking. The factor $R$ survives because its primes see an element of order exactly $r$ and none divides the step $5\tau$. This is a nonvanishing argument before imposing a zero residue. On a postulated zero residue, (1) alone gives no such order obstruction. It does not rule out adaptive primes, exact word-dependent tests, a uniform result for coprime signatures, or a theorem specifically about complete absorption.

## 4. Exact control matrix [C]

The replay entry point is `./replay.sh`. It applies a 240000 KiB virtual-memory ceiling and a separate 12-second timeout to compilation and to each verifier. The C11 census is compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11` and `-lm`. The second verifier uses only Python integers and polynomial bit masks. A complete replay passed in under 20 seconds with **0 errors**. No numerical tolerance enters any claim.

### 4.1 Real integer controls

Here $g=\gcd(D,Q)$. In the last column $T_5$ counts rotations admitting the exact rooted transfer $Q\mapsto5Q$ at unchanged $(q,K,S)$. The inverse $Q\mapsto Q/5$ had zero hits on all these cycles as well. Each row was obtained by iterating until the first return and recomputing every rotated numerator.

| Map | Root | $K,S$ | $D$ | $Q$ | $g$ | $b$ | $T_5$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $3x+1$ | 1 | 1,2 | 1 | 1 | 1 | 1 | 0 |
| $3x-1$ | 1 | 1,1 | −1 | 1 | 1 | 1 | 0 |
| $3x-1$ | 5 | 2,3 | −1 | 5 | 1 | 1 | 0 |
| $3x-1$ | 17 | 7,11 | −139 | 2363 | 139 | 1 | 0 |
| $3x+5$ | 1 | 1,3 | 5 | 1 | 1 | 5 | 0 |
| $3x+5$ | 19 | 3,5 | 5 | 19 | 1 | 5 | 0 |
| $3x+5$ | 23 | 3,5 | 5 | 23 | 1 | 5 | 0 |
| $3x+5$ | 187 | 17,27 | 5077565 | 189900931 | 1015513 | 5 | 0 |
| $3x+5$ | 347 | 17,27 | 5077565 | 352383011 | 1015513 | 5 | 0 |
| $3x+7$ | 5 | 2,4 | 7 | 5 | 1 | 7 | 0 |
| $5x+1$ | 1 | 2,5 | 7 | 7 | 7 | 1 | 0 |
| $5x+1$ | 13 | 3,7 | 3 | 39 | 3 | 1 | 0 |
| $5x+1$ | 17 | 3,7 | 3 | 51 | 3 | 1 | 0 |
| $3x+29$ | 3811 | 41,65 | 420491770248316829 | 55258418497115015011 | 14499716215459201 | 29 | 0 |

The 187 word is `11111211212321115`. Its numerator residues modulo 5 in order are
$$
 (1,4,1,4,1,4,3,2,3,1,4,3,3,1,4,1,4).
$$
Every rotation vanishes modulo $71\cdot14303$. The $3x+7$ primitive control is $5\to11\to5$. The scaled fixed point 7 has no bearing on primitive denominator seven. On the negative controls $D<0$, which disallows a positive return with offset $+1$. On the quintic controls $D$ must use $5^K$, and the numerator already absorbs all of it.

**Cross-check of the actual block identities.** On the six ordered pairs the counts of $Q_q(Y)=dQ_q(X)$ for $d=(1,-1,5,7)$ are $(0,0,6,0)$ for $q=3$ and $(0,0,0,0)$ for $q=5$. The rotated equation $8Q_q(Y')=dQ_q(X')-3D_q$ at index 8 gives $(0,0,1,0)$ and $(0,0,0,0)$. For the real $+7$ cycle, direct membership of $7Q$ gives zero hits. For negative $d$, the target $dQ$ is negative. The $d=1$ membership check alone is always the identity. These tests do not promote absence of a transfer to an obstruction to a single-map cycle.

### 4.2 Exhaustive near misses at the actual conductor

`census.c` generates all positive compositions of $S$ into $K$ parts at the upper critical signature through $K=17$, checks the count against $\binom{S-1}{K-1}$, and removes proper powers. The largest possible numerator in this range is less than $2^{S-K}3^K$ by $A_i\le S-K+i$, so even $5Q$ fits safely in 64 bits. Across 10,124,556 primitive rooted inputs there were 7,945 transfers and no unit-offset zero. These are counts of roots, not necklaces.

At $(17,27)$ let $f=Q\bmod D$ and $e=|(Q\bmod 2D)-D|$. Thus $f/D$ is the fractional part and $e/D$ the distance to the odd lattice. The circuit count $m_c=\#\{i:a_i>1\}$ counts cyclic odd runs in the shortcut word. Each minimum below is taken independently.

| $m_c$ | Roots | $\min f$ | $\min e$ | $\min b$ |
|---:|---:|---:|---:|---:|
| 1 | 17 | 639179 | 1009924 | 5077565 |
| 2 | 1224 | 15907 | 4078 | 5077565 |
| 3 | 24480 | 391 | 746 | 71515 |
| 4 | 199920 | 16 | 16 | 14303 |
| 5 | 779688 | 4 | 2 | 71 |
| 6 | 1559376 | 1 | 2 | 5 |
| 7 | 1633632 | 5 | 4 | 5 |
| 8 | 875160 | 3 | 2 | 71 |
| 9 | 218790 | 91 | 86 | 14303 |
| 10 | 19448 | 205 | 388 | 14303 |

- `11111312111121423` has $Q=213257731=42D+1$.
- `11111111412311124` has $Q=208180163=41D-2$.

Both have $g=1$. The second distance is optimal among nonzero odd-lattice misses because $Q,D$ are odd. **[P]** More generally a residue of $\pm1$ or $\pm2$ forces $g=1$. The best real approximation here gives the worst possible denominator.

Among the 3,103 transfer roots, 1,109 have both words bounded by 4. Exactly 2,479 improve $b$. Counting those by $g$ gives

| $g$ before | 1 | 71 | 14303 | 1015513 |
|---|---:|---:|---:|---:|
| Number | 2451 | 26 | 2 | 0 |
| $b$ after, if reached | 1015513 | 14303 | 71 | 1 |

The best attained change is $355\to71$. For example `11112211111322124` with $Q=201343331$ transfers to `12111224112222111`. The empty final cell is exactly the coincidence needed to convert a primitive $+5$ orbit here into a unit-offset return. The 187 and 347 cycles each supply 17 different roots, with disjoint node sets, exhausting the 34 inputs at $b=5$.

### 4.3 Convergent and low-circuit stress tests

The upper ends of runs in the exact mediant algorithm through denominator 190537 are
$$
 (K,S)=(5,8),(41,65),(306,485),(15601,24727),(79335,125743),(190537,301994).
$$
The signature $(17,27)$ is intermediate. The respective $D\bmod25$ for the last five listed convergents are $4,3,0,1,21$. Thus at four of these five signatures multiplication by five cannot improve a denominator even if it can be realized.

For one circuit we use $1^{K-1}(1+S-K)$. For two, concatenate the analogous words with parameters $(i,j)$ and $(K-i,S-K-j)$, where a pair denotes odd length and excess sum. We scan $1\le i<K,\ 1\le j<S-K$. These are circuit-rooted orientations, allowing repeated necklaces. By (1) the numerator is
$$
 (3^i-2^i)3^{K-i}+2^{i+j}(3^{K-i}-2^{K-i}).
$$
For both signatures the one-circuit case has $g=1$ and no transfer.

| $K,S$ | Two-circuit orientations | Maximum $g$ | Minimum $b$ | $T_5$ hits among scanned roots |
|---|---:|---:|---:|---:|
| 41,65 | 920 | 29 | 14499716215459201 | 6 |
| 306,485 | 54290 | 929 | $(2^{485}-3^{306})/929$ | 0 |

At $41,65$ the two independent minima $f,e$ were $728843172179753,138065602977272$. The unrestricted $b=29$ witness in Section 4.1 shows how much a small-circuit restriction can miss. The verifier accelerates decoding by grouping 12 shortcut bits. For a prefix of length 12 with $h$ odd positions and numerator $z_0$, $Q3^{-K}\equiv z_0 3^{-h}\pmod{2^{12}}$. All 4,096 keys are checked distinct. Subtract $3^{K-h}z_0$, shift right by 12 and repeat. The final shorter suffix uses the exact decoder of Section 1 after stripping any initial even steps.

### 4.4 Carry-free controls

Over $\mathbb F_2[t]$, a printed integer encodes the coefficients in increasing bit position. Replace 2 by $t$, 3 by $1+t$, 5 by $1+t^2$, and use polynomial multiplication and gcd throughout. For example offset 35 is $1+t+t^5$. The verifier enumerates the target images at each signature and checks every rotation.

| $q,d,x$ in bit notation | $K,S$ | $D,Q,g,b$ | Hits for $5Q$ | Hits for $dQ$ |
|---|---:|---:|---:|---:|
| 3,13,1 | 2,3 | 13,1,1,13 | 0 | 0 |
| 3,31,1 | 3,4 | 31,1,1,31 | 0 | 0 |
| 3,35,13 | 1,2 | 7,1,1,7 | 0 | 0 |
| 3,35,7 | 2,3 | 13,1,1,13 | 0 | 0 |
| 3,35,1 | 1,5 | 35,1,1,35 | 0 | 0 |
| 5,1,1 | 1,2 | 1,1,1,1 | 0 | 1 |
| 5,1,7 | 2,4 | 1,7,1,1 | 0 | 2 |

**[P]** At $t=1$ both polynomial multipliers vanish, $D(1)=1$ and the last summand gives $Q(1)=1$. The polynomial represented by 5 vanishes there. Thus multiplication by this polynomial can never give a target numerator, or cancel any factor of $D$. This is a specific algebraic failure of the factor-five construction in the carry-free model. The six block identities also give zero hits there for each tested offset $1,5,7,13,31,35$ at either multiplier.

### 4.5 Reflected and switched words

The two input lists follow `test27Row` in Wave 41B and `test30Word` in Wave 43B, with side $A=\{0,3,5,6\}$ and $B=\{1,2,4,7\}$. Index order below is 0 through 7. Both $T_5$ and the inverse test give zero hits at every rotation of every word in both lists.

| Test | $Q\bmod M$ in index order | $\gcd(Q,D)$ in index order |
|---|---|---|
| 27, $M=1015513$ | 0, 14303, 132557, 146860, 265114, 279417, 397671, 411974 | 1015513, 14303, 71, 1, 355, 5, 71, 1 |
| 30, $M=4879$ | 0, 2091, 861, 2952, 238, 2329, 1099, 3190 | 4879, 697, 287, 41, 119, 17, 7, 1 |

For Test 27 the replay checks the $411974-Q$ reflection, both prime marginals at rotations 0 and 1, and separation modulo 71 at rotation 2. For Test 30 it uses the three switches $(1,41),(1,61),(1,25)$ or their reversals between 301 ones and 204 ones followed by $69,27,84$. All 514-coordinate joint multisets agree separately at $7,17,41$. In both tests the zero counts modulo $M$ are $1,0$. Test 30 is a switch example. Its distinguished row still has an 801-bit denominator at the full $D$.

### 4.6 Constructed pairs

Here $h_X,h_Y$ are the gcds with $\Delta$ of the central numerators in (4) for $r>1$, or of the actual numerators for $r=1$. The last columns give exact bit lengths. The $r=15,105$ examples use the explicit coefficient rule and direct gcd verification, independently of the asymptotic residue selection in Section 3.

| $\ell,s$ | $r$ | $h_X,h_Y$ | $D$ | $g_X,g_Y$ | $b(X),b(Y)$ | $R$ |
|---|---:|---:|---:|---:|---:|---:|
| 147,233 | 1 | 1,5 | 226 | 1,3 | 226,224 | 1 |
| 2547,4037 | 1 | 71,355 | 4034 | 7,9 | 4027,4025 | 1 |
| 82,130 | 15 | 1,5 | 1949 | 784,787 | 1165,1163 | 1040 |
| 865,1371 | 105 | 1,5 | 143954 | 76783,76785 | 67172,67169 | 65808 |

The second sample directly verifies $Q(Y)-187D\equiv0\pmod{355^2}$ and $\gcd(b(Y),355)=1$. Its reduced starting value is therefore 187 modulo 355 since $\gcd(D,355^2)=355$. In the last sample $K=90825,\ S=143955$. Formula (8) is checked by exact integer division and gcd, with $R$ computed by multiplying the signed divisor factors of $U^r-V^r$. The largest examples use block concatenation and (1) for rotation, avoiding a quadratic table of large integers.

## 5. What remains

**[P]** In the paired family the precise question is whether the *common* denominator left after (2) disappears. At known repeated signatures one can match the rooted congruences (5) while proving a whole moving factor survives. In a coprime signature the proof of (8) has no analogous nonconstant block mode to evaluate. This is the gap between the two versions of the theorem. Even excluding every paired example would leave unpaired unit-offset words.

**Highest-leverage next step [H].** Test the following restricted lower bound for the coprime construction of Section 2.2 with first pair $P_2$, all later $P$'s equal to $P_{-1}$, and freely chosen $E$ switches. Does the minimum $b(Y)$ over these switches tend to infinity as $K$ grows along coprime upper critical signatures with $5\parallel D$? The exact arithmetic problem is simultaneous avoidance, for each fixed $B$, of
$$
  5\left(Q_{\rm base}+6^6\sum_{j\in J}2^{u_j}3^{v_j}\right)
                 \equiv0\pmod{D/\gcd(D,h)}
   \quad (1\le h\le B),
$$
where $Q_{\rm base}$ uses all $E_0$ on the $X$ side, and $J$ ranges over subsets of the specified switch positions. Equivalently one must exclude every pair $(J,h)$ satisfying the displayed congruence, since it means $b(Y)\mid h$. The weights come from a fixed near-balanced order, the alphabet is binary, and the modulus grows with the full signature. The finite-prime construction proves why replacing this modulus by a fixed set of local tests loses the issue. A proof would address this restricted family only. No step here turns it into a proof for arbitrary Collatz words.

**[C] First check of the restricted question.** For every coprime upper critical signature with $K\le413$, $1.584<S/K<1.586$, $5\parallel D$ and $a=27K-17S\le16$, the replay enumerates all $2^a$ switch subsets. It checks uniqueness of the resulting numerators and decodes a maximizing pair in each row. The last column measures the smallest denominator in bits, so the exact minimum is $D$ divided by the preceding column.

| $K,S$ | $a$ | Maximum $\gcd(D,Q(Y))$ | Bits of minimum $b(Y)$ |
|---|---:|---:|---:|
| 99,157 | 4 | 5 | 151 |
| 147,233 | 8 | 5 | 224 |
| 263,417 | 12 | 955 | 404 |
| 311,493 | 16 | 5 | 487 |
| 345,547 | 16 | 5 | 542 |
| 379,601 | 16 | 19895 | 585 |
| 413,655 | 16 | 29065 | 639 |

This is a falsification test on 266,512 choices. It gives no asymptotic lower bound.

**Frontier references.** The baseline is `docs/STATUS.md`, Tests 25–33 and 49, and `docs/METHODOLOGY.md`. The relevant in-repository antecedents are the Wave 39B height examples, Wave 41B primitive cyclotomic construction and Test 27, Wave 43B joint-vector examples, Wave 44A/B audit of the coprime hypotheses, Wave 22 function-field controls, Wave 45B's $3811$ witness and the Wave 57 critical-denominator census. The proofs above use no conjectural gcd, height or equidistribution estimate.

---

## Part II: Wave 202-Astra-B (`Test 503`) — Sharp Two-Sided Test, Unconditional Width-vs-Duration Theorem & Proposed `Test 28c`

# A sharp two-sided test for sparse steering, and an escaping map that keeps the true valuation

**Wave 202-Astra-B · No-divergence frontier**

## Executive verdict

* **[P]** A nonrepeating true Syracuse trajectory can stay in a fixed factor-two interval $[X,2X]$ for only $O(\log X)$ consecutive odd steps. The same bound holds for sufficiently slowly moving intervals. More generally, a true trajectory of order $j^p$ must have asymptotic log-width at least $1+(\log_2 3)/p$ around a smooth power law. This excludes the entire width-one mechanism of Sparse Test 28b.
* **[P]** There is a sharp tradeoff between matching the genuine future valuation word from each input and admitting the genuine inverse word into each output. For $1\le d\le47$, two forward and two backward steps together force the exact $+1$ edge in the interior. Either depth can be reduced to one and exponential escape becomes possible, even with sparse positive edits.
* **[P][C]** A stronger counterexample, provisionally called **28c**, has $d\in\{1,13,25,37\}$, agrees with $v_2(3x+1)$ **at every positive odd integer**, and has a nonrepeating ray of order $j^{32}$ with $3^j>2^{S_j}$ at every positive time. One version uses only valuations 1 and 2 on the ray. A second allows 3 and has positive entropy in **every** empirical limit of its shortcut parity sequence. Both preserve the spatial laws, summable initial-period variation, canonical transfer, positive attenuation, zero-frequency constant, positive ray flux and Fejér lower bound. The finite covering lemmas are computer-assisted. The passage to infinite rays and transfer limits is proved below.
* **[R]** Exact first valuations, a lower bound on orbit complexity, and all the listed bulk and flux identities together do not prove boundedness. The counterexamples still fail an exact inverse test.
* **[H]** Whether a genuine unbounded integer trajectory exists remains open. No argument here rules out wider, intermittent or exponentially growing true trajectories. No divergence claim for a particular $5x+1$ start is needed.

Throughout, **[P]** means a mathematical proof, **[C]** a finite exact computation, **[R]** a refuted implication and **[H]** an open proposition. The new proofs have no Lean formalization. “28c” is a local name for these constructions.

## 1. What the two controls actually do

Write $T(x)=(3x+1)/2^{v_2(3x+1)}$ on positive odd integers. Set $\lambda=\log_2 3$, $S_j=\sum_{i<j}a_i$ and $W_j=3^j2^{-S_j}$. The ordinary map of `Collatz/Statement.lean` inserts the even steps. An unbounded positive orbit has no repeated state and tends to infinity, since a repeat forces periodicity and a bounded set is finite. Boundedness of the odd subsequence is equivalent to boundedness of the whole orbit.

**Source map.** Wave 43A, `FejerAutocorrelationAndPerturbedTransferBarrier.lean`, defines the ray and the older, globally redirected Test 28. Wave 44's `Wave44RedTeamThirtyTestSynthesisAndSeparation.lean` summarizes Test 28. The sparse replacement and Mod-768 are in **Wave 45A**, `SparseMixingTest28bHarmonicRigidityAndCrossingCut.lean`, as recorded in the Test 28b row of `docs/STATUS.md`. The distinction matters for the off-ray map and the flux formula.

### Sparse Test 28b

**[P]** In the notation of `test28_ray_properties_and_non_repetition`, take
$$
H=12\cdot2^{80}+1,\quad P_j=\left\lfloor\log_2\frac{3^j128^{32}}{(128+j)^{32}}\right\rfloor,
\qquad a_j=P_{j+1}-P_j\in\{1,2\}.
$$
Starting at $r_0=H$, take the least integer strictly above $3r_j/2^{a_j}$ in class $5\bmod12$ for $a_j=1$ and $7\bmod12$ for $a_j=2$. Use $r_j\mapsto r_{j+1}$ there and $T$ everywhere else. The gap is in $(0,12]$, so $d_j=2^{a_j}r_{j+1}-3r_j$ is positive, odd, at most 47 and $1\bmod6$. The exact identity
$$
\frac{x_j}{W_j}=x_0+\sum_{i<j}\frac{d_i}{3W_i}                                      \tag{1}
$$
follows by subtracting successive terms. Here $W_j/(1+j/128)^{32}\in[1,2)$ and $r_j/W_j$ increases to $Q\in(H,H+4100]$.

**The loophole is the order of the choices.** The schedule is selected first. Rounding then manufactures the valuation. Already $H\equiv1\bmod8$ gives true valuation 2, whereas the ray starts with $(a,d)=(1,7)$. After a 1 the state is $5\bmod12$, forcing the next genuine valuation to be at least 2. After a 2 it is $7\bmod12$, forcing genuine valuation 1. Every equal adjacent pair therefore witnesses a wrong valuation. Among $K$ letters there are at least $\#2-\#1-1=2P_K-3K-1$ pairs of consecutive twos. Thus the lower asymptotic frequency of wrong first valuations is at least $2\lambda-3>0$.

For a word $w=(a_0,\ldots,a_{K-1})$ put $Q(w)=\sum_{i<K}3^{K-1-i}2^{S_i}$. Subtracting the true offset polynomial from the iterated affine identity gives
$$
2^{S_K}x_K-3^Kx_0-Q(w)=\sum_{i<K}3^{K-1-i}2^{S_i}(d_i-1).                         \tag{2}
$$
All summands are nonnegative. Small *relative* errors can be large enough to change the next low bits. The spatial transfer discrepancy instead averages to zero for each fixed depth. The conserved quantity includes the surviving boundary mass, so it permits escape. Section 5 proves these statements for a larger class of perturbations. Wave 45A's precise results are `sparse_test28b_spatial_laws_and_summable_variation` and `sparse_test28b_positive_flux_cutoff_and_fejer_energy`. Transfer starts from the constant density 1. The integer 1 itself stays fixed.

### Mod-768

**[P]** Wave 45A's `mod768_periodic_escaping_map` uses $x=r+6\cdot2^a t$, $U(x)=y_0+18t$, $d=2^a y_0-3r$.

| $a$ | $y_0$ | $r$ |
|---:|---:|---|
|1|5|1, 3|
|1|11|5|
|1|17|11|
|3|11|7, 9, 19|
|3|17|43, 45|
|5|11|21, 31, 33, 69|
|5|17|129, 165, 175, 177|
|7|17|$\{79,81,117,127\}+192\{0,1,2,3\}$|

**[C]** The partition covers the 384 odd classes exactly once, with counts $(256,80,32,16)$ at $(1,3,5,7)$, $\sum a=768$ and $1\le d\le1939$. **[P]** Every image is $5\bmod6$. Both such classes modulo 12 have valuation 1. Thus from the first image onward the multiplier is always $3/2$. Uniform input and actual occupation give different drifts. Its first density is $3\mathbf{1}_{5\bmod6}$, whereas the true density is 1 on $1\bmod6$, 2 on $5\bmod6$ and zero otherwise. The successive transfer densities have periods $2\cdot3^n$ but mean absolute increment $1/3$ over the next full period for $n\ge1$, including the even zeros. Mod-768 does **not** pass the sparse map's summability test.

## 2. A sharp test using both ends of an edge

For an observed positive odd path write $\delta_i=2^{a_i}x_{i+1}-3x_i-1$. This definition also tests controls with a different multiplier against the target.

* $F_L$ requires each observed word of length at most $L$ to be the true valuation word **from its actual start**.
* $B_b$ requires every such word of length at most $b$ to have a true positive odd realization **ending at its actual end**. Compute backwards by $z\mapsto(2^a z-1)/3$, rejecting nonintegrality. The intermediate states are free to differ from the observed ones.

**[P] Theorem 1.** For all complete windows the two tests are respectively equivalent to
$$
 2^{1+\sum_{t=i}^{i+l-1}a_t}\mid\delta_i\quad(1\le l\le L),\qquad
 3^h\mid\delta_i\quad(1\le h\le b,\ h\le i+1),                                     \tag{3}
$$
using only available future letters and indexing edges from zero. In particular at an interior edge the two tests force $2^{L+1}3^b\mid\delta_i$.

**Proof.** Two odd starts share a specified true word of total valuation $s$ if one realizes it and their difference is divisible by $2^{s+1}$. Necessity follows by subtracting the two affine identities and using odd endpoints. Sufficiency follows step by step because division by $2^a$ removes exactly $a$ powers of two from the difference. Dually, two odd endpoints share an inverse word of length $h$ precisely when they agree modulo $3^h$, given one realization. The inverse recursion divides their difference by 3 after multiplying by a power of 2. Each integral inverse is positive odd. The implication for any word follows inductively by stripping the last letter, with the remaining difference divisible by the next lower power of 3.

For one forward step the test is exactly $2^{a_i+1}\mid\delta_i$. For a longer word compare $T(x_i)$ with $x_{i+1}$, whose difference up to sign is $\delta_i/2^{a_i}$. The suffix is genuine from $x_{i+1}$ by induction. Apply the start criterion to that suffix. Backwards the first reconstructed state is $x_i+\delta_i/3$. Compare it to $x_i$ on the preceding $h-1$ letters by the endpoint criterion. This proves both directions, including the shorter boundary windows. ∎

**[P] Sharpness.** For $d\equiv1\bmod6$ and $1\le d\le47$, $(L,b)=(3,1),(2,2),(1,3)$ each forces a genuine edge wherever the windows fit. In fact $B_3$ alone suffices there by evenness of $\delta_i$. For $L,b\ge1$ the smallest possible cap permitting a nonzero **interior** discrepancy is exactly
$$
D=1+2^{L+1}3^b .
$$
For attainment start at a large odd $x$ with $x+1=2^{L+1}u$ and choose $d=1+(D-1)(u\bmod2)$. Then
$$
 y+1=2^L(3u+3^b(u\bmod2)).
$$
Thus $y+1$ is again divisible by $2^{L+1}$, $a=1$, and $y>3x/2$. Continue recursively and use $T$ elsewhere. Every future from an edited input stays on the ray, so (3) holds on **every** path, even those entering from outside. Infinitely many edits are necessary since repeated unedited ones exhaust $v_2(x+1)$. This gives the caps 25 for $F_2,B_1$ and 37 for $F_1,B_2$. The conclusion at a larger depth concerns the tail, since early inputs may lack pasts.

**[P] A global inverse obstruction.** For bounded positive $d\equiv1\bmod6$ put $g(x)=x+(d(x)-1)/3$. Then $(a(x),U(x))=(v_2(3g(x)+1),T(g(x)))$. Consequently injectivity of the **labelled** image $(a,U)$ equals injectivity of $g$. If the edits have zero lower density, this forces $g$ to be the identity. Indeed any moved point would generate a strictly increasing chain of moved points under $g$ with bounded gaps, by injectivity. This is impossible at zero lower density. For 28b the collision is $H,H+2$ and for Mod-768 it is $1,3$. Constant-affine controls are injective with their own multiplier, so injectivity alone cannot identify the target among them. Equation (3) uses the actual target coefficients.

**[R]** This is a sharp identification test in a specified class. Enforcing identity of the map supplies no general descent theorem.

## 3. An orbitwise obstruction to narrow excursions

**[P] Theorem 2 (width versus duration).** Consider a segment of a true orbit with pairwise distinct odd states, all comparable to $X\to\infty$. Suppose
$$
g(i)\le\log_2 x_i\le g(i)+D
$$
throughout it, for a fixed $D\ge0$. Suppose the oscillation of $g$ on every $O(\log X)$ consecutive indices is $o(1)$ uniformly. For $D\ge1$ the number of edges is at most
$$
 O(\log X)+X^{(D-1)/\lambda+o(1)}.                                                \tag{4}
$$
For $D\le1$ and oscillation $o((\log X)^{-9})$ the bound is $O(\log X)$. In particular it holds on a fixed octave. A true escaping orbit satisfying $c j^p\le x_j\le C j^p$ eventually, $p>0$, must have
$$
 \log_2(C/c)\ \ge\ 1+\lambda/p.
$$

**Proof.** Take $r=\lceil\log_3(C_0X)\rceil+1$ where $x_i\le C_0X$. If the segment has fewer than $r$ edges the result already holds. No length-$r$ valuation word occurs twice. By (2), a repeated word implies $2\cdot3^r$ divides the difference of its two odd endpoints. This is the repeat principle behind Test 250. The new constraint is how few distinct words the moving interval admits.

For a word starting at $i$, put $\theta=\log_2 x_i-g(i)\in[0,D]$. For $1\le t\le r$,
$$
 S_{i+t}-S_i\in[\theta+t\lambda-D-\epsilon,\ \theta+t\lambda+\epsilon],
$$
where $\epsilon$ is the local oscillation plus $O(r/X)$ by summing $\log_2(1+1/(3x))$. First consider $D<2$. For large $X$ each interval contains at most two integers. As $\theta$ varies there are $O(r)$ cells including boundary points on which all the candidate sets are fixed. A double choice requires $\theta+t\lambda$ modulo 1 to fall in an arc of length $D-1+2\epsilon$ when $D\ge1$. At most $(D-1+o(1))r$ indices do so, uniformly in $\theta$. Indeed the normalized nonzero exponential sums of this irrational rotation tend to zero by the geometric sum formula. Continuous upper and lower approximations to a fixed interval give equidistribution, and enclosing arbitrary arcs by intervals with endpoints on a fixed fine grid gives uniformity. Each list of partial sums fixes the word. Multiplying the cell count by the choice bound proves (4).

For $D\ge2$, write $m=\lfloor D\rfloor$. At most $m+1$ choices are possible per index, with the extra choice above $m$ confined to an arc of length $D-m+2\epsilon$. The exponent in the list count per letter is at most $\log_2 m+(D-m)\log_2(1+1/m)+o(1)\le D-1+o(1)$. This proves the same bound.

For the sharper case use Wave 41A's proved inequality `distToInt_mul_log2_three_ge_pow_nine`
$$
 \|h\lambda\|_{\mathbb R/\mathbb Z}\ge \log_2(4/3)\,h^{-9}\quad(h\ge1).              \tag{5}
$$
At width at most 1 an arc of length $2\epsilon$ covers every possible double choice and can contain at most one of the $r$ phases. Hence only $O(r)$ lists occur. For a fixed octave one can even avoid (5). There $\epsilon=O(r/X)$, and any two phase indices separated by $1\le h\le r/2$ have distance $\gg3^{-h}\gg X^{-1/2}$, by $|3^h-2^k|\ge1$ at the nearest exponent $k$. Thus at most two phases can fall in the arc, still giving $O(r)$ lists.

For the last assertion use $[N,2N]$, $X=N^p$ and $g(i)=\log_2 c+p\log_2 i$. Its local oscillation is $O((\log N)/N)$. Comparing $N$ with (4) gives the stated bound. ∎

**[P] Consequences.** For 28b, $r_j/(1+j/128)^{32}$ eventually lies between $Q-\epsilon$ and $2Q$ for any $\epsilon>0$. The limiting width is at most 1. A true escaping orbit tracking this profile would require width at least $1+\lambda/32$. Even the *same tail valuation schedule* from another true start is impossible. By (1) it would produce the same profile up to a new limiting factor, since the reciprocal weights are summable. Mod-768 instead stays in the all-1 word, excluded by the exact identity $T(x)+1=3(x+1)/2$ on that branch. A true run of ones has exactly $v_2(x+1)-1$ steps.

**[P] An entropy version.** In shortcut time one odd step is $(3x+1)/2$ and an even step is $x/2$. If a true escaping trajectory satisfies $x_j=O((1+j)^p)$ in odd time, every subsequential empirical limit of shortcut parity has entropy at least $1/p$ bits per halving. Indeed the first $2N$ shortcut states are distinct and $O(N^p)$, including the intervening even states. Equal binary parity words of length $r$ imply congruence of their starts modulo $2^r$ by subtraction of the affine recurrences. For $r=\lceil p\log_2 N\rceil+O(1)$ with a sufficiently large constant, the $N$ windows starting in the first $N$ positions are distinct. A uniformly sampled window has entropy $\log_2 N$. Split it into length-$l$ blocks and a remainder. By subadditivity this entropy is at most $\lfloor r/l\rfloor(H_l+o(1))+l$ along a converging subsequence, since shifting the starting sample by at most $r$ changes each fixed block distribution by $O(r/N)$. Here $H_l$ is the limit's length-$l$ entropy. Divide by $r$, then take the infimum over $l$. The limit is stationary by telescoping. ∎

The word separation and width arguments also apply to fixed tripling offsets with bounded absolute value on distinct large states. They do not distinguish the signs. The target coefficients in (3) distinguish both shifted controls already in the inverse step. The next construction tests the gap between these mechanisms.

## 4. Proposed Test 28c

### 4.1 Finite steering with the genuine valuation at every input

**[P]** Let $a=v_2(3x+1)$ and allow the arrow
$$
 x\longmapsto T(x)+6t,\qquad d=1+6\cdot2^a t,\qquad 0\le t<2^{3-a},\quad a\in\{1,2,3\}.  \tag{6}
$$
The successor is odd, so the valuation is unchanged. All four offsets lie in $\{1,13,25,37\}$. We will return repeatedly to $x\equiv3\bmod4$ (valuation 1). A boost uses valuation word $112$ for bit 0 and $121$ for bit 1, then returns to valuation 1. From valuation 1 the four successors cover all odd classes modulo 8, permitting either next letter. From valuation 2 the two successors differ by 6, permitting next letter 1. Choose the least admissible $t$ each time. Both boosts multiply $W$ by $27/16$.

**[C] Cover lemma.** From every returning state a block ending at another returning state exists with the following guarantees.

* **P2** uses only 1 and 2, length at most 17, with total $s$ satisfying $2^s>3^k$ for length $k$.
* **P3** uses 1, 2 and 3, length at most 7, total $s\le12$, with $3s\ge5k$.

Here is the entire finite recursion, independent of the size of the integer orbit. At budget $s$ keep $x$ modulo $4\cdot2^s$. Let $J_s(x)$ be the set of possible lengths, with $J_0(x)=\{0\}$ on $3\bmod4$ and empty otherwise. For $s>0$ compute $a=v_2(3x+1)$ on the representative. Return the empty set if $a>s$ or $a$ exceeds the alphabet cap. Otherwise take
$$
 J_s(x)=\bigcup_{0\le t<2^{3-a}}\left(1+J_{s-a}\left((T(x)+6t)\bmod(4\cdot2^{s-a})\right)\right).
$$
A lift adding a multiple of $4\cdot2^s$ preserves every allowed valuation and changes the successor by a multiple of $4\cdot2^{s-a}$. Thus the recursion is exact even when a rejected representative has very high valuation.

Start with residue 3 modulo 4. At each row lift only the unresolved residues to modulus $4\cdot2^s$, accepting when $k\in J_s$. Use the first successful row and lexicographically least witness.

| P2 $(s,k)$ | tested | unresolved | P3 $(s,k)$ | tested | unresolved |
|---|---:|---:|---|---:|---:|
|5,3|32|16|4,2|16|12|
|8,5|128|30|5,3|24|4|
|13,8|960|442|7,4|16|6|
|16,10|3,536|214|9,5|24|8|
|21,13|6,848|2,116|10,6|16|1|
|24,15|16,928|58|12,7|4|0|
|27,17|464|0| | | |

The P2 verifier replays 360,356 arrows of 26,020 witnesses, checks the residue classes are prefix-free and sums their sizes at precision 29 to $2^{27}$. The P3 verifier checks all 4,096 lifts at precision 14 against 69 witnesses. The cover asserts existence for all input lifts. The controller truncates each witness at the **first** nonempty prefix satisfying its respective inequality and returning to valuation 1. This makes the block endpoints recoverable from the letters and the following letter.

### 4.2 From finite blocks to a single infinite map

**[P] Theorem 3, using the cover lemma.** Set $M=2^{161}-1$, $G_j=(1+j/512)^{32}$ and start at $x_0=M$. At each block boundary $j$ choose a boost if $W_j<512G_j$, otherwise a contraction from the chosen cover. Feed the boosts any infinite binary string. Then
$$
 W_j>1\ (j>0),\qquad \tfrac{1}{2} G_j<W_j<2^{21}G_j,\qquad x_j\asymp G_j .
$$
All states are distinct. Defining (6) on the resulting ray and $T$ elsewhere therefore gives a time-independent map satisfying $F_1,B_1$ globally, fixing 1, with $O(X^{1/32})$ possible edits through $X$.

**Proof.** The ratio $W/G$ starts at 1. At block boundaries the ratio stays in $[1,1024)$. Indeed every boost increases the boundary ratio since $(515/512)^{32}<27/16$, and ends below 1024. Contractions decrease the boundary ratio. Within a P2 contraction the multiplier is at least $(3/4)^{17}$. Within a P3 contraction it is at least $3^4/2^{12}$, by using $a\le3$ through length 4 and $s\le12$ thereafter. Both lower bounds multiplied by 512 exceed $(529/512)^{32}$. Hence contraction prefixes have $W/G>1$. Every nonempty boost prefix has multiplier greater than 1 and its $G$ ratio is below 2. This proves the lower bounds. The upper bound follows from $1024(3/2)^{17}<2^{21}$. Equation (1) gives $M\le x_j/W_j\le M+(74/3)\sum_iG_i^{-1}<\infty$.

Suppose $x_i=x_{i+h}$ with $h>0$. Since (1) increases strictly, $W_{i+h}<W_i$. The bounds imply $(1+h/(512+i))^{32}<2^{22}$, so $h<512+i$. By (5) and (1),
$$
 \frac{\log(4/3)}{h^9}\le\log\frac{W_i}{W_{i+h}}
 \le \frac{74h}{3M G_i}.
$$
This is impossible since $h^{10}/G_i\le512^{10}$ and $74\cdot512^{10}/(3M)<1/4<\log(4/3)$, with natural logs here. Each image is prime to 3 by (6), as is $M$. The ray is a valid set of distinct sources and its counting bound follows from $x_j\ge MG_j/2$. ∎

### 4.3 A single ray with positive empirical entropy

**[P] Theorem 4.** For P3 feed the concatenation of all binary words in increasing length, then lexicographic order, including leading zeros. Every empirical limit of its shortcut parity has entropy at least
$$
 \frac{5}{3\lambda}-1 > \frac{1}{20}\quad\text{bits per halving}.                     \tag{7}
$$
This exceeds the $1/32$ necessary floor in Section 3. Entropy here is that of empirical shift limits. It is not algorithmic randomness or a count of paid edits.

**Proof.** The feed is normal. For fixed word length $l$, a uniform $m$-bit word has the expected frequency $2^{-l}$ at internal starts, with variance $O_l(1/m)$ since disjoint indicators are independent. Thus all but a vanishing fraction of the complete list have frequency within any fixed tolerance. Even for a partial list, the total exceptional length is $o(m2^m)$, negligible compared to the previous levels of order $m2^m$. Crossings of word boundaries and the last partial word are negligible. This proves the claimed frequencies.

Over any interval of $k$ whole-block letters (odd steps), write $s$ for its halvings and $B$ for its number of boosts. Then
$$
 5k/3-B\le s\le\lambda k+22 .
$$
The left inequality charges exactly one unit of deficit per boost. The right follows from $W_{i+k}/W_i>2^{-22}$ by monotonicity of $G$. Hence $B\ge(5/(3\lambda)-1)s-O(1)$. Gaps between boosts are uniformly bounded. The numerical comparison in (7) follows from $3^{1000}<2^{1585}$.

For clarity, decoding in a window of unknown position costs only polynomially many possibilities. Shortcut parity is the concatenation of $10^{a-1}$ for each letter $a$. In a length-$m$ window start at its first complete boost, at bounded distance from the left end, and discard a bounded suffix to allow lookahead. For each possible initial offset the letters and their partial sums $s_t$ are known. At a boundary $t$ letters after this boost starts at odd index $i$, the decision is
$$
 W_i^{1/32}(3^t/2^{s_t})^{1/32}
   < 512^{1/32}(1+(i+t)/512).
$$
These are at most $m$ affine line tests in the two unknowns $W_i^{1/32},i$. They have $O(m^2)$ sign patterns, including equality, since each new line meets at most all earlier lines. For each pattern, boost words are explicit and the first admissible contraction endpoint is determined by the letters. Consequently a given parity window permits only $O(m^2)$ feed words of length $b_m=\lfloor(5/(3\lambda)-1)m\rfloor-O(1)$ starting at that boost.

Each boost index can serve only boundedly many starting positions. By normality, at fixed $m$ the upper limiting frequency of this parity window is at most $C m^2 2^{-b_m}$, since there are at most as many boosts as shortcut steps. Thus every empirical limit has length-$m$ entropy at least $b_m-O(\log m)$ by the largest-atom bound. Divide by $m$ and pass to the limit. ∎

## 5. Why the stronger examples retain the analytic obstruction

**[P] Theorem 5.** Let $V$ agree with $T$ outside a distinct escaping ray $R=(r_j)$ of odd units modulo 3. Assume $V(r_j)=r_{j+1}$, bounded positive offsets, and $\#(R\cap[1,X])=O(X^{1/32})$. Both polynomial maps and the sharp exponential examples satisfy these conditions. They inherit the spatial laws and summable initial-period variation. With the canonical discounted transfer and the Wave 45A normalization, they satisfy
$$
 S_V(0)+\widehat\mu_V(0)=\tfrac{1}{2}\log(4/3),\qquad
 F_R>0,\qquad \liminf_{L\to\infty}E_L(V)\ge F_R^2.
$$

**Established inputs.** We use the following results for the *unedited* system only. They are stated here to make the dependencies explicit.

1. Wave 6 `tao_prop_1_14` and Wave 23's Fourier decay, also stated for the spatial law in Wave 45A. The genuine densities $\rho_n$ are $2\cdot3^n$ periodic on odds, $3^n$ times the Syracuse probability law, $\rho_n\le2^n$, and $\Delta_n=\rho_{n+1}-\rho_n$ has zero period mean and mean absolute value $O_A(n^{-A})$. The law's primitive Fourier coefficients are $O_A(n^{-A})$.
2. Wave 34A `source_l1_summable` and `syracuse_density_pointwise_limit_exists`. With $A,E_n$ defined below, $\sum_n\|AE_n-E_{n+1}\|_1<\infty$, and $\rho_n(y)\to h(y)\ge\beta>0$ on odd units modulo 3.
3. Waves 40A and 41A, `twisted_mellin_telescoping_and_conservation_law`, `norm_twistedCutoffConst_le` and `fejerWeightSum_tendsto_one`. The genuine cutoff $C_T$ defined below has $C_T(0)=\frac12\log(4/3)$ and $|C_T(\ell)|\ll\|\ell\lambda\|\log(2+|\ell|)$ for $\ell\ne0$. The indicated Fejér weights have total mass tending to 1.

### Spatial comparison

For $U=T,V$ put
$$
 L_U f(y)=\sum_{Ux=y}3\,2^{-a(x)}f(x),\qquad
 P_U f(y)=\sum_{Ux=y}p_U(x)f(x),\qquad p_U(x)=\frac{3x}{3x+d(x)}.
$$
All sums are over positive odds. Then $\rho_n^U=L_U^n1$, and $P_U^n r(y)=\rho_n^U(y)/y$ for $r(x)=1/x$. Write $A=P_T$ and $P=P_V$. These pushes contract $\ell^1$. The ray count gives $\sum_{x\in R,\ x>X}1/x=O(X^{-31/32})$ by dyadic summation.

Expand $L_V^n-L_T^n$ at its single operator difference with $k$ perturbed steps after the changed edge. A source $x\in R$ contributes on either branch along one path, with incoming density at most $2^{n-1-k}$. Its outgoing product through the next $k+1$ steps is at most $(3/2)^{k+1}$ and also at most $y/x$ by the discount identity. For $y\le X$, sum the first bound over $x\le X$ and $X/x$ over $x>X$. Summing the resulting geometric series gives
$$
 X^{-1}\sum_{y\le X}|\rho_n^V(y)-\rho_n(y)|\ll 2^n X^{-31/32}.
$$
At fixed $n$ the same normalized difference tends to zero on each residue class, giving exactly the same limiting law and Fourier coefficients. At $X=2\cdot3^{n+1}$ both adjacent errors are summable since $2^{32}<3^{31}$. Add the genuine variation. There is no assertion of pointwise periodicity for $V$.

### Localized sources and positive first-entry mass

Put $E_n(y)=\mathbf{1}_{y\ge3^n}\Delta_n(y)/y$. For $B=P$ or the killed push $B=A^\circ$ obtained by deleting the outgoing true edges of $R$, define
$$
 b_n^B=B^{n+1}r-B^nr,\qquad
 q_0^B=(B-A)r,\qquad q_{n+1}^B=BE_n-E_{n+1}.
$$
Direct induction, starting with $E_0=Ar-r$, gives
$$
 b_n^B=E_n+\sum_{j=0}^n B^{n-j}q_j^B .                                           \tag{8}
$$
The sources have finite total absolute mass. Indeed $q_0^B$ costs at most $2\sum_R1/x$, and beyond the genuine source bound the extra cost at $n+1$ is $O(2^n\sum_{x\in R,\ x\ge3^n}1/x)$, summable. For any fixed $y$, $E_n(y)$ eventually vanishes. A unit packet can visit $y$ with total discounted mass at most $(1-p_V(y))^{-1}$ for $P$, by discounting on each departure. The killed push has the same bound with true discounts. Thus (8) gives pointwise absolute summability of increments and nonnegative limits $H_B(y)=\lim B^n r(y)$.

For $A^\circ$ any packet visits $R$ at most once. Since also $\sum_n\sum_R|E_n|<\infty$, the functions $(A^\circ)^n r$ restricted to $R$ have summable total variation in $\ell^1(R)$, with a summable common majorant. Write $e_j=H_{A^\circ}(r_j)$. To see $\sum e_j>0$, decompose $A^n r(r_0)$ by the first visit to $R$, at $r_j$ with $t$ steps remaining. The contribution is
$$
 ((A^\circ)^{n-t}r)(r_j)\,\mathbf{1}_{T^t r_j=r_0}\,p_T^{(t)}(r_j)
 \qquad(0\le t\le n),
$$
where $p_U^{(t)}$ denotes the product along $t$ edges. The sum of the last two factors over $t$ is at most $3r_0+1$ by the visit bound. Dominated convergence gives $0<h(r_0)/r_0\le(3r_0+1)\sum_j e_j$. Since $\sum_R1/x<\infty$ and $d$ is bounded, every infinite ray discount product is positive. Hence
$$
 F_R=\sum_j e_j p_V^{(\infty)}(r_j)>0.
$$
In fact $H_P(r_m)=\sum_{j\le m}e_j p_V^{(m-j)}(r_j)$ by the same decomposition, since the ray never repeats. Its limit as $m\to\infty$ is $F_R$.

### Conservation and the resonant energy

Write $\tau=2\pi\ell/\log 2$, $\chi(x)=x^{i\tau}$, $\omega=3^{-i\tau}$ and
$$
 \Lambda_U(x)=1-p_U(x)(1+d(x)/(3x))^{i\tau}.
$$
Then $\Re\Lambda_U\ge1/(3x+1)$ and $\chi(x)\Lambda_U(x)=\chi(x)-\omega p_U(x)\chi(Ux)$. Pairings below are sums without conjugation. Define
$$
 C_U=\langle\chi,b_0^{P_U}\rangle+\langle\chi\Lambda_U,r\rangle,\qquad
 S_V=\left\langle\chi\Lambda_V,r+\sum_{n\ge0}\omega^n b_n^P\right\rangle .
$$
The first pairing in $C_U$ uses increasing cutoffs. It converges by period cancellation for $T$ and an $\ell^1$ difference for $V$. The change of the second pairing is $-\omega\langle\chi,q_0^P\rangle$, so
$$
 C_V-C_T=(1-\omega)\langle\chi,q_0^P\rangle .                                     \tag{9}
$$
This is exactly why the zero-frequency constant survives. The loss pairings are absolutely summable. For fixed $\ell$, $|\Lambda_V|\ll_\ell1-p_V$ by $|1-e^{it}|\le|t|$ and bounded offsets. Each packet spends at most its initial absolute mass in discounted losses. The exterior terms cost $O_\ell((2/3)^n)$.

For completeness, $\langle\chi,E_n\rangle\to0$. On $[3^n,2\cdot3^{n+1})$ bound by a constant times the mean absolute increment. On subsequent whole periods subtract the left-end value of $\chi(y)/y$, using zero mean. The derivative bound $(1+|\tau|)/y^2$ gives a summable inverse-square multiple of that mean. Also $\langle\chi\Lambda_V,E_n\rangle=\langle\chi,E_n\rangle-\omega\langle\chi,PE_n\rangle$ with increasing cutoffs. To justify changing input to output cutoffs for $T$, each fixed valuation class $a$ runs over one odd progression of step $2^{a+1}$, so $\Delta_n$ on it has zero period mean. On this progression the changed cutoff runs between $X$ and $(2^aX-1)/3$, and the weight after factoring out $\Delta_n$ is a constant phase times $(x+1/3)^{-1+i\tau}$. Partial summation makes the difference tend to zero for fixed $a$. For $a\ge2$ the absolute cost is $O_n((1+a)2^{-a})$ by progression spacing and $x\ge(2^a-1)/3$. This allows summation over $a$. The edits cost an absolutely summable difference.

Now telescope (8). The exterior loss series equals $\langle\chi,E_0\rangle-\sum_{j\ge1}\omega^j\langle\chi,q_j^P\rangle$. Each packet started at $z$ has boundary value
$$
 L_\ell(z)=\lim_{t\to\infty}\omega^t p_V^{(t)}(z)\chi(V^tz).
$$
If its limiting discount is zero the limit is zero. Otherwise (1) gives $L_\ell(z)=p_V^{(\infty)}(z)\chi(z/p_V^{(\infty)}(z))$ since $\chi(2)=1$. Telescoping the packet losses cancels the positive-index exterior sources and gives
$$
 S_V+\widehat\mu_V=C_V,\qquad
 \widehat\mu_V=\sum_{j,z}\omega^j q_j^P(z)L_\ell(z).
$$
This absolutely convergent boundary sum must be retained.

To check that the signed sources cannot cancel the ray in the resonant mean, call a packet surviving when its infinite discount is positive. Group surviving packets by eventual meeting, allowing different meeting times. In a group choose one forward orbit $y_t$ as representative. It cannot repeat, as a cycle has zero infinite discount. Every packet in the group reaches every sufficiently late $y_t$ exactly once. In (8), summing over $n$ at $y_t$ gives $H_P(y_t)$ as the sum of discounted arrivals plus $r(y_t)+\sum_nE_n(y_t)$. The latter equals $\rho_{1+\lfloor\log_3 y_t\rfloor}(y_t)/y_t=o(1)$ by the $2^n$ bound. Packets arriving there necessarily have positive limiting discount because the representative does. Dominated convergence over the summable sources shows that the group coefficient
$$
 F=\sum_{(j,z)\text{ in group}}q_j^P(z)p_V^{(\infty)}(z)=\lim_t H_P(y_t)\ge0.
$$
For the selected ray this is $F_R$. Within each group the phases $\chi(z/p_V^{(\infty)}(z))$ differ from the representative phase by integer powers of $\omega$, by the one-step relation for $L_\ell$.

Use $m=\max(1,\lfloor L^{1/10}\rfloor)$, $K_m(u)=m^{-1}|\sum_{k<m}e^{2\pi iku}|^2$, and weights
$$
 w_L(\ell)=L^{-1}(1-|\ell|/L) K_m(\ell\lambda)\quad(|\ell|<L),
 \qquad E_L(V)=\sum_\ell w_L(\ell)|S_V(\ell)|^2
$$
with weights zero elsewhere and $k$ starting at 0. In this weighted norm $1-\omega$ has squared norm at most $4/m$ by geometric summation. Thus $C_V$ tends to zero in norm by (9) and the genuine cutoff bound, since $\|u\|_{\mathbb R/\mathbb Z}\ll|1-e^{2\pi iu}|$, $\log^2(2+L)/m\to0$ and the zero mode weighs $m/L$. Every fixed power of $\omega$ can be replaced by 1 with vanishing norm error. Truncate the absolutely summable sources first and use bounded total weight for the tails. This replaces $\widehat\mu_V$ by the sum of one representative phase per group with nonnegative coefficients $F$. Its squared norm is at least $F_R^2\sum_\ell w_L(\ell)$ because the Fourier transform of the weights is a nonnegative sum of translates of $K_L/L$ by expansion of $K_m$. Total weight tends to 1. The triangle inequality proves the asserted lower bound. ∎

## 6. Exact computational control matrix

**[C]** The replay uses C11 and Python integer arithmetic, including rational comparisons for the moving interval. It never takes a floating-point logarithm. For 28b, $P_j$ is the integer bit length of $\lfloor 3^j 128^{32}/(128+j)^{32}\rfloor$ minus one. The genuine fallback uses the ray's lower growth bound to certify nonmembership, without assuming the ray is monotone. Mod-768 is evaluated from the eight rows, including the full $t$ dependence. The transfer calculation checks the periods and absolute increments through $n=6$.

### First descents and rational shadows

For $3x+1$ define $k$ as the first odd step with $x_k<x_0$ and $c$ the first with $2^{S_c}>3^c$. Peak is taken through $k$, including the start. These are odd-step statistics, distinct from full stopping times.

**[C]** Exhaustive scan of all 524,287 odd starts $3\le x<2^{20}$ found $c=k$ throughout this range. The largest $k$ was 115, the largest $S_k$ was 183, and the largest peak ratio was $5734125917/159487$. The longest initial string over $\{1,2\}$ before another valuation or arrival at 1 had 51 letters from 917161. That start already decreases on step 1. Restricting the alphabet does not impose positive drift.

| True start | $c=k$ | $S_k$ | peak index | longest run of ones through $k$ |
|---|---:|---:|---:|---:|
|27|37|59|32|5|
|1027431|115|183|100|6|
|159487|45|78|31|12|
|$H$|1|2|0|0|
|$2^{161}-1$|420|667|160|160|
|$2^{1024}-1$|2565|4070|1023|1023|
|$2^{193}-5$|199|317|135|6|

**[P]** At $2^m-1$ the first $m-1$ ones end at $2\cdot3^{m-1}-1$, with next valuation $1+v_2(3^m-1)$. At $m=1024$ this is 13. On word $12$, $T^2(x)+5=9(x+5)/8$. The genuine negative anchor $-5$ has word $12$, so $2^{193}-5$ realizes exactly 64 initial pairs by the start criterion. The next state $2\cdot9^{64}-5$ is $1\bmod4$. Thus single repeated expanding patterns end for a specific arithmetic reason. **[R]** Their termination does not force an arbitrary concatenation to descend. Even an arbitrarily long prescribed finite word is realizable by lifting its unique odd starting residue. Existence of that residue follows recursively by inverting each affine branch modulo the required power of two, where 3 is a unit.

### Pointwise tests

**[C]** Each entry in the last two columns counts failures of exactly the indicated window length. There are $n-l+1$ windows of length $l$. The number $e$ counts edges with nonzero target discrepancy, so it also counts all quintuple edges. The tests use the target inverse even for other multipliers. The first three rows stop at descent. Remaining rows have $n=4096$. The exponential examples start at $M$ and use the construction in Section 2.

| Map and start | $n$ | $S_n$ | endpoint bits | $e$ | $F_1,F_2,F_3$ failures | $B_1,B_2,B_3$ failures |
|---|---:|---:|---:|---:|---|---|
|True 27|37|59|5|0|0, 0, 0|0, 0, 0|
|True 1027431|115|183|20|0|0, 0, 0|0, 0, 0|
|True $M$|420|667|160|0|0, 0, 0|0, 0, 0|
|28b $H$|4096|6330|246|2752|1410, 3232, 3771|0, 2151, 3206|
|Mod-768 from 1|4096|4096|2399|2080|2080, 3113, 3617|0, 2079, 3112|
|$5x+1$ 7|4096|8246|1268|4096|4096, 4095, 4094|2726, 3629, 3957|
|$5x+1$ 13|4096|9556|6|4096|4096, 4095, 4094|2731, 4095, 4094|
|$3x-1$ 5|4096|6144|3|4096|4096, 4095, 4094|4096, 4095, 4094|
|$3x-1$ 17|4096|6436|5|4096|4096, 4095, 4094|4096, 4095, 4094|
|$3x+5$ 187|4096|6502|11|4096|1445, 4095, 4094|4096, 4095, 4094|
|$F_2,B_1$ cap 25|4096|4096|2558|1929|0, 0, 1928|0, 1929, 2902|
|$F_1,B_2$ cap 37|4096|4096|2558|1928|0, 1928, 2901|0, 0, 1928|
|28c P2 $M$|4096|6381|273|2382|0, 2368, 3397|0, 2067, 3136|
|28c P3 $M$|4096|6381|273|2252|0, 2161, 3282|0, 1960, 3053|

For P2 the last block crossing the sample boundary ended at step 4,098. The decoder recovered 309 bits through that step. P3 decoded 610 in 4,096. P3 used offsets $1,13,25,37$ respectively 1,844, 811, 1,149 and 292 times. Neither version dropped below its start. The equal displayed $S_n$ is not an equality of words.

### Repeat and width checks

**[C]** Here $r$ is the longest repeated valuation word, overlaps allowed, and $r_*$ the largest nonnegative $r$ allowed by $2\cdot3^r\le\max x-\min x$ (zero if necessary). The latter tests the target, so a comparison for multiplier 5 is diagnostic only. For revisited states the distinctness hypothesis fails. Columns $A,A'$ count the longest consecutive interval in edges on which the maximum is at most twice the minimum, using $x_i$ and $x_i/(128+i)^{32}$ respectively. $p_{12}$ counts distinct length-12 valuation words. These finite statistics do not estimate a limiting entropy.

| Map and start | $r$ | $r_*$ | $A$ | $A'$ | $p_{12}$ |
|---|---:|---:|---:|---:|---:|
|True 27|6|6|6|9|26|
|True 1027431|11|19|5|11|104|
|True 159487|11|19|3|7|34|
|True $M$|159|159|7|7|261|
|True $2^{1024}-1$|1022|1022|8|8|1534|
|True $2^{193}-5$|126|129|7|7|73|
|28b $H$|488|154|29|4096|84|
|Mod-768 from 1|4095|1512|1|3|1|
|$5x+1$ 7|13|799|9|9|4072|
|$5x+1$ 13|cycle|—|0|1|3|
|$3x-1$ 5|cycle|—|4096|47|2|
|$3x-1$ 17|cycle|—|3|6|7|
|$3x+5$ 187|cycle|—|4|8|17|
|$F_2,B_1$ cap 25|4095|1612|1|4|1|
|$F_1,B_2$ cap 37|4095|1612|1|4|1|
|28c P2 $M$|35|171|22|20|851|
|28c P3 $M$|27|171|10|20|1648|

**[P][C] Control interpretation.** For either odd multiplier and a fixed odd offset, $v_2(qx+d)=a$ selects one odd class modulo $2^{a+1}$, of relative frequency $2^{-a}$. The geometric reference mean is 2, so the mean log multiplier has opposite signs at 3 and 5. The sample from 7 under $5x+1$ kept $5^j>2^{S_j}$ for 4,096 steps. The sampled cycle lengths from 13, 5, 17 and 187 in their respective maps were 3, 2, 7 and 17. For $3x-1$ the discount exceeds 1. For $3x+5$ the target inverse already fails modulo 3. At multiplier 5 the residual is $2x$, so $F_1$ always fails. For the genuine and edited tripling maps with positive offsets the discount telescope has the same sign. Only the sparse positive maps in Theorem 5 inherit its full analytic proof. Mod-768 fails the variation input and the constant-affine controls fall outside the sparse comparison. The replay checks finite discount products and (2) with the target residual on every row. It does not numerically infer an infinite flux from a prefix.

### Reproduction

Run `bash replay.sh` with `bands.c`, `cover.c`, and `check.py` alongside it. The script sets `ulimit -v 240000`, uses `timeout 12s` on each invocation, and compiles with `gcc -O2 -Wall -Wextra -Werror -std=c11` and `-lm`. It requires no network or third-party packages. **[C]** The complete run returned exit code 0, zero errors and elapsed time under 20 seconds.

## 7. Highest-leverage next step

**[H] A bounded-alphabet test of the remaining gap.** For each fixed $D>1$, is there a $c_D$ such that every distinct true path in $[X,2^D X]$ with valuations in $\{1,2\}$ has at most $c_D\log(2X)$ edges? Theorem 2 settles $D=1$. A positive answer for all fixed $D$ would exclude **every** genuine polynomial corridor $x_j\asymp j^p$ with this alphabet, by considering $[N,2N]$. P2 violates the proposed bound for some fixed $D$, while retaining the exact first valuation and the bulk laws. Indeed the ratio of maximum to minimum height over $[N,2N]$ is bounded independently of $N$, whereas $\log x_N=O(\log N)$. This target is narrower than no-divergence.

**[P] How to test this bound.** In this alphabet the true last letter into a unit $y$ is forced by $y\bmod3$, namely 1 for 2 and 2 for 1. Thus the inverse is the single partial map $(2^a y-1)/3$. Within a height interval, remove vertices with no in-interval predecessor or successor, keeping track of the length of each deleted chain and separating cycles. The original restricted graph has indegree and outdegree at most one. Each component is a chain or a cycle. The substantive question is whether one can bound chain lengths uniformly across scales, exploiting that **the same integer** must meet the forward and inverse tests throughout. Merely counting possible words discards this requirement. P2 exhibits the exact failure of that simplification. For $D>1$ the current bound (4) still permits a power of $X$. Even a solution of the proposed problem leaves arbitrary valuation alphabets and repeated exits to address.

**[C] Initial test.** For $X=2^b$, the entries give maximum chain lengths in edges for $D=1,2,3$ in that order. The affine scan starts at every vertex with no in-band predecessor, then counts every vertex in its chain. Subtracting this count from the band population leaves zero cyclic vertices in all 48 affine cases.

| $b$ | True | $3x-1$ | $3x+5$ | $5x+1$ | Mod-768 |
|---:|---|---|---|---|---|
|10|5, 10, 13|8, 10, 14|5, 10, 12|2, 4, 5|1, 3, 5|
|14|8, 15, 20|8, 17, 18|10, 13, 22|3, 5, 6|1, 3, 5|
|18|9, 21, 24|11, 20, 24|11, 17, 24|3, 6, 7|1, 3, 5|
|21|11, 23, 29|13, 25, 30|15, 25, 29|3, 6, 8|1, 3, 5|

For Mod-768 under this alphabet restriction the allowed multiplier is always $3/2$ or larger. Comparing $(3/2)^{k+1}$ against $2^D$ gives the upper bounds, attained from the first $5\bmod6$ integer in each band. The sparse controls agree exactly with the true scan at these low heights. Their own high rays are the essential control. Both 28b and P2 stay in the two-letter alphabet and spend $N$ consecutive steps in a band of fixed width on $[N,2N]$ for every large $N$, by their polynomial bounds. They fail the proposed bound there. The finite affine rows give no evidence of a sign-specific proof.
