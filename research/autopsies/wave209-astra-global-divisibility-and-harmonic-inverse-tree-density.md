# Wave 209-Astra — Global Divisibility $D \mid Q(w)$, Cyclotomic Absorption, Exact Mod-5 Sign Law & Convergent Minimum Denominators (`Test 536`) + Krasikov–Lagarias Finite-Level Obstruction $\liminf_k (1 - \alpha_k)^{1/k} \ge 2^{4/3}/3$, Exact $3^{13}/5^8$ Certificates & Harmonic Inverse-Tree Density Formula $\lim_n \sum_{\tau(x)=n} 1/x = p \ln(4/3)/3$ (`Test 537`)

> **Wave Status:** **`[P][C][R]` Unconditional Structural Theorems + Exact Convergent/LP Certificates (Candidate Dossier #221 — Elimination Filter Tests 536–537)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11/Python & markdown synthesis per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `209-Astra-A` (`8.41 s`, `0` errors; `97` table rows audited) + `209-Astra-B` (`8.84 s`, `0` errors; exact two-sided rational LP certificates through $3^{13}$ and $5^8$) under `ulimit -v 240000` and `timeout 12s`.

---

## Part I — Wave 209-Astra-A (`Test 536`): Exact Global Divisibility $D \mid Q(w)$, Cyclotomic Factor Absorption, Exact Mod-5 Sign Law & Minimum Denominators at Best Convergents of $\log_2 3$

# Exact global divisibility in odd Collatz cycles

## Findings

**[P]** An entire cyclotomic factor growing with the period can disappear even for primitive **binary** words. Write $A=2^s$, $B=3^k$. For every sufficiently large $k$ and $0<s-k\log_2 3<1$, exponentially many primitive words of signature $(2k,2s)$ satisfy
$$
Q=(A+B)Z,\qquad Z=Q(U)+4A,\qquad b=\frac{A-B}{\gcd(A-B,Z)}.
$$
Here $U$ is the first half. One can prescribe $Z$ modulo any fixed integer prime to six and keep bounded prefix discrepancy. Along coprime upper approximations one can simultaneously pass the divisibility tests at any prescribed finite set of primes and prove that the reduced denominator grows exponentially. Section 3 gives the construction and the precise quantifiers.

**[P]** At $5\mid D$, the sign of the exact rooted error $5N_5-T$ is $(-1)^K$ for both word classes. Here $T$ is the rooted count in the chosen class. The bias coexists with exponentially fast mixing at every fixed modulus prime to six in the interior of the corresponding range of slopes. Section 4 gives a coefficient formula and a uniform character estimate.

**[C]** The least primitive denominators at $(41,65),(53,84),(94,149)$ are respectively **29, 467, 343**. The middle signature has negative offset. At $(306,485)$ the certified interval is
$$
84\,958\,721\ \le b_{\min}\le
46\,777\,127\,526\,357\,837\,196\,396\,057\cdot P_{98},
$$
where $P_{98}$ is given in §5. Eleven distinct binary necklaces attain the displayed upper bound.

**[R]** The independent uniform-residue model fails for some marginal counts. Yet on the six positive signatures in the principal search its expected total count of unit-denominator necklaces is less than $0.113$. Observing none supplies little evidence of an additional full-modulus exclusion.

**[H]** The exact minimum at $(306,485)$ and the existence of any nontrivial positive unit-offset cycle remain open here. Nothing here excludes divergence.

**Labels.** [P] denotes a proof given here, [C] an exact finite computation reproduced by `replay.sh`, [R] a refuted inference or limit, and [H] an open question or model assumption. A label on a table or proof covers its entries or ensuing argument. These are mathematical arguments and computations without formal proof certification.

## 1. What has to divide

**[P]** A rooted word $w=(a_0,\ldots,a_{K-1})$ has $a_i\ge1$, prefix sums $s_j=\sum_{i<j} a_i$, $S=s_K$, and
$$
D=2^S-3^K,\qquad Q(w)=\sum_{j<K}3^{K-1-j}2^{s_j},\qquad
b(w)=|D|/\gcd(D,Q(w)).
$$
Binary means $a_i\in\{1,2\}$. Primitive means the cyclic string is not a proper power. A necklace identifies cyclic shifts. The period counts odd states and may be even.

**[P]** For the accelerated map with signed odd constant $d$ prime to three, direct composition gives
$$
Q(uv)=3^{|v|}Q(u)+2^{S(u)}Q(v),\quad
2^{a_i}Q_{i+1}=3Q_i+D,\quad x_i=dQ_i/D,
\tag{1}
$$
where $Q_i$ denotes the numerator at rotation $i$. Since $D$ is prime to six, the gcd is rotation invariant. All $Q_i$ are odd and positive. Thus a positive integer cycle with these gaps exists exactly when $dD>0$ and $b(w)\mid |d|$. Each next state is odd, so every valuation is exact. A repeated state forces periodicity by determinism. Conversely repeating a word preserves the rational states by (1). For the least offset $d=\operatorname{sgn}(D)b$ all states are coprime to $d$. Every other realization scales these states by $|d|/b$.

**[P]** At fixed length and sum, $Q$ is injective. Subtract $3^{K-1}$ and, for $K>1$, strip the exact power $2^{a_0}$ from the difference to recover the tail numerator. Induct, assigning the remaining sum to the final letter. A factor-five transfer $Q(Y)=5Q(X)$ therefore changes $b$ to $b/\gcd(5,b)$. The issue is the **last** factor. For example the pair `111111114124` and `121213222111` realizes the transfer by (1), but repeating a local divisibility check around a cycle adds no constraint.

## 2. Cyclotomic divisibility and size

### 2.1 All blocks, including drifting boundaries

**[P]** Let $g>1$ be any common divisor of $K,S$, write $K=gk,\ S=gs$, and put $A=2^s,\ B=3^k$. Write $W_r$ for the consecutive $k$-letter blocks, $\Delta_r=s_{rk}-rs$, $l=-\min_{0\le r<g}\Delta_r\ge0$, and
$$
c_r=2^{l+\Delta_r}Q(W_r),\quad C(X)=\sum_{r=0}^{g-1}c_rX^r,\quad F_e=\Phi_e(A,B).
$$
Splitting the numerator gives
$$
 2^l Q=\sum_r c_r A^r B^{g-1-r}=B^{g-1}C(A/B),\qquad
 D=\prod_{e\mid g}F_e .
\tag{2}
$$
Here $\Phi_e$ is the homogeneous form of the monic product over roots of exact order $e$. Grouping roots gives the factorization and monic division inductively proves integrality. In particular $A-B$ tests $\sum c_r$. For general $e$ first sum coefficients in classes modulo $e$, then evaluate at $A/B$ modulo $|F_e|$ since $(A/B)^e=1$ there. This is an exact transform with the drifts inside its coefficients.

**[P] Prime powers.** For $p\mid D$ let $h$ be the order of $A/B$ modulo $p$, and $v=v_p(A^h-B^h)$. Then $h\mid g,\ p\nmid h$, and among $e\mid g$ the only factors containing $p$ are
$$
v_p(F_h)=v,\qquad v_p(F_{hp^i})=1\quad(1\le i\le v_p(g)).
$$
Indeed multiplication by a unit permutes the nonzero residues, so its order divides $p-1$. For $p\mid X-Y$ with $p\nmid XY$, the binomial expansion of $(Y+(X-Y))^p-Y^p$ raises the valuation by exactly one since $p$ is odd. Raising to an exponent prime to $p$ preserves the valuation by the geometric sum. Thus the valuation of $A^t-B^t$ vanishes for $h\nmid t$ and equals $v+v_p(t/h)$ otherwise. The displayed factor valuations sum to these values on every divisor, proving the claim by induction.

**[P]** The exact global test is $C(A/B)=0\bmod p^{v+v_p(g)}$ for every such $p$. The order at a prime in $F_e$ can drop below $e$ precisely in the exceptional layers just described. Distinct factors can share primes. A primitive prime in the sense of first appearing at exponent $e$ is exactly one of order $e$.

**[R]** Checking the factors separately can drop a power. For $A=32,B=27,g=5$, the word $(1,1,3)^5$ has $Q=19F_5$ and $D=5F_5$. Both factors divide $Q$ since $5\mid F_5$, yet $D\nmid Q$. This example only diagnoses the arithmetic of overlaps.

### 2.2 A variance bound for nonconstant modes

**[P]** For $e>1$ put $N_e=\prod_{\zeta\ {\rm primitive}\ e}C(\zeta)$. For every $e\mid g$ with $N_e\ne0$ one has
$$
  \frac{F_e}{\gcd(F_e,b)}\mid N_e,\qquad
  g\sum_r(c_r-\bar c)^2\ \ge\
  \sum_{\substack{e\mid g,\ e>1\\N_e\ne0}}
  \varphi(e)\left(\frac{F_e}{\gcd(F_e,b)}\right)^{2/\varphi(e)}.
\tag{3}
$$
Here $\bar c$ is the mean and $\varphi$ counts units. At least one term occurs for every primitive word. Both conclusions hold with the coefficients replaced by $(c_r-c_0)/u$ for any common divisor $u$ of the differences prime to $D$, with the mean and norms recomputed.

**Proof [P].** In the integral basis $1,X,\dots,X^{\varphi(e)-1}$ modulo $\Phi_e(X,1)$, multiplication by $C$ has determinant $N_e$ by evaluation over the complex roots. Applying the adjugate to the vector of $1$ writes $N_e=C(X)V(X)$ modulo this polynomial for integral $V$. Evaluation at $A/B$ modulo $F_e/\gcd(F_e,b)$ gives the divisibility by (2) and $D\mid bQ$. Subtraction of a constant from all coefficients removes a multiple of $1+\cdots+X^{g-1}$, divisible by $\Phi_e(X,1)$ for $e>1$. Division by the stated unit is harmless. The arithmetic mean of $|C(\zeta)|^2$ in each nonzero group dominates its geometric mean. Summing uses $\sum_{\zeta^g=1}\zeta^j=g\,\mathbf1_{g\mid j}$, with the constant mode removed. If all nonconstant norms vanish, each corresponding cyclotomic polynomial divides $C$ over the rationals. To see why one vanishing conjugate suffices, the elementary argument follows.

**[P]** A monic rational factor of a monic integral polynomial is integral when its complementary factor is monic. Clear denominators to primitive integral factors and use that a product of primitive polynomials is primitive by reduction modulo each prime. For a primitive root $\xi$ let $f$ be its monic irreducible factor in $\Phi_e$. For a prime $p\nmid e$, if $\xi^p$ belonged to a different factor $j$, then $f$ would divide $j(X^p)$, hence modulo $p$ it would divide $j(X)^p$. This forces a repeated factor of $X^e-1$ modulo $p$, impossible by its derivative. Iterating over the prime factors of any exponent coprime to $e$ proves the assertion. Consequently vanishing in every nonconstant group forces constant $c_r$ by Fourier inversion. Oddness of the block numerators then forces identical drifts, hence identical block sums, and injectivity in §1 forces a power.

**[P]** For example, at $g=3$ the norm is
$$
(c_0-c_2)^2-(c_0-c_2)(c_1-c_2)+(c_1-c_2)^2.
$$
With equal block sums this is a positive multiple of $4(A^2+AB+B^2)$ if $b=1$, since all three coefficients are odd. This is a genuine size condition even when cancellation between the three blocks is allowed.

### 2.3 A cut with no drift and a local exclusion

**[P]** For $g=2$ denote the halves by $U,V$, put $\delta=S(U)-s$ and
$$
u=2^{\max(0,-\delta)}Q(U),\qquad v=2^{\max(0,\delta)}Q(V).
$$
By (2) the cleared numerator is $Bu+Av$. The two factors are odd and coprime, so
$$
b=\frac{|A-B|}{\gcd(A-B,u+v)}
  \frac{A+B}{\gcd(A+B,u-v)} .
\tag{4}
$$
Equality $u=v$ forces $\delta=0$ by parity and then $U=V$. Thus full absorption of $A+B$ in a primitive word costs at least $A+B$ in absolute difference, or $2(A+B)$ at zero drift.

**[P]** For binary words the half-sum drift changes by at most one under rotation and reverses sign after half a turn. Some rotation has zero drift. Put $t=s-k,\ j=k-t$. Over binary halves of this content the exact diameter of $Q$ is $2(3^j-2^j)(4^t-3^t)$. Swapping `12` to `21` increases the numerator by two times the positive surrounding weights in (1). Thus the extrema are the two sorted words and the diameter follows by summing geometric series. In particular a necessary condition for a primitive binary unit return is
$$
 (3^j-2^j)(4^t-3^t)\ge A+B .
\tag{5}
$$
More sharply, trim a common prefix and suffix of the balanced halves. The remaining difference acquires just a power of two from the prefix and a power of three from the suffix, both units. Thus (5) holds even with $j,t$ replaced on the **left only** by the remaining counts. For primitive words the right side can be replaced by $(A+B)/\gcd(A+B,b)$ without assuming integrality at offset one.

**[P]** There is a drift-free variant for arbitrary words and every $g$. In the $S$-bit shortcut string put ones at the $K$ positions $s_i$. A block $L$ with ones at $p_0<\cdots<p_{h-1}$ has numerator $\sum_i3^{h-1-i}2^{p_i}$, allowing initial zeros. Composition still holds. Rotation by a single bit multiplies the numerator modulo $D$ by $1/2$ or $3/2$, as follows by moving its one-step affine map to the opposite end. Some cyclic window of length $s$ contains exactly $k$ ones by averaging and unit changes. Call it $L$ and the complement $R$. Write $H=D/(A-B)>0$. Then
$$
 \frac{H}{\gcd(H,b)}\mid Q(R)-Q(L^{g-1}).
\tag{6}
$$
Indeed subtract $Q(L^g)=H Q(L)$ from $Q(LR)$ and cancel $A$. Equality of the two compared numerators would force identical bit strings by stripping the initial power of two, subtracting the first power of three, and repeating. That would make the gap word periodic. Trim common ends as before. For $\ell$ remaining bits and $h$ ones the difference is at most
$$
 (2^{\ell-h}-1)(3^h-2^h),
$$
by putting the ones first or last. Therefore this expression must exceed or equal the left side of (6). For example moving just one one through zeros in an otherwise identical pair of half strings cannot absorb $A+B$, since the trimmed difference is at most $2^{s-1}-1$.

**[R]** These inequalities exclude classes of concentrated defects. Near $s/k=\log_2 3$ the untrimmed left side of (5) grows faster than $A+B$. The next construction shows the limitation survives primitive binary ordering.

## 3. Primitive binary words absorbing the entire plus factor

### 3.1 A pair of synchronized paths

**[P] Theorem.** Fix an integer $h\ge2$. For every sufficiently large $k$ and integer $s$ with $0<s-k\alpha<1$, $\alpha=\log_2 3$, there are exponentially many primitive binary necklaces of signature $(2k,2s)$ with the following properties.

1. At a specified cut the halves $U,V$ each have signature $(k,s)$ and $Q(V)-Q(U)=4(A+B)$. In the unit-offset rational cycle the corresponding start values differ by **four**.
2. Every prefix at every rotation has $|s_i-i\alpha|\le C_h$ for a constant independent of $k$.
3. For any fixed $M$ prime to six one can prescribe **any** residue of $Z=Q(U)+4A$ modulo $M$ once $k$ is sufficiently large depending on $M,h$. Exponentially many choices remain.
4. The denominator satisfies
$$
 b=\frac{A-B}{\gcd(A-B,Z)},\qquad
 b\ \ge\ c_h\,\frac{A-B}{kB}\,2^{(h-1)s/(h+1)}
\tag{7}
$$
for some $c_h>0$. In particular the bound is useful when the relative gap is not too small. We give an unconditional sequence below.

**Proof [P].** For two blocks of the same signature $(r,t)$ acting on inputs of difference $z$, the output difference is
$$
z'=\big(3^r z+Q(U_{\rm block})-Q(V_{\rm block})\big)/2^t .
$$
The following finite identities can be checked by the recursion $(q,i)\mapsto(3q+2^i,i+a)$ starting at $(0,0)$. Letters in the two middle columns are individual valuations. The symbols in the first column name pairs of blocks only.

| Pair | First string | Second string | $(r,t)$ | $z\to z'$ |
|---|---|---|---|---|
| I | `1` | `1` | 1,1 | $4\to6$ |
| A | `2211211222` | `1211222212` | 10,16 | $6\to6$ |
| B | `2221221211211222` | `1212212211222212` | 16,26 | $6\to6$ |
| C | `1111111122212222221112221211211222` | `2121222121221111111211212211222212` | 34,51 | $6\to6$ |
| F | `11111111222122222` | `21212221212211111` | 17,25 | $6\to2$ |
| E | `12` | `21` | 2,3 | $2\to2$ |
| G | `211` | `112` | 3,4 | $2\to4$ |
| J | `1111111112221222121212` | `1212122212122121111111` | 22,31 | $4\to-4$ |
| L | `11111111122212221212212` | `12121222121221211112111` | 23,33 | $4\to-4$ |

**[P]** Use I, a string of A, B, C beginning with A, then F, $e$ copies of E, G, and finally J for odd $k$ or L for even $k$. Concatenate the first strings to obtain $U$ and the second strings to obtain $V$. The net change $4\to-4$ gives the asserted difference. By (1)
$$
 Q(UV)=(A+B)(Q(U)+4A),\qquad
 \frac{Q(UV)}{D}=\frac{Z}{A-B},\qquad
 \frac{Q(VU)}{D}=\frac{Z}{A-B}-4 .
$$
Just before G the phase difference is two, with equal valuation sums so far on the two paths. Rotating there keeps the halves balanced. By (1) the difference between the two phase values is the difference of the half numerators divided by $A+B$, up to sign. Thus the lower bound $2(A+B)$ in §2.3 is attained.

**[P] Primitivity.** In $UV$ the end of the first G followed by the start of the first J or L gives exactly eleven consecutive ones. This run is unique. All first A, B, C end in two, with at most eight consecutive ones internally, and the first F starts with eight. Second A, B, C end in two. The second F ends in five ones and at most two more attach before the next two. The second J or L ends in at most seven ones, followed cyclically by the first I and the start of the first A, which begins with two. The remaining boundaries have shorter runs by inspection. A power cannot have this unique cyclic marker.

**[P] Exact counts.** Let $(p,r)$ be $(43,61)$ for J and $(44,63)$ for L, the totals of I,F,G and the last pair. Solve
$$
 m=\frac{2(s-r)-3(k-p)}2,\qquad n=\frac{k-p-10m}2 .
$$
These integers would give $m$ copies of A and $n$ of E. Put $t=\lfloor n/15\rfloor,\ e=n-15t,\ a=m-3t$. Use $a$ copies of A and $t$ groups X of signature $(60,93)$, each chosen independently from BAC, ABC, BCA. Each X replaces three A and fifteen E in the signature. The inequalities $2^{1584}<3^{1000}<2^{1585}$ give $m=(\alpha-3/2)k+O(1)$ and $n=(8-5\alpha)k+O(1)$. Thus $a,t$ both grow linearly. Reserve one A immediately after I.

**[P] Ordering.** Form a list $P$ with $\lfloor(a-1)/(h+1)\rfloor$ copies of A and $\lfloor t/(h+1)\rfloor$ copies of X. Use $h$ identical copies of $P$ with all X fixed to BAC, then one list of the remaining counts with freely chosen X. In each list of length $N$ with $v$ groups X, place $\lfloor iv/N\rfloor$ groups X in the first $i$ positions, for every $i$. The total discrepancy of all lists is bounded because the omitted ends have bounded length. The discrepancy of each list differs from $1/(h+1)$ of that total by $O_h(1)$ by rounding. A list prefix differs from its proportional discrepancy by at most the difference of the A and X discrepancies. Inside a group lengths are bounded. This proves property 2 for both halves, hence for arbitrary cyclic intervals by subtraction, allowing one wrap.

**[P] Residue control.** In the first string, the differences BAC minus ABC and BAC minus BCA of the numerators are
$$
 37883406563508038678471427552,\qquad
 201726481357697367683031367680 .
$$
Their gcd is $2^5 3^9$. At each free X the two changes are multiplied by a common unit $2^i3^j$ modulo $M$ by (1). The changes generate the additive group jointly. Adding the three options to any nonempty proper set of residues strictly enlarges it. Otherwise both translations preserve the set and so does the entire group. Hence the last $M-1$ free groups suffice to prescribe the residue, after arbitrarily fixing the others. All three first strings differ, so the choices are distinct. Division by at most $2k$ for rotations still leaves exponential growth.

**[P] Denominator lower bound.** In the integer realization at offset $b$ take the two starts of the first and second copies of $P$ in $U$. They are distinct by primitivity and have $(h-1)$ copies of $P$ in common ahead. The shared valuation sum is $T=(h-1)s/(h+1)+O_h(1)$. Subtracting the two affine trajectories shows that $3^{(h-1)|P|}$ times their initial difference is $2^T$ times a difference of odd integers. Here $|P|$ counts valuation letters. The initial absolute difference is at least $2^{T+1}$. On the other hand property 2 gives $Q_i\le(2k/3)2^{C_h}B^2$ at every rotation. Every integer state is at most $b(2k/3)2^{C_h}B/(A-B)$. Comparison proves (7).

### 3.2 Simultaneous fixed-prime absorption and an exponential surviving denominator

**[P] Corollary.** Fix a finite set of primes above three and any $\epsilon>0$. There are infinitely many coprime $(k,s)$ with $s-\alpha k\to0^+$ and $2s=\lceil2k\alpha\rceil$ for which exponentially many primitive binary necklaces as above absorb **all** of $A+B$ and the entire part of $D$ supported on the prescribed primes, while
$$
 D^{1/2-\epsilon}<b\le A-B<\sqrt D .
$$
Thus the common divisor of the full signature is exactly two. One can require $A-B$ to have the same valuations at the prescribed primes as $2^{27}-3^{17}$.

**Proof [P].** For each prescribed prime $p$ put $v_p=v_p(2^{27}-3^{17})$. Choose $L$ a common positive exponent of 2 and 3 modulo the product of $p^{v_p+1}$, using finiteness of the unit groups. It suffices to realize $(k,s)\equiv(17,27)\pmod L$. The following elementary approximation gives an extra lower bound on the error.

Start with lower and upper vectors $(1,1),(1,2)$ in denominator-first notation. Replace the endpoint on the same side of $\alpha$ as their sum by that sum. Irrationality follows from unique factorization. The determinant stays of absolute value one. Each endpoint moves infinitely often since repeated addition of one fixed endpoint makes the moving slope tend to the fixed slope. Just after an upper update let the upper vector be $v$ and the lower $u$, with denominators $q_v>q_u$. Their signed errors $\eta_v>0>\eta_u$ satisfy $q_v|\eta_u|+q_u\eta_v=1$, hence tend to zero as both denominators grow.

Solve $a'v-b'u\equiv(17,27)\pmod L$. Choose $1\le b'\le L$. Primes dividing $b'$ and $L$ cannot divide $a'$ by primitivity of the target. At other primes dividing $b'$ impose $a'\equiv1$ by the Chinese remainder construction, which is possible by inversion between coprime moduli. Choose $b'<a'\le b'+Lb'$. Then $(k,s)=a'v-b'u$ is coprime by unimodularity, $k\ge q_v$, and
$$
 1/k\le1/q_v\le a'\eta_v+b'|\eta_u|=s-\alpha k\longrightarrow0 .
$$
Consequently $(A-B)/B\ge(\log 2)/k$ by $e^x\ge1+x$. Use the theorem with $M=\prod p^{v_p}$ and $Z\equiv0\bmod M$. The plus factor already cancels, and the two factors are coprime. Since $\log D=2k\log3+O(\log k)$, (7) gives the result by taking $h$ fixed with $1/(h+1)<\epsilon$.

**[C]** With $h=2$, BAC in the repeated lists and BCA in the free list, the following samples have $b=A-B$. The last row also realizes all 25 residues of $Z$ when the last list is varied, with $25\mid A-B$.

| $k,s$ | Number of X | Shared valuation sum $T$ | Bits of $b$ |
|---|---:|---:|---:|
| 971,1539 | 2 | 416 | 1530 |
| 1501,2380 | 4 | 717 | 2379 |
| 3209,5087 | 13 | 1636 | 5086 |
| 15601,24727 | 75 | 8197 | 24712 |

**[R]** The earlier factor-five transfer compares two maps at a common rational value. Here two phases of the **same** rational orbit exchange places after half a period. The construction cancels a full growing factor with binary gaps. It defeats the inference that this cancellation and finitely many local tests force $b=1$. The long repeated segment used to prove the lower bound is a feature deliberately built into this family. There is no argument that every word absorbing $A+B$ contains such a segment.


## 4. The modular automaton

### 4.1 Exact operator and a finite-size sign law

**[P]** Let $M>1$ be prime to six and write $O(r)=(3r+1)/2,\ E(r)=r/2$ on $\mathbb Z/M$. Use the same letters for the permutation matrices with columns indexed by inputs. The generated group contains $E$ and $O$ because the gap maps include $O$ and $EO$. The maps $OE$ and $EO$ have equal slope and their constants differ by $1/4$. Their quotient therefore generates all translations. The linear parts generate $\langle2,3\rangle$, so the group is the full semidirect product of translations by this subgroup of units. This alone says little about a fixed content.

**[P]** Put $q=S-K$. For all compositions use $(P,R,i,j)=(O,E,K,q)$ and $n=S$. For binary gaps use $(O,EO,K-q,q)$ and $n=K$. The unrestricted strings on the shortcut clock have no prescribed first bit for the moment. Write $\lambda=K/S$ for that case and $\lambda=1$ in the binary case. If $M\mid D$, every product has slope one. It fixes all $M$ points if its translation vanishes and none otherwise. This property is invariant under cyclic conjugation. The fraction beginning with an odd bit in the unrestricted zero set is $K/S$ by double counting all shifts, even for powers. For rooted counts $T=\binom{S-1}{K-1}$ or $\binom Kq$ respectively,
$$
 M N_M-T=\lambda[x^i y^j]\operatorname{tr}\big((xP+yR)^n|_{\mathbf1^\perp}\big)
 =-K[x^i y^j]\log\det(I-xP-yR)|_{\mathbf1^\perp}.
\tag{8}
$$
The determinant in this notation is taken on the zero-sum subspace. To see the second equality, insert a scalar $t$ before $xP+yR$, differentiate the determinant by columns and divide by it. The negative logarithmic derivative is the trace of the matrix times its geometric resolvent. Integration gives the trace powers divided by their degrees. Also $\lambda n=K$. This formula works for prime powers and products without a local independence assumption.

**[P] Exact modulus-five theorem.** For either alphabet at $5\mid D$,
$$
 \operatorname{sgn}(5N_5-T)=(-1)^K .
\tag{9}
$$
Indeed $3=-2\bmod5$ gives $2^q=(-1)^K$, so $q$ is even and $q/2\equiv K\bmod2$. In the order $0,\ldots,4$, the images of $O,E,EO$ are $(3,2,1,0,4)$, $(0,3,1,4,2)$ and $(4,1,3,0,2)$ respectively. For either choice the full determinant expands to
$$
 (1-x-y)\big((1-x^2)^2+xy^2-y^4\big).
$$
For a direct expansion take in column $r$ one of the three rows $r,P(r),R(r)$ with weights $1,-x,-y$, discard repeated rows, and multiply by the inversion sign of the rows. Grouping by degree gives $1-(x+y)-2x^2+(2x^3+2x^2y+xy^2)+(x^4-x^2y^2-xy^3-y^4)+(-x^5-x^4y+xy^4+y^5)$. The first factor accounts for constants.

**[P]** If $q>0$, expanding the negative logarithm after removing $(1-x^2)^2$ gives
$$
 5N_5-T=K
 \sum_{\substack{2a+4v=q\\a\le i,\ i-a\ {\rm even}}}
 \frac{(-1)^a}{a+v}\binom{a+v}{a}
 \binom{2(a+v)+(i-a)/2-1}{(i-a)/2}.
\tag{10}
$$
Here $a,v$ are nonnegative. Every summand has sign $(-1)^K$ and $a=0$ or $1$ according to parity is admissible. When $q=0$ the single string has zero translation since $O^2=1$ modulo five. For $q=2$ and odd $K$ the error equals $-T$ in both classes, so **all words fail** this prime.

**[C]** The signed errors for general and binary words at $(17,27)$ are $-97240,-1598$. At $(34,54)$ they are $21275772340,3087030$. These counts include powers as required by (8).

### 4.2 A sharp two-defect test and other primes

**[P]** For $S=K+2$ there are two extra halving steps. In the coordinate $r+1$, $O$ is multiplication by $u=3/2$, and $E$ sends $y$ to $(y+1)/2$. Start at $y=0$ just before one $E$. If there are $t$ odd steps before the other $E$, the new value just after it is $(u^t+2)/4$. Thus for $M\mid D$ the exact test is
$$
 u^t=-2\bmod M,\qquad
 0\le t\le K
$$
with $1\le t<K$ for binary words. Reversing the choice gives the equivalent exponent $K-t$ since $u^K=4$. Every indicated spacing is realizable. Similarly a single extra halving cannot give a zero translation at any nontrivial $M\mid D$, because it moves the fixed point of $O$.

**[C]** At $(8,10)$, $49\mid D$, and $t=1,7$ work modulo seven while no spacing works modulo 49. The counts fall from 8 to 0 out of 36 unrestricted roots and from 8 to 0 out of 28 binary roots. At the positive signature $(11,20)$ all 55 binary words miss zero modulo 13. At $(14,22)$ the 3003 binary roots give 693 zeros at five, 455 at seven and 175 at 35. The joint proportion differs from the product of the marginals.

**[C]** The table counts signatures with positive, negative and zero signed error $pN_p-T$, scanning $1\le K\le42,\ K\le S\le2K,\ p\mid D$. The final columns count signatures with $N_p=0$ and $T>K$ to separate out very small classes. The replay also tests $25,49,35,55,77$ through 42 and $121,343$ through 28. The transfer starts at residue zero, forces the first bit for general words and tracks remaining content exactly.

| $p$ | General $+,-,0$ | Binary $+,-,0$ | Empty general | Empty binary |
|---:|---:|---:|---:|---:|
| 5 | 131,110,0 | 131,110,0 | 20 | 19 |
| 7 | 102,64,2 | 125,42,1 | 0 | 0 |
| 11 | 47,48,1 | 54,41,1 | 1 | 1 |
| 13 | 45,39,0 | 47,37,0 | 1 | 7 |
| 17 | 30,30,0 | 30,30,0 | 0 | 0 |
| 19 | 40,18,0 | 52,4,2 | 0 | 0 |
| 23 | 41,44,0 | 39,46,0 | 4 | 9 |
| 29 | 23,12,0 | 25,10,0 | 0 | 1 |
| 31 | 19,16,0 | 17,18,0 | 1 | 2 |
| 37 | 28,5,0 | 24,9,0 | 1 | 1 |
| 41 | 14,10,0 | 11,13,0 | 0 | 2 |
| 43 | 15,9,0 | 23,1,0 | 0 | 0 |

### 4.3 A character bound uniform in the modulus

**[P] Theorem.** Take $(n,l)=(S-1,K-1)$ for compositions and $(K,S-K)$ for binary words. Let $\theta=l/n\in(0,1)$, $L=1+\lceil\log_4 M\rceil$ and
$$
 \beta=1-2\theta(1-\theta)(1-\cos(\pi/26)).
$$
For every $M>1$ prime to six, every residue $r$, and either rooted class,
$$
 \left|\frac{M\,\#\{Q\equiv r\bmod M\}}T-1\right|
 \le (M-1)(n+1)\,\beta^{\lfloor\lfloor n/2\rfloor/L\rfloor}.
\tag{11}
$$
In particular for fixed $M$ and $\theta$ bounded away from zero and one this is $O(\rho^K)$ for some $\rho<1$. It tends to zero even for $\log M=o(\sqrt K)$ in that range. No assumption $M\mid D$ is needed.

**Proof [P].** Choose the $n$ free bits independently with probability $\theta$ of a one and condition on exactly $l$ ones. The free bits are shortcut bits after the initial one, or indicators of gap two. This conditioning event has probability at least $1/(n+1)$ because $l$ is a mode, by the ratio of consecutive binomial terms. Group consecutive free bits in disjoint pairs. Expose their sums and any leftover bit. A mixed pair has two equiprobable orientations, independently across pairs, and changing its orientation only changes one summand in $Q$.

**[P]** For a nontrivial additive character use its reduced conductor $m\mid M$ and numerator $a$ prime to $m$. A mixed pair contributes to the absolute conditional character average a factor $|\cos(\pi z/m)|$ with $z$ equal to $a$ times the potential numerator change modulo $m$. On the shortcut clock a pair at position $i$ with $j$ earlier ones has change $2^i3^{K-1-j}$. On the gap clock the pair at $i$ has change $2^{s_i+1}3^{K-2-i}$. All potential changes are units. They are defined before revealing this pair, even off the conditioning event, by modular inverses if necessary. Successive potential $z$ values satisfy
$$
 3^c z_{\rm next}=4z\bmod m \quad(c=0,1,2)
 \quad\text{or}\quad
 9z_{\rm next}=2^c z\bmod m \quad(c=2,3,4)
$$
respectively, with $c$ the number of shortcut ones or sum of the two gaps.

**[P]** Take centered representatives. Every $L$ consecutive pairs contain a position with $|z|\ge m/26$. Otherwise each displayed congruence within that run is an equality of integers since the sum of the two coefficients is at most 25. Coprimality forces the final nonzero representative to be divisible by $4^{L-1}\ge m$, impossible. In each disjoint group of $L$ pairs take the first such position. Its selection uses only previous pair sums, so it is mixed with conditional probability $2\theta(1-\theta)$. Its expected factor is at most $\beta$ given the past at the start of the group. All other factors are at most one. Successive conditioning bounds the mean product by the power in (11). The event specifying total content is determined by pair sums and the leftover bit, so discarding its indicator after taking absolute values costs only the conditioning probability. Finally sum the $M-1$ nontrivial characters by the geometric series identity for a residue indicator.

**[R]** At $M=|D|$ with $\log|D|$ proportional to $K$, the exponent in (11) is bounded and the prefactor is exponential. The proof has no full-modulus saving. Exact local sign, local impossibility at boundary slopes and interior mixing are compatible.

## 5. Arithmetic of the signatures

**[C]** These are the complete prime factorizations used for the principal searches. A minus sign means the positive orbit requires a negative offset.

| $K,S$ | $D$ with sign | Factorization of $\lvert D\rvert$ |
|---|---:|---|
| 12,19 | $-7153$ | $23\cdot311$ |
| 17,27 | $5077565$ | $5\cdot71\cdot14303$ |
| 19,30 | $-88519643$ | $193\cdot458651$ |
| 22,35 | $2978678759$ | $7\cdot425525537$ |
| 24,38 | $-7551629537$ | $23\cdot131\cdot311\cdot8059$ |
| 29,46 | $1738366812781$ | $39409\cdot44110909$ |
| 34,54 | $1337216809815415$ | $5\cdot71\cdot3607\cdot14303\cdot73013$ |
| 41,65 | $420491770248316829$ | $19\cdot29\cdot17021\cdot44835377399$ |
| 53,84 | $-40432553845953101497907$ | $11\cdot467\cdot11979433\cdot657030219467$ |
| 94,149 | $2^{149}-3^{94}>0$ | $7^3\cdot30809\cdot1765553\cdot1009273943\cdot353617911534038093791$ |
| 306,485 | $2^{485}-3^{306}>0$ | $929\cdot84958721\cdot1437465479\cdot P_{26}\cdot P_{98}$ |

~~~text
P26 = 46777127526357837196396057
P98 = 19231970699168568692206159641463898527274405039282219231295668859629511743697206424938341838460889
~~~

**[P] Certificate method.** The checker uses trial division below $10^{10}$. Above it, it verifies the complete factorization of $n-1$ recursively and for each prime $p\mid n-1$ finds $a$ with $a^{n-1}=1\bmod n$ and $\gcd(a^{(n-1)/p}-1,n)=1$. For each prime $r\mid n$, the order modulo $r$ must contain the full $p$-part of $n-1$ by these two tests. Therefore $n-1\mid r-1$ and $r=n$. All products are compared with recomputed determinants.

**[C]** The table below is the mediant path between $(1,1)$ and $(1,2)$, including intermediate convergents until the next denominator exceeds 1000. Comparison uses $2^S$ and $3^K$. The two initial endpoints have determinants $-1,+1$. The table lists **only primes through one million**, with multiplicity shown. It makes no primality claim for unlisted cofactors outside the complete factorizations above.

| $K,S$ | Sign | Small factors | $K,S$ | Sign | Small factors |
|---|:---:|---|---|:---:|---|
| 2,3 | − | none | 94,149 | + | $7^3,30809$ |
| 3,5 | + | 5 | 147,233 | + | 5 |
| 5,8 | + | 13 | 200,317 | + | 2593, 6791 |
| 7,11 | − | 139 | 253,401 | + | 53 |
| 12,19 | − | 23, 311 | 306,485 | + | 929 |
| 17,27 | + | 5, 71, 14303 | 359,569 | − | 5, 582551 |
| 29,46 | + | 39409 | 665,1054 | − | 37 |
| 41,65 | + | 19, 29, 17021 | 971,1539 | + | 167 |
| 53,84 | − | 11, 467 | | | |

**[C]** The only repeated small factor on this path is $7^3$ at $(94,149)$. Among displayed path primes and the additional certified large factors on the path, no prime satisfies $2^{p-1}=1\bmod p^2$. Only 11 satisfies the analogous test for base three, and $11$ divides the determinant at $(53,84)$ just once. In particular neither base is Wieferich at seven.

**[P]** If the same prime divides the determinants of $(K,S)$ and $(K',S')$, eliminating each base in turn gives $2^{KS'-K'S}=3^{KS'-K'S}=1$ modulo that prime. Hence both orders divide the absolute determinant of the two signature vectors. In particular adjacent endpoints of a mediant bracket cannot share a prime. Along a fixed ray of multiples, the complete first-appearance and lifting rule is the one in §2.1.

**[R]** The order criterion of §2 applies along multiples of one fixed pair. Consecutive mediants change both bases. All path vectors are coprime by unimodularity. The presence of a prime at one step does not supply a primitive-divisor theorem for this varying sequence.


## 6. Exact searches

### 6.1 How to exhaust a signature without listing every word

**[P] Meet in the middle.** For compositions choose the $K$ one positions of the length-$S$ shortcut string with bit zero set. At bit position $i$ with $j$ earlier ones, placing a one contributes $3^{K-1-j}2^i$ to $Q$. For binary words use length $K$ with $S-K$ marked positions, meaning gap two. At position $i$ with $j$ earlier marks the contribution is $3^{K-1-i}2^{i+j}$ for either choice. Split at a fixed position and group by the number of marks on the left. That endpoint fixes every weight on the right given its own local path. Join the left residue to the negative right residue modulo each required divisor $m$ of $|D|$. Counts multiply, including multiplicity. Hash buckets are only an index. A hit requires equality of full keys.

**[P] Rotation reduction.** On a clock of length $n$ and weight $l$, retain paths with $nj_i\ge li$ after every prefix of length $i$ when $\gcd(n,l)\le2$. They start at minima of the centered prefix walk, which is periodic. In the shortcut case such a cut starts at an odd step and the $K$ possible odd cuts are exactly the gap rotations. For binary gaps all $K$ cuts are allowed. There is one minimum index modulo $n$ when the gcd is one. With gcd two there are one or two, and a tie occurs just when the path returns to equality at $n/2$. Weight each retained path by $K$ divided by its number of minimum indices. To verify the rule even for powers, count pairs of an original rooted word and a labeled minimizing cut. Each retained string has $K$ inverse labeled cuts. The code uses weights two and one before the common factor $K/2$ in the tie case. At larger gcd it keeps every rooted input.

**[P] Exact divisor inversion.** Write $F(d)$ for the rooted count of multiples of $|D|/d$ among numerators. It equals $\sum_{t\mid d}E(t)$ where $E(t)$ counts exact denominators $t$. Subtract proper divisors in increasing order. Then subtract the rooted **primitive** counts of every shorter signature $(K/r,S/r)$ for $r>1$ dividing both totals, at the same denominator. Each has exactly $K/r$ distinct roots per necklace, even after repetition. Divide the remainder by $K$. This explains why an unrestricted root count divisible by $D$ need not give a primitive cycle. At $(14,22)$ all seven unit roots are repetitions of the negative-offset period-seven cycle.

**[C]** The implementation uses dense residue frequencies for small moduli and exact key matching otherwise. At $(34,54)$ it counts multiples of any two of $3607,14303,73013$ by joining on that pair and testing all larger required products on those matches, assigning each product to its first pair only. At $(53,84)$ in the binary calculation the analogous starting keys are $11979433$ and $657030219467$. For other divisors it performs direct joins. Each factor list multiplies to the determinant. All total counts match the binomial counts, all recovered cells are nonnegative and all primitive root counts are multiples of $K$.

**[P] Integer ranges.** The joined paths use $K\le53,S\le84$ with unsigned 128-bit weights. In the binary case $K-1-i$ powers of three and at most $i+S-K$ powers of two have product below $3^K2^{S-K}<2^{116}$ on these inputs. In the general case $K\le34,S\le54$ gives the coarser $3^{34}2^{54}<2^{108}$. Each weight is reduced modulo $|D|$ before addition. Even the unscaled join counts are at most twice the total rooted count. All final scaling products fit 64 bits. The residue count arrays store frequencies from half lists of length at most 29 bits with weights at most two. The larger-than-64-bit determinant at $(53,84)$ stays in 128-bit arithmetic through the remainder operation.

### 6.2 Independent minimum-state sieve

**[P]** To target a small denominator $b$, first require $b\mid |D|$. Take $d=\operatorname{sgn}(D)b$. At the least odd state $x$ of a cycle,
$$
 2^S=\prod_{j<K}(3+d/x_j).
$$
For $d>0$ this implies $(3x+d)^K\ge 2^Sx^K$. For $d<0$ and $3x+d>0$ it implies $(3x+d)^K\le 2^Sx^K$. The threshold is monotone in $x$ on either side. Search for its last feasible integer by doubling and bisection. For negative offsets include $3x+d\le0$ in the initial search interval and discard such starts before iteration.

**[P]** Iterate every odd candidate up to that cap other than multiples of three, which cannot be predecessor images. A first valuation of at least two takes the orbit below its minimum for $d<0$ or $x>d>0$. Stop on dropping below the start, an early return, or an impossible remaining valuation budget. Accept only a first return of the target signature and require $\gcd(x,d)=1$ for reduced counts. A checked overflow flag invalidates the run. For the all-signature search at fixed $K,d$ the largest possible cap is attained at the nearest $S$ of the required sign, since the product threshold then imposes the weakest inequality. Hence the maximum of these caps over $1\le K\le100$ covers **all** sums at these periods.

**[C]** All accepted reduced cycles were checked again with unbounded integers, including all rotated numerators, odd valuations, minimum and distinctness. The independent counts agree with every overlapping unrestricted sieve cell. The caps at $(41,65)$ for $b=1,19,29$ are $1192,22649,34570$. At $(53,84)$ they are $8460,93067,3951136$ for $b=1,11,467$. At $(94,149)$ they are $3342,23394,163764,1146353$ for $b=1,7,49,343$. At $(306,485)$ the caps are $99780,92696355$ for $b=1,929$.

### 6.3 Complete spectra and minima

**[C]** All counts from here on are **primitive necklaces**, unless identified as rooted. This is the full unrestricted spectrum for the six requested smaller signatures. Each pair $(b,c)$ gives an absolute denominator and its count. The sign in §5 supplies the offset.

| $K,S$ | Total | All $(b,c)$ |
|---|---:|---|
| 12,19 | 2652 | (1,0), (23,8), (311,117), (7153,2527) |
| 17,27 | 312455 | (1,0), (5,2), (71,5), (355,16), (14303,843), (71515,3415), (1015513,60499), (5077565,247675) |
| 19,30 | 1820910 | (1,0), (193,6), (458651,9570), (88519643,1811334) |
| 22,35 | 42181080 | (1,0), (7,0), (425525537,6025778), (2978678759,36155302) |
| 24,38 | 254460624 | (1,0), (23,0), (131,5), (311,17), (3013,93), (7153,278), (8059,312), (40741,1345), (185357,5941), (937043,29309), (1055729,34833), (2506349,84300), (24281767,776350), (57646027,1851233), (328331719,10941533), (7551629537,240735075) |
| 29,46 | 38036848410 | (1,0), (39409,874), (44110909,965013), (1738366812781,38035882523) |

**[C]** Example least states at the minimum denominators, in row order except $(22,35)$, are $2263$, $187$ and $347$, $3841$, $7471$, and $1693199$. At $(22,35)$ the rooted binary word `2222222222212121111111` has $Q=2044036057063$ and gcd seven, giving an explicit witness without scanning every large starting state.

**[C]** The next table exhausts **all** requested repeated signatures. Here $g=\gcd(K,S)$, $H=D/(2^{S/g}-3^{K/g})$, and the final two columns count primitive necklaces absorbing all of $H$. A dash indicates an empty primitive class. The accompanying `spectrum.tsv` contains every divisor cell, including zeros and the corresponding gcd, for both classes in this table and the six signatures above.

| $K,S$ | $g$ | General total | General min $b$ | Binary total | Binary min $b$ | $H$ general | $H$ binary |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2,4 | 2 | 1 | 7 | 0 | — | 0 | 0 |
| 4,8 | 4 | 8 | 25 | 0 | — | 0 | 0 |
| 6,10 | 2 | 20 | 59 | 2 | 59 | 0 | 0 |
| 8,14 | 2 | 212 | 11 | 3 | 9823 | 0 | 0 |
| 10,16 | 2 | 497 | 499 | 20 | 499 | 0 | 0 |
| 12,20 | 4 | 6288 | 295 | 40 | 1753 | 0 | 0 |
| 14,22 | 2 | 14520 | 77 | 212 | 1529 | 4 | 0 |
| 16,26 | 2 | 204248 | 233 | 497 | 3437449 | 12 | 0 |
| 18,30 | 6 | 2882934 | 295 | 1026 | 7493 | 0 | 0 |
| 24,38 | 2 | 254460624 | 131 | 81686 | 185357 | 295 | 0 |
| 34,54 | 2 | 5951617738950 | 3607 | 40939888 | 25919615 | 27967 | 0 |

**[R]** Every binary entry in the last column is zero. Extrapolating that pattern would contradict §3. At $(34,54)$ all 19448 rooted binary hits on $H$ are powers, whereas the unrestricted 6262613 hits include 5311735 powers and $34\cdot27967$ primitive roots.

**[C]** The following are complete unrestricted counts through the displayed cutoffs. Nondivisors have count zero by (1).

| $K,S$ | Last $b$ tested | All $(b,c)$ through cutoff | Least state at the minimum |
|---|---:|---|---|
| 34,54 | 73013 | (1,0), (5,0), (71,0), (355,0), (3607,14), (14303,76), (18035,61), (71515,316), (73013,313) | 86089 |
| 41,65 | 17021 | (1,0), (19,0), (29,2), (551,7), (17021,254) | 3811, 7055 |
| 53,84 | 5137 | (1,0), (11,0), (467,16), (5137,132) | 436099 and 15 others |
| 94,149 | 30809 | (1,0), (7,0), (49,0), (343,1), (30809,13) | 177337 |
| 306,485 | 929 | (1,0), (929,0) | none in range |

**[C]** At $-467$ the complete set of least states is
~~~text
436099 507839 580595 613939 638563 726847 740099 760699
772691 966299 979835 995483 1006079 1045883 1133123 1457663
~~~
**[C]** The full binary search at $(41,65)$ covers $3697182450$ necklaces and gives minimum $44835377399$ with 369 minimizers. At $(53,84)$ it covers $8726900633360$ necklaces and gives minimum $5594395211$ with one minimizer. The unrestricted minima at these signatures are far smaller.

### 6.4 Positive and negative control maps

**[C]** For all signed odd $d$ prime to three with $1\le |d|\le97$, exhausting every period $1\le K\le100$ gives 115 reduced primitive cycles, 49 with $\gcd(K,S)>1$. The table gives all primitive cycles on selected maps, including scalings, and in parentheses the count with noncoprime signature. The records `reduced` and `map` in `spectrum.log` give every reduced valuation word and every map count. Scaling by each positive divisor quotient recovers all unreduced starts.

| Magnitude | Positive | Negative | Magnitude | Positive | Negative |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 (0) | 3 (0) | 5 | 6 (0) | 3 (0) |
| 7 | 2 (1) | 3 (0) | 11 | 3 (2) | 4 (0) |
| 13 | 10 (1) | 3 (0) | 17 | 3 (0) | 5 (2) |
| 19 | 2 (0) | 4 (0) | 23 | 4 (0) | 11 (0) |
| 25 | 8 (2) | 4 (1) | 29 | 5 (0) | 4 (1) |

**[C]** The basic example is $5\to11\to5$ at $+7$ with word `13`. At $+59$, the primitive binary word `112222` starts at 221 and has $(K,S)=(6,10)$. It absorbs $32-27=5$ and misses $32+27=59$. Conversely the $+233$ cycle at 647 has word `1112112112122134` and absorbs $8192+6561=14753$ in full. At this root $\delta=-3$ and the cleared pair in (4) is $(60808,16549)$, of difference $3\cdot14753$. The sum absorbs seven out of $8192-6561=7\cdot233$. At $-139$ the cycle at 1291 absorbs $2048+2187$ in full. Odd common divisors occur too, for example $+13$ at 131 with $(15,24)$ and word `111311111212125`. At $+95$ the least state 1 has period 36 and sum 72.

**[R]** These controls rule out an obstruction based just on primitivity and $g>1$. Neither signed unit map has a noncoprime primitive signature in the audited range. This finite statement supplies no general converse.

### 6.5 Targeted large-modulus joins

**[C]** At $(306,485)$ the least unsearched divisor is $84958721$. A separate binary search targets
$$
 m=929\cdot84958721\cdot1437465479=113454337348490401511 .
$$
Split into 16 consecutive tiles at the componentwise floors of $i(K,S)/16$. For a tile of length $a$ and sum $c$ enumerate the first $2^{14}$ lexicographic choices of $2a-c$ positions of ones. Multiply its numerator by $2^{\text{preceding sum}}3^{\text{following length}}$ and take the centered residue. At merge level $j=1,2,3$ keep ordinary pair sums of absolute value at most $\lfloor m/(2\cdot 2^{14j})\rfloor$, truncating each list at $2^{14}$ entries. The final two lists of lengths 16312 and 16226 give 11 exact opposite pairs. Their reconstructed numerators all have gcd exactly $m$. All 11 necklaces are distinct. The resulting denominator is $P_{26}P_{98}$.

**[C]** At $(94,149)$ the same construction with eight tiles, list cap 256 and modulus $7^3\cdot30809$ returns 256 distinct binary necklaces with that exact gcd. The unrestricted $b=343$ orbit came from the independent minimum-state sieve. The full reconstructed binary words appear in `target.log`.

**[R]** These last two joins discard cross-window pairs, modular wraps and excess list entries. Only their positive witnesses count. No negative conclusion uses the truncation. The exact interval at period 306 is still very wide.


## 7. What the random model actually predicts

**[H] Null model.** Draw one uniform residue modulo $Z_0=|D|$ per primitive necklace. Independence between necklaces is an extra hypothesis used only where stated. The choice of necklace is important because the zero event at every divisor is identical across a necklace.

**[P]** Under this model the exact one-draw probabilities are
$$
 \Pr(b=d)=\frac{\varphi(d)}{Z_0}\quad(d\mid Z_0),\qquad
 \Pr(m\mid Q)=\frac1m\quad(m\mid Z_0).
\tag{12}
$$
Indeed a residue of gcd $Z_0/d$ is $(Z_0/d)u$ with $u$ a unit modulo $d$. Counting units by removing multiples of the distinct primes gives $\varphi(d)=d\prod_{p\mid d}(1-1/p)$. This includes $\varphi(1)=1$. In particular the probability of no common prime is $\prod_{p\mid Z_0}(1-1/p)$, while the probability of full divisibility is exactly $1/Z_0$. With $N$ independent draws,
$$
 \Pr(b_{\min}>B_0)=
 \left(1-\frac{1}{Z_0}\sum_{\substack{d\mid Z_0\\ d\le B_0}}\varphi(d)\right)^N .
\tag{13}
$$
Large gaps between divisors matter. At $(22,35)$ there are no possible denominators between seven and 425525537.

**[C]** The table compares observed counts at the least attained $b$ with $N\varphi(b)/Z_0$, truncated to three decimals. The final column gives the floor of $10^9$ times total variation between the full empirical denominator distribution and (12), computed as half the sum of absolute differences. The two distributions are equivalent to gcd distributions by $d\mapsto Z_0/d$. Blank entries lack a complete unrestricted histogram.

| $K,S$ | Least $b$ | Count | Model count | Scaled total variation |
|---|---:|---:|---:|---:|
| 12,19 | 23 | 8 | 8.156 | 779187 |
| 17,27 | 5 | 2 | 0.246 | 4004724 |
| 19,30 | 193 | 6 | 3.949 | 75404 |
| 22,35 | 425525537 | 6025778 | 6025868.557 | 2149 |
| 24,38 | 131 | 5 | 4.380 | 10616 |
| 29,46 | 39409 | 874 | 862.278 | 4 |
| 34,54 | 3607 | 14 | 16.049 | 21035 |
| 41,65 | 29 | 2 | 0.407 | |
| 53,84 | 467 | 16 | 12.936 | |
| 94,149 | 343 | 1 | 0.081 | |

**[R]** The displayed minimum cell is chosen after observing the data. Its count alone is not a calibrated test. A direct test of the full unit cell has little power here.

**[C]** For the six positive signatures with $K=17,22,29,41,94,306$, the sum $\sum N/|D|$ lies in $[0.112394,0.112395)$. Adding the four negative signatures with $K=12,19,24,53$ puts it in $[0.565175,0.565176)$. No primitive unit cell is occupied in either collection. The count for $(24,38)$ has proper powers removed.

**[P]** Under uniform one-necklace marginals, even without independence, the union bound gives probability greater than $0.887605$ of **no** unit hit on the six positive signatures. For the ten signed signatures the lower bound is $0.434824$. Thus the probability of the observed zero count is large even if each individual residue is modeled as uniform.

**[C]** A different conclusion holds for a marginal. At $(34,54)$ there are $N=5951617738950$ primitive unrestricted necklaces, with $X=1190448699964$ hits modulo five. The standardized squared deviation
$$
 \frac{(5X-N)^2}{4N}=\frac{3915766664231569}{238064709558}>16000
$$
is an excess. At $(17,27)$ the corresponding count $61347$ out of $312455$ is a deficit, with squared deviation $11440/437$. The replay reports 95 nonempty signature, alphabet and prime combinations, counting only distinct prime factors within each distribution.

**[P]** Under independent uniform draws within each distribution, a count at $p$ has mean $N/p$ and variance $N(p-1)/p^2$ by adding independent indicator variances. The chance that any of the 95 squared standardized deviations reaches 16000 is at most $95/16000<0.006$ since a nonnegative random variable of mean one is at least 16000 with probability at most $1/16000$, and we can sum those bounds. This bound needs no independence between tests.

**[R]** The independent model fails as a description of the full set of prime marginals under that diagnostic. The deterministic sign law in §4 explains how even a small relative bias can be detectable in a vast population. Neither this excess nor the opposite sign at period 17 demonstrates global repulsion from $0\bmod D$. The absence of a unit cycle in this sample is compatible with rarity alone. Its mathematical cause remains unresolved.

## 8. Audit and reproduction

**[C]** Run `bash replay.sh` in the accompanying directory. The driver sets a 240000 KiB virtual-memory limit and applies a 12-second timeout to each compiler invocation, binary and Python verifier. Compilation uses `gcc -O2 -Wall -Wextra -Werror -std=c11` with `-lm`. All decisions use integers or exact rational numbers. No network access or third-party Python package is needed.

| File | Role |
|---|---|
| `arithmetic.py`, `bridges.py` | Prime certificates, folded identities, tile construction and controls |
| `inputs.py`, `join.c` | Weighted path joins, including every necessary proper period |
| `jobs.py`, `scan.c` | Exact minimum caps, first returns and independent reconstruction |
| `local.py` | Transfer counts, determinant expansions, signed error and mediant sieve |
| `targeted.py` | Large binary joins and full witness reconstruction |
| `spectrum.py` | Divisor inversion, primitive counts, sieve cross-checks and rational comparisons |
| `audit_report.py` | Report hygiene, table formatting and cross-checks against the replay outputs |
| `spectrum.tsv` | Every denominator and gcd cell of the complete searches |
| `spectrum.log`, `bridges.log`, `local.log`, `target.log` | Cycle starts, proof examples, local counts and binary witnesses |

**[C]** The radical certificates at period 306 and the prime splits at period 94 use prior factor data, checked afresh by §5. The earlier critical-signature census through period 30 and the earlier minimum search at 41 and 306 provide comparisons. The counts here come from the replay. The two input observations used in framing the problem were rotation invariance under clearing denominators and the exact factor-five transfer.

**[C]** Additional checks include the negative unit cycles at 1, 5 and 17, the two positive offset-five cycles at 187 and 347, and the period-three quintic returns at 13 and 17. In the carry-free polynomial model over the field of two elements, integer bits encode coefficients. Multiplication by $1+t$, addition of the offset and stripping powers of $t$ give returns from 1 of lengths 2, 3 and 1 at offsets 13, 31 and 35 respectively. A varying-offset integer example is $1\to5\to1$ with offsets seven and one and valuations one and four.

| Status | Test | Consequence |
|---|---|---|
| [R] | Fixed local precision and full plus-factor absorption | The family in §3 can still leave an exponential denominator. |
| [R] | Sign symmetry and offset changes | The gcd and norm calculations apply to both signs. Clearing a denominator changes the map. |
| [R] | Multiplier five and carry-free arithmetic | The coefficient three enters the transfer, the two trajectories and their size comparisons. The quintic and polynomial examples do not obey those same integer identities. |
| [R] | Varying offsets | The composed numerator becomes a sum with one offset per term. Factoring out a common constant in (1) fails. |
| [P] | Concentrated disagreement | The trimmed inequalities (5) and (6) exclude words below the specified size thresholds. |
| [H] | Full simultaneous divisibility | For arbitrary balanced halves with $Q(V)-Q(U)=z(A+B)$ the remaining test is $A-B\mid Q(U)+zA$. A proof must control this last residue for arbitrary admissible $z$, including words with no long repeated segment. |

**[H]** A specific remaining problem is to bound the number of primitive binary pairs at coprime upper half-signatures satisfying **both** this last congruence and the exact difference equation, uniformly in $z$. The repeated-segment argument disposes of a subclass under the explicit gap condition in (7). The local theorem averages over a much larger set. Neither supplies a bound below one for the simultaneous count.

---

## Part II — Wave 209-Astra-B (`Test 537`): Krasikov–Lagarias Finite-Level Obstruction, Exact $3^{13}/5^8$ Two-Sided Rational Certificates & Direct Harmonic Inverse-Tree Density Formula

# Finite residue loss and harmonic first arrivals in the Collatz inverse tree

## Abstract

[P] The strict one-step Krasikov–Lagarias threshold tends to **one**. Every positive subunit exponent has a finite certificate. No nonzero compatible family of opposing measures exists there. The basin of 1 among odd starts and among all starts has the same **positive natural density** \(p\). These conclusions already follow from results in the existing library and the earlier paper on natural density. We give proofs from the two stated library inputs and distinguish the exponent, the coefficient of a linear bound, and the question \(p=1\).

[P] Three quantitative results describe what is lost in passing between these statements. Write \(a_k\) for the one-step threshold at precision \(k\). For a block of \(d\) odd inversions retaining \(j\) trits and requiring one common lift throughout a row, write \(a_{j,d}\) for the threshold. If \(\rho_n\) is the density of the \(n\)-digit Syracuse law, let \(H_j\) be the mean of its limiting lower envelope on \(j\)-digit cells, defined in (8). Then
\[
 \liminf_{k\to\infty}(1-a_k)^{1/k}\ \ge\ \frac{2^{4/3}}3,\qquad
 \lim_{d\to\infty}d(1-a_{j,d})=\frac{-\ln H_j}{\ln(4/3)}
 \quad(j\text{ fixed}),\qquad 0<H_j<1.
\]
For the ordinary map let \(\tau(x)\) be the **first** time at 1. The reciprocal sums over finite inverse spheres satisfy
\[
 \boxed{\displaystyle
  \lim_{n\to\infty}\sum_{\tau(x)=n}\frac1x=\frac{\ln(4/3)}3\,p .}
\]
The sequence has finite total variation. The shortcut and odd clocks have their own constants. A renewal equation with summable forcing controls the entire halving-count distribution on the odd spheres.

[H] The exact decay rate of the one-step gap beyond the bounds here, the value of \(p\), and an upper bound of order \(X^{0.652}\) for the actual quintuple basin remain unresolved here. No conclusion about universal convergence follows from positive density alone.

### Evidence and dependencies

[P] A tag governs its paragraph or stated result and proof, including the associated displays. [P] denotes proof with the specified theorem inputs or an exact certificate. [C] denotes an exact replay calculation. [R] flags a false inference, limitation or control match. [H] denotes an open question. Natural logarithms are used except where a base is indicated. No priority claim is intended.

[P] The raw map halves evens and sends odds to \(qx+u\). The shortcut map combines the odd step with its first halving. On odds put \(V(x)=\operatorname{oddpart}(qx+u)\). Use \(q=3,\ u=1,-1,5\) or \(q=5,\ u=1\). A unit is prime to \(q\). A hit includes time zero. Odd targets are hit under the raw rule exactly when they are hit after stripping initial twos and iterating \(V\).

[R] The historical \(0.84\) result is [Krasikov and Lagarias, Proposition 2.1 and Theorems 2.2 and 6.1](https://arxiv.org/pdf/math/0205002). [Tao's minimum theorem](https://arxiv.org/abs/1909.03562) uses a diverging threshold and logarithmic density. [Mazur's released predecessor theorem](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/) gives positive lower natural density for every fixed target prime to three. The latter is independent corroboration. None of those references is required as an extra hypothesis in the derivations below.

[P] The relevant library and paper references are `KrasikovThirteenAndComparativeLP.lean`, §2, `AsymptoticKrasikovAndTransferSpectrum.lean`, `SuperpolynomialKrasikovAndCoalescence.lean`, lines 4500–4516 and 6122–6165, and *Natural density, first landings and the mass of an escaping ray*, Part II, sections 2–4. In particular `krasikov_lp_all_k_strictly_below_one_real` excludes strict certificates at and above one. On its own, exclusion **at** one would allow a supremum of one. The two-sided gap theorem, `krasikov_alphaStar_tendsto_one` and `krasikov_all_subunit_exponents` settle the separate limit question. Part II already states \(p>0\) and supplies a synchronized first-landing proof. The approach here also uses the marked renewal idea of *A rotating local limit for Collatz clocks*, the moment method of *Late record and the 3-adic Rényi spectrum*, and the inverse frontier comparison in *Sharp no-landing tail exponent*, §5.2. Our sphere weights are simply \(1/x\).

[P] The analytic inputs used below are the common cylinder minorant (6) and, only for the explicit density rate and sparse-ray distinctness, the following bound from `distToInt_mul_log2_three_ge_pow_nine` in `ResonantTwistedConservationAndFejerEnergy.lean`. For \(\lambda=\log_2 3,\ \gamma=2-\lambda\),
\[
 \|l\lambda\|_{\mathbb R/\mathbb Z}\ge\gamma |l|^{-9}\qquad(0\ne l\in\mathbb Z).
\]
These are previously proved mathematical inputs. This paper is an informal proof. Its replay checks the finite claims without rebuilding the library.

## 1. Which program is being optimized?

### 1.1. Difference inequalities, strict certificates and flows

[P] Put \(R_k=(\mathbb Z/q^k)^\times,\ B=2^{-a},\ A=(q/2)^a\). At input \(v\) the even inverse is \(2v\). The shortcut odd inverse is \((2v-u)/q\) if integral and positive. Retain a unit odd inverse only. For \(k\ge2\) it is active exactly when \(2v-u=0\bmod q\) but \(2v-u\ne0\bmod q^2\). Let \(r=(2v-u)/q\bmod q^{k-1}\) then, and \(L_v\) be its \(q\) lifts to \(R_k\). Set the missing odd term to zero. Define
\[
 T_{k,a} Q(v)=B Q(2v)+A\min_{w\in L_v}Q(w).                    \tag{1}
\]
The strict dual asks for \(Q\ge0,\ TQ>Q\) in every coordinate. Replace a minimum by a variable bounded above by each lift, or impose all the rows. A common slack of one is equivalent by scaling. Strictness permits downward rational rounding of both coefficients and rational approximation of \(Q\), then clearing denominators. This is the integer certificate convention of `HasKrasikovDualCert`. At \(k=1\) the quotient could be a nonunit for some lift, so the guaranteed odd term is zero. Its positive threshold is zero by convention.

[P] For the historical \(q=3,u=1\) reduction, keep \(v\equiv2\bmod3\). Write \(y\) for the binary logarithmic budget and \(\phi^-_{k-1}\) for the minimum across lifts of the corresponding counts. The right side in the lower difference inequalities for \(\phi_k^v(y)\) is
\[
 \phi_k^{4v}(y-2)+
 \begin{cases}
 \phi^-_{k-1}((4v-2)/3,y+\lambda-2)&v=2\bmod9,\\
 0&v=5\bmod9,\\
 \phi^-_{k-1}((2v-1)/3,y+\lambda-1)&v=8\bmod9 .
 \end{cases}
\]
Here the original functions use the bounded-trajectory, noncyclic-root convention of Proposition 2.1, \(y\ge2\). The LP minimizes \(C_{\max}\) with \(1\le c_v\le C_{\max}\) and \(c_v\) at most the right side after replacing a translate by \(c\,2^{a\,\mathrm{shift}}\). The auxiliary \(c^-\) are bounded above by all three lifts. This follows directly in (1) by saturating \(Q(w)=B Q(2w)\) for \(w=1\bmod3\). For \(v=2\bmod9\) this also doubles the odd child, permuting its lifts bijectively. Strict reduced inequalities allow a sufficiently small downward adjustment at the eliminated rows. Conversely strict full rows give strict reduced rows.

[P] The opposing **primal** uses masses \(x_v\ge0,\ \sum x_v=1\) and flows \(z_{vw}\ge0\) on active lifts, with \(\sum_{w\in L_v}z_{vw}=x_v\) at active rows. It asks for
\[
 Bx_{w/2}+A\sum_{v:w\in L_v} z_{vw}\ \le x_w\qquad(w\in R_k).      \tag{2}
\]
Multiply each row by its assigned mass and sum to prove incompatibility. For completeness, normalize \(Q\) on the simplex and take the convex image of all its lift-specific slacks, one coordinate per row choice. If it misses the open positive orthant, separation gives nonzero nonnegative row weights with every column sum of weighted slacks nonpositive. Normalizing their sum to one gives (2), including a single weight on each inactive row. A vector of masses without its lift allocation does not specify the finite problem.

[P] Feasibility descends from \(a\) to \(ta,\ 0<t<1\), by taking \(Q^t\) and using \((b+c)^t\le b^t+c^t\). A non-strict positive witness produces a strict inequality on active rows after that operation. Slack propagates around the doubling orbit by forming a positive sum of successive iterates, since \(T\) is superadditive and dominates \(BU\) with \(UQ(v)=Q(2v)\). More explicitly, \(T^mQ-Q>0\) everywhere after a whole orbit and \(T(\sum_{i<m}T^iQ)\ge\sum_{i=1}^m T^iQ\). Doubling cycles through \(R_k\) for both primes. The orders modulo \(q\) are \(q-1\), and \(v_q(2^{q-1}-1)=1\). Raising a number \(1+q^j b,\ q\nmid b,\ j\ge1\), to \(q\) increases the valuation of its difference from one by exactly one, by the binomial expansion. This proves the order assertion. Consequently the historical positive feasibility supremum agrees with the strict threshold. Strict witnesses lift to larger \(k\) by ignoring extra digits.

[P] An exact implicit description of \(a_k\) is the unique positive crossing
\[
 \min_\sigma r(BU+A O_\sigma)=1 ,
\]
where each deterministic policy selects one active lift per row and \(r\) is spectral radius. Indeed \(Q\mapsto TQ/\sum TQ\) on the simplex has a fixed point by Brouwer. It is positive because a zero propagates by doubling. Each policy dominates the resulting eigenvector equation, an argmin policy attains it, and the maximal coordinate ratio test proves the formula. The minimum of finitely many continuous Perron roots is continuous. At zero every row sum is at least one with strictness somewhere, so the preceding propagation applies. A crossing at any higher exponent would imply strict feasibility below it. The upper bounds below ensure a crossing. The exponent enters exponentially, so rational LP data do not imply a rational optimal exponent.

[P] For \(u=1\), sum the strict slack times \(v^{-a}\) over reaching units \(v\le N/2\). Each incoming term is paid by a distinct reaching parent \(\le N\), because parity fixes the inverse branch and \(((2v-1)/q)^{-a}\ge A v^{-a}\). Subtract the original weighted sum. The slack at 1 alone gives \(\pi_1(N)\ge (\mathrm{slack}(1)/\max Q)(N/2)^a\) for \(N\ge2\). This proves soundness without induction across an advanced argument. The other tripling offsets have identical LPs under division by \(u\) in the residue ring. For their actual counts we use the first-arrival proof below, avoiding a sign error at negative offset and the formal negative parent at \(u=5\).

### 1.2. What additional digits and common lifts can do

[P] Append a dyadic coordinate \(h\bmod2^m\). Its two inverse values are \(2h\) and \(q^{-1}(2h-u)\) modulo \(2^m\). For an odd inversion of letter \(e\) the latter becomes \(q^{-1}(2^e h-u)\), necessarily odd. The ternary lift still ranges freely by the Chinese remainder theorem. Suppose a joint weight works. At each odd-prime residue take its **maximum** over dyadic coordinates, and evaluate the joint inequality at a maximizing coordinate. Replacing every child weight by its maximum only enlarges the right side, even inside a minimum. Conversely a weight ignoring the dyadic coordinate works unchanged. This proves exact equality of thresholds, including for a block with a common lift, since the set of possible odd-prime lifts is unchanged. It covers exact valuation labeling on odd inputs. It requires the stated constant-offset inverse branches.

[P] More explicitly, for \(d\) shortcut steps one may keep the same full lift \(z\equiv v\pmod{q^k}\) for all descendants. For each \(z\bmod q^{k+d}\), sum \(B^{d-o} A^o Q(w\bmod q^k)\) over all admissible paths with \(o\) odd edges ending at \(w\). Require that sum to exceed \(Q(v)\) for every such \(z\). This is a finite LP. The opposing flow mixes complete lifted rows and requires each incoming weighted column to be at most its starting mass as in (2). Re-minimizing separately along paths gives the weaker iteration \(T^d\), which has the same threshold as \(T\) by superadditivity and telescoping. With full lifts the threshold lies between \(a_k\) and \(a_{k+d-1}\). For the upper bound write \(\mathcal T\) for the unminimized one-step operator on \(q\)-adic units. The sum \(\sum_{i<d}\mathcal T^i Q\) uses at most \(k+d-1\) digits and its one-step slack is positive at every lift by telescoping. Taking the last minimum preserves strictness.

[P] For the rest of the analytic argument take \(q=3,u=1\), conjugating other unit offsets when working on residues. Use full-ring Haar means, denoted by brackets, with weights zero on nonunits unless stated otherwise. Put
\[
 C_a f(v)=\sum_{\substack{e\ge1\\2^ev=1\bmod3}}
 (3/2^e)^a f((2^e v-1)/3),\qquad
 M(a)=\frac{3^{a-1}}{2^a-1},\qquad \langle C_a f\rangle=M(a)\langle f\rangle .       \tag{3}
\]
For each \(e\) the inverse substitution has image a ball of measure \(1/3\), proving the mean formula. A constant input 1 here means the full ring. Write \(C=C_1,\ \rho_n=C^n1\). Then \(\rho_1=0,1,2\) on \(0,1,2\bmod3\), respectively. At each step the new function needs at most one more digit. All letters returning to the same row repeat with the order of 2 at the working modulus, so each infinite series can be summed geometrically.

[P] The common-lift **odd block** program at fixed stored precision \(j\ge1\) is
\[
 G_{j,d,a} f(r)=\min_{v=r\bmod3^j} C_a^d f(v),\qquad G_{j,d,a}f>f \quad(r\in R_j).       \tag{4}
\]
The minimum is finite at precision \(j+d\). A row contains all words on the same lift. This differs from providing an adversary with a new digit after each individual edge. The opposing program is again (2) with whole rows as actions. Strictness is downward closed by the power argument. The mean rules out \(a=1\), hence all higher exponents.

[P] At \(d=1\) (4) is equivalent to (1) at \(k=j+1\). Indeed put \(Mf(v)=\mathbf1_{2v=1\bmod3} f((2v-1)/3)\), distinguishing the operator \(M\) from \(M(a)\). Then
\[
 (I-BU) C_a=A M .                                                   \tag{5}
\]
Given a strict (1), use the minimum of \(Q\) over its last digit as \(f\). Applying the positive series \((I-BU)^{-1}\) yields \(C_a f>Q\) on units. Conversely for (4) put \(Q=\sum_{i=1}^d C_a^i f\), of precision \(j+d\). The full one-step slack equals \(A M(C_a^d f-f)\), uniformly positive on every active lift, zero elsewhere. The minimum at level \(j+d\) retains this property. Propagation as above makes all rows strict. Thus \(a_{j,d}\le a_{j+d}\). Also \(a_{j,1}\le a_{j,d}\) by iteration on full lifts. In particular, increasing block length spends additional digits even when the stored state is small.

## 2. The one-step gap and the proposed measure

### 2.1. The short cylinder input

[P] For a reverse word \(w=(e_1,\ldots,e_b)\) of positive letters put \(S_i=\sum_{l\le i}e_l,\ W_i=3^i 2^{-S_i},\ B_i=\sum_{l\le i}3^{l-1}2^{-S_l}\). Write \(s=S_b,\ W=W_b,\ B_w=B_b\). Thus \(v=W_i v_i+u B_i\) at every prefix. Congruences use dyadic fractions modulo powers of three. The library theorem `common_short_cylinder_minorant` states the following. Fix an integer \(L\ge1,\ 0<\theta<1\). For \(b=101h^2,\ p_b=101h,\ h\) sufficiently large, and any integer \(0\le K\le b^\theta\), there are nonnegative functions \(g_s\) at precision \(p_b\), supported on units and \(9b/5\le s\le3b\), such that, for every \(z\bmod3^{b+K}\),
\[
 g_s(z)\le3^{b+K}2^{-s}\#\{w: S_b=s,\ B_w\le b^D,\ B_w=z\bmod3^{b+K}\},
 \qquad \sum_s\langle g_s\rangle\ge1-C_L b^{-L}.                    \tag{6}
\]
The integer \(D\) and constants may depend on \(L,\theta\). The real offset cutoff is essential for the integer application.

[P] For each root \(v\) and requested child cell \(y\bmod3^K\), substitute \(z=u^{-1}(v-Wy)\). This specifies the endpoint and forces integrality of each prefix by reduction modulo \(3^i\). The coarse argument is \(u^{-1}v\bmod3^{p_b}\), independently of \(y\). The available weight \(W\) in this clock and cell is at least \(3^{-K}g_s(u^{-1}v)\). One may thin weights fractionally down to this exact quantity. At the next block, summing over those cells therefore produces a Haar mean, regardless of any unobserved higher digits.

[P] Write \(g=\sum g_s\) for \(u=1\). Then \(g\le\rho_b\), by taking all child cells. Also
\[
 \langle g_s\rangle\le 2^{-s}\binom{s-1}{b-1}=P_b(s).
\]
This is the law of a sum of \(b\) independent variables with probabilities \(2^{-e}\), mean 2 and variance 2 per letter. We may restrict to \(|s-2b|\le b^{2/3}\) with the same order of defect for any fixed \(L\). Indeed the generating function of one letter is \(z/(2-z)\). Its centered log moment generating function is \(O(t^2)\) near zero, so Markov at \(t=\pm c b^{-1/3}\) for small \(c>0\) gives exponentially small tails in \(b^{1/3}\). We use both versions of (6).

### 2.2. Limit, effective obstruction, and compatibility

[P] Take \(K=p_b,\ \theta=3/4,\ \eta=C_L b^{-L}\) with \(C_L\ge1\). On (6) one has \(W\le2^{-b/5}\). For \(a=1-40\eta/b\), summing against \(g\) at the child gives
\[
 C_a^b g\ge 2^{8\eta}(1-\eta)g\ge (1+\eta)g
\]
for large \(b\). Every unit can reach any prescribed cell by a single suitably chosen exponent. In fact the parity is fixed and \(v_3(4^i-1)=1+v_3(i)\), so the next \(3^t\) choices sweep all cells modulo \(3^t\). Hence the left side is positive even where \(g=0\). Equation (4) and the lift to (1) give \(a_{b+p_b}\ge a\). Consecutive such levels have bounded ratio. It follows that \(1-a_k\ll_L k^{-L}\) for every fixed \(L\), and \(a_k\to1\). This argument also proves \(\pi_1(X)\gg_\varepsilon X^{1-\varepsilon}\) by the slack sum. The constants from this argument depend on the level.

[P] A simultaneous countermeasure on the unit group would have to satisfy (2) at **every** precision. More explicitly, with \(E(v)=2v,\ O(v)=(2v-u)/q\) on the active set \(D_o\), it is a probability \(\nu\) with \(B E_*\nu+A O_*(\nu|_{D_o})\le\nu\). Projection yields (2) by assigning mass according to the true quotient's next digit. Conversely, if (2) holds at unbounded levels for the same \(a\), extend the normalized masses arbitrarily within their cells and take a subsequence converging on every cylinder by diagonal extraction. The limiting compatible masses define a probability on the compact inverse limit. On any fixed output cylinder the actual quotient is determined one level higher, so every policy has that same projection at sufficiently high level. This proves the measure inequality on cylinders, hence on Borel sets by monotone approximation.

[R] Thus there is **no** such measure at \(0<a<1\) for tripling, even without assuming consistency in advance. Concentrating all mass on the deliberately discarded nonunits changes the problem. At \(a=1\) normalized Haar on units works with equality, since the odd push of its active restriction is \(1/q\) times Haar. For \(q=5\) it works whenever \(B+A/5\le1\). At \(a=163/250\) upper bounds \(A\le9088/5000,\ B\le3182/5000\) give \(9088+5(3182)=24998<25000\). Downward closure excludes every higher exponent as well. The comparison bounds how well this LP can certify a lower bound.

### 2.3. A lower bound on the exponential scale of finite loss

[P] Write \(\Delta_k=\rho_k-\rho_{k-1}\) on the full ring. For a strict witness at \(1/2\le a<1\), take \(f\) from (5), normalized to mean one at level \(k-1\). We have \(C_a f\ge f\), so \(\|C_a f-f\|_1=M(a)-1\). Also \(\|(C-C_a)f\|_1\le \tfrac13\sum_e|3/2^e-(3/2^e)^a|=O(1-a)\) by a convergent geometric derivative bound. The operator \(C\) contracts \(L^1\). Its adjoint chooses \(x\mapsto(3x+1)/2^e\) with weight \(2^{-e}\). Consequently after \(k\) steps the projection to \(k\) digits forgets the initial density of mean one. The \(\rho_k\) form a martingale by the same projection. Telescoping and then projecting to \(k-1\) digits gives
\[
 \|\rho_k-f\|_1\le C_0 k(1-a),\qquad
 \|\Delta_k\|_1\le 2C_0 k(1-a).                                     \tag{7}
\]
This pins every sufficiently efficient dual to the actual Syracuse law.

[P] We next show \(\|\Delta_k\|_2^2\gg1\) for large \(k\). The diagonal in \(\|C\rho_{k-1}\|_2^2\) equals \(3\sum_{e\ge1}4^{-e}\|\rho_{k-1}\|_2^2=\|\rho_{k-1}\|_2^2\). All cross terms are positive or zero. Section 3.1 below proves \(\rho_n\ge c>0\) on units for every \(n\ge1\) using only (6). In the cross term \(e=1,7\) both quotient arguments are units on the fixed positive-measure set \(2v=4\bmod9\), since \(2^6=1\bmod9\). Martingale orthogonality now gives the assertion. At each finite level there is also strict variation. If \(\rho_{i+1}\) depended on only \(i\) digits, (5) would force \(\rho_i\) to depend on \(i-1\) digits by evaluating at \(v=(3x+1)/2\). Descent contradicts nonconstant \(\rho_1\).

[P] For fixed real \(t>2\), we claim
\[
 \int \rho_n^t\ \ll_t\left(\frac{3^{t-1}}{2^t-1}\right)^n .
\]
Here is the spacing proof. For a fixed root cell modulo \(3^n\), let \(l_s\) count compatible words of clock \(s\). The integer \(J=2^s B_w\) determines the word at that clock. Subtract \(3^{n-1}\), then read the last valuation from the resulting power of two multiplying an odd integer, continuing recursively until the first letter is known by subtraction from \(s\). At fixed \(s\), the positive numbers \(J/3^n\) are spaced by at least one. Hence \(l_s^{t+\xi}\ll_t\sum_w(1+J/3^n)^{t-1+\xi}\) for small fixed \(\xi>0\). Also \((\sum_s2^{-s}l_s)^t\ll_{t,\xi}\sum_s2^{-ts}l_s^{t+\xi}\). To see the latter, write the sum on the right as \(D_0^{t+\xi}\). Then \(l_s\le D_0 2^{ts/(t+\xi)}\). Integrality forces \(2^{-s}\le D_0^{(t+\xi)/t}\) for nonzero terms. Summing the geometric upper bound from the first possible index proves the inequality, with the zero case immediate.

[P] Integrate the resulting estimate for \(3^n\sum_s2^{-s}l_s\) raised to power \(t\). Each word occurs in one cell. Factoring out the claimed exponential leaves the moment of \(1+J/3^n\) at order \(t-1+\xi\) for independent tilted gaps of mass \((2^t-1)2^{-te}\). In reverse order \(J/3^n\) is a third times the sum of products of \(0,\ldots,n-1\) factors \(2^e/3\). At order \(t-1\) the moment of one factor is \((2^t-1)/3^{t-1}<1\), since the logarithmic derivative of this ratio is negative already at two and decreases thereafter. The strict inequality persists for small \(\xi>0\). The triangle inequality in that moment norm proves boundedness.

[P] Apply Hölder interpolation \(\int|\Delta|^2\le(\int|\Delta|)^{(t-2)/(t-1)}(\int|\Delta|^t)^{1/(t-1)}\). Combining with (7), then taking \(a\uparrow a_k\), yields for large \(k\)
\[
 1-a_k\gg_t k^{-1}\left(\frac{2^t-1}{3^{t-1}}\right)^{k/(t-2)} .
\]
Taking the lower root limit and then \(t\downarrow2\) gives \(2^{4/3}/3\). The old explicit bound \(1/(32\cdot7^{k-2})\) remains useful at specified finite levels as this argument does not optimize a prefactor. The energy lower bound also explains the failure of a uniformly bounded second-moment shortcut.

## 3. The exact fixed-precision block law

[P] For \(j\ge1\) define the finite-cell floor and its mean by
\[
 h_j(r)=\lim_{l\to\infty}\min_{z=r\bmod 3^j}\rho_l(z),
 \qquad H_j=3^{-j}\sum_r h_j(r).                                     \tag{8}
\]
The minima decrease for \(l\ge j\) by conditional averaging. We will prove, for every fixed \(c\ge0\), uniformly on the simplex \(f\ge0\) of unit-supported \(j\)-digit functions with full-ring mean one,
\[
 \lim_{d\to\infty}G_{j,d,1-c/d} f(r)=e^{c\mu}h_j(r),\qquad
 \mu=\ln(4/3).                                                       \tag{9}
\]
This statement concerns worst lifts. A small average error cannot simply be evaluated at a minimizing lift.

### 3.1. Continuations that keep shrinking

[P] Fix \(L=12,\ \theta=3/4\). For a sufficiently large admissible base \(b=101h^2\), use blocks at sizes \(b_i=4^i b\) in increasing order with one to five copies of each, then a final remainder \(0\le r_0<b\). Every sufficiently large length \(N\) is represented. Indeed after division by \(b\), sums of \(m\) digits in \(\{1,\ldots,5\}\) in base four fill the interval \([(4^m-1)/3,5(4^m-1)/3]\) by induction. These intervals overlap or touch. The largest block is comparable to \(N\).

[P] Request \(2p_{b_i}\) extra digits in every block except the last, so both possible next precisions are covered. In the last take at least \(r_0+j\) and \(2p_{b_i}\), permissible for large \(N\) at fixed base and \(j\). In (6) retain the narrower central clocks from §2.1. Write \(g_b\) for the first block's summed minorant, independent of \(N\) once there are at least two blocks. Then \(0\le g_b\le\rho_b,\ \|\rho_b-g_b\|_1\ll b^{-12}\). Thinning and summing across cells gives a critical total at least
\[
 g_b(v)\prod_{\text{later blocks }l}\langle g_l\rangle
 \cdot\langle C^{r_0} f\rangle\ \ge\ g_b(v)(1-O(b^{-12})).
\]
The last mean is one and the defective masses sum to \(O(b^{-12})\). For \(a=1-c/d,\ N=d-O_b(1)\), the completed blocks on every retained path satisfy
\[
 -\ln W_{\rm blocks}=\mu(N-r_0)+O\left(\sum_l l^{2/3}\right)
 =\mu d+O_b(1)+O(d^{2/3}).
\]
The residual tilt costs at most the factor \((3/2)^{-cr_0/d}\) from below. Consequently
\[
 C_{1-c/d}^N f(v)\ \ge\
 e^{c\mu}(1-O(b^{-12})-o_{d\to\infty}(1))g_b(v).                    \tag{10}
\]
All little-oh limits here keep \(b,j,c\) fixed.

[P] We need a separate uniform continuation bound. Fix one large base \(b_*\) once and for all, **independent of the later comparison scale**. From any unit \(v\) take one bounded seed letter into a maximizing cell of \(g_{b_*}\), using the sweep after (6). Its weight is bounded below by a positive constant. The preceding construction for the remaining length gives, for every length \(N\ge1\), a family ending with total \(\sum W_N f(v_N)\ge c_0>0\), all of whose prefixes satisfy
\[
                       W_i\le C_* e^{-\kappa i}                     \tag{11}
\]
for some \(\kappa>0\). Indeed completed blocks contract by at least the factor \(2^{-l/5}\) for length \(l\), while an internal multiplier is at most \(3B_w\le3l^D\). Before a block of size \(l\) at least \((l-b_*)/3\) letters have already been completed, enough to absorb the polynomial and give exponential decay even inside the block. The short final remainder costs at most \((3/2)^{b_*}\). For the finitely many short lengths use bounded letters keeping intermediate points units and a final bounded sweep into a cell maximizing \(f\). Constants depend on \(j\) but are uniform in \(v,f,N\). The paths may be thinned, always with factors at most one. All positive-weight paths remain on units.

[P] Applying this with \(f=\rho_1\) shows \(\inf_{n\ge1,v\ {\rm unit}}\rho_n(v)>0\). Thus \(H_j>0\). Since \(\rho_{j+1}\) is nonconstant on at least one \(j\)-cell, the mean of its cell minima is strictly smaller than its mean one, so \(H_j<1\).

### 3.2. Bounding an exceptional lift

[P] For fixed \(t\ge j\), the conditional mean of \(C_a^d f\) at precision \(t\), \(d\ge t\), is \(M(a)^{d-t} C_a^t1\). This follows by substitution in the outer \(t\) letters. Each further digit has been averaged out, leaving the mean of \(C_a^{d-t} f\). Since \((\ln M)'(1)=-\mu\), taking the smallest such mean on the chosen \(j\)-cell gives the upper bound in (9) by taking \(d\to\infty\) and then \(t\to\infty\). In particular the minimizing value is bounded independently of \(d,f\).

[P] Choose a minimizing lift \(z\). At that lift \(C^d f(z)\le(3/2)^c C_{1-c/d}^d f(z)\ll1\), since \(W_d\le(3/2)^d\). By (11), at every depth \(i<d\) the sum of \(W_i\) over unit-ending prefixes is bounded uniformly. This follows by attaching the guaranteed continuations of length \(d-i\) and summing. In particular every live prefix has \(W_i\ll1\) and \(B_i\ll i\).

[P] Fix a new large admissible comparison base \(b\). Take \(d>b^2+b+1\), eventually as large as needed for (10). For \(b\le i\le b^2\), let \(E_i\) be the contribution to \(C^i\rho_b(z)\) from prefixes with \(W_i>3^{-b}\). Then for some such \(i\)
\[
                                 E_i\ll b^{-1}.                      \tag{12}
\]
To prove this, write \(\rho_b=C^{b-1}\rho_1\). At time \(i+b-1\) append the continuations of (11) through time \(d\). Their full critical mass against \(f\) is at least \(c_0 E_i/2\), since \(\rho_1\le2\). The prefix weight at the join is bounded. Hence from time \(i+Lb\) onward every such path has weight at most \(3^{-b}\), for a sufficiently large fixed integer \(L\) here. Indices spaced by \(Lb\) therefore give disjoint full words. There are \(\gg b\) such indices, and their sum is bounded by a constant times \(C^d f(z)\). This proves (12). The estimate charges the entire \(b\)-letter continuation after a bad prefix, so it does not multiply a small exceptional mass by an uncontrolled terminal maximum.

[P] At this selected \(i\), compare \(g_b\) with \(\rho_b\) on the remaining prefixes. For clock \(s\le10i\) and specified endpoint \(y\bmod3^b\), the integers
\[
                 2^s B_w\equiv 2^s z-3^i y\bmod3^{i+b}
\]
are distinct by §2.3 and lie in \([0,C i 2^s]\). Thus the whole weight in that clock and cell is at most \(W_i+Ci\,3^{-b}\ll i3^{-b}\), since \(W_i\le3^{-b}\). Summing against \(\rho_b-g_b\) costs \(O(i^2 b^{-12})\). Clocks \(s>10i\) contribute at most \(2^b[3(\sqrt2+1)/32]^i\), using \(\|\rho_b\|_\infty\le2^b\) from the one-letter parity sum and Markov at \(\sqrt2\) for the gap sum. It follows that
\[
 C^i g_b(z)\ge \rho_{i+b}(z)-O(b^{-1})\ge h_j(r)-O(b^{-1}).
\]
Apply (10) to the remaining \(d-i\) letters. For the initial prefix \(W_i^{1-c/d}\ge(3/2)^{-ci/d}W_i\). First let \(d\to\infty\), then \(b\to\infty\). This proves (9), uniformly as claimed.

### 3.3. Extracting the threshold

[P] If \(e^{c\mu}H_j<1\), integrating (9) rules out strict feasibility for all large \(d\). If it exceeds one, \(f=h_j/H_j\) is a strict witness for all large \(d\), since every unit cell has positive floor. Downward closure squeezes \(d(1-a_{j,d})\) to the constant in the abstract. At \(j=1\), \(\rho_n(2v)=2\rho_n(v)\) for \(v=1\bmod3\) and \(n\ge1\). Hence \(H_1\) equals the limiting minimum on units. This constant is defined by exact decreasing finite rational minima.

[P] The coefficient in the depth law also tends to zero faster than any inverse power as the stored precision grows. Fix terminal weight \(\rho_1\) and set \(c=0\) in (10). For every sufficiently large length \(d\), the left side is \(\rho_{d+1}\). On any cell of precision \(j\ge p_b\), the right side is constant. Take cell minima and then the limit in \(d\), obtaining \(H_j\ge(1-O_L(b^{-L}))\langle g_b\rangle\). Here one repeats the construction with any fixed defect power \(L\) in place of 12. Choose \(h=\lfloor j/101\rfloor\) so \(b\asymp j^2\). Thus \(1-H_j\ll_A j^{-A}\) for every \(A\). This is an iterated limit. It gives no uniform onset in \(d\) as \(j\) varies.

[R] The fixed-\(j\) theorem does not imply a \(1/k\) gap for (1). The block spends \(j+d\) digits in evaluating a row. The one-step optimizer at that full precision has a superpolynomially smaller gap. Also, an adversary who may change a lift between siblings sees a different program. These distinctions explain why averaging alone misses the scaling.

## 4. A density formula using actual first arrivals

### 4.1. A marked renewal with summable forcing

[P] Fix a positive odd target \(y\) for a tripling map. Allow changes of the odd rule at \(O(X^\sigma)\) odd sources through \(X\), \(0<\sigma<1\), preserving a positive odd successor and a positive halving count. At a successful odd start let \(n\) count odd transitions and \(s\) total halvings **up to the first visit**. Define a nonnegative array
\[
 F_{n,s}(t)=2e^{-t}\#\{x\le e^t:x\ {\rm odd},\ \text{first hit has clocks }(n,s)\}.
\]
Misses contribute zero. Extend arrays by zero at negative indices. Write \(f(t)=\sum F_{n,s}(t)\), and let \(S_{1,e}\) shift an array by \((1,e)\). Then
\[
 R(t)=F(t)-\sum_{e\ge1}2^{-e}S_{1,e}F(t+\ln3-e\ln2),\qquad
 \|R(t)\|_1\ll_A (1+t)^{-A}\quad(t\ge0)                              \tag{13}
\]
for every \(A>0\). Also \(R(t)=0\) for \(t<-\ln(3/2)\).

[P] To prove the estimate, first compare odd starts in different ternary classes in \([Y,2Y)\), \(T=\ln Y\), \(K\le T^\beta\) for fixed \(\beta<1\). Take \(b=101h^2\sim\epsilon T\) in (6), with \(\theta>\max(1/2,\beta)\) and small fixed \(\epsilon\). At each retained clock \(s\) take every odd \(v\) in \([WY+5b^D,2WY-5b^D)\). The inverse substitution in §2.1 yields at least \(g_s(u^{-1}v)/(3^K W)\) sources per input class, all in the required interval. Here \(WY\ge Y2^{-3b}\) dominates every offset, ensuring positivity. The forward valuations determine the word. This gives a common submeasure on \((s,v)\) after normalization by \(2\cdot3^K/Y\). Its mass is at least \(1-O_A(T^{-A})\) by summing over whole odd periods of length \(2\cdot3^{p_b}\). The relative endpoint loss is \(O((b^D+3^{p_b})/(WY))\) at each clock and is exponentially small. The total source mass is \(1+O(3^K/Y)\).

[P] Before the first edit, all retained paths stay between \(cY2^{-3b}\) and \(CY2^{3b}\). This follows either from the prefix offset identity or from at most \(3b\) shortcuts, with sufficiently large \(Y\). Thus none has yet seen \(y\). Each edited source can have at most \(2^l\) predecessors in \(l\) true shortcut steps. The relative loss is \(O(3^K Y^{\sigma-1}2^{3b(1+\sigma)})\), exponentially small for small \(\epsilon\). The terminal clocks, including a possible miss, are now a common deterministic function of the marked data \((s,v)\), adding \((b,s)\) to the clocks from \(v\). Thus the comparison holds in array \(\ell^1\) even for arbitrarily late hits. Summing octaves down to \(\sqrt Y\) and bounding smaller starts by their count gives the cumulative comparison. For a fixed \(K\) this needs no adjustment of \(\beta\). For growing \(K\) one may use a slightly larger exponent.

[P] For one true letter \(e\), the input odds lie in one class modulo \(2^{e+1}\). Their images run through the odd class \(u2^{-e}\bmod3\) up to \((3\exp(t)+u)/2^e\), with only bounded endpoint corrections. The image count carries the factor \(3/2^e\) from the length and \(1/3\) from the cell. The normalized mass factor is \(2^{-e}\) by the cumulative comparison. For \(e\le t/(4\ln2)\) the errors sum to \(O_A(t^{-A})\) by the geometric factors, plus \(O(te^{-t})\) for rounding and the exceptional target itself. Larger letters cost \(O(e^{-t/4})\) by one divisibility condition. Edits cost \(O(e^{-(1-\sigma)t})\). This proves (13).

### 4.2. The scalar limit

[P] The following derivation records exactly how much of the quantitative density theorem is required. Work in binary height \(v=t/\ln2\) and set \(l(v)=f(v\ln2)\). For a geometric gap \(G\) with \(\Pr(G=e)=2^{-e}\), (13) gives \(l(v)=\mathbb E l(v+\lambda-G)+O_A(v^{-A})\). The function is bounded, and changing \(v\) by \(|h|\le1\) costs \(O(|h|+2^{-v})\) by counting endpoints. Iterate \(m=\lfloor v/4\rfloor\) times, including from \(v+i\) for integers \(|i|\le v/4\). The probability that the gap sum exceeds \(0.7v\) is at most \((11/9)^m(11/10)^{-0.7v}\). Until then the arguments stay above \(0.05v\), so telescoping costs \(O_A(v^{-A})\) after increasing the input exponent. The mass function \(P_m\) is unimodal with maximum \(O(m^{-1/2})\), by the ratio \(s/[2(s-m+1)]\) of consecutive masses and Stirling's formula. Its distance in total variation from its unit shift is its maximum. Therefore \(|l(v+i)-l(v)|\ll (1+|i|)v^{-1/2}\). The renewal equation and the finite first moment give the same bound for the shift \(\lambda\), with an absolute constant.

[P] Pigeonhole the first \(Q+1\) multiples of \(\lambda\), \(Q=\lfloor v^{9/20}\rfloor\). A reduced fraction \(a/b\) with \(b\le Q,\ |b\lambda-a|\le1/Q\) has \(b\gg Q^{1/9}\) by the stated two-log bound. The first \(b\) rotations are within \(1/Q\) of a permuted \(1/b\) grid. Combining at most \(Q\) shifts by \(\lambda\), an integer correction, and the endpoint estimate proves
\[
 |l(v+h)-l(v)|\ll v^{-1/20}+|h|v^{-1/2}\quad (|h|\le v/8).
\]
The flux \(\mathbb E\int_{v+\lambda-G}^v l(w)\,dw\) has almost-everywhere derivative \(l(v)-\mathbb E l(v+\lambda-G)\), integrable at infinity by (13). Its limit is approached with superpolynomial accuracy in \(v\). The shift estimate and geometric tail identify this flux with \(\gamma l(v)+O(v^{-1/20})\). Hence for a constant \(p_y\) we have \(f(t)=p_y+O(t^{-1/20})\). Stripping initial twos gives
\[
                 \pi_y(X)=p_y X+O(X(\ln X)^{-1/20}).                \tag{14}
\]
Indeed initial powers up to \(\sqrt X\) leave comparable logarithmic heights, and the rest have geometric total \(O(X^{-1/2})\) after normalization. For the true root set \(p=p_1\).

[P] For fixed \(m,k\) the same limiting share holds within every class modulo \(2^m3^k\). To see this on odds, expose a fixed number \(m\) of full letters, which fixes the first \(m\) low binary digits. For prescribed letters with sum \(s\), the input odd cylinder is a single class modulo \(2^{s+1}\), by successive division by powers of two and invertibility of 3 there. Intersecting with a ternary class sends it onto one odd class modulo \(3^{k+m}\). Endpoint and early-target exceptions have zero density for that word, as do edits pulled back through finitely many fixed letters. The comparison above applies to its image. The discarded words have arbitrarily small upper density by truncating each of the finitely many letters, since their cylinder masses sum to one. Finally strip initial twos, truncating that geometric tail too. This argument makes no assertion about classes modulo factors of the offset such as 5.

### 4.3. Reciprocal sums on the actual tree

[P] Put \(E_{n,s}=\int_\mathbb R R_{n,s}(t)\,dt\). Then \(\sum |E_{n,s}|<\infty\) by (13). The scalar integral telescopes at height \(T\) to \(\mathbb E\int_{T+\ln3-G\ln2}^T f(t)\,dt\). Boundedness and (14) yield
\[
                         \sum E_{n,s}=\mu p_y .                      \tag{15}
\]
Integrating a single entry of \(F\) gives \(D_{n,s}=2\sum 1/x\) over its odd sources, by integrating \(2e^{-t}\) from \(\ln x\) upward. Every fixed entry is finite, for instance by induction in \(n\) using (13), starting from \(n=0\). Thus, with \(P_0\) unit mass at zero,
\[
 D_{n,\cdot}=\sum_{i=0}^n P_{n-i}*E_{i,\cdot},\qquad
              \|D_{n,\cdot}-\mu p_y P_n\|_1\longrightarrow0 .        \tag{16}
\]
For the limit, a fixed translate by \(s\) of \(P_{n-i}\) differs from \(P_n\) in \(\ell^1\) by \(O((s+2i)/\sqrt{n-i})\) for \(n>i\), by coupling the missing \(i\) gaps and using the unimodal shift estimate. Truncate the absolutely summable \(E\) and then take the limit. In particular \(\sum_s D_{n,s}\) is the cumulative sum of the row sums of \(E\), so it has summable successive differences. Formula (16) asserts vanishing error at each large depth. The **forcing** is summable over depths. No summable rate for the displayed approximation is required.

[P] For the shortcut clock the renewal cost of one letter is \(e\), and for the raw clock it is \(e+1\). Projecting \(E\) onto either cost index preserves absolute summability. The renewal generating functions are
\[
 \frac{2-z}{2-2z},\qquad \frac{2-z}{2-z-z^2}.
\]
The respective coefficient sequences are \(1,1/2,1/2,\ldots\) and \(1/3+(2/3)(-1/2)^n\). Each is bounded and has summable first differences. Convolution with the projected forcing gives the same variation property and a limit equal to the coefficient limit times (15). Extending to all starts convolves the doubled odd sums with \(2^{-i-1}\) at initial delay \(i\), because \(1/(2^i x)=2^{-i}/x\). For odd-step count alone this has no delay. Therefore
\[
\begin{array}{c|c}
\text{first-hit layer, all positive starts}&
  \displaystyle\lim_{n\to\infty}\sum_{\tau_y(x)=n}1/x\\ \hline
 \text{odd count after stripping twos}&\mu p_y\\
 \text{shortcut time}&\mu p_y/2\\
 \text{raw time}&\mu p_y/3
\end{array}                                                         \tag{17}
\]
For odd starts alone divide the limits by two. The raw layers at the true root are finite and contained in \([1,2^n]\). In particular, \(p>0\) is equivalent to the raw reciprocal mass staying bounded below along **some unbounded subsequence**, and \(p=1\) to that subsequence attaining the full flux in the limit. This is an exact bridge on the actual tree.

[R] At a fixed depth a start determines its entire forward path. Across depths an unpruned tree repeats the cycle. For the ordinary map the raw return time of 1 is three, so the unpruned depth-\(n\) sum includes every earlier first-hit layer congruent to \(n\bmod3\). Its limiting behavior differs from (17). Likewise the mean \(M(1)=1,\ M'(1)=\ln(3/4)\) controls a spatial average, with \(\rho_1(1)=1,\rho_1(2)=2\) and \(\rho_1(0)=0\). Neither an independent-branch law nor a pointwise martingale follows.

### 4.4. Positivity without a fixed-level prefactor

[P] Use (11) with terminal \(f=\rho_1\). For each unit target \(y\) take a fixed initial reverse jump \(e_0\) to a unit \(v=(2^{e_0}y-u)/3\) so large that every continued prefix stays above \(y\). To verify this choice, the subsequent offsets have absolute size at most \(|u|\sum_{i\ge1}C_*e^{-\kappa i}/3=:K_*\). Thus the continued vertex is \((v-uB_i)/W_i\) and it suffices that \(v>2K_*+2C_*y+y\). A bounded search works uniformly in \(y\), using the sweep and scaling residue coordinates by \(u^{-1}\). Every prefix is odd, integral and positive. Hence all these starts have first arrival at \(y\) at exactly \(N+1\) odd steps. Their reciprocal mass is at least
\[
                      \frac{c_0}{2(v+K_*)}\gg 1/y,
\]
since \(\rho_1\le2\) and each actual word determines a distinct start at this depth. Equations (16)–(17) prove \(p_y\gg1/y>0\) for each unedited tripling map. Natural density implies the same logarithmic density by partial summation.

[R] Even all the subunit exponent bounds alone permit density zero, as illustrated by \(\lfloor X/\ln X\rfloor\) for large \(X\). A bound on the orbit minimum for every diverging floor also allows first entry to a different component.

[P] If all retained vertices of an odd inverse tree must keep at least the true number of unit parents in **each** valuation class, pruning a unit edge is impossible, since each class contains at most one such parent. For a different test, keep only the spatial law at each fixed depth, the diverging-floor conclusion and the density estimate allowing zero. On the odd tree leave 1 fixed and send every other true parent of 1 to 5, thereby fixing 5 as well. This is an abstract pruning and redirection, without a bounded-offset requirement. The affected odds are \((2^{2i}-1)/3,\ i\ge2\), so there are \(O(\log X)\) through \(X\). There are no external odd entries into 1 and the all-start basin has size \(1+\lfloor\log_2 X\rfloor\). For any fixed number of odd transitions the limiting spatial laws of the genuine gap and residue observations persist, since the fraction of paths touching a change tends to zero. Indeed one may first truncate every letter at a fixed bound, pull back the sparse edits through finitely many fixed words, then remove the truncation using the geometric cylinder tail. Every orbit is unchanged until reaching a modified input, at which point it reaches 5 within one further odd transition. Therefore the diverging-floor conclusion persists. This example fails the root inverse inequality and the subunit counting bounds. It isolates the weakness of the spatial and moving-floor tests alone. The extra work here is the simultaneous **pointwise lower** weight in (11), the real offset restriction ensuring first arrivals, and the **summable marked** error in (13).

[P] A counterexample to convergence for the true map has an odd unit successor in its component, obtained by stripping all twos after an odd step. Its positive predecessor density is disjoint from the basin of 1. Thus \(p=1\) would settle universal convergence. Positivity for several disjoint control basins is fully consistent with (17).

## 5. Exact finite certificates

### 5.1. One-step programs

[C] Entries are open intervals for **\(1000a_k\)**. The tripling column applies to \(u=1,-1,5\). The quintuple column uses \(5^k\). The first line gives the degenerate level, and the dashes are levels not computed. No floating point is used to determine the endpoints.

| \(k\) | Tripling | Quintuple |
|---:|---:|---:|
|1|0|0|
|2|(436,437)|(257,258)|
|3|(611,612)|(297,298)|
|4|(689,690)|(333,334)|
|5|(733,734)|(380,381)|
|6|(760,761)|(410,411)|
|7|(782,783)|(432,433)|
|8|(803,804)|(449,450)|
|9|(816,817)|—|
|10|(829,830)|—|
|11|(841,842)|—|
|12|(853,854)|—|
|13|(863,864)|—|

[P] The bounds are rational decisions at rational exponents. The exact root description in §1 is distinct from a rational optimum of an LP with coefficients fixed. For a genuine fixed-coefficient normalization, set \(a=1/4,\ B'=1051/1250,\ A'=11/10\) for tripling and \(1257/1000\) for quintuple. These are downward coefficient bounds by fourth powers. For the **full unit** version of (1) minimize \(\max Q\) subject to \(\min Q\ge1,\ T'Q\ge Q\). At every \(k\ge2\) the respective exact optimum values are
\[
 \left(\frac{1250}{1051}\right)^3=\frac{1953125000}{1160935651},
 \qquad
 \left(\frac{1250}{1051}\right)^7=
 \frac{4768371582031250000000}{1416507936636696284851}.
\]
In the doubling cycle the congruence \(2v=u\bmod q\) occurs every \(q-1\) steps. Exactly one in every \(q\) consecutive opportunities is inactive because \(2v=u\bmod q^2\). The longest run of inactive rows has length \(2(q-1)-1\). Multiplying the doubling inequalities along that run gives the matching lower bound on the optimum. A level-two feasible vector attains it and lifts unchanged to every higher level.

[C] `verify.py` constructs these vectors by solving the rational linear equations of a proposed saturated policy with \(\max Q=1\). It checks every minimum, every cap, positivity and the reciprocal minimum at levels 2–4 for all three tripling signs and offsets, and 2–3 for quintuple. The policy search only proposes constraints. The checked vector and inactive chain certify optimality. The same run expands the joint-coordinate lifts for \(m=1,3\).

[C] For the threshold table `weights.py` computes lower numerators for \(A,B\) over \(D=2^{32}\) and upper numerators at the opposite endpoint. For \(a=l/h\), the floor \(n\) for base \(q/2\) is certified by \(2^l n^h\le q^l D^h<2^l(n+1)^h\), also using \(q=1\) for \(B\). `lp.c` initializes every unit at \(2^{41}\), iterates the lower map rounded down, then checks the strict integer inequalities without rounding. At the upper endpoint it constructs a positive strict supervector, selects the minimizing lifts and iterates the transpose rounded **up**. A separate pass scatters the entire incoming flow and checks (2) with the upper coefficients. Dividing by total mass normalizes the primal. The strict supervector also excludes an open neighborhood of the upper endpoint by the maximum ratio test. The loop bounds, weight assertions, and 128-bit products guard the arithmetic. The certificates are regenerated deterministically in memory.

[C] For example at level 13 there are 1,062,882 tripling rows. At \(863/1000\) the verified minimum slack divided by \(D\) and rounded down is 32,544. The corresponding strict upper test at \(864/1000\) has margin 26,378,961, and the smallest unnormalized opposing mass is 2. `expected.txt` records the iteration counts and these three diagnostics for every row of the table. The upper checks certify the LP obstruction only.

### 5.2. A rank-one reduction for the common-lift row

[P] For \(q=3,5\) use \((C_{A,B}f)(v)=\sum_{e\ge1}A B^{e-1}\mathbf1_{2^e v=1\bmod q} f((2^ev-1)/q)\) in operator notation. Store just one \(q\)-digit. Enumerate the units as \(r_i=2^{-1-i}\bmod q,\ 0\le i\le q-2\). Put \(b(r_i)=B^i\). In (4), omitting the first \(i\) impossible exponents identifies the row at \(r_i\) with \(B^i\) times the active row at \(r_0\), bijectively on lifts. Hence
\[
 G f=b\min_z L_z f,\qquad
 \Lambda=\min_{z=r_0\bmod q} L_z b,\qquad L_z f=(C_{A,B}^d f)(z).
\]
The vector \(b\) gives \(G b=\Lambda b\). At a minimizing lift, the rank-one policy \(b L_z\) has left vector \(L_z\) and right vector \(b\), both positive on the units. These give matching lower and upper certificates. In particular at \(\Lambda\le1\) normalization of \(L_z\) gives a subinvariant flow. At \(\Lambda>1\) the right vector gives a strict certificate. This computation retains the dependence of all siblings on a common input.

[C] The two middle columns are directed certificates for \(1000a_{1,d}\) and the active minimizing lift at the tested endpoints. The last two columns are floors of \(10^9\Lambda\) for the downward coefficients at the lower endpoint and upward coefficients at the upper endpoint, respectively.

| \(q,d\) | interval | lift | lower test | upper test |
|---|---:|---:|---:|---:|
|3,2|(506,507)|23|1001100321|996712478|
|3,3|(559,560)|77|1004304177|999002987|
|3,4|(589,590)|158|1005629157|999177618|
|3,5|(617,618)|401|1005231064|997877443|
|5,2|(275,276)|88|1004534691|996141685|
|5,3|(287,288)|463|1007920140|995880557|

[C] At \(a=1\) the exact tripling values of \(\Lambda\) for lengths \(1,2,3\) are \(2/7,\ 1598/9709,\ 32229341141792/222399981598543\). Their active minimizing lifts are \(5,23,68\), which need not minimize at the threshold. The quintuple value at length 1 is \(2206/13981\). Full rational values through length 3 for both maps and further tripling floors appear in the replay. `blocks.py` uses the denominator factor \(D^P-(DB)^P\) for a period of length \(P\) in (5), checking every division. `verify.py` independently sums the critical resolvent in rational arithmetic, checks projections and energy, and reconstructs the minimizing row on each basis vector through length 3.

## 6. Controls and actual inverse counts

### 6.1. The periodic control

[P][C] On each class \(x=r+6\cdot2^a l\) use offset \(2^a y_0-3r\), giving odd image \(y_0+18l\). The following is the full rule. The last row uses each listed residue plus \(192i,\ 0\le i<4\).

| \(a\) | \(y_0\) | \(r\) |
|---:|---:|---|
|1|5|1,3|
|1|11|5|
|1|17|11|
|3|11|7,9,19|
|3|17|43,45|
|5|11|21,31,33,69|
|5|17|129,165,175,177|
|7|17|79,81,117,127 with the shifts above|

[C] All 384 odd residues modulo 768 occur once. The letter counts are \(256,80,32,16\) at \(1,3,5,7\), of mean 2. Offsets are positive, at most 1939, and 1 modulo 6.

[P] Every image is 5 modulo 6, and every input there forces letter 1. The positive odd orbit therefore grows by more than \(3/2\) per step after the first. The odd row for any \(y=1\bmod6\) has no incoming branches, at every positive block depth. In the true control LP with \(0\le Q\le1\), maximizing a common slack \(t\) in \(GQ\ge Q+t\) has exact value zero. The zero vector attains it and point mass on the empty row proves the upper bound. In the positive normalized variant even weak feasibility fails. At the actual root the all-start inverse tree is exactly the powers of two, with one point \(2^n\) at raw depth \(n\), so \(\pi_1(X)=1+\lfloor\log_2 X\rfloor\) and \(p=0\). This map already fails on a single ternary digit of the odd image. Extra binary precision is unnecessary.

### 6.2. Sparse controls

[P][C] The four controls are the specifications in Part II, §6.1. The accompanying `policy.c` and `rays.py` reuse the supplied finite controller checks. The entries in the three last columns refer to 4096 edges. A changed letter differs from the true valuation at the actual input.

| test | seed \(r_0\) | \(J\) | \((l,u')\) | halvings | changed offsets | changed letters |
|---|---:|---:|---:|---:|---:|---:|
|28b|\(12\cdot2^{80}+1\)|128|(0,1)|6330|2752|1410|
|28c P2|\(2^{161}-1\)|512|(1,21)|6381|2382|0|
|28c P3|\(2^{161}-1\)|512|(1,21)|6381|2252|0|
|28d|\(2^{2048}+3\)|\(2^{30}\)|(110,1560)|5982|1653|0|

[P][C] For clarity, the growth comparison is \(2^{-l}G_i\le W_i\le2^{u'}G_i,\ G_i=(1+i/J)^{32}\) with \(W_i=3^i2^{-S_i}\) on the steered forward path. Test 28b rounds the cumulative clock down from \(\log_2(3^i/G_i)\), with letters 1 or 2 since \(3(128/129)^{32}>2\). Rounding the new odd point strictly upward into 5 or 7 modulo 12 respectively gives positive offsets at most 47. For 28c the admissible moves add \(6v,\ 0\le v<2^{3-a}\) to the true successor with letter \(a\). The two covers check all lifts of starts 3 modulo 4 with 26,020 and 69 return witnesses. A boost below \(512G_i\) uses 112 or 121 with multiplier \(27/16>(515/512)^{32}\). Otherwise a contracting return has multiplier below one, in at most 17 steps for P2 or seven steps and twelve halvings for P3. The prefix bounds follow from
\[
 (529/512)^{32}<512\min((3/4)^{17},81/4096),\qquad
 1024(3/2)^{17}<2^{21}.
\]
For P3 use the letter cap through four steps and the total bound thereafter. The four choices at letter 1 and two at letter 2 allow the boost and return. Return ratios stay in \([1,1024)\).

[P][C] In 28d only letter 1 may add 18 to the true image. The 18-bit game retains 65,096 anchors including 3. All lifts of its decisions return within 20 steps with \(100S-159n\ge5\) in contraction or \(158n-100S\ge644\) in expansion, with letters at most 7. The recurrence takes the better of stopping and the best legal action followed by the worst lift, deleting anchors failing either test. Expansion is selected below a binary logarithmic threshold 512 or 1536 as specified by the control. Since \(1.58<\lambda<1.59\) and the log of \(G\) changes by less than one per return, boundary log ratios increase by between 5 and 12 on expansion and decrease by between \(1/20\) and 110 on contraction. Starting at zero they stay in \([0,1548]\), and prefixes extend this to \([-110,1560]\).

[P] The identities \(r_i/W_i=r_0+\sum_{h<i}d_h/(3W_h)\), with positive offsets \(d_h\), give \(r_i\asymp G_i\). A repeat \(r_i=r_{i+h}\) requires \(W_{i+h}<W_i\), hence \(h<(2^{(l+u')/32}-1)(J+i)\). The two-log bound gives
\[
 \ln(4/3)\le h^9\ln(W_i/W_{i+h})
 \le d_{\max}2^l h^{10}/(3r_0 G_i)<1/4.
\]
For the last inequality use \(h<J+i\) for the first three controls, \(h<2^{64}(J+i)\) for the fourth and the integer size comparisons in the replay. This contradiction proves distinctness. The rays contain only odd units, and the edit counts are \(O(X^{1/32})\).

[P] For each of these maps the component entering the ray has positive density. It is exactly the union of true first entrances into any ray vertex, since all earlier arrows agree. The true predecessors of the initial unit alone have positive density, and (13)–(14) work for a hit of the ray as a set by deleting retained paths touching it, at the same sparse cost as edits. Alternatively its indicator is constant under the true map off that sparse set, which suffices for scalar smoothing.

[P] The component of 1 also has positive density. Here are details of the protection argument to avoid inferring this from the finite census. The true inverse exponents in \(\{8,10,12,14,16,18\}\) giving \(2^e y=4\bmod9\) furnish exactly two parents at every \(y=1\bmod3\). Both are 1 modulo 12. They avoid 28b by the new residues and the seed's true letter 2, and the others by the true letter caps. They grow strictly and yield \(2^i\) distinct units below \(2^{18i}\) reaching 1 in the edited map.

[P] Fix a large floor \(L\) and a set \(Y\) of such odd units through \(L\). In §4.4 take the first jump from each \(y\in Y\) so \(v\asymp L\) with every subsequent prefix above \(L\). The same sweep works starting at exponent \(\lceil\log_2(L/y)\rceil+C\). Use a schedule with 100 through 500 copies per scale instead of one through five. The base-four interval argument still applies at all large lengths. At each sufficiently large common depth the retained reciprocal mass is \(\gg |Y|/L\), with no multiplicities because the first landing identifies \(y\).

[P] A marked vertex \(z>L\) fixes its reverse prefix by its true first landing. Its prefix weight measured from \(v\) is \(\ll L/z\). For a mark inside a block of size \(b\), dropping thinning through the rest of that block costs at most \(3^b\). The next whole block costs at most \(3^{2p_b}\) by the mean-one bound on its coarse factor, subsequent complete factors have mean at most one, and the bounded residual is harmless. Thus the reciprocal cost is \(\ll 3^{2b}/z\) for large \(b\), using \(1/x\ll W/L\) at the endpoint. For \(b>b_*\) at least \(25b\) letters preceded this block, giving \(z\gg L2^{4b}\) by completed contraction and the internal bound \(W_{\rm local}\le2^b\). Consequently the cost is \(\ll L^{-1}(L/z)^{1/10}\), since \(9<2^{36/10}\). Seeds, the first fixed scale and final bounded remainder satisfy the same estimate with a fixed constant. Summing over edited \(z>L\) by dyadic ranges costs \(O(L^{1/32}/L)\). Choose \(L=2^{18i}\) so that the \(2^i\) available units dominate this error. The surviving starts reach 1. Their fixed first-landing depth plus one of finitely many further delays gives a positive lower bound on the sum of reciprocal masses over a fixed finite window of first-hit depths at 1. Equation (17) gives the result.

[R] Thus both a positive basin at 1 and a positive escaping component occur in all four sparse controls. At fixed depth their spatial comparisons ignore the sparse changes, but the exact constant-offset inverse row is no longer valid at each input. Assigning the true-map LP optimum to a steered map as a pointwise certificate would be invalid.

### 6.3. Census and residue distributions

[C] Counts are inclusive. Divide each column by its heading to obtain the exact finite density. In the last two columns write \(N\) for the count at \(2^{20}\) and \(n_r\) for its residue histogram. The reported integer \(D_m=\sum_r(m n_r-N)_+\) gives total variation distance \(D_m/(mN)\) from uniform. Every cell, including an empty one, enters this comparison. The replay also prints \(D_m\) for \(m=3,9,24,72\) on the constant maps.

| map and target | \(2^{12}\) | \(2^{16}\) | \(2^{18}\) | \(2^{20}\) | \(D_{27}\) | \(D_{216}\) |
|---|---:|---:|---:|---:|---:|---:|
| \(3x+1,\ 1\) |4096|65536|262144|1048576|92|11648|
| \(3x-1,\ 1\) |1351|21676|86569|344390|19009|538270|
| \(3x-1,\ 5\) |1313|21180|84441|339054|19746|497298|
| \(3x-1,\ 17\) |1432|22680|91134|365132|20285|569100|
| \(3x+5,\ 1\) |597|9293|37088|147976|28936|492528|
| \(3x+5,\ 5\) |819|13107|52428|209715|126|4095|
| \(3x+5,\ 19\) |1959|32496|129877|520517|27953|612122|
| \(3x+5,\ 23\) |390|6046|24525|97610|11150|345062|
| \(3x+5,\ 187\) |168|2108|8412|33851|9217|235416|
| \(3x+5,\ 347\) |163|2486|9814|38907|7101|220698|
| \(5x+1,\ 1\) before cutoff |163|763|1814|4462|2851|200282|
| \(5x+1,\ 13\) before cutoff |196|1274|3063|7542|3249|342036|
| \(5x+1,\ 17\) before cutoff |49|285|706|1713|2274|86418|
| \(5x+1\) unresolved |3688|63214|256561|1034859|4173|605328|
| Mod-768, 1 |13|17|19|21|189|4095|
| Each of 28b, 28c P2, 28c P3, 28d at 1 |4096|65536|262144|1048576|92|11648|

[C] `census.c` traverses the cycles and memoizes odd trajectories up to a known cycle or the first odd state \(\ge2^{60}\). It rechecks every classified start by following its successor back to the table or cutoff. All tripling starts resolved. The largest odd state processed for the true rule was 30,079,718,549, smaller than each proved ray minimum. Hence each sparse row agrees exactly with the true row and the observed ray entries are zero. The quintuple cutoff entries give no proof of escape.

[P] The \(3x+5\) cycle at 5 must be included. Divisibility by 5 is invariant in both directions and \(V_{+5}(5x)=5V_{+1}(x)\), so the basin at 5 has density \(p/5\). The census does not establish that the listed cycles exhaust the possibilities for arbitrary starts.

[C] For each raw depth below the entry gives \((\#\{x\le2^{18}:T^n x=1\},\#\{x\le2^{18}:\tau(x)=n\})\). The numbers include excursions above the start cutoff and use **no orbit height cutoff**. Separate inverse enumeration and forward iteration agree at every depth from 0 through 48.

| map | 12 | 24 | 36 | 48 |
|---|---:|---:|---:|---:|
| \(3x+1\) and each sparse control |20,10|307,138|2398,894|6229,1428|
| \(3x-1\) |28,10|387,121|2499,714|6796,913|
| \(3x+5\) |12,7|142,73|828,363|1726,388|
| \(5x+1\) |6,4|42,27|73,23|158,22|
| Mod-768 |1,1|0,0|0,0|0,0|

[C] In odd time the unpruned counts of odd starts through \(2^{18}\) at depths \(4,8,12,16,20,24\) are respectively

| map | 4 | 8 | 12 | 16 | 20 | 24 |
|---|---:|---:|---:|---:|---:|---:|
| \(3x+1\) and each sparse control |211|1745|6313|13580|23112|33978|
| \(3x-1\) |208|1506|4315|8745|13973|19466|
| \(3x+5\) |147|861|2390|4246|6540|8952|
| \(5x+1\) |36|90|148|193|214|238|
| Mod-768 |0|0|0|0|0|0|

[C] The unrestricted raw first-hit spheres at depth 48 provide a test of (17). For the four constant maps in the table's order the exact pairs
\[
 (|L_{48}|,\sum_{x\in L_{48}}\lfloor 2^{60}/x\rfloor)
\]
are \((49580,85105453089180942)\), \((45326,43977619817982769)\), \((29503,17266887951680755)\) and \((1391,1401306637319426)\). The reciprocal sum lies between the second entry divided by \(2^{60}\) and that value plus the first entry divided by \(2^{60}\). No monotonicity or asymptotic error bound in the depth is inferred.

### 6.4. Separation audit

| Test | \(3x+1,\ 3x-1,\ 3x+5\) | \(5x+1\) | Mod-768 | 28b, 28c, 28d |
|---|---|---|---|---|
| [P] Exact residue program | Same up to conjugation | Uniform opposing flow at \(163/250\) | Empty odd root row | True rows can fail at edited sites |
| [R] Adding dyadic digits | No change to (1) or (4) | Same argument | One ternary digit already detects failure | Does not justify ignoring edits |
| [P] Block scaling | (9) with contraction | Mean log inverse growth \(\ln(4/5)<0\), proof fails | Forced future letters | Exact full-lift identity fails |
| [P] First-hit reciprocal flux | (17) with positive shares | Summable forcing with a positive limiting share would give a negative flux, impossible | Raw sum \(2^{-n}\) | (17) and two positive components |
| [R] Global uniqueness | Multiple positive basins on both shifted controls | Ultimate behavior unresolved | All orbits escape | Escape survives |

[H] For \(5x+1\) the program does not establish a sublinear upper bound for the number of integer starts ever reaching 1. A proof would have to control actual long returns from high excursions. For the true tripling map the remaining full-density target is exactly to show that the raw first-arrival reciprocal sums attain \(\ln(4/3)/3\) in the limit. The control matrix explains why a uniform positive lower bound, even with exact fixed-depth asymptotics up to the unknown share, does not do this.

## 7. Reproducibility and limits

[C] Run `bash replay.sh` in the verification directory. It sets the virtual memory limit to 240000 KiB, places a 12-second timeout on each compiler, binary and Python invocation, uses GCC with `-O2 -Wall -Wextra -Werror -std=c11` and `-lm`, and compares the complete deterministic output with `expected.txt`. A total time of 15 seconds or more fails the replay. The scripts use only integer arithmetic, rational arithmetic and integer comparisons for mathematical claims.

[C] The checks include both orientations of the finite LP, the fixed-cap optima, complete one-digit block minima, exact geometric summation, word encoding, schedule coverage, the three renewal sequences, inverse/forward agreement, cycle and cutoff classification, all periodic classes, the two return covers, and every lift of the retained finite-game decisions.

[R] Finite tests do not certify asymptotic estimates, an infinite absence of exceptions, or a convergence rate in the inverse depth. The mathematical arguments above supply the asymptotic statements relative to the named inputs. The limiting cell floors and basin share have no claimed decimal evaluation here.
