# Stage-2 Referee Report

**Manuscript:** *Leading digits, congruences and distinct prime factors on stopped Collatz orbits*
**Scope:** Claim 1 (full-lifetime individual-orbit Benford discrepancy, all three clocks, every integer base, the rotation cases), Claim 2 (modular equidistribution modulo $m=2^a3^cq$, total-variation range, odd-orbit prime support), Claim 3 (exact ternary stationary vectors and finite computations).
**Method:** A line-by-line reading of §§2–11. I checked one primary source (Bondareva–Luchin–Salikhov 2018, Theorem 1) against the original PDF. I also wrote and ran an independent pure-Python verification script (exact `Fraction` arithmetic plus a hand-written complex QR eigensolver; no numpy). It ran in 10.5 s under a 240 MB virtual-memory cap and a 12 s timeout, with 57 checks and 0 failures. The script reuses none of the manuscript's replay code.

## Summary of verdicts

| Claim | Verdict |
|---|---|
| 1. Benford discrepancy on stopped orbits, all clocks, all bases, rotation cases | **STAGE-2 CERTIFIED WITH MINOR REVISIONS.** The exponent $-1/2+\epsilon$ is certified only conditionally on the 2026 two-logarithm input (6a). The certified unconditional exponents are $1/4.116201$ (bases $2^i3^j$) and $1/8.232402$ with a logarithmic loss (other bases). |
| 2. Modular equidistribution modulo $2^a3^cq$, sharp $o(L)$ TV range, prime support $\sim N_U\ln\log_2x$ | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** |
| 3. Exact ternary stationary vectors ($b\le4$) and finite spectral data | **STAGE-2 CERTIFIED** |

I found no blocking gap. All revisions concern epistemic labelling, precision of statements and exposition. None requires a new idea.

---

## Claim 1: Benford discrepancy over the full stopped lifetime

### 1.1 Core harmonic estimate (§4, equations (7)–(9)). Verified.

* **Martingale structure.** Under fair bits, $z_{i+1}=z_i\,\mathbf e(h(v\epsilon_i-u))$, so $\mathbb E[z_{i+1}\mid\mathcal F_i]=Az_i$ with $A=\tfrac12(a+b)$. The increment modulus is $|a-b|/2\asymp\|hv\|\le2\|hu\|+\|hw\|\ll\sqrt{R(h)}$. ✔
* **Lower bound $|1-A|\gg R(h)$.** I re-derived $1-\Re A\ge\tfrac12(1-\cos2\pi\|hu\|)\ge4\|hu\|^2$. Then $1-ab=(1-a)+(1-b)-(1-a)(1-b)$ and $|1-a||1-b|\le\tfrac12(|1-a|^2+|1-b|^2)=2(1-\Re A)$, which gives $|1-ab|\le4|1-A|$. Since $ab=\mathbf e(-hw)$, $|1-A|\gg\max(\|hw\|,\|hu\|^2)=R(h)$. ✔
* **Telescoping.** $(1-A)\sum z_i=z_0-z_t+\sum(z_{i+1}-Az_i)$. With Azuma, this gives (7). ✔
* **Normalization to (9).** There are $O(\ln L)$ blocks with $\sum\sqrt n\ll\sqrt L$, divided by a length $\asymp L$. This yields $(ZR)^{-1}+(ZR)^{-1/2}$ with $Z=L/\ln L$. ✔
* **Packing argument.** If $R(h),R(h')\le r$ then $R(h-h')\le4r$, so frequencies with small $R$ are $\gg r^{-1/s}$ apart. The dyadic layer $j$ costs $Z^{-1/s}(1+j)2^{j(1/s-1/2)}$, which is summable exactly when $s>2$. Erdős–Turán with $H=Z^{1/s}$ then gives $D\ll Z^{-1/s}$. ✔
* **Smooth-base logarithm removal.** For $B=2^i3^j$ the identity $(i+2j)u-jw=iu+jv=1$ forces the nearest-integer errors to be proportional. So $\|hu\|+\|hv\|\ll_BR(h)$, the martingale numerator is $O(R\sqrt{n\ln L})$, and $Z=L$ gives $O(L^{-1/\beta})$. ✔

### 1.2 Diophantine inputs: conditional versus unconditional

* **Unconditional (published).** I checked Bondareva–Luchin–Salikhov, *Chebyshevskii Sbornik* 19(1) (2018), Theorem 1, against the original PDF. It reads: for $h_1,h_2,h\in\mathbb Z$, $H=\max(|h_1|,|h_2|)\ge H_0$, $|h_1\ln2+h_2\ln3+h|>H^{-4.116201}$. This is the three-term form the manuscript says it is; it is not merely the irrationality measure of $\ln3$ (that is Corollary 1, $\mu(\ln 3)\le5.116201$). Setting $h=0$ gives $|p\ln2-q\ln3|\gg H^{-\beta}$ with $\beta=4.116201$, and bounded heights are excluded by unique factorization. The reductions are correct:
  * $R(h)\gg_Bh^{-\beta}$ for smooth $B$, through $hw\cdot\ln B$;
  * $R(h)\gg_Bh^{-2\beta}$ in general, through $|(2p-r)\ln2-p\ln3|\ll\sqrt{R}$.

  **The second row of (1) is therefore unconditional.** The tabulated exponents check out: $1/4.116201=0.24294\ldots$, $1/8.232402=0.12147\ldots$ and $1/7.616=0.13130\ldots$.
* **Conditional.** Inequality (6a) rests on a 2026 arXiv preprint (Theorem 11.1, Corollary 11.5). It is cited as giving $|p\ln a_1+q\ln a_2|\gg\max(|p|,|q|)^{-2-\delta}$ for **all** multiplicatively independent positive rationals. That statement is extraordinary. Among other consequences it gives irrationality exponent $\le3$ for $\log_23$ and for every ratio of logarithms of rationals, whereas the best published bound before it is the $5.116$-type exponent above. The manuscript says it has not rerun the preprint's supplement and that the constant is ineffective. The application itself is correct: $R(h)\ge\|h\log_B(4/3)\|$ because $w=\log_B(4/3)$, and $4/3$ and integer $B\ge2$ are multiplicatively independent because their prime valuations have mixed signs. **The exponent $-1/2+\epsilon$ is therefore a correct consequence of (6a), but it is not unconditionally established.**

**Required revision R1 (labelling).** The abstract and the Theorem 1 heading are tagged [P] and state "$O_\epsilon(L^{-1/2+\epsilon})$" without qualification. Either tag that rate as conditional ([H], or "conditional on (6a)") or put the unconditional exponents in the abstract. The same applies to the §4.1 table:
* The upper obstruction "no power $>1/2$" is unconditional; I checked it in 1.5 below.
* Attainment of every power $<1/2$ for non-rotation bases needs (6a).
* "$1\le\tau_*\le2$" needs (6a). Unconditionally only $\tau_*\le4.116201$ is available, so the supremal rotation power is only known to lie in $[1/4.116201,1]$.

### 1.3 Full lifetime and binary-horizon leakage (§5, §7). Verified, no leakage.

The trajectory lasts about $4.82L$ shortcut steps, which is far beyond the $L$ fair bits of the input. The manuscript does not condition on the realized history. At each record minimum of $\alpha_t$ it enumerates every candidate triple $(t,k_t,j)$ with $T^tx=\lfloor\alpha_tx\rfloor+j$:
* there are $O(L^3)$ triples;
* the map $x\mapsto\lfloor\alpha_tx\rfloor+j$ has multiplicity at most $1+1/\alpha_t$;
* its image fills an interval of length $\asymp2^s$, which contains $2^{s/4}$ complete periods for the next block.

A bad fraction $\delta$ of words therefore costs at most $(1+\alpha_t)\delta\le2\delta$ of starts per triple. A union bound at inverse-power $\delta$ closes the argument. This selection-proof device is correct. It is the key step that makes the claim "full lifetime" rather than "one binary window".

* **Record bound.** The bound $0\le E_t\le t/2$ at a record holds: an exhaustive search of all parity words up to length 17 found no counterexample. The trivial bound $E_t\le k_t\le0.631t$ would suffice anyway for the range $|j|\le1+5t$.
* **Drift near the floor.** Each odd step contributes $\log_B(1+d/(3y))=O(1/y)$. Above $H_0=2^{\lceil(1+\ln L)^3\rceil}$ the cumulative phase error is $O(L/H_0)$, negligible even at frequency $h\le L$. Below $H_0$, the terminal assertion (§§6–7) gives $O(h_0)=O((\ln L)^3)$ remaining steps whenever the actual floor lies below $H_0$. These contribute $O((\ln L)^3/L)=o(L^{-1/2})$ to discrepancy regardless of their phases. ✔
* **Exceptional fraction.** The terminal assertion has no rate, only probability tending to one. That matches the "$o(1)$ exceptional fraction" in Theorem 1. The rates in (1) are rates of the discrepancy, not of the exceptional set. ✔ The manuscript states this correctly.

### 1.4 The three rotation cases. Verified algebraically and numerically.

* **$U$ in base 2.** $U(y)=(3y+d)/2^{G}$ gives $\log_2U(y)=\log_2y+\lambda-G+O(1/y)$, so the phase advances by $\lambda\bmod1$ regardless of $G$.
* **$T$ in base 3.** Both $y/2$ and $(3y+d)/2$ advance by $-\log_32\pmod1$, up to $O(1/y)$.
* **$C$ in base 6.** Here $y/2$ advances by $-\log_62$, and $3y+d$ advances by $\log_63=1-\log_62\equiv-\log_62$.

The first-harmonic coefficients $b-a$, $1-a$, $\zeta-a$ vanish exactly when $\log_B3$, $\log_B2$ or $\log_B6$ is an integer. Among integer bases this forces $B=3,2,6$ respectively, so there are no other pairs. Numerically, over random 200-bit states in all bases $2..40$ and all three clocks, exactly $(U,2)$, $(T,3)$ and $(C,6)$ have a constant phase increment (spread $<10^{-9}$). The constants match $\lambda$, $-\log_32$ and $-\log_62$ modulo 1 to 12 digits. Non-examples such as $(U,4)$, $(T,9)$ and $(C,36)$ have two-valued increments, which makes them stuttered rather than rotation cases.

The base-2 "stuttering" remark in §4 is unclear. Intervening even states repeat the next odd phase; that applies to $T$ and $C$ in base 2, not to $U$. **Minor revision R2:** state that $T$ and $C$ in base 2 are stuttered but **not** rotation cases, and that they fall under the generic exponent.

The Ostrowski grid argument gives $O(N^{-1/\beta})$ without $\epsilon$-loss, via $q_{i+1}\ll q_i^{\beta}$ and $\sum\min(q_i^{\beta-1},N/q_i)/N$. ✔ The converse at convergent scales is a standard and correct first-harmonic obstruction.

### 1.5 The two-floor obstruction to powers above 1/2. Verified, unconditional.

* Fix $h=1$. Then $(1-A)S_n=z_0-z_n+(b-a)M_n$, where $M_n=\sum(\epsilon_j-\tfrac12)z_j$ has $\mathbb E|M_n|^2=n/4$ and a bounded fourth moment ratio. So $|M_n|\gg\sqrt n$ with probability bounded below.
* The floors are $f_1=2^{L-\mu t}$ and $f_2=2^{L-\mu(t+n)}$, with $n\asymp L/\ln L$. Both diverge and both are subpower.
* Random crossing indices move the sums by $O((L\ln L)^{1/4}\ln L)=o(\sqrt n)$.
* One of the two stopped samples therefore has discrepancy $\gg1/\sqrt{L\ln L}$.

This rules out every exponent $>1/2$ uniformly over admissible floors. It uses only $A\ne1$, not (6a). ✔

### 1.6 Prime and polynomial transfer (§10)

* **Primes.** The key observation is that a set of integer density $\delta$ in $[X,2X]$ has prime density at most $\delta X/\pi(X)\ll\delta L$, so every inverse-power test event transfers. This is correct, and with it the rates survive on primes.
* The class decomposition $x=Ru+r$ uses $T^sx=3^{k_s(r)}u+T^sr$, which is correct. A Selberg upper-bound sieve then bounds the second moment of the prime fraction within a class. This in turn transfers the $o(1)$ terminal events through Cauchy–Schwarz. ✔ (sketched, with constants plausible)
* **Polynomial values.** The argument (bounds 1–2, (17)–(19)) is long, and I verified it only at the level of structure. The Weyl differencing and Dirichlet steps are standard. **Minor revision R3:** expand the derivation of the merged-class count (19) from (16), and the claim that $2^b3^J\le Y^\nu$ dominates the joint cell law. Neither is wrong as far as I can see, but both are too compressed for a referee to check line by line. The manuscript asserts only a lower bound for polynomial prime support, which is appropriately modest.

### 1.7 Empirical spot check (2400 starts $x=2^{40}+7919k+1$, stop at the first state $\le2^6$)

Mean individual star discrepancy:

| Clock | base 2 | base 3 | base 6 | base 10 |
|---|---:|---:|---:|---:|
| $U$ | **0.0321** | 0.0745 | 0.0942 | 0.0981 |
| $T$ | 0.0738 | **0.0152** | 0.0450 | 0.0618 |
| $C$ | 0.0547 | 0.0296 | **0.0102** | 0.0380 |

In every clock the rotation base gives the smallest discrepancy, as predicted. The manuscript's 40-bit window values are 0.0326, 0.0140 and 0.0281 (base 3 for $C$); they are of the same magnitude.

Mean clock lengths are 79.8, 160.8 and 240.5 for $U$, $T$, $C$. The predictions $(1,2,3)/(2-\lambda)\cdot(40-6)$ are 81.9, 163.8 and 245.8. ✔ The $(1,2,3)$ ratio is exact.

---

## Claim 2: Modular equidistribution, TV range and prime support

### 2.1 Doubly stochastic kernel and exact irreducibility (§3). Verified.

* **Double stochasticity.** Each branch $x\mapsto(3x+d)2^{-e}$ is a permutation of $\mathbb Z/q$ when $(q,6)=1$, so the weighted kernel is doubly stochastic.
* **Irreducibility, by a group argument.** The generated semigroup is a finite group. It contains the following maps:
  * halving $f_{e+1}\circ f_e^{-1}$;
  * $F=(x\mapsto3x+d)$;
  * $D F D^{-1}=(x\mapsto3x+2d)$;
  * $(3x+2d)\circ F^{-1}=(x\mapsto x+d)$.

  Because $(d,q)=1$, translation by $d$ is transitive. This holds for **every** $q$ coprime to $6d$, composite or not.

  *Erratum (cosmetic):* composing in the other order gives $x+d/3$. That is also transitive, since $3$ is a unit. **Minor revision R4:** state the order.
* **Aperiodicity.** $f_1$ fixes $-d$.

Numerical checks for $q\in\{5,7,11,13,25,35,49,55,77,91\}$ and $d=\pm1$ (exact integer weights with denominator $2^{\mathrm{ord}_q2}-1$):

* All are doubly stochastic, irreducible (graph search) and aperiodic.
* The second eigenvalue modulus from an independent QR iteration falls inside the manuscript's $10^{-7}$ bracket in every case. Examples: $q=5$: 0.700696354; $q=49$: 0.571742090; $q=77$: 0.577802…; $q=91$: 0.616485…
* All multiples of 5 tested ($q=25,35,55$) share $\rho_5=0.7006963\ldots$, consistent with the mod-5 quotient dominating.
* A root-of-norm estimate $\|(P-J)^{512}\|^{1/512}$ agrees to within 0.01, consistent with the QR values.

**Contrast check, $3x+5$.** Modulo 5, 25 and 35, multiples and non-multiples of 5 form two closed classes, so the kernel is reducible. This matches the table's $\rho=1$ entries and the [R] row "double stochasticity implies irreducibility".

**Spectral bound (6).** $1-\rho\ge1/(1024D)$ holds with an enormous margin (actual gaps are about 0.30–0.47 against bounds of about $10^{-4}$). The proof's pairing of the words $01,10$ (gaps $(1,2),(2,1)$) is sound: the pairs have equal final frequency and twist and translations differing by $d/4$. The $s+1$-gap waiting argument fits within $D$ steps. The bound is weak but adequate, since it enters only through $O(\log^2q)$ mixing.

### 2.2 Joint law and CRT (Theorem 2, (2))

The product form $H_a\otimes\pi_c^d\otimes V_q$ for $T$ and $U$ follows from three facts:
* the binary residue is read from the **next** $a$ parity bits;
* the ternary residue is read from the **past** (last $c$ odd steps and their gaps);
* the coprime residue mixes even under the clock and odd-count twist (§4 joint tests).

The future and past bits are independent, and the twisted contraction handles phase-residue coupling. ✔

The raw-clock law is not a product, and the manuscript says so. I verified:
* mod-3 masses $5/9,4/9$;
* mod-6 mass at class 1 equal to $1/9$, versus the product of marginals $5/27$;
* raw $v_2$ masses $1/3$ at 0 and $2^{1-k}/3$ for $k\ge1$, which sum to 1;
* empirically, raw mass at $1\bmod6$ is $0.1104$ against $1/9=0.1111$.

Empirical pooled cell errors against $\nu^J_m$ (same 2400 orbits):

| | mod 3 | mod 9 | mod 5 |
|---|---:|---:|---:|
| $U$ | 0.0042 / 0.0021 | 0.0109 / 0.0056 | 0.0041 / 0.0014 |
| $T$ | 0.0041 / 0.0014 | 0.0056 / 0.0043 | 0.0042 / 0.0004 |
| $C$ | 0.0028 / 0.0012 | 0.0048 / 0.0028 | 0.0042 / 0.0005 |

The first number uses the full stopped orbit. The second uses the prefix stopped at the first passage below $2^{16}$, with the three-state initial transient removed.

*Instructive negative control.* Filtering states by height ($y>2^{20}$) instead of stopping at first passage made the ternary errors **worse** (0.014–0.020). Height and the ternary residue are both functions of the past gaps, so conditioning on height biases residues. This empirically confirms that the manuscript is right to avoid conditioning on realized histories (§5 [R] "A rejected coupling").

### 2.3 The sharp $o(L)$ total-variation range (§8)

* **Upper bound.** The lag covariance bound (14) gives $\mathbb E\|V-\mathbb EV\|_2^2\ll n$. Coincidence probabilities are summable through the last-$j$ injectivity $F_j<6^j<Q$ before the mixing cutoff, and through the coupling error after it. Then $\mathbb E\|\cdot\|_1\ll\sqrt{mn}$, and bounded differences over separated runs give (15). The result is TV error $O_{\Pr}(\sqrt{m/L})+o(1)$, uniform for $m\le M=o(L)$. ✔
* **Necessity.** If $M\ge cL$, choose $q\asymp L$ prime to 6. The roughly $L$ samples are spread over $q$ cells. A second-moment (Paley–Zygmund) argument shows that a positive fraction of cells are hit in all $K$ groups, and choosing $K>2N_J/q$ gives a TV excess bounded below. ✔

"Sharp" here means the **threshold** $M=o(L)$ versus $\limsup M/L>0$ is exact, which is the correct reading and is proved. No sharp constant or limiting TV profile is claimed, and the manuscript says so.

* **Maximum-cell error over all $m$, (3).** The return-word argument is correct: for $q$ larger than a constant depending on $k$, any two short returns determine the same rational $dF_l/(2^l-3^{k_l})$, by cross-multiplication below $q$. That rational has a unique periodic itinerary, and its frequency of $2^{-j}$ kills concentration.

  **Minor revision R5:** say explicitly that (3) is an absolute, not relative, statement. The text says this, but the abstract's "uniform result over unbounded moduli" should repeat it.

### 2.4 Typical odd-orbit prime support (Theorem 3, (4))

* **Definition.** $N=N_U$ is the number of odd states before stopping. $N_U/\log_2x\to1/(2-\lambda)=2.4094208\ldots$, which I verified; $2-\lambda=2\mu$. The asymptotic is $\omega(\prod_{i<N_U}U^i)\sim N_U\ln\log_2x$ with the **natural** logarithm. Equivalently it is $\sim N_U\ln N_U$, since $\ln N_U=\ln L+O(1)$.
* **Constant.** A typical state of size $2^{\Theta(L)}$ has $\omega\approx\ln\ln y=\ln L+O(1)$ (Mertens). The constant 1 is correct.
* **Repeated small primes.** Primes $\le L^A$ contribute $\sum_{p\le L^A}1/p=O(\ln\ln L)=o(\ln L)$ per index and are dropped to leading order. They are never counted as distinct. ✔
* **Large primes $p>2^{\delta L}$.** There are $O(1/\delta)$ per index, which is $o(\ln L)$. ✔
* **Middle range $(L^A,2^{\delta L}]$.**
  * *Variance.* A deterministic-time reset leaves $l=\eta L/10$ real steps from a fresh interval of scale at least $\eta L/2$. Two-prime uniformity modulo $pp'\le2^{2\delta L}$ then follows from complete periods of the odd slope $3^k$ ($2\delta<\eta/5$), which gives variance $O(\ln L)$. ✔
  * *Nonrepetition, short lags.* A shared prime divides the nonzero offset $dF_{j-i}<6^{j-i}$, so there are $O(L)$ candidates of size $>L^A$, each with probability $\ll L^{-A}$. ✔
  * *Nonrepetition, long lags.* A two-scale counting argument gives $O(1/p^2)$, and summing over $p>L^A$ is harmless. ✔
* **Upper side.** Use $\omega(\prod)\le\sum\omega(y_i)$ with uniform control $\omega(y)=O(\ln L)$ on exceptional indices. That control comes from Markov on $\mathbb E2^{\omega}=O(\ln Z)$, and the terminal tail costs $O(h_0^2)$. ✔

Theorem 3 is verified at the level of a detailed proof sketch. **Minor revision R6:** state the order of limits explicitly ($\delta$ after $\eta$, then $A$, then $L\to\infty$, then $\eta\downarrow0$). It is implicit in the text.

---

## Claim 3: Exact ternary vectors and finite computation

I solved $\pi P=\pi$ independently by exact rational Gaussian elimination on the units of $\mathbb Z/3^b$. The random-valuation Syracuse kernel $y\mapsto(3y+1)2^{-G}$ with $\Pr(G=e)=2^{-e}$ was folded exactly with period $h=2\cdot3^{b-1}$ and weights $2^{h-e}/(2^h-1)$.

| $b$ | states | denominator | result |
|---:|---:|---:|---|
| 1 | 2 | 3 | $(1,2)/3$ on $\{1,2\}$ ✔ |
| 2 | 6 | 63 | $(8,16,11,4,2,22)/63$ on $\{1,2,4,5,7,8\}$ ✔ (also derived by hand from the mod-3 law and $2^{-1}\equiv5\pmod9$) |
| 3 | 18 | $262143=2^{18}-1$ | all 18 numerators equal the manuscript's ✔ |
| 4 | 54 | $18014398509481983=2^{54}-1$ | all 54 numerators equal the manuscript's ✔ |

Further checks:
* Each vector projects to its predecessor.
* The same vector is stationary for the fair shortcut kernel $T$, confirming the manuscript's claim that the odd-section and shortcut ternary laws coincide.
* The vector is non-uniform already modulo 3, which refutes "uniform ternary units".
* The displayed $3\times6$ input-row matrix modulo 9 ($\times63$) matches my hand computation row by row.

The second-eigenvalue brackets and $3x+5$ reducibility are covered in §2.1 above. The manuscript's own finite certification (Rouché brackets on exact integer characteristic polynomials, Lucas-certified primes) is methodologically sound. I did not re-audit the 48,072-trajectory census byte by byte, but the replay summary reports zero mismatches and my independent sample agrees in magnitude.

---

## Consolidated revision list

| # | Location | Type | Required change |
|---|---|---|---|
| R1 | Abstract; Theorem 1; §4.1 table | Labelling (substantive) | Mark the $L^{-1/2+\epsilon}$ rate, the attainment half of "supremal power $1/2$" and the bound $\tau_*\le2$ as **conditional on (6a)**. Give the unconditional exponents $1/4.116201$ (smooth) and $1/8.232402$ with log loss in the abstract. The obstruction "no power $>1/2$" is unconditional and should be stated separately. |
| R2 | §4, "Pure rotations" | Clarity | Separate the base-2 stutter of $T$ and $C$ (not rotations) from the pure rotation of $U$. |
| R3 | §10, (17)–(19) | Exposition | Expand the merged-class count and the joint-cell domination. |
| R4 | §3 | Erratum | Give the composition order yielding translation by $d$; the other order gives $d/3$, which is equally sufficient. |
| R5 | Abstract | Precision | Say "maximum absolute cell error" for the unbounded-modulus result. |
| R6 | §9 | Exposition | State the order of the limits $\eta,\delta,A,L$ explicitly. |

## Final verdicts

* **Claim 1: STAGE-2 CERTIFIED WITH MINOR REVISIONS.** The proof architecture is correct: twisted martingale with candidate enumeration at records, a terminal comparison, Erdős–Turán with packing, and a two-floor obstruction. There is no binary-horizon leakage, the terminal drift is negligible, and the three rotation pairs are exactly $(U,2)$, $(T,3)$, $(C,6)$. The certified unconditional exponent is $1/4.116201$ (smooth bases) or $1/8.232402$ with a logarithmic loss (general bases), from the verified published three-term bound. **The exponent $-1/2+\epsilon$ is certified only as a conditional consequence of the cited 2026 two-logarithm preprint.** That preprint's statement is extraordinary and unrefereed, and it must be labelled accordingly (R1).
* **Claim 2: STAGE-2 CERTIFIED WITH MINOR REVISIONS.** Exact irreducibility holds for every $q$ coprime to $6d$, composite included, and is confirmed numerically for $q=25,35,49,55,77,91$. The CRT joint law is correct. The $o(L)$ TV threshold is proved in both directions, and "sharp" refers to the threshold. The prime-support asymptotic $\sim N_U\ln\log_2x$ has the correct constant and correct handling of repeated small primes.
* **Claim 3: STAGE-2 CERTIFIED.** All four exact stationary vectors are reproduced independently by exact rational linear algebra, and the listed spectral brackets and the $3x+5$ reducibility contrast are confirmed.
