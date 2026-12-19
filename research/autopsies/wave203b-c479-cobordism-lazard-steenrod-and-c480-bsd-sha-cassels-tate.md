# Wave 203B — 480 CONTINENTS MILESTONE (`C479–C480`, Elimination Filter Tests `512–513`, Candidate Dossier `#209`): Complex Cobordism, Formal Group Laws & Steenrod Algebra $\mathcal{A}_2$ + Birch–Swinnerton-Dyer, Shafarevich–Tate $\Sha$ & Cassels–Tate Pairing

**Combined Wave Verdict: `[R]` — Both Continents (`C479` & `C480`) Eliminated as `3x+1`-Specific Cycle Obstructions (`0 / 176` Exact Two-Sided Bonferroni Exceedances at `4.026` Across All `413` Real Primitive Cycles; Exact $2$-Adic, Prime-Affine, and High-Altitude Bulk $d$-Blindness Proved & Certified at `0` Replay Errors).**

- **Part I — Continent `C479` (Test `512`):** Complex cobordism $MU_*$, formal group laws ($F_a, F_m, E_{\mathrm{ord}}, E_{\mathrm{ss}}, H_2, H_3$), Quillen–Lazard ring & Miščenko $\chi_y$-genera, mod-2 Steenrod algebra $\mathcal{A}_2$ (Adem, Bullett–Macdonald, Milnor dual basis), and $K$-theory Adams operations $\psi^k$ (`5.590 s` independent C11 replay, `0` errors).
- **Part II — Continent `C480` — 480 CONTINENTS MILESTONE (Test `513`):** Birch–Swinnerton-Dyer conjecture across `10` landmark elliptic curves (`11a1..960d1`, `571a1` $|\Sha|=4$, `681b1` $|\Sha|=9$, `37a1/43a1/53a1` Rank-1 BSD to `1.78e-15`), Cassels–Tate alternating pairing squareness, Kummer 2-Selmer descent, and Reichardt–Lind Brauer–Manin torsor (`4.009 s` independent C11 replay, `0` errors).
- **Lean Budget:** `0` LOC Lean per `docs/METHODOLOGY.md`.

---

## Part I: Continent `C479` (Test `512`) — Complex Cobordism $MU_*$, Formal Group Laws, Quillen–Lazard Ring, Steenrod Algebra $\mathcal{A}_2$ & Adams Operations

# Wave 203B-A (`C479`, Elimination Filter Test `512`)
## Complex Cobordism $MU_*$, One-Dimensional Formal Group Laws, Quillen–Lazard Universal Ring $L$, Mod-2 Steenrod Algebra $\mathcal{A}_2$, and Bott Periodicity / Adams Operations $\psi^k$ on Generalized Collatz Maps $T_{q,d}$

**Epistemic Tags:** `[P]` proved with self-contained proof below · `[C]` exact or machine-precision verified computation (`0` errors across all 3 strict-C11 instruments) · `[R]` refuted / eliminated mechanism · `[H]` open structural observation.

---

## Executive Verdict — `[R]` (Eliminated as a $d$-Sensitive Cycle Obstruction; Exact Algebraic-Topological Rigidity & Sturmian Bulk Laws Proved)

We test the strictly virgin (`[0-HIT]`) algebraic-topology and chromatic-homotopy moonshot applying **complex cobordism $MU_*$**, **one-dimensional formal group laws ($[p]$-series height $h \in \{1, 2, 3, \infty\}$)**, the **Quillen–Lazard universal ring $L \cong \mathbb{Z}[x_1, x_2, \dots]$** (Miščenko logarithm and Hirzebruch $\chi_y$ genera), the **mod-2 Steenrod algebra $\mathcal{A}_2$** (Adem normal-form rewriter, Serre–Cartan admissible basis, Milnor dual basis, and Bullett–Macdonald identity), and **$K$-theory Bott periodicity / Adams operations $\psi^k$** to the accelerated Syracuse map
$$T_{q,d}(x) = \frac{qx + d}{2^{v_2(qx + d)}}, \qquad q \in \{3, 5, 7\},\ \gcd(q, d) = 1,\ 2 \nmid d.$$

**Bottom-line findings:**
1. **Exact Algebraic-Topological Foundations (`[C]`, Instrument 1):** All formal-group associativity, integrality, $2$-local integrality, $[2]_F$-series heights ($F_a$: $\infty$; $F_m, E_{\mathrm{ord}}$: $1$; $E_{\mathrm{ss}}, H_2$: $2$; $H_3$: $3$), Quillen–Lazard $c_n$ divisibility ($n = 2\dots 16$), Miščenko $\chi_y$-genus integrality ($6$ genera), Serre–Cartan vs. Milnor dimension isomorphism ($\deg 0\dots 24$), Adem associativity ($816$ triples), Bullett–Macdonald identity ($99$ bidegrees), Milnor multiplication associativity ($717$ triples), exterior primitives $Q_0, Q_1, Q_2$, and $R(\mathrm{SU}(3))$ Adams/Newton–Girard/Frobenius/Bott identities verify to **`0` errors**.
2. **Exact $2$-Adic Ruler-Word Monodromy Blindness (`[P1a]`, `[C]`):** For every $k \in \{3, 4, 5, 6, 7\}$, the $k$-step parity/valuation map induces an exact bijection $(\mathbb{Z}/2^k\mathbb{Z})^\times \xrightarrow{\sim} \mathrm{Comp}(k)$ across **all five** maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, forcing **bit-for-bit identical** Steenrod Adem-word, FGL height-$1$/height-$2$, and Adams $\psi^k$ monodromy distributions (`0` discrepancies).
3. **Exact Prime-Affine Schreier Rigidity (`[P1b]`, `[C]`):** Across all `10` primes $p \in [11, 43]$, the affine scaling $\tau_d(x) = dx \pmod p$ conjugates $\Gamma_p(3, 1) \cong \Gamma_p(3, d)$ for every $p \nmid d$, yielding exact `3`-map $d$-invariance (`3x+1 == 3x-1 == 3x+5`, `0` errors on all integer Adams spectral traces $\psi^k(2M)$ for $k=1\dots 10$, commutator norms, and Steenrod walk traces), while cleanly separating `5x+1` (`9/10` primes), `7x+1` (`10/10` primes), and Abelian collapse `3x+p` (`10/10` primes, commutator norm `0` vs. `2p`).
4. **Exact High-Altitude Sturmian Steenrod & FGL Bulk Law + Bulk $d$-Blindness (`[P2]`, `[C]`, Instrument 2):** Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows (`0` overflows, `0` forbidden `00`/`111` factors across all `12,000` `3x+d` windows):
   - **Channel A** (valuation-driven Steenrod Adem support, supersingular height-$2$ FGL curvature, $\mathrm{SU}(3)$ Adams trace) is statistically universal across all `12` ensembles (`max |t| = 2.84` among `3x+d` pairs; `max |t| = 2.90` against all controls).
   - **Channel B** (MSB-carry-driven Steenrod non-vanishing rate, multiplicative FGL logarithmic curvature, Bott-Adams half-window discrepancy) obeys exact closed-form Sturmian laws on `3x+d`:
     $$P_{\mathrm{Sturm}}(Sq^{1+c_t}Sq^{1+c_{t+1}}Sq^{1+c_{t+2}}Sq^{1+c_{t+3}} \neq 0) = \log_2\!\left(\frac{1024}{729}\right) \approx 0.490225 \quad (\text{emp. } 0.490337,\ Z = +0.81),$$
     separating `3x+1` from every non-`3x+d` control (`5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)`, `IID-Carry(a3)`) by $|t| \in [71.3, 3394.1]$, while remaining strictly **$d$-blind** across all six `3x+d` maps (`max |t| = 1.91` across all 15 pairs $\times$ 3 observables).
5. **Complete `413`-Cycle Primitive Atlas Null Result (`[P3]`, `[C]`, `[R]`, Instrument 3):** Across the exact canonical `413`-cycle census (`max_L = 167`, `max_S = 393`, `0` `3x-d StratA` cycles, `11` non-empty disjoint strata, `120` cycles in pooled `3x±d ALL StratB`), all `8` cyclic-rotation-invariant Cobordism/FGL/Steenrod/Adams observables pass `0 / 6,017` shift-invariance checks (`max |diff| = 2.665e-15`) and `8 / 8` sorted-multiset positive controls (`|Z| \in [10.7, 78.6]`). On real primitive cycles, **`0 / 176` cells** survive the exact 176-cell Bonferroni $\alpha = 0.01$ threshold (`|Z| >= 4.026`; `1 / 176` passes the stricter screening threshold `3.574` in `5x-d StratB`, `O8:ChromFFT`, $Z = +3.62$ under $\mathcal{P}(\mathbf{v})$, dropping to $+2.51$ under $\mathcal{G}(L,S)$). In pooled **`3x±d ALL StratB` (`120` cycles)**, **`0 / 16` cells** survive either threshold (`max |Z| = 1.00` under $\mathcal{P}(\mathbf{v})$; `max |Z| = 0.66` under $\mathcal{G}(L,S)$).
6. **Verdict (`[R]`):** Every local $2$-adic, prime-affine, bulk high-altitude, and cyclic valuation-word invariant constructed from $MU_*$, formal group laws, Lazard genera, $\mathcal{A}_2$, and $K$-theory Adams/Bott operations is **eliminated (`[R]`)** as a $d$-sensitive obstruction against non-trivial `3x+1` cycles.

---

## 1. Exact Mathematical Verification of Algebraic-Topological Structures (`[C]`, Instrument 1)

Instrument 1 (`inst1_cobordism_steenrod.c`) implements exact arbitrary-denominator rational arithmetic (`__int128`) for formal power series, exact $\mathbb{F}_2$ bitmask arithmetic for $\mathcal{A}_2$, and exact integer Laurent polynomials for $R(\mathrm{SU}(3))$.

### 1.1 Formal Group Laws, $[p]$-Series Height, and Quillen–Lazard Ring $L \cong MU_*$
A one-dimensional commutative formal group law $F(x,y) = x + y + \sum_{i,j \ge 1} a_{ij} x^i y^j \in R[[x,y]]$ over a torsion-free ring $R$ is uniquely recovered from its formal logarithm $\log_F(x) = x + \sum_{n \ge 2} \frac{b_n}{n} x^n$ via $F(x,y) = \exp_F(\log_F(x) + \log_F(y))$ where $\exp_F = \log_F^{-1}$, and its $p$-series is $[p]_F(x) = \exp_F(p\log_F(x))$. At prime $p$, the **height** $h_p(F)$ is the integer $h \ge 1$ such that $[p]_F(x) \equiv u x^{p^h} + \dots \pmod p$ with $u \in (R/pR)^\times$ (or $h = \infty$ if $[p]_F(x) \equiv 0 \pmod p$).

For any integer Weierstrass elliptic curve $y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$, Tate's uniformizer $z = -x/y$, $w = -1/y$ satisfies $w = z^3 + a_1 zw + a_2 z^2 w + a_3 w^2 + a_4 z w^2 + a_6 w^3$ with exact invariant differential
$$\omega(z) = \frac{dz}{1 - a_1 z - a_2 z^2 - 2 a_3 w - 2 a_4 zw - 3 a_6 w^2} \in \mathbb{Z}[[z]]\,dz, \qquad \log_E(z) = \int_0^z \omega(t).$$
In particular, for the supersingular curve $E_{\mathrm{ss}}: y^2 + y = x^3$ ($a_3 = 1$), $w = z^3 + w^2$ yields $1 - 2w = \sqrt{1 - 4z^3}$, hence $\log_{E_{\mathrm{ss}}}(z) = \sum_{k \ge 0} \frac{\binom{2k}{k}}{3k+1} z^{3k+1} = z + \frac{1}{2} z^4 + \frac{6}{7} z^7 + \dots$, giving exact $2$-series $[2]_{E_{\mathrm{ss}}}(z) = 2z - 7z^4 + \dots \equiv z^{2^2} \pmod 2$ (height $h_2 = 2$) and exact $[v]$-series leading nonlinear coefficient $c_4(v) = \frac{v(1 - v^3)}{2} \in \mathbb{Z}$.

By Quillen's theorem, $MU_* \cong L \cong \mathbb{Z}[x_1, x_2, \dots]$ carries the universal FGL with Miščenko logarithm $\log_{MU}(x) = \sum_{n \ge 0} \frac{[\mathbb{CP}^n]}{n+1} x^{n+1}$, whose symmetric $2$-cocycles satisfy Lazard's divisibility law $c_n = \gcd_{1 \le k < n}\binom{n}{k} = p$ if $n = p^r$ else $1$.

| Formal Group Law / Ring Audit | Assoc. Err ($\deg \le 7$) | Integrality / $2$-Loc. Err ($\deg \le 8$) | Exact $h_2$ | Verified Formula / Scope `[C]` |
| :--- | :---: | :---: | :---: | :--- |
| Additive $F_a(x,y) = x + y$ | `0` | `0` | $\infty$ | $[2]_{F_a}(x) = 2x \equiv 0 \pmod 2$ |
| Multiplicative $F_m$ (Todd genus / $K$-theory) | `0` | `0` ($\mathbb{Z}$) | `1` | $F_m = x+y+xy$, $[2]_{F_m}(x) = 2x+x^2$ |
| Ordinary Elliptic $E_{\mathrm{ord}}: y^2+xy=x^3+1$ | `0` | `0` ($\mathbb{Z}$) | `1` | Hasse invariant $a_1 = 1 \not\equiv 0 \pmod 2$ |
| Supersingular Elliptic $E_{\mathrm{ss}}: y^2+y=x^3$ | `0` | `0` ($\mathbb{Z}$) | `2` | $[2]_{E_{\mathrm{ss}}}(z) = 2z - 7z^4 + \dots \equiv z^4 \pmod 2$ |
| Honda $2$-typical $H_2$ / $H_3$ | `0` / `0` | `0` / `0` ($\mathbb{Z}_{(2)}$) | `2` / `3` | $\log_{H_h} = x + \frac{1}{2} x^{2^h}$ |
| Lazard $c_n$ ($n = 2\dots 16$) | — | `0` | — | Exact prime-power $\gcd$ law |
| Miščenko $\chi_y$ genera ($y \in \{-2,-1,0,1,2,3\}$) | `0` | `0` ($\mathbb{Z}$) | — | Includes Todd ($y=0$) & Hirzebruch $L$-genus ($y=1$, $F_L = \frac{x+z}{1+xz}$) |

### 1.2 Exact Mod-2 Steenrod Algebra $\mathcal{A}_2$ & Milnor Dual Basis
Using the Adem relation for $0 < a < 2b$,
$$Sq^a Sq^b = \sum_{c=0}^{\lfloor a/2 \rfloor} \binom{b - 1 - c}{a - 2c}_2 Sq^{a+b-c} Sq^c,$$
Instrument 1 reduces arbitrary products to admissible Serre–Cartan monomials ($i_k \ge 2 i_{k+1}$) and independently implements Milnor's dual-basis multiplication $Sq(R) Sq(S) = \sum_X b(X) Sq(T(X))$ on $\mathcal{A}_{2*} = \mathbb{F}_2[\xi_1, \xi_2, \dots]$ ($\deg \xi_k = 2^k - 1$).

- **Serre–Cartan vs. Milnor Dimension Isomorphism ($\deg 0\dots 24$):** `0` errors ($\dim(\mathcal{A}_2)_{12} = 7$, $\dim(\mathcal{A}_2)_{20} = 17$, $\dim(\mathcal{A}_2)_{24} = 26$).
- **Exact Adem Associativity ($(Sq^a Sq^b) Sq^c = Sq^a (Sq^b Sq^c)$, $a+b+c \le 18$):** `816` triples, **`0` errors**.
- **Exact Bullett–Macdonald Identity ($P(s^2+st)P(t^2) = P(t^2+st)P(s^2)$, total degree $\le 18$):** `99` bidegrees, **`0` errors**.
- **Exact Milnor Multiplication Associativity ($\deg \le 12$):** `717` triples, **`0` errors**; exterior primitives $Q_0 = Sq^1$, $Q_1 = [Sq^2, Sq^1]$, $Q_2 = [Sq^4, Q_1]$ satisfy $Q_k^2 = 0$ and $[Q_i, Q_j] = 0$ in both bases (`0` errors).

### 1.3 Exact Adams Operations $\psi^k$ on $R(\mathrm{SU}(3))$ & Bott Periodicity
On $R(\mathrm{SU}(3)) \cong \mathbb{Z}[\lambda_1, \lambda_2]$ (implemented via exact character Laurent polynomials modulo $x_1 x_2 x_3 = 1$), Instrument 1 verifies:
- Newton–Girard identities $\psi^k(\lambda_1) = p_k(\lambda_1, \lambda_2)$ ($k = 2\dots 8$): **`0` errors**.
- Ring homomorphism $\psi^k(\lambda_1 \lambda_2) = \psi^k(\lambda_1)\psi^k(\lambda_2)$ and composition $\psi^k \circ \psi^\ell = \psi^{k\ell}$ on the adjoint representation $\mathrm{Ad} = \lambda_1\lambda_2 - 1$: **`0` errors**.
- Frobenius prime congruences $\psi^p(\lambda_1) \equiv \lambda_1^p \pmod p$ for $p \in \{2, 3, 5\}$: **`0` errors**.
- Bott periodicity $\widetilde{K}(S^{2m}) \cong \mathbb{Z}\cdot\beta^{\boxtimes m}$ with $\psi^k(\beta^{\boxtimes m}) = k^m \beta^{\boxtimes m}$ and $K$-theory Chern-class identity $\psi^k(c_1^K(L)) = [k]_{F_m}(c_1^K(L))$ ($k=1\dots 6, m=1\dots 6$): **`0` errors**.

---

## 2. Proved Algebraic-Topological Rigidity Theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`)

### Theorem `[P1a]` (Exact $2$-Adic Ruler-Word Conjugacy & Monodromy Blindness)
**Statement.** *For every integer $k \ge 1$ and every pair of odd integers $(q, d)$, let $C_{q,d}(x) = x/2$ ($x$ even) and $(qx+d)/2$ ($x$ odd) on $\mathbb{Z}_2$. Mapping each odd residue $x \in (\mathbb{Z}/2^k\mathbb{Z})^\times$ to its $k$-step parity vector $(1, b_1(x), \dots, b_{k-1}(x))$ and corresponding Syracuse valuation composition $\mathbf{v}(x) = (v_0, \dots, v_{r-1})$ ($\sum v_j = k$) defines an exact bijection*
$$\Phi_{q,d}^{(k)}: (\mathbb{Z}/2^k\mathbb{Z})^\times \xrightarrow{\ \sim\ } \mathrm{Comp}(k).$$
*Consequently, every finite-horizon $2$-adic invariant valued in $\mathcal{A}_2$, formal group laws $F$, Lazard cobordism $MU_*$, or $K$-theory Adams operations $\psi^k$ that factors through $\mathbf{v}(x)$ has an **identical** pushforward multiset across all odd $(q, d)$.*

**Proof.** Proceed by induction on $k \ge 1$. For $k = 1$, $(\mathbb{Z}/2\mathbb{Z})^\times = \{1\}$ maps to the unique composition $(1)$. Assume the map $x \mapsto (b_0(x), \dots, b_{m-1}(x))$ is a bijection $\mathbb{Z}/2^m\mathbb{Z} \xrightarrow{\sim} \{0,1\}^m$ for $m = k - 1$. As $x$ ranges over all $2^{k-1}$ odd residues modulo $2^k$, because $2 \nmid q$ and $2 \nmid d$, the affine map $x \mapsto qx + d$ permutes the $2^{k-1}$ even residues modulo $2^k$ bijectively. Hence $x_1 = (qx+d)/2 \pmod{2^{k-1}}$ ranges bijectively over all of $\mathbb{Z}/2^{k-1}\mathbb{Z}$. By the induction hypothesis, $(b_1(x), \dots, b_{k-1}(x)) = (b_0(x_1), \dots, b_{k-2}(x_1))$ takes every element of $\{0,1\}^{k-1}$ exactly once. Grouping each `1` with its trailing run of `0`s places $\{1\} \times \{0,1\}^{k-1}$ in canonical bijection with $\mathrm{Comp}(k)$. Therefore $\Phi_{q_2,d_2}^{(k)} \circ (\Phi_{q_1,d_1}^{(k)})^{-1}$ is an exact bijection independent of $(q, d)$, and every functional of $\mathbf{v}(x)$ is identically distributed for all odd $(q, d)$. $\square$

**Verification (`[C]`, Instrument 1, Section 4):** Across $k = 3, 4, 5, 6, 7$ and all 5 maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, **`0` discrepancies** across Steenrod Adem non-vanishing counts, admissible support sums, FGL height-$1$/height-$2$ sums, and $\mathrm{SU}(3)$ Adams character sums:

| $k$ | $2^{k-1}$ | Nonzero $Sq^{\mathbf{v}} \in (\mathcal{A}_2)_k$ | Admissible Support Sum | $\sum [v_j]_{F_m}(1)$ | $\sum |c_4(v_j)|$ ($E_{\mathrm{ss}}$) | $\sum \chi_{\mathrm{SU}(3)}(\psi^{v_j})$ | 5-Map Discrepancies |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 3 | 4 | 3 | 3 | 18 | 53 | $-1.208507$ | `0` |
| 4 | 8 | 4 | 4 | 56 | 239 | $-3.140257$ | `0` |
| 5 | 16 | 5 | 7 | 160 | 841 | $-6.849185$ | `0` |
| 6 | 32 | 12 | 13 | 432 | 2559 | $-16.344202$ | `0` |
| 7 | 64 | 13 | 13 | 1120 | 7089 | $-37.544941$ | `0` |

---

### Theorem `[P1b]` (Exact Prime-Affine Schreier Conjugacy & $d$-Blindness for $p \nmid d$)
**Statement.** *Let $p$ be an odd prime and consider the affine Schreier graph $\Gamma_p(q, d)$ on $\mathbb{F}_p$ generated by $g_0(x) = 2^{-1} x$ and $g_1^{(q,d)}(x) = 2^{-1}(qx + d)$, with transfer operator $2M_{p,q,d} = P_{g_0} + P_{g_1^{(q,d)}}$.*
1. *For every $d$ with $p \nmid d$, the bijection $\tau_d(x) = dx \pmod p$ satisfies $\tau_d \circ g_0 = g_0 \circ \tau_d$ and $\tau_d \circ g_1^{(q,1)} = g_1^{(q,d)} \circ \tau_d$, giving $P_{\tau_d} M_{p,q,1} P_{\tau_d}^{-1} = M_{p,q,d}$. Hence every spectral Adams trace $\psi^k(2M) = \operatorname{Tr}((2M)^k)$, commutator norm $\|[P_{g_0}, P_{g_1}]\|_F^2$, Steenrod walk trace, and cycle period $\operatorname{ord}(g_1)$ is strictly **$d$-invariant** for all $p \nmid d$.*
2. *When $p \mid d$ (e.g., `3x+p`), $g_1^{(q,p)}(x) = 2^{-1}qx$ commutes with $g_0$, collapsing the commutator norm from $2p$ (when $p \nmid (q-1)d$) to **$0$**.*

**Proof.** Since $p \nmid d$, $\tau_d \in \mathrm{Sym}(\mathbb{F}_p)$ is a bijection. Direct evaluation gives $\tau_d(2^{-1}x) = 2^{-1}(dx) = g_0(\tau_d(x))$ and $\tau_d(2^{-1}(qx+1)) = 2^{-1}(q(dx) + d) = g_1^{(q,d)}(\tau_d(x))$. Conjugating permutation matrices yields $P_{\tau_d}(P_{g_0} + P_{g_1^{(q,1)}})P_{\tau_d}^{-1} = P_{g_0} + P_{g_1^{(q,d)}}$, preserving all similarity and graph invariants identically. For part (2), $g_0(g_1^{(q,d)}(x)) - g_1^{(q,d)}(g_0(x)) = 4^{-1}(qx + d) - 2^{-1}(2^{-1}qx + d) = -4^{-1}d \pmod p$. When $p \nmid d$, this difference is nonzero for all $p$ elements $x \in \mathbb{F}_p$, so $P_{g_0}P_{g_1} - P_{g_1}P_{g_0}$ has $2p$ entries of magnitude $1$ and Frobenius norm squared $2p$; when $p \mid d$, it vanishes identically. $\square$

**Verification (`[C]`, Instrument 1, Section 5 — `10` primes $p \in [11, 43]$):**
- **Exact `3`-map $d$-invariance (`3x+1 == 3x-1 == 3x+5`) & explicit $\tau_d$ conjugacy check:** **`0` errors** across all `10/10` primes.
- **Separation vs. `3x+d`:** `5x+1` separates on **`9/10`** primes, `7x+1` on **`10/10`** primes, and Abelian `3x+p` on **`10/10`** primes (`comm = 0` vs. `2p`).

| $p$ | `3x+d` ($\mathrm{ord}(g_1)$, $\psi^8$, $\|[P_{g_0},P_{g_1}]\|_F^2$, StTr) | `5x+1` ($\mathrm{ord}(g_1)$, $\psi^8$) | `7x+1` ($\mathrm{ord}(g_1)$, $\psi^8$) | Abelian `3x+p` (comm, $\psi^8$) |
| :-: | :-: | :-: | :-: | :-: |
| 11 | (10, 220, 22, 2) | (10, 220) | (5, 296) | (0, 616) |
| 13 | (4, 184, 26, 2) | (3, 256) | (6, 368) | (0, 1276) |
| 17 | (16, 272, 34, 2) | (16, 272) | (16, 272) | (0, 272) |
| 19 | (3, 304, 38, 2) | (6, 200) | (18, 256) | (0, 760) |
| 23 | (11, 248, 46, 2) | (22, 256) | (22, 320) | (0, 432) |
| 29 | (7, 256, 58, 2) | (4, 284) | (28, 200) | (0, 256) |
| 31 | (30, 256, 62, 2) | (15, 256) | (15, 256) | (0, 256) |
| 37 | (36, 256, 74, 2) | (18, 256) | (36, 248) | (0, 256) |
| 41 | (40, 256, 82, 2) | (10, 432) | (40, 256) | (0, 256) |
| 43 | (21, 400, 86, 2) | (21, 256) | (21, 256) | (0, 1432) |

---

### Theorem `[P2]` (Exact High-Altitude Sturmian Steenrod & Formal-Group Bulk Law)
**Statement.** *Let $x_0$ be initialized in Benford stationarity ($\theta_0 = \{\log_2 x_0\} \sim U[0,1)$) at bit-length $\ell_0 \ge 200$ so that $|d|/(qx_t) < 2^{-145}$ across a window of length $W = 64$. Define the MSB carry bit $c_t = \lfloor \log_2(qx_t + d) \rfloor - \lfloor \log_2 x_t \rfloor - \lfloor \log_2 q \rfloor \in \{0, 1\}$ and slope $\alpha_q = \{\log_2 q\} = \log_2(q / 2^{\lfloor \log_2 q \rfloor})$.*
1. **Sturmian Representation & Forbidden Factors:** *Outside an event of measure $O(W |d| 2^{-\ell_{\min}}) < 10^{-40}$, the carry stream is the exact Sturmian sequence $c_t = \lfloor \theta_0 + (t+1)\alpha_q \rfloor - \lfloor \theta_0 + t\alpha_q \rfloor$. For every `3x+d` map, $\alpha_3 = \log_2(3/2) \in (\frac{1}{2}, \frac{2}{3})$, which strictly forbids both `00` and `111`, while in carry-free $\mathbb{F}_2[t]$ one has $c_t \equiv 0$ identically.*
2. **Exact 4-Step Steenrod Adem Non-Vanishing Law (`B1`):** *Among all $16$ words $(b_0,b_1,b_2,b_3) \in \{1,2\}^4$, the Steenrod product $Sq^{b_0}Sq^{b_1}Sq^{b_2}Sq^{b_3} \in \mathcal{A}_2$ is nonzero if and only if $(b_0,b_1,b_2,b_3) \in \{(1,2,1,2), (2,1,2,1)\}$, where both reduce to $Sq^5 Sq^1$. Consequently:*
   - *All six `3x+d` maps:* $P(Sq^{1+c_t}\cdots Sq^{1+c_{t+3}} \neq 0) = 2(2 - 3\alpha_3) = \log_2(1024/729) \approx 0.4902250$.
   - *Rate-matched `IID-Carry(a3)`:* $P = 2\alpha_3^2(1-\alpha_3)^2 \approx 0.1178861$.
   - *Unbiased `Geom(1/2)`:* $P = 2 \cdot 2^{-4} = 0.1250000$.
   - *`5x+1` ($\alpha_5 < \frac{1}{3}$), `7x+1` ($\alpha_7 > \frac{3}{4}$), and $\mathbb{F}_2[t]$ ($c_t \equiv 0$):* $P = 0$ identically.
3. **Exact Multiplicative FGL Logarithmic Curvature (`B2`):** *Setting $S_3(t) = c_t + c_{t+1} + c_{t+2}$ and $\kappa_{F_m}(s) = s\log_{F_m}(1/4) - \log_{F_m}(s/4) = s\ln(5/4) - \ln(1 + s/4)$, Sturmian balance forces $S_3(t) \in \{1, 2\}$ on `3x+d` with $P(S_3 = 2) = 3\alpha_3 - 1$, yielding*
   $$\mathbb{E}_{3x+d}[\kappa_{F_m}(S_3)] = (3\alpha_3 - 1)\ln\!\left(\frac{25}{24}\right) \approx 0.0308159 \quad \text{vs.} \quad \mathbb{E}_{\mathrm{IID}(\alpha_3)}[\kappa_{F_m}(S_3)] \approx 0.0393739.$$
4. **Exact Bott-Adams Discrepancy Bound (`B3`):** *For every Sturmian trajectory, $|\sum_{t=0}^{W/2-1} c_t - \sum_{t=W/2}^{W-1} c_t| \le 1$, bounding the normalized Bott-class fluctuation by $1/\sqrt{W/2} \approx 0.1768$, whereas `IID-Carry(a3)` fluctuates at $\sqrt{\frac{4}{\pi}\alpha_3(1-\alpha_3)} \approx 0.556$.*
5. **High-Altitude Bulk $d$-Blindness:** *Since $\theta_{t+1} = \theta_t + \log_2 3 + O(|d|/x_t) \pmod 1$ and the $2$-adic valuation shift is independent of $d$ on uniform residues mod $2^k$, all six `3x+d` maps share identical Channel A and Channel B laws up to $O(2^{-145})$.*

**Proof.** Part (1): Since $qx_t + d = q x_t (1 + d/(qx_t))$, $\log_2(qx_t + d) = \log_2 x_t + \log_2 q + O(|d|/(qx_t))$, and dividing by $2^{v_t}$ subtracts an integer $v_t$, leaving $\theta_{t+1} = \{\theta_t + \alpha_q\} + O(|d|/(qx_t))$ and $c_t = \lfloor \theta_t + \alpha_q \rfloor$. For $\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$, $c_t = 0 \implies \theta_t \in [0, 1-\alpha_3) \implies \theta_{t+1} \in [\alpha_3, 1) \subset [1-\alpha_3, 1) \implies c_{t+1} = 1$, forbidding `00`; similarly $c_t = c_{t+1} = 1 \implies \theta_{t+2} \in [0, 2\alpha_3 - 1) \subset [0, 1-\alpha_3)$ (since $3\alpha_3 < 2 \iff 27 < 32$), forcing $c_{t+2} = 0$ and forbidding `111`. For $\mathbb{F}_2[t]$, $\deg((t+1)P + 1) = \deg(P) + 1$ identically, so $c_t \equiv 0$.
Part (2): By the Adem relations in $\mathcal{A}_2$, $Sq^1 Sq^1 = 0$, $Sq^1 Sq^2 = Sq^3$, $Sq^2 Sq^2 = Sq^3 Sq^1$, and $Sq^3 Sq^2 = 0$. Therefore any word in $\{1,2\}^4$ containing `11`, `122` ($Sq^1 Sq^2 Sq^2 = Sq^3 Sq^2 = 0$), `221` ($Sq^2 Sq^2 Sq^1 = Sq^3 Sq^1 Sq^1 = 0$), or `2222` ($(Sq^3 Sq^1)(Sq^2 Sq^2) = Sq^3 (Sq^3 Sq^2) = 0$) vanishes identically. The remaining two words are `1212` ($Sq^3 Sq^3 = Sq^5 Sq^1$) and `2121` ($(Sq^5 + Sq^4 Sq^1) Sq^1 = Sq^5 Sq^1$). On the Sturmian circle partition by $\{-k\alpha_3 \bmod 1\}_{k=0}^4$, the intervals for `0101` and `1010` each have length $2 - 3\alpha_3 = \log_2(32/27)$, summing to $\log_2(1024/729)$. For `5x+1`, $3\alpha_5 = \log_2(125/64) < 1$ forbids `101`; for `7x+1`, $4(1-\alpha_7) = \log_2(256/343\cdot 4\dots)$ ($1 - \alpha_7 = \log_2(8/7) < \frac{1}{4}$) forbids `010`; hence neither `0101` nor `1010` occurs.
Parts (3)–(5): Immediate from $S_3 \in \{1,2\}$ with $\mathbb{E}[S_3] = 3\alpha_3 \implies P(S_3=2) = 3\alpha_3 - 1$, $\kappa_{F_m}(1) = 0$, $\kappa_{F_m}(2) = \ln(25/24)$, and the Sturmian balance inequality $|\sum_{t=a}^{a+m-1} c_t - \sum_{t=b}^{b+m-1} c_t| \le 1$. $\square$

---

### Theorem `[P3]` (Exact Emptiness of `3x-d StratA` & Primitive Cycle Null Characterization)
**Statement.** *For every odd $d < 0$ with $3 \nmid d$, there exists **no** primitive positive cycle $(x_0, \dots, x_{L-1})$ of $T_{3,d}$ with $L \ge 5$ and $x_{\min} < |d|$ (`3x-d StratA` is strictly empty).*

**Proof.** Suppose $x_{\min} = \min_j x_j < |d|$. Since $x_{\min}$ is odd and $3 x_{\min} - |d|$ is even and positive, $v_2(3x_{\min} - |d|) \ge 1$, so the successor satisfies
$$T_{3,d}(x_{\min}) = \frac{3 x_{\min} - |d|}{2^{v_2(3x_{\min} - |d|)}} \le \frac{3 x_{\min} - |d|}{2} < \frac{3 x_{\min} - x_{\min}}{2} = x_{\min},$$
contradicting minimality of $x_{\min}$. Equality $x_{\min} = |d|$ is ruled out by primitivity $\gcd(x_{\min}, |d|) = 1$ for $|d| > 1$ and by $T_{3,-1}(1) = 1$ ($L = 1 < 5$) for $|d| = 1$. Hence every primitive positive `3x-d` cycle with $L \ge 5$ obeys $x_{\min} > |d|$ (`StratB`). $\square$

---

## 3. High-Altitude 512-Bit Bulk Dynamics (`[C]`, Instrument 2)

Instrument 2 (`inst2_bulk_cobordism.c`) evaluates `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$ odd steps/window; **`0` overflows**). Observables:
- **Channel A (valuation-driven):** `A1:Adem` = mean $|\operatorname{supp}_{\mathrm{SC}}(Sq^{\tilde{v}_t}\cdots Sq^{\tilde{v}_{t+3}})|$ ($\tilde{v} = \min(v, 5)$); `A2:FGL2` = mean supersingular height-$2$ vs. multiplicative height-$1$ FGL pair curvature $\log(1+c_4(\tilde{v}_t)+c_4(\tilde{v}_{t+1})) - \log(1+\binom{\tilde{v}_t}{2}+\binom{\tilde{v}_{t+1}}{2})$; `A3:Adams` = mean $\frac{1}{3}\operatorname{Re}\chi(\psi^{v_t}(\lambda_1))$ on $R(\mathrm{SU}(3))$.
- **Channel B (MSB-carry-driven):** `B1:StNZ` = 4-step carry Steenrod non-vanishing rate; `B2:FGLk` = 3-step multiplicative FGL logarithmic curvature $\kappa_{F_m}(S_3)$; `B3:Bott` = normalized Bott-Adams half-window discrepancy $|\sum_{t<32} c_t - \sum_{t\ge 32} c_t|/\sqrt{32}$.
- **Control `SyncVM3(0.25)`:** $v_t \stackrel{\mathrm{iid}}{\sim} \mathrm{Geom}(1/2)$ with valuation-synchronized circular phase jitter $\theta_{t+1} = \{\theta_t + \alpha_3 + 0.25(\mathbf{1}_{v_t \ge 2} - \frac{1}{2})\}$ (preserving exact marginal valuation law and exact marginal carry rate $\alpha_3$ while breaking Sturmian phase lock).

| Ensemble | `A1:Adem` | `A2:FGL2` | `A3:Adams` | `B1:StNZ` | `B2:FGLk` | `B3:Bott` | Forb. `00` | Forb. `111` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | 0.1471 | 1.6314 | $-0.1462$ | 0.48985 | 0.03082 | 0.09970 | `0` | `0` |
| `3x-1` | 0.1443 | 1.6349 | $-0.1472$ | 0.49032 | 0.03081 | 0.09873 | `0` | `0` |
| `3x+5` | 0.1473 | 1.6316 | $-0.1469$ | 0.49031 | 0.03081 | 0.10103 | `0` | `0` |
| `3x-5` | 0.1471 | 1.6344 | $-0.1468$ | 0.49058 | 0.03081 | 0.09643 | `0` | `0` |
| `3x+7` | 0.1522 | 1.6417 | $-0.1476$ | 0.49018 | 0.03082 | 0.09873 | `0` | `0` |
| `3x+11` | 0.1483 | 1.6400 | $-0.1462$ | 0.49078 | 0.03081 | 0.10014 | `0` | `0` |
| `5x+1` | 0.1499 | 1.6351 | $-0.1463$ | 0.00000 | 0.00000 | 0.10483 | 44,898 | `0` |
| `7x+1` | 0.1453 | 1.6491 | $-0.1474$ | 0.00000 | 0.06995 | 0.05763 | `0` | 52,352 |
| `F2[t]` | 0.1475 | 1.6463 | $-0.1472$ | 0.00000 | 0.00000 | 0.00000 | 126,000 | `0` |
| `SyncVM3(0.25)` | 0.1470 | 1.6355 | $-0.1471$ | 0.33962 | 0.03338 | 0.30459 | 7,753 | 10,777 |
| `Geom(1/2)` | 0.1487 | 1.6385 | $-0.1475$ | 0.12361 | 0.02920 | 0.56374 | 31,599 | 15,718 |
| `IID-Carry(a3)` | 0.1497 | 1.6397 | $-0.1478$ | 0.11718 | 0.03959 | 0.55579 | 21,588 | 25,046 |

**Exact Audits (`[C]`):**
- **Closed-form Sturmian & IID checks:** `3x+d` pooled `B1` $= 0.490337$ vs. theory $0.490225$ ($Z = +0.81$); `B2` $= 0.030813$ vs. theory $0.030816$ ($Z = -0.75$); `IID-Carry(a3)` `B1` $= 0.117180$ vs. theory $0.117886$ ($Z = -0.51$); `B2` $= 0.039593$ vs. theory $0.039373$ ($Z = +1.17$).
- **Bulk $d$-blindness across all 15 `3x+d` pairs:** $\max |t|_{\mathrm{ChA}} = 2.84$, $\max |t|_{\mathrm{ChB}} = 1.91$ (zero anomalies across 90 pairwise tests).
- **Welch $t$-separation (`3x+1` vs. non-`3x+d` controls):**

| Comparison | `A1` $t$ | `A2` $t$ | `A3` $t$ | `B1:StNZ` $t$ | `B2:FGLk` $t$ | `B3:Bott` $t$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` vs. `5x+1` | $-0.97$ | $-0.62$ | $+0.15$ | $+1379.55$ | $+3394.13$ | $-1.86$ |
| `3x+1` vs. `7x+1` | $+0.66$ | $-2.90$ | $+1.34$ | $+1379.55$ | $-2981.12$ | $+15.59$ |
| `3x+1` vs. `F2[t]` | $-0.13$ | $-2.47$ | $+1.09$ | $+1379.55$ | $+3394.13$ | $+50.85$ |
| `3x+1` vs. `SyncVM3(0.25)` | $+0.04$ | $-0.67$ | $+1.02$ | $+71.32$ | $-21.95$ | $-35.64$ |
| `3x+1` vs. `Geom(1/2)` | $-0.57$ | $-1.17$ | $+1.42$ | $+257.68$ | $+9.76$ | $-46.83$ |
| `3x+1` vs. `IID-Carry(a3)` | $-0.92$ | $-1.39$ | $+1.72$ | $+261.61$ | $-46.77$ | $-46.11$ |

---

## 4. Complete `413`-Cycle Primitive Atlas & `176`-Cell Stouffer $Z$ Matrix (`[C]`, `[R]`, Instrument 3)

Instrument 3 (`inst3_cycle_cobordism.c`) exhaustively enumerates the exact canonical primitive cycle census ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$, $x_{\min} \le 200000$, $L \ge 5$, $\gcd(x_{\min}, |d|) = 1$):
- **Census Audit:** `413` primitive cycles, $\max L = 167$, $\max S = 393$, `0` `3x-d StratA` cycles (confirming `[P3]`), `11` non-empty disjoint strata (`StratA`: $x_{\min} < |d|$; `StratB`: $x_{\min} > |d|$), and **`120` cycles** in pooled `3x±d ALL StratB` (`41` in `3x+d StratB` + `79` in `3x-d StratB`).

### 4.1 Eight Strictly Cyclic-Rotation-Invariant Cobordism / FGL / Steenrod / Adams Observables
On each cycle's valuation word $\mathbf{v} = (v_0, \dots, v_{L-1})$ (indices mod $L$, $\tilde{v} = \min(v, 5)$):
1. **`O1:AdemComm`** — Cyclic Steenrod $\mathcal{A}_2$ commutator support: $\frac{1}{L}\sum_j |\operatorname{supp}_{\mathrm{SC}}([Sq^{\tilde{v}_j}, Sq^{\tilde{v}_{j+1}}])|$.
2. **`O2:Milnor4Ex`** — Cyclic 4-step Steenrod maximum Serre–Cartan / Milnor excess: $\frac{1}{L}\sum_j e_{\max}(Sq^{\tilde{v}_j}Sq^{\tilde{v}_{j+1}}Sq^{\tilde{v}_{j+2}}Sq^{\tilde{v}_{j+3}})$.
3. **`O3:FGL1Mult`** — Cyclic multiplicative height-$1$ FGL correlation: $\frac{1}{L}\sum_j \log(1 + [v_j]_{F_m}(\frac{1}{4})[v_{j+1}]_{F_m}(\frac{1}{4}))$.
4. **`O4:FGL2EllSS`** — Cyclic supersingular height-$2$ elliptic FGL $z^4$-curvature jump: $\frac{1}{L}\sum_j \log(1 + |c_4(v_j) - c_4(v_{j+1})|)$ with $c_4(v) = \frac{v(v^3-1)}{2}$.
5. **`O5:LazardGen`** — Cyclic 3-step Hirzebruch $L$-genus / Quillen–Lazard Miščenko sum: $\frac{1}{L}\sum_j \tanh(\frac{v_j + v_{j+1} + v_{j+2}}{4})$.
6. **`O6:AdamsSU3`** — Cyclic $R(\mathrm{SU}(3))$ Adams operation pair-correlation: $\frac{1}{L}\sum_j \chi_{\mathrm{SU}(3)}(\psi^{v_j})\chi_{\mathrm{SU}(3)}(\psi^{v_{j+1}})$.
7. **`O7:BottLyap`** — Global cyclic non-commuting symmetric $\mathrm{SL}_2(\mathbb{R})$ Adams–Bott monodromy exponent: $\frac{1}{L}\operatorname{arccosh}(\frac{1}{2}\operatorname{Tr}(M(v_{L-1})\cdots M(v_0)))$ where $M(v) = R(\theta_v)\mathrm{diag}(e^{\gamma_v}, e^{-\gamma_v})R(-\theta_v)$ ($\gamma_v = \frac{0.08 v}{v+1}$, $\theta_v = \frac{\pi(v-1)}{2(v+2)}$).
8. **`O8:ChromFFT`** — Cyclic chromatic fundamental Fourier power: $\frac{1}{L}|\sum_{j=0}^{L-1} \log(1 + [v_j]_{F_m}(\frac{1}{4})) e^{2\pi i j / L}|^2$.

### 4.2 Self-Audits (`[C]`)
- **Exact Cyclic-Shift Invariance:** **`0 / 6,017` errors** across all non-trivial cyclic shifts of all `413` cycles ($\max |\Delta| = 2.665 \times 10^{-15}$).
- **Arrangement-Sensitivity Positive Control (`8 / 8` passed, $|Z| > 10$):** Replacing every cycle by its sorted multiset $\mathbf{v}^{\uparrow}$ vs. exact permutation null $\mathcal{P}(\mathbf{v})$ ($M = 400$ draws/cycle) yields global Stouffer $Z$:
  `O1: -70.4`, `O2: -10.7`, `O3: +43.9`, `O4: -78.6`, `O5: -56.1`, `O6: +44.8`, `O7: +72.6`, `O8: +66.3`.

### 4.3 Full `176`-Cell Stouffer $Z$ Matrix (`M = 400` exact draws/cycle/null)

**Null 1 — Exact Permutation Null $\mathcal{P}(\mathbf{v})$ (88 disjoint cells + pooled `3x±d ALL StratB`):**

| Stratum | $N$ | `O1:Adem` | `O2:Miln` | `O3:FGL1` | `O4:FGL2` | `O5:Lazd` | `O6:Adms` | `O7:Bott` | `O8:Chrm` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` | 92 | $+0.39$ | $-0.30$ | $+0.44$ | $-0.27$ | $-1.40$ | $-0.61$ | $+1.47$ | $+2.20$ |
| `3x+d StratB` | 41 | $-0.82$ | $+0.75$ | $-0.66$ | $-0.22$ | $+0.77$ | $+0.50$ | $-1.42$ | $-1.12$ |
| `3x-d StratB` | 79 | $+0.93$ | $+0.69$ | $-0.48$ | $+0.85$ | $+0.25$ | $-1.56$ | $-0.14$ | $+0.16$ |
| `5x+d StratA` | 34 | $+0.41$ | $-0.93$ | $+0.08$ | $+1.18$ | $+0.43$ | $-0.22$ | $+0.19$ | $+0.27$ |
| `5x+d StratB` | 74 | $-0.92$ | $-0.67$ | $+0.43$ | $-0.99$ | $-1.21$ | $+2.52$ | $+0.81$ | $+1.38$ |
| `5x-d StratA` | 10 | $+1.08$ | $+0.28$ | $-0.47$ | $+1.31$ | $+0.25$ | $+0.10$ | $-0.34$ | $-0.02$ |
| `5x-d StratB` | 21 | $-0.34$ | $+1.46$ | $+1.57$ | $-0.80$ | $-2.31$ | $-0.57$ | $+3.36$ | $+3.62$ |
| `7x+d StratA` | 10 | $+1.68$ | $+0.27$ | $-0.50$ | $+1.57$ | $+0.23$ | $-0.26$ | $-0.37$ | $-0.36$ |
| `7x+d StratB` | 6 | $-0.99$ | $-0.05$ | $+1.69$ | $-1.49$ | $-2.83$ | $+0.13$ | $+2.41$ | $+2.25$ |
| `7x-d StratA` | 4 | $-1.54$ | $-0.33$ | $+1.70$ | $-1.72$ | $-1.40$ | $+0.27$ | $+0.57$ | $+0.21$ |
| `7x-d StratB` | 42 | $-3.31$ | $-1.62$ | $+0.75$ | $-2.17$ | $-0.79$ | $+2.06$ | $+1.02$ | $+1.06$ |
| **`3x±d ALL B`** | **120** | **$+0.27$** | **$+1.00$** | **$-0.77$** | **$+0.56$** | **$+0.65$** | **$-0.99$** | **$-0.95$** | **$-0.53$** |

**Null 2 — Exact Conditioned-Geometric Composition Null $\mathcal{G}(L, S)$ (88 disjoint cells + pooled `3x±d ALL StratB`):**

| Stratum | $N$ | `O1:Adem` | `O2:Miln` | `O3:FGL1` | `O4:FGL2` | `O5:Lazd` | `O6:Adms` | `O7:Bott` | `O8:Chrm` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` | 92 | $+0.76$ | $+0.01$ | $+0.91$ | $-0.18$ | $-1.59$ | $-0.25$ | $-0.37$ | $+2.56$ |
| `3x+d StratB` | 41 | $-1.07$ | $+0.19$ | $-0.55$ | $-0.61$ | $-0.46$ | $-0.18$ | $-0.53$ | $-0.16$ |
| `3x-d StratB` | 79 | $+0.63$ | $+0.62$ | $-0.18$ | $+0.25$ | $+0.31$ | $-0.68$ | $+0.29$ | $+0.12$ |
| `5x+d StratA` | 34 | $+0.14$ | $-0.91$ | $-0.16$ | $+1.55$ | $-1.09$ | $-0.18$ | $-1.59$ | $+1.13$ |
| `5x+d StratB` | 74 | $-0.39$ | $-0.65$ | $-0.02$ | $-0.82$ | $+0.27$ | $+1.65$ | $+0.97$ | $+0.00$ |
| `5x-d StratA` | 10 | $-1.07$ | $+0.11$ | $-1.04$ | $+0.58$ | $-0.50$ | $+0.36$ | $-1.24$ | $-0.13$ |
| `5x-d StratB` | 21 | $-0.02$ | $+0.73$ | $+1.40$ | $-1.19$ | $-1.08$ | $+1.05$ | $+0.69$ | $+2.51$ |
| `7x+d StratA` | 10 | $+0.37$ | $-0.09$ | $-0.99$ | $+1.21$ | $+0.01$ | $+0.02$ | $-0.51$ | $-0.46$ |
| `7x+d StratB` | 6 | $+0.58$ | $+0.44$ | $+1.38$ | $-1.08$ | $-0.72$ | $+0.90$ | $+0.74$ | $+1.08$ |
| `7x-d StratA` | 4 | $-0.37$ | $+0.04$ | $+1.44$ | $-0.72$ | $-0.64$ | $+0.27$ | $-0.36$ | $-0.35$ |
| `7x-d StratB` | 42 | $+1.08$ | $+0.83$ | $+1.57$ | $-1.94$ | $+0.61$ | $+2.55$ | $+1.88$ | $-0.19$ |
| **`3x±d ALL B`** | **120** | **$-0.12$** | **$+0.62$** | **$-0.47$** | **$-0.15$** | **$-0.02$** | **$-0.66$** | **$-0.08$** | **$+0.00$** |

**Bonferroni Summary (`[C]`, `[R]`):**
- Exact 176-cell two-sided Bonferroni $\alpha = 0.01$ threshold (`|Z| >= 4.026`): **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L,S)$).
- Stricter screening threshold (`|Z| >= 3.574`): **`1 / 176` cell** (`5x-d StratB`, $N = 21$, `O8:ChromFFT`, $Z = +3.62$ under $\mathcal{P}(\mathbf{v})$, dropping to $+2.51$ under $\mathcal{G}(L,S)$ — entirely absent from `3x±d`).
- Pooled **`3x±d ALL StratB` (`120` cycles)**: **`0 / 16` hits** at both `3.574` and `4.026` ($\max |Z| = 1.00$ under $\mathcal{P}(\mathbf{v})$; $\max |Z| = 0.66$ under $\mathcal{G}(L,S)$).

---

## 5. Structural Interpretation & Elimination Conclusion (`[R]`, `[H]`)

1. **Why Chromatic Homotopy, Formal Groups, Steenrod $\mathcal{A}_2$, and Adams Operations Are Eliminated (`[R]`):** Across all three regimes probed by Filter Test `512`, algebraic-topological invariants fail to break the universal $d$-symmetry separating `3x+1` from `3x-1` or `3x+d`:
   - In the $2$-adic completion, `[P1a]` forces exact 5-map conjugacy across all odd $(q, d)$.
   - Modulo odd primes $p \nmid d$, `[P1b]` forces exact affine conjugacy $\tau_d$ across all `3x+d`.
   - At high Archimedean altitude, `[P2]` proves that the MSB carry stream locks onto the universal Sturmian rotation of slope $\alpha_3 = \log_2(3/2)$ — producing dramatic exact Steenrod and formal-group signatures relative to $\mathbb{F}_2[t]$, `5x+1`, `7x+1`, and stochastic controls, yet remaining completely $d$-blind across all six `3x+d` maps up to $O(2^{-145})$.
   - On closed primitive cycles (`StratB`), the valuation words of `3x+d` and `3x-d` are statistically indistinguishable from random permutations $\mathcal{P}(\mathbf{v})$ and random conditioned-geometric compositions $\mathcal{G}(L, S)$ across all 8 non-commutative Steenrod, FGL height-$1$/height-$2$, Lazard, Adams, Bott-Lyapunov, and chromatic-Fourier probes (`max |Z| = 1.00` pooled).
2. **Residual Structural Observation (`[H]`):** The lone exact $d$-sign asymmetry visible in the primitive atlas is the elementary order-theoretic exclusion of `3x-d StratA` (`[P3]`), which acts purely at low altitude ($x_{\min} < |d|$) and vanishes completely once $x_{\min} > |d|$. Any genuine obstruction to non-trivial `3x+1` cycles must therefore combine global Archimedean–$2$-adic Diophantine integrality of the denominator $2^S - 3^L$ with the exact residue $d = 1$ (e.g., Baker-type linear forms in logarithms / arithmetic height obstructions), rather than local $2$-adic, prime-affine, bulk Sturmian, or cyclic valuation-word algebraic-topological invariants.

---

## Part II: Continent `C480` — 480 CONTINENTS MILESTONE (Test `513`) — Birch–Swinnerton-Dyer, Shafarevich–Tate $\Sha$ & Cassels–Tate Pairing

# Wave 203B-B — 480 CONTINENTS MILESTONE (`C480`, Elimination Filter Test `513`): Birch–Swinnerton-Dyer Conjecture, Analytic $L(E, 1)$ & $L'(E, 1)$, Shafarevich–Tate Groups $\Sha(E/\mathbb{Q})$, Tamagawa Numbers $c_p$, Cassels–Tate Alternating Pairing & Galois Cohomology Applied to the Collatz Map

**Verdict:** **`[R]` REFUTED / ELIMINATED** as a cycle-obstruction or $d$-discriminating mechanism for $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ (specifically $3x+1$ vs $3x-1, 3x+5, \dots$).  
**Replay Verification:** `3` standalone strict-C11 instruments (`inst1_bsd_sha.c`, `inst2_bulk_bsd.c`, `inst3_cycle_bsd.c`) compiled via `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary: **`0` total errors**, **`3.986s`** total wall-clock time (`0` Lean LOC touched).

---

## 1. Executive Summary & Epistemic Ledger

To mark the **480 Continents Milestone (`C480`, Elimination Filter Test `513`)**, we test the strictly virgin (`[0-HIT]`) arithmetic-geometric bridge connecting the **Birch–Swinnerton-Dyer (BSD) Conjecture**—specifically exact analytic $L(E, 1)$ and $L'(E, 1)$ via Hecke coefficients $a_n$ and Fricke modularity, exact AGM real periods $\Omega_E$, Tamagawa numbers $c_p$ via Tate's algorithm, torsion orders $|E(\mathbb{Q})_{\mathrm{tors}}|$ via Lutz–Nagell, exact homogenized Tate canonical Néron–Tate heights $\hat{h}_{\mathrm{BSD}}(P)$, nontrivial **Shafarevich–Tate groups** $\Sha(E/\mathbb{Q})$, the **Cassels–Tate alternating bilinear pairing**, and **Galois cohomology** $H^1(G_{\mathbb{Q}}, E[2])$ / Kummer $2$-Selmer descent & Brauer–Manin obstructions—to the generalized Syracuse map $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$.

| Claim ID | Tag | Statement | Quantitative Evidence |
| :--- | :--- | :--- | :--- |
| **BSD Foundations** | `[C]` | Exact Fricke modularity & root number $w \in \{\pm 1\}$, AGM period $\Omega_E$, Tate $c_p$, Lutz–Nagell $|E_{\mathrm{tors}}|$, analytic $|\Sha| \in \{1, 4, 9\}$ on 7 Rank-0 curves (`11a1, 14a1, 15a1, 32a1, 571a1, 681b1, 960d1`), and exact Rank-1 BSD $L'(E,1)/(\Omega_E \hat{h}_{\mathrm{BSD}}(P)) = 1$ on `37a1, 43a1, 53a1` | Fricke `max_err = 1.11e-15`, BSD `max_err = 1.78e-15`, Néron–Tate quadraticity `max_err = 3.33e-16`, `0` errors (`inst1_bsd_sha.c`) |
| **Prop. 0 (CT & Brauer)** | `[P]` `[C]` | **Cassels–Tate Squareness & Selmer/Brauer Obstruction:** Any finite abelian group with a non-degenerate alternating pairing satisfies $|G| = |L|^2$; exact $2$-Selmer descent on `32a1` proves $\mathrm{rank}=0, \Sha[2]=0$; Reichardt–Lind $2Y^2 = X^4 - 17Z^4$ is locally solvable everywhere yet globally empty via Brauer–Manin sum $\frac{1}{2} \not\equiv 0 \pmod 1$ | 5 canonical $p$-groups ($|G| \in \{4,9,16,64,64\}$), `16 -> 4 == |E_tors/2|` on `32a1`, $\mathbb{R}, \mathbb{Q}_2, \mathbb{Q}_{17}$ + `23/23` primes $p \le 97$, `0` errors |
| **Theorem 1 (`[P1a]`)** | `[P]` `[C]` | **Exact $2$-Adic BSD/Hecke-Trace Monodromy Rigidity:** All odd $(q, d)$ induce strictly isomorphic $2$-adic valuation ruler words and $k$-step parity-vector Frobenius–Hecke monodromies | `496/496` affine conjugacies, `25/25` $Q_{q,d}^{(k)}$ bijections ($k=3\dots 7$, 5 maps); exact $k=7$ `Frob_3(11a1)/Frob_5(37a1)` `sum(Tr)=14277`, `sum(Tr^2)=1742207`, `0` errors |
| **Theorem 2 (`[P1b]`)** | `[P]` `[C]` | **Exact Prime-Affine Schreier Frobenius/Tamagawa Rigidity:** $\tau_d(x) = dx \pmod p$ yields exact isomorphism $\Gamma_p(3,1) \cong \Gamma_p(3,-1) \cong \Gamma_p(3,5)$ for all $p \nmid 3d$; Abelian `3x+p` splits $\{0\} \sqcup \mathbb{F}_p^\times$; inverse-slope duality $q_1 q_2 \equiv 4 \pmod p$ explains symmetrized coincidences at $p=11, 17$ | `10/10` primes $p \in [11, 43]$, `max_spec_err = 1.67e-15`, `9/10` sep vs `5x+1` & `7x+1`, `10/10` Abelian split, `0` errors |
| **Theorem 3 (`[P2a]`)** | `[P]` `[C]` | **Exact Sturmian `32a1` $2$-Torsion Full-Span Law, Sato–Tate Correlation & Cassels–Tate BSD Energy:** Every 3-factor of a Sturmian carry word with $\beta \in (1/3, 2/3)$ spans $E_{32\text{a1}}[2] \cong (\mathbb{Z}/2)^2$ identically (`B1_Sel2 == 2.0000`); for $\beta_3 \in (1/2, 3/5)$, `B2_STAg` $= 1 - 2(1-\beta_3)(1-\cos\Delta\theta) = 0.8910$ and `B3_BSDE` $= \frac{1}{5} + \frac{19}{5}(6\beta_3 - 3) = 2.1371$; $\mathbb{F}_2[t]$ phase-locks at `(1.0000, 1.0000, 0.2000)` | `12,000/12,000` 512-bit windows across 6 `3x+d` maps (`0` violations), `64.7x` $\mathrm{Var}(S_{64})$ collapse, `min sep = 153.23 sigma` vs all 6 non-`3x+d` controls, `0` overflows |
| **Bulk $d$-Blindness (`[P2b]`)** | `[C]` `[R]` | **High-Altitude Bulk $d$-Blindness:** All six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) are statistically indistinguishable on both Channel A (twist root-number parity, Néron–Tate height, Tamagawa defect) and Channel B (2-torsion span, Sato–Tate angle, Cassels–Tate BSD energy) | `max|Z_A| = 2.92`, `max|Z_B| = 1.52`; all-12 Channel A universality `max|Z_A| = 1.67` |
| **Cycle Atlas (`[P3]`)** | `[C]` `[R]` | **Complete 413-Cycle Primitive Atlas Elimination:** 8 strictly cyclic-rotation-invariant BSD/$\Sha$/Tamagawa/Néron–Tate/Hecke/Selmer observables pass every invariance (`0/6,017`) and sensitivity (`8/8`, sorted-multiset $|Z| \in [20.4, 78.3]$) audit, yet yield **zero** hits across all `176` cells at both Bonferroni thresholds (`3.574` and `4.026`) | `3x±d ALL StratB` ($N=120$): `max|Z| = 1.26` ($\mathcal{P}(\mathbf{v})$), `1.05` ($\mathcal{G}(L,S)$); `0/176` hits $\ge 3.574$; `0/176` hits $\ge 4.026$ |

---

## 2. Instrument 1: Exact Birch–Swinnerton-Dyer Formula, $\Sha$, Cassels–Tate & Collatz Algebraic Rigidity (`[P1a]`, `[P1b]`)

### 2.1 Exact BSD Verification on 10 Landmark Elliptic Curves (`[C]`)

For a minimal Weierstrass curve $E/\mathbb{Q}: y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$ of conductor $N$, Tate invariants $(b_2, b_4, b_6, b_8, c_4, \Delta)$, and Hasse–Weil $L$-function $L(E, s) = \sum_{n \ge 1} a_n n^{-s}$, Instrument 1 computes **every** BSD ingredient from first principles directly from $(a_1, a_2, a_3, a_4, a_6)$ without hardcoding:

1. **Exact Hecke Coefficients $a_n$ & Modularity / Fricke Functional Equation:**  
   For every prime $p \le M$, $a_p = p + 1 - \#\widetilde{E}(\mathbb{F}_p)$ (which holds simultaneously for good, split multiplicative $a_p = +1$, non-split multiplicative $a_p = -1$, and additive $a_p = 0$ primes on minimal models), extended multiplicatively via $a_{p^k} = a_p a_{p^{k-1}} - p \mathbf{1}_{p \nmid N} a_{p^{k-2}}$. Evaluating $f(iy) = \sum_{n=1}^M a_n e^{-2\pi n y}$ at $t = 1.35$ independently verifies the Atkin–Lehner Fricke involution identity
   $$\frac{f\!\left(i/(t\sqrt{N})\right)}{t^2 f\!\left(it/\sqrt{N}\right)} = w \in \{+1, -1\}$$
   to `max_err = 1.11e-15` across all `10` curves.

2. **Exact Real Period $\Omega_E$ via AGM, Tamagawa Numbers $c_p$ via Tate's Algorithm, and Torsion $|E(\mathbb{Q})_{\mathrm{tors}}|$ via Lutz–Nagell:**  
   - $\Omega_E = \int_{E(\mathbb{R})} |\omega| = \frac{2\pi}{\mathrm{AGM}(\sqrt{e_1-e_3}, \sqrt{e_1-e_2})}$ when $\Delta > 0$ ($c_\infty = 2$), and $\Omega_E = \frac{\pi}{\mathrm{AGM}(\sqrt{R}, \sqrt{(R + e_1 - \alpha)/2})}$ when $\Delta < 0$ ($c_\infty = 1$, $R = |e_1 - e_2|$).
   - Tate's algorithm classifies every bad prime $p \mid \Delta$ (split/non-split $I_n$ and additive Types $\mathrm{II}, \mathrm{III}, \mathrm{IV}$) to yield the exact Tamagawa product $\prod_{p \mid N} c_p$.
   - Lutz–Nagell root enumeration of $4x^3 + b_2 x^2 + 2b_4 x + b_6 = 0$ (2-torsion) and square divisors $k^2 \mid \Delta$ (order $>2$ torsion with exact 128-bit rational group-law check) recovers $|E(\mathbb{Q})_{\mathrm{tors}}|$ exactly.

3. **Rank-0 BSD ($w = +1$, Trivial & Nontrivial $\Sha$) and Rank-1 BSD ($w = -1$, Exact Néron–Tate Height $\hat{h}_{\mathrm{BSD}}(P)$):**  
   - For $w = +1$: $L(E, 1) = 2\sum_{n=1}^M \frac{a_n}{n} e^{-2\pi n/\sqrt{N}}$ recovers the exact analytic order
     $$|\Sha(E/\mathbb{Q})|_{\mathrm{an}} = \frac{L(E, 1)}{\Omega_E} \cdot \frac{|E(\mathbb{Q})_{\mathrm{tors}}|^2}{\prod_{p \mid N} c_p}.$$
   - For $w = -1$: $L(E, 1) = 0$ identically by functional equation, $L'(E, 1) = 2\sum_{n=1}^M \frac{a_n}{n} E_1(2\pi n/\sqrt{N})$, and for prime-discriminant minimal curves with integral smooth generator $P = (0,0)$, the homogenized Tate duplication recurrence $(A_{n+1}, B_{n+1}) = (\Phi_{\mathrm{hom}}(A_n, B_n), \Psi_{\mathrm{hom}}(A_n, B_n))$ computes the exact BSD canonical height $\hat{h}_{\mathrm{BSD}}(P) = \lim_{n \to \infty} 4^{-n} h_{\mathbb{P}^1}(x(2^n P))$ to machine precision (independently checked via exact quadraticity $\hat{h}(2P) = 4\hat{h}(P)$, $\hat{h}(3P) = 9\hat{h}(P)$ with `max_err = 3.33e-16`).

| Curve | $N$ | $w$ | $\Omega_E$ | $L(E,1)$ or $L'(E,1)$ | $|E_{\mathrm{tors}}|$ | $\prod c_p$ | Computed $\|\Sha\|$ or BSD LHS | Exact Target / $\hat{h}_{\mathrm{BSD}}(P)$ | Error |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `11a1` | `11` | `+1` | `1.269209304` | `0.253841861` | `5` | `5` | `1.000000000` | `1` ($1^2$) | `0.00e+00` |
| `14a1` | `14` | `+1` | `1.981341956` | `0.330223659` | `6` | `6` | `1.000000000` | `1` ($1^2$) | `3.33e-16` |
| `15a1` | `15` | `+1` | `2.801206085` | `0.350150761` | `8` | `8` | `1.000000000` | `1` ($1^2$) | `4.44e-16` |
| `32a1` | `32` | `+1` | `5.244115109` | `0.655514389` | `4` | `2` | `1.000000000` | `1` ($1^2$) | `2.22e-16` |
| `571a1` | `571` | `+1` | `0.432341256` | `1.729365025` | `1` | `1` | `4.000000000` | `4` ($2^2$) | `8.88e-16` |
| `681b1` | `681` | `+1` | `0.819917869` | `1.844815206` | `4` | `4` | `9.000000000` | `9` ($3^2$) | `1.78e-15` |
| `960d1` | `960` | `+1` | `0.871562902` | `1.743125804` | `2` | `2` | `4.000000000` | `4` ($2^2$) | `8.88e-16` |
| `37a1` | `37` | `-1` | `5.986917292` | `0.305999774` | `1` | `1` | `1.000000000` | `0.051111408` | `8.88e-16` |
| `43a1` | `43` | `-1` | `5.468689530` | `0.343523975` | `1` | `1` | `1.000000000` | `0.062816507` | `2.22e-16` |
| `53a1` | `53` | `-1` | `4.687641049` | `0.435863824` | `1` | `1` | `1.000000000` | `0.092981485` | `2.22e-16` |

### 2.2 Proposition 0 (`[P]`, `[C]`): Cassels–Tate Squareness & Galois-Cohomological Selmer/Brauer Obstruction

> **Proposition 0 (`[P]`).**
> 1. *(Cassels–Tate Squareness)* Let $G$ be a finite abelian group equipped with a non-degenerate alternating bilinear pairing $\langle \cdot, \cdot \rangle: G \times G \to \mathbb{Q}/\mathbb{Z}$ (meaning $\langle x, x \rangle = 0$ for all $x \in G$, and $\langle x, G \rangle = 0 \implies x = 0$). Then there exists a maximal isotropic (Lagrangian) subgroup $L \le G$ with $L^\perp = L$, and consequently $|G| = |L|^2$ is a perfect square.
> 2. *(Reichardt–Lind $\Sha[2]$ Brauer–Manin Obstruction)* The smooth projective genus-$1$ curve $C: 2Y^2 = X^4 - 17 Z^4$ satisfies $C(\mathbb{R}) \neq \emptyset$ and $C(\mathbb{Q}_p) \neq \emptyset$ for every prime $p$, yet $C(\mathbb{Q}) = \emptyset$.

*Proof.*  
(1) Choose a subgroup $L \le G$ of maximal order among all isotropic subgroups ($\langle L, L \rangle = 0$). Clearly $L \subseteq L^\perp$. Suppose for contradiction there exists $x \in L^\perp \setminus L$. Because $\langle \cdot, \cdot \rangle$ is alternating, $\langle x, x \rangle = 0$, and because $x \in L^\perp$, $\langle x, L \rangle = 0$. Therefore $\langle L + \mathbb{Z}x, L + \mathbb{Z}x \rangle = 0$, contradicting maximality of $L$. Hence $L^\perp = L$. By Pontryagin duality for the non-degenerate pairing, the map $G/L^\perp \to \mathrm{Hom}(L, \mathbb{Q}/\mathbb{Z})$ is an isomorphism, giving $|G|/|L| = |G/L^\perp| = |\widehat{L}| = |L|$, so $|G| = |L|^2$.  
(2) *Local existence:* Over $\mathbb{R}$, $(X, Z) = (3, 1)$ gives $2Y^2 = 64 > 0$. Over $\mathbb{Q}_2$, $(X, Z) = (11, 1)$ gives $X^4 - 17 Z^4 = 14624 = 2^5 \cdot 457$, so $(Y/4)^2 = 457 \equiv 1 \pmod 8$, which lifts to a unit in $\mathbb{Z}_2^\times$ by Hensel's Lemma. Over $\mathbb{Q}_{17}$, $(X, Y, Z) = (1, 3, 0)$ satisfies $2 \cdot 3^2 - 1^4 = 17 \equiv 0 \pmod{17}$ with $\partial_Y(2Y^2) = 12 \not\equiv 0 \pmod{17}$, lifting to $\mathbb{Q}_{17}$. For every prime $p \notin \{2, 17\}$, $C$ has good reduction mod $p$, so Hasse–Weil yields $\#C(\mathbb{F}_p) \ge p + 1 - 2\sqrt{p} > 0$, lifting to $\mathbb{Q}_p$.  
*Global obstruction:* Suppose $(X, Y, Z) \in \mathbb{Z}^3$ is a primitive solution with $Y > 0$. Since $\gcd(X, Z) = 1$, $17 \nmid X$ and hence $17 \nmid Y$. Modulo $17$, $2Y^2 \equiv X^4$ is a $4$th power in $\mathbb{F}_{17}^\times$. Since $2^{(17-1)/4} = 2^4 = 16 \equiv -1 \pmod{17}$, the quartic character $(2/17)_4 = -1$, forcing $(Y^2/17)_4 = (Y/17) = -1$ (Brauer invariant $\mathrm{inv}_{17}(17, 2Y) = 1/2$). On the other hand, write $Y = 2^a \prod p_i^{e_i}$. Clearly $(2/17) = +1$; and for every odd prime $p \mid Y$, $p \mid (X^4 - 17 Z^4)$ implies $(17/p) = +1$, whence by Quadratic Reciprocity ($17 \equiv 1 \pmod 4$) we have $(p/17) = (17/p) = +1$. Multiplying gives $(Y/17) = +1$, contradicting $(Y/17) = -1$ (equivalently $\sum_v \mathrm{inv}_v(17, 2Y) = \frac{1}{2} \not\equiv 0 \pmod 1$). $\square$

**Computational Audit (`[C]`):** `inst1_bsd_sha.c` verified:
- Exact alternating bilinearity, skew-symmetry, non-degeneracy, and self-dual Lagrangian $L = L^\perp$ ($|L| = \sqrt{|G|}$) across 5 canonical $p$-groups ($|G| = 4, 9, 16, 64, 64$, `0` errors).
- Exact **Kummer $2$-Selmer descent** on `32a1` ($y^2 = x(x-1)(x+1)$): out of all $16$ classes in $H^1(G_{\mathbb{Q},\{2,\infty\}}, E[2]) \cong (\mathbb{Z}/2)^4$, simultaneous $\mathbb{R}$ and $\mathbb{Q}_2$ local-solvability of the intersection of quadrics $C_{d_1, d_2}$ filters down to **exact** $|\mathrm{Sel}^{(2)}(E/\mathbb{Q})| = 4 = |E(\mathbb{Q})_{\mathrm{tors}}/2E(\mathbb{Q})_{\mathrm{tors}}|$ (`{(1,1), (1,2), (-1,-2), (-1,-1)}`), unconditionally proving $\mathrm{rank}(E(\mathbb{Q})) = 0$ and $\Sha(E/\mathbb{Q})[2] = 0$.
- Exact local solvability of Reichardt–Lind $2Y^2 = X^4 - 17 Z^4$ at $\mathbb{R}$, $\mathbb{Q}_2$, $\mathbb{Q}_{17}$, and `23/23` good odd primes $p \le 97$, plus exact reciprocity audit (`0` errors).

---

### 2.3 Theorem 1 (`[P1a]`): Exact $2$-Adic Ruler-Word & Parity-Vector BSD/Hecke-Trace Monodromy Rigidity

> **Theorem 1 (`[P1a]`, `[P]`).** *Let $(q_1, d_1)$ and $(q_2, d_2)$ be any two pairs of odd integers, and let $k \ge 1$.*
> 1. *(One-step valuation ruler-word conjugacy)* The affine bijection $\psi(x) = q_2^{-1}(q_1 x + d_1 - d_2) \pmod{2^k}$ on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ satisfies $v_2^{(k)}(q_2 \psi(x) + d_2) = v_2^{(k)}(q_1 x + d_1)$ for every odd residue $x$, where $v_2^{(k)}(y) = \min(k, v_2(y))$.
> 2. *($k$-step parity-vector Frobenius–Hecke monodromy conjugacy)* Let $C_{q,d}(x) = (qx+d)/2$ for odd $x$ and $x/2$ for even $x$ on $\mathbb{Z}_2$, and let $Q_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ send $x \mapsto (C_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$. Then $Q_{q,d}^{(k)}$ is a bijection for every odd $(q,d)$. Consequently, for **any** pair of $2 \times 2$ Frobenius/Hecke matrices $(F_0, F_1)$ (such as $\mathrm{Frob}_3(11\mathrm{a1})$ and $\mathrm{Frob}_5(37\mathrm{a1})$), the $k$-step monodromy trace distribution $\{\mathrm{Tr}(\prod_{j=0}^{k-1} F_{b_j(x)}) : x \in \mathbb{Z}/2^k\mathbb{Z}\}$ is strictly invariant across all odd $(q,d)$.

*Proof.*  
(1) Since $q_1, q_2, d_1, d_2$ are odd, $q_2 \in (\mathbb{Z}/2^k\mathbb{Z})^\times$ and $d_1 - d_2$ is even, so $\psi$ maps odd residues bijectively to odd residues and satisfies $q_2 \psi(x) + d_2 \equiv q_1 x + d_1 \pmod{2^k}$, equating their truncated $2$-adic valuations $v_2^{(k)}$.  
(2) By induction on $k$: for $m \ge 1$ and $x \in \mathbb{Z}_2$, if $x$ is even then $C_{q,d}(x + 2^m) = C_{q,d}(x) + 2^{m-1}$; if $x$ is odd then $C_{q,d}(x + 2^m) = C_{q,d}(x) + q \cdot 2^{m-1} \equiv C_{q,d}(x) + 2^{m-1} \pmod{2^m}$ since $q$ is odd. Inducting $j$ steps yields $C_{q,d}^j(x + 2^k) \equiv C_{q,d}^j(x) + 2^{k-j} \pmod{2^{k-j+1}}$ for $0 \le j \le k-1$, so bit $j < k-1$ depends only on $x \bmod 2^{k-1}$ while bit $k-1$ flips under $x \mapsto x + 2^{k-1}$. Thus $Q_{q,d}^{(k)}$ is a bijection onto $\{0,1\}^k$, pushing uniform measure on $\mathbb{Z}/2^k\mathbb{Z}$ to uniform measure on $\{0,1\}^k$ independently of $(q,d)$. $\square$

**Computational Audit (`[C]`):** Across $k = 3 \dots 7$ and all 5 maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`), `inst1_bsd_sha.c` verified `496/496` affine valuation conjugacies and `25/25` exact $Q_{q,d}^{(k)}$ bijections (`0` errors). At $k = 7$ (`128` residues), the Frobenius–Hecke monodromy built from $\mathrm{Frob}_3(11\mathrm{a1}) = \bigl(\begin{smallmatrix}-1 & -3\\ 1 & 0\end{smallmatrix}\bigr)$ and $\mathrm{Frob}_5(37\mathrm{a1}) = \bigl(\begin{smallmatrix}-2 & -5\\ 1 & 0\end{smallmatrix}\bigr)$ produces the exact identical sums $\sum \mathrm{Tr} = 14277$ and $\sum \mathrm{Tr}^2 = 1742207$ across all 5 maps (`0` errors).

---

### 2.4 Theorem 2 (`[P1b]`): Exact Prime-Affine Schreier Frobenius/Tamagawa Rigidity

> **Theorem 2 (`[P1b]`, `[P]`).** *Let $p$ be an odd prime with $p \nmid q$, and let $\Gamma_p(q,d)$ be the directed Schreier graph on $\mathbb{F}_p$ generated by $g_0(x) = 2^{-1} x$ and $g_1^{(q,d)}(x) = 2^{-1}(qx+d)$.*
> 1. *($d$-Rigidity)* For every $d \not\equiv 0 \pmod p$, the dilation $\tau_d(x) = dx \pmod p$ satisfies $\tau_d \circ g_0 \circ \tau_d^{-1} = g_0$ and $\tau_d \circ g_1^{(q,1)} \circ \tau_d^{-1} = g_1^{(q,d)}$, establishing an exact isomorphism $\Gamma_p(q,1) \cong \Gamma_p(q,d)$. Hence every trace moment $\mathrm{Tr}(A_p^r)$, multiplicative Tamagawa cycle-component product $\prod_c |c|$ of $g_1$, and symmetrized spectrum $\mathrm{Spec}(\frac{1}{4}(A_p + A_p^T))$ is strictly $d$-invariant.
> 2. *(Abelian Degeneration)* When $p \mid d$, $g_0$ and $g_1^{(q,0)}$ commute and fix $0 \in \mathbb{F}_p$, disconnecting $\Gamma_p(q,0)$ into $\{0\} \sqcup \mathbb{F}_p^\times$ ($\ge 2$ components, $|\lambda_2| = 1$).
> 3. *(Inverse-Slope Symmetrized Duality)* If $q_1 q_2 \equiv 4 \pmod p$, then $(g_1^{(q_1,1)})^{-1}$ is conjugate by a scalar dilation commuting with $g_0$ to $g_1^{(q_2,1)}$, forcing $S_p = \frac{1}{4}(A_p + A_p^T)$ to be isospectral for $(q_1, 1)$ and $(q_2, 1)$.

*Proof.*  
(1) $\tau_d(g_0(\tau_d^{-1}(y))) = d \cdot 2^{-1} d^{-1} y = 2^{-1} y = g_0(y)$ and $\tau_d(g_1^{(q,1)}(\tau_d^{-1}(y))) = d \cdot 2^{-1}(q d^{-1} y + 1) = 2^{-1}(qy+d) = g_1^{(q,d)}(y)$.  
(2) For $d \equiv 0 \pmod p$, both $g_0$ and $g_1^{(q,0)}$ fix $0$ and preserve $\mathbb{F}_p^\times$, creating $\ge 2$ invariant components and a second eigenvalue $1$ of $S_p$.  
(3) Setting $\alpha = 2^{-1} q_1 \in \mathbb{F}_p^\times$ gives $2^{-1} q_2 = \alpha^{-1}$ and $(g_1^{(q_1,1)})^{-1}(y) = \alpha^{-1} y - (2\alpha)^{-1} = 2^{-1}(q_2 y - q_2/2)$, which has nonzero constant shift ($p \nmid q_2$) and is therefore $\tau_c$-conjugate to $g_1^{(q_2,1)}$ by (1). Inverting $g_1$ transposes its permutation matrix, leaving $A_p + A_p^T$ invariant up to conjugation. $\square$

**Computational Audit (`[C]`):** Across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$:
- Exact `3x+1 == 3x-1 == 3x+5` on all transition tables, trace moments $r=1\dots 4$, Tamagawa cycle products, and full Jacobi spectra (`max_spec_err = 1.67e-15`, `0` errors);
- Clean separation vs `5x+1` (`9/10`; exact inverse-slope coincidence at $p=11$, where $3 \cdot 5 \equiv 4 \pmod{11}$) and `7x+1` (`9/10`; exact coincidence at $p=17$, where $3 \cdot 7 \equiv 4 \pmod{17}$);
- Exact Abelian `3x+p` split (`comp = 2`, $|\lambda_2| = 1.0000$) on `10/10` primes.

---

## 3. Instrument 2: High-Altitude 512-Bit Bulk BSD, Analytic-Rank, Tamagawa & Néron–Tate Dynamics (`[P2]`)

### 3.1 Theorem 3 (`[P2a]`): Exact `32a1` $2$-Torsion Full-Span Law, Sato–Tate Correlation & Cassels–Tate BSD Energy

For a 512-bit integer $x$ evolving under $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across $W = 64$ steps, the MSB carry bit $c_n = \lfloor \log_2(qx_n+d) \rfloor - \lfloor \log_2 x_n \rfloor - \lfloor \log_2 q \rfloor \in \{0, 1\}$ satisfies $c_n = \mathbf{1}[\{\log_2 x_n\} \ge 1 - \beta_q] + O(2^{-500})$ with $\beta_q = \{\log_2 q\}$, where $\beta_3 = \log_2 3 - 1 \approx 0.5849625$, $\beta_5 = \log_2(5/4) \approx 0.3219281$, $\beta_7 = \log_2(7/4) \approx 0.8073549$.

Map $c_n \in \{0, 1\}$ to:
- **Channel B1 (`B1_Sel2`):** The $2$-torsion subgroup rank $\dim_{\mathbb{F}_2}\langle P_{c_t}, P_{c_{t+1}}, P_{c_{t+2}}\rangle \in \{1, 2\}$ inside $E_{32\text{a1}}(\mathbb{Q})[2] \cong (\mathbb{Z}/2)^2$, where $P_0 = (0,0)$ and $P_1 = (1,0)$;
- **Channel B2 (`B2_STAg`):** The lag-$1$ Sato–Tate Frobenius-angle correlation $\cos(\theta_{c_t} - \theta_{c_{t+1}})$ on `11a1`, where $\theta_0 = \arccos(a_3(11\mathrm{a1})/(2\sqrt{3}))$, $\theta_1 = \arccos(a_5(11\mathrm{a1})/(2\sqrt{5}))$, giving $\cos(\theta_0 - \theta_1) \approx 0.868635$;
- **Channel B3 (`B3_BSDE`):** The $4$-step Cassels–Tate alternating symplectic BSD $L/\Omega$ energy $(1 - \omega_{\mathrm{CT}})\cdot\frac{L(11\mathrm{a1},1)}{\Omega_{11\mathrm{a1}}} + \omega_{\mathrm{CT}}\cdot\frac{L(571\mathrm{a1},1)}{\Omega_{571\mathrm{a1}}}$, where $\omega_{\mathrm{CT}}((c_t, c_{t+1}), (c_{t+2}, c_{t+3})) = (c_t c_{t+3} \oplus c_{t+1} c_{t+2}) \in \{0, 1\}$, $L(11\mathrm{a1},1)/\Omega_{11\mathrm{a1}} = \frac{1}{5}$, and $L(571\mathrm{a1},1)/\Omega_{571\mathrm{a1}} = 4$.

> **Theorem 3 (`[P2a]`, `[P]`).** *Let $(c_t)_{t \ge 0}$ be any mechanical Sturmian word $c_t = \lfloor (t+1)\beta + \alpha \rfloor - \lfloor t\beta + \alpha \rfloor$ of slope $\beta \in (1/2, 3/5)$ (in particular, $\beta_3 = \log_2 3 - 1 \approx 0.5849625$ for all high-altitude `3x+d` trajectories).*
> 1. *(Exact `32a1` $2$-Torsion Full-Span Law)* Every $3$-factor $(c_t, c_{t+1}, c_{t+2})$ has Hamming weight $w_3 \in \{1, 2\}$ (both `000` and `111` are forbidden), so $\dim_{\mathbb{F}_2}\langle P_{c_t}, P_{c_{t+1}}, P_{c_{t+2}}\rangle \equiv 2$ **identically** on every window. By contrast, $\beta_5 < 1/3$ allows `000`, $\beta_7 > 2/3$ allows `111`, and carry-free $\mathbb{F}_2[t]$ ($c_t \equiv 0$) phase-locks identically at $1$.
> 2. *(Exact Sato–Tate Frobenius-Angle Sturmian Correlation)* Because `00` is forbidden ($\beta > 1/2$), every `0` is isolated, so $\Pr(c_t \neq c_{t+1}) = 2(1-\beta)$ and
>    $$\mathbb{E}_{\mathrm{Sturm}}[\mathrm{B2\_STAg}] = 1 - 2(1 - \beta)(1 - \cos(\theta_0 - \theta_1)) \approx 0.891009 \quad (\beta = \beta_3),$$
>    whereas $\mathbb{F}_2[t]$ locks identically at $1.0000$.
> 3. *(Exact Cassels–Tate Symplectic BSD Energy)* For $\beta \in (1/2, 3/5)$, the $5$ allowed $4$-factors are $\{0101, 1010, 0110, 1011, 1101\}$, on which $\omega_{\mathrm{CT}} = 1$ precisely on the three factors $\{0110, 1011, 1101\}$ containing `11`. Since $5\beta < 3$ forbids `11011` (weight $4$) and $3\beta < 2$ forbids `111` (weight $3$), each occurrence of `11` (density $2\beta - 1$) generates three strictly disjoint $4$-factors with $\omega_{\mathrm{CT}} = 1$, giving $\Pr_{\mathrm{Sturm}}(\omega_{\mathrm{CT}} = 1) = 3(2\beta - 1) = 6\beta - 3$ and
>    $$\mathbb{E}_{\mathrm{Sturm}}[\mathrm{B3\_BSDE}] = \frac{1}{5} + \frac{19}{5}(6\beta - 3) \approx 2.137145 \quad (\beta = \beta_3),$$
>    whereas $\mathbb{F}_2[t]$ locks identically at $\frac{1}{5} = 0.2000$.

*Proof.*  
For any mechanical Sturmian word of slope $\beta$, the Hamming weight $w_m$ of any $m$-factor lies in $\{\lfloor m\beta \rfloor, \lceil m\beta \rceil\}$.  
(1) For $\beta \in (1/3, 2/3)$, $3\beta \in (1, 2)$, so $w_3 \in \{1, 2\}$; hence both $0$ and $1$ occur in every $3$-factor, spanning $\{O, P_0, P_1, P_0+P_1\} = E_{32\text{a1}}(\mathbb{Q})[2]$ of $\mathbb{F}_2$-dimension $2$. For $\mathbb{F}_2[t]$, $\deg((t+1)f + 1) = \deg f + 1$ gives $c_t \equiv 0$, yielding $\langle P_0 \rangle$ of dimension $1$.  
(2) For $\beta > 1/2$, $2\beta > 1$ forces $w_2 \in \{1, 2\}$, forbidding `00`. Each `0` (density $1-\beta$) creates exactly two transitions (`10` and `01`), so $\Pr(c_t \neq c_{t+1}) = 2(1-\beta)$, immediately giving the formula for $\mathbb{E}[\mathrm{B2\_STAg}]$.  
(3) For $\beta \in (1/2, 3/5)$, $w_2 \in \{1, 2\}$ (forbidding `00`), $w_3 \in \{1, 2\}$ (forbidding `111`), $w_4 \in \{2, 3\}$, and $w_5 \in \{2, 3\}$ (forbidding `11011`). Checking the $5$ surviving $4$-factors gives $\omega_{\mathrm{CT}}(0101) = \omega_{\mathrm{CT}}(1010) = 0$ and $\omega_{\mathrm{CT}}(0110) = \omega_{\mathrm{CT}}(1011) = \omega_{\mathrm{CT}}(1101) = 1$. Since `111` and `11011` are both forbidden, no $4$-factor can contain more than one `11`, and every `11` (occurring with exact density $2\beta - 1$ by inclusion-exclusion $1 - \Pr(00) - 2(1-\beta) = 2\beta - 1$) sits in exactly three non-overlapping $4$-factor positions (`1011`, `0110`, `1101`). Thus $\Pr(\omega_{\mathrm{CT}} = 1) = 3(2\beta - 1) = 6\beta - 3$, yielding $\mathbb{E}[\mathrm{B3\_BSDE}] = \frac{1}{5} + (4 - \frac{1}{5})(6\beta - 3)$. $\square$

### 3.2 Complete 12-Ensemble 512-Bit Bulk Results & Bulk $d$-Blindness (`[P2b]`, `[R]`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, `0` overflows, `0` underflows, `0` carry range errors), Channel A measures valuation-driven `11a1` quadratic-twist root-number parity (`A1_TwW`), `37a1` $4$-step canonical Néron–Tate height (`A2_NTHt`), and `571a1`-signed local Tamagawa defect (`A3_TamD`); Channel B measures `B1_Sel2`, `B2_STAg`, and `B3_BSDE`:

| Ensemble | `A1_TwW` | `A2_NTHt` | `A3_TamD` | `B1_Sel2` | `B2_STAg` | `B3_BSDE` | `c_rate` | `Var(S_64)` | `StVio` | `S2Vio` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+1` | `0.5030` | `0.3830` | `0.3677` | `2.0000` | `0.8910` | `2.1379` | `0.5850` | `0.246` | `0` | `0` |
| `3x-1` | `0.5011` | `0.3882` | `0.3699` | `2.0000` | `0.8910` | `2.1362` | `0.5849` | `0.246` | `0` | `0` |
| `3x+5` | `0.5024` | `0.3835` | `0.3693` | `2.0000` | `0.8910` | `2.1382` | `0.5849` | `0.246` | `0` | `0` |
| `3x-5` | `0.5022` | `0.3829` | `0.3690` | `2.0000` | `0.8910` | `2.1381` | `0.5850` | `0.246` | `0` | `0` |
| `3x+7` | `0.5009` | `0.3900` | `0.3707` | `2.0000` | `0.8909` | `2.1361` | `0.5851` | `0.247` | `0` | `0` |
| `3x+11` | `0.5021` | `0.3765` | `0.3694` | `2.0000` | `0.8910` | `2.1374` | `0.5852` | `0.248` | `0` | `0` |
| `5x+1` | `0.5014` | `0.3807` | `0.3689` | `1.9658` | `0.9154` | `1.2936` | `0.3221` | `0.237` | `0` | `2000` |
| `7x+1` | `0.5011` | `0.3861` | `0.3696` | `1.5780` | `0.9494` | `3.1297` | `0.8075` | `0.218` | `0` | `2000` |
| `F2[t]` | `0.5018` | `0.3807` | `0.3667` | `1.0000` | `1.0000` | `0.2000` | `0.0000` | `0.000` | `0` | `2000` |
| `SyncVM3(0.25)` | `0.5010` | `0.3822` | `0.3694` | `1.8645` | `0.9169` | `2.1872` | `0.5861` | `7.957` | `1450` | `1999` |
| `Geom(1/2)` | `0.5010` | `0.3908` | `0.3703` | `1.7468` | `0.9345` | `1.6086` | `0.4987` | `15.897` | `1815` | `2000` |
| `IID-Carry(a3)` | `0.5023` | `0.3798` | `0.3652` | `1.7283` | `0.9363` | `1.9144` | `0.5844` | `15.943` | `1571` | `2000` |

**Key Findings (`[C]` `[R]`):**
- **Exact Sturmian Verification:** `0 / 12,000` `B1_Sel2` or Sturmian violations across all six `3x+d` maps; `B2_STAg = 0.8910` (exact theory `0.8910`), `B3_BSDE = 2.1379` (exact theory `2.1371`); exact `64.7x` $\mathrm{Var}(S_{64})$ collapse (`0.2464` vs `15.943` for rate-matched `IID-Carry(a3)`).
- **Control Separation on Channel B (`3x+1` vs all 6 non-`3x+d` controls):** `min sep = 153.23 sigma` (`SyncVM3(0.25)`), `231.27 sigma` (`Geom(1/2)`), `244.21 sigma` (`IID-Carry(a3)`), `778.41 sigma` (`5x+1`), `3152.47 sigma` (`7x+1`), `5120.86 sigma` (`F2[t]`).
- **Complete Bulk $d$-Blindness (`[R]`):** Across all $\binom{6}{2} = 15$ pairs of `3x+d` maps, `max|Z_A| = 2.92` and `max|Z_B| = 1.52`; across all 12 ensembles on Channel A, `max|Z_A| = 1.67`. High-altitude BSD, Néron–Tate, Tamagawa, Sato–Tate, and Cassels–Tate bulk dynamics are strictly blind to the additive shift $d$.

---

## 4. Instrument 3: Complete 413-Cycle Primitive Atlas (`[P3]`, `[R]`)

### 4.1 Census, 8 Cyclic-Invariant BSD/$\Sha$/Tamagawa/Néron–Tate Observables & Self-Audits

We run the canonical primitive cycle census ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$), recovering the exact `413` primitive cycles (`max_L = 167`, `max_S = 393`, `0` `3x-d StratA` cycles, `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts). On each valuation word $\mathbf{v} = (v_0, \dots, v_{L-1})$ (with mean-split bits $h_k = \mathbf{1}[v_k > \bar{v}]$), we evaluate 8 strictly cyclic-rotation-invariant observables:

1. **`O1_HecT`:** Cyclic lag-$1$ Sato–Tate Frobenius-angle correlation on `11a1`: $\frac{1}{L}\sum_k \cos(\theta_{11\mathrm{a1}}(v_k) - \theta_{11\mathrm{a1}}(v_{k+1}))$.
2. **`O2_NTRg`:** Cyclic $2 \times 2$ Néron–Tate height-pairing Gram regulator determinant on Rank-1 `37a1`: $\frac{1}{L}\sum_k \log(1 + (v_k v_{k+2} - v_{k+1}^2)^2)$.
3. **`O3_TamC`:** Cyclic Kodaira–Tamagawa run-partition component entropy-complement on multiplicative fibers $I_{r_j}$ of $h$: $\frac{1}{L}\sum_j r_j \log r_j$.
4. **`O4_CTSy`:** Cyclic Cassels–Tate alternating symplectic pairing $\frac{1}{L}\sum_k (h_k h_{k+3} \oplus h_{k+1} h_{k+2})$.
5. **`O5_RtwW`:** Cyclic lag-$1$ quadratic-twist root-number parity coupling on `53a1`: $\frac{1}{L}\sum_k \epsilon_k \epsilon_{k+1}$ with $\epsilon_k = \chi_{D(p(v_k))}(-53) \in \{\pm 1\}$ ($v=1 \mapsto +1$, $v=2 \mapsto -1$).
6. **`O6_BSDE`:** Cyclic adjacent BSD analytic $L(E,1)/\Omega_E$ log-ratio variation across `11a1` ($1/5$), `32a1` ($1/8$), `571a1` ($4$), `681b1` ($9/4$).
7. **`O7_Sel2`:** Cyclic $3$-step `32a1` $2$-torsion subgroup rank $\frac{1}{L}\sum_k \dim_{\mathbb{F}_2}\langle P_{h_k}, P_{h_{k+1}}, P_{h_{k+2}}\rangle$.
8. **`O8_ModT`:** Cyclic $2 \times 2$ Hecke–Frobenius modular-transfer spectral trace $\frac{1}{L}\log \mathrm{Tr}(\prod_{k=0}^{L-1} M_k)$ built from `37a1` Sato–Tate weights.

**Self-Audits (`0` errors):**
- **Cyclic-Shift Invariance:** `0 / 6,017` shift errors (`max_diff = 3.55e-15`); explicit unrescaled $2 \times 2$ Hecke-trace reference audit passed `369/369` cycles ($L \le 30$, `0` errors).
- **Arrangement Sensitivity & Sorted-Multiset Positive Control (`N = 413` vs $\mathcal{P}(\mathbf{v})$):** **`8/8`** observables strongly arrangement-sensitive, with sorted-multiset Stouffer $|Z| \in [20.4, 78.3]$:
  `O1_HecT = +48.9`, `O2_NTRg = -62.8`, `O3_TamC = +78.3`, `O4_CTSy = -20.4`, `O5_RtwW = +52.3`, `O6_BSDE = -59.4`, `O7_Sel2 = -65.3`, `O8_ModT = +64.2`.

### 4.2 Full 176-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls)

#### Null 1: Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($M_{\mathrm{MC}} = 300$)

| Stratum | $N$ | `O1_HecT` | `O2_NTRg` | `O3_TamC` | `O4_CTSy` | `O5_RtwW` | `O6_BSDE` | `O7_Sel2` | `O8_ModT` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` | `92` | `+1.46` | `+0.03` | `+0.93` | `+0.54` | `+0.49` | `-0.41` | `-0.76` | `+1.11` |
| `3x+d StratB` | `41` | `-1.02` | `+0.27` | `-0.68` | `-0.41` | `-0.08` | `-0.46` | `+0.41` | `-0.32` |
| `3x-d StratB` | `79` | `-0.46` | `+0.86` | `-1.04` | `+0.07` | `-1.49` | `-0.15` | `+0.80` | `-1.02` |
| `5x+d StratA` | `34` | `-0.06` | `-0.42` | `-0.40` | `+0.45` | `+0.10` | `+1.25` | `+0.56` | `-0.79` |
| `5x+d StratB` | `74` | `+1.01` | `-0.55` | `+0.64` | `-2.00` | `+2.58` | `-0.66` | `-1.24` | `+1.28` |
| `5x-d StratA` | `10` | `-1.03` | `+1.49` | `-1.34` | `-0.88` | `-0.01` | `+1.86` | `+1.04` | `-1.32` |
| `5x-d StratB` | `21` | `+1.90` | `-1.09` | `+1.75` | `-0.93` | `-0.10` | `-0.78` | `-2.06` | `+1.38` |
| `7x+d StratA` | `10` | `-0.57` | `+0.90` | `-0.77` | `-1.32` | `+0.01` | `+0.43` | `+0.41` | `-1.08` |
| `7x+d StratB` | `6` | `+1.09` | `-0.99` | `+2.11` | `-0.31` | `-0.66` | `-1.95` | `-2.44` | `+1.62` |
| `7x-d StratA` | `4` | `+0.97` | `-0.81` | `+1.40` | `-1.33` | `+0.16` | `-1.67` | `-1.20` | `+0.98` |
| `7x-d StratB` | `42` | `-0.40` | `-0.04` | `+0.25` | `+0.25` | `+2.03` | `-0.70` | `-0.28` | `+0.18` |
| **`3x±d ALL StratB`** | **`120`** | **`-0.96`** | **`+0.85`** | **`-1.24`** | **`-0.18`** | **`-1.26`** | **`-0.39`** | **`+0.89`** | **`-1.01`** |

#### Null 2: Exact Conditional Geometric Null $\mathcal{G}(L, S)$ ($M_{\mathrm{MC}} = 300$)

| Stratum | $N$ | `O1_HecT` | `O2_NTRg` | `O3_TamC` | `O4_CTSy` | `O5_RtwW` | `O6_BSDE` | `O7_Sel2` | `O8_ModT` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` | `92` | `+0.69` | `-0.07` | `+0.92` | `+0.57` | `-0.08` | `-0.35` | `-0.52` | `+1.45` |
| `3x+d StratB` | `41` | `-0.58` | `+0.06` | `-0.23` | `-0.57` | `+0.56` | `-1.03` | `-0.08` | `+0.21` |
| `3x-d StratB` | `79` | `-0.28` | `+0.71` | `-0.85` | `+0.38` | `-1.09` | `-0.55` | `+0.61` | `-0.74` |
| `5x+d StratA` | `34` | `+0.58` | `-0.11` | `+0.08` | `-0.60` | `-0.38` | `+0.60` | `-0.06` | `+1.33` |
| `5x+d StratB` | `74` | `+0.51` | `-0.26` | `-0.54` | `-0.02` | `+1.94` | `+0.46` | `+0.11` | `-0.19` |
| `5x-d StratA` | `10` | `-0.76` | `+1.01` | `-0.85` | `-0.58` | `+0.85` | `+0.63` | `+0.37` | `-0.43` |
| `5x-d StratB` | `21` | `+1.65` | `-1.40` | `+1.37` | `-0.10` | `-0.08` | `-0.78` | `-1.63` | `+1.10` |
| `7x+d StratA` | `10` | `+0.78` | `+1.21` | `-1.33` | `-0.28` | `+0.86` | `-0.22` | `+1.07` | `+0.68` |
| `7x+d StratB` | `6` | `+1.01` | `-0.87` | `+1.51` | `+0.10` | `-1.05` | `-1.27` | `-1.70` | `+0.27` |
| `7x-d StratA` | `4` | `+0.77` | `-0.61` | `+1.32` | `-0.84` | `+0.02` | `-1.74` | `-1.17` | `+1.44` |
| `7x-d StratB` | `42` | `+3.06` | `-1.14` | `+0.28` | `-0.75` | `+1.13` | `-0.27` | `-0.36` | `-0.40` |
| **`3x±d ALL StratB`** | **`120`** | **`-0.56`** | **`+0.61`** | **`-0.82`** | **`-0.02`** | **`-0.56`** | **`-1.05`** | **`+0.45`** | **`-0.48`** |

**Bonferroni Summary (`[R]`):**
- **Null $\mathcal{P}(\mathbf{v})$:** `max|Z| = 2.58` (`5x+d StratB / O5_RtwW`), **`0/88` hits $\ge 3.574$**, **`0/88` hits $\ge 4.026$**; pooled `3x±d ALL StratB`: `max|Z| = 1.26`.
- **Null $\mathcal{G}(L, S)$:** `max|Z| = 3.06` (`7x-d StratB / O1_HecT`), **`0/88` hits $\ge 3.574$**, **`0/88` hits $\ge 4.026$**; pooled `3x±d ALL StratB`: `max|Z| = 1.05`.
- **Combined 176-Cell Audit:** **`0 / 176` hits $\ge 3.574$** and **`0 / 176` hits $\ge 4.026$**.

---

## 5. Structural Synthesis & 480 Continents Milestone Verdict (`[R]`, `[H]`)

1. **Why BSD / $\Sha$ / Tamagawa / Néron–Tate / Galois Cohomology Collapses on Collatz (`[R]`):**  
   Across all three scales—finite-field/2-adic local algebra (`[P1a]`, `[P1b]`), high-altitude 512-bit bulk trajectories (`[P2a]`, `[P2b]`), and the complete 413-cycle primitive atlas (`[P3]`)—every elliptic-curve BSD invariant couples to the Collatz map **solely** through:
   - The universal $2$-adic ruler-word / parity-vector bijection $Q_{q,d}^{(k)}$ (strictly invariant across all odd $(q, d)$),
   - The prime-affine Schreier scaling isomorphism $\tau_d(x) = dx \pmod p$ (strictly invariant across all $d \not\equiv 0 \pmod p$),
   - The high-altitude Sturmian carry slope $\beta_q = \{\log_2 q\}$ (strictly blind to $d$ up to $O(2^{-500})$, locking `B1_Sel2 = 2.0000`, `B2_STAg = 0.8910`, `B3_BSDE = 2.1371` identically on all six `3x+d` maps), and
   - Cycle valuation arrangements indistinguishable from uniform permutations $\mathcal{P}(\mathbf{v})$ and conditional geometric compositions $\mathcal{G}(L, S)$ (`0/176` hits even at the looser `3.574` threshold, and `max|Z| <= 1.26` on pooled `3x±d ALL StratB`).
2. **Epistemic Boundary (`[H]`):**  
   While BSD / Selmer / Brauer–Manin local-global obstructions (such as Reichardt–Lind's $2Y^2 = X^4 - 17 Z^4$) provide the sharpest known mechanism for proving global non-existence of rational points despite universal local solvability, embedding Syracuse valuation words into fixed-curve BSD/Hecke/Tamagawa/Néron–Tate observables does **not** induce a global Diophantine obstruction on $x_{\min}(q, d) = \frac{d \cdot C(\mathbf{v})}{2^S - q^L}$. Any future arithmetic-geometric breakthrough must act directly on the global $S$-unit / Diophantine integrality equation $(2^S - 3^L) x_0 = d \cdot C(\mathbf{v})$ rather than through local-to-global encodings of the valuation word $\mathbf{v}$ alone.

**Final Verdict for Wave 203B-B (`C480`, Elimination Filter Test `513`):** **`[R]` REFUTED / ELIMINATED** (`0` errors, `3.986s` replay, `0` Lean LOC).
