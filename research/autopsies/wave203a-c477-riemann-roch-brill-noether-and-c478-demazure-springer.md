# Wave 203A (`C477–C478`, Elimination Filter Tests `508–509`, Candidate Dossier `#207`): Algebraic Curves (Riemann–Roch, Brill–Noether, Petri & Abel–Jacobi) + Demazure Characters, Bott–Samelson Resolutions, Springer Fibers & GKM Localization

**Combined Wave Verdict: `[R]` — Both Continents (`C477` & `C478`) Eliminated as `3x+1`-Specific Cycle Obstructions (`0 / 176` Exact Two-Sided Bonferroni Exceedances at `4.026` Across All `413` Real Primitive Cycles; Exact $2$-Adic, Prime-Affine, and High-Altitude Bulk $d$-Blindness Proved & Certified at `0` Replay Errors).**

- **Part I — Continent `C477` (Test `508`):** Algebraic curves, Riemann–Roch, Clifford's theorem, Brill–Noether & Gieseker–Petri map $\mu_0$, Max Noether $\mu_2$, complex Abel–Jacobi period matrices & Abel's theorem, plus exact mod-3 forensic theorem `[P3b]` on `7x-d StratB` (`7.537 s` independent C11 replay, `0` errors).
- **Part II — Continent `C478` (Test `509`):** Demazure operators, Borel–Weil–Bott, Bott–Samelson $\mathcal{H}_q(S_4)$ pushforwards, all `29` Springer fibers $\mathcal{B}_\mu$ ($n \le 6$), and `681`-edge GKM / ABBV equivariant localization on flag varieties (`4.680 s` independent C11 replay, `0` errors).
- **Lean Budget:** `0` LOC Lean per `docs/METHODOLOGY.md`.

---

## Part I: Continent `C477` (Test `508`) — Algebraic Curves, Riemann–Roch, Brill–Noether & Abel–Jacobi

# Wave 203A-A (`C477`, Elimination Filter Test `508`): Algebraic Curves — Riemann–Roch Theorem, Brill–Noether Theory ($\rho(g,r,d)$), Exact Petri Map Injectivity ($\mu_0$), Abel–Jacobi / Jacobian Period Lattices & Special Divisor Stratification on Generalized Collatz Maps $T_{q,d}$

## Executive Summary & Verdict

- **Candidate:** `C477` (Elimination Filter Test `508`) — strictly virgin (`[0-HIT]` prior coverage) test of classical algebraic-curve geometry: the Riemann–Roch theorem, Clifford's theorem, Brill–Noether theory ($\rho(g, r, d) = g - (r+1)(g - d + r)$), exact Gieseker–Petri multiplication maps $\mu_0 : H^0(D) \otimes H^0(K_C - D) \to H^0(K_C)$, Max Noether canonical quadric syzygies $\mu_2 : \mathrm{Sym}^2 H^0(K_C) \to H^0(2K_C)$, complex Abel–Jacobi maps, Siegel period lattices $\Omega \in \mathcal{H}_g$, Riemann theta divisors $\Theta \subset \mathrm{Jac}(C)$, and special-divisor stratification $W_d^r(C)$, applied to the accelerated generalized Collatz map
  $$T_{q,d}(x) = \frac{qx + d}{2^{v_2(qx+d)}} \qquad (q \in \{3, 5, 7\},\; d \text{ odd},\; \gcd(q, d) = 1).$$
- **Final Verdict:** **`[R]` — REFUTED / ELIMINATED as a Collatz cycle-obstruction or $d$-distinguishing mechanism.**
  Every algebraic-curve, Riemann–Roch, Brill–Noether, Petri, Max Noether, Abel–Jacobi, Riemann-theta, and Weierstrass observable built from $2$-adic parity/ruler words, prime-affine Schreier Jacobians, high-altitude 512-bit bulk dynamics, or primitive cycle valuation words either:
  1. collapses identically by **exact algebraic conjugacy** (`[P1a]`, `[P1b]`),
  2. separates `3x+d` from all six non-`3x+d` bulk controls at **`>= 169.12` sigma** (up to **`+8776.79` sigma** vs carry-free $\mathbb{F}_2[t]$) via the **Sturmian irrational rotation $\beta_q = \{\log_2 q\}$** and exact $\Theta_{\mathrm{null}}$ Petri-cone locking while remaining **strictly $d$-blind** across all six `3x+d` maps (`max|Z_A| = 1.81`, `max|Z_B| = 2.45`, `[P2]`), or
  3. yields **`0 / 176` hits at the exact two-sided $m = 176, \alpha = 0.01$ Bonferroni threshold (`4.026`)** across the complete canonical `413`-cycle primitive atlas, and **`0 / 64` hits (with `max|Z| = 1.68` disjoint, `max|Z| = 1.10` pooled `3x±d ALL StratB`)** across every `3x±d` stratum, despite **`0 / 6,017` cyclic-shift errors** and **`8 / 8` positive-control arrangement sensitivity** (`|Z| \in [41.3, 81.5]`, `[P3]`). The single cell crossing the looser `3.574` cutoff (`7x-d StratB / O2_BNrh`, $Z = -3.82$ under $\mathcal{P}(\mathbf{v})$, $Z = -2.72$ under $\mathcal{G}(L,S)$) is completely explained by an **exact elementary mod-$3$ Bohm–Sontag divisibility selection rule `[P3b]`** on `d \in \{-47, -141\}` ($7^5 - 2^{14} = 423 = 9\cdot 47 = 3\cdot 141$, verified `34/34` exact), which is algebraically impossible for $q = 3$ since $3 \nmid (2^S - 3^L)$.
- **Replay Verification `[C]`:** All three standalone strict-C11 instruments (`inst1_riemann_roch_bn.c`, `inst2_bulk_bn.c`, `inst3_cycle_bn.c`) compile cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, run under `ulimit -v 240000` and `timeout 12s` per binary, and complete end-to-end via `replay.sh` in **`6.486s`** total wall time with **`0` errors** across every mathematical identity, self-audit, invariance check, and theorem audit.

---

## 1. Exact Algebraic-Curve Foundations: Riemann–Roch, Brill–Noether, Petri & Abel–Jacobi (Instrument 1)

Before probing Collatz dynamics, Instrument 1 (`inst1_riemann_roch_bn.c`) independently constructs and verifies the exact finite-field and complex-analytic machinery of algebraic curves to `0` errors `[C]`.

### 1.1 Exact Riemann–Roch, Serre Duality, Clifford's Theorem & Gieseker–Petri Map $\mu_0$ on Smooth Plane Curves over $\mathbb{F}_p$

For a smooth projective plane curve $C : F(x,y,z) = 0 \subset \mathbb{P}^2_{\mathbb{F}_p}$ of degree $m$, the genus is $g = \frac{(m-1)(m-2)}{2}$ and the canonical bundle is $K_C \cong \mathcal{O}_C(m-3)$ `[P]`. Let $L_1, \dots, L_k \in \mathbb{F}_p[x,y,z]_1$ be pairwise-disjoint completely split lines intersecting $C$ transversely in $km$ distinct $\mathbb{F}_p$-rational points, and let $H = \mathrm{div}_C(G)$ with $G = \prod_{s=1}^k L_s$. For any effective divisor $D \le H$ with complement $E = H - D$:
1. $H^0(C, \mathcal{O}_C(D))$ is computed **directly** by exact Gaussian elimination over $\mathbb{F}_p$ as
   $$H^0(C, D) \cong \frac{\ker\big(\mathrm{Eval}_E : \mathbb{F}_p[x,y,z]_k \to \mathbb{F}_p^{|E|}\big)}{F \cdot \mathbb{F}_p[x,y,z]_{k-m}}, \qquad h^0(D) = \binom{k+2}{2} - \mathrm{rank}_{\mathbb{F}_p}(\mathrm{Eval}_E) - \binom{k-m+2}{2}.$$
2. Independently, $H^0(C, K_C - D) = \ker\big(\mathrm{Eval}_D : \mathbb{F}_p[x,y,z]_{m-3} \to \mathbb{F}_p^{|D|}\big)$ is computed by exact Gaussian elimination over $\mathbb{F}_p$ in degree $m-3$, directly verifying the **Riemann–Roch identity** $h^0(D) - h^0(K_C - D) = \deg(D) + 1 - g$ and **Clifford's inequality** $2 r(D) \le \deg(D)$ (strict for all non-trivial $0 < \deg(D) < 2g-2$ special divisors on non-hyperelliptic smooth plane curves of degree $m \ge 4$).
3. When $h^0(D) \ge 1$ and $h^0(K_C - D) \ge 1$ ($k < m$), every tensor product $(A_i/G) \cdot B_j$ is reconstructed uniquely in $H^0(K_C) = \mathbb{F}_p[x,y,z]_{m-3}$ by exact overdetermined linear solving on $C(\mathbb{F}_p) \setminus \mathrm{supp}(H)$ (auditing zero residual at every sample point), explicitly building the **Gieseker–Petri multiplication matrix**
   $$\mu_0 : H^0(C, D) \otimes H^0(C, K_C - D) \longrightarrow H^0(C, K_C), \qquad \dim(\mathrm{dom}\,\mu_0) = (r+1)(g - d + r) = g - \rho(g, r, d).$$

**Exact finite-field verification `[C]`:**

| Smooth Plane Curve | $(m, g, \mathbb{F}_p)$ | $|C(\mathbb{F}_p)|$ | Split Lines | Riemann–Roch Audit | Clifford Errors | Petri $\mu_0$ Audit | Key Exact Witnesses |
|---|---|---:|---:|---:|---:|---|---|
| **Klein quartic** $x^3y+y^3z+z^3x=0$ | $(4, 3, \mathbb{F}_{43})$ | `80` | `256` | `112 / 112` (`0` err) | `0` | `34/34` injective (`0` fail, `0` evalErr) | Non-hyperelliptic canonical: $\ker\mu_0 = 0$ identically |
| **Fermat quartic** $x^4+y^4+z^4=0$ | $(4, 3, \mathbb{F}_{53})$ | `96` | `256` | `112 / 112` (`0` err) | `0` | `36/36` injective (`0` fail, `0` evalErr) | Non-hyperelliptic canonical: $\ker\mu_0 = 0$ identically |
| **Fermat quintic** $x^5+y^5+z^5=0$ | $(5, 6, \mathbb{F}_{31})$ | `65` | `133` | `80 / 80` (`0` err) | `0` | `80` tests (`71` inj, `9` fail, `maxKer=3`, `0` evalErr) | $g_4^1$ ($\rho(6,1,4)=0$): $\dim\ker\mu_0 = 1$; $\theta$-char $g_5^2$ ($\rho(6,2,5)=-3$): $\dim\ker\mu_0 = 3 = \binom{3}{2}$ |

The Fermat quintic witnesses confirm two classical theorems directly by exact $\mathbb{F}_{31}$ linear algebra `[P]`, `[C]`:
- For a $g_4^1$ cut out by a pencil of lines through $P \in C$, $D = L\cap C - P$ has $\rho(6,1,4) = 6 - 2(6-4+1) = 0$, $H^0(D) = \{M_1/L, M_2/L\}$ ($\dim 2$), and by Bézout's theorem $H^0(K_C - D) = L\cdot \mathbb{F}_p[x,y,z]_1$ ($\dim 3$), so $\mathrm{im}(\mu_0)$ consists of quadrics vanishing at $P$ ($\dim 5 < 6$), producing $\dim\ker(\mu_0) = 1 > 0$ despite $\rho = 0$ (placing smooth plane quintics in the Gieseker–Petri divisor of $\mathcal{M}_6$).
- For the hyperplane theta-characteristic $D = \mathcal{O}_C(1)$ ($g_5^2$, $2D = K_C$, $h^0(D) = 3$, $\rho(6,2,5) = -3$), $\mu_0 : \mathbb{F}_p^3 \otimes \mathbb{F}_p^3 \to \mathrm{Sym}^2\mathbb{F}_p^3 = H^0(K_C)$ kills $\bigwedge^2 H^0(D)$ identically, yielding $\dim\ker(\mu_0) = \binom{3}{2} = 3$.

### 1.2 Hyperelliptic Curves ($g = 2, 3, 4$), Clifford Equality, Max Noether $\mu_2$ & Genus-$4$ Canonical Curves $Q \cap K \subset \mathbb{P}^3$

On smooth hyperelliptic curves $C_g : y^2 = \prod_{j=0}^{2g}(x - j)$ over $\mathbb{F}_{29}$ ($g = 2, 3, 4$), for any divisor $D = m_\infty \infty + \sum n_i P_i$ (including Weierstrass points and multiplicities $\le 2$ via exact local uniformizer jets $t = x - x_0$ or $t = y$), multiplying by $h(x) = \prod(x - x_i)^{n_i}$ identifies $H^0(C_g, D) \cong H^0\big(C_g, (m_\infty + 2\sum n_i)\infty - \sum n_i \iota(P_i)\big)$, evaluated directly on $\{a(x) + b(x)y : 2\deg a \le N,\, 2\deg b + 2g+1 \le N\}$ `[P]`.
For $D = k g_2^1 = 2k\infty$ ($1 \le k \le g-1$):
- **Exact Clifford Equality `[P]`:** $\deg(D) = 2k$, $r(D) = k$, so $2 r(D) = \deg(D)$.
- **Exact Petri Kernel Failure `[P]`:** $\rho(g, k, 2k) = g - (k+1)(g-k) = -k(g-1-k)$, and $\mu_0 : \mathbb{F}_p[x]_{\le k} \otimes \mathbb{F}_p[x]_{\le g-1-k} \to \mathbb{F}_p[x]_{\le g-1}$ is surjective of rank $g$, giving exact $\dim\ker\mu_0 = k(g-1-k) = -\rho(g, k, 2k)$.
- **Exact Max Noether Canonical Syzygy Kernel `[P]`:** $\mu_2 : \mathrm{Sym}^2 H^0(K_C) \to H^0(2K_C)$ has image dimension $2g-1$ (instead of $3g-3$ for non-hyperelliptic curves), giving $\dim\ker\mu_2 = \binom{g+1}{2} - (2g-1) = \binom{g-1}{2}$ (versus $\binom{g-2}{2}$ for non-hyperelliptic curves).
- **Genus-$4$ Canonical Dichotomy $C = Q \cap K \subset \mathbb{P}^3$ ($\rho(4, 1, 3) = 0$) `[P]`:** On a smooth quadric $Q : x_0 x_3 - x_1 x_2 = 0$, the two rulings $L_1, L_2$ satisfy $L_1 + L_2 = K_C$ and $\mu_0 : H^0(L_1) \otimes H^0(L_2) \to H^0(K_C)$ has exact rank `4`, $\dim\ker\mu_0 = 0$ (Petri injective). On a singular quadric cone $Q_{\mathrm{cone}} : x_1^2 - x_0 x_2 = 0$ (the vanishing theta-null divisor $\Theta_{\mathrm{null}} \subset \mathcal{M}_4$), $L_1 = L_2$ and $\mu_0$ drops to rank `3`, $\dim\ker\mu_0 = 1$ (Petri failure).

**Exact verification `[C]` (over $\mathbb{F}_{29}$):**

| Curve | Exact RR Audit | Clifford Equality ($k g_2^1$) | Petri Failure $\ker\mu_0 = -\rho$ | Max Noether $\dim\ker\mu_2$ |
|---|---:|---:|---:|---:|
| Hyperelliptic $g = 2$ (`29` affine pts) | `35 / 35` (`0` err) | `1 / 1` | `1 / 1` ($\ker = 0$ for $k=1$) | `0` (exp $\binom{1}{2}=0$) |
| Hyperelliptic $g = 3$ (`27` affine pts) | `37 / 37` (`0` err) | `2 / 2` | `2 / 2` ($\ker = 1, 0$) | `1` (exp $\binom{2}{2}=1$) |
| Hyperelliptic $g = 4$ (`37` affine pts) | `39 / 39` (`0` err) | `3 / 3` | `3 / 3` ($\ker = 2, 2, 0$) | `3` (exp $\binom{3}{2}=3$) |
| Genus-$4$ Canonical Smooth $Q \cap K$ | $\rho(4,1,3)=0$ | — | `rk = 4, ker = 0` (Petri INJ) | — |
| Genus-$4$ Canonical Cone $\Theta_{\mathrm{null}}$ | $\rho(4,1,3)=0$ | — | `rk = 3, ker = 1` (Petri FAIL) | — |

### 1.3 Complex Abel–Jacobi Map, Riemann Bilinear Relations & Abel's Theorem ($g = 2, 3$)

For real-branch-point hyperelliptic Riemann surfaces $C_g : y^2 = \prod_{k=1}^{2g+2}(x - e_k)$ ($g = 2$: $\{-3.0,-1.8,-0.5,0.4,1.5,2.7\}$; $g = 3$: $\{-2.2,-1.5,-0.8,-0.15,0.35,0.95,1.55,2.25\}$), branch-cut and gap periods over canonical symplectic cycles $\{A_k, B_k\}_{k=1}^g$ ($A_i \cdot B_j = \delta_{ij}$) are computed using 64-point Gauss–Chebyshev Type-1 quadrature (which cancels endpoint square-root singularities $\frac{dx}{\sqrt{(x-a)(b-x)}} = \frac{dt}{\sqrt{1-t^2}}$ identically), forming the normalized period matrix $\Omega = \Pi_A^{-1} \Pi_B \in \mathcal{H}_g$. Principal divisors $\mathrm{div}\!\left(\frac{y - P_1(x)}{y - P_2(x)}\right)$ ($\deg P_1, P_2 \le g$, finite affine support of $2g+2$ zeros and $2g+2$ poles located via Durand–Kerner) are integrated via 16-panel 32-point Gauss–Legendre quadrature with continuous sheet tracking and tested against the period lattice $\Lambda_\Omega = \mathbb{Z}^g + \Omega\mathbb{Z}^g$.

**Machine-precision verification `[C]`:**

| Surface | Symmetry $\|\Omega^T - \Omega\|_\infty$ | Positivity $\lambda_{\min}(\mathrm{Im}\,\Omega)$ | Abel's Theorem $\mathrm{dist}(\mathrm{AJ}(\mathrm{div}\,f), \Lambda_\Omega)$ | Non-Principal Control (1 Sheet Flip) | Status |
|---|---:|---:|---:|---:|---|
| Hyperelliptic $g = 2$ | `6.661e-16` | `0.6592` ($>0$) | `4.475e-16` | `0.0592` | PASS |
| Hyperelliptic $g = 3$ | `8.882e-16` | `0.5349` ($>0$) | `5.906e-16` | `0.1194` | PASS |

---

## 2. Exact Algebraic Rigidity Theorems (`[P1a]`, `[P1b]`)

### Theorem `[P1a]` (2-Adic Ruler-Word Riemann–Roch & Jacobian Period Monodromy 5-Map Conjugacy)

**Statement `[P]`:** Let $q, d \in 2\mathbb{Z} + 1$ be odd integers and $U_{q,d}: \mathbb{Z}_2 \to \mathbb{Z}_2$ the $2$-adic Terras map ($U_{q,d}(x) = (qx+d)/2$ for $x$ odd, $x/2$ for $x$ even). For every integer $k \ge 1$:
1. The $k$-bit parity map $\Pi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$, $x \mapsto (U_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$, is a bijection.
2. The lifted $2$-to-$2$ transition operator $W_{q,d}^{(k)}$ on $\mathbb{Z}/2^k\mathbb{Z}$ ($x \mapsto \{U_{q,d}(x) \bmod 2^k,\, U_{q,d}(x+2^k) \bmod 2^k\}$) is exact-permutation conjugate via $\Pi_{q,d}^{(k)}$ to the universal binary de Bruijn shift $D_k$:
   $$P_{\Pi_{q,d}^{(k)}} W_{q,d}^{(k)} P_{\Pi_{q,d}^{(k)}}^T = D_k.$$
3. On odd residues modulo $2^k$, the affine bijection $\psi(x) \equiv q_2^{-1}(q_1 x + d_1 - d_2) \pmod{2^k}$ preserves the truncated $2$-adic ruler valuation identically: $v_2^{(k)}(q_2\psi(x)+d_2) = v_2^{(k)}(q_1 x + d_1)$.
4. Consequently, **every** $2$-adic discrete Riemann–Roch speciality sum, Brill–Noether divisor-stratum count, Petri kernel dimension, or Abel–Jacobi period-lattice energy constructed from $k$-step parity words or $2$-adic ruler valuations is **strictly identical** across all odd $(q, d)$ — blind to both $d$ (`3x+1 == 3x-1 == 3x+5`) and $q$ (`3x+1 == 5x+1 == 7x+1`).

**Proof `[P]`:**
1. Induction on $k$. For $k = 1$, $\Pi_{q,d}^{(1)}(x) = x \bmod 2$ is bijective. Assuming bijectivity at $k$, the two lifts $x$ and $x + 2^k \pmod{2^{k+1}}$ share their first $k$ parity bits $b_0, \dots, b_{k-1}$ while satisfying $U_{q,d}(x + 2^k) \equiv U_{q,d}(x) + q^{b_0} 2^{k-1} \pmod{2^k}$; iterating $k$ times yields $U_{q,d}^k(x + 2^k) \equiv U_{q,d}^k(x) + q^{\sum b_j} \equiv U_{q,d}^k(x) + 1 \pmod 2$ since $q$ is odd. Thus the two lifts map to the two distinct extensions $(b_0,\dots,b_{k-1},0)$ and $(b_0,\dots,b_{k-1},1)$, proving bijectivity at $k+1$.
2. Applying $U_{q,d}$ to the two lifts of $x \bmod 2^k$ drops $b_0$, producing the two $k$-bit parity words $(b_1,\dots,b_{k-1},0)$ and $(b_1,\dots,b_{k-1},1)$, proving $P_{\Pi_{q,d}^{(k)}} W_{q,d}^{(k)} P_{\Pi_{q,d}^{(k)}}^T = D_k$.
3. Because $q_1, q_2, d_1, d_2$ are odd, $q_2$ is invertible mod $2^k$, $\psi$ maps odd residues bijectively to odd residues, and $q_2\psi(x) + d_2 \equiv q_1 x + d_1 \pmod{2^k}$, equating their $2$-adic valuations up to $k$.
4. Any invariant functional of the conjugated operator or parity-word/ruler-word multiset is therefore independent of $(q, d)$. $\blacksquare$

**Computational verification `[C]` (Instrument 1, Section 1.4; $k = 3, 4, 5, 6, 7$, 5 maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):**
- Bijection errors: `0` | de Bruijn conjugacy errors: `0` | Affine ruler conjugacy errors: `0`.
- 5-map maximum genus-$2$ Abel–Jacobi energy difference: `2.220e-16`; maximum Riemann–Roch speciality difference: `0.000e+00`.

---

### Theorem `[P1b]` (Prime-Affine Schreier Jacobian & Spectral-Curve Rigidity)

**Statement `[P]`:** Let $p$ be an odd prime with $p \nmid 2q$, and let $g_0(x) = 2^{-1} x \bmod p$ and $g_1^{(q,d)}(x) = 2^{-1}(qx + d) \bmod p$ be the two affine generators on $\mathbb{Z}/p\mathbb{Z}$, with directed Schreier graph $G_{q,d}^{(p)}$, symmetric combinatorial Laplacian $L_{q,d}^{(p)} = 4I - (P_{g_0} + P_{g_0}^{-1} + P_{g_1} + P_{g_1}^{-1})$ (whose reduced cofactor determinant $|\mathrm{Jac}(G_{q,d}^{(p)})| = \det'(L_{q,d}^{(p)})$ is the exact cardinality of the Baker–Norine tropical Jacobian of $G_{q,d}^{(p)}$), and oriented spectral curve determinant $\det(I - \alpha P_{g_0} - \beta P_{g_1})$.
1. **Exact $d$-Invariance ($p \nmid d_1 d_2$):** The pure scaling permutation $S_\lambda(x) = \lambda x \bmod p$ with $\lambda \equiv d_2 d_1^{-1} \pmod p$ satisfies $S_\lambda g_0 S_\lambda^{-1} = g_0$ and $S_\lambda g_1^{(q,d_1)} S_\lambda^{-1} = g_1^{(q,d_2)}$. Hence $G_{q,d_1}^{(p)} \cong G_{q,d_2}^{(p)}$ as labeled directed graphs, and **every** Schreier Jacobian order $|\mathrm{Jac}(G_{q,d}^{(p)})|$, Baker–Norine Riemann–Roch rank distribution, oriented spectral-curve determinant, and commutator norm is **strictly identical** for all $d \not\equiv 0 \pmod p$ (in particular `3x+1 == 3x-1 == 3x+5` at every prime $p \ge 11$).
2. **Exact Non-Abelian vs Abelian Commutator Dichotomy:** The commutator $[g_0, g_1^{(q,d)}](y) = y - 2^{-2} d \pmod p$ is a fixed-point-free $p$-cycle for $p \nmid d$ ($\|[P_{g_0}, P_{g_1}]\|_F = \sqrt{2p}$) and the identity for the Abelian degeneration $3x + p$ ($\|[P_{g_0}, P_{g_1}]\|_F = 0$).
3. **Multiplicative $q$-Separation & Inverse-Slope Duality at $p = 17$:** Changing $q$ breaks conjugacy across generic primes. At $p = 17$, $3 \cdot 7 = 21 \equiv 4 = 2^2 \pmod{17}$ implies $2^{-1} \cdot 7 \equiv (2^{-1} \cdot 3)^{-1} \pmod{17}$, so $P_{g_1^{(7,1)}}$ is conjugate to $P_{g_1^{(3,1)}}^{-1}$; therefore the **symmetric** Baker–Norine Jacobian order $|\mathrm{Jac}(G)|$ coincides for `3x+1` and `7x+1` exclusively at $p = 17$ (`9/10` primes separated), whereas the **oriented** spectral-curve determinant $\log|\det(I - 0.35 P_{g_0} - 0.45 P_{g_1})|$ separates `7x+1` on **`10/10` primes**.

**Proof `[P]`:**
1. Direct calculation: $S_\lambda(g_0(x)) = \lambda 2^{-1} x = g_0(\lambda x)$, and $S_\lambda(g_1^{(q,d_1)}(x)) = 2^{-1}(q(\lambda x) + \lambda d_1) \equiv 2^{-1}(q S_\lambda(x) + d_2) = g_1^{(q,d_2)}(S_\lambda(x)) \pmod p$. Conjugating by $P_{S_\lambda}$ preserves $L_{q,d}^{(p)}$, every reduced cofactor determinant $\det'(L_{q,d}^{(p)}) = |\mathrm{Jac}(G_{q,d}^{(p)})|$, the oriented operator $I - \alpha P_{g_0} - \beta P_{g_1}$, and $[P_{g_0}, P_{g_1}]$ up to similarity.
2. Putting $y = g_1(u) = 2^{-1}(qu + d)$ gives $g_0 g_1 g_0^{-1} g_1^{-1}(y) = g_0(g_1(2u)) = g_0(qu + 2^{-1}d) = 2^{-1}qu + 2^{-2}d = y - 2^{-2}d \pmod p$. When $p \nmid d$, $P_{g_0}P_{g_1}$ and $P_{g_1}P_{g_0}$ agree in $0$ columns, giving Frobenius norm squared $2p$; when $p \mid d$, they coincide identically. $\blacksquare$

**Computational verification `[C]` (Instrument 1, Section 1.5; 10 primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$):**
- Exact scaling conjugacy errors (`3x+1 == 3x-1 == 3x+5`): `0`; maximum combined invariant discrepancy across all 3 Schreier Jacobian / spectral-curve / commutator metrics: `2.265e-14`.
- Separation vs `3x+1`: `5x+1` separated at `10/10` primes; `7x+1` separated at `9/10` primes on symmetric $|\mathrm{Jac}(G)|$ (coinciding exclusively at $p = 17$) and **`10/10` primes** on the oriented spectral curve; Abelian `3x+p` separated at `10/10` primes.

---

## 3. High-Altitude 512-Bit Bulk Riemann–Roch, Brill–Noether & Abel–Jacobi Dynamics (Instrument 2, `[P2]`)

### Theorem `[P2]` (Sturmian Bulk Law, $\mathbb{F}_2[t]$ Petri-Cone Phase Lock & High-Altitude Bulk $d$-Blindness)

**Statement `[P]`:** Let $x_0 \in [2^{511}, 2^{512})$ be a Benford-stationary 512-bit odd integer with $u_0 = \{\log_2 x_0\} \sim \mathrm{Unif}[0,1)$ and uniform lower bits, evolved for $W = 64$ steps under $T_{q,d}$ ($q \in \{3,5,7\}$, $|d| \le 11$). Let $c_n = \lfloor \log_2(qx_n+d) \rfloor - \lfloor \log_2 x_n \rfloor - \lfloor \log_2 q \rfloor \in \{0,1\}$ be the MSB carry bit and $\beta_q = \{\log_2 q\}$.
1. **Exact Sturmian MSB Carry & Bounded-Remainder Law:** Outside an initial-phase set of Lebesgue measure $O(W|d| 2^{-400})$, the log-mantissa obeys the irrational circle rotation $u_{n+1} = \{u_n + \beta_q\}$ and $c_n = \mathbf{1}_{u_n \ge 1 - \beta_q} = \lfloor (n+1)\beta_q + u_0 \rfloor - \lfloor n\beta_q + u_0 \rfloor$. Hence:
   - The window carry sum $S_W = \sum_{n=0}^{W-1} c_n$ takes at most two consecutive integers $\{\lfloor W\beta_q \rfloor, \lceil W\beta_q \rceil\}$ with exact variance $\mathrm{Var}(S_W) = \{W\beta_q\}(1 - \{W\beta_q\}) \le \frac{1}{4}$ (a $\frac{15.538}{0.2461} = 63.14\times$ theoretical collapse vs rate-matched `IID-Carry(a3)` at $W = 64$).
   - Because $\beta_3 = \log_2 3 - 1 \approx 0.58496 > \frac{1}{2}$, consecutive zero pairs $(c_n, c_{n+1}) = (0, 0)$ are **strictly forbidden** on `3x+d` (exact density `0`), while alternating pairs $(0,1),(1,0)$ occur at density $2(1-\beta_3) \approx 0.8301$ and $(1,1)$ at $2\beta_3 - 1 \approx 0.1699$.
   - The centered running carry path $\sum_{j=0}^{n-1}(c_j - \bar{c})$ is uniformly bounded by $O(1)$ (Hecke–Kesten bounded remainder), keeping its Abel–Jacobi Siegel-metric energy `B2_AJSg` $= O(1)$ vs $O(W)$ for diffusive random carries.
2. **Exact $\mathbb{F}_2[t]$ Petri-Cone & Jacobian Phase Lock:** For carry-free $f_{n+1}(t) = ((t+1)f_n(t)+1)/t^{v_t(\cdot)}$ over $\mathbb{F}_2[t]$, $\deg((t+1)f_n + 1) = \deg(f_n) + 1$ identically, locking $c_n \equiv 0$, $S_W \equiv 0$, $\mathrm{Var}(S_W) \equiv 0$. Consequently every carry pair $(c_n, c_{n+1}) \equiv (0,0)$ locks onto the singular genus-$4$ quadric cone $\Theta_{\mathrm{null}}$ ($\det\mu_0 = 0$, $\dim\ker\mu_0 = 1$), and every centered/uncentered Abel–Jacobi carry trajectory stays at the origin, forcing **`B1_Petr` $\equiv 0$, `B2_AJSg` $\equiv 0$, `B3_ThHt` $\equiv 0$ identically**.
3. **Strict Bulk $d$-Blindness:** Channel A (valuation-driven) is asymptotically i.i.d. $\mathrm{Geom}(1/2)$ across all 12 ensembles by Theorem `[P1a]`. Channel B (MSB-carry driven) depends on $d$ only through the $O(|d|/x_n) < 10^{-119}$ perturbation to $u_n$. Thus all six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) are statistically indistinguishable on both Channel A and Channel B.

**Proof `[P]`:** With $x_0 \ge 2^{511}$ and zero underflows below 64 bits across all 24,000 windows, $|\log_2(qx_n+d) - \log_2(qx_n)| \le \frac{|d|}{qx_n \ln 2} < 2^{-100}$. Dividing by $2^{v_n}$ subtracts an integer from $\log_2$, preserving the fractional part $u_{n+1} = \{u_n + \beta_q\} + O(2^{-100})$. The indicator $c_n = \mathbf{1}_{u_n + \beta_q \ge 1}$ telescopes to $S_W = \lfloor u_0 + W\beta_q \rfloor \sim \lfloor W\beta_q \rfloor + \mathrm{Bern}(\{W\beta_q\})$, yielding $\mathrm{Var}(S_W) = \{W\beta_q\}(1-\{W\beta_q\})$. For $\beta_3 > \frac{1}{2}$, $c_n = 0 \implies u_n < 1 - \beta_3 < \beta_3 \implies u_{n+1} = u_n + \beta_3 \ge \beta_3 > 1 - \beta_3 \implies c_{n+1} = 1$, proving $(0,0)$ is strictly forbidden. Over $\mathbb{F}_2[t]$, carry-free XOR addition preserves degree strictly, forcing $c_n \equiv 0$. $\blacksquare$

### Empirical Results `[C]` (Instrument 2: `12` ensembles $\times$ `2,000` independent 512-bit windows, `W = 64`)

Observables:
- **Channel A (valuation-driven):**
  - `A1_RRh1`: Mean exact finite-field Riemann–Roch speciality $h^1(D) = h^0(K_C - D)$ over 16 degree-$4$ divisor blocks on the smooth Fermat quintic $x^5+y^5+z^5=0$ over $\mathbb{F}_{11}$ ($g = 6$, exact hyperflex jets up to order 4).
  - `A2_BNrh`: Mean exact Brill–Noether number $\rho(3, r(D), 4)$ over 16 degree-$4$ divisor blocks on the smooth genus-$3$ hyperelliptic curve $y^2 = x^7+x+1$ over $\mathbb{F}_{13}$.
  - `A3_AJTh`: Exact complex genus-$2$ Abel–Jacobi Riemann theta-divisor height $-\log|\theta(z_A + z_{\mathrm{ref}}; \Omega)|$ in $\mathrm{Jac}(C_2) = \mathbb{C}^2 / \Lambda_\Omega$.
- **Channel B (MSB-carry driven):**
  - `B1_Petr`: Mean genus-$4$ canonical Petri log-determinant $\frac{1}{W-1}\sum_{n=0}^{W-2}\log(1 + |\det \mu_0(c_n, c_{n+1})|)$ on quadric deformation $Q_\lambda \subset \mathbb{P}^3$ ($\lambda = 1 \iff (0,0) \implies \Theta_{\mathrm{null}}$ cone with $\det\mu_0 = 0$).
  - `B2_AJSg`: Centered genus-$2$ Abel–Jacobi Siegel-metric path energy $\frac{1}{W}\sum_{n=1}^W \|\sum_{j<n}(c_j-\bar{c})\mathbf{v}_B\|_{\mathrm{Siegel}}^2$ for exact $\mathbf{v}_B = 4\,\mathrm{AJ}_{C_2}(P_{\mathrm{carry}} - P_0)$.
  - `B3_ThHt`: Uncentered genus-$2$ Riemann theta-function canonical height drift $\frac{1}{W}\sum_{n=1}^W |\theta(W_n;\Omega) - \theta(0;\Omega)|^2$ along $W_n = \sum_{j<n} c_j \mathbf{v}_B$.

| Ensemble | `A1_RRh1` | `A2_BNrh` | `A3_AJTh` | `B1_Petr` | `B2_AJSg` | `B3_ThHt` | `c_rate` | `Var(S_64)` | `StVio` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `2.0367` | `2.7573` | `0.1218` | `0.9808` | `0.0264` | `0.7982` | `0.5848` | `0.245` | `0` |
| `3x-1` | `2.0372` | `2.7582` | `0.1167` | `0.9808` | `0.0264` | `0.7983` | `0.5851` | `0.247` | `0` |
| `3x+5` | `2.0377` | `2.7542` | `0.1216` | `0.9808` | `0.0265` | `0.7971` | `0.5850` | `0.247` | `0` |
| `3x-5` | `2.0362` | `2.7622` | `0.1228` | `0.9808` | `0.0265` | `0.7965` | `0.5849` | `0.246` | `0` |
| `3x+7` | `2.0370` | `2.7622` | `0.1243` | `0.9807` | `0.0265` | `0.7979` | `0.5851` | `0.247` | `0` |
| `3x+11` | `2.0384` | `2.7575` | `0.1179` | `0.9810` | `0.0267` | `0.7964` | `0.5849` | `0.245` | `0` |
| `5x+1` | `2.0365` | `2.7646` | `0.1208` | `0.7072` | `0.0266` | `1.1836` | `0.3218` | `0.241` | `0` |
| `7x+1` | `2.0378` | `2.7544` | `0.1232` | `0.6724` | `0.0275` | `1.4520` | `0.8076` | `0.216` | `0` |
| `F2[t]` | `2.0378` | `2.7573` | `0.1189` | `0.0000` | `0.0000` | `0.0000` | `0.0000` | `0.000` | `0` |
| `SyncVM3(0.25)` | `2.0395` | `2.7469` | `0.1219` | `0.8064` | `0.3047` | `0.7816` | `0.5853` | `8.679` | `1452` |
| `Geom(1/2)` | `2.0374` | `2.7531` | `0.1186` | `0.6491` | `0.5465` | `0.8566` | `0.4977` | `16.177` | `1855` |
| `IID-Carry(a3)` | `2.0359` | `2.7574` | `0.1263` | `0.6744` | `0.5161` | `0.7821` | `0.5863` | `14.940` | `1579` |

**Channel B two-sample $Z$-scores (`3x+1` vs all 6 non-`3x+d` controls) `[C]`:**

| Comparison | `Z(B1_Petr)` | `Z(B2_AJSg)` | `Z(B3_ThHt)` | Geometric / Dynamical Mechanism |
|---|---:|---:|---:|---|
| `3x+1` vs `5x+1` | `+1223.06` | `-1.78` | `-271.45` | Sturmian slope $\beta_3 \approx 0.585$ vs $\beta_5 \approx 0.322$ (distinct Jacobian geodesic & `(0,0)` density) |
| `3x+1` vs `7x+1` | `+1983.38` | `-7.36` | `-127.70` | Sturmian slope $\beta_3 \approx 0.585$ vs $\beta_7 \approx 0.807$ (`(1,1)` vs `(0,1)` balance) |
| `3x+1` vs `F2[t]` | `+8776.79` | `+289.89` | `+723.28` | Exact $\mathbb{F}_2[t]$ Petri-cone $\Theta_{\mathrm{null}}$ & origin Jacobian lock (`0.0000`) |
| `3x+1` vs `SyncVM3(0.25)` | `+169.12` | `-46.09` | `+5.19` | Phase decoherence admits `(0,0)` $\Theta_{\mathrm{null}}$ hits & diffusive Jacobian drift |
| `3x+1` vs `Geom(1/2)` | `+237.78` | `-46.73` | `-11.21` | Unbiased i.i.d. carry vs Sturmian bounded-remainder trajectory |
| `3x+1` vs `IID-Carry(a3)` | `+243.57` | `-49.20` | `+3.71` | Rate-matched i.i.d. carry (`60.96x` larger `Var(S_64)`, `19.5x` larger Siegel energy) |

**Instrument 2 Audit Summary `[C]`:**
- Overflows / underflows / carry-range / Collatz Sturmian violations / $\mathbb{F}_2[t]$ lock errors / self-audit errors: **`0 / 0 / 0 / 0 / 0 / 0`**.
- Carry-sum variance collapse (`IID-Carry / 3x+1`): **`60.96x`** (`Var_3x+1 = 0.2451` vs theory `0.2461`; `Var_IID = 14.940` vs theory `15.538`).
- Bulk $d$-blindness across all six `3x+d` maps: **`max|Z_A| = 1.81`, `max|Z_B| = 2.45`** (all 12 ensembles on Channel A: **`max|Z_A| = 2.68`**).
- Minimum Channel B separation vs all 6 non-`3x+d` controls: **`169.12` sigma**.

---

## 4. Complete `413`-Cycle Primitive Atlas (Instrument 3, `[P3]`)

### 4.1 Canonical Census & Algebraic Absence of `3x-d StratA` (`[P3a]`, `[C]`)

Enumerating all primitive positive odd cycles of $T_{q,d}$ with $q \in \{3,5,7\}$, odd $|d| \le 199$, $\gcd(q,d)=1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, and $L \ge 5$, partitioned into **StratA** ($x_{\min} < |d|$) and **StratB** ($x_{\min} > |d|$), reproduces the exact canonical atlas `[C]`:
- **Total primitive cycles:** `413` (`max_L = 167`, `max_S = 393`, $\sum L_c = 6{,}430$, non-trivial cyclic shifts $\sum (L_c - 1) = 6{,}017$).
- **Disjoint strata:** `11` non-empty strata (`3x-d StratA` = `0`); pooled **`3x±d ALL StratB`** = `41 + 79 = 120` cycles.
- **Theorem `[P3a]` (Exact Absence of `3x-d StratA`) `[P]`:** If $x_{\min}$ is the minimum element of a positive cycle of $T_{3,-|d|}(x) = (3x - |d|)/2^v$, then $v \ge 1$ forces $x_{\min} \le T_{3,-|d|}(x_{\min}) \le (3x_{\min} - |d|)/2 \implies x_{\min} \ge |d|$. Primitivity $\gcd(x_{\min}, |d|) = 1$ with $L \ge 5$ rules out $x_{\min} = |d|$ (a 1-cycle), proving $x_{\min} > |d|$ for every primitive `3x-d` cycle (`0` StratA cycles). For $q \in \{5, 7\}$, $(qx - |d|)/2 \ge x$ only requires $x \ge |d|/(q-2)$, permitting StratA cycles for `5x-d` (`10`) and `7x-d` (`4`). $\blacksquare$

### 4.2 Eight Strictly Cyclic-Rotation-Invariant Algebraic-Curve Observables

For each cycle valuation word $\mathbf{v} = (v_0, \dots, v_{L-1})$ with centered values $w_k = v_k - S/L$ (indices modulo $L$):
1. **`O1_RRh1` (Exact Cyclic Riemann–Roch Speciality on Smooth Fermat Quintic $C_5(\mathbb{F}_{11})$, $g=6$):** $\frac{1}{L}\sum_{k=0}^{L-1} h^1(D_k)$ for $D_k = P(v_k) + P(v_{k+1}) + P(v_{k+2}) + P(v_{k+3})$, computed via exact $4\times 6$ quadric-jet rank over $\mathbb{F}_{11}$ (precomputed across all $15^4 = 50{,}625$ degree-$4$ divisors).
2. **`O2_BNrh` (Exact Cyclic Brill–Noether Number $\rho(3, r, 3)$ on Hyperelliptic $C_3(\mathbb{F}_{13})$, $g=3$):** $\frac{1}{L}\sum_{k=0}^{L-1} \rho(3, r(D_k), 3)$ for $D_k = P(v_k) + \iota(P(v_{k+1})) + P(v_{k+2})$ on $y^2 = x^7 + x + 1$, where $\rho = 3 - r(r+1)$ drops from `3` (generic) to `1` (special $W_3^1$) whenever $D_k$ acquires a hyperelliptic $g_2^1$ conjugate pair $P + \iota(P)$.
3. **`O3_Petr` (Cyclic Genus-$4$ Canonical Petri $\mu_0$ Spectral Energy):** $\frac{1}{L}\sum_{k=0}^{L-1} \log\!\left(1 + \frac{\|\mu_0^{(k)}\|_F^2}{0.25 + (\det\mu_0^{(k)})^2}\right)$ for local genus-$4$ canonical ruling deformations parameterized by $(w_k, w_{k+1}, w_{k+2})$.
4. **`O4_AJLp` (Cyclic Genus-$2$ Abel–Jacobi Closed-Loop Siegel-Metric Variance):** Form the closed centered loop $Z_m = \sum_{j<m}(\mathbf{a}_2(v_j) - \bar{\mathbf{a}}_2) \in \mathbb{C}^2$ using exact Abel–Jacobi integrals $\mathbf{a}_2(v) = \mathrm{AJ}_{C_2}(P_v - P_0)$, center by its barycenter $\tilde{Z}_m = Z_m - \bar{Z}$, and evaluate $\frac{1}{L}\sum_{m=0}^{L-1}\|\tilde{Z}_m\|_{\mathrm{Siegel},\Omega_2}^2$.
5. **`O5_Thta` (Cyclic Genus-$2$ Riemann Theta-Divisor Log-Height):** $\frac{1}{L}\sum_{m=0}^{L-1}\big(-\log|\theta(\tilde{Z}_m/\sqrt{L} + z_{\mathrm{base}}; \Omega_2)|\big)$ measuring proximity of the closed Abel–Jacobi loop to the Riemann theta divisor $\Theta = W_1(C_2) \subset \mathrm{Jac}(C_2)$.
6. **`O6_SglE` (Cyclic Genus-$3$ Abel–Jacobi Siegel-Dirichlet Harmonic Energy):** Normalized Douglas–Dirichlet energy $H_L^{-1}\sum_{\Delta=1}^{\lfloor L/2\rfloor}\sin^{-2}(\pi\Delta/L)\cdot\frac{1}{L}\sum_{k=0}^{L-1}\|\mathrm{AJ}_{C_3}(P_{v_k}) - \mathrm{AJ}_{C_3}(P_{v_{k+\Delta}})\|_{\mathrm{Siegel},\Omega_3}^2$ in $\mathrm{Jac}(C_3)$.
7. **`O7_NthQ` (Cyclic Max Noether $\mathrm{Sym}^2 H^0(K_C)$ Canonical Quadric-Independence Log-Determinant):** Projective canonical points $\hat{\mathbf{c}}_k \in S^2 \to \mathbb{P}^2$ mapped via the 2-Veronese embedding $\nu_2 : \mathbb{P}^2 \to \mathbb{R}^6$, evaluating $\frac{1}{L}\sum_{k=0}^{L-1}\frac{1}{2}\log\det(0.05 I_5 + V_k V_k^T)$ on consecutive 5-tuples.
8. **`O8_Wron` (Cyclic Canonical Weierstrass Wronskian Osculation Height on $\mathbb{P}^2$):** $\frac{1}{L}\sum_{k=0}^{L-1}\log(1 + W_k^2)$ where $W_k = \det[\gamma_{k-1}, \gamma_k, \gamma_{k+1}]$ vanishes at discrete canonical flex/collinear triples ($h^1 = 1$).

### 4.3 Self-Audits & Positive Control `[C]`

- **Cyclic-Shift Invariance Audit:** **`0 / 6,017` shift errors** across all 413 cycles and all 8 observables; maximum relative shift discrepancies: `O1=0.0e+00`, `O2=0.0e+00`, `O3=9.0e-16`, `O4=4.2e-16`, `O5=8.9e-17`, `O6=8.7e-19`, `O7=7.0e-16`, `O8=2.1e-16`.
- **Sorted-Multiset Positive Control (`413` cycles sorted vs permutation null $\mathcal{P}(\mathbf{v})$, `M_MC = 300`):**
  `O1_RRh1 = +81.3`, `O2_BNrh = -44.9`, `O3_Petr = +47.5`, `O4_AJLp = +78.6`, `O5_Thta = -81.5`, `O6_SglE = -56.7`, `O7_NthQ = -68.5`, `O8_Wron = -41.3` $\implies$ **`8 / 8` arrangement sensitivity confirmed** (`|Z| \ge 41.3` on every single observable).

### 4.4 Full `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls) `[C]`

Each cycle is evaluated against `M_MC = 300` independent draws from:
- **$\mathcal{P}(\mathbf{v})$:** Uniform random permutation of the cycle's observed valuation multiset $\{v_0, \dots, v_{L-1}\}$.
- **$\mathcal{G}(L, S)$:** Uniform random positive composition of $S$ into $L$ parts (exact conditional $\mathrm{Geom}(1/2)^L \mid \sum v_k = S$).

#### Table 4A — Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum | `n` | `O1_RRh1` | `O2_BNrh` | `O3_Petr` | `O4_AJLp` | `O5_Thta` | `O6_SglE` | `O7_NthQ` | `O8_Wron` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d StratA` | 92 | `+0.34` | `-0.16` | `+0.70` | `+1.56` | `-1.52` | `-0.58` | `+0.07` | `-1.01` |
| `3x+d StratB` | 41 | `-0.88` | `-0.00` | `-0.62` | `-1.41` | `+1.43` | `+1.13` | `+1.38` | `+0.43` |
| `3x-d StratB` | 79 | `-0.38` | `+1.12` | `-0.67` | `-0.11` | `+0.11` | `+0.48` | `+0.35` | `-0.19` |
| `5x+d StratA` | 34 | `+0.31` | `+0.01` | `+0.14` | `+0.03` | `-0.01` | `-0.19` | `-0.94` | `-0.26` |
| `5x+d StratB` | 74 | `+0.53` | `-0.65` | `+0.27` | `+1.07` | `-1.05` | `-0.47` | `-0.09` | `-1.98` |
| `5x-d StratA` | 10 | `-1.19` | `+1.36` | `-0.63` | `-0.30` | `+0.33` | `+0.62` | `+0.42` | `-0.13` |
| `5x-d StratB` | 21 | `-0.40` | `-0.10` | `+1.57` | `+3.28` | `-3.24` | `-2.13` | `-2.66` | `-0.93` |
| `7x+d StratA` | 10 | `+0.43` | `+1.75` | `-0.68` | `-0.38` | `+0.38` | `+0.43` | `+0.61` | `-0.27` |
| `7x+d StratB` | 6 | `-0.57` | `-0.76` | `+1.94` | `+2.41` | `-2.36` | `-1.64` | `-0.60` | `-0.53` |
| `7x-d StratA` | 4 | `+0.16` | `-0.87` | `+1.77` | `+0.69` | `-0.76` | `-1.38` | `+0.87` | `-0.27` |
| `7x-d StratB` | 42 | `-0.38` | **`-3.82`** | `+0.68` | `+1.10` | `-1.13` | `-0.90` | `-0.86` | `-0.53` |
| **`3x±d ALL StratB`** *(pooled)* | **120** | `-0.80` | `+0.92` | `-0.91` | `-0.91` | `+0.92` | `+1.05` | `+1.10` | `+0.10` |

#### Table 4B — Conditional Geometric Null $\mathcal{G}(L, S)$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum | `n` | `O1_RRh1` | `O2_BNrh` | `O3_Petr` | `O4_AJLp` | `O5_Thta` | `O6_SglE` | `O7_NthQ` | `O8_Wron` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d StratA` | 92 | `+0.69` | `+0.21` | `+0.87` | `+1.68` | `-1.64` | `+0.17` | `+0.57` | `-0.05` |
| `3x+d StratB` | 41 | `-0.06` | `-0.59` | `-0.65` | `-0.88` | `+1.02` | `+1.27` | `+1.13` | `+1.27` |
| `3x-d StratB` | 79 | `-0.19` | `+1.00` | `-0.38` | `+0.09` | `-0.07` | `-0.03` | `+0.22` | `-0.07` |
| `5x+d StratA` | 34 | `+0.13` | `+0.33` | `+0.43` | `+0.95` | `-0.85` | `+1.70` | `-0.87` | `+1.21` |
| `5x+d StratB` | 74 | `+0.61` | `-0.70` | `-0.21` | `-0.00` | `-0.13` | `-1.02` | `+0.45` | `-1.75` |
| `5x-d StratA` | 10 | `-0.36` | `-0.16` | `-1.03` | `-0.24` | `+0.31` | `+1.39` | `+0.16` | `+0.69` |
| `5x-d StratB` | 21 | `+0.80` | `-0.32` | `+1.06` | `+2.39` | `-2.40` | `-1.35` | `-2.38` | `-0.66` |
| `7x+d StratA` | 10 | `-0.13` | `+0.99` | `-0.78` | `+0.10` | `-0.15` | `+0.68` | `+0.52` | `-0.44` |
| `7x+d StratB` | 6 | `+0.03` | `-0.08` | `+1.21` | `+1.28` | `-1.31` | `-0.95` | `+0.23` | `-0.20` |
| `7x-d StratA` | 4 | `+0.29` | `-0.35` | `+1.78` | `+0.36` | `-0.49` | `-0.32` | `+1.56` | `-0.30` |
| `7x-d StratB` | 42 | `+1.10` | `-2.72` | `+0.58` | `-0.71` | `+0.67` | `-2.23` | `-0.71` | `-1.09` |
| **`3x±d ALL StratB`** *(pooled)* | **120** | `-0.19` | `+0.46` | `-0.69` | `-0.44` | `+0.54` | `+0.72` | `+0.84` | `+0.68` |

### 4.5 Exact Resolution of the Sole Sub-Bonferroni Cell (`7x-d StratB / O2_BNrh = -3.82`): Theorem `[P3b]`

Across the full `176`-cell disjoint matrix:
- **Exact two-sided $m = 176, \alpha = 0.01$ Bonferroni cutoff (`4.026`):** **`0 / 176` hits** (`P(v)` `max|Z| = 3.82`, `G(L,S)` `max|Z| = 2.72`).
- **Pre-specified looser `3.574` cutoff:** **`1 / 176` hit** — exclusively `7x-d StratB / O2_BNrh` under $\mathcal{P}(\mathbf{v})$ ($Z = -3.82$; under $\mathcal{G}(L,S)$ it drops to $Z = -2.72$).
- **All `3x±d` strata (`48` disjoint cells + `16` pooled `3x±d ALL StratB` cells):** **`0 / 64` hits** (`max|Z| = 1.68` disjoint, `max|Z| = 1.10` pooled).

Rather than dismissing `7x-d StratB / O2_BNrh = -3.82` as noise, we prove its **exact elementary arithmetic origin** — which has nothing to do with algebraic curves or $q = 3$:

**Theorem `[P3b]` (Mod-$3$ Bohm–Sontag Parity-Adjacency Selection on `7x-47` & `7x-141`) `[P]`:**
Let $\mathbf{v} = (v_0, \dots, v_4)$ be any positive integer cycle of $T_{7,-d}$ with length $L = 5$, valuation sum $S = 14$, and $d \in \{47, 141\}$. Then $\mathbf{v}$ contains **exact two odd valuations, and those two odd valuations MUST be cyclically adjacent** (equivalently, the three even valuations are also cyclically adjacent).

**Proof `[P]`:**
Since $7^5 - 2^{14} = 16807 - 16384 = 423 = 9 \cdot 47 = 3 \cdot 141$, the Bohm–Sontag cycle identity
$$x_0 = \frac{d \cdot C(\mathbf{v})}{7^5 - 2^{14}} = \frac{d \cdot C(\mathbf{v})}{423}, \qquad C(\mathbf{v}) = \sum_{j=0}^{4} 7^{4-j} 2^{v_0 + \dots + v_{j-1}},$$
requires $3 \mid C(\mathbf{v})$ whenever $d \in \{47, 141\}$. Reducing modulo $3$ using $7 \equiv 1 \pmod 3$ and $2 \equiv -1 \pmod 3$ gives
$$C(\mathbf{v}) \equiv \sum_{j=0}^{4} p_j \pmod 3, \qquad p_j := (-1)^{v_0 + \dots + v_{j-1}} \in \{+1, -1\}.$$
Because $S = 14$ is even, the 5-tuple $(p_0, \dots, p_4)$ has an odd sum in $\{-5, -3, -1, +1, +3, +5\}$, so $3 \mid \sum_{j=0}^4 p_j$ holds **if and only if** $\sum_{j=0}^4 p_j \in \{-3, +3\}$ — i.e., four entries of $(p_0, \dots, p_4)$ share one sign and a single entry has the opposite sign. Moving cyclically around $(p_0, \dots, p_4)$, the sign flips **exactly twice**, immediately entering and leaving that singleton entry. Since $p_{j+1}/p_j = (-1)^{v_j}$, each sign flip corresponds to an odd valuation $v_j$, forcing exactly two odd valuations that are **cyclically adjacent**. $\blacksquare$

**Computational Audit `[P3b]` `[C]` (Instrument 3):**
- `39 / 42` (`92.9%`) of all cycles in `7x-d StratB` belong to $d \in \{-47, -141\}$, and `34` of those have $(L, S) = (5, 14)$.
- **`34 / 34` (`100%`, `0` errors)** of those $(L, S) = (5, 14)$ cycles have exactly two cyclically adjacent odd valuations!
- Because `O2_BNrh` triggers $W_3^1$ hyperelliptic conjugate pairs whenever adjacent valuations match ($v_k = v_{k+1}$), forcing the two odd valuations and three even valuations into adjacent blocks inflates adjacent equal-valuation pairs in `7x-d StratB` mechanically (`Z = -3.82` under $\mathcal{P}(\mathbf{v})$). For $q = 3$, $2^S - 3^L \equiv 2^S \not\equiv 0 \pmod 3$ for every $(L, S)$, so this mod-$3$ divisibility channel is **strictly impossible for `3x±d`**.

---

## 5. Epistemic Conclusion & Structural Synthesis

Wave 203A-A (`C477`, Elimination Filter Test `508`) conclusively eliminates **Algebraic Curves (Riemann–Roch, Brill–Noether $\rho(g,r,d)$, Gieseker–Petri $\mu_0$, Max Noether $\mu_2$, Abel–Jacobi / Jacobian Period Lattices $\Omega \in \mathcal{H}_g$, Riemann Theta Divisors $\Theta$, and Weierstrass Wronskians)** as a Collatz cycle-obstruction or $d$-distinguishing mechanism **`[R]`**:

1. **Exact foundational certification `[C]`:** Exact Riemann–Roch (`415 / 415` checks, `0` errors across Klein quartic, Fermat quartic, Fermat quintic, and hyperelliptic $g = 2, 3, 4$), Clifford's theorem (strict on non-hyperelliptic plane curves, exact equality on hyperelliptic $k g_2^1$), exact Petri injectivity vs failure ($\ker\mu_0 = 0$ on Klein/Fermat quartics and smooth genus-$4$ $Q\cap K$; $\ker\mu_0 = 1$ on genus-$4$ $\Theta_{\mathrm{null}}$ and Fermat quintic $g_4^1$ at $\rho=0$; $\ker\mu_0 = \binom{3}{2}=3$ on quintic $g_5^2$; $\ker\mu_0 = k(g-1-k) = -\rho$ on hyperelliptic $k g_2^1$; Max Noether $\ker\mu_2 = \binom{g-1}{2}$), and complex Abel's theorem to `5.9e-16` on $g = 2, 3$.
2. **Exact $2$-adic & prime-affine rigidity `[P1a]`, `[P1b]`:** Every $2$-adic Riemann–Roch/Abel–Jacobi functional is strictly conjugated to the universal de Bruijn shift $D_k$ across all odd $(q, d)$ (`0` errors, `maxAJDiff = 2.22e-16`), and every odd-prime Schreier Jacobian/spectral-curve functional at $p \nmid 2qd$ is strictly invariant across `3x+1 == 3x-1 == 3x+5` (`0` errors, `maxDiff = 2.27e-14`) while separating `5x+1`, `7x+1`, and Abelian `3x+p` (`10/10` primes oriented).
3. **High-altitude bulk dichotomy `[P2]`:** At 512-bit altitude, MSB-carry Petri-cone, Abel–Jacobi Siegel-metric, and Riemann-theta observables separate `3x+d` from all six non-`3x+d` controls by **`169.12` to `8776.79` sigma** with `60.96x` carry-sum variance collapse and exact `0.0000` $\mathbb{F}_2[t]$ locking, while remaining strictly $d$-blind across all six `3x+d` maps (`max|Z_A| = 1.81`, `max|Z_B| = 2.45`).
4. **Complete `413`-cycle primitive atlas null `[P3]`:** Across all `413` canonical primitive cycles (`0 / 6,017` shift errors, `8/8` positive-control sensitivity `|Z| \in [41.3, 81.5]`), **`0 / 176` disjoint cells pass the exact two-sided Bonferroni threshold `4.026`**, all `64` `3x±d` cells (disjoint + pooled `120`-cycle `3x±d ALL StratB`) stay within `|Z| <= 1.68`, and the sole `7x-d StratB` cell at `Z = -3.82` is proved `[P3b]` (`34/34` exact) to be an elementary mod-$3$ Bohm–Sontag parity-adjacency artifact of $7^5 - 2^{14} = 423 = 9\cdot 47 = 3\cdot 141$ that is algebraically impossible for $q = 3$.

---

## Part II: Continent `C478` (Test `509`) — Demazure Characters, Bott–Samelson Resolutions, Springer Fibers & GKM Localization

# Wave 203A-B (`C478`, Elimination Filter Test `509`): Demazure Characters, Bott–Samelson Resolutions, Springer Fibers ($\mathcal{B}_u$), Borel–Weil–Bott & Equivariant Localization (ABBV / GKM) on Flag Varieties $G/B$ Applied to the Collatz Map

**Verdict:** **`[R]` REFUTED / ELIMINATED** as a cycle-obstruction or $d$-discriminating mechanism for $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ (specifically $3x+1$ vs $3x-1, 3x+5, \dots$).  
**Replay Verification:** `3` standalone strict-C11 instruments (`inst1_demazure_springer.c`, `inst2_bulk_demazure.c`, `inst3_cycle_demazure.c`) compiled via `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary: **`0` total errors**, **`4.568s`** total wall-clock time (`0` Lean LOC touched).

---

## 1. Executive Summary & Epistemic Ledger

We test the virgin (`[0-HIT]`) representation-theoretic and equivariant-geometric bridge connecting **flag varieties** $\mathrm{Fl}_n = \mathrm{GL}_n(\mathbb{C})/B$—specifically **Demazure operators & character formulas**, **Bott–Samelson resolutions & Hecke $\mathcal{H}_q(S_n)$ pushforwards**, **Borel–Weil–Bott vanishing/sign theorems**, **Springer fibers $\mathcal{B}_\mu$ (Hotta–Springer / Kostka–Foulkes charge vs Spaltenstein–Shimomura affine-cell pavings)**, and **Atiyah–Bott–Berline–Vergne (ABBV) equivariant localization on GKM Bruhat moment graphs**—to the generalized Syracuse map $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$.

| Claim ID | Tag | Statement | Quantitative Evidence |
| :--- | :--- | :--- | :--- |
| **Algebraic Foundations** | `[C]` | Exact Demazure algebra ($\mathrm{Fl}_3$–$\mathrm{Fl}_5$), Weyl dimension, Borel–Weil–Bott, Bott–Samelson $\mathcal{H}_q(S_4)$, all 29 Springer fibers $\mathcal{B}_\mu$ ($n \le 6$, Charge-KF $\equiv$ Spaltenstein paving), 681 GKM edges & 0-remainder ABBV/K-ABBV localization | `0` errors across all exact audits (`inst1_demazure_springer.c`) |
| **Theorem 1 (`[P1a]`)** | `[P]` `[C]` | **Exact $2$-Adic Conjugacy Rigidity:** All odd $(q,d)$ induce strictly isomorphic $2$-adic valuation ruler words and $k$-step parity-vector Demazure/Bott–Samelson monodromies | `496/496` affine checks + exact $Q_{q,d}^{(k)}$ bijections ($k=3\dots 7$, 5 maps), `0` errors |
| **Theorem 2 (`[P1b]`)** | `[P]` `[C]` | **Exact Prime-Affine Schreier Rigidity:** $\tau_d(x) = dx \pmod p$ yields exact isomorphism $\Gamma_p(3,1) \cong \Gamma_p(3,-1) \cong \Gamma_p(3,5)$ for all $p \nmid 3d$; Abelian `3x+p` splits $\{0\} \sqcup \mathbb{F}_p^\times$; inverse-slope duality $q_1 q_2 \equiv 4 \pmod p$ explains symmetrized coincidences at $p=11, 17$ | `10/10` primes $p \in [11, 43]$, `max_spec_err = 1.67e-15`, `9/10` sep vs `5x+1` & `7x+1`, `10/10` Abelian split, `0` errors |
| **Theorem 3 (`[P2a]`)** | `[P]` `[C]` | **Exact $\mathrm{Fl}_3$ Sturmian Bott–Samelson Saturation & Hecke Fiber-10 Law:** Every 4-factor of a mechanical Sturmian word with slope $\beta \in (1/2, 3/5)$ saturates $w_0 \in S_3$ with exact defect $\equiv 1$, and every 6-factor has exact $\mathcal{H}_{q=1}(S_3)$ fiber Euler characteristic $P_{\mathbf{i}_6, w_0}(1) \equiv 10$ ($\ln 10 \approx 2.3026$); $\mathbb{F}_2[t]$ locks at defect $3$, $\dim \mathcal{B}_{(64)} = 0$, $P = 32$ ($5\ln 2$) | `12,000/12,000` 512-bit windows across 6 `3x+d` maps (`0` violations), `61.6x` $\mathrm{Var}(S_{64})$ collapse, `min sep = 168.78 sigma` vs all 6 non-`3x+d` controls, `0` overflows |
| **Bulk $d$-Blindness (`[P2b]`)** | `[C]` `[R]` | **High-Altitude Bulk $d$-Blindness:** All six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) are statistically indistinguishable on both Channel A (valuation Demazure/GKM) and Channel B (carry Bott–Samelson/Springer/Hecke) | `max|Z_A| = 2.61`, `max|Z_B| = 0.87`; all-12 Channel A universality `max|Z_A| = 3.68` |
| **Cycle Atlas (`[P3]`)** | `[C]` `[R]` | **Complete 413-Cycle Primitive Atlas Elimination:** 8 strictly cyclic-rotation-invariant Demazure/BS/BWB/Springer/GKM observables pass every invariance (`0/6,017`) and sensitivity (`8/8`, sorted-multiset $|Z| \in [12.7, 153.7]$) audit, yet show zero cycle-level signal on `3x±d` and zero 176-cell hits at exact two-sided $\alpha=0.01$ Bonferroni (`4.026`) | `3x±d ALL StratB` ($N=120$): `max|Z| = 1.52` ($\mathcal{P}(\mathbf{v})$), `1.13` ($\mathcal{G}(L,S)$); `0/176` hits $\ge 4.026$; sole cell $\ge 3.574$ (`7x-d StratB / O1_DemL = -3.78` vs `-0.33` under $\mathcal{G}$) traced to `37/42` $(L=5,S=14)$ $7^5-2^{14}=9\cdot 47$ boundary circuits |

---

## 2. Instrument 1: Exact Flag-Variety Mathematics & Collatz Algebraic Rigidity (`[P1a]`, `[P1b]`)

### 2.1 Exact Verification of Flag-Variety Pillars (`[C]`)

All algebraic computations in `inst1_demazure_springer.c` execute in exact 64/128-bit integer and sparse multivariate polynomial arithmetic over $\mathbb{Z}[x_1,\dots,x_n]$ (`0` floating-point approximations in any algebraic identity):

1. **Demazure Operators & Isobaric Divided-Difference Algebra on $\mathrm{Fl}_3, \mathrm{Fl}_4, \mathrm{Fl}_5$:**  
   With $\pi_i(f) = \frac{x_i f - x_{i+1} s_i(f)}{x_i - x_{i+1}}$, we verified to `0` errors:
   - Exact polynomial definition $(x_i - x_{i+1})\pi_i(f) = x_i f - x_{i+1} s_i(f)$ (`36/36` monomial-generator checks),
   - Exact $0$-Hecke idempotence $\pi_i^2 = \pi_i$ (`36/36`),
   - Exact braid relation $\pi_i \pi_{i+1} \pi_i = \pi_{i+1} \pi_i \pi_{i+1}$ (`24/24`) and far-commutation $\pi_i \pi_j = \pi_j \pi_i$ for $|i-j| \ge 2$ (`16/16`),
   - Exact **Demazure Character Formula** $\pi_{w_0}(x^\lambda) = s_\lambda(x)$ (verified $S_n$-symmetry and exact agreement with the **Weyl Dimension Formula** $s_\lambda(1,\dots,1) = \prod_{1\le i<j\le n}\frac{\lambda_i - \lambda_j + j - i}{j - i}$ on `11/11` dominant weights across $\mathrm{Fl}_3, \mathrm{Fl}_4, \mathrm{Fl}_5$),
   - Exact **Borel–Weil–Bott Theorem** on all $4^3 = 64$ weights $\lambda \in \{0,1,2,3\}^3$ on $\mathrm{Fl}_3$: exact vanishing $\pi_{w_0}(x^\lambda) \equiv 0$ on all `28` singular shifted weights ($\lambda + \rho$ with repeated entry) and exact signed Schur character $(-1)^{\ell(w)} s_{w(\lambda+\rho)-\rho}(x)$ on all `36` regular weights.

2. **Bott–Samelson Pushforward ($K$-Theory vs Hecke $\mathcal{H}_q(S_4)$ Multiplicity Blowup):**  
   On `9` reduced and non-reduced Bott–Samelson words $\mathbf{i} = (i_1,\dots,i_\ell)$ in $S_4$:
   - **$K$-theoretic pushforward** $R\pi_{\mathbf{i}*} \mathcal{O}_{Z_{\mathbf{i}}} = \mathcal{O}_{X_{w(\mathbf{i})}}$: $\pi_{\mathbf{i}}(1) \equiv 1$ identically (`0` blowup on non-reduced words).
   - **$q$-augmented $0$-Hecke Demazure blowup** $\tilde{\pi}_i = 2\pi_i$: $\tilde{\pi}_{\mathbf{i}}(x^\rho) / \tilde{\pi}_{w(\mathbf{i})}(x^\rho) = 2^{\mathrm{def}(\mathbf{i})}$ identically, where $\mathrm{def}(\mathbf{i}) = \ell(\mathbf{i}) - \ell(w(\mathbf{i}))$.
   - **Exact Hecke $\mathcal{H}_q(S_4)$ Bott–Samelson decomposition** $B_{\mathbf{i}} = \prod_{k=1}^\ell (T_{i_k} + 1) = \sum_{u \le w(\mathbf{i})} P_{\mathbf{i},u}(q) T_u$:
     - Total Euler characteristic $\sum_u P_{\mathbf{i},u}(1) = \chi(Z_{\mathbf{i}}) = 2^{\ell(\mathbf{i})}$ (`9/9`),
     - Birationality $P_{\mathbf{i}, w(\mathbf{i})}(q) \equiv 1$ on all reduced words (`(0,1,2)`, `(0,1,0)`, `w_0 = (0,1,2,0,1,0)`),
     - Exact $2^{\mathrm{def}}$ fiber blowup $P_{\mathbf{i}, w(\mathbf{i})}(1) = 2^{\mathrm{def}}$ on consecutive/single-defect non-reduced words (`(0,0) -> 2`, `(0,0,0) -> 4`, `(0,1,0,0) -> 2`, `(0,1,0,1) -> 2`, `(0,1,2,0,1,2) -> 2`),
     - Exact **Kazhdan–Lusztig splitting** on `(0,1,0,1,0)` ($\mathrm{def}=2$): $B_1 B_2 B_1 B_2 B_1 = ((1+q)^2 + q) C_{w_0} + q^2 B_1$, giving leading polynomial $P_{\mathbf{i}, w_0}(q) = q^2 + 3q + 1$ and fiber Euler characteristic $5$ at $q=1$ (strictly exceeding $2^2 = 4$).
   - The 6-point rational $\mathrm{Fl}_3$ Demazure evaluator (used in Instrument 3) matched exact symbolic $\pi_{\mathbf{i}}(x^\lambda)$ to `< 1e-10` on `12/12` word-weight pairs.

3. **Exact Springer Fibers $\mathcal{B}_\mu$ ($\mathrm{GL}_n$, $n = 1 \dots 6$):**  
   Across **all `29` partitions** $\mu \vdash n$ ($n = 1 \dots 6$), we computed the even-degree Poincaré polynomial $P_q(\mathcal{B}_\mu) = \sum_{k \ge 0} \dim H^{2k}(\mathcal{B}_\mu, \mathbb{Q})\, q^k$ by two completely independent exact algorithms:
   - **Hotta–Springer / Kostka–Foulkes representation formula:** $P_q(\mathcal{B}_\mu) = \sum_{\lambda \vdash n} f^\lambda \widetilde{K}_{\lambda, \mu}(q)$, where $f^\lambda$ is the hook-length dimension and $\widetilde{K}_{\lambda, \mu}(q) = \sum_{T \in \mathrm{SSYT}(\lambda,\mu)} q^{n(\mu) - \mathrm{charge}(T)}$ is enumerated via the exact Lascoux–Schützenberger reading-word charge statistic;
   - **Spaltenstein–Shimomura affine-cell paving recursion:** projecting $\mathcal{B}_\mu \to \mathbb{P}(\ker u)$ gives $P_q(\mathcal{B}_\mu) = \sum_{k: m_k > 0} q^{r_{k+1}} \frac{1-q^{m_k}}{1-q} P_q(\mathcal{B}_{\mu^{(k)}})$ where $m_k$ is the multiplicity of Jordan block size $k$ and $r_{k+1} = \sum_{j > k} m_j$.
   Both polynomials agreed coefficient-by-coefficient (`0` errors across all 29 partitions), simultaneously verifying $\chi(\mathcal{B}_\mu) = \binom{n}{\mu_1,\dots,\mu_k}$, $\dim_{\mathbb{C}} \mathcal{B}_\mu = n(\mu) = \sum_i (i-1)\mu_i$, connectedness $\dim H^0 = 1$, and Spaltenstein's irreducible-component count $[q^{n(\mu)}]P_q(\mathcal{B}_\mu) = f^\mu$. Representative $\mathrm{GL}_6$ fibers:
   - Regular $\mu=(6)$: $\dim=0$, $\chi=1$, $f^\mu=1$, $P_q = 1$;
   - Subregular hook $\mu=(5,1)$: $\dim=1$, $\chi=6$, $f^\mu=5$, $P_q = 1+5q$;
   - Two-row $\mu=(3,3)$: $\dim=3$, $\chi=20$, $f^\mu=5$, $P_q = 1+5q+9q^2+5q^3$;
   - Hook $\mu=(3,1,1,1)$: $\dim=6$, $\chi=120$, $f^\mu=10$, $P_q = 1+5q+14q^2+29q^3+35q^4+26q^5+10q^6$;
   - Zero nilpotent $\mu=(1^6)$ ($\mathcal{B}_{(1^6)} = \mathrm{Fl}_6$): $\dim=15$, $\chi=720$, $f^\mu=1$, palindromic $P_q = \prod_{j=1}^6 \frac{1-q^j}{1-q}$.

4. **Exact ABBV Equivariant Localization & GKM Bruhat Moment Graph ($\mathrm{Fl}_3, \mathrm{Fl}_4, \mathrm{Fl}_5$):**  
   At generic integer torus parameters $t = (2, 5, 11, 17, 23)$:
   - **GKM edge divisibility:** $(t_{w(i)} - t_{w(j)}) \mid (f(w\cdot t) - f(w t_{ij}\cdot t))$ verified with `0` remainder across all $9 + 72 + 600 = 681$ undirected GKM edges of $\mathrm{Fl}_3, \mathrm{Fl}_4, \mathrm{Fl}_5$;
   - **Cohomological ABBV pushforward:** $\sum_{w \in S_n} \frac{f(w\cdot t)}{\prod_{i<j}(t_{w(i)} - t_{w(j)})} = \partial_{w_0}(f)(t)$ verified with exact `0` remainder upon division by the Vandermonde $\Delta(t)$ (`9/9` checks: vanishing for $\deg f < \binom{n}{2}$, exact `1` for $x^\delta$, exact Schur polynomial $s_\lambda(t)$ for $x^{\lambda+\delta}$);
   - **$K$-theoretic ABBV = Demazure character:** exact identity $\sum_{w \in S_n} \frac{t^{w\cdot \lambda}}{\prod_{i<j}(1 - t_{w(j)}/t_{w(i)})} = \pi_{w_0}(t^\lambda) = s_\lambda(t)$ verified to `0` errors on $\mathrm{Fl}_3, \mathrm{Fl}_4, \mathrm{Fl}_5$.

---

### 2.2 Theorem 1 (`[P1a]`): Exact $2$-Adic Ruler-Word & Parity-Vector Demazure/Bott–Samelson Rigidity

> **Theorem 1 (`[P1a]`, `[P]`).** *Let $(q_1, d_1)$ and $(q_2, d_2)$ be any two pairs of odd integers, and let $k \ge 1$.*
> 1. *(One-step valuation ruler-word conjugacy)* The affine map $\psi(x) = q_2^{-1}(q_1 x + d_1 - d_2) \pmod{2^k}$ is a bijection of $(\mathbb{Z}/2^k\mathbb{Z})^\times$ satisfying $v_2^{(k)}(q_2 \psi(x) + d_2) = v_2^{(k)}(q_1 x + d_1)$ for every odd residue $x \in (\mathbb{Z}/2^k\mathbb{Z})^\times$, where $v_2^{(k)}(y) = \min(k, v_2(y))$.
> 2. *($k$-step parity-vector Demazure/Bott–Samelson conjugacy)* Let $C_{q,d}(x) = (qx+d)/2$ for odd $x$ and $x/2$ for even $x$ on $\mathbb{Z}_2$, and let $Q_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ send $x \mapsto (C_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$. Then $Q_{q,d}^{(k)}$ is a bijection for every odd $(q,d)$. Consequently, $\Psi_{1\to 2}^{(k)} = (Q_{q_2,d_2}^{(k)})^{-1} \circ Q_{q_1,d_1}^{(k)}$ conjugates the $k$-step parity words of $C_{q_1,d_1}$ and $C_{q_2,d_2}$ identically, so **every** $2$-adic Demazure product distribution, Bott–Samelson Hecke fiber sum, Springer partition, or GKM invariant derived from $Q_{q,d}^{(k)}$ is strictly identical across all odd $(q,d)$.

*Proof.*  
(1) Since $q_1, q_2, d_1, d_2$ are odd, $q_2$ is invertible in $\mathbb{Z}/2^k\mathbb{Z}$ and $d_1 - d_2$ is even; hence for odd $x$, $q_1 x + d_1 - d_2$ is odd, so $\psi(x) \in (\mathbb{Z}/2^k\mathbb{Z})^\times$. Clearly $\psi$ is bijective with inverse $y \mapsto q_1^{-1}(q_2 y + d_2 - d_1) \pmod{2^k}$, and $q_2 \psi(x) + d_2 \equiv q_1 x + d_1 \pmod{2^k}$, whence the truncated $2$-adic valuations $v_2^{(k)}$ coincide pointwise.  
(2) By induction on $k$: for $k=1$, $Q_{q,d}^{(1)}(x) = x \bmod 2$ is the identity on $\mathbb{Z}/2\mathbb{Z}$. For any $m \ge 1$ and $x \in \mathbb{Z}_2$: if $x$ is even then $C_{q,d}(x + 2^m) = C_{q,d}(x) + 2^{m-1}$; if $x$ is odd then $C_{q,d}(x + 2^m) = C_{q,d}(x) + q \cdot 2^{m-1} \equiv C_{q,d}(x) + 2^{m-1} \pmod{2^m}$ because $q$ is odd. Inducting $j$ steps yields $C_{q,d}^j(x + 2^k) \equiv C_{q,d}^j(x) + 2^{k-j} \pmod{2^{k-j+1}}$ for $0 \le j \le k-1$, so the first $k-1$ parity bits depend only on $x \bmod 2^{k-1}$ while the $(k-1)$-st bit flips under $x \mapsto x + 2^{k-1}$. Thus $Q_{q,d}^{(k)}$ is a bijection onto $\{0,1\}^k$, and the pushforward of the uniform measure on $\mathbb{Z}/2^k\mathbb{Z}$ to $\{0,1\}^k$ is the universal uniform distribution, independent of $(q,d)$. $\square$

**Computational Audit (`[C]`):** Across $k = 3, 4, 5, 6, 7$ and all 5 maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`), `inst1_demazure_springer.c` verified all `496` affine valuation conjugacies and all exact $Q_{q,d}^{(k)}$ bijections (`0` errors). At $k=7$ (`128` residues), all 5 maps yield the exact same $S_3$ Demazure histogram `[0, 1, 1, 6, 6, 114]` and total $\mathcal{H}_{q=1}(S_3)$ Bott–Samelson leading fiber sum `2514`.

---

### 2.3 Theorem 2 (`[P1b]`): Exact Prime-Affine Schreier Flag-Localization Rigidity

> **Theorem 2 (`[P1b]`, `[P]`).** *Let $p$ be an odd prime with $p \nmid q$, and let $\Gamma_p(q,d)$ be the directed Schreier graph on $\mathbb{F}_p$ generated by $g_0(x) = 2^{-1} x$ and $g_1^{(q,d)}(x) = 2^{-1}(qx+d)$.*
> 1. *($d$-Rigidity)* For every $d \not\equiv 0 \pmod p$, the scaling bijection $\tau_d(x) = dx \pmod p$ satisfies $\tau_d \circ g_0 \circ \tau_d^{-1} = g_0$ and $\tau_d \circ g_1^{(q,1)} \circ \tau_d^{-1} = g_1^{(q,d)}$, giving an exact graph isomorphism $\Gamma_p(q,1) \cong \Gamma_p(q,d)$. Every Schreier trace moment $\mathrm{Tr}(A_p^r)$, symmetrized spectrum $\mathrm{Spec}(\frac{1}{4}(A_p + A_p^T))$, and induced Springer-fiber dimension $\dim_{\mathbb{C}} \mathcal{B}_{\mu_p}$ of the cycle partition of $g_1$ is therefore strictly invariant across all $d \not\equiv 0 \pmod p$.
> 2. *(Abelian Degeneration)* When $p \mid d$, $g_0$ and $g_1^{(q,0)}(x) = 2^{-1}qx$ commute and fix $0 \in \mathbb{F}_p$, disconnecting $\Gamma_p(q,0)$ into $\{0\} \sqcup \mathbb{F}_p^\times$ ($\ge 2$ components, nontrivial spectral radius $|\lambda_2| = 1$).
> 3. *(Inverse-Slope Symmetrized Coincidence)* If $q_1 q_2 \equiv 4 \pmod p$ (equivalently $(2^{-1}q_1)(2^{-1}q_2) \equiv 1 \pmod p$), then $g_1^{(q_2, 1)}$ is affinely conjugate to $(g_1^{(q_1, 1)})^{-1}$ while $g_0$ is fixed up to shift, forcing the undirected/symmetrized Schreier operator $S_p = \frac{1}{4}(A_p + A_p^T)$ to be isospectral for $(q_1, 1)$ and $(q_2, 1)$.

*Proof.*  
(1) For any $y \in \mathbb{F}_p$, $\tau_d(g_0(\tau_d^{-1}(y))) = d \cdot 2^{-1}(d^{-1} y) = 2^{-1}y = g_0(y)$ and $\tau_d(g_1^{(q,1)}(\tau_d^{-1}(y))) = d \cdot 2^{-1}(q d^{-1} y + 1) = 2^{-1}(qy + d) = g_1^{(q,d)}(y)$.  
(2) For $d \equiv 0 \pmod p$, both $g_0(0) = 0$ and $g_1^{(q,0)}(0) = 0$, while $g_0, g_1^{(q,0)}$ preserve $\mathbb{F}_p^\times$; thus $\{0\}$ is an isolated component, giving a second eigenvalue $1$ of the doubly-stochastic operator $S_p$.  
(3) Let $\alpha = 2^{-1} q_1 \in \mathbb{F}_p^\times$, so $2^{-1} q_2 = \alpha^{-1}$. Then $(g_1^{(q_1, 1)})^{-1}(y) = \alpha^{-1} y - (2\alpha)^{-1} = 2^{-1}(q_2 y - q_2/2)$, which has the same multiplicative slope $2^{-1} q_2$ and non-zero constant term as $g_1^{(q_2, 1)}$ (since $p \nmid q_2$), so by part (1) it is conjugated to $g_1^{(q_2, 1)}$ by a scalar dilation $\tau_c$ commuting with $g_0$. Reversing the $g_1$-edges leaves $A_p + A_p^T$ invariant (since $P_{g_1^{-1}} = P_{g_1}^T$), proving isospectrality of $S_p$. $\square$

**Computational Audit (`[C]`):** Across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$:
- Exact `3x+1 == 3x-1 == 3x+5` on all transition tables, trace moments $r=1\dots 4$, Springer dimensions $\dim_{\mathbb{C}} \mathcal{B}_{\mu_p}$, and full Jacobi spectra (`max_spec_err = 1.67e-15`, `0` errors);
- Clean separation from `5x+1` on `9/10` primes (exact inverse-slope coincidence only at $p=11$, where $3 \cdot 5 = 15 \equiv 4 \pmod{11}$) and from `7x+1` on `9/10` primes (exact inverse-slope coincidence only at $p=17$, where $3 \cdot 7 = 21 \equiv 4 \pmod{17}$);
- Exact Abelian split (`comp >= 2`, $|\lambda_2| = 1.0000$) for `3x+p` on `10/10` primes.

---

## 3. Instrument 2: High-Altitude 512-Bit Bulk Bott–Samelson, Demazure & Springer Dynamics (`[P2]`)

### 3.1 Theorem 3 (`[P2a]`): Exact $\mathrm{Fl}_3$ Sturmian Bott–Samelson Saturation & Hecke Fiber-10 Law

Let $\mathbf{c} = (c_0, \dots, c_{W-1}) \in \{0,1\}^W$ be the MSB carry sequence $c_n = (\lfloor \log_2(qx_n+d) \rfloor - \lfloor \log_2 x_n \rfloor) - \lfloor \log_2 q \rfloor$. Map each carry bit $c_n \in \{0,1\}$ to the simple reflection $s_{c_n+1} \in \{s_1, s_2\}$ of $S_3$ (Flag variety $\mathrm{Fl}_3 = \mathrm{GL}_3/B$, longest element $w_0 = s_1 s_2 s_1$, $\ell(w_0) = 3$).

> **Theorem 3 (`[P2a]`, `[P]`).** *Let $\mathbf{c} \in \{0,1\}^\mathbb{N}$ be any mechanical Sturmian word of irrational slope $\beta \in (1/2, 3/5)$ (in particular, the high-altitude MSB carry stream of $T_{3,d}$ with $\beta_3 = \log_2 3 - 1 = 0.5849625\dots$ up to $O(2^{-512})$ perturbations).*
> 1. *(Exact 4-Step Bott–Samelson Saturation)* Every 4-factor $(c_t, c_{t+1}, c_{t+2}, c_{t+3})$ has $0$-Hecke Demazure product $s_{c_t+1} \star s_{c_{t+1}+1} \star s_{c_{t+2}+1} \star s_{c_{t+3}+1} = w_0 \in S_3$, hence exact Bott–Samelson non-reduced defect $\mathrm{def}_4 \equiv 4 - 3 = 1$ identically.
> 2. *(Exact 6-Step Hecke $\mathcal{H}_{q=1}(S_3)$ Fiber Multiplicity-10 Law)* Every 6-factor $\mathbf{i}_6 = (c_t+1, \dots, c_{t+5}+1)$ has exact Hecke $\mathcal{H}_{q=1}(S_3)$ Bott–Samelson leading fiber Euler characteristic $P_{\mathbf{i}_6, w_0}(1) \equiv 10$ (so $\ln P_{\mathbf{i}_6, w_0}(1) \equiv \ln 10 \approx 2.30258509$ identically).
> 3. *(Exact $\mathbb{F}_2[t]$ Phase Lock)* For the carry-free polynomial Collatz map $y = (t+1)f + 1$ in $\mathbb{F}_2[t]$, $\deg(y) = \deg(f) + 1$ identically, so $c_n \equiv 0$, yielding $\mathrm{def}_4 \equiv 3$, regular nilpotent run partition $\mu(\mathbf{c}) = (W)$ with $\dim_{\mathbb{C}} \mathcal{B}_{(W)} = 0$, and $P_{\mathbf{i}_6, s_1}(1) = 2^5 = 32$ ($\ln P = 5\ln 2 \approx 3.46573590$).

*Proof.*  
In a mechanical Sturmian word $c_n = \lfloor (n+1)\beta + \alpha \rfloor - \lfloor n\beta + \alpha \rfloor$ of slope $\beta \in (1/2, 3/5)$, every factor of length $m$ has sum $S_m \in \{\lfloor m\beta \rfloor, \lceil m\beta \rceil\}$.  
- For $m=2$: $2\beta > 1 \implies S_2 \ge 1$, so `00` is forbidden.  
- For $m=3$: $3\beta < 9/5 < 2 \implies S_3 \le 2$, so `111` is forbidden.  
- For $m=5$: $5\beta < 3 \implies S_5 \le 3$, so `11011` (which has $S_5 = 4$) is forbidden.  

(1) The only binary words of length 4 avoiding `00` and `111` are `{1010, 0101, 1011, 1101, 0110}`. Under the $0$-Hecke product in $S_3$ ($s_i \star s_i = s_i$ and $s_1 \star s_2 \star s_1 = s_2 \star s_1 \star s_2 = w_0$), every one collapses to a word containing $s_1 s_2 s_1$ or $s_2 s_1 s_2$, hence equals $w_0$ of length $3$, giving exact defect $4 - 3 = 1$.  
(2) Any binary word of length 6 avoiding `00`, `111`, and `11011` can contain at most **one** `11` block (separating two `11` blocks without `111` or `00` requires either `11011` of length 5, which is forbidden, or `1101011` of length 7). Thus the complete list of allowed 6-factors is the 7 words: `{101010, 010101}` (zero `11` blocks) and `{110101, 101101, 101011, 011010, 010110}` (exactly one `11` block). In $\mathcal{H}_{q=1}(S_3)$ with $B_i = T_i + 1$, $B_i^2 = 2 B_i$, $C_{w_0} = \sum_{u \in S_3} T_u$, $C_{w_0} B_i = 2 C_{w_0}$, and $B_a B_b B_a = C_{w_0} + B_a$ ($a \neq b$):
- For an alternating 5-word: $B_a B_b B_a B_b B_a = (C_{w_0} + B_a) B_b B_a = 4 C_{w_0} + (C_{w_0} + B_a) = 5 C_{w_0} + B_a$, so any 6-word with one `11` block collapses via $B_2^2 = 2 B_2$ to $2(5 C_{w_0} + B_a) = 10 C_{w_0} + 2 B_a$, whose $T_{w_0}$-coefficient is $10$.
- For an alternating 6-word: $(B_a B_b)^3 = (5 C_{w_0} + B_a) B_b = 10 C_{w_0} + B_a B_b$, whose $T_{w_0}$-coefficient is also $10$.  
Hence $P_{\mathbf{i}_6, w_0}(1) \equiv 10$ on all 7 allowed 6-factors.  
(3) In $\mathbb{F}_2[t]$ there is no binary carry propagation, so $\deg((t+1)f + 1) = \deg(f) + 1$ for every $f \neq 0$, forcing $c_n \equiv 0$, $B_1^6 = 2^5 B_1 = 32(T_1 + 1)$, $\mathrm{def}_4 = 4-1 = 3$, and single-block Jordan partition $\mu = (W)$ with $\dim_{\mathbb{C}} \mathcal{B}_{(W)} = 0$. $\square$

### 3.2 12-Ensemble 512-Bit Bulk Results (`[C]`, `inst2_bulk_demazure.c`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows of length $W=64$ (`0` overflows, `0` underflows, `0` carry range errors):
- **Channel A (valuation-only, $\mathrm{Fl}_6$):** `A1_DemL` (mean normalized $0$-Hecke Bruhat length $\ell(w_n)/15$), `A2_Def4` (sliding 4-step Bott–Samelson defect rate in $S_6$), `A3_GKM` (mean GKM inverted-root log-tangent weight).
- **Channel B (MSB-carry-only, $\mathrm{Fl}_3$ / $\mathfrak{gl}_{64}$):** `B1_BSDf` (sliding 4-step $\mathrm{Fl}_3$ Bott–Samelson defect), `B2_SprD` (normalized Springer-fiber dimension $\dim_{\mathbb{C}} \mathcal{B}_{\mu(\mathbf{c})}/\binom{64}{2}$ of carry run-length Jordan partition), `B3_HekL` (sliding 6-step $\mathcal{H}_{q=1}(S_3)$ leading fiber log-multiplicity).

| Ensemble | `A1_DemL` | `A2_Def4` | `A3_GKM` | `B1_BSDf` | `B2_SprD` | `B3_HekL` | `c_rate` | `Var(S_64)` | `StVio` | `SatVi` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | 0.5695 | 0.3225 | 0.6160 | **1.0000** | 0.7173 | **2.3026** | 0.5849 | 0.246 | 0 | 0 |
| `3x-1` | 0.5758 | 0.3226 | 0.6245 | **1.0000** | 0.7172 | **2.3026** | 0.5851 | 0.247 | 0 | 0 |
| `3x+5` | 0.5741 | 0.3225 | 0.6229 | **1.0000** | 0.7171 | **2.3026** | 0.5848 | 0.244 | 0 | 0 |
| `3x-5` | 0.5774 | 0.3213 | 0.6257 | **1.0000** | 0.7172 | **2.3026** | 0.5848 | 0.245 | 0 | 0 |
| `3x+7` | 0.5763 | 0.3204 | 0.6250 | **1.0000** | 0.7170 | **2.3026** | 0.5849 | 0.246 | 0 | 0 |
| `3x+11` | 0.5754 | 0.3192 | 0.6233 | **1.0000** | 0.7170 | **2.3026** | 0.5850 | 0.246 | 0 | 0 |
| `5x+1` | 0.5781 | 0.3203 | 0.6273 | 1.0683 | 0.5161 | 2.1437 | 0.3218 | 0.241 | 0 | 2000 |
| `7x+1` | 0.5749 | 0.3212 | 0.6231 | 1.8441 | 0.2543 | 2.1303 | 0.8074 | 0.219 | 0 | 2000 |
| `F2[t]` | 0.5751 | 0.3223 | 0.6233 | **3.0000** | **0.0000** | **3.4657** | 0.0000 | 0.000 | 0 | 2000 |
| `SyncVM3(0.25)` | 0.5750 | 0.3202 | 0.6232 | 1.3328 | 0.4659 | 2.2178 | 0.5859 | 8.252 | 1478 | 2000 |
| `Geom(1/2)` | 0.5802 | 0.3209 | 0.6306 | 1.6298 | 0.3348 | 2.2744 | 0.5005 | 15.941 | 1801 | 2000 |
| `IID-Carry(a3)` | 0.5779 | 0.3213 | 0.6266 | 1.6612 | 0.3198 | 2.2948 | 0.5861 | 15.145 | 1604 | 2000 |

**Key Bulk Findings (`[C]`):**
- **Exact Sturmian & $\mathbb{F}_2[t]$ Audits:** `0 / 12,000` violations of `B1_BSDf == 1.0000` and `0 / 12,000` violations of `B3_HekL == ln(10)` across all six `3x+d` maps; exact `3.0000 / 0.0000 / 5 ln 2` phase lock on `F2[t]`; `Var(S_64) = 0.2458` (theory `0.2461`) vs `15.145` (theory `15.538`) on rate-matched `IID-Carry(a3)`, a **`61.6x`** variance collapse.
- **Strong Non-`3x+d` Control Separation (Channel B):** Minimum separation of `3x+1` against all 6 non-`3x+d` controls is **`168.78 sigma`** (`SyncVM3(0.25)`), rising to **`289.77 sigma`** (`IID-Carry(a3)`), **`290.32 sigma`** (`Geom(1/2)`), **`2,147.33 sigma`** (`7x+1`), **`12,536.92 sigma`** (`5x+1`), and exact deterministic separation (`F2[t]`).
- **Complete Bulk $d$-Blindness (`[R]`):** Across all six `3x+d` ensembles, `max|Z_A| = 2.61` and `max|Z_B| = 0.87`; across all 12 ensembles on Channel A, `max|Z_A| = 3.68`. High-altitude flag-variety bulk dynamics depend solely on the multiplicative slope $\log_2 q \bmod 1$ and cannot distinguish $3x+1$ from cycle-bearing $3x-1, 3x+5, 3x-5, 3x+7, 3x+11$.

---

## 4. Instrument 3: Complete 413-Cycle Primitive Atlas & 176-Cell Stouffer Matrix (`[P3]`)

### 4.1 Census & Self-Audits (`[C]`)

- **Canonical Primitive Census:** `q in {3, 5, 7}`, odd `|d| <= 199`, `gcd(q, |d|) = 1`, `xmin <= 200,000`, `gcd(xmin, |d|) = 1`, `L >= 5`: exact **`413` cycles**, `max_L = 167`, `max_S = 393`, `0` `3x-d StratA` cycles, `11` non-empty disjoint strata, **`120`** cycles in pooled `3x±d ALL StratB`, **`6,017`** non-trivial cyclic shifts ($\sum_{c=1}^{413} (L_c - 1)$).
- **8 Strictly Cyclic-Rotation-Invariant Observables on $\mathbf{v} = (v_0, \dots, v_{L-1})$ (indices mod $L$):**
  1. `O1_DemL`: Cyclic 5-step $0$-Hecke Demazure Bruhat length on $\mathrm{Fl}_5$ ($g_k = \min(v_k,4)-1$).
  2. `O2_BSHk`: Cyclic 4-step Bott–Samelson $\mathcal{H}_{q=1}(S_3)$ leading fiber log-multiplicity $\ln P_{\mathbf{i}_k, w(\mathbf{i}_k)}(1)$ ($h_k = \mathbf{1}[v_k > \bar{v}]$).
  3. `O3_DemC`: Cyclic 3-step exact $\mathrm{Fl}_3$ Demazure character $\ln |\pi_{h_k}\pi_{h_{k+1}}\pi_{h_{k+2}}(x^{(v'_k+v'_{k+1}, v'_{k+1}, 0)})(t)|$ ($t=(1.35, 1.10, 0.85)$, $v'_j = \min(v_j, 6)$).
  4. `O4_BWBA`: Cyclic 3-step Borel–Weil–Bott Euler characteristic $\mathrm{asinh}(\chi(\mathrm{Fl}_3, \mathcal{L}_{(v'_k, v'_{k+1}, v'_{k+2})}))$.
  5. `O5_SprD`: Cyclic Springer-fiber dimension ratio $\dim_{\mathbb{C}} \mathcal{B}_{\mu_{\mathrm{cyc}}(\mathbf{v})}/\binom{L}{2}$ of wrapped equal-valuation cyclic runs.
  6. `O6_SprX`: Cyclic Springer-fiber log Euler characteristic $\frac{1}{L}\ln \chi(\mathcal{B}_{\tilde{\mu}_{\mathrm{cyc}}})$ of wrapped cyclic ascent runs ($a_k = \mathbf{1}[v_{k+1} \ge v_k]$).
  7. `O7_GKML`: Cyclic 4-step ABBV / GKM equivariant localization residue on $\mathrm{Fl}_4$ ($t = (1.9, 1.4, 1.0, 0.7)$).
  8. `O8_BSBr`: Cyclic global Bott–Samelson Burau Hecke $\mathcal{H}_{q_k}(S_3)$ monodromy log-trace $\frac{1}{L}\ln \mathrm{Tr}(\prod_{k=0}^{L-1} \widehat{B}_{h_k}^{(q_k)})$ ($q_k = (1 + \min(v_k, 8))^{-1}$).
- **Self-Audit 1 (Exact Cyclic-Shift Invariance & Matrix Audit):** **`0 / 6,017`** shift errors (`max_diff = 4.00e-15`); explicit $2\times 2$ Burau matrix trace matched closed-form `O8_BSBr` on **`369 / 369`** cycles with $L \le 30$ (`0` errors).
- **Self-Audit 2 (Arrangement Sensitivity & Sorted-Multiset Positive Control, $N = 413$ vs $\mathcal{P}(\mathbf{v})$):** **`8 / 8`** strongly arrangement-sensitive (`O1_DemL = -69.5`, `O2_BSHk = +59.2`, `O3_DemC = -58.2`, `O4_BWBA = +12.8`, `O5_SprD = -55.1`, `O6_SprX = -153.7`, `O7_GKML = -12.7`, `O8_BSBr = +51.3`; minimum sorted-control $|Z| = \mathbf{12.7}$).

### 4.2 Full 176-Cell Stouffer $Z$ Matrix (`M_MC = 300`, `[C]`)

#### Null 1: Exact Multiset Permutation Null $\mathcal{P}(\mathbf{v})$

| Stratum | $N$ | `O1_DemL` | `O2_BSHk` | `O3_DemC` | `O4_BWBA` | `O5_SprD` | `O6_SprX` | `O7_GKML` | `O8_BSBr` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d StratA` | 92 | +1.09 | +0.59 | -0.23 | -0.23 | -0.39 | -0.93 | -1.31 | +0.55 |
| `3x+d StratB` | 41 | -0.83 | -0.27 | +0.48 | +0.01 | +0.04 | +0.07 | +2.40 | -0.40 |
| `3x-d StratB` | 79 | +1.04 | -1.05 | +1.11 | -0.67 | +0.88 | +0.99 | +0.15 | -1.15 |
| `5x+d StratA` | 34 | +0.83 | -0.73 | +0.77 | -0.72 | +0.74 | -0.17 | +1.69 | -0.28 |
| `5x+d StratB` | 74 | -1.53 | +0.73 | -0.63 | +0.09 | -1.31 | -0.86 | -0.32 | +0.03 |
| `5x-d StratA` | 10 | +0.78 | -1.23 | +1.68 | -0.04 | +1.21 | +1.43 | +0.82 | -1.22 |
| `5x-d StratB` | 21 | -0.53 | +1.68 | -1.27 | +0.51 | -0.65 | +0.18 | -2.29 | +1.49 |
| `7x+d StratA` | 10 | +2.25 | -0.60 | +0.79 | +0.03 | +1.58 | +1.02 | +2.63 | -0.85 |
| `7x+d StratB` | 6 | -1.28 | +1.97 | -1.90 | +0.35 | -0.88 | -0.92 | +0.99 | +1.89 |
| `7x-d StratA` | 4 | -0.62 | +1.75 | -1.74 | +1.39 | -1.02 | -0.83 | -0.96 | +1.86 |
| `7x-d StratB` | 42 | **-3.78** | +0.24 | -0.20 | +0.54 | -3.40 | -1.10 | -0.22 | +0.37 |
| **`3x±d ALL StB`** | **120** | **+0.36** | **-1.02** | **+1.18** | **-0.54** | **+0.74** | **+0.84** | **+1.52** | **-1.17** |

#### Null 2: Exact Conditional Geometric Composition Null $\mathcal{G}(L, S)$

| Stratum | $N$ | `O1_DemL` | `O2_BSHk` | `O3_DemC` | `O4_BWBA` | `O5_SprD` | `O6_SprX` | `O7_GKML` | `O8_BSBr` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d StratA` | 92 | +1.32 | +0.73 | -1.06 | -0.34 | +0.14 | -0.43 | -1.07 | +0.57 |
| `3x+d StratB` | 41 | -1.39 | -0.08 | +0.03 | +0.17 | -0.48 | -0.22 | +1.95 | -0.34 |
| `3x-d StratB` | 79 | +0.28 | -1.05 | +1.05 | -0.30 | +0.69 | +0.86 | -0.01 | -1.12 |
| `5x+d StratA` | 34 | +1.36 | -0.14 | -1.11 | -0.49 | +0.76 | -0.26 | +1.01 | -0.16 |
| `5x+d StratB` | 74 | -0.29 | +0.10 | +0.43 | -0.53 | -0.88 | -0.78 | +0.02 | -0.17 |
| `5x-d StratA` | 10 | -1.21 | -0.71 | -0.05 | -0.23 | -0.73 | +0.60 | +1.61 | -1.04 |
| `5x-d StratB` | 21 | -0.09 | +1.44 | -1.48 | +0.34 | -0.50 | +0.33 | -1.60 | +1.26 |
| `7x+d StratA` | 10 | -0.13 | -1.25 | +1.01 | +0.03 | +0.74 | +1.06 | +2.81 | -1.53 |
| `7x+d StratB` | 6 | +0.86 | +1.62 | -1.11 | -0.09 | +0.35 | -0.31 | -0.42 | +1.78 |
| `7x-d StratA` | 4 | -0.65 | +1.59 | -1.20 | +1.12 | -0.76 | -0.68 | -0.53 | +1.64 |
| `7x-d StratB` | 42 | -0.33 | +0.11 | +0.93 | +0.48 | -1.78 | -0.79 | -1.92 | +0.34 |
| **`3x±d ALL StB`** | **120** | **-0.59** | **-0.90** | **+0.87** | **-0.15** | **+0.28** | **+0.57** | **+1.13** | **-1.11** |

### 4.3 Forensic Analysis of the Sole Threshold-3.574 Cell & Final Verdict (`[C]`, `[R]`)

- **Summary of 176-Cell Matrix:**
  - Exact two-sided family-wise $\alpha=0.01$ Bonferroni threshold (`4.026` for 176 tests): **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
  - Canonical filter threshold (`3.574`): **`1 / 176` hits** (`7x-d StratB / O1_DemL = -3.78` under $\mathcal{P}(\mathbf{v})$; **`0 / 88`** under $\mathcal{G}(L, S)$ where the same cell collapses to `-0.33`).
  - Target Collatz family **`3x±d ALL StratB`** ($N = 120$): **`max|Z| = 1.52`** under $\mathcal{P}(\mathbf{v})$ and **`1.13`** under $\mathcal{G}(L, S)$ — completely indistinguishable from random permutations and conditional geometric compositions.
- **Forensic Diagnosis of `7x-d StratB / O1_DemL = -3.78` (`[C]`):**  
  Inspecting the `42` primitive cycles in `7x-d StratB` reveals that **`37 / 42` (`88.1%`)** are short length-5 cycles with $(L, S) = (5, 14)$—`34` of which have $47 \mid d$—generated by the exact arithmetic near-resonance $7^5 - 2^{14} = 16{,}807 - 16{,}384 = 423 = 9 \times 47$. In a length-5 cycle with $7^5 > 2^{14}$, the positivity/minimum ordering constraint $x_k \ge x_{\min}$ forces small climbing valuations ($\{1,2\}$) to cluster at the start of the cycle and large dropping valuations ($\ge 4$) to cluster at the end (e.g., `(1,1,2,6,4)`, `(2,2,2,3,5)`, `(1,2,2,6,3)`). Under `O1_DemL` (which clamps $v_k \ge 4 \mapsto s_4$) and `O5_SprD`, clustering equal values collapses adjacent $0$-Hecke generators ($s_i \star s_i = s_i$) relative to uniform permutations $\mathcal{P}(\mathbf{v})$ (`Z = -3.78`, `O5_SprD = -3.40`), while vanishing under $\mathcal{G}(L,S)$ (`Z = -0.33`) and remaining absent in all $3x\pm d$ strata (`max|Z| = 1.52`).

---

## 5. Final Conclusion (`[R]`)

The flag-variety / Demazure / Bott–Samelson / Springer-fiber / Borel–Weil–Bott / ABBV-GKM framework is **cleanly eliminated (`[R]`)** as a Collatz cycle-obstruction mechanism by three independent, mutually reinforcing barriers:
1. **Exact $2$-Adic Rigidity (`[P1a]`):** Conjugacy via $\psi$ and $Q_{q,d}^{(k)}$ makes every $2$-adic flag-variety monodromy strictly blind to $(q, d)$.
2. **Exact Prime-Affine Rigidity (`[P1b]`) & Bulk $d$-Blindness (`[P2]`):** Scalar dilation $\tau_d$ makes every prime-affine Schreier flag invariant blind to $d \not\equiv 0 \pmod p$, while high-altitude MSB carries obey universal Sturmian Bott–Samelson saturation (`B1_BSDf = 1.0000`, `B3_HekL = ln 10`, `0 / 12,000` violations) that separates `3x+d` from all non-`3x+d` controls by $\ge 168.78\sigma$ yet remains completely blind to $d$ (`max|Z_B| = 0.87`).
3. **Complete 413-Cycle Atlas Null (`[P3]`):** Despite verified `0 / 6,017` cyclic invariance and `8 / 8` strong arrangement sensitivity (sorted-control $|Z| \ge 12.7$), no Demazure, Bott–Samelson, Borel–Weil–Bott, Springer-fiber, or GKM-ABBV observable detects any cycle-level anomaly in `3x±d` (`3x±d ALL StratB` `max|Z| = 1.52` / `1.13`; `0 / 176` hits at exact two-sided $\alpha=0.01$ Bonferroni `4.026`).
