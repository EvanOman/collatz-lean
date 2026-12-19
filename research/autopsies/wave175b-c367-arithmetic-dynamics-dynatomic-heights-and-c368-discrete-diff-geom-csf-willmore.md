# Wave 175B: Continents 367–368 (Tests 394–395, Candidate Dossier #150)

**Scope:** Two orthogonal fast-kill continents (`0 LOC` Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), independently replay-verified in exact-arithmetic & certified C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`):

- **Continent 367 (`Test 394`):** *Arithmetic Dynamics of Rational Maps & Preperiodic Points* — Exact Dynatomic Polynomials `\Phi_n^*(z)`, Global Product-Formula Multipliers & `2`-Adic Holomorphic Fixed-Point Obstruction, Call–Silverman Canonical Heights, & `\mathbb{Z}_{(2)}` Denominator Preservation (`3.37 s` replay, `0` errors).
- **Continent 368 (`Test 395`):** *Discrete Differential Geometry of Curves & Surfaces* — Exact Dyadic-Rational `2`D Turning Rates, `3`D Delay-Torsion Chirality & Drift-Induced Helicity Inversion, Discrete Curve-Shortening Flow (Gage–Hamilton–Grayson) & Willmore Energy, and Discrete Gauss–Bonnet Surfaces (`12.34 s` replay, `0` errors).

## Cross-Continent Executive Synthesis & Gate-0 Verdict

| Continent | Test | Core Headline Theorems (`[P]` / `[C]`) | Key Refutations (`[R]`) | Gate-0 Filter? |
|---|---|---|---|---|
| **C367** (Arithmetic Dynamics / Dynatomic / Call–Silverman) | `394` | **Maximal Lagrange Degree & Algebraic Non-Liftability** (`c_{p-1}\equiv (1-q+2d)/8` gives `\deg P_p^{(3,1)}=p-2` [`16/16`] vs `p-1` [`64/64`], ruling out any fixed-degree rational lift); **Exact Dynatomic Cyclotomic Identity** (`444/444` pairs, `275/275` `\mathbb{F}_p` Möbius divisions `0` remainders, `26` Morton–Vivaldi collisions); **`2`-Adic Holomorphic Fixed-Point Obstruction** (`v_2(I_K^{\mathrm{2-adic}}(q))=K\ge 1\implies I_K\equiv 0\not\equiv 1\pmod 2`, `12/12` `64`-bit exact, obstructing global `\mathbb{P}^1(\mathbb{Q}_2)` realization); **`\mathbb{Z}_{(2)}` Denominator Preservation** (`1,220,268/1,220,268` exact; `1,750/2,000` odd-denom seeds enter non-integer rational cycles under `3x+1`) | Refutes degree-`d>1` Call–Silverman height (`\le 6.48\times 10^{-97}`); unmasks `h_{\mathrm{Weil}}` (`-27.48\sigma`) as `D_{\mathrm{red}}=1` tautology & `CS_gap` (`+4.82\sigma`) as `22/855` Stratum-A sub-unity bridges; `5/5` denominator-free Stratum B height invariants null (`|z_W|\le 1.55`) | **NO (`0`)** — algebraic non-liftability, `2`-adic index obstruction, & `5/5` Stratum B null |
| **C368** (Discrete Differential Geometry / CSF / Willmore / Gauss–Bonnet) | `395` | **Exact Dyadic-Rational `2`D Turning-Rate Law** (`\mathbb{E}[\theta_t]=-3\pi/16` [`q=3`] & `-\pi/4` [`q=5`], certified to `1.56\times 10^{-10}`); **3D Delay-Torsion Chirality & Drift-Induced Helicity Inversion** (`\mathbb{E}[\tau^{\mathrm{sym}}]=+0.255757` right-handed on drifting `3x+d`, inverting to `-0.2321/-0.2420` left-handed on cycles/detrended & `-0.6083` on `5x+1`); **Tangential-Equilibrated CSF & Linear `\Theta(K)` Sturmian Klein-Sail Blowup** (`K Q_{\mathrm{Sturm}}\to \frac{\pi}{1+\varphi^2}=0.868315`, `\hat{\lambda}_{\mathrm{CSF}}=2.000`); **`2,191` Certified Discrete Gauss–Bonnet Surfaces** (`<4\times 10^{-17}`: capped `2`-step bands give `S^2` for even `K\ge 6` vs `\mathbb{RP}^2` for odd `K\ge 5`); **Exact Negative-Area & Clockwise Hopf Umlaufsatz Theorem** (`A(\Gamma_2)=-\frac{1}{4}\sum(z_{i+2}-z_i)^2<0`, `n_{\mathrm{turn}}=-1` on `697/697` simple polygons) | **Refutes naive `3`D zero-chirality by time reversal** (`z=+65.49`: `H_t\mapsto J H_t J` leaves `\tau_t` EVEN); **refutes quadratic `\Theta(K^2)` Sturmian Willmore blowup** & naive `k^2-1=3` CSF eigenvalue; `14,336` Haar Newton-polygon CSF solves collapse (`\max|z|=2.36`); **`16/16` Stratum B DDG invariants null** (`\max|z_W|=0.83`) | **NO (`0`)** — universal `2`-adic Haar collapse across `q=3` delay curves & all `5` maps' Newton polygons, plus `16/16` Stratum B null |

---

# Arithmetic Dynamics of Rational Maps and Preperiodic Points on Collatz Lifts

## Executive Summary & Gate-0 Verdict

We conduct a four-pillar exact arithmetic-dynamics investigation testing whether the three foundational invariants of Silverman's arithmetic dynamics—**dynatomic polynomials** $\Phi_n^*(z)$, **periodic-cycle multiplier spectra & holomorphic fixed-point index sum rules**, and **Call–Silverman canonical heights** $\hat{h}_\phi$—yield a genuine, non-tautological obstruction to nontrivial integer cycles of the Syracuse map $T^{(q,d)}(x) = (qx+d)/2^{v_2(qx+d)}$ across five affine controls (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`) and the complete atlas of $339$ canonical primitive positive real cycles ($336$ for `3x+d` with odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, plus all $3$ positive `5x+1` cycles) matched $1{:}5$ against $1{,}695$ primitive $(K, S)$ rational bridges.

**Gate-0 Verdict: FAIL — Structural Algebraic Obstruction & Scale-Invariant Null `[R]` / `[P]`.**
We prove **seven exact theorems (`[P]`)** establishing a sharp structural chasm between genuine algebraic endomorphisms $\phi: \mathbb{P}^1 \to \mathbb{P}^1$ (where Morton–Silverman finiteness and Northcott's theorem operate) and the piecewise-affine $2$-adic Syracuse map $T^{(q,d)}$:
1. Over $\mathbb{F}_p$, the unique Lagrange polynomial interpolating $T_p^{(q,d)}$ has maximal linear degree $\deg P_p^{(q,d)} \in \{p-2, p-1\}$ for all primes $p \ge 5$, ruling out any fixed-degree rational lift over $\mathbb{Q}$ (`[P]`).
2. The exact $2$-adic holomorphic fixed-point index series $I_K^{\mathrm{2-adic}}(q) = \sum_{S \ge K} \binom{S-1}{K-1} \frac{2^S}{2^S - q^K}$ satisfies $v_2(I_K^{\mathrm{2-adic}}(q)) = K \ge 1$ identically, violating the global rational Lefschetz sum rule $\sum \iota(\phi^K, z) = 1 \pmod 2$ at every period $K \ge 1$ (`[P]`).
3. Every degree-$d > 1$ Call–Silverman limit $\lim_{n \to \infty} d^{-n} h(T^n(x))$ collapses identically to $0$ on all orbits (even exponentially diverging `5x+1` trajectories), while degree-$1$ Lyapunov drift $\hat{h}_{\mathrm{Col}}$ vanishes identically on all bounded orbits and is completely blind to nontrivial cycles (`[P]`).
4. On the $339$-cycle atlas, every apparent height separation between integer cycles and matched $(K, S)$ rational bridges reduces $100\%$ to the integrality tautology $h_{\mathrm{Weil}} - \overline{\ln x} = \ln D_{\mathrm{red}}$ (`zW = -29.44`) or to Stratum-A sub-unity rational bridge truncation (`22/855` orbits with $x_i < 1$). In the clean regime Stratum B ($x_{\min} \ge |d|$, $n = 168$), **every denominator-free scale-invariant height invariant** (`Var`, `Span`, `Lehmer m(f_C)/K`, `Mahler_gm`, `Skew`, and `CS_gap`) collapses into statistical noise (`|zW| <= 1.55`, `|zP| <= 1.49`) `[R]`.

---

## Pillar 1 — Exact Mod-$p$ Interpolants, Rational Morphisms $\phi_{q,d}$, & Dynatomic Polynomials $\Phi_n^*(z)$

### 1.1 Exact Degree of the Mod-$p$ Collatz Polynomial & Algebraic Non-Liftability

Let $T_p^{(q,d)}: \mathbb{F}_p \to \mathbb{F}_p$ be the deterministic parity-branching map on $\{0, \dots, p-1\}$ defined by $T_p^{(q,d)}(x) = x/2 \pmod p$ for even $x$ and $(qx+d)/2 \pmod p$ for odd $x$.

**Theorem 1.1 (Maximal Lagrange Degree & Algebraic Non-Liftability) `[P]`.** *For every odd prime $p \ge 5$ with $p \nmid d$, the unique polynomial $P_p^{(q,d)}(z) = \sum_{k=0}^{p-1} c_k z^k \in \mathbb{F}_p[z]$ interpolating $T_p^{(q,d)}$ satisfies*
$$c_{p-1} \equiv \frac{1 - q + 2d}{8} \pmod p, \qquad c_{p-2} \equiv -\frac{d}{8} \pmod p.$$
*Consequently, $\deg P_p^{(3,1)} = p - 2$ for every prime $p \ge 5$, while $\deg P_p^{(q,d)} = p - 1$ for every prime $p \ge 5$ not dividing $q - 1 - 2d$. In particular, $T_p^{(q,d)}$ is not the reduction modulo $p$ of any fixed-degree rational morphism $\phi \in \mathbb{Q}(z)$.*

*Proof.* By Lagrange interpolation over $\mathbb{F}_p$, $c_{p-1} = -\sum_{x=0}^{p-1} T_p(x)$ and $c_{p-2} = -\sum_{x=0}^{p-1} x T_p(x)$. Summing over even $x = 2k$ ($0 \le k \le \frac{p-1}{2}$) yields $\sum k = \frac{p^2-1}{8} \equiv -1/8$ and $\sum 2k^2 \equiv 0 \pmod p$ ($p \ge 5$). Summing over odd $x = 2k+1$ ($0 \le k \le \frac{p-3}{2}$) uses $\sum (2k+1) = (\frac{p-1}{2})^2 \equiv 1/4$ and $\sum (2k+1)^2 \equiv 0$, giving $\sum_{x \text{ odd}} \frac{qx+d}{2} \equiv \frac{q-2d}{8}$ and $\sum x T_p(x) \equiv \frac{d}{8} \pmod p$. For $3x+1$, $1 - q + 2d = 0$ identically; for any fixed-degree $\phi \in \mathbb{Q}(z)$, $\deg(\phi \bmod p) \le \deg\phi = O(1) \neq \Theta(p)$. $\square$

We also evaluate the Legendre-branching polynomial $\psi_{q,d}(z) = \frac{1+z^{(p-1)/2}}{2}\frac{z}{2} + \frac{1-z^{(p-1)/2}}{2}\frac{qz+d}{2} \in \mathbb{F}_p[z]$, which replaces parity with quadratic residuacity $\chi_2(z)$ and has exact degree $(p+1)/2 = \Theta(p)$ `[P]`. Verification across $16$ primes ($p \in [5, 61]$) and all $5$ controls (`80/80` exact interpolation checks, `0` errors) `[C]`:

| Map | $\deg P_p = p-2$ | $\deg P_p = p-1$ | Mean periodic frac ($T_p$) | Mean cycles ($T_p$) | Mean periodic frac ($\psi_p$) | Mean cycles ($\psi_p$) |
|---|---:|---:|---:|---:|---:|---:|
| `3x+1` | `16/16` | `0/16` | `0.1750` | `2.06` | `0.4005` | `1.75` |
| `3x-1` | `0/16` | `16/16` | `0.2265` | `3.00` | `0.3949` | `1.50` |
| `3x+5` | `0/16` | `16/16` | `0.3451` | `3.25` | `0.3970` | `2.06` |
| `5x+1` | `0/16` | `16/16` | `0.3063` | `2.75` | `0.3621` | `2.06` |
| `3x-5` | `0/16` | `16/16` | `0.3430` | `2.81` | `0.3612` | `1.94` |

### 1.2 Exact Dynatomic Polynomials $\Phi_n^*(z)$ of the Canonical Degree-2 Rational Model $\phi_{q,d}$

To test genuine fixed-degree arithmetic dynamics, we study the canonical degree-$2$ rational branching morphism
$$\phi_{q,d}(z) = \frac{(q+1)z^2 + dz + (q-1)}{4z} \in \mathbb{Q}(z), \qquad \phi_{q,d}(\pm 1) = \frac{2q \pm d}{4},$$
which has good reduction at every prime $p \ge 5$ (and $p = 3$ for $q = 3$). Writing $\phi^k = P_k/Q_k$ in lowest terms and $\Phi_k(z) = P_k(z) - z Q_k(z)$, we compute exact dynatomic polynomials $\Phi_n^*(z) = \prod_{k \mid n} \Phi_k(z)^{\mu(n/k)}$ for $n = 1..6$ over $\mathbb{F}_p[z]$ ($11$ primes $p \in [5, 41]$) and exact primitive $\Phi_1^*, \Phi_2^*, \Phi_3^* \in \mathbb{Z}[z]$ over $\mathbb{Q}$.

**Theorem 1.2 (Parabolic Bifurcation at $\infty$ & Exact $\mathbb{Q}$-Period-2 Criterion) `[P]`.** *The point $\infty \in \mathbb{P}^1$ is fixed by $\phi_{q,d}$ with multiplier $\lambda(\infty) = \frac{4}{q+1}$. For $q = 3$, $\lambda(\infty) = 1$ (parabolic double fixed point, dropping $\deg_z \Phi_1^* = 1$ with unique finite fixed point $z_0 = -2/d$), and $\Phi_2^*(z) = 4z^2 + dz + 1 \in \mathbb{Z}[z]$, which admits $\mathbb{Q}$-rational period-$2$ points if and only if $d^2 - 16$ is a perfect square. Over $\mathbb{F}_p$, $\deg_z \Phi_n^*$ drops below $\nu_2(n) = \sum_{k \mid n} \mu(n/k) 2^k$ if and only if $\mathrm{ord}_p(\lambda(\infty)) \mid n$ with $n/\mathrm{ord}_p(\lambda(\infty)) = p^e$ (Silverman Theorem 4.5 formal periodicity / wild ramification at $\infty$), or $q = 3, p \mid d$.*

Exact certification across $5$ maps $\times$ $11$ primes (`275/275` exact Möbius polynomial divisions with zero remainder, `10` exact characteristic-$p$ formal-periodicity drops, `26` Morton–Vivaldi collisions $\gcd(\Phi_m^*, \Phi_n^*) \neq 1$ with all `27` $\mathbb{F}_p$-roots independently certified to have $(\phi^m)'(\alpha)$ a primitive $(n/m)$-th root of unity; conjugacy $\phi_{q,-d}(-z) = -\phi_{q,d}(z)$ matches $\pm d$ portraits identically) `[C]`:

| Map | $\Phi_2^*(z) \in \mathbb{Z}[z]$ | $\mathbb{Q}$-roots ($n=1,2,3$) | $\sum_{p \le 41} \#\text{roots}(\Phi_n^*)$ ($n=1..6$) | MV collisions | Wild/formal $\infty$ drops |
|---|---|---:|---|---:|---:|
| `3x+1` | $4z^2 + z + 1$ | `(1, 0, 0)` | `(11, 9, 1, 6, 11, 1)` | `5` | `1` |
| `3x-1` | $4z^2 - z + 1$ | `(1, 0, 0)` | `(11, 9, 1, 6, 11, 1)` | `5` | `1` |
| `3x+5` | $4z^2 + 5z + 1 = (4z+1)(z+1)$ | `(1, 2, 0)` | `(10, 22, 11, 2, 0, 8)` | `6` | `2` |
| `5x+1` | $30z^2 + 5z + 12$ | `(0, 0, 0)` | `(9, 10, 10, 5, 15, 1)` | `4` | `4` |
| `3x-5` | $4z^2 - 5z + 1 = (4z-1)(z-1)$ | `(1, 2, 0)` | `(10, 22, 11, 2, 0, 8)` | `6` | `2` |

### 1.3 Piecewise-Affine Collatz Dynatomic Cyclotomic Decomposition

**Theorem 1.3 (Collatz Dynatomic Denominator Identity) `[P]`.** *For any odd $q \ge 3$ and $1 \le K \le S$ with $g = \gcd(K, S)$, a non-primitive $r$-fold repeat $\mathbf{v} = \mathbf{u}^r$ satisfies $B(\mathbf{u}^r) = B(\mathbf{u})\frac{2^S - q^K}{2^{S/r} - q^{K/r}}$, and the cycle denominator factors via bivariate cyclotomic polynomials as*
$$|2^S - q^K| = \prod_{r \mid g} \left|\Phi_r\!\left(2^{S/g},\, q^{K/g}\right)\right|, \qquad N_{\mathrm{prim}}(K, S) = \sum_{r \mid g} \mu(r)\binom{S/r - 1}{K/r - 1} \equiv 0 \pmod K.$$
Exact 256-bit Möbius division certifies both identities on all `444` $(q, K, S)$ pairs ($q \in \{3, 5\}$, $1 \le K \le 12$, $K \le S \le 24$; `172` with $g > 1$; `0` remainders, `0` errors) `[C]`.

---

## Pillar 2 — Periodic Multiplier Spectra & Holomorphic Fixed-Point Obstructions

### 2.1 Global Product-Formula Multiplier Theorem & $p$-Adic Classification

**Theorem 2.1 (Global Product-Formula Multiplier & Sign-Multiplier Duality) `[P]`.** *Every periodic orbit $C$ of $T^{(q,d)}$ ($q$ odd prime) of odd length $K \ge 1$ and valuation sum $S \ge K$ has exact Syracuse multiplier $\lambda(C) = q^K / 2^S \in \mathbb{Q}^\times$, satisfying the Ostrowski product identity*
$$|\lambda(C)|_\infty \cdot |\lambda(C)|_2 \cdot |\lambda(C)|_q = \frac{q^K}{2^S} \cdot 2^S \cdot q^{-K} = 1.$$
*Consequently: (i) every $2$-adic periodic orbit is strictly $2$-adically **repelling** ($|\lambda|_2 = 2^S \ge 2$; zero attracting or indifferent cycles exist in $\mathbb{Z}_2$, placing the entire periodic set in the $2$-adic Julia set); (ii) every periodic orbit is strictly $q$-adically **attracting** ($|\lambda|_q = q^{-K} \le 1/q$); (iii) archimedean indifference ($|\lambda|_\infty = 1$) is impossible by unique factorization; and (iv) every positive real cycle satisfies Sign-Multiplier Duality: $d > 0 \iff |\lambda|_\infty < 1$ (archimedeanly attracting) and $d < 0 \iff |\lambda|_\infty > 1$ (archimedeanly repelling).*

*Proof.* Since $B(\mathbf{v}) > 0$ for every composition $\mathbf{v}$, positivity of $x_0 = \frac{d B(\mathbf{v})}{2^S - q^K}$ forces $\mathrm{sgn}(2^S - q^K) = \mathrm{sgn}(d)$, i.e. $q^K/2^S < 1$ iff $d > 0$. $\square$
Verified across `1,220/1,220` $(q, K, S)$ states (`err < 1e-13`, `0` indifferent) and `339/339` positive real cycles (`0` exceptions) `[C]`.

### 2.2 Holomorphic Fixed-Point Formula vs $2$-Adic Index Obstruction

For any global rational morphism $\phi: \mathbb{P}^1 \to \mathbb{P}^1$, the Holomorphic Fixed-Point Formula mandates $\sum_{z \in \mathrm{Fix}(\phi^n)} \iota(\phi^n, z) = 1$, where $\iota(\phi^n, z) = \frac{1}{1 - (\phi^n)'(z)}$ at simple fixed points and $\mathrm{Res}_{w=0}\frac{dw}{w - \tilde{\phi}^n(w)}$ at parabolic points. Using exact $\mathbb{F}_p[z]$ polynomial traces and Laurent residues at $\infty$, we certify $\sum \iota(\phi_{q,d}^n, z) \equiv 1 \pmod p$ on **`185/185`** simple-finite cases across all $5$ maps, $n = 1..4$, and $10$ primes $p \in [7, 41]$ (`15` finite-parabolic skips, `0` errors) `[C]`.

In stark contrast, summing the fixed-point indices over all $2$-adic period-$K$ points $x_{\mathbf{v}} \in \mathbb{Z}_2$ of $T^{(q,d)}$ yields an exact structural obstruction:

**Theorem 2.2 ($2$-Adic Holomorphic Index Obstruction) `[P]`.** *For every odd $q \ge 3$ and period $K \ge 1$, the $2$-adic holomorphic index sum over all compositions $\mathbf{v} \in \bigcup_{S \ge K} \mathrm{Comp}(S, K)$ converges in $\mathbb{Z}_2$ to the exact series*
$$I_K^{\mathrm{2-adic}}(q) := \sum_{S=K}^{\infty} \binom{S-1}{K-1} \frac{2^S}{2^S - q^K} = -\sum_{m=1}^{\infty} \left(\frac{2^m}{q^m(1 - 2^m)}\right)^K \in 2^K \mathbb{Z}_2, \qquad v_2\!\left(I_K^{\mathrm{2-adic}}(q)\right) = K.$$
*Hence $I_K^{\mathrm{2-adic}}(q) \equiv 0 \not\equiv 1 \pmod 2$ for every $K \ge 1$: no global rational endomorphism $\phi: \mathbb{P}^1 \to \mathbb{P}^1$ over $\mathbb{Q}_2$ can share the $2$-adic periodic multiplier spectrum of $T^{(q,d)}$.*

*Proof.* Expanding $\frac{2^S}{2^S - q^K} = -\sum_{m=1}^\infty (2^S / q^K)^m$ in $\mathbb{Z}_2$ and exchanging absolutely convergent $2$-adic sums via $\sum_{S \ge K} \binom{S-1}{K-1} t^S = t^K/(1-t)^K$ ($|t|_2 = 2^{-m} < 1$) yields the exact identity. For $S = K$, $v_2\!\left(\binom{K-1}{K-1}\frac{2^K}{2^K - q^K}\right) = K$ since $2^K - q^K$ is odd, while every $S \ge K+1$ term has $v_2 \ge S > K$; by the ultrametric inequality, $v_2(I_K^{\mathrm{2-adic}}(q)) = K$. $\square$

Both series match to all $64$ bits (`0` bit discrepancy across all `12` $(q, K)$ pairs with $q \in \{3, 5\}$, $K = 1..6$) `[C]`:

| Period $K$ | $I_K^{\mathrm{2-adic}}(3) \bmod 2^{64}$ | $v_2(I_K(3))$ | $I_K^{\mathrm{2-adic}}(5) \bmod 2^{64}$ | $v_2(I_K(5))$ | Congruence mod $2$ |
|---:|---|---:|---|---:|---|
| `1` | `0x67228e307523741a` | `1` | `0xd76d384340395fce` | `1` | $\equiv 0 \not\equiv 1$ |
| `2` | `0xf10daf20c07c0d4c` | `2` | `0x889a68165ff1338c` | `2` | $\equiv 0 \not\equiv 1$ |
| `3` | `0x3806f7701b4acd58` | `3` | `0x1a8d4087148b3b68` | `3` | $\equiv 0 \not\equiv 1$ |
| `4` | `0x57292b39704a53f0` | `4` | `0x40aa582de03535f0` | `4` | $\equiv 0 \not\equiv 1$ |
| `5` | `0x5c7c4fb187fe9360` | `5` | `0xc637436dcf3d8fa0` | `5` | $\equiv 0 \not\equiv 1$ |
| `6` | `0xd99dc6a176b515c0` | `6` | `0xc2c4da49a8ca21c0` | `6` | $\equiv 0 \not\equiv 1$ |

For the rational control $\phi_{q,d}$, the Holomorphic Fixed-Point Formula $\sum \iota(\phi_{q,d}^n, z) \equiv 1 \pmod p$ holds across all $185/185$ simple-finite cases (`3x+1`: `37/40`, `3x-1`: `37/40`, `3x+5`: `38/40`, `5x+1`: `35/40`, `3x-5`: `38/40`, with `15` finite-parabolic skips and `0` errors) `[C]`.

---

## Pillar 3 — Call–Silverman Canonical Heights & Projective Weil Heights on $\mathbb{Z}_{(2)}$

### 3.1 Collapse of Degree-$d > 1$ Canonical Heights & Blindness of Degree-$1$ Drift

**Theorem 3.1 (Non-Existence of Degree-$d > 1$ Call–Silverman Height on $T^{(q,d)}$) `[P]`.** *Because every affine branch satisfies $h(T^{(q,d)}(x)) \le h(x) + \ln\max(q, 2) + O(1)$, Weil height grows at most linearly along any orbit: $h(T^n(x)) = O(n)$. Therefore, for every $d > 1$, $\lim_{n \to \infty} d^{-n} h(T^n(x)) = 0$ identically on all of $\mathbb{Q}$, including exponentially diverging orbits.*

Across `4,096` identical 256-bit odd integer seeds per map (`20,480` exact 512-bit signed orbits) `[C]`:

| Map | Cycled (`4096` seeds) | Nontrivial cycles | Escaped | Mean $\hat{h}_{\mathrm{Col}}$ (esc) | Theory $\ln(q/4)$ | $\max 2^{-n} h(x_n)$ |
|---|---:|---:|---:|---:|---:|---:|
| `3x+1` | `4096/4096` | `0` | `0` | `0.00000` | `0.00000` | `0.000e+00` |
| `3x-1` | `4096/4096` | `2766` | `0` | `0.00000` | `0.00000` | `7.257e-155` |
| `3x+5` | `4096/4096` | `3537` | `0` | `0.00000` | `0.00000` | `1.200e-154` |
| `5x+1` | `0/4096` | `0` | `4096` | `0.22852` | `0.22314` | `5.011e-127` |
| `3x-5` | `4096/4096` | `4096` | `0` | `0.00000` | `0.00000` | `1.326e-154` |

Degree-$1$ Lyapunov height $\hat{h}_{\mathrm{Col}} = \lim \frac{1}{n}\ln x_n$ detects only exponential escape (`5x+1`) and vanishes identically across all four $q = 3$ controls, rendering it blind to nontrivial cycles `[R]`.

### 3.2 Rational Denominator-Preservation & Northcott Finiteness on $\mathbb{Z}_{(2)}$

**Theorem 3.2 (Exact Denominator-Preservation & Weil-Height Floor on $\mathbb{Z}_{(2)}$) `[P]`.** *Let $x = a/b \in \mathbb{Z}_{(2)}$ in lowest terms ($\gcd(a, b) = 1$, $b > 0$ odd, $a$ odd) and $T^{(q,d)}(x) = a'/b'$ in lowest terms ($b' > 0$). Then:*
$$b' = \frac{b}{\gcd(q, b)}, \qquad h(T^t(a/b)) \ge \ln\!\left(\frac{b}{q^{v_q(b)}}\right) \quad (\forall\, t \ge 0).$$
*In particular, if $q \nmid b$ then $b_t = b$ is invariant along the entire orbit, forcing Northcott finiteness (bounded Weil height $\iff$ preperiodic) and identical reduced denominator $D_{\mathrm{red}}$ at every state of any rational periodic cycle.*

*Proof.* Since $2 \nmid b$ and $\gcd(a, b) = 1$, $\gcd((qa+db)/2^v, b) = \gcd(qa+db, b) = \gcd(qa, b) = \gcd(q, b)$. $\square$

Testing `2,000` odd-denominator rational seeds $a/b \in \mathbb{Z}_{(2)}$ ($b \in [3, 999]$ odd, $\gcd(a, b) = 1$) across all $5$ maps (`1,220,268` exact transitions) certifies `0` violations of $b' = b/\gcd(q, b)$ and `0` Weil-height floor violations `[C]`:

| Map | Exact $\mathbb{Z}_{(2)}$ transitions | Denom violations | Rational cycles ($b' > 1$) | Integer cycles ($b' = 1$) | Escaped | Mean $\Delta h_{\mathrm{Weil}}$ |
|---|---:|---:|---:|---:|---:|---:|
| `3x+1` | `173,776` | `0` | `1,750 / 2,000` | `20` | `0` | `-0.01349` |
| `3x-1` | `174,025` | `0` | `1,752 / 2,000` | `20` | `0` | `-0.01416` |
| `3x+5` | `245,822` | `0` | `1,349 / 2,000` | `20` | `0` | `+0.00174` |
| `5x+1` | `384,250` | `0` | `93 / 2,000` | `4` | `92` | `+0.22557` |
| `3x-5` | `242,395` | `0` | `1,346 / 2,000` | `20` | `0` | `+0.00162` |

Under `3x+1`, `1,750/2,000` (`87.5%`) odd-denominator seeds enter genuine non-integer rational cycles (`b' > 1`) within $200$ steps, while only the `20` seeds whose denominator is a pure power $b = 3^r$ collapse to `{1}` (`b' = 1`), showing that `3x+1` supports abundant rational cycles in $\mathbb{Z}_{(2)}$ `[C]`.

### 3.3 Exact Call–Silverman Local-Height Decomposition on Degree-2 Controls

Implementing Silverman's exact local-height decomposition $\hat{h}_{\phi_c}(P) = \hat{\lambda}_\infty(P) + \sum_p \hat{\lambda}_p(P)$ for $\phi_c(z) = z^2 + c$ across $c \in \{-2, -1, +1, -3/4\}$ (including exact $2$-adic bad-reduction local height $\hat{\lambda}_2$ at $c = -3/4$) certifies exact preperiodic vanishing ($< 10^{-13}$) on all rational preperiodic points, exact Chebyshev closed-form agreement $\hat{h}_{z^2-2}(n) = \operatorname{arccosh}(n/2)$ to `8.88e-16` ($2 \le n \le 200$), and machine-precision functional equations across `8,000` rational evaluations `[C]`:

| Map $\phi_c(z)$ | Reduction type | $\max |\hat{h}_{\phi_c}(\phi_c(P)) - 2\hat{h}_{\phi_c}(P)|$ | Empirical $\max |\hat{h}_{\phi_c}(P) - h_{\mathrm{Weil}}(P)|$ | Certified preperiodic zeros |
|---|---|---:|---:|---|
| $z^2 - 2$ | Chebyshev (good everywhere) | `1.78e-15` | `0.68793` | $\{-2, -1, 0, 1, 2\}$ |
| $z^2 - 1$ | Basilica (good everywhere) | `1.78e-15` | `0.48075` | $\{-1, 0, 1\}$ |
| $z^2 + 1$ | Generic (good everywhere) | `1.78e-15` | `0.40539` | $\emptyset$ (none in $\mathbb{Q}$) |
| $z^2 - 3/4$ | Bad reduction at $p = 2$ | `1.78e-15` | `1.08545` | $\{-3/2, -1/2, 1/2, 3/2\}$ |

---

## Pillar 4 — Complete 339-Cycle Arithmetic-Dynamics Atlas & Stratified Bridge Tests

Exhaustive enumeration of primitive positive odd cycles of `3x+d` (odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, search limit $2 \times 10^5$) plus the $3$ positive `5x+1` cycles yields **$339$ canonical cycles** ($336$ for `3x+d`, $3$ for `5x+1`; $\max K = 89$, $\max S = 162$; `8` with $K = 1$; `160/339` with $\gcd(K, S) > 1$). Every cycle satisfies the exact 256-bit Böhm–Sontag identity $B_i(\mathbf{v})|d| = x_i |2^S - q^K|$ (`339/339`, `0` errors), and every one of the `1,695` matched $(K, S)$ primitive rational bridges certifies constant reduced denominator $D_{\mathrm{red}}$ across all $K$ states (`1,695/1,695`, `0` errors) `[C]`.

**Theorem 4.1 (Minimum-Element Floor for Negative-Drift Cycles) `[P]`.** *Every positive cycle of $3x - |d|$ ($d < 0$) satisfies $x_{\min} \ge |d|$.*
*Proof.* At $x_0 = x_{\min}$, $3 x_{\min} - |d| = 2^{v_0} x_1 \ge 2 x_{\min}$, yielding $x_{\min} \ge |d|$. $\square$

Consequently, Stratum A ($x_{\min} < |d|$, $n = 171$) consists exclusively of attracting $d > 0$ cycles, while Stratum B ($x_{\min} \ge |d|$, $n = 168$) splits cleanly into `74` attracting ($d > 0$) and `94` repelling ($d < 0$) cycles. Across the atlas, the closest-to-indifferent cycle is **`3x+29`** ($x_{\min} = 3811, K = 41, S = 65, |\log_2 \lambda_\infty| = 0.016537, \iota_\infty = +87.739$), corresponding to the continued-fraction convergent $65/41 \approx \log_2 3$.

| Stratum | $n$ | Mean $\rho_{\mathrm{prim}} = \frac{\ln D_{\mathrm{cyc}}}{\ln |2^S - q^K|}$ | Mean $|\log_2 \lambda_\infty|$ | Mean $\iota_\infty = \frac{1}{1-\lambda_\infty}$ |
|---|---:|---:|---:|---:|
| `ALL` | `339` | `0.80801` | `3.86957` | `-1.384` |
| `Stratum A` ($x_{\min} < |d|$) | `171` | `0.71476` | `7.23276` | `+1.106` |
| `Stratum B` ($x_{\min} \ge |d|$) | `168` | `0.90291` | `0.44632` | `-3.919` |
| `d > 0` (attracting) | `245` | `0.77375` | `5.22350` | `+3.958` |
| `d < 0` (repelling = `B & d<0`) | `94` | `0.89728` | `0.34071` | `-15.306` |
| `B & d > 0` | `74` | `0.91007` | `0.58048` | `+10.546` |

### Stratified Real-Cycle vs $1{:}5$ Matched $(K, S)$ Rational-Bridge Comparison

| Observable | `ALL` Real/Br (`zW / zP`) | `Stratum A` (`zW / zP`) | `Stratum B` (`zW / zP`) | `d > 0` (`zW / zP`) | `B & d < 0` (`zW / zP`) | Gate-0 Diagnosis |
|---|---:|---:|---:|---:|---:|---|
| $h_{\mathrm{Weil}}$ | `6.100 / 18.926` (`-27.48 / -13.15`) | `-23.30 / -11.03` | `-16.55 / -8.56` | `-25.41 / -12.10` | `-12.37 / -6.50` | Integrality tautology `[P]` |
| $h_{\mathrm{gap}} = h_{\mathrm{Weil}} - \overline{\ln x}$ | `0.000 / 12.855` (`-29.44 / -13.16`) | `-24.72 / -11.03` | `-19.19 / -8.57` | `-27.09 / -12.10` | `-14.61 / -6.51` | $= \ln D_{\mathrm{red}}$ tautology `[P]` |
| $\Delta\hat{h}_{z^2-1}$ (`CS_gap`) | `-0.001 / -0.003` (`+4.82 / +3.10`) | `+4.87 / +3.00` | `+1.38 / +1.00` | `+4.86 / +3.12` | `-0.00 / -1.03` | Sub-unity A-artifact `[R]` |
| $\mathrm{Var}_i(\ln x_i)$ | `0.855 / 0.775` (`+1.51 / +2.51`) | `+1.65 / +2.49` | `+0.49 / +0.67` | `+1.62 / +2.60` | `+0.15 / +0.20` | Null in B (`B&d>0`: `+0.54/+0.76`) `[R]` |
| $\mathrm{Span}(\ln x_i)$ | `2.815 / 2.688` (`+1.11 / +2.42`) | `+1.21 / +2.40` | `+0.35 / +0.67` | `+1.19 / +2.49` | `+0.12 / +0.22` | Null in B (`B&d>0`: `+0.38/+0.71`) `[R]` |
| Lehmer $m(f_C)/K$ | `1.611 / 1.500` (`+1.43 / +2.63`) | `+1.53 / +2.49` | `+0.52 / +0.89` | `+1.44 / +2.50` | `+0.48 / +0.88` | Null in B (`B&d>0`: `+0.27/+0.43`) `[R]` |
| Centered Mahler | `0.335 / 0.321` (`+1.26 / +2.26`) | `+1.23 / +2.01` | `+0.72 / +1.08` | `+1.30 / +2.25` | `+0.36 / +0.53` | Null in B (`B&d>0`: `+0.67/+1.02`) `[R]` |
| $\mathrm{Skew}(\ln x_i)$ ($K \ge 3$) | `-0.286 / -0.215` (`-2.01 / -2.31`) | `-1.69 / -1.79` | `-1.55 / -1.49` | `-1.59 / -1.78` | `-1.73 / -1.67` | Null across all strata `[R]` |

Two targeted diagnostics seal the Gate-0 autopsy `[C]`:
- **Stratum-A Sub-Unity Bridge Artifact:** In Stratum A ($x_{\min} < |d|$), `22/855` (`2.6%`) rational bridges contain sub-unity states $x_i < 1$ (inducing $O(1)$ shifts in $\Delta\hat{h}_{z^2-1}$ and inflating small-$x_{\min}$ variance), compared to **`0/840` (`0.0%`)** in Stratum B, where `CS_gap` vanishes to `+1.38/+1.00` (and `-0.00/-1.03` on `B & d < 0`). Restricting to $K \ge 3$ ($n = 316$) leaves all conclusions unchanged (`Var`: `zW = +1.50`, `Lehmer`: `zW = +1.44`).
- **No Selective Cyclotomic-Primitive Barrier:** Across the `700` rational bridges with $\gcd(K, S) > 1$ and nontrivial both $D_{\mathrm{old}}$ and $D_{\mathrm{cyc}}$, the mean logarithmic GCD cancellation fraction in $D_{\mathrm{old}}$ is `0.3604` vs `0.3648` in $D_{\mathrm{cyc}}$—virtually indistinguishable `[R]`.

---

## Summary of Proved Theorems, Refutations, & Disposition

### Proved Exact Theorems (`[P]`)
1. **Theorem 1.1:** Exact Lagrange leading coefficients $c_{p-1} = (1-q+2d)/8$ and $c_{p-2} = -d/8 \pmod p$ for $T_p^{(q,d)}$, proving $\deg P_p^{(3,1)} = p-2$ for all $p \ge 5$ and algebraic non-liftability to any fixed-degree rational map over $\mathbb{Q}$.
2. **Theorem 1.2:** Exact parabolic/formal periodicity at $\infty$ for $\phi_{q,d}$ ($\lambda(\infty) = 4/(q+1)$) and exact $\mathbb{Q}$-period-$2$ criterion $d^2 - 16 = \square$.
3. **Theorem 1.3:** Exact Collatz dynatomic cyclotomic factorization $|2^S - q^K| = \prod_{r \mid g} |\Phi_r(2^{S/g}, q^{K/g})|$ and divisibility $K \mid N_{\mathrm{prim}}(K, S)$.
4. **Theorem 2.1:** Global product-formula multiplier identity $|\lambda|_\infty |\lambda|_2 |\lambda|_q = 1$, universal $2$-adic repulsion, universal $q$-adic attraction, and Sign-Multiplier Duality for positive real cycles.
5. **Theorem 2.2:** Exact $2$-adic holomorphic index series $I_K^{\mathrm{2-adic}}(q) = -\sum_{m \ge 1} (2^m / (q^m(1-2^m)))^K$ with exact valuation $v_2(I_K^{\mathrm{2-adic}}(q)) = K \ge 1$, obstructing any global $\mathbb{P}^1(\mathbb{Q}_2)$ rational realization.
6. **Theorem 3.1 & 3.2:** Collapse of all degree-$d > 1$ Call–Silverman limits on affine-branch maps; exact $\mathbb{Z}_{(2)}$ denominator preservation $b' = b/\gcd(q, b)$ and projective Weil-height floor.
7. **Theorem 4.1:** Minimum-element floor $x_{\min} \ge |d|$ for all positive cycles of $3x - |d|$ ($d < 0$).

### Refuted Hypotheses (`[R]`)
1. *Collatz mod-$p$ maps or $2$-adic periodic multiplier spectra embed into fixed-degree algebraic endomorphisms of $\mathbb{P}^1$:* Refuted algebraically by Theorems 1.1 and 2.2.
2. *Call–Silverman canonical heights or degree-$1$ Lyapunov heights distinguish `3x+1` from nontrivial-cycle maps (`3x-1`, `3x+5`, `3x-5`):* Refuted by Theorem 3.1 and `20,480` exact 256-bit trajectories.
3. *Projective Weil heights, Call–Silverman local-height gaps, Lehmer/Mahler cycle measures, or cyclotomic primitive denominator factors separate real integer cycles from matched $(K, S)$ rational bridges beyond the integrality tautology $D_{\mathrm{red}} = 1$:* Refuted across all $339$ real cycles and $1{,}695$ bridges (`|zW| <= 1.55`, `|zP| <= 1.49` across all scale-invariant observables in Stratum B; `D_old` vs `D_cyc` cancellation `0.3604` vs `0.3648`).

### Verification Reproducibility
All four standalone C11 verification binaries compile cleanly under `-O2 -Wall -Wextra -Werror -std=c11 -lm` and complete end-to-end under strict 240 MB virtual-memory and 12-second timeout bounds with `0` assertion failures (`EXIT 0`, total compile + replay time `3.36 s`).

---

# Continent 368: Discrete Differential Geometry of Curves & Surfaces — Discrete Curve-Shortening Flow, Exact Willmore Bending Energy, Turning Numbers / Fáry–Milnor, & Gauss–Bonnet Polyhedra on Collatz Orbits & Real Cycles

**Dossier:** Candidate Dossier `#150` · **Elimination Filter Test:** `#395` · **Lean Footprint:** `0 LOC`  
**Replay Verification:** Four C11 binaries (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`), `12.26 s` end-to-end replay, `0` certification errors.  
**Epistemic Tags:** `[P]` Proved mathematically · `[C]` Computationally verified · `[R]` Refuted · `[H]` Hypothesis

---

## Executive Summary & Gate-0 Verdict

We cast affine Syracuse dynamics $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ into **discrete differential geometry** across four orthogonal objects: (1) 2D and 3D log-return delay curves $\gamma_t = (\log_2 x_t, \log_2 x_{t+1})$ and $\Gamma_t = (\log_2 x_t, \log_2 x_{t+1}, \log_2 x_{t+2})$ measuring exact turning angles, Menger curvature, scale-invariant Willmore bending energy, and 3D Frenet torsion; (2) semi-implicit **Discrete Curve-Shortening Flow (Gage–Hamilton–Grayson)** on convex Böhm–Sontag Newton polygons $\mathcal{N}_{\mathrm{closed}}(\mathbf{v})$ and closed phase polygons; (3) closed triangulated Collatz polyhedral 2-manifolds (Abelian Schreier Clifford tori $T^2$, capped 2-step cycle bands $S^2 / \mathbb{RP}^2$, and double-cone suspension spheres $\Sigma \Gamma_3(C) \cong S^2$) certifying **exact discrete Gauss–Bonnet** ($\sum_v K_v = 2\pi\chi(M)$ to $\le 3.99 \times 10^{-17}$) and Chern–Lashof bounds; and (4) the complete real-cycle atlas (`339` canonical primitive positive cycles of `3x+d` for odd $|d| \le 255$ plus `5x+1` vs. `1,695` matched $(K, S)$ primitive rational bridges).

**Gate-0 Separation Verdict: REFUTED `[R]` across all four pillars.** On `4,096` 256-bit Haar orbits, every 2D/3D delay-curve curvature, Menger, Willmore, and torsion invariant is universal across all four $q=3$ maps (`3x+1`, `3x-1`, `3x+5`, `3x-5`) and `IID-Geom(1/2)` (`max |Welch z| = 1.66` across 32 tests). On `2,048` 256-bit Haar Newton polygons ($K=32$), all five isoperimetric, Willmore, and CSF relaxation invariants are identical across all five affine maps—including `5x+1` (`max |Welch z| = 2.36`). On the asymptotic real-cycle stratum ($x_{\min} \ge |d|, K \ge 3$, $n = 162$ vs. `810` matched bridges), **all 16/16** discrete differential-geometric invariants are strictly null (`max |Welch z| = 0.83`, `max |Paired z| = 1.16`). Conversely, the investigation proves **ten exact discrete differential-geometric theorems `[P]`**, refutes three tempting geometric conjectures (3D zero-chirality torsion by time reversal, quadratic Sturmian tip Willmore blowup, and naive $k=2$ rescaled CSF eigenvalue $3$ vs. exact $2$), and uncovers an exact **drift-induced 3D helicity inversion** between open Haar trajectories (`+0.256` rad) and zero-drift closed cycles (`-0.232` rad).

| Pillar | Primary Exact Theorem `[P]` | Exact / Theoretical Value | Certified Observation `[C]` | Gate-0 Separation |
| :--- | :--- | :---: | :---: | :---: |
| **1. 2D/3D Delay Curves** | Dyadic turning ratchet $\mathbb{E}[\theta_t] = -\frac{3\pi}{16}$ ($q{=}3$), $-\frac{\pi}{4}$ ($q{=}5$); chiral 3D torsion $\mathbb{E}[\tau_t] \neq 0$ | $-\frac{3\pi}{16} = -0.58905$; $\mathbb{E}[\tau^{\mathrm{sym}}]=+0.25576$ ($q{=}3$), $-0.60834$ ($q{=}5$) | `3x+1`: $-0.58625$ ($z{=}+0.96$), $+0.24978$ ($z{=}-1.57$); `5x+1`: $-0.78738$, $-0.60453$ | **REFUTED `[R]`** (`max|z| = 1.66`, 32 tests) |
| **2. Discrete CSF & Newton** | Tangential-equilibrated CSF ($\lambda_{\mathrm{CSF}}{=}2$); $Q_{\mathrm{Stn}}(\varphi){=}0.25087$ vs. $K Q_{\mathrm{Sturm}} \to \frac{\pi}{1+\varphi^2}=0.86832$ | $-\dot{A}=2\pi$, $\lambda_{\mathrm{CSF}}=2.000$, $\widetilde{W} \to 4\pi^2 = 39.4784$ | $-\dot{A}=6.2731$, $\hat{\lambda}=1.9852$, $0$ mono. viols; `(377,610)`: $K Q_{\mathrm{Sturm}}=0.85212$ | **REFUTED `[R]`** (`max|z| = 2.36`, all 6 maps) |
| **3. Gauss–Bonnet Surfaces** | Schreier $T^2$ ($\chi{=}0$); 2-step band parity: even $K \!\to\! S^2$ ($\chi{=}2$), odd $K \!\to\! \mathbb{RP}^2$ ($\chi{=}1$); CL $\sum|K_v|\ge 4\pi$ | $\sum K_v = 2\pi\chi$; Clifford $8\pi = 25.1327$, $2\pi^2=19.7392$ | `2,191` closed meshes: max GB err $3.99\times 10^{-17}$; `0` CL violations | **REFUTED `[R]`** (topological identity) |
| **4. Real-Cycle DDG Atlas** | Exact Negative-Area $A(\Gamma_2) = -\frac{1}{4}\sum(z_{i+2}-z_i)^2 < 0$; simple $\implies n_{\mathrm{turn}}=-1$; zero-drift $\tau_3 < 0$ | `0` $(d{<}0, x_{\min}{<}|d|)$; $\mathbb{E}[\tau^{\mathrm{det}}] = -0.2420$; $697/697$ simple $n_{\mathrm{turn}}=-1$ | `1,896` $K{\ge}3$ curves: err $\le 6.3\times 10^{-17}$; FM $>4\pi$: `62.97%` real vs. `61.90%` br | **REFUTED `[R]`** (`16/16` asymp. null, `max|z_W|=0.83`) |

---

## 1. Pillar 1: Exact 2D/3D Delay-Curve Differential Geometry, Dyadic Turning Ratchet, & 3D Chirality

On high-altitude (256-bit Haar) odd trajectories of $T_{q,d}$, log-increments satisfy $\Delta_t = \log_2 x_{t+1} - \log_2 x_t = \log_2 q - v_t + O(d/x_t)$ with $v_t \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$ ($\mathbb{P}(v_t = m) = 2^{-m}$, $m \ge 1$). The raw 2D delay edge is $e_t = (\Delta_t, \Delta_{t+1})$, the detrended edge is $\tilde{e}_t = (2 - v_t, 2 - v_{t+1})$, and the 3D delay edge is $E_t = (\Delta_t, \Delta_{t+1}, \Delta_{t+2})$. At vertex $t$, define turning angle $\theta_t = \mathrm{atan2}(e_{t-1}\times e_t,\, e_{t-1}\cdot e_t) \in (-\pi, \pi]$, dual edge length $\bar{\ell}_t = \frac{1}{2}(\|e_{t-1}\|+\|e_t\|)$, Menger curvature $c_M = \frac{2|\sin\theta_t|}{\|e_{t-1}+e_t\|}$, and discrete Willmore bending densities $w_{\sin} = 4\sin^2(\theta_t/2)/\bar{\ell}_t$ and $w_{\tan} = 4\tan^2(\theta_t/2)/\bar{\ell}_t$.

**Theorem 1.1 (Exact Non-Degeneracy & Absence of Hairpin $\pi$-Reversals) `[P]`.** *For every odd multiplier $q \ge 3$ on the asymptotic raw 2D delay curve $e_t = (\log_2 q - v_t, \log_2 q - v_{t+1})$:*
1. *Every edge is strictly nonzero: $\|e_t\| \ge \sqrt{2}\,\mathrm{dist}(\log_2 q, \mathbb{Z}) > 0$ ($\ge 0.58695$ for $q=3$, $\ge 0.45527$ for $q=5$). By contrast, the detrended curve $\tilde{e}_t = (2-v_t, 2-v_{t+1})$ has degenerate zero-length steps with exact density $\mathbb{P}(v_t = v_{t+1} = 2) = 1/16 = 0.0625$ (verified `0.06213`–`0.06302` across all 7 series `[C]`).*
2. *Consecutive edges $e_{t-1}, e_t$ are collinear iff $(2v_t - v_{t-1} - v_{t+1})\log_2 q = v_t^2 - v_{t-1}v_{t+1}$. Because $\log_2 q \notin \mathbb{Q}$ for odd $q \ge 3$, both sides vanish simultaneously, forcing $(v_{t-1}-v_{t+1})^2 = 0 \implies v_{t-1} = v_t = v_{t+1}$ and hence $e_{t-1} = e_t$ ($\theta_t = 0$). Exact $\pi$-reversals ($\theta_t = \pi$) are impossible, so $\tan(\theta_t/2)$ and $w_{\tan}$ are finite at every lattice triple. $\square$*

*(For $q=5$, the near-collinear triples $(1,3,2)$ and $(2,3,1)$ achieve $\Delta_0\Delta_2 = 0.4256 \approx \Delta_1^2 = 0.4598$, yielding $\theta \approx 3.103$ rad and amplifying $\mathbb{E}[w_{\tan}]$ to `601.15` vs. `31.34` for $q=3$ `[C]`.)*

**Theorem 1.2 (Exact Dyadic-Rational 2D Turning-Rate Law) `[P]`.** *Although $\theta_t = \mathrm{atan2}(\Delta_{t-1}\Delta_{t+1} - \Delta_t^2,\, \Delta_{t-1}\Delta_t + \Delta_t\Delta_{t+1})$ is a transcendental function of $\log_2 q$, its stationary expectation under $v_t \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$ is an exact dyadic-rational multiple of $\pi$:*
$$\mathbb{E}[\theta_t] = \begin{cases} -\dfrac{3\pi}{16} = -0.5890486225\text{ rad} & (q = 3,\; \text{winding rate } -\tfrac{3}{32}\text{ turns/step}), \\[6pt] -\dfrac{\pi}{4} = -0.7853981634\text{ rad} & (q = 5,\; \text{winding rate } -\tfrac{1}{8}\text{ turns/step}). \end{cases}$$
*Proof:* Let $\phi_t = \arg(e_t) \in (-\pi, \pi]$. Then $\theta_t = \phi_t - \phi_{t-1} + 2\pi k_t$ where $k_t \in \{-1, 0, +1\}$ counts branch-cut crossings across the negative real axis. By stationarity $\mathbb{E}[\phi_t - \phi_{t-1}] = 0$, so $\mathbb{E}[\theta_t]/(2\pi) = \mathbb{E}[k_t]$. Because the 2D delay shift $(a,b) \mapsto (b,c)$ forms a one-way clockwise de Bruijn quadrant ratchet ($Q_1 \to Q_4 \to Q_3 \to Q_2 \to Q_1$), the negative real axis is crossed solely by three transitions: (i) $Q_3 \to Q_2$ always yields $k_t = -1$; (ii) $Q_4 \to Q_2$ yields $k_t = -1$ iff $|\Delta_t| > \sqrt{\Delta_{t-1}\Delta_{t+1}}$; (iii) $Q_2 \to Q_4$ yields $k_t = +1$ iff $\sqrt{\Delta_{t-1}\Delta_{t+1}} > \Delta_t$. For $q=3$ ($\Delta>0 \iff v=1$), these probabilities sum to $-\frac{1}{8} - \frac{1}{16} + (\frac{1}{8}-\frac{1}{32}) = -\frac{3}{32}$. For $q=5$ ($\Delta>0 \iff v\in\{1,2\}$), they sum to $-\frac{3}{64} - (\frac{9}{128}+\frac{5}{128}) + (\frac{1}{64}+\frac{1}{64}) = -\frac{1}{8}$. Exact $\mathrm{Geom}(1/2)^3$ summation ($\sum v_i \le 42$, mass $1 - 2.1\times 10^{-10}$) certifies both constants to error $\le 1.56 \times 10^{-10}$ `[C]`. $\square$

**Theorem 1.3 (3D Delay-Torsion Chirality & Refutation of Time-Reversal Zero-Chirality) `[P]` / `[R]`.** *The naive conjecture that $\mathbb{E}[\tau_t] = 0$ by time-reversal symmetry of i.i.d. $\mathrm{Geom}(1/2)$ increments is **FALSE `[R]`**. Proof: Let $H_t = [E_{t-1}, E_t, E_{t+1}]$ be the $3\times 3$ Hankel increment matrix, $b_t = E_{t-1}\times E_t$, and $\tau_t = \mathrm{atan2}((b_t\times b_{t+1})\cdot \hat{E}_t,\, b_t\cdot b_{t+1})$ with $(b_t\times b_{t+1})\cdot E_t = \|E_t\|^2 \det H_t$. Under time reversal $(v_{t-1},\dots,v_{t+3}) \mapsto (v_{t+3},\dots,v_{t-1})$, $H_t' = J H_t J$ (anti-diagonal reversal $J$, $\det J = -1$), whence $b_t' = +J b_{t+1}$, $b_{t+1}' = +J b_t$, $b_t'\cdot b_{t+1}' = b_t\cdot b_{t+1}$, and $\det H_t' = (\det J)^2 \det H_t = +\det H_t$. Thus discrete 3D torsion $\tau_t$ is **EVEN** under time reversal. Only parity inversion $\Delta \mapsto -\Delta$ negates $\tau_t$, and parity is broken by both drift $\mu = \log_2 q - 2$ and third central moment $\mu_3 = -\mathbb{E}[(v-2)^3] = -6$:*
$$\mathbb{E}[\det H_t] = -5\mu\sigma^2 - \mu_3 = 6 - 10(\log_2 q - 2) = \begin{cases} +10.150375 & (q = 3), \\ +6.000000 & (\text{detrended } \mu = 0), \\ +2.780719 & (q = 5). \end{cases}$$
*Moreover, exact 2-periodic zig-zags $(v_0, v_1, v_0, v_1, v_0)$ ($v_0 \neq v_1$) have $E_{t-1} = E_{t+1}$ and $b_{t+1} = -b_t$, placing $\tau_t$ identically on the unoriented $\pm\pi$ branch cut with exact probability $\sum_{a\neq b} 2^{-(3a+2b)} = \frac{1}{21} - \frac{1}{31} = \frac{10}{651} \approx 0.015361$; naive `atan2(+0,-1) = +pi` injects an artificial $+\frac{10\pi}{651} = +0.048258$ offset into unperturbed lattice sums versus finite-precision orbits. Using symmetric branch-cut torsion $\tau_t^{\mathrm{sym}}$ ($\pm\pi \mapsto 0$ for signed chirality, $\pi$ for $|\tau_t|$), exact $\mathrm{Geom}(1/2)^5$ summation ($\sum v_i \le 40$, mass $1 - 9.3\times 10^{-8}$) yields **opposite helical chiralities**: $\mathbb{E}[\tau^{\mathrm{sym}}] = \mathbf{+0.255757}$ (right-handed, $q=3$), $\mathbf{-0.242010}$ (left-handed, detrended $\mu=0$), and $\mathbf{-0.608341}$ (left-handed, $q=5$) `[C]`. $\square$*

### 5-Map Control Gauntlet on 256-Bit Haar Orbits (`4,096` Seeds, `N = 64` Steps) `[C]`

| Map / Control | $\mathbb{E}[\theta_t]$ (`z` vs `3x+1`) | $\mathbb{E}[|\theta_t|]$ (`z`) | $\widetilde{W}_{\sin}/N^2$ (`z`) | $\mathbb{E}[c_M]$ (`z`) | $\mathbb{E}[\theta_t^{(3)}]$ (`z`) | $\mathbb{E}[\tau_t^{\mathrm{sym}}]$ (`z`) | $\mathbb{E}[|\tau_t|]$ (`z`) | DetZero |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Exact `q=3` Law `[P]`** | **$-0.589049$** | **$1.504315$** | **$2.746371$** | **$0.989015$** | **$1.514518$** | **$+0.255757$** | **$1.265061$** | **$0.06250$** |
| `3x+1` (Haar) | $-0.586252$ (`ref`) | $1.503066$ (`ref`) | $2.707951$ (`ref`) | $0.989024$ (`ref`) | $1.513163$ (`ref`) | $+0.249784$ (`ref`) | $1.265097$ (`ref`) | $0.06213$ |
| `3x-1` (Haar) | $-0.590181$ (`-0.95`) | $1.501377$ (`-0.51`) | $2.707601$ (`-0.04`) | $0.988467$ (`-0.16`) | $1.511242$ (`-0.65`) | $+0.257566$ (`+1.45`) | $1.264721$ (`-0.10`) | $0.06255$ |
| `3x+5` (Haar) | $-0.593110$ (`-1.64`) | $1.504492$ (`+0.43`) | $2.711526$ (`+0.38`) | $0.990977$ (`+0.58`) | $1.514840$ (`+0.57`) | $+0.250803$ (`+0.19`) | $1.261835$ (`-0.83`) | $0.06225$ |
| `3x-5` (Haar) | $-0.585069$ (`+0.28`) | $1.502105$ (`-0.29`) | $2.701887$ (`-0.64`) | $0.988442$ (`-0.17`) | $1.512385$ (`-0.26`) | $+0.256371$ (`+1.22`) | $1.267316$ (`+0.56`) | $0.06302$ |
| `IID-q3` | $-0.593119$ (`-1.66`) | $1.502777$ (`-0.09`) | $2.708122$ (`+0.02`) | $0.991360$ (`+0.69`) | $1.513563$ (`+0.14`) | $+0.251401$ (`+0.30`) | $1.260855$ (`-1.09`) | $0.06242$ |
| **Exact `q=5` Law `[P]`** | **$-0.785398$** | **$1.312003$** | **$1.850871$** | **$0.623000$** | **$1.345670$** | **$-0.608341$** | **$1.331091$** | **$0.06250$** |
| `5x+1` (Haar) | $-0.787376$ (`-2.02`*) | $1.316982$ (`+2.01`*) | $1.851048$ (`+1.96`*) | $0.626376$ | $1.350368$ | $-0.604526$ (`+1.86`*) | $1.336553$ | $0.06244$ |
| `IID-q5` | $-0.779475$ | $1.309684$ | $1.836846$ | $0.621581$ | $1.343596$ | $-0.614532$ | $1.335187$ | $0.06236$ |

*\*`5x+1` $z$-scores vs. `IID-q5`. On `3x+1`, $\mathbb{E}[\tau^{\mathrm{sym}}]=+0.249784$ rejects naive zero-chirality ($\mathbb{E}[\tau]=0$) at **$z = +65.49$ `[R]`** while matching exact $+0.255757$ ($z = -1.57$).*

### Small-Seed Finite-Altitude Cycle-Capture Contrast (`4,096` Odd Seeds $x_0 \in [11, 8201]$, $\le 64$ Positive Steps) `[C]`

| Map | Positive Orbits $n$ | $\mathbb{E}[\theta_t]$ | $\mathbb{E}[|\theta_t|]$ | $\widetilde{W}_{\sin}/N^2$ | $\mathbb{E}[\tau_t^{\mathrm{sym}}]$ | Finite-Altitude Mechanism |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `3x+1` | `4,096` | $-0.61333$ | $1.44267$ | $1.16201$ | $-0.00471$ | Rapid capture into $1 \to 1$ fixed point |
| `3x-1` | `4,096` | $+0.27355$ | $1.93690$ | $2.62588$ | $-0.02482$ | Capture into $\{5,7\}$ and $17$-cycles |
| `3x+5` | `4,096` | $-1.20600$ | $1.71943$ | $2.18234$ | $-0.04538$ | Capture into $\{1,5,19,23,\dots\}$ cycles |
| `3x-5` | `3,865` | $-0.39300$ | $1.61039$ | $2.52783$ | $+0.26806$ | Positivity exit at $x=1 \mapsto -2$ |
| `5x+1` | `4,096` | $-0.77645$ | $1.35928$ | $1.90573$ | $-0.72267$ | Divergent $+0.322$ bit/step drift |

*All large small-seed discrepancies are pure low-altitude cycle-capture artifacts that vanish identically at 256-bit Haar altitude (`max|z| = 1.66` across 32 $q=3$ tests).*

---

## 2. Pillar 2: Discrete Curve-Shortening Flow (Gage–Hamilton–Grayson) & Newton Polygons

For a closed CCW polygon $P = (p_0, \dots, p_{M-1}) \subset \mathbb{R}^2$ with edge lengths $\ell_i = \|e_i\|$, dual lengths $\bar{\ell}_i = \frac{1}{2}(\ell_{i-1}+\ell_i)$, perimeter $L(P) = \sum \ell_i$, area $A(P)$, and isoperimetric quotient $Q(P) = 4\pi A(P)/L(P)^2$, we implement semi-implicit **tangential-equilibrated Discrete Curve-Shortening Flow** via $O(M)$ cyclic-tridiagonal Sherman–Morrison solves.

**Theorem 2.1 (Exact Normal-Curvature + Tangential-Equilibration Identity & Discrete Fenchel–Willmore Bound) `[P]`.**
1. *Writing $p_{i+1} - p_i = \ell_i \mathbf{t}_i$ and $p_i - p_{i-1} = \ell_{i-1}\mathbf{t}_{i-1}$, the uniform-weight discrete Laplacian splits identically into exact discrete curvature normal $\kappa_i^{\sin}\mathbf{n}_i = (\mathbf{t}_i - \mathbf{t}_{i-1})/\bar{\ell}_i$ plus an exact tangential arc-length equalization drift preventing corner vertex bunching:*
$$\frac{p_{i+1} - 2p_i + p_{i-1}}{\bar{\ell}_i^2} = \frac{\mathbf{t}_i - \mathbf{t}_{i-1}}{\bar{\ell}_i} + \frac{\ell_i - \ell_{i-1}}{2\bar{\ell}_i^2}(\mathbf{t}_i + \mathbf{t}_{i-1}).$$
2. *For every closed polygon $P \subset \mathbb{R}^d$ ($d \ge 2$), Cauchy–Schwarz on $\sum \bar{\ell}_i = L(P)$, Fenchel's theorem $\sum |\theta_i| \ge 2\pi$, and $2\tan(x/2) \ge x$ yield the sharp discrete Fenchel–Willmore lower bound:*
$$\widetilde{W}_{\tan}(P) = L(P)\sum_i \frac{4\tan^2(\theta_i/2)}{\bar{\ell}_i} \;\ge\; \widetilde{W}_{\mathrm{arc}}(P) = L(P)\sum_i \frac{\theta_i^2}{\bar{\ell}_i} \;\ge\; \left(\sum_i |\theta_i|\right)^2 \;\ge\; 4\pi^2 \approx 39.478418,$$
*with equality in $\widetilde{W}_{\mathrm{arc}} = 4\pi^2$ for every regular $M$-gon (and every rectangle). Under area-preserving CSF on a nearly circular $k=2$ ellipse $r(\phi) = R(t)(1+\epsilon(t)\cos 2\phi)$, unrescaled shrinkage $\dot{R} = -1/R$ combined with $\partial_t(R\epsilon) = -(k^2-1)\epsilon/R$ yields $\dot{\epsilon} = -(k^2-2)\epsilon/R^2 = -2\epsilon/R^2$ (refuting the naive unshifted $k^2-1 = 3$ rate `[R]`), so $1 - Q(t) \propto \epsilon^2 \propto e^{-4t/R^2}$ and the dimensionless spectral decay eigenvalue is $\lambda_{\mathrm{CSF}} = -\frac{A}{2\pi}\frac{d}{dt}\ln(Q_{\mathrm{reg}}-Q) = \mathbf{2.000000}$. $\square$*

### Gage–Hamilton–Grayson Discrete CSF Benchmark Certification (`M = 128`, $Q_{\mathrm{reg}}(128) = 0.9997992$) `[C]`

| Benchmark Shape | Initial $Q_0$ | Final $Q_{\mathrm{end}}$ | Resampled $\widetilde{W}_{\mathrm{arc}}^{(128)}$ Initial $\to$ Final | Norm. $\tau_{0.99}$ | Monotonicity Viols ($\Delta Q < 0$) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| Equilateral Triangle | $0.604600$ | $0.999751$ | $1441.8 \to 39.4934$ ($4\pi^2 = 39.4784$) | $0.5442$ | `0` |
| Unit Square | $0.785398$ | $0.999751$ | $1263.3 \to 39.5068$ | $0.2099$ | `0` |
| $4{:}1$ Rectangle | $0.502655$ | $0.999750$ | $1138.6 \to 39.4842$ | $2.5346$ | `0` |
| $5{:}1$ Ellipse | $0.446814$ | $0.999751$ | $285.5 \to 39.4842$ | $2.6278$ | `0` |

*Auxiliary exact PDE certifications: unrescaled Gage–Hamilton area loss $-\dot{A} = 6.273105$ vs. exact $2\pi = 6.283185$ (`rel_err = 1.60e-3`); area-preserving $k=2$ ellipse decay $-\frac{d}{dt}\ln(Q_{\mathrm{reg}}-Q) = 3.97042$ vs. exact `4.00000`, giving $\hat{\lambda}_{\mathrm{CSF}} = 1.98521$ vs. exact `2.00000` (`rel_err = 0.74%`) `[C]`.*

**Theorem 2.2 (Steiner Isoperimetric Ceiling vs. Sturmian Thin-Needle Collapse & Linear Klein-Sail Blowup) `[P]` / `[R]`.** *For the closed Böhm–Sontag Newton polygon $\mathcal{N}_{\mathrm{closed}}(\mathbf{v}) = \mathrm{Conv}\{(j, A_j) : 0 \le j \le K\}$ with $S/K \to \alpha > 1$:*
1. ***Steiner extremal** $\mathbf{v}_{\mathrm{Stn}} = (1^{K-1}, S-K+1)$ is an exact triangle with $A_{\mathrm{Stn}} = \frac{1}{2}(K-1)(S-K)$, achieving a strictly positive asymptotic isoperimetric limit $Q_{\mathrm{Stn}}(\alpha) = \frac{2\pi(\alpha-1)}{(\sqrt{2}+\alpha-1+\sqrt{1+\alpha^2})^2}$ (`0.244996` at $\alpha = \log_2 3$; `0.250867` at $\alpha = \varphi$), finite $\widetilde{W}_{\tan} = O(1)$, and finite dimensionless CSF relaxation time $\tau_{\mathrm{CSF}} = O(1)$.*
2. ***Coprime Sturmian extremal** $A_j = \lfloor j S / K \rfloor$ lies inside the strip $0 \le S j - K y \le K-1$ of area $K-1$ and diagonal length $\sqrt{K^2+S^2}$, forcing thin-needle isoperimetric collapse $Q(\mathcal{N}_{\mathrm{Sturm}}) \le \frac{\pi(K-1)}{K^2+S^2} = O(1/K) \to 0$. Along Fibonacci pairs $(F_n, F_{n+1})$, $A_{\mathrm{Sturm}} \sim K$ yields the exact limit $K\,Q(\mathcal{N}_{\mathrm{Sturm}}) \to \frac{\pi}{1+\varphi^2} = 0.868315$ and linear CSF blowup $\tau_{\mathrm{CSF}} = \Theta(K) \to \infty$.*
3. ***Klein-Sail Refutation of Quadratic Tip Blowup `[R]`:** Because the Fibonacci-Sturmian lower hull begins with $(0,0)\to(1,1)$ (slope $1$) and terminates with $(K-1, S-2)\to(K,S)$ (slope $2$), **both needle tips maintain constant $\Theta(1)$ interior angles** ($\arctan\varphi - \pi/4 \approx 0.232$ rad and $\arctan 2 - \arctan\varphi \approx 0.090$ rad), refuting quadratic $\Theta(K^2)$ tip blowup in $\widetilde{W}_{\tan}$; instead, the $O(1)$-scale Klein-sail corners at $(1,1)$ and $(K-1, S-2)$ drive **exact linear $\Theta(K)$ Willmore blowup** in both $\widetilde{W}_{\mathrm{arc}}$ and $\widetilde{W}_{\tan}$ as $L = \Theta(K)$ grows. $\square$*

| Fibonacci $(K, S)$ | Steiner $Q_0$ | Steiner $\widetilde{W}_{\tan}$ | Steiner $\tau_{\mathrm{CSF}}$ | Sturmian $Q_0$ | $K \cdot Q_{\mathrm{Sturm}}$ | Sturm. $\widetilde{W}_{\mathrm{arc}}$ | Sturm. $\widetilde{W}_{\tan}$ | Sturm. $\tau_{\mathrm{CSF}}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `(5, 8)` | $0.204234$ | $1240.06$ | $3.249$ | $0.087708$ | $0.43854$ | $55.276$ | $5899.7$ | $4.53$ |
| `(8, 13)` | $0.225238$ | $1028.03$ | $3.164$ | $0.067159$ | $0.53727$ | $60.440$ | $7459.6$ | $5.14$ |
| `(13, 21)` | $0.234435$ | $961.22$ | $3.144$ | $0.048811$ | $0.63454$ | $64.482$ | $7717.3$ | $6.00$ |
| `(21, 34)` | $0.241290$ | $913.72$ | $3.133$ | $0.033393$ | $0.70125$ | $67.605$ | $8297.1$ | $7.82$ |
| `(34, 55)` | $0.244856$ | $892.25$ | $3.127$ | $0.022146$ | $0.75297$ | $70.189$ | $8536.7$ | $11.05$ |
| `(55, 89)` | $0.247244$ | $877.89$ | $3.122$ | $0.014342$ | $0.78883$ | $72.678$ | $8756.4$ | $16.34$ |
| `(89, 144)` | $0.248614$ | $870.12$ | $3.121$ | $0.009151$ | $0.81441$ | $75.584$ | $8875.2$ | $24.86$ |
| `(144, 233)` | $0.249489$ | $865.14$ | `--` | $0.005777$ | $0.83194$ | $79.565$ | $8961.8$ | `--` |
| `(233, 377)` | $0.250013$ | $862.22$ | `--` | $0.003622$ | $0.84399$ | $85.548$ | $9016.2$ | `--` |
| `(377, 610)` | $0.250341$ | $860.40$ | `--` | $0.002260$ | $0.85212$ | $94.939$ | $9057.1$ | `--` |
| **Limit $K\to\infty$ `[P]`** | **$0.250867$** | **$O(1)$** | **$O(1)$** | **$0$** | **$0.868315$** | **$\Theta(K)$** | **$\Theta(K)$** | **$\Theta(K)$** |

### 5-Map Haar Newton-Polygon CSF & Willmore Control Gauntlet (`2,048` 256-Bit Seeds, $K=32, M=32$) `[C]`

| Map | $Q_0$ (`z` vs `3x+1`) | $\widetilde{W}_{\mathrm{arc}} - 4\pi^2$ (`z`) | $\log_{10}\widetilde{W}_{\tan}$ (`z`) | $\tau_{\mathrm{CSF}}$ (`z`) | Hull Vertices (`z`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | $0.09516$ (`ref`) | $156.857$ (`ref`) | $3.6449$ (`ref`) | $5.340$ (`ref`) | $7.312$ (`ref`) |
| `3x-1` | $0.09571$ (`+0.89`) | $151.648$ (`-1.60`) | $3.6357$ (`-0.89`) | $5.328$ (`-0.68`) | $7.283$ (`-0.83`) |
| `3x+5` | $0.09548$ (`+0.52`) | $151.202$ (`-1.75`) | $3.6362$ (`-0.84`) | $5.338$ (`-0.12`) | $7.278$ (`-0.98`) |
| `3x-5` | $0.09601$ (`+1.36`) | $151.166$ (`-1.76`) | $3.6283$ (`-1.64`) | $5.320$ (`-1.14`) | $7.299$ (`-0.37`) |
| `IID-q3` | $0.09584$ (`+1.11`) | $150.245$ (`-2.04`) | $3.6360$ (`-0.87`) | $5.317$ (`-1.37`) | $7.291$ (`-0.61`) |
| `5x+1` | $0.09607$ (`+1.47`) | $149.244$ (`-2.36`) | $3.6266$ (`-1.77`) | $5.317$ (`-1.37`) | $7.257$ (`-1.57`) |
| `IID-q5` | $0.09581$ (`+1.04`) | $150.535$ (`-1.94`) | $3.6311$ (`-1.33`) | $5.329$ (`-0.61`) | $7.299$ (`-0.36`) |

*Because $v_0, \dots, v_{31}$ depend strictly on $x_0 \bmod 2^{\sum v_j}$ ($\sum v_j \approx 64 \ll 256$), 2-adic Haar equidistribution enforces identical Newton-polygon geometry across all five maps—including `5x+1` (`14,336` CSF solves, `0` monotonicity violations, `max |Welch z| = 2.36`, Gate-0 **REFUTED `[R]`**).*

---

## 3. Pillar 3: Discrete Gauss–Bonnet Polyhedral Surfaces & Cycle-Parity Topology

For any closed triangulated 2-manifold $M = (V, E, F)$ with Euler characteristic $\chi(M) = V - E + F$, vertex angle defect is $K_v = 2\pi - \sum_{\triangle \ni v}\alpha_{v,\triangle}$, obeying the exact discrete Gauss–Bonnet theorem $\sum_{v\in V} K_v = 2\pi\chi(M)$ whenever every triangle sums to $\pi$.

**Theorem 3.1 (Collatz Schreier Torus $T^2$ Flatness & Clifford Willmore Embedding) `[P]`.** *For every odd prime $p \ge 5$ where $H_p = \langle 2, 3 \rangle \le (\mathbb{Z}/p\mathbb{Z})^\times$ has $m_2 = \mathrm{ord}_p(2) \ge 5$ and index $m_3 = |H_p|/m_2 \ge 5$ with seam monodromy $3^{m_3} \equiv 2^s \pmod p$, triangulating each commuting 4-cell $(u, 2u, 6u, 3u)$ into two triangles yields a simplicial 2-torus ($V = N_p, E = 3N_p, F = 2N_p, \chi = 0$). Under the intrinsic Collatz metric $(\ell_2, \ell_3) = (1, \log_2 3)$, each vertex has 6 incident angles summing to $2\arctan(\log_2 3) + 2\arctan(1/\log_2 3) + \pi = 2\pi$, so $K_v = 0$ identically (certified `< 1e-15`). Under the seam-continuous Clifford embedding $\beta = \frac{2\pi j}{m_3}$, $\alpha = \frac{2\pi}{m_2}(i - \frac{s}{m_3}j)$ with $(R, r) = (\sqrt{2}, 1)$ and residue modulation $r(u) = 1 + \varepsilon(\frac{u}{p}-\frac{1}{2})$, $\sum_v K_v = 0$ identically while $\sum_v |K_v|$ probes the tight-torus bound $8\pi = 25.1327$ and cotangent Willmore energy $W_H = \sum_v \|\mathbf{L}_v\|^2/(4A_v)$ probes the Marques–Neves bound $2\pi^2 = 19.7392$. $\square$*

| Prime $p$ | $(m_2, m_3, N_p, s)$ | GB err ($\varepsilon{=}0$) | $\sum|K_v|$ ($\varepsilon{=}0$) | $W_H$ ($\varepsilon{=}0$) | GB err ($\varepsilon{=}0.25$) | $\sum|K_v|$ ($0.25$) | $\mathrm{Var}(K_v)$ ($0.25$) | $W_H$ ($0.25$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `31` | `(5, 6, 30, 4)` | $4.34\times 10^{-18}$ | $25.1327$ | $23.632$ | $5.64\times 10^{-18}$ | $25.0724$ | $0.78782$ | $23.752$ |
| `89` | `(11, 8, 88, 6)` | $9.97\times 10^{-18}$ | $23.1693$ | $17.828$ | $1.17\times 10^{-17}$ | $24.6435$ | $0.12105$ | $20.148$ |
| `127` | `(7, 18, 126, 2)` | $1.34\times 10^{-17}$ | $25.1327$ | $31.704$ | $1.39\times 10^{-17}$ | $29.1126$ | $0.09151$ | $42.308$ |
| `151` | `(15, 10, 150, 3)` | $1.78\times 10^{-17}$ | $25.1327$ | $30.313$ | $1.69\times 10^{-17}$ | $31.2902$ | $0.07206$ | $37.612$ |
| `223` | `(37, 6, 222, 21)` | $2.08\times 10^{-17}$ | $25.1327$ | $17.217$ | $2.30\times 10^{-17}$ | $91.6918$ | $0.28313$ | $156.994$ |
| `233` | `(29, 8, 232, 13)` | $2.21\times 10^{-17}$ | $23.2113$ | $21.148$ | $2.47\times 10^{-17}$ | $74.4735$ | $0.17941$ | $86.662$ |
| `241` | `(24, 5, 120, 1)` | $1.69\times 10^{-17}$ | $23.8961$ | $16.553$ | $9.11\times 10^{-18}$ | $51.3598$ | $0.30709$ | $30.356$ |
| `251` | `(50, 5, 250, 28)` | $2.52\times 10^{-17}$ | $23.8594$ | $16.521$ | $3.17\times 10^{-17}$ | $138.6791$ | $0.49553$ | $323.934$ |
| `257` | `(16, 16, 256, 11)` | $2.60\times 10^{-17}$ | $24.6424$ | $32.625$ | $2.86\times 10^{-17}$ | $35.9636$ | $0.03749$ | $49.934$ |
| `331` | `(30, 11, 330, 11)` | $3.99\times 10^{-17}$ | $24.8760$ | $30.583$ | $3.99\times 10^{-17}$ | $82.5501$ | $0.10491$ | $100.028$ |

**Theorem 3.2 (Exact Cycle-Parity Surface Topology Dichotomy for 2-Step Bands) `[P]`.** *For every primitive cycle $C$ of length $K \ge 5$, the 2-step band $M_{2\mathrm{step}}(C) = \bigcup_{i=0}^{K-1} \triangle(v_i, v_{i+1}, v_{i+2})$ on $\Gamma_3(C)$ has 1-step edges as interior edges and 2-step edges $(v_i, v_{i+2})$ as boundary edges:*
- ***Even $K \ge 6$:** $(v_i, v_{i+2})$ splits into two disjoint boundary loops (even/odd parity), so $M_{2\mathrm{step}}(C)$ is an **orientable cylinder**; capping with two apices gives $S^2$ ($V=K+2, E=3K, F=2K, \chi=2, \sum K_v = 4\pi$). Certified on all `169/169` even-$K \ge 6$ real cycles (`max GB err = 1.65e-17`, mean CL excess `1.5386`) `[C]`.*
- ***Odd $K \ge 5$:** $(v_i, v_{i+2})$ forms a single Hamiltonian boundary loop of length $K$, so $M_{2\mathrm{step}}(C)$ is a **non-orientable Möbius band**; capping with one apex gives the **real projective plane $\mathbb{RP}^2$** ($V=K+1, E=3K, F=2K, \chi=1, \sum K_v = 2\pi$). Certified on all `106/106` odd-$K \ge 5$ real cycles (`max GB err = 1.17e-17`, mean CL excess `3.0010`) `[C]`. $\square$*

**Theorem 3.3 (Uniform Double-Cone Suspension $\Sigma \Gamma_3(C) \cong S^2$ & Discrete Chern–Lashof Saddle Excess) `[P]`.** *Suspending $\Gamma_3(C)$ ($K \ge 3$) between canonical diagonal apices $N, S = \bar{v} \pm R_{\mathrm{rms}} \frac{(1,1,1)}{\sqrt{3}}$ yields a rotation- and translation-invariant triangulation of $S^2$ ($V = K+2, E=3K, F=2K, \chi=2$) for every parity of $K \ge 3$. By discrete Gauss–Bonnet $\sum K_v = 4\pi$ and the triangle inequality, the Chern–Lashof excess satisfies the exact saddle-curvature identity $\mathcal{E}_{\mathrm{CL}} = \frac{1}{4\pi}\sum_v |K_v| - 1 = \frac{1}{2\pi}\sum_{K_v < 0} |K_v| \ge 0$, vanishing iff the suspension is convex. $\square$*

| Triangulated Surface Family | Topology ($\chi$) | Certified Meshes $n$ | Max Gauss–Bonnet Residual | CL Viols | Mean CL Excess |
| :--- | :---: | :---: | :---: | :---: | :---: |
| Schreier Clifford Tori ($\varepsilon \in \{0, 0.25\}$) | $T^2$ ($\chi = 0$) | `20` (`10` primes) | $3.99\times 10^{-17}$ | `0` | `--` ($\chi=0$) |
| Capped 2-Step Band (Even $K \ge 6$ Real) | $S^2$ ($\chi = 2$) | `169` | $1.65\times 10^{-17}$ | `0` | $1.5386$ |
| Capped 2-Step Band (Odd $K \ge 5$ Real) | $\mathbb{RP}^2$ ($\chi = 1$) | `106` | $1.17\times 10^{-17}$ | `0` | $3.0010$ |
| Double-Cone Suspension $\Sigma\Gamma_3(C)$ (Real + Br) | $S^2$ ($\chi = 2$) | `1,896` (`316 + 1,580`) | $2.52\times 10^{-17}$ | `0` | $1.8357$ / $1.8681$ |

---

## 4. Pillar 4: Complete Real-Cycle Discrete Differential Geometry Atlas (`339` Real vs. `1,695` Bridges)

Exhaustive search over odd $|d| \le 255$ ($3 \nmid d$, $\gcd(C, 6|d|)=1$, $x_{\min} \le 2\times 10^5$, unrestricted peak) plus `5x+1` yields **`339` canonical primitive positive real cycles** (`336` of `3x+d`: `8` with $K=1$, `14` with $K=2$, `314` with $K \ge 3$; plus `3` of `5x+1`: $\{1,3\}$ at $K=2$, $\{13,33,83\}$ and $\{17,43,27\}$ at $K=3$), totaling **`316` non-degenerate ($K \ge 3$) cycles** (`294` with $K \ge 4$). Every real cycle matches exact Böhm–Sontag $\log_2 x_r$ to `8.59e-17` and achieves `339/339` canonical $x_{\min}$-shift recovery `[C]`. Each cycle is paired with `5` uniformly sampled primitive $(K, S)$ rational bridges anchored at their own canonical $x_{\min}$ shift (`1,695` total; `1,580` with $K \ge 3$). As proved for $d < 0, K \ge 2$ ($x_{\min} > |d|$), the $(d<0, x_{\min}<|d|)$ stratum is provably empty (`0/92`) `[P]/[C]`.

**Theorem 4.1 (Exact Negative-Area & Clockwise Hopf Umlaufsatz Theorem for Delay Cycles) `[P]`.** *For every closed sequence $(z_0, \dots, z_{K-1}) \in \mathbb{R}^K$ ($K \ge 2$), the signed area of its 2D delay polygon $\Gamma_2 = \{(z_i, z_{i+1})\}$ satisfies:*
$$A(\Gamma_2) = \frac{1}{2}\sum_{i=0}^{K-1}(z_i z_{i+2} - z_{i+1}^2) = -\frac{1}{4}\sum_{i=0}^{K-1}(z_{i+2} - z_i)^2 \;\le\; 0,$$
*with strict inequality $A(\Gamma_2) < 0$ for every primitive cycle of length $K \ge 3$ (and equality $A = 0$ for $K=1,2$). Consequently, by the Hopf Umlaufsatz, **every simple ($\mathrm{Cr}(\Gamma_2) = 0$) closed Collatz delay polygon has turning number $n_{\mathrm{turn}} = -1$ (never $+1$)**. $\square$*

**Global Certifications across all `1,896` $K \ge 3$ Polygons & Surfaces (`316` real + `1,580` bridges) `[C]`:**
- Whitney–Graustein turning-number integrality: max residual `3.47e-18` (`< 1e-13`). Real turning-number signs: **289 negative (91.5%), 25 zero, 2 positive** (both non-simple self-intersecting).
- Exact Negative-Area identity: max residual `6.25e-17`; Hopf Umlaufsatz ($\mathrm{Cr}=0 \implies n_{\mathrm{turn}}=-1$): **`0` violations** across all `114/316` simple real cycles and `583/1,580` simple bridges (`697/697`).
- Fenchel 3D bound ($\mathcal{K}_3 \ge 2\pi$): `0` violations. **Fáry–Milnor knotting-threshold census ($\mathcal{K}_3 > 4\pi$):** `199/316` (`62.97%`, minimum $K = 6$, matching Randell's stick number $\mathrm{stick}(3_1) = 6$) real cycles vs. `978/1,580` (`61.90%`) bridges (necessary, not sufficient, for knotting).
- **Drift-Induced 3D Helicity Inversion `[C]`:** Closing a `3x+d` orbit into a zero-drift cycle ($S/K \approx \log_2 3$) **flips 3D Frenet chirality** from right-handed on open Haar trajectories (`+0.2558` rad, Pillar 1) to left-handed on closed cycles (`-0.2321` real / `-0.2217` bridges, $z_P = -0.32$), matching the exact detrended zero-drift $\mathrm{Geom}(1/2)^5$ prediction (`-0.2420` rad)!

### Stratified Real Cycles vs. `5x` Matched $(K, S)$ Primitive Rational Bridges (`16` DDG Invariants) `[C]`

| DDG Invariant | Asymp. All ($n{=}162^*$) Real / Br ($z_{\mathrm{W}}, z_{\mathrm{P}}$) | $d{>}0, x_{\min}{\ge}|d|$ ($n{=}70$) $z_{\mathrm{P}}$ | $d{<}0, x_{\min}{\ge}|d|$ ($n{=}92$) $z_{\mathrm{P}}$ | Small $d{>}0, x_{\min}{<}|d|$ ($n{=}152$) Real / Br ($z_{\mathrm{W}}, z_{\mathrm{P}}$) | `5x+1` ($n{=}2$) Real / Br |
| :--- | :---: | :---: | :---: | :---: | :---: |
| 2D $\mathcal{K}_2/(2\pi K)$ | $0.2509 / 0.2493$ (`+0.29`, `+0.28`) | $-0.50$ | $+0.84$ | $0.2635 / 0.2668$ (`-0.72`, `-0.94`) | $0.3333 / 0.3333$ |
| 2D $n_{\mathrm{turn}}/K$ | $-0.1293 / -0.1305$ (`+0.18`, `+0.21`) | $-0.64$ | $+0.83$ | $-0.1798 / -0.1879$ (`+1.13`, `+1.73`) | $-0.3333 / -0.3333$ |
| 2D $|n_{\mathrm{turn}}|/K$ | $0.1319 / 0.1344$ (`-0.38`, `-0.45`) | $+0.37$ | $-0.96$ | $0.1798 / 0.1879$ (`-1.13`, `-1.73`) | $0.3333 / 0.3333$ |
| 2D Crossings $/ K$ | $0.2939 / 0.3175$ (`-0.78`, `-1.16`) | $-1.58$ | $-0.36$ | $0.3595 / 0.4058$ (`-1.21`, `-2.51`) | $0.0000 / 0.0000$ |
| 2D $\widetilde{W}_{\sin}/K$ | $28.652 / 28.382$ (`+0.14`, `+0.39`) | $-0.38$ | $+1.01$ | $47.513 / 46.598$ (`+0.22`, `+0.91`) | $8.8190 / 8.7811$ |
| 2D $|Q_2|$ | $0.3560 / 0.3559$ (`+0.00`, `+0.00`) | $+0.40$ | $-0.41$ | $0.3156 / 0.3085$ (`+0.39`, `+0.88`) | $0.5440 / 0.5422$ |
| 3D $\mathcal{K}_3/(2\pi)$ | $3.1912 / 3.1758$ (`+0.08`, `+0.27`) | $-0.64$ | $+0.94$ | $4.6913 / 4.7699$ (`-0.21`, `-1.56`) | $1.0000 / 1.0000$ |
| 3D FM ($\mathcal{K}_3{>}4\pi$) % | $59.26\% / 58.02\%$ (`+0.29`, `+0.49`) | $+0.31$ | $+0.38$ | $67.76\% / 66.84\%$ (`+0.22`, `+0.55`) | $0.00\% / 0.00\%$ |
| 3D $\overline{|\tau_3|}$ ($K{\ge}4$) | $1.1912 / 1.1624$ (`+0.83`, `+0.88`) | $-0.04$ | $+1.18$ | $1.1116 / 1.1042$ (`+0.16`, `+0.26`) | `--` ($K{=}3$) |
| 3D $\overline{\tau_3}$ ($K{\ge}4$) | $-0.2321 / -0.2217$ (`-0.30`, `-0.32`) | $+0.39$ | $-0.80$ | $-0.2012 / -0.2066$ (`+0.18`, `+0.18`) | `--` ($K{=}3$) |
| Newton $Q_0$ | $0.1329 / 0.1312$ (`+0.58`, `+0.62`) | $+1.07$ | $-0.24$ | $0.1298 / 0.1230$ (`+1.96`, `+2.24`) | $0.1573 / 0.1529$ |
| Newton $\tau_{\mathrm{CSF}}$ | $4.7261 / 4.7487$ (`-0.47`, `-0.51`) | $-0.93$ | $+0.25$ | $4.8477 / 4.9946$ (`-2.31`, `-2.78`) | $4.4443 / 4.4611$ |
| Newton $\widetilde{W}_{\mathrm{arc}} - 4\pi^2$ | $16.178 / 16.743$ (`-0.66`, `-0.72`) | $-0.68$ | $-0.21$ | $47.677 / 52.261$ (`-0.63`, `-0.70`) | $6.7618 / 8.4908$ |
| $S^2$ CL Excess | $1.3519 / 1.3306$ (`+0.14`, `+0.34`) | $-0.35$ | $+0.72$ | $2.3755 / 2.5917$ (`-0.82`, `-3.28`) | $0.0000 / 0.0000$ |
| $S^2$ $\mathrm{Var}(K_v)$ | $5.3630 / 5.2698$ (`+0.18`, `+0.25`) | $-0.27$ | $+0.54$ | $8.5099 / 9.8383$ (`-1.45`, `-3.38`) | $0.0227 / 0.0227$ |
| $S^2$ $W_{\mathrm{dihed}}/K$ | $2.2911 / 2.2750$ (`+0.20`, `+0.30`) | $+0.12$ | $+0.32$ | $4.5516 / 4.2641$ (`+1.94`, `+2.70`) | $2.8996 / 2.7285$ |

*\*`3D` torsion rows use $K \ge 4$ (`n = 159` asymptotic; `K = 3` triangles are planar with $\tau_3 \equiv 0$). Small-$x$ ($d>0, x_{\min}<|d|$) exhibits mild additive-shift smoothing on $\Sigma\Gamma_3(C)$ ($z_P = -3.38$ on $\mathrm{Var}(K_v)$, $-3.28$ on CL excess, $-2.78$ on $\tau_{\mathrm{CSF}}$), which vanishes completely in the asymptotic regime ($x_{\min} \ge |d|$: **16/16 null, `max|z_W| = 0.83`, `max|z_P| = 1.16`**).*

---

## 5. Consolidated Refutations & Elimination Filter Verdict

1. **Refutation of 3D Zero-Chirality Torsion by Time-Reversal Symmetry `[R]`:** Time reversal maps $H_t \mapsto J H_t J$ preserving $\det H_t$ and $\tau_t$; broken parity ($\mu_3 = -6$) produces exact nonzero opposite chiralities ($\mathbb{E}[\tau^{\mathrm{sym}}] = +0.2558$ for $q=3$ rejecting $0$ at $z = +65.49$, $-0.2420$ for zero-drift/cycles, $-0.6083$ for $q=5$), plus an exact $\frac{10\pi}{651}$ coplanar $\pm\pi$ branch-cut audit.
2. **Refutation of Quadratic Sturmian Tip Willmore Blowup `[R]`:** Fibonacci-Sturmian Klein sails retain $\Theta(1)$ angles at both tips $(0,0)$ and $(K,S)$, replacing $\Theta(K^2)$ blowup with exact linear $\Theta(K)$ Willmore and CSF blowup while $K Q_{\mathrm{Sturm}} \to \frac{\pi}{1+\varphi^2}$.
3. **Refutation of Naive Rescaled CSF Spectral Rate $\lambda = 3$ `[R]`:** Area-preserving rescaling shifts the $k=2$ ellipse eigenvalue from $k^2-1 = 3$ to $k^2 - 2 = 2$ (certified $\hat{\lambda}_{\mathrm{CSF}} = 1.9852$).
4. **Gate-0 Elimination Verdict (`Test 395`, Continent 368): ELIMINATED (`NO [R]`)** as a `3x+1` cycle-exclusion filter. Discrete curvature, turning numbers, Fáry–Milnor curvature, discrete Willmore energy, Gage–Hamilton–Grayson CSF relaxation, and Gauss–Bonnet/Chern–Lashof polyhedral curvature are governed strictly by $(q, K, S)$ and 2-adic Haar equidistribution (`max|z| = 1.66` on Haar orbits, `2.36` on Haar Newton polygons, and `0.83` Welch / `1.16` paired across all `16/16` asymptotic real-cycle invariants).
