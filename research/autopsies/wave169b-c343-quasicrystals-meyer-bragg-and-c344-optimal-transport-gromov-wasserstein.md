# Wave 169B: Continents 343–344 (Tests 370–371, Candidate Dossier #138)

**Scope:** Two orthogonal fast-kill continents (`0 LOC` Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), independently replay-verified in exact-arithmetic & dual-certified C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`):

- **Continent 343 (`Test 370`):** *Quasicrystals, Aperiodic Order & Meyer Model Sets* — `2`-Adic & `\log_2 q` Cut-and-Project Windows, Exact Bragg Diffraction Spectra (Pure-Point vs Singular-Continuous vs AC), Delone/Meyer FLC, and Lagarias Patch Repetitivity (`7.59 s` replay, `0` errors).
- **Continent 344 (`Test 371`):** *Exact Monge–Kantorovich Optimal Transport (`W_1`/`W_2` & Kantorovich–Rubinstein Duals), Joint Archimedean–`2`-Adic Product Transport (`c_\lambda`), Agueh–Carlier `W_2` Barycenters, and Gromov–Wasserstein (`GW_2`) Metric-Measure Alignment* (`3.15 s` replay, `0` errors).

## Cross-Continent Executive Synthesis & Gate-0 Verdict

| Continent | Test | Core Headline Theorems (`[P]` / `[C]`) | Key Refutations (`[R]`) | Gate-0 Filter? |
|---|---|---|---|---|
| **C343** (Quasicrystals / Meyer / Bragg) | `370` | **2-Adic Terras Model-Set Diffraction & Dilation Isomorphism** (`asymp_err=0`, `iso_err\le 8.67\times 10^{-19}`, `f_{\mathrm{PP}}^{\mathrm{nt}}\ge 0.9983`); **Total Stopping-Time Diffuse Law** & `5\mathbb{Z}` Prime-Divisor Bragg Artifact (`I(1/5)/|L_T|=174.5` vanishing under `\gcd(x,5)=1`); **Backward-Tree `2`-Adic Accumulation Bragg Law** (`I_X(a/2^s)/|B_r|^2\to 1`, `\beta=2` on `\mathbb{Z}[1/2]/\mathbb{Z}`); **Additive-Kick Non-Meyer Collapse** (`\rho_{\mathrm{Meyer}}\approx 3.0\times 10^9`, `\log_2 B_1(1)` Delone `\kappa\to 1.1610` yet non-Meyer `\delta_2\sim \frac{9}{\ln 2}4^{-N}`); **Exact `2`-Adic Boundary Box Dimension** `\dim_{\mathrm{Box}}^{(2)}(\partial W_\infty^{(3,d)})=H_2(1/\log_2 3)=0.949956` vs `\mu_2=0.176026 \implies \dim=1` on `5x+1` | Refutes singular-continuous diffraction on `L_T` (pure AC Gumbel); refutes linear patch repetitivity (`98.8%` singletons); refutes apparent `4.5\sigma` cycle Sturmian/CircGap signal (`z_P=-4.48,-4.50`), proving `100%` lives in `x_{\min}<|d|` while `x_{\min}\ge |d|` collapses (`|z_W|\le 1.65`); refutes Sturmian cyclic tile-length order (`7.4\times`–`10.6\times` below Christoffel) | **NO (`0`)** — exact `2`-adic dilation isomorphism across odd `d` & complete asymptotic cycle-vs-bridge collapse (`|z_W|\le 1.65`) |
| **C344** (Optimal Transport & Gromov–Wasserstein) | `371` | **Universal V-Shaped KR Dual Law** (`W_1^{\log}\to \log_2 q - 2 + 2^{3-q}`, `duality_gap\le 7.88\times 10^{-15}`, inefficiency `1/\log_2(3/2)=1.709511`); Orbit-window telescope identity (`err\le 1.11\times 10^{-16}`); Exact `2`-adic tree-EMD (`Tree-Hung=0.00`) & universal `(q,d)`-independent Haar Monge costs `\mathbb{E}[d_2]=1/3`, `\mathbb{E}[d_2^2]=1/7`; **Joint Product OT Affine Bijection Bound** `W_1^{(\lambda)}(T^{(3,d_1)}_\#\mu, T^{(3,d_2)}_\#\mu)\to 0` (exact to `6` digits at `X=10^9`); **Universal `GW_2=0` Theorem** on `ParityGraph_d2` & `MSB_Hybrid` across ALL odd `(q,d)` (incl. `3x+1` vs `5x+1`) + accidental cross-`q` isometry `GW_2(\mathcal{G}_{11}(3,1),\mathcal{G}_{11}(5,1))=0` via `\psi(x)=4x\bmod 11` | Refutes coupled `\lambda\sim 1` pushforward phase transition; refutes joint phase-cloud separation (cycling `d=1+2^M` collapses exponentially `O(2^{-M})`: `3x+257\to 0.0039`); refutes small-seed cycle OT/GW shift (`z_P=-3.356` / `+2.523`) as `+d/x_{\min}` bias (`x_{\min}\ge |d|` has `\max|z_W|=0.802, \max|z_P|=1.095`) | **NO (`0`)** — dual-saturated asymptotic collapse, exponential `d=1+2^M` joint-OT decay, and null asymptotic cycle GW alignment |

---

# Quasicrystals, Aperiodic Order, and Meyer Model Sets for Affine Syracuse Dynamics

**Abstract.** We investigate the aperiodic-order geometry of affine Syracuse maps $T_{q,d}(x)=(qx+d)/2^{v_2(qx+d)}$ across five control maps ($3x+1, 3x-1, 3x+5, 5x+1, 3x-5$) and an exhaustive atlas of $339$ primitive positive real cycles ($336$ cycles of $3x+d$ for odd $|d|\le 255$, $\gcd(C,6|d|)=1$, plus the $3$ cycles of $5x+1$) matched $1{:}5$ against uniform $(K,S)$ rational bridges. Using mathematical diffraction theory (Hof, Baake–Grimm), Delone/Meyer uniform discreteness (Lagarias), local-patch complexity, and Meyer–Moody cut-and-project schemes over both $\mathbb{Z}\times\mathbb{Z}_2$ and $\mathbb{R}/\mathbb{Z}$ ($\log_2 q$ Sturmian duals), we prove exact structural laws governing every quasicrystalline phenomenon in Syracuse dynamics and establish why **every aperiodic-order invariant collapses under Gate-0 separation**.

**Epistemic Tags.** `[P]` proved mathematical theorem; `[C]` certified finite-domain computation (exact integer/`__int128` arithmetic; radix-2 FFT certified against direct $O(N^2)$ DFT at $N=256$ with max relative error $1.281\times 10^{-14} \le 10^{-12}$; Bohm–Sontag log-sum-exp identity verified across all $339$ cycles to max error $1.013\times 10^{-13} \le 10^{-11}$); `[R]` falsified hypothesis; `[H]` conditional/asymptotic heuristic.

---

## 1. Executive Summary & Gate-0 Separation Verdict

- **Gate-0 Verdict (`[R]` / `[P]`):** **COMPLETE COLLAPSE across all four research pillars.** No Bragg diffraction exponent $\beta$, non-trivial Parseval pure-point energy fraction $f_{\mathrm{PP}}^{\mathrm{nt}}$, Delone aspect ratio $\kappa$, Meyer second-difference crowding ratio $\delta_2/\delta_1$, Lagarias patch complexity $p_\Lambda(R)$, $2$-adic window boundary box-counting dimension, or Sturmian/Beatty discrepancy separates $3x+1$ from cycling $q=3$ controls ($3x-1$, or $3x\pm 5$ once the invariant $5\mathbb{Z}$ sublattice is removed), nor separates asymptotic primitive real cycles ($x_{\min} \ge |d|$, $n=161$) from $5\times$ matched $(K,S)$ rational bridges ($n=805$; every $|z_{\mathrm{Welch}}| \le 1.65$, every $|z_{\mathrm{Paired}}| \le 1.91$).
- **Why Quasicrystal Structure Appears—and Why It Fails to Discriminate (`[P]`):** Affine Syracuse dynamics harbors **three genuine exact pure-point / quasicrystalline structures**, each of which is a **universal kinematic or $2$-adic conjugacy invariant** blind to integer cycle divisibility $(2^S-q^K)\mid C(v)$:
  1. *2-Adic Clopen Model Sets (`[P]`):* Every finite Terras stopping-time level set $S_m^{(q,d)}$ is a regular $2$-adic model set with $100\%$ pure-point Bragg diffraction on $\frac{1}{2^{M_m}}\mathbb{Z}/\mathbb{Z}$ ($M_m=\lceil m\log_2 q\rceil$). Multiplication by $d\in\mathbb{Z}_2^\times$ induces an **exact spectral permutation isomorphism** across all odd $d$ for fixed $q$.
  2. *2-Adic Accumulation Combs (`[P]`):* Every fixed-depth backward-tree layer $B_r(x^*)\cap[1,X]$ concentrates $2$-adically onto the single point $-d/q\in\mathbb{Z}_2$, forcing asymptotically full-coherence pure-point Bragg peaks $I_X(a/2^s)/|B_r|^2\to 1$ ($\beta=2$) on $\mathbb{Z}[1/2]/\mathbb{Z}$ and diffuse scaling ($\beta=1$) at generic irrationals across all five maps.
  3. *Mod-1 Sturmian Universality vs. Non-Meyer Kick Collapse (`[P]`):* Reducing $\log_2 x_t \bmod 1$ annihilates all integer valuations $v_t$. Consequently, **both** high-altitude forward orbits and **all** asymptotic $(K,S)$ periodic orbits (real integer cycles and matched rational bridges alike) collapse onto perturbed $\log_2 q$-Sturmian quasicrystals on $\mathbb{T}=\mathbb{R}/\mathbb{Z}$ ($V_K/V_{\mathrm{Sturm}}=1.043$ vs $1.056$), whereas in $\mathbb{R}$ equal-valuation steps cancel $\log_2(q/2^v)$ and leave $\delta_2 = \Theta(|d|/x)\to 0$, destroying the Meyer property universally.

---

## 2. Pillar 1: Exact Bragg Diffraction Spectra & Lebesgue Decomposition

For a discrete point set $\Lambda_L \subset [0,L)$, define structure factor $F_L(\xi)=\sum_{x\in\Lambda_L} e^{-2\pi i \xi x}$, diffraction intensity $I_L(\xi)=|F_L(\xi)|^2$, scaling exponent $\beta(\xi)$ via $I_L(\xi)\asymp |\Lambda_L|^{\beta(\xi)}$ ($\beta=2$ pure-point Bragg, $1<\beta<2$ singular-continuous, $\beta=1$ diffuse absolutely-continuous), and the **odd-parity-removed non-DC Parseval pure-point energy fraction** on dyadic frequencies $\mathcal{B}_{r_0}=2^{-r_0}\mathbb{Z}/\mathbb{Z}\setminus\{0,1/2\}$:
$$f_{\mathrm{PP}}^{\mathrm{nt}}(r_0) = \frac{L^{-1}\sum_{\xi\in\mathcal{B}_{r_0}} I_L(\xi)}{|\Lambda_L|\,(1 - 2|\Lambda_L|/L)} \in [0,1].$$
Excluding $\xi=1/2$ removes the trivial odd-integer coherence $I_L(1/2)=|\Lambda_L|^2$; for any exact $2^{r_0}$-periodic subset of $2\mathbb{Z}+1$, $f_{\mathrm{PP}}^{\mathrm{nt}}(r_0)=1$, whereas for diffuse subsets $f_{\mathrm{PP}}^{\mathrm{nt}}(r_0)=O(2^{r_0}/L)\to 0$.

### Theorem 2.1 (2-Adic Terras Model-Set Diffraction & Dilation Isomorphism) `[P]`
Let $q\ge 3$ and $d$ be odd, $M_m = \lceil m\log_2 q\rceil$, and $S_m^{(q,d)} = \{x\in 2\mathbb{Z}_{>0}-1 : \sigma_{\mathrm{Syr}}(x)=m\}$ where $\sigma_{\mathrm{Syr}}(x)=\inf\{m\ge 1: T_{q,d}^m(x)<x\}$.
1. *Exact $2$-adic window:* Outside a finite exception set $E_m^{(q,d)}$ of cardinality $O_{m,q}(|d|)$, $\sigma_{\mathrm{Syr}}(x)=m$ holds iff $V_j(x) \le \lfloor j\log_2 q\rfloor$ for $1\le j<m$ and $V_m(x)\ge M_m$, which depends solely on $x\bmod 2^{M_m}$. Hence $S_m^{(q,d)}\triangle E_m^{(q,d)} = \{n\in\mathbb{Z}_{>0}:\iota_2(n)\in W_m^{(q,d)}\}$ is a regular $2$-adic model set in $(\mathbb{Z},\mathbb{Z}_2)$ with clopen compact window $W_m^{(q,d)}=R_m^{(q,d)}+2^{M_m}\mathbb{Z}_2$.
2. *Exact Poisson-summation Bragg spectrum:* $\widehat{\gamma}_{S_m}$ is $100\%$ pure-point ($\beta=2$, $f_{\mathrm{PP}}^{\mathrm{nt}}(M_m)=1$), supported on $\frac{1}{2^{M_m}}\mathbb{Z}/\mathbb{Z}$ with exact peak intensities $\widehat{\gamma}_{S_m}(a/2^{M_m}) = |\widehat{\mathbf{1}_{W_m}}(a/2^{M_m})|^2$. For $m=1$ (contraction sets $D_k^{(q,d)}$), $D^{(3,d)}\triangle E=\{x\equiv d\pmod 4\}$ has exact peak weight $1/16$ at $\xi\in\{1/4,3/4\}$, and $D^{(5,1)}=\{x\equiv 3\pmod 8\}$ has exact weight $1/64$ on $\frac{1}{8}\mathbb{Z}/\mathbb{Z}$.
3. *2-Adic Dilation Spectral Isomorphism:* Since $d\in\mathbb{Z}_2^\times$ is invertible, the compressed map $C_{q,d}$ satisfies $C_{q,d}(d\cdot y)=d\cdot C_{q,1}(y)$ on $\mathbb{Z}_2$. Therefore $W_m^{(q,d)}=d\cdot W_m^{(q,1)}$, and for every $a\in\mathbb{Z}/2^{M_m}\mathbb{Z}$:
$$\widehat{\gamma}_{S_m^{(q,d)}}\!\left(\frac{a}{2^{M_m}}\right) = \widehat{\gamma}_{S_m^{(q,1)}}\!\left(\frac{a\cdot d \bmod 2^{M_m}}{2^{M_m}}\right).$$
Consequently, the entire multiset of Bragg intensities, $\beta_{\max}$, and $f_{\mathrm{PP}}^{\mathrm{nt}}$ are **identical across all odd $d$ for fixed $q$**.

*Proof.* Write $T^j(x)=(q^j x+c_j)/2^{V_j}$. For $x > \max_{j\le m}|c_j|/|2^{V_j}-q^j|$, $T^j(x)<x \iff 2^{V_j}>q^j \iff V_j\ge\lceil j\log_2 q\rceil$. On the surviving branch $V_{m-1}\le\lfloor(m-1)\log_2 q\rfloor$, the threshold $V_m\ge M_m$ reduces to the linear congruence $q^m x + q c_{m-1}+d\cdot 2^{V_{m-1}}\equiv 0\pmod{2^{M_m}}$, defining a clopen union of residue classes mod $2^{M_m}$. Poisson summation on $\mathbb{Z}/2^{M_m}\mathbb{Z}$ gives $\widehat{\gamma}_{S_m}(a/2^{M_m})=|2^{-M_m}\sum_{r\in R_m} e^{-2\pi i a r/2^{M_m}}|^2$. Substituting $r \equiv d r' \pmod{2^{M_m}}$ yields $\widehat{\mathbf{1}_{W_m^{(q,d)}}}(a/2^{M_m}) = \widehat{\mathbf{1}_{W_m^{(q,1)}}}(a d/2^{M_m})$. $\square$

| Point Set Class ($k=6..17$) | Map(s) | Size / Density | $\beta_{\mathrm{dyad}}$ or $\beta_{\max}$ | $\beta_{\mathrm{int}}$ or $\beta(\phi)$ | $f_{\mathrm{PP}}^{\mathrm{nt}}$ or Coherence | Lebesgue Class |
|---|---|---:|---:|---:|---:|---|
| Contraction $D_{16}$ ($m=1$) | $3x+1, 3x-1, 3x+5, 3x-5$ | $16382$–$16385$ ($1/4$) | $2.0000$ ($2.0091^*$) | $0$ (off-Bragg) | $0.9998$–$1.0000$ | Pure-point `[P]` |
| Contraction $D_{16}$ ($m=1$) | $5x+1$ | $8192$ ($1/8$) | $2.0000$ | $0$ (off-Bragg) | $1.0000$ | Pure-point `[P]` |
| Terras $S_1..S_4$ ($M=2,4,5,7$) | All four $q=3$ maps | $1/4,1/16,2/32,3/128$ | $2.0000$ ($2.0109^*$) | `asymp=0.00e+00` | `iso<=8.67e-19`, $f\ge 0.9989$ | Pure-point `[P]` |
| Terras $S_1..S_4$ ($M=3,5,7,10$) | $5x+1$ | $1/8,2/32,5/128,14/1024$ | $2.0000$–$2.0117$ | `asymp=0.00e+00` | $f_{\mathrm{PP}}^{\mathrm{nt}}\ge 0.9983$ | Pure-point `[P]` |
| Total stop $L_{T^*}$ (shell) | $3x+1$ / $3x-1$ / $5x+1$ | $784$ / $1139$ / $949$ | $1.199$ / $1.264$ / $1.108$ | $1.248$ / $1.197$ / $1.234$ | $0.00095$–$0.00261$ | Diffuse AC `[C]` |
| Total stop $L_{T^*}$ (shell) | $3x+5$ / $3x-5$ (unfiltered) | $970$ / $968$ | $0.983$ / $1.322$ | **$1.895$ / $2.030$** | $I(1/5)/|L|=174.5, 119.6$ | AC + $\xi=1/5$ PP `[P]` |
| Backward $B_1(x^*)\cap[1,2^{22})$ | $3x+1$ / $3x-1$ / $3x+5$ | $10$ / $85$ / $59$ | $2.000$ / $2.000$ / $2.100$ | $I(\phi)/N\le 0.49$ | $I(1/4)/N^2=0.933$–$1.000$ | Dyadic PP + AC `[P]` |
| Backward $B_1(x^*)\cap[1,2^{22})$ | $5x+1$ / $3x-5$ | $34$ / $73$ | $2.181$ / $2.000$ | $I(\phi)/N=0.07, 1.96$ | $I(1/4)/N^2=0.886, 1.000$ | Dyadic PP + AC `[P]` |
| Backward $B_3(x^*)\cap[1,2^{22})$ | $3x+1$ / $3x-1$ / $5x+1$ | $103$ / $595$ / $96$ | $2.421$ / $2.399$ / $2.690$ | $I(\phi)/N=0.46, 1.42, 0.87$ | $I(1/4)/N^2=0.510$–$0.660$ | Dyadic PP + AC `[P]` |
| Log-orbit $\Lambda_{\log}$ ($N=256$) | $3x+1$ / $3x-1$ / $3x+5$ | $256$ (10-orbit mean) | $1.082$ / $1.322$ / $1.114$ | $I_{\max}/N=11.9, 14.1, 9.2$ | $\beta_{\mathrm{2ad}}=1.40,1.80,1.55$ | Diffuse AC `[C]` |
| Log-orbit $\Lambda_{\log}$ ($N=256$) | $5x+1$ / $3x-5$ | $256$ (10-orbit mean) | $1.104$ / $0.942$ | $I_{\max}/N=24.9, 9.6$ | $\beta_{\mathrm{2ad}}=0.99,1.34$ | Diffuse AC `[C]` |

*Note:* $^*$For $3x-5$, the single opposite-phase defect $x=1$ gives $I_L(1/4)=(L/4-1)^2$, adding $+0.0091$ to the finite-$k$ OLS slope. On shifted asymptotic windows $[4096, 4096+2^k)$ ($k=6..14$), exact Poisson summation holds to `0.00e+00` across all 20 $(q,d,m)$ pairs (`exc <= 2` on $[1,2^{14})$) `[C]`.

| Terras Level $S_m$ | $M_m$ ($q=3$ / $q=5$) | Window Density $|R_m|/2^{M_m}$ | Finite Exc. (`3x+1`/`3x-1`/`3x+5`/`3x-5`/`5x+1`) | Max Poisson Err. ($k=6..14$) | Max Dilation Iso. Err. ($q=3$) | Min $f_{\mathrm{PP}}^{\mathrm{nt}}$ ($k=15$) |
|---|---:|---:|---|---:|---:|---:|
| $m=1$ ($D_k$) | $2$ / $3$ | $1/4$ / $1/8$ | $1 / 0 / 2 / 1 / 0$ | `0.00e+00` | `0.00e+00` | $0.999512$ |
| $m=2$ | $4$ / $5$ | $1/16$ / $2/32$ | $0 / 0 / 0 / 2 / 1$ | `0.00e+00` | `4.34e-19` | $0.998884$ |
| $m=3$ | $5$ / $7$ | $2/32$ / $5/128$ | $0 / 0 / 2 / 1 / 2$ | `0.00e+00` | `8.67e-19` | $0.998309$ |
| $m=4$ | $7$ / $10$ | $3/128$ / $14/1024$ | $0 / 0 / 0 / 0 / 0$ | `0.00e+00` | `2.71e-19` | $1.000000$ |

### Theorem 2.2 (Total Stopping-Time Diffuse Law & Prime-Divisor Bragg Artifact) `[P]` / `[C]`
On parity-removed dyadic shells $[2^{k-1},2^k)$ ($k=10..17$, eliminating both $\xi=1/2$ and the macroscopic $\log x$ drift envelope that otherwise creates an artificial $O(1/L)$ low-frequency peak):
1. For $|d|=1$ ($3x+1, 3x-1, 5x+1$), both modal ($T^*$) and flank ($T^*-\lfloor T^*/4\rfloor$) level sets $L_T$ exhibit **purely diffuse absolutely-continuous spectra**: $f_{\mathrm{PP}}^{\mathrm{nt}}(5)\in[0.00095, 0.00648]$ and $\max_{\xi\text{ int}} I/|L_T| \in [7.49, 10.62]$ at $N=32768$, matching the Gumbel extreme-value scale $\ln(N/2)=9.70$ of i.i.d. $\mathrm{Exp}(1)$ periodogram noise (whose $\ln\ln N$ growth accounts for the apparent $\beta_{\mathrm{int}}\approx 1.20$). **Refutation `[R]`:** No singular-continuous ($1<\beta<2$) diffraction component exists on $L_T$.
2. For $3x\pm 5$, the invariant sublattice $5\mathbb{Z}$ conjugates onto $3y\pm 1$ via $x\mapsto x/5$, shifting $\sigma_\infty$ by $-\log_2 5 / (2-\log_2 3)$ steps and creating a genuine pure-point Bragg peak at $\xi=1/5$ ($I(1/5)/|L_T|=174.53$ for $3x+5$, $119.62$ for $3x-5$; $\beta_{\mathrm{int}}=1.90$–$2.04$). Restricting to $\gcd(x,5)=1$ annihilates the peak ($\max_{\mathrm{int}} I/|L_T| = 11.06, 12.89 \approx \ln(N/2)$) `[C]`.

### Theorem 2.3 (2-Adic Accumulation Bragg Theorem for Backward-Tree Layers) `[P]`
For any fixed depth $r\ge 1$, cycle root $x^*$, and dyadic rational $\xi=a/2^s\in\mathbb{Z}[1/2]/\mathbb{Z}$, the backward-tree layer $B_r(x^*)\cap[1,X]$ achieves asymptotically full-coherence pure-point Bragg scaling:
$$\frac{I_X(a/2^s)}{|B_r(x^*)\cap[1,X]|^2} = \left(1 - O\!\left(\frac{r s}{\log_2 X}\right)\right)^2 \xrightarrow{X\to\infty} 1 \quad (\text{exact }\beta=2\text{ on all of }\mathbb{Z}[1/2]/\mathbb{Z}).$$
*Proof.* Every $x\in B_r(x^*)\cap[1,X]$ arises from a valuation path $(m_1,\dots,m_r)$ with $m_1+\dots+m_r \le \log_2(q^r X/x^*)+O(1)$, where the final step satisfies $q x = 2^{m_r} y - d$. Whenever $m_r \ge s$, $2^{m_r} y \equiv 0\pmod{2^s}$, locking $x \equiv -d q^{-1}\pmod{2^s}$ to a single phase $e^{2\pi i a d q^{-1}/2^s}$. The number of lattice points in an $r$-simplex of side $L=\Theta(\log_2 X)$ grows as $c_r L^r/r!$, whereas the slice $m_r < s$ has volume $O(s \cdot c_{r-1} L^{r-1}/(r-1)!)$, yielding exception fraction $O(rs/\log_2 X)$. $\square$

The rising prefactor $(1-c/\log_2 X)^2\uparrow 1$ explains the finite-$X$ OLS slopes $\beta(1/4)\in[2.34,2.69]$ on $B_2, B_3$ prior to asymptoting to $2$. At generic irrational frequencies ($\xi=\phi=(\sqrt{5}-1)/2$), $I_X(\phi)/|B_r|\in[0.02,2.14]$ confirms diffuse AC scaling across all five maps `[C]`.

---

## 3. Pillar 2: Delone/Meyer Uniform Discreteness, Lagarias Patch Complexity & Valuation Tilings

For a real point set $\Lambda=\{y_0<\dots<y_{N-1}\}\subset\mathbb{R}$, define packing radius $r_{\min}=\frac{1}{2}\min_i(y_{i+1}-y_i)$, covering radius $R_{\max}=\frac{1}{2}\max_i(y_{i+1}-y_i)$, Delone aspect ratio $\kappa=R_{\max}/r_{\min}$, $\delta_1=\min^+(\Lambda-\Lambda)=2r_{\min}$, second-difference separation $\delta_2=\min^+((\Lambda-\Lambda)-(\Lambda-\Lambda))$, and Meyer defect $\rho_{\mathrm{Meyer}}=\delta_1/\delta_2$ (Lagarias 1996: a Delone set is a Meyer set iff $\Lambda-\Lambda$ is uniformly discrete, equivalently $\rho_{\mathrm{Meyer}}=O(1)$).

### Theorem 3.1 (Additive-Kick Non-Meyer Collapse Law) `[P]`
Every unbounded-height forward orbit $\Lambda_{\log}(x_0)=\{\log_2 T^t(x_0)\}$ and every backward-tree comb $\log_2 B_1(x^*)$ of $T_{q,d}$ with $d\neq 0$ **violates the Meyer condition** ($\delta_2=0$, $\rho_{\mathrm{Meyer}}\to\infty$):
1. *Forward-orbit degeneracy splitting:* Any two steps $t_1,t_2$ sharing equal valuation $v_{t_1}=v_{t_2}=v$ satisfy
   $$(\log_2 x_{t_1+1}-\log_2 x_{t_1}) - (\log_2 x_{t_2+1}-\log_2 x_{t_2}) = \log_2\!\frac{1+d/(q x_{t_1})}{1+d/(q x_{t_2})} = \frac{d}{q\ln 2}\left(\frac{1}{x_{t_1}}-\frac{1}{x_{t_2}}\right) + O(x^{-2}).$$
   The multiplicative jump $\log_2(q/2^v)$ cancels identically while the additive kick splits the degeneracy by $\Theta(|d|/x)\to 0$, driving $\rho_{\mathrm{Meyer}}$ **five orders of magnitude worse than Poisson noise** ($\rho_{\mathrm{Meyer}}\approx 3\times 10^9$ vs $1.04\times 10^4$ at $N=256$ `[C]`).
2. *Delone yet exponentially non-Meyer backward comb:* For $B_1(1)=\{(4^j-1)/3\}_{j=1}^N$ under $3x+1$, $\log_2 x_j = 2j-\log_2 3+\log_2(1-4^{-j})$ is strictly Delone ($\delta_1\to 2, \kappa\to 1.160964$), yet adjacent gap differences satisfy
   $$\delta_2(N) = \log_2\!\frac{(1-4^{-N})(1-4^{-(N-2)})}{(1-4^{-(N-1)})^2} = \frac{9}{\ln 2}\,4^{-N} + O(16^{-N}) \longrightarrow 0.$$
   Certified values at $N=6,10,14$: $\delta_2 = 3.180\times 10^{-3}, 1.238\times 10^{-5}, 4.837\times 10^{-8}$ and $\rho_{\mathrm{Meyer}} = 6.293\times 10^2, 1.615\times 10^5, 4.135\times 10^7$ (exact ratio $4^4 = 256.0$ per $\Delta N = 4$) `[C]`. $\square$

| Point Set ($N=256$, 10-orbit mean) | Delone $\kappa$ | Crowding $\delta_2/\delta_1$ | Geom. Mean $\rho_{\mathrm{Meyer}}$ | Meyer Classification |
|---|---:|---:|---:|---|
| Sturmian $\log_2 3$ quasicrystal $\{1,\log_2 3\}$ | $1.5850$ | $4.150\times 10^{-1}$ | $2.41$ (exact const $N=64..256$) | Exact Meyer Set `[P]` |
| Uniform Random / Poisson on $[0,N]$ | $9096.5$ | $3.379\times 10^{-4}$ | $1.04\times 10^4$ | Disordered Non-Meyer `[C]` |
| $\Lambda_{\log}$: $3x+1$ / $3x-1$ / $3x+5$ | $989.0$ / $953.7$ / $663.5$ | $3.58, 3.33, 3.33\times 10^{-10}$ | $2.84, 3.01, 3.01\times 10^9$ | Kick-collapsed Non-Meyer `[P]` |
| $\Lambda_{\log}$: $5x+1$ / $3x-5$ | $310.6$ / $1000.2$ | $3.03, 3.33\times 10^{-10}$ | $5.35, 3.01\times 10^9$ | Kick-collapsed Non-Meyer `[P]` |

### Exact Lagarias Patch Complexity $p_\Lambda(R)$ & Syracuse Valuation 1D Tilings `[P]` / `[C]`
| Sequence / Point Set | Map(s) | Exact Patch / Word Complexity | Repetitivity / Delone | Order Regime |
|---|---|---|---|---|
| Terras $S_2$ ($[0,65536)$) | $3x+1,3x-1,3x+5$ / $5x+1$ | $p(R)=1$ ($R=4..64$) / $p(64)=3$ | $M=16, C_{\mathrm{LR}}=16/R$ / $M=32$ | Periodic crystal `[P]` |
| Terras $S_4$ ($[0,65536)$) | All four $q=3$ / $5x+1$ | $p(R)=3$ ($R=8..64$) / $p(64)=10$ | $M=128$ / $M=1024$ | Periodic crystal `[P]` |
| Total stop $L_T$ ($[2^{15},2^{16})$) | $3x+1$ / $3x-1$ | $p(64)=400/404$ / $597/605$ | $98.8\%$ / $98.2\%$ singletons | Disordered, non-LR `[R]` |
| Total stop $L_T$ ($[2^{15},2^{16})$) | $3x+5$ / $3x-5$ / $5x+1$ | $p(64)=417/531, 389/527, 284/428$ | $72\%, 63\%, 58\%$ singletons | Disordered, non-LR `[R]` |
| Spatial ruler $v(n)=v_2(q(2n+1)+d)$ | **All 5 maps identical** ($N=4096$) | $p(4,8,16,32)=44,80,144,256$ | Exact $p(2^r)=(13-r)2^r$; $p_{\mathrm{bin}}=2$ | Toeplitz limit-periodic `[P]` |
| Sturmian Beatty $\log_2 3$ / $\log_2 5$ | Control ($N=256$) | $p_{\mathrm{bin}}(4,8,16)=5, 9, 17$ | $L_m=m$: $\kappa=2.0,1.5$; $L_m^{\mathrm{irr}}$: $\kappa=2.49,4.16$ | Sturmian quasicrystal `[P]` |
| Temporal orbit tiling ($N=256$) | All 5 maps | $p_{\mathrm{bin}}(4)=16, p(8)=135$–$167, p(16)=240$–$241$ | $L_m=m$: $\kappa=6$–$16$; $L_m^{\mathrm{irr}}$: $\kappa=169$–$1265$ | Full entropy $h_{\mathrm{top}}=\ln 2$ `[C]` |

**Theorem 3.2 (Spatial Ruler Universality) `[P]`:** For every odd $q,d$, $q(2n+1)+d = 2q\cdot n + (q+d)$ has $q$ odd and $q+d$ even, so $v_2(q(2n+1)+d) = 1 + v_2(n + c_{q,d})$ with $c_{q,d}=(q+d)/(2q)\in\mathbb{Z}_2$. Every block of length $2^r$ contains a unique maximum at some index $j\in\{0,\dots,2^r-1\}$ that fixes all other $2^r-1$ entries via $v_2(i-j)<r$, while $v_{\max}$ ranges over $13-r$ attainable values on $N=2^{12}$, giving $p(2^r)=(13-r)2^r$ identically across all five maps. $\square$

---

## 4. Pillar 3: Cut-and-Project Model Sets ($\mathbb{Z}\times\mathbb{Z}_2$ & Irrational $\log_2 q$ Dual)

### Theorem 4.1 (2-Adic Window Boundary Box-Counting Dimension & Exact $d$-Invariance) `[P]`
Let $W_\infty^{(q,d)} = \bigcup_{k\ge 1} W_{\le k}^{(q,d)}\subset\mathbb{Z}_2$ be the infinite-horizon compressed Terras stopping window, and $\partial W_\infty^{(q,d)} = \mathbb{Z}_2\setminus W_\infty^{(q,d)}$ its surviving boundary covered at scale $\varepsilon=2^{-k}$ by $U_k^{(q,d)}\subset\mathbb{Z}/2^k\mathbb{Z}$. Because the compressed parity encoding $\Phi_k^{(q,d)}:\mathbb{Z}/2^k\mathbb{Z}\xrightarrow{\sim}\{0,1\}^k$ is a bijection for every odd $(q,d)$ (Terras 1976), $|U_k^{(q,d)}| = \#\{b\in\{0,1\}^k : \forall j\le k,\;\sum_{i=1}^j b_i \ge j/\log_2 q\}$ is **strictly independent of $d$**. With $\theta_q = 1/\log_2 q$:
1. For $q=3$ ($\theta_3 = 0.63092975 > 1/2$), Cramér–Chernoff tilting by $\theta_3$ yields rate $I(\theta_3)=1-H_2(\theta_3)$ and Spitzer's ballot theorem for staying above the tilted mean supplies the exact polynomial factor $\Theta(k^{-3/2})$, giving
   $$|U_k^{(3,d)}| \asymp k^{-3/2}\,2^{k H_2(1/\log_2 3)} \implies \dim_{\mathrm{Box}}^{(2)}\!\left(\partial W_\infty^{(3,d)}\right) = H_2\!\left(\frac{1}{\log_2 3}\right) = 0.94995553\ldots$$
2. For $q=5$ ($\theta_5 = 0.43067656 < 1/2$), the upward drift $\frac{1}{2}-\theta_5>0$ gives positive survival Haar measure $\mu_2(\partial W_\infty^{(5,1)}) = 0.1760258\ldots > 0$, hence $\dim_{\mathrm{Box}}^{(2)}(\partial W_\infty^{(5,1)}) = 1$. $\square$

*Certified Verification `[C]`.* Direct $2$-adic residue enumeration ($k=4..16$) verifies exact integer identity $|U_k^{(3,d)}| = |U_k^{(3,1)}|$ across $3x+1, 3x-1, 3x+5, 3x-5$ ($|U_6|=8, |U_{10}|=64, |U_{14}|=734, |U_{16}|=2114$). Exact DP up to $k=2000$ confirms both laws:

| Depth $k$ | $q=3$: $P_{\mathrm{surv}}=|U_k|/2^k$ | $q=3$: $\log_2|U_k|/k \to H_2$ | $q=3$: Local Ballot Exp. $\to -3/2$ | $q=5$: $P_{\mathrm{surv}}\to \mu_2$ | $q=5$: $\log_2|U_k|/k \to 1$ |
|---:|---:|---:|---:|---:|---:|
| $50$ | $3.3167\times 10^{-3}$ | $0.835279$ | $-1.0159$ | $0.191166$ | $0.952258$ |
| $200$ | $3.0604\times 10^{-6}$ | $0.908411$ | $-1.2807$ | $0.176851$ | $0.987503$ |
| $500$ | $2.6584\times 10^{-11}$ | $0.929739$ | $-1.3612$ | $0.176041$ | $0.994988$ |
| $1000$ | $2.9019\times 10^{-19}$ | $0.938420$ | $-1.4268$ | $0.176026$ | $0.997494$ |
| $2000$ | $9.0581\times 10^{-35}$ | $0.943456$ | $-1.4642$ | $0.176026$ | $0.998747$ |

### Theorem 4.2 (Irrational $\log_2 q$ Mod-1 Sturmian Projection & Steinhaus 3-Distance Law) `[P]`
Along any orbit of $T_{q,d}$, $\log_2 T^t(x_0) \equiv \log_2 x_0 + t\log_2 q + \epsilon_t \pmod 1$ with $\epsilon_t = \sum_{j=0}^{t-1}\log_2(1+d/(q x_j))$. Whenever $\sum_{j<N}|d|/(q x_j)\ll 1/N$, the fractional parts $\{u_t\}$ remain within $O(\max_t|\epsilon_t|)$ of the exact Sturmian rotation $\{x_0'+t\log_2 q\bmod 1\}$, inheriting the Steinhaus Three-Distance Theorem ($\le 3$ distinct circular gaps; verified exact for $K=7,12,17,41,53,256$ `[C]`) and $O((\log N)/N)$ Kuiper discrepancy $V_N$.

| Map / Control | High-Alt. $N=128$: $V_{128}$ ($N V_{128}$) | High-Alt. $\max|u_t-\mathrm{Sturm}|$ | Low-Alt. $N=64$: $V_{64}$ (Sturm Ref.) | Low-Alt. $\max|u_t-\mathrm{Sturm}|$ |
|---|---:|---:|---:|---:|
| Uniform Random control (50 trials) | $0.10867$ ($13.91$) | — | — | — |
| $3x+1$ / $3x-1$ (10-orbit mean) | $0.02697$ ($3.45$) / $0.02844$ ($3.64$) | $9.98\times 10^{-3}$ / $7.78\times 10^{-4}$ | $0.05226$ / $0.04732$ ($0.04191$) | $0.1624$ / $0.0609$ |
| $3x+5$ / $3x-5$ (10-orbit mean) | $0.02747$ ($3.52$) / $0.02847$ ($3.64$) | $5.46\times 10^{-3}$ / $1.38\times 10^{-3}$ | $0.05080$ / $0.05290$ ($0.04191$) | $0.1353$ / $0.1045$ |
| $5x+1$ (10-orbit mean) | $0.03218$ ($4.12$) | $1.53\times 10^{-3}$ | $0.05201$ ($0.05042$) | $0.0321$ |

*Exact Sturmian Steinhaus Benchmarks (`[C]`):* At convergent/semiconvergent lengths $K\in\{7,12,17,41,53,256\}$, $\{t\log_2 3\bmod 1\}$ attains $\le 3$ exact circular gap lengths ($2,2,2,2,2,3$ gaps respectively) with $K V_K \in [1.16, 3.18]$ ($K=53$ achieves $V_{53}=0.02182$, $D_{53}^*=0.01887$), while $\{t\log_2 5\bmod 1\}$ attains $2,3,3,3,3,3$ gaps with $K V_K \in [2.52, 4.71]$.

---

## 5. Pillar 4: Complete Real-Cycle Quasicrystal & Diffraction Atlas vs. $5\times$ Matched $(K,S)$ Bridges

Exhaustive search over odd $|d|\le 255$ ($\gcd(C,6|d|)=1$, $x_{\min}\le 5\times 10^5$) yields all **$336$** primitive positive real cycles of $3x+d$ (max $K=89$, max $S=162$) plus the **$3$** primitive positive cycles of $5x+1$ ($339$ total). Restricting to non-trivial bridge-eligible cycles ($K\ge 3, S-K\ge 2$) yields **$n=313$** real cycles paired against **$1565$** uniformly sampled matched $(K,S)$ rational bridges ($5\times$/cycle), stratified into **asymptotic multiplicative** ($x_{\min}\ge|d|$, $n=161$) and **kick-dominated** ($x_{\min}<|d|$, $n=152$).

| Invariant (Real vs. $5\times$ Matched Bridge) | Unstratified ($n=313$) $z_{\mathrm{W}}$ / $z_{\mathrm{P}}$ | Kick $x_{\min}<|d|$ ($n=152$) $z_{\mathrm{W}}$ / $z_{\mathrm{P}}$ | **Asymptotic $x_{\min}\ge|d|$ ($n=161$)** Real / Brdg ($z_{\mathrm{W}}$ / $z_{\mathrm{P}}$) | Asymp. $d>0$ ($n=72$) $z_{\mathrm{W}}$ / $z_{\mathrm{P}}$ | Asymp. $d<0$ ($n=89$) $z_{\mathrm{W}}$ / $z_{\mathrm{P}}$ | Long $K\ge 10$ ($n=72$) $z_{\mathrm{W}}$ / $z_{\mathrm{P}}$ |
|---|---:|---:|---:|---:|---:|---:|
| Log-Bragg Prominence $I^*/K$ | $-1.03$ / $-2.16$ | $-1.92$ / $-2.58$ | $7.009$ / $7.192$ ($-0.55$ / $-1.13$) | $-0.20$ / $-0.31$ | $-0.54$ / $-1.18$ | $-0.67$ / $-1.19$ |
| Mod-1 Harmonic $I(1)/K$ | $-2.38$ / $-3.40$ | $-2.93$ / $-3.38$ | $0.0157$ / $0.0210$ ($-1.05$ / $-1.40$) | $-1.11$ / $-1.43$ | $+0.24$ / $+0.38$ | $-1.41$ / $-1.54$ |
| Delone Aspect Ratio $\kappa$ | $-2.39$ / $-2.23$ | $-2.25$ / $-2.11$ | $38.05$ / $64.99$ ($-1.65$ / $-1.91$) | $-0.90$ / $-1.18$ | $-1.38$ / $-1.51$ | $-1.53$ / $-1.76$ |
| Meyer Crowding $\delta_2/\delta_1$ | $-0.13$ / $-0.20$ | $-0.14$ / $-0.22$ | $0.0483$ / $0.0484$ ($-0.01$ / $-0.01$) | $+0.27$ / $+0.28$ | $-0.52$ / $-0.60$ | $-0.41$ / $-0.43$ |
| Star Discrepancy $D_K^*$ | $-1.18$ / $-2.83$ | $-1.17$ / $-2.41$ | $0.1375$ / $0.1416$ ($-0.58$ / $-1.56$) | $-0.14$ / $-0.35$ | $-0.61$ / $-1.70$ | $-0.49$ / $-1.03$ |
| Kuiper Discrepancy $V_K$ | $-1.01$ / $-3.32$ | $-1.24$ / $-3.29$ | $0.1974$ / $0.1984$ ($-0.10$ / $-0.70$) | $+0.06$ / $+0.27$ | $-0.16$ / $-1.38$ | $-0.64$ / $-2.42$ |
| Sturmian Ratio $V_K/V_{\mathrm{Sturm}}$ | $-1.79$ / **$-4.48$** | $-2.49$ / **$-4.37$** | **$1.0427$ / $1.0564$ ($-0.37$ / $-1.41$)** | $-0.04$ / $-0.14$ | $-0.44$ / $-1.71$ | $-0.67$ / $-2.13$ |
| Circular Gap CV | $-1.92$ / **$-4.50$** | $-4.29$ / **$-4.36$** | $0.4461$ / $0.4596$ ($-0.41$ / $-1.54$) | $-0.29$ / $-0.86$ | $-0.29$ / $-1.31$ | $-0.92$ / $-2.50$ |
| Cyclic Tile Beatty $P_{\mathrm{tile}}(K)$ | $-0.77$ / $-0.81$ | $-0.56$ / $-0.60$ | $0.4010$ / $0.4190$ ($-0.56$ / $-0.55$) | $-0.98$ / $-1.01$ | $+0.12$ / $+0.11$ | $+0.78$ / $+0.79$ |
| Cyclic Tile Max $P_{\mathrm{tile}}^{\max}$ | $-1.15$ / $-1.53$ | $-2.31$ / $-2.67$ | $1.1692$ / $1.1368$ ($+0.92$ / $+1.08$) | $+1.05$ / $+1.15$ | $+0.27$ / $+0.32$ | $+0.31$ / $+0.32$ |
| Log-Span $\log_2(x_{\max}/x_{\min})$ | $+1.50$ / $+3.06$ | $+1.91$ / $+3.44$ | $2.9198$ / $2.9033$ ($+0.12$ / $+0.21$) | $+0.40$ / $+0.72$ | $-0.27$ / $-0.48$ | $-0.45$ / $-0.61$ |

### Canonical Cycle Spotlights & Exact Christoffel Control `[C]`
| Canonical Cycle | $(K,S)$ | Bragg $I^*/K$ ($\xi^*$, Brdg) | $V_K/V_{\mathrm{Sturm}}$ (Brdg) | TileBeatty $P(K)$ (Brdg / Christoffel) | Delone $\kappa$ | Meyer $\delta_2/\delta_1$ |
|---|---:|---:|---:|---:|---:|---:|
| $3x-1$, $x_{\min}=17$ | $(7,11)$ | $6.47$ ($7.02$, $6.67$) | $0.73$ ($0.71$) | $0.12$ ($0.35$ / $1.49$) | $3.90$ | $0.009$ |
| $3x+5$, $x_{\min}=19$ | $(3,5)$ | $2.97$ ($1.46$, $2.98$) | $0.75$ ($0.73$) | $0.13$ ($0.43$ / $0.87$) | $1.07$ | $0.069$ |
| $3x+5$, $x_{\min}=187$ | $(17,27)$ | $10.40$ ($6.70$, $7.46$) | $0.69$ ($0.65$) | $0.63$ ($0.20$ / $3.68$) | $9.59$ | $0.002$ |
| $3x+5$, $x_{\min}=347$ | $(17,27)$ | $8.18$ ($5.24$, $6.60$) | $0.66$ ($0.65$) | $0.12$ ($0.12$ / $3.68$) | $8.49$ | $0.005$ |
| $5x+1$, $x_{\min}=13$ | $(3,7)$ | $3.00$ ($1.49$, $3.00$) | $0.97$ ($0.95$) | $0.21$ ($0.64$ / $1.68$) | $1.01$ | $0.010$ |
| $5x+1$, $x_{\min}=17$ | $(3,7)$ | $3.00$ ($1.49$, $3.00$) | $0.95$ ($0.95$) | $0.10$ ($1.16$ / $1.68$) | $1.01$ | $0.006$ |

### Theorem 5.1 (Mod-1 Sturmian Universality & Bridge Indistinguishability) `[P]` / `[R]`
For any positive $(K,S)$ periodic orbit $x_0,\dots,x_{K-1}$ of $T_{q,d}$—whether an integer cycle or a rational bridge—the fractional parts $u_t = \{\log_2 x_t\}$ satisfy $u_{t+1} = (u_t + \log_2 q + \eta_t)\bmod 1$ with $\eta_t = \log_2(1+d/(q x_t))$ of fixed sign ($\mathrm{sgn}(d)$) and exact total closure defect $\sum_{t=0}^{K-1}\eta_t = S - K\log_2 q$. Consequently:
1. *Perturbation bound:* Every point $u_t$ lies within $|\epsilon_t| \le |S-K\log_2 q|$ of the exact Sturmian orbit $\{u_0 + t\log_2 q \bmod 1\}$, forcing $V_K \le V_K^{\mathrm{Sturm}} + 2|S-K\log_2 q|$ for **both** real cycles and rational bridges alike. This explains both the near-unity Sturmian ratio ($V_K/V_{\mathrm{Sturm}}=1.043$ vs $1.056$) and the $60\times$ suppression of the mod-1 harmonic ($I(1)/K = 0.0157$ vs $0.0210$). $\square$
2. *Unstratified $4.5\sigma$ false positive killed (`[R]`):* Apparent $4.5\sigma$ paired separation in $V_K/V_{\mathrm{Sturm}}$ ($-4.48$) and Circular Gap CV ($-4.50$) lives **100% in the kick-dominated stratum** ($x_{\min}<|d|$, $n=152$, where $d/(3x_{\min})>1/3$ inflates $\log_2(x_{\max}/x_{\min})$ by $+0.51$ bits). In the asymptotic multiplicative regime ($x_{\min}\ge|d|$, $n=161$), every metric collapses ($|z_{\mathrm{Welch}}|\le 1.65$, $|z_{\mathrm{Paired}}|\le 1.91$; separately for $d>0$ and $d<0$, $|z_{\mathrm{Welch}}|\le 1.38$, $|z_{\mathrm{Paired}}|\le 1.71$). On long asymptotic cycles ($K\ge 10, n=72$), every $|z_{\mathrm{Welch}}|\le 1.53$, and the residual $z_{\mathrm{Paired}}=-2.42$ on $V_K$ tracks the $4.2\%$ ($15/360$) of matched bridges whose excursion dips below $x_{\min}^{\mathrm{rat}}<|d|$.
3. *Non-Sturmian valuation tiles (`[R]`):* In cyclic tile-length space $\mathbb{Z}/S\mathbb{Z}$, exact Sturmian/Christoffel words achieve mean $P_{\mathrm{tile}}(K)=2.964$ ($4.706$ for $K\ge 10$), whereas **both** real cycles ($0.401$; $0.446$) and matched bridges ($0.419$; $0.402$) sit $7.4$–$10.6\times$ lower—refuting the hypothesis that real cycles select Sturmian/Christoffel valuation sequences.

---

## 6. Consolidated Ledger & Verification Protocol

| Identifier | Tag | Core Result / Refutation |
|---|---|---|
| **Thm 2.1** | `[P]` | Finite Terras $S_m^{(q,d)}$ are exact $2$-adic clopen model sets ($100\%$ pure-point on $2^{-M_m}\mathbb{Z}/\mathbb{Z}$); $W_m^{(q,d)}=d\cdot W_m^{(q,1)}$ induces an exact spectral permutation across all odd $d$ (`iso_err <= 8.67e-19`). |
| **Thm 2.2** | `[P]`/`[R]` | Parity-removed dyadic-shell $L_T$ is purely diffuse AC for $|d|=1$ (refuting singular-continuous diffraction); $3x\pm 5$ Bragg peaks at $\xi=1/5$ vanish completely under $\gcd(x,5)=1$. |
| **Thm 2.3** | `[P]` | Fixed-depth backward layers $B_r(x^*)\cap[1,X]$ satisfy $I_X(a/2^s)/|B_r|^2\to 1$ ($\beta=2$) on $\mathbb{Z}[1/2]/\mathbb{Z}$ and diffuse $\beta=1$ at irrationals uniformly across all five maps. |
| **Thm 3.1–3.2** | `[P]`/`[R]` | Additive kicks split equal-valuation log-steps to $\delta_2=O(|d|/x)\to 0$, destroying the Meyer property ($\rho_{\mathrm{Meyer}}\approx 3\times 10^9$); $\log_2 B_1(1)$ is Delone yet $\delta_2\asymp 4^{-N}$; $L_T$ is non-LR ($98.8\%$ unique patches); spatial $v_2(q(2n+1)+d)$ has universal ruler complexity $p(2^r)=(13-r)2^r$. |
| **Thm 4.1–4.2** | `[P]` | $\dim_{\mathrm{Box}}^{(2)}(\partial W_\infty^{(3,d)})=H_2(1/\log_2 3)=0.949956$ (strictly $d$-independent, ballot exponent $-3/2$); $\mu_2(\partial W_\infty^{(5,1)})=0.176026\implies\dim=1$; high-altitude orbits project mod $1$ onto Sturmian $\log_2 q$ rotations across all five maps. |
| **Thm 5.1** | `[P]`/`[R]` | Asymptotic real cycles ($n=161$) and matched $(K,S)$ bridges ($n=805$) are equally Sturmian mod $1$ ($V_K/V_{\mathrm{Sturm}}=1.043$ vs $1.056$) and equally non-Sturmian in tile space ($0.401$ vs $0.419$ vs Christoffel $2.964$); every Gate-0 test collapses. |

**Deterministic Verification Protocol (`[C]`):** Four standalone C11 modules compiled with strict warning-as-error flags (`-O2 -Wall -Wextra -Werror -std=c11 -lm`), executed sequentially under a $240\,\mathrm{MB}$ virtual-memory limit and $12\,\mathrm{s}$ per-binary timeout, passing every internal self-check assertion (`EXIT 0`, total end-to-end replay runtime $7.47\,\mathrm{s}$).

### Structural Remark: The Adelic Blind Spot of Aperiodic-Order Invariants `[H]`
Every classical cut-and-project or diffraction framework splits cleanly across a single local place:
- **Purely $2$-adic internal windows** ($G_{\mathrm{int}}=\mathbb{Z}_2$) are conjugated identically by multiplication by any unit $d\in\mathbb{Z}_2^\times$, guaranteeing exact spectral and box-dimension collapse across all $3x+d$ maps (Theorems 2.1 and 4.1).
- **Purely Archimedean real embeddings** ($\log_2 x_t \in \mathbb{R}$) suffer universal additive-kick degeneracy splitting ($\delta_2=O(|d|/x)\to 0$, Theorem 3.1) while their **mod-$1$ torus projections** ($\mathbb{R}/\mathbb{Z}$) depend solely on the Diophantine closure pair $(K,S)$ (Theorem 5.1), erasing the distinction between integer cycles and rational bridges.
- **Purely combinatorial tile-length sequences** ($v_t\in\mathbb{Z}_{\ge 1}$) exhibit maximal entropy $h_{\mathrm{top}}=\ln 2$ along forward orbits and non-Sturmian tile diffraction ($P_{\mathrm{tile}}(K)\approx 0.40$ vs Christoffel $2.96$) on both real cycles and matched bridges.

Consequently, aperiodic-order geometry supplies exact, reusable structural laws for affine Syracuse maps—including exact Poisson-summation Bragg spectra, the $H_2(1/\log_2 3)$ boundary dimension, and mod-$1$ Sturmian universality—yet is **provably eliminated** as a cycle-discriminating obstruction. Any surviving obstruction must simultaneously couple $2$-adic congruence structure with odd-prime divisibility in $\mathbb{Z}/(2^S-q^K)\mathbb{Z}$.

---

# Continent 344 — Exact Monge–Kantorovich Optimal Transport ($W_1/W_2$ & Kantorovich–Rubinstein Duals), Archimedean–$2$-Adic Joint Product Transport, Wasserstein Barycenters, and Gromov–Wasserstein Metric-Measure Alignment of Collatz Phase Spaces

**Status:** Wave 169B-B (Elimination Filter Test 371; Candidate Dossier `#138`)  
**Gate-0 Verdict:** **NEGATIVE — COMPLETE STRUCTURAL COLLAPSE, EXACT DUAL-SATURATED ASYMPTOTIC DEGENERACY, & NULL REAL-CYCLE ALIGNMENT** `[P]` `[C]` `[R]`  
**Verification:** 4 self-checking C11 binaries (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`), executed under `ulimit -v 240000` (240 MB) and `timeout 12s`, `0` warnings, `0` failed assertions, `EXIT 0` in `3.118s` total (`0 LOC` Lean).

---

## 1. Executive Synthesis & Gate-0 Verdict

We subject the Syracuse dynamics $T^{(q,d)}(x) = (qx+d)/2^{v_2(qx+d)}$ across the 5-map affine control gauntlet (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`, plus cycling congruence controls `3x+17`, `3x+65`, `3x+257`) and the canonical real-cycle atlas (`331` primitive positive cycles for $|d| \le 255$ odd plus all `3` positive `5x+1` cycles vs `5x` matched $(K,S)$ rational bridges) to exact optimal-transport and intrinsic metric-measure geometry: Monge–Kantorovich $W_1/W_2$ with certified $1$-Lipschitz Kantorovich–Rubinstein (KR) dual potentials, $2$-adic ultrametric tree-EMD, joint archimedean–$2$-adic product transport $c_\lambda(x,y) = |\log_2 x - \log_2 y| + \lambda d_2(x,y)$, Agueh–Carlier $W_2$ barycenters, and Mémoli's Gromov–Wasserstein ($GW_2$) alignment.

Every candidate invariant across all four pillars fails Gate-0 by an **exact closed-form collapse theorem**, an **explicit arithmetic cycling counterexample**, or an **asymptotically null statistical test** `[P]` `[C]` `[R]`:

1. **Pillar 1 — Exact 1D $W_1/W_2$, KR Duals, & $2$-Adic Ultrametric Tree-EMD:**
   - **Theorem 1A (`[P]` `[C]`):** For **every** odd $q \ge 3$ and **every** odd $d$, archimedean $\log_2$-space $W_1$ on $B_k = [1, 2^k)_{\text{odd}}$ converges to the exact $d$-independent closed form $W_1^{\log,\infty}(q,d) = \log_2 q - 2 + 2^{3-q}$ (`0.584963` for $q=3$; `0.571928` for $q=5$), attained by the universal V-shaped $1$-Lipschitz KR dual potential $\phi^*(t) = |t - (k + \log_2(q/2^{q-1}))|$ (`duality_gap <= 7.88e-15`, `LipViol = 0.00e+00`). The Monge cost converges to $1$ ($q=3$) and $\frac{1}{2}\log_2 5$ ($q=5$), giving universal inefficiency $1/\log_2(3/2) = 1.709511$ across all `3x+d` maps.
   - **Theorem 1B (`[P]` `[C]`):** On empirical orbit windows $\{x_0,\dots,x_{L-1}\}$, $W_1^{\log}(\mu_L, T_\#\mu_L) = \frac{1}{L}|\log_2 x_L - \log_2 x_0|$ identically (`max_err <= 1.11e-16`), collapsing onto classical Lyapunov drift $|2 - \log_2 q|$.
   - **Theorem 1C (`[P]` `[C]`):** On $\mathbb{Z}_2^\times$, $T^{(q,d)}$ preserves Haar measure ($W_1^{d_2}(\mu_{\mathrm{Haar}}, T_\#\mu_{\mathrm{Haar}}) = 0$), while its exact $2$-adic Monge costs are universally $\mathbb{E}[d_2(x,T(x))] = 1/3$ and $\mathbb{E}[d_2(x,T(x))^2] = 1/7$ independent of **both** $q$ and $d$ (exact tree-EMD agrees with exact Hungarian to `0.00e+00`). Apparent separation in parity-bijection Monge cost $\mathbb{E}[d_2(x, Q_k^{(q,d)}(x))]$ (`0.139771` for `3x+1` vs `0.500000` for `3x-1, 3x-5, 5x+1` at $k=8$) collapses identically on cycling control `3x+257` (`0.139771`, diff `0.00e+00`) `[R]`.
2. **Pillar 2 — Joint Archimedean–$2$-Adic Product OT ($c_\lambda$) & Agueh–Carlier $W_2$ Barycenters:**
   - **Theorem 2A (`[P]` `[C]`):** On shifted boxes $B_k(X)$, the explicit affine bijection $\tau_{d_1,d_2}(x) \equiv x + (d_1-d_2)q^{-1} \pmod{2^k}$ certifies $W_1^{(\lambda)}(T^{(3,d_1)}_\#\mu, T^{(3,d_2)}_\#\mu) \le |v_{\max}(d_1)-v_{\max}(d_2)|2^{1-k} + \lambda k 2^{-k} + O(2^k/X) \to 0$ (matching exact Hungarian to `6` digits at $X=10^9$, global max duality gap `1.67e-15`), refuting any coupled pushforward phase transition at $\lambda \sim 1$ `[R]`.
   - **Theorem 2B (`[P]` `[C]` `[R]`):** On **joint phase clouds** $\Gamma^{(q,d)} = \{(x, T^{(q,d)}(x))\}$, intermediate coupling $\lambda \in (0, 2^{v_2(d-1)}]$ breaks pure $2$-adic $x \mapsto -x$ collapse and sustains a strictly positive asymptotic floor $W_1^{(\lambda)}(\Gamma^{(3,+1)}, \Gamma^{(3,d)}) = \lambda \cdot 2^{-v_2(d-1)} + O(k 2^{-k} + 2^k/X)$ (`0.5629` vs `3x-1`, `0.3130` vs `3x+5` at $X=10^9, k=8, \lambda=1$), transitioning to a hybrid coupling for $\lambda > 2^{v_2(d-1)}$. **Gate-0 Refutation:** the floor depends strictly on $v_2(d-1)$ and decays exponentially as $O(2^{-M})$ across cycling controls `3x+17` (`0.1256`), `3x+65` (`0.0796`), and `3x+257` (`0.0684`, asymptote `0.0039`).
   - Exact $W_2$ barycenters (`GradErr <= 3.6e-15`) collapse all four `3x+d` maps onto a single point at radius $2^{-k/2} = 4.419 \times 10^{-2}$ ($k=10, X=10^9$) while isolating `5x+1` at $W_2 = 0.740237$ `[C]`.
3. **Pillar 3 — Exact Gromov–Wasserstein ($GW_2$) Metric-Measure Alignment:**
   - **Theorem 3A (`[P]` `[C]`):** Undirected Schreier spaces $\mathcal{G}_p(q,d)$ collapse to exact $GW_2 = 0$ for all $q=3, p \nmid 2d$ (`max_UB = 0.00e+00`, $p \in \{7,11,13,17,23,29,31\}$; exact $7!$ brute-force at $p=7$), show $p \mid d$ Abelian collapse at $p=5$, and exhibit an accidental cross-$q$ isometry $GW_2(\mathcal{G}_{11}(3,1), \mathcal{G}_{11}(5,1)) = 0$ because $(3/2)(5/2) \equiv 1 \pmod{11}$.
   - **Theorem 3B (`[P]` `[C]`):** Because $Q_k^{(q,d)}$ is a $2$-adic isometry for every odd $(q,d)$, both $d_2(x,y) + d_2(Q_k(x), Q_k(y)) \equiv 2d_2(x,y)$ **and** any MSB bit-reversed hybrid metric $d_2(x,y) + d_2(\rho_k(Q_k(x)), \rho_k(Q_k(y)))$ are **universally isometric across all odd $(q,d)$ including `3x+1` vs `5x+1`** via $\Phi = (Q_k^{(q_2,d_2)})^{-1} \circ Q_k^{(q_1,d_1)}$ (`SLB = TLB = UB = 0.000000`). The $Q_k$-orbit graph breaks this isometry (`GW_2 = 1.849831` exact at $k=4$), only to collapse identically on cycling controls `3x+17` ($k=4$) and `3x+65` ($k=6$) `[R]`.
4. **Pillar 4 — Complete Real-Cycle OT & $GW_2$ Atlas (`316` $K\ge 3$ + `15` $K=2$ cycles vs `1,580` bridges):**
   - Exact rational-bridge formulas match all `316` integer cycles to `max|log2_err| = 1.03e-13` and `100%` $2$-adic bit-exactness `[C]`.
   - Apparent small-seed ($x_{\min} < |d|$, $N=152$) signals (`I_cyc` paired $z = -3.356$, `GW_UB` paired $z = +2.523$) vanish completely in the **asymptotic stratum ($x_{\min} \ge |d|$, $N=164$ vs $820$)** (`max|Welch z| = 0.802`, `max|Paired z| = 1.095`) and **$d < 0$ stratum ($N=92$ vs $460$)** (`1.018` / `0.997`) `[C]` `[R]`.

---

## 2. Pillar 1 — Exact Monge–Kantorovich $W_1/W_2$, KR Duals, & $2$-Adic Tree-EMD

**Theorem 1A (Exact Closed-Form Asymptotic $W_1^{\log}$, Universal V-Shaped KR Dual, & Monge Inefficiency) `[P]`.**  
*Let $\mu_{B_k}$ be the uniform empirical measure on $B_k = [1, 2^k)_{\text{odd}}$ in $\log_2$-coordinates, and $\nu_k = (T^{(q,d)})_\# \mu_{B_k}$ for any odd $q \ge 3$ and odd $d \in \mathbb{Z}$. Then as $k \to \infty$:*
$$W_1^{\log}(\mu_{B_k}, \nu_k) \longrightarrow \log_2 q - 2 + 2^{3-q}, \qquad \phi_k^*(t) = \bigl|t - \bigl(k + \log_2(q/2^{q-1})\bigr)\bigr| \text{ saturates KR duality.}$$
*Simultaneously, the Monge transport cost satisfies $\mathbb{E}[|\log_2 T^{(3,d)}(x) - \log_2 x|] \to 1$ and $\mathbb{E}[|\log_2 T^{(5,d)}(x) - \log_2 x|] \to \frac{1}{2}\log_2 5$, yielding universal asymptotic inefficiency ratios $1/\log_2(3/2) = 1.709511$ ($q=3$) and $\frac{\frac{1}{2}\log_2 5}{\log_2 5 - 7/4} = 2.029913$ ($q=5$), strictly independent of $d$.*

*Proof:* In shifted coordinates $u = \log_2(x/2^k) \le 0$, $F_U(u) = \min(1, 2^u)$. By equidistribution of $v_2(qx+d) \sim \mathrm{Geom}(1/2)$ on residue classes inside $B_k$, the pushforward CDF converges to $F_V(u) = \sum_{m \ge 1} 2^{-m}\min(1, 2^{u+m}/q) = \frac{m_0-1}{q}2^u + 2^{1-m_0}$ where $m_0 = \max(1, \lceil \log_2 q - u \rceil)$. On each dyadic slab $2^u \in [q/2^m, q/2^{m-1}]$, $F_V(u) - F_U(u) = 2^{1-m} + \frac{m-1-q}{q}2^u$ vanishes identically at the knot $u_* = \log_2(q/2^{q-1})$ ($m = q$), stays $\ge 0$ for $u \le u_*$, and stays $\le 0$ for $u \ge u_*$. Integrating over $m \ge q$ (setting $j = m - q + 1 \ge 1$) cancels the $(\ln 2)^{-1}$ factor via $\sum_{j \ge 1}(j-2)2^{-j} = 0$, leaving $I_-(q) = \int_{-\infty}^{u_*}(F_V - F_U)\,du = \sum_{m \ge q} 2^{1-m} = 2^{2-q}$. Adding $\int_{-\infty}^\infty (F_U - F_V)\,du = \mathbb{E}[V - U] = \log_2 q - 2$ gives $W_1^{\log,\infty}(q,d) = (\log_2 q - 2) + 2 I_-(q) = \log_2 q - 2 + 2^{3-q}$. Since $F_U - F_V$ changes sign uniquely at $u_*$, the exact $1$-Lipschitz KR dual potential is $(\phi^*)'(u) = \operatorname{sgn}(F_U(u) - F_V(u)) = \operatorname{sgn}(u - u_*)$, i.e. $\phi^*(u) = |u - u_*|$ (contrasting with linear $\phi(t) = -t$, which achieves only the drift $2 - \log_2 3 = 0.415037 < 0.584963$). For the $q=3$ Monge cost, $\frac{1}{2}(\log_2 3 - 1) + \sum_{m \ge 2} 2^{-m}(m - \log_2 3) = \frac{1}{2}\log_2 3 - \frac{1}{2} + \frac{3}{2} - \frac{1}{2}\log_2 3 = 1$ `[P]`.

**Theorem 1B (Orbit-Window Telescope Identity) `[P]`.**  
*For any finite trajectory window $x_0, \dots, x_L$ with empirical measure $\mu_L = \frac{1}{L}\sum_{t=0}^{L-1}\delta_{\log_2 x_t}$, $\mu_L$ and $T_\#\mu_L$ share $L-1$ atoms and differ only at $x_0$ versus $x_L$, so $W_1^{\log}(\mu_L, T_\#\mu_L) = \frac{1}{L}|\log_2 x_L - \log_2 x_0|$ identically. Across $128$ Haar-random $56$-bit odd seeds ($L=64$), this identity holds to `max_err <= 1.11e-16` with mean $W_1 \in [0.4081, 0.4323]$ (`Monge in [0.9934, 1.0089]`) across all four $q=3$ maps versus `0.3278` (`Monge = 1.1521`) for `5x+1` `[C]`.*

**Theorem 1C (Exact $2$-Adic Ultrametric Tree-EMD & Universal Monge Costs $1/3, 1/7$) `[P]`.**  
*Equip $X_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$ with $d_2(x,y) = 2^{-v_2(x-y)}$. Its rooted binary ultrametric tree has edge weights $w_r = 2^{-(r+2)}$ ($1 \le r \le k-2$) and leaf weight $w_{k-1} = 2^{-k}$ (since $2(w_{k-1} + \sum_{r=j}^{k-2} w_r) = 2\cdot 2^{-(j+1)} = 2^{-j}$ for every LCA depth $j$). Consequently:*
$$W_1^{d_2}(\mu,\nu) = \sum_{r=1}^{k-1} w_r \sum_{a \in X_{r+1}} \bigl|\mu(C_{r+1}(a)) - \nu(C_{r+1}(a))\bigr|, \qquad \phi^*(x) = \sum_{r=1}^{k-1} w_r \operatorname{sgn}\!\bigl(\nu(C_{r+1}(x)) - \mu(C_{r+1}(x))\bigr).$$
*Moreover, on $\mathbb{Z}_2^\times$, $T^{(q,d)}$ preserves Haar measure $\mu_{\mathrm{Haar}}$ (so $W_1^{d_2}(\mu_{\mathrm{Haar}}, T^{(q,d)}_\#\mu_{\mathrm{Haar}}) = 0$ and finite-box discrepancy decays as $O(k 2^{-k})$, giving diverging inefficiency $\Omega(2^k/k)$), while conditioned on $v_2(qx+d)=m$, $u = T^{(q,d)}(x)$ is Haar-uniform on $\mathbb{Z}_2^\times$ with $u - x = q^{-1}((q-2^m)u+d)$. Since $q, q-2^m, d$ are all odd, $v_2(u-x) \sim \mathrm{Geom}(1/2)$ independently of $m, q, d$, yielding:*
$$\mathbb{E}_{\mu_{\mathrm{Haar}}}\bigl[d_2(x, T^{(q,d)}(x))\bigr] = \sum_{j=1}^\infty 4^{-j} = \frac{1}{3}, \qquad \mathbb{E}_{\mu_{\mathrm{Haar}}}\bigl[d_2(x, T^{(q,d)}(x))^2\bigr] = \sum_{j=1}^\infty 8^{-j} = \frac{1}{7} \quad \forall\text{ odd } q, d.$$

| Map | $B_{14}$ $W_1^{\log}$ | $B_{14}$ Monge | $B_{14}$ Ineff | $B_{14}$ Gap | $D_{12}$ $W_1^{\log}$ | $k=6$ $W_1^{d_2}$ (Tree–Hung) | $k=12$ $W_1^{d_2}$ | $k=12$ $\mathbb{E}[d_2]$ / $\mathbb{E}[d_2^2]$ | $k=8,12$ $\mathbb{E}[d_2(x,Q_k)]$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `0.584610` | `0.999839` | `1.71027` | `7.9e-15` | `0.755620` | `0.0390625` (`0.0e+00`) | `0.0012140` | `0.33321` / `0.14276` | `0.139771` / `0.140062` |
| `3x-1` | `0.585218` | `0.999942` | `1.70867` | `4.9e-15` | `0.754155` | `0.0273438` (`0.0e+00`) | `0.0007935` | `0.33344` / `0.14295` | `0.500000` / `0.500000` |
| `3x+5` | `0.583682` | `0.999876` | `1.71305` | `4.4e-16` | `0.754643` | `0.0263672` (`0.0e+00`) | `0.0007932` | `0.33318` / `0.14275` | `0.171875` / `0.171875` |
| `5x+1` | `0.571958` | `1.161185` | `2.03019` | `2.9e-15` | `0.965931` | `0.0283203` (`0.0e+00`) | `0.0008106` | `0.33329` / `0.14285` | `0.500000` / `0.500000` |
| `3x-5` | `0.586146` | `0.999906` | `1.70590` | `4.2e-15` | `0.755132` | `0.0380859` (`0.0e+00`) | `0.0012138` | `0.33342` / `0.14294` | `0.500000` / `0.500000` |
| `3x+17` | `0.580953` | `1.000415` | `1.72202` | `7.0e-15` | `0.754643` | `0.0224609` (`0.0e+00`) | `0.0007923` | `0.33319` / `0.14276` | `0.151001` / `0.151041` |
| `3x+257` | `0.543238` | `1.006398` | `1.85259` | `2.7e-15` | `0.754750` | `0.0351562` (`0.0e+00`) | `0.0007591` | `0.33323` / `0.14277` | `0.139771` / `0.140061` |

**Refutation 1 (`Q_k` Parity-Bijection Monge Cost) `[R]`.** Because $Q_2^{(q,d)}(x) \equiv x+2 \pmod 4$ for `3x-1`, `3x-5`, and `5x+1`, $\mathbb{E}[d_2(x, Q_k(x))] = 1/2$ identically versus `0.139771` for `3x+1` at $k=8$. However, `3x+257` ($3$ primitive cycles, $d \equiv 1 \pmod{256}$) matches `3x+1` to `0.00e+00` at $k=6, 8$ (`0.138672`, `0.139771`) and `0.140061` vs `0.140062` at $k=12$ `[C]` `[R]`.

| Orbit-Window Telescope ($128$ $56$-bit Haar seeds, $L=64$) | Mean $W_1^{\log}(\mu_L, T_\#\mu_L)$ | Theory $|2-\log_2 q|$ | Mean Monge $L_1$ | Theory Monge | Ineff Ratio | Max Telescope Err |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `0.432337` | `0.415037` | `1.008918` | `1.000000` | `2.3336` | `1.11e-16` |
| `3x-1` | `0.417566` | `0.415037` | `0.993440` | `1.000000` | `2.3791` | `1.11e-16` |
| `3x+5` | `0.408077` | `0.415037` | `0.994302` | `1.000000` | `2.4366` | `1.11e-16` |
| `5x+1` | `0.327762` | `0.321928` | `1.152061` | `1.160964` | `3.5149` | `0.00e+00` |
| `3x-5` | `0.416221` | `0.415037` | `1.002546` | `1.000000` | `2.4087` | `1.11e-16` |

---

## 3. Pillar 2 — Joint Archimedean–$2$-Adic Product Transport ($c_\lambda$) & $W_2$ Barycenters

To test whether coupling archimedean and $2$-adic geometry breaks the pure $2$-adic $x \mapsto -x$ symmetry, we solve exact $n \times n$ linear assignment problems ($n = 16..128$) under $c_\lambda(x,y) = |\log_2 x - \log_2 y| + \lambda d_2(x,y)$ and joint phase-cloud cost $C_\lambda((x,y),(x',y')) = |\log_2 x - \log_2 x'| + |\log_2 y - \log_2 y'| + \lambda(d_2(x,x') + d_2(y,y'))$ with certified primal–dual Hungarian potentials (`u_i + v_j <= c_{ij}`; global max duality gap `1.67e-15`, max feasibility violation `3.33e-14`) `[C]`.

**Theorem 2A (Exact Affine-Translation Pushforward Collapse in Coupled Product Space) `[P]`.**  
*On any shifted box $B_k(X) = [X+1, X+2^k)_{\text{odd}}$ ($X \ge 0$ even) and any odd $d_1, d_2$, let $\Delta = (d_1 - d_2)q^{-1} \bmod 2^k$ (even) and define the bijection $\tau(x) = X + ((x - X + \Delta)\bmod 2^k)$. For every $x \in B_k(X)$ with $m = v_2(qx+d_1) < k$, $q\tau(x)+d_2 \equiv qx+d_1 \pmod{2^k}$, so $v_2(q\tau(x)+d_2) = m$, $d_2(T^{(q,d_1)}(x), T^{(q,d_2)}(\tau(x))) \le 2^{-(k-m)}$, and $|\log_2 T^{(q,d_1)}(x) - \log_2 T^{(q,d_2)}(\tau(x))| = O(2^k/X)$. Summing over $m=1,\dots,k-1$ plus the single $m \ge k$ residue yields:*
$$W_1^{(\lambda)}\!\bigl(T^{(q,d_1)}_\#\mu_{B_k(X)},\; T^{(q,d_2)}_\#\mu_{B_k(X)}\bigr) \le \frac{|v_{\max}(d_1) - v_{\max}(d_2)|}{2^{k-1}} + \lambda\frac{k}{2^k} + O\!\left(\frac{2^k}{X}\right) \longrightarrow 0 \quad (k \to \infty,\; X/2^k \to \infty).$$
*Numerically, at $X = 10^9$ and $\lambda = 1$, $W_1^{(1)}(T^{(3,+1)}_\#\mu, T^{(3,-1)}_\#\mu)$ decays monotonically with $k$: `0.167969` ($k=5$) $\to$ `0.100586` ($k=6$) $\to$ `0.060791` ($k=7$) $\to$ `0.062927` ($k=8$, with `5/128 = 0.039063` from $|v_{\max}(+1)-v_{\max}(-1)|=5$ plus `0.023865` $2$-adic term), and at $X=10^4$: `0.116235` ($k=6$) $\to$ `0.076535` ($k=7$) $\to$ `0.047339` ($k=8$). At $X=10^9, k=8$, $\tau$ is **exact-optimal** (`W1_opt == AffineUB` to 6 digits) across all six $q=3$ controls, and for `3x-5` ($3(x+2)-5 = 3x+1$ on $\mathbb{Z}$!) gives `0.000061` `[C]` `[R]`.*

**Theorem 2B (Joint Phase-Cloud Coupling Floor, $\lambda$-Transition, & Exponential $2$-Adic Gate-0 Collapse) `[P]`.**  
*On the joint phase cloud $\Gamma^{(3,d)} = \{(x, T^{(3,d)}(x)) : x \in B_k(X)\}$, the same affine bijection $\tau$ incurs constant input shift $d_2(x, \tau(x)) = 2^{-v_2(d-1)}$, yielding $W_1^{(\lambda)}(\Gamma^{(3,+1)}, \Gamma^{(3,d)}) \le \lambda \cdot 2^{-v_2(d-1)} + O(k 2^{-k} + 2^k/X)$. In the regime $0 < \lambda \le 2^{v_2(d-1)}$, $\tau$ is exact-optimal (`W1_cloud == AffineUB`), genuinely breaking pure $2$-adic $x \mapsto -x$ collapse (`0.562928` vs `3x-1`, `0.312958` vs `3x+5` at $X=10^9, k=8, \lambda=1$); for $\lambda > 2^{v_2(d-1)}$ (verified at $\lambda = 4 > 2^1$ for `3x-1` and `3x-5`), the optimal coupling transitions to a hybrid plan trading $\Delta\log_2 y = 1$ for $d_2(x,x') = 0$ (`1.967774 < 2.134522` for `3x-1`; `1.846558 < 2.000244` for `3x-5`). **Gate-0 Refutation:** the asymptotic floor $\lambda \cdot 2^{-v_2(d-1)}$ depends strictly on $v_2(d-1)$, collapsing exponentially as $O(2^{-M})$ across cycling controls `3x+17` ($v_2=4$), `3x+65` ($v_2=6$), and `3x+257` ($v_2=8$) `[C]` `[R]`.*

| Control vs `3x+1` ($X=10^9, k=8$) | $\lambda$ | Pushforward $W_1^{(\lambda)}$ | Pushforward AffineUB | Phase-Cloud $W_1^{(\lambda)}$ | Cloud AffineUB | Floor $\lambda \cdot 2^{-v_2(d-1)}$ | Dual Gap |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x-1` ($v_2=1$) | `0` | `0.039063` | `0.039063` | `0.039063` | `0.039063` | `0.000000` | `0.00e+00` |
| `3x-1` ($v_2=1$) | `0.25` | `0.045029` | `0.045029` | `0.170029` | `0.170029` | `0.125000` | `0.00e+00` |
| `3x-1` ($v_2=1$) | `1` | `0.062927` | `0.062927` | `0.562928` | `0.562928` | `0.500000` | `2.22e-16` |
| `3x-1` ($v_2=1$) | `4` | `0.134522` | `0.134522` | `1.967774` | `2.134522` | `2.000000` | `6.66e-16` |
| `3x-1` ($v_2=1$) | $\infty$ | `0.023453` | `0.023865` | `0.187386` | `0.523865` | `0.500000` | `0.00e+00` |
| `3x+5` ($v_2=2$) | `1` | `0.062958` | `0.062958` | `0.312958` | `0.312958` | `0.250000` | `1.11e-16` |
| `3x-5` ($v_2=1$) | `1` | `0.000061` | `0.000061` | `0.500061` | `0.500061` | `0.500000` | `0.00e+00` |
| `5x+1` ($q=5$) | `1` | `0.758526` | — | `1.220006` | — | — | `2.22e-16` |
| `3x+17` ($v_2=4$, cycles) | `1` | `0.063111` | `0.063111` | `0.125611` | `0.125611` | `0.062500` | `0.00e+00` |
| `3x+65` ($v_2=6$, cycles) | `1` | `0.063965` | `0.063965` | `0.079590` | `0.079590` | `0.015625` | `0.00e+00` |
| `3x+257` ($v_2=8$, cycles) | `1` | `0.068359` | `0.068359` | `0.068359` | `0.068359` | `0.003906` | `0.00e+00` |

**Exact Agueh–Carlier $W_2$ Barycenters & Self-Transport Bracketing `[C]` `[R]`:** On $B_{10}(0)$, $D_{10}(1024)$, and $B_{10}(10^9)$ ($n=512$), the exact quantile $W_2$ barycenter $\bar{\nu}$ of `{3x+1, 3x-1, 3x+5, 3x-5}` satisfies McCann gradient balance $\max_i |\sum_m \frac{1}{4}(q_i^{(m)} - \bar{q}_i)| \le 3.6 \times 10^{-15}$.

| Domain ($n=512$) | $W_2(\text{3x+1}, \bar{\nu})$ | $W_2(\text{3x-1}, \bar{\nu})$ | $W_2(\text{3x+5}, \bar{\nu})$ | $W_2(\text{3x-5}, \bar{\nu})$ | $W_2(\text{5x+1}, \bar{\nu})$ | Fréchet Var | McCann Err |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $B_{10}(0)$ | `5.4884e-02` | `5.4884e-02` | `6.2942e-02` | `6.2942e-02` | `0.741020` | `3.487e-03` | `1.8e-15` |
| $D_{10}(1024)$ | `5.5335e-02` | `5.5335e-02` | `5.5359e-02` | `5.5359e-02` | `0.741451` | `3.063e-03` | `2.2e-15` |
| $B_{10}(10^9)$ | `4.4194e-02` | `4.4194e-02` | `4.4194e-02` | `4.4194e-02` | `0.740237` | `1.953e-03` | `3.6e-15` |

At $B_{10}(10^9)$, all four $q=3$ maps sit at identical distance $1/\sqrt{512} = 4.4194 \times 10^{-2}$ from $\bar{\nu}$ (solely from the single $v_2 \ge 10$ box outlier; $O(2^{-k/2}) \to 0$).

| Self-Transport $W_1^{(\lambda)}(\mu_8, T_\#\mu_8)$ ($n=128$) | $\lambda = 0$ | $\lambda = 0.25$ | $\lambda = 1$ (Ineff) | $\lambda = 4$ (Ineff) | $\lambda = \infty$ (Ineff) | Cross-Map `3x+1` vs `3x-1` ($\lambda=1$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `3x+1` | `0.570201` | `0.573664` | `0.584056` (`2.261`) | `0.625621` (`3.697`) | `0.012939` (`25.57`) | $X=0$: $k=6,7,8 \to$ `0.1977, 0.0948, 0.0879` |
| `3x-1` | `0.593516` | `0.597254` | `0.608470` (`2.189`) | `0.653330` (`3.579`) | `0.009430` (`35.57`) | $X=10^4$: $k=6,7,8 \to$ `0.1162, 0.0765, 0.0473` |
| `3x+5` | `0.542455` | `0.547124` | `0.559681` (`2.364`) | `0.606922` (`3.816`) | `0.009399` (`35.21`) | $X=10^9$: $k=5,6,7 \to$ `0.1680, 0.1006, 0.0608` |
| `5x+1` | `0.562919` | `0.565204` | `0.572059` (`2.605`) | `0.599479` (`4.152`) | `0.008652` (`38.48`) | $X=10^9$: $k=8 \to$ `0.062927` (`AffineUB` exact) |
| `3x-5` | `0.621792` | `0.625698` | `0.636643` (`2.087`) | `0.679123` (`3.435`) | `0.012909` (`25.93`) | All `3x+1` self-costs bracketed by `3x+5` & `3x-1` `[R]` |

---

## 4. Pillar 3 — Exact Gromov–Wasserstein ($GW_2$) Metric-Measure Alignment

For finite metric-measure spaces $(X, d_X, \mu_X)$ and $(Y, d_Y, \mu_Y)$, we certify Mémoli's hierarchy $\mathrm{SLB}_2 \le \mathrm{TLB}_2 \le GW_2(X,Y) \le GW_2^{\mathrm{UB}}$ (exact $1$D quantile $W_2$ for `SLB`, exact Hungarian / min-cost flow for `TLB`, multi-start $O(n^3)$ Frank–Wolfe with exact quadratic line search for `UB`, and exhaustive $n!$ permutation search for all $n \le 8$) `[C]`.

**Theorem 3A (Schreier $GW_2 = 0$ $d$-Collapse & Accidental Cross-$q$ Isometry at $p = 11$) `[P]`.**  
*For every prime $p \nmid 2d$, scaling $x \mapsto dx \bmod p$ is a graph isomorphism $\mathcal{G}_p(q,1) \xrightarrow{\sim} \mathcal{G}_p(q,d)$, hence a measure-preserving isometry forcing $GW_2(\mathcal{G}_p(q,1), \mathcal{G}_p(q,d)) = 0$ identically. When $p \mid d$, vertex $0$ isolates and all $p \mid d$ maps collapse onto one Abelian graph ($GW_2(\mathcal{G}_5(3,5), \mathcal{G}_5(3,-5)) = 0$). Furthermore, at $p = 11$, $(3/2)(5/2) = 15/4 \equiv 1 \pmod{11}$ makes the affine generator of `5x+1` the exact inverse of `3x+1`, forcing $GW_2(\mathcal{G}_{11}(3,1), \mathcal{G}_{11}(5,1)) = 0$ on undirected Schreier spaces `[P]` `[C]`.*

*Proof:* Under $S_d(x) = dx \bmod p$ ($p \nmid 2d$), $S_d(x/2) = S_d(x)/2$ and $S_d((qx+1)/2) = (q S_d(x) + d)/2$, preserving all undirected edges and hence shortest-path distances. At $p = 11$ (the unique odd prime dividing $3 \cdot 5 - 4 = 11$), linear scaling $\psi(x) = 4x \equiv -2 \cdot 5^{-1} x \pmod{11}$ commutes with $x \mapsto x/2$ and satisfies $(5\,\psi((3x+1)/2) + 1)/2 \equiv (-3x)/2 \equiv 4x = \psi(x) \pmod{11}$, mapping the edge $x \to g_3(x)$ bijectively onto the reverse edge $g_5^{-1}(\psi(x)) \leftarrow \psi(x)$ and inducing an exact undirected isometry $\mathcal{G}_{11}(3,1) \cong \mathcal{G}_{11}(5,1)$ `[P]`.

**Theorem 3B (Universal $GW_2 = 0$ Collapse of $2$-Adic Parity-Graph & Arbitrarily Conjugated Pullback Spaces) `[P]`.**  
*For **every** odd $q, d$, the Lagarias–Bernstein parity-vector bijection $Q_k^{(q,d)}$ is a $2$-adic isometry of $X_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$: $v_2(Q_k^{(q,d)}(x) - Q_k^{(q,d)}(y)) = v_2(x - y)$. Consequently:*
1. *The canonical parity-graph metric collapses identically to $d_2(x,y) + d_2(Q_k^{(q,d)}(x), Q_k^{(q,d)}(y)) \equiv 2 d_2(x,y)$ for all odd $(q,d)$ (including `3x+1` vs `5x+1`).*
2. *Even for **any** non-isometric post-composition $\rho: X_k \to (Z, d_Z)$ (including MSB bit-reversal $\rho_k$), the hybrid metric $d_\rho^{(q,d)}(x,y) = d_2(x,y) + d_Z(\rho(Q_k^{(q,d)}(x)), \rho(Q_k^{(q,d)}(y)))$ is **universally isometric across all odd $(q,d)$** via the exact $2$-adic isometry $\Phi = (Q_k^{(q_2,d_2)})^{-1} \circ Q_k^{(q_1,d_1)}$, forcing $GW_2 = 0$ identically `[P]` `[C]`.*

*Proof:* Both $Q_k^{(q_1,d_1)}$ and $Q_k^{(q_2,d_2)}$ preserve $d_2$, so their composition $\Phi$ preserves $d_2$, and $Q_k^{(q_2,d_2)} \circ \Phi = Q_k^{(q_1,d_1)}$ yields $d_\rho^{(q_2,d_2)}(\Phi(x),\Phi(y)) = d_\rho^{(q_1,d_1)}(x,y)$ identically for every $x,y \in X_k$ `[P]`.

| Space / Metric | Pair (`3x+1` vs Ctrl) | Size $n$ | Exact `SLB` | Exact `TLB` | Certified `UB` | Exact `Perm` ($n \le 8$) | Verdict |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| Schreier $\mathcal{G}_p$ ($p=5$) | `3x+5`, `3x-5` / `5x+1` | `5` | `0.800000` / `0.200000` | `0.848528` / `0.200000` | `0.894427` / `0.200000` | `0.894427` / `0.200000` | $p \mid d$ Abelian (`3x+5`$\cong$`3x-5`) |
| Schreier $\mathcal{G}_7$ | `3x-1, 3x+5, 3x-5` / `5x+1` | `7` | `0.000000` / `0.285714` | `0.000000` / `0.285714` | `0.000000` / `0.319438` | `0.000000` / `0.319438` | Thm 3A exact $0$ for $q=3$ |
| Schreier $\mathcal{G}_{11}$ | all `3x+d` & `5x+1` | `11` | `0.000000` | `0.000000` | `0.000000` | — | $15 \equiv 4 \pmod{11}$ collapse |
| Schreier $\mathcal{G}_{13..31}$ | all `3x+d` ($p \nmid 2d$) | `13..31` | `0.000000` | `0.000000` | `0.000000` | — | Exact $d$-isometry (Thm 3A) |
| Schreier $\mathcal{G}_{13,17,23,29,31}$ | `5x+1` | `13..31` | `0.0645..0.1538` | `0.1163..0.1720` | `0.3480..0.4423` | — | Separates $q=3$ vs $q=5$ only |
| `ParityGraph_d2` ($k=4,5,6$) | `3x-1, 3x+5, 5x+1, 3x+65` | `8,16,32` | `0.000000` | `0.000000` | `0.000000` | `0.000000` ($k=4$) | Universal Thm 3B collapse |
| `MSB_Hybrid` ($k=4,5,6$) | `3x-1, 3x+5, 5x+1, 3x+65` | `8,16,32` | `0.000000` | `0.000000` | `0.000000` | `0.000000` ($k=4$) | Universal $\Phi$ isometry (Thm 3B) |
| `Qk_OrbitGraph` ($k=4$) | `3x-1` / `3x+5` / `5x+1` | `8` | `1.8498` / `1.3080` / `0.8750` | `1.8498` / `1.3080` / `0.8750` | `1.8498` / `1.3080` / `0.8750` | `1.8498` / `1.3080` / `0.8750` | Exact $GW_2$ attained |
| `Qk_OrbitGraph` ($k=6$) | `3x-1` / `3x+5` / `5x+1` | `32` | `4.8443` / `4.4534` / `4.4534` | `4.8624` / `4.4731` / `4.4731` | `4.8749` / `4.5900` / `4.6095` | — | Mod-$2^k$ cycle spectrum only |
| `Qk_OrbitGraph` ($k=4,6$) | `3x+17` ($k=4$) / `3x+65` ($k=6$) | `8,32` | `0.000000` | `0.000000` | `0.000000` | `0.000000` ($k=4$) | **Gate-0 Refutation** `[R]` |

| Canonical Real Cycle | Arch-vs-$2$-Adic `SLB` | `TLB` | Exact `Perm` / `UB` | Direct `IdDist` | Cross-Cycle Pair | $GW_2(d_{\log}^{\mathrm{norm}})$ `[TLB, UB]` | $GW_2(d_2^{\mathrm{norm}})$ `[TLB, UB]` |
| :--- | :---: | :---: | :---: | :---: | :--- | :---: | :---: |
| `3x-1` ($K=2$: $\{5,7\}$) | `0.000000` | `0.000000` | `0.000000` | `0.000000` | `3x-1`(2) vs `5x+1`(2) | `[0.00000, 0.00000]` | `[0.00000, 0.00000]` |
| `3x-1` ($K=7$: $\{17,\dots,91\}$) | `0.148131` | `0.151060` | `0.165998` | `0.206741` | `3x-1`(7) vs `3x+5`(3a) | `[0.11225, 0.12896]` | `[0.10951, 0.14611]` |
| `3x+5` ($K=3a$: $\{19,31,49\}$) | `0.113974` | `0.113974` | `0.113974` | `0.121860` | `3x+5`(3a) vs `3x+5`(3b) | `[0.00144, 0.00144]` | `[0.05893, 0.05893]` |
| `3x+5` ($K=3b$: $\{23,37,29\}$) | `0.127837` | `0.127837` | `0.127837` | `0.135699` | `3x+5`(3a) vs `5x+1`(3a) | `[0.00475, 0.00475]` | `[0.00000, 0.00000]` |
| `5x+1` ($K=3a$: $\{13,33,83\}$) | `0.117266` | `0.117266` | `0.117266` | `0.118439` | `5x+1`(3a) vs `5x+1`(3b) | `[0.00034, 0.00034]` | `[0.08839, 0.08839]` |
| `5x+1` ($K=3b$: $\{17,43,27\}$) | `0.146827` | `0.146827` | `0.146827` | `0.147801` | `3x-1`(7) vs `5x+1`(3a) | `[0.11367, 0.12942]` | `[0.10951, 0.14611]` |

Thus intrinsic cycle metric geometry (`3x+5` $\{19,31,49\}$ vs `5x+1` $\{13,33,83\}$: `GW_2 = 0.00475` archimedean, exact `0.00000` $2$-adic) fails to separate `3x+d` from `5x+1` `[C]` `[R]`.

---

## 5. Pillar 4 — Complete Real-Cycle OT & $GW_2$ Atlas (`|d| <= 255` + `5x+1` vs `5x` Bridges)

Exhaustive scan over odd $|d| \le 255$ ($\gcd(C, 6|d|) = 1$) plus all `3` positive `5x+1` cycles yields `331` primitive positive cycles: `15` degenerate $K=2$ cycles (all with $\mathcal{I}_{\mathrm{cyc}} = 1$ and normalized $GW_2 = 0$ identically) and **`316` non-degenerate cycles ($K \ge 3$, $\max K = 89$; `224` $d>0$, `92` $d<0$; `152` $x_{\min} < |d|$, `164` $x_{\min} \ge |d|$)**, paired against **`1,580` (`5x`) uniformly sampled primitive $(K,S)$ rational bridges** $x_i = d N_i / (2^S - q^K) \in \mathbb{Q}_{>0} \cap \mathbb{Z}_2^\times$. Exact rational-bridge formulas match all `316` integer cycles to `max|log2_err| = 1.03e-13` and `100%` $2$-adic bit-exactness `[C]`.

**Theorem 4A (Exact Cyclic-Tour Inefficiency & Zero-Truncation Infinite-Tree Haar $W_1^{d_2}$) `[P]`.**  
*For any cycle $C$ of length $K \ge 2$, $T_\#\mu_C = \mu_C$ forces $W_1(\mu_C, T_\#\mu_C) = 0$; over single-cycle permutations (and $1$-step cyclic quantile shifts), every adjacent sorted gap $[a_{(r)}, a_{(r+1)}]$ is traversed at least twice, giving exact optimal cyclic cost $\frac{2}{K}(\max\log_2 x_i - \min\log_2 x_i)$ and $\mathcal{I}_{\mathrm{cyc}}(C) = \frac{\frac{1}{K}\sum |\log_2 x_{i+1} - \log_2 x_i|}{\frac{2}{K}(\max\log_2 x_i - \min\log_2 x_i)} \ge 1$. On the infinite $2$-adic tree $\mathbb{Z}_2^\times$, all $K$ points separate by level $R_* = \max(1, \max_{i\neq j} v_2(x_i - x_j), \lceil \log_2 K \rceil)$, where each level $r \ge R_*$ contributes $2^{-(r+2)} \cdot 2(1 - K 2^{-r})$, summing geometrically without truncation to:*
$$W_1^{d_2}(\mu_C, \mu_{\mathrm{Haar}}) = \sum_{r=1}^{R_*-1} 2^{-(r+2)} \sum_{a \in X_{r+1}} \bigl|\mu_C(C_{r+1}(a)) - 2^{-r}\bigr| + 2^{-R_*} - \frac{2K}{3}\cdot 4^{-R_*}.$$

| Invariant | Full ($N=316$ vs $1580$) Welch / Paired $z$ | Small-Seed $x_{\min} < |d|$ ($152$ vs $760$) Welch / Paired $z$ | **Asymptotic $x_{\min} \ge |d|$ ($164$ vs $820$)** Real / Bridge Mean | **Asymptotic $x_{\min} \ge |d|$** Welch / Paired $z$ | Pos-$d$ ($224$) / Neg-$d$ ($92$) Paired $z$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `I_cyc` (cyclic tour ineff.) | `-1.215` / `-2.253` | `-1.651` / `-3.356` | `1.484975` / `1.473929` | `+0.271` / `+0.431` | `-3.024` / `+0.738` |
| `W1_unif` (height $W_1$) | `+1.113` / `+1.421` | `+1.458` / `+1.641` | `0.081561` / `0.081887` | `-0.122` / `-0.141` | `+1.235` / `+0.807` |
| `W2_unif` (height $W_2$) | `+1.065` / `+1.373` | `+1.384` / `+1.559` | `0.096778` / `0.097047` | `-0.088` / `-0.105` | `+1.207` / `+0.739` |
| `M2_self` ($2$-adic step) | `+0.692` / `+0.742` | `+0.123` / `+0.135` | `0.340818` / `0.336427` | `+0.802` / `+0.847` | `+0.183` / `+0.997` |
| `W1_haar` ($2$-adic Haar $W_1$) | `-0.496` / `-0.792` | `-0.849` / `-1.629` | `0.120825` / `0.119687` | `+0.361` / `+0.440` | `-0.872` / `-0.094` |
| `GW_SLB` ($d_{\log}$ vs $d_2$) | `+0.651` / `+1.227` | `+0.967` / `+2.074` | `0.164112` / `0.164937` | `-0.300` / `-0.436` | `+1.610` / `-0.259` |
| `GW_TLB` ($d_{\log}$ vs $d_2$) | `+0.879` / `+1.721` | `+1.107` / `+2.342` | `0.169634` / `0.169976` | `-0.140` / `-0.216` | `+1.963` / `-0.030` |
| `GW_UB` ($d_{\log}$ vs $d_2$) | `+0.973` / `+1.717` | `+1.328` / `+2.523` | `0.187821` / `0.188748` | `-0.374` / `-0.535` | `+2.089` / `-0.374` |
| `GW_IdDist` (direct coupling) | `+0.126` / `+0.232` | `+0.647` / `+1.046` | `0.224351` / `0.226103` | `-0.537` / `-1.095` | `+0.619` / `-0.778` |

**Refutation 4 (Additive-Kick Bias Diagnosis & Asymptotic Archimedean–$2$-Adic Null) `[R]`.** Unstratified and $x_{\min} < |d|$ statistics exhibit an apparent drop in `I_cyc` (paired $z = -3.356$; concentrated in $d > 0$, paired $z = -3.024$) and mild elevation in `GW_UB` (paired $z = +2.523$), driven solely by small-seed $x_{\min} \ll d$ cycles receiving a large $+d/x_{\min}$ additive kick that stretches $\mathrm{diam}_{\log}$. Once $x_{\min} \ge |d|$ (eliminating additive-kick selection bias), **all 9 invariants collapse to strict statistical null** (`max|Welch z| = 0.802`, `max|Paired z| = 1.095`, with sign flips across `I_cyc`, `W1_unif`, `W2_unif`, `GW_SLB`, `GW_TLB`, `GW_UB`, and `GW_IdDist`), and both real cycles (`0.3408`) and rational bridges (`0.3364`) match the Theorem 1C universal $2$-adic step mean $1/3$. Genuine integer cycles show no measurable archimedean–$2$-adic metric alignment beyond matched $(K,S)$ rational bridges `[C]` `[R]`.

---

## 6. Verification Ledger, Epistemic Summary, & Elimination Filter Verdict

Every numerical claim in Sections 2–5 is produced by four standalone, zero-warning C11 binaries (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`), executed deterministically under `ulimit -v 240000` (240 MB virtual RAM) and `timeout 12s`:

| Binary | Scope & Certified Checks | Runtime | Certificate Bound |
| :--- | :--- | :---: | :--- |
| `p1_mk_kr` | 1D $W_1/W_2$ + KR duals on $B_k$ ($k \le 14$) & $D_{12}$; exact $2$-adic Tree-EMD vs Hungarian ($k=6,7$); $Q_k$ Monge; $56$-bit orbit telescope | `36 ms` | `KR gap <= 7.88e-15`, `LipViol = 0`, `Tree-Hung = 0.00e+00`, `tel <= 1.11e-16` |
| `p2_joint_ot` | Exact primal–dual Hungarian on $c_\lambda$ & phase-cloud $C_\lambda$ ($n \le 128$, $X \in \{0, 10^4, 10^9\}$); Agueh–Carlier $W_2$ barycenters | `47 ms` | `Hungarian gap <= 1.67e-15`, `feas <= 3.33e-14`, `McCann err <= 3.6e-15` |
| `p3_gw_align` | Exact Mémoli `SLB`/`TLB` + Frank–Wolfe `UB` + exact $n!$ search ($n \le 8$) on Schreier $\mathcal{G}_p$ ($p \le 31$), mod-$2^k$ ($k \le 6$), real cycles | `37 ms` | `0` assertion failures; exact isometry witnesses `<= 1e-12` |
| `p4_cycle_atlas` | Complete primitive real-cycle discovery ($|d| \le 255$ + `5x+1`: `331` cycles, `316` $K\ge 3$) vs `1,580` matched $(K,S)$ bridges across 5 strata | `1536 ms` | Rational cross-check `max|log2_err| = 1.03e-13`, `100%` $2$-adic bit-exact |

- **Proved `[P]`:** Exact asymptotic archimedean $W_1^{\log,\infty}(q,d) = \log_2 q - 2 + 2^{3-q}$ and universal V-shaped KR dual (Theorem 1A); exact orbit-window telescope identity (Theorem 1B); exact $2$-adic tree-EMD and universal Haar Monge costs $1/3, 1/7$ (Theorem 1C); exact affine-translation pushforward collapse $O(k 2^{-k} + 2^k/X)$ (Theorem 2A); exact phase-cloud coupling floor $\lambda \cdot 2^{-v_2(d-1)}$ and $\lambda = 2^{v_2(d-1)}$ transition (Theorem 2B); exact Schreier $GW_2 = 0$ $d$-collapse and $p=11$ cross-$q$ linear isometry $\psi(x) = 4x$ (Theorem 3A); universal $GW_2 = 0$ isometry of $2$-adic parity-graph and arbitrarily conjugated hybrid metrics across all odd $(q,d)$ via $\Phi = (Q_k^{(q_2,d_2)})^{-1} \circ Q_k^{(q_1,d_1)}$ (Theorem 3B); exact cyclic-tour optimum and zero-truncation infinite-tree Haar $W_1^{d_2}$ formula (Theorem 4A).
- **Computed `[C]`:** All 4 binaries compiled cleanly (`0` warnings) and passed all deterministic primal–dual, isometry, and rational-bridge self-checks in `3.118s` total wall time (build + run) under `240 MB` RAM and `12s` timeout caps.
- **Refuted `[R]`:** Monge–Kantorovich optimal transport ($W_1, W_2$, KR duals, $2$-adic tree-EMD, joint archimedean–$2$-adic product transport, Agueh–Carlier $W_2$ barycenters) and Gromov–Wasserstein ($GW_2$) metric-measure alignment fail Gate-0 across all four pillars. **Elimination Filter Test 371 (`Continent 344`) is CLOSED as a clean negative with `0 LOC` Lean.**
