# Wave 168B — 340 CONTINENTS MILESTONE: Continents 339–340 (Tests 366–367, Candidate Dossier #136)

**Scope:** Two orthogonal fast-kill continents (`0 LOC` Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), independently replay-verified in exact-arithmetic & residual-certified C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`):

- **Continent 339 (`Test 366`):** *Random Matrix Theory & Quantum Chaos* — GOE vs GUE vs Poisson Level Spacing (Atas `\langle r \rangle`, Brody, Spectral Form Factor), Additive-Fourier Coset Block-Decomposition, Porter–Thomas Quantum Ergodicity vs Local-Moment Scarring, Marchenko–Pastur / BBP Coalescence Spikes, and `6,612` certified eigendecompositions (`\max \text{rel\_res} = 4.72\times 10^{-15}`).
- **MILESTONE Continent 340 (`Test 367`):** *Sidon Sets (`B_2`/`B_3` & Golomb Rulers), Plünnecke–Ruzsa Sumset Doubling & MSTD / Sum–Product, Ruzsa Distance, and Balog–Szemerédi–Gowers (BSG) Additive-Energy Cores* across `339` verified primitive cycles (`\gcd(C,6|d|)=1`), `2,250` orbit windows, `737` Terras sets (`k=4..12`), and backward-tree layers `B_r(x^*)`.

## Cross-Continent Executive Synthesis & Gate-0 Verdict

| Continent | Test | Core Headline Theorems (`[P]` / `[C]`) | Key Refutations (`[R]`) | Gate-0 Filter? |
|---|---|---|---|---|
| **C339** (RMT & Quantum Chaos) | `366` | **Additive-Fourier Coset Block-Decomposition & GUE Symmetry-Breaking Theorem** (`-1 \notin H=\langle 2, q/2\rangle` forces exact Kramers-like `2`-fold degeneracy `f_{\mathrm{deg}}=0.5000` on `10/10` `h=2` graphs & GUE repulsion `\langle r\rangle_{\mathrm{uniq}}=0.5899`, Brody `1.418`); Abelian `p\mid d` cosine collapse (`18/18`, err `8.08\times 10^{-13}`); `15/15` MSB Terras integer-Laplacian collapse; **Local-Moment Scarring Polarity Inversion** (`1.514\times` central / `0.292\times` edge in simple `\mathcal{G}_p` vs `3.390\times` pos-edge / `0.076\times` neg-edge [`44.6\times` asymmetry] in `A_{\mathrm{reg}}`); **BBP Coalescence Rank-Spike Theorem** (`17.12\times`–`33.4\times \lambda_+` on `3x\pm 1`); **Circulant-Hankel DFT & `IPR = 3/2` Theorem** (`1,327` real + bridge matrices, max err `2.84\times 10^{-14}`) | Refutes naive GOE on `4`-regular `A_{\mathrm{reg}}`; **Universal Ramanujan Refutation** (`3x+1` `A_{\mathrm{reg}}` breaks `2\sqrt{3}=3.4641` at `p=251` [`3.4919`] & `p=307` [`3.5179`]); refutes unweighted fixed-point scarring (`err=2.89\times 10^{-15}`); refutes exact `0%` coalescence on `5x+1`/`7x+1`; exposes `+1.7` SD finite-size `\kappa_4=+6` shift above Gaussian `\mathrm{TW}_1` | **NO (`0`)** — unconditioned Wishart/Hankel matches `iid-Geom(1/2)` identically across all `5` maps; `404` real cycles vs `5\times` matched `(K,S)` bridges have `\max |\text{Welch } z| = 1.78` across `24/24` metrics |
| **MILESTONE C340** (Sidon / Plünnecke–Ruzsa / BSG) | `367` | **Automatic 4th-Term `v_2=1` Parity Closure & Linear Quadruple Transport**; **Dyadic-Shift `3`-AP Cascade** (`210` verified; `u(y_0)=2u(x_0)` with `r\ge 2` spawns `2r-1` exact `3`-APs, explaining `100%` of collisions in `3x-139` `L=14` & `3x+233` `L=16`); **2-Adic Freiman-`\infty`-Isomorphism** `\phi_d(x)=dx\bmod 2^k` & exact closed forms for `|V_{k,m}\pm V_{k,m}|, E(V_{k,m})` (`m=1..4`); **Exact Ruzsa Distance Matrix** on `V_{k,1}`–`V_{k,3}` (mod-`8` split `\log(3/2)` vs `\log 2`); **2-Step & 3-Step Cousin-Diamond Families** (`360+450` verified; `\Delta=14|d|,28|d|,\dots` & `2|d|,4|d|,8|d|,\dots` explain all top backward-tree BSG differences & `8.5\times` drop on `5x+1` via `\mathrm{ord}_{25}(2)=20`) | Refutes generic Sidonness of sparse cycles (`49.3%` of `L\ge 4` fail `B_2`, max defect `1463/2775` on `3x+139, L=74`); refutes small-start orbit Sidon separation (`100%` Sidon across all `5` maps at `x_0\ge 10^{15}`); refutes MSTD phases (`0` MSTD across all `339` cycles, `2,250` orbit windows, `737` Terras sets, `R_1..R_8`); refutes backward-tree BSG/sum–product separation | **NO (`0`)** — `2`-adic Freiman-`\infty` isomorphism, `x_0\ge 10^{15}` orbit collapse, and identical backward-tree BSG/sum–product polarity across `3x+1, 3x-1, 3x+5, 3x-5` |

---

# Wave 168B-A — Continent 339 (Elimination Filter Test 366): Random Matrix Theory & Quantum Chaos on Collatz Operators

> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters (`[H]`)**, paired with **7 exact proved spectral / RMT theorems (`[P]`)**, **5 sharp structural refutations (`[R]`)**, and **zero-error double-precision certification (`[C]`)** across **`6,612` symmetric eigendecompositions** (`max ||AV - V\Lambda||_F / ||A||_F = 4.72e-15`, `max ||V^T V - I||_F = 7.24e-14`, all `< 1e-12`): `352` Schreier, Terras, & control matrices in Stage 1, `142` quantum-ergodicity & scarring audits (`6,516` Schreier vertices) in Stage 2, `810` 512-bit Wishart & Hankel matrices in Stage 3, and `5,308` real-cycle & matched-bridge operators (`404` `3x+d` + `3` `5x+1` real cycles, `920` matched $(K,S)$ rational bridges) in Stage 4.

---

## Executive Verdict Table

| ID | Result / Claim | Tag | Quantitative Certification & Scope |
|---|---|---|---|
| **339.1** | **Schreier $d=1 \to d=0 \pmod p$ BGS–Berry–Tabor Phase Transition & Abelian Cosine/SFF Plateau Law** | `[P][C]` | Non-degenerate simple $\mathcal{G}_p(q,1)$ (`18` graphs, $p=61..307$) obeys GOE (`<r>=0.5233`, Brody `0.906`, Kesten–McKay `KS->0.0105`, SFF dip/plat `0.353` vs GOE `0.304`). Setting $p \mid d$ collapses $\mathcal{G}_p(q,0)|_{\mathbb{F}_p^\times}$ to exact cosine eigenvalues `2cos(2\pi k a_2/(p-1)) + 2cos(2\pi k a_{q/2}/(p-1))` (`18/18`, max err `8.08e-13`), $\ge 2h$-fold degeneracy (`f_deg=0.483–0.944`), `<r>_raw=0.0016`, `<r>_uniq=0.4136` (Brody `0.315`), flat complex characters (`IPR=1.0000`), and exact SFF plateau $\bar{K}_\infty = \frac{1}{p-1}\sum m(\mu)^2$ (up to `19.81` vs exact `19.40` on `5x+1, p=251`). |
| **339.2** | **Additive-Fourier Coset Block-Decomposition & GOE/GUE/Multi-Sector Symmetry-Class Trichotomy on $A_{\mathrm{reg}}(q,d)$** | `[P][C][R]` | In the additive Fourier basis of $\mathbb{F}_p$, $A_{\mathrm{reg}}(q,d)$ splits into $k=0$ ($\lambda=4$) plus $h=[\mathbb{F}_p^\times : H]$ decoupled Hermitian blocks ($H=\langle 2, q/2 \rangle$) with Peierls phase $e^{\pm 2\pi i d k/(2p)}$. **Refutes `[R]`** naive GOE universality on $A_{\mathrm{reg}}$: when $-1 \notin H$ ($p\equiv 3\pmod 4$, $(2/p)=(q/p)=+1$), conjugate twins $B_{-C}=\overline{B_C}$ force **exact Kramer-like 2-fold degeneracy** (`f_deg=0.5000`, `10/10` $h=2$ graphs) and **GUE level repulsion** (`<r>_uniq=0.5899`, `Brody=1.418`, SFF dip/plat down to `0.141` vs GOE `0.304`); when $h\ge 2, -1\in H$, $h$ GOE blocks superpose toward Poisson (`0.4218` at $h=3$, `0.3946` at $h=5$). Deleting loops/multi-edges in simple $\mathcal{G}_p$ couples blocks via a rank-6 perturbation, restoring GOE (`f_deg=0`). |
| **339.3** | **Schreier Universal Ramanujan Refutation & MSB Terras Integer-Laplacian Degeneracy Collapse** | `[P][C][R]` | **Refutes `[R]`** universal Ramanujan-ness of $A_{\mathrm{reg}}(3,1)$: $p=251$ (`3.4919`) and $p=307$ (`3.5179`) exceed $2\sqrt{3}=3.4641$ (`16/18` Ramanujan vs `88/100` random 4-regular). On Terras graphs ($k=6..8$, `15/15` maps), MSB cograph Laplacians are 100% integers in $[0, 2^{k-1}]$ (`max_int_err=2.27e-13`), forcing pigeonhole collapse (`f_deg=0.762–0.918`; only `21/255` unique levels on `3x+1, k=8`, `m_max=67`) and picket-fence `<r>_uniq=0.68–1.00`, vs LSB `A` near-Poisson (`0.34–0.53`) and LSB `L` near-GOE (`0.41–0.57`). |
| **339.4** | **Porter–Thomas Quantum Ergodicity, Completeness No-Global-Scarring, & Exact Local Spectral-Moment Polarity Inversion** | `[P][C][R]` | Simple $\mathcal{G}_p(q,1)$ converges to exact GOE Porter–Thomas (`p=307`: `p*IPR=2.950–2.973`, `dH=0.722–0.726` vs $2-\gamma-\ln 2=0.7296$, `PT_KS=0.0030–0.0038`). Exact completeness (`max_err=2.89e-15`) **refutes `[R]`** unweighted global fixed-point scarring; exact local moments $\mu_r(x)=(A^r)_{xx}$ (`max_err=7.51e-14`) drive **`1.514x` central-band excess / `3.5x` edge anti-scarring (`0.292x`)** at $\{x_0,x_1\}$ in simple $\mathcal{G}_p$ ($\mu_2=2$ vs `4`), inverting to **`3.390x` positive-edge scarring vs `0.076x` negative-edge suppression (`44.6x` asymmetry)** in $A_{\mathrm{reg}}$ ($\mu_1=+2, \mu_2=6$). |
| **339.5** | **Marchenko–Pastur Bulk, $\kappa_4=+6$ $\mathrm{TW}_1$ Shift, BBP Coalescence Transition, & BDJ Hankel Law** | `[P][C][R]` | Unconditioned 512-bit seeds (`50` ensembles, $100\times 200$) match `iid-Geom(1/2)` in MP bulk (`Pooled_KS=0.0122–0.0140` vs `0.0133`), GOE `<r>=0.525–0.534`, and finite-size $\kappa_4=+6$ positive $\mathrm{TW}_1$ shift (`+0.50..+0.74` vs Gaussian `-1.10`, **refuting `[R]`** naive Gaussian edge fit). On 512-bit consecutive odd seeds (0% cycle hits), `3x+1`/`3x-1` coalesce `46.2%`/`47.8%` of pairs, shattering MP (`KS=0.70`, `lam1=49.90 = 17.12x` $\lambda_+$, peak `97.29 = 33.4x`), whereas `5x+1`/`7x+1` drop `220x–920x` to sparse equal-$(k,S)$ merges (`0.21%`/`0.05%`, **refuting `[R]`** exact 0% coalescence; `lam1/l+=1.43x`/`1.18x`). Hankel matrices match BDJ ($\mu_2=1, \mu_4=2, \mu_6=11/2$, `<r>=0.50–0.52`). |
| **339.6** | **Circulant-Hankel DFT & IPR=3/2 Law & `404+3` Real-Cycle RMT Atlas (Gate-0 Seal)** | `[P][C][H]` | Across all `407` real cycles + `920` matched $(K,S)$ bridges (`1,327` matrices), $H_{\mathrm{circ}}$ matches exact DFT eigenvalues $\pm|\hat{h}(k)|$ (`max_err=2.84e-14`) and exact non-quarter mode `K*IPR=3/2` (`max_err=4.48e-12`). Across all `184` real cycles ($K\ge 12$) vs `920` matched bridges on `G_inv, G_oct, G_cyc+oct, H_circ`, **`max |Welch z| = 1.78`** across `24/24` metrics (`0` Gate-0 filters). |

---

## Stage 1 — BGS (GOE) vs Berry–Tabor (Poisson) Phase Transition, Fourier GUE Splitting, SFF, & Terras Spectra

### 1.1 Solver Calibration & Synthetic RMT Controls

All four stages use a self-verifying double-precision Householder tridiagonalization (`tred2`) + Wilkinson-shifted implicit QL (`tql2`) eigensolver asserting $\|A V - V \Lambda\|_F / \max(1, \|A\|_F) < 10^{-12}$ and $\|V^T V - I\|_F < 10^{-12}$ on every matrix (`352` matrices in Stage 1: max residual `4.72e-15`, max orthogonality error `7.24e-14`). Consecutive level-spacing ratios $\langle r \rangle = \mathbb{E}[\min(s_i,s_{i+1})/\max(s_i,s_{i+1})]$ are evaluated on the central bulk 80% both raw ($\langle r \rangle_{\mathrm{raw}}$) and after clustering degeneracies at $\epsilon = 10^{-8}$ ($\langle r \rangle_{\mathrm{uniq}}$, reporting degeneracy fraction $f_{\mathrm{deg}} = 1 - N_{\mathrm{uniq}}/N$). Unfolding for 4-regular graphs uses the exact closed-form Kesten–McKay CDF on $[-2\sqrt{3}, 2\sqrt{3}]$,
$$F_{\mathrm{KM}}(x) = \frac{1}{2} + \frac{2}{\pi}\arcsin\!\left(\frac{x}{2\sqrt{3}}\right) - \frac{1}{\pi}\arctan\!\left(\frac{x}{2\sqrt{12 - x^2}}\right), \qquad F'_{\mathrm{KM}}(x) = \frac{2}{\pi}\frac{\sqrt{12 - x^2}}{16 - x^2}.$$
The Spectral Form Factor $K(\tau) = \frac{1}{M}|\sum_{j=1}^M e^{i \tau \tilde{\lambda}_j}|^2$ (mean spacing `1`, Heisenberg time $\tau_H = 2\pi$) is window-averaged over dip $[0.08, 0.25]\tau_H$, ramp $[0.15, 0.65]\tau_H$, and plateau $[1.5, 3.0]\tau_H$.

**Table 1.1 — Synthetic Control Calibration (`100` realizations each):**

| Ensemble | $N$ | $\langle r \rangle$ (Theory) | Brody $\beta$ | Bulk KS | $\bar{\lambda}_2$ / Ram | SFF dip | SFF ramp | SFF plat | dip/plat |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **GOE** | `150` | `0.5329 ± 0.0259` (`0.5307`) | `0.985` (`1.00`) | `0.0166` (SC) | — | `0.299` | `0.546` | `0.984` | `0.304` |
| **Poisson** | `150` | `0.3919 ± 0.0298` (`0.3863`) | `0.046` (`0.00`) | — | — | `1.004` | `0.978` | `1.004` | `1.000` |
| **Rand 4-Reg** | `200` | `0.5296 ± 0.0270` (`0.5307`) | `0.960` (`1.00`) | `0.0156` (KM) | `3.4025` (`88/100`) | `0.291` | `0.552` | `0.981` | `0.296` |

### 1.2 Exact $d=1 \to d=0 \pmod p$ Phase Transition & Additive-Fourier GUE Theorem

First, affine scaling $x \mapsto d x \pmod p$ certifies $\mathcal{G}_p(3, 1) \cong \mathcal{G}_p(3, -1) \cong \mathcal{G}_p(3, 5)$ across all 6 primes (`12/12` pairs, max $|\Delta \lambda| = 2.44 \times 10^{-14}$).

**Theorem 1.1 (Abelian $d \equiv 0 \pmod p$ Cosine Spectrum, $2h$-Degeneracy, & SFF Plateau) `[P]`.** *When $p \mid d$ and $p \nmid 2q(q-1)(q-2)(q+2)(q-4)$, $\mathcal{G}_p(q,0)|_{\mathbb{F}_p^\times}$ is a simple 4-regular Cayley graph of $\mathbb{F}_p^\times$ generated by $\{2^{\pm 1}, (q/2)^{\pm 1}\}$ with $h = [\mathbb{F}_p^\times : H]$ connected components ($H = \langle 2, q/2 \rangle$). Fixing a primitive root $g \pmod p$ with $2^{-1} \equiv g^{a_2}$ and $q/2 \equiv g^{a_{q/2}}$, its exact eigenvalues are $\lambda_k = 2\cos(\frac{2\pi k a_2}{p-1}) + 2\cos(\frac{2\pi k a_{q/2}}{p-1})$ ($0 \le k < p-1$) with flat character eigenvectors $|\chi_k(x)| = (p-1)^{-1/2}$. Inversion symmetry $\lambda_k = \lambda_{p-1-k}$ plus $h$-fold coset replication forces generic multiplicity $\ge 2h$, collapsing $\langle r \rangle_{\mathrm{raw}} \to 0$, shifting unique levels to Berry–Tabor Poisson, and elevating the late-time SFF plateau to $\bar{K}_\infty = \frac{1}{p-1}\sum_\mu m(\mu)^2 \ge 2h$.*

**Theorem 1.2 (Additive-Fourier Coset Decomposition & GOE/GUE/Multi-Sector Trichotomy) `[P]`.** *On $\mathbb{C}^{\mathbb{F}_p}$ with additive Fourier basis $e_k(x) = p^{-1/2} e^{2\pi i k x/p}$, $P_{T_0} e_k = e_{k/2}$ and $P_{T_1} e_k = e^{2\pi i d k/(2p)} e_{qk/2}$. Hence the 4-regular operator $A_{\mathrm{reg}}(q, d) = P_{T_0} + P_{T_0}^T + P_{T_1} + P_{T_1}^T$ is block-diagonal across $k = 0$ ($\lambda = 4$) and the $h = [\mathbb{F}_p^\times : H]$ cosets $C \in \mathbb{F}_p^\times / H$, with Hermitian block entries $(B_C)_{k,\ell} = \delta_{\ell, k/2} + \delta_{\ell, 2k} + e^{2\pi i d k/(2p)}\delta_{\ell, qk/2} + e^{-2\pi i d\ell/(2p)}\delta_{\ell, 2k/q}$. Because complex conjugation maps $C \mapsto -C$ ($B_{-C} = \overline{B_C}$):*
1. ***$h = 1$ ($-1 \in H$):*** *single self-conjugate block $\implies$ GOE ($\beta = 1$, $\langle r \rangle \approx 0.5307$).*
2. ***$-1 \notin H$ (iff $p \equiv 3 \pmod 4$ and $\left(\frac{2}{p}\right) = \left(\frac{q}{p}\right) = +1$, forcing $2 \mid h$ and $|H|$ odd):*** *disjoint conjugate pairs $\{C, -C\}$ produce exact 2-fold Kramer-like degeneracy ($f_{\mathrm{deg}} = 0.5000$ when $h=2$) and break time-reversal symmetry inside each magnetic block $B_C$, driving unique levels to **GUE** ($\beta = 2$, $\langle r \rangle \approx 0.5996$).*
3. ***$h \ge 2$ with $-1 \in H$:*** *$h$ independent self-conjugate GOE blocks superpose, driving pooled $\langle r \rangle$ toward Poisson as $h$ increases.*
*Removing the 2 self-loops and 2 double edges to form simple $\mathcal{G}_p(q,1)$ introduces a rank-6 vertex-space perturbation coupling all $h$ Fourier cosets, lifting every degeneracy ($f_{\mathrm{deg}} = 0$) and restoring GOE.*

**Table 1.2 — Schreier Phase Transition ($p \in \{61, 101, 151, 199, 251, 307\}$, `18` graphs per regime):**

| Map / $p$ | Simple $\langle r \rangle$ | Simple $\beta$ | Simple KM KS | $A_{\mathrm{reg}}$ $\langle r \rangle_u$ ($f_{\mathrm{deg}}$) | $A_{\mathrm{reg}}$ $\max|\lambda_{\mathrm{nt}}|$ | Abelian $h$ | Abelian $f_{\mathrm{deg}}$ | Abelian $\langle r \rangle_{\mathrm{raw}} / \langle r \rangle_u$ | Abelian SFF plat ($\bar{K}_\infty$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1, 61` | `0.5274` | `0.849` | `0.0574` | `0.5572` (`0.00`) | `3.3279` (Ram) | `1` | `0.517` | `0.000 / 0.343` | `2.48` (`2.37`) |
| `3x+1, 101` | `0.5708` | `1.030` | `0.0311` | `0.4312` (`0.00`) | `3.3638` (Ram) | `1` | `0.550` | `0.003 / 0.417` | `2.30` (`2.46`) |
| `3x+1, 151` | `0.4895` | `0.970` | `0.0213` | `0.5139` (`0.00`) | `3.4164` (Ram) | `1` | `0.500` | `0.000 / 0.368` | `2.08` (`2.01`) |
| `3x+1, 199` | `0.5441` | `1.187` | `0.0165` | `0.5380` (`0.00`) | `3.4348` (Ram) | `1` | `0.495` | `0.002 / 0.417` | `1.79` (`1.99`) |
| `3x+1, 251` | `0.5439` | `1.087` | `0.0124` | `0.5574` (`0.00`) | **`3.4919` (NO)** | `1` | `0.496` | `0.000 / 0.316` | `2.03` (`1.99`) |
| `3x+1, 307` | `0.5161` | `0.756` | `0.0129` | **`0.4218`** (`0.00`) | **`3.5179` (NO)** | **`3`** | `0.833` | `0.000 / 0.346` | `5.88` (`6.06`) |
| `5x+1, 151` | `0.4858` | `0.630` | `0.0201` | **`0.5764` (`0.50`)** | `3.3852` (Ram) | **`2`** | `0.760` | `0.000 / 0.423` | `4.27` (`4.40`) |
| `5x+1, 199` | `0.4788` | `0.657` | `0.0173` | **`0.6411` (`0.50`)** | `3.4120` (Ram) | **`2`** | `0.748` | `0.000 / 0.391` | `3.90` (`3.98`) |
| `5x+1, 251` | `0.5239` | `0.936` | `0.0171` | **`0.3946`** (`0.00`) | `3.4469` (Ram) | **`5`** | `0.944` | `0.000 / 0.522` | **`19.81` (`19.40`)** |
| `5x+1, 307` | `0.5205` | `0.954` | `0.0105` | `0.5307` (`0.00`) | `3.4327` (Ram) | `1` | `0.497` | `0.002 / 0.389` | `1.89` (`1.99`) |
| `7x+1, 199` | `0.5148` | `0.766` | `0.0163` | **`0.6131` (`0.50`)** | `3.3931` (Ram) | **`2`** | `0.748` | `0.000 / 0.452` | `4.07` (`3.98`) |
| `7x+1, 307` | `0.5098` | `0.826` | `0.0135` | `0.5441` (`0.00`) | `3.4278` (Ram) | `1` | `0.497` | `0.000 / 0.377` | `1.94` (`1.99`) |
| **18-Graph Mean** | **`0.5233`** | **`0.906`** | **`0.0248`** | **`0.5369`** (`16/18` Ram) | `3.407` | — | **`0.589`** | **`0.0016 / 0.4136`** | exact match |

*Refutation `[R]` (Universal Ramanujan):* `3x+1` $A_{\mathrm{reg}}$ violates $2\sqrt{3} = 3.4641$ at $p = 251$ (`3.4919`) and $p = 307$ (`3.5179`) (`16/18` Ramanujan overall, mirroring random 4-regular graphs `88/100`).

**Table 1.3 — Direct GUE Verification of Theorem 1.2 on $h = 2, -1 \notin H$ Primes (`10/10` exact `f_deg = 0.5000, m_max = 2`):**

| Map / $p$ | $|H|$ (odd) | $A_{\mathrm{reg}}$ $\langle r \rangle_u$ (`GUE=0.600`) | $A_{\mathrm{reg}}$ Brody (`GUE=2`) | $A_{\mathrm{reg}}$ SFF dip/plat | Simple $\langle r \rangle$ (`GOE=0.531`) |
|---|---:|---:|---:|---:|---:|
| `3x+1, 239` | `119` | **`0.6057`** | `1.772` | `0.164` | `0.4943` |
| `3x+1, 311` | `155` | **`0.6081`** | `1.564` | `0.228` | `0.4981` |
| `5x+1, 151` | `75` | `0.5764` | `1.165` | `0.470` | `0.4858` |
| `5x+1, 199` | `99` | **`0.6411`** | `1.526` | `0.278` | `0.4788` |
| `5x+1, 239` | `119` | `0.5818` | `1.576` | `0.141` | `0.4690` |
| `5x+1, 271` | `135` | **`0.6046`** | `1.702` | `0.142` | `0.5028` |
| `5x+1, 311` | `155` | **`0.6020`** | `1.408` | `0.259` | `0.5056` |
| `7x+1, 199` | `99` | **`0.6131`** | `1.440` | `0.253` | `0.5148` |
| `7x+1, 271` | `135` | `0.5789` | `1.376` | `0.244` | `0.5102` |
| `7x+1, 311` | `155` | `0.4874` | `0.654` | `0.631` | `0.4942` |
| **Mean (`10` graphs)** | — | **`0.5899`** (`9/10` $\ge 0.576$) | **`1.418`** | **`0.281`** | **`0.4954`** |

*(The slight dip of Simple $\langle r \rangle = 0.4954$ below `0.5307` on $h=2$ primes reflects weak rank-6 avoided crossings lifting the exact Kramer doublets.)*

### 1.3 Terras Inversion Graphs: LSB Sub-GOE vs MSB Integer-Laplacian Degeneracy Collapse

**Theorem 1.3 (MSB Terras Integer-Laplacian Pigeonhole Collapse) `[P]`.** *Every bit-conjugated MSB Terras inversion graph $G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})$ is a $P_4$-free cograph decomposing into $k$ disjoint dyadic shells $S_r$ ($|S_r| = 2^r$). Hence $\operatorname{spec}_L(G_{\mathrm{inv}}(\widetilde{Q}_k)) \subset \{0, 1, \dots, 2^{k-1}\} \subset \mathbb{Z}$, forcing degeneracy fraction $f_{\mathrm{deg}} \ge 1 - \frac{2^{k-1}+1}{2^k - 1} \to \frac{1}{2}$ and integer picket-fence spacings on the distinct eigenvalues.*

**Table 1.4 — Terras Inversion Graphs ($k=6,7,8$; `15/15` MSB Laplacians integer to `2.27e-13`, `0` range violations):**

| Map ($k=8, n=255$) | LSB-A $\langle r \rangle_u$ ($\beta, f_{\mathrm{deg}}$) | LSB-L $\langle r \rangle_u$ ($\beta, f_{\mathrm{deg}}$) | MSB-A $\langle r \rangle_u$ ($f_{\mathrm{deg}}, m_{\max}$) | MSB-L $f_{\mathrm{deg}}$ ($m_{\max}$, $N_{\mathrm{uniq}}$) | MSB-L $\langle r \rangle_u$ (picket) |
|---|---:|---:|---:|---:|---:|
| `3x+1` | `0.4582` (`0.149, 0.035`) | `0.5130` (`0.151, 0.016`) | `0.2960` (`0.761, 111`) | **`0.918`** (`67, 21`) | `0.7667` |
| `3x-1` | `0.4468` (`0.081, 0.031`) | `0.5130` (`0.154, 0.012`) | `0.3417` (`0.682, 103`) | **`0.839`** (`21, 41`) | `0.6815` |
| `3x+5` | `0.4700` (`0.175, 0.004`) | `0.5198` (`0.246, 0.000`) | `0.3605` (`0.718, 83`) | **`0.890`** (`27, 28`) | `0.8636` |
| `5x+1` | `0.3381` (`0.000, 0.000`) | `0.4915` (`0.247, 0.000`) | `0.3320` (`0.694, 75`) | **`0.867`** (`22, 34`) | `0.7837` |
| `7x+1` | `0.4346` (`0.156, 0.004`) | `0.4979` (`0.524, 0.000`) | `0.3154` (`0.733, 103`) | **`0.898`** (`55, 26`) | `0.8750` |

*(At $k=6,7$, identical separation holds: MSB-L `f_deg = 0.762–0.898` with only `8–25` distinct integer levels, while LSB-A stays sub-GOE `0.26–0.53` and LSB-L tracks GOE `0.41–0.57`.)*

---

## Stage 2 — Porter–Thomas Quantum Ergodicity & Exact Local-Moment Fixed-Point Scarring

### 2.1 Porter–Thomas Quantum Ergodicity on $\mathcal{G}_p(q, 1)$ vs Abelian $\mathcal{G}_p(3, 0)$

**Theorem 2.1 (Finite-$N$ Porter–Thomas Moments) `[P]`.** *For a Haar-random unit eigenvector $\psi \in S^{N-1}$ ($y_i = N \psi_i^2 \to \chi^2_1$), $\mathbb{E}[N \sum_i \psi_i^4] = \frac{3N}{N+2} \to 3$, and the Shannon entropy deficit is $\mathbb{E}[\ln N - H(\psi^2)] = \ln N + \psi(3/2) - \psi(N/2 + 1) \to 2 - \gamma - \ln 2 = 0.72963715\ldots$, with $\chi^2_1$ CDF $F_{\mathrm{PT}}(y) = \operatorname{erf}(\sqrt{y/2})$.*

**Table 2.1 — Bulk 80% Quantum Ergodicity (`142` certified eigendecompositions, max res `4.64e-15`):**

| Family / Graph | $p \cdot \mathrm{IPR}$ | $\max(p \cdot \mathrm{IPR})$ | $\Delta H = \ln p - H$ | $\max \sqrt{p}\|\psi\|_\infty$ (ratio to $\sqrt{2\ln p}$) | PT $\chi^2_1$ KS |
|---|---:|---:|---:|---:|---:|
| **GOE Control ($N=150, 50\times$)** | `2.9602` (`2.9605`) | — | `0.7225` (`0.7230`) | `4.046` (`1.278`) | `0.0067` |
| **Rand 4-Reg ($N=251, 25\times$)** | `2.9328` | `4.28` | `0.7178` | `4.243` (`1.276`) | `0.0052` |
| **Simple `3x+1`, $p=61 \to 307$** | `2.759 -> 2.959` | `4.53 -> 3.93` | `0.6886 -> 0.7219` | `3.352(1.17) -> 4.475(1.32)` | `0.0247 -> 0.0036` |
| **Simple `5x+1`, $p=307$** | `2.950` | `4.36` | `0.7217` | `4.334` (`1.281`) | `0.0038` |
| **Simple `7x+1`, $p=307$** | `2.973` | `4.22` | `0.7261` | `4.109` (`1.214`) | `0.0030` |
| **Simple Mean (`18` graphs)** | **`2.8863`** | `4.47` | **`0.7090`** | (`1.249`) | **`0.0101`** |
| **4-Reg $A_{\mathrm{reg}}$ Mean (`18` graphs)** | **`2.9090`** | — | **`0.7146`** | — | **`0.0082`** |
| **Abelian `3x+0`, $p=251$ (Real / Complex)** | `1.5000` / **`1.0000`** | — | `0.3069` / **`0.0000`** | `1.414` / **`1.000`** | `0.1974` / — |

*(On $h=1$ Abelian primes such as $p=199, 251$, the real cosine/sine eigenbasis hits exact $n\cdot\mathrm{IPR} = 3/2 = 1.5000$, $\Delta H = 1 - \ln 2 = 0.30685$, and $\max\sqrt{n}\|\psi\|_\infty = \sqrt{2} = 1.414$, while complex characters $\chi_k$ satisfy $A\chi_k = \lambda_k \chi_k$ to `<= 1.2e-12` with exact `IPR = 1.0000, dH = 0.0000`; at $p=307$ ($h=3$), component degeneracy lifts the real solver basis to `2.730`, `PT_KS = 0.0898`.)*

### 2.2 Completeness No-Global-Scarring & Exact Local-Moment Scarring Polarity Inversion

**Theorem 2.2 (Exact Local Spectral-Moment Scarring Dichotomy) `[P]`+`[R]`.** *By orthogonality $V V^T = I$, $\sum_{j=1}^p |\psi_j(x)|^2 \equiv 1$ for every $x \in \mathbb{F}_p$ (`max_err = 2.89e-15` across `6,516` vertices), **refuting `[R]`** any unweighted global mean-mass scarring at fixed points $x_0 = 0, x_1 = -d/(q-2)$. However, the local spectral moments $\mu_r(x) = \sum_{j=1}^p \lambda_j^r |\psi_j(x)|^2 = (A^r)_{xx}$ (`max_err`: $\mu_1: 7.11\times 10^{-15}$, $\mu_2: 2.31\times 10^{-14}$, $\mu_3: 7.51\times 10^{-14}$) force sharp opposite energy-window localization:*
- ***Simple $\mathcal{G}_p(q, 1)$:*** *$\mu_1(x_0) = 0, \mu_2(x_0) = 2$ (degree-3 merged: $\mu_2 = 3$; bulk: $\mu_2 = 4$). Cutting spectral variance in half forces central-band concentration and strong spectral-edge anti-scarring at $\{x_0, x_1\}$.*
- ***4-Regular $A_{\mathrm{reg}}(q, 1)$:*** *weight-2 self-loops set $\mu_1(x_0) = +2, \mu_2(x_0) = 6$ (vs bulk $\mu_1 = 0, \mu_2 = 4$), inverting polarity into severe **positive-edge scarring** and near-total **negative-edge exclusion**.*

**Table 2.2 — Energy-Resolved LDOS ($\mathbb{E}_{j \in W}[p|\psi_j(x)|^2]$) & Vertex-IPR ($p\sum_j |\psi_j(x)|^4$) Across `18 + 18` Schreier Graphs:**

| Operator / Vertex Class | Exact $(\mu_1, \mu_2)$ | Central ($|\lambda|\le\sqrt{3}$) | All Edges ($|\lambda|\ge 2.5$) | Pos Edge ($\lambda\ge 2.5$) | Neg Edge ($\lambda\le -2.5$) | Vertex-IPR |
|---|---|---:|---:|---:|---:|---:|
| **Simple $\mathcal{G}_p$ — Fixed Pts $\{x_0, x_1\}$** | `(0, 2)` | **`1.514`** | **`0.292`** (`-3.5x`) | — | — | **`3.898`** (`1.39x`) |
| **Simple $\mathcal{G}_p$ — Deg-3 Merged** | `(0, 3)` | `1.187` | `0.560` | — | — | `3.109` |
| **Simple $\mathcal{G}_p$ — Bulk Triangle Vertices** | `(0, 4)` ($\mu_3 \ge 2$) | `0.993` | `1.011` | — | — | `3.090` |
| **Simple $\mathcal{G}_p$ — Generic Bulk** | `(0, 4)` | `0.986` | `1.026` | — | — | `2.805` |
| **4-Reg $A_{\mathrm{reg}}$ — Fixed Pts $\{x_0, x_1\}$** | `(+2, 6)` | **`0.573`** | **`1.731`** | **`3.390`** | **`0.076`** (**`44.6x` ratio**) | **`6.101`** (`2.15x`) |
| **4-Reg $A_{\mathrm{reg}}$ — Generic Bulk** | `(0, 4)` | `1.020` | `0.966` | — | — | `2.843` |

---

## Stage 3 — Marchenko–Pastur Bulk, $\mathrm{TW}_1$ Kurtosis Shift, BBP Coalescence Spikes, & BDJ Hankel Matrices

### 3.1 Unconditioned 512-Bit Seeds: MP Universality & Non-Gaussian $\kappa_4 = +6$ $\mathrm{TW}_1$ Shift

Using exact 1024-bit arithmetic on `512`-bit odd seeds (`0` overflows, `810` certified $100\times 100$ eigendecompositions, max residual `2.84e-15`), we form Wishart matrices $W = \frac{1}{N} X X^T$ ($M = 100, N = 200, \gamma = 1/2$, MP support $[\lambda_-, \lambda_+] = [0.08579, 2.91421]$, Johnstone centering $\mu_{\mathrm{TW}} = 2.90391, \sigma_{\mathrm{TW}} = 0.06689$) from standardized $v_2$-increments $(a_t - 2)/\sqrt{2}$ and Syracuse log-increments across `50` ensembles per process.

**Table 3.1 — Unconditioned 512-Bit Wishart Ensemble (`50` runs $\times$ $100 \times 200$):**

| Process | Mean MP KS | Pooled KS (`5,000` ev) | $\bar{\lambda}_{\max}$ (`2.9142`) | $\mathrm{TW}_1$ mean (`-1.207`) | $\mathrm{TW}_1$ std (`1.268`) | Bulk $\langle r \rangle$ | $\bar{\lambda}_{\min}$ (`0.0858`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1` ($v_2$)** | `0.0319` | `0.0128` | `2.9535` | `+0.7417` | `2.1268` | `0.5343` | `0.0880` |
| **`3x-1` ($v_2$)** | `0.0314` | `0.0131` | `2.9434` | `+0.5900` | `1.6069` | `0.5310` | `0.0886` |
| **`3x+5` ($v_2$)** | `0.0319` | `0.0122` | `2.9521` | `+0.7199` | `1.5353` | `0.5300` | `0.0904` |
| **`5x+1` ($v_2$)** | `0.0315` | `0.0140` | `2.9458` | `+0.6266` | `2.0138` | `0.5339` | `0.0892` |
| **`7x+1` ($v_2$)** | `0.0320` | `0.0138` | `2.9501` | `+0.6900` | `2.0028` | `0.5252` | `0.0910` |
| **`3x+1` (log-inc)** | `0.0310` | `0.0129` | `2.9515` | `+0.7120` | `1.4191` | `0.5318` | `0.0903` |
| **`iid-Geom(1/2)`** | `0.0316` | `0.0133` | `2.9372` | `+0.4978` | `1.8219` | `0.5408` | `0.0882` |
| **`iid-N(0,1)`** | `0.0234` | `0.0049` | `2.8305` | **`-1.0968`** | **`1.1604`** | `0.5318` | `0.0927` |

*Refutation `[R]` (Finite-Size $\mathrm{TW}_1$ Kurtosis Shift):* Every Collatz map matches `iid-Geom(1/2)` across bulk MP KS (`0.0122–0.0140` vs `0.0133`), GOE bulk `<r>` (`0.525–0.534`), and edge statistics — yet BOTH sit `+1.7` SD above Gaussian $\mathrm{TW}_1$ (`+0.50..+0.74` vs `-1.10`) strictly because $\mathrm{Geom}(1/2)$ carries excess kurtosis $\kappa_4 = \mathbb{E}[\tilde{a}^4] - 3 = +6$ (producing finite-$N$ diagonal/row-norm outliers at $N = 200$).

### 3.2 Consecutive Odd Seed-Space BBP Coalescence Phase Transition

**Theorem 3.1 (BBP Coalescence Rank-Spike Law) `[P]`.** *If a cluster of $c \ge 2$ consecutive odd seeds coalesces into a shared orbit with mean post-merge fraction $\rho = 1 - \bar{t}_{\mathrm{merge}}/N$, the seed-space population covariance acquires a rank-1 outlier of strength $\theta = (c-1)\rho$. By Baik–Ben Arous–Péché, an isolated eigenvalue detaches above $\lambda_+ = (1+\sqrt{\gamma})^2$ whenever $\theta > \sqrt{\gamma}$ (`0.7071` at $\gamma=1/2$, triggered by even a single pair merging before $t = 58$), at asymptotic location $\lambda_{\mathrm{BBP}} = (1 + \theta)(1 + \gamma/\theta)$.*

**Table 3.2 — Consecutive Odd Seeds (`B1`: small $x_0=100001+2m$; `B2`: 512-bit $x_0 = S_0 + 2m$, 10 windows, 0% cycle hits):**

| Map | Regime | Distinct End | Coal. Pairs | Spikes ($>\lambda_+$) | $\lambda_1$ (max) | $\lambda_1 / \lambda_+$ | MP KS | $\operatorname{Tr}(W)/M$ | BBP Pred |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1` ($v_2$/log)** | `B1` (`100k`) | `1/100` | `100.00%` | `1` / `2` | `4.12` / `8.02` | `1.41x` / `2.75x` | `0.730` | **`0.202`** / `0.270` | (absorbed) |
| **`3x-1` ($v_2$)** | `B1` (`100k`) | `6/100` | `33.09%` | `3` | **`19.26`** | **`6.61x`** | `0.699` | `0.485` | (cycles) |
| **`3x+5` ($v_2$)** | `B1` (`100k`) | `8/100` | `17.11%` | `3` | **`12.25`** | **`4.20x`** | `0.658` | `0.488` | (cycles) |
| **`5x+1` ($v_2$)** | `B1` (`100k`) | `93/100` | `0.16%` | `2` | `4.24` | `1.45x` | `0.073` | `0.984` | — |
| **`7x+1` ($v_2$)** | `B1` (`100k`) | `98/100` | `0.06%` | `1` | `4.72` | `1.62x` | `0.039` | `1.020` | — |
| **`3x+1`** | `B2` (512b) | **`4.4/100`** | **`46.21%`** | `5.1` | **`49.90` (`97.29`)** | **`17.12x` (`33.4x`)** | **`0.7017`** | `1.082` | `39.18` |
| **`3x-1`** | `B2` (512b) | **`4.9/100`** | **`47.81%`** | `5.1` | **`42.63` (`68.29`)** | **`14.63x` (`23.4x`)** | **`0.6954`** | `0.939` | `45.08` |
| **`3x+5`** | `B2` (512b) | `17.2/100` | `8.54%` | `10.8` | `14.48` (`18.78`) | `4.97x` | `0.5675` | `1.025` | `12.62` |
| **`5x+1`** | `B2` (512b) | **`91.1/100`** | **`0.21%`** | `3.7` | `4.16` (`4.90`) | `1.43x` | `0.0773` | `1.015` | `3.55` |
| **`7x+1`** | `B2` (512b) | **`97.7/100`** | **`0.05%`** | `1.4` | `3.45` (`4.49`) | `1.18x` | `0.0399` | `1.002` | `3.07` |

*Key insights (`[C]`+`[R]`):* (i) In `B1`, `3x+1` absorbs all `100` seeds into the trivial `1->1` cycle ($a_t=2 \Rightarrow X_{i,t}=0$), crushing $\operatorname{Tr}(W)/M$ by `80%` to `0.202`, whereas `3x-1` and `3x+5` absorb into nontrivial cycles (`K=2,7`, etc.) with non-zero $X_{i,t}$, exploding $\lambda_1$ to `19.26` (`6.61x`). (ii) In `B2` (pure finite-time coalescence, 0% cycle absorption), contractive `3x+1` and `3x-1` shatter Marchenko–Pastur (`KS=0.70`, `lam1 = 17.12x` $\lambda_+$, peaking at `97.29 = 33.4x`), cleanly tracked by Theorem 3.1. (iii) **Refutation `[R]`:** Expansive `5x+1` and `7x+1` do NOT have strictly zero coalescence — rare short-step equal-$(k, S)$ valuation-permutation collisions merge `0.21%` and `0.05%` of pairs (a `220x–920x` collapse below `3x+1`, leaving MP bulk intact at `KS = 0.040–0.077`).

### 3.3 Collatz Random Hankel Matrices & Exact BDJ 6th-Moment Crossing Volume

**Theorem 3.2 (BDJ Random Hankel Moments) `[P]`.** *For $H_{ij} = M^{-1/2}\xi_{i+j}$ with i.i.d. mean-0 unit-variance $\xi_t$, $s_1 - s_2 + \dots - s_{2m} = 0$ restricts asymptotically surviving pair-partitions to odd-even matchings, giving $\mu_2 = 1$, $\mu_4 = 2$, and $\mu_6 = C_3 + 2\int_0^1 (1-u)^3 du = 5 + \frac{1}{2} = \mathbf{11/2 = 5.5}$ (the sole crossing odd-even pairing $(1,4)(2,5)(3,6)$ adds volume $1/2$ above Wigner semicircle's $C_3 = 5$).*

**Table 3.3 — $100 \times 100$ Collatz Random Hankel Spectra (`50` 512-bit seeds/process vs BDJ controls):**

| Process | $\mu_2$ (`1.000`) | $\mu_4$ (`2.000`) | $\mu_6$ (`5.500`) | $\|H\|_2$ | $\langle r \rangle_{\mathrm{uniq}}$ | Brody $\beta$ |
|---|---:|---:|---:|---:|---:|---:|
| **`3x+1` / `3x-1` / `3x+5`** | `0.981 / 1.007 / 0.954` | `2.041 / 2.112 / 1.876` | `6.14 / 6.33 / 5.36` | `2.08 / 2.05 / 2.00` | `0.497 / 0.508 / 0.516` | `0.566 / 0.562 / 0.594` |
| **`5x+1` / `7x+1`** | `1.051 / 0.981` | `2.254 / 1.982` | `6.78 / 5.57` | `2.08 / 2.04` | `0.507 / 0.500` | `0.562 / 0.546` |
| **`BDJ-Geom(1/2)`** | `1.017` | `2.158` | `6.58` | `2.08` | `0.508` | `0.595` |
| **`BDJ-N(0,1)`** | `0.986` | `1.951` | `5.34` | `2.04` | `0.506` | `0.553` |

*(Every Collatz map reproduces BDJ `iid-Geom(1/2)` finite-$M$ kurtosis-shifted moments and intermediate semi-GOE repulsion `<r> ~ 0.507, Brody ~ 0.57`.)*

---

## Stage 4 — Complete `404+3` Real-Cycle RMT Level-Spacing, IPR, & Circulant-Hankel Atlas

The canonical primitive census (`|d| <= 299` odd, $3 \nmid d$, $x_0 \le 200{,}000$, $K \ge 2$) yields **`404` `3x+d` real cycles** (`311` $d>0$, `93` $d<0$, `5,943` odd elements, `max K = 89`, **`184` with $K \ge 12$**) $+$ **`3` `5x+1` cycles** (`x_0 = 1, 13, 17`, `8` elements) $=$ **`407` real cycles**, benchmarked against **`920` (`5x`) matched $(K, S)$ rational cycle bridges** (`5,308` certified eigendecompositions, max residual `3.25e-15`, max orthogonality error `2.16e-14`).

**Theorem 4.1 (Circulant-Hankel Valuation DFT Spectrum & Exact IPR = 3/2 Law) `[P]`+`[C]`.** *For every primitive cycle ($K \ge 2$, non-constant valuations $s_a > 0$), the standardized circulant-Hankel valuation matrix $H_{ij} = h_{(i+j)\bmod K}$ ($h_t = (a_t - \bar{a})/(s_a \sqrt{K})$) factors as $H = J_{\mathrm{flip}} C$, preserving each conjugate Fourier 2-plane $\{k, K-k\}$ ($1 \le k < K/2$) with exact eigenvalues $\{\hat{h}(0) = 0, [\hat{h}(K/2)], \pm|\hat{h}(k)|\}$ (`1,327/1,327` matrices, max err `2.84e-14`). Moreover, every simple eigenmode $k \notin \{0, K/4, K/2\}$ has real sinusoidal profile $\sqrt{2/K}\cos(\frac{2\pi k t}{K} + \phi_k)$, forcing exact normalized localization $K \cdot \mathrm{IPR} \equiv \frac{3}{2}$ (`max_err = 4.48e-12` across all `1,327` matrices).*

**Table 4.1 — Real Cycles ($K \ge 12$, `n=184`) vs `5x` Matched $(K,S)$ Rational Bridges (`n=920`) & Sign-of-$d$ Split (`146` $d>0$ vs `38` $d<0$):**

| Operator | Metric | Real Mean | Bridge Mean | Welch $z$ | $d > 0$ Mean | $d < 0$ Mean | Sign $z$ |
|---|---|---:|---:|---:|---:|---:|---:|
| **`G_inv`** | `<r>_raw` / `<r>_uniq` | `0.3716` / `0.4975` | `0.3804` / `0.4937` | `-0.94` / `+0.47` | `0.3712` / `0.4969` | `0.3728` / `0.4995` | `-0.08` / `-0.14` |
| **`G_inv`** | `f_deg` / `K*IPR` / `maxSup` | `0.166` / `6.674` / `4.839` | `0.161` / `6.384` / `4.839` | `+0.47` / **`+1.78`** / `0.00` | `0.162` / `6.717` / `4.951` | `0.184` / `6.507` / `4.411` | `-1.01` / `+0.52` / `+2.84` |
| **`G_oct`** | `<r>_raw` / `<r>_uniq` | `0.3876` / `0.5309` | `0.3858` / `0.5298` | `+0.20` / `+0.15` | `0.3863` / `0.5283` | `0.3929` / `0.5410` | `-0.33` / `-0.80` |
| **`G_oct`** | `f_deg` / `K*IPR` / `maxSup` | `0.305` / `4.436` / `3.901` | `0.319` / `4.481` / `3.934` | `-1.56` / `-0.45` / `-0.32` | `0.305` / `4.618` / `4.090` | `0.305` / `3.736` / `3.174` | `+0.02` / **`+5.24`** / **`+6.20`** |
| **`G_cyc+oct`** | `<r>_raw` / `<r>_uniq` | `0.4416` / `0.5237` | `0.4498` / `0.5287` | `-1.09` / `-0.71` | `0.4468` / `0.5177` | `0.4213` / `0.5469` | `+1.45` / `-2.03` |
| **`G_cyc+oct`** | `f_deg` / `K*IPR` / `maxSup` | `0.146` / `3.466` / `3.291` | `0.142` / `3.531` / `3.363` | `+0.50` / `-0.92` / `-1.06` | `0.131` / `3.483` / `3.342` | `0.204` / `3.398` / `3.092` | **`-3.50`** / `+0.56` / `+1.96` |
| **`H_circ`** | `<r>_raw` / `<r>_uniq` | `0.3945` / `0.4309` | `0.4098` / `0.4423` | `-1.47` / `-1.17` | `0.4107` / `0.4341` | `0.3320` / `0.4187` | `+3.09` / `+0.63` |
| **`H_circ`** | `f_deg` / `K*IPR` / `SpecFlat` | `0.035` / `1.486` / `0.601` | `0.028` / `1.481` / `0.583` | `+1.00` / `+0.58` / `+1.06` | `0.021` / `1.477` / `0.620` | `0.089` / `1.520` / `0.527` | `-2.86` / `-1.84` / `+1.83` |

**Table 4.2 — Landmark Longest Real Cycles ($K \ge 70$) & Extremal Real Cycles ($K \ge 12$):**

| Cycle ($x_0, K, S$) | `G_inv` ($\langle r \rangle_u, K\cdot\mathrm{IPR}, f_{\mathrm{deg}}$) | `G_oct` ($\langle r \rangle_u, K\cdot\mathrm{IPR}, f_{\mathrm{deg}}$) | `G_cyc+oct` ($\langle r \rangle_u, K\cdot\mathrm{IPR}$) | `H_circ` ($\|H\|_2, \mathrm{SF}, \langle r \rangle_u$) |
|---|---:|---:|---:|---:|
| **`3x+253`** (`13, 89, 162`) | `0.5791, 12.03, 0.146` | `0.5168, 6.42, 0.416` | `0.5165, 5.42` | `1.881, 0.551, 0.415` |
| **`3x+143`** (`7, 80, 140`) | `0.5194, 9.68, 0.050` | `0.4959, 7.03, 0.238` | `0.5916, 4.92` | `1.892, 0.569, 0.414` |
| **`3x+139`** (`11, 74, 136`) | `0.5104, 8.17, 0.014` | `0.5416, 6.95, 0.432` | `0.5161, 5.44` | `1.781, 0.557, 0.399` |
| **`3x+125`** (`899, 74, 118`) | `0.4549, 6.61, 0.014` | `0.5177, 4.66, 0.365` | **`0.6354`**, `5.09` | `2.220, 0.657, 0.382` |

*Extremal records (`K >= 12`):* Most localized `G_inv`: `3x+265 (x0=49, K=34)` (`K*IPR = 13.02`, followed by `3x+253` at `12.03`); most localized `G_oct`: `3x+119 (x0=1, K=42)` (`K*IPR = 8.25, maxSup = 6.48`); most localized `G_cyc+oct`: `3x+281 (x0=287, K=64)` (`K*IPR = 6.32`); highest/lowest `H_circ` Wiener flatness: `3x+137 (K=18, SF = 0.9657)` vs `3x+193 (K=12, SF = 0.0032)`. Sign-of-$d$ asymmetry (`G_oct` `K*IPR` `z=+5.24`, `maxSup` `z=+6.20`) arises purely from $S/K < \log_2 3$ compressing $d<0$ orbits into fewer octaves and disappears completely upon $(K,S)$ matching (`max |Welch z| = 1.78` across all `24/24` metrics).

---

## Honest Barrier & Gate-0 Verdict (`[H]`)

**Elimination Filter Test 366 Result: `0` Gate-0 filters survive (`[H]`).** Random Matrix Theory and quantum-chaos observables expose sharp exact structure in modular Collatz operators (Fourier coset GOE/GUE/multi-sector trichotomy, local-moment scarring polarity inversion, MSB integer-Laplacian collapse, BBP coalescence spikes, and exact circulant-Hankel DFT/IPR laws), yet yield zero global separation on either Collatz Gate-0 target:
1. **Unconditioned 512-bit orbits:** Wishart Marchenko–Pastur bulk (`KS = 0.012–0.014`), $\kappa_4=+6$ Tracy–Widom edge shift (`+0.50..+0.74`), GOE spacing (`0.525–0.534`), and BDJ Hankel moments/repulsion (`<r> = 0.50–0.52`) match i.i.d. $\mathrm{Geom}(1/2)$ noise identically across contractive `3x+d` and expansive `5x+1, 7x+1`. Consecutive-seed BBP spikes track pure 1D log-drift coalescence rather than global convergence.
2. **Real cycles vs rational bridges:** Across all `184` real cycles ($K \ge 12$) and `920` matched $(K, S)$ rational bridges, every spectral-spacing, degeneracy, localization, and Hankel flatness statistic overlaps completely (`|Welch z| <= 1.78`, `0/24` significant), confirming that RMT spectra of order/octave/valuation operators are blind to the global $2$-adic integrality condition $(2^S - 3^K) \mid \sum_j 3^{K-1-j} 2^{B_j}$.

## Reproducibility

All four C11 stages (`p1_rmt_schreier_goe_poisson.c`, `p2_quantum_ergodicity_scarring.c`, `p3_marchenko_pastur_bbp_hankel.c`, `p4_404_cycles_rmt_chaos.c`, sharing `rmt_core.h`) compile cleanly via `replay.sh` with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and execute under `(ulimit -v 240000 && timeout 12s ./prog)` in `18.6s` total including compilation (`<= 8.4s` per stage) with `6,612/6,612` certified eigendecompositions (`< 1e-12` residual/orthogonality) and `exit 0`.

---

# Additive Combinatorics of Affine Syracuse Dynamics: Sidon Sets, Plünnecke–Ruzsa Doubling, MSTD Absence, and Balog–Szemerédi–Gowers Cores

## Executive Summary & Gate-0 Verdict

We conduct an exact-arithmetic investigation of four additive-combinatorial frameworks on odd Syracuse maps $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across five canonical affine maps ($3x+1$, $3x-1$, $3x+5$, $5x+1$, $3x-5$) and an exhaustively enumerated **339-cycle primitive positive atlas**: `336` primitive cycles of $3x+d$ across all `256` odd shifts $|d| \le 255$ (`242` with $d>0$, `94` with $d<0$, satisfying $\gcd(C, 6|d|) = 1$) plus `3` primitive cycles of $5x+1$, verified complete up to $\min(C) \le 2\times 10^6$ (`max min(C) = 16\,099`, `0` new cycles in $(2\times 10^5, 2\times 10^6]$) `[P]`. (For $3x-5$, all three positive cycles below $2\times 10^6$ are scaled copies $5\cdot\{1\}$, $5\cdot\{5,7\}$, $5\cdot\{17..91\}$ of $3x-1$ with $\gcd(C,5)=5$.)

- **Gate-0 Separation Verdict `[P]/[R]`:** **NO additive-combinatorial invariant separates $3x+1$ from its cycling controls ($3x-1$, $3x+5$, $3x-5$).** Apparent small-start orbit separation ($x_0 \ge 10^4$) is **refuted** `[R]` as an absorbing-sink selection bias: in the deep-asymptotic transient regime ($x_0 \ge 10^{15}$, $N=32$), all five maps collapse identically onto the exact Sidon plateau (`100.0%` additive and multiplicative Sidon, $K_+ = 16.50$, $K_- = 31.03$, `0` MSTD) `[C]`. On pure 2-adic Terras sets $V_{k,m}^{(3,d)}$, multiplication by $d$ is an exact **Freiman-$\infty$-isomorphism** on $\mathbb{Z}/2^k\mathbb{Z}$ across all odd $d$ `[P]`.
- **Six Exact Algebraic Theorems Proved `[P]`:** (1) Automatic 4th-Term $v_2=1$ Parity Closure & Linear Quadruple Transport; (2) Dyadic-Shift 3-AP Cascade ($u(y_0)=2u(x_0)$ deterministically forces $2r-1$ exact 3-APs); (3) 2-Adic Freiman-$\infty$-Isomorphism & Closed-Form Terras Lifting Laws ($m=1..4$); (4) Exact Closed-Form Ruzsa Distance Matrix on $V_{k,1}$–$V_{k,3}$; (5) 2-Step ($\Delta = 7\cdot 2^t|d|$) and 3-Step ($\Delta = 2^{t+1}|d|$) Cousin-Diamond Theorems explaining every top popular difference in backward trees $T^{-r}(x^*)$; (6) Exact 2D-GAP Containment of $V_{k,3}$ (ratio `1.00`) and coprime-to-6 real cycles.
- **Universal MSTD Absence `[P]/[C]`:** Zero More-Sums-Than-Differences ($|A+A| > |A-A|$) sets occur across `339` real cycles, `2250` orbit windows, `737` Terras sets ($k=4..12$, in both $\mathbb{Z}$ and $\mathbb{Z}/2^k\mathbb{Z}$), exact residue patterns $R_m^{(3,1)} \subset \mathbb{Z}/2^{s_m}\mathbb{Z}$ ($m=1..8$), and all tested backward-tree layers.

---

## Pillar 1: Sidon ($B_2$) Defect, Golomb Collisions, and $B_3$ Representation Functions

For a finite odd set $A$ of cardinality $n$, $|A+A| \le \binom{n+1}{2}$ with Sidon defect $\Delta_{\mathrm{Sidon}}(A) = \binom{n+1}{2} - |A+A|$ and additive energy $E(A) = \sum_s r_{A+A}(s)^2 \ge 2n^2 - n$ (equality iff $A$ is Sidon / $B_2$). Similarly, $\Delta_{B_3}(A) = \binom{n+2}{3} - |A+A+A|$ and multiplicative Sidon defect $\Delta_\times(A) = \binom{n+1}{2} - |A\cdot A|$.

### 1.1 Exact Atlas Census (`339` Primitive Positive Cycles) `[P]`

| Atlas Subset / Representative Cycle | $L$ | $|C+C|/\binom{L+1}{2}$ | $\Delta_{\mathrm{Sidon}}$ | $\Delta_\times$ | $\Delta_{B_3}$ | 3-APs | Disj. Quads | MSTD / MDTS |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| All `339` primitive cycles | 1–89 | 194/339 Sidon (57.23%) | sum 11695 | 307/339 Sidon (90.56%) | 140/339 exact $B_3$ | 880 | 16064 | 0 MSTD / 316 MDTS |
| Cycles with $L \ge 4$ (`294` cycles) | 4–89 | 149/294 Sidon (50.68%) | max 1463 | 262/294 Sidon (89.12%) | 95/294 exact $B_3$ | 880 | 16064 | 0 MSTD / 294 MDTS |
| $3x-1$ ($\min 17$, $\{17..91\}$) | 7 | 26/28 | 2 | 0 | 25 | 0 | 2 | MDTS ($|C-C|=35$) |
| $3x+5$ ($\min 187, 347$) | 17 | 145/153, 152/153 | 8, 1 | 0, 0 | 200, 94 | 0, 0 | 8, 1 | MDTS ($237, 269$) |
| $5x+1$ ($\{1,3\}, \{13,33,83\}, \{17,43,27\}$) | 2, 3, 3 | 3/3, 6/6, 6/6 | 0, 0, 0 | 0, 0, 0 | 0, 0, 0 | 0 | 0 | Eq / MDTS |
| $3x-139$ ($\min 1931$, pure 3-AP cascade) | 14 | 96/105 | 9 | 0 | — | 9 | 0 | MDTS |
| $3x+139$ ($\min 11$, max Sidon defect) | 74 | 1312/2775 | 1463 | 22 | — | 83 | 2802 | MDTS ($|C-C|=1923$) |

The folklore expectation that sparse real cycles are generically Sidon is **refuted** `[R]`: `145/294` (`49.32%`) of $L \ge 4$ cycles fail $B_2$ (`16\,944` unordered additive collisions total), with $3x+139$ ($L=74$) suffering a `52.7%` sumset collapse while losing only `0.79%` (`22/2775`) of its product set.

### 1.2 Exact Algebraic Mechanisms for Cycle $B_2$ Collisions `[P]`

**Theorem 1 (Automatic 4th-Term $v_2=1$ Parity Closure & Linear Transport) `[P]`.** *Let $a,b,c,e$ be odd with $a+b=c+e$, and set $y_z = qz+d$ ($q,d$ odd). If three of $\{a,b,c,e\}$ satisfy $v_2(y_z)=1$, then $y_e = y_a+y_b-y_c \equiv 2+2-2 \equiv 2 \pmod 4$, forcing $v_2(y_e)=1$ automatically, and $T_{q,d}(a)+T_{q,d}(b) = T_{q,d}(c)+T_{q,d}(e)$.*

*Proof.* $y_a+y_b=y_c+y_e$ holds identically; dividing by $2^1$ yields the Syracuse quadruple. $\square$

In $3x-1$ ($L=7$), the base quadruple $17+61=37+41$ has $v_2=1$ on all four terms and transports in one step to $25+91=55+61$, exhausting both $\Delta_{\mathrm{Sidon}}=2$ collisions. Across all `16\,944` atlas collision pairs, `4683` contain a 1-step orbit edge and `4441` share matching $v_2$ signatures `[C]`.

**Theorem 2 (Dyadic-Shift 3-AP Cascade) `[P]`.** *For odd $d$, let $u(x) = x+d$. On any $v_2=1$ step, $u(T_{3,d}(x)) = \frac{3}{2} u(x)$. If a trajectory or cycle contains $x_0, y_0 > |d|$ with $u(y_0) = 2 u(x_0)$ and $r = v_2(u(x_0)) \ge 2$, then $x_0$ executes $r-1$ consecutive $v_2=1$ steps ($x_0,\dots,x_{r-1}$) and $y_0$ executes $r$ consecutive $v_2=1$ steps ($y_0,\dots,y_r$), deterministically generating $2r-1$ distinct nontrivial 3-APs:*
$$x_k + y_k = 2x_{k+1}\;\;(0 \le k \le r-2), \qquad x_k + y_{k+1} = 2y_k\;\;(0 \le k \le r-1),$$
*forcing $\Delta_{\mathrm{Sidon}} \ge 2r-1$ and excess additive energy $E(C) - (2|C|^2-|C|) \ge 4(2r-1)$.*

*Proof.* $u(x_k) = (3/2)^k u_0$ and $u(y_k) = 2(3/2)^k u_0$, so $(1+2)=2\cdot\frac{3}{2}$ and $(1+3)=2\cdot 2$; the constant shift $+d$ cancels in every balanced equation $a+b=2c$. Machine-verified across `210` instances. $\square$

This single mechanism explains **100%** of the collisions in pure 3-AP cycles: $3x-139$ ($\min 1931$, $u(2155)=2016=2^5\cdot 63$, $r=5$: predicts $2r-1=9$, observed `AP3=9, Disj=0`); $3x-139$ ($\min 2203$, $u(2203)=2064=2^4\cdot 129$, $r=4$: predicts `7`, observed `AP3=7, Disj=0`); $3x+233$ ($\min 1015$, $u(1039)=1272=2^3\cdot 159$, $r=3$: predicts `5`, observed `AP3=5`) `[P]`.

### 1.3 Five-Map Orbit Sidon Gauntlet & Refutation of Small-Start Separation `[C]/[R]`

At small starts ($x_0 \ge 10^4$, $N=64$, $n=150$/map), $3x+1$ shows `248.17` mean Sidon defect vs `90.85` ($3x-1$), `108.40` ($3x+5$), `79.86` ($3x-5$), and `1.69` ($5x+1$). **Refutation `[R]`:** this tracks $\mathbb{E}[\log_{10}\min(A_N)]$ (`1.50` vs `2.02` vs `3.40`) purely because $3x-1$ has three absorbing cycles ($\le 91$) that truncate low trajectories before $N=64$, while $5x+1$ diverges. In the deep-asymptotic regime, all five maps are indistinguishable:

| Regime ($n=150$/map) | Map | AddSid % | Mean $\Delta_{\mathrm{Sidon}}$ | MulSid % | $K_+$ | $K_-$ | $\alpha(A)$ | $\mathbb{E}[\log_{10}\min]$ | MSTD |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Small ($x_0 \ge 10^4, N=64$) | $3x+1$ | 0.0% | 248.17 | 40.0% | 28.62 | 52.24 | 1.8369 | 1.50 | 0 |
| Small ($x_0 \ge 10^4, N=64$) | $3x-1$ | 4.0% | 90.85 | 64.0% | 31.08 | 58.05 | 1.8370 | 2.02 | 0 |
| Small ($x_0 \ge 10^4, N=64$) | $5x+1$ | 73.3% | 1.69 | 100.0% | 32.47 | 62.91 | 1.8371 | 3.40 | 0 |
| Asymp. ($x_0 \ge 10^{12}, N=64$) | $3x+1$ | 78.0% | 1.54 | 100.0% | 32.48 | 62.95 | 1.8371 | 4.62 | 0 |
| Asymp. ($x_0 \ge 10^{12}, N=64$) | $3x-1$ | 86.7% | 0.93 | 100.0% | 32.49 | 62.97 | 1.8371 | 4.01 | 0 |
| Deep ($x_0 \ge 10^{15}, N=32$) | All 5 maps | **100.0%** | **0.00** | **100.0%** | **16.50** | **31.03** | **1.8089** | 10.1–13.8 | **0** |

---

## Pillar 2: Plünnecke–Ruzsa Doubling, MSTD Absence, and Sum–Product Polarity

Across the `294` atlas cycles with $L \ge 4$: mean $K_+ = 7.8056$, mean $K_- = 12.9265$ ($K_-/K_+ = 1.6561$), mean Ruzsa ratio $K_-/K_+^2 = 0.2838$, and mean Plünnecke–Ruzsa triple ratio $(|2C-C|/|C|)/K_+^3 = 0.2217$ `[C]`. The lowest-doubling $L \ge 8$ cycle is $3x+11$ ($L=8$, $\min 13$, $K_+ = 3.75$).

### 2.1 Erdős–Szemerédi Sum–Product Contrast on Terras Sets vs Cycles `[C]`

Let $\alpha(A) = \frac{\log\max(|A+A|,|A\cdot A|)}{\log |A|}$. Real cycles ($L \ge 4$) average $\alpha(C) = 1.7478$ and $|C\cdot C|/|C+C| = 1.0736$ (max `2.1767` at $3x+233$, $L=48$). On Terras stopping-time level sets $S_m(10) = \{x < 2^{10}\text{ odd} : \sigma(x)=m\}$, additive progression structure forces extreme sum–product polarity ($|A\cdot A|/|A+A|$ up to `56.2`):

| Terras Level ($k=10$) | $3x+1$: $|A|, K_+, K_\times, |A\cdot A|/|A+A|$ | $3x-1$: $|A|, K_+, K_\times, |A\cdot A|/|A+A|$ | $5x+1$: $|A|, K_+, K_\times, |A\cdot A|/|A+A|$ | $3x-5$: $|A|, K_+, K_\times$ |
|---|---|---|---|---|
| $S_1$ | 255, 2.00, 112.21, **56.21** | 256, 2.00, 112.09, **56.16** | 128, 1.99, 61.77, **31.00** | 256, 2.00, 112.09 |
| $S_2$ | 64, 1.98, 32.22, **16.24** | 64, 1.98, 32.25, **16.25** | 63, 2.95, 31.24, **10.58** | 64, 2.95*, 32.25 |
| $S_3$ | 64, 2.95, 32.02, **10.84** | 64, 2.95, 31.98, **10.83** | 38, 5.24, 19.50, **3.72** | 63, 2.95, 31.54 |
| $S_4$ | 24, 3.75, 12.50, **3.33** | 24, 3.75, 12.50, **3.33** | 14, 6.00, 7.50, **1.25** | 24, 3.75, 12.50 |
| $S_5$ | 28, 6.32, 14.46, **2.29** | 28, 6.32, 14.50, **2.29** | 11, 5.64, 6.00, **1.06** | 28, 6.25, 14.50 |

*\*Boundary anomaly note `[P]`*: In $3x-5$, $S_2$ jumps from $|A+A|=127$ to `189` ($K_+=2.95$) solely because $x=1$ exits to negative while a single small integer $x=9 \equiv 9 \pmod{16}$ contracts via $T^2(9) = (81-25)/8 = 7 < 9$, adding `63` shifted sums to the 63-element progression $x \equiv 1 \pmod{16}$ ($125+63+1=189$).

### 2.2 Exhaustive MSTD Search & Exact Residue Patterns $R_m^{(3,1)}$ `[P]`

Across `339` cycles, `2250` orbit windows, and `737` Terras sets ($S_m(k)$ and $C_{\le m}(k)$, $k=4..12$, $m=1..12$, all 5 maps) in both $\mathbb{Z}$ and $\mathbb{Z}/2^k\mathbb{Z}$, **exactly `0` MSTD sets exist** `[P]`. The pure 2-adic residue sets $R_m^{(3,1)} \subset \mathbb{Z}/2^{s_m}\mathbb{Z}$ ($s_m = \lceil m\log_2 3\rceil$) become monotonically more MDTS for $m \ge 4$:

| $m$ | $2^{s_m}$ | $|R_m|$ | $\mathbb{Z}/2^{s_m}\mathbb{Z}$: $|R+R|$, $|R-R|$, Gap | $E_{\bmod}/|R|^3$ | $\mathbb{Z}$: $|R+R|$, $|R-R|$, Gap |
|---:|---:|---:|---|---:|---|
| 1 | 4 | 1 | 1, 1, `0` | 1.0000 | 1, 1, `0` |
| 2 | 16 | 1 | 1, 1, `0` | 1.0000 | 1, 1, `0` |
| 3 | 32 | 2 | 3, 3, `0` | 0.7500 | 3, 3, `0` |
| 4 | 128 | 3 | 6, 7, `-1` | 0.5556 | 6, 7, `-1` |
| 5 | 256 | 7 | 25, 33, `-8` | 0.3353 | 27, 39, `-12` |
| 6 | 1024 | 12 | 63, 93, `-30` | 0.2292 | 69, 105, `-36` |
| 7 | 4096 | 30 | 262, 405, `-143` | 0.1518 | 313, 497, `-184` |
| 8 | 8192 | 85 | 1181, 1761, `-580` | 0.1003 | 1664, 2527, `-863` |

---

## Pillar 3: 2-Adic Freiman-$\infty$-Isomorphism, Exact Ruzsa Distances, and GAP Containment

Define the pure 2-adic stopping-time set $V_{k,m}^{(q,d)} = \{x \in [1,2^k)\text{ odd} : \min\{r : 2^{\sum_{j<r} v_j} > q^r\} = m\}$.

**Theorem 3 (2-Adic Freiman-$\infty$-Isomorphism & Exact Lifting Law) `[P]`.** *For every odd $d$ and $k \ge s_m = \lceil m\log_2 3\rceil$:*
1. *$\phi_d(x) = dx \pmod{2^k}$ is a group automorphism of $(\mathbb{Z}/2^k\mathbb{Z}, +)$ conjugating $T_{3,1}$ to $T_{3,d}$ in $\mathbb{Z}_2$, hence a **Freiman-$\infty$-isomorphism** $V_{k,m}^{(3,1)} \cong V_{k,m}^{(3,d)}$ in $\mathbb{Z}/2^k\mathbb{Z}$. All mod-$2^k$ sumset, difference, energy, and MSTD invariants are **identically equal** across all odd $d$ (verified across all 18 `(map, m)` pairs at $k=10$).*
2. *In $\mathbb{Z}$ (lifted to $[1,2^k)$), $x \mapsto 2^k-x$ remains a Freiman-$\infty$-isomorphism $V_{k,m}^{(3,d)} \cong V_{k,m}^{(3,-d)}$ for all $m,k$, whereas $d \mapsto 5d$ breaks $\mathbb{Z}$-isomorphism at $m=5$ ($|V_{10,5}+V_{10,5}|_{\mathbb{Z}} = 177$ for $d=\pm 1$ vs `175` for $d=\pm 5$, while both equal `100` in $\mathbb{Z}/2^{10}\mathbb{Z}$).*
3. *Writing $V_{k,m} = R_m + 2^{s_m}\{0,\dots,N-1\}$ ($N=2^{k-s_m}$), $|V_{k,m}\pm V_{k,m}|_{\bmod 2^k} = |R_m \pm R_m|_{\bmod 2^{s_m}}\cdot N$. In particular, $V_{k,m}^{(3,d)}$ is MSTD in $\mathbb{Z}/2^k\mathbb{Z}$ iff $R_m^{(3,1)}$ is MSTD in $\mathbb{Z}/2^{s_m}\mathbb{Z}$. Closed forms for $q=3$:*
   - $m=1$ ($R_1=\{d\}\bmod 4$): $|V\pm V|_{\mathbb{Z}} = 2^{k-1}-1$, $E_{\mathbb{Z}} = (2^{3k-5}+2^{k-2})/3$.
   - $m=2$ ($R_2=\{3d\}\bmod 16$): $|V\pm V|_{\mathbb{Z}} = 2^{k-3}-1$, $E_{\mathbb{Z}} = (2^{3k-11}+2^{k-4})/3$.
   - $m=3$ ($R_3=\{11d,23d\}\bmod 32$): $|V\pm V|_{\mathbb{Z}} = 3\cdot 2^{k-4}-3$, $|V\pm V|_{\bmod 2^k} = 3\cdot 2^{k-5}$, $E_{\mathbb{Z}} = \frac{1}{2}|V|^3 + |V|$.
   - $m=4$ ($|R_4|=3\bmod 128$, first asymmetry): $|V+V|_{\mathbb{Z}} = 6(2^{k-6}-1)$, $|V-V|_{\mathbb{Z}} = 7(2^{k-6}-1)$, $E_{\mathbb{Z}} = \frac{10}{27}|V|^3 + \frac{5}{3}|V|$.

*Proof.* $3(dx)+d = d(3x+1)$ preserves $v_2$ for odd $d$; $2^k-x$ negates and translates intervals in $\mathbb{Z}$; $R_1..R_4$ follow from solving $3^m x + c \equiv 0 \pmod{2^{s_m}}$ and summing disjoint residue-class convolutions of $I=\{0,\dots,N-1\}$ ($E_{\mathbb{Z}}(I)=(2N^3+N)/3$). $\square$

**Theorem 4 (Exact Closed-Form Ruzsa Distances on $V_{k,1}$–$V_{k,3}$) `[P]`.** *In $\mathbb{Z}/2^k\mathbb{Z}$ ($k \ge 5$), $d_R(A,B) = \log\frac{|A-B|}{\sqrt{|A||B|}}$ obeys:*
- *On $V_{k,1}$: $d_R(3x+d_1, 3x+d_2) = 0$ for all odd $d_1, d_2$, and $d_R(3x+d, 5x+1) = \frac{1}{2}\log 2 \approx 0.3466$.*
- *On $V_{k,3}$: $d_R(3x+d_1, 3x+d_2) = \log(3/2) \approx 0.4055$ iff $d_1 \equiv \pm d_2 \pmod 8$, and $\log 2 \approx 0.6931$ iff $d_1 \not\equiv \pm d_2 \pmod 8$ (`1.7391` against $5x+1$).*

On 1-step forward images $F_{10} = T(U_{10}) \subset \mathbb{Z}$, all four $3x+d$ maps have $|F_{10}| = 384 \pm 1$ and mutual Ruzsa distance `1.2011–1.2022`, separated only from $5x+1$ ($|F_{10}| = 480$, $d_R \approx 1.559$) `[C]`.

| $d_R(V_{10,3}^{(q_1,d_1)}, V_{10,3}^{(q_2,d_2)})$ in $\mathbb{Z}/2^{10}\mathbb{Z}$ (in $\mathbb{Z}$) | $3x+1$ | $3x-1$ | $3x+5$ | $5x+1$ | $3x-5$ |
|---|---|---|---|---|---|
| $3x+1$ ($|V|=64$) | 0.4055 (1.0829) | 0.4055 (1.0829) | 0.6931 (1.3705) | 1.7391 (2.3695) | 0.6931 (1.3705) |
| $3x-1$ ($|V|=64$) | 0.4055 (1.0829) | 0.4055 (1.0829) | 0.6931 (1.3705) | 1.7391 (2.3695) | 0.6931 (1.3705) |
| $3x+5$ ($|V|=64$) | 0.6931 (1.3705) | 0.6931 (1.3705) | 0.4055 (1.0829) | 1.7391 (2.3677) | 0.4055 (1.0829) |
| $5x+1$ ($|V|=40$) | 1.7391 (2.3695) | 1.7391 (2.3695) | 1.7391 (2.3677) | 1.2238 (1.8524) | 1.7391 (2.3677) |
| $3x-5$ ($|V|=64$) | 0.6931 (1.3705) | 0.6931 (1.3705) | 0.4055 (1.0829) | 1.7391 (2.3677) | 0.4055 (1.0829) |

### 3.1 Exact 1D-AP vs 2D-GAP Containment `[P]`

| Object | $n$ | Min 1D-AP (Ratio, Step) | Min 2D-GAP (Ratio, Dims, Steps) | Structural Mechanism |
|---|---:|---|---|---|
| Terras $V_{8,3}^{(3,1)}$ | 16 | 60 (3.75, $d=4$) | **16 (1.00, $8\times 2$, $32, 12$)** | Exact proper 2D GAP $\{11,23\}+32I$ |
| $3x+11$ ($L=8$, $\min 13$) | 8 | 34 (4.25, $d=2$) | **20 (2.50, $4\times 5$, $18, 4$)** | Low-doubling dense cycle ($K_+=3.75$) |
| $3x+17$ ($L=18$, $\min 23$) | 18 | 80 (4.44, $d=2$) | **54 (3.00, $27\times 2$, $6, 2$)** | Coprime-to-6 $\frac{2}{3}$-span compression |
| $3x-1$ ($L=7$, $\{17..91\}$) | 7 | 38 (5.43, $d=2$) | **25 (3.57, $5\times 5$, $18, 2$)** | Two short $v_2=1$ runs |
| $3x+121$ ($L=46$, $\min 19$) | 46 | 540 (11.74, $d=2$) | **360 (7.83, $180\times 2$, $6, 4$)** | Coprime-to-6 $\frac{2}{3}$-span compression |
| $3x-139$ ($L=14$, $\min 1931$) | 14 | 14414 (1029.6, $d=2$) | 10965 (783.2, $129\times 85$) | Exponential $v_2=1$ run despite 9 3-APs |

---

## Pillar 4: BSG Popular-Difference Cores & Backward-Tree Cousin Diamonds

Define normalized excess energy $\mathcal{E}_{\mathrm{ex}}(A) = \frac{E(A)-(2n^2-n)}{n^3-2n^2+n} \in [0,1]$, the collision graph $G_{\mathrm{coll}}(A)$ (edge $(a,b)$ iff $r_{A-A}(a-b) \ge 2$), and the $k$-core peeled BSG subset $A' \subseteq A$ ($|A'| \ge \max(4, \lfloor n/4\rfloor)$) minimizing $K_+(A')$.

### 4.1 BSG Cores on High-Energy Real Cycles `[C]`

Among `197` atlas cycles with $L \ge 8$, the top excess-energy cycles peel down to low-doubling cores cutting $K_+$ by `2.1x–2.8x`: $3x+17$ ($L=18$, $\mathcal{E}_{\mathrm{ex}}=0.1599$, $G_{\mathrm{coll}}=0.869$, $K_+: 5.50 \to 2.50$); $3x+31$ ($L=12$, $\mathcal{E}_{\mathrm{ex}}=0.1267$, $K_+: 4.58 \to 2.25$); $3x+233$ ($L=48$, $\mathcal{E}_{\mathrm{ex}}=0.0915$, $G_{\mathrm{coll}}=0.895$, $K_+: 11.08 \to 5.25$); $3x+121$ ($L=46$, $\mathcal{E}_{\mathrm{ex}}=0.0731$, $K_+: 11.93 \to 4.36$); $3x+205$ ($L=40$, $K_+: 12.25 \to 4.40$). Every top popular difference across the top 10 cycles is a multiple of `6` (`6, 12, 18, 30, 36, 72, 90, 96, 108`), forced by $\gcd(C,6)=1$ and $3 \mid (x_{k+1}-x_k)$ along $v_2=1$ runs `[P]`.

### 4.2 Backward-Tree Layers $B_r(x^*) \cap [1, 50\,000]$ & Cousin-Diamond Theorems `[P]/[C]`

At $r=1$, $B_1(1) = \{(4^t-1)/3 : t\ge 2\}$ is strictly ratio-4 lacunary, hence **100% Sidon** ($\mathcal{E}_{\mathrm{ex}}=0$) `[P]`. Across depths $r=1..9$ of $B_r(1) \cap [1, 50\,000]$, additive compression beats uniform random odd controls (`57.59` vs `72.56` at $r=7$; `73.57` vs `88.30` at $r=9$) while $|B\cdot B|/|B+B|$ climbs from `1.000` to `2.051` (`~99.9%` multiplicative Sidon) and $G_{\mathrm{coll}}$ surges to `0.867`:

| Depth $r$ ($3x+1$, $X=50\,000$) | $|B_r(1)|$ | $K_+$ | $K_-$ | $|B\cdot B|/|B+B|$ | $\mathcal{E}_{\mathrm{ex}}$ | $G_{\mathrm{coll}}$ | Core $(|B'|, K_+')$ | RandUnif $(K_+, \mathcal{E}_{\mathrm{ex}})$ |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| 1 | 7 | 4.00 | 6.14 | 1.0000 | 0.0000 | 0.0000 | (7, 4.00) | (4.00, 0.0000) |
| 3 | 39 | 19.33 | 35.87 | 1.0345 | 0.0036 | 0.1053 | (9, 4.33) | (19.62, 0.0020) |
| 5 | 98 | 41.42 | 73.64 | 1.1951 | 0.0076 | 0.4113 | (24, 11.25) | (46.44, 0.0027) |
| 7 | 176 | 57.59 | 92.68 | 1.5357 | 0.0112 | 0.7228 | (44, 19.84) | (72.56, 0.0048) |
| 9 | 301 | 73.57 | 110.35 | 2.0513 | 0.0124 | 0.8672 | (75, 29.07) | (88.30, 0.0083) |

Cross-map Gate-0 comparison at $r=7$ confirms **identical BSG / sum–product signatures across $3x+1$, $3x-1$, $3x+5$, and $3x-5$**:

| Backward Tree ($r=7$, $X=50\,000$) | $|B|$ | $K_+$ | $K_\times$ | $|B\cdot B|/|B+B|$ | $\mathcal{E}_{\mathrm{ex}}$ | $G_{\mathrm{coll}}$ | Core $(|B'|, K_+')$ | Top $\Delta$ (mult.) | RandLU $(K_+, \mathcal{E}_{\mathrm{ex}})$ |
|---|---:|---:|---:|---:|---:|---:|---|---|---|
| $3x+1$ (root $1$) | 176 | 57.59 | 88.43 | 1.5357 | 0.0112 | 0.7228 | (44, 19.84) | `2(25), 4(22)` | (47.37, 0.0254) |
| $3x-1$ (root $1$) | 141 | 43.62 | 70.99 | 1.6272 | 0.0165 | 0.7330 | (35, 13.63) | `4(24), 2(23)` | (49.64, 0.0123) |
| $3x-1$ (root $5$) | 265 | 76.15 | 132.86 | 1.7448 | 0.0105 | 0.8115 | (66, 25.53) | `2(25), 14(25)` | (61.32, 0.0289) |
| $3x-1$ (root $17$) | 127 | 37.01 | 63.95 | 1.7281 | 0.0211 | 0.7590 | (31, 10.23) | `2(27), 8(22)` | (43.79, 0.0168) |
| $3x+5$ (root $19$) | 203 | 65.03 | 101.85 | 1.5662 | 0.0107 | 0.7217 | (50, 20.86) | `20(30), 80(27)` | (53.97, 0.0224) |
| $3x-5$ (root $5$) | 55 | 20.64 | 28.00 | 1.3568 | 0.0241 | 0.5751 | (13, 6.46) | `20(15), 30(9)` | (27.40, 0.0016) |
| $5x+1$ (root $1$) | 38 | 19.05 | 19.50 | 1.0235 | 0.0025 | 0.0853 | (9, 4.56) | `664(3), 10624(3)` | (18.24, 0.0072) |

In $B_7(1)$ ($3x+1$), the top 10 popular differences are `2, 4, 14, 8, 12, 28, 36, 6, 16, 32`, with `14/25` of the $\Delta=2$ pairs sharing the exact same $T^3$ image; in $3x\pm 5$ they scale by $|d|=5$ to `10, 20, 40, 80`. Two universal identities explain every one of them:

**Theorem 5 (2-Step & 3-Step Cousin-Diamond Families) `[P]`.** *For every odd $d$ and every odd $a > |d|$ with $b = a + \Delta > |d|$:*
1. *(2-Step Diamond, $\Delta = 7\cdot 2^t d$, $t \ge 1$):* *If $v_2(3a+d) = t+6$, then $b_1 = (3b+d)/2^t = 64a_1 + 21d$, whence $3b_1 + d = 2^6(3a_1 + d)$ and $T_{3,d}^2(a) = T_{3,d}^2(b)$ unconditionally (forcing $\Delta = 14|d|, 28|d|, 56|d|,\dots$).*
2. *(3-Step Diamond, $\Delta = 2^{t+1} d$, $t \ge 0$):* *If $v_2(3a+d) = t+2$ and $v_2(3a_1+d) = 4$ (where $a_1 = T_{3,d}(a)$), then $b_1 = 2a_1+3d$, $v_2(3b_1+d)=3$, $b_2 = 4a_2+d$ (where $a_2 = T_{3,d}(a_1)$), whence $3b_2+d = 2^2(3a_2+d)$ and $T_{3,d}^3(a) = T_{3,d}^3(b)$ unconditionally (forcing $\Delta = 2|d|, 4|d|, 8|d|, 16|d|, 32|d|,\dots$).*

*Proof.* Direct substitution; $2^6$ and $2^2$ divide out under odd-part extraction. Machine-verified across `360` 2-step and `450` 3-step instances with `0` failures. For $5x+1$, $\mathrm{ord}_{25}(2)=20$ pushes the smallest 2-step diamond to $\Delta = (2^{21}-2)/25 = 83\,886 > 50\,000$, explaining its `8.5x` lower $G_{\mathrm{coll}}$ density (`0.0853`). $\square$

---

## Barrier, Refutations & Open Hypothesis `[R]/[H]`

1. **Refuted `[R]`:** (a) Sparse real Syracuse cycles are generically Sidon (`49.3%` of $L \ge 4$ cycles fail $B_2$); (b) Small-start orbit Sidon defect separates $3x+1$ from $3x-1$ (pure absorbing-sink selection bias; vanishes identically at $x_0 \ge 10^{15}$); (c) Backward-tree layers or Terras sets produce MSTD phases (`0` MSTD across all tested regimes); (d) Backward-tree BSG signatures distinguish $T^{-r}(1)$ for $3x+1$ from nontrivial cycle trees of $3x-1$ and $3x+5$.
2. **Structural Barrier `[P]`:** Every additive-combinatorial invariant tested is governed exclusively by **2-adic congruence automorphisms** ($\phi_d$), **multiplier order** ($\mathrm{ord}_{q^k}(2)$), and **archimedean small-integer density**, rendering them strictly blind to the global cycle-existence distinction between $3x+1$ and $3x-1$.
3. **Open Hypothesis `[H]`:** Does there exist *any* $m \ge 9$ for which the 2-adic Terras residue pattern $R_m^{(3,1)} \subset \mathbb{Z}/2^{s_m}\mathbb{Z}$ becomes MSTD, or does exponential sparsity $|R_m|/2^{s_m} \sim c\cdot(3/4)^m \to 0$ enforce universal MDTS for all $m \ge 4$?
