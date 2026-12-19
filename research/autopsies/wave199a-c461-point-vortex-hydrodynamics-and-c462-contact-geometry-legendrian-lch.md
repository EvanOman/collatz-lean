# Wave 199A (`C461–C462`, Elimination Filter Tests `488–489`, Candidate Dossier `#197`): 2D Point-Vortex Hydrodynamics & Onsager Clustering (`C461`) and Contact Geometry, Legendrian Knots & Chekanov–Eliashberg LCH DGA (`C462`)

- **Wave:** `199A` (`C461–C462`, Tests `488–489`, Candidate Dossier `#197`, `0` LOC Lean)
- **Independent Replay Verification:** `C461` (`5.790 s`, exit `0`, `0` errors across all 3 strict-C11 instruments); `C462` (`9.284 s`, exit `0`, `0` errors across all 3 strict-C11 instruments).

---

# Wave 199A-A (`C461`, Elimination Filter Test `488`): 2D Point-Vortex Hydrodynamics, Onsager Negative-Temperature Clustering, Gröbli–Aref Collapse & Thomson Polygon Stability on Collatz Dynamics

**Continent:** `C461` — 2D Point-Vortex Hydrodynamics (Kirchhoff–Helmholtz Logarithmic Hamiltonian, Gröbli–Aref–Novikov Self-Similar 3-Vortex Collapse, Thomson–Havelock $N$-Vortex Polygon Ring Stability, Onsager Negative-Temperature Statistical Hydrodynamics, and Discrete Kirchhoff–Routh Surface Green's Functions)
**Test ID:** Elimination Filter Test `488`
**Verdict:** **`[R]` REFUTED as a `3x + 1`-specific cycle obstruction**, with **`[P]` proved structural theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`)** and **`[C]` machine-precision verification (`0` errors across all 3 standalone C11 instruments, `5.630 s` total replay wall time)**.

---

## Executive Summary

We test whether **2D point-vortex hydrodynamics** — a non-canonical planar symplectic Hamiltonian system with logarithmic Biot–Savart interaction $H = -\frac{1}{4\pi}\sum_{j<k}\Gamma_j\Gamma_k \ln|z_j - z_k|^2$, finite-time self-similar 3-vortex collapse, sharp polygonal stability bifurcation at $N = 7$, and Onsager negative-temperature vortex condensation — detects any obstruction distinguishing `3x + 1` from its affine, odd-multiplier, polynomial, and randomized controls.

1. **First-Principles Point-Vortex Engine (`[P1a]`, `[C]`):** All four classical pillars of 2D point-vortex dynamics are proved from first principles and verified to `10^{-11}`–`10^{-17}` precision in `inst1_vortex_hydro.c`:
   - Exact Kirchhoff–Helmholtz conservation of $H, P_x, P_y, I$ and the algebraic virial identity $L_{\mathrm{vir}} = (\sum \Gamma_j) I - |P|^2$ across 20 random all-positive and mixed-sign clouds ($N \in \{3, 4, 6, 8\}$): $\max|\Delta H| = 7.994 \times 10^{-15}$, $\max|L_{\mathrm{vir}} - ((\sum\Gamma_j)I - |P|^2)| = 1.137 \times 10^{-13}$.
   - Exact Gröbli–Aref–Novikov self-similar 3-vortex collapse for $\Gamma = (2, 2, -1)$ ($\sum_{j<k}\Gamma_j\Gamma_k = 0$, $L_{\mathrm{vir}} = 0$, right triangle with $r_{12}^2 = 2, r_{23}^2 = 1, r_{31}^2 = 3$, exact collapse time $t_c = \frac{3\pi}{\sqrt{2}} \approx 6.664324407$): adaptive RK4 reaches $t = 0.999\,t_c$ matching $r_{jk}^2(t)/r_{jk}^2(0) = 1 - t/t_c$ to $1.189 \times 10^{-13}$ and constant triangle angles to $2.239 \times 10^{-11}$, while the harmonic-nonzero perturbation $\Gamma = (2, 2, -1.2)$ remains bounded ($\min r = 0.436440$) over $[0, 2t_c]$.
   - Exact Thomson–Havelock $N$-vortex polygon stability theorem $\lambda_m^2 = \frac{\Gamma^2}{(4\pi R^2)^2} m(N-m)[m(N-m) - 2(N-1)]$ verified across $N = 3, \dots, 12$ against raw $2N \times 2N$ Cartesian Jacobian $J^2$ diagonalization to $\le 2.109 \times 10^{-15}$, certifying linear stability for $N \le 6$, exact zero-mode criticality at $N = 7$, and exponential instability for all $N \ge 8$.
   - Exact Onsager negative-temperature density of states in the unit disk $\mathbb{D}$ ($N = 8$: four $+1$ and four $-1$ vortices, method of images, $M = 200{,}000$ draws): non-monotone entropy $S(E)$ peaks at $E_0 = -0.850$ with $\beta(E < E_0) = +4.660 > 0$ (dipole pairing $\bar{d}_{+-} = 0.93481 < \bar{d}_{++} = 1.00490$) and $\beta(E > E_0) = -3.277 < 0$ (same-sign macro-vortex clustering $\bar{d}_{++} = 0.78491 < \bar{d}_{+-} = 0.90599$).
2. **$2$-Adic & Prime-Affine Vortex Rigidity (`[P1b]`, `[C]`, `[R]`):**
   - **$2$-Adic Ruler-Word Vortex Rings ($k = 3 \dots 7$, $N = 2^{k-1} \in \{4, 8, 16, 32, 64\}$):** Odd-multiplier ruler shift symmetry acts as an exact rigid rotation of $S^1$, locking $H_{\mathrm{KH}}$, $I$, $\mathcal{Z}$, $\sum |\dot{z}_j|^2$, $|P|$, the full $2N$-eigenvalue Hessian spectrum $\mathrm{spec}(\nabla^2 H)$, and the full $2N$-eigenvalue Jacobian Gram spectrum $\mathrm{spec}(J^T J)$ **100% $(q, d)$-invariant** across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` ($\text{rel\_err} \le 7.584 \times 10^{-15}$).
   - **Prime-Affine Schreier Discrete Green-Function Energy ($\mathcal{S}_p^{(q,d)}(4)$, 10 primes $p \in [11, 43]$):** The scaling isomorphism $\psi_d(x) = dx \bmod p$ locks the origin-dipole Kirchhoff–Routh energy $H_G^{(\mathrm{orig})} = \frac{p^2}{2}(L_G^+)_{0,0}$, degree-anomaly vortex energy $H_G^{(\mathrm{deg})}$, and total resistance energy $\mathrm{tr}(L_G^+)$ **100% $d$-invariant** (`3x+1 == 3x-1 == 3x+5`, $\max\text{diff} = 2.274 \times 10^{-13}$), while cleanly separating `5x+1` (`10/10`), `7x+1` (`10/10`), and vertex-transitive Abelian `3x+p` (`10/10`, where $H_{\mathrm{deg}} \equiv 0$).
3. **High-Altitude 512-Bit Bulk Vortex Clouds & Sturmian Hyperuniform Antiferromagnetism (`[P2]`, `[C]`, `[R]`):**
   - Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows of length $W = 16$ (`0` overflows), **Channel A** (valuation-vortex neutral Onsager clouds) is $100\%$ $d$-blind across all six `3x+d` maps ($\max|Z_{3x+d, A}| = 2.95$) and matches `Geom(1/2)` while separating `SyncVM3(0.25)` by $+26.46\sigma$.
   - On **Channel B** (MSB-carry vortex rings), carry-free $\mathbb{F}_2[t]$ collapses identically (`0 / 2,000` errors) to the exact regular Thomson 16-gon ($H_{\mathrm{Thomson}}(16) = -\frac{16\ln 16}{4\pi} = -3.530169602442$, $v_{\mathrm{BS}} = \frac{15}{4\pi} = 1.193662073189$, $|P^+| = 0$, $H_{\mathrm{neut}} = 0$, Havelock $\lambda_{\max}(16) = \frac{2\sqrt{34}}{\pi} = 3.712099267983$, $\text{err} = 4.44 \times 10^{-16}$).
   - All six `3x+d` maps obey the exact **17-interval Sturmian carry-vortex law** ($\max|Z_{\mathrm{Sturm}}| = 1.29$, $\max|Z_{3x+d, B}| = 1.48$: **$100\%$ bulk $d$-blindness**), while separating from every non-`3x+d` control by $35.84\sigma$ to $1{,}836.07\sigma$. Notably, Sturmian hyperuniformity drives the neutral Onsager clustering energy strictly **negative** ($H_{\mathrm{neut}} = -0.3918$, positive-temperature dipole pairing), whereas rate-matched i.i.d. carries `IID-Carry(a3)` flip sign to **positive** ($H_{\mathrm{neut}} = +0.0370$, $+78.43\sigma$ separation).
4. **All-413 Real Primitive Cycle Point-Vortex & Onsager Atlas (`[P3]`, `[C]`, `[R]`):**
   - Across all `413` canonical real primitive cycles (`6,017` non-trivial cyclic shifts, exact $SO(2)$-invariance verified with $\text{rot\_errs} = 0$, $\max\text{rel\_err} = 2.049 \times 10^{-14}$; virial $\max\text{rel\_err} = 1.122 \times 10^{-14}$; exact $\dot{I} = 0$ to $1.195 \times 10^{-13}$; `8/8` arrangement-sensitive observables with sorted-multiset positive control $+87.06\sigma$ on `O2_OnsClu` and $-60.49\sigma$ on `O7_RadShr`), the full 128-cell Stouffer $Z$-score matrix (`8` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$) produces **`0 / 128` Bonferroni exceedances** (`|Z| > 3.574` at $\alpha = 0.01$), and **`0 / 16`** in pooled `3x+d ALL StratB` ($\max|Z_P| = 0.97$, $\max|Z_G| = 1.92$).
   - **Elimination Verdict `[R]`:** 2D point-vortex hydrodynamics, Kirchhoff–Helmholtz energies, Biot–Savart kinematics, Kelvin-wave radial shear, Onsager negative-temperature clustering, and discrete NVG Kirchhoff–Routh Green-function energies are cleanly **refuted** as `3x + 1`-specific cycle obstructions.

---

## 1. Exact Mathematical Foundations & Proofs (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`)

### Theorem `[P1a]` (Kirchhoff–Helmholtz Conservation, Gröbli–Aref–Novikov Collapse, Thomson–Havelock $N = 7$ Transition & Onsager Negative Temperature)

Consider $N$ planar point vortices at distinct positions $z_j = x_j + i y_j \in \mathbb{C}$ ($j = 0, \dots, N-1$) with real circulations $\Gamma_j \in \mathbb{R} \setminus \{0\}$, evolving under the non-canonical Hamiltonian system
$$H = -\frac{1}{4\pi} \sum_{0 \le j < k < N} \Gamma_j \Gamma_k \ln |z_j - z_k|^2, \qquad \Gamma_j \dot{x}_j = \frac{\partial H}{\partial y_j}, \qquad \Gamma_j \dot{y}_j = -\frac{\partial H}{\partial x_j}.$$

1. **Exact Conservation Laws & Algebraic Virial Identity:**
   Computing derivatives directly yields $\dot{x}_j = -\frac{1}{2\pi}\sum_{k \neq j} \Gamma_k \frac{y_j - y_k}{|z_j - z_k|^2}$ and $\dot{y}_j = +\frac{1}{2\pi}\sum_{k \neq j} \Gamma_k \frac{x_j - x_k}{|z_j - z_k|^2}$, equivalently $\dot{z}_j^* = \frac{1}{2\pi i}\sum_{k \neq j} \frac{\Gamma_k}{z_j - z_k}$.
   - *Energy:* $\dot{H} = \sum_j \Gamma_j^{-1}\left(\frac{\partial H}{\partial x_j}\frac{\partial H}{\partial y_j} - \frac{\partial H}{\partial y_j}\frac{\partial H}{\partial x_j}\right) = 0$.
   - *Linear impulse* $P = \sum_j \Gamma_j z_j$: $\dot{P}_x = -\frac{1}{2\pi}\sum_{j \neq k} \Gamma_j\Gamma_k \frac{y_j - y_k}{|z_j - z_k|^2} = 0$ and $\dot{P}_y = \frac{1}{2\pi}\sum_{j \neq k} \Gamma_j\Gamma_k \frac{x_j - x_k}{|z_j - z_k|^2} = 0$ by antisymmetry under $j \leftrightarrow k$.
   - *Angular impulse* $I = \sum_j \Gamma_j |z_j|^2$: $\dot{I} = 2\sum_j \Gamma_j (x_j \dot{x}_j + y_j \dot{y}_j) = \frac{1}{\pi}\sum_{j \neq k} \Gamma_j\Gamma_k \frac{x_j y_k - y_j x_k}{|z_j - z_k|^2} = 0$ by antisymmetry of $x_j y_k - y_j x_k$.
   - *Algebraic virial identity:* Expanding $|z_j - z_k|^2 = |z_j|^2 + |z_k|^2 - 2\mathrm{Re}(z_j \bar{z}_k)$ gives
     $$L_{\mathrm{vir}} := \sum_{0 \le j < k < N} \Gamma_j \Gamma_k |z_j - z_k|^2 = \frac{1}{2} \sum_{j, k} \Gamma_j\Gamma_k \bigl(|z_j|^2 + |z_k|^2 - 2\mathrm{Re}(z_j\bar{z}_k)\bigr) = \Bigl(\sum_{j=0}^{N-1} \Gamma_j\Bigr) I - |P|^2.$$
     Because $I$ and $P$ are conserved, $L_{\mathrm{vir}}$ is conserved along every trajectory.

2. **Exact Gröbli–Aref–Novikov Self-Similar 3-Vortex Collapse:**
   For $N = 3$ with squared side lengths $s_{jk} = |z_j - z_k|^2$ and signed triangle area $A = \frac{1}{2}\bigl((x_2 - x_1)(y_3 - y_1) - (y_2 - y_1)(x_3 - x_1)\bigr)$, direct differentiation of $s_{12} = (x_1 - x_2)^2 + (y_1 - y_2)^2$ using the Biot–Savart velocities cancels the mutual $(1, 2)$ term and gives, cyclically in $(1, 2, 3)$,
   $$\frac{d s_{12}}{dt} = \frac{2 \Gamma_3 A}{\pi}\left(\frac{1}{s_{23}} - \frac{1}{s_{31}}\right), \qquad \frac{d s_{23}}{dt} = \frac{2 \Gamma_1 A}{\pi}\left(\frac{1}{s_{31}} - \frac{1}{s_{12}}\right), \qquad \frac{d s_{31}}{dt} = \frac{2 \Gamma_2 A}{\pi}\left(\frac{1}{s_{12}} - \frac{1}{s_{23}}\right).$$
   Under a self-similar scaling $s_{jk}(t) = \lambda(t)\, s_{jk}(0)$ with $\dot{\lambda} \neq 0$, conservation of $H(t) = H(0) - \frac{1}{4\pi}\bigl(\sum_{j<k}\Gamma_j\Gamma_k\bigr)\ln\lambda(t)$ requires the **harmonic circulation condition** $\sum_{j<k}\Gamma_j\Gamma_k = 0$, while multiplying $\dot{s}_{jk} = (\dot{\lambda}/\lambda) s_{jk}$ by $\Gamma_j \Gamma_k$ and summing forces $\dot{\lambda}\, L_{\mathrm{vir}} = 0 \implies L_{\mathrm{vir}} = 0$.
   Conversely, for $\Gamma = (2, 2, -1)$ (so $\sum_{j<k}\Gamma_j\Gamma_k = 4 - 2 - 2 = 0$), any non-isosceles triangle with $s_{23} + s_{31} = 2 s_{12}$ satisfies $L_{\mathrm{vir}} = 4 s_{12} - 2 s_{23} - 2 s_{31} = 0$ and has identical contraction ratios:
   $$\frac{\dot{s}_{12}}{s_{12}} = \frac{\dot{s}_{23}}{s_{23}} = \frac{\dot{s}_{31}}{s_{31}} = \frac{2 A(0)}{\pi}\,\frac{s_{23}(0) - s_{31}(0)}{s_{12}(0)\,s_{23}(0)\,s_{31}(0)} \equiv -\frac{1}{t_c},$$
   because $A(t)/s(t) = A(0)/s(0)$ is scale-invariant. Hence $\lambda(t) = 1 - t/t_c$ and $r_{jk}(t) = r_{jk}(0)\sqrt{1 - t/t_c}$ for all $t \in [0, t_c)$. In particular, the right triangle $z_1 = (\sqrt{2}, 0)$, $z_2 = (0, 0)$, $z_3 = (0, -1)$ has $s_{12} = 2$, $s_{23} = 1$, $s_{31} = 3$, $A(0) = 1/\sqrt{2}$, and exact finite collapse time
   $$t_c = \frac{3\pi}{\sqrt{2}} \approx 6.664324407237799.$$

3. **Exact Thomson–Havelock $N$-Vortex Polygon Stability Theorem:**
   Place $N \ge 3$ unit-circulation vortices ($\Gamma_j = 1$) at $\zeta_j = e^{2\pi i j / N}$ on the unit circle ($R = 1$). Using $\sum_{d=1}^{N-1} (1 - \omega^d)^{-1} = \frac{N-1}{2}$ ($\omega = e^{2\pi i / N}$), the configuration rotates rigidly with angular velocity $\Omega = \frac{N - 1}{4\pi}$. In the co-rotating frame $w_j = e^{-i\Omega t} z_j$, linearizing $w_j = \zeta_j (1 + \eta_j)$ yields
   $$\dot{\eta}_j^* = i\Omega\,\eta_j^* + \frac{i}{2\pi}\left[\left(\sum_{d=1}^{N-1}\frac{1}{(1-\omega^d)^2}\right)\eta_j + \sum_{d=1}^{N-1}\frac{1}{4\sin^2(\pi d/N)}\,\eta_{j+d}\right],$$
   since $\frac{\omega^d}{(1-\omega^d)^2} = -\frac{1}{4\sin^2(\pi d/N)}$. Differentiating $\ln\frac{z^N - 1}{z - 1}$ twice at $z = 1$ gives $C_0 := \sum_{d=1}^{N-1} (1 - \omega^d)^{-2} = -\frac{(N-1)(N-5)}{12}$, while inverting the discrete Laplacian on $\mathbb{Z}/N\mathbb{Z}$ gives $S_m := \sum_{d=1}^{N-1} \frac{\omega^{md}}{4\sin^2(\pi d/N)} = \frac{N^2 - 1}{12} - \frac{1}{2} m(N - m)$ for $0 \le m \le N-1$. Their sum simplifies cleanly to
   $$C_0 + S_m = \frac{N - 1 - m(N - m)}{2}.$$
   Expanding $\eta_j = a(t)\omega^{mj} + b^*(t)\omega^{-mj}$ produces the $2 \times 2$ mode matrix $M_m = \frac{i}{4\pi}\begin{pmatrix} -u & -(u-v) \\ u-v & u \end{pmatrix}$ with $u = N - 1$ and $v = m(N - m)$, whose trace is $0$ and determinant is $\frac{v(2u - v)}{(4\pi)^2}$. Thus every linearized eigenvalue $\lambda_m$ satisfies the **exact Thomson–Havelock formula**
   $$\lambda_m^2 = \frac{1}{(4\pi)^2}\, m(N - m)\bigl[m(N - m) - 2(N - 1)\bigr], \qquad m = 0, 1, \dots, N-1$$
   (scaling by $\Gamma^2 / R^4$ for general $\Gamma, R$). Maximizing $v = m(N - m)$ at $m = \lfloor N/2 \rfloor$:
   - For $N \in \{3, 4, 5, 6\}$: $v_{\max} \in \{2, 4, 6, 9\} < 2(N - 1) \in \{4, 6, 8, 10\}$, so $\lambda_m^2 < 0$ for all $m \ge 1$ (**linearly stable**).
   - At $N = 7$: $v_{\max} = 3 \cdot 4 = 12 = 2(7 - 1)$, so $\lambda_3^2 = \lambda_4^2 = 0$ (**exact neutral criticality**).
   - For every $N \ge 8$: $4\bigl(v_{\max} - 2(N - 1)\bigr)$ equals $(N - 4)^2 - 8 > 0$ (even $N$) or $(N - 1)(N - 7) > 0$ (odd $N$), so $\lambda_{\lfloor N/2 \rfloor}^2 > 0$ (**exponential instability**).
   Moreover, in local radial/tangential coordinates $\eta_j = r_j + i s_j$, $\dot{\mathbf{r}} = B\mathbf{s}$ and $\dot{\mathbf{s}} = C\mathbf{r}$ with commuting real symmetric circulants $B, C$, so the squared Cartesian Jacobian $J^2$ is orthogonally similar to $\mathrm{diag}(BC, CB)$ and is therefore **strictly real symmetric**.

4. **Onsager Bounded-Phase-Space Negative-Temperature Theorem in $\mathbb{D}$:**
   For $N$ neutral vortices ($N/2$ with $\Gamma = +1$, $N/2$ with $\Gamma = -1$) confined to the unit disk $\mathbb{D} = \{|z| < 1\}$ with impermeable wall, the method of images (image $-\Gamma_k$ at $1/\bar{z}_k$) yields the exact Kirchhoff–Routh Hamiltonian
   $$H_{\mathbb{D}} = -\frac{1}{4\pi}\sum_{0 \le j < k < N} \Gamma_j \Gamma_k \ln\frac{|z_j - z_k|^2}{|1 - z_j \bar{z}_k|^2} + \frac{1}{4\pi}\sum_{j=0}^{N-1} \Gamma_j^2 \ln(1 - |z_j|^2).$$
   Because $\mathbb{D}^N$ has finite Liouville volume $\pi^N < \infty$ while $H_{\mathbb{D}}$ is unbounded both below (opposite-sign pairs or wall-image pairing) and above (same-sign pairs approaching each other in the interior), the microcanonical density of states $\Omega(E) = \frac{d}{dE}\mathrm{Vol}(\{H_{\mathbb{D}} \le E\})$ integrates to $\pi^N$ over $(-\infty, +\infty)$ and vanishes as $|E| \to \infty$. Consequently the entropy $S(E) = \ln \Omega(E)$ attains a global maximum at finite $E_0$: $\beta(E) = S'(E) > 0$ for $E < E_0$ (favoring opposite-sign dipole pairs, $\bar{d}_{+-} < \bar{d}_{++}$) and **$\beta(E) < 0$ for $E > E_0$** (Onsager negative temperature, favoring same-sign macro-vortex clusters, $\bar{d}_{++} < \bar{d}_{+-}$). $\square$

---

### Theorem `[P1b]` ($2$-Adic Ruler-Word Rotational Rigidity & Prime-Affine Schreier Green-Function $d$-Invariance)

1. **$2$-Adic Ruler-Word Vortex Ring Rigidity:**
   For any odd $q$, odd $d$, and precision $k \ge 3$, let $N = 2^{k-1}$ and define the truncated $2$-adic ruler word $r_k^{(q,d)}(j) := \min\bigl(v_2(q(2j + 1) + d), \, k\bigr)$ for $j \in \mathbb{Z}/N\mathbb{Z}$. Let $2 j_0^{(q,d)} + 1 \equiv -q^{-1} d \pmod{2^k}$ be the unique odd root modulo $2^k$. Then
   $$q(2j + 1) + d \equiv q\bigl((2j + 1) - (2 j_0^{(q,d)} + 1)\bigr) = 2q\bigl(j - j_0^{(q,d)}\bigr) \pmod{2^k}.$$
   Since $q$ is odd, $r_k^{(q,d)}(j) = \min\bigl(1 + v_2(j - j_0^{(q,d)}), k\bigr) = r_k^{\mathrm{std}}\bigl((j - j_0^{(q,d)}) \bmod N\bigr)$ with exact mean $\bar{r}_k = \frac{2^k - 1}{2^{k-1}} = 2 - 2^{-(k-1)}$. Placing $N$ vortices at $z_j = e^{2\pi i j/N}$ with circulations $\Gamma_j = r_k^{(q,d)}(j)$ (or neutral $\tilde{\Gamma}_j = r_k^{(q,d)}(j) - \bar{r}_k$), changing $(q, d)$ induces an exact rigid planar rotation $z_j \mapsto e^{-2\pi i j_0/N} z_j$ combined with cyclic relabeling. Hence $H_{\mathrm{KH}}$, $I$, $\mathcal{Z}$, $\sum_j |\dot{z}_j|^2$, $|P|$, the full $2N$-eigenvalue spectrum of $\nabla^2 H$, and the full $2N$-eigenvalue spectrum of $J^T J$ are **identically invariant over all odd $(q, d)$**.

2. **Prime-Affine Schreier Discrete Green-Function $d$-Invariance:**
   For any odd prime $p \nmid 2q$ and any $d \not\equiv 0 \pmod p$, the simple undirected Schreier graph $\mathcal{S}_p^{(q,d)}(4)$ has vertex set $\mathbb{Z}/p\mathbb{Z}$ and edges $\{x, (qx + d)2^{-v} \bmod p\}$ for $v \in \{1, 2, 3, 4\}$ ($x \neq y$). The multiplicative bijection $\psi_d(x) = dx \bmod p$ satisfies $\psi_d(0) = 0$ and maps $y \equiv (qx + 1)2^{-v}$ bijectively onto $dy \equiv (q(dx) + d)2^{-v} \pmod p$, giving an exact graph isomorphism $\mathcal{S}_p^{(q,1)}(4) \xrightarrow{\sim} \mathcal{S}_p^{(q,d)}(4)$ fixing vertex $0$. Therefore its combinatorial Laplacian pseudoinverse $L_G^+$ (the discrete 2D surface Green's function) satisfies $(L_{G_d}^+)_{\psi_d(x), \psi_d(y)} = (L_{G_1}^+)_{x, y}$, locking the canonical origin-sink dipole energy $H_G^{(\mathrm{orig})} = \frac{1}{2}(\mathbf{1} - p e_0)^T L_G^+ (\mathbf{1} - p e_0) = \frac{p^2}{2}(L_G^+)_{0,0}$, the degree-anomaly energy $H_G^{(\mathrm{deg})} = \frac{1}{2}(\mathbf{d} - \bar{d}\mathbf{1})^T L_G^+ (\mathbf{d} - \bar{d}\mathbf{1})$, and the total resistance trace $\mathrm{tr}(L_G^+)$ **identically invariant over all $d \not\equiv 0 \pmod p$**. By contrast, when $d \equiv 0 \pmod p$ (Abelian `3x+p`), $0$ decouples and the component of $1$ in $\mathbb{F}_p^\times$ is a vertex-transitive Cayley graph, forcing $H_{\mathrm{ab}}^{(\mathrm{deg})} \equiv 0$. $\square$

---

### Theorem `[P2]` (Exact $\mathbb{F}_2[t]$ Thomson Uniform-Ring Collapse & Exact 17-Interval Sturmian Carry-Vortex Law)

For any carry sequence $c_0, \dots, c_{W-1} \in \mathbb{Z}_{\ge 1}$ with $C_j = \sum_{r=0}^{j-1} c_r$ and $C_{\mathrm{tot}} = \sum_{r=0}^{W-1} c_r$, place $W$ vortices at $z_j = e^{2\pi i C_j / C_{\mathrm{tot}}}$ with positive circulations $\Gamma_j^+ = c_j$ and neutral circulations $\tilde{\Gamma}_j = c_j - \bar{c}$.

1. **Exact $\mathbb{F}_2[t]$ Thomson Uniform-Ring Identity:**
   For the polynomial Collatz map $p \mapsto ((t+1)p + 1)/t^{v_t}$, $\deg((t+1)p + 1) = \deg(p) + 1$ identically, so $c_j \equiv 1$, $z_j = e^{2\pi i j/W}$, $\Gamma_j^+ \equiv 1$, and $\tilde{\Gamma}_j \equiv 0$. Using the cyclotomic identity $\prod_{m=1}^{W-1} |1 - e^{2\pi i m/W}| = \Phi_W(1) = W$ (where $\Phi_W(z) = \frac{z^W - 1}{z - 1}$), the unordered pairwise sum satisfies
   $$\sum_{0 \le j < k < W} \ln |e^{2\pi i j/W} - e^{2\pi i k/W}|^2 = \frac{1}{2} \sum_{j=0}^{W-1} \sum_{m=1}^{W-1} 2\ln |1 - e^{2\pi i m/W}| = W \ln W,$$
   yielding the **exact closed-form Thomson $W$-gon Kirchhoff–Helmholtz energy**
   $$H_{\mathrm{Thomson}}(W) = -\frac{W \ln W}{4\pi},$$
   together with $H_{\mathrm{neut}} \equiv 0$, constant Biot–Savart orbital speed $v_{\mathrm{BS}}^+ = \frac{W - 1}{4\pi}$, zero dipole $|P^+| = 0$, and Havelock maximum instability rate $\lambda_{\max}(W) = \frac{1}{4\pi}\sqrt{\lfloor W^2/4\rfloor\bigl(\lfloor W^2/4\rfloor - 2(W-1)\bigr)}$. For $W = 16$: $H_{\mathrm{Thomson}}(16) = -\frac{16\ln 16}{4\pi} = -\frac{16\ln 2}{\pi} \approx -3.530169602442$, $v_{\mathrm{BS}}^+ = \frac{15}{4\pi} \approx 1.193662073189$, and $\lambda_{\max}(16) = \frac{8\sqrt{34}}{4\pi} = \frac{2\sqrt{34}}{\pi} \approx 3.712099267983$. *(Note: for $W = 2$, $r^2 = 4$ gives $H = -\frac{\ln 4}{4\pi} = -\frac{2\ln 2}{4\pi}$; for $W = 3$, three sides of $r^2 = 3$ give $H = -\frac{3\ln 3}{4\pi}$, confirming the exact denominator $4\pi$.)*

2. **Exact 17-Interval Sturmian Carry-Vortex Law ($W = 16$):**
   At high altitude ($x \sim 2^{512}$), the Syracuse carry of $3x + d$ satisfies $c_r = 2 \iff \{\theta_0 + r\alpha_3\} \ge 1 - \alpha_3$ (up to $O(|d|/x) = O(2^{-500})$), where $\alpha_3 = \log_2 3 - 1$ and $\theta_0 = \{\log_2 x\} \sim \mathrm{Unif}[0, 1)$. The $W = 16$ thresholds $\tau_r = \{1 - (r+1)\alpha_3\}$ ($r = 0, \dots, 15$) partition $[0, 1)$ into exactly $W + 1 = 17$ intervals $[u_i, u_{i+1})$ of lengths $p_i = u_{i+1} - u_i$ ($\sum_{i=0}^{16} p_i = 1$), carrying $17$ pairwise distinct Sturmian words $\mathbf{c}^{(i)} \in \{1, 2\}^{16}$. Any carry-vortex observable $F(\mathbf{c})$ has exact high-altitude expectation $\mathbb{E}_{\mathrm{Sturm}}[F] = \sum_{i=0}^{16} p_i F(\mathbf{c}^{(i)})$, independent of $d$. $\square$

---

### Theorem `[P3]` (Exact Cyclic-Shift $SO(2)$-Invariance of Cycle Point-Vortex Observables `O1..O8`)

Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ be a primitive cycle valuation word with $S = \sum_{j=0}^{L-1} v_j$, $\bar{v} = S/L$, cumulative angles $\theta_j = 2\pi A_j / S$ ($A_j = \sum_{r=0}^{j-1} v_r$), $z_j = e^{i\theta_j}$, positive circulations $\Gamma_j^+ = v_j / \bar{v}$, and neutral circulations $\Gamma_j^0 = v_j - \bar{v}$ ($\mathcal{Z} = \sum (\Gamma_j^0)^2$). Under any cyclic shift $(R_s \mathbf{v})_j = v_{(j+s)\bmod L}$, the shifted cumulative sums satisfy $A'_j \equiv A_{(j+s)\bmod L} - A_s \pmod S$, hence
$$z'_j = e^{-i\theta_s}\, z_{(j+s)\bmod L}, \qquad \Gamma'_j = \Gamma_{(j+s)\bmod L}.$$
Therefore:
1. All pairwise distances $|z'_j - z'_k| = |z_{j+s} - z_{k+s}|$ are preserved identically, locking $H_{\mathrm{KH}}^+$ (`O1`) and $H_{\mathrm{KH}}^0 / \mathcal{Z}$ (`O2`);
2. Biot–Savart velocities transform covariantly as $\dot{z}'_j = e^{-i\theta_s} \dot{z}_{j+s}$, preserving $|\dot{z}'_j| = |\dot{z}_{j+s}|$ (`O3`, `O4`) and the radial velocity component $u_j^{\mathrm{rad}} = \mathrm{Re}(\dot{z}_j^+ \bar{z}_j)$ (`O7`, whose circulation-weighted sum $\dot{I} = 2\sum_j \Gamma_j^+ u_j^{\mathrm{rad}} = 0$ vanishes identically on every cycle and whose spread vanishes identically on any uniform Thomson ring);
3. Complex impulses rotate as $P' = e^{-i\theta_s} P$, preserving $|P^0|/\sqrt{L\mathcal{Z}}$ (`O5`) and $|P^+|/L$ (`O6`);
4. The cyclic shift $j \mapsto (j+s)\bmod L$ is an exact automorphism of the cyclic Natural Visibility Graph $\mathrm{NVG}(\mathbf{v})$, preserving $O_8 = \mathcal{Z}^{-1} (\boldsymbol{\Gamma}^0)^T L_{\mathrm{NVG}}^+ \boldsymbol{\Gamma}^0$. $\square$

---

## 2. Instrument 1 Verification Results (`inst1_vortex_hydro.c`, `[C]`)

Compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed under `ulimit -v 240000` and `timeout 12s`: **wall time `0.310 s`, `total_errs = 0`**.

### 2.1 First-Principles Point-Vortex Engine (`[1A-1]`–`[1A-4]`)

- **`[1A-1]` Kirchhoff–Helmholtz RK4 Conservation (20 random clouds, $N \in \{3, 4, 6, 8\}$, $T = 1.0$, $\Delta t = 5 \times 10^{-4}$):**
  - $\max|\Delta H| = 7.994 \times 10^{-15}$, $\max|\Delta P| = 2.357 \times 10^{-14}$, $\max|\Delta I| = 7.816 \times 10^{-14}$, $\max|\Delta L_{\mathrm{vir}}| = 9.663 \times 10^{-13}$, $\max|L_{\mathrm{vir}} - ((\sum \Gamma_j) I - |P|^2)| = 1.137 \times 10^{-13}$ (`errs = 0`).
- **`[1A-2]` Gröbli–Aref–Novikov Exact 3-Vortex Collapse ($\Gamma = (2, 2, -1)$, $t_c = 3\pi/\sqrt{2} = 6.664324407$):**
  - Adaptive RK4 (`46,049` steps to $t_{\mathrm{end}} = 0.999\,t_c$): $r_{23}(t_{\mathrm{end}})/r_{23}(0) = 0.031622777$ (exact $\sqrt{10^{-3}} = 0.031622777$), $\max|r_{jk}^2/r_{jk}(0)^2 - (1 - t/t_c)| = 1.189 \times 10^{-13}$, $\max|\Delta\text{Angle}| = 2.239 \times 10^{-11}$, $\max|\Delta H| = 7.570 \times 10^{-14}$, $\max|\Delta P| = 1.575 \times 10^{-14}$, $\max|\Delta I| = 5.418 \times 10^{-14}$.
  - Non-collapsing harmonic-nonzero control $\Gamma = (2, 2, -1.2)$ ($\sum_{j<k}\Gamma_j\Gamma_k = -0.8 \neq 0$) over $[0, 2 t_c]$: $\min r_{jk} = 0.436440$ (strictly bounded away from collapse), $|\Delta H| = 2.020 \times 10^{-14}$ (`errs = 0`).
- **`[1A-3]` Thomson–Havelock $N$-Vortex Polygon Stability ($N = 3 \dots 12$, unit circle, $\Gamma = 1$):**

| $N$ | $\max_{m\ge 1} \lambda_m^2$ (exact) | $\max_{m\ge 1} \lambda_m^2$ (num $J^2$) | Full-Spec Err | $\|J^2 - (J^2)^T\|_\infty$ | FD Jac Err | Stability Regime |
|---:|---:|---:|---:|---:|---:|:---|
| 3 | `-0.0253302959` | `-0.0253302959` | `2.429e-17` | `3.47e-18` | `1.13e-11` | `LINEARLY_STABLE` |
| 4 | `-0.0506605918` | `-0.0506605918` | `3.469e-17` | `6.94e-18` | `2.78e-11` | `LINEARLY_STABLE` |
| 5 | `-0.0759908877` | `-0.0759908877` | `8.327e-17` | `1.04e-17` | `3.83e-11` | `LINEARLY_STABLE` |
| 6 | `-0.0569931658` | `-0.0569931658` | `8.327e-17` | `2.08e-17` | `6.17e-11` | `LINEARLY_STABLE` |
| **7** | **`+0.0000000000`** | **`+0.0000000000`** | **`1.943e-16`** | **`4.16e-17`** | **`7.80e-11`** | **`CRITICAL_ZERO_MODE`** |
| 8 | `+0.2026423673` | `+0.2026423673` | `2.776e-16` | `8.33e-17` | `1.11e-10` | `UNSTABLE` |
| 9 | `+0.5066059182` | `+0.5066059182` | `8.882e-16` | `1.11e-16` | `1.10e-10` | `UNSTABLE` |
| 10 | `+1.1082004461` | `+1.1082004461` | `1.110e-15` | `1.67e-16` | `1.17e-10` | `UNSTABLE` |
| 11 | `+1.8997721933` | `+1.8997721933` | `1.776e-15` | `4.44e-16` | `1.15e-10` | `UNSTABLE` |
| 12 | `+3.1916172847` | `+3.1916172847` | `2.109e-15` | `3.33e-16` | `2.12e-10` | `UNSTABLE` |

- **`[1A-4]` Onsager Negative-Temperature Neutral Vortex Gas in Unit Disk $\mathbb{D}$ ($N = 8$: four $+1$, four $-1$, $M = 200{,}000$):**
  - RK4 disk dynamics verification: $|\Delta H_{\mathbb{D}}| = 2.276 \times 10^{-15}$, $|\Delta I_{\mathbb{D}}| = 8.882 \times 10^{-16}$.
  - Microcanonical entropy $S(E)$ peaks at $E_0 = -0.850$ ($\bar{E} = -0.796$, $\sigma_E = 0.308$) with $\beta(E < E_0) = +4.660 > 0$ and $\beta(E > E_0) = -3.277 < 0$.
  - Low-energy regime ($E < E_0 - \sigma_E$, $n = 20{,}327$, $\beta > 0$): $\bar{d}_{+-} = 0.93481 < \bar{d}_{++} = 1.00490$ ($\Delta = 0.07009$, **dipole pairing**).
  - High-energy regime ($E > E_0 + \sigma_E$, $n = 36{,}578$, $\beta < 0$): $\bar{d}_{++} = 0.78491 < \bar{d}_{+-} = 0.90599$ ($\Delta = 0.12108$, **same-sign Onsager clustering**).

### 2.2 $2$-Adic Ruler-Word & Prime-Affine Schreier Vortex Rigidity (`[1B-1]`, `[1B-2]`)

**`[1B-1]` $2$-Adic Ruler-Word Vortex Rings (`5` maps: `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):**

| $k$ | $N = 2^{k-1}$ | $H_{\mathrm{neut}}$ | $H_{\mathrm{pos}}$ | $\sum |\dot{z}_j^{\mathrm{neut}}|^2$ | `rel_dScal` | `rel_dHess` | `rel_dJTJ` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 4 | `+0.02757945` | `-1.32381360` | `0.03007973` | `1.441e-16` | `7.909e-17` | `1.579e-16` |
| 4 | 8 | `-0.31026881` | `-4.96430100` | `0.34750000` | `1.154e-16` | `9.133e-16` | `8.537e-16` |
| 5 | 16 | `-1.86161288` | `-15.11353861` | `4.03345384` | `5.179e-16` | `8.856e-16` | `3.428e-15` |
| 6 | 32 | `-6.83108503` | `-41.03822163` | `41.40850335` | `6.462e-16` | `1.726e-15` | `6.030e-15` |
| 7 | 64 | `-20.51393967` | `-103.91936767` | `385.28003443` | `6.307e-16` | `2.259e-15` | `7.584e-15` |

**`[1B-2]` Prime-Affine Schreier $\mathcal{S}_p^{(q,d)}(4)$ Discrete Green-Function Kirchhoff–Routh Energy (10 primes):**

| $p$ | $H_{\mathrm{orig}}(3x+1)$ | $H_{\mathrm{deg}}(3x+1)$ | $\mathrm{tr}(L^+)(3x+1)$ | $\max|\text{3-map}|$ | $H_{\mathrm{orig}}(5x+1)$ | $H_{\mathrm{orig}}(7x+1)$ | $\mathrm{tr}(L^+)(3x+p, n_{\mathrm{ab}})$ |
|---:|---:|---:|---:|---:|---:|---:|:---|
| 11 | `14.067856` | `1.492883` | `1.916438` | `1.243e-14` | `10.806152` | `13.991112` | `1.7409 (n=10, Hdeg=0)` |
| 13 | `15.700303` | `0.832986` | `2.005760` | `2.487e-14` | `21.488142` | `15.851180` | `1.8674 (n=12, Hdeg=0)` |
| 17 | `28.227249` | `2.669410` | `2.646939` | `4.619e-14` | `29.120117` | `29.306698` | `2.5368 (n=16, Hdeg=0)` |
| 19 | `48.064805` | `2.186452` | `3.456795` | `2.842e-14` | `37.192145` | `36.593525` | `2.4429 (n=18, Hdeg=0)` |
| 23 | `54.592016` | `2.592075` | `3.443899` | `4.974e-14` | `54.787767` | `71.445737` | `2.5688 (n=11, Hdeg=0)` |
| 29 | `89.629452` | `2.484576` | `4.416506` | `1.990e-13` | `88.620607` | `88.434410` | `4.3292 (n=28, Hdeg=0)` |
| 31 | `103.881069` | `2.357496` | `4.778500` | `9.948e-14` | `103.008063` | `105.752658` | `3.8275 (n=30, Hdeg=0)` |
| 37 | `155.307524` | `4.706623` | `5.697507` | `2.274e-13` | `149.655903` | `147.736096` | `5.3372 (n=36, Hdeg=0)` |
| 41 | `186.050044` | `2.758199` | `6.237293` | `2.274e-13` | `184.511921` | `187.257793` | `5.6217 (n=40, Hdeg=0)` |
| 43 | `203.423535` | `3.306294` | `6.508884` | `2.274e-13` | `218.549598` | `203.148923` | `5.8983 (n=42, Hdeg=0)` |

Exact 3-map $d$-invariance (`3x+1 == 3x-1 == 3x+5`) holds to `2.274e-13` across all 10 primes, with `10/10` separation from `5x+1`, `7x+1`, and Abelian `3x+p`.

---

## 3. Instrument 2 Verification Results (`inst2_bulk_vortex.c`, `[C]`)

Executed across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 16$, `0` overflows, `0` $\mathbb{F}_2[t]$ Thomson errors): **wall time `0.088 s`, `total_errs = 0`**.

- **Exact `[P2]` Analytical Benchmarks ($W = 16$):**
  - $\mathbb{F}_2[t]$ Thomson 16-gon: $H_{\mathrm{exact}} = -3.530169602442$, $v_{\mathrm{BS}} = 1.193662073189$, $|P^+| = 0$, $H_{\mathrm{neut}} = 0$, Havelock $\lambda_{\max}(16) = 3.712099267983$ ($\text{err} = 4.44 \times 10^{-16}$).
  - Exact 17-interval Sturmian carry-vortex law (`17/17` distinct words): $\mathbb{E}[H_{\mathrm{KH}}^+] = -8.991721 \pm 0.346122$, $\mathbb{E}[H_{\mathrm{neut}}] = -0.391838 \pm 0.035027$, $\mathbb{E}[v_{\mathrm{BS}}^+] = 1.974357 \pm 0.033967$, $\mathbb{E}[|P^+|] = 0.082391 \pm 0.030656$.

### 3.1 Channel A (Valuation-Vortex Neutral Cloud) & Channel B (MSB-Carry Vortex Ring)

| Ensemble | Ch.A $H_{\mathrm{KH}}$ ($Z$) | Ch.A $H_{\mathrm{KH}}/\mathcal{Z}$ ($Z$) | Ch.A $v_{\mathrm{BS}}$ ($Z$) | Ch.B $H_{\mathrm{KH}}^+$ ($Z$) | Ch.B $H_{\mathrm{neut}}$ ($Z$) | Ch.B $v_{\mathrm{BS}}^+$ ($Z$) | Ch.B $|P^+|$ ($Z$) | $\max|Z_{\mathrm{Sturm}}|$ |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `+0.5475 (+0.00)` | `+0.0169 (+0.00)` | `1.3208 (+0.00)` | `-9.0017 (+0.00)` | `-0.3908 (+0.00)` | `1.9752 (+0.00)` | `0.0824 (+0.00)` | `1.29` |
| `3x-1` | `+0.4871 (-0.87)` | `+0.0153 (-0.88)` | `1.3043 (-0.83)` | `-8.9903 (+1.04)` | `-0.3923 (-1.28)` | `1.9743 (-0.91)` | `0.0820 (-0.42)` | `0.54` |
| `3x+5` | `+0.5910 (+0.57)` | `+0.0167 (-0.09)` | `1.3024 (-0.94)` | `-8.9864 (+1.39)` | `-0.3922 (-1.25)` | `1.9738 (-1.31)` | `0.0817 (-0.75)` | `1.01` |
| `3x-5` | `+0.5674 (+0.27)` | `+0.0171 (+0.11)` | `1.3023 (-0.93)` | `-8.9854 (+1.48)` | `-0.3917 (-0.74)` | `1.9737 (-1.45)` | `0.0827 (+0.26)` | `0.90` |
| `3x+7` | `+0.4810 (-0.94)` | `+0.0143 (-1.38)` | `1.3062 (-0.75)` | `-8.9931 (+0.78)` | `-0.3920 (-1.05)` | `1.9746 (-0.63)` | `0.0823 (-0.12)` | `0.26` |
| `3x+11` | `+0.5460 (-0.02)` | `+0.0170 (+0.03)` | `1.2649 (-2.95)` | `-8.9886 (+1.19)` | `-0.3918 (-0.91)` | `1.9740 (-1.13)` | `0.0823 (-0.12)` | `0.44` |
| `5x+1` | `+0.5582 (+0.15)` | `+0.0189 (+1.04)` | `1.2994 (-1.10)` | `-19.0992 (-866.26)` | `-0.2678 (+156.35)` | `2.8000 (+835.44)` | `0.0879 (+6.16)` | `1305.95` |
| `7x+1` | `+0.5437 (-0.05)` | `+0.0173 (+0.17)` | `1.3021 (-0.97)` | `-27.9474 (-1836.07)` | `-0.1545 (+263.59)` | `3.3743 (+1597.39)` | `0.0416 (-47.18)` | `2449.21` |
| `F_2[t]` | `+0.5593 (+0.17)` | `+0.0178 (+0.43)` | `1.2829 (-1.95)` | `-3.5302 (+701.53)` | `+0.0000 (+501.49)` | `1.1937 (-1018.82)` | `0.0000 (-120.61)` | `1027.88` |
| `SyncVM3(0.25)` | `+0.1452 (-3.37)` | `+0.0035 (-7.40)` | `2.2368 (+26.46)` | `-9.0070 (-0.28)` | `-0.3009 (+35.84)` | `1.9679 (-3.81)` | `0.1489 (+32.75)` | `116.12` |
| `Geom(1/2)` | `+0.5941 (+0.68)` | `+0.0191 (+1.14)` | `1.3111 (-0.50)` | `-8.1631 (+27.31)` | `+0.0441 (+78.65)` | `1.8422 (-38.28)` | `0.3131 (+59.90)` | `556.59` |
| `IID-Carry(a3)` | `+0.4857 (-0.86)` | `+0.0168 (-0.05)` | `1.3118 (-0.46)` | `-9.0736 (-2.26)` | `+0.0370 (+78.43)` | `1.9428 (-9.60)` | `0.2823 (+59.49)` | `547.49` |

**Key Bulk Finding (`[C]`, `[R]`):** All six `3x + d` ensembles are statistically indistinguishable ($\max|Z_{3x+d, A}| = 2.95$, $\max|Z_{3x+d, B}| = 1.48$, $\max|Z_{\mathrm{Sturm}}| = 1.29$), proving $100\%$ high-altitude bulk $d$-blindness. Meanwhile, the neutral Onsager clustering energy $H_{\mathrm{neut}}$ exposes a sharp structural phase contrast: Sturmian carries are **hyperuniform / antiferromagnetic** ($H_{\mathrm{neut}} = -0.3918 < 0$, positive-temperature dipole pairing), whereas rate-matched random carries `IID-Carry(a3)` undergo Poisson clumping and flip sign ($H_{\mathrm{neut}} = +0.0370 > 0$, $+78.43\sigma$ Welch / $547.49\sigma$ Sturmian separation).

---

## 4. Instrument 3 Verification Results: All-413 Cycle Atlas (`inst3_cycle_vortex.c`, `[C]`)

Executed on the canonical `413`-cycle census ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$, `neg3_StratA = 0`, $\max L = 167$, $\max S = 393$, `6,017` non-trivial cyclic shifts, $M_{\mathrm{null}} = 300$ draws per cycle per null): **wall time `3.868 s`, `total_errs = 0`**.

### 4.1 Self-Audits & Positive Control (`[C]`)

- **Exact Thomson Uniform-Ring Identities ($L \in \{5, 7, 12, 24, 50\}$):** $\max\text{err} = 1.005 \times 10^{-14}$.
- **Discrete NVG Green-Function PCG vs Exact Cholesky (`137` cycles $L \ge 15$):** $\max\text{err} = 2.220 \times 10^{-16}$.
- **Exact Virial Identity & Angular-Impulse Rate (all `413` cycles):** $\max\text{rel\_err}(L_{\mathrm{vir}}) = 1.122 \times 10^{-14}$, $\max|\dot{I}| = 1.195 \times 10^{-13}$.
- **Exact Cyclic $SO(2)$-Invariance (`6,017` shifts across all `413` cycles):** $\max\text{rel\_err} = 2.049 \times 10^{-14}$, `rot_errs = 0`.
- **Arrangement Sensitivity & Sorted-Multiset Positive Control (`407` non-trivial multisets):** **`8 / 8` observables genuinely arrangement-sensitive**, with massive positive-control Stouffer $Z$-scores (sorting valuations puts high-vorticity states on one arc of $S^1$, inducing artificial Onsager negative-temperature condensation):
  - `O1_HposEx = -60.3`, `O2_OnsClu = +87.1`, `O3_BSposR = -49.7`, `O4_BSneuS = +6.5`, `O5_DipNeu = +53.9`, `O6_ComPos = +37.4`, `O7_RadShr = -60.5`, `O8_NVGGrn = +17.5` ($\min|Z_{\mathrm{pos}}| = 6.51$, $\max|Z_{\mathrm{pos}}| = 87.06$).

### 4.2 Full 128-Cell Stouffer $Z$-Score Atlas (Bonferroni $\alpha = 0.01$ Threshold: $|Z| > 3.574$)

**Null 1: Multiset Permutation $\mathcal{P}(\mathbf{v})$ (`0 / 64` Bonferroni exceedances)**

| Stratum ($n$) | `O1_HposEx` | `O2_OnsClu` | `O3_BSposR` | `O4_BSneuS` | `O5_DipNeu` | `O6_ComPos` | `O7_RadShr` | `O8_NVGGrn` |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d(d>0) StratA` (92) | `-1.72` | `+2.05` | `-1.38` | `-0.95` | `+2.68` | `+2.22` | `-1.21` | `+0.17` |
| `3x+d(d>0) StratB` (39) | `+0.95` | `-1.20` | `+0.70` | `-0.51` | `-0.80` | `-0.42` | `+0.76` | `-0.10` |
| `3x+d(d<0) StratB` (75) | `-0.19` | `+0.30` | `+0.41` | `-0.83` | `+0.89` | `+0.81` | `+0.53` | `+0.84` |
| `5x+d(d>0) StratA` (34) | `-1.14` | `+0.97` | `-0.63` | `-0.84` | `+1.32` | `+1.14` | `-0.59` | `-1.04` |
| `5x+d(d>0) StratB` (74) | `-0.59` | `+1.00` | `-0.82` | `+1.47` | `+1.26` | `+0.87` | `-0.69` | `+2.55` |
| `5x+d(d<0) ALL` (31) | `-0.97` | `+1.54` | `-0.16` | `+0.55` | `+2.20` | `+1.59` | `+0.04` | `+2.23` |
| `7x+d StratA` (14) | `+0.79` | `-0.70` | `+0.12` | `+1.19` | `-1.56` | `-1.59` | `+0.02` | `+0.62` |
| `7x+d StratB` (48) | `-1.56` | `+1.61` | `-1.62` | `+0.44` | `+1.50` | `+1.30` | `-1.58` | `-0.37` |
| **`3x+d ALL StratB` (114)** | **`+0.40`** | **`-0.45`** | **`+0.74`** | **`-0.97`** | **`+0.25`** | **`+0.41`** | **`+0.87`** | **`+0.62`** |

**Null 2: Conditioned Geometric Composition $\mathcal{G}(L, S)$ (`0 / 64` Bonferroni exceedances)**

| Stratum ($n$) | `O1_HposEx` | `O2_OnsClu` | `O3_BSposR` | `O4_BSneuS` | `O5_DipNeu` | `O6_ComPos` | `O7_RadShr` | `O8_NVGGrn` |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d(d>0) StratA` (92) | `-1.08` | `+2.06` | `-0.43` | `-1.49` | `+2.83` | `+2.24` | `-0.19` | `-0.22` |
| `3x+d(d>0) StratB` (41) | `+3.10` | `-0.82` | `+1.82` | `-0.58` | `-0.45` | `+1.88` | `+1.59` | `-0.57` |
| `3x+d(d<0) StratB` (78) | `+0.13` | `+0.25` | `-0.05` | `-0.52` | `+0.82` | `+0.14` | `+0.04` | `+1.16` |
| `5x+d(d>0) StratA` (34) | `+0.81` | `+1.11` | `+1.31` | `-0.07` | `+1.51` | `+2.52` | `+1.04` | `-1.33` |
| `5x+d(d>0) StratB` (74) | `-0.84` | `+0.94` | `-0.95` | `+1.31` | `+1.42` | `-0.59` | `-0.82` | `+2.73` |
| `5x+d(d<0) ALL` (31) | `+0.16` | `+1.57` | `+0.77` | `+0.31` | `+2.37` | `+1.71` | `+0.68` | `+0.65` |
| `7x+d StratA` (14) | `-0.45` | `-0.90` | `+0.36` | `+1.43` | `-1.60` | `-0.97` | `+0.30` | `+0.61` |
| `7x+d StratB` (48) | `-1.54` | `+1.86` | `-2.63` | `-1.41` | `+1.70` | `-0.52` | `-2.57` | `+0.18` |
| **`3x+d ALL StratB` (119)** | **`+1.92`** | **`-0.28`** | **`+1.02`** | **`-0.77`** | **`+0.40`** | **`+1.21`** | **`+0.96`** | **`+0.59`** |

**Diagnostic Audit of Extreme Non-Bonferroni Cells (`[C]`):**
- Total Bonferroni exceedances across the entire atlas: **`0 / 128`** (`0 / 64` under $\mathcal{P}(\mathbf{v})$, `0 / 64` under $\mathcal{G}(L, S)$, and `0 / 16` in pooled `3x+d ALL StratB`).
- The single largest cell in `3x+d StratB` is `O1_HposEx` in `3x+d(d>0) StratB` under $\mathcal{G}(L, S)$ (`Z = +3.10 < 3.574`), which immediately collapses to `Z = +0.95` once conditioned on the multiset $\mathcal{P}(\mathbf{v})$ and to `Z = +1.92` when pooled across all `3x+d StratB`. This mild non-significant upward shift reflects the small-ratio low-variance multiset effect of short $d > 0$ cycles ($n = 41$ vs $39$, including two trivial near-uniform multisets), not cyclic arrangement structure.

---

## 5. Final Verdict & Replay Certification

- **Replay Command:** `bash replay.sh` — compiles all 3 C11 binaries (`inst1_vortex_hydro.c`, `inst2_bulk_vortex.c`, `inst3_cycle_vortex.c`) with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, enforces `ulimit -v 240000` and `timeout 12s` per binary, exits `0` with `0` errors across all theorems and self-audits in **`5.630 s`** total wall time (`0.310 s` + `0.088 s` + `3.868 s` plus compilation).
- **Epistemic Verdict (`[R]`):** Continent **`C461` (2D Point-Vortex Hydrodynamics, Elimination Filter Test `488`)** is cleanly **REFUTED** as a `3x + 1`-specific Collatz cycle obstruction. Exact $2$-adic ruler shift symmetry (`[P1b]`), exact prime-affine Schreier scaling isomorphism (`[P1b]`), exact 17-interval Sturmian carry-vortex $d$-blindness (`[P2]`), and the `0 / 128` Bonferroni null result across all 413 real primitive cycles (`[P3]`) establish that neither Kirchhoff–Helmholtz logarithmic energy, Biot–Savart vortex kinematics, Kelvin-wave radial shear, Onsager negative-temperature clustering, nor discrete NVG Kirchhoff–Routh Green-function energy detects any cycle-forbidding signature separating `3x + 1` from `3x + d` ($d \neq 1$).


---

# Wave 199A-B (`C462`, Elimination Filter Test `489`) — Contact Geometry, Legendrian Knots, Chekanov–Pushkar Normal Rulings & Chekanov–Eliashberg Legendrian Contact Homology on the Collatz Conjecture

**Continent:** `C462` — 3D Contact Geometry $(\mathbb{R}^3, \xi_{\mathrm{std}} = \ker(dz - y\,dx))$, Legendrian Knots, Classical Front Invariants $(tb, r)$, Chekanov–Pushkar Normal Rulings $R_L(z)$, and Chekanov–Eliashberg Legendrian Contact Homology (LCH DGA $(\mathcal{A}(L), \partial)$, $\mathbb{F}_q$-Augmentations, Linearized Homology $LCH_*^\varepsilon(L)$)  
**Status & Verdict:** **`[R]` (REFUTED AS A COLLATZ OBSTRUCTION MECHANISM)** — Strictly positive structural theorems `[P1a]`, `[P1b]`, `[P2]`, `[P3]` proved and computationally verified with `0` self-test errors across all three C11 instruments (`replay.sh` total wall time `9.400 s`, exit `0`), while establishing complete $d$-blindness in the 512-bit bulk (`max |Z| = 1.497 < 3.0`), exact $2$-adic and prime-affine Legendrian isotopy rigidity (`0.00e+00` discrepancies), and complete flatness across all `212` real primitive `3x+d` cycles (`0/48` cells $\ge 3.574$, `max |Z_P| = 1.746`, `max |Z_G| = 1.274`).

---

## Executive Summary

We test whether the non-classical, strictly contact-topological invariants of 3D Contact Geometry $(\mathbb{R}^3, \xi_{\mathrm{std}} = \ker(dz - y\,dx))$ and the contact solid torus $J^1(S^1)$ — specifically Thurston–Bennequin number $tb(L)$, rotation number $r(L)$, Chekanov–Pushkar normal ruling polynomials $R_L(z)$ (strictly finer than $(tb, r)$), and the Chekanov–Eliashberg Legendrian Contact Homology DGA $(\mathcal{A}(L), \partial)$ with its $\mathbb{F}_q$-augmentation counts and linearized homology Poincaré polynomials $P_\varepsilon(t)$ — distinguish Collatz (`3x + 1`) dynamics or obstruct primitive cycles relative to mandatory controls (`3x - 1`, `3x + 5`, `3x - 5`, `3x + 7`, `3x + 11`, `5x + 1`, `7x + 1`, carry-free $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)`, and rate-matched `IID-Carry(a3)`).

1. **First-Principles Contact & LCH Engine Verified to `0` Errors (`[P1a]`, `[C]`):** Built a general pure-plat front invariant engine (`inst1_contact_lch.c`) computing $(tb, r)$, Maslov potentials $\mu$, exact Jones polynomials $V(t)$, Chekanov–Pushkar $\mathbb{Z}$-graded / $2$-graded / ungraded ruling polynomials $(R_Z, R_2, R_U)$, and the full noncommutative $\mathbb{F}_2$ Chekanov–Eliashberg LCH DGA $(\mathcal{A}(L), \partial)$ via Ng's plat resolution. Across all `7` benchmark Legendrian knots — maximal unknot, positive/negative stabilized unknots $S_\pm(U)$, maximal right-handed trefoil $3_1^+$, maximal figure-eight $4_1$, and **both Chekanov $m(5_2)$ non-isotopic Legendrian twins $L_1, L_2$** — we verify exact $\partial^2 = 0$ (`0` errors), exact grading (`0` errors), exact linearized $(\partial_1^\varepsilon)^2 = 0$, Sabloff duality, Euler characteristic $P_\varepsilon(-1) = tb$, Fuchs–Ishkhanov augmentation–ruling equivalence, and the exact Ng–Rutherford–Shende–Sivek–Zaslow (NRSSZ) identity over both $\mathbb{F}_2$ and $\mathbb{F}_4$ (`0` errors). The engine cleanly separates Chekanov's $m(5_2)$ twins despite identical smooth Jones polynomial $V_{m(5_2)}(t) = t - t^2 + 2t^3 - t^4 + t^5 - t^6$, identical $(tb, r) = (+1, 0)$, and identical $2$-graded ruling polynomial $R_2(z) = 1 + z^2$: $R_Z(L_1) = 1 + z^2$ with $\{P_\varepsilon(t)\} = \{t + 2\}$ (`6` $\mathbb{F}_2$-augmentations) versus $R_Z(L_2) = 1$ with $\{P_\varepsilon(t)\} = \{t^2 + t + t^{-2}\}$ (`2` $\mathbb{F}_2$-augmentations).
2. **Iwahori–Hecke Transfer Representation & $2$-Adic / Prime-Affine Contact Rigidity (`[P1a]`, `[P1b]`, `[C]`):** Proved that normal rulings of any positive $N$-strand rainbow Legendrian closure $\widehat{\beta}_{\mathrm{Leg}} \subset (\mathbb{R}^3, \xi_{\mathrm{std}})$ or cylindrical closure $\widehat{\beta}_{\mathrm{cyl}} \subset J^1(S^1)$ are governed by the exact Iwahori–Hecke algebra $H_N(q)$ action ($z = q^{1/2} - q^{-1/2}$) on $\mathbb{Z}[z][S_N]$ (cross-checked against the full $(2N-1)!!$-pairing DP on `100` random braids for $N \in \{3, 4\}$ with `0` errors). Using this, we prove and verify `0.00e+00` discrepancy across all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) on $2$-adic ruler-word cylindrical braids ($k = 3 \dots 6$) and `0.00e+00` discrepancy across `3x+1 == 3x-1 == 3x+5` on prime-affine Schreier braids across all `10` primes $p \in [11, 43]$ (with `10/10` separation from `5x+1`, `7x+1`, and Abelian `3x+p`).
3. **512-Bit Bulk Ensembles: Exact $\mathbb{F}_2[t]$ Fibonacci Collapse, Exact 17-Interval Sturmian Law & Complete $d$-Blindness (`[P2]`, `[C]`):** Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows (`0` overflows), carry-free $\mathbb{F}_2[t]$ collapses exactly to $R_{\widehat{\sigma_1^{16}}}(1) = F_{17} = 1597$ (`0` error) and alternating $(\sigma_1 \sigma_2)^8$ (`B_split = 0.00000`, `-874.12\sigma` from `3x+1`). All six `3x+d` ensembles agree with the exact analytical `17`-interval Sturmian Legendrian ruling distribution (`max |Z| = 1.389`) and are `100%` bulk $d$-blind (`max |Z| = 1.497 < 3.0` across all `40` pairs), while cleanly separating from `5x+1` (`+864.93\sigma`), `7x+1` (`+1583.44\sigma`), $\mathbb{F}_2[t]$ (`-874.12\sigma`), `SyncVM3(0.25)` (`+36.39\sigma`), `Geom(1/2)` (`-29.76\sigma`, `+30.77\sigma`), and rate-matched `IID-Carry(a3)` (`+31.22\sigma` via Sturmian half-split contact asymmetry).
4. **All-413 Real Primitive Cycle Atlas: Complete Flatness on `3x+d` and Diagnosed Short-Cycle `7x - |d|` Clustering (`[P3]`, `[C]`, `[R]`):** Across all `413` primitive cycles (`q in {3, 5, 7}`, odd `|d| <= 199`, `x_min <= 200,000`, `L >= 5`, `0` negative-$d$ `3x+d` StratA), our `8` exact-cyclic-invariant cylindrical Contact/LCH observables (`rot_errs = 0` across all `6,017` non-trivial shifts, `max |diff| = 3.48e-09`; `8/8` arrangement sensitivity; sorted-multiset positive control `max |Z_pos| = 193,435.14`) yield **`0/48` Bonferroni hits across all `3x+d` strata** (`max |Z_P| = 1.746`, `max |Z_G| = 1.274`; pooled `3x+d ALL StratB` `n = 120`: `max |Z| = 1.48`). Only `4/128` cells exceed `3.574`, all confined to `7x+d (d<0)` on magnitude-coupled `O6` (`-5.20\sigma` / `-4.33\sigma`) and its parity-deficit derivative `O8` (`-4.45\sigma` / `-4.27\sigma`), completely explained by short-cycle ($L \le 7$, `n = 37`) unimodal climb-and-crash clustering (`10` adjacent `(1,1)` pairs vs `5.00` expected; `L >= 8` is flat at `-0.72\sigma` / `-0.93\sigma`).

---

## 1. Exact Mathematical Foundations & Proofs

### Theorem `[P1a]` (Positive-Braid Rainbow Closure, Iwahori–Hecke Transfer Representation & Exact Fibonacci Collapse)

**Statement `[P1a]`:** Let $\beta = \sigma_{i_1} \sigma_{i_2} \cdots \sigma_{i_m} \in B_N^+$ ($i_s \in \{1, \dots, N-1\}$) be a positive $N$-strand braid of word length $m = \ell(\beta)$, and let $\widehat{\beta}_{\mathrm{Leg}} \subset (\mathbb{R}^3, \xi_{\mathrm{std}})$ be its canonical rainbow Legendrian front closure ($N$ nested left cusps pairing top strand $j \in \{0, \dots, N-1\}$ with bottom strand $2N-1-j$, crossings $\sigma_{i_s}$ acting on top strands $\{0, \dots, N-1\}$, and $N$ nested right cusps pairing $j$ with $2N-1-j$). Then:
1. **Classical Invariants:** Every component of $\widehat{\beta}_{\mathrm{Leg}}$ has rotation number $r_c = 0$, so $r(\widehat{\beta}_{\mathrm{Leg}}) = 0$, and $tb(\widehat{\beta}_{\mathrm{Leg}}) = m - N$. Moreover, every crossing has Maslov grading $0$, so the $\mathbb{Z}$-graded, $2$-graded, and ungraded Chekanov–Pushkar normal ruling polynomials coincide: $R_Z = R_2 = R_U$.
2. **Exact Iwahori–Hecke Representation:** The reachable strand pairings at every regular vertical slice are in bijection with permutations $w \in S_N$ (pairing top strand $j$ to bottom strand $N + w(j)$), starting and ending at the longest element $w_0 = (N-1, \dots, 0)$. The Chekanov–Pushkar crossing transfer operator $T(\sigma_k; z)$ acts on $\mathbb{Z}[z][S_N]$ by
   $$T(\sigma_k; z)\, e_w = \begin{cases} e_{w s_k} + z\, e_w, & \text{if } w(k-1) > w(k), \\ e_{w s_k}, & \text{if } w(k-1) < w(k), \end{cases}$$
   satisfying the exact Iwahori–Hecke algebra $H_N(q)$ relations (with $z = q^{1/2} - q^{-1/2}$):
   $$T(\sigma_k; z)^2 = z\, T(\sigma_k; z) + I, \qquad T(\sigma_k; z) T(\sigma_{k+1}; z) T(\sigma_k; z) = T(\sigma_{k+1}; z) T(\sigma_k; z) T(\sigma_{k+1}; z),$$
   and $T(\sigma_k; z)^v = f_v(z) T(\sigma_k; z) + f_{v-1}(z) I$ for every integer $v \ge 1$, where $f_0(z) = 0, f_1(z) = 1, f_v(z) = z f_{v-1}(z) + f_{v-2}(z)$ are the Fibonacci polynomials. The rainbow ruling polynomial is
   $$R_{\widehat{\beta}_{\mathrm{Leg}}}(z) = z^{-(N-1)} \big\langle e_{w_0}, \, T(\sigma_{i_m}; z) \cdots T(\sigma_{i_1}; z)\, e_{w_0} \big\rangle,$$
   which is always nonzero with exact degree $\deg_z R_{\widehat{\beta}_{\mathrm{Leg}}}(z) = m - (N - 1)$.
3. **Exact 2-Strand / Disjoint-Unknot Fibonacci Law:** For $\beta = \sigma_1^m \in B_N^+$ ($N \ge 2$),
   $$R_{\widehat{\sigma_1^m}}(z) = z^{-(N-1)} f_{m+1}(z), \qquad R_{\widehat{\sigma_1^m}}(1) = F_{m+1}, \qquad \deg_z R_{\widehat{\sigma_1^m}}(z) = m - N + 1,$$
   where $F_1 = 1, F_2 = 1, F_3 = 2, \dots$ are the Fibonacci numbers (e.g., for $N = 2, m = 3$: maximal right-handed trefoil $3_1^+$ has $tb = 3 - 2 = +1$, $R_{3_1^+}(z) = z^{-1}(z^3 + 2z) = 2 + z^2$, $R(1) = F_4 = 3$; for $N = 3, m = 16$: $R_{\widehat{\sigma_1^{16}}}(1) = F_{17} = 1597$, $\deg_z = 14$).

**Proof `[P1a]`:**
1. Orient all $N$ top strands left-to-right ($\to$) and all $N$ bottom strands right-to-left ($\leftarrow$). At every left cusp $(j, 2N-1-j)$, the curve enters along the lower strand ($\leftarrow$) and exits along the upper strand ($\to$), giving $N$ upward cusps ($U = N$); at every right cusp, the curve enters along the upper strand ($\to$) and exits along the lower strand ($\leftarrow$), giving $N$ downward cusps ($D = N$). Since each component alternates strictly between top and bottom arcs, each component individually has equal upward and downward cusps, so $r_c = 0$ and $r = \frac{1}{2}(D - U) = 0$. At every crossing $\sigma_k$ on top strands, the over-strand ($\searrow$, smaller slope $y = dz/dx$) and under-strand ($\nearrow$, larger slope) are both oriented left-to-right, so $\det(\vec{v}_{\mathrm{over}}, \vec{v}_{\mathrm{under}}) = \det((1,-1),(1,1)) = +2 > 0$, making all $m$ crossings positive ($\mathrm{writhe} = +m$) and $tb = \mathrm{writhe} - N = m - N$. Assigning Maslov potential $\mu = 1$ to all top strands and $\mu = 0$ to all bottom strands satisfies $\mu(\text{upper}) = \mu(\text{lower}) + 1$ at all $2N$ cusps, so every top-strand crossing has grading $|c| = 1 - 1 = 0$, whence $R_Z = R_2 = R_U$.
2. Initially $\pi_{\mathrm{init}}(j) = 2N - 1 - j = N + w_0(j)$ pairs every top strand with a bottom strand. Crossing top strands $(k-1, k)$ never pairs two top strands, so by induction every reachable pairing is $\pi_w(j) = N + w(j)$ for some $w \in S_N$. At crossing $\sigma_k$ between $c = k-1$ and $c+1 = k$, the partners are $p = N + w(k-1) > c+1$ and $q = N + w(k) > c+1$. No-switch conjugates $\pi_w$ by $(c, c+1)$, mapping $w \mapsto w s_k$. A switch is Chekanov–Pushkar normal iff the intervals $[c, p]$ and $[c+1, q]$ are disjoint or nested; since both $p, q > c+1$, nesting $[c+1, q] \subset [c, p]$ holds iff $q < p \iff w(k-1) > w(k)$. This yields the exact operator $T(\sigma_k; z)$. Direct evaluation on $e_w$ verifies $T_k^2 e_w = z T_k e_w + e_w$ in both cases $w(k-1) \lessgtr w(k)$, and induction on $v$ yields $T_k^v = f_v(z) T_k + f_{v-1}(z) I$. The braid relation $T_k T_{k+1} T_k = T_{k+1} T_k T_{k+1}$ follows from the standard Matsumoto/Iwahori–Hecke presentation on $S_N$. Finally, since $w_0(k-1) > w_0(k)$ for every $k \in \{1, \dots, N-1\}$, switching at every crossing keeps the ruling at $w_0$ with weight $z^m$, giving the unique top-degree term $z^{m - (N-1)}$ in $R_{\widehat{\beta}_{\mathrm{Leg}}}(z) = \sum_\rho z^{s(\rho) - N + 1}$.
3. For $\beta = \sigma_1^m \in B_N^+$, strands $2, \dots, N-1$ never cross, so $w$ remains restricted to the 2-element coset $\{w_0, w_0 s_1\}$ where $T(\sigma_1; z)$ acts by the $2 \times 2$ matrix $\begin{pmatrix} z & 1 \\ 1 & 0 \end{pmatrix}$. By induction, $\begin{pmatrix} z & 1 \\ 1 & 0 \end{pmatrix}^m = \begin{pmatrix} f_{m+1}(z) & f_m(z) \\ f_m(z) & f_{m-1}(z) \end{pmatrix}$, whose $(w_0, w_0)$ entry is $f_{m+1}(z)$, yielding $R_{\widehat{\sigma_1^m}}(z) = z^{-(N-1)} f_{m+1}(z)$ and $R_{\widehat{\sigma_1^m}}(1) = f_{m+1}(1) = F_{m+1}$. $\square$

---

### Theorem `[P1b]` ($2$-Adic & Prime-Affine Contact / Legendrian Isotopy Rigidity)

**Statement `[P1b]`:**
1. **($2$-Adic Ruler-Word Rigidity):** For any $k \ge 3$ and any odd pair $(q, d)$, let $M = 2^{k-1}$ and let $x_j^{(q)} \equiv 1 + 2 q^{-1} j \pmod{2^k}$ ($j = 0, \dots, M-1$) be the $2$-adic isometry enumeration of odd residues. Define the capped valuation word $v_j^{(q,d)} = \min(v_2(q x_j^{(q)} + d), k)$ and the 4-strand cylindrical Legendrian braid $\beta_k^{(q,d)} = \prod_{j=0}^{M-1} \sigma_{1 + ((v_j^{(q,d)} - 1) \bmod 3)} \in B_4^+$. Then for ALL odd $(q, d)$ (in particular all `5` maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`), the cylindrical closures $\widehat{\beta}_k^{(q,d)} \subset J^1(S^1)$ are **strictly Legendrian isotopic**, with identical $tb = 2^{k-1} - 4$, $r = 0$, and identical cylindrical ruling polynomial $Z_{\mathrm{cyl}}(\beta_k^{(q,d)}; z) = \mathrm{Tr}\!\left(\prod_j T(\sigma_{g_j}; z)\right)$ for all $z$. Moreover, in the natural odd-residue ordering $x_j = 2j + 1$, fixing $q$ makes $\widehat{\beta}_k^{(q, d)}$ Legendrian isotopic across all odd $d$ (`3x+1 == 3x-1 == 3x+5`).
2. **(Prime-Affine Schreier Rigidity):** For any odd prime $p \nmid 2 q d$, let $T_{q,d}^{(p)}(w) \equiv 2^{-1}(q w + d) \pmod p$ act on $\mathbb{F}_p$, and let $(w_t)_{t=0}^{P-1}$ be its orbit from $w_0 = 0$ of period $P = \mathrm{ord}_p(q \cdot 2^{-1})$. Define the scaling-invariant ratio $u_t = w_t \cdot w_1^{-1} \bmod p$ and the 4-strand cylindrical Legendrian braid $\beta_p^{(q,d)} = \prod_{t=0}^{P-1} \sigma_{1 + (u_t \bmod 3)} \in B_4^+$. Then for fixed $q$ and ANY $d$ with $p \nmid d$ (`3x+1 == 3x-1 == 3x+5`), $\beta_p^{(q,d)}$ is **identically equal** (hence Legendrian isotopic in $J^1(S^1)$), whereas $q' \neq q$ (`5x+1`, `7x+1`) and the Abelian degeneration $p \mid d$ (`3x+p`, where $w_t \equiv 0$, $P = 0$, $Z_{\mathrm{cyl}} = 4! = 24$) separate cleanly.

**Proof `[P1b]`:**
1. Since $q$ is odd, $q^{-1} \bmod 2^{k-1}$ exists, and $q x_j^{(q)} + d \equiv q + d + 2j = 2(j + s_{q,d}) \pmod{2^k}$ where $s_{q,d} = (q + d)/2 \in \mathbb{Z}$. Hence $v_j^{(q,d)} = v_2^{(k)}(2(j + s_{q,d}))$ is an exact cyclic shift of the universal $2$-adic ruler word $(v_2^{(k)}(2j))_{j=0}^{M-1}$. In the natural order $x_j = 2j + 1$, $q(2j+1) + d' \equiv q(2(j + \delta) + 1) + d \pmod{2^k}$ with $\delta \equiv q^{-1}(d'-d)/2 \pmod M$, again an exact cyclic shift. Cyclic permutation of a positive braid word $\beta \mapsto \beta_{\mathrm{cyc}}$ is a cyclic conjugation in $B_4^+$, which is a Legendrian isotopy in $J^1(S^1)$, and by cyclicity of the matrix trace $\mathrm{Tr}(AB) = \mathrm{Tr}(BA)$, $Z_{\mathrm{cyl}}(\beta_{\mathrm{cyc}}; z) = Z_{\mathrm{cyl}}(\beta; z)$ identically.
2. Define the scaling bijection $\psi_d(x) = d x \pmod p$ (invertible since $p \nmid d$). Then $\psi_d(T_{q,1}^{(p)}(x)) = d \cdot 2^{-1}(q x + 1) = T_{q,d}^{(p)}(\psi_d(x))$ and $\psi_d(0) = 0$. By induction, $w_t^{(q,d)} \equiv d \cdot w_t^{(q,1)} \pmod p$ for all $t \ge 0$, with identical period $P = \mathrm{ord}_p(q \cdot 2^{-1})$. Therefore $u_t^{(q,d)} = (d w_t^{(q,1)})(d w_1^{(q,1)})^{-1} = u_t^{(q,1)} \pmod p$ identically, yielding the exact same braid word $\beta_p^{(q,d)} = \beta_p^{(q,1)}$ and identical Legendrian invariants for all $d$ with $p \nmid d$. For $d \equiv 0 \pmod p$ (`3x+p`), $0$ is a fixed point ($P = 0$, empty braid $\beta = e$, $\mathrm{Tr}(I_{24}) = 24$, $\ln Z_{\mathrm{cyl}}(1) = \ln 24 \approx 3.17805$). $\square$

---

### Theorem `[P2]` (512-Bit Bulk Sturmian Carry Legendrian Freeze & Exact $\mathbb{F}_2[t]$ Collapse)

**Statement `[P2]`:** Let $x_0 \in \mathbb{Z}_{\mathrm{odd}}$ satisfy $x_0 \gg |d|$ (e.g., $x_0 \ge 2^{250}$, $|d| \le 11$) and evolve under the Syracuse map $T_{3,d}(x) = (3x + d)/2^{v_2(3x+d)}$ with MSB bit-length carry $c_j = \lfloor \log_2(3x_j + d) \rfloor - \lfloor \log_2 x_j \rfloor \in \{1, 2\}$. Define the length-$W$ alternating 3-strand positive Legendrian rainbow braid $\beta_{\mathrm{alt}}(\mathbf{c}) = \prod_{j=0}^{W-1} \sigma_{1 + (j \bmod 2)}^{c_j} \in B_3^+$. Then:
1. **Asymptotic Bulk $d$-Blindness & Exact $(W+1)$-Interval Sturmian Law:** Up to $O(W |d| / x_0) = O(2^{-240})$ boundary measure, the fractional log-mantissa $\theta_j = \log_2 x_j \bmod 1 \in [0, 1)$ evolves by the rigid irrational rotation $\theta_{j+1} = (\theta_j + \alpha_3) \bmod 1$ with $\alpha_3 = \log_2 3 - 1$, independently of $d$, with $c_j = 1 + \mathbf{1}_{[\theta_j + \alpha_3 \ge 1]}$. By the Morse–Hedlund / Three-Distance Theorem, for $W = 16$ the carry window $\mathbf{c} \in \{1, 2\}^{16}$ takes **at most $W + 1 = 17$ distinct values** (forbidding `11` and `222`), partitioned by the sorted cut points $\{0, 1\} \cup \{(-k \alpha_3) \bmod 1 : 1 \le k \le 16\}$. Consequently, every Legendrian invariant $F(\widehat{\beta_{\mathrm{alt}}(\mathbf{c})})$ obeys the exact discrete $17$-point probability law $\mathbb{E}[F] = \sum_{r=1}^{17} |I_r| F(\mathbf{c}^{(r)})$ independently of $d$, with Sturmian balancedness pinning $\deg_z R = \sum_{j=0}^{15} c_j - 2 \in \{23, 24\}$ (standard deviation `0.4798`, compared to `1.97` for rate-matched `IID-Carry(a3)`).
2. **Exact $\mathbb{F}_2[t]$ Collapse:** Under the carry-free binary polynomial map $Q(t) = (t+1)P(t) + 1$ in $\mathbb{F}_2[t]$, $\deg Q - \deg P \equiv 1$ identically ($c_j \equiv 1$). Thus the direct carry braid collapses to $\widehat{\sigma_1^{16}}$ with $R(1) = F_{17} = 1597$, $\deg_z = 14$ (by `[P1a]`), and the alternating braid collapses deterministically to $(\sigma_1 \sigma_2)^8$ with $\ln R(1) = 6.951772$, $\deg_z = 14$, slope $= 5.799043$, and half-split asymmetry `B_split = 0.000000` (zero variance).

**Proof `[P2]`:** Since $x_j \ge 2^{250}$, $\log_2(3x_j + d) = \log_2 x_j + \log_2 3 + O(|d|/x_j)$, and dividing by $2^{v_j}$ subtracts an integer from $\log_2$, leaving $\theta_{j+1} = (\theta_j + \alpha_3 + O(2^{-240})) \bmod 1$. The indicator $c_j = 2 \iff \theta_j \in [1 - \alpha_3, 1)$ switches precisely when $\theta_0$ crosses one of the $W = 16$ preimages $(-k \alpha_3) \bmod 1$ ($k = 1, \dots, 16$), dividing $[0, 1)$ into $17$ intervals $I_1, \dots, I_{17}$ on which $\mathbf{c}(\theta_0)$ is constant. Because $\alpha_3 \in (1/2, 2/3)$, the Sturmian balancedness inequality $\big|\sum_{j=0}^{W-1} (c_j - 1) - W \alpha_3\big| < 1$ restricts $\sum_{j=0}^{15} c_j \in \{\lfloor 16(1 + \alpha_3)\rfloor, \lceil 16(1 + \alpha_3)\rceil\} = \{25, 26\}$, giving $\deg_z R = \sum c_j - 2 \in \{23, 24\}$ (Theorem `[P1a]`). For $\mathbb{F}_2[t]$, multiplication by $(t+1)$ increases polynomial degree by exactly $+1$ with no carries, forcing $c_j \equiv 1$ identically, so the two halves $\mathbf{c}_{0..7} = \mathbf{c}_{8..15} = \mathbf{1}^8$ are identical and `B_split = 0`. $\square$

---

### Theorem `[P3]` (Exact Cyclic-Invariance & Zero-Underflow Exterior-Power Spectral Gap for Cylindrical Legendrian Cycle Braids)

**Statement `[P3]`:** Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ be any periodic valuation cycle, and let $\Phi: \mathbb{Z}_{\ge 1}^2 \to B_N^+$ assign to each adjacent step $(v_j, v_{j+1})$ a positive braid block $\gamma_j = \Phi(v_j, v_{j+1})$ (specifically $\beta_{\mathrm{bin}}, \beta_{\mathrm{ord}}, \beta_{\mathrm{mag}}$, and parity-graded $\beta_{\mathrm{par}}$). Form the cylindrical Legendrian braid closure $\widehat{\beta(\mathbf{v})}_{\mathrm{cyl}} \subset J^1(S^1)$ and transfer matrix $M(\mathbf{v}; z) = \prod_{j=0}^{L-1} T(\gamma_j; z) \in \mathrm{GL}_{N!}(\mathbb{R})$. Then:
1. Under every cyclic shift $R_s \mathbf{v}$ ($s = 0, \dots, L-1$), $\widehat{\beta(R_s \mathbf{v})}_{\mathrm{cyl}}$ is Legendrian isotopic to $\widehat{\beta(\mathbf{v})}_{\mathrm{cyl}}$ in $J^1(S^1)$. Consequently, the normalized log cylindrical ruling count $\frac{1}{L} \ln \mathrm{Tr}(M(\mathbf{v}; z))$ (including the NRSSZ $\mathbb{F}_2$-augmentation variety point $z_2 = 2^{1/2} - 2^{-1/2} = 1/\sqrt{2}$), the exact switch-excess slope $\frac{z}{L}\frac{d}{dz}\ln \mathrm{Tr}(M(\mathbf{v}; z))\big|_{z=1}$, and the spectral gap $\frac{1}{L}\ln(\lambda_1 / |\lambda_2|)$ are **exact cyclic-rotation invariants**.
2. Since $\det T(\sigma_k; z) = (-1)^{N!/2}$ ($T_k(T_k - zI) = I$), $M(\mathbf{v}; 1)$ is strictly invertible with $\lambda_1 \ge |\lambda_2| > 0$. By functoriality of the second exterior power $\bigwedge^2(AB) = (\bigwedge^2 A)(\bigwedge^2 B)$, the spectral radius of $\bigwedge^2 M(\mathbf{v}; 1)$ equals $\lambda_1 |\lambda_2|$, yielding the exact zero-underflow identity
   $$\frac{1}{L}\ln\frac{\lambda_1}{|\lambda_2|} = \frac{1}{L}\Big(2 \ln \rho\big(M(\mathbf{v}; 1)\big) - \ln \rho\big(\textstyle\bigwedge^2 M(\mathbf{v}; 1)\big)\Big),$$
   which remains exact to machine precision even when $\lambda_1 / |\lambda_2| > 10^{100}$ (e.g., at $L = 167, S = 393$).

**Proof `[P3]`:** Cyclic shifting $\mathbf{v} \mapsto R_s \mathbf{v}$ cyclically permutes the matrix factors $M(R_s \mathbf{v}; z) = B A$ versus $M(\mathbf{v}; z) = A B$. For square matrices over $\mathbb{R}[z]$, $AB$ and $BA$ share identical characteristic polynomial, identical eigenvalues $\{\lambda_i\}$, identical trace $\mathrm{Tr}(AB) = \mathrm{Tr}(BA)$, and identical derivative trace $\mathrm{Tr}((AB)') = \mathrm{Tr}(A'B + AB') = \mathrm{Tr}(BA' + B'A) = \mathrm{Tr}((BA)')$. Because the eigenvalues of $\bigwedge^2 M$ are the $\binom{N!}{2}$ pairwise products $\lambda_i \lambda_j$ ($i < j$), ordering $|\lambda_1| \ge |\lambda_2| \ge \dots \ge |\lambda_{N!}| > 0$ gives $\rho(\bigwedge^2 M) = |\lambda_1 \lambda_2| = \lambda_1 |\lambda_2|$, whence $2 \ln \lambda_1 - \ln(\lambda_1 |\lambda_2|) = \ln(\lambda_1 / |\lambda_2|)$. Rescaling $M$ and $\bigwedge^2 M$ independently by positive scalars at intermediate steps shifts $\ln \rho$ by the exact accumulated log-scale without affecting the gap. $\square$

---

## 2. Instrument 1 Results (`inst1_contact_lch.c`, wall `0.008 s`, `0` errors) `[C]`

### 2.1 Exact Legendrian Benchmark Suite & Chekanov $m(5_2)$ Twins Separation

Every benchmark knot is represented in pure plat position (no nested cusps) and solved from first principles by Ng's plat-sweep Chekanov–Eliashberg DGA engine (`0` hardcoding). All `7` benchmarks pass $\partial^2 = 0$, grading consistency, linearized $(\partial_1^\varepsilon)^2 = 0$, Sabloff duality $P_\varepsilon(t) - t = P_\varepsilon(t^{-1}) - t^{-1}$, Euler characteristic $P_\varepsilon(-1) = tb$, Fuchs–Ishkhanov equivalence (`0` errors), and exact NRSSZ augmentation counts over both $\mathbb{F}_2$ ($z_2 = 1/\sqrt{2}$) and $\mathbb{F}_4$ ($z_4 = 3/2$) (`0` errors):

| Legendrian Knot | Plat Word ($N$, crossings) | $tb$ | $r$ | $R_Z(z)$ | $R_2(z)$ | $R_U(z)$ | $|\mathrm{Aug}(\mathbb{F}_2)|$ | $|\mathrm{Aug}(\mathbb{F}_4)|$ | Linearized LCH $\{P_\varepsilon(t)\}$ | $\partial^2$/grd/lin/Sab errs |
|---|---|---:|---:|---|---|---|---:|---:|---|---|
| `Unknot_max` | $N=1, \emptyset$ | $-1$ | $0$ | $1$ | $1$ | $1$ | $1$ | $1$ | $\{t\}$ | `0/0/0/0` |
| `Unknot_S-` | $N=2, [1, 0]$ | $-2$ | $-1$ | $0$ | $0$ | $0$ | $0$ | $0$ | `none` ($r \neq 0$) | `0/0/0/0` |
| `Unknot_S+` | $N=2, [1, 2]$ | $-2$ | $+1$ | $0$ | $0$ | $0$ | $0$ | $0$ | `none` ($r \neq 0$) | `0/0/0/0` |
| `Trefoil_3_1+` | $N=2, [1,1,1]$ | $+1$ | $0$ | $2 + z^2$ | $2 + z^2$ | $2 + z^2$ | $5$ | $17$ | $\{t + 2\}$ | `0/0/0/0` |
| `Fig8_4_1` | $N=3, [1,1,1,2,2,2,1,3]$ | $-3$ | $0$ | $1$ | $1$ | $1 + z^2$ | $2$ | $4$ | $\{2t + t^{-1}\}$ | `0/0/0/0` |
| **`Chek_m52_L1`** | $N=3, [1,1,1,2,2,1,1,3]$ | **`+1`** | **`0`** | **`1 + z^2`** | `1 + z^2` | `1 + z^2` | **`6`** | **`52`** | **`{t + 2}`** | `0/0/0/0` |
| **`Chek_m52_L2`** | $N=3, [1,1,1,0,2,1,1,3]$ | **`+1`** | **`0`** | **`1`** | `1 + z^2` | `1 + z^2` | **`2`** | **`4`** | **`{t^2 + t + t^{-2}}`** | `0/0/0/0` |

- **Chekanov $m(5_2)$ Twins Certification `[C]`:** Both `Chek_m52_L1` and `Chek_m52_L2` compute the exact identical smooth Jones polynomial $V(t) = t - t^2 + 2t^3 - t^4 + t^5 - t^6$ ($m(5_2)$), identical $(tb, r) = (+1, 0)$, and identical $2$-graded ruling polynomial $R_2(z) = 1 + z^2$ (confirming Rutherford's HOMFLY-PT theorem), yet are cleanly separated by both $\mathbb{Z}$-graded normal rulings ($1 + z^2 \neq 1$) and linearized Legendrian contact homology ($\{t + 2\} \neq \{t^2 + t + t^{-2}\}$).
- **NRSSZ Cross-Check `[C]`:** For every $r = 0$ knot, $|\mathrm{Aug}(\mathbb{F}_q)| / R_Z(q^{1/2} - q^{-1/2}) = q^{B_0}$ holds with exact integer $B_0$ ($B_0 = 0, 1, 1, 2, 1$ respectively: e.g., $3_1^+$ gives $5/(5/2) = 2^1$ and $17/(17/4) = 4^1$; `Chek_m52_L1` gives $6/(3/2) = 2^2$ and $52/(13/4) = 4^2$; `nrssz_errs = 0`).
- **Algebraic & Invariance Audits `[C]`:** Legendrian R1/R3 invariance errs = `0`; $H_4$ braid relation errs across all `24` basis states = `0`; Iwahori–Hecke ($N!$) vs. full-pairing ($(2N-1)!!$) cross-check across `100` random braids ($N \in \{3, 4\}$) = `0` errs; 2-strand Fibonacci law $R(\widehat{\sigma_1^m}; 1) = F_{m+1}$ for $m = 1 \dots 16$ = `0` errs.

### 2.2 $2$-Adic Ruler-Word & Prime-Affine Schreier Contact Rigidity (`[P1b]`, `[C]`)

| $k$ | Braid Length $2^{k-1}$ | $\ln Z_{\mathrm{cyl}}(1)$ | $\ln Z_{\mathrm{cyl}}(2)$ | $\deg_z$ | 5-Map Max `\|diff\|` (Isometry) | 3-Map Max `\|diff\|` (Natural) |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 4 | `1.609438` | `3.465736` | 4 | `0.00e+00` | `0.00e+00` |
| 4 | 8 | `3.806662` | `7.049255` | 8 | `0.00e+00` | `0.00e+00` |
| 5 | 16 | `7.751475` | `14.104496` | 16 | `0.00e+00` | `0.00e+00` |
| 6 | 32 | `15.400225` | `28.203957` | 32 | `0.00e+00` | `0.00e+00` |

| Prime $p$ | $P_3$ | `3x+d` $\ln Z_{\mathrm{cyl}}(1)$ | $\deg_z$ | `5x+1` $\ln Z_{\mathrm{cyl}}(1)$ | `7x+1` $\ln Z_{\mathrm{cyl}}(1)$ | Abelian `3x+p` $\ln Z_{\mathrm{cyl}}(1)$ | 3-Map `\|diff\|` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 10 | `4.36945` | 10 | `5.36598` | `4.21951` | `3.17805` | `0.00e+00` |
| 13 | 4 | `1.60944` | 4 | `2.77259` | `3.25810` | `3.17805` | `0.00e+00` |
| 17 | 16 | `7.78572` | 16 | `7.79111` | `7.60290` | `3.17805` | `0.00e+00` |
| 19 | 3 | `2.77259` | 3 | `2.39790` | `8.63195` | `3.17805` | `0.00e+00` |
| 23 | 11 | `5.23644` | 11 | `10.70636` | `10.59220` | `3.17805` | `0.00e+00` |
| 29 | 7 | `2.94444` | 7 | `1.60944` | `13.44281` | `3.17805` | `0.00e+00` |
| 31 | 30 | `14.44500` | 30 | `7.37838` | `7.08674` | `3.17805` | `0.00e+00` |
| 37 | 36 | `17.32516` | 36 | `8.81388` | `17.32560` | `3.17805` | `0.00e+00` |
| 41 | 40 | `19.24850` | 40 | `5.30330` | `19.25342` | `3.17805` | `0.00e+00` |
| 43 | 21 | `10.04525` | 21 | `10.05324` | `10.03184` | `3.17805` | `0.00e+00` |

- **Prime-Affine Rigidity Audit `[C]`:** `3-map errs = 0` (`3x+1 == 3x-1 == 3x+5` identically on `10/10` primes); separation against `5x+1` = `10/10`, `7x+1` = `10/10`, Abelian `3x+p` = `10/10`.

---

## 3. Instrument 2 Results (`inst2_bulk_contact.c`, wall `0.153 s`, `0` errors) `[C]`

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows (`0` overflows, `0` Hecke-vs-full-DP errors, `0` $\mathbb{F}_2[t]$ carry errors, `0` $F_{17} = 1597$ Fibonacci errors):

- **Exact Analytical Benchmarks (`[P2]`):**
  - $\mathbb{F}_2[t]$ direct collapse $\widehat{\sigma_1^{16}}$: $R(1) = F_{17} = 1597$, $\ln R(1) = 7.375882$, $\deg_z = 14.0$, slope $= 5.402630$.
  - $\mathbb{F}_2[t]$ alternating collapse $(\sigma_1 \sigma_2)^8$: $\ln R(1) = 6.951772$, $\deg_z = 14.0$, slope $= 5.799043$, `B_split = 0.000000`.
  - Exact `17`-interval Sturmian law (`3x+d`, Channel B): `B_lnR1 = 11.455867` (sd `0.23090`), `B_degR = 23.3594` (sd `0.4798`), `B_slope = 9.982695` (sd `0.21457`), `B_split = 0.308788` (sd `0.23130`).

| Ensemble | `A_lnR1` | `A_surv` | $Z(\text{A\_lnR1})$ | `B_lnR1` | `B_degR` | `B_slope` | `B_split` | $Z(\text{B\_lnR1})$ | $Z(\text{B\_split})$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `4.68108` | `0.09883` | `+0.00` | `11.45399` | `23.3555` | `9.98095` | `0.31076` | `+0.00` | `+0.00` |
| `3x-1` | `4.68282` | `0.09910` | `+0.29` | `11.45182` | `23.3510` | `9.97894` | `0.31289` | `-0.30` | `+0.29` |
| `3x+5` | `4.68110` | `0.09638` | `+0.00` | `11.44870` | `23.3445` | `9.97603` | `0.31586` | `-0.73` | `+0.70` |
| `3x-5` | `4.68394` | `0.10089` | `+0.48` | `11.45952` | `23.3670` | `9.98609` | `0.30503` | `+0.76` | `-0.78` |
| `3x+7` | `4.67694` | `0.09616` | `-0.70` | `11.45110` | `23.3495` | `9.97827` | `0.31356` | `-0.40` | `+0.39` |
| `3x+11` | `4.68577` | `0.10592` | `+0.78` | `11.45760` | `23.3630` | `9.98431` | `0.30708` | `+0.49` | `-0.50` |
| `5x+1` | `4.68655` | `0.10152` | `+0.92` | `17.14171` | `35.1750` | `15.26656` | `0.39572` | **`+864.93`** | `+12.92` |
| `7x+1` | `4.68208` | `0.10048` | `+0.17` | `20.86721` | `42.9170` | `18.72913` | `0.44083` | **`+1583.44`** | `+21.85` |
| `F_2[t]` | `4.67682` | `0.09728` | `-0.72` | `6.95177` | `14.0000` | `5.79904` | `0.00000` | **`-874.12`** | **`-60.21`** |
| `SyncVM3(0.25)` | `4.76264` | `0.12376` | `+12.83` | `11.43763` | `23.3215` | `9.96578` | `0.91875` | `-0.59` | **`+36.39`** |
| `Geom(1/2)` | `4.68877` | `0.10372` | `+1.28` | `10.79016` | `21.9760` | `9.36404` | `0.73504` | **`-29.76`** | **`+30.77`** |
| `IID-Carry(a3)` | `4.68005` | `0.09709` | `-0.17` | `11.45615` | `23.3600` | `9.98298` | `0.75504` | `+0.10` | **`+31.22`** |

- **Bulk $d$-Blindness Certified `[C]`:** Across all six `3x+d` maps and all `8` Channel A+B observables (`40` pairwise Welch tests vs `3x+1`), `max |Z| = 1.497 < 3.0`, and against the exact analytical 17-interval Sturmian law, `max |Z| = 1.389 < 3.0`. Meanwhile, Channel B separates `3x+1` from every non-`3x+d` control by `30\sigma` to `1583\sigma`.

---

## 4. Instrument 3 Results (`inst3_cycle_contact.c`, wall `7.514 s`, `0` errors) `[C]`

### 4.1 Self-Audits & Positive Control (`N = 413` Primitive Cycles, `N_MC = 200`)

- **Primitive Cycle Census:** Exact `N = 413` (`3x+d(d>0)`: `92` StratA, `41` StratB; `3x+d(d<0)`: `0` StratA, `79` StratB; `5x+d(d>0)`: `34` StratA, `74` StratB; `5x+d(d<0)`: `31` ALL; `7x+d(d>0)`: `16` ALL; `7x+d(d<0)`: `46` ALL).
- **Brute-Force Cylindrical Rulings Cross-Check:** `0` errors vs exact `2^m` enumeration.
- **Exact Cyclic-Rotation Invariance:** `rot_errs = 0` across all `6,017` non-trivial cyclic shifts $\times$ `8` observables (`48,136` tests, `max |diff| = 3.48e-09`).
- **Exterior-Power $\bigwedge^2 M$ vs Direct $6 \times 6$ Spectral Gap:** `eig_errs = 0` across `93` well-conditioned short cycles (`max |diff| = 2.08e-07`).
- **Arrangement Sensitivity & Sorted-Multiset Positive Control:** `8/8` observables strictly arrangement-sensitive (`max |Z_pos| = 193,435.14 >> 20`):
  - `O1: +168,036.67`, `O2: +193,435.14`, `O3: -21,208.28`, `O4: +20,416.36`, `O5: -2,267.38`, `O6: -2.53`, `O7: +7.27`, `O8: -3.72`.

### 4.2 Null 1: Exact Multiset Permutation Null $\mathcal{P}(\mathbf{v})$ (Stouffer $Z$-Scores)

| Stratum | $n$ | `O1` | `O2` | `O3` | `O4` | `O5` | `O6` | `O7` | `O8` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d(d>0) StratA` | 92 | `+1.64` | `+1.56` | `-1.75` | `-0.69` | `+0.53` | `+0.69` | `-0.92` | `+0.91` |
| `3x+d(d>0) StratB` | 41 | `-0.04` | `+0.04` | `-0.10` | `+0.42` | `+0.44` | `-0.80` | `+0.66` | `+0.63` |
| `3x+d(d<0) StratB` | 79 | `+0.09` | `+0.07` | `-0.27` | `+0.90` | `-0.96` | `+0.10` | `+0.15` | `+0.37` |
| `5x+d(d>0) StratA` | 34 | `+0.57` | `+0.82` | `-0.89` | `-1.48` | `+0.98` | `+1.39` | `-1.74` | `+2.25` |
| `5x+d(d>0) StratB` | 74 | `-0.09` | `-0.37` | `+0.55` | `-0.26` | `+0.03` | `+0.58` | `+1.81` | `+0.39` |
| `5x+d(d<0) ALL` | 31 | `-0.33` | `-0.02` | `-0.37` | `-0.30` | `+0.23` | `-0.47` | `+0.60` | `+0.24` |
| `7x+d(d>0) ALL` | 16 | `+0.18` | `+0.06` | `+0.19` | `-0.80` | `+1.30` | `+0.53` | `-0.57` | `-0.08` |
| `7x+d(d<0) ALL` | 46 | `+0.40` | `+0.31` | `-0.31` | `+1.27` | `-1.09` | **`-5.20`** | `-0.66` | **`-4.45`** |
| *Pooled `3x+d ALL StratB`* | *120* | *`+0.05`* | *`+0.08`* | *`-0.28`* | *`+0.98`* | *`-0.52`* | *`-0.38`* | *`+0.51`* | *`+0.66`* |

### 4.3 Null 2: Uniform Composition Null $\mathcal{G}(L, S)$ (Stouffer $Z$-Scores)

| Stratum | $n$ | `O1` | `O2` | `O3` | `O4` | `O5` | `O6` | `O7` | `O8` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d(d>0) StratA` | 92 | `+0.50` | `+0.81` | `-1.22` | `-0.65` | `+0.76` | `+0.31` | `-1.15` | `+1.25` |
| `3x+d(d>0) StratB` | 41 | `+0.14` | `+0.16` | `-0.27` | `+0.77` | `-0.40` | `-0.57` | `+0.29` | `+0.36` |
| `3x+d(d<0) StratB` | 79 | `-0.17` | `-0.19` | `-0.01` | `+1.27` | `-1.07` | `-0.25` | `+0.23` | `-0.15` |
| `5x+d(d>0) StratA` | 34 | `-0.45` | `+0.02` | `-0.18` | `-0.93` | `+0.55` | `+1.94` | `-1.81` | `+2.01` |
| `5x+d(d>0) StratB` | 74 | `-0.45` | `-0.79` | `+0.87` | `-0.37` | `+0.16` | `-0.05` | `+1.60` | `-0.22` |
| `5x+d(d<0) ALL` | 31 | `+0.31` | `+0.48` | `-0.85` | `+0.81` | `+0.25` | `-0.37` | `+0.41` | `-0.12` |
| `7x+d(d>0) ALL` | 16 | `+0.25` | `+0.06` | `+0.13` | `+0.75` | `+0.36` | `+0.97` | `-0.92` | `-1.05` |
| `7x+d(d<0) ALL` | 46 | `+0.13` | `-0.02` | `+0.30` | `-0.72` | `-0.16` | **`-4.33`** | `+1.15` | **`-4.27`** |
| *Pooled `3x+d ALL StratB`* | *120* | *`-0.05`* | *`-0.06`* | *`-0.17`* | *`+1.48`* | *`-1.11`* | *`-0.54`* | *`+0.36`* | *`+0.09`* |

### 4.4 Complete Outlier Diagnosis (`7x+d(d<0) ALL`, `O6` & `O8`) `[C]`

Against the Bonferroni $\alpha = 0.01$ threshold (`3.574`; strict 128-cell two-sided threshold `3.950`):
- **All `3x+d` strata (`n = 212`, `48` cells across both nulls):** **`0/48` cells exceed `3.574`** (`max |Z_P| = 1.746`, `max |Z_G| = 1.274`). Not a single `3x+d` cell reaches even `1.8\sigma`.
- **All `5x+d` strata (`n = 139`) and `7x+d(d>0)` (`n = 16`):** **`0/64` cells exceed `3.574`** (`max |Z| = 2.25`).
- **The `4/128` outlier cells are 100% localized to `7x+d(d<0) ALL` (`n = 46`) on `O6` (`-5.20` / `-4.33`) and its derived parity-deficit `O8` (`-4.45` / `-4.27`), while `O1..O5, O7` remain flat (`max |Z| = 1.27`).**
  Decomposing `7x+d(d<0) ALL` by cycle length $L$ exposes the exact elementary arithmetic mechanism:
  - **Ultra-short cycles ($L \le 7$, `n = 37` of `46`):** `O6_P = -5.44`, `O6_G = -4.37`, `O8_P = -4.41`. These short `7x - |d|` StratB cycles (e.g., `d = -47, L = 5, v = [1, 1, 2, 6, 4]` and `[2, 1, 1, 6, 4]`) exhibit **unimodal climb-and-crash valuation clustering**: consecutive small valuations (`v = 1, 1`) climb to peak altitude and are followed by consecutive large drops (`v = 6, 4`) back to $x_{\min}$, yielding **`10` adjacent `(1, 1)` pairs vs. `5.00` expected under $\mathcal{P}(\mathbf{v})$** (2.0$\times$ excess). Because `O6` couples adjacent powers $\sigma_1^{v_j} \sigma_2^{v_{j+1}}$ (moving negative under sorted/clustered multisets, matching the sorted-multiset positive control `O6 = -2.53`, `O8 = -3.72`), unimodal clustering drives the negative shift.
  - **Longer cycles ($L \ge 8$, `n = 9`):** **`O6_P = -0.72`, `O6_G = -0.93`, `O8_P = -1.13`** — completely flat once the $L \le 7$ unimodal regime is removed!

---

## 5. Structural Verdict `[R]`

**Continent `C462` (3D Contact Geometry, Legendrian Knots, Chekanov–Pushkar Normal Rulings & Chekanov–Eliashberg LCH DGA) is REFUTED (`[R]`) as a Collatz cycle-obstruction mechanism:**

1. **Exact Local & Prime-Affine Contact Blindness (`[P1b]`):** Every Legendrian front/cylindrical invariant — classical $(tb, r)$, Chekanov–Pushkar ruling polynomials $R_L(z)$, and NRSSZ augmentation counts — is strictly invariant under $2$-adic affine conjugation across all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, `0.00e+00` diff) and strictly $d$-invariant across `3x+1 == 3x-1 == 3x+5` on prime-affine Schreier graphs (`10/10` primes, `0.00e+00` diff).
2. **Exact High-Altitude Bulk $d$-Blindness (`[P2]`):** Although MSB-carry Legendrian braids sharply separate `3x+d` from `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and non-Sturmian synthetic controls by `30\sigma`–`1583\sigma`, the contact geometry responds solely to the $d$-independent Sturmian rotation $\alpha_3 = \log_2 3 - 1$ (`max |Z| = 1.497` across all six `3x+d` maps, `max |Z| = 1.389` vs. exact 17-interval Sturmian theory).
3. **Zero Cycle-Arrangement Obstruction on `3x+d` (`[P3]`, `[R]`):** Across all `212` real primitive `3x+d` cycles (`StratA` and `StratB`, $d > 0$ and $d < 0$), all `8` exact-cyclic-invariant Contact/LCH observables — spanning $3$-strand and $4$-strand cylindrical rulings, $\mathbb{F}_2$-augmentation variety growth, dual-number switch-excess slopes, zero-underflow $\bigwedge^2$ spectral gaps, and Maslov-parity graded-to-ungraded ruling deficits — are indistinguishable from both random multiset permutations $\mathcal{P}(\mathbf{v})$ and random compositions $\mathcal{G}(L, S)$ (`0/48` Bonferroni hits, `max |Z_P| = 1.746`, `max |Z_G| = 1.274`), despite an overwhelmingly sensitive positive control (`max |Z_pos| = 193,435.14`). Non-classical contact topology does not distinguish $3x+1$ from its cycle-bearing $3x+d$ siblings.
