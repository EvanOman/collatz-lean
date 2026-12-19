# Wave 197A (`C453–C454`, Elimination Filter Tests `480–481`, Candidate Dossier `#193`): Integrable Toda Lattices & Flaschka Lax-Pair Isospectral Flows (`C453`) and Quantum Integrable Spin Chains & Algebraic Bethe Ansatz (`C454`)

- **Wave:** `197A` (`C453–C454`, Tests `480–481`, Candidate Dossier `#193`, `0` LOC Lean)
- **Independent Replay Verification:** `C453` (`14.802 s`, exit `0`, `0` errors across all 3 strict-C11 instruments); `C454` (`12.007 s`, exit `0`, `0` errors across all 3 strict-C11 instruments).

---

# Wave 197A-A (`C453`, Elimination Filter Test `480`): Integrable Toda Lattices & Flaschka Lax-Pair Isospectral Flows — Open & Periodic Toda Equations ($\dot{L} = [B, L]$), Symes QR Time-1 Isospectral Flow, Moser Norming-Constant Scattering & van Moerbeke–Mumford Periodic Floquet Spectral Curves $\Delta(\lambda)$

**Continent:** `C453` — Integrable Toda Lattices & Flaschka Lax-Pair Isospectral Flows (Open & Periodic Toda Equations $\dot{L} = [B, L]$, Symes QR Time-1 Isospectral Flow $e^{L(0)} = QR \mapsto RQ = e^{L(1)}$, Moser Norming-Constant Evolution $r_k^2(t) = r_k^2(0) e^{-2\lambda_k t}/Z(t)$, Deift–Nanda–Tomei Eigenvalue Sorting, van Moerbeke–Mumford Periodic Floquet Discriminant $\Delta(\lambda) = \mathrm{tr}(T_{\mathrm{mon}}(\lambda))$, Periodic/Anti-Periodic Spectral Interlacing & Band-Gap Structure, $2$-Adic Ruler-Word Periodic Toda Lattices & Prime-Affine Lanczos–Toda Tridiagonalization; virgin `[0-HIT]` continent completely orthogonal to `C1–C452`)  
**Elimination Filter Entry:** **Test `480` — `KILLED` (`[R]`, `0` LOC Lean)**  
**Verification:** Independent strict-C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary) replay across all three instruments completed in **`14.788 s`** total wall time (`inst1_toda_lax`: `0.093 s`, `inst2_bulk_toda`: `4.654 s`, `inst3_cycle_toda`: `8.254 s`) with **`0` isospectral, Moser, Symes QR, Floquet discriminant, interlacing, cyclic-shift, Lanczos, overflow, or rotation-invariance failures**.  
**Epistemic Legend:** `[P]` Proved theorem with complete self-contained proof below; `[C]` Exact or high-precision computation reproduced by `replay.sh`; `[R]` Refuted / killed mechanism; `[H]` Structural interpretation / open note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `480` KILLED, `0` LOC Lean):** No integrable Toda lattice, Flaschka Lax-pair, Symes QR, Moser norming-constant, or periodic van Moerbeke–Mumford Floquet spectral-curve invariant — open Toda spectral span, Flaschka integrals $I_m = \frac{1}{m}\mathrm{tr}(L^m)$, Moser scattering entropy $H(r^2)$ or phase-shift spread, Symes QR sorting decay rate, periodic Toda Floquet discriminant $\Delta(\lambda)$, total or maximal spectral-gap fraction, gap Shannon entropy, $2$-adic ruler-word periodic Toda spectrum, prime-affine Lanczos–Toda reduction, bulk Valuation or Sturmian MSB-Carry Toda ensembles, or any of the `8` cyclic Toda invariants on real primitive cycles — separates `3x+1` from mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)` RW, rate-matched i.i.d. carry RW, Abelian `3x+p`) or detects any non-null arithmetic obstruction on real primitive cycles:
   - **Exact Open & Periodic Toda Lax / Symes QR / Moser / Floquet Engine (`[P1a]`, `[C]`):** Across `40` random open Toda lattices ($N \in \{5, 8, 12, 16\}$, $t = 1, 2, 3$), continuous RK4 ($\dot{L} = [B, L]$, $B = L_+ - L_-$) and exact matrix Symes QR ($e^{L(0)} = QR \mapsto Q^T L Q$) coincide to `8.544e-13` (`off-tridiag <= 4.762e-13`, `|RQ - exp(L_new)| <= 1.110e-15`), conserve all eigenvalues (`<= 3.553e-14 / 1.179e-13`) and Flaschka integrals $I_1 \dots I_6$ (`<= 4.602e-13`), verify the exact Moser norming-constant law $r_k^2(t) = r_k^2(0) e^{-2\lambda_k t}/Z(t)$ (`<= 6.254e-13`; symmetric top weights `<= 4.163e-14`), and confirm Deift–Nanda–Tomei eigenvalue sorting $b_k(t) \to \lambda_k^\downarrow, a_k(t) \to 0$ (`1.284e-10` / `9.828e-08` at $N=8, t=60$). On periodic Toda lattices, fast $O(N^2)$ zig-zag pentadiagonal folding + Rutishauser bulge chasing matches dense Householder to `7.105e-15` ($N = 5..64$), certifies $\det(\lambda I - L_{\mathrm{per}}(z)) = (\prod a_j)(\Delta(\lambda) - (z + z^{-1}))$ across `100` $(N, z, \lambda)$ tests (`max_rel = 2.359e-16`), conserves $\Delta(\lambda)$, $\prod a_j$, all $2N$ periodic/anti-periodic eigenvalues, and all $N-1$ spectral gaps under periodic Toda flow (`eig <= 7.461e-14`, `gap <= 1.397e-13`, `Delta <= 5.498e-13`, `0` interlacing violations), and certifies exact uniform-lattice zero-gap collapse ($\sum \gamma_k \le 2.605\times 10^{-14}$, Fourier spectrum error `8.049e-16`).
   - **Exact $2$-Adic Ruler-Word Periodic Toda Lock & Prime-Affine Lanczos–Toda $d$-Invariance (`[P1b]`, `[C]`, `[R]`):** On $2$-adic ruler-word periodic Toda lattices $R_M$ ($M = 4..7$, length $N = 2^{M-1} \in \{8, 16, 32, 64\}$), odd-multiplier invertibility mod $2^{M-1}$ induces exact cyclic-shift similarity locking all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) to the identical Floquet discriminant $\Delta(\lambda)$ and identical spectral gaps (`ruler_shift_errs = 0`, `max_5map_gap_diff = 2.132e-14`, `max_5map_Delta_rel = 5.777e-17`). On prime-affine Schreier graphs $\mathcal{S}_p^{(q,d)}(4)$ across all `10` primes $p \in [11, 43]$, full-reorthogonalized Lanczos tridiagonalization from the $\psi_d$-invariant seed $v_0 \propto e_0 + p^{-1/2}\mathbf{1}$ locks `3x+1 == 3x-1 == 3x+5` **100% $d$-invariant** at full Krylov dimension $m = p$ (`max_3map_Lanczos = 1.330e-13`, `decay_diff = 1.030e-14`, `H(r^2)_diff = 4.641e-14`, `I4_rel_diff = 1.633e-15`), while cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p` (which collapses identically to Krylov dimension $m \equiv 2$ on all `10` primes).
   - **Exact 17-Interval Sturmian Carry Toda Law, $\mathbb{F}_2[t]$ Zero-Gap Flat Crystal & Bulk $d$-Blindness (`[P2]`, `[C]`, `[R]`):** Across `12` ensembles $\times$ `2,000` independent length-$W = 16$ Benford-stationary `512`-bit windows (`384,000` odd steps, `48,000` Toda lattices, `0` overflows, `0` interlacing violations, `MinBits >= 470`), carry-free $\mathbb{F}_2[t]$ collapses identically to the zero-gap uniform crystal on all `2,000` windows (`carry_errs = 0`, `gap_errs = 0`, `max_gap = 5.043e-15`, `span_err = 0.000e+00`, `H_err = 8.882e-16`). Every integer map matches its exact `17`-interval Three-Distance Sturmian Carry Toda law (`3x+d`: `Span = 2.49397`, `GapFrac = 0.93271`; `5x+1`: `2.47426 / 0.88705`; `7x+1`: `2.49268 / 0.88875`), sharply separating `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and rate-matched `iidCarryRW` (`Span = 2.69532`, `GapFrac = 0.95758`) on Carry Toda and sharply separating `SyncVM3(0.25)` (`Span = 5.312`, `H = 1.008`, `Decay = 0.0376`, `GapFrac = 0.9842` vs `5.54 / 0.84 / 0.0314 / 0.9935`) on Valuation Toda — yet all six `3x+d` maps remain **100% bulk $d$-blind** (Carry Span spread `0.00034`, GapFrac spread `0.00234`; Val GapFrac spread `0.00125`).
   - **Periodic Toda Spectral Curve & Moser Scattering Atlas on Real Primitive Cycles (`[P3]`, `[C]`, `[R]`):** Across all **`413` real primitive cycles** ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\max L = 167$, `0` negative-$d$ `3x+d` Stratum A cycles), every one of the **`124,313`** real and null periodic Toda matrices satisfies exact alternating periodic/anti-periodic interlacing (`interlace_viols = 0`), exact Floquet cross-check (`1.938e-16`), and closed-form $\mathrm{tr}(L_{\mathrm{per}}(+1)^4)$ identity (`6.184e-15`). All `8` Toda observables are strictly arrangement-sensitive (`8/8` shift on the test permutation pair; active on `394–412 / 413` vs $\mathcal{P}(\mathbf{v})$ and `397–413 / 413` vs $\mathcal{G}(L, S)$), raw periodic `O1..O5` are cyclic-invariant to `2.659e-15`, and Vervaat-canonical `O1..O8` are **bit-exact cyclic-rotation invariant** across all **`6,017` non-trivial shifts** (`rot_errs = 0`, `max_diff = 0.0e+00`). Across all **`128`** disjoint `(stratum x observable x null)` cells (`R = 150`/cycle, Bonferroni $\alpha = 0.01$ threshold `3.57`), **`0 / 128`** cells survive: global disjoint `max |Z| = 3.07` vs $\mathcal{P}(\mathbf{v})$ and `2.68` vs $\mathcal{G}(L, S)$, while pooled Collatz-relevant `3x+d ALL StratB` (`N = 120`) lies tightly inside **`[-1.39, +1.50]`** vs $\mathcal{P}(\mathbf{v})$ and **`[-1.25, +1.65]`** vs $\mathcal{G}(L, S)$.

2. **Summary of Proved Theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`):**

| ID | Tag | Statement Summary | Verification (`replay.sh`) |
|---|---|---|---|
| **P1a** | `[P][C]` | Exact open Toda isospectrality & Flaschka conservation ($\dot{L}=[B,L]$), Moser norming-constant law $r_k^2(t) = r_k^2(0) e^{-2\lambda_k t}/Z(t)$, Symes QR time-$1$ coincidence $e^{L(0)}=QR \mapsto Q^T L Q = L(1)$, Deift–Nanda–Tomei eigenvalue sorting, periodic Floquet identity $\det(\lambda I - L_{\mathrm{per}}(z)) = (\prod a_j)(\Delta(\lambda)-(z+z^{-1}))$, periodic Toda flow conservation, and uniform-crystal zero-gap collapse ($\sum \gamma_k \equiv 0$). | `|RK4-Symes| <= 8.54e-13`; Moser `<= 6.25e-13`; Floquet id `2.36e-16`; periodic flow `<= 5.50e-13` (`0` viols); uniform `sum_gap <= 2.61e-14`. |
| **P1b** | `[P][C]` | Exact $2$-adic ruler-word cyclic-shift similarity locking all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) on $R_M$ ($M=4..7$) to identical $\Delta(\lambda)$ and spectral gaps; exact prime-affine Lanczos–Toda $d$-invariance (`3x+1 == 3x-1 == 3x+5`) on $\mathcal{S}_p^{(q,d)}(4)$ ($p \in [11, 43]$) with exact Abelian Krylov collapse $m \equiv 2$ on `3x+p`. | `2`-adic `0` shift errs, `gap_diff = 2.13e-14`, `Delta_rel = 5.78e-17`; prime-affine `3`-map `Lanczos = 1.33e-13`, `decay = 1.03e-14`, `3x+p` $m \equiv 2$ on `10/10` primes. |
| **P2** | `[P][C]` | Exact `17`-interval Three-Distance Sturmian Carry Toda law for bulk `qx+d` ($W=16$), exact zero-gap flat-crystal collapse on carry-free $\mathbb{F}_2[t]$ ($\sum \gamma_k \equiv 0$, open span $2\cos(\pi/17)$), sharp separation of `SyncVM3(0.25)`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and `iidCarryRW`, and asymptotic $100\%$ bulk $d$-blindness across all `3x+d` maps. | `48,000` lattices (`2,000` windows/map, `12` maps), `0` overflows/viols; $\mathbb{F}_2[t]$ `max_gap = 5.04e-15`, `span_err = 0.0e+00`; `3x+d` Carry Span spread `3.4e-4`. |
| **P3** | `[P][C]` | Exact cyclic-shift similarity of $L_{\mathrm{per}}(\mathbf{v}; z)$, exact alternating interlacing $\lambda_1^+ > \lambda_1^- \ge \lambda_2^- > \lambda_2^+ \ge \dots$, exact closed-form $\mathrm{tr}(L_{\mathrm{per}}(+1)^4)$, bit-exact Vervaat cyclic-rotation invariance across all `8` Toda observables, and strict arrangement sensitivity. | `8/8` test shifts; `0/6,017` rot errs (`0.0e+00`); raw `O1..O5` `2.66e-15`; `0/124,313` interlacing viols; `0/128` Bonferroni hits (`3x+d StratB` `max|Z| = 1.65`). |

---

## 1. Instrument 1 — Exact Open & Periodic Toda Lax-Pair / Symes QR Engine, Moser Law, Floquet Discriminant & $2$-Adic / Prime-Affine Toda Rigidity (`[P1a]`, `[P1b]`, `[C]`)

### 1.1 Proved Structural Theorems (`[P1a]`, `[P1b]`)

**Theorem `[P1a]` (Open & Periodic Toda Isospectrality, Moser Norming-Constant Law, Symes QR Coincidence, Floquet Discriminant Identity & Uniform Zero-Gap Collapse):**
1. **Open Toda Isospectrality, Moser Law, Symes QR Coincidence & Deift–Nanda–Tomei Sorting:** Let $L(t) \in \mathrm{Sym}_N(\mathbb{R})$ be an irreducible Jacobi matrix ($L_{ii} = b_i$, $L_{i,i+1} = L_{i+1,i} = a_i > 0$) evolving under the Toda Lax equation $\dot{L} = [B, L]$ with $B = L_+ - L_-$ (equivalently $\dot{b}_j = 2(a_j^2 - a_{j-1}^2)$, $\dot{a}_j = a_j(b_{j+1} - b_j)$, $a_0 = a_N = 0$). Then:
   - All eigenvalues $\lambda_1 > \lambda_2 > \dots > \lambda_N$ (strictly simple) and all Flaschka integrals $I_m = \frac{1}{m}\mathrm{tr}(L^m)$ are exact constants of motion.
   - Let $u_k(t)$ be the unit eigenvector for $\lambda_k$, and define the Moser (bottom) norming constants $r_k^2(t) = (u_k^{(N)}(t))^2$ (and symmetrically top weights $w_k^2(t) = (u_k^{(1)}(t))^2$). Then for all $t \in \mathbb{R}$,
     $$r_k^2(t) = \frac{r_k^2(0)\, e^{-2\lambda_k t}}{\sum_{j=1}^N r_j^2(0)\, e^{-2\lambda_j t}}, \qquad w_k^2(t) = \frac{w_k^2(0)\, e^{+2\lambda_k t}}{\sum_{j=1}^N w_j^2(0)\, e^{+2\lambda_j t}}.$$
   - Let $e^{t L(0)} = Q(t) R(t)$ be the unique QR factorization with $Q(t) \in \mathrm{O}(N)$ and $R(t)$ upper triangular with positive diagonal. Then $L(t) = Q(t)^T L(0) Q(t)$ solves $\dot{L} = [B, L]$ identically; in particular, the Symes QR time-$1$ map $e^{L(0)} = QR \mapsto RQ = e^{L(1)}$ coincides exactly with the time-$1$ continuous Toda flow, and as $t \to +\infty$, $b_k(t) \to \lambda_k^\downarrow$ and $a_k(t) \to 0$ exponentially.
2. **Periodic Toda Floquet Discriminant, Flow Conservation & Uniform Zero-Gap Collapse:** For $N \ge 3$, $b_0, \dots, b_{N-1} \in \mathbb{R}$, $a_0, \dots, a_{N-1} > 0$, define the $z$-dependent periodic Lax matrix $L_{\mathrm{per}}(z)$ with corner entries $(L_{\mathrm{per}})_{0,N-1} = a_{N-1} z^{-1}$, $(L_{\mathrm{per}})_{N-1,0} = a_{N-1} z$, and the unimodular transfer product $T_{\mathrm{mon}}(\lambda) = T_{N-1}(\lambda)\cdots T_0(\lambda) \in \mathrm{SL}_2(\mathbb{R})$, where $T_j(\lambda) = \begin{pmatrix}(\lambda - b_j)/a_j & -1/a_j \\ a_j & 0\end{pmatrix}$, with Floquet discriminant $\Delta(\lambda) = \mathrm{tr}(T_{\mathrm{mon}}(\lambda))$. Then:
   $$\det\big(\lambda I - L_{\mathrm{per}}(z)\big) = \left(\prod_{j=0}^{N-1} a_j\right)\Big(\Delta(\lambda) - (z + z^{-1})\Big) \qquad \forall\,\lambda \in \mathbb{C},\; z \in \mathbb{C}^\times.$$
   Under the periodic Toda flow $\dot{L}_{\mathrm{per}}(z) = [B_{\mathrm{per}}(z), L_{\mathrm{per}}(z)]$ ($\dot{b}_j = 2(a_j^2 - a_{j-1}^2)$, $\dot{a}_j = a_j(b_{j+1}-b_j)$ mod $N$), $\prod a_j$, $\Delta(\lambda)$, all periodic/anti-periodic ($z = \pm 1$) eigenvalues, and all $N - 1$ spectral gaps $\gamma_k \ge 0$ are exact invariants. For any uniform periodic lattice ($b_j \equiv b_0, a_j \equiv a_0 > 0$), all interior $z = \pm 1$ eigenvalues occur in exact degenerate pairs $b_0 + 2a_0\cos(\pi m / N)$, forcing exact zero-gap collapse $\sum_{k=1}^{N-1} \gamma_k \equiv 0$.

**Proof `[P1a]`:**  
(1) Since $B^T = -B$, the orthogonal flow $\dot{U} = B U$ ($U(0) = I$) satisfies $\frac{d}{dt}(U^T L U) = U^T(-BL + \dot{L} + LB)U = 0$, proving isospectrality and conservation of $I_m$. Because $L$ is irreducible Jacobi ($a_j > 0$), all eigenvalues are simple and $\dot{u}_k = B u_k$ preserves orthogonality. Reading the $N$-th row of $(L - \lambda_k I) u_k = 0$ gives $a_{N-1} u_k^{(N-1)} = (\lambda_k - b_N) u_k^{(N)}$, while $(B u_k)_N = -a_{N-1} u_k^{(N-1)} = (b_N(t) - \lambda_k) u_k^{(N)}$; integrating $\frac{d}{dt}\ln(u_k^{(N)})^2 = 2(b_N(t) - \lambda_k)$ and normalizing $\sum_k r_k^2(t) = 1$ cancels $\int b_N(t)\,dt$ and gives $r_k^2(t) = r_k^2(0) e^{-2\lambda_k t}/Z(t)$ (the first row similarly yields $(B u_k)_1 = (\lambda_k - b_1) u_k^{(1)}$, giving $w_k^2(t) \propto w_k^2(0) e^{+2\lambda_k t}$). Differentiating $Q(t)R(t) = e^{t L(0)}$ yields $Q^T \dot{Q} + \dot{R}R^{-1} = Q^T L(0) Q = L(t)$; matching strictly lower triangular parts of the skew-symmetric $Q^T \dot{Q}$ against symmetric $L(t) = L_- + D + L_+$ forces $Q^T \dot{Q} = L_- - L_+ = -B$, whence $\dot{L} = \dot{Q}^T Q L + L Q^T \dot{Q} = [B, L]$, proving Symes QR coincidence. As $t \to +\infty$, $e^{t L(0)}$ is dominated by the nested leading eigenspaces of $L(0)$ (since $a_j > 0$ makes all eigenvectors generically supported on $e_1, \dots, e_N$ in the Cholesky/QR sense), so $Q(t)$ converges up to signs to the eigenvector matrix ordered descending, driving $b_k(t) \to \lambda_k^\downarrow$ and $a_k(t) \to 0$.  
(2) Any nonzero $\psi$ with $L_{\mathrm{per}}(z)\psi = \lambda\psi$ satisfies $\Phi_{j+1} = T_j(\lambda)\Phi_j$ for $\Phi_j = (\psi_j, a_{j-1}\psi_{j-1})^T$ and quasi-periodic boundary condition $\Phi_N = z \Phi_0$, which has a nontrivial solution iff $\det(T_{\mathrm{mon}}(\lambda) - z I) = z^2 - \Delta(\lambda)z + 1 = 0 \iff \Delta(\lambda) = z + z^{-1}$. Comparing degree-$N$ monic polynomials in $\lambda$ (leading term of $\Delta(\lambda)$ is $\lambda^N / \prod a_j$) establishes the determinant identity for all $\lambda, z$. Under the periodic ODEs, $\frac{d}{dt}\ln\prod a_j = \sum (b_{j+1}-b_j) = 0$ and $\dot{L}_{\mathrm{per}}(z) = [B_{\mathrm{per}}(z), L_{\mathrm{per}}(z)]$ holds for all $z$, conserving $\det(\lambda I - L_{\mathrm{per}}(z))$ and hence $\Delta(\lambda)$ and every gap $\gamma_k$. On a uniform lattice, discrete Fourier modes $\psi_j = e^{i \theta j}$ give eigenvalues $b_0 + 2a_0\cos\theta$ at $\theta = 2\pi m/N$ ($z = +1$) and $(2m+1)\pi/N$ ($z = -1$); pairing $\theta \leftrightarrow -\theta$ forces double multiplicity at every interior gap edge, so $\gamma_k \equiv 0$. $\blacksquare$

**Theorem `[P1b]` (Exact $2$-Adic Ruler-Word Periodic Toda Lock & Prime-Affine Lanczos–Toda $d$-Invariance with Abelian Collapse):**
1. **$2$-Adic Ruler-Word Periodic Toda Lock (`5` Maps):** For any $M \ge 4$ ($N = 2^{M-1}$) and any odd $(q, d)$, define the capped $2$-adic ruler word $v_j^{(q,d)} = \min(v_2(q(2j+1) + d), M)$ ($j = 0 \dots N-1$) and its periodic Valuation Toda matrix $L_{\mathrm{per}}^{(q,d)}(z)$ ($b_j = v_j - 2$, $a_j = 2^{-(v_j + v_{j+1})/4}$). Since $q$ is odd and invertible mod $N = 2^{M-1}$, setting $s_{q,d} \equiv q^{-1}\frac{q+d}{2} \pmod N$ yields $q(2j+1) + d = 2(qj + \frac{q+d}{2}) \equiv 2q(j + s_{q,d}) \pmod{2^M}$, so $v_j^{(q,d)} = 1 + \min(v_2((j + s_{q,d}) \bmod N), M - 1)$ is an **exact cyclic shift** of the universal ruler word independent of $(q, d)$. Cyclic-shift similarity of $L_{\mathrm{per}}(z)$ locks the Floquet discriminant $\Delta(\lambda)$ and all $N - 1$ spectral gaps **100% $(q, d)$-invariant** across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`.
2. **Prime-Affine Schreier Lanczos–Toda $d$-Invariance & Exact Abelian Collapse ($m \equiv 2$):** Let $A_p^{(q,d)}$ be the symmetric adjacency matrix of the undirected simple Schreier graph $\mathcal{S}_p^{(q,d)}(4)$ on $\mathbb{Z}/p\mathbb{Z}$ (edges $\{x, (qx+d)2^{-v} \bmod p\}$ for $v = 1..4$, excluding self-loops). For any prime $p \nmid q$ and $p \nmid d$, the permutation matrix $P_d$ of $\psi_d(x) \equiv d x \pmod p$ satisfies $P_d A_p^{(q,1)} P_d^T = A_p^{(q,d)}$ and fixes both $e_0$ (since $d\cdot 0 \equiv 0$) and $\mathbf{1}$, hence fixes the canonical unit seed $v_0 = (e_0 + p^{-1/2}\mathbf{1})/\|e_0 + p^{-1/2}\mathbf{1}\|_2$. Consequently, Lanczos tridiagonalization of $A_p^{(q,d)}$ from $v_0$ produces the **identical** open Toda Jacobi matrix $L_p^{(q,d)}$ for `3x+1`, `3x-1`, and `3x+5`, locking Krylov dimension $m$, Symes QR sorting decay, Moser entropy $H(r^2)$, and all Flaschka integrals $I_r$ **100% $d$-invariant**. Conversely, under Abelian degeneration $d \equiv 0 \pmod p$ (`3x+p`), vertex $0$ is isolated and $(\mathbb{Z}/p\mathbb{Z})^\times$ is a $k_p$-regular multiplicative Cayley graph, so $\mathrm{span}\{e_0, \mathbf{1} - e_0\}$ is an exact $2$-dimensional $A_p^{(3,0)}$-invariant subspace containing $v_0$, collapsing the Lanczos–Toda dimension identically to **$m \equiv 2$** for every prime $p$.

**Proof `[P1b]`:**  
(1) Oddness of $q$ guarantees $v_2(q u) = v_2(u)$ for every integer $u$, so $\min(v_2(qj + \frac{q+d}{2}), M-1) = \min(v_2((j + s_{q,d}) \bmod 2^{M-1}), M-1)$ holds identically on $\{0, \dots, N-1\}$. Under a cyclic shift $j \mapsto j + k \bmod N$, the signed permutation matrix $S_k(z)$ satisfying $S_k(z)^{-1} L_{\mathrm{per}}(\mathbf{v}; z) S_k(z) = L_{\mathrm{per}}(\mathrm{rot}_k \mathbf{v}; z)$ is an exact similarity (orthogonal at $z = \pm 1$), conserving $\det(\lambda I - L_{\mathrm{per}}(z))$, $\prod a_j$, $\Delta(\lambda)$, and all gaps $\gamma_k$.  
(2) Because $P_d A_p^{(q,1)} P_d^T = A_p^{(q,d)}$ and $P_d v_0 = v_0$, every Krylov moment $v_0^T (A_p^{(q,d)})^r v_0 = v_0^T (A_p^{(q,1)})^r v_0$ coincides identically, uniquely determining the Lanczos Jacobi coefficients $(\alpha_j, \beta_j)$ and every downstream Toda observable. For `3x+p`, $A e_0 = 0$ and $A(\mathbf{1} - e_0) = k_p (\mathbf{1} - e_0)$ with $k_p \ge 1$ for $p \ge 11$, so $v_0$ has nonzero projection onto both eigenspaces and spans a $2$-dimensional Krylov subspace ($m = 2$). $\blacksquare$

### 1.2 Computational Verification (`[C]` — `inst1_toda_lax.c`, `0.093 s`, `0` Failures)

- **Open Toda Isospectrality, Moser Law, Symes QR & DNT Sorting (`[P1a-1]`, `40` lattices, $N \in \{5, 8, 12, 16\}$, $t = 1..3$):**
  - `max |L_RK4 - L_Symes| = 8.544e-13` ($\le 10^{-12}$); `max off-tridiag(Q^T L Q) = 4.762e-13`; `max |R Q - exp(L_new)| = 1.110e-15`.
  - Eigenvalue conservation: `3.553e-14` (RK4) / `1.179e-13` (Symes QR); relative Flaschka $I_1 \dots I_6$ error: `4.602e-13`.
  - Exact Moser norming-constant law: `6.254e-13` (bottom $r_k^2(t)$) / `4.163e-14` (top $w_k^2(t)$), both $\le 10^{-11}$.
  - Deift–Nanda–Tomei sorting ($N = 8, t = 60$): `max |b_k - lam_k^down| = 1.284e-10`, `max |a_k| = 9.828e-08`.
- **Periodic Toda, Floquet Discriminant & Uniform Zero-Gap Collapse (`[P1a-2]`):**
  - Fast $O(N^2)$ zig-zag bulge-chasing vs dense Householder ($N \in \{5, 6, 7, 16, 32, 64\}$): `max_err = 7.105e-15`.
  - Unimodularity $\det(T_{\mathrm{mon}}) = 1$: relative `2.037e-19`, interior absolute `1.110e-16`.
  - Exact Floquet identity (`100` $(N, z, \lambda)$ checks): `max_rel = 2.359e-16` ($\le 10^{-11}$).
  - Periodic Toda RK4 flow ($t = 5$, `min_motion = 1.191`): `eig = 7.461e-14`, `gap = 1.397e-13`, `Delta = 5.498e-13`, `prod_a = 2.805e-14`, `interlace_viols = 0`.
  - Uniform crystal zero-gap collapse ($N = 5..64$): `max_sum_gap = 2.605e-14`, Fourier spectrum error `8.049e-16`.

**Table 1A — $2$-Adic Ruler-Word Periodic Toda Lock $R_M$ (`[P1b-1]`, All `5` Maps: `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, `ruler_shift_errs = 0`):**

| $M$ | $N = 2^{M-1}$ | $\sum \gamma_k$ | Gap Fraction | $\max_k \gamma_k$ | $\Delta(0.0)$ | Max 5-Map Gap Diff | Max 5-Map $\Delta$ Rel Diff |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 8 | `3.473938` | `0.935297` | `1.382197` | `2.442742e+02` | **`2.220e-15`** | **`0.000e+00`** |
| 5 | 16 | `4.525247` | `0.972752` | `1.388442` | `1.216465e+05` | **`2.665e-15`** | **`0.000e+00`** |
| 6 | 32 | `5.551940` | `0.987290` | `1.389442` | `2.742967e+10` | **`1.155e-14`** | **`0.000e+00`** |
| 7 | 64 | `6.566501` | `0.993642` | `1.389610` | `1.318786e+21` | **`2.132e-14`** | **`5.777e-17`** |

**Table 1B — Prime-Affine Schreier Lanczos–Toda $d$-Invariance $\mathcal{S}_p^{(q,d)}(4)$ (`[P1b-2]`, `10` Primes $p \in [11, 43]$, `p_dim_errs = 0`, `max_3map_Lanczos = 1.330e-13`):**

| $p$ | $m$ (`3x+d`) | `3x+1 == 3x-1 == 3x+5` Decay ($T=2$) | `3x+d` $H(r^2)$ | `3x+d` $I_4/m$ | 3-Map Diff | `5x+1` Decay | `7x+1` Decay | Abelian `3x+p` ($m$ / Decay) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 11 | 11 | `0.424685` | `0.719499` | `27.3636` | **`2.998e-15`** | `0.373765` | `0.466947` | `2 / 4.474008` |
| 13 | 13 | `0.390734` | `0.573275` | `35.3077` | **`1.887e-14`** | `0.408548` | `0.314710` | `2 / 5.491011` |
| 17 | 17 | `0.237021` | `1.283346` | `40.1176` | **`6.661e-16`** | `0.254602` | `0.324122` | `2 / 5.514537` |
| 19 | 19 | `0.255321` | `0.998523` | `28.3947` | **`8.882e-15`** | `0.230660` | `0.232325` | `2 / 6.523123` |
| 23 | 23 | `0.163189` | `0.813648` | `43.2391` | **`6.328e-15`** | `0.210017` | `0.233908` | `2 / 3.536505` |
| 29 | 29 | `0.169189` | `0.010050` | `40.7759` | **`6.384e-15`** | `0.169988` | `0.176762` | `2 / 7.550716` |
| 31 | 31 | `0.179974` | `1.448999` | `42.5000` | **`1.155e-14`** | `0.181637` | `0.203104` | `2 / 7.554442` |
| 37 | 37 | `0.151615` | `1.242330` | `41.1216` | **`4.530e-14`** | `0.138511` | `0.137958` | `2 / 7.563624` |
| 41 | 41 | `0.132929` | `1.456755` | `41.4024` | **`4.641e-14`** | `0.124415` | `0.132357` | `2 / 7.568522` |
| 43 | 43 | `0.126108` | `0.550619` | `40.2907` | **`4.163e-14`** | `0.129939` | `0.126836` | `2 / 7.570695` |

---

## 2. Instrument 2 — Open Toda Sorting Decay, Moser Scattering Entropy & Periodic Toda Spectral-Gap Density on Bulk High-Altitude Collatz Windows (`[P2]`, `[C]`, `[R]`)

### 2.1 Proved Structural Theorem (`[P2]`)

**Theorem `[P2]` (Exact $17$-Interval Sturmian Carry Toda Quasi-Periodic Band Rigidity, $\mathbb{F}_2[t]$ Zero-Gap Flat Crystal & Bulk $d$-Blindness):**  
For any length-$W$ trajectory window $(v_0, \dots, v_{W-1})$ and MSB-carry word $(c_0, \dots, c_{W-1})$ ($W = 16$), construct the Valuation Toda Lattice ($b_j = v_j - 2$, $a_j = 2^{-(v_j + v_{j+1})/4}$) and the Sturmian MSB-Carry Toda Lattice ($b_j = c_j - \log_2 q$, $a_j = \frac{1}{2} e^{(c_j - c_{j+1})/2}$, indices mod $W$ for periodic Toda). Then:
1. **Exact $\mathbb{F}_2[t]$ Zero-Gap Flat-Crystal Collapse:** Under polynomial Collatz $P \mapsto ((t+1)P + 1)/t^{v_t}$ on $\mathbb{F}_2[t]$ ($\deg P \ge 1$), $\deg((t+1)P + 1) - \deg P \equiv 1$ identically, so $b_j \equiv 0$ and $a_j \equiv \frac{1}{2}$ on every window. By `[P1a-2]`, its periodic Toda spectral gaps vanish identically ($\sum_{k=1}^{W-1} \gamma_k \equiv 0$), while its open Toda matrix is the uniform Toeplitz chain with exact spectral span $2\cos(\frac{\pi}{W+1}) = 2\cos(\frac{\pi}{17}) \approx 1.965946$ and exact Moser weights $r_k^2 = \frac{2}{W+1}\sin^2(\frac{k\pi}{W+1})$ ($H(r^2) = 2.525870$).
2. **Exact $(W+1)$-Interval Sturmian Carry Toda Law:** Along Benford-stationary high-altitude odd trajectories of $x \mapsto (qx + d)/2^{v}$ ($x_0 \to \infty$, odd $q \ge 3$), the fractional mantissa $m_j = \{\log_2 x_j\}$ evolves by the irrational rotation $m_{j+1} = (m_j + \alpha_q) \bmod 1 + O(|d|/x_j)$ ($\alpha_q = \{\log_2 q\} \notin \mathbb{Q}$), and $c_j = \lfloor \log_2 q \rfloor + \mathbf{1}[m_j + \alpha_q \ge 1]$. Because the discontinuity points $\{-k\alpha_q \bmod 1 : k = 0, \dots, W\}$ partition $[0, 1)$ into exactly $W + 1 = 17$ intervals $I_1^{(q)}, \dots, I_{17}^{(q)}$ on each of which $(c_0, \dots, c_{W-1})$ is constant, the asymptotic expectation of every Sturmian Carry Toda functional $F$ (Span, $H(r^2)$, Symes QR decay, Periodic Gap Fraction) is **100% $d$-independent** and equals the exact finite sum
   $$\mathbb{E}_{\mathrm{Sturm}(q)}[F] = \sum_{r=1}^{W+1} \big|I_r^{(q)}\big|\, F\big(\mathbf{c}(I_r^{(q)})\big),$$
   with telescoping determinant product $\prod_{j=0}^{W-1} a_j \equiv 2^{-W}$. Because Sturmian words are strictly balanced ($|\#_{\mathrm{hi}} - W\alpha_q| < 1$, prohibiting consecutive `1,1` runs for $q = 3$) whereas rate-matched i.i.d. $\mathrm{Bernoulli}(\alpha_3)$ carries admit unconstrained runs, `iidCarryRW` separates sharply in both open-Toda span and periodic spectral-gap density.
3. **100% Bulk $d$-Blindness Across All `3x+d` Maps:** Terras–Lagarias $2$-adic equidistribution forces $(v_0, \dots, v_{W-1}) \xrightarrow{d} \mathrm{Geom}(1/2)^{\otimes W}$ identically for all odd $(q, d)$ and $\mathbb{F}_2[t]$ (collapsing Valuation Toda onto a single universal law while separating sticky `SyncVM3(0.25)`), while (2) locks Carry Toda exclusively to $q$ (separating `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and `iidCarryRW`, while keeping all six `3x+d` maps statistically indistinguishable).

**Proof `[P2]`:**  
(1) Immediate from $\deg((t+1)P + 1) = \deg P + 1$ and the standard Dirichlet-boundary eigenvector formula $u_k^{(j)} = \sqrt{\frac{2}{W+1}}\sin(\frac{jk\pi}{W+1})$ for the uniform tridiagonal matrix $\frac{1}{2}\mathrm{tridiag}(1, 0, 1)$, combined with `[P1a-2]`.  
(2) For any odd $q \ge 3$, $\log_2 q \notin \mathbb{Q}$ by unique prime factorization, so $\{-k \alpha_q \bmod 1 : k = 0, \dots, W\}$ are $W+1$ distinct points in $[0, 1)$. For $m_0$ inside any open subinterval $I_r^{(q)}$ of this partition, none of the $W$ rotated phases $(m_0 + j\alpha_q) \bmod 1$ crosses $0$ or $1 - \alpha_q$, keeping the carry word $\mathbf{c}$ constant. Uniform Benford density of $m_0 \in [0, 1)$ gives the exact sum, independent of $d$ up to $O(W|d|/x_0) = O(2^{-470})$. Moreover, $\prod_{j=0}^{W-1} a_j = 2^{-W} \exp(\frac{1}{2}\sum_{j=0}^{W-1}(c_j - c_{j+1})) = 2^{-W}$.  
(3) Combines (2) with Terras–Lagarias $2$-adic equidistribution of finite-length valuation words. $\blacksquare$

### 2.2 Computational Verification (`[C]` — `inst2_bulk_toda.c`, `4.654 s`, `0` Failures)

- **Startup Self-Tests (`100` random Valuation + Carry lattices):** Adaptive RK4 vs literal matrix Symes QR: `T = 6.0` isospectral `eig_err = 3.444e-08`, `decay_conv(h vs h/2) = 1.440e-08`, literal matrix Symes QR diff `Carry(T=6) = 4.318e-08`, `Val(T=1) = 1.570e-07`.
- **Global Safety & Exact $\mathbb{F}_2[t]$ Flat Crystal (`48,000` Toda lattices, `12` ensembles $\times$ `2,000` independent `512`-bit windows):** `overflows = 0`, `interlace_viols = 0`, `MinBits >= 470` on all arithmetic maps; $\mathbb{F}_2[t]$ flat-crystal check across all `2,000` windows: `carry_errs = 0`, `gap_errs = 0`, `max_gap = 5.043e-15`, `span_err = 0.000e+00`, `H_err = 8.882e-16`.
- **Exact `17`-Interval Sturmian Theory (`[P2-2]`):**
  - `Sturm(q=3)`: `Span = 2.493965`, `H(r^2) = 1.297896`, `Decay = 0.052428`, `GapFrac = 0.932709`.
  - `Sturm(q=5)`: `Span = 2.474256`, `H(r^2) = 1.315790`, `Decay = 0.068405`, `GapFrac = 0.887046`.
  - `Sturm(q=7)`: `Span = 2.492677`, `H(r^2) = 1.532142`, `Decay = 0.059279`, `GapFrac = 0.888745`.
  - `F_2[t]` Flat Crystal: `Span = 1.965946`, `H(r^2) = 2.525870`, `GapFrac = 0.000000` (exact).

**Table 2A — Complete 12-Ensemble Bulk Valuation Toda & Sturmian MSB-Carry Toda Atlas (`N = 2,000` Independent $W = 16$ Benford-Stationary `512`-Bit Windows/Ensemble, `[P2]`):**

| Ensemble | MinB | Val Span | Val $H(r^2)$ | Val Decay | Val GapFrac | Carry Span | Carry $H(r^2)$ | Carry Decay | Carry GapFrac |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 480 | `5.50191` | `0.83338` | `0.03087` | `0.99351` | `2.49404` | `1.28266` | `0.05232` | `0.93328` |
| `3x-1` | 485 | `5.56416` | `0.84229` | `0.03188` | `0.99365` | `2.49370` | `1.29768` | `0.05268` | `0.93149` |
| `3x+5` | 479 | `5.56225` | `0.86040` | `0.03176` | `0.99414` | `2.49395` | `1.30564` | `0.05218` | `0.93249` |
| `3x-5` | 478 | `5.57777` | `0.81488` | `0.02976` | `0.99380` | `2.49390` | `1.28819` | `0.05259` | `0.93260` |
| `3x+7` | 481 | `5.49417` | `0.85610` | `0.03242` | `0.99288` | `2.49380` | `1.28457` | `0.05212` | `0.93384` |
| `3x+11` | 485 | `5.56216` | `0.84174` | `0.03172` | `0.99341` | `2.49399` | `1.28855` | `0.05240` | `0.93255` |
| **`5x+1`** | 494 | `5.58856` | `0.82499` | `0.03095` | `0.99351` | **`2.47415`** | `1.29398` | **`0.06812`** | **`0.88694`** |
| **`7x+1`** | 499 | `5.53332` | `0.83231` | `0.03050` | `0.99358` | `2.49282` | **`1.52729`** | **`0.05898`** | **`0.88861`** |
| **`F_2[t]`** | 470 | `5.53009` | `0.84540` | `0.03180` | `0.99310` | **`1.96595`** | **`2.52587`** | **`0.05607`** | **`0.00000`** |
| **`SyncVM3(.25)`** | — | **`5.31203`** | **`1.00778`** | **`0.03763`** | **`0.98424`** | `2.49411` | `1.29880` | `0.05219` | `0.93398` |
| `Geom(1/2)RW` | — | `5.55719` | `0.83289` | `0.03114` | `0.99316` | `2.49387` | `1.30159` | `0.05271` | `0.93218` |
| **`iidCarryRW`** | — | `5.56035` | `0.83318` | `0.03202` | `0.99395` | **`2.69532`** | `1.28423` | **`0.05492`** | **`0.95758`** |

*(Six-map `3x+d` bulk spreads are pure Monte Carlo noise: Valuation `Span = 0.08360`, `H(r^2) = 0.04552`, `Decay = 0.00266`, `GapFrac = 0.00125`; Carry `Span = 0.00034`, `H(r^2) = 0.02297`, `Decay = 0.00056`, `GapFrac = 0.00234`. Every single control — `SyncVM3(0.25)`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and `iidCarryRW` — separates cleanly on its targeted Toda lattice, while all six `3x+d` maps collapse onto `Geom(1/2)` + `Sturm(q=3)`.)*

---

## 3. Instrument 3 — Periodic Toda Spectral Curve $\Delta(\lambda)$, Interlacing Band-Gap Spectrum, Symes QR Decay & Moser Scattering Atlas on Real Primitive Cycles (`[P3]`, `[C]`, `[R]`)

### 3.1 Proved Structural Theorem (`[P3]`)

**Theorem `[P3]` (Exact Cyclic-Rotation Invariance, Periodic/Anti-Periodic Interlacing, Closed-Form Flaschka $4$th Integral & Arrangement Sensitivity on Real Primitive Cycles):**  
Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{i=0}^{L-1} v_i$, $\bar{v} = S/L$) be any aperiodic cyclic valuation word. Let $j^* \in \arg\min_{0 \le r < L} W_r$ ($W_r = r S - L \sum_{i=0}^{r-1} v_i$, ties broken by lexicographic minimality of $\mathbf{v}^{(r)}$) be the canonical Vervaat cut, set $\tilde{v}_j = v_{(j^* + j) \bmod L}$, and form the periodic Toda matrix $L_{\mathrm{per}}(\tilde{\mathbf{v}}; z)$ and open Toda matrix $L_{\mathrm{open}}(\tilde{\mathbf{v}})$ with $b_j = \tilde{v}_j - \bar{v}$ and $a_j = 2^{-(\tilde{v}_j + \tilde{v}_{(j+1)\bmod L})/4} > 0$. Then:
1. **Exact Alternating Periodic/Anti-Periodic Interlacing:** The $L$ periodic eigenvalues $\lambda_1^+ \ge \dots \ge \lambda_L^+$ ($z = +1$) and $L$ anti-periodic eigenvalues $\lambda_1^- \ge \dots \ge \lambda_L^-$ ($z = -1$) strictly interlace in alternating pairs:
   $$\lambda_1^+ > \lambda_1^- \ge \lambda_2^- > \lambda_2^+ \ge \lambda_3^+ > \lambda_3^- \ge \lambda_4^- > \dots > \lambda_{\min}^{\pm},$$
   where $\lambda_{\min}^{\pm} = \lambda_L^+$ for even $L$ and $\lambda_L^-$ for odd $L$, defining $L - 1$ nonnegative spectral gaps $\gamma_{2m-1} = \lambda_{2m-1}^- - \lambda_{2m}^- \ge 0$ and $\gamma_{2m} = \lambda_{2m}^+ - \lambda_{2m+1}^+ \ge 0$ with $\sum_{k=1}^{L-1} \gamma_k \in (0, \lambda_1^+ - \lambda_{\min}^{\pm})$ strictly for every non-constant (hence every aperiodic) word $\mathbf{v}$.
2. **Exact Closed-Form Periodic Flaschka $4$th Integral:** Because $L \ge 5$ precludes length-$4$ cycle-wrapping walks,
   $$\mathrm{tr}\big(L_{\mathrm{per}}(+1)^4\big) = \sum_{j=0}^{L-1}\Big(b_j^4 + 4 a_j^2 (b_j^2 + b_j b_{j+1} + b_{j+1}^2) + 2 a_j^4 + 4 a_j^2 a_{j+1}^2\Big).$$
3. **Bit-Exact Cyclic-Rotation Invariance & Strict Arrangement Sensitivity:** The `5` periodic Toda observables — `O1`: total gap fraction $\sum_{k=1}^{L-1} \gamma_k / (\lambda_1^+ - \lambda_{\min}^{\pm})$, `O2`: max gap fraction $\max_k \gamma_k / (\lambda_1^+ - \lambda_{\min}^{\pm})$, `O3`: gap Shannon entropy $H(\gamma_k / \sum \gamma_j)$, `O4`: normalized Flaschka $4$th integral $\frac{1}{L}\mathrm{tr}(L_{\mathrm{per}}(+1)^4)/(\mathrm{Var}(v)^2 + 1)$, and `O5`: midpoint Floquet log-magnitude $\frac{1}{L}\ln(1 + |\Delta(0)|)$ — are intrinsically cyclic-rotation invariant by similarity of $L_{\mathrm{per}}(\mathbf{v}; z)$. Evaluating `O1..O5` together with the `3` canonical open-Toda observables — `O6`: Symes QR sorting decay $-\frac{1}{6}\ln(\|a^{(6)}\|_2 / \|a^{(0)}\|_2)$, `O7`: Moser norming-constant Shannon entropy $H(r^2)$, and `O8`: Moser asymptotic phase-shift spread $\mathrm{std}_k(\ln(r_k^2 + 10^{-15}))$ — on the canonical Vervaat word $\tilde{\mathbf{v}}$ makes all `8` observables **bit-exact cyclic-rotation invariant** while genuinely sensitive to non-cyclic permutations of $\mathbf{v}$.

**Proof `[P3]`:**  
(1) By Sturm–Liouville oscillation theory for periodic Jacobi operators (van Moerbeke 1976), $\Delta(\lambda)$ is a degree-$L$ real polynomial whose $L - 1$ critical points $\mu_1 > \dots > \mu_{L-1}$ are all real and simple, with $(-1)^k \Delta(\mu_k) \ge 2$ and $\Delta(\lambda) \to +\infty$ as $\lambda \to +\infty$. Consequently $\Delta(\lambda)$ crosses $[-2, +2]$ monotonically across $L$ open spectral bands separated by $L - 1$ closed intervals (gaps) where $|\Delta(\lambda)| \ge 2$, producing the exact alternating chain above; non-constancy of aperiodic $\mathbf{v}$ implies at least one gap is strictly open ($\sum \gamma_k > 0$).  
(2) Direct enumeration of closed length-$4$ walks on the $L$-cycle ($L \ge 5$): $4$ stays ($b_j^4$), $2$ stays + $1$ edge traversed twice ($4 a_j^2(b_j^2 + b_j b_{j+1} + b_{j+1}^2)$ summed over both endpoints), double traversal of one edge ($2 a_j^4$), and traversal of two adjacent edges ($4 a_j^2 a_{j+1}^2$).  
(3) Aperiodicity makes all $L$ rotations of $\mathbf{v}$ distinct, so the lex-broken Vervaat minimizer produces an identical array $\tilde{\mathbf{v}}$ under every cyclic shift $\mathrm{rot}_k(\mathbf{v})$, enforcing bit-exact invariance of all `8` observables. $\blacksquare$

### 3.2 Computational Verification (`[C]` — `inst3_cycle_toda.c`, `8.254 s`, `0` Failures)

- **Primitive Cycle Atlas ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$):** **`413` real primitive cycles** ($\max L = 167$) — `3x+d (d>0)`: `92` StratA, `41` StratB; `3x+d (d<0)`: **`0` StratA** (exact), `79` StratB (`120` pooled `3x+d ALL StratB`); `5x+d (d>0)`: `34` StratA, `74` StratB; `5x+d (d<0)`: `10` StratA, `21` StratB; `7x+d`: `62` (`14` StratA, `48` StratB).
- **Self-Tests (`0` Failures across `124,313` Real + Null Periodic Toda Matrices):**
  - Arrangement sensitivity on `wA = {1,2,3,4,1,2,1,3,2}` vs `wB = {1,1,2,3,4,3,2,2,1}` ($L = 9, S = 19$): **`8 / 8` observables shift strictly** (`O1: 0.990929 vs 0.992029`, `O2: 0.254812 vs 0.230027`, `O3: 1.833014 vs 1.951267`, `O4: 2.031330 vs 2.681531`, `O5: 0.494241 vs 0.444605`, `O6: 0.063699 vs 0.072095`, `O7: 0.318115 vs 0.609497`, `O8: 4.270409 vs 5.591118`). Active variance across the `413` real cycles: `[394, 411, 410, 412, 411, 411, 409, 411] / 413` vs $\mathcal{P}(\mathbf{v})$ and `[397, 413, 413, 413, 412, 413, 412, 413] / 413` vs $\mathcal{G}(L, S)$.
  - Floquet determinant cross-check (`20` real cycles, $z = \pm 1, \lambda = 0$): `max_rel = 1.938e-16` ($\le 10^{-11}$); closed-form $\mathrm{tr}(L_{\mathrm{per}}(+1)^4)$ cross-check across all `413` real cycles: `6.184e-15`; `O6` RK4 accuracy vs fine reference: `1.154e-05`.
  - Bit-exact cyclic-rotation invariance across all **`6,017` non-trivial shifts**: **`rot_errs = 0`, `max_diff = 0.0e+00`**; raw uncut periodic `O1..O5` cyclic invariance (`25` cycles): `2.659e-15`.
  - Exact alternating periodic/anti-periodic interlacing across all **`124,313`** real + null periodic Toda matrices: **`interlace_viols = 0`**.

**Table 3-1 — Stouffer $Z$-Scores vs Exact Aperiodic Permutation Null $\mathcal{P}(\mathbf{v})$ (`R = 150`/Cycle):**

| Stratum | $N$ | `O1`: GapFrac | `O2`: MaxGap | `O3`: $H(\gamma)$ | `O4`: Flaschka $I_4$ | `O5`: $\frac{1}{L}\ln(1+\|\Delta(0)\|)$ | `O6`: Symes Decay | `O7`: Moser $H(r^2)$ | `O8`: Phase Spread |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+0.31` | `+0.42` | `+1.27` | `+0.79` | `-1.44` | `-0.97` | `+0.09` | `-0.23` |
| `3x+d d>0 StratB` | 41 | `-0.94` | `+0.87` | `-0.25` | `-0.48` | `+0.17` | `+1.45` | `+1.59` | `+0.05` |
| `3x+d d<0 StratB` | 79 | `+0.58` | `+0.31` | `-0.19` | `-1.38` | `+1.73` | `+0.62` | `-1.13` | `-0.05` |
| **`3x+d ALL StratB`** | **120** | **`-0.09`** | **`+0.76`** | **`-0.30`** | **`-1.39`** | **`+1.50`** | **`+1.34`** | **`+0.01`** | **`-0.02`** |
| `5x+d d>0 StratA` | 34 | `-0.58` | `+0.26` | `-1.15` | `+0.10` | `+1.78` | `-3.07` | `-0.70` | `-0.34` |
| `5x+d d>0 StratB` | 74 | `+0.33` | `-1.01` | `+0.83` | `+1.12` | `-0.59` | `-1.27` | `+1.31` | `+1.68` |
| `5x+d d<0 StratA` | 10 | `-1.50` | `+0.36` | `-0.82` | `-0.65` | `+0.03` | `-1.58` | `-0.10` | `+0.41` |
| `5x+d d<0 StratB` | 21 | `-0.36` | `-0.85` | `+1.15` | `+1.59` | `-1.72` | `+0.02` | `+0.07` | `+0.44` |
| `7x+d all` | 62 | `+1.30` | `-0.45` | `+1.89` | `+1.27` | `-1.54` | `-0.99` | `+0.20` | `+0.88` |

**Table 3-2 — Stouffer $Z$-Scores vs Exact Uniform Aperiodic Composition Null $\mathcal{G}(L, S)$ (`R = 150`/Cycle):**

| Stratum | $N$ | `O1`: GapFrac | `O2`: MaxGap | `O3`: $H(\gamma)$ | `O4`: Flaschka $I_4$ | `O5`: $\frac{1}{L}\ln(1+\|\Delta(0)\|)$ | `O6`: Symes Decay | `O7`: Moser $H(r^2)$ | `O8`: Phase Spread |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+1.31` | `+1.71` | `-1.42` | `+2.04` | `-0.62` | `-1.79` | `-0.41` | `-0.08` |
| `3x+d d>0 StratB` | 41 | `+0.10` | `+2.56` | `-2.35` | `+1.98` | `+0.11` | `+1.29` | `+0.59` | `-0.67` |
| `3x+d d<0 StratB` | 79 | `-0.16` | `-0.29` | `+0.15` | `-0.09` | `+1.11` | `+1.10` | `-0.57` | `+0.17` |
| **`3x+d ALL StratB`** | **120** | **`-0.07`** | **`+1.27`** | **`-1.25`** | **`+1.08`** | **`+0.96`** | **`+1.65`** | **`-0.12`** | **`-0.25`** |
| `5x+d d>0 StratA` | 34 | `+0.44` | `+1.13` | `-0.91` | `+1.73` | `+1.59` | `-2.28` | `-1.57` | `-0.58` |
| `5x+d d>0 StratB` | 74 | `-0.39` | `-1.11` | `+1.42` | `-0.92` | `-0.44` | `-0.79` | `+2.68` | `+2.32` |
| `5x+d d<0 StratA` | 10 | `-0.56` | `+0.44` | `-0.92` | `+0.54` | `+0.63` | `-1.11` | `-0.21` | `+0.05` |
| `5x+d d<0 StratB` | 21 | `-2.08` | `+1.03` | `-0.78` | `+1.22` | `-1.44` | `-0.37` | `+0.44` | `-0.39` |
| `7x+d all` | 62 | `+0.37` | `-1.45` | `+2.01` | `-0.45` | `-1.15` | `-1.21` | `+0.04` | `+0.16` |

*(Across all `128` disjoint `(stratum x observable x null)` cells, $\alpha = 0.01$ Bonferroni threshold `3.57`: **`0 / 128` cells survive** — global disjoint `max |Z| = 3.07` vs $\mathcal{P}(\mathbf{v})$ and `2.68` vs $\mathcal{G}(L, S)$; pooled Collatz-relevant `3x+d ALL StratB` lies entirely inside `[-1.39, +1.50]` vs $\mathcal{P}(\mathbf{v})$ and `[-1.25, +1.65]` vs $\mathcal{G}(L, S)$ across all `16` observable $\times$ null pairs.)*

---

## 4. Autopsy Verdict & Elimination Filter Entry (`[R]`)

**Elimination Filter Test `480` (`C453` — Integrable Toda Lattices & Flaschka Lax-Pair Isospectral Flows: Open & Periodic Toda Equations $\dot{L} = [B, L]$, Symes QR Time-1 Isospectral Flow, Moser Norming-Constant Scattering & van Moerbeke–Mumford Periodic Floquet Spectral Curves $\Delta(\lambda)$): `KILLED` (`[R]`, `0` LOC Lean).**

1. **Exact Cyclic-Shift & Prime-Affine Lanczos Rigidity Enforces $100\%$ Modular $d$-Blindness (`[P1a]`, `[P1b]`, `[R]`):** On $2$-adic ruler-word periodic Toda lattices $R_M$ ($M = 4..7$, length $8..64$), odd-multiplier invertibility mod $2^{M-1}$ locks all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) to the identical Floquet discriminant $\Delta(\lambda)$ and identical spectral gaps (`max_5map_gap_diff = 2.132e-14`, `max_5map_Delta_rel = 5.777e-17`). On prime-affine Schreier graphs $\mathcal{S}_p^{(q,d)}(4)$ ($p \in [11, 43]$), $\psi_d$-invariant Lanczos tridiagonalization locks `3x+1 == 3x-1 == 3x+5` identically (`max_3map_Lanczos = 1.330e-13`, `decay_diff = 1.030e-14`) even as `5x+1`, `7x+1`, and Abelian `3x+p` (exact Krylov collapse $m \equiv 2$) separate cleanly.
2. **Bulk Valuation & Sturmian MSB-Carry Toda Lattices Separate Every Non-$d$ Control Yet Remain $100\%$ $d$-Blind (`[P2]`, `[R]`):** Across `48,000` high-altitude `512`-bit Toda lattices (`0` overflows/interlacing violations), exact `17`-interval Three-Distance Sturmian predictions nail `3x+d`, `5x+1`, and `7x+1`, carry-free $\mathbb{F}_2[t]$ collapses identically to the zero-gap flat crystal (`max_gap = 5.043e-15`), `SyncVM3(0.25)` separates sharply on Valuation Toda, and rate-matched `iidCarryRW` separates sharply on Carry Toda — yet all six `3x+d` maps remain statistically indistinguishable.
3. **Real Primitive Cycles Exhibit Zero Periodic Toda Spectral-Curve or Moser Scattering Obstruction (`[P3]`, `[R]`):** Across all `413` real primitive cycles (`124,313` periodic Toda matrices, `0` interlacing violations, `0 / 6,017` rotation errors, `8 / 8` arrangement-sensitive observables), **`0 / 128`** disjoint cells reach Bonferroni significance (`max |Z| = 3.07` vs $\mathcal{P}(\mathbf{v})$, `2.68` vs $\mathcal{G}(L, S)$), and pooled Collatz-relevant `3x+d ALL StratB` (`N = 120`) sits tightly inside `[-1.39, +1.65]`. Integrable Toda Lax-pair flows, Symes QR sorting, Moser scattering data, and periodic Floquet spectral curves do not obstruct Collatz cycles and are closed at `0` LOC Lean.


---

# Wave 197A-B (`C454`, Elimination Filter Test `481`): Quantum Integrable Spin Chains & Algebraic Bethe Ansatz — Yang–Baxter $R$-Matrices (XXX & Trigonometric XXZ / $U_q(\mathfrak{sl}_2)$), Commuting Transfer Matrices $[t(\lambda), t(\mu)] = 0$, Baxter $T$-$Q$, Yang–Baxter $S_L$-Blindness Theorem, Magnon Sectors & Quantum Loschmidt Echo

- **Continent:** `C454` — Quantum Integrable Spin Chains & Algebraic Bethe Ansatz: Rational XXX & Trigonometric/Hyperbolic XXZ ($U_q(\mathfrak{sl}_2)$) Yang–Baxter $R$-Matrices, Inhomogeneous Monodromy & Commuting Transfer Matrices $[t(\lambda; \boldsymbol{\xi}), t(\mu; \boldsymbol{\xi})] = 0$, Exact Algebraic Bethe Ansatz & Baxter $T$-$Q$ Equation, Exact Yang–Baxter $S_L$-Blindness Barrier, Higher QISM Conserved Charge $Q_3 = i\sum[h_{j,j+1}, h_{j+1,j+2}]$, Disordered $M=1, 2$ Magnon Sectors, and Exact Quantum Loschmidt Echo
- **Elimination Filter Entry:** **Test `481` — `KILLED` (`[R]`, `0` LOC Lean; `[0-HIT]` virgin continent strictly orthogonal to `C1–C453`)**
- **Verification:** Independent strict-C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary) replay across all three instruments completed in **`11.757 s`** total wall time (`inst1_ybe_bethe`: `0.817 s`, `inst2_bulk_spinchain`: `1.360 s`, `inst3_cycle_bethe`: `7.428 s`), exit `0`, **`0` YBE, commutativity, Bethe, Baxter $T$-$Q$, log-derivative, intertwiner, domain-wall, $Q_3$, or rotation-invariance errors**.
- **Epistemic Legend:** `[P]` Proved mathematical theorem with complete self-contained proof below; `[C]` Exact or high-precision computation reproduced by `replay.sh`; `[R]` Refuted / killed obstruction mechanism; `[H]` Open structural note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `481` KILLED, `0` LOC Lean):** No quantum integrable spin-chain invariant — neither rational XXX nor trigonometric/hyperbolic XXZ ($U_q(\mathfrak{sl}_2)$) inhomogeneous transfer matrices $t(\lambda; \boldsymbol{\xi})$, Algebraic Bethe roots and Baxter $T$-$Q$ eigenvalues, higher QISM local charges ($H_{\mathrm{XXX}}$, $Q_3$), $2$-adic ruler-word or prime-affine XXZ magnon spectra, Sturmian carry-state quantum energy variance and $256$-dim Loschmidt echo, nor periodic disordered $M=1, 2$ magnon localization, level-spacing ratios, and return probabilities — separates `3x+1` from mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)` RW, `IID-Carry(a3)`, $\mathrm{Ab}_3^*$, `RandP`) or detects any non-null arithmetic obstruction on real primitive cycles:
   - **Exact Yang–Baxter Engine, Algebraic Bethe Ansatz, Baxter $T$-$Q$, Exact Yang–Baxter $S_L$-Blindness Barrier & $2$-Adic / Prime-Affine Rigidity (`[P1a]`, `[P1b]`, `[C]`, `[R]`):** Verified first-principles rational XXX and trigonometric/hyperbolic XXZ $R$-matrices (`YBE <= 5.99e-15`), exact inhomogeneous transfer-matrix commutativity $\|[t(\lambda; \boldsymbol{\xi}), t(\mu; \boldsymbol{\xi})]\|_F / \|t^2\|_F \le 7.00 \times 10^{-16}$ on $L = 4..7$, exact $M=1$ and $M=2$ homogeneous and inhomogeneous Algebraic Bethe eigenstates $B(\lambda_1)|\Omega\rangle$ and $B(\lambda_1)B(\lambda_2)|\Omega\rangle$ at $L = 6$ (`BAE <= 1.50e-15`, `eig_err <= 1.03e-15`, `Baxter T-Q <= 7.65e-16`), exact logarithmic derivative $H_{\mathrm{XXX}} = \frac{i}{2}t'(0)t(0)^{-1} - \frac{L}{4}I$ (`<= 2.60e-15`), and integrable XXZ Poisson ($\langle r \rangle = 0.3910$ vs $0.3863$) vs non-integrable $J_1$-$J_2$ GOE ($\langle r \rangle = 0.5340$ vs $0.5307$) level-spacing calibration at $L = 12, M = 5$. Proved **`[P1a]` (Exact Yang–Baxter $S_L$-Blindness Barrier)**: via local 2-qubit braided intertwiners $\check{R}_{j,j+1}(\xi_{j+1}-\xi_j) = P_{j,j+1}R_{j,j+1}(\xi_{j+1}-\xi_j)$ (which are **exact unitaries** $U_{j,j+1} = \check{R}_{j,j+1}/\sqrt{(\Delta\xi)^2+1}$ for real XXX inhomogeneities!), $t(\lambda; \pi(\boldsymbol{\xi}))$ is **EXACTLY SIMILAR** (unitarily equivalent for XXX) to $t(\lambda; \boldsymbol{\xi})$ for **every permutation $\pi \in S_L$** (verified across `100` random shuffles each at $L = 5, 6, 7$: `rel_XXX_sim <= 5.98e-16`, `XXX_unit <= 1.05e-14`, `rel_XXZ_sim <= 2.36e-15`), proving that **no spectral invariant or Bethe root of a pure inhomogeneous XXX/XXZ transfer matrix can ever separate any cycle from its permutation null $\mathcal{P}(\mathbf{v})$**. Proved **`[P1b]`**: for every $M \ge 1$ and every odd $(q, d)$, the $2$-adic ruler word $\mathbf{r}_M^{(q,d)}(k) = \min(v_2(q(2k+1)+d), M)$ is an **exact cyclic shift** $R_M((k+k_0)\bmod 2^{M-1})$ ($k_0 \equiv q^{-1}\frac{q+d}{2}\bmod 2^{M-1}$), locking the entire $2^{2^{M-1}}$-dim disordered XXZ and transfer-matrix spectra **100% $(q, d)$-invariant across all `5` maps** (`R_3, R_4`: `shift_errs = 0`, `max_spec_diff <= 7.11e-15`), while $\psi_d(x) \equiv dx \pmod p$ locks the prime-affine XXZ spin chain $H_{\mathrm{XXZ}}(\mathcal{S}_p^{(q,d)}(4); \Delta = 0.7)$ **100% $d$-invariant (`3x+1 == 3x-1 == 3x+5`) across all `10` primes $p \in [11, 43]$ in both $M=1$ and $M=2$ sectors** (`max_d_diff = 4.25e-15`).
   - **Exact Sturmian Antiferromagnetic XXZ Energy Floor, Exact Domain-Wall Quantum Variance Formula, $256$-Dim Loschmidt Echo & Bulk $d$-Blindness (`[P2]`, `[C]`, `[R]`):** Proved analytically and verified to **`0.000e+00`** across all $2^8 = 256$ basis states that on any computational spin state $|\mathbf{s}\rangle$, $\langle \mathbf{s}|H_{\mathrm{XXZ}}|\mathbf{s}\rangle = \frac{\Delta}{4}\sum_j s_j s_{j+1}$ and the exact quantum energy variance (short-time Loschmidt decay rate) is $\mathrm{Var}_{\mathbf{s}}(H_{\mathrm{XXZ}}) = \frac{1}{4}N_{\mathrm{dw}}(\mathbf{s})$ (independent of $\Delta$!). On $q = 3$ Sturmian carries ($s_j \in \{-1,+1\}$, forbidden $(-1,-1)$), proved exact antiferromagnetic floor $\mathbb{E}[s_j s_{j+1}] = 4\log_2 3 - 7 = -0.660150\dots$ and exact variance per bond $\frac{1}{2}(2 - \log_2 3) = 0.207519\dots$ (vs $+0.028875$ / $0.121391$ for rate-matched `IID-Carry(a3)` and $+1.000000$ / $0.000000$ ferromagnetic eigenstate ceiling for $\mathbb{F}_2[t]$). Across `12` ensembles $\times$ `N = 2,000` independent 512-bit windows ($W = 16$ and $W = 8$, `MinB >= 323`, `0` overflows), observed **`0 / 180,000`** forbidden $(-1,-1)$ pairs across all six `3x+d` maps and massive control separations (`+60\sigma` to `+1358\sigma` on carry energy/Loschmidt echo; `-7.83\sigma` on disordered $M=1$ magnon localization IPR and `-6.85\sigma` on $M=2$ bound-state shift for `SyncVM3(0.25)`), while **all six `3x+d` maps remain 100% bulk $d$-blind** (`max |Z| = 2.89` across all `30` `(map x observable)` cells).
   - **All-413 Real Primitive Cycle Disordered Magnon ($M=1, 2$) & Exact QISM $Q_3$ Charge Atlas (`[P3]`, `[C]`, `[R]`):** Proved exact closed-form 4-site spin-correlation identity for the higher integrable QISM charge $Q_3 = i\sum_{j=0}^{L-1}[h_{j,j+1}, h_{j+1,j+2}]$, namely $\mathrm{Var}_{\mathbf{s}}(Q_3)/L = \frac{1}{16L}\sum_{j=0}^{L-1}[4\,\mathbf{1}_{s_j\neq s_{j+1}}\mathbf{1}_{s_{j-1}=s_{j+2}} + \mathbf{1}_{s_j\neq s_{j+2}}]$ for all $L \ge 5$, verified against the full $2^L \times 2^L$ matrix on $L = 5, 6, 7$ (`224` basis states) to **`0.000e+00`** (`||[Q_3, H_XXX]||_F = 0.000e+00`). Verified `[P1a]` $S_L$-blindness directly on all **`161` short real cycles ($L \le 7$, `322` shuffles: `max_rel_sim = 1.12e-15`, `0` errors)**, exact cyclic-rotation invariance across all **`6,017` non-trivial shifts** on all **`413` real cycles** (canonical `0.000e+00`, raw unitary `3.99e-14`), exact **`8 / 8` arrangement sensitivity**, and strong sorted-multiset positive-control power (**`max |Z_pos| = 76.02`**). Across all **`128` disjoint `(stratum x observable x null)` cells** ($M = 80$/cycle for both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$), **`0 / 128`** reach the $\alpha = 0.01$ Bonferroni threshold `3.574` (`max |Z_P| = 3.20`, `max |Z_G| = 3.33`, both in `7x+d all` where we prove `35/35` `(L=5, S=14)` cycles with $3 \mid (7^5 - 2^{14})/|d|$ obey the elementary mod-3 parity congruence $\sum_{j=0}^4 (-1)^{A_j} \equiv 0 \pmod 3$ that is provably impossible for $q=3$; excluding `(5, 14)` drops `7x+d` to `+1.59 / +1.52`). Pooled Collatz-relevant **`3x+d ALL StratB` (`N = 120`)** sits dead flat inside **`[-1.61, +1.07]`** vs $\mathcal{P}(\mathbf{v})$ and **`[-0.84, +1.03]`** vs $\mathcal{G}(L, S)$, and short-cycle interacting $M=2$ magnon binding (`L <= 8`, `N = 182`) is flat at `Z_P = -0.29`, `Z_G = -0.39` on `3x+d StratB`.

2. **Four Unconditional Proved Structural Theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`):**

| Theorem | Tag | Statement Summary | Exact Verification (`replay.sh`) |
|---|---|---|---|
| **P1a** | `[P][C]` | Exact XXX/XXZ Yang–Baxter $R$-matrix algebra, commuting transfer matrices $[t(\lambda;\boldsymbol{\xi}), t(\mu;\boldsymbol{\xi})]=0$, Algebraic Bethe Ansatz & Baxter $T$-$Q$, exact log-derivative $H_{\mathrm{XXX}} = \frac{i}{2}t'(0)t(0)^{-1}-\frac{L}{4}I$, and **Exact Yang–Baxter $S_L$-Blindness Barrier**: $t(\lambda;\pi(\boldsymbol{\xi}))$ is similar (unitarily equivalent for real XXX) to $t(\lambda;\boldsymbol{\xi})$ for every $\pi \in S_L$. | `inst1`: `YBE <= 5.99e-15`, `comm <= 7.00e-16`, `Bethe/TQ <= 1.03e-15`, `logD <= 2.60e-15`, `300` shuffles `L=5..7`: `XXX_sim <= 5.98e-16`, `XXZ_sim <= 2.36e-15`, `0` errs. |
| **P1b** | `[P][C]` | Exact $2$-adic ruler-word cyclic-shift lock $\mathbf{r}_M^{(q,d)}(k) = R_M((k+k_0)\bmod 2^{M-1})$ ($\forall M \ge 1$, all odd $(q,d)$), forcing 100% 5-map $(q,d)$-invariance of full $2^{2^{M-1}}$-dim spin chains, plus exact prime-affine XXZ $d$-invariance on $\mathcal{S}_p^{(q,d)}(4)$ in all magnon sectors ($M=1, 2$) and exact domain-wall trace law $\mathrm{tr}((H^{(2)})^2) = \sum_{i<j}[(\frac{\Delta}{2}E_{\mathrm{dw}})^2 + \frac{1}{4}E_{\mathrm{dw}}]$. | `inst1`: `R_3, R_4` `5`-map `shift_errs=0`, `spec_diff <= 7.11e-15`; `10` primes $p \in [11,43]$ `3x+d` `max_d_diff = 4.25e-15`, `0` errs. |
| **P2** | `[P][C]` | Exact computational-state variance law $\mathrm{Var}_{\mathbf{s}}(H_{\mathrm{XXZ}}) = \frac{1}{4}N_{\mathrm{dw}}(\mathbf{s})$ (exact short-time Loschmidt decay rate, $\Delta$-independent); exact $q=3$ Sturmian antiferromagnetic floor $\mathbb{E}[s_j s_{j+1}] = 4\log_2 3 - 7 = -0.660150$ and $\mathrm{Var}/(W-1) = \frac{2-\log_2 3}{2} = 0.207519$ (vs $+0.028875$ `IID-Carry(a3)`, $+1.000000$ $\mathbb{F}_2[t]$); 100% bulk $d$-blindness across `3x+d`. | `inst2`: all `256` states `exp_err=0.000e+00`, `var_err=0.000e+00`; `0 / 180,000` `(-1,-1)` hits on `3x+d`; `3x+d` `max |Z| = 2.89` vs `60\sigma–1358\sigma` controls; `0` errs. |
| **P3** | `[P][C]` | Exact cyclic-rotation unitary conjugacy of periodic $H_{\mathrm{dis}}^{(1)}(\mathbf{v})$ and exact closed-form QISM higher-charge variance identity $\mathrm{Var}_{\mathbf{s}}(Q_3)/L = \frac{1}{16L}\sum_{j=0}^{L-1}[4\,\mathbf{1}_{s_j\neq s_{j+1}}\mathbf{1}_{s_{j-1}=s_{j+2}} + \mathbf{1}_{s_j\neq s_{j+2}}]$ ($\forall L \ge 5$), plus exact `8/8` arrangement sensitivity and mod-3 parity-lock diagnosis of `7x+d (L=5, S=14)`. | `inst3`: `Q3` `2^L`-dim (`224` states) `err = 0.000e+00`; `161` short cycles `S_L`-blind `1.12e-15`; `6,017` shifts `0.000e+00`; `max |Z_pos| = 76.02`; `0/128` Bonf hits (`3x+d` StratB `[-1.61, +1.07]`). |

---

## 1. Instrument 1 — Yang–Baxter $R$-Matrices (XXX & XXZ), Algebraic Bethe Ansatz, Baxter $T$-$Q$, Yang–Baxter $S_L$-Blindness & $2$-Adic / Prime-Affine Rigidity (`[P1a]`, `[P1b]`, `[C]`)

### 1.1 Theorem `[P1a]` (Exact Yang–Baxter Algebra, Algebraic Bethe Ansatz, Baxter $T$-$Q$ & Yang–Baxter $S_L$-Blindness Barrier)

**Theorem `[P1a]`:** On $\mathbb{C}^2 \otimes \mathbb{C}^2$ in the basis $\{|{\uparrow\uparrow}\rangle, |{\uparrow\downarrow}\rangle, |{\downarrow\uparrow}\rangle, |{\downarrow\downarrow}\rangle\}$, define the rational XXX and trigonometric/hyperbolic XXZ ($U_q(\mathfrak{sl}_2)$, $\Delta = \cos\eta$) six-vertex $R$-matrices
$$R^{\mathrm{XXX}}(\lambda) = \lambda I_4 + i P, \qquad R^{\mathrm{XXZ}}(\lambda; \eta) = \begin{pmatrix} \sin(\lambda+\eta) & 0 & 0 & 0 \\ 0 & \sin\lambda & \sin\eta & 0 \\ 0 & \sin\eta & \sin\lambda & 0 \\ 0 & 0 & 0 & \sin(\lambda+\eta) \end{pmatrix},$$
and for any inhomogeneity vector $\boldsymbol{\xi} = (\xi_1, \dots, \xi_L) \in \mathbb{C}^L$, define the auxiliary-space monodromy and transfer matrices on $\mathcal{H}_0 \otimes (\mathbb{C}^2)^{\otimes L}$:
$$T_0(\lambda; \boldsymbol{\xi}) = R_{01}(\lambda - \xi_1) R_{02}(\lambda - \xi_2) \cdots R_{0L}(\lambda - \xi_L) = \begin{pmatrix} A(\lambda) & B(\lambda) \\ C(\lambda) & D(\lambda) \end{pmatrix}_0, \qquad t(\lambda; \boldsymbol{\xi}) = \mathrm{Tr}_0 T_0(\lambda; \boldsymbol{\xi}) = A(\lambda) + D(\lambda).$$
Then:
1. **Exact Yang–Baxter & Commuting Transfer Matrices (`[P]`):** Both $R^{\mathrm{XXX}}$ and $R^{\mathrm{XXZ}}$ satisfy $R_{12}(\lambda-\mu) R_{13}(\lambda) R_{23}(\mu) = R_{23}(\mu) R_{13}(\lambda) R_{12}(\lambda-\mu)$ identically on $(\mathbb{C}^2)^{\otimes 3}$, forcing the RTT relation $R_{00'}(\lambda-\mu) T_0(\lambda;\boldsymbol{\xi}) T_{0'}(\mu;\boldsymbol{\xi}) = T_{0'}(\mu;\boldsymbol{\xi}) T_0(\lambda;\boldsymbol{\xi}) R_{00'}(\lambda-\mu)$ and exact commutativity $[t(\lambda; \boldsymbol{\xi}), t(\mu; \boldsymbol{\xi})] = 0$ for all $\lambda, \mu \in \mathbb{C}$ and all $\boldsymbol{\xi} \in \mathbb{C}^L$.
2. **Exact Algebraic Bethe Ansatz & Baxter $T$-$Q$ (`[P]`):** For the XXX chain with pseudovacuum $|\Omega\rangle = |{\uparrow\cdots\uparrow}\rangle$, $a(\mu) = \prod_{n=1}^L (\mu - \xi_n + i)$, $d(\mu) = \prod_{n=1}^L (\mu - \xi_n)$, and any pairwise-distinct solution $\{\lambda_1, \dots, \lambda_M\}$ of the Bethe Ansatz Equations
   $$\frac{a(\lambda_j)}{d(\lambda_j)} = \prod_{k \neq j} \frac{\lambda_j - \lambda_k + i}{\lambda_j - \lambda_k - i} \qquad (j = 1, \dots, M),$$
   the Bethe vector $|\Psi_{\mathrm{BA}}\rangle = \prod_{k=1}^M B(\lambda_k)|\Omega\rangle$ satisfies $t(\mu)|\Psi_{\mathrm{BA}}\rangle = \Lambda(\mu)|\Psi_{\mathrm{BA}}\rangle$ for all $\mu \in \mathbb{C}$, where $\Lambda(\mu)$ and $Q(\mu) = \prod_{k=1}^M (\mu - \lambda_k)$ obey **Baxter's $T$-$Q$ relation**:
   $$\Lambda(\mu) Q(\mu) = a(\mu) Q(\mu - i) + d(\mu) Q(\mu + i).$$
3. **Exact Logarithmic Derivative (`[P]`):** At $\boldsymbol{\xi} = \mathbf{0}$, $t(0) = i^L U_{\mathrm{shift}}$ is unitary and
   $$H_{\mathrm{XXX}} = \sum_{j=1}^L \mathbf{S}_j \cdot \mathbf{S}_{j+1} = \frac{i}{2}\, t'(0) t(0)^{-1} - \frac{L}{4} I.$$
4. **Exact Yang–Baxter $S_L$-Blindness Barrier (`[P]`):** Define the braided 2-qubit operator $\check{R}_{j,j+1}(w) := P_{j,j+1} R_{j,j+1}(w)$ acting on adjacent quantum sites $(j, j+1)$. For every adjacent transposition $\tau_j = (j, j+1) \in S_L$,
   $$\check{R}_{j,j+1}(\xi_{j+1} - \xi_j)\, T_0(\lambda; \boldsymbol{\xi}) = T_0(\lambda; \tau_j(\boldsymbol{\xi}))\, \check{R}_{j,j+1}(\xi_{j+1} - \xi_j).$$
   - For **XXX** with **any real** $\boldsymbol{\xi} \in \mathbb{R}^L$: $\check{R}(w)^\dagger \check{R}(w) = (w^2 + 1) I_4$, so $U_{j,j+1}(w) = (w^2 + 1)^{-1/2}\check{R}_{j,j+1}(w)$ is **strictly unitary** with zero singular points. Composing along any reduced word of $\pi \in S_L$ yields an explicit unitary $U_\pi \in U(2^L)$ such that
     $$t^{\mathrm{XXX}}(\lambda; \pi(\boldsymbol{\xi})) = U_\pi\, t^{\mathrm{XXX}}(\lambda; \boldsymbol{\xi})\, U_\pi^\dagger \qquad (\forall\, \pi \in S_L,\; \forall\, \boldsymbol{\xi} \in \mathbb{R}^L,\; \forall\, \lambda \in \mathbb{C}).$$
   - For **XXZ** ($\Delta = \cos\eta$): $\det \check{R}^{\mathrm{XXZ}}(w; \eta) = \sin^3(\eta + w)\sin(\eta - w) \neq 0$ for generic $\boldsymbol{\xi}$ ($\xi_j - \xi_k \not\equiv \pm\eta \pmod\pi$), yielding an invertible intertwiner $W_\pi$ with $t^{\mathrm{XXZ}}(\lambda; \pi(\boldsymbol{\xi})) = W_\pi t^{\mathrm{XXZ}}(\lambda; \boldsymbol{\xi}) W_\pi^{-1}$ (and by polynomial/analytic continuity of $\det(\mu I - t(\lambda;\boldsymbol{\xi}))$, exact spectral identity for **all** $\boldsymbol{\xi} \in \mathbb{C}^L$).
   - **Obstruction Kill:** Consequently, **no spectral invariant, trace moment, conserved charge, transfer eigenvalue $\Lambda(\lambda)$, or Bethe root of $t(\lambda; \boldsymbol{\xi}(\mathbf{v}))$ can ever distinguish any valuation word $\mathbf{v}$ from any permutation in $\mathcal{P}(\mathbf{v})$**.

**Proof `[P1a]`:**
(1) Expanding $R^{\mathrm{XXX}}_{12}(u)R^{\mathrm{XXX}}_{13}(v)R^{\mathrm{XXX}}_{23}(w)$ with $u = \lambda-\mu, v = \lambda, w = \mu$ ($u + w = v$) matches order-by-order in $i$ via $P_{12}P_{13}P_{23} = P_{23}P_{13}P_{12} = P_{13}$, $P_{12}P_{13} = P_{13}P_{23} = P_{23}P_{12} = (132)$, and $P_{12}P_{23} = P_{23}P_{13} = P_{13}P_{12} = (123)$. For $R^{\mathrm{XXZ}}$, all $64$ entries reduce to the standard trigonometric addition identity on $\sin(\lambda-\mu+\eta)\sin\lambda\sin\mu$. Induction on $L$ transfers $R_{00'}(\lambda-\mu)$ across $L_{0,n}(\lambda)L_{0',n}(\mu) = R_{0n}(\lambda-\xi_n)R_{0'n}(\mu-\xi_n)$, giving RTT; multiplying by $R_{00'}(\lambda-\mu)^{-1}$ and taking $\mathrm{Tr}_{0,0'}$ gives $[t(\lambda), t(\mu)] = 0$.
(2) Reading the $(00, 10)$ and $(10, 11)$ auxiliary matrix elements of RTT yields $[B(\lambda), B(\mu)] = 0$, $A(\mu)B(\lambda) = \frac{\lambda-\mu+i}{\lambda-\mu}B(\lambda)A(\mu) - \frac{i}{\lambda-\mu}B(\mu)A(\lambda)$, and $D(\mu)B(\lambda) = \frac{\mu-\lambda+i}{\mu-\lambda}B(\lambda)D(\mu) - \frac{i}{\mu-\lambda}B(\mu)D(\lambda)$. Commuting $A(\mu) + D(\mu)$ across $\prod_{k=1}^M B(\lambda_k)$ on $|\Omega\rangle$ cancels all unwanted terms iff the BAE hold, leaving eigenvalue $\Lambda(\mu) = a(\mu)\frac{Q(\mu-i)}{Q(\mu)} + d(\mu)\frac{Q(\mu+i)}{Q(\mu)}$.
(3) At $\boldsymbol{\xi} = \mathbf{0}$, $T_0(0) = i^L P_{01}\cdots P_{0L}$ and $T_0'(0) = i^{L-1}\sum_{j=1}^L P_{01}\cdots P_{0,j-1} I P_{0,j+1}\cdots P_{0L}$. Using $P_{0,j-1} = P_{j-1,j} P_{0,j-1} P_{0j}$ and pulling $P_{j-1,j}$ to the left yields $T_0'(0) = -i(\sum_{j=1}^L P_{j,j+1})T_0(0)$. Taking $\mathrm{Tr}_0$, multiplying by $t(0)^{-1}$, and substituting $P_{j,j+1} = \frac{1}{2}I + 2\mathbf{S}_j\cdot\mathbf{S}_{j+1}$ gives $H_{\mathrm{XXX}} = \frac{i}{2}t'(0)t(0)^{-1} - \frac{L}{4}I$.
(4) Because $P R(z) P = R(z)$, setting $(1,2,3) = (j, j+1, 0)$ with arguments $u = \lambda - \xi_j$, $v = \lambda - \xi_{j+1}$ ($u - v = \xi_{j+1} - \xi_j$) in the YBE gives $R_{j,j+1}(\xi_{j+1}-\xi_j) R_{0,j}(\lambda-\xi_j) R_{0,j+1}(\lambda-\xi_{j+1}) = R_{0,j+1}(\lambda-\xi_{j+1}) R_{0,j}(\lambda-\xi_j) R_{j,j+1}(\xi_{j+1}-\xi_j)$. Multiplying on the left by $P_{j,j+1}$ and commuting $P_{j,j+1}$ past $R_{0,j+1} R_{0,j}$ swaps the site indices $j \leftrightarrow j+1$, giving $\check{R}_{j,j+1}(\xi_{j+1}-\xi_j) R_{0,j}(\lambda-\xi_j) R_{0,j+1}(\lambda-\xi_{j+1}) = R_{0,j}(\lambda-\xi_{j+1}) R_{0,j+1}(\lambda-\xi_j) \check{R}_{j,j+1}(\xi_{j+1}-\xi_j)$. Since $\check{R}_{j,j+1}$ acts solely on quantum sites $(j, j+1)$, it commutes with all $R_{0,k}$ ($k \notin \{j, j+1\}$) and hence intertwines $T_0(\lambda;\boldsymbol{\xi})$ and $t(\lambda;\boldsymbol{\xi}) = \mathrm{Tr}_0 T_0$. For XXX with $w \in \mathbb{R}$, $\check{R}(w)^\dagger \check{R}(w) = (wP - iI)(wP + iI) = (w^2 + 1)I$, proving strict unitarity of $U_{j,j+1}(w)$. Since adjacent transpositions generate $S_L$, the claim holds for every $\pi \in S_L$. $\blacksquare$

### 1.2 Theorem `[P1b]` (Exact $2$-Adic Ruler-Word Spin-Chain Lock & Prime-Affine XXZ Domain-Wall $d$-Invariance)

**Theorem `[P1b]`:**
1. **Exact $2$-Adic Ruler-Word Spin-Chain Lock (`[P]`):** For any $M \ge 1$ ($L = 2^{M-1}$) and any odd pair $(q, d)$, define the $M$-bit odd-residue valuation ruler word $\mathbf{r}_M^{(q,d)}(k) = \min\bigl(v_2(q(2k+1) + d),\, M\bigr)$ for $k \in \mathbb{Z}/L\mathbb{Z}$, and let $R_M(k) = 1 + \min(v_2(k), M-1)$ ($R_M(0) = M$) be the universal $2$-adic ruler word. Setting $k_0 \equiv q^{-1}\left(\frac{q+d}{2}\right) \pmod L$,
   $$\mathbf{r}_M^{(q,d)}(k) = R_M\bigl((k + k_0) \bmod L\bigr) \qquad (\forall\, k \in \{0, \dots, L-1\}).$$
   Consequently, the cyclic shift unitary $U_{\mathrm{shift}}^{k_0}$ on $(\mathbb{C}^2)^{\otimes L}$ conjugates **both** the inhomogeneous transfer matrix $t(\lambda; \mathbf{r}_M^{(q,d)})$ **and** the full non-integrable periodic disordered XXZ Hamiltonian $H_{\mathrm{XXZ}}^{\mathrm{dis}}(\mathbf{r}_M^{(q,d)})$ identically onto the universal $R_M$ operators — locking every eigenvalue across all $2^L$ states **100% $(q, d)$-invariant across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`**.
2. **Exact Prime-Affine XXZ Domain-Wall $d$-Invariance (`[P]`):** For any odd prime $p \nmid q$ and $p \nmid d$, let $\mathcal{S}_p^{(q,d)}(4)$ be the undirected Schreier graph on $\mathbb{F}_p$ generated by $T_v(x) = (qx+d)2^{-v} \bmod p$ ($1 \le v \le 4$), and consider the ferromagnetic XXZ spin-$1/2$ chain relative to $|\Omega\rangle$:
   $$H_{\mathrm{XXZ}}(\mathcal{S}_p^{(q,d)}(4); \Delta) = \sum_{\{x,y\} \in E} \Bigl[\Delta\Bigl(\frac{1}{4} - S_x^z S_y^z\Bigr) - \bigl(S_x^x S_y^x + S_x^y S_y^y\bigr)\Bigr].$$
   - Unit scaling $\psi_d(x) \equiv d x \pmod p$ induces a site-permutation unitary $U_{\psi_d}$ on $(\mathbb{C}^2)^{\otimes p}$ satisfying $H_{\mathrm{XXZ}}(\mathcal{S}_p^{(q,d)}(4); \Delta) = U_{\psi_d} H_{\mathrm{XXZ}}(\mathcal{S}_p^{(q,1)}(4); \Delta) U_{\psi_d}^\dagger$, locking every $M=1, 2, \dots, p$ magnon spectrum and binding energy **100% $d$-invariant (`3x+1 == 3x-1 == 3x+5`)**.
   - In the $M=2$ magnon sector ($\dim = \binom{p}{2}$), each pair state $|i, j\rangle$ ($i < j$) has exact domain-wall count $E_{\mathrm{dw}}(i, j) = \deg(i) + \deg(j) - 2 A_{ij}$, diagonal energy $\frac{\Delta}{2}E_{\mathrm{dw}}(i, j)$, and exactly $E_{\mathrm{dw}}(i, j)$ single-hop neighbors of amplitude $-\frac{1}{2}$, yielding the exact domain-wall second-moment law
     $$\mathrm{tr}\!\left((H^{(2)}_{\mathrm{XXZ}})^2\right) = \sum_{0 \le i < j < p} \left[\frac{\Delta^2}{4} E_{\mathrm{dw}}(i, j)^2 + \frac{1}{4} E_{\mathrm{dw}}(i, j)\right].$$

**Proof `[P1b]`:**
(1) Write $q(2k+1) + d = 2(qk + \frac{q+d}{2})$. Since $q$ is odd, $q$ is a unit modulo $L = 2^{M-1}$, so $qk + \frac{q+d}{2} \equiv q(k + k_0) \pmod L$. Because $v_2(q m) = v_2(m)$ for every odd $q$ and every integer $m$, $\min(v_2(q(2k+1)+d), M) = 1 + \min(v_2(q(k+k_0)), M-1) = 1 + \min(v_2(k+k_0), M-1) = R_M((k+k_0)\bmod L)$. Shifting site indices by $k_0$ conjugates every translationally-defined local Hamiltonian and transfer matrix by $U_{\mathrm{shift}}^{k_0}$.
(2) Direct substitution gives $\psi_d(T_v^{(q,1)}(x)) = d(qx+1)2^{-v} = (q(dx)+d)2^{-v} = T_v^{(q,d)}(\psi_d(x)) \pmod p$, establishing graph isomorphism and unitary equivalence on $(\mathbb{C}^2)^{\otimes p}$. In the $M=2$ sector, an edge $\{x, y\}$ contributes a domain wall iff exactly one endpoint belongs to $\{i, j\}$; summing degrees double-counts edge $\{i, j\}$ when $A_{ij} = 1$, giving $E_{\mathrm{dw}}(i, j) = \deg(i) + \deg(j) - 2 A_{ij}$. Each domain-wall edge permits one magnon hop of matrix element $-\frac{1}{2}$, so $\sum_b (H^{(2)}_{ab})^2 = (H^{(2)}_{aa})^2 + \frac{1}{4}E_{\mathrm{dw}}(a)$; summing over all $\binom{p}{2}$ states yields the trace identity. $\blacksquare$

### 1.3 Computational Verification (`[C]`, `inst1_ybe_bethe.c`, `0.817 s`, `0` Errors)

- **Section `[1A]` — Exact Yang–Baxter Equation & Commuting Transfer Matrices (`errs = 0`):**
  - `YBE_XXX_max_err = 1.770e-15`, `YBE_XXZ_trig_max_err = 4.304e-15`, `YBE_XXZ_hyp_max_err = 5.985e-15`.
  - Inhomogeneous transfer commutativity $\|[t(\lambda;\boldsymbol{\xi}), t(\mu;\boldsymbol{\xi})]\|_F / \|t(\lambda)t(\mu)\|_F$:
    - `L=4 (dim=16)`: XXX `1.364e-16`, XXZ `3.312e-16`
    - `L=5 (dim=32)`: XXX `1.959e-16`, XXZ `4.796e-16`
    - `L=6 (dim=64)`: XXX `2.045e-16`, XXZ `5.501e-16`
    - `L=7 (dim=128)`: XXX `2.356e-16`, XXZ `7.000e-16`
- **Section `[1B]` — Exact Algebraic Bethe Ansatz & Baxter $T$-$Q$ at $L = 6$ ($\dim = 64$, `errs = 0`):**
  - `Hom XXX m=1 (M=1)`: `||psi|| = 2.4495`, `BAE_res = 6.661e-16`, `eig_err = 4.211e-16`, `TQ_err = 3.208e-16`
  - `Hom XXX m=2 (M=1)`: `||psi|| = 0.1571`, `BAE_res = 1.499e-15`, `eig_err = 1.028e-15`, `TQ_err = 4.465e-16`
  - `Hom XXX 2-mag k=1 (M=2)`: `||psi|| = 1.3431`, `BAE_res = 3.140e-16`, `eig_err = 5.376e-16`, `TQ_err = 3.801e-16`
  - `Hom XXX 2-mag k=2 (M=2)`: `||psi|| = 0.0286`, `BAE_res = 8.006e-16`, `eig_err = 7.423e-16`, `TQ_err = 7.649e-16`
  - `Inhom XXX M=1`: `||psi|| = 2.8142`, `BAE_res = 2.929e-16`, `eig_err = 6.441e-16`, `TQ_err = 6.046e-16`
  - `Inhom XXX M=2`: `||psi|| = 2.0368`, `BAE_res = 2.483e-16`, `eig_err = 6.705e-16`, `TQ_err = 2.035e-16`
- **Section `[1C]` — Exact Log-Derivative $H_{\mathrm{XXX}}$ & Poisson vs GOE Calibration (`errs = 0`):**
  - $\|(i/2)t'(0)t(0)^{-1} - (L/4)I - H_{\mathrm{XXX}}\|_F$: `L=4`: `8.157e-16`, `L=5`: `1.586e-15`, `L=6`: `2.595e-15`.
  - Level-spacing ratio $\langle r \rangle$ on open XXZ ($L = 12, M = 5$, spatial parity $P = \pm 1$, $\Delta \in \{0.55, 0.70, 0.85\}$):
    - **Integrable XXZ ($J_2 = 0$):** `0.3770`, `0.3942`, `0.4020` $\implies$ mean **`0.3910`** (Poisson $= 0.3863$).
    - **Non-integrable $J_1$-$J_2$ ($J_2 = 0.65$):** `0.5258`, `0.5505`, `0.5258` $\implies$ mean **`0.5340`** (GOE $= 0.5307$).
- **Section `[1D]` — Theorem `[P1a]` Yang–Baxter $S_L$-Blindness Verification (`100` Random Shuffles Each, `errs = 0`):**

| $L$ | $\dim(\mathcal{H})$ | Shuffles | `rel_XXX_sim` | `XXX_unitarity` | `rel_XXZ_sim` ($\eta = 1.15$) |
|---:|---:|---:|---:|---:|---:|
| 5 | 32 | 100 | `3.819e-16` | `2.413e-15` | `9.585e-16` |
| 6 | 64 | 100 | `5.977e-16` | `2.951e-15` | `1.659e-15` |
| 7 | 128 | 100 | `5.559e-16` | `1.051e-14` | `2.361e-15` |

- **Section `[1E-1]` — Theorem `[P1b]` $2$-Adic Ruler-Word Lock ($R_3, R_4$, All `5` Maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, `errs = 0`):**
  - `R_3 (L=4, dim=16)`: `E_min = -2.053679`, `E_max = 1.398854`, `gap = 0.769499`, `5-map shift_errs = 0`, `max_spec_diff = 1.332e-15`, `max_tr_diff = 8.987e-17`.
  - `R_4 (L=8, dim=256)`: `E_min = -4.550095`, `E_max = 3.435157`, `gap = 0.644895`, `5-map shift_errs = 0`, `max_spec_diff = 7.105e-15`.
- **Section `[1E-2]` — Theorem `[P1b]` Prime-Affine XXZ Domain-Wall $d$-Invariance (`10` Primes $p \in [11, 43]$, $\Delta = 0.7$, `max_d_diff = 4.250e-15`, `errs = 0`):**

| Family (10-Prime Mean) | $E_0^{(1)}$ | $\mathrm{Gap}^{(1)}$ | $\frac{1}{p}\mathrm{tr}((H^{(1)})^4)$ | $\frac{1}{\binom{p}{2}}\mathrm{tr}((H^{(2)})^2)$ | $\Delta E_{\mathrm{bind}}^{(2)}$ ($p \le 19$) |
|---|---:|---:|---:|---:|---:|
| **`3x+d` (`1, -1, +5`)** | `-1.02198` | `1.41241` | `95.6762` | `24.0969` | `-1.35528` |
| `5x+1` | `-1.02726` | `1.35729` | `96.4401` | `24.2927` | `-1.31935` |
| `7x+1` | `-1.01874` | `1.40529` | `94.1560` | `23.9398` | `-1.43489` |
| `Ab_3*(p)` (`d = 0`) | `-1.02000` | `0.81663` | `102.3926` | `23.5263` | `-0.76021` |
| `RandP` (`8` tr/prime) | `-0.98415` | `1.48657` | `84.6458` | `22.4776` | `-1.38985` |

---

## 2. Instrument 2 — Sturmian Antiferromagnetic XXZ Energy Floor, Exact Quantum Loschmidt Echo & Disordered $M=1, 2$ Magnon Dynamics on Bulk High-Altitude Windows (`[P2]`, `[C]`, `[R]`)

### 2.1 Theorem `[P2]` (Exact Domain-Wall Quantum Variance Law, Sturmian Antiferromagnetic Floor & Bulk $d$-Blindness)

**Theorem `[P2]`:** Let $H_{\mathrm{XXZ}}^{\mathrm{open}}(\Delta) = \sum_{j=0}^{W-2} \left(S_j^x S_{j+1}^x + S_j^y S_{j+1}^y + \Delta S_j^z S_{j+1}^z\right)$ act on $(\mathbb{C}^2)^{\otimes W}$ ($W \ge 2$). For any computational basis state $|\mathbf{s}\rangle$ ($s_j \in \{-1, +1\}$) with domain-wall count $N_{\mathrm{dw}}(\mathbf{s}) = \#\{0 \le j \le W-2 : s_j \neq s_{j+1}\}$:
1. **Exact Domain-Wall Variance & Short-Time Loschmidt Decay Law (`[P]`):**
   $$\langle \mathbf{s} | H_{\mathrm{XXZ}}^{\mathrm{open}}(\Delta) | \mathbf{s} \rangle = \frac{\Delta}{4} \sum_{j=0}^{W-2} s_j s_{j+1}, \qquad \mathrm{Var}_{\mathbf{s}}\!\left(H_{\mathrm{XXZ}}^{\mathrm{open}}(\Delta)\right) = \frac{1}{4} N_{\mathrm{dw}}(\mathbf{s}) \quad (\text{independent of }\Delta),$$
   and the exact quantum Loschmidt echo obeys $\mathcal{L}_{\mathbf{s}}(t) = |\langle \mathbf{s} | e^{-i H_{\mathrm{XXX}}^{\mathrm{open}} t} | \mathbf{s} \rangle|^2 = 1 - \frac{1}{4} N_{\mathrm{dw}}(\mathbf{s})\, t^2 + O(t^4)$.
2. **Exact Sturmian Antiferromagnetic Energy Floor (`[P]`):** For any odd $q \ge 3$ and odd $d$ coprime to $q$, let $b_j = \lfloor \log_2(q x_j + d)\rfloor - \lfloor \log_2 x_j\rfloor - \lfloor\log_2 q\rfloor \in \{0, 1\}$ be the high-altitude MSB-carry bit and $s_j = 2 b_j - 1 \in \{-1, +1\}$. Under stationary Kronecker rotation $m_{j+1} = (m_j + \alpha_q) \bmod 1$ ($\alpha_q = \{\log_2 q\}$):
   - At **$q = 3$** ($\alpha_3 = \log_2 3 - 1 \in (\frac{1}{2}, 1)$): $(-1, -1)$ is **strictly forbidden** ($\mathbb{P}(-1,-1) = 0$), forcing the exact antiferromagnetic floor and variance per bond:
     $$\mathbb{E}[s_j s_{j+1}] = 4\log_2 3 - 7 = -0.6601499971\dots, \qquad \frac{\mathbb{E}[\mathrm{Var}_{\mathbf{s}}(H_{\mathrm{XXX}}^{\mathrm{open}})]}{W - 1} = \frac{2 - \log_2 3}{2} = 0.2075187496\dots$$
   - By contrast, rate-matched i.i.d. carries (`IID-Carry(a3)`) give $\mathbb{E}[s_j s_{j+1}] = (2\log_2 3 - 3)^2 = +0.028875$ and $\mathrm{Var}/(W-1) = \frac{1}{2}\alpha_3(1-\alpha_3) = 0.121391$; uniform carries (`Geom(1/2)`) give $0$ and $0.125$; $5x+1$ ($\alpha_5 < \frac{1}{2}$, forbidden $(+1,+1)$) gives $9 - 4\log_2 5 = -0.287712$ and $\frac{1}{2}\alpha_5 = 0.160964$; $7x+1$ gives $4\log_2 7 - 11 = +0.229420$ and $\frac{1}{2}(1-\alpha_7) = 0.096323$; `SyncVM3(0.25)` gives $+0.271656$ and $0.091043$; and $\mathbb{F}_2[t]$ ($b_j \equiv 0 \implies |\mathbf{s}\rangle = |{\downarrow\cdots\downarrow}\rangle$) hits the exact ferromagnetic eigenstate ceiling $\mathbb{E}[s_j s_{j+1}] = +1$, $\mathrm{Var} = 0$, $\mathcal{L}_{\mathbf{s}}(t) \equiv 1$.
3. **Complete Bulk $d$-Blindness (`[P]`):** For every fixed odd $q$, both the Sturmian MSB-carry rotation $m_{j+1} = (m_j + \alpha_q) \bmod 1$ and the $2$-adic valuation law $v_j \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$ are independent of $d$ up to $O(d/x_j) \le 2^{-380}$ at high altitude, rendering every carry-state and disordered-magnon expectation $100\%$ $d$-blind across all `3x+d` maps.

**Proof `[P2]`:**
(1) Writing $h_{j,j+1} = \frac{1}{2}(S_j^+ S_{j+1}^- + S_j^- S_{j+1}^+) + \Delta S_j^z S_{j+1}^z$, we have $H_{\mathrm{XXZ}}^{\mathrm{open}}|\mathbf{s}\rangle = \bigl(\frac{\Delta}{4}\sum_{j=0}^{W-2} s_j s_{j+1}\bigr)|\mathbf{s}\rangle + \frac{1}{2}\sum_{j:\, s_j \neq s_{j+1}} |\mathbf{s}^{(j)}\rangle$, where $|\mathbf{s}^{(j)}\rangle$ flips sites $\{j, j+1\}$. Because the flipped 2-site subsets $\{j, j+1\}$ ($0 \le j \le W-2$) are pairwise distinct, all $|\mathbf{s}^{(j)}\rangle$ are pairwise orthonormal and orthogonal to $|\mathbf{s}\rangle$. Therefore $\mathrm{Var}_{\mathbf{s}}(H_{\mathrm{XXZ}}^{\mathrm{open}}) = \|(H - \langle H\rangle)|\mathbf{s}\rangle\|^2 = \frac{1}{4}\sum_{j:\, s_j \neq s_{j+1}} 1 = \frac{1}{4}N_{\mathrm{dw}}(\mathbf{s})$, and expanding $|\langle \mathbf{s}|(I - iHt - \frac{1}{2}H^2 t^2)|\mathbf{s}\rangle|^2 = 1 - (\langle H^2\rangle - \langle H\rangle^2)t^2 + O(t^4)$ gives the Loschmidt decay rate.
(2) At $q = 3$, $s_j = -1 \iff m_j \in [0, 1-\alpha_3) \implies m_{j+1} = m_j + \alpha_3 \in [\alpha_3, 1) \subset [1-\alpha_3, 1)$ (since $\alpha_3 > \frac{1}{2}$), forcing $s_{j+1} = +1$ and $\mathbb{P}(-1,-1) = 0$. Hence $\mathbb{P}(-1,+1) = \mathbb{P}(+1,-1) = 1 - \alpha_3 = 2 - \log_2 3$ and $\mathbb{P}(+1,+1) = 2\alpha_3 - 1 = 2\log_2 3 - 3$, giving $\mathbb{E}[s_j s_{j+1}] = (2\log_2 3 - 3) - 2(2 - \log_2 3) = 4\log_2 3 - 7$ and $\frac{1}{4}\mathbb{P}(s_j \neq s_{j+1}) = \frac{1}{2}(2 - \log_2 3)$. Analogous substitution gives all remaining control constants.
(3) Immediate from $|\log_2(qx+d) - \log_2(qx)| \le \frac{|d|}{q x \ln 2}$ and exact $2$-adic Haar measure preservation of $(qx+d)/2^v$. $\blacksquare$

### 2.2 Computational Verification (`[C]`, `inst2_bulk_spinchain.c`, `1.360 s`, `0` Errors)

- **Section `[2A]` — Exact $2^8 = 256$-Dim $H_{\mathrm{XXX}}^{\mathrm{open}}$ & Disordered $H_{\mathrm{dis}}$ Self-Tests (`errs = 0`):**
  - Across all `256` computational basis states: `max_exp_err = 0.000e+00`, **`max_var_err = 0.000e+00`**, short-time Taylor check ($t = 10^{-3}$) `short_t_err = 1.447e-12`, ferromagnetic ceiling `ferro_err = 0.000e+00`.
  - Disordered $H_{\mathrm{dis}} = \sum_{j=0}^{6} J_j(\frac{1}{4} - \mathbf{S}_j\cdot\mathbf{S}_{j+1}) + \sum_{j=0}^{7} h_j(\frac{1}{2} - S_j^z)$ restriction vs $8\times 8$ ($M=1$) and $28 \times 28$ ($M=2$): `M=1 err = 1.110e-16`, `M=2 err = 4.441e-16`.
- **Sections `[2B]` & `[2C]` — 12-Ensemble High-Altitude Bulk Spin-Chain Atlas (`N = 2,000` Windows/Ensemble, $W = 16$ / $W = 8$, Randomized Burn-In, `0` Overflows, `MinB >= 323`):**

| Ensemble | $\mathbb{E}[s_j s_{j+1}]$ | $\mathrm{Var}/(W{-}1)$ | $\mathcal{L}_8(1)$ | $\mathrm{Gap}_{M=1}$ | $\overline{\mathrm{IPR}}_{M=1}$ | $\Delta E_{\mathrm{bind}}^{(M=2)}$ | `Forb(--)` | $Z_{E_{ss}}$ | $Z_{\mathcal{L}_8}$ | $Z_{\mathrm{IPR}}$ | $Z_{\mathrm{Bind2}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `-0.66327` | `0.20791` | `0.22279` | `0.08446` | `0.55729` | `-0.12899` | **`0`** | `+0.00` | `+0.00` | `+0.00` | `+0.00` |
| `3x-1` | `-0.65867` | `0.20733` | `0.22341` | `0.08454` | `0.55993` | `-0.12708` | **`0`** | `+2.19` | `+0.75` | `+0.77` | `+0.42` |
| `3x+5` | `-0.66167` | `0.20771` | `0.22219` | `0.08589` | `0.55882` | `-0.12684` | **`0`** | `+0.76` | `-0.75` | `+0.46` | `+0.47` |
| `3x-5` | `-0.65720` | `0.20715` | `0.22260` | `0.08268` | `0.55499` | `-0.12335` | **`0`** | `+2.89` | `-0.24` | `-0.67` | `+1.26` |
| `3x+7` | `-0.66293` | `0.20787` | `0.22264` | `0.08668` | `0.56192` | `-0.12856` | **`0`** | `+0.16` | `-0.19` | `+1.36` | `+0.09` |
| `3x+11` | `-0.66047` | `0.20756` | `0.22211` | `0.08315` | `0.56104` | `-0.12816` | **`0`** | `+1.33` | `-0.85` | `+1.10` | `+0.18` |
| `5x+1` | `-0.29033` | `0.16129` | `0.30521` | `0.08327` | `0.55914` | `-0.12553` | `10645` | **`+182.88`** | **`+79.66`** | `+0.54` | `+0.77` |
| `7x+1` | `+0.23033` | `0.09621` | `0.50142` | `0.08360` | `0.56418` | `-0.12986` | `0` | **`+459.70`** | **`+135.79`** | `+2.05` | `-0.19` |
| $\mathbb{F}_2[t]$ | `+1.00000` | `0.00000` | `1.00000` | `0.08299` | `0.56147` | `-0.12879` | `30000` | **`+1117.21`** | **`+1357.61`** | `+1.23` | `+0.04` |
| `SyncVM3(.25)` | `+0.26787` | `0.09152` | `0.56110` | `0.09144` | `0.52925` | `-0.16316` | `7129` | **`+155.47`** | **`+79.17`** | **`-7.83`** | **`-6.85`** |
| `Geom(1/2)` | `-0.00333` | `0.12542` | `0.43609` | `0.08514` | `0.55735` | `-0.12834` | `7679` | **`+111.59`** | **`+60.38`** | `+0.02` | `+0.14` |
| `IID-Carry(a3)` | `+0.03133` | `0.12108` | `0.44940` | `0.08424` | `0.56188` | `-0.12638` | `5212` | **`+115.91`** | **`+60.00`** | `+1.33` | `+0.58` |

*(Six-map `3x+d` summary: `0 / 180,000` forbidden `(-1,-1)` pairs; 6-map mean $\mathbb{E}[s_j s_{j+1}] = -0.66070$ vs exact `4 log2(3) - 7 = -0.66015`; `3x+d` `max |Z| = 2.89` across all `30` `(map x observable)` cells — **100% bulk $d$-blind**.)*

---

## 3. Instrument 3 — Real Primitive Cycle Disordered Magnon ($M=1, 2$) & QISM $Q_3$ Charge Atlas (`[P3]`, `[C]`, `[R]`)

### 3.1 Theorem `[P3]` (Exact Cyclic-Rotation Unitary Conjugacy, Exact Closed-Form QISM $Q_3$ Variance Identity & Arrangement Sensitivity)

**Theorem `[P3]`:** Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{j=0}^{L-1} v_j$, $\bar{v} = S/L$) be any cyclic valuation word. Define:
- The periodic disordered Heisenberg $M=1$ magnon Hamiltonian $H_{\mathrm{dis}}^{(1)}(\mathbf{v}) \in M_L(\mathbb{R})$ with $J_j = 2^{-(v_j + v_{j+1})/4}$, $h_j = v_j - \bar{v}$, $(H_{\mathrm{dis}}^{(1)})_{jj} = \frac{1}{2}(J_{j-1} + J_j) + h_j$, and $(H_{\mathrm{dis}}^{(1)})_{j, j+1} = (H_{\mathrm{dis}}^{(1)})_{j+1, j} = -\frac{1}{2} J_j$ (indices mod $L$, sorted spectrum $\lambda_0 \le \dots \le \lambda_{L-1}$, orthonormal eigenstates $\psi_k$);
- The binary climb spin state $|\mathbf{s}(\mathbf{v})\rangle \in (\mathbb{C}^2)^{\otimes L}$ with $s_j = 2\cdot\mathbf{1}_{v_j = 1} - 1 \in \{-1, +1\}$;
- The exact integrable higher QISM conserved charge $Q_3 = i \sum_{j=0}^{L-1} [h_{j,j+1},\, h_{j+1,j+2}]$ ($h_{j,j+1} = \mathbf{S}_j \cdot \mathbf{S}_{j+1}$);
- And the `8` quantum spin-chain observables:
  - `O1`: $M=1$ normalized top spectral gap $(\lambda_{L-1} - \lambda_{L-2})/(\lambda_{L-1} - \lambda_0)$;
  - `O2`: $M=1$ Anderson localization mean Inverse Participation Ratio $\overline{\mathrm{IPR}} = \frac{1}{L}\sum_{k,j} |\psi_k(j)|^4$;
  - `O3`: $M=1$ level-spacing ratio $\langle r \rangle = \mathrm{mean}_{0 \le k \le L-3}(\min(\delta_k, \delta_{k+1})/\max(\delta_k, \delta_{k+1}))$;
  - `O4`: $M=1$ normalized 4th moment $\frac{1}{L}\mathrm{tr}((H_{\mathrm{dis}}^{(1)})^4) / (\frac{1}{L}\mathrm{tr}((H_{\mathrm{dis}}^{(1)})^2))^2$;
  - `O5`: exact $M=1$ site-averaged quantum Loschmidt echo $\frac{1}{L}\sum_{j=0}^{L-1} |\langle j | e^{-i H_{\mathrm{dis}}^{(1)} t_0} | j \rangle|^2$ at $t_0 = 2.0$;
  - `O6`: climb-state Ising-XXZ bond energy $\frac{1}{L}\sum_{j=0}^{L-1} s_j s_{j+1}$;
  - `O7`: climb-state next-nearest-neighbor correlation $\frac{1}{L}\sum_{j=0}^{L-1} s_j s_{j+2}$;
  - `O8`: climb-state exact QISM $Q_3$ quantum variance $\mathrm{Var}_{\mathbf{s}}(Q_3) / L$.

Then:
1. **Exact Cyclic-Rotation Unitary Conjugacy (`[P]`):** For every cyclic shift $R_r(\mathbf{v})_j = v_{(j+r)\bmod L}$ with permutation matrix $P_r \in O(L)$, $H_{\mathrm{dis}}^{(1)}(R_r\mathbf{v}) = P_r H_{\mathrm{dis}}^{(1)}(\mathbf{v}) P_r^T$ and $|\mathbf{s}(R_r\mathbf{v})\rangle = U_{\mathrm{shift}}^r |\mathbf{s}(\mathbf{v})\rangle$, rendering `O1, O3, O4, O5, O6, O7, O8` basis-independently invariant and all `8` observables **bit-exact `0.000e+00`** under canonical lex-minimal cyclic indexing.
2. **Exact Closed-Form QISM $Q_3$ Variance Identity (`[P]`):** For every $L \ge 5$ and every computational spin state $|\mathbf{s}\rangle \in (\mathbb{C}^2)^{\otimes L}$, $[Q_3, H_{\mathrm{XXX}}] = 0$, $\langle \mathbf{s} | Q_3 | \mathbf{s} \rangle = 0$, and
   $$\frac{\mathrm{Var}_{\mathbf{s}}(Q_3)}{L} = \frac{1}{16 L} \sum_{j=0}^{L-1} \left[ 4\,\mathbf{1}_{s_j \neq s_{j+1}}\,\mathbf{1}_{s_{j-1} = s_{j+2}} + \mathbf{1}_{s_j \neq s_{j+2}} \right] = \frac{1}{16 L}\sum_{j=0}^{L-1} \left[(1 - s_j s_{j+1})(1 + s_{j-1} s_{j+2}) + \frac{1 - s_j s_{j+2}}{2}\right].$$
3. **Contrast with `[P1a]` (`[P]`):** Unlike the $S_L$-blind inhomogeneous transfer matrix $t(\lambda; \boldsymbol{\xi}(\mathbf{v}))$, all `8` observables depend explicitly on cyclic adjacency and shift across identical-multiset rearrangements (`8/8` arrangement sensitivity).

**Proof `[P3]`:**
(1) Shifting indices mod $L$ maps $J_j \mapsto J_{j+r}$ and $h_j \mapsto h_{j+r}$, giving $H_{\mathrm{dis}}^{(1)}(R_r\mathbf{v}) = P_r H_{\mathrm{dis}}^{(1)}(\mathbf{v}) P_r^T$; for `O5`, $\langle j | e^{-i P_r H P_r^T t_0} | j \rangle = \langle (j+r)\bmod L | e^{-i H t_0} | (j+r)\bmod L \rangle$, whose site-average is strictly invariant.
(2) Using $[\sigma_2^a, \sigma_2^b] = 2i\epsilon_{abc}\sigma_2^c$ and $\sigma_a^x \sigma_b^y - \sigma_a^y \sigma_b^x = 2i(\sigma_a^+\sigma_b^- - \sigma_a^-\sigma_b^+)$, each 3-site commutator evaluates to
$$i[h_{12}, h_{23}] = \frac{1}{8}\,\boldsymbol{\sigma}_1\cdot(\boldsymbol{\sigma}_2 \times \boldsymbol{\sigma}_3) = \frac{i}{4}\Bigl[\sigma_1^z(\sigma_2^+\sigma_3^- - \sigma_2^-\sigma_3^+) + \sigma_2^z(\sigma_3^+\sigma_1^- - \sigma_3^-\sigma_1^+) + \sigma_3^z(\sigma_1^+\sigma_2^- - \sigma_1^-\sigma_2^+)\Bigr].$$
Summing over $j = 0, \dots, L-1$ collects the two triples containing nearest-neighbor bond $(j, j+1)$ into $\frac{i}{4}(\sigma_{j-1}^z + \sigma_{j+2}^z)(\sigma_j^+\sigma_{j+1}^- - \sigma_j^-\sigma_{j+1}^+)$ and leaves one term $\frac{i}{4}\sigma_{j+1}^z(\sigma_{j+2}^+\sigma_j^- - \sigma_{j+2}^-\sigma_j^+)$ per next-nearest-neighbor pair $(j, j+2)$. Since every term flips a pair of antiparallel spins, $\langle \mathbf{s}|Q_3|\mathbf{s}\rangle = 0$. For every $L \ge 5$, the $L$ distance-1 pairs $\{j, j+1\}$ and $L$ distance-2 pairs $\{j, j+2\}$ are $2L$ pairwise distinct 2-element subsets of $\mathbb{Z}/L\mathbb{Z}$, so all $2L$ flipped basis states are pairwise orthogonal. Hence $\mathrm{Var}_{\mathbf{s}}(Q_3) = \|Q_3|\mathbf{s}\rangle\|^2 = \sum_{j=0}^{L-1}\left[\mathbf{1}_{s_j\neq s_{j+1}}\bigl(\frac{s_{j-1}+s_{j+2}}{4}\bigr)^2 + \mathbf{1}_{s_j\neq s_{j+2}}\bigl(\frac{s_{j+1}}{4}\bigr)^2\right] = \frac{1}{16}\sum_{j=0}^{L-1}[4\,\mathbf{1}_{s_j\neq s_{j+1}}\mathbf{1}_{s_{j-1}=s_{j+2}} + \mathbf{1}_{s_j\neq s_{j+2}}]$. $\blacksquare$

### 3.2 Corpus, Self-Tests & Positive-Control Verification (`[C]`, `inst3_cycle_bethe.c`, `7.428 s`, `0` Errors)

- **Primitive Cycle Corpus ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$):** Exact enumeration of all **`413` real primitive cycles** ($\max L = 167$, **`6,017` non-trivial cyclic shifts**): `3x+d d>0`: `92` A / `41` B; `3x+d d<0`: `0` A / `79` B (pooled `3x+d ALL StratB = 120`); `5x+d`: `34` A / `74` B (`d>0`), `10` A / `21` B (`d<0`); `7x+d`: `62`.
- **Zero-Discrepancy Self-Tests (`0` Errors Across All Checks):**
  - Direct `[P1a]` Yang–Baxter $S_L$-blindness audit on all **`161` short real primitive cycles ($L \le 7$, `322` shuffles)**: **`yb_errs = 0`**, **`max_rel_sim = 1.121e-15`**.
  - Full $2^L$-dim matrix verification of $Q_3 = i\sum[h_{j,j+1}, h_{j+1,j+2}]$ on $L = 5, 6, 7$ (`224` basis states): **`||[Q_3, H_XXX]||_F = 0.000e+00`**, **`max |<Q_3>| = 0.000e+00`**, **`max |Var - exact| = 0.000e+00`**.
  - Cyclic-rotation invariance across all **`6,017` non-trivial shifts** on all `413` cycles: canonical **`can_errs = 0` (`max = 0.000e+00`)**, raw uncanonicalized unitary shift **`raw_errs = 0` (`max = 3.991e-14`)**.
  - **Exact `8 / 8` Arrangement Sensitivity** on identical-multiset pair (`L = 9, S = 19`) `wA = {1,2,3,4,1,2,1,3,2}` vs `wC = {1,1,2,4,2,1,3,2,3}`:
    `O1`: `0.2826 / 0.2583`; `O2`: `0.6563 / 0.6176`; `O3`: `0.3417 / 0.3267`; `O4`: `2.5712 / 2.6863`; `O5`: `0.7451 / 0.7317`; `O6`: `-0.3333 / +0.1111`; `O7`: `+0.1111 / -0.3333`; `O8`: `0.1389 / 0.0972`.
  - Active cycles with $\mathrm{SD}_{\mathcal{P}} > 0$: `[408, 409, 409, 411, 410, 405, 405, 364]` (out of `413`).
  - **Positive-Control Detector (Sorted Multisets vs $\mathcal{P}(\mathbf{v})$, All `413` Cycles):** `O1 = +17.52`, `O2 = -76.02`, `O3 = +56.78`, `O4 = +31.45`, `O5 = -56.84`, `O6 = +52.87`, `O7 = +28.20`, `O8 = -48.69` (**`max |Z_pos| = 76.02`**).

### 3.3 Full 128-Cell Stouffer $Z$-Score Battery & Short-Cycle $M=2$ Audit (`[C]`, `[R]`)

#### Table 3A — Stouffer $Z$-Scores vs. Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($M = 80$/Cycle)

| Stratum | $N$ | `O1`: Gap | `O2`: IPR | `O3`: $\langle r \rangle$ | `O4`: $m_4/m_2^2$ | `O5`: Losch | `O6`: $s_j s_{j+1}$ | `O7`: $s_j s_{j+2}$ | `O8`: $\mathrm{Var}(Q_3)$ | `max |Z|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `-0.55` | `+0.38` | `+0.23` | `+0.40` | `-0.75` | `+0.37` | `-0.17` | `+0.08` | `0.75` |
| `3x+d d>0 StratB` | 41 | `+0.48` | `+0.49` | `+0.70` | `-0.11` | `+0.37` | `-0.34` | `-0.48` | `-0.29` | `0.70` |
| `3x+d d<0 StratB` | 79 | `+0.84` | `-0.48` | `+0.29` | `-1.91` | `+1.06` | `-1.12` | `+0.72` | `+0.95` | `1.91` |
| `5x+d d>0 StratA` | 34 | `+0.09` | `+0.93` | `-0.73` | `-0.22` | `+0.26` | `+0.00` | `-1.41` | `+1.02` | `1.41` |
| `5x+d d>0 StratB` | 74 | `+0.13` | `+0.05` | `+1.53` | `+1.34` | `-0.93` | `+1.49` | `+0.62` | `-1.51` | `1.53` |
| `5x+d d<0 StratA` | 10 | `-1.03` | `+0.49` | `-1.59` | `-1.51` | `+1.15` | `-1.13` | `+1.47` | `+0.48` | `1.59` |
| `5x+d d<0 StratB` | 21 | `+0.04` | `+0.08` | `+0.38` | `+1.42` | `-1.45` | `+0.97` | `+0.09` | `+0.92` | `1.45` |
| `7x+d all` | 62 | `-0.18` | `-0.63` | `+3.20` | `+1.13` | `-0.87` | `+1.66` | `-0.01` | `-2.59` | `3.20` |
| **`3x+d ALL StratB`** | **120** | **`+0.96`** | **`-0.10`** | **`+0.65`** | **`-1.61`** | **`+1.07`** | **`-1.11`** | **`+0.31`** | **`+0.60`** | **`1.61`** |
| **ALL `413`** | **413** | `+0.11` | `+0.27` | `+1.98` | `+0.36` | `-0.59` | `+0.87` | `+0.19` | `-0.44` | **`1.98`** |

#### Table 3B — Stouffer $Z$-Scores vs. Exact Uniform Composition Null $\mathcal{G}(L, S)$ ($M = 80$/Cycle)

| Stratum | $N$ | `O1`: Gap | `O2`: IPR | `O3`: $\langle r \rangle$ | `O4`: $m_4/m_2^2$ | `O5`: Losch | `O6`: $s_j s_{j+1}$ | `O7`: $s_j s_{j+2}$ | `O8`: $\mathrm{Var}(Q_3)$ | `max |Z|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+1.65` | `+0.94` | `-0.70` | `+1.33` | `-0.42` | `-0.21` | `-0.80` | `+0.57` | `1.65` |
| `3x+d d>0 StratB` | 41 | `+1.68` | `-0.16` | `+1.09` | `+2.24` | `-0.65` | `+0.05` | `+0.03` | `-0.35` | `2.24` |
| `3x+d d<0 StratB` | 79 | `-0.26` | `-0.81` | `+0.15` | `-0.36` | `+0.74` | `-1.07` | `+0.62` | `+0.89` | `1.07` |
| `5x+d d>0 StratA` | 34 | `+1.47` | `+1.24` | `+0.16` | `+1.78` | `-1.00` | `-0.70` | `-1.89` | `+1.27` | `1.89` |
| `5x+d d>0 StratB` | 74 | `-0.99` | `+0.21` | `+1.24` | `-1.21` | `+0.10` | `+1.67` | `+1.37` | `-1.66` | `1.67` |
| `5x+d d<0 StratA` | 10 | `+0.66` | `+0.56` | `-1.38` | `+0.75` | `+0.23` | `-0.72` | `+1.79` | `+0.35` | `1.79` |
| `5x+d d<0 StratB` | 21 | `+1.16` | `-0.48` | `+0.24` | `+1.18` | `-0.83` | `+1.25` | `+0.69` | `+0.58` | `1.25` |
| `7x+d all` | 62 | `-0.59` | `+0.59` | `+3.33` | `-0.26` | `-0.11` | `+2.30` | `+0.80` | `-1.14` | `3.33` |
| **`3x+d ALL StratB`** | **120** | **`+0.77`** | **`-0.75`** | **`+0.76`** | **`+1.03`** | **`+0.22`** | **`-0.84`** | **`+0.52`** | **`+0.52`** | **`1.03`** |
| **ALL `413`** | **413** | `+1.34` | `+0.70` | `+1.78` | `+1.46` | `-0.52` | `+1.02` | `+0.68` | `-0.04` | **`1.78`** |

- **Bonferroni Summary (`[C]`, `[R]`):** Across all **`128` disjoint `(stratum x observable x null)` cells** ($\alpha = 0.01$ Bonferroni threshold $= 3.574$), **`0 / 128` cells survive** (`max_disj_|Z_P| = 3.20`, `max_disj_|Z_G| = 3.33`; across all `112` `3x+d` & `5x+d` cells, `max |Z_P| = 1.91`, `max |Z_G| = 2.24`).
- **Short-Cycle Interacting $M=2$ Magnon Bound-State Audit (`L <= 8`, `N = 182` cycles, `[C]`, `[R]`):** `ALL (L <= 8)`: `Z_P = -1.49 (n=179)`, `Z_G = -0.83 (n=181)`; **`3x+d StratB (L <= 8)`**: **`Z_P = -0.29 (n=51)`**, **`Z_G = -0.39 (n=53)`** — zero interacting 2-magnon signal.
- **Exact Elementary Diagnosis of the Sub-Bonferroni `7x+d` `O3:<r>` Bump (`+3.20 / +3.33`, `[P][C]`):** Of the `62` cycles in `7x+d all`, `37` share the single Diophantine signature $(L, S) = (5, 14)$ with denominator $7^5 - 2^{14} = 423 = 9 \times 47$. For the `35` of those with $3 \mid (423/|d|)$ ($d \in \{-141, -47, -3\}$), since $7 \equiv 1 \pmod 3$ and $2^a \equiv (-1)^a \pmod 3$, the cycle numerator $C(\mathbf{v}) = \sum_{j=0}^4 7^{4-j} 2^{A_j} \equiv \sum_{j=0}^4 (-1)^{A_j} \equiv 0 \pmod 3$ forces a mod-3 parity-clustering selection rule (`35 / 35` verified!) that biases $L=5$ spacing ratios (`Z_P = +2.83`, `Z_G = +3.06` on `(5, 14)`). Excluding `(5, 14)` collapses the remaining `25` `7x+d` cycles to **`Z_P = +1.59`, `Z_G = +1.52`**. Because $\gcd(3, 2^S - 3^L) = 1$ unconditionally for all $L, S \ge 1$, this mod-3 divisibility filter is **provably impossible for any `3x+d` map**.

---

## 4. Autopsy & Epistemic Verdict (`[R]`)

**Elimination Filter Test `481` (`C454` — Quantum Integrable Spin Chains & Algebraic Bethe Ansatz): `KILLED` (`[R]`, `0` LOC Lean).**

1. **Unconditional Algebraic Kill of Inhomogeneous Yang–Baxter Transfer-Matrix Encodings (`[P1a]`, `[P1b]`, `[R]`):** The Yang–Baxter $S_L$-Blindness Theorem (`[P1a]`) proves once and for all that encoding valuation words into inhomogeneous XXX/XXZ site parameters $\boldsymbol{\xi}(\mathbf{v})$ yields transfer matrices $t(\lambda; \pi(\boldsymbol{\xi}))$ unitarily equivalent (XXX) or similar (XXZ) across the entire symmetric group $S_L$ (`<= 2.36e-15` across `300` random shuffles on $L=5..7$ and `1.12e-15` across all `161` short real cycles), making every Bethe root and transfer eigenvalue structurally incapable of detecting cycle arrangement. On $2$-adic ruler words $R_M$ ($M=3, 4$) and prime-affine Schreier graphs $\mathcal{S}_p^{(q,d)}(4)$ ($p \in [11, 43]$), exact cyclic-shift and unit-scaling unitaries (`[P1b]`) lock full $2^{2^{M-1}}$-dim and $M=1, 2$ magnon spectra 100% $(q,d)$- and $d$-invariant (`<= 7.11e-15`).
2. **Sturmian Antiferromagnetic Floor & Exact Loschmidt Decay Still 100% Bulk $d$-Blind (`[P2]`, `[R]`):** Although the spin-chain carry lens achieves extreme control discrimination — pinning `3x+d` to the exact antiferromagnetic floor $\mathbb{E}[s_j s_{j+1}] = 4\log_2 3 - 7 = -0.660150$ and maximum domain-wall variance $\frac{1}{2}(2-\log_2 3) = 0.207519$ (`0 / 180,000` forbidden `(-1,-1)` hits, `60\sigma–1358\sigma` vs all non-$3x+d$ controls, and `-7.83\sigma / -6.85\sigma` on disordered $M=1, 2$ magnon observables for `SyncVM3(0.25)`) — all six `3x+d` maps remain 100% statistically indistinguishable (`max |Z| = 2.89`).
3. **Complete Null Collapse Across All `413` Real Primitive Cycles (`[P3]`, `[R]`):** Breaking $S_L$-blindness via disordered periodic Heisenberg magnon Hamiltonians $H_{\mathrm{dis}}^{(1)}, H_{\mathrm{dis}}^{(2)}$ and exact higher QISM charge variance $\mathrm{Var}_{\mathbf{s}}(Q_3)$ yields `8 / 8` arrangement sensitivity, `0.000e+00` cyclic-rotation invariance across `6,017` shifts, `0.000e+00` full-matrix $Q_3$ agreement on `224` states, and `76.02\sigma` positive-control power. Yet **`0 / 128`** disjoint `(stratum x observable x null)` cells reach the $\alpha = 0.01$ Bonferroni threshold `3.574`, pooled Collatz-relevant `3x+d ALL StratB` (`N = 120`) sits inside `[-1.61, +1.07]` vs $\mathcal{P}(\mathbf{v})$ and `[-0.84, +1.03]` vs $\mathcal{G}(L, S)$, and short-cycle interacting $M=2$ binding sits at `-0.29 / -0.39`. **Zero Lean lines are authorized (`0` LOC Lean); `C454` is permanently retired.**
