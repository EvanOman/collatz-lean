# Wave 197B (`C455–C456`, Elimination Filter Tests `482–483`, Candidate Dossier `#194`): Calogero–Moser–Sutherland Integrable Systems & Dunkl Operators (`C455`) and Discrete Painlevé Equations, QRT Birational Maps & Sakai Rational Surfaces (`C456`)

- **Wave:** `197B` (`C455–C456`, Tests `482–483`, Candidate Dossier `#194`, `0` LOC Lean)
- **Independent Replay Verification:** `C455` (`9.805 s`, exit `0`, `0` errors across all 3 strict-C11 instruments); `C456` (`8.327 s`, exit `0`, `0` errors across all 3 strict-C11 instruments).

---

# Wave 197B-A (`C455`, Elimination Filter Test `482`): Calogero–Moser–Sutherland Many-Body Integrable Systems, Dunkl Differential-Difference Operators & Rational/Trigonometric Lax Spectra on the Collatz Conjecture

## Executive Summary & Verdict

- **Continent:** `C455` — Calogero–Moser–Sutherland (CMS) long-range inverse-square ($1/(q_i-q_j)^2$) and trigonometric ($1/\sin^2(\pi(q_i-q_j)/\Lambda)$) many-body integrable systems, dense Cauchy-type Hermitian Lax pairs $(L, M)$, Kazhdan–Kostant–Sternberg (KKS) rank-1 symplectic reduction, rational Dunkl differential-difference operators $T_j$, Jack symmetric eigenfunctions $J_\lambda^{(\alpha)}$, and Calogero–Hermite / Sutherland equilibrium crystals.
- **Orthogonality:** Strictly orthogonal to nearest-neighbor tridiagonal Toda chains (`C453`) and local quantum Heisenberg/XXZ spin chains (`C454`): interactions are all-to-all long-range, Lax matrices are dense non-tridiagonal Hermitian Cauchy/cotangent-phase operators, and symmetry is governed by Weyl-group differential-difference Dunkl algebras rather than nearest-neighbor transfer matrices.
- **Verdict:** **`[R]` ELIMINATED / KILLED AS A COLLATZ CYCLE OBSTRUCTION (Elimination Filter Test `482`).**
  1. **Local / Algebraic Blindness (`[P1b]`, `[C]`):** Both the $2$-adic $\bmod\,2^k$ Syracuse Calogero–Sutherland Lax operator ($k=3\dots 7$) and the prime-affine Schreier-orbit CS Lax operator ($10$ primes $p \in [11, 43]$) satisfy exact unitary permutation conjugacy theorems locking out $d$ completely (`3x+1 == 3x-1 == 3x+5` to `< 1e-13`; in fact all $5$ maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` are exactly isospectral $\bmod\,2^k$ via pure cyclic shifts of the universal $2$-adic ruler function).
  2. **High-Altitude Bulk $d$-Blindness (`[P2]`, `[C]`):** Across `12` ensembles (`2,500` independent Benford-stationary 512-bit windows of length $W=16$, `0` overflows), valuation-only CS particle clouds (Channel A) collapse universally onto the i.i.d. $\mathrm{Geom}(1/2)$ CS gas (`max |Z| = 2.62` across `3x+d`), while MSB-carry CS crystals (Channel B) lock onto an exact **17-interval Sturmian crystal** whose partition degenerates to **exactly 5 Pythagorean-comma and 12 Pythagorean-limma intervals** (`100%` $d$-blind across all six `3x+d` maps, `max |Z| = 2.686`, while separating `F_2[t]` by `-3354.68 sigma`, `5x+1` by `-1915.19 sigma`, `7x+1` by `-1806.75 sigma`, and `IID-Carry(a3)` by `+99.24 sigma`).
  3. **All-413 Real Primitive Cycle Null (`[P3]`, `[C]`, `[R]`):** Across all `413` primitive Syracuse cycles ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d)=1$, $x_{\min} \le 200{,}000$, $L \ge 5$, `6,017` non-trivial cyclic shifts verified invariant to `2.94e-14`), all `8` genuinely arrangement-sensitive CMS/KKS observables (`O1..O8`, certified with sorted-multiset positive-control sensitivity up to **`|Z_pos| = 67.46`**) produce **`0 / 128`** Bonferroni crossings (`>= 3.574`) across all `8` disjoint strata and both exact nulls (`max |Z|_P = 2.412` under exact permutation null $\mathcal{P}(\mathbf{v})$; `max |Z|_G = 2.289` under exact uniform composition null $\mathcal{G}(L, S)$; pooled `3x+d ALL StratB` `max |Z| = 1.221` / `1.363`). Long-range all-to-all CMS repulsion and KKS commutators detect **no** cycle-level arrangement obstruction beyond $(L, S)$ and the valuation multiset.

### Epistemic Tag Legend
- **`[P]`**: Mathematically proved theorem with a complete, self-contained proof in this report.
- **`[C]`**: Exact or machine-precision verified numerical computation produced by the standalone C11 harness (`replay.sh`).
- **`[R]`**: Refuted / eliminated Collatz obstruction mechanism.
- **`[H]`**: Open structural observation.

---

## 1. Reproducible C11 Verification Harness Summary `[C]`

All numerical checks were executed via `replay.sh` compiling three standalone C11 binaries (`inst1_cms_dunkl.c`, `inst2_bulk_cms.c`, `inst3_cycle_cms.c`) with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, enforcing `ulimit -v 240000` and `timeout 12s` per binary:

| Binary | Scope | Wall Time | Self-Audit Errors |
|---|---|---:|---:|
| `inst1_cms_dunkl` | `[P1a]` CM/CS Lax, KKS, OP projection, Hermite freeze, Dunkl/Jack; `[P1b]` $2$-adic & prime-affine rigidity | `0.078 s` | `0` |
| `inst2_bulk_cms` | `[P2]` 12 ensembles $\times$ 2,500 512-bit windows ($W=16$), Channels A & B, exact $\mathbb{F}_2[t]$ & 17-interval Sturmian crystals | `0.937 s` | `0` |
| `inst3_cycle_cms` | `[P3]` All 413 primitive cycles, 6,017 shift audits, 8 CMS observables $\times$ 2 exact nulls $\times$ 8 strata (128 cells) | `7.270 s` | `0` |
| **Total `replay.sh`** | Compile + all 3 binaries under memory/time caps | **`9.772 s`** | **`0`** |

---

## 2. Instrument 1: First-Principles CMS Integrability, Dunkl–Jack Algebra & Local Rigidity

### 2.1 Theorem `[P1a]` — Rational CM, Trigonometric CS, Circular KKS, Calogero–Hermite Freeze & Dunkl–Jack Equivalence

**Statement `[P1a]`:**
1. *(Rational CM Lax Pair, KKS Commutator & Olshanetsky–Perelomov Projection)* For $N$ distinct particles $q_1 < \dots < q_N$ on $\mathbb{R}$ with momenta $p_j$, coupling $g > 0$, Hamiltonian $H_{\mathrm{CM}} = \frac{1}{2}\sum_{j=1}^N p_j^2 + \frac{1}{2}\sum_{j \neq k} g^2 (q_j - q_k)^{-2}$, $Q = \mathrm{diag}(q_j)$, and dense Hermitian/symmetric matrices
   $$L_{jk} = p_j \delta_{jk} + i g \frac{1 - \delta_{jk}}{q_j - q_k}, \qquad M_{jk} = g \left[\delta_{jk}\sum_{l \neq j} \frac{1}{(q_j - q_l)^2} - \frac{1 - \delta_{jk}}{(q_j - q_k)^2}\right],$$
   the following hold identically along Hamiltonian trajectories $\dot{q}_j = p_j$, $\dot{p}_j = 2 g^2 \sum_{k \neq j} (q_j - q_k)^{-3}$:
   - **(a)** Exact rank-1 KKS commutator: $[Q, L] = i g (\mathbf{1}\mathbf{1}^T - I)$.
   - **(b)** Exact Lax equation: $\dot{L} = i[L, M]$, conserving all eigenvalues $\lambda_k(L)$ and integrals $I_r = \frac{1}{r}\mathrm{tr}(L^r)$.
   - **(c)** Exact Olshanetsky–Perelomov projection: $\dot{Q} + i[M, Q] = L$, hence for unitary $U(t)$ solving $\dot{U} = -i M U$, $U(0) = I$, we have $U(t)^\dagger Q(t) U(t) = Q(0) + t L(0)$, so $\mathrm{spec}(Q(0) + t L(0)) = \{q_1(t), \dots, q_N(t)\}$ at all times $t$.

2. *(Calogero–Hermite Equilibrium Freeze)* Under harmonic confinement $H_{\mathrm{harm}} = H_{\mathrm{CM}} + \frac{\omega^2}{2}\sum_{j=1}^N q_j^2$, the unique equilibrium $q_1^* < \dots < q_N^*$ is $q_j^* = \sqrt{g/\omega}\, y_j$, where $y_j$ are the roots of the physicists' Hermite polynomial $H_N(y) = 0$. Furthermore, the harmonic Lax ladder $B = L + i\omega Q$ satisfies $\dot{B} = i[B, M] + i\omega B$, and the small-oscillation potential Hessian has exact integer-squared eigenvalues $\Omega_m^2 = m^2 \omega^2$ ($m = 1, \dots, N$).

3. *(Trigonometric Calogero–Sutherland Lax Pair, Circular KKS & Uniform Crystal)* On $S^1 = \mathbb{R}/\Lambda\mathbb{Z}$ with $a = \pi/\Lambda$, $H_{\mathrm{CS}} = \frac{1}{2}\sum_j p_j^2 + \frac{1}{2}\sum_{j \neq k} g^2 a^2 \csc^2(a(q_j-q_k))$, and $\Lambda$-periodic Hermitian exponential-phase Lax pair
   $$L^{\mathrm{Suth}}_{jk} = p_j \delta_{jk} + g a (1 - \delta_{jk})\left(i\cot(a(q_j - q_k)) - 1\right) = p_j \delta_{jk} + i g a (1 - \delta_{jk}) \frac{e^{i a(q_j-q_k)}}{\sin(a(q_j-q_k))},$$
   $$M^{\mathrm{CS}}_{jk} = g a^2 \left[\delta_{jk}\sum_{l \neq j}\csc^2(a(q_j - q_l)) - (1 - \delta_{jk})\csc^2(a(q_j - q_k))\right],$$
   we have:
   - **(a)** Exact circular KKS identity: $[U, L^{\mathrm{Suth}}] = -2 g a \, U(\mathbf{1}\mathbf{1}^T - I)$ where $U = \mathrm{diag}(e^{2 i a q_j})$.
   - **(b)** Exact Lax equation $\dot{L}^{\mathrm{Suth}} = i[L^{\mathrm{Suth}}, M^{\mathrm{CS}}]$ and exact Hamiltonian identity $H_{\mathrm{CS}} = \frac{1}{2}\mathrm{tr}((L^{\mathrm{Suth}})^2)$.
   - **(c)** At the uniform equilibrium crystal $q_j^* = j\Lambda/N$, $p_j = 0$, the exact Lax spectrum is equidistant: $\lambda_m = g a (2m - N - 1)$ ($m = 1, \dots, N$), with spacing ratio $\langle r \rangle \equiv 1$, yielding the exact trigonometric identity
     $$\sum_{0 \le j < k < N} \frac{1}{\sin^2\!\left(\frac{\pi(k-j)}{N}\right)} = \frac{N(N^2 - 1)}{6}.$$

4. *(Type-$A_{N-1}$ Rational Dunkl Operators & Jack Eigenfunctions)* The operators $T_j = \partial_j + \beta \sum_{k \neq j} \frac{1 - s_{jk}}{x_j - x_k}$ on $\mathbb{R}[x_1, \dots, x_N]$ satisfy $[T_i, T_j] = 0$. On homogeneous symmetric polynomials $V_d^{S_N}$:
   - **(a)** The Dunkl Laplacian $\Delta_\beta = \sum_{j=1}^N T_j^2$ coincides with the radial CS operator $\mathcal{L}_\beta^{\mathrm{rad}} = \sum_{j=1}^N \partial_j^2 + 2\beta \sum_{1 \le j < k \le N} \frac{\partial_j - \partial_k}{x_j - x_k}$.
   - **(b)** The Dunkl–Sutherland operator $H_{\mathrm{DS}} = \sum_{j=1}^N (x_j T_j)^2$ preserves $V_d^{S_N}$, equals $D_2^{(1/\beta)} + (1 + \beta(N-1)) E$, is lower-triangular in the reverse-lexicographic monomial-sum basis $\{m_\lambda\}$, and acts diagonally on Jack symmetric polynomials $J_\lambda^{(1/\beta)}$ with exact eigenvalues $\Lambda_\lambda(\beta) = \sum_{j=1}^N \lambda_j^2 + \beta \sum_{j=1}^N (N + 1 - 2j)\lambda_j$.

**Proof `[P1a]`:**
1. *Rational CM:* $(L_{kj})^* = (-i g/(q_k-q_j)) = i g/(q_j-q_k) = L_{jk}$, so $L = L^\dagger$. For $[Q, L]$: $([Q, L])_{jk} = (q_j - q_k) L_{jk} = i g(1 - \delta_{jk}) = i g(\mathbf{1}\mathbf{1}^T - I)_{jk}$. For $\dot{L} = i[L, M]$: on the diagonal, $i\sum_{l \neq j}(L_{jl} M_{lj} - M_{jl} L_{lj}) = i \sum_{l \neq j} (-2 i g^2 (q_j - q_l)^{-3}) = 2 g^2 \sum_{l \neq j}(q_j-q_l)^{-3} = \dot{p}_j = \dot{L}_{jj}$. Off the diagonal ($j \neq k$), $i(p_j - p_k) M_{jk} = -i g(p_j - p_k)(q_j - q_k)^{-2} = \dot{L}_{jk}$, while the $g^2$ terms simplify via the partial-fraction identity $\frac{1}{a b^2} - \frac{1}{a^2 b} = \frac{1}{a+b}(\frac{1}{b^2} - \frac{1}{a^2})$ with $a = q_j - q_l, b = q_l - q_k$: summing over $l \neq j, k$ produces $\frac{g}{q_j - q_k}(M_{kk} - M_{jj})$, exactly canceling $i L_{jk}(M_{kk} - M_{jj})$. For the Olshanetsky–Perelomov projection, $(\dot{Q} + i[M, Q])_{jj} = \dot{q}_j = p_j = L_{jj}$ and for $j \neq k$, $i(M_{jk} q_k - q_j M_{jk}) = i(-g(q_j-q_k)^{-2})(q_k - q_j) = i g/(q_j - q_k) = L_{jk}$. With unitary $\dot{U} = -i M U$, $\frac{d}{dt}(U^\dagger L U) = U^\dagger(\dot{L} + i[M, L])U = 0 \implies U^\dagger L U = L(0)$, and $\frac{d}{dt}(U^\dagger Q U) = U^\dagger(\dot{Q} + i[M, Q]) U = U^\dagger L U = L(0)$, integrating to $U(t)^\dagger Q(t) U(t) = Q(0) + t L(0)$.
2. *Calogero–Hermite freeze:* Let $H_N(y)$ satisfy $H_N'' - 2 y H_N' + 2 N H_N = 0$ with simple roots $y_1, \dots, y_N$. Writing $H_N(y) = 2^N \prod_k (y - y_k)$, logarithmic differentiation gives $H_N'(y)/H_N(y) = \sum_k (y - y_k)^{-1}$. Expanding at $y = y_j$ via $H_N(y) = H_N'(y_j)(y - y_j) + \frac{1}{2} H_N''(y_j)(y-y_j)^2 + \frac{1}{6} H_N'''(y_j)(y-y_j)^3 + \frac{1}{24} H_N^{(4)}(y_j)(y-y_j)^4 + \cdots$ and matching Laurent coefficients of $H_N'(y)/H_N(y)$ yields Stieltjes's identities $\sum_{k \neq j}(y_j - y_k)^{-1} = y_j$ and $\sum_{k \neq j}(y_j - y_k)^{-3} = \frac{1}{2} y_j$ (verified by differentiating the Hermite ODE twice at $y_j$: $H_N''(y_j) = 2 y_j H_N'(y_j)$, $H_N'''(y_j) = (4 y_j^2 - 2N + 2) H_N'(y_j)$, $H_N^{(4)}(y_j) = (8 y_j^3 - 4(2N-5) y_j) H_N'(y_j)$, substituting into the $O((y-y_j)^2)$ Laurent term $-\sum_{k \neq j}(y_j-y_k)^{-3}$). Scaling $q_j^* = \sqrt{g/\omega}\, y_j$ yields $2 g^2 \sum_{k \neq j} (q_j^* - q_k^*)^{-3} = 2 g^2 (g/\omega)^{-3/2} \cdot \frac{1}{2} y_j = \omega^2 q_j^*$. Under harmonic confinement, $\dot{L} = i[L, M] - \omega^2 Q$ and $\dot{Q} = i[Q, M] + L$, so $B = L + i\omega Q$ satisfies $\dot{B} = i[B, M] + i\omega B$; hence $\frac{d}{dt}\mathrm{tr}(B^m) = i m \omega\,\mathrm{tr}(B^m)$ for $m = 1, \dots, N$, showing all $N$ independent normal oscillation frequencies around equilibrium are $\Omega_m = m\omega$, i.e., Hessian eigenvalues $\Omega_m^2 = m^2 \omega^2$.
3. *Trigonometric CS:* Write $L^{\mathrm{Suth}} = L^{\cot} - g a (\mathbf{1}\mathbf{1}^T - I)$ where $L^{\cot}_{jk} = p_j \delta_{jk} + i g a (1 - \delta_{jk})\cot(a(q_j - q_k))$. Since $\cot(x + \pi) = \cot x$, $L^{\mathrm{Suth}}$ is strictly $\Lambda$-periodic and Hermitian. Since every row and column of $M^{\mathrm{CS}}$ sums to $0$, $M^{\mathrm{CS}} \mathbf{1} = 0$, so $[\mathbf{1}\mathbf{1}^T - I, M^{\mathrm{CS}}] = 0$. The off-diagonal cancellation in $\dot{L}^{\cot} = i[L^{\cot}, M^{\mathrm{CS}}]$ follows identically from the trigonometric identity $\cot\alpha \csc^2\beta - \csc^2\alpha \cot\beta = \cot(\alpha + \beta)(\csc^2\beta - \csc^2\alpha)$, hence $\dot{L}^{\mathrm{Suth}} = i[L^{\mathrm{Suth}}, M^{\mathrm{CS}}]$. Moreover, $|i\cot x - 1|^2 = \cot^2 x + 1 = \csc^2 x$, giving $\frac{1}{2}\mathrm{tr}((L^{\mathrm{Suth}})^2) = H_{\mathrm{CS}}$. For circular KKS with $U = \mathrm{diag}(e^{2 i a q_j})$ and $j \neq k$: $(U_{jj} - U_{kk}) L^{\mathrm{Suth}}_{jk} = 2 i \sin(a(q_j - q_k)) e^{i a(q_j + q_k)} \cdot i g a \frac{e^{i a(q_j - q_k)}}{\sin(a(q_j - q_k))} = -2 g a e^{2 i a q_j} = -2 g a U_{jj}$, proving $[U, L^{\mathrm{Suth}}] = -2 g a U(\mathbf{1}\mathbf{1}^T - I)$. At $q_j^* = j \Lambda / N, p_j = 0$, $L^{\mathrm{Suth}}$ is circulant with DFT eigenvectors $v^{(r)}_k = N^{-1/2} e^{2\pi i r k / N}$ ($r = 0, \dots, N-1$). Using the standard finite cotangent-Fourier sum $\sum_{m=1}^{N-1} \cot(\pi m / N) \sin(2\pi r m / N) = N - 2r$ for $1 \le r \le N-1$ and $0$ for $r = 0$, the eigenvalues of $L^{\cot}$ are $\{0\} \cup \{g a (N - 2r) : 1 \le r \le N-1\}$. Subtracting $g a (\mathbf{1}\mathbf{1}^T - I)$ shifts $r = 0$ by $-g a (N - 1)$ and each $r \ge 1$ by $+g a$, yielding the exact equidistant progression $\{g a (2m - N - 1) : m = 1, \dots, N\}$. Taking $\frac{1}{2}\mathrm{tr}((L^{\mathrm{Suth}})^2)$ equates $g^2 a^2 \sum_{0 \le j < k < N} \csc^2(\pi(k-j)/N) = \frac{1}{2} g^2 a^2 \sum_{m=1}^N (2m - N - 1)^2 = g^2 a^2 \frac{N(N^2 - 1)}{6}$.
4. *Dunkl & Jack:* Commutativity $[T_i, T_j] = 0$ is Dunkl's theorem for root system $A_{N-1}$ (all cross-terms between $s_{ij}, s_{ik}, s_{jk}$ cancel via the braid relation $s_{ij} s_{jk} = s_{ik} s_{ij}$ and the partial-fraction identity $\frac{1}{(x_i-x_j)(x_j-x_k)} + \frac{1}{(x_j-x_k)(x_k-x_i)} + \frac{1}{(x_k-x_i)(x_i-x_j)} = 0$). For symmetric $f \in V_d^{S_N}$, $T_j f = \partial_j f$ and $s_{jk}(\partial_j f) = \partial_k f$, so $\sum_j T_j^2 f = \sum_j \partial_j^2 f + \beta \sum_{j \neq k} \frac{\partial_j f - \partial_k f}{x_j - x_k} = \mathcal{L}_\beta^{\mathrm{rad}} f$. Similarly, $(x_j T_j)^2 f = x_j \partial_j(x_j \partial_j f) + \beta x_j \sum_{k \neq j} \frac{x_j \partial_j f - x_k \partial_k f}{x_j - x_k}$; pairing $(j, k)$ with $(k, j)$ via $\frac{(x_j + x_k)(x_j \partial_j - x_k \partial_k)}{x_j - x_k} = (x_j \partial_j + x_k \partial_k) + \frac{2 x_j x_k(\partial_j - \partial_k)}{x_j - x_k}$ yields $\sum_j (x_j T_j)^2 f = D_2^{(1/\beta)} f + (1 + \beta(N-1)) E f$. On $m_\lambda$, $D_2^{(1/\beta)}$ is strictly triangular in dominance order with diagonal $e_\lambda(1/\beta) = \sum_j \lambda_j(\lambda_j - 1) - 2\beta \sum_j (j - 1)\lambda_j$; adding $(1 + \beta(N-1))\sum_j \lambda_j$ yields $\Lambda_\lambda(\beta) = \sum_{j=1}^N \lambda_j^2 + \beta \sum_{j=1}^N (N + 1 - 2j)\lambda_j$. $\square$

#### Numerical Verification of `[P1a]` from `inst1_cms_dunkl` `[C]`

**Rational CM Lax Pair, KKS & Olshanetsky–Perelomov Projection ($g = 1.0$, RK4 $\Delta t = 10^{-4}$ to $t = 1.0$):**

| $N$ | $\|L - L^\dagger\|_F$ | KKS err | $\|\dot{L} - i[L,M]\|_F$ | $\max_k |\Delta\lambda_k|$ | $\max_{r \le 6} |\Delta I_r|$ | OP projection err |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | `0.00e+00` | `1.57e-16` | `1.85e-16` | `4.22e-15` | `4.80e-14` | `1.51e-14` |
| 6 | `0.00e+00` | `3.51e-16` | `4.19e-16` | `1.24e-14` | `5.40e-13` | `2.22e-14` |
| 8 | `0.00e+00` | `4.44e-16` | `6.04e-16` | `9.21e-15` | `2.06e-13` | `3.29e-14` |
| 10 | `0.00e+00` | `5.21e-16` | `8.76e-16` | `1.33e-14` | `1.14e-13` | `4.26e-14` |

**Calogero–Hermite Equilibrium Freeze ($\omega = 1.30, g = 0.80$):**

| $N$ | Force balance err | $\max_m \|\Omega_m^2/\omega^2 - m^2\|$ | Verified $\Omega_m^2/\omega^2$ |
|---:|---:|---:|---|
| 4 | `5.44e-15` | `1.07e-14` | `[1, 4, 9, 16]` |
| 6 | `2.08e-14` | `4.26e-14` | `[1, 4, 9, 16, 25, 36]` |
| 8 | `1.38e-14` | `5.68e-14` | `[1, 4, 9, 16, 25, 36, 49, 64]` |
| 10 | `1.03e-13` | `1.85e-13` | `[1, 4, 9, 16, 25, 36, 49, 64, 81, 100]` |

**Trigonometric CS Lax Pair, Circular KKS & Uniform Crystal ($\Lambda = 2\pi, g = 1.0$):**

| $N$ | Circular KKS err | $\|\dot{L} - i[L,M]\|_F$ | RK4 eig drift | $|H_{\mathrm{CS}} - \frac{1}{2}\mathrm{tr}(L^2)|$ | Uniform spec err | $\sum \csc^2$ err | $\langle r \rangle_{\mathrm{unif}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | `3.82e-16` | `4.21e-16` | `5.77e-15` | `1.33e-15` | `4.44e-16` | `0.00e+00` | `1.000000000000` |
| 6 | `9.02e-16` | `2.64e-15` | `2.22e-15` | `3.55e-15` | `8.88e-16` | `0.00e+00` | `1.000000000000` |
| 8 | `9.29e-16` | `6.26e-15` | `7.55e-15` | `0.00e+00` | `8.88e-16` | `1.42e-14` | `1.000000000000` |
| 10 | `1.20e-15` | `1.50e-14` | `2.22e-14` | `1.42e-14` | `1.78e-15` | `5.68e-14` | `1.000000000000` |

**Exact Multivariate Polynomial Dunkl Operators ($d \le 4$) & Jack Polynomials $P_{(2)}^{(\alpha)}, P_{(3)}^{(\alpha)}$:**

| $N$ | $\beta = 1/\alpha$ | $\max \|[T_i, T_j]\|_F$ | $\max \|\Delta_\beta - \mathcal{L}_\beta^{\mathrm{rad}}\|_F$ | $\max |\text{Jack eig err}|$ | $P_{(2)}, P_{(3)}$ residual |
|---:|---:|---:|---:|---:|---:|
| 3 | `0.5000` | `0.00e+00` | `0.00e+00` | `0.00e+00` | `1.26e-15` |
| 3 | `1.0000` | `0.00e+00` | `0.00e+00` | `0.00e+00` | `0.00e+00` |
| 3 | `2.0000` | `0.00e+00` | `0.00e+00` | `0.00e+00` | `0.00e+00` |
| 3 | `1.4142` | `3.87e-15` | `1.23e-14` | `3.55e-15` | `5.62e-15` |
| 4 | `0.5000` | `0.00e+00` | `0.00e+00` | `0.00e+00` | `6.66e-16` |
| 4 | `1.0000` | `0.00e+00` | `0.00e+00` | `0.00e+00` | `0.00e+00` |
| 4 | `2.0000` | `0.00e+00` | `0.00e+00` | `0.00e+00` | `0.00e+00` |
| 4 | `1.4142` | `7.34e-15` | `3.33e-14` | `8.88e-15` | `3.10e-14` |

---

### 2.2 Theorem `[P1b]` — Exact $2$-Adic and Prime-Affine Calogero–Sutherland Rigidity

**Statement `[P1b]`:**
1. *($2$-Adic mod-$2^k$ Universal Ruler Conjugacy)* For any odd $q, d \in \mathbb{Z}$ and $k \ge 3$, let $N = 2^{k-1}$ and $p_j^{(q,d)} = \min(v_2(q(2j+1) + d), k)$ ($j = 0, \dots, N-1$). Then there exists a unique index $j_*(q,d) \in \{0, \dots, N-1\}$ such that $p_j^{(q,d)} = r_k((j - j_*) \bmod N)$, where $r_k(m) = \min(1 + v_2(m), k)$ is the universal $2$-adic ruler function. Consequently, BOTH the uniform-angle CS Lax matrix ($\theta_j = 2\pi j/N$) and the non-uniform cumulative-valuation CS Lax matrix ($\theta_j = 2\pi A_j/S$, $A_j = \sum_{r<j} p_r^{(q,d)}$) satisfy exact cyclic permutation similarity
   $$L^{\mathrm{Suth}}_{(k)}(q, d) = P_{j_*(q,d)} L^{\mathrm{Suth,ruler}}_{(k)} P_{j_*(q,d)}^T,$$
   rendering the entire CS spectrum, circular KKS invariants, and Sutherland level-spacing ratios **100% invariant across all odd $(q, d)$** (in particular `3x+1 == 3x-1 == 3x+5 == 5x+1 == 7x+1`).

2. *(Prime-Affine Schreier-Orbit $d$-Invariance & $p \mid d$ Abelian Collapse)* Let $p \ge 11$ be prime with $p \nmid 2q$, and define on $\mathbb{Z}/p\mathbb{Z}$ the affine Syracuse generators $M_{1/2}(x) \equiv 2^{-1} x \pmod p$ and $T_{q,d}(x) \equiv 2^{-1}(q x + d) \pmod p$, with group commutator $C_{q,d} = M_{1/2}^{-1} \circ T_{q,d}^{-1} \circ M_{1/2} \circ T_{q,d}$. Then:
   - **(a)** $C_{q,d}(x) \equiv x - q^{-1} d \pmod p$.
   - **(b)** Whenever $p \nmid d$, $C_{q,d}$ is a single $p$-cycle $x_m = C_{q,d}^m(0) \equiv -m q^{-1} d \pmod p$ ($m = 0, \dots, p-1$). The unit scaling $\psi_d(x) \equiv d x \pmod p$ commutes with $M_{1/2}$, fixes $0$, and conjugates $T_{q,1}$ to $T_{q,d}$, so the induced transition index $\tau(m)$ satisfying $T_{q,d}(x_m) = x_{\tau(m)}$ obeys $\tau(m) \equiv 2^{-1} q (m - 1) \pmod p$ — **completely independent of $d$**. Hence the intrinsic Schreier-orbit CS Lax matrix $L_p^{\mathrm{Suth}}(q, d)$ at $\theta_m = 2\pi m/p$ with centered cyclic displacement momentum $p_m = \mathrm{wrap}_p(\tau(m) - m)/p$ is **identical entry-by-entry** across all $d$ with $p \nmid d$ (`3x+1 == 3x-1 == 3x+5`), while separating distinct multipliers $q \in \{3, 5, 7\}$.
   - **(c)** Whenever $p \mid d$ (`3x+p`), $C_{q,p} \equiv \mathrm{id}$ (Abelian collapse: $M_{1/2}$ and $T_{q,p}$ commute and share the isolated fixed point $0$, collapsing $|\mathrm{Orb}_{C}(0)| = 1$ and $p_m \equiv 0$).

**Proof `[P1b]`:**
1. Since $q$ is odd, $2q$ is invertible $\bmod\,2^{k-1}$ after dividing by $2$; since $q + d$ is even, $q(2j_* + 1) + d \equiv 0 \pmod{2^k}$ has a unique solution $j_* \in \{0, \dots, 2^{k-1} - 1\}$. Subtracting gives $q(2j + 1) + d \equiv 2 q (j - j_*) \pmod{2^k}$. Because $v_2(q) = 0$, $v_2(2q(j - j_*)) = 1 + v_2(j - j_*)$ for $j \not\equiv j_* \pmod{2^{k-1}}$, and $\ge k$ for $j = j_*$, so $p_j^{(q,d)} = r_k((j - j_*) \bmod N)$. A cyclic index shift $j \mapsto (j - j_*) \bmod N$ preserves uniform differences $\theta_j - \theta_l \pmod{2\pi}$ and rotates cumulative-valuation angles by a rigid constant $-\theta_{j_*} \pmod{2\pi}$, which leaves $\cot((\theta_j - \theta_l)/2)$ strictly unchanged. Thus $L^{\mathrm{Suth}}_{(k)}(q, d) = P_{j_*} L^{\mathrm{Suth,ruler}}_{(k)} P_{j_*}^T$.
2. Direct composition mod $p$: $T_{q,d}(x) = 2^{-1}(q x + d)$, $M_{1/2} T_{q,d}(x) = 4^{-1}(q x + d)$, $T_{q,d}^{-1} M_{1/2} T_{q,d}(x) = q^{-1}(2^{-1}(q x + d) - d) = 2^{-1} x - 2^{-1} q^{-1} d$, and $M_{1/2}^{-1}$ multiplies by $2$, yielding $C_{q,d}(x) \equiv x - q^{-1} d \pmod p$. For $p \nmid d$, $-q^{-1} d \not\equiv 0 \pmod p$, so $C_{q,d}$ generates a single $p$-cycle $x_m = -m q^{-1} d \pmod p$. Evaluating $T_{q,d}(x_m) = 2^{-1}(-m d + d) = -(2^{-1} q(m - 1)) q^{-1} d = x_{\tau(m)}$ gives $\tau(m) \equiv 2^{-1} q (m - 1) \pmod p$, independent of $d$ and explicitly dependent on $q$. For $p \mid d$, $-q^{-1} d \equiv 0 \pmod p$, so $C_{q,p} = \mathrm{id}$ and $\mathrm{Orb}_C(0) = \{0\}$. $\square$

#### Numerical Verification of `[P1b]` from `inst1_cms_dunkl` `[C]`

**$2$-Adic mod-$2^k$ Syracuse CS Rigidity across 5 maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):**

| $k$ | $N = 2^{k-1}$ | Uniform-angle max spec diff | Cumulative-angle max spec diff | Circular KKS err | $\langle r \rangle_{\mathrm{cum}}$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 4 | `2.66e-15` | `1.78e-15` | `3.70e-16` | `0.611323` |
| 4 | 8 | `2.66e-15` | `6.22e-15` | `9.91e-16` | `0.697208` |
| 5 | 16 | `8.88e-15` | `1.42e-14` | `2.12e-15` | `0.788099` |
| 6 | 32 | `1.78e-14` | `3.20e-14` | `5.54e-15` | `0.850110` |
| 7 | 64 | `3.55e-14` | `8.53e-14` | `1.48e-14` | `0.892155` |

**Prime-Affine Schreier-Orbit CS Rigidity across 10 primes $p \in [11, 43]$:**

| $p$ | $\max$ diff(`3x+1, 3x-1, 3x+5`) | $|\mathrm{Orb}_C(0)|$ (`3x+p`) | $L_\infty$ diff (`3x+p`) | $L_\infty$ diff (`5x+1`) | $L_\infty$ diff (`7x+1`) |
|---:|---:|---:|---:|---:|---:|
| 11 | `0.00e+00` | `1/11` | `0.021183` | `0.008494` | `0.007459` |
| 13 | `0.00e+00` | `1/13` | `0.019019` | `0.007226` | `0.007387` |
| 17 | `0.00e+00` | `1/17` | `0.016235` | `0.005736` | `0.006087` |
| 19 | `0.00e+00` | `1/19` | `0.015290` | `0.005140` | `0.005469` |
| 23 | `0.00e+00` | `1/23` | `0.013902` | `0.004300` | `0.004550` |
| 29 | `0.00e+00` | `1/29` | `0.012552` | `0.004362` | `0.004876` |
| 31 | `0.00e+00` | `1/31` | `0.012220` | `0.004454` | `0.005025` |
| 37 | `0.00e+00` | `1/37` | `0.011446` | `0.004609` | `0.005112` |
| 41 | `0.00e+00` | `1/41` | `0.011058` | `0.004672` | `0.005411` |
| 43 | `0.00e+00` | `1/43` | `0.010891` | `0.004709` | `0.005372` |

---

## 3. Instrument 2: High-Altitude 512-Bit Bulk CMS Particle Clouds & Sturmian Carry Crystal Freeze

### 3.1 Theorem `[P2]` — Strict Convexity Uniform-Crystal Floor, $\mathbb{F}_2[t]$ Freeze & Exact 17-Interval Pythagorean-Comma/Limma Sturmian CS Crystal

**Statement `[P2]`:**
1. *(Uniform-Crystal Strict Minimum)* For any strictly ordered particle configuration $0 \le \theta_0 < \theta_1 < \dots < \theta_{W-1} < 2\pi$ on $S^1 = \mathbb{R}/2\pi\mathbb{Z}$ ($a = 1/2, g = 1$), the trigonometric CS potential $V_{\mathrm{CS}}(\theta) = \frac{1}{4}\sum_{0 \le j < k < W} \csc^2((\theta_k - \theta_j)/2)$ satisfies
   $$V_{\mathrm{CS}}(\theta) \ge V_{\mathrm{unif}} = \frac{W(W^2 - 1)}{24},$$
   with equality **if and only if** the particles form a uniform crystal $\theta_j = \theta_0 + 2\pi j / W$. For any cumulative positive step embedding $\theta_j = 2\pi C_j / C_{\mathrm{tot}}$ ($C_j = \sum_{r<j} c_r$), equality holds iff $c_0 = c_1 = \dots = c_{W-1}$.
2. *($\mathbb{F}_2[t]$ Exact Uniform Crystal Freeze)* For the carry-free polynomial Syracuse map $y = (t+1)x + 1$ over $\mathbb{F}_2[t]$, the degree jump satisfies $c_r = \deg(y) - \deg(x) \equiv 1$ identically, freezing Channel B onto the exact uniform crystal at $W = 16$:
   $$V_{\mathrm{rat}} = 1, \quad H_{\mathrm{CS}} = 170, \quad \mathrm{span}(L^{\mathrm{Suth}}) = 15, \quad \langle r \rangle = 1, \quad I_4^{\mathrm{norm}} = \frac{12937}{7225} \approx 1.79058824.$$
3. *(Exact 17-Interval Sturmian CS Crystal for `3x+d` at $W = 16$)* At bit-altitude $B \gg 1$, for every odd $d = O(1)$, the MSB bit-length increment $c_r = \mathrm{bitlen}(3x_r + d) - \mathrm{bitlen}(x_r) \in \{1, 2\}$ obeys $c_r = 1 + \mathbf{1}_{\{\log_2 x_r\} \in [1 - \alpha_3, 1)}$ with $\{\log_2 x_{r+1}\} = \{\log_2 x_r + \alpha_3\} + O(2^{-B})$, where $\alpha_3 = \log_2(3/2) \approx 0.5849625007$. Under Benford stationarity ($\{\log_2 x_0\} \sim \mathrm{Uniform}[0, 1)$), the length-16 carry word $(c_0, \dots, c_{15})$ takes at most $W + 1 = 17$ distinct values, constant on the 17 subintervals partitioned by $\{-k\alpha_3 \bmod 1 : k = 0, \dots, 16\}$. Because $17 = q_3 + q_4 = 5 + 12$ (sum of consecutive continued-fraction denominators of $\alpha_3 = [0; 1, 1, 2, 2, 3, \dots]$), the Three-Distance partition degenerates to **exactly two interval lengths**:
   - $5$ intervals of **Pythagorean-comma** length $12\alpha_3 - 7 = \log_2(3^{12}/2^{19}) \approx 0.0195500087$, and
   - $12$ intervals of **Pythagorean-limma** length $3 - 5\alpha_3 = \log_2(2^8/3^5) \approx 0.0751874964$,
   summing identically to $5(12\alpha_3 - 7) + 12(3 - 5\alpha_3) = 1$. Hence every Channel-B CS observable of `3x+d` converges as $B \to \infty$ to the **$d$-independent** 17-interval exact Sturmian expectation $\sum_{m=1}^{17} w_m f(\mathbf{c}^{(m)})$.

**Proof `[P2]`:**
1. For each circular step $m \in \{1, \dots, W-1\}$, define the $m$-step arc length $\Delta_j^{(m)} = (\theta_{(j+m)\bmod W} - \theta_j) \bmod 2\pi \in (0, 2\pi)$. Each elementary gap $\Delta_j^{(1)}$ appears in exactly $m$ arcs, so $\sum_{j=0}^{W-1} \Delta_j^{(m)} = 2\pi m$. The function $f(u) = \csc^2(u/2)$ is strictly convex on $(0, 2\pi)$ since $f''(u) = \frac{1 + 2\cos^2(u/2)}{2\sin^4(u/2)} > 0$. By Jensen's inequality,
   $$\sum_{j=0}^{W-1} \csc^2\!\left(\frac{\Delta_j^{(m)}}{2}\right) \ge W \csc^2\!\left(\frac{\pi m}{W}\right),$$
   with equality iff $\Delta_j^{(m)} = 2\pi m/W$ for all $j$. Summing over $m = 1, \dots, W-1$, dividing by $8$ (each unordered pair $\{j, k\}$ appears twice), and applying the exact sum $\sum_{m=1}^{W-1}\csc^2(\pi m/W) = (W^2 - 1)/3$ from `[P1a]` yields $V_{\mathrm{CS}}(\theta) \ge \frac{W(W^2-1)}{24}$, with equality iff $\Delta_j^{(1)} = 2\pi/W$ for all $j$.
2. Over $\mathbb{F}_2[t]$, multiplying a polynomial of degree $D \ge 1$ by $t + 1$ yields degree $D + 1$ with zero carry propagation, and adding $1$ leaves degree $D + 1$ unchanged, so $c_r \equiv 1$, $p_j \equiv 0$, $\theta_j = 2\pi j / 16$. Substituting $W = 16, a = 1/2, g = 1$ into `[P1a]` gives $\lambda_m = (2m - 17)/2$, $V_{\mathrm{unif}} = 16 \cdot 255 / 24 = 170$, $\mathrm{span} = \frac{15}{2} - (-\frac{15}{2}) = 15$, $\langle r \rangle = 1$, and $I_4^{\mathrm{norm}} = \frac{\frac{1}{16}\sum_{m=1}^{16}(2m-17)^4}{(\frac{1}{16}\sum_{m=1}^{16}(2m-17)^2)^2} = \frac{12937}{85^2} = \frac{12937}{7225}$.
3. For integer $3x + d$ with $2^{B-1} \le x < 2^B$, $\log_2(3x + d) = (B - 1) + \{\log_2 x\} + 1 + \alpha_3 + O(2^{-B})$, so $\mathrm{bitlen}(3x + d) = B + 1 + \mathbf{1}_{\{\log_2 x\} + \alpha_3 \ge 1}$ whenever $\{\log_2 x\}$ stays outside an $O(2^{-B})$ boundary band. Dividing by $2^{v_2(3x+d)}$ leaves $\{\log_2 x\}$ invariant, inducing exact circle rotation by $\alpha_3$. The discontinuity points of $(c_0, \dots, c_{W-1})$ as a function of $\phi = \{\log_2 x_0\}$ are $\{-r\alpha_3 \bmod 1 : 0 \le r < W\} \cup \{-(r+1)\alpha_3 \bmod 1 : 0 \le r < W\} = \{-k\alpha_3 \bmod 1 : 0 \le k \le W\}$. Since the convergents $p_3/q_3 = 3/5 > \alpha_3$ and $p_4/q_4 = 7/12 < \alpha_3$ bracket $\alpha_3$ with $q_3 p_4 - p_3 q_4 = -1$, placing $q_3 + q_4 = 17$ rotation points produces $q_3 = 5$ gaps of length $|q_4 \alpha_3 - p_4| = 12\alpha_3 - 7$ and $q_4 = 12$ gaps of length $|q_3 \alpha_3 - p_3| = 3 - 5\alpha_3$. $\square$

#### Numerical Verification of `[P2]` from `inst2_bulk_cms` (`N_win = 2,500`, $W = 16$, `0` overflows, `min_bitlen = 481`) `[C]`

- **Exact Theoretical Benchmarks:**
  - $\mathbb{F}_2[t]$ Uniform Crystal: `Vrat = 1.000000`, `Hcs = 170.000000`, `span = 15.000000`, `<r> = 1.000000`, `I4 = 1.790588` (empirical max error across 2,500 windows: `2.84e-14`).
  - 17-Interval Sturmian Crystal ($\alpha_3$, verified `distinct_lens = 2`): `Vrat = 1.259160`, `Hcs = 215.992283`, `span = 16.538589`, `<r> = 0.909222`, `I4 = 1.714552`.

**Channel A (Valuation-Momentum CS Gas) & Channel B (Sturmian MSB-Carry CS Crystal):**

| Ensemble | Ch.A `Vrat` | Ch.A `<r>` | Ch.A `Z(Vrat)` | Ch.B `Vrat` | Ch.B `span` | Ch.B `<r>` | Ch.B `I4` | Ch.B `Z(Vrat)` | Ch.B `Z(span)` | Ch.B `Z(<r>)` | Ch.B `Z(I4)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `1.9245` | `0.7809` | `+0.00` | `1.2591` | `16.5407` | `0.9087` | `1.7152` | `+0.00` | `+0.00` | `+0.00` | `+0.00` |
| `3x-1` | `1.9312` | `0.7799` | `+0.60` | `1.2592` | `16.5380` | `0.9091` | `1.7144` | `+0.69` | `-0.94` | `+0.75` | `-1.20` |
| `3x+5` | `1.9496` | `0.7785` | `+2.20` | `1.2591` | `16.5371` | `0.9082` | `1.7143` | `-0.08` | `-1.28` | `-0.91` | `-1.36` |
| `3x-5` | `1.9545` | `0.7789` | `+2.62` | `1.2591` | `16.5350` | `0.9087` | `1.7137` | `-0.49` | `-2.03` | `-0.07` | `-2.28` |
| `3x+7` | `1.9340` | `0.7794` | `+0.83` | `1.2591` | `16.5388` | `0.9087` | `1.7145` | `+0.02` | `-0.68` | `-0.05` | `-1.01` |
| `3x+11` | `1.9323` | `0.7794` | `+0.70` | `1.2592` | `16.5399` | `0.9093` | `1.7148` | `+0.66` | `-0.27` | `+1.16` | `-0.63` |
| `5x+1` | `1.9652` | `0.7772` | `+3.55` | `1.0715` | `15.5023` | `0.9608` | `1.7758` | `-1915.19` | `-503.12` | `+132.80` | `+136.98` |
| `7x+1` | `1.9346` | `0.7808` | `+0.90` | `1.0576` | `15.4957` | `0.9527` | `1.8056` | `-1806.75` | `-418.96` | `+114.93` | `+195.17` |
| `F_2[t]` | `1.9282` | `0.7822` | `+0.33` | `1.0000` | `15.0000` | `1.0000` | `1.7906` | `-3354.68` | `-775.27` | `+241.60` | `+171.00` |
| `SyncVM3(0.25)` | `1.9406` | `0.7785` | `+1.41` | `1.2600` | `16.6515` | `0.8957` | `1.7314` | `+5.45` | `+23.21` | `-23.06` | `+20.04` |
| `Geom(1/2)` | `1.9307` | `0.7792` | `+0.55` | `1.2717` | `17.4769` | `0.8891` | `1.8753` | `+20.62` | `+76.54` | `-29.34` | `+98.23` |
| `IID-Carry(a3)` | `1.9350` | `0.7796` | `+0.94` | `1.2690` | `17.5247` | `0.8886` | `1.8893` | `+15.12` | `+78.34` | `-29.17` | `+99.24` |

- **Bulk $d$-Blindness Certification `[C]`:** Across all 5 other `3x+d` maps and all 10 observables (Channels A & B), `max |Z|` vs `3x+1` is **`2.686`** (`< 3.0`), and across all 6 `3x+d` maps against the exact 17-interval Sturmian formula, `max |Z|` is **`2.606`** (`< 3.0`). Uniform-crystal lower-bound violations across all 48,000 window evaluations: **`0`**. Notably, `IID-Carry(a3)` matches `3x+1`'s exact carry alphabet $\{1, 2\}$ and mean $\alpha_3$, yet separates by **`+99.24 sigma`** in `I4` and **`+78.34 sigma`** in `span` purely because Sturmian hyperuniformity suppresses particle clumping relative to i.i.d. Bernoulli carries.

---

## 4. Instrument 3: All-413 Real Primitive Cycle Trigonometric CS Lax-Pair & Circular KKS Atlas

### 4.1 Theorem `[P3]` — Canonical Cyclic-Rotation Unitary Similarity, $O(L^2)$ KKS Quadratic Reduction & Negative-$d$ `StratA` Exclusion

**Statement `[P3]`:**
1. *(Exact Cyclic-Rotation Unitary Similarity)* For any cycle valuation vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ with $S = \sum_{j=0}^{L-1} v_j$, cumulative phases $\theta_j = \frac{2\pi}{S}\sum_{r=0}^{j-1} v_r$, centered momenta $p_j = v_j - S/L$, unitary phase matrix $U = \mathrm{diag}(e^{i\theta_j})$, and Hermitian CS Lax matrix $L_{\mathrm{CS}}(\mathbf{v})_{jk} = p_j\delta_{jk} + \frac{1}{2}(1-\delta_{jk})(i\cot((\theta_j-\theta_k)/2) - 1)$, every cyclic shift $(R_s\mathbf{v})_j = v_{(j+s)\bmod L}$ induces an exact unitary permutation similarity:
   $$L_{\mathrm{CS}}(R_s \mathbf{v}) = P_s L_{\mathrm{CS}}(\mathbf{v}) P_s^T, \qquad U(R_s \mathbf{v}) = e^{-i\theta_s} P_s U(\mathbf{v}) P_s^T.$$
   Consequently, all eight observables `O1..O8` — `O1: V_norm`, `O2: span_norm`, `O3: <r>`, `O4: I4_norm`, `O5: I3_skew`, `O6: ||[U, L^2]||_F / ||L^2||_F`, `O7: H_spec`, and `O8: F_rms_norm` — are **strictly cyclic-rotation invariant**.
2. *(Exact $O(L^2)$ Circular KKS Quadratic Commutator Reduction)* Setting $u_j = e^{i\theta_j}$, $r = L_{\mathrm{CS}}\mathbf{1}$, and $w = L_{\mathrm{CS}} u$, the circular KKS identity $[U, L_{\mathrm{CS}}] = -U(\mathbf{1}\mathbf{1}^T - I)$ reduces $[U, L_{\mathrm{CS}}^2]$ to the exact $O(L^2)$ formula
   $$[U, L_{\mathrm{CS}}^2]_{jk} = (u_j + u_k)(L_{\mathrm{CS}})_{jk} - u_j r_k^* - w_j,$$
   with identically vanishing diagonal $2 u_j p_j - u_j r_j^* - w_j = 0$.
3. *(Exact Exclusion of Negative-$d$ `3x+d` StratA Cycles)* No positive odd cycle of $T_{3,d}$ with $d < 0$ can satisfy $x_{\min} < |d|$.

**Proof `[P3]`:**
1. Under $R_s$, the cumulative sums satisfy $\sum_{r=0}^{j-1} v_{(r+s)\bmod L} \equiv A_{(j+s)\bmod L} - A_s \pmod S$, hence $\theta_j(R_s\mathbf{v}) \equiv \theta_{(j+s)\bmod L}(\mathbf{v}) - \theta_s(\mathbf{v}) \pmod{2\pi}$. Since $\cot(\Delta\theta/2)$ is $2\pi$-periodic in $\Delta\theta$ and $p_j(R_s\mathbf{v}) = p_{(j+s)\bmod L}(\mathbf{v})$, we obtain $L_{\mathrm{CS}}(R_s\mathbf{v}) = P_s L_{\mathrm{CS}}(\mathbf{v}) P_s^T$ and $U(R_s\mathbf{v}) = e^{-i\theta_s} P_s U(\mathbf{v}) P_s^T$. Similarity preserves $\mathrm{spec}(L_{\mathrm{CS}})$ (`O2, O3, O4, O5, O7`), rigid angular shifts preserve pairwise distances (`O1, O8`), and $[e^{-i\theta_s} P_s U P_s^T, P_s L_{\mathrm{CS}}^2 P_s^T] = e^{-i\theta_s} P_s [U, L_{\mathrm{CS}}^2] P_s^T$ preserves the Frobenius norm (`O6`).
2. Using the Leibniz rule $[U, L^2] = [U, L] L + L [U, L]$ and $[U, L] = -U(\mathbf{1}\mathbf{1}^T - I)$ (from `[P1a]` with $g = 1, a = 1/2$) gives $[U, L^2] = -U\mathbf{1}(\mathbf{1}^T L) + U L - (L U\mathbf{1})\mathbf{1}^T + L U$. Since $L = L^\dagger$, $(\mathbf{1}^T L)_k = r_k^*$, yielding entry $(u_j + u_k) L_{jk} - u_j r_k^* - w_j$. Because $U$ is diagonal, $(U L^2 - L^2 U)_{jj} \equiv 0$, forcing $2 u_j p_j - u_j r_j^* - w_j = 0$.
3. If $d = -|d| < 0$ and $0 < x_{\min} < |d|$, then $3 x_{\min} + d = 3 x_{\min} - |d| < 2 x_{\min}$. Since every odd step divides by $2^{v_2} \ge 2$, $T_{3,d}(x_{\min}) = (3 x_{\min} - |d|)/2^{v_2} \le (3 x_{\min} - |d|)/2 < x_{\min}$, contradicting the minimality of $x_{\min}$. $\square$

### 4.2 Census, Self-Audits & Positive Control (`inst3_cycle_cms`) `[C]`

- **Primitive Cycle Census ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$):**
  - Total primitive cycles: **`413`** (`max_L = 167`, total non-trivial cyclic shifts: **`6,017`**).
  - Negative-$d$ `3x+d` StratA ($x_{\min} < |d|$) cycles: **`0`** (matching `[P3].3`).
  - Exact 8-stratum partition summing to `413`: `3x+d(d>0) A` (`92`), `3x+d(d>0) B` (`41`), `3x-d(d<0) B` (`79`), `5x+d(d>0) A` (`34`), `5x+d(d>0) B` (`74`), `5x-d(d<0) *` (`31`), `7x+d(d>0) *` (`16`), `7x-d(d<0) *` (`46`); pooled `3x+d ALL StratB` = `120`.
- **Self-Audits (ALL `0` errors):**
  - Hermiticity $\|L_{\mathrm{CS}} - L_{\mathrm{CS}}^\dagger\|_F$: `0` errors (`max = 0.00e+00`).
  - Circular KKS identity $\|[U, L_{\mathrm{CS}}] + U(\mathbf{1}\mathbf{1}^T - I)\|_F$: `0` errors (`max = 1.02e-13`).
  - $O(L^2)$ quadratic KKS diagonal identity $|[U, L_{\mathrm{CS}}^2]_{jj}|$: `0` errors (`max = 1.66e-13`).
  - Exact cyclic-rotation invariance across all `6,017` non-trivial shifts: `0` errors (`max rel diff = 2.94e-14`).
  - Uniform-crystal lower bound $V_{\mathrm{CS}} \ge V_{\mathrm{unif}}$ across all real and null samples (`83,013` evaluations): `0` violations.
  - Arrangement sensitivity under $\mathcal{P}(\mathbf{v})$: **`8 / 8`** observables strictly arrangement-sensitive.
- **Sorted-Multiset Positive Control vs $\mathcal{P}(\mathbf{v})$ (all `413` cycles):**

| Observable | `O1:V_norm` | `O2:span` | `O3:<r>` | `O4:I4` | `O5:I3_skw` | `O6:KKS2` | `O7:H_spec` | `O8:F_rms` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Sorted-multiset Stouffer $Z$ | **`+66.80`** | **`+42.58`** | **`+37.42`** | **`+54.84`** | **`-55.23`** | **`-50.00`** | **`-47.63`** | **`-67.46`** |

Every single observable exhibits massive (`37–67 sigma`) statistical power against valuation clustering.

### 4.3 Full 128-Cell Stouffer $Z$-Score Matrices (`N_null = 100` per cycle per null) `[C]`

**Null 1: $\mathcal{P}(\mathbf{v})$ — Exact Uniform Random Cyclic Permutation of Cycle Valuation Multiset:**

| Stratum | $n$ | `O1:V_n` | `O2:spn` | `O3:<r>` | `O4:I4` | `O5:I3` | `O6:KK2` | `O7:Hsp` | `O8:Frm` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d(d>0) A` | 92 | `+0.94` | `+1.38` | `+0.51` | `+0.89` | `-1.53` | `-0.93` | `-0.43` | `-0.68` |
| `3x+d(d>0) B` | 41 | `-0.95` | `-0.99` | `-0.27` | `-0.68` | `+0.66` | `+0.71` | `+0.61` | `+0.66` |
| `3x-d(d<0) B` | 79 | `-0.52` | `-0.01` | `+0.33` | `-0.73` | `+0.42` | `+0.72` | `+1.06` | `+0.91` |
| `5x+d(d>0) A` | 34 | `-0.06` | `-0.05` | `-1.83` | `-0.03` | `-0.56` | `-0.12` | `-0.15` | `+0.03` |
| `5x+d(d>0) B` | 74 | `+1.68` | `+2.41` | `-0.51` | `+2.09` | `-1.24` | `-2.03` | `-1.39` | `-1.85` |
| `5x-d(d<0) *` | 31 | `+1.25` | `+1.31` | `-1.34` | `+1.08` | `-0.38` | `-1.11` | `-0.75` | `-0.75` |
| `7x+d(d>0) *` | 16 | `+1.02` | `+1.81` | `-0.23` | `+1.12` | `-0.24` | `-1.02` | `-0.95` | `-0.75` |
| `7x-d(d<0) *` | 46 | `+1.33` | `+0.91` | `-0.05` | `+1.01` | `-1.50` | `-1.14` | `-1.03` | `-1.22` |
| **`3x+d ALL B`** | **120** | **`-0.98`** | **`-0.59`** | **`+0.11`** | **`-0.99`** | **`+0.73`** | **`+1.00`** | **`+1.22`** | **`+1.12`** |

**Null 2: $\mathcal{G}(L, S)$ — Exact Uniform Random Composition of $S$ into $L$ Positive Parts:**

| Stratum | $n$ | `O1:V_n` | `O2:spn` | `O3:<r>` | `O4:I4` | `O5:I3` | `O6:KK2` | `O7:Hsp` | `O8:Frm` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d(d>0) A` | 92 | `+0.48` | `+1.21` | `+0.02` | `+0.77` | `-1.45` | `-1.01` | `-0.33` | `-0.38` |
| `3x+d(d>0) B` | 41 | `+0.85` | `+0.10` | `+0.12` | `-0.91` | `+1.38` | `+0.83` | `+0.90` | `-0.18` |
| `3x-d(d<0) B` | 79 | `-0.28` | `+0.01` | `+0.72` | `-0.64` | `+0.69` | `-0.13` | `+0.86` | `+0.85` |
| `5x+d(d>0) A` | 34 | `+1.67` | `+1.97` | `-2.29` | `+0.00` | `+0.41` | `-1.73` | `-0.32` | `-1.28` |
| `5x+d(d>0) B` | 74 | `-0.82` | `-0.03` | `+0.18` | `+2.14` | `-1.17` | `-0.59` | `-1.55` | `+0.19` |
| `5x-d(d<0) *` | 31 | `+0.54` | `+1.15` | `-1.13` | `+0.89` | `-0.32` | `-1.39` | `-0.80` | `-0.95` |
| `7x+d(d>0) *` | 16 | `+0.10` | `+0.43` | `-0.37` | `+1.21` | `-0.60` | `-0.78` | `-0.95` | `-0.40` |
| `7x-d(d<0) *` | 46 | `-1.74` | `-0.91` | `+0.99` | `+1.18` | `-1.12` | `+0.76` | `-1.13` | `-0.11` |
| **`3x+d ALL B`** | **120** | **`+0.27`** | **`+0.07`** | **`+0.65`** | **`-1.05`** | **`+1.36`** | **`+0.38`** | **`+1.23`** | **`+0.58`** |

- **Bonferroni Audit:** `0 / 128` cells exceed `3.574` (`0 / 128` exceed the exact two-sided $\alpha = 0.01$ 128-test threshold `3.950`). Maximum absolute Stouffer $Z$ across all 128 cells is **`2.412`** (`5x+d(d>0) B`, `O2:span` under $\mathcal{P}(\mathbf{v})$) and **`2.289`** (`5x+d(d>0) A`, `O3:<r>` under $\mathcal{G}(L, S)$), squarely inside expected null Gaussian extremes ($\mathbb{E}[\max_{1 \le i \le 128} |Z_i|] \approx 2.65$).

---

## 5. Structural Diagnosis & Elimination Verdict `[R]`

Continent `C455` (Calogero–Moser–Sutherland many-body integrable systems, circular KKS reduction, and Dunkl–Jack operators) is **cleanly eliminated (`[R]`)** as a source of Collatz non-trivial cycle obstructions across all three regimes:

1. **Why local $2$-adic and prime-affine CMS embeddings fail (`[P1b]`, `[R]`):** Exact algebraic symmetries — the $2$-adic ruler shift $\bmod\,2^k$ and the prime-affine unit scaling $\psi_d(x) = d x \pmod p$ — act by unitary permutation conjugation on the CS Lax matrix, making every spectral, KKS, and level-spacing invariant blind to the offset $d$ (which separates `3x+1` from `3x-1` and `3x+5`, where non-trivial cycles do exist).
2. **Why high-altitude bulk CMS clouds fail (`[P2]`, `[R]`):** Valuation-based CS gases (Channel A) are governed purely by the universal $\mathrm{Geom}(1/2)$ valuation law and are blind to both $q$ and $d$. Carry-based CS crystals (Channel B) dramatically detect $q$ and Sturmian hyperuniformity (`-3355 sigma` vs $\mathbb{F}_2[t]$, `+99 sigma` vs `IID-Carry(a3)`), locking onto an exact 17-interval Pythagorean-comma/limma crystal, yet remain 100% $d$-blind because $d / x = O(2^{-512})$ vanishes exponentially in Benford phase space.
3. **Why cycle-level long-range CS repulsion fails (`[P3]`, `[R]`):** Despite replacing nearest-neighbor couplings (`C453`/`C454`) with all-to-all inverse-square $\csc^2(\Delta\theta/2)$ repulsion and verifying `37–67 sigma` arrangement sensitivity across all `8` observables, real primitive Syracuse cycles across `q in {3, 5, 7}` show **`0 / 128`** significant deviations from random cyclic permutations $\mathcal{P}(\mathbf{v})$ and random compositions $\mathcal{G}(L, S)$ (`max |Z| = 2.412`). The Diophantine cycle equation $(2^S - q^L) x_{\min} = d \sum_{j=0}^{L-1} q^{L-1-j} 2^{A_j}$ imposes an arithmetic divisibility constraint invisible to smooth real-analytic many-body Lax spectra on $S^1$.


---

# Wave 197B-B (`C456`, Elimination Filter Test `483`): Discrete Painlevé Equations, QRT Biquadratic Birational Maps, Singularity Confinement, Bellon–Viallet Algebraic Entropy & Sakai Rational-Surface Classification on the Collatz Conjecture

## Executive Summary & Verdict

- **Continent Tested:** `C456` — Discrete Painlevé equations ($dP_{\mathrm{I}}, dP_{\mathrm{II}}$), Quispel–Roberts–Thompson (QRT) biquadratic birational maps (McMillan additive and Lyness multiplicative $q$-QRT), Ramani–Grammaticos–Hietarinta singularity confinement, Bellon–Viallet algebraic entropy $h_{\mathrm{alg}} = \lim_{n \to \infty} n^{-1}\ln d_n$, Sakai's affine $E_8^{(1)}$ Picard-lattice Cremona geometry on $\mathrm{Bl}_8(\mathbb{P}^1 \times \mathbb{P}^1)$, and periodic discrete Painlevé variational monodromy.
- **Orthogonality:** Strictly orthogonal to Lax-pair integrable chains (`C453` Toda, `C454` Bethe/YBE, `C455` Calogero–Moser–Sutherland): the governing structures here are non-autonomous and autonomous birational Cremona maps on $\mathbb{P}^1 \times \mathbb{P}^1$, their blow-up resolutions on rational surfaces, projective degree growth, and symplectic elliptic-pencil invariance.
- **Final Verdict (`[R]` — KILLED / ELIMINATED AS A COLLATZ-SPECIFIC OBSTRUCTION):**
  1. **Algebraic & Arithmetic Rigidity (`[P1a]`, `[P1b]`, `[C]`):** Every single-branch Collatz step $x \mapsto (qx+d)/2^v$ is a degree-$1$ Möbius/affine automorphism ($d_n \equiv 1$, $h_{\mathrm{alg}} = 0$, zero finite singularities, globally conjugate across all $d \neq 0$). Under both $2$-adic mod-$2^k$ parity-word forcing ($k = 3,\dots,7$, all $5$ odd maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) and prime-affine semigroup forcing $\mathcal{S}_p^{(q,d)}$ ($10$ primes $p \in [11, 43]$), induced non-autonomous $dP_{\mathrm{I}}$ and Lyness QRT trajectories exhibit **exact conjugacy invariance across $d$** (`0` discrepancies over $\mathbb{F}_p$, `0.000e+00` over $\mathbb{R}$), while sharply separating Abelian `3x+p` collapses (`10/10` primes) and `5x+1`/`7x+1` (`10/10` primes).
  2. **512-Bit Bulk Non-Autonomous QRT Dynamics & Sturmian Resonance (`[P2]`, `[C]`):** Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 48$, `0` overflows, $\max|\det(DF_n) - 1| \le 4.66 \times 10^{-15}$), carry-forced Lyness QRT dynamics exhibit an exact $\mathbb{F}_2[t]$ period-$5$ integrable collapse ($J_{45} = I_2$ to $4.44 \times 10^{-16}$, $\Delta I \equiv 0$, $P_5 \equiv 0$) and a striking **$2:1$ Mathieu parametric Arnold-tongue resonance** on all six `3x+d` maps (fundamental Sturmian frequency $2 - \log_2 3 = 0.4150$ matching $2\nu_{\mathrm{Lyn}}(\log_2 3) = 0.4131$, boosting $\lambda_{\mathrm{Lyn}}^{(c)}$ by $>6.2\times$ over marginal-matched `IID-Carry(a3)` at $-101.93\sigma$, and separating all non-`3x+d` controls at $98.99\sigma$–$132.69\sigma$). Crucially, this resonance is **100% bulk $d$-blind** across `3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11` ($\max|Z| = 2.642 < 3.0$ across all $40$ sibling comparisons).
  3. **All-413 Real Primitive Cycle Periodic $dP$/QRT Atlas (`[P3]`, `[C]`):** Across all `413` canonical primitive cycles ($q \in \{3,5,7\}$, odd $|d| \le 199$, $\gcd(q,|d|)=1$, $x_{\min} \le 200{,}000$, $L \ge 5$; `0` negative-$d$ `3x+d` StratA cycles), all `8` cyclic-rotation-invariant discrete Painlevé variational and QRT birational observables pass every self-audit (`max_newton_res = 9.77e-15`, exact Hill's formula error `4.26e-14`, `rot_errs = 0` across all `6,017` non-trivial cyclic shifts, `8/8` arrangement-sensitive, sorted-multiset positive control $\max|Z_{\mathrm{pos}}| = 67.02$). Yet across all **`128` disjoint stratum $\times$ observable $\times$ null cells** (`8` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$, `123,900` null draws) plus pooled `3x+d ALL StratB` (`n = 120`), **ZERO cells exceed either the `3.574` or `3.950` Bonferroni threshold** (`0/128`; $\max|Z|_{\mathcal{P}} = 2.304$, $\max|Z|_{\mathcal{G}} = 2.253$, pooled `3x+d ALL StratB` $\max|Z| = 1.361$).
- **Epistemic Tags Used:** `[P]` Proved theorem (self-contained proof below), `[C]` Verified exact/high-precision computation from `replay.sh`, `[R]` Refuted obstruction mechanism, `[H]` Open structural observation.

---

## Section 1: Foundational Theorems & Exact Verification (`[P1a]`, `[P1b]`)

### Theorem `[P1a]` (QRT Elliptic Pencils, Singularity Confinement, Algebraic Entropy, and Sakai $\mathrm{Pic}(X)$ Cremona Geometry)

1. **QRT Biquadratic Pencils & Involution Factorization `[P]`:**
   - *(Additive McMillan QRT)* The birational map $\Phi_{\mathrm{root}}(x, y) = \bigl(y,\; -x + \frac{\alpha y + \beta}{1 - y^2}\bigr)$ factors as $\Phi_{\mathrm{root}} = \sigma \circ \iota_h$ with $\Phi_{\mathrm{root}}^2 = \iota_v \circ \iota_h$, where $\sigma(x,y) = (y,x)$, $\iota_h(x,y) = \bigl(-x + \frac{\alpha y + \beta}{1-y^2},\, y\bigr)$, and $\iota_v = \sigma \circ \iota_h \circ \sigma$ are birational involutions ($\iota_h^2 = \iota_v^2 = \mathrm{id}$). It preserves the symmetric biquadratic polynomial
     $$K(x, y) = x^2 y^2 - x^2 - y^2 + \alpha x y + \beta(x + y).$$
   - *(Multiplicative Lyness $q$-QRT)* The map $\Psi(x, y) = \bigl(y,\; \frac{a + y}{x}\bigr)$ factors via $\iota_h(x,y) = \bigl(\frac{a+y}{x},\, y\bigr)$ and $\iota_v(x,y) = \bigl(x,\, \frac{a+x}{y}\bigr)$ ($\iota_h^2 = \iota_v^2 = \mathrm{id}$, $\Psi^2 = \iota_v \circ \iota_h$) and preserves the rational biquadratic elliptic pencil
     $$I_a(x, y) = \frac{(1 + x)(1 + y)(a + x + y)}{x y}.$$
     When $a = 1$, $\Psi^5 \equiv \mathrm{id}$ identically on $\mathbb{Q}(x_0, x_1)^2$.

   *Proof:*
   For McMillan, let $y' = -x + \frac{\alpha y + \beta}{1 - y^2}$, so $(x + y')(y^2 - 1) + \alpha y + \beta = 0$. Directly expanding,
   $$K(y, y') - K(x, y) = (y'^2 - x^2)(y^2 - 1) + (\alpha y + \beta)(y' - x) = (y' - x)\bigl[(x + y')(y^2 - 1) + \alpha y + \beta\bigr] = 0.$$
   For fixed $y$, $K(x, y) = c$ is quadratic in $x$ with sum of roots $-\frac{\alpha y + \beta}{y^2 - 1} = \frac{\alpha y + \beta}{1 - y^2}$, so $\iota_h$ swaps the two roots and satisfies $\iota_h^2 = \mathrm{id}$; symmetry $K(x,y)=K(y,x)$ gives $\Phi_{\mathrm{root}}^2 = (\sigma\iota_h)(\sigma\iota_h) = (\sigma\iota_h\sigma)\iota_h = \iota_v\iota_h$.
   For Lyness, set $y' = (a + y)/x$. Then $1 + y' = (x + a + y)/x$, $a + y + y' = (a + y)(1 + x)/x$, and $y y' = y(a + y)/x$, whence
   $$I_a(y, y') = \frac{(1+y)\cdot\frac{a+x+y}{x}\cdot\frac{(a+y)(1+x)}{x}}{\frac{y(a+y)}{x}} = \frac{(1+x)(1+y)(a+x+y)}{xy} = I_a(x, y).$$
   For $a = 1$, direct rational iteration yields $x_2 = \frac{1+x_1}{x_0}$, $x_3 = \frac{1+x_0+x_1}{x_0 x_1}$, $x_4 = \frac{(1+x_0)(1+x_1)}{x_1(1+x_1)} = \frac{1+x_0}{x_1}$, $x_5 = \frac{1+x_0+x_1}{x_1}\cdot\frac{x_0 x_1}{1+x_0+x_1} = x_0$, and $x_6 = \frac{1+x_0}{x_4} = x_1$. $\square$

2. **Exact Singularity Confinement Deautonomization (`[P]`):**
   - For non-autonomous $dP_{\mathrm{I}}$, $x_{n+1} + x_n + x_{n-1} = \frac{z_n}{x_n} + \gamma$, launching from $(x_{-1}, x_0) = (c, \epsilon)$ gives the Laurent sequence $x_1 = z_0 \epsilon^{-1} + (\gamma - c) - \epsilon$, $x_2 = -z_0 \epsilon^{-1} + c + \frac{z_1}{z_0}\epsilon + O(\epsilon^2)$, and $x_3 = \frac{z_0 - z_1 - z_2}{z_0}\epsilon + O(\epsilon^2)$. In $x_4 = \frac{z_3}{x_3} + \gamma - x_3 - x_2$, the $\epsilon^{-1}$ pole vanishes identically if and only if
     $$\frac{z_3 z_0}{z_0 - z_1 - z_2} + z_0 = 0 \iff z_3 - z_2 - z_1 + z_0 = 0,$$
     which holds for all linear progressions $z_n = \alpha n + \beta$ (confining cleanly along $\{0, \infty, \infty, 0\}$ into a finite $x_4(0)$ carrying $c$), and fails for any quadratic deformation $z_n = \alpha n^2 + \beta$ ($z_3 - z_2 - z_1 + z_0 = 4\alpha \neq 0$, leaving an uncanceled pole at $x_4$).
   - For non-autonomous $dP_{\mathrm{II}}$, $x_{n+1} + x_{n-1} = \frac{z_n x_n + \gamma}{1 - x_n^2}$, launching from $(x_{-1}, x_0) = (c, \sigma + \epsilon)$ ($\sigma = \pm 1$) yields $x_1 = -\frac{z_0 + \sigma\gamma}{2\epsilon} + O(1)$ and $x_2 = -\sigma + \bigl(\frac{2 z_1}{z_0 + \sigma\gamma} - 1\bigr)\epsilon + O(\epsilon^2)$. The $\epsilon^{-1}$ pole in $x_3 = \frac{z_2 x_2 + \gamma}{1 - x_2^2} - x_1$ cancels identically if and only if
     $$(-z_2 + \sigma\gamma) + (2 z_1 - z_0 - \sigma\gamma) = 0 \iff z_2 - 2 z_1 + z_0 = 0,$$
     uniquely selecting linear $z_n = \alpha n + \beta$ (confining along $\{\pm 1, \infty, \mp 1\}$ with memory of $c$ restored at $x_3$), while failing for quadratic $z_n = \alpha n^2 + \beta$ ($2\alpha \neq 0$).
   - For the Hietarinta–Viallet map $x_{n+1} + x_{n-1} = x_n + a/x_n^2$ ($a \neq 0$), launching from $(c, \epsilon)$ gives $x_1 = a\epsilon^{-2} - c + \epsilon$, $x_2 = a\epsilon^{-2} - c + O(\epsilon^4)$, $x_3 = -\epsilon + O(\epsilon^4)$, and $x_4 = c + O(\epsilon)$: singularities confine identically along $\{0, \infty^2, \infty^2, 0\}$ with exact memory recovery $x_4(0) = c$, yet the degree sequence grows exponentially with Bellon–Viallet algebraic entropy $h_{\mathrm{alg}} = 2\ln\varphi > 0$. Thus singularity confinement is necessary for integrability of generic rational maps, but **not sufficient**. $\square$

3. **Sakai $\mathrm{Pic}(\mathrm{Bl}_8(\mathbb{P}^1 \times \mathbb{P}^1))$ Affine $E_8^{(1)}$ Translation vs Hyperbolic Cremona Dichotomy (`[P]`):**
   On $X = \mathrm{Bl}_8(\mathbb{P}^1 \times \mathbb{P}^1)$ with $\mathrm{Pic}(X) = \mathbb{Z} H_1 \oplus \mathbb{Z} H_2 \oplus \bigoplus_{i=1}^8 \mathbb{Z} E_i$, intersection form $J = \mathrm{diag}\bigl(\begin{pmatrix}0&1\\1&0\end{pmatrix}, -I_8\bigr)$, and anticanonical class $\delta = -K_X = 2H_1 + 2H_2 - \sum_{i=1}^8 E_i$ ($\delta^2 = 0$), every $(-2)$-vector $\alpha$ defines an orthogonal reflection $s_\alpha(v) = v + (v\cdot\alpha)\alpha \in \mathrm{O}_{10}(J, \mathbb{Z})$.
   - For any root $\beta \in E_8$ ($\beta^2 = -2$, $\beta\cdot\delta = 0$), the Sakai discrete Painlevé translation $T_\beta = s_{\delta - \beta} \circ s_\beta \in W(E_8^{(1)})$ satisfies $T_\beta^T J T_\beta = J$, $T_\beta(\delta) = \delta$, and explicitly
     $$T_\beta(v) = v + (v\cdot\delta)(\delta - \beta) + (v\cdot\beta)\,\delta.$$
     Consequently $(T_\beta - I)^2(v) = 2(v\cdot\delta)\,\delta \neq 0$ while $(T_\beta - I)^3(v) = 2(v\cdot\delta)(T_\beta - I)(\delta) \equiv 0$, proving $T_\beta$ has an **exact Jordan block of size $3$ at eigenvalue $+1$** and quadratic degree growth. For $\beta = E_1 - E_2$ and $v = H_1$ ($H_1\cdot\delta = 2$, $H_1\cdot\beta = 0$), induction gives $T_\beta^n(H_1) = H_1 + 2n^2 \delta - 2n\beta$ and exact projective degree
     $$d_n = H_1 \cdot T_\beta^n(H_1) = 4 n^2, \qquad h_{\mathrm{alg}}(T_\beta) = \lim_{n\to\infty}\frac{\ln(4n^2)}{n} = 0.$$
   - Conversely, breaking anticanonical invariance with the $(-2)$-vector $\gamma = H_1 + E_1 + E_2$ ($\gamma^2 = -2$, $\gamma\cdot\delta = 4 \neq 0$, $\gamma\cdot\alpha_8 = 3$ for $\alpha_8 = H_2 - E_1 - E_2$) yields $M_{\mathrm{hyp}} = s_\gamma \circ s_{\alpha_8} \in \mathrm{O}_{10}(J, \mathbb{Z})$ with $M_{\mathrm{hyp}}(\delta) \neq \delta$. Restricted to $\mathrm{span}\{\gamma, \alpha_8\}$, $M_{\mathrm{hyp}}$ has determinant $1$ and trace $(\gamma\cdot\alpha_8)^2 - 2 = 7$, hence eigenvalues $\frac{7 \pm 3\sqrt{5}}{2} = \varphi^{\pm 4}$ and exact projective degree $H_1\cdot M_{\mathrm{hyp}}^n(H_1) = F_{2n}^2$ ($F_{2n}$ even Fibonacci numbers), giving positive algebraic entropy $h_{\mathrm{alg}}(M_{\mathrm{hyp}}) = 4\ln\varphi \approx 1.924847 > 0$. $\square$

### Theorem `[P1b]` (Collatz Single-Branch Linearizability, $2$-Adic Ruler Conjugacy, and Prime-Affine $d$-Invariance)

1. **Single-Branch Affine Triviality (`[P]`):** Every fixed-branch Collatz step $T_{q,d,v}(x) = (qx + d)/2^v$ is an affine automorphism of $\mathbb{A}^1$ ($d_n \equiv 1$, $h_{\mathrm{alg}} = 0$, no finite singularities). For every $d \neq 0$, the dilation $\psi_d(x) = dx$ satisfies $T_{q,d,v} \circ \psi_d = \psi_d \circ T_{q,1,v}$, making all single-branch rational dynamics strictly $d$-conjugate.
2. **$2$-Adic Mod-$2^k$ Parity-Word Bijection & $5$-Map Forced QRT/$dP$ Conjugacy (`[P]`):** For any odd integers $q, d$ and any $k \ge 1$, the map $T_{q,d}(x) = x/2$ ($x$ even), $(qx+d)/2$ ($x$ odd) satisfies $T_{q,d}(x + 2^m) \equiv T_{q,d}(x) + 2^{m-1} \pmod{2^m}$ for all $m \ge 1$. By induction on $k$, the $k$-step parity-vector map $\Phi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$, $x \mapsto (T_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$, is a bijection. Consequently, for any two odd pairs $(q_1, d_1), (q_2, d_2)$, the map $(\Phi_{q_2,d_2}^{(k)})^{-1} \circ \Phi_{q_1,d_1}^{(k)}$ is an exact bijection on $\mathbb{Z}/2^k\mathbb{Z}$ intertwining every non-autonomous QRT or $dP_{\mathrm{I}}$ recursion driven by the parity sequence $a_n = 1 + b_n \in \{1,2\}$.
3. **Prime-Affine Semigroup $d$-Invariance & Abelian Collapse (`[P]`):** For any odd prime $p \nmid 2q$, let $A(x) = 2^{-1} x$ and $B_{q,d}(x) = 2^{-1}(qx + d)$ generate $\mathcal{S}_p^{(q,d)} \le \mathrm{Aff}(\mathbb{F}_p)$. Whenever $p \nmid d$, conjugation by $\psi_d(x) = d x \pmod p$ satisfies $\psi_d \circ A = A \circ \psi_d$ and $\psi_d \circ B_{q,1} = B_{q,d} \circ \psi_d$, yielding exact isomorphism $\mathcal{S}_p^{(q,d)} \cong \mathcal{S}_p^{(q,1)}$ and identical unit-ratio differences $(x_{n+1} - x_n)(x_1 - x_0)^{-1} \pmod p$ (hence identical induced QRT orbits across all $d \not\equiv 0 \pmod p$). Conversely, when $p \mid d$, $B_{q,p}(x) \equiv 2^{-1} q x$ is purely linear and commutes with $A$, collapsing $\mathcal{S}_p^{(q,p)}$ to an Abelian multiplicative subgroup of $\mathbb{F}_p^\times$ of order dividing $p - 1$. $\square$

### Instrument 1 Exact Verification Summary (`inst1_dpainleve_qrt.c`, `[C]`)

All self-tests executed in `1.092 s` with **`0` errors**:

| Verification Module | Exact Result (`[C]`) | Errors |
|---|---|---|
| McMillan QRT ($\mathbb{R}$, $N = 10{,}000$) | $K_0 = -0.0625$, $\max|K_n - K_0| = 2.43 \times 10^{-16}$, involution err $= 0$ | `0` |
| McMillan QRT ($\mathbb{F}_p$, $p = 10^9+7$, $N = 10{,}000$) | $K_0 = 4182$, exact modular conservation across $10{,}000$ steps | `0` |
| Lyness $a = 1$ Period-5 ($\mathbb{Q}$ & $\mathbb{F}_p$) | Exact $x_5 = x_0, x_6 = x_1$ on $5$ generic $\mathbb{Q}$ seeds and $100$ $\mathbb{F}_p$ seeds | `0` |
| Lyness $a \in \{2, 3, 5\}$ ($\mathbb{R}$ & $\mathbb{F}_p$, $N = 10{,}000$) | $\max$ rel. err of $I_a$ on $\mathbb{R} \le 1.88 \times 10^{-15}$; `0` $\mathbb{F}_p$ errs; non-p5 verified | `0` |
| Singularity confinement over $\mathbb{F}_p(t)$ | $dP_{\mathrm{I}}$ linear: $[0,1,-1,-1,1,0]$ confined + memory; quad: pole at $x_4$ | `0` |
| Singularity confinement over $\mathbb{F}_p(t)$ | $dP_{\mathrm{II}}$ linear: $\{+1,\infty,-1\}$ confined + memory; quad: pole at $x_3$ | `0` |
| Hietarinta–Viallet over $\mathbb{F}_p(t)$ | $[0,1,-2,-2,1,0]$, exact $x_4(0) = c = 19$ (confined yet chaotic) | `0` |
| Affine $E_8^{(1)}$ on $\mathrm{Pic}(\mathrm{Bl}_8(\mathbb{P}^1\times\mathbb{P}^1))$ | 9 simple roots: $\alpha_i^2 = -2$, $\alpha_i\cdot(-K_X)=0$, Kac sum $= -K_X$ | `0` |
| Sakai $T_\beta$ vs Hyperbolic $M_{\mathrm{hyp}}$ | $T_\beta$: $(T-I)^3 = 0$, $d_n = 4n^2$ ($h_{\mathrm{alg}} = 0$); $M_{\mathrm{hyp}}$: $d_n = F_{2n}^2$, $d_{14}/d_{13} = \varphi^4$ (err $1.59\times 10^{-10}$) | `0` |
| $2$-adic mod-$2^k$ ($k = 3..7$, $5$ maps) | Bijection errs $= 0$, $\mathbb{F}_p$ forced Lyness/$dP_{\mathrm{I}}$ diffs $= 0$, $\max \mathbb{R}$ diff $= 0.000$ | `0` |
| Prime-affine $\mathcal{S}_p^{(q,d)}$ ($10$ primes $p \in [11,43]$) | `3x+1 == 3x-1 == 3x+5` (`0` diffs); `3x+p` Abelian collapse `10/10`; `5x+1, 7x+1` differ `10/10` | `0` |

**Exact Two-Prime Bellon–Viallet Degree Sequences (`p_1 = 10^9+7`, `p_2 = 10^9+9`, 100% agreement `[C]`):**

| Map | Exact Coprime Projective Degree Sequence $d_n$ | Exact Law & Algebraic Entropy $h_{\mathrm{alg}}$ |
|---|---|---|
| Collatz affine $(3x+1)/2$ | `0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1` | $d_n \equiv 1$ ($n \ge 1$), $h_{\mathrm{alg}} = 0$ |
| Lyness QRT ($a = 1$) | `0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1` | Period $5$, $h_{\mathrm{alg}} = 0$ |
| Lyness QRT ($a = 2$) | `0, 1, 1, 1, 2, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 18` | $d_n - d_{n-3} - d_{n-5} + d_{n-8} \equiv 2$ ($n\ge 8$), $d_n \sim n^2/15$, $h_{\mathrm{alg}} = 0$ |
| Integrable $dP_{\mathrm{I}}$ | `0, 1, 2, 3, 6, 9, 12, 17, 22, 27, 34, 41, 48, 57, 66, 75, 86` | $\Delta^2 d_n$ period-$3$, $d_n \sim n^2/3$, $h_{\mathrm{alg}} = 0$ |
| Integrable $dP_{\mathrm{II}}$ | `0, 1, 2, 5, 8, 13, 18, 25, 32, 41, 50, 61, 72, 85, 98, 113, 128` | $\Delta^2 d_n$ period-$2$, $d_n = \lceil n^2/2 \rceil$, $h_{\mathrm{alg}} = 0$ |
| Hietarinta–Viallet ($a=11$) | `0, 1, 3, 8, 23, 61, 160, 421, 1103, 2888` | $d_n - 3d_{n-1} + d_{n-2} = 2\cdot\mathbf{1}[n\equiv 1\;(3)]$, $d_9/d_8 = 2.6183 \to \varphi^2$, $h_{\mathrm{alg}} = 2\ln\varphi \approx 0.9624$ |
| Non-confining quad $dP_{\mathrm{I}}$ | `0, 1, 2, 3, 6, 10, 16, 27, 44, 71, 116, 188, 304` | $d_{12}/d_{11} = 1.6170 \to \varphi$, $h_{\mathrm{alg}} = \ln\varphi \approx 0.4812$ |

---

## Section 2: 512-Bit Bulk Non-Autonomous QRT Dynamics & Sturmian Resonance (`[P2]`)

### Theorem `[P2]` (Area-Preserving Log-Lyness Dynamics, Exact $\mathbb{F}_2[t]$ Period-5 Collapse, and Bulk $d$-Blindness)

Consider the non-autonomous multiplicative Lyness / $q$-QRT map $y_{n+1} = (a_n + y_n)/y_{n-1}$ ($y_0 = y_1 = 1$, $a_n \ge 1$) in logarithmic coordinates $u_n = \ln y_n$, so $u_{n+1} = \ln(a_n + e^{u_n}) - u_{n-1}$.

1. **Exact Symplectic Structure (`[P]`):** At every step $n$, the differential $DF_n(u_{n-1}, u_n) = \begin{pmatrix} 0 & 1 \\ -1 & \frac{y_n}{a_n + y_n} \end{pmatrix}$ lies in $\mathrm{SL}_2(\mathbb{R})$ ($\det DF_n \equiv 1$ identically).
2. **Exact $\mathbb{F}_2[t]$ Period-5 Collapse (`[P]`):** For polynomial Collatz $P \mapsto ((t+1)P + 1)/t^{v_t((t+1)P+1)}$ over $\mathbb{F}_2[t]$, there are no binary carries, so $\deg((t+1)P + 1) - \deg(P) = 1$ identically; hence the MSB-carry forcing satisfies $c_n \equiv 1$ for all $n \ge 0$. The orbit collapses identically onto the $5$-cycle $(1, 1, 2, 3, 2, 1, 1, \dots)$, with exact period-$5$ defect $P_5^{(c)} \equiv 0$, exact QRT elliptic-integral drift $\Delta I^{(c)} \equiv 0$ ($I_1(y_n, y_{n+1}) \equiv 12$), and by Theorem `[P1a]` ($\Psi_1^5 \equiv \mathrm{id}$) exact $5k$-step monodromy
   $$J_{5k} = D(\Psi_1^{5k})(0,0) = I_2 \quad \forall k \ge 1, \qquad J_{48} = M(3/4)M(2/3)M(1/2) = \begin{pmatrix} -2/3 & -2/3 \\ 1/2 & -1 \end{pmatrix},$$
   yielding the exact zero-variance constant $\lambda_{\mathrm{Lyn}, 48}^{(c)} = \frac{1}{48}\ln\!\left(\frac{\|J_{48}\|_F}{\sqrt{2}}\right) = \frac{1}{48}\ln\sqrt{\frac{77}{72}} \approx 0.0006992$.
3. **Sturmian $2:1$ Parametric Resonance & Bulk $d$-Blindness (`[P]`, `[H]`):** On $512$-bit odd integers, $x_{n+1} = (3x_n + d)/2^{v_n}$ satisfies $\log_2 x_{n+1} \equiv \log_2 x_n + \log_2 3 + O(|d|\cdot 2^{-510}) \pmod 1$. Thus for every fixed $|d| \ll 2^{500}$, the MSB-carry sequence $c_n = \lfloor\log_2(3x_n+d)\rfloor - \lfloor\log_2 x_n\rfloor \in \{1, 2\}$ is an exact Sturmian rotation word of slope $\alpha_3 = \log_2 3 - 1 \approx 0.5849625 \in (1/2, 2/3)$ forbidding `11` and `222`, independent of $d$ up to $O(|d|\cdot 2^{-510})$ probability of hitting a boundary. Because the autonomous Lyness oscillator at mean forcing $\bar{a} = \log_2 3$ has natural elliptic frequency $\nu_{\mathrm{Lyn}}(\log_2 3) = \frac{1}{2\pi}\arccos\!\left(\frac{y^*(\log_2 3)}{2(\log_2 3 + y^*(\log_2 3))}\right) = 0.20655$ (where $y^*(a) = \frac{1+\sqrt{1+4a}}{2}$), its $2:1$ parametric pumping frequency $2\nu_{\mathrm{Lyn}}(\log_2 3) = 0.4131$ lies within $0.002$ of the Sturmian forcing frequency $1 - \alpha_3 = 2 - \log_2 3 = 0.41504$, driving coherent hyperbolic instability across all `3x+d` maps identically. $\square$

### Instrument 2 Numerical Verification (`inst2_bulk_dpainleve.c`, `[C]`)

Executed across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 48$) in `0.074 s` with **`0` errors**, `0` 1024-bit overflows, $\max|\det DF_n - 1| = 4.66 \times 10^{-15}$, `0` forbidden Sturmian patterns (`11`, `222`) across all `576,000` steps of the six `3x+d` maps, and exact $\mathbb{F}_2[t]$ self-audit: $\max\|J_{45} - I_2\|_F = 4.44 \times 10^{-16}$, $\max\|J_{48} - J_{\mathrm{ref}}\|_F = 4.00 \times 10^{-16}$, $\max \Delta I = 0$, $\max P_5 = 0$.

| Ensemble | $\bar{v}$ | `A1`: $\lambda_{\mathrm{Lyn}}^{(v)}$ | `A2`: $\Delta I^{(v)}$ | $\bar{c}$ | `B1`: $\lambda_{\mathrm{Lyn}}^{(c)}$ | `B2`: $\Delta I^{(c)}$ | `B4`: $P_5^{(c)}$ | `#11` | `#222` | $\max|Z|$ vs `3x+1` |
|---|---|---|---|---|---|---|---|---|---|---|
| `3x+1` | `1.9933` | `0.005797` | `4.2575` | `1.5849` | `0.016599` | `1.1020` | `0.186723` | `0` | `0` | *(ref)* |
| `3x-1` | `2.0034` | `0.005625` | `4.5113` | `1.5853` | `0.016732` | `1.0922` | `0.185275` | `0` | `0` | `1.20` |
| `3x+5` | `2.0042` | `0.005789` | `4.8881` | `1.5850` | `0.016933` | `1.0713` | `0.182286` | `0` | `0` | `2.23` |
| `3x-5` | `2.0037` | `0.005566` | `4.1987` | `1.5851` | `0.016775` | `1.1026` | `0.184728` | `0` | `0` | `1.57` |
| `3x+7` | `2.0010` | `0.005575` | `4.4317` | `1.5851` | `0.016728` | `1.0921` | `0.185053` | `0` | `0` | `1.54` |
| `3x+11` | `1.9935` | `0.005623` | `4.3005` | `1.5850` | `0.016945` | `1.0624` | `0.181506` | `0` | `0` | `2.64` |
| `5x+1` | `2.0025` | `0.005662` | `4.5863` | `2.3223` | `0.001307` | `0.4386` | `0.239298` | `0` | `3144` | **`120.97`** |
| `7x+1` | `1.9955` | `0.005676` | `4.5714` | `2.8074` | `0.003330` | `0.4045` | `0.297965` | `0` | `0` | **`100.21`** |
| `F_2[t]` | `2.0109` | `0.005719` | `4.4392` | `1.0000` | `0.000699` | `0.0000` | `0.000000` | `94000` | `0` | **`132.69`** |
| `SyncVM3(0.25)` | `2.0043` | `0.004174` | `3.6493` | `1.5855` | `0.002017` | `0.6725` | `0.237316` | `21889` | `25534` | **`110.15`** |
| `Geom(1/2)` | `2.0021` | `0.005866` | `4.1539` | `1.4989` | `0.002944` | `0.7004` | `0.229462` | `23570` | `11316` | **`98.99`** |
| `IID-Carry(a3)` | `2.0061` | `0.005353` | `5.3359` | `1.5829` | `0.002676` | `0.6835` | `0.234805` | `16359` | `18164` | **`101.93`** |

**Diagnostic Conclusion (`[C]`, `[R]`):** Every non-`3x+d` control is separated from `3x+1` by **$98.99\sigma$ to $132.69\sigma$**, and even marginal-matched `IID-Carry(a3)` is separated at **$-101.93\sigma$** by the Sturmian $2:1$ Arnold-tongue resonance; yet all five `3x+d` siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) remain statistically indistinguishable from `3x+1` ($\max|Z| = 2.642 < 3.0$). High-altitude non-autonomous QRT dynamics are strictly $d$-blind.

---

## Section 3: All-413 Primitive Cycle Periodic $dP$/QRT Monodromy Atlas (`[P3]`)

### Theorem `[P3]` (Periodic Discrete Painlevé Variational Existence, Strict Hyperbolicity, Hill's Formula, and Cyclic-Shift Invariance)

Given any periodic valuation word $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{>0}^L$ ($L \ge 5$, indices modulo $L$), define the periodic discrete Painlevé variational action
$$\mathcal{E}_{\mathbf{v}}(\mathbf{u}) = \sum_{n=0}^{L-1} \left[\frac{1}{2}(u_{n+1} - u_n)^2 + \cosh(u_n) - \ln(v_n)\,u_n\right].$$

1. **Unconditional Existence & Uniqueness (`[P]`):** The Hessian $H(\mathbf{u}) = (-\Delta_L) + \mathrm{diag}(\cosh u_0, \dots, \cosh u_{L-1})$ satisfies $H(\mathbf{u}) \succeq I_L \succ 0$ everywhere on $\mathbb{R}^L$ (since $-\Delta_L \succeq 0$ and $\cosh u_n \ge 1$). Thus $\mathcal{E}_{\mathbf{v}}$ is $1$-strongly convex and coercive, admitting a **unique global minimizer $\mathbf{u}^*(\mathbf{v}) \in \mathbb{R}^L$** solving the periodic symplectic Euler–Lagrange map $u_{n+1}^* + u_{n-1}^* = 2 u_n^* + \sinh(u_n^*) - \ln(v_n)$.
2. **Strict Hyperbolicity & Exact Hill's Determinant Formula (`[P]`):** The linearized step Jacobian $DF_n = \begin{pmatrix} 0 & 1 \\ -1 & d_n \end{pmatrix}$ ($d_n = 2 + \cosh u_n^* \ge 3$) belongs to $\mathrm{SL}_2(\mathbb{R})$ and maps the open cone $\mathcal{C} = \{y > x > 0\}$ strictly into $\{y > 2x > 0\}$ while expanding $y$ by $> 2$ per step. Hence the periodic $L$-step monodromy $M_{\mathrm{cyc}}(\mathbf{v}) = DF_{L-1}\cdots DF_0 \in \mathrm{SL}_2(\mathbb{R})$ is unconditionally strictly hyperbolic with $\mathrm{tr}(M_{\mathrm{cyc}}) > 2^L + 2^{-L} > 2$ and satisfies Hill's exact periodic Sturm–Liouville identity
   $$\det\bigl(H(\mathbf{u}^*)\bigr) = \mathrm{tr}\bigl(M_{\mathrm{cyc}}(\mathbf{v})\bigr) - 2.$$
3. **Exact Cyclic-Rotation Invariance (`[P]`):** Under any cyclic shift $R_s \mathbf{v}$ ($s \in \mathbb{Z}/L\mathbb{Z}$), uniqueness gives $\mathbf{u}^*(R_s\mathbf{v}) = R_s \mathbf{u}^*(\mathbf{v})$, $H(R_s\mathbf{v}) = P_s H(\mathbf{v}) P_s^T$, and $M_{\mathrm{cyc}}(R_s\mathbf{v}) = C_s M_{\mathrm{cyc}}(\mathbf{v}) C_s^{-1}$ in $\mathrm{SL}_2(\mathbb{R})$. Therefore the four variational invariants `O1` ($\mathcal{E}_{\mathbf{v}}(\mathbf{u}^*)/L$), `O2` ($\frac{1}{L}\sum(u_{n+1}^* - u_n^*)^2$), `O3` ($\frac{1}{L}\ln\det H(\mathbf{u}^*)$), and `O4` ($\frac{1}{L}\mathrm{tr}(H(\mathbf{u}^*)^{-1})$), together with the four cyclic-shift-averaged $2L$-step area-preserving QRT invariants `O5` ($\overline{\lambda}_{\mathrm{Lyn}}$), `O6` ($\overline{\Delta I}_{\mathrm{QRT}}$), `O7` ($\overline{P}_5$), and `O8` ($\overline{\lambda}_{\mathrm{McM}}$ for $G_n(x,y) = (y,\, -x + \frac{2 v_n y}{1 + y^2})$), are **100% invariant under all cyclic shifts** without canonicalization. $\square$

### Instrument 3 Self-Audits & Full 128-Cell Stouffer $Z$ Atlas (`inst3_cycle_dpainleve.c`, `[C]`)

Executed in `6.027 s` (`N_null = 150` draws per cycle for each null = `123,900` total null evaluations) with **`0` errors**:
- **Census Audit:** Exact `413` primitive cycles ($L \ge 5$, $x_{\min} \le 200{,}000$), `0` negative-$d$ `3x+d` StratA cycles, `6,017` non-trivial cyclic shifts, `0` Syracuse closure errors.
- **Solver & Exact Identity Audits:** $\max \|\nabla\mathcal{E}_{\mathbf{v}}(\mathbf{u}^*)\|_\infty = 9.77 \times 10^{-15}$ (real cycles) and $9.99 \times 10^{-15}$ (all `123,900` null draws); exact Hill's formula error $\max|\ln\det H - \ln(\mathrm{tr} M_{\mathrm{cyc}} - 2)| = 4.26 \times 10^{-14}$; exact symplectic determinant errors $\max \mathrm{err}_{\mathrm{mon}} = 4.45 \times 10^{-17}$, $\max \mathrm{err}_{\mathrm{McM}} = 0.00$.
- **Cyclic-Rotation Invariance Audit:** Across **all `6,017` non-trivial cyclic shifts**, $\max$ relative discrepancy $= 8.05 \times 10^{-16}$, **`rot_errs = 0`**.
- **Arrangement Sensitivity & Sorted-Multiset Positive Control:** **`8/8`** observables arrangement-sensitive; replacing every cycle by its sorted multiset $\mathbf{v}^\uparrow$ produces massive Stouffer $Z$-scores vs $\mathcal{P}(\mathbf{v})$:
  `O1 = -61.6`, `O2 = -43.5`, `O3 = +67.0`, `O4 = -64.5`, `O5 = -17.1`, `O6 = -7.3`, `O7 = -20.9`, `O8 = -22.5` (**$\max|Z_{\mathrm{pos}}| = 67.02$**).

#### Table 3A: Stouffer $Z$-Score Matrix vs Permutation Null $\mathcal{P}(\mathbf{v})$ (`64` disjoint cells + pooled `3x+d ALL StratB`)

| Stratum | $n$ | `O1:dP_Act` | `O2:dP_Grd` | `O3:FloqLm` | `O4:TrHinv` | `O5:LynLam` | `O6:QRT_dI` | `O7:Lyn_P5` | `O8:McMLam` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d (d>0) StratA` | `92` | `-0.96` | `-1.50` | `+1.19` | `-1.28` | `-1.33` | `-0.72` | `+0.19` | `+0.07` |
| `3x+d (d>0) StratB` | `41` | `+1.05` | `+1.19` | `-1.17` | `+1.12` | `-0.72` | `+1.04` | `+0.29` | `+0.88` |
| `3x+d (d<0) StratB` | `79` | `+0.44` | `-0.58` | `-0.34` | `+0.36` | `+0.70` | `-1.51` | `-1.23` | `-1.23` |
| `5x+d (d>0) StratA` | `34` | `+0.08` | `+0.65` | `-0.15` | `-0.02` | `-1.20` | `-1.49` | `-1.11` | `+0.76` |
| `5x+d (d>0) StratB` | `74` | `-0.88` | `+0.37` | `+1.09` | `-1.24` | `-0.95` | `+0.57` | `+0.90` | `+0.06` |
| `5x+d (d<0) ALL` | `31` | `-1.61` | `-2.30` | `+1.73` | `-1.37` | `+0.34` | `-0.74` | `+0.29` | `+0.49` |
| `7x+d (d>0) ALL` | `16` | `-1.00` | `-1.45` | `+1.20` | `-1.19` | `+0.73` | `+0.68` | `+0.28` | `-0.21` |
| `7x+d (d<0) ALL` | `46` | `-1.39` | `+0.07` | `+1.39` | `-0.71` | `-0.21` | `+0.12` | `+0.49` | `-0.66` |
| *`3x+d ALL StratB` (pooled)* | *`120`* | *`+0.97`* | *`+0.22`* | *`-0.96`* | *`+0.95`* | *`+0.15`* | *`-0.61`* | *`-0.83`* | *`-0.49`* |

#### Table 3B: Stouffer $Z$-Score Matrix vs Uniform Composition Null $\mathcal{G}(L, S)$ (`64` disjoint cells + pooled `3x+d ALL StratB`)

| Stratum | $n$ | `O1:dP_Act` | `O2:dP_Grd` | `O3:FloqLm` | `O4:TrHinv` | `O5:LynLam` | `O6:QRT_dI` | `O7:Lyn_P5` | `O8:McMLam` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d (d>0) StratA` | `92` | `+0.21` | `+0.13` | `-0.38` | `+0.47` | `-1.05` | `-0.29` | `+0.24` | `-0.22` |
| `3x+d (d>0) StratB` | `41` | `+1.80` | `+1.14` | `-1.78` | `+1.72` | `+0.08` | `+0.95` | `+0.41` | `+1.07` |
| `3x+d (d<0) StratB` | `79` | `+0.38` | `-0.50` | `-0.08` | `+0.04` | `+0.75` | `-1.04` | `-1.11` | `-1.16` |
| `5x+d (d>0) StratA` | `34` | `+1.97` | `+1.99` | `-2.00` | `+1.93` | `-1.13` | `+0.59` | `+0.62` | `+1.06` |
| `5x+d (d>0) StratB` | `74` | `-1.41` | `-0.84` | `+1.27` | `-1.23` | `-1.68` | `-0.78` | `+0.08` | `-0.27` |
| `5x+d (d<0) ALL` | `31` | `-0.02` | `-0.51` | `-0.18` | `+0.41` | `+0.99` | `-0.34` | `+0.02` | `+0.82` |
| `7x+d (d>0) ALL` | `16` | `-0.64` | `-0.39` | `+0.43` | `-0.32` | `+0.10` | `+0.29` | `+0.19` | `+0.21` |
| `7x+d (d<0) ALL` | `46` | `-2.25` | `-1.69` | `+1.97` | `-1.85` | `-1.41` | `-1.20` | `-0.23` | `-1.89` |
| *`3x+d ALL StratB` (pooled)* | *`120`* | *`+1.36`* | *`+0.26`* | *`-1.11`* | *`+1.04`* | *`+0.66`* | *`-0.28`* | *`-0.67`* | *`-0.32`* |

**128-Cell Global Audit (`[C]`):** $\max|Z|_{\mathcal{P}} = 2.304$, $\max|Z|_{\mathcal{G}} = 2.253$, pooled `3x+d ALL StratB` $\max|Z| = 0.970$ ($\mathcal{P}$) / $1.361$ ($\mathcal{G}$). **Cells exceeding `3.574`: `0/128`. Cells exceeding `3.950`: `0/128`.**

---

## Section 4: Structural Synthesis & Elimination Diagnosis (`[R]`)

Continent `C456` (Discrete Painlevé equations, QRT biquadratic birational maps, singularity confinement, algebraic entropy, and Sakai Picard-lattice Cremona geometry) is **rigorously eliminated as a Collatz-specific cycle or divergence obstruction** across all four testing regimes:

1. **Rational/Birational Regime (`[P1a]`, `[P1b]`):** Single-branch Collatz maps sit at the trivial degree-$1$ floor ($d_n \equiv 1$, $h_{\mathrm{alg}} = 0$) below quadratic Sakai/QRT integrability ($d_n \sim c n^2$) and far from hyperbolic Cremona chaos ($h_{\mathrm{alg}} > 0$). All nontrivial Collatz dynamics arise purely from piecewise $2$-adic branching, whose finite-modulus parity-word and prime-affine reductions are strictly $d$-conjugate (`0` discrepancies).
2. **High-Altitude Bulk Regime (`[P2]`):** Non-autonomous QRT/Lyness maps are acutely sensitive to the Sturmian MSB-carry crystal of `3x+d` (discovering a sharp $2:1$ Mathieu parametric Arnold-tongue resonance at $2 - \log_2 3 = 0.4150 \approx 2\nu_{\mathrm{Lyn}}(\log_2 3) = 0.4131$, separating all non-`3x+d` controls by $99\sigma$–$133\sigma$), yet this mechanism depends solely on the multiplier $q = 3$ and is **100% blind to the additive shift $d$** ($\max|Z| = 2.642$).
3. **Real Primitive Cycle Regime (`[P3]`):** Despite $+67.02\sigma$ detection power on arranged multisets and machine-precision cyclic-rotation invariance (`rot_errs = 0` across `6,017` shifts), every real primitive cycle across `3x+d`, `5x+d`, and `7x+d` is statistically indistinguishable from random permutations $\mathcal{P}(\mathbf{v})$ and random compositions $\mathcal{G}(L, S)$ under periodic discrete Painlevé variational actions, $\mathrm{SL}_2(\mathbb{R})$ Floquet monodromy, linearized Green traces, and area-preserving Lyness/McMillan QRT dynamics (`0/128` Bonferroni hits).

### Reproducibility Manifest (`[C]`)
- **Harness files:** `inst1_dpainleve_qrt.c`, `inst2_bulk_dpainleve.c`, `inst3_cycle_dpainleve.c`, `replay.sh`.
- **Compilation & safety:** `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, per-binary `ulimit -v 240000` and `timeout 12s`.
- **Verified wall times (`replay.sh`):** Instrument 1 `1.092 s`, Instrument 2 `0.074 s`, Instrument 3 `6.027 s`; total compile + execution wall time `8.313 s`, exit code `0`, `0` self-test errors.
