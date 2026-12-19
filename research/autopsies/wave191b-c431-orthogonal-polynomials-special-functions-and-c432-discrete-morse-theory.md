# Wave 191B Autopsy & Candidate Dossier #182 — Continents C431 & C432 (Elimination Filter Tests 458 & 459)

- **Status:** Both continents **KILLED (`[R]`, 0 LOC Lean)** under `docs/METHODOLOGY.md` Gate-0 fast-kill control falsification; independent strict-C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`) replay verified (`C431`: `6.68 s`, `0` self-test failures; `C432`: `11.04 s`, `0` errors).
- **Part I — Continent C431 (Test 458):** Classical & Discrete Orthogonal Polynomials and Special Functions — Favard–Jacobi Matrices, Meixner / Krawtchouk / Laguerre / Legendre / Bessel Zeros, Stieltjes–Markov Interlacing & Christoffel–Darboux Kernels.
- **Part II — Continent C432 (Test 459):** Discrete Morse Theory — Forman Acyclic Gradient Matchings, Strong Morse Inequalities, Morse Complexes & Simple-Homotopy Collapsibility.

---

## Part I — Continent C431 (Test 458)

# Wave 191B-A (`C431`, Elimination Filter Test `458`): Classical & Discrete Orthogonal Polynomials and Special Functions

**Continent:** `C431` — Classical & Discrete Orthogonal Polynomials and Special Functions (Favard Three-Term Recurrences, Meixner / Krawtchouk / Laguerre–Uvarov / Legendre / Jacobi–Gegenbauer / Bessel Zeros, Stieltjes–Markov Interlacing & Christoffel–Darboux Reproducing Kernels)  
**Phase:** Fast-Kill Negative Barrier / Falsification (`0` LOC Lean; 3 self-tested pure C11 instruments)  
**Verdict:** **`[R]` REFUTED / KILLED MECHANISM** — Every classical and discrete orthogonal-polynomial, Favard–Jacobi, Christoffel–Darboux, zero-interlacing, and Bessel hard-edge invariant locks onto exact $(q, d)$-invariant or $d$-invariant algebraic structures across `3x+1` and cycling `3x+d` maps, and yields null arrangement separation (`|Z| <= 1.61` vs permutation null $\mathcal{P}(\mathbf{v})$ across all 8 observables on both `3x+d` strata) on all `387` real primitive cycles ($L \ge 5$, $|d| \le 199$).

---

## Executive Summary

| Instrument | Scope & Proven Theorems | Primary Empirical / Exact Verification | Verdict |
| :--- | :--- | :--- | :--- |
| **Inst. 1** (`inst1_meixner_krawtchouk.c`) | **`[P1a]`** Exact Collatz–Meixner($\beta=1, c=1/2$) Favard–Jacobi matrix $(b_n = 3n+1, \gamma_n = 2n^2)$, CD kernel $K_N(0,0) = 2 - 2^{1-N}$, Gauss–Meixner quadrature & finite-$M$ $(q,d)$-invariance. **`[P1b]`** Krawtchouk–Ehrenfest diagonalization on $\mathbb{Z}/2^k\mathbb{Z}$ & prime-affine Schreier $\mathcal{S}_p^{(q,d)}(4)$ Lanczos rigidity. | **`[C]`** Meixner ortho err `4.49e-16`; CD err `3.23e-15`; Gauss–Meixner deg `0..11` err `1.44e-14`; `0` interlacing violations; finite-$M$ $(q,d)$-diff `0.00e+00` ($M=4..14$); Krawtchouk Ehrenfest/eig err `<= 5.68e-14`; Schreier $d$-invariance diff `<= 4.80e-15` ($p \in [11,53]$); `p\|d == Ab_3^*` diff `0.00e+00`; QR 3-component split at $p \in \{23,47\}$. | **`[R]`** Exact $2$-adic & prime-affine $d$-invariance barrier. |
| **Inst. 2** (`inst2_lanczos_special.c`) | **`[P2]`** Exact bulk orthogonal-polynomial lock: Valuation $\to$ Meixner; Cramér–Lundberg peak excursion $\to$ Laguerre–Uvarov rank-1 mass-at-zero modification & Bessel $J_0 \to J_2$ hard-edge index shift ($\Delta\nu = +2$); Benford mantissa $\to$ shifted Legendre & Gegenbauer $\hat{\alpha} = 0$. | **`[C]`** Analytic Laguerre–Uvarov err `1.20e-12`; Legendre/Gram err `<= 1.17e-15`. Across `N = 100,000` high-altitude starts (`~5.9M` steps/map) for 6 `3x+d` maps vs `SyncVM` & `Geom(1/2)RW`: max `3x+d` spread `val_b0 = 4.64e-3`, `exc_p0 = 3.97e-3`, `exc_b0 = 8.98e-3`, `ben_g1 = 1.60e-6` (`alpha_hat = -0.00010`, `MSB_carry = 0.58499`). | **`[R]`** Zero bulk separation of `3x+1` from cycling `3x+d` or RW null. |
| **Inst. 3** (`inst3_cycle_orthopoly.c`) | **`[P3a]`** Exact minimal arrangement-sensitive Favard theorem for periodic Jacobi $H_{\mathrm{cyc}}(\mathbf{v})$ ($L \ge 5$): exact traces $\mathrm{tr}(H^{1..4})$, permutation blindness of $(b_0, \gamma_1, b_1)$, and exact affine law $\gamma_2 = \Gamma_2^{\mathrm{mult}} + \frac{4}{\sigma_v^2+2}\mathrm{Cov}_1(\mathbf{v})$. | **`[C]`** `387` primitive cycles ($L \ge 5$, $|d| \le 199$): `0` trace mismatches; perm-blind err `2.67e-14`; affine $\gamma_2$ err `1.67e-13`; rotation diff `<= 1.03e-13` across all $L$ shifts. Stouffer $Z$ vs $\mathcal{P}(\mathbf{v})$: max $|Z| = 1.61$ on `3x+d` Stratum A & B; vs $\mathcal{G}(L,S)$: max $|Z| = 2.63$ (pure multiset tail, below Bonferroni `3.40`). | **`[R]`** Zero orthogonal-polynomial arrangement barrier on cycles. |

---

## 1. Instrument 1 — Exact Meixner($\beta=1, c=1/2$) Favard–Jacobi Matrix, Krawtchouk Hypercube & Prime-Affine Schreier Rigidity

### Theorem `[P1a]` (Exact Collatz–Meixner Favard–Jacobi Theorem & Finite-$M$ Ruler-Word Perturbation)

Let $q, d \in \mathbb{Z}$ be odd integers and $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ be the odd-compressed affine map. On the $2$-adic odd integers $\mathbb{Z}_2^\times$ equipped with normalized Haar measure, the shifted valuation $K(x) = v_2(qx + d) - 1 \in \mathbb{Z}_{\ge 0}$ has weight $w_k = \mathbb{P}(K = k) = 2^{-k-1}$.

1. **Exact Meixner($\beta = 1, c = 1/2$) Orthogonality & Favard Recurrence:**
   The monic orthogonal polynomials $\{P_n(x)\}_{n \ge 0}$ of $\{w_k\}_{k \ge 0}$ are the monic Meixner polynomials $P_n(x) = (-1)^n n!\, M_n(x; \beta=1, c=1/2)$, satisfying the exact Favard three-term recurrence
   $$x P_n(x) = P_{n+1}(x) + (3n + 1) P_n(x) + 2n^2 P_{n-1}(x) \qquad (b_n = 3n + 1,\; \gamma_n = 2n^2),$$
   with squared $L^2(w)$ norms $h_n = \sum_{k=0}^\infty 2^{-k-1} P_n(k)^2 = 2^n (n!)^2$. On the unshifted valuation $V = K + 1 \in \mathbb{Z}_{\ge 1}$, $\tilde{P}_n(v) = P_n(v - 1)$ satisfies $v \tilde{P}_n(v) = \tilde{P}_{n+1}(v) + (3n + 2)\tilde{P}_n(v) + 2n^2 \tilde{P}_{n-1}(v)$.

2. **Christoffel–Darboux Kernel, Gauss–Meixner Quadrature & Stieltjes–Markov Interlacing:**
   The reproducing kernel $K_N(x, y) = \sum_{n=0}^{N-1} P_n(x) P_n(y) / h_n$ satisfies
   $$K_N(x, y) = \frac{P_N(x) P_{N-1}(y) - P_{N-1}(x) P_N(y)}{h_{N-1}(x - y)} \quad (x \neq y), \qquad K_N(0, 0) = \sum_{n=0}^{N-1} 2^{-n} = 2 - 2^{1-N}.$$
   The eigenvalues $0 < x_1^{(N)} < \dots < x_N^{(N)}$ of the $N \times N$ symmetric Jacobi matrix $J_N$ ($J_{nn} = 3n+1$, $J_{n,n+1} = (n+1)\sqrt{2}$) are the zeros of $P_N$, strictly interlace the zeros of $P_{N-1}$, and with Christoffel weights $w_i^{(N)} = (q_{0,i})^2 = 1/K_N(x_i^{(N)}, x_i^{(N)})$ integrate all polynomials of degree $\le 2N - 1$ exactly against $w_k = 2^{-k-1}$.

3. **Exact Finite-$M$ $(q, d)$-Invariance & Exponential Convergence:**
   For every integer $M \ge 2$ and every odd pair $(q, d)$, the truncated valuation $K^{(M)}(x) = \min(v_2(qx+d), M) - 1$ on odd residues $\mathbb{Z}/2^M\mathbb{Z}^\times$ has exact distribution $w_k^{(M)} = 2^{-k-1}$ ($0 \le k \le M - 2$) and $w_{M-1}^{(M)} = 2^{1-M}$, which is **100% independent of $(q, d)$**. Its $r$-th raw moment obeys $\mu_r - \mu_r^{(M)} = 2r M^{r-1} 2^{-M}(1 + O(M^{-1}))$ ($r \ge 1$), with exact first-moment defect $1 - b_0^{(M)} = 2^{1-M}$ and Favard convergence $|b_n - b_n^{(M)}| = O_n(M^{2n} 2^{-M})$, $|\gamma_n - \gamma_n^{(M)}| = O_n(M^{2n-1} 2^{-M})$.

**Proof `[P1a]`:**
Define $M_n(k)$ via the generating function $F(t; k) := (1 - 2t)^k (1 - t)^{-k-1} = \sum_{n=0}^\infty M_n(k) t^n$. Rewriting $F(t; k) = (1 - t)^{-1}(1 - \frac{t}{1-t})^k$ shows $M_n(k)$ is a degree-$n$ polynomial in $k$ with leading term $\frac{(-1)^n}{n!} k^n$ and $M_n(0) = 1$; thus $P_n(k) := (-1)^n n!\, M_n(k)$ is monic of degree $n$ with $P_n(0) = (-1)^n n!$. For sufficiently small $|s|, |t|$, let $r = \frac{(1-2s)(1-2t)}{2(1-s)(1-t)}$ ($|r| < 1$); summing the geometric series gives
$$\sum_{m, n \ge 0} \left(\sum_{k=0}^\infty 2^{-k-1} M_m(k) M_n(k)\right) s^m t^n = \frac{1}{2(1-s)(1-t)(1 - r)} = \frac{1}{2(1-s)(1-t) - (1-2s)(1-2t)} = \frac{1}{1 - 2st} = \sum_{n=0}^\infty 2^n s^n t^n.$$
Equating coefficients yields $\langle M_m, M_n \rangle_w = 2^n \delta_{mn}$, hence $h_n = \langle P_n, P_n \rangle_w = (n!)^2 2^n$ and $\gamma_n = h_n / h_{n-1} = 2n^2$. Likewise, using $\sum_{k \ge 0} k r^k = r/(1-r)^2$,
$$\sum_{m, n \ge 0} \langle k M_m, M_n \rangle_w s^m t^n = \frac{(1-2s)(1-2t)}{(1-2st)^2} = (1 - 2s - 2t + 4st)\sum_{j=0}^\infty (j+1) 2^j (st)^j.$$
Extracting the $[s^n t^n]$ coefficient gives $((n+1) 2^n + 4 n \cdot 2^{n-1}) = (3n+1) 2^n$, whence $b_n = \langle k P_n, P_n \rangle_w / h_n = 3n + 1$. Shifting $v = k + 1$ adds $+1$ to the diagonal ($b_n \mapsto 3n + 2$) and leaves $\gamma_n$ unchanged. At $x = y = 0$, $P_n(0)^2 / h_n = (n!)^2 / (2^n (n!)^2) = 2^{-n}$, giving $K_N(0,0) = 2 - 2^{1-N}$. Christoffel–Darboux, Golub–Welsch quadrature exactness up to degree $2N-1$, and strict Stieltjes–Markov interlacing follow immediately from Favard's theorem for positive-definite measures supported on $[0, \infty)$.

For finite $M \ge 2$ and odd $(q, d)$, $\gcd(q, 2^M) = 1$, so $x \mapsto qx + d \pmod{2^M}$ is a bijection from the $2^{M-1}$ odd residues onto the $2^{M-1}$ even residues of $\mathbb{Z}/2^M\mathbb{Z}$. Exactly $2^{M-2-k}$ even residues have $v_2 = k+1$ for $0 \le k \le M-2$, and the unique residue $0 \pmod{2^M}$ has $v_2 \ge M$, giving $w_k^{(M)}$ independent of $(q, d)$. Thus
$$\mu_r - \mu_r^{(M)} = \sum_{k=M}^\infty \big(k^r - (M-1)^r\big) 2^{-k-1} = 2^{-M} \sum_{j=0}^\infty \big((M+j)^r - (M-1)^r\big) 2^{-j-1}.$$
For $r = 1$, $\sum_{j=0}^\infty (j+1) 2^{-j-1} = 2$, yielding $1 - b_0^{(M)} = 2^{1-M}$ identically. For general $r$, $(M+j)^r - (M-1)^r = r M^{r-1}(j+1) + O(M^{r-2})$, giving $\mu_r - \mu_r^{(M)} = 2r M^{r-1} 2^{-M}(1 + O(M^{-1}))$. Since $\gamma_n$ and $b_n$ are smooth rational functions of moments up to orders $2n$ and $2n+1$ respectively (with strictly positive Hankel denominators $\Delta_n = \prod_{j=0}^n h_j > 0$), first-order perturbation yields $|\gamma_n - \gamma_n^{(M)}| = O_n(M^{2n-1} 2^{-M})$ and $|b_n - b_n^{(M)}| = O_n(M^{2n} 2^{-M})$. $\blacksquare$

### Theorem `[P1b]` (Exact Krawtchouk Hypercube Ehrenfest Diagonalization & Prime-Affine Schreier Lanczos $d$-Invariance)

1. **Krawtchouk Hypercube Parity-Vector Rigidity:**
   Let $C_{q,d}(x) = x/2$ (even $x$) or $(qx+d)/2$ (odd $x$) on $\mathbb{Z}_2$, and let $\Pi_k^{(q,d)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ be the $k$-bit Terras parity-vector bijection. For any odd $q, d_1, d_2$, let $u = d_2 d_1^{-1} \in (\mathbb{Z}/2^{k+1}\mathbb{Z})^\times$. Then $\Pi_k^{(q, d_2)}(ux) = \Pi_k^{(q, d_1)}(x)$ bit-for-bit. Consequently, for every odd $(q, d)$:
   - the Hamming weight $w_H(\Pi_k^{(q,d)}(x))$ and affine pushforward $w_H((qx+d) \bmod 2^k)$ are exact $\mathrm{Bin}(k, 1/2)$ (Krawtchouk coefficients $c_0 = 1$, $c_n = 0$ for $1 \le n \le k$);
   - the one-step parity-vector Hamming-weight transition matrix $P_k^{(q,d)}$ on $\{0, \dots, k\}$ over uniform $x \in \mathbb{Z}/2^{k+1}\mathbb{Z}$ is **100% $(q, d)$-invariant** and equals the exact **lazy Ehrenfest urn** $E_k$ ($E_{w,w+1} = \frac{k-w}{2k}$, $E_{w,w} = \frac{1}{2}$, $E_{w,w-1} = \frac{w}{2k}$), whose exact eigenfunctions are the binary Krawtchouk orthogonal polynomials $K_n(w; 1/2, k) = \sum_{j=0}^n (-1)^j \binom{w}{j}\binom{k-w}{n-j}$ with eigenvalues $\lambda_n = 1 - n/k$ ($n = 0, \dots, k$).

2. **Prime-Affine Schreier Chebyshev/Lanczos $d$-Invariance & $p \mid d$ Abelian Collapse:**
   For an odd prime $p \nmid q$, let $\mathcal{S}_p^{(q,d)}(4) = \frac{1}{4}(G_0 + G_0^\top + G_1 + G_1^\top)$ on $\ell^2(\mathbb{Z}/p\mathbb{Z})$ be the symmetrized 4-regular Schreier operator of $g_0(x) = 2^{-1} x \bmod p$ and $g_1(x) = 2^{-1}(qx + d) \bmod p$.
   - For all $d_1, d_2$ with $p \nmid d_1 d_2$, the unitary dilation $(U_u f)(x) = f(ux \bmod p)$ with $u = d_2 d_1^{-1} \bmod p$ satisfies $U_u \mathcal{S}_p^{(q, d_2)}(4) U_u^{-1} = \mathcal{S}_p^{(q, d_1)}(4)$ and $U_u e_0 = e_0$. Therefore the entire spectrum, all Chebyshev moments $\frac{1}{p}\mathrm{tr}(T_n(\mathcal{S}))$, both global and local-$e_0$ Lanczos tridiagonal matrices, and the Christoffel–Darboux kernel are **100% $d$-invariant** (in particular `3x+1 == 3x-1 == 3x+5` for all primes $p \ge 7$).
   - Whenever $p \mid d$, $\mathcal{S}_p^{(q,d)}(4)$ collapses identically to the Abelian multiplicative control $\mathrm{Ab}_q^*$ ($d \equiv 0 \pmod p$): $\{0\}$ decouples as an isolated fixed point ($\lambda = 1$), $g_0, g_1$ commute on $(\mathbb{Z}/p\mathbb{Z})^\times$, so the spectral gap vanishes ($\mathrm{mult}(1) \ge 2$). Whenever both $2$ and $q$ are quadratic residues modulo $p$ (for $q = 3$ in $[11, 53]$, precisely $p \in \{23, 47\}$), $\langle 2, 2^{-1}q \rangle \subseteq \mathrm{QR}_p$ splits $(\mathbb{Z}/p\mathbb{Z})^\times$ into at least two cosets, forcing $\mathrm{mult}(1) \ge 3$.

**Proof `[P1b]`:**
(1) Since $u$ is odd, $ux \equiv x \pmod 2$, and in $\mathbb{Z}_2$ both branches satisfy $C_{q, d_2}(ux) = u\, C_{q, d_1}(x)$ (since $(q(ux) + u d_1)/2 = u(qx + d_1)/2$). Induction on $j = 0, \dots, k$ yields $\Pi_{k+1}^{(q, d_2)}(ux) = \Pi_{k+1}^{(q, d_1)}(x)$. Since $\Pi_{k+1}^{(q,d)}$ is a bijection $\mathbb{Z}/2^{k+1}\mathbb{Z} \to \{0,1\}^{k+1}$, the parity-vector shift maps a uniform word $(b_0, \dots, b_{k-1})$ of Hamming weight $w$ to $(b_1, \dots, b_{k-1}, b_k)$ with $\mathbb{P}(b_0 = 1 \mid w) = w/k$ and independent uniform $b_k \in \{0, 1\}$, yielding transition probabilities $\frac{k-w}{2k}$ ($+1$), $\frac{1}{2}$ ($0$), and $\frac{w}{2k}$ ($-1$) — precisely $E_k$. Dividing the classical Krawtchouk difference equation $(k-w)K_n(w+1) - k K_n(w) + w K_n(w-1) = -2n K_n(w)$ by $2k$ and adding $K_n(w)$ yields $(E_k K_n)(w) = (1 - n/k) K_n(w)$.  
(2) Direct check gives $g_0^{(d_2)}(ux) = u g_0^{(d_1)}(x)$ and $g_1^{(d_2)}(ux) = 2^{-1}(qux + ud_1) = u g_1^{(d_1)}(x) \pmod p$, hence $U_u \mathcal{S}_p^{(q, d_2)}(4) U_u^{-1} = \mathcal{S}_p^{(q, d_1)}(4)$; since $u \cdot 0 \equiv 0$, $U_u e_0 = e_0$, preserving the local Krylov subspace $\mathrm{span}\{\mathcal{S}^j e_0\}$. For $d \equiv 0 \pmod p$, $g_0(0)=g_1(0)=0$ isolates $\{0\}$, and on $(\mathbb{Z}/p\mathbb{Z})^\times$ both maps are multiplication in the Abelian group $(\mathbb{Z}/p\mathbb{Z})^\times$; when $(2/p) = (q/p) = +1$, the subgroup $\langle 2^{-1}, 2^{-1}q \rangle$ lies inside the index-2 subgroup $\mathrm{QR}_p$, yielding at least 3 invariant components $\{0\}, \mathrm{QR}_p, \mathrm{NQR}_p$. $\blacksquare$

### Verification `[C]` (Instrument 1 — `inst1_meixner_krawtchouk.c`, `0` self-test failures)

- **Exact Meixner($\beta=1, c=1/2$) self-tests:** Orthogonality ($0 \le m, n \le 6$) max relative error `4.491e-16`; shifted $v = k+1$ Favard $(3n+2, 2n^2)$ max error `4.263e-14`; Christoffel–Darboux identity ($N = 1..7$, off-diagonal & confluent diagonal) max relative error `3.226e-15`; Gauss–Meixner $N = 6$ quadrature exactness across degrees $0..11$ max relative error `1.440e-14` (weight identity $w_i = 1/K_6(x_i, x_i)$ err `3.007e-14`); Stieltjes–Markov interlacing violations ($N = 2..8$): **`0`**.
- **Finite-$M$ ruler-word perturbation ($M = 4..14$) across `{3x+1, 3x-1, 3x+5, 5x+1, 7x+1}`:**

| $M$ | $\|b_0^{(M)} - 1\|$ | Exact $2^{1-M}$ | $\|b_1^{(M)} - 4\|$ | $\|\gamma_1^{(M)} - 2\|$ | $\|b_2^{(M)} - 7\|$ | $\|\gamma_2^{(M)} - 8\|$ | $\max_{(q,d)}$ diff |
| --: | --: | --: | --: | --: | --: | --: | --: |
| 4 | `1.250e-01` | `1.250e-01` | `2.185e+00` | `8.906e-01` | `5.419e+00` | `7.251e+00` | `0.000e+00` |
| 6 | `3.125e-02` | `3.125e-02` | `1.144e+00` | `3.447e-01` | `4.249e+00` | `5.643e+00` | `0.000e+00` |
| 8 | `7.812e-03` | `7.812e-03` | `5.237e-01` | `1.172e-01` | `3.020e+00` | `3.673e+00` | `0.000e+00` |
| 10 | `1.953e-03` | `1.953e-03` | `2.150e-01` | `3.711e-02` | `1.932e+00` | `2.022e+00` | `0.000e+00` |
| 12 | `4.883e-04` | `4.883e-04` | `8.103e-02` | `1.123e-02` | `1.112e+00` | `9.691e-01` | `0.000e+00` |
| 14 | `1.221e-04` | `1.221e-04` | `2.861e-02` | `3.296e-03` | `5.789e-01` | `4.175e-01` | `0.000e+00` |

- **Krawtchouk hypercube ($k \in \{4, 8, 12\}$):** Krawtchouk orthogonality err `0.00e+00`; Favard err `0.00e+00`; Ehrenfest transition matrix err `0.00e+00`; eigenfunction err `<= 5.68e-14`; $(q, d)$-invariance across `{3x+1, 3x-1, 3x+5, 5x+1, 7x+1}`: **`0.00e+00`**; affine pushforward $\mathrm{Bin}(k, 1/2)$ err **`0.00e+00`**. (By contrast, the raw binary addition carry count in $(qx \bmod 2^k) + (d \bmod 2^k)$ depends solely on the bit-pattern of $d \bmod 2^k$, yielding identical $K_1$ projection `10.0010` at $k=12$ across `3x+1 == 5x+1 == 7x+1`, confirming that raw carries reflect only the binary offset $d$, not global dynamics.)
- **Prime-affine Schreier $\mathcal{S}_p^{(q,d)}(4)$ ($p \in [11, 53]$, 12 primes):**

| $p$ | $\mathrm{gap}(3x+1)$ | $\gamma_1(3x+1)$ | $T_4(3x+1)$ | $K_4^{\max}$ | $\max \Delta(1,-1,+5)$ | $\mathrm{gap}(5x+1)$ | $\mathrm{gap}(7x+1)$ | $\mathrm{gap}(\mathrm{RandP})$ | $\mathrm{Ab}_3^*$ $\mathrm{mult}(1)$ / gap |
| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 11 | `0.272707` | `0.309917` | `-0.09091` | `9.85` | `9.44e-16` | `0.272707` | `0.209107` | `0.140224` | `m=2` / `0.00e+00` |
| 17 | `0.196968` | `0.290657` | `-0.07353` | `13.24` | `1.25e-15` | `0.241771` | `0.196968` | `0.193642` | `m=2` / `0.00e+00` |
| 23 | `0.214411` | `0.280718` | `-0.09783` | `16.16` | `1.04e-15` | `0.227378` | `0.175060` | `0.106771` | **`m=3`** / `0.00e+00` |
| 31 | `0.166873` | `0.273153` | `-0.09677` | `19.65` | `1.38e-15` | `0.196097` | `0.196097` | `0.104983` | `m=2` / `0.00e+00` |
| 41 | `0.183581` | `0.267698` | `-0.10366` | `23.75` | `1.64e-15` | `0.169228` | `0.206287` | `0.164769` | `m=2` / `4.44e-16` |
| 47 | `0.186130` | `0.265505` | `-0.10638` | `25.61` | `3.20e-15` | `0.162342` | `0.194409` | `0.159985` | **`m=3`** / `4.44e-16` |
| 53 | `0.170929` | `0.263795` | `-0.10849` | `27.14` | `4.80e-15` | `0.172357` | `0.136316` | `0.139596` | `m=2` / `3.33e-16` |

Max $d$-invariance discrepancy across `{3x+1, 3x-1, 3x+5}` over all 12 primes (eigenvalues, Chebyshev $T_1..T_6$, global & local-$e_0$ Lanczos tridiagonals, and $K_4^{\max}$): **`4.797e-15`**. Max discrepancy between $p \mid d$ collapse (`3x+p`) and `Ab_3^*`: **`0.000e+00`**.

---

## 2. Instrument 2 — Bulk Stieltjes–Lanczos Favard Matrices, Laguerre–Uvarov / Bessel Hard-Edge Scaling & Benford–Legendre Orthogonality

### Theorem `[P2]` (Exact Bulk Orthogonal-Polynomial Lock, Laguerre–Uvarov Modification & Bessel $J_0 \to J_2$ Hard-Edge Shift)

1. **Valuation Stream $\to$ Exact Meixner($\beta=1, c=1/2$):**
   Under the $2$-adic equidistribution law $v_t - 1 \sim \mathrm{Geom}_0(1/2)$, all odd $(q, d)$ maps (and the $\mathbb{F}_2[t]$ map $T(P) = ((t+1)P+1)/t^v$) share the exact Meixner Favard matrix $(b_n = 3n+1, \gamma_n = 2n^2)$ and Christoffel–Darboux diagonal $K_4(0,0) = 15/8 = 1.875$.

2. **Peak Log-Excursion $\to$ Cramér–Lundberg Rate $\ln 2$, Laguerre–Uvarov Mass-at-Zero Perturbation & Bessel Hard-Edge Phase Transition:**
   For the `3x+d` random walk $X_t = \log_2 3 - V_t$ ($V_t \sim \mathrm{Geom}_1(1/2)$), the Lundberg equation $\mathbb{E}[2^{\alpha(\log_2 3 - V)}] = \frac{3^\alpha}{2^{\alpha+1}-1} = 1$ has unique positive root $\alpha = 1$, giving asymptotic exponential decay $C_{\mathrm{CL}} e^{-y}$ in the rescaled variable $y = (\ln 2) E(x)$ together with an atomic mass $p_0 = \mathbb{P}(E(x) = 0) > 0$.
   For the canonical Laguerre–Uvarov measure $d\nu(y) = e^{-y} dy + M_0 \delta_0(y)$ on $[0, \infty)$ ($M_0 = \frac{p_0}{1 - p_0} \ge 0$), the orthogonal polynomials normalized to match $L_n = L_n^{(0)}$ are given **in exact closed form** by the rank-1 Christoffel–Darboux modification:
   $$Q_n(y; M_0) = L_n(y) - \frac{M_0}{1 + n M_0} L_{n-1}^{(1)}(y), \qquad \|Q_n\|_\nu^2 = \frac{1 + (n+1)M_0}{1 + n M_0}.$$
   The monic orthogonal polynomials $\widehat{Q}_n(y; M_0) = (-1)^n n!\, Q_n(y; M_0)$ have exact Favard coefficients
   $$b_n(M_0) = (2n + 1) - \frac{M_0}{(1 + n M_0)(1 + (n+1) M_0)}, \qquad \gamma_n(M_0) = n^2\left(1 - \frac{M_0^2}{(1 + n M_0)^2}\right) \quad (n \ge 1).$$
   Moreover, their hard-edge zeros undergo an exact **Bessel index phase transition ($\Delta\nu = +2$)** at $M_0 = 0$:
   - For $M_0 = 0$ (pure Laguerre): $4(n + 1/2) x_{k,n} \to j_{0,k}^2$ ($k \ge 1$, zeros of $J_0$).
   - For any $M_0 > 0$: the smallest zero pins to the atom at rate $n^2 x_{1,n}(M_0) \to \frac{2}{M_0}$, while the remaining zeros shift to $J_2$: $4(n + 1/2) x_{k+1,n}(M_0) \to j_{2,k}^2$ ($k \ge 1$).

3. **Benford Fractional Mantissa $\to$ Shifted Legendre & Zero Gegenbauer Edge-Bias:**
   For equidistributed $U_t = \{\log_2 x_t\} \in [0, 1)$, the monic orthogonal polynomials are shifted Legendre $\widehat{P}_n^*(u) = 2^{-n} \widehat{P}_n(2u - 1)$ with $b_n^* = \frac{1}{2}$ and $\gamma_n^* = \frac{n^2}{4(4n^2 - 1)}$. Embedding $[0, 1]$ in the symmetric Jacobi/Gegenbauer family $w_\alpha(u) \propto (u(1-u))^\alpha$ yields $\gamma_1^{(\alpha)} = \frac{1}{4(2\alpha+3)}$, inverting to $\hat{\alpha} = \frac{1}{8\gamma_1} - \frac{3}{2} = 0$, while the Sturmian MSB-carry rate equals $\{\log_2 q\}$ (100% $d$-invariant).

**Proof `[P2]`:**
(2) Since $L_j(0) = 1$ for all $j \ge 0$, the Laguerre reproducing kernel at $0$ is $K_n^{\mathrm{Lag}}(y, 0) = \sum_{j=0}^{n-1} L_j(y) = L_{n-1}^{(1)}(y)$ with $K_n^{\mathrm{Lag}}(0,0) = n$. Setting $Q_n(y) = L_n(y) - \frac{M_0}{1 + n M_0} L_{n-1}^{(1)}(y)$ yields $Q_n(0) = 1 - \frac{n M_0}{1 + n M_0} = \frac{1}{1 + n M_0}$. For every $0 \le m < n$,
$$\langle Q_n, L_m \rangle_\nu = \int_0^\infty Q_n(y) L_m(y) e^{-y} dy + M_0 Q_n(0) L_m(0) = -\frac{M_0}{1 + n M_0} + \frac{M_0}{1 + n M_0} = 0,$$
while for $m = n$, $\|Q_n\|_\nu^2 = 1 + \frac{M_0}{1 + n M_0} = \frac{1 + (n+1)M_0}{1 + n M_0}$. Hence $\|\widehat{Q}_n\|_\nu^2 = (n!)^2 \frac{1+(n+1)M_0}{1+n M_0}$, giving
$$\gamma_n(M_0) = \frac{\|\widehat{Q}_n\|_\nu^2}{\|\widehat{Q}_{n-1}\|_\nu^2} = n^2 \frac{(1 + (n+1)M_0)(1 + (n-1)M_0)}{(1 + n M_0)^2} = n^2\left(1 - \frac{M_0^2}{(1 + n M_0)^2}\right).$$
Extracting the subleading $[y^{n-1}]$ coefficient of $\widehat{Q}_n(y) = \widehat{L}_n(y) - \frac{M_0}{1 + n M_0}(-1)^n n! L_{n-1}^{(1)}(y)$ gives $c_n = -n^2 + \frac{n M_0}{1 + n M_0}$, whence $b_n(M_0) = c_n - c_{n+1} = (2n+1) - \frac{M_0}{(1+n M_0)(1+(n+1)M_0)}$.
For the hard-edge scaling, Mehler–Heine gives $L_n(z^2/(4n)) \to J_0(z)$ and $\frac{1}{n} L_{n-1}^{(1)}(z^2/(4n)) \to \frac{2}{z} J_1(z)$ uniformly on compacts. For $M_0 = 0$, $Q_n(z^2/(4n); 0) \to J_0(z)$, giving $4n x_{k,n} \to j_{0,k}^2$. For $M_0 > 0$, $\frac{n M_0}{1 + n M_0} \to 1$, so by the Bessel recurrence $J_0(z) + J_2(z) = \frac{2}{z} J_1(z)$,
$$Q_n\!\left(\frac{z^2}{4n}; M_0\right) \longrightarrow J_0(z) - \frac{2}{z} J_1(z) = -J_2(z),$$
shifting all $O(n^{-1})$ zeros to $4n x_{k+1,n} \to j_{2,k}^2$. Expanding $Q_n(y; M_0)$ at $y = O(n^{-2})$ via $L_n(y) = 1 - ny + O(n^2 y^2)$ and $L_{n-1}^{(1)}(y) = n - \frac{n(n-1)}{2}y + O(n^3 y^2)$ yields $Q_n(y; M_0) = \frac{1}{1+nM_0} - \frac{n(2+(n+1)M_0)}{2(1+nM_0)}y + O(n^{-1}) = 0 \implies n^2 x_{1,n}(M_0) \to \frac{2}{M_0}$.  
(3) Applying $u = (t+1)/2$ to Legendre ($b_n=0, \gamma_n = n^2/(4n^2-1)$) shifts $b_n^* = 1/2$ and scales $\gamma_n^*$ by $1/4$; for $\mathrm{Beta}(\alpha+1, \alpha+1)$ on $[0,1]$, $\mathrm{Var}(U) = \gamma_1^{(\alpha)} = \frac{1}{4(2\alpha+3)}$, giving $\hat{\alpha} = \frac{1}{8\gamma_1} - \frac{3}{2}$. $\blacksquare$

### Verification `[C]` (Instrument 2 — `inst2_lanczos_special.c`, `0` self-test failures)

- **Analytic self-tests:** Bessel $J_0$ zeros `j0,1 = 2.4048255577`, `j0,2 = 5.5200781103`, `j0,3 = 8.6537279129` (`max |J_nu| = 8.25e-14`); pure Laguerre Favard max err `1.290e-12`; exact Laguerre–Uvarov `[P2]` ($M_0 = 2/3, n=0..5$) max err `1.201e-12`; $N=40$ pure Laguerre hard-edge `2*sqrt((N+0.5)*x_1) = 2.404883` vs `j0,1 = 2.404826`; $N=40$ Uvarov ($M_0 = 2/3$) pinned `N^2*x_1 = 2.78888` (asymptotic `3.00000`) and shifted `2*sqrt((N+0.5)*x_2) = 5.15060` vs `j2,1 = 5.13562`; shifted Legendre Favard max err `1.166e-15` (`alpha_hat = -1.55e-15`); streaming Legendre Gram–Stieltjes recovery max err `6.106e-16`.
- **High-altitude bulk ensemble comparison (`N = 100,000` independent log-uniform odd starts in $[2^{36}, 2^{37})$):**

| System | Steps | Val $b_0, b_1, \gamma_1, \gamma_2$ (Meix: `1, 4, 2, 8`) | Val $K_4(0,0)$ (`1.875`) | Exc $p_0$ | Exc $b_0, \gamma_1$ | Exc+ $\gamma_1^+, r_2/r_1$ | Benf $\gamma_1$ (`.083333`) | $\hat{\alpha}$ (`0`) | MSB carry |
| :--- | --: | :--- | --: | --: | :--- | :--- | --: | --: | --: |
| `3x+1` | 5,897,407 | `1.003, 4.019, 2.013, 8.100` | `1.8776` | `0.2851` | `0.829, 0.996` | `1.010, 4.007` | `0.083339` | `-0.00010` | `0.58499` |
| `3x-1` | 5,943,019 | `0.999, 4.000, 2.000, 7.966` | `1.8767` | `0.2867` | `0.820, 0.986` | `1.003, 4.108` | `0.083339` | `-0.00010` | `0.58498` |
| `3x+5` | 5,908,402 | `1.002, 3.996, 2.002, 7.986` | `1.8786` | `0.2891` | `0.822, 0.993` | `1.010, 3.976` | `0.083339` | `-0.00010` | `0.58499` |
| `3x-5` | 5,928,508 | `1.000, 3.991, 1.998, 7.956` | `1.8778` | `0.2881` | `0.821, 0.984` | `1.000, 3.943` | `0.083341` | `-0.00013` | `0.58498` |
| `3x+7` | 5,943,936 | `0.999, 3.983, 1.991, 7.942` | `1.8741` | `0.2844` | `0.826, 0.987` | `1.000, 4.047` | `0.083338` | `-0.00008` | `0.58500` |
| `3x+13` | 5,943,393 | `0.999, 3.980, 1.996, 7.857` | `1.8759` | `0.2865` | `0.820, 0.972` | `0.983, 3.927` | `0.083339` | `-0.00010` | `0.58497` |
| `5x+1` | 3,000,000 | `1.000, 4.017, 2.005, 8.079` | `1.8785` | `0.0111` | `8.306, 17.22` | `16.63, 3.559` | `0.083338` | `-0.00009` | `0.32203` |
| `7x+1` | 3,000,000 | `1.000, 4.007, 2.002, 8.049` | `1.8748` | `0.0002` | `17.38, 24.88` | `24.83, 2.527` | `0.083345` | `-0.00022` | `0.80739` |
| `F2[t]` | 4,682,566 | `1.025, 3.995, 2.044, 7.928` | `1.9048` | `1.0000` | *(E $\equiv 0$)* | *(E $\equiv 0$)* | *(discrete)* | — | — |
| `SyncVM` | 5,897,407 | `1.003, 4.019, 2.013, 8.100` | `1.8776` | `0.2851` | `0.829, 0.996` | `1.010, 4.007` | `0.083339` | `-0.00010` | `0.58499` |
| `Geom(1/2)RW` | 5,932,739 | `1.000, 4.001, 2.000, 7.981` | `1.8760` | `0.2850` | `0.822, 0.988` | `1.005, 3.982` | `0.083307` | `+0.00048` | `0.58505` |

Across all 6 `3x+d` maps, `SyncVM`, and `Geom(1/2)RW`, every Favard coefficient, Christoffel–Darboux diagonal, Bessel hard-edge ratio, shifted-Legendre invariant, and Sturmian MSB-carry rate agrees within Monte Carlo sampling noise (`max 3x+d spread vs 3x+1`: `val_b0 = 4.64e-3`, `exc_p0 = 3.97e-3`, `exc_b0 = 8.98e-3`, `ben_g1 = 1.60e-6`). Note also that the conditional positive excursion variance $\gamma_1^+ \approx 1.00$ locks onto pure Laguerre $\gamma_1 = 1.000$, while the slight upward mean offset `exc_pos_b0 ≈ 1.15` reflects the discrete upward step threshold $\ln(3/2) \approx 0.4055$ — identical in `3x+1` and `Geom(1/2)RW`.

---

## 3. Instrument 3 — Periodic Jacobi / Schrödinger Spectral Measure & Cycle Atlas ($L \ge 5$, $|d| \le 199$)

### Theorem `[P3a]` (Exact Minimal Arrangement-Sensitive Favard Theorem)

For any cycle valuation vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ with $L \ge 5$, let $H = H_{\mathrm{cyc}}(\mathbf{v})$ be the $L \times L$ real symmetric periodic Jacobi / discrete Schrödinger operator ($H_{jj} = v_j$, $H_{j, (j\pm 1)\bmod L} = 1$), with empirical spectral measure $\mu_{\mathrm{cyc}}(\mathbf{v}) = \frac{1}{L}\sum_{r=1}^L \delta_{\lambda_r}$. Set $S_r = \sum_{j=0}^{L-1} v_j^r$, $\bar{v} = S_1 / L$, $\sigma_v^2 = \frac{1}{L}\sum_{j=0}^{L-1} (v_j - \bar{v})^2$, $C_1(\mathbf{v}) = \sum_{j=0}^{L-1} v_j v_{(j+1)\bmod L}$, and $\mathrm{Cov}_1(\mathbf{v}) = \frac{1}{L}\sum_{j=0}^{L-1} (v_j - \bar{v})(v_{(j+1)\bmod L} - \bar{v})$. Then:

1. **Exact Traces for $k = 1, 2, 3, 4$ ($L \ge 5$):**
   $$\mathrm{tr}(H) = S_1, \qquad \mathrm{tr}(H^2) = S_2 + 2L, \qquad \mathrm{tr}(H^3) = S_3 + 6 S_1, \qquad \mathrm{tr}(H^4) = S_4 + 8 S_2 + 4 C_1(\mathbf{v}) + 6L.$$
2. **Exact Permutation Blindness of $(b_0, \gamma_1, b_1)$:**
   The first three Favard recurrence coefficients depend **solely on the valuation multiset** (zero variance across $\mathcal{P}(\mathbf{v})$):
   $$b_0 = \bar{v}, \qquad \gamma_1 = \sigma_v^2 + 2, \qquad b_1 = \bar{v} + \frac{\frac{1}{L}\sum_{j=0}^{L-1}(v_j - \bar{v})^3}{\sigma_v^2 + 2}.$$
3. **Exact Minimal Arrangement-Sensitive Favard Coefficient $\gamma_2$:**
   $\gamma_2(\mu_{\mathrm{cyc}}(\mathbf{v}))$ is the **exact lowest-degree arrangement-sensitive Favard invariant** of $H_{\mathrm{cyc}}(\mathbf{v})$, satisfying the exact positive affine identity on $\mathcal{P}(\mathbf{v})$:
   $$\gamma_2(\mathbf{v}) = \Gamma_2^{\mathrm{mult}}(\mathbf{v}) + \frac{4}{\sigma_v^2 + 2}\,\mathrm{Cov}_1(\mathbf{v}), \qquad \Gamma_2^{\mathrm{mult}}(\mathbf{v}) := \frac{\frac{1}{L}\sum(v_j-\bar{v})^4 + 8\sigma_v^2 + 6}{\sigma_v^2 + 2} - \frac{\big(\frac{1}{L}\sum(v_j-\bar{v})^3\big)^2}{(\sigma_v^2 + 2)^2} - (\sigma_v^2 + 2).$$

**Proof `[P3a]`:**
Write $H = D + A$ where $D = \mathrm{diag}(v_0, \dots, v_{L-1})$ and $A$ is the adjacency matrix of the $L$-cycle $C_L$. Since $L \ge 5$, $C_L$ has no 1-, 2-self-loop, 3-, or 4-cycles: $\mathrm{tr}(A) = 0$, $(A^2)_{jj} = 2$, and $\mathrm{tr}(A^3) = 0$. Hence $\mathrm{tr}(H) = \mathrm{tr}(D) = S_1$, $\mathrm{tr}(H^2) = \mathrm{tr}(D^2 + A^2) = S_2 + 2L$, and $\mathrm{tr}(H^3) = \mathrm{tr}(D^3) + 3\mathrm{tr}(DA^2) = S_3 + 6 S_1$. For $k = 4$, since $L \ge 5$, the indices $j-2, j-1, j, j+1, j+2 \pmod L$ are distinct; row $j$ of the symmetric matrix $H^2$ has exactly five nonzero entries: $(H^2)_{jj} = v_j^2 + 2$, $(H^2)_{j, j\pm 1} = v_j + v_{j\pm 1}$, and $(H^2)_{j, j\pm 2} = 1$. Therefore
$$\mathrm{tr}(H^4) = \sum_{j,k} (H^2)_{jk}^2 = \sum_{j=0}^{L-1}\Big[(v_j^2 + 2)^2 + (v_j + v_{j+1})^2 + (v_j + v_{j-1})^2 + 1^2 + 1^2\Big] = \sum_{j=0}^{L-1}\big(v_j^4 + 8 v_j^2 + 4 v_j v_{j+1} + 6\big) = S_4 + 8 S_2 + 4 C_1(\mathbf{v}) + 6L.$$
Shifting $H \mapsto \tilde{H} = H - \bar{v} I$ leaves $\gamma_1, \gamma_2$ invariant, sets $\tilde{\mu}_1 = 0$, $\tilde{\mu}_2 = \sigma_v^2 + 2 = \gamma_1$, $\tilde{\mu}_3 = \frac{1}{L}\sum(v_j - \bar{v})^3$, and $\tilde{\mu}_4 = \frac{1}{L}\sum(v_j - \bar{v})^4 + 8\sigma_v^2 + 4\mathrm{Cov}_1(\mathbf{v}) + 6$. Because $\tilde{P}_1(x) = x$ and $\tilde{P}_2(x) = x^2 - \frac{\tilde{\mu}_3}{\gamma_1} x - \gamma_1$, we get $b_1 = \bar{v} + \tilde{\mu}_3 / \gamma_1$ and $\gamma_2 = \|\tilde{P}_2\|^2 / \|\tilde{P}_1\|^2 = \frac{\tilde{\mu}_4}{\gamma_1} - \frac{\tilde{\mu}_3^2}{\gamma_1^2} - \gamma_1$, which expands identically to $\Gamma_2^{\mathrm{mult}}(\mathbf{v}) + \frac{4}{\sigma_v^2 + 2}\mathrm{Cov}_1(\mathbf{v})$. $\blacksquare$

### Verification `[C]` (Instrument 3 — `inst3_cycle_orthopoly.c`, `0` self-test failures)

- **Primitive Cycle Census ($L \ge 5$, $|d| \le 199$, search bound $x_{\max} = 200{,}000$):** `387` primitive cycles total — `3x+d` Stratum A ($d > 0, 2^S > 3^L$): `131` cycles ($\max L = 80$); `3x+d` Stratum B ($d < 0, 2^S < 3^L$): `75` cycles ($\max L = 44$); `5x+d`: `121` cycles ($\max L = 39$); `7x+d`: `60` cycles ($\max L = 15$).
- **`[P3a]` & Rotation Self-Tests on ALL `387` Cycles:**
  - Exact integer trace mismatches $\mathrm{tr}(H^{1..4})$: **`0 / 387`**.
  - Eigensolver vs analytic $(b_0, \gamma_1, b_1)$ max error: `1.599e-14`.
  - Permutation blindness of $(b_0, \gamma_1, b_1)$ across `3,870` random permutations: `2.665e-14`.
  - Exact affine $\gamma_2$ law across all `387` cycles + `3,870` permutations: `1.670e-13`.
  - Cyclic-rotation invariance across ALL $L$ rotations of ALL `387` cycles across all `8` observables: max discrepancy `1.030e-13` (`gamma2`), `1.688e-14` (`b2`), `4.086e-14` (`gamma3`), `1.865e-14` (`cd_ratio`), `2.554e-15` (`interlace_p4p3`), `1.665e-15` (`bessel_edge`), `3.705e-15` (`spec_cheb_t4`), `5.773e-15` (`vervaat_leg2`).

#### Stouffer $Z$-Score Atlas vs Exact Permutation Null $\mathcal{P}(\mathbf{v})$ (`M_null = 300`, `Z (N_valid, #{|z|>2})`)

| Observable | `3x+d` Stratum A ($d>0$) | `3x+d` Stratum B ($d<0$) | `5x+d` ($\|d\|\le 199$) | `7x+d` ($\|d\|\le 199$) |
| :--- | --: | --: | --: | --: |
| `gamma2` (minimal Favard $\gamma_2$) | `-0.23 (130, 2)` | `-0.40 (71, 3)` | `+0.47 (121, 0)` | `+1.07 (60, 1)` |
| `b2` (degree-2 Favard $b_2$) | `-0.26 (130, 2)` | `+1.61 (72, 5)` | `-1.53 (120, 2)` | `-0.84 (60, 1)` |
| `gamma3` (degree-3 Favard $\gamma_3$) | `+0.55 (129, 1)` | `+0.76 (74, 2)` | `+2.28 (121, 2)` | `+0.94 (60, 1)` |
| `cd_ratio` ($\log(K_4^{\max}/K_4^{\min})$) | `+0.75 (130, 2)` | `+0.08 (75, 4)` | `+2.25 (121, 1)` | `+0.71 (60, 0)` |
| `interlace_p4p3` ($P_4/P_3$ interlacing) | `-0.03 (130, 4)` | `+0.93 (72, 3)` | `+0.15 (120, 2)` | `+0.19 (60, 2)` |
| `bessel_edge` ($(z_2-z_1)/(z_4-z_1)$) | `-0.49 (131, 6)` | `-1.57 (72, 3)` | `-0.64 (121, 1)` | `+0.21 (60, 2)` |
| `spec_cheb_t4` (Chebyshev $T_4$ moment) | `-0.72 (130, 8)` | `-0.76 (72, 3)` | `-1.33 (121, 2)` | `-0.38 (60, 2)` |
| `vervaat_leg2` (Vervaat Legendre $L^2$) | `+1.61 (131, 2)` | `-0.33 (75, 0)` | `+1.63 (121, 4)` | `+1.71 (60, 0)` |

#### Stouffer $Z$-Score Atlas vs Exact Composition Null $\mathcal{G}(L, S)$ (`M_null = 300`, `Z (N_valid, #{|z|>2})`)

| Observable | `3x+d` Stratum A ($d>0$) | `3x+d` Stratum B ($d<0$) | `5x+d` ($\|d\|\le 199$) | `7x+d` ($\|d\|\le 199$) |
| :--- | --: | --: | --: | --: |
| `gamma2` (minimal Favard $\gamma_2$) | `+2.63 (131, 9)` | `-0.32 (74, 3)` | `+0.20 (121, 5)` | `-0.84 (60, 1)` |
| `b2` (degree-2 Favard $b_2$) | `+1.93 (131, 7)` | `+0.08 (74, 1)` | `-0.85 (121, 5)` | `-0.16 (60, 1)` |
| `gamma3` (degree-3 Favard $\gamma_3$) | `+1.31 (131, 5)` | `-0.15 (75, 2)` | `+1.20 (121, 4)` | `+0.20 (60, 2)` |
| `cd_ratio` ($\log(K_4^{\max}/K_4^{\min})$) | `+2.31 (131, 4)` | `+0.00 (75, 3)` | `+1.68 (121, 1)` | `-0.02 (60, 2)` |
| `interlace_p4p3` ($P_4/P_3$ interlacing) | `+1.35 (131, 5)` | `+0.40 (74, 4)` | `-0.31 (121, 1)` | `+0.22 (60, 1)` |
| `bessel_edge` ($(z_2-z_1)/(z_4-z_1)$) | `-2.12 (131, 10)` | `-0.60 (75, 4)` | `+0.18 (121, 2)` | `+0.64 (60, 1)` |
| `spec_cheb_t4` (Chebyshev $T_4$ moment) | `-0.93 (131, 9)` | `-0.77 (75, 0)` | `-0.92 (121, 1)` | `+0.49 (60, 1)` |
| `vervaat_leg2` (Vervaat Legendre $L^2$) | `+2.01 (131, 1)` | `-0.29 (75, 2)` | `+1.63 (121, 5)` | `+1.70 (60, 3)` |

*(Bonferroni threshold at $\alpha = 0.01$ across 32 stratum $\times$ observable cells is $|Z_{\mathrm{Bonf}}| = 3.40$; across all 64 tests in both tables, $\max |Z| = 2.63 < 3.40$.)*

---

## 4. Autopsy & Elimination Verdict (`[R]`)

Continent `C431` (Classical & Discrete Orthogonal Polynomials and Special Functions — Test `458`) is **cleanly falsified and closed `[R]`** as a candidate Collatz-obstruction mechanism:

1. **Exact Algebraic $d$-Invariance Barrier (`[P1a]`, `[P1b]`):**
   Despite the striking coincidence that the shifted Collatz valuation measure has monic Meixner($\beta=1, c=1/2$) Favard diagonal $b_n = 3n + 1$, the $2$-adic unit conjugacy $\phi_u(x) = ux$ forces **exact $(q, d)$-invariance** of the finite-$M$ Meixner truncation ($M = 4..14$, diff `0.000e+00`) and the Krawtchouk-diagonalized parity-vector Ehrenfest operator ($k = 4, 8, 12$, diff `0.000e+00`), and forces **exact $d$-invariance** of the entire prime-affine Schreier Chebyshev/Lanczos/Christoffel–Darboux spectral measure for every prime $p \nmid d$ (`3x+1 == 3x-1 == 3x+5`, diff `<= 4.80e-15`).
2. **Bulk Special-Function Universality (`[P2]`):**
   At high altitude ($N = 100{,}000$ starts, $\sim 5.9 \times 10^6$ steps/map), all six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+13`), `SyncVM`, and the i.i.d. `Geom(1/2)` random walk collapse onto the identical Meixner($1, 1/2$) valuation matrix, identical Cramér–Lundberg / Laguerre–Uvarov mass-at-zero excursion law ($p_0 \approx 0.286$, $\gamma_1^+ \approx 1.00$), and identical shifted-Legendre Benford mantissa ($\gamma_1 = 0.083339$, $\hat{\alpha} = -0.00010$, Sturmian MSB carry `0.58499`).
3. **Cycle Spectral-Measure Arrangement Null (`[P3a]`):**
   On all `387` primitive cycles ($L \ge 5$, $|d| \le 199$), Theorem `[P3a]` proves $(b_0, \gamma_1, b_1)$ are 100% permutation-blind and $\gamma_2$ is an exact affine function of lag-1 cyclic autocovariance $\mathrm{Cov}_1(\mathbf{v})$. Across both `3x+d` strata, all 8 orthogonal-polynomial, Christoffel–Darboux, interlacing, Bessel-edge, Chebyshev, and Vervaat–Legendre observables are statistically null against $\mathcal{P}(\mathbf{v})$ ($\max |Z| = 1.61$), and the mild `gamma2 = +2.63` drift vs $\mathcal{G}(L, S)$ on Stratum A disappears completely under multiset conditioning (`-0.23`), confirming it is a sub-Bonferroni low-altitude valuation-tail effect rather than an arrangement obstruction.

---

## Reproducibility

All results are independently compiled (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`) and self-tested under `ulimit -v 240000` and `timeout 12s` per binary by `replay.sh` (`inst1_meixner_krawtchouk.c`, `inst2_lanczos_special.c`, `inst3_cycle_orthopoly.c`), exiting `0` with `0` self-test failures in **`6.57 s`** wall time.

---

## Part II — Continent C432 (Test 459)

# Wave 191B-B (`C432`, Test `459`): Discrete Morse Theory — Forman Acyclic Gradient Matchings, Strong/Weak Morse Inequalities, Critical-Cell Betti Tightness, Simple-Homotopy Collapsibility, Discrete Morse Complexes & Robins–Wood–Sheppard Lower-Star Gradients

**Continent:** `C432` — Discrete Morse Theory (Forman Discrete Gradient Vector Fields, Modified Hasse Acyclicity, Strong/Weak Morse Inequalities, Exact $\mathbb{F}_2$ Morse-Complex Homology $\partial^{\mathrm{Morse}}$, Simple-Homotopy Collapsibility, Coreduction, and Robins–Wood–Sheppard `ProcessLowerStars` on Simplicial and Cubical Complexes)  
**Elimination Filter Entry:** **Test `459` — `KILLED` (`0` LOC Lean)**  
**Verification:** Independent strict-C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary) replay across all three instruments completed in **`10.94 s`** with **`0` self-test, theorem, homology, acyclicity, or rotation-invariance discrepancies**.  
**Epistemic Legend:** `[P]` Proved mathematical theorem with complete self-contained proof below; `[C]` Exact or high-precision computational result reproduced by `replay.sh`; `[R]` Refuted / killed mechanism; `[H]` Structural interpretation / open note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `459` KILLED, `0` LOC Lean):** No discrete Morse invariant — Forman acyclic gradient matching, critical-cell count $c_p$, Strong/Weak Morse inequality slack, total Morse excess $\Delta_M = \sum_p (c_p - \beta_p)$, simple-homotopy collapsibility, exact Morse-complex boundary $\partial^{\mathrm{Morse}}$, longest gradient $V$-path length, or Robins–Wood–Sheppard lower-star persistence — separates `3x+1` from mandatory controls (`3x-1`, `3x+5`, `3x-5`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM(q=3)`, `Geom(1/2)` RW, `IID(1/2)`, `RandP`) or obstructs real primitive cycles relative to permutation ($\mathcal{P}(\mathbf{v})$) and composition ($\mathcal{G}(L, S)$) null ensembles:
   - **$2$-Adic Syracuse Flag Complexes (`[P1a]`, `[C]`, `[R]`):** For every odd $(q, d)$ and every $k \ge 3$, $U(H_k^{(q,d)})$ possesses an exact universal hub set of size `4` ($k=3$), `3` ($k=4$), and `2` ($k \ge 5$). Consequently, $\mathrm{Cl}(U(H_k^{(q,d)}))$ is a simplicial cone $u_* * X$, and the explicit cone matching $M_{u_*}$ is a **perfect Forman acyclic gradient matching** with $c_0 = 1$, $c_p = 0$ ($\forall p \ge 1$), $\Delta_M = 0$ universally across all odd $(q, d)$. Removing all universal hubs yields the punctured flag complex $\mathrm{Cl}(\widetilde{H}_k^{(q,d)})$, which is locked **bit-for-bit identically** across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` by Lagarias–Bernstein conjugacy (`0` discrepancies across $k = 4..8$) and collapses with **zero coreduction Morse excess** ($\Delta_{\mathrm{CR}} = 0$) to a wedge of $\beta_1 = 1 - \chi \in \{0, 3, 20, 75, 224\}$ circles ($\beta_2 = \beta_3 = \beta_4 \equiv 0$).
   - **Prime-Affine Schreier Flag Complexes (`[P1b]`, `[C]`, `[R]`):** Across all `14` odd primes $p \in [5, 53]$ and $V_{\max} \in \{3, 4\}$, scaling $\psi_d(x) \equiv dx \pmod p$ locks the entire flag complex $\mathrm{Cl}_{\le 3}(\mathcal{S}_p^{(q,d)}(V_{\max}))$, its $f$-vector, $\chi$, $\mathbb{F}_2$ Betti numbers $\beta_p$, and canonical fixed-point-BFS Forman critical-cell counts $(c_0, c_1, c_2, c_3)$ **100% $d$-invariant** (`106/106` checks, `0` discrepancies across `3x+1 == 3x-1 == 3x+5` for $p \nmid d$). Meanwhile, `p | d` isolates $0$ ($\beta_0 = c_0 \ge 2$), Abelian $\mathrm{Ab}_q^*$ obeys $\beta_0 = c_0 = 1 + (p-1)/|\langle 2, q \rangle|$ (`80/80` exact) splitting into $\ge 3$ components at all quadratic-residue primes $(2/p)=(q/p)=+1$, and non-Abelian `3x+d, 5x+1, 7x+1` match random $V_{\max}$-permutation Schreier flag complexes (`RandP`) to 3 significant digits (`mean_beta1 = 36.92` vs `36.92` at $V_{\max}=3$).
   - **1D Collatz Orbit Morse Landscapes (`[P2a]`, `[C]`, `[R]`):** Across `250,000` high-altitude odd steps per map (`11` maps/controls), canonical 1D `ProcessLowerStars` obeys the exact closed-form critical-cell density $c_0/N = c_1/N \to p_q(1-p_q)$ (`1/4` for $q=3$, `3/16` for $q \in \{5,7\}$) and exact dual Dirac Morse–Smale persistence spikes (`1/4` at $2 - \log_2 3$ and `9/32` at $\log_2 3 - 1$, covering `53.125%` of all pairs) **identically** across `3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+13`, $\mathbb{F}_2[t]$, `SyncVM(3)`, and `Geom(1/2)` RW (`0` Euler errors).
   - **2D Cubical Space-Time Bit-Plane Discrete Morse Law (`[P2b]`, `[C]`, `[R]`):** Exact 2D `ProcessLowerStars` on bulk odd-step aligned bit-planes obeys the closed-form rational law $(c_0^{\mathrm{bulk}}, c_1^{\mathrm{bulk}}, c_2^{\mathrm{bulk}}) = \frac{1}{8q}\bigl(q-1,\; q-1+\lfloor (q+2)/4\rfloor,\; \lfloor (q+2)/4\rfloor\bigr)$ for every odd $q \ge 3$ and every odd $d$. The unique $q = 3$ forbidden-checkerboard law (`0` checkerboards in `5,301,600` bulk $2\times 2$ windows) boosts $c_2^{\mathrm{bulk}}$ by an exact factor of `3/2` over vertical-rate-matched `SyncVM(3)` (`1/24` vs `1/36`) and maximizes $c_2/c_0 = 1/2$ across all odd $q$, yet remains **100% bulk $d$-blind** (`3x+1 == 3x-1 == 3x+5 == 3x-5` on both binary and $3\times 3$-smoothed Morse landscapes).
   - **Real-Cycle Cyclic NVG Flag-Complex Morse Atlas (`[P3]`, `[C]`, `[R]`):** Across all **`409` real primitive cycles** ($L \ge 5$, $|d| \le 199$, $q \in \{3, 5, 7\}$, $\max L = 80$, with empty negative-$d$ Stratum A for `3x+d`), `ProcessLowerStars` on $K_{\mathrm{cyc}} = \mathrm{Cl}_{\le 3}(\mathrm{NVG}(\mathbf{v}))$ achieves `0` acyclicity/homology discrepancies and `0` bit-exact rotation discrepancies across all `5,514` non-trivial shifts (`max_diff = 0.000e+00`). Local-minimum visibility blocking locks $c_0(K_{\mathrm{cyc}}) \equiv c_0(C_L) \equiv c_1(C_L)$ (`409/409` exact, `0` higher-dimensional excess cycles). On genuine Collatz-like **`3x+d` Stratum B** (`N = 41` for $d > 0$, `N = 79` for $d < 0$), all `8` bit-exact rotation-invariant Morse observables collapse completely to null (`max |Stouffer Z| = 1.70` vs $\mathcal{P}(\mathbf{v})$ and `1.90` vs $\mathcal{G}(L, S)$).

2. **Five Unconditional Structural Theorems Proved & Verified (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`, `[P3]`):**

| ID | Tag | Statement Summary | Verification (`replay.sh`) |
|---|---|---|---|
| **P1a** | `[P][C]` | Exact universal hub counts (`4, 3, 2` for $k=3, 4, \ge 5$), exact cone-matching perfection $c = (1, 0, \dots, 0)$ on $\mathrm{Cl}(U(H_k^{(q,d)}))$, and exact $(q, d)$-conjugacy lock on $\mathrm{Cl}(\widetilde{H}_k^{(q,d)})$. | `0` disc across $k=3..7$ full cones & $k=4..8$ punctured complexes, all `5` maps (`\Delta_{CR} = 0`). |
| **P1b** | `[P][C]` | Exact $d$-isomorphism $\psi_d(x) = dx \bmod p$ & fixed-point-BFS equivariance on $\mathrm{Cl}_{\le 3}(\mathcal{S}_p^{(q,d)}(V_{\max}))$ ($p \nmid d$), $p \mid d$ isolation ($\beta_0 = c_0 \ge 2$), and Abelian $\beta_0 = c_0 = 1 + (p-1)/|\langle 2,q\rangle| \ge 3$ at $(2/p)=(q/p)=+1$. | `106/106` $d$-iso (`0` disc); `80/80` Abelian checks (`0` disc, `12` QR $\beta_0 \ge 3$ hits). |
| **P2a** | `[P][C]` | Exact 1D path critical-cell density $p_q(1-p_q)$ (`1/4` for $q=3$, `3/16` for $q\in\{5,7\}$) and exact dual Dirac Morse–Smale persistence spikes (`1/4` at $2-\log_2 3$, `9/32` at $\log_2 3 - 1$) via irrationality of $\log_2 3$. | `250k` steps/map across `11` maps/controls; `0` Euler errs; empirical spikes match to `< 0.005`. |
| **P2b** | `[P][C]` | Exact 2D cubical binary lower-star rational densities $(c_0, c_1, c_2) = \frac{1}{8q}(q-1, q-1+\lfloor(q+2)/4\rfloor, \lfloor(q+2)/4\rfloor)$, $+50\%$ forbidden-checkerboard $c_2$-boost at $q=3$ vs `SyncVM(3)`, and complete bulk $d$-blindness. | Exact finite-state proof (`0` errs, $q=3..11$ + `IID`); `600 x 48x48` patches $\times$ `9` maps (`0` CB in `5.30M` `3x+d` windows). |
| **P3** | `[P][C]` | Exact cyclic-rotation invariance, 1D cyclic identity $c_0(C_L) = c_1(C_L)$, local-minimum visibility blocking $c_0(\mathrm{Cl}(\mathrm{NVG}(\mathbf{v}))) \equiv c_1(C_L)$, empty negative-$d$ Stratum A, and Morse-complex homology isomorphism $\beta^{\mathrm{Morse}} \equiv \beta$. | `409/409` real cycles (`0` Morse/homology/blocking errs), `5,514` shifts (`0.000e+00` max diff), `81,800` null complexes (`0` errs). |

---

## 1. Exact Mathematical Foundations & Self-Test Benchmarks (`[P]`, `[C]`)

### 1.1 Forman Discrete Morse Theory & Robins–Wood–Sheppard Lower-Star Gradients

Let $K$ be a finite regular CW (simplicial or cubical) complex with face poset $(K, <)$ and $f$-vector $f_p = |K^{(p)}|$. A **discrete vector field** $M$ on $K$ is a matching of codimension-$1$ face-coface pairs $(\sigma^{(p)}, \tau^{(p+1)}) \in M$ ($\sigma < \tau$) in which each cell participates at most once; unpaired cells are **critical**, with count $c_p$. The **modified Hasse digraph** $\mathcal{H}_M(K)$ directs matched pairs upward ($\sigma \to \tau$) and all non-matched codimension-$1$ incidences downward ($\tau' \to \sigma'$).

- **Forman Acyclicity (`[P]`):** $M$ is a discrete gradient vector field iff $\mathcal{H}_M(K)$ is a DAG (no nontrivial closed $V$-path $\alpha_0^{(p)} \to \beta_0^{(p+1)} \to \dots \to \alpha_r^{(p)} = \alpha_0^{(p)}$, $r \ge 1$).
- **Exact $\mathbb{F}_2$ Morse Complex & Strong Morse Inequalities (`[P]`):** Defining $\langle \partial_{p+1}^{\mathrm{Morse}} \tau, \sigma \rangle_{\mathbb{F}_2}$ as the mod-$2$ count of directed gradient $V$-paths in $\mathcal{H}_M(K)$ from critical $(p+1)$-cell $\tau$ to critical $p$-cell $\sigma$ yields $H_p(C_*^{\mathrm{Morse}}(K; \mathbb{F}_2)) \cong H_p(K; \mathbb{F}_2)$ ($\beta_p^{\mathrm{Morse}} = \beta_p$), the **Strong Morse Inequalities** $\sum_{j=0}^k (-1)^{k-j} c_j \ge \sum_{j=0}^k (-1)^{k-j} \beta_j$ ($\forall k \ge 0$, with equality at $k \ge \dim K$, i.e. Euler–Poincaré $\sum (-1)^p c_p = \sum (-1)^p \beta_p = \sum (-1)^p f_p = \chi(K)$), Weak Morse Inequalities $c_p \ge \beta_p$, and even non-negative **Morse excess** $\Delta_M = \sum_p (c_p - \beta_p) \in 2\mathbb{Z}_{\ge 0}$.
- **Robins–Wood–Sheppard `ProcessLowerStars` (`[P]`):** Given a strict vertex total order $g : V(K) \hookrightarrow \mathbb{R}$, the lower stars $L(v) = \{\sigma \in K : v \in \sigma,\; \max_{u \in \sigma} g(u) = g(v)\}$ partition $K$. Any acyclic matching constructed independently inside each $L(v)$ glues into a globally acyclic Forman gradient on $K$, since every downward face of $\sigma \in L(v)$ lies in $L(u)$ with $g(u) \le g(v)$. Ordering cells inside $L(v)$ by their descending vertex-rank tuple $G(\sigma)$ via `PQzero`/`PQone` produces a canonical, isomorphism-equivariant discrete gradient vector field $M(g)$.

### 1.2 Verified Exact Self-Test Suite (`[C]`, `0` Discrepancies Across All Three Instruments)

| Instrument | Exact Benchmark / Invariant Verified | Exact Reference | Computed | Discrepancies |
|---|---|---|---|---:|
| Inst 1 | $S^1$ triangle boundary + deliberate cyclic matching rejection | $f=(3,3),\; \beta=c=\beta^{\mathrm{M}}=(1,1)$, reject cycle | exact + rejected | `0` |
| Inst 1 | $S^2$ octahedron (polar lower-star & coreduction) | $f=(6,12,8),\; \beta=c_{\mathrm{LS}}=c_{\mathrm{CR}}=\beta^{\mathrm{M}}=(1,0,1)$ | exact | `0` |
| Inst 1 | $T^2$ minimal 7-vertex torus (LS, CR, and empty $M=\emptyset$ Morse homology) | $f=(7,21,14),\; \beta=c_{\mathrm{LS}}=c_{\mathrm{CR}}=\beta^{\mathrm{M}}=(1,2,1)$ | exact | `0` |
| Inst 1 | $\mathbb{R}P^2$ minimal 6-vertex triangulation ($\mathbb{F}_2$ homology) | $f=(6,15,10),\; \beta=c_{\mathrm{LS}}=c_{\mathrm{CR}}=\beta^{\mathrm{M}}=(1,1,1)$ | exact | `0` |
| Inst 1 | $2$-simplex cone $\Delta^2$ (exact cone matching $M_0$) | $f=(3,3,1),\; \beta=c_{\mathrm{cone}}=\beta^{\mathrm{M}}=(1,0,0)$ | exact | `0` |
| Inst 2 | 1D `ProcessLowerStars` + Elder-rule persistence (`50` paths, incl. ties) | $c_0 - c_1 = 1$, $c_0 = \#\text{min}$, $c_1 = \#\text{int max} = \#\text{pairs}$ | exact | `0` |
| Inst 2 | 2D cubical full Hasse DAG acyclicity + $\beta^{\mathrm{Morse}} = (1,0,0)$ (`25` $6\times 6$/$8\times 8$ grids) | `100%` acyclic, $c_0-c_1+c_2=1$, $\beta^{\mathrm{M}}=(1,0,0)$ | exact | `0` |
| Inst 2 | Exact finite-state rational verification of Thm `[P2b]` (`IID` + $q \in \{3,5,7,9,11\}$) | exact rational identities | exact | `0` |
| Inst 3 | All `409` real cycles: Forman acyclicity, Strong Morse, $\beta^{\mathrm{Morse}} \equiv \beta$, `[P3b]` blocking | `409/409` exact | `409/409` exact | `0` |
| Inst 3 | All `5,514` non-trivial cyclic shifts of `409` real cycles across `8` metrics | `0` diff | `max_diff = 0.000e+00` | `0` |

---

## 2. Instrument 1 — $2$-Adic Syracuse Flag Complexes & Prime-Affine Schreier Flag Complexes (`[P1a]`, `[P1b]`, `[C]`)

### 2.1 Proved Structural Theorems (`[P1a]`, `[P1b]`)

**Theorem `[P1a]` (Universal $2$-Adic Hub-Count & Cone-Collapse Law + Hub-Punctured Conjugacy Lock):**  
Let $H_k^{(q,d)}$ be the $1$-step Syracuse transition digraph on odd residues $V_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$ ($N = 2^{k-1}$, $k \ge 3$, odd $q, d$), let $U(H_k^{(q,d)})$ be its underlying simple undirected graph, and let $\widetilde{H}_k^{(q,d)} = U(H_k^{(q,d)}) \setminus \mathrm{Hub}(U(H_k^{(q,d)}))$ be its hub-punctured induced subgraph. Then:
1. **Exact Universal Hub Set:** For every odd $(q, d)$, the two vertices
   $$u_0 \equiv -d q^{-1} \pmod{2^k} \quad (v_2(qu_0+d) \ge k), \qquad u_1 \equiv -d q^{-1} + 2^{k-1} \pmod{2^k} \quad (v_2(qu_1+d) = k-1)$$
   both satisfy $N^+(u_0) = N^+(u_1) = V_k$, so both are universal apexes in $U(H_k^{(q,d)})$ for all $k \ge 3$. Moreover, every vertex $x \in V_k$ has exact in-degree $|N^-(x)| = k$ (one predecessor from each valuation tier $w \in \{1, \dots, k-2\}$ plus $u_0, u_1$), while every $x \notin \{u_0, u_1\}$ has $|N^+(x)| \le 2^{k-2}$. Hence for every $x \notin \{u_0, u_1\}$,
   $$\deg_U(x) \le 2^{k-2} + k - 1.$$
   Because $2^{k-2} + k - 1 < 2^{k-1} - 1 = N - 1 \iff k \ge 5$, the exact universal hub count is:
   $$|\mathrm{Hub}(U(H_k^{(q,d)}))| = \begin{cases} 4 & k = 3 \; (U(H_3^{(q,d)}) \cong K_4), \\ 3 & k = 4 \; (\{u_0, u_1, u_2\} \text{ with } u_2 \text{ the unique tier-2 vertex satisfying } N^+(u_2) \cap N^-(u_2) = \emptyset), \\ 2 & \forall k \ge 5 \; (\text{exact dual hub } \{u_0, u_1\}). \end{cases}$$
2. **Universal Cone-Collapse with Zero Morse Excess:** Because $u_* \in \mathrm{Hub}(U(H_k^{(q,d)}))$ is adjacent to every other vertex, the full clique (flag) complex $\mathrm{Cl}(U(H_k^{(q,d)}))$ is a simplicial cone $u_* * \mathrm{Cl}(U(H_k^{(q,d)}) \setminus \{u_*\})$ (and in fact a double cone $\{u_0, u_1\} * \mathrm{Cl}(\widetilde{H}_k^{(q,d)})$ for $k \ge 5$). Consequently, the explicit **cone matching**
   $$M_{u_*} = \bigl\{ (\sigma,\; \sigma \cup \{u_*\}) : \sigma \in \mathrm{Cl}(U(H_k^{(q,d)})),\; u_* \notin \sigma \bigr\}$$
   pairs every simplex except the $0$-cell $\{u_*\}$. Every directed $V$-path strictly removes $u_*$ only on downward steps to unmatched faces $\tau \setminus \{u_*\}$ — impossible since $(\tau \setminus \{u_*\}, \tau) \in M_{u_*}$! Thus any step leaving $\tau = \sigma \cup \{u_*\}$ goes to $\sigma' \cup \{u_*\}$ with $u_* \in \sigma' \cup \{u_*\}$, which has NO upward matched edge (only simplices without $u_*$ match upward). Hence every $V$-path has length at most $1$, proving $M_{u_*}$ is **acyclic**, **perfect** ($c_0 = 1$, $c_p = 0\ \forall p \ge 1$, $\Delta_M = 0$), and $\mathrm{Cl}(U(H_k^{(q,d)}))$ is **universally collapsible** across all odd $(q, d)$ and all $k \ge 3$.
3. **Hub-Punctured Lagarias–Bernstein Conjugacy Lock:** The $k$-bit parity-vector bijection $Q_{q,d}^{(k)} : V_k \xrightarrow{\sim} V_k$ conjugates $H_k^{(q,d)} \cong H_k^{\mathrm{univ}}$ identically for all odd $(q, d)$. Therefore $\mathrm{Cl}(\widetilde{H}_k^{(q,d)})$, its $f$-vector, Euler characteristic $\chi$, $\mathbb{F}_2$ Betti numbers $\beta_p$, canonical $Q$-ordered Forman matchings (`ProcessLowerStars` and canonical coreduction), Morse excess $\Delta_M$, and longest $V$-path length are **100% $(q, d)$-invariant** across all odd $(q, d)$. $\square$

**Theorem `[P1b]` (Exact Prime-Affine Schreier Flag-Complex $d$-Isomorphism, Canonical Equivariance & Abelian Component Splitting):**  
Let $p$ be an odd prime with $p \nmid q$, and let $\mathcal{S}_p^{(q,d)}(V_{\max})$ be the simple undirected graph on $\mathbb{F}_p$ with edges $\{x, (qx+d)2^{-v} \bmod p\}$ for $1 \le v \le V_{\max}$ ($V_{\max} \ge 2$). Then:
1. **Exact $d$-Isomorphism & Canonical Fixed-Point-BFS Equivariance ($p \nmid d$):** The multiplication map $\psi_d(x) \equiv dx \pmod p$ satisfies $\psi_d((qx + 1)2^{-v}) \equiv (q\psi_d(x) + d)2^{-v} \pmod p$, inducing an exact graph isomorphism $\mathcal{S}_p^{(q,1)}(V_{\max}) \xrightarrow{\sim} \mathcal{S}_p^{(q,d)}(V_{\max})$ and hence a simplicial isomorphism of flag complexes $\mathrm{Cl}_{\le r}(\mathcal{S}_p^{(q,1)}(V_{\max})) \xrightarrow{\sim} \mathrm{Cl}_{\le r}(\mathcal{S}_p^{(q,d)}(V_{\max}))$ for all $r \ge 0$. Whenever $p \nmid (q - 2)$, the unique fixed point $x_*^{(d)} \equiv d(2-q)^{-1} \pmod p$ of $f_1(x) = (qx+d)2^{-1}$ satisfies $\psi_d(x_*^{(1)}) = x_*^{(d)}$, so BFS discovery order via $(f_1, \dots, f_{V_{\max}})$ from $x_*^{(d)}$ is strictly $\psi_d$-equivariant. Consequently, $f_p$, $\chi$, $\beta_p$, and canonical Forman critical-cell counts $(c_0, c_1, c_2, c_3)$ are **bit-for-bit identical** across all $d$ with $p \nmid d$ (`3x+1 == 3x-1 == 3x+5`).
2. **$p \mid d$ Collapse & Quadratic-Residue Abelian Splitting:** When $p \mid d$ (including the Abelian control $\mathrm{Ab}_q^*$ with $d = 0$), $0$ is fixed by every generator and becomes an isolated vertex, forcing $\beta_0 = c_0 \ge 2$. On $\mathbb{F}_p^\times$, the generators $\{q 2^{-1}, \dots, q 2^{-V_{\max}}\}$ ($V_{\max} \ge 2$) generate the multiplicative subgroup $\langle 2, q \rangle \le \mathbb{F}_p^\times$, partitioning $\mathbb{F}_p$ into $\{0\}$ plus $(p-1)/|\langle 2, q \rangle|$ cosets:
   $$\beta_0\bigl(\mathrm{Cl}(\mathrm{Ab}_q^*)\bigr) = c_0\bigl(\mathrm{Cl}(\mathrm{Ab}_q^*)\bigr) = 1 + \frac{p - 1}{|\langle 2, q \rangle|}.$$
   In particular, whenever $(2/p) = (q/p) = +1$, $\langle 2, q \rangle \le (\mathbb{F}_p^\times)^2$ has even index $\ge 2$, forcing $\beta_0 = c_0 \ge 3$ (with exact $\beta_0 = c_0 = 3$ whenever $\langle 2, q \rangle = (\mathbb{F}_p^\times)^2$, e.g. $p \in \{23, 47\}$ for $q = 3$). $\square$

### 2.2 Computational Results — Part 1A: $2$-Adic Syracuse Flag Complexes (`[C]`, `0` Discrepancies)

**Table 1A-1 — Full $\mathrm{Cl}(U(H_k^{(q,d)}))$ Cone-Collapse Verification (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, `0` Discrepancies):**

| $k$ | $N$ | $|\mathrm{Hub}|$ | Full $f$-Vector $(f_0, f_1, f_2, f_3, f_4, f_5)$ | Cone $c_p$ | Exact $\beta_p = \beta_p^{\mathrm{Morse}}$ | 5-Map Disc. |
|---:|---:|---:|---|---|---|---:|
| 3 | 4 | 4 | `(4, 6, 4, 1, 0, 0)` | `(1, 0, 0, 0, 0, 0)` | `(1, 0, 0, 0, 0, 0)` | `0` |
| 4 | 8 | 3 | `(8, 22, 28, 17, 4, 0)` | `(1, 0, 0, 0, 0, 0)` | `(1, 0, 0, 0, 0, 0)` | `0` |
| 5 | 16 | 2 | `(16, 65, 106, 76, 20, 0)` | `(1, 0, 0, 0, 0, 0)` | `(1, 0, 0, 0, 0, 0)` | `0` |
| 6 | 32 | 2 | `(32, 171, 321, 262, 91, 10)` | `(1, 0, 0, 0, 0, 0)` | `(1, 0, 0, 0, 0, 0)` | `0` |
| 7 | 64 | 2 | `(64, 420, 852, 736, 282, 41)` | `(1, 0, 0, 0, 0, 0)` | `(1, 0, 0, 0, 0, 0)` | `0` |

*(Additionally, puncturing only the two out-hubs $\{u_0, u_1\}$ at $k = 4$ leaves the residual third universal apex $u_2$, yielding an exact cone $c = (1, 0, 0)$ with `0` discrepancies across all 5 maps.)*

**Table 1A-2 — Hub-Punctured Full Flag Complex $\mathrm{Cl}(\widetilde{H}_k^{(q,d)})$ ($k = 4..8$, All `5` Maps Identical, `0` Discrepancies):**

| $k$ | $N'$ | Full $f$-Vector $(f_0, f_1, f_2, f_3, f_4)$ | $\chi$ | Exact $\beta_p = \beta_p^{\mathrm{Morse}}$ | Lower-Star $c_{\mathrm{LS}}$ ($\Delta_{\mathrm{LS}}$) | Coreduction $c_{\mathrm{CR}}$ ($\Delta_{\mathrm{CR}}$) | `max_Vp`(CR) | 5-Map Disc. |
|---:|---:|---|---:|---|---|---|---:|---:|
| 4 | 5 | `(5, 4, 0, 0, 0)` | `1` | `(1, 0, 0, 0, 0)` | `(2, 1, 0, 0, 0)` [`2`] | `(1, 0, 0, 0, 0)` [`0`] | 3 | `0` |
| 5 | 14 | `(14, 36, 20, 0, 0)` | `-2` | `(1, 3, 0, 0, 0)` | `(2, 6, 2, 0, 0)` [`6`] | `(1, 3, 0, 0, 0)` [`0`] | 9 | `0` |
| 6 | 30 | `(30, 110, 71, 10, 0)` | `-19` | `(1, 20, 0, 0, 0)` | `(3, 26, 4, 0, 0)` [`12`] | `(1, 20, 0, 0, 0)` [`0`] | 10 | `0` |
| 7 | 62 | `(62, 295, 200, 41, 0)` | `-74` | `(1, 75, 0, 0, 0)` | `(3, 82, 5, 0, 0)` [`14`] | `(1, 75, 0, 0, 0)` [`0`] | 13 | `0` |
| 8 | 126 | `(126, 735, 531, 167, 22)` | `-223` | `(1, 224, 0, 0, 0)` | `(4, 236, 9, 0, 0)` [`24`] | `(1, 224, 0, 0, 0)` [`0`] | 15 | `0` |

- **Structural Finding (`[C]`):** Across $k = 4..8$, every punctured $2$-adic Syracuse flag complex $\mathrm{Cl}(\widetilde{H}_k^{\mathrm{univ}})$ has $\beta_2 = \beta_3 = \beta_4 = 0$ and collapses via canonical coreduction with **exact zero Morse excess ($\Delta_{\mathrm{CR}} = 0$)** to a wedge of $\beta_1 = 1 - \chi$ circles (`0, 3, 20, 75, 224`), identically across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`[R]`).

### 2.3 Computational Results — Part 1B: Prime-Affine Schreier Flag Complexes (`[C]`, `0` Discrepancies)

Exhaustive verification across all `14` odd primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53\}$ and $V_{\max} \in \{3, 4\}$:
- **`d`-Isomorphism (`p \nmid d`):** `106/106` checks (`3x+1 == 3x-1 == 3x+5`, `5x+1 == 5x-1`, `7x+1 == 7x-1`), **`0` discrepancies** on graph adjacency, $f$-vector, $\chi$, $\beta_p$, $\beta_p^{\mathrm{Morse}}$, and canonical coreduction critical cells $c_p$.
- **`p | d` Isolation:** At $p = 5$, `3x+5` isolates $0$, giving $f = (5, 6, 4, 1)$ (isolated vertex plus $\Delta^3$), $\beta = c_{\mathrm{CR}} = (2, 0, 0, 0)$, $\Delta_{\mathrm{CR}} = 0$.
- **Abelian Splitting:** `80/80` checks across $q \in \{3, 5, 7\}$ match $\beta_0 = c_0 = 1 + (p-1)/|\langle 2, q \rangle|$ (`0` discrepancies), with `12` quadratic-residue hits of $\beta_0 = c_0 \ge 3$ (including $p \in \{23, 47\}$ for $\mathrm{Ab}_3^*$ with $\beta_0 = c_0 = 3$).

**Table 1B-1 — Selected Primes on $\mathrm{Cl}_{\le 3}(\mathcal{S}_p^{(q,d)}(V_{\max}))$ (`V_max = 3` and `V_max = 4`):**

| $V_{\max}$ | $p$ | Map | $f = (f_0, f_1, f_2, f_3)$ | $\chi$ | $\beta = \beta^{\mathrm{Morse}}$ | $c_{\mathrm{CR}}$ | $\Delta_{\mathrm{CR}}$ | Status |
|---:|---:|---|---|---:|---|---|---:|---|
| 3 | 5 | `3x+5` | `(5, 6, 4, 1)` | `2` | `(2, 0, 0, 0)` | `(2, 0, 0, 0)` | 0 | $p \mid d$ |
| 3 | 11 | `3x+d` | `(11, 22, 8, 0)` | `-3` | `(1, 4, 0, 0)` | `(1, 4, 0, 0)` | 0 | `d-iso EXACT` |
| 3 | 23 | `3x+d` | `(23, 62, 15, 0)` | `-24` | `(1, 25, 0, 0)` | `(1, 25, 0, 0)` | 0 | `d-iso EXACT` |
| 3 | 23 | `Ab_3*` | `(23, 44, 0, 0)` | `-21` | `(3, 24, 0, 0)` | `(3, 24, 0, 0)` | 0 | `QR b0=c0=3` |
| 3 | 47 | `3x+d` | `(47, 133, 19, 0)` | `-67` | `(1, 68, 0, 0)` | `(1, 68, 0, 0)` | 0 | `d-iso EXACT` |
| 3 | 47 | `Ab_3*` | `(47, 138, 0, 0)` | `-91` | `(3, 94, 0, 0)` | `(3, 94, 0, 0)` | 0 | `QR b0=c0=3` |
| 3 | 53 | `3x+d` | `(53, 151, 18, 0)` | `-80` | `(1, 81, 0, 0)` | `(1, 81, 0, 0)` | 0 | `d-iso EXACT` |
| 4 | 11 | `5x+1` | `(11, 32, 27, 4)` | `2` | `(1, 0, 1, 0)` | `(1, 0, 1, 0)` | 0 | $S^2$-type |
| 4 | 13 | `7x+1` | `(13, 39, 27, 1)` | `0` | `(1, 3, 2, 0)` | `(1, 3, 2, 0)` | 0 | $\beta_2 = 2$ |
| 4 | 23 | `3x+d` | `(23, 81, 38, 2)` | `-22` | `(1, 23, 0, 0)` | `(1, 23, 0, 0)` | 0 | `d-iso EXACT` |
| 4 | 23 | `5x+1` | `(23, 79, 43, 0)` | `-13` | `(1, 14, 0, 0)` | `(1, 16, 2, 0)` | 4 | `d-iso EXACT` |
| 4 | 53 | `3x+d` | `(53, 199, 53, 5)` | `-98` | `(1, 99, 0, 0)` | `(1, 99, 0, 0)` | 0 | `d-iso EXACT` |

**Table 1B-2 — Mean Over Primes $p \in [11, 53]$ (`n = 12` Primes; `RandP` Averaged Over `25` Trials/Prime):**

| Family | $V_{\max}=3$: $\bar{f}_2$ | $\bar{\chi}$ | $\bar{\beta}_1$ | $\bar{\Delta}_{\mathrm{CR}}$ | $V_{\max}=4$: $\bar{f}_2$ | $\bar{\chi}$ | $\bar{\beta}_1$ | $\bar{\Delta}_{\mathrm{CR}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d` (`1,-1,5`) | 16.67 | -35.92 | 36.92 | 0.00 | 41.42 | -39.25 | 40.33 | 0.00 |
| `5x+1` | 16.83 | -35.67 | 36.67 | 0.00 | 42.92 | -36.83 | 38.00 | 0.67 |
| `7x+1` | 17.42 | -35.50 | 36.50 | 0.00 | 42.33 | -38.00 | 39.17 | 0.17 |
| `Ab_3*` | 13.67 | -42.75 | 45.92 | 0.00 | 35.67 | -53.67 | 54.50 | 0.00 |
| `RandP` | 15.11 | -35.91 | 36.92 | 0.01 | 37.81 | -38.52 | 39.53 | 0.14 |

All non-Abelian Schreier flag complexes (`3x+d, 5x+1, 7x+1`) collapse directly onto random permutation Schreier complexes (`RandP`) and are strictly $d$-blind (`[R]`).

---

## 3. Instrument 2 — Robins–Wood–Sheppard Lower-Star Morse Theory of 1D Orbit Landscapes & 2D Space-Time Bit-Planes (`[P2a]`, `[P2b]`, `[C]`)

### 3.1 Proved Structural Theorems (`[P2a]`, `[P2b]`)

**Theorem `[P2a]` (Exact 1D Path-Complex Critical-Cell Density & Dual Dirac Morse–Smale Persistence-Spike Law):**  
Let $P_N$ be the 1D path complex on $\{0, \dots, N-1\}$ equipped with a strict height order $\prec$ on $(y_0, \dots, y_{N-1})$.
1. **Exact Path-Complex Identity:** Under Robins–Wood–Sheppard `ProcessLowerStars`, a vertex $i$ has $L(i) = \{i\}$ iff $i$ is a strict local minimum (including endpoints $0$ or $N-1$), producing a critical $0$-cell; an interior vertex $0 < i < N-1$ has $L(i) = \{i, e_{i-1}, e_i\}$ iff $i$ is a strict local maximum, pairing $i$ with its lower-endpoint edge and leaving the other edge as a critical $1$-cell (whereas boundary maxima have $|L(i)| = 2$ and pair completely). Hence
   $$c_0(P_N) = \#\{\text{strict local minima (incl. endpoints)}\}, \qquad c_1(P_N) = \#\{\text{interior strict local maxima}\}, \qquad c_0 - c_1 = 1 = \chi(P_N).$$
2. **Exact High-Altitude Syracuse Critical-Cell Density:** On a high-altitude odd Syracuse orbit $X_t = \log_2 U_{q,d}^t(x_0)$ ($x_t \gg |d|$), $X_{t+1} - X_t = \log_2 q - v_t + O(|d|/x_t)$ with $2$-adic Haar valuations $v_t \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$. Letting $m_q = \lfloor \log_2 q \rfloor$, an upward step occurs iff $v_t \le m_q$, with exact probability $p_q = 1 - 2^{-m_q}$. Because consecutive Haar valuations $(v_{t-1}, v_t)$ are asymptotically independent, interior strict local extrema occur at density
   $$\lim_{N \to \infty} \frac{c_0(X)}{N} = \lim_{N \to \infty} \frac{c_1(X)}{N} = p_q(1 - p_q) = 2^{-m_q}(1 - 2^{-m_q}) = \begin{cases} 1/4 & q = 3, \\ 3/16 & q \in \{5, 7\}, \end{cases}$$
   identically for all odd $d \in \mathbb{Z}$, carry-free $\mathbb{F}_2[t]$, `SyncVM(3)`, and `Geom(1/2)` RW.
3. **Exact Dual Dirac Persistence-Spike Law for $q = 3$:** On the limiting $q = 3$ step walk $\Delta X_t = \log_2 3 - v_t$ ($U_1 = \log_2 3 - 1 \approx 0.58496$, $D_1 = 2 - \log_2 3 \approx 0.41504 < U_1$), irrationality of $\log_2 3 \notin \mathbb{Q}$ ensures that any Morse–Smale persistence lifetime $\ell = X_M - X_m = n \log_2 3 - S$ uniquely identifies both the horizontal offset $n = M - m \in \mathbb{Z}$ and valuation sum $S$:
   - **Spike $\ell_1 = D_1 = 2 - \log_2 3$** ($m = M + 1$, $v_M = 2$): Conditioned on $M$ being a local maximum ($v_{M-1} = 1, v_M \ge 2$), $M$ pairs with $M+1$ at scale $D_1$ iff $v_M = 2$ (prob $1/2$) and $v_{M+1} = 1$ (prob $1/2$, since then $X_{M-1} = X_M - U_1 < X_{M+1}$ and $X_{M+2} = X_{M+1} + U_1 > X_M$, isolating $M+1$ inside a deeper valley). Thus
     $$\Pr(\ell = 2 - \log_2 3 \mid \text{critical pair}) = \frac{1}{2} \cdot \frac{1}{2} = \frac{1}{4} = 0.25000.$$
   - **Spike $\ell_2 = U_1 = \log_2 3 - 1$** ($M = m + 1$, $v_m = 1$): Conditioned on $M$ being a local maximum ($v_{M-1} = 1, v_M \ge 2$), $M-1$ is a local minimum iff $v_{M-2} \ge 2$ (prob $1/2$). Its left sublevel component below $X_M$ has birth strictly equal to $X_{M-1}$ iff either $v_{M-2} \ge 3$ (barrier $X_{M-2} > X_M$, prob $1/2$) or $v_{M-2} = 2$ and $v_{M-3} \ge 2$ (barrier $X_{M-3} \ge X_{M-1} + 2D_1 > X_M$, prob $1/4$; whereas $v_{M-2} = 2, v_{M-3} = 1$ already killed $M-1$ at scale $D_1$), giving conditional probability $3/4$. Independently, the right sublevel component of $M$ has birth $< X_{M-1}$ iff NOT $(v_M = 2, v_{M+1} = 1)$, also with probability $3/4$. Multiplying independent events yields
     $$\Pr(\ell = \log_2 3 - 1 \mid \text{critical pair}) = \frac{1}{2} \cdot \frac{3}{4} \cdot \frac{3}{4} = \frac{9}{32} = 0.28125.$$
   Together, these two exact Dirac atoms account for **`17/32 = 53.125%`** of all 1D Morse–Smale persistence pairs, 100% $d$-blindly. $\square$

**Theorem `[P2b]` (Exact 2D Cubical Space-Time Bit-Plane Rational Morse Law & $q = 3$ Forbidden-Checkerboard $+50\%$ Critical-$2$-Cell Boost):**  
Let $B \in \{0, 1\}^{H \times W}$ be a bulk odd-step aligned space-time bit-plane of $U_{q,d}$ (with odd $q \ge 3$, odd $d$, far above LSB $d$-injection and far below MSB), equipped with the binary lower-star ordering $g_{\mathrm{bin}}(r, c) = (1 - B[r, c],\; r,\; c)$ on the 2D cubical disk $Q_{H,W}$.
1. **Exact Disk Euler–Poincaré & Local-Neighborhood Reduction:** For every $B \in \{0, 1\}^{H \times W}$, Robins–Wood–Sheppard `ProcessLowerStars` produces a globally acyclic Forman gradient on $Q_{H,W}$ with $c_0 - c_1 + c_2 = 1 = \chi(Q_{H,W})$. At every interior vertex $(r, c)$ ($1 \le r \le H-2,\; 1 \le c \le W-2$):
   - $(r, c)$ yields a **critical $0$-cell** iff $L(r, c) = \{(r, c)\}$, which holds **iff** $B[r, c] = 1,\; B[r-1, c] = 0,\; B[r, c-1] = 0$.
   - $(r, c)$ yields a **critical $2$-cell** iff all four incident squares lie in $L(r, c)$ (so the link of $(r, c)$ in $L(r, c)$ is a closed $S^1$ of 4 edges and 4 squares), which holds **iff**
     $$B[r, c] = 0, \qquad B[r, c+1] = 1, \qquad B[r+1, c-1] = B[r+1, c] = B[r+1, c+1] = 1.$$
2. **Exact Rational Bulk Law & Forbidden-Checkerboard Amplification:** Because $(x, c_1, c_2) \mapsto (z, c_1', c_2')$ is a bijection on $\{0, 1\} \times \{0, \dots, q-1\}^2$, the stationary $2$-step carry measure is uniquely uniform $\pi(c_1, c_2) = 1/q^2$, independent of $d$. Setting $t = q x_{c-1} + c_{c-1}$ (uniform on $\{0, \dots, 2q-1\}$):
   - For $c_0$: $(y_{c-1}=0,\; c_c \text{ odd},\; x_c = 0) \iff (t \equiv 2 \pmod 4,\; x_c = 0)$, satisfied by exactly $(q-1)/2$ values of $t$ and probability $1/2$ for $x_c$, yielding $c_0^{\mathrm{bulk}}(q, d) = \frac{q - 1}{8q}$.
   - For $c_2$: $(y_{c-1}=1,\; c_c \text{ odd},\; x_c=0,\; x_{c+1}=1,\; y_{c+1}=1) \iff t \equiv 3 \pmod 4$ with outgoing carry $c_{c+1} = \lfloor t/4 \rfloor$ even $\iff t \equiv 3 \pmod 8$, satisfied by exactly $\lfloor (q+2)/4 \rfloor$ values of $t$ with $\Pr(x_c=0, x_{c+1}=1) = 1/4$, yielding $c_2^{\mathrm{bulk}}(q, d) = \frac{\lfloor (q+2)/4 \rfloor}{8q}$.
   - By bulk Euler–Poincaré ($c_0^{\mathrm{bulk}} - c_1^{\mathrm{bulk}} + c_2^{\mathrm{bulk}} = 0$), for **every odd $q \ge 3$ and every odd $d \in \mathbb{Z}$**:
     $$\bigl(c_0^{\mathrm{bulk}},\; c_1^{\mathrm{bulk}},\; c_2^{\mathrm{bulk}}\bigr) = \left(\frac{q - 1}{8q},\; \frac{q - 1 + \lfloor (q + 2)/4 \rfloor}{8q},\; \frac{\lfloor (q + 2)/4 \rfloor}{8q}\right).$$
   Specifically:
   - **`3x+d` (`q = 3`):** $(1/12,\; 1/8,\; 1/24)$ with ratio $c_2 / c_0 = 1/2$ — the **unique maximum** of $c_2 / c_0$ across all odd $q \ge 3$. Because $q = 3$ uniquely forbids the $2\times 2$ checkerboard $\begin{pmatrix}0 & 1\\1 & 0\end{pmatrix}$, $(x_c, y_c, x_{c+1}) = (0, 1, 1)$ forces $c_c = 1 \implies c_{c+1} = 0 \implies y_{c+1} = 1$ with **probability $1$** (versus $2/3$ in vertical-rate-matched `SyncVM(3)`), multiplying $c_2^{\mathrm{bulk}}$ by an **exact factor of $3/2$** (`1/24` vs `1/36`) and $c_1^{\mathrm{bulk}}$ by `9/8` (`1/8` vs `1/9`) while leaving $c_0^{\mathrm{bulk}} = 1/12$ identical.
   - **Controls:** `5x+d` gives $(1/10, 1/8, 1/40)$; `7x+d` gives $(3/28, 1/7, 1/28)$; `F2[t]` gives $(1/8, 3/16, 1/16)$; `SyncVM(3)` gives $(1/12, 1/9, 1/36)$; `IID(1/2)` gives $(1/8, 5/32, 1/32)$.
   - **Complete Bulk $d$-Blindness:** Every bulk binary and smoothed 2D Morse density and persistence statistic depends strictly on the Haar $q$-carry automaton and is **100% invariant across all odd $d$** (`3x+1 == 3x-1 == 3x+5 == 3x-5`). $\square$

### 3.2 Computational Results — Part 2A: 1D Orbit Landscapes (`[C]`, `0` Errors)

**Table 2A-1 — High-Altitude 1D Collatz Orbit Morse Landscapes (`250,000` Steps/Map = `125` Seeds $\times$ `2,000` Steps in Exact `4096`-bit Registers):**

| Map / Control | $c_0 / N$ | $c_1 / N$ | Thm `[P2a]` | Euler Err | Mean Pers. | Frac($D_1 = 2 - \log_2 3$) | Frac($U_1 = \log_2 3 - 1$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 0.24956 | 0.24906 | `0.25000` | `0` | 1.17405 | 0.24944 (`0.25000`) | 0.28061 (`0.28125`) |
| `3x-1` | 0.25081 | 0.25031 | `0.25000` | `0` | 1.16885 | 0.25119 (`0.25000`) | 0.28227 (`0.28125`) |
| `3x+5` | 0.25019 | 0.24969 | `0.25000` | `0` | 1.17282 | 0.25220 (`0.25000`) | 0.27791 (`0.28125`) |
| `3x-5` | 0.24952 | 0.24902 | `0.25000` | `0` | 1.17143 | 0.24892 (`0.25000`) | 0.28472 (`0.28125`) |
| `3x+7` | 0.24959 | 0.24909 | `0.25000` | `0` | 1.17444 | 0.25101 (`0.25000`) | 0.27844 (`0.28125`) |
| `3x+13` | 0.24900 | 0.24850 | `0.25000` | `0` | 1.17027 | 0.24837 (`0.25000`) | 0.28435 (`0.28125`) |
| `5x+1` | 0.18807 | 0.18757 | `0.18750` | `0` | 2.22110 | 0.00000 | 0.00000 |
| `7x+1` | 0.18657 | 0.18607 | `0.18750` | `0` | 1.58983 | 0.00000 | 0.00000 |
| `F2[t]` | 0.25000 | 0.24950 | `0.25000` | `0` | 1.16624 | 0.24780 (`0.25000`) | 0.28627 (`0.28125`) |
| `SyncVM(3)` | 0.25044 | 0.24994 | `0.25000` | `0` | 1.16867 | 0.24922 (`0.25000`) | 0.28293 (`0.28125`) |
| `Geom(1/2)` RW | 0.25028 | 0.24978 | `0.25000` | `0` | 1.17311 | 0.25255 (`0.25000`) | 0.27812 (`0.28125`) |

All `6` `3x+d` maps, `F2[t]`, `SyncVM(3)`, and `Geom(1/2)` RW are statistically indistinguishable on every 1D Morse critical-cell and persistence observable (`[R]`).

### 3.3 Computational Results — Part 2B: 2D Cubical Space-Time Bit-Planes (`[C]`, `0` Errors)

**Table 2B-1 — Binary Indicator Morse Height $g_{\mathrm{bin}}(r,c) = (1-B[r,c], r, c)$ (`600` $\times$ `48x48` Patches/Map = `1,382,400` Vertices/Map):**

| Map / Control | $2\times 2$ CB Count | $c_{0,\mathrm{int}}$ (Thm `[P2b]`) | $c_{1,\mathrm{int}}$ (Thm `[P2b]`) | $c_{2,\mathrm{int}}$ (Thm `[P2b]`) | $c_2 / c_0$ | Excess$_{\mathrm{full}}/N$ | Euler Err |
|---|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | **`0`** | 0.08344 (`0.08333`) | 0.12537 (`0.12500`) | 0.04196 (`0.04167`) | 0.5028 | 0.25369 | `0` |
| `3x-1` | **`0`** | 0.08349 (`0.08333`) | 0.12521 (`0.12500`) | 0.04165 (`0.04167`) | 0.4988 | 0.25336 | `0` |
| `3x+5` | **`0`** | 0.08343 (`0.08333`) | 0.12500 (`0.12500`) | 0.04169 (`0.04167`) | 0.4997 | 0.25332 | `0` |
| `3x-5` | **`0`** | 0.08327 (`0.08333`) | 0.12498 (`0.12500`) | 0.04176 (`0.04167`) | 0.5015 | 0.25292 | `0` |
| `5x+1` | `133,061` | 0.09975 (`0.10000`) | 0.12477 (`0.12500`) | 0.02495 (`0.02500`) | 0.2501 | 0.25531 | `0` |
| `7x+1` | `94,631` | 0.10724 (`0.10714`) | 0.14295 (`0.14286`) | 0.03567 (`0.03571`) | 0.3326 | 0.29005 | `0` |
| `F2[t]` | `165,586` | 0.12489 (`0.12500`) | 0.18738 (`0.18750`) | 0.06254 (`0.06250`) | 0.5008 | 0.37450 | `0` |
| `SyncVM(3)` | `73,853` | 0.08325 (`0.08333`) | 0.11103 (`0.11111`) | 0.02779 (`0.02778`) | 0.3338 | 0.22731 | `0` |
| `IID(1/2)` | `164,992` | 0.12438 (`0.12500`) | 0.15582 (`0.15625`) | 0.03147 (`0.03125`) | 0.2530 | 0.31639 | `0` |

**Table 2B-2 — Smoothed $3\times 3$ Morse Landscape $g_{\mathrm{sm}}(r,c)$ (`600` $\times$ `48x48` Patches/Map):**

| Map / Control | $c_0 / N$ | $c_1 / N$ | $c_2 / N$ | Excess$/N$ | Mean 0D Pers. | Euler Err |
|---|---:|---:|---:|---:|---:|---:|
| `3x+1` | 0.07250 | 0.11422 | 0.04216 | 0.22844 | 2.0407 | `0` |
| `3x-1` | 0.07257 | 0.11405 | 0.04192 | 0.22810 | 2.0431 | `0` |
| `3x+5` | 0.07243 | 0.11376 | 0.04176 | 0.22751 | 2.0435 | `0` |
| `3x-5` | 0.07254 | 0.11426 | 0.04216 | 0.22853 | 2.0562 | `0` |
| `5x+1` | 0.08146 | 0.13141 | 0.05038 | 0.26282 | 1.7383 | `0` |
| `7x+1` | 0.07789 | 0.11881 | 0.04135 | 0.23762 | 1.7794 | `0` |
| `F2[t]` | 0.09228 | 0.13179 | 0.03995 | 0.26358 | 1.4617 | `0` |
| `SyncVM(3)` | 0.06754 | 0.11017 | 0.04306 | 0.22033 | 1.9329 | `0` |
| `IID(1/2)` | 0.08100 | 0.13172 | 0.05115 | 0.26345 | 1.6837 | `0` |

Both binary and smoothed 2D Morse landscapes cleanly separate `3x+d` from `SyncVM(3)`, `5x+1`, `7x+1`, `F2[t]`, and `IID(1/2)` via the $q = 3$ forbidden-checkerboard carry law (`MeanPers0D = 2.04` vs `1.93` / `1.68` / `1.46`), yet fail the `3x-1`/`3x+5`/`3x-5` control test completely (`100%` bulk $d$-blind, `[R]`).

---

## 4. Instrument 3 — Discrete Morse Complex of Cyclic Natural Visibility Flag Complexes $\mathrm{Cl}_{\le 3}(\mathrm{NVG}(\mathbf{v}))$ on Real Primitive Cycles (`[P3]`, `[C]`, `[R]`)

### 4.1 Proved Structural Theorem (`[P3]`)

**Theorem `[P3]` (Bit-Exact Cyclic-Rotation Invariance, 1D Cyclic Identity, Local-Minimum Visibility Blocking & Morse Homology Isomorphism on $\mathrm{Cl}_{\le 3}(\mathrm{NVG}(\mathbf{v}))$):**  
Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{j=0}^{L-1} v_j$) be a primitive (aperiodic) cyclic valuation word. Define the exact integer centered Vervaat altitude
$$\widetilde{H}_j = L \cdot \left(j S - L \sum_{r=0}^{j-1} v_r\right) - \sum_{u=0}^{L-1}\left(u S - L \sum_{r=0}^{u-1} v_r\right) \in \mathbb{Z},$$
the canonical cyclic vertex order $a \prec b \iff (\widetilde{H}_a, \mathrm{rot}_a(\mathbf{v})) <_{\mathrm{lex}} (\widetilde{H}_b, \mathrm{rot}_b(\mathbf{v}))$, the cyclic Natural Visibility Graph $\mathrm{NVG}(\mathbf{v})$ (edge $\{i, j\}$ iff either cyclic arc $i \to j$ or $j \to i$ satisfies exact strict visibility $\Delta(\widetilde{H}_{i+m} - \widetilde{H}_i) < m(\widetilde{H}_{i+\Delta} - \widetilde{H}_i)$ for all $1 \le m < \Delta$), and its $3$-skeleton flag complex $K_{\mathrm{cyc}} = \mathrm{Cl}_{\le 3}(\mathrm{NVG}(\mathbf{v}))$. Then:
1. **Bit-Exact Cyclic-Rotation Invariance:** Under any cyclic shift $j \mapsto (j + k) \bmod L$, $\widetilde{H}_j$ shifts verbatim without rounding error, $\mathrm{rot}_j(\mathbf{v})$ shifts verbatim, and because $\mathbf{v}$ is aperiodic, $\prec$ is a strict total order on $\{0, \dots, L-1\}$ equivariant under cyclic shifts. Hence $K_{\mathrm{cyc}}$, its canonical lower-star Forman matching $M(\prec)$, every critical-cell count $(c_0, c_1, c_2, c_3)$, its Morse-complex homology $\beta_p^{\mathrm{Morse}} \equiv \beta_p(K_{\mathrm{cyc}}; \mathbb{F}_2)$, Strong Morse inequalities, Euler characteristic $\chi(K_{\mathrm{cyc}})$, total Morse excess $\Delta_M$, and longest gradient $V$-path length are **bit-exact invariant across all $L$ cyclic rotations** while genuinely arrangement-sensitive across distinct permutations of $\mathbf{v}$.
2. **Exact 1D Cyclic-Path Identity:** On $C_L \subset \mathrm{NVG}(\mathbf{v})$, strict cyclic local minima and maxima under $\prec$ alternate around the cycle, giving
   $$c_0(C_L) = c_1(C_L) = \#\{\text{strict cyclic local maxima of } \prec\}, \qquad c_0(C_L) - c_1(C_L) = 0 = \chi(C_L).$$
3. **Local-Minimum Visibility Blocking (`[P3b]`):** No strict cyclic local minimum $v$ of $\widetilde{H}$ can be visible to any vertex $u$ with $\widetilde{H}_u < \widetilde{H}_v$: the chord from $(v, \widetilde{H}_v)$ to $(u, \widetilde{H}_u)$ slopes strictly downward from $v$, so at the immediately adjacent step $v \pm 1$ along either cyclic arc, the chord lies strictly below $\widetilde{H}_v < \widetilde{H}_{v \pm 1}$, deterministically blocked by $v \pm 1$. (And if $\widetilde{H}_u = \widetilde{H}_v$ with $u \prec v$, the chord is horizontal at height $\widetilde{H}_v < \widetilde{H}_{v \pm 1}$, still blocked by $v \pm 1$!) Therefore, $v$ has zero lower neighbors in $\mathrm{NVG}(\mathbf{v})$ iff $v$ is a strict cyclic local minimum of $C_L$:
   $$c_0\bigl(\mathrm{Cl}_{\le r}(\mathrm{NVG}(\mathbf{v})),\; \prec\bigr) \;\equiv\; c_0(C_L,\; \prec) \;\equiv\; c_1(C_L,\; \prec) \qquad (\forall r \ge 1).$$
4. **Empty Negative-$d$ Stratum A (`3x+d, d < 0`):** If $x_{\min} < |d|$ on a positive odd cycle of $3x - |d|$, then $3x_{\min} - |d| < 2x_{\min} \implies U_{3,-|d|}(x_{\min}) = (3x_{\min} - |d|)/2^{v} < x_{\min}$, contradicting minimality of $x_{\min}$. Hence Stratum A ($x_{\min} < |d|$) is unconditionally empty for all `3x+d` with $d < 0$. $\square$

### 4.2 Computational Results — Stratified Real-Cycle Discrete Morse Atlas (`[C]`, `0` Discrepancies)

Enumerating all primitive positive odd cycles ($L \ge 5$, $|d| \le 199$, $q \in \{3, 5, 7\}$, $\max L = 80$) yields **`409` real primitive cycles**:
- `3x+d, d > 0`: Stratum A = `92`, Stratum B = `41`.
- `3x+d, d < 0`: Stratum A = **`0`** (exact), Stratum B = `79`.
- `5x+d, d > 0`: Stratum A = `33`, Stratum B = `72`; `5x+d, d < 0`: Stratum A = `10`, Stratum B = `20`.
- `7x+d` (all): `62`.

Exact self-tests across all **`409` real cycles** and **`81,800` null complexes** (`100` $\mathcal{P}(\mathbf{v})$ + `100` $\mathcal{G}(L, S)$ per cycle):
- Forman acyclicity, Strong/Weak Morse inequalities, Euler–Poincaré, and exact $\beta_p^{\mathrm{Morse}} \equiv \beta_p(K_{\mathrm{cyc}}; \mathbb{F}_2)$: **`0` errors**.
- Local-Minimum Visibility Blocking (`[P3b]`): **`0 / 409` discrepancies** — and empirically **`0 / 409` cycles** exhibit any higher-dimensional Morse excess, so $\Delta_M(K_{\mathrm{cyc}}) = 2(c_1(C_L) - 1)$ holds identically on every real cycle in the atlas!
- Bit-exact cyclic-rotation invariance across all **`5,514` non-trivial shifts** and `8` observables: **`0` errors**, `max_diff = 0.000e+00`.
- Arrangement sensitivity (`# cycles with Var_P > 0` out of `409`): `c1_path/L: 389`, `f2/L: 403`, `f3/L: 403`, `c_tot/L: 395`, `excess/L: 389`, `chi_K: 359`, `betti1_K: 24`, `max_Vp: 395`.

**Table 3-1 — Stratified Stouffer $Z$-Scores vs Permutation Null $\mathcal{P}(\mathbf{v})$ (`100` Samples/Cycle):**

| Stratum | $N$ | `c1_p/L` | `f2/L` | `f3/L` | `c_tot/L` | `exc/L` | `chi_K` | `betti1_K` | `max_Vp` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0` StratA | 92 | -0.51 | +1.17 | +1.28 | +0.52 | -0.51 | -0.70 | -0.36 | +0.35 |
| **`3x+d d>0` StratB** | **41** | **+0.18** | **-0.70** | **-0.81** | **-0.82** | **+0.18** | **+1.29** | **+0.00** | **+1.70** |
| **`3x+d d<0` StratB** | **79** | **+1.38** | **-1.17** | **-1.30** | **-1.13** | **+1.38** | **+1.60** | **-0.33** | **+0.33** |
| `5x+d d>0` StratA | 33 | +0.96 | -1.07 | -1.04 | -1.03 | +0.96 | +0.87 | -0.14 | +0.72 |
| `5x+d d>0` StratB | 72 | -0.30 | +0.91 | +1.13 | +0.54 | -0.30 | -1.13 | +0.00 | -0.96 |
| `5x+d d<0` StratA | 10 | +1.42 | -0.32 | -0.38 | -0.08 | +1.42 | +1.15 | -0.65 | -0.99 |
| `5x+d d<0` StratB | 20 | -1.36 | +2.46 | +1.91 | +1.51 | -1.36 | -1.46 | +0.00 | -1.03 |
| `7x+d` all | 62 | -0.91 | +1.31 | +1.29 | +1.56 | -0.91 | -1.27 | +0.00 | -0.53 |

**Table 3-2 — Stratified Stouffer $Z$-Scores vs Uniform Composition Null $\mathcal{G}(L, S)$ (`100` Samples/Cycle):**

| Stratum | $N$ | `c1_p/L` | `f2/L` | `f3/L` | `c_tot/L` | `exc/L` | `chi_K` | `betti1_K` | `max_Vp` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0` StratA | 92 | -0.25 | +1.40 | +1.42 | +1.11 | -0.25 | -0.84 | -0.76 | -0.02 |
| **`3x+d d>0` StratB** | **41** | **+0.06** | **-0.85** | **-0.98** | **-0.77** | **+0.06** | **+1.23** | **+0.00** | **+1.90** |
| **`3x+d d<0` StratB** | **79** | **+1.05** | **-1.29** | **-1.45** | **-1.34** | **+1.05** | **+1.60** | **-0.17** | **+0.11** |
| `5x+d d>0` StratA | 33 | +0.49 | -1.07 | -1.09 | -1.21 | +0.49 | +1.05 | -0.20 | +1.02 |
| `5x+d d>0` StratB | 72 | +0.66 | +0.99 | +1.25 | +1.45 | +0.66 | -1.35 | -0.10 | -0.74 |
| `5x+d d<0` StratA | 10 | +0.62 | -0.38 | -0.51 | -0.54 | +0.62 | +1.06 | -0.51 | -1.20 |
| `5x+d d<0` StratB | 20 | -1.54 | +2.81 | +2.43 | +1.90 | -1.54 | -2.09 | +0.00 | -0.97 |
| `7x+d` all | 62 | -0.43 | +1.59 | +1.65 | +2.14 | -0.43 | -1.36 | -0.29 | -1.06 |

**Table 3-3 — Sample Real-Cycle Discrete Morse Complex Census (`3x+d` Stratum B, Illustrating Full Variability at Fixed $(L, S)$):**

| Map | $x_{\min}$ | $L$ | $S$ | $c_1(C_L)$ | $f_2$ | $f_3$ | $c_{\mathrm{tot}}$ | $\Delta_M$ | $\chi(K)$ | $\beta_1(K)$ | `max_Vp` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-193` | 5617 | 19 | 30 | 4 | 76 | 55 | 25 | 6 | -17 | 0 | 8 |
| `3x-193` | 3841 | 19 | 30 | 4 | 68 | 39 | 16 | 6 | -8 | 0 | 9 |
| `3x-193` | 6017 | 19 | 30 | 3 | 67 | 37 | 13 | 4 | -7 | 0 | 7 |
| `3x-193` | 4897 | 19 | 30 | 5 | 46 | 19 | 12 | 8 | -2 | 0 | 7 |
| `3x-193` | 4817 | 19 | 30 | 6 | 33 | 8 | 11 | 10 | 1 | 0 | 6 |
| `3x-193` | 6053 | 19 | 30 | 6 | 42 | 14 | 12 | 10 | 0 | 0 | 6 |
| `3x-185` | 1273 | 28 | 44 | 5 | 107 | 68 | 28 | 8 | -18 | 0 | 6 |
| `3x-181` | 3605 | 43 | 68 | 10 | 249 | 206 | 94 | 18 | -74 | 0 | 12 |
| `3x-181` | 5677 | 43 | 68 | 11 | 187 | 128 | 61 | 20 | -39 | 0 | 13 |
| `3x-179` | 211 | 5 | 6 | 1 | 3 | 0 | 1 | 0 | 1 | 0 | 3 |

Even at a single fixed map and $(L, S) = (19, 30)$ (`3x-193`), real Stratum B cycles span $c_1(C_L) \in [3, 6]$, $f_2 \in [33, 76]$, $f_3 \in [8, 55]$, $\Delta_M \in [4, 10]$, and $\chi \in [-17, +1]$, confirming that discrete Morse invariants on $\mathrm{Cl}_{\le 3}(\mathrm{NVG}(\mathbf{v}))$ impose no obstruction on real Collatz cycles (`[R]`).

---

## 5. Final Autopsy & Elimination Filter Verdict (`[R]`)

**Test `459` (`C432` — Discrete Morse Theory) is KILLED (`[R]`, `0` LOC Lean):**
1. **$2$-Adic Rigidity (`[P1a]`):** Full Syracuse flag complexes $\mathrm{Cl}(U(H_k^{(q,d)}))$ are universally collapsible cones ($c = (1, 0, \dots)$, $\Delta_M = 0$), and hub-punctured cores $\mathrm{Cl}(\widetilde{H}_k^{(q,d)})$ are locked bit-for-bit identically across all odd $(q, d)$ via Lagarias–Bernstein conjugacy, collapsing with zero coreduction Morse excess onto wedges of $\beta_1 = 1 - \chi$ circles.
2. **Prime-Affine $d$-Blindness (`[P1b]`):** Scaling $x \mapsto dx \bmod p$ locks every flag-complex Betti number and canonical Forman critical-cell count identically across `3x+1 == 3x-1 == 3x+5` ($p \nmid d$), matching random permutation Schreier flag complexes (`RandP`).
3. **1D & 2D Landscape $d$-Blindness (`[P2a]`, `[P2b]`):** 1D orbit Morse densities (`1/4` for $q=3$) and exact dual Dirac persistence spikes (`1/4` at $2-\log_2 3$, `9/32` at $\log_2 3 - 1$) collapse identically onto `Geom(1/2)` RW across all `3x+d`. In 2D aligned bit-planes, $q = 3$'s forbidden checkerboard produces a genuine exact $+50\%$ boost in critical $2$-cells (`1/24` vs `1/36` for `SyncVM(3)`), yet remains 100% bulk $d$-blind (`3x+1 == 3x-1 == 3x+5 == 3x-5`).
4. **Real-Cycle Null Collapse (`[P3]`):** Across all `409` real primitive cycles, every bit-exact rotation-invariant discrete Morse observable on $\mathrm{Cl}_{\le 3}(\mathrm{NVG}(\mathbf{v}))$ collapses to null on Stratum B (`max |Stouffer Z| <= 1.70` vs $\mathcal{P}(\mathbf{v})$, `<= 1.90` vs $\mathcal{G}(L, S)$).

No discrete Morse gradient, critical-cell hierarchy, Morse-complex boundary, or lower-star persistence mechanism can distinguish `3x+1` from its counterexample siblings; no Lean formalization is warranted.
