# Wave 192A Autopsy & Candidate Dossier #183 — Continents C433 & C434 (Elimination Filter Tests 460 & 461)

- **Status:** Both continents **KILLED (`[R]`, 0 LOC Lean)** under `docs/METHODOLOGY.md` Gate-0 fast-kill control falsification; independent strict-C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`) replay verified (`C433`: `10.63 s`, `0` discrepancies; `C434`: `10.91 s`, `0` discrepancies).
- **Part I — Continent C433 (Test 460):** Clifford Algebras, Spinors, Pin/Spin Groups ($\mathrm{Cl}_{p,q}$, Cartan–Dieudonné) & Discrete Dirac Operators (McKean–Singer Index, APS $\eta$-Invariant).
- **Part II — Continent C434 (Test 461):** Jordan Algebras, Euclidean Symmetric Cones ($\mathrm{Sym}_n^+$, Lorentz Spin Factors $\mathcal{L}_n$, Exceptional 27D Albert Algebra $H_3(\mathbb{O})$), Peirce Decompositions & Associators.

---

## Part I — Continent C433 (Test 460)

# Wave 192A-A (`C433`, Test `460`): Clifford Algebras, Spinors, Pin/Spin Groups, Geometric Algebra & Discrete Dirac Operators on Collatz Dynamics

**Continent:** `C433` — Clifford Algebras $\mathrm{Cl}_{p,q}$, Multivector Norms, Cartan–Dieudonné Reflections, $\mathrm{Spin}(3)$/$\mathrm{Spin}_0(2,1)$ Holonomy, Jordan–Wigner Fermionic Chirality ($\mathbb{C}\mathrm{l}_{2k}$), and Discrete Dirac–Kähler Operators ($D^2 = \mathcal{L}_0 \oplus \mathcal{L}_1$, McKean–Singer Supertrace, Atiyah–Patodi–Singer $\eta$-Invariant)  
**Elimination Filter Entry:** **Test `460` — `KILLED` (`[R]`, `0` LOC Lean)**  
**Verification Status:** All three strict-C11 instruments (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s` per binary) compiled cleanly and passed independent replay (`EXIT 0`, **`0` discrepancies**, total wall time **`10.76 s`**: `inst1` `0.40 s`, `inst2` `0.29 s`, `inst3` `8.56 s`).  
**Epistemic Legend:** `[P]` Proved mathematical theorem with complete proof below; `[C]` Exact / reproducible computational result (`0` self-test and theorem discrepancies); `[R]` Refuted / killed mechanism; `[H]` Structural interpretation / open note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `460` KILLED, `0` LOC Lean):** No Clifford-algebra multivector norm, Cartan–Dieudonné reflection decomposition, $\mathrm{Spin}_0(2,1)$ affine cocycle invariant, discrete Dirac–Kähler operator spectrum or McKean–Singer index, Jordan–Wigner fermionic chirality or fermion-number statistic, non-commuting $\mathrm{Spin}(3)$ / $\mathrm{Spin}(2,1)$ spinor walk or Furstenberg Lyapunov exponent, cyclic non-commuting spinor holonomy, or mass-deformed discrete Dirac spectral / APS $\eta$-invariant can obstruct nontrivial `3x+1` cycles or divergent orbits without failing mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+13`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM`, `Geom(1/2)` RW) and real-cycle null ensembles ($\mathcal{P}(\mathbf{v})$, $\mathcal{G}(L, S)$):
   - **$\mathrm{Spin}_0(2,1) \subset \mathrm{Cl}_{2,1}^0$ Affine Cocycle Collapse (`[P1a]`, `[C]`, `[R]`):** Lifting every Collatz step into $\mathrm{Spin}_0(2,1) \cong \mathrm{SL}_2(\mathbb{R})$ forces $N(u_L) \equiv +1$, Cartan–Dieudonné reflection length $\ell_{\mathrm{CD}}(u_L) \equiv 2$, and puts the entire $(d, \mathbf{v})$-dependence strictly inside the isotropic null bivector $\mathcal{N}_+ = \frac{1}{2}(e_{12} + e_{23})$ ($\mathcal{N}_+^2 = 0$, orthogonal to $e_{13}$). Every Lorentz- and conjugacy-invariant scalar ($\mathrm{Sc}(u_L)$, $\langle u_L \rangle_2^2$, boost rapidity, $\ell_{\mathrm{CD}}$) is **100% blind to both $d$ and the arrangement of $\mathbf{v}$**, while the non-invariant null coordinate merely flips sign under $d \mapsto -d$.
   - **Discrete Dirac–Kähler Modular Rigidity (`[P1b]`, `[C]`, `[R]`):** Exact supersymmetry $\{D, \Gamma\} = 0$ and Hodge decomposition $D^2 = \mathcal{L}_0 \oplus \mathcal{L}_1$ lock $\mathrm{tr}(\Gamma e^{-tD^2}) \equiv |V| - |E| = \beta_0 - \beta_1 = \chi(G)$ for all $t > 0$. By Lagarias–Bernstein conjugacy, the entire Dirac spectrum on $U(H_k^{(q,d)})$ ($k = 3..6$) is **bit-for-bit $(q,d)$-invariant across all `5` maps** (`max_diff = 1.95e-14`), with exact hub spectral radius $\sigma_{\max} = 2^{(k-1)/2}$. By prime scaling $\psi_d(x) = dx \bmod p$, the entire Dirac spectrum on $\mathcal{S}_p^{(q,d)}(4)$ ($p \in [11, 43]$) is **100% $d$-invariant across `3x+1 == 3x-1 == 3x+5`** (`max_diff = 1.20e-14`, $\beta_0 = 1$), with exact $\beta_0 = 1 + (p-1)/|\langle 2, q \rangle|$ jumps occurring solely at Abelian degenerations $p \mid d$ (including $\beta_0 = 3$ at Abelian QR primes $p = 23$ for $q = 3$, $p \in \{31, 41\}$ for $q = 5$, and $p = 31$ for $q = 7$).
   - **Jordan–Wigner Chirality & Non-Commuting Spinor Walks (`[P2a]`, `[P2b]`, `[C]`, `[R]`):** An exact bit-flipping involution locks the $\mathbb{C}\mathrm{l}_{2k}$ chirality flip rate to $\mathbb{P}(\Gamma_k \text{ flip}) \equiv 1/2$ and $\mathbb{E}[\Delta N_F^{\mathrm{comp}}] \equiv -1/2$ identically across all `9` maps (`45/45` exhaustive mod-$2^k$ sweeps, `0` discrepancies), while high-altitude `64`-bit orbits show exact bulk $d$-invariance ($\mathbb{E}[\Delta N_{F,\text{full}}] \approx \frac{1}{2}(\log_2 3 - 2) = -0.20752$, $\mathbb{P}(\Gamma_\infty \text{ flip}) \approx 0.500$ across all six `3x+d` maps; only carry-free $\mathbb{F}_2[t]$ exhibits an exact full-chirality conservation lock $\Gamma_\infty(x_t) \equiv -1$ for all $t \ge 1$, `0` flips across `198,000` steps). Valuation-driven non-commuting $\mathrm{Spin}(3)$ / $\mathrm{Spin}(2,1)$ walks collapse identically onto `Geom(1/2)` RW (`lam_Spin21 = 0.6774`, exact Haar mixing via $\rho_{1/2} = 0.7853$, $\rho_1 = 0.6824$). MSB-carry-driven 2-generator walks produce a sharp **`1.808x`** forbidden-`00` 2-step $\mathrm{Spin}(3)$ precession shift (`+0.38155` vs `+0.21116` for rate-matched `IID(B3)`) and an **`8.1%`** $\mathrm{Spin}(2,1)$ Furstenberg Lyapunov quench (`0.63741` vs `0.69353`), yet match all six `3x+d` maps and carry-rotation model `SyncVM(q=3)` to 4–5 decimal places (**100% bulk $d$-blind**).
   - **Stratified Real-Cycle Holonomy & Mass-Deformed Dirac Atlas (`[P3a]`, `[P3b]`, `[C]`, `[R]`):** Across all **`412` real primitive cycles** ($L \ge 5$, $|d| \le 199$: `212` `3x+d`, `138` `5x+d`, `62` `7x+d`; **`0`** in `3x+d, d<0` Stratum A) and all **`5,851` cyclic rotations**, all `8` rotation-invariant, genuinely arrangement-sensitive Clifford/Spinor/Dirac observables (`rot_disc = 0`, `max_rot_diff = 6.395e-14`) collapse completely into both permutation null $\mathcal{P}(\mathbf{v})$ and composition null $\mathcal{G}(L, S)$ across all `7` non-empty strata (`112` cells): **`3x+d` $\max|Z_{\mathcal{P}}| = 1.79$, $\max|Z_{\mathcal{G}}| = 2.23$**; **all strata $\max|Z_{\mathcal{P}}| = 2.17$, $\max|Z_{\mathcal{G}}| = 2.66$**.

2. **Six Unconditional Structural Theorems Proved & Verified to `0` Discrepancies (`[P1a]`–`[P3b]`):**
   - **`[P1a]`** Exact $\mathrm{Spin}_0(2,1) \subset \mathrm{Cl}_{2,1}^0$ Collatz cocycle closed form, null-bivector isolation of $(d, \mathbf{v})$, and explicit spacelike 2-reflection Cartan–Dieudonné factorization ($\ell_{\mathrm{CD}} \equiv 2$).
   - **`[P1b]`** Exact discrete Dirac supersymmetry, McKean–Singer index lock, universal-hub spectral radius $\sigma_{\max}(D(U(H_k))) = 2^{(k-1)/2}$, modular $(q,d)$-invariance on $U(H_k^{(q,d)})$, and prime Schreier $d$-invariance + Abelian $\beta_0 = 1 + (p-1)/|\langle 2, q \rangle|$ jump law on $\mathcal{S}_p^{(q,d)}(4)$.
   - **`[P2a]`** Exact Jordan–Wigner $\mathbb{C}\mathrm{l}_{2k}$ chirality flip theorem ($\mathbb{P}(\Gamma_k \text{ flip}) \equiv 1/2$, $\mathbb{E}[\Delta N_F^{\mathrm{comp}}] \equiv -1/2$, $\mathbb{E}[\Delta N_F^{\mathrm{Syr},k}] \equiv 0$) and the carry-free $\mathbb{F}_2[t]$ exact full-chirality conservation lock ($\Gamma_\infty(x_t) \equiv -1$ for all $t \ge 1$).
   - **`[P2b]`** Exponential Haar mixing of non-commuting $\mathrm{Spin}(3)$ rotor walks ($\rho_{1/2} = \sqrt{A^2 + \|\mathbf{B}\|_2^2} < 1$, $\rho_1 < 1$) and exact closed-form 2-step forbidden-`00` MSB-carry precession law with bulk $d$-blindness (`3x+d == SyncVM3`).
   - **`[P3a]`** Exact cyclic-rotation invariance of non-commuting $\mathrm{Spin}(3)$ / $\mathrm{Spin}_0(2,1)$ holonomy traces and exact Perron–Frobenius Fricke commutator-trace gap $\mathrm{Sc}(h_1^2 h_2^2) - \mathrm{Sc}((h_1 h_2)^2) = 2\sinh^2\eta_1 \sinh^2\eta_2 \sin^2(\beta_2 - \beta_1) > 0$.
   - **`[P3b]`** Exact rank-$(L-1)$ Cholesky $\ker(B)^\perp$ Dirac reduction, **Sylvester inertia lock** $\eta_0(D_m) \equiv 0$ and $\dim\ker(D_m) = \beta_1 + 1$ for every connected graph with zero-mean vertex mass, exact chiral cubic supertrace identity $\frac{1}{L}\mathrm{tr}(\Gamma D_m^3) = \frac{1}{L}\sum m_j^3 + \frac{1}{L}\sum \deg(j) m_j$, and staggered edge-mass inertia lifting.

---

## 1. Exact Algebraic Foundations & Self-Test Suite (`[P]`, `[C]`)

All three C11 instruments execute deterministic self-tests prior to any Collatz computation and exit nonzero on any discrepancy. Across the entire suite, **zero discrepancies** were observed:

| Instrument | Exact Benchmark / Algebraic Identity Verified | Reference | Computed / Max Error | Discrepancies |
|---|---|---:|---:|---:|
| Inst 1 | $\mathrm{Cl}_{0,3}, \mathrm{Cl}_{2,1}, \mathrm{Cl}_{3,0}$ associativity (`3 x 512 = 1536` basis triples) | `0` err | `0.00e+00` | `0` |
| Inst 1 | Reversion anti-automorphism $\widetilde{ab} = \tilde{b}\tilde{a}$ (`3 x 64 = 192` pairs) | `0` err | `0.00e+00` | `0` |
| Inst 1 | Even spinor norm scalarity & multiplicativity (`3 x 100` random pairs) | exact | `< 1e-12` | `0` |
| Inst 1 | Cartan–Dieudonné sandwich $v \mapsto -u v u^{-1}$ orthogonality (`3 x 100` trials) | exact | `< 1e-12` | `0` |
| Inst 1 | Exact isomorphism $\rho: M_2(\mathbb{R}) \xrightarrow{\sim} \mathrm{Cl}_{2,1}^0$ (`200` random matrix pairs) | exact | `2.290e-16` | `0` |
| Inst 2 | Jordan–Wigner $\mathbb{C}\mathrm{l}_6$ on $\mathbb{C}^8$: $\{\gamma_a, \gamma_b\} = 2\delta_{ab}I$, $\Gamma_3 = \mathrm{diag}((-1)^{s_2(x)})$ | `0` err | `0.00e+00` | `0` |
| Inst 2 | $\mathrm{Spin}(3)$ unit-norm preservation (`200,000` steps: raw / renormalized) | `1.0` | `6.00e-13` / `6.66e-16` | `0` |
| Inst 2 | Wigner-$D^{(j)}$ character orthogonality on Haar-$S^3$ ($j \in \{\frac{1}{2}, 1, \frac{3}{2}, 2\}$) | $\delta_{j,j'}$ | `3.04e-16` (exact quad) | `0` |
| Inst 2 | Transfer spectral gap $\rho_{1/2}, \rho_1$ & exact $\mathrm{tr}(T_j^2)$ identity | `0.785303, 0.682388` | `tr(T^2)_err = 3.89e-16` | `0` |
| Inst 3 | Fricke witness $(1,1,2,2)$ vs $(1,2,1,2)$ in $\mathrm{Spin}_0(2,1)$ | `0.05129829` | `err = 5.27e-16` | `0` |
| Inst 3 | Arrangement sensitivity on $L=6$ witness `(1,1,1,2,2,3)` vs `(1,2,1,2,1,3)` | `8/8` distinct | `8/8` (`red_err = 3.07e-15`) | `0` |
| Inst 3 | Full vs Cholesky $(2L-1)$-reduced $D_m$, McKean–Singer, Sylvester $\eta_0$, all `5,851` shifts (`412` cycles) | exact | `rot <= 6.40e-14`, `MS <= 4.55e-13` | `0` |

---

## 2. Instrument 1 — Exact $\mathrm{Spin}_0(2,1)$ Collatz Cocycle & Discrete Dirac Operators (`[P1a]`, `[P1b]`, `[C]`)

### 2.1 Proved Structural Theorems (`[P1a]`, `[P1b]`)

**Theorem `[P1a]` (Exact $\mathrm{Spin}_0(2,1) \subset \mathrm{Cl}_{2,1}^0$ Collatz Cocycle, Null-Bivector Isolation & Cartan–Dieudonné Rigidity):**  
Let $\mathrm{Cl}_{2,1}$ be generated by $e_1, e_2, e_3$ with $e_1^2 = e_2^2 = +1$, $e_3^2 = -1$, and even subalgebra $\mathrm{Cl}_{2,1}^0 = \mathrm{span}\{1, e_{12}, e_{13}, e_{23}\}$.
1. **Exact Isomorphism $\rho: M_2(\mathbb{R}) \xrightarrow{\sim} \mathrm{Cl}_{2,1}^0$:** Since $e_{13}^2 = e_{23}^2 = +1$, $e_{12}^2 = -1$, $e_{13}e_{23} = e_{12}$, $e_{13}e_{12} = e_{23}$, and $e_{23}e_{12} = -e_{13}$ match the split-Pauli algebra of $H = \mathrm{diag}(1,-1)$, $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, $J = \begin{pmatrix}0&1\\-1&0\end{pmatrix}$, the linear map
   $$\rho\!\begin{pmatrix}a & b \\ c & w\end{pmatrix} = \frac{a+w}{2} + \frac{b-c}{2} e_{12} + \frac{a-w}{2} e_{13} + \frac{b+c}{2} e_{23}$$
   is an algebra isomorphism satisfying $N(\rho(M)) := \rho(M)\widetilde{\rho(M)} = \det(M)$ and restricting to $\mathrm{SL}_2(\mathbb{R}) \xrightarrow{\sim} \mathrm{Spin}_0(2,1)$.
2. **Exact Length-$L$ Multivector Formula & Null-Bivector Split:** For any odd $q \ge 3$, $d \in \mathbb{Z}$, and length-$L$ valuation word $\mathbf{v} = (v_0, \dots, v_{L-1})$ with $S = \sum_{j=0}^{L-1} v_j$, let $A_{q,d,v} = (q 2^v)^{-1/2}\begin{pmatrix}q & d \\ 0 & 2^v\end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$ and $u_L(\mathbf{v}) = \rho(A_{q,d,v_{L-1}})\cdots\rho(A_{q,d,v_0}) \in \mathrm{Spin}_0(2,1)$. Setting $\alpha_L = \frac{1}{2}(L\ln q - S\ln 2)$ and $C_q(\mathbf{v}) = \sum_{j=0}^{L-1} q^{L-1-j} 2^{\sum_{i<j} v_i}$, induction on $L$ gives:
   $$u_L(\mathbf{v}) = \cosh(\alpha_L) + \sinh(\alpha_L)\, e_{13} + \frac{d\cdot C_q(\mathbf{v})}{\sqrt{q^L 2^S}}\,\mathcal{N}_+, \qquad \mathcal{N}_+ := \frac{e_{12} + e_{23}}{2}.$$
   Because $\mathcal{N}_+^2 = \frac{1}{4}(e_{12}^2 + e_{23}^2 + e_{12}e_{23} + e_{23}e_{12}) = 0$ and $\{e_{13}, \mathcal{N}_+\} = 0$, we have:
   - Spinor norm $N(u_L) = u_L\tilde{u}_L \equiv \cosh^2(\alpha_L) - \sinh^2(\alpha_L) \equiv +1$ identically;
   - Grade-$0$ scalar $\mathrm{Sc}(u_L) = \cosh\!\left(\frac{1}{2}(S\ln 2 - L\ln q)\right)$ and bivector square $\langle u_L \rangle_2^2 = \sinh^2(\alpha_L)$ are **100% independent of $d$ and of the permutation/arrangement of $\mathbf{v}$**;
   - The entire $(d, \mathbf{v})$-dependence sits inside the null bivector $\mathcal{N}_+$, undergoing exact sign reflection $\mathcal{N}_+$-coeff $\mapsto -\mathcal{N}_+$-coeff under $d \mapsto -d$.
3. **Explicit Cartan–Dieudonné 2-Reflection Rigidity ($\ell_{\mathrm{CD}}(u_L) \equiv 2$):** For every $L \ge 1$ and odd $q \ge 3$, $q^L \neq 2^S$, so $s := \sinh(\alpha_L) \neq 0$ and $u_L \neq \pm 1$. Let $\nu := \frac{d C_q(\mathbf{v})}{2\sqrt{q^L 2^S}}$. The Hodge-dual axis $v_* = \langle u_L \rangle_2 e_{123} = \nu e_1 - s e_2 - \nu e_3$ is fixed by $v \mapsto u_L v \tilde{u}_L$. Defining the explicit spacelike unit vector $w_2 = x_2 e_1 + y_2 e_2 + z_2 e_3 \in v_*^\perp$ with $x_2 = \frac{1}{2}(s + (1-\nu^2)/s)$, $y_2 = \nu$, $z_2 = \frac{1}{2}(s - (1-\nu^2)/s)$, we have $\langle v_*, w_2 \rangle_{2,1} = \nu(x_2 + z_2) - s y_2 = 0$ and $w_2^2 = x_2^2 + y_2^2 - z_2^2 = s(x_2 - z_2) + \nu^2 = +1$. Thus $w_1 := u_L w_2$ has zero grade-$3$ part ($w_1 \in \mathbb{R}^{2,1}$), satisfies $w_1^2 = u_L w_2^2 \tilde{u}_L = +1$, and yields exact 2-reflection factorization $u_L = w_1 w_2$ ($\tau_{w_1} \circ \tau_{w_2}(v) = u_L v \tilde{u}_L$). Since $\det(\mathrm{Ad}(u_L)) = +1$ and $u_L \neq \pm 1$, $\ell_{\mathrm{CD}}(u_L) = 2$ identically. $\square$

**Theorem `[P1b]` (Exact Discrete Dirac–Kähler Supersymmetry, McKean–Singer Lock & Modular/Prime-Schreier Rigidity):**  
Let $G = (V, E)$ be any finite simple undirected graph with $|V| = n$, $|E| = m$, oriented incidence matrix $B \in \mathbb{R}^{n \times m}$, discrete Dirac operator $D = \begin{pmatrix}0 & B \\ B^T & 0\end{pmatrix}$, and chiral grading $\Gamma = \mathrm{diag}(+I_n, -I_m)$.
1. **Supersymmetry, Pairing & McKean–Singer Index:** $\{D, \Gamma\} = 0$ identically and $D^2 = \mathcal{L}_0 \oplus \mathcal{L}_1$ where $\mathcal{L}_0 = B B^T$ and $\mathcal{L}_1 = B^T B$. Every nonzero eigenvalue $\lambda$ of $D$ pairs with $-\lambda$ via $\psi \mapsto \Gamma\psi$, yielding exact nonzero spectrum $\{\pm \sigma_j(B) : 1 \le j \le n - \beta_0\}$ with $\sigma_j(B) = \sqrt{\mu_j(\mathcal{L}_0)} > 0$. Reversing edge $r$ conjugates $D$ by a diagonal sign matrix commuting with $\Gamma$, leaving $\mathrm{spec}(D)$ invariant. Since $\dim\ker\mathcal{L}_0 = \beta_0$ and $\dim\ker\mathcal{L}_1 = m - n + \beta_0 = \beta_1$, all nonzero modes cancel in the supertrace:
   $$\mathrm{tr}(\Gamma e^{-tD^2}) = \mathrm{tr}(e^{-t\mathcal{L}_0}) - \mathrm{tr}(e^{-t\mathcal{L}_1}) \equiv \beta_0(G) - \beta_1(G) = |V| - |E| = \chi(G) \qquad \forall\, t > 0.$$
2. **Universal $(q,d)$-Invariance & Hub Spectral Radius on $U(H_k^{(q,d)})$:** By the Lagarias–Bernstein $k$-step Terras parity bijection, $\vec{H}_k^{(q,d)} \cong \vec{H}_k^{\mathrm{univ}}$ for all odd $(q, d)$, so their simple undirected shadows $U(H_k^{(q,d)})$ are isomorphic and share an identical Dirac spectrum across all maps. Because $U(H_k)$ contains the universal dominating hub $r_0 = 1$ (degree $N - 1$, $N = 2^{k-1}$), $\lambda_{\max}(\mathcal{L}_0) = N$ identically, locking the exact Dirac spectral radius to $\sigma_{\max}(D(U(H_k))) = \sqrt{2^{k-1}} = 2^{(k-1)/2}$.
3. **Prime Schreier $d$-Invariance & Abelian QR $\beta_0$-Jump Law on $\mathcal{S}_p^{(q,d)}(4)$:** For every odd prime $p \nmid qd$, the scaling bijection $\psi_d(x) = dx \bmod p$ conjugates $\mathcal{S}_p^{(q,1)}(4) \cong \mathcal{S}_p^{(q,d)}(4)$, locking all Dirac invariants identically across `3x+1`, `3x-1`, and `3x+5`. Moreover, $[g_1, g_2](x) = x + d/4 \pmod p$ generates the transitive translation group $\mathbb{Z}/p\mathbb{Z}$, forcing $\beta_0(\mathcal{S}_p^{(q,d)}(4)) \equiv 1$. At the Abelian degeneration $p \mid d$, vertex $0$ is isolated while $\mathbb{F}_p^\times$ partitions into cosets of $\langle q 2^{-1}, q 2^{-2}, q 2^{-3}, q 2^{-4}\rangle = \langle 2, q \rangle \le \mathbb{F}_p^\times$, yielding the exact component jump:
   $$\beta_0\bigl(\mathcal{S}_p^{(q,0)}(4)\bigr) = 1 + \frac{p - 1}{|\langle 2, q \rangle_{\mathbb{F}_p^\times}|} \ge 2,$$
   with strict jump to $\beta_0 \ge 3$ whenever $\langle 2, q \rangle \subsetneq \mathbb{F}_p^\times$ (in particular at Abelian quadratic-residue primes where both $2, q \in \mathrm{QR}_p$). $\square$

### 2.2 Computational Results — Parts 1A & 1B (`[C]`, `0` Discrepancies)

**Part 1A Verification (`1,260` checks across `7` maps and $L \in \{1,2,3,5,8,12\}$):** `disc = 0`, `max_formula_err = 1.586e-15`, `max_norm_err = 1.609e-15`, `max_cd_err = 4.183e-14`, `max_d_sign_err = 0.000e+00`.

**Table 1A-1 — Witness Permutations of $\mathbf{v} \in \mathcal{P}(1, 1, 2, 3)$ ($L = 4, S = 7$):**

| Map | Word $\mathbf{v}$ | $\mathrm{Sc}(u_L)$ | $e_{13}$-boost | Null $\mathcal{N}_+$ coeff | $\langle u_L \rangle_2^2$ | $N(u_L)$ | $\ell_{\mathrm{CD}}$ |
|---|---|---:|---:|---:|---:|---:|---:|
| `3x+1` | `(1,1,2,3)` / `(1,2,1,3)` / `(3,2,1,1)` | `1.026287` | `-0.230792` | `+0.716928` / `+0.834779` / `+2.543620` | `0.053265` | `1.000000` | `2` |
| `3x-1` | `(1,1,2,3)` / `(1,2,1,3)` / `(3,2,1,1)` | `1.026287` | `-0.230792` | `-0.716928` / `-0.834779` / `-2.543620` | `0.053265` | `1.000000` | `2` |
| `3x+5` | `(1,1,2,3)` / `(1,2,1,3)` / `(3,2,1,1)` | `1.026287` | `-0.230792` | `+3.584639` / `+4.173894` / `+12.718101` | `0.053265` | `1.000000` | `2` |
| `5x+1` | `(1,1,2,3)` / `(1,2,1,3)` / `(3,2,1,1)` | `1.331129` | `+0.878580` | `+0.745998` / `+0.816708` / `+1.941008` | `0.771903` | `1.000000` | `2` |
| `7x+1` | `(1,1,2,3)` / `(1,2,1,3)` / `(3,2,1,1)` | `2.280961` | `+2.050069` | `+0.874864` / `+0.925372` / `+1.845332` | `4.202781` | `1.000000` | `2` |

**Table 1B-1 — Discrete Dirac Operators on $U(H_k^{(q,d)})$ ($k = 3..6$, `5` maps: `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):**

| $k$ | $|V|$ | $|E|$ | $\beta_0$ | $\beta_1$ | $\chi = |V|-|E|$ | Dirac Gap | $\sigma_{\max} = 2^{(k-1)/2}$ | SpecEnt | Max MS Err | Max Map Diff |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `4` | `6` | `1` | `3` | `-2` | `2.000000` | `2.000000` | `1.791759` | `2.89e-15` | `0.00e+00` |
| `4` | `8` | `22` | `1` | `15` | `-14` | `1.875848` | `2.828427` | `2.593886` | `4.44e-14` | `6.66e-15` |
| `5` | `16` | `65` | `1` | `50` | `-49` | `2.016817` | `4.000000` | `3.313108` | `1.42e-13` | `8.88e-15` |
| `6` | `32` | `171` | `1` | `140` | `-139` | `2.103245` | `5.656854` | `3.978503` | `7.39e-13` | `1.95e-14` |

**Table 1B-2 — Discrete Dirac Operators on Prime Schreier Graphs $\mathcal{S}_p^{(q,d)}(4)$ ($p \in [11, 43]$, `80` graphs, `0` discrepancies, `max_MS_err = 5.826e-13`):**

| $p$ | $|E|_3$ | $\beta_0$ | $\chi_3$ | `Gap(3x+d)` | `Gap(5x+1)` | `Gap(7x+1)` | `A3` $\beta_0$ (`|<2,3>|`) | `A5` $\beta_0$ (`|<2,5>|`) | `A7` $\beta_0$ | `max dDiff(3)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `11` | `30` | `1` | `-19` | `1.69049` | `1.78780` | `1.69049` | `2` (`10`) | `2` (`10`) | `2` | `3.11e-15` |
| `13` | `40` | `1` | `-27` | `1.80519` | `1.48108` | `1.61845` | `2` (`12`) | `2` (`12`) | `2` | `4.00e-15` |
| `17` | `56` | `1` | `-39` | `1.65431` | `1.65431` | `1.77778` | `2` (`16`) | `2` (`16`) | `2` | `4.22e-15` |
| `19` | `57` | `1` | `-38` | `1.43802` | `1.55409` | `1.63398` | `2` (`18`) | `2` (`18`) | `2` | `4.44e-15` |
| **`23`** | `81` | `1` | `-58` | `1.78728` | `1.55883` | `1.35420` | **`3` (`11`)** | `2` (`22`) | `2` | `7.55e-15` |
| `29` | `103` | `1` | `-74` | `1.67622` | `1.58373` | `1.66305` | `2` (`28`) | `2` (`28`) | `2` | `7.99e-15` |
| **`31`** | `111` | `1` | `-80` | `1.46448` | `1.56671` | `1.51703` | `2` (`30`) | **`3` (`15`)** | **`3`** | `1.13e-14` |
| `37` | `135` | `1` | `-98` | `1.48057` | `1.55148` | `1.52217` | `2` (`36`) | `2` (`36`) | `2` | `1.20e-14` |
| **`41`** | `151` | `1` | `-110` | `1.50823` | `1.55754` | `1.65997` | `2` (`40`) | **`3` (`20`)** | `2` | `1.18e-14` |
| `43` | `159` | `1` | `-116` | `1.57485` | `1.46339` | `1.63203` | `2` (`42`) | `2` (`42`) | `2` | `9.77e-15` |

---

## 3. Instrument 2 — Jordan–Wigner Chirality & Non-Commuting $\mathrm{Spin}(3)$/$\mathrm{Spin}(2,1)$ Walks (`[P2a]`, `[P2b]`, `[C]`)

### 3.1 Proved Structural Theorems (`[P2a]`, `[P2b]`)

**Theorem `[P2a]` (Exact Jordan–Wigner $\mathbb{C}\mathrm{l}_{2k}$ Chirality Flip Law & $\mathbb{F}_2[t]$ Full-Chirality Conservation Lock):**  
Identify $\mathbb{C}^{2^k}$ with the spinor Fock module of $\mathbb{C}\mathrm{l}_{2k}$ via Jordan–Wigner generators $\gamma_{2j} = Z^{\otimes j}\otimes X\otimes I^{\otimes(k-1-j)}$, $\gamma_{2j+1} = Z^{\otimes j}\otimes Y\otimes I^{\otimes(k-1-j)}$, fermion number $N_F(x) = s_2(x \bmod 2^k)$, and chirality $\Gamma_k(x) = (-i)^k \gamma_0\cdots\gamma_{2k-1}|x\rangle = (-1)^{s_2(x \bmod 2^k)}$.
1. **Exact Mod-$2^k$ Compressed Step Law:** For every odd $q, d$ (and carry-free $\mathbb{F}_2[t]$) and every $k \ge 1$, let $x$ be uniform on odd residues $(\mathbb{Z}/2^{k+1}\mathbb{Z})^\times$ and $T_{\mathrm{odd}}(x) = \frac{qx+d}{2} \bmod 2^k$. Consider the fixed-point-free involution $\tau(x) = x + 2^k \pmod{2^{k+1}}$. Then $\tau(x) \equiv x \pmod{2^k}$ preserves $\Gamma_k(x)$, whereas $T_{\mathrm{odd}}(\tau(x)) \equiv T_{\mathrm{odd}}(x) + q\cdot 2^{k-1} \equiv T_{\mathrm{odd}}(x) \oplus 2^{k-1} \pmod{2^k}$ (since $q$ is odd), flipping bit $k-1$ and negating $\Gamma_k(T_{\mathrm{odd}}(x))$. Pairing $\{x, \tau(x)\}$ proves identically:
   $$\mathbb{P}\bigl(\Gamma_k(T_{\mathrm{odd}}(x)) = -\Gamma_k(x)\bigr) \equiv \frac{1}{2}, \qquad \mathbb{E}\bigl[s_2(T_{\mathrm{odd}}(x)) - s_2(x \bmod 2^k)\bigr] = \frac{k}{2} - \frac{k+1}{2} \equiv -\frac{1}{2}.$$
2. **Exact $2$-Adic Haar Syracuse Law:** On $(\mathbb{Z}_2^\times, \mu_{\mathrm{Haar}})$ for every $k \ge 2$, the measure-preserving involution $\tilde{\tau}(x) = x + 2^{k + v_2(qx+d) - 1}$ preserves both $x \bmod 2^k$ and $v_2(qx+d)$ while flipping bit $k-1$ of $U(x) \bmod 2^k$, yielding $\mathbb{P}_{\mu_{\mathrm{Haar}}}(\Gamma_k(U(x)) = -\Gamma_k(x)) \equiv 1/2$ and $\mathbb{E}[\Delta N_F^{\mathrm{Syr},k}] \equiv 0$. On high-altitude full-integer Syracuse orbits, the mean bit-length drift $\log_2 q - 2$ yields $\mathbb{E}[\Delta N_{F,\mathrm{full}}] \approx \frac{1}{2}(\log_2 q - 2)$ identically across all $d$.
3. **Carry-Free $\mathbb{F}_2[t]$ Full-Chirality Conservation Lock:** For any polynomial $x(t) \in \mathbb{F}_2[t]$ with $x(0) = 1$, $y(t) = (t+1)x(t) + 1$ evaluates at $t = 1$ to $y(1) = 0\cdot x(1) + 1 \equiv 1 \pmod 2$. Dividing by $t^v$ preserves evaluation at $t = 1$ ($1^v = 1$), so $s_2(U_{\mathbb{F}_2[t]}(x)) \equiv U_{\mathbb{F}_2[t]}(x)(1) \equiv 1 \pmod 2$ identically. Hence **for every $t \ge 1$, full-integer chirality is strictly conserved at $\Gamma_\infty(x_t) \equiv -1$** (`0` flips after step $0$), whereas integer carry propagation immediately breaks this conservation law to $\mathbb{P}(\Gamma_\infty \text{ flip}) = 1/2$ across all integer Collatz maps. $\square$

**Theorem `[P2b]` (Exponential $\mathrm{Spin}(3)$ Haar Mixing, Exact Transfer Gap & Forbidden-`00` MSB-Carry Precession Law):**  
Let $r_1, r_2, r_3 \in \mathrm{Spin}(3) \subset \mathrm{Cl}_{0,3}^0$ be orthogonal-axis rotors with irrational angles $(\theta_1, \theta_2, \theta_3) = (\sqrt{2}, \sqrt{3}, \sqrt{5})$.
1. **Exponential Haar Mixing (`Geom(1/2)` Valuation Walk):** For i.i.d. weights $(p_1, p_2, p_3) = (1/2, 1/4, 1/4)$ ($v = 1, v = 2, v \ge 3$), the spin-$j$ transfer operator $T_j = \sum_{k=1}^3 p_k D^{(j)}(r_k)$ satisfies $\mathbb{E}[\chi_j(R_t)] = \mathrm{tr}(T_j^t)$ with strict spectral contraction $\rho_j = \|T_j\|_2 < 1$ for every $j > 0$ (no shared eigenvector ray across orthogonal axes). For $j = 1/2$, $T_{1/2} = A I - i \mathbf{B}\cdot\boldsymbol{\sigma}$ is normal with exact norm $\rho_{1/2} = \sqrt{A^2 + \|\mathbf{B}\|_2^2} = 0.785303 < 1$; for $j = 1$, $\rho_1 = \|\sum_k p_k \mathrm{Ad}(r_k)\|_2 = 0.682388 < 1$. Hence $|\mathbb{E}[\chi_j(R_t)]| \le (2j+1)\rho_j^t \to 0$ exponentially fast, and every valuation-driven Collatz map collapses identically onto `Geom(1/2)` RW.
2. **Exact 2-Step MSB-Carry Precession Law & Bulk $d$-Blindness:** In the 2-rotor MSB-carry walk ($r_1$ for $c_t = 0$, $r_2$ for $c_t = 1$), orthogonality of axes gives $\mathrm{Sc}(r_1^2) = \cos\theta_1$, $\mathrm{Sc}(r_2^2) = \cos\theta_2$, and $\mathrm{Sc}(r_1 r_2) = \mathrm{Sc}(r_2 r_1) = \cos(\theta_1/2)\cos(\theta_2/2)$. For any stationary binary stream with $p = P(c_t=1)$ and $q_{00} = P(00)$,
   $$\mathbb{E}\bigl[\mathrm{Sc}(R_{t+2}\tilde{R}_t)\bigr] = q_{00}\cos\theta_1 + 2(1 - p - q_{00})\cos\frac{\theta_1}{2}\cos\frac{\theta_2}{2} + (2p - 1 + q_{00})\cos\theta_2.$$
   For bulk `3x+d` ($x_t \gg |d|$), $c_t = 0 \iff m_t \in [1, 4/3) \implies m_{t+1} = \frac{3}{2}m_t \in [3/2, 2) \implies c_{t+1} = 1$, deterministically forcing $q_{00} = 0$, $p = \log_2 3 - 1$, $\mathrm{corr}_1 = -(2 - \log_2 3)/(\log_2 3 - 1) = -0.70951$, and exact 2-step precession `0.381556` — **`1.808x`** higher than rate-matched `IID(B3)` (`0.211078`) — identically across all $d$ and identical to the pure Weyl rotation model `SyncVM(q=3)`. $\square$

### 3.2 Computational Results — Parts 2A & 2B (`[C]`, `0` Discrepancies)

**Table 2A-1 — Jordan–Wigner $\mathbb{C}\mathrm{l}_{2k}$ Chirality: Exhaustive Mod-$2^k$ (`45/45` exact sweeps, `disc = 0`) & High-Altitude `64`-Bit Orbits (`200,000` steps/map):**

| Map | Exh `P(flip)` ($k=4..12$) | Exh $\mathbb{E}[\Delta N_F^{\mathrm{comp}}]$ | Exh `Corr(k12)` | Orbit `P(flip16)` | Orbit $\mathbb{E}[\Delta N_{F,16}]$ | Orbit `P(flipAll)` | Orbit $\mathbb{E}[\Delta N_{F,\text{all}}]$ | Theory $\frac{1}{2}(\log_2 q - 2)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `0.500000` | `-0.500000` | `+0.35785` | `0.50311` | `+0.00082` | `0.49989` | `-0.20802` | `-0.20752` |
| `3x-1` | `0.500000` | `-0.500000` | `+0.24174` | `0.49787` | `+0.00087` | `0.49916` | `-0.20474` | `-0.20752` |
| `3x+5` | `0.500000` | `-0.500000` | `+0.24191` | `0.50005` | `+0.00054` | `0.50004` | `-0.21088` | `-0.20752` |
| `3x-5` | `0.500000` | `-0.500000` | `+0.00986` | `0.49999` | `-0.00070` | `0.50231` | `-0.21200` | `-0.20752` |
| `3x+7` | `0.500000` | `-0.500000` | `+0.18394` | `0.49977` | `+0.00092` | `0.49989` | `-0.20545` | `-0.20752` |
| `3x+13` | `0.500000` | `-0.500000` | `+0.27115` | `0.50016` | `-0.00002` | `0.50055` | `-0.20858` | `-0.20752` |
| `5x+1` | `0.500000` | `-0.500000` | `+0.09401` | `0.49916` | `-0.00042` | `0.49856` | `+0.15721` | `+0.16096` |
| `7x+1` | `0.500000` | `-0.500000` | `+0.24327` | `0.50118` | `+0.00067` | `0.49991` | `+0.39967` | `+0.40368` |
| `F2[t]` | `0.500000` | `-0.500000` | `-0.08704` | `0.49964` | `-0.00035` | **`0.00502`**\* | `-0.50694` | `-0.50000` |
| `IID(1/2)` | `0.500000` | `-0.500000` | `0.00000` | `0.49850` | `+0.00046` | `0.49801` | `-0.00003` | `+0.00000` |

*\*`F2[t]` full-chirality conservation check: `0` flips across all `198,000` steps with $t \ge 1$; the `0.00502` rate comes exclusively from the `~1,000 / 200,000` initial $t = 0$ steps of even-popcount seeds locking permanently onto $\Gamma_\infty \equiv -1$.*

**Table 2B-1 — Valuation-Driven 3-Generator $\mathrm{Spin}(3)$ & Hyperbolic $\mathrm{Spin}_0(2,1)$ Walk (`200,000` steps/ensemble, `max_step_norm_drift = 8.88e-16`):**

| Ensemble | $\mathbb{E}[\chi_{1/2}]$ | $\mathbb{E}[\chi_1]$ | $\mathbb{E}[\chi_{3/2}]$ | $\mathbb{E}[\chi_2]$ | $\mathbb{E}[\mathrm{Sc}_{\text{2-step}}]$ | $\lambda_{\mathrm{Spin}(2,1)}^{\mathrm{val}}$ |
|---|---:|---:|---:|---:|---:|---:|
| `3x+1` | `+0.00049` | `+0.00068` | `-0.00113` | `-0.00019` | `0.231072` | `0.677968` |
| `3x-1` | `-0.00134` | `-0.00007` | `-0.00042` | `-0.00425` | `0.232717` | `0.676694` |
| `3x+5` | `+0.00081` | `-0.00426` | `-0.00308` | `+0.00357` | `0.232010` | `0.676942` |
| `3x-5` | `-0.00011` | `-0.00034` | `-0.00239` | `-0.00175` | `0.232465` | `0.676767` |
| `3x+7` | `-0.00159` | `-0.00098` | `+0.00202` | `+0.00113` | `0.231806` | `0.677337` |
| `3x+13` | `+0.00158` | `+0.00404` | `-0.00066` | `-0.00077` | `0.233184` | `0.676833` |
| `5x+1` | `+0.00294` | `-0.00036` | `-0.00004` | `+0.00116` | `0.231060` | `0.677663` |
| `7x+1` | `+0.00378` | `-0.00193` | `-0.00380` | `+0.00006` | `0.232494` | `0.677598` |
| `F2[t]` | `+0.00161` | `+0.00213` | `+0.00003` | `-0.00153` | `0.232519` | `0.677270` |
| `SyncVM3` | `+0.00072` | `+0.00012` | `-0.00177` | `-0.00417` | `0.231485` | `0.678265` |
| `Geom(1/2)` | `-0.00451` | `-0.00042` | `-0.00081` | `-0.00229` | `0.232390` | `0.676994` |

**Table 2B-2 — MSB-Carry-Driven 2-Generator $\mathrm{Spin}(3)$ & Hyperbolic $\mathrm{Spin}_0(2,1)$ Walk (`200,000` steps/ensemble):**

| Ensemble | $P(c=1)$ | $\mathrm{corr}_1$ | $P(00)$ | $\mathbb{E}[\chi_{1/2}]$ | $\mathbb{E}[\chi_1]$ | $\mathbb{E}[\mathrm{Sc}_{\text{2-step}}]$ | $\lambda_{\mathrm{Spin}(2,1)}^{\mathrm{carry}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `0.58495` | **`-0.70967`** | **`0.00000`** | `-0.00063` | `+0.00200` | **`+0.381595`** | **`0.637390`** |
| **`3x-1`** | `0.58498` | **`-0.70947`** | **`0.00000`** | `-0.00122` | `-0.00362` | **`+0.381539`** | **`0.637408`** |
| **`3x+5`** | `0.58498` | **`-0.70945`** | **`0.00000`** | `-0.00070` | `+0.00659` | **`+0.381536`** | **`0.637411`** |
| **`3x-5`** | `0.58499` | **`-0.70976`** | **`0.00000`** | `-0.00079` | `+0.00394` | **`+0.381572`** | **`0.637406`** |
| **`3x+7`** | `0.58498` | **`-0.70937`** | **`0.00000`** | `-0.00119` | `+0.00052` | **`+0.381523`** | **`0.637413`** |
| **`3x+13`** | `0.58497` | **`-0.70939`** | **`0.00000`** | `-0.00090` | `+0.00417` | **`+0.381529`** | **`0.637412`** |
| **`SyncVM3`** | `0.58496` | **`-0.70929`** | **`0.00000`** | `-0.00110` | `+0.00079` | **`+0.381526`** | **`0.637405`** |
| `5x+1` | `0.32196` | `-0.47484` | `0.35609` | `-0.00018` | `+0.01342` | `+0.372676` | `0.599601` |
| `7x+1` | `0.80740` | `-0.23883` | `0.00000` | `-0.00092` | `+0.02166` | `+0.091043` | `0.770185` |
| `F2[t]` | `0.00000` | `+0.00000` | `1.00000` | `-0.00264` | **`+1.00044`** | `+0.155944` | `0.699653` |
| `Geom(1/2)` | `0.50053` | `-0.00162` | `0.24912` | `+0.00226` | `-0.00327` | `+0.245327` | `0.671396` |
| **`IID(B3)`** | `0.58546` | `-0.00134` | `0.17152` | `-0.00008` | `-0.00075` | **`+0.211158`** | **`0.693534`** |

**Diagnosis (`[R]`):** All valuation-driven spinor statistics collapse completely onto `Geom(1/2)` RW. The pronounced forbidden-`00` precession shift (`+0.38155` vs `+0.21116`, exact theory `+0.381556`) and hyperbolic $\mathrm{Spin}(2,1)$ Furstenberg quench (`0.63741` vs `0.69353`) are **100% bulk $d$-blind** and are reproduced to five digits by the pure Weyl-rotation control `SyncVM3` (while carry-free $\mathbb{F}_2[t]$ locks into the Abelian $U(1)$ subgroup $\langle r_1 \rangle$ with $\mathbb{E}[\chi_1] \to +1$ and $\lambda_{\mathrm{Spin}(2,1)} \to \eta_1 = 0.7$).

---

## 4. Instrument 3 — Cyclic $\mathrm{Spin}(3)$/$\mathrm{Spin}(2,1)$ Holonomy & Mass-Deformed Dirac Spectrum on Real Cycles (`[P3a]`, `[P3b]`, `[C]`, `[R]`)

### 4.1 Proved Structural Theorems (`[P3a]`, `[P3b]`)

**Theorem `[P3a]` (Exact Cyclic-Rotation Invariance & Fricke Commutator-Trace Sensitivity of Non-Commuting Holonomy):**  
In $\mathrm{Cl}_{0,3}^0$ and $\mathrm{Cl}_{2,1}^0$, every basis bivector pair satisfies $\mathrm{Sc}(e_I e_J) = \mathrm{Sc}(e_J e_I)$ ($\delta_{IJ} e_I^2$), so $\mathrm{Sc}(ab) = \mathrm{Sc}(ba)$ for all even multivectors $a, b$. By induction, for any valuation-indexed non-commuting generators $r(v) \in \mathrm{Spin}(3)$ and Perron–Frobenius hyperbolic boosts $h(v) = \cosh\eta_v + \sinh\eta_v(\cos\beta_v e_{13} + \sin\beta_v e_{23}) \in \mathrm{Spin}_0(2,1)$ ($\eta_v > 0$, $\beta_v \in (0, \pi/2)$ so $\rho^{-1}(h(v)) \in \mathrm{SL}_2(\mathbb{R})_{>0}$ strictly):
1. $\mathrm{Sc}(H_{\mathrm{Spin}(3)}(\mathbf{v}))$, $\Phi_{\mathrm{hol}}(\mathbf{v}) = 2\arccos(|\mathrm{Sc}(H_{\mathrm{Spin}(3)}(\mathbf{v}))|)$, and $\frac{1}{L}\ln \mathrm{Sc}(H_{\mathrm{Spin}(2,1)}(\mathbf{v})) > 0$ are **exact invariants under all $L$ cyclic rotations** of $\mathbf{v}$.
2. They are genuinely arrangement-sensitive across distinct permutations of the same multiset $\mathbf{v}$; explicitly, for $h_1 = h(v_1), h_2 = h(v_2)$, the Fricke trace identity gives the exact commutator-trace witness:
   $$\mathrm{Sc}(h_1^2 h_2^2) - \mathrm{Sc}\bigl((h_1 h_2)^2\bigr) = 2\sinh^2(\eta_1)\sinh^2(\eta_2)\sin^2(\beta_2 - \beta_1) > 0 \qquad (\beta_1 \neq \beta_2). \qquad \square$$

**Theorem `[P3b]` (Exact Cholesky $\ker(B)^\perp$ Dirac Reduction, Sylvester Inertia Lock $\eta_0(D_m) \equiv 0$, & Exact Chiral Cubic Supertrace):**  
Let $G = \mathrm{NVG}(\mathbf{v})$ be the connected cyclic Natural Visibility Graph ($|V| = L$, $|E| = m$, $\beta_0 = 1$, $\beta_1 = m - L + 1$) of the $L$-periodic altitude profile $H_t = \sum_{s=0}^{t-1}(L v_s - S)$, and let $D_m(\mathbf{v}) = \begin{pmatrix}M_V & B \\ B^T & 0\end{pmatrix}$ with $M_V = \mathrm{diag}(m_0, \dots, m_{L-1})$, $m_j = v_j - \bar{v}$ ($\sum_j m_j = 0$).
1. **Exact Orientation, Rotation & Cholesky $(2L-1)$-Reduction:** Reversing any edge conjugates $D_m$ by a diagonal sign matrix fixing $M_V$, and cyclic shifts of $\mathbf{v}$ translate $H_t$ by a constant and permute vertices cyclically, making $\mathrm{spec}(D_m)$ and all chiral traces **bit-exact cyclic-rotation and orientation invariant**. Factoring the SPD grounded Laplacian minor $L_{11} = C C^T$ and setting $R = \begin{pmatrix}C \\ -\mathbf{1}^T C\end{pmatrix} \in \mathbb{R}^{L \times (L-1)}$ satisfies $R R^T = \mathcal{L}_0 = B B^T$ identically; hence $D_m|_{\ker(B)^\perp}$ is orthogonally similar to the $(2L-1) \times (2L-1)$ matrix $\widehat{D}_m = \begin{pmatrix}M_V & R \\ R^T & 0\end{pmatrix}$.
2. **Exact Sylvester Inertia Lock ($\eta_0(D_m) \equiv 0$) & Staggered Lifting:** Because $B^T \mathbf{1} = 0$ and $\mathbf{1}^T M_V \mathbf{1} = \sum m_j = 0$, $M_V \mathbf{1} \in \mathbf{1}^\perp = \mathrm{im}(B)$, so there exists a unique $y_0 \in \mathrm{im}(B^T)$ with $B y_0 = -M_V \mathbf{1}$, producing an exact topological zero mode $(\mathbf{1}, y_0)^T \in \ker(D_m)$ orthogonal to $\ker(B)$. Therefore $\dim\ker(D_m) = \beta_1 + 1 = m - L + 2$, and on the complementary $2(L-1)$-dimensional invertible saddle-point block $\mathbf{1}^\perp \oplus \mathrm{im}(B^T)$, Sylvester's law of inertia locks $n_+(D_m) = n_-(D_m) = L - 1$, forcing the unweighted APS $\eta$-invariant $\eta_0(D_m) = \sum_{|\lambda|>0} \mathrm{sgn}(\lambda) \equiv 0$ identically. Chiral symmetry is nonetheless broken ($|\lambda_i^+| \neq |\lambda_i^-|$), giving nontrivial heat-regulated APS $\eta$-invariant $\eta_{\mathrm{heat}}(D_m)/L = \frac{1}{L}\sum_{|\lambda|>0} \mathrm{sgn}(\lambda) e^{-\lambda^2/4}$ and exact closed-form cubic traces:
   $$\frac{1}{L}\mathrm{tr}(\Gamma D_m^3) = \frac{1}{L}\sum_{j=0}^{L-1} m_j^3 + \frac{1}{L}\sum_{j=0}^{L-1} \deg_{\mathrm{NVG}}(j)\, m_j, \qquad \frac{1}{L}\mathrm{tr}(D_m^3) = \frac{1}{L}\sum_{j=0}^{L-1} m_j^3 + \frac{3}{L}\sum_{j=0}^{L-1} \deg_{\mathrm{NVG}}(j)\, m_j.$$
   Adding staggered edge mass $D_m^{\mathrm{stag}} = D_m - \mathrm{diag}(0, m_E)$ ($m_{\{u,v\}} = \frac{1}{2}(m_u + m_v)$) breaks the zero-block inertia lock and produces genuinely nonzero integer $\eta_0(D_m^{\mathrm{stag}}) \in \mathbb{Z}$. $\square$

### 4.2 Stratified Real-Cycle Atlas & Null Comparison (`[C]`, `412` Cycles, `5,851` Shifts, `0` Discrepancies)

Exhaustive primitive cycle scanning ($L \ge 5$, $|d| \le 199$, $\gcd(x_{\min}, |d|) = 1$) yields **`412` real cycles** ($\max L = 124$): `3x+d` (`92` $d>0$ StratA, `41` $d>0$ StratB, **`0`** $d<0$ StratA [exact], `79` $d<0$ StratB), `5x+d` (`43` StratA, `95` StratB), and `7x+d` (`14` StratA, `48` StratB).

- **Theorem `[P3a]` & `[P3b]` Verification (`0` Discrepancies):**
  - All `5,851` non-trivial cyclic shifts across all `412` cycles: **`rot_disc = 0`**, **`max_rot_diff = 6.395e-14`**.
  - Exact McKean–Singer index lock on massless $D$: `ms_disc = 0` (`max = 4.55e-13`).
  - Exact Sylvester inertia lock $\eta_0(D_m) \equiv 0$ & $\dim\ker(D_m) = \beta_1 + 1$: **`syl_eta0_disc = 0`** across all `412/412` cycles (`tr3_disc = 0`, `max = 2.42e-13`).
  - Full $(L+m)\times(L+m)$ vs Cholesky $(2L-1)$-reduced $D_m$ on all $L \le 35$ cycles: **`full_vs_red_disc = 0`** (`max = 8.46e-15`), while staggered edge-mass $D_m^{\mathrm{stag}}$ lifts $\eta_0 \neq 0$ on `325` cycles.

**Table 3-1 — Stratified Stouffer $Z$-Scores vs Exact Permutation Null $\mathcal{P}(\mathbf{v})$ (`64` samples/cycle):**

| Stratum | $N$ | `Sc_Spin3` | `ang_Spin3` | `logSc_Spin21` | `dirac_gap` | `dirac_ent` | `aps_eta` | `chiral_tr3` | `asym_skew` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0` StratA | `92` | `+0.34` | `+0.66` | `+0.92` | `+1.29` | `+1.30` | `-1.52` | `-0.74` | `-0.72` |
| `3x+d d>0` StratB | `41` | `-1.70` | `+1.14` | `-0.93` | `-1.43` | `-0.71` | `-0.09` | `-0.38` | `-0.66` |
| `3x+d d<0` StratB | `79` | `-0.56` | `+0.08` | `-0.48` | `+0.58` | `-1.03` | `-1.79` | `-1.27` | `-0.60` |
| `5x+d` StratA | `43` | `+2.17` | `-1.13` | `-0.26` | `+0.74` | `+1.19` | `-0.80` | `-0.39` | `-0.31` |
| `5x+d` StratB | `95` | `+0.53` | `-0.74` | `+1.77` | `+0.68` | `+2.15` | `-0.71` | `-0.68` | `-0.40` |
| `7x+d` StratA | `14` | `+0.07` | `-0.95` | `+0.48` | `-0.13` | `-0.29` | `+0.90` | `+0.67` | `+1.02` |
| `7x+d` StratB | `48` | `-0.29` | `-0.67` | `+1.43` | `+0.42` | `+0.54` | `+0.74` | `+0.80` | `+0.90` |

**Table 3-2 — Stratified Stouffer $Z$-Scores vs Exact Uniform Composition Null $\mathcal{G}(L, S)$ (`64` samples/cycle):**

| Stratum | $N$ | `Sc_Spin3` | `ang_Spin3` | `logSc_Spin21` | `dirac_gap` | `dirac_ent` | `aps_eta` | `chiral_tr3` | `asym_skew` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0` StratA | `92` | `+0.99` | `+0.45` | `+0.56` | `+1.19` | `-0.43` | `-0.64` | `+1.13` | `+0.85` |
| `3x+d d>0` StratB | `41` | `-0.56` | `+1.05` | `-1.11` | `-1.15` | `-2.19` | `+1.05` | `+2.23` | `+1.04` |
| `3x+d d<0` StratB | `79` | `-0.32` | `-0.20` | `+0.00` | `+0.65` | `-0.25` | `-1.13` | `-0.71` | `-0.42` |
| `5x+d` StratA | `43` | `+2.06` | `-1.79` | `-1.95` | `+0.01` | `-2.34` | `+1.71` | `+2.62` | `+2.66` |
| `5x+d` StratB | `95` | `-0.39` | `-0.28` | `+1.68` | `+0.71` | `+1.55` | `-1.49` | `-1.06` | `-1.08` |
| `7x+d` StratA | `14` | `+0.12` | `-1.52` | `-0.75` | `-0.58` | `+0.37` | `-0.17` | `-0.49` | `-0.33` |
| `7x+d` StratB | `48` | `-0.22` | `+0.12` | `+2.60` | `+1.00` | `+1.59` | `-0.89` | `-1.34` | `-0.85` |

---

## 5. Final Verdict & Negative Barrier Summary (`[R]`)

Continent **`C433` (Test `460`: Clifford Algebras, Spinors, Pin/Spin Groups & Discrete Dirac Operators)** is **KILLED (`[R]`, `0` LOC Lean)** as a Collatz proof or obstruction mechanism:

1. **Affine $\mathrm{Spin}_0(2,1)$ Null-Bivector Barrier (`[P1a]`):** Every conjugacy-invariant Clifford scalar of the Collatz affine cocycle is strictly blind to both $d$ and the arrangement of $\mathbf{v}$, because $d\cdot C_q(\mathbf{v})$ lives purely in the isotropic null blade $\mathcal{N}_+$.
2. **Modular Dirac Conjugacy Barrier (`[P1b]`):** $2$-adic Terras conjugacy and prime scaling $\psi_d(x) = dx \bmod p$ lock the entire discrete Dirac spectrum and McKean–Singer index identically across `3x+1`, `3x-1`, and `3x+5` on $U(H_k^{(q,d)})$ and $\mathcal{S}_p^{(q,d)}(4)$ ($p \nmid d$).
3. **Bulk Chirality & Spinor Precession $d$-Blindness (`[P2a]`, `[P2b]`):** Jordan–Wigner $\mathbb{C}\mathrm{l}_{2k}$ chirality flips at exact rate $1/2$ across all integer maps; valuation-driven $\mathrm{Spin}(3)$ / $\mathrm{Spin}(2,1)$ walks mix exponentially onto `Geom(1/2)` RW; and the `1.808x` forbidden-`00` MSB-carry precession shift and `8.1%` hyperbolic Lyapunov quench are 100% bulk $d$-blind and identical to the pure Weyl rotation control `SyncVM3`.
4. **Real-Cycle Holonomy & Mass-Deformed Dirac Null (`[P3a]`, `[P3b]`, `[C]`):** Across all `412` real primitive cycles (`5,851` cyclic rotations, `0` discrepancies), zero-mean vertex mass locks $\eta_0(D_m) \equiv 0$ identically, and all `8` rotation-invariant, arrangement-sensitive Clifford/Spinor/Dirac observables are statistically indistinguishable from both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ across all `7` strata (`3x+d`: $\max|Z_{\mathcal{P}}| = 1.79$, $\max|Z_{\mathcal{G}}| = 2.23$; all `112` cells: $\max|Z| = 2.66$).

---

## Part II — Continent C434 (Test 461)

# Wave 192A-B (`C434`, Test `461`): Jordan Algebras, Euclidean Symmetric Cones, Peirce Decompositions, Quadratic Representations, Associators & the Exceptional 27D Albert Algebra $H_3(\mathbb{O})$

**Continent:** `C434` — Jordan Algebras, Formally Real (Euclidean) Jordan Algebras ($\mathrm{Sym}_n(\mathbb{R})$, Lorentz Spin Factors $\mathcal{L}_n$, Exceptional 27D Albert Algebra $H_3(\mathbb{O})$), Peirce Decompositions, Quadratic Representations $P(x)$, Symmetric Cones ($\Omega_n = \mathrm{Sym}_n^+(\mathbb{R})$) & Jordan Associators $[x, y, z]$  
**Elimination Filter Entry:** **Test `461` — `KILLED` (`0` LOC Lean, Negative Barrier `[P][C][R]`)**  
**Epistemic Legend:** `[P]` Proved mathematical theorem with complete self-contained proof below; `[C]` Exact / reproducible computation (`0` discrepancies across all three strict-C11 instruments compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, run under `ulimit -v 240000` and `timeout 12s` per binary, total replay `10.943 s`, exit `0`); `[R]` Refuted / killed obstruction mechanism; `[H]` Open structural observation.

---

## Executive Summary

1. **Verdict (`[R]`, Test `461` KILLED, `0` LOC Lean):** No Euclidean Jordan algebra invariant — including the exact Lorentz-cone ($\mathrm{Sym}_2(\mathbb{R}) \cong \mathcal{L}_3$) Collatz cocycle, Peirce decompositions of $2$-adic Syracuse graphs $U(H_k^{(q,d)})$ and prime Schreier operators $\mathcal{S}_p^{(q,d)}(4)$, non-commuting symmetric-cone quadratic walks $X_t = P(g_t) X_{t-1}$ in $\Omega_3$, spin-factor $\mathcal{L}_4$ and exceptional 27D Albert-algebra $H_3(\mathbb{O})$ Jordan associators, MSB-carry cone quenches, or cyclic automorphism holonomies $T_{\mathrm{cyc}}(\mathbf{v}) \in \mathrm{Aut}(\Omega_3)$ — can obstruct nontrivial `3x+1` cycles or divergent orbits without failing mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+13`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM`, `Geom(1/2)` RW) and exact null ensembles ($\mathcal{P}(\mathbf{v})$, $\mathcal{G}(L, S)$):
   - **Exact Lorentz-Cone Cocycle & $d \mapsto -d$ Evenness (`[P1a]`, `[C]`):** Lifting each Syracuse step to $A_{q,d,v} \in \mathrm{SL}_2(\mathbb{R})$ acting on the forward symmetric cone $\Omega_2 = \mathrm{Sym}_2^+(\mathbb{R}) \cong \mathcal{L}_3^+$ yields exact determinant conservation $\det_J(X_L) \equiv 1$, closed-form Jordan trace $\mathrm{tr}_J(X_L) = q^L/2^S + 2^S/q^L + d^2 C_q(\mathbf{v})^2 / (q^L 2^S)$, and exact cone Riemannian distance $d_{\Omega_2}(I_2, X_L) = \sqrt{2}\operatorname{arccosh}(\mathrm{tr}_J(X_L)/2)$. All Jordan spectral and geodesic invariants depend solely on $d^2$ — **bit-exact identical** between `3x+1` and cycling `3x-1` across all paired $2$-adic cylinders and all `1,024` residues mod $2^{10}$ (`max diff = 0.000e+00`).
   - **Exact Peirce Decomposition Collapse on $2$-Adic & Prime-Affine Graphs (`[P1b]`, `[C]`):** For any symmetric operator $M \in \mathrm{Sym}_N(\mathbb{R})$ and uniform idempotent $c_U = \frac{1}{N}\mathbf{1}\mathbf{1}^T$, $\|M_{1/2}(c_U)\|_F^2 = \frac{2}{N}\sum_i (d_i - \bar{d})^2 = 0 \iff M$ is regular. Every prime Schreier operator $\mathcal{S}_p^{(q,d)}(4)$ ($p \in [11, 43]$) and Abelian control $\mathrm{Ab}_q^*$ is identically $8$-regular ($\|M_{1/2}\|_F^2 \le 2.05 \times 10^{-28}$) with exact $d$-invariance across `3x+1 == 3x-1 == 3x+5` (`max diff = 5.88e-13`), while $U(H_k^{(q,d)})$ ($k = 3..6$) exhibits strictly nonzero Peirce-$1/2$ energy for $k \ge 4$ (and exact closed-form hub-idempotent energy $\|M_{1/2}(c_{\mathrm{hub}})\|_F^2 = 4(N-2)$) that is **100% $(q, d)$-invariant** across all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, `max diff = 4.18e-14`).
   - **Bulk $\Omega_3$ Quadratic Walk Collapse & Bulk $d$-Blind Sturmian Carry Quench (`[P2]`, `[C]`):** Over `N = 250,000` steps/map across `11` ensembles, valuation-driven quadratic walks $X_t = P(g(v_t))X_{t-1}$ in $\Omega_3$ and step-triple Jordan associators in $\mathrm{Sym}_3(\mathbb{R})$, $\mathcal{L}_4$, and exceptional 27D $H_3(\mathbb{O})$ collapse identically across all `6` `3x+d` maps, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and exact `Geom(1/2)` RW ($\lambda_1 \in [0.4933, 0.4962]$, $|\sum \lambda_i| \le 1.48 \times 10^{-14}$), while positive control `SyncVM(0.25)` separates cleanly ($\Delta \lambda_1 = +0.0257$, $\Delta A_{\mathrm{Sym}_3} = -0.00206$). The 2-generator MSB-carry cone walk exhibits a dramatic **Sturmian Forbidden-`00`/`111` Carry Quench** (strictly `0` `(1,1)` pairs and `0` `(2,2,2)` triples across `1.5M` steps, exact $-30.01\%$ $\mathcal{L}_4$ associator quench ratio $(4\log_2 3 - 6)/(2\alpha(1-\alpha)) = 0.699910$, and $-11.2\%$ $\lambda_1^c$ quench vs i.i.d. carry), yet remains **100% bulk $d$-blind** across all `6` `3x+d` maps (`max |lam1_c(d) - lam1_c(+1)| = 0.00007`).
   - **Real Primitive Cycle Atlas Indistinguishability (`[P3]`, `[C]`, `[R]`):** Across all **`413`** primitive cycles ($L \ge 5$, $|d| \le 199$) spanning `3x+d`, `5x+d`, and `7x+d`, genuine Collatz-relevant **Stratum B** cycles ($x_{\min} \ge |d|$) are statistically indistinguishable from both exact permutation null $\mathcal{P}(\mathbf{v})$ and exact uniform composition null $\mathcal{G}(L, S)$ across all `8` bit-exact cyclic-rotation-invariant Jordan observables (**pooled `3x+d` Stratum B, $N = 120$: `max |Stouffer Z_P| = 1.12`, `max |Stouffer Z_G| = 0.89`**).

2. **Four Unconditional Proved Structural Theorems & Exact Exceptional-Algebra Verification (`[P1a]`–`[P3]`):**
   - **`[P1a]` Exact Lorentz-Cone ($\mathrm{Sym}_2(\mathbb{R}) \cong \mathcal{L}_3$) Jordan Cocycle & $d \mapsto -d$ Evenness.**
   - **`[P1b]` Exact Jordan Peirce Pythagorean Conservation, Regularity Characterization, Universal-Hub Splitting & Graph Conjugacy Collapse.**
   - **`[P2]` Exact Spin-Factor Associator Formula, $\Omega_3$ Symmetric-Cone Lyapunov Law & Sturmian Forbidden-`00` Carry Quench.**
   - **`[P3]` Exact Symmetric-Square Congruence Identity $T_{\mathrm{cyc}}(X) = B_{\mathrm{cyc}} X B_{\mathrm{cyc}}^T$, Trace Formula $\mathrm{tr}(T_{\mathrm{cyc}}) = \frac{1}{2}((\mathrm{tr}\,B)^2 + \mathrm{tr}(B^2))$, Cyclic NVG Peirce-$1/2$ Formula & Bit-Exact Rotation Invariance.**

---

## 1. Jordan Axiom Engine, Exceptional 27D Albert Algebra $H_3(\mathbb{O})$, Lorentz-Cone Cocycle & Graph Peirce Decompositions (`Instrument 1`)

### 1.1 Exact Axiom & Exceptional 27D Albert Algebra $H_3(\mathbb{O})$ Verification (`[C]`, `0` Discrepancies)

Recall that a real commutative non-associative algebra $(J, \circ)$ is a **Jordan algebra** if $(x \circ y) \circ x^2 = x \circ (y \circ x^2)$ for all $x, y \in J$, with left multiplication $L(x)y = x \circ y$, quadratic representation $P(x) = 2 L(x)^2 - L(x^2)$ satisfying $P(P(x)y) = P(x)P(y)P(x)$, and Jordan associator $[x, y, z] = (x \circ y) \circ z - x \circ (y \circ z)$. In `inst1_jordan_cones.c` (`Section 1A`), we construct and self-test three Euclidean Jordan families from first principles:
1. **Matrix Jordan Algebra $\mathrm{Sym}_3(\mathbb{R})$** ($x \circ y = \frac{1}{2}(xy + yx)$, $P(x)y = xyx$, exact Lie-commutator associator identity $[x, y, z] = \frac{1}{4}[y, [x, z]_{\mathrm{Lie}}]_{\mathrm{Lie}}$).
2. **Lorentz Spin Factor $\mathcal{L}_4 = \mathbb{R} \oplus \mathbb{R}^3$** ($(a, \mathbf{u}) \circ (b, \mathbf{v}) = (ab + \mathbf{u}\cdot\mathbf{v},\; a\mathbf{v} + b\mathbf{u})$, closed-form quadratic representation $P(x)y = 2(ab + \mathbf{u}\cdot\mathbf{v})x - (a^2 - \|\mathbf{u}\|^2)(b, -\mathbf{v})$).
3. **Exceptional 27-Dimensional Albert Algebra $H_3(\mathbb{O})$:** Built over the octonions $\mathbb{O}$ via the explicit Cayley–Dickson Fano oriented triples $(1,2,3)$, $(1,4,5)$, $(1,7,6)$, $(2,4,6)$, $(2,5,7)$, $(3,4,7)$, $(3,6,5)$, whose elements
   $$X = \begin{pmatrix} \xi_1 & c & \bar{b} \\ \bar{c} & \xi_2 & a \\ b & \bar{a} & \xi_3 \end{pmatrix} \qquad (\xi_i \in \mathbb{R},\; a, b, c \in \mathbb{O})$$
   carry Jordan product $X \circ Y = \frac{1}{2}(XY + YX)$, trace $\mathrm{tr}(X) = \xi_1 + \xi_2 + \xi_3$, quadratic invariant $\sigma_2(X) = \xi_1\xi_2 + \xi_2\xi_3 + \xi_3\xi_1 - |a|^2 - |b|^2 - |c|^2$, and **Freudenthal cubic determinant** $\det_3(X) = \xi_1\xi_2\xi_3 + 2\,\mathrm{Re}(abc) - \xi_1|a|^2 - \xi_2|b|^2 - \xi_3|c|^2$, satisfying the exact Cayley–Hamilton cubic identity $X^3 - \mathrm{tr}(X) X^2 + \sigma_2(X) X - \det_3(X) I_3 = 0$.

**Table 1A — Jordan & Exceptional Albert Algebra Self-Tests (`0` errors):**

| Algebra / Structure | Trials | Jordan ID err | Quad Rep $P(P(x)y)$ err | Additional Exact Identity Check | Peirce / Pyth err |
|---|---:|---:|---:|---|---:|
| $\mathrm{Sym}_3(\mathbb{R})$ | `200` | `1.784e-15` | `7.324e-15` | Lie associator err `5.702e-16` | `4.126e-16` |
| Spin Factor $\mathcal{L}_4$ | `200` | `1.884e-15` | `1.364e-14` | Closed-form $P(x)y$ err `1.404e-15` | `0.000e+00` |
| Octonions $\mathbb{O}$ | `200` | — | — | Norm `5.329e-15`, Alt `2.629e-15`, Moufang `6.986e-15`, $\|[e_1,e_2,e_4]\| = 2.000000$ | — |
| **Albert $H_3(\mathbb{O})$ (27D)** | `50` | **`1.579e-14`** | **`2.073e-15`** | **Freudenthal Cayley–Hamilton err `7.867e-15`**, max assoc `16.0648` | `0.000e+00` / `3.553e-15` |

### 1.2 Proved Theorems (`[P1a]`, `[P1b]`)

**Theorem `[P1a]` (Exact Symmetric-Cone Jordan Cocycle $\mathrm{Sym}_2(\mathbb{R}) \cong \mathcal{L}_3$ & $d \mapsto -d$ Evenness):**
Let $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ be the accelerated odd Syracuse map (odd $q \ge 3$, odd $d \in \mathbb{Z}$), and lift each step of valuation $v \ge 1$ to the unimodular affine matrix
$$A_{q,d,v} := (q 2^v)^{-1/2} \begin{pmatrix} q & d \\ 0 & 2^v \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R}),$$
acting as a symmetric-cone automorphism $X \mapsto A_{q,d,v} X A_{q,d,v}^T$ on $\Omega_2 = \mathrm{Sym}_2^+(\mathbb{R}) \subset J = \mathrm{Sym}_2(\mathbb{R})$.
1. **Exact Jordan Isomorphism $\mathrm{Sym}_2(\mathbb{R}) \cong \mathcal{L}_3$:** The linear bijection $\Phi\!\begin{pmatrix} a & b \\ b & c \end{pmatrix} = \left(\frac{a+c}{2},\, \left(\frac{a-c}{2},\, b\right)\right)$ satisfies $\Phi(X \circ Y) = \Phi(X) \circ_{\mathcal{L}_3} \Phi(Y)$ and $\det_{\mathcal{L}_3}(\Phi(X)) = \left(\frac{a+c}{2}\right)^2 - \left(\frac{a-c}{2}\right)^2 - b^2 = ac - b^2 = \det(X)$ identically, mapping $\Omega_2$ isomorphically onto the forward Lorentz light cone $\{(t, \mathbf{u}) \in \mathcal{L}_3 : t > \|\mathbf{u}\|_2\}$.
2. **Exact Closed-Form Cone Orbit, Determinant Conservation & Geodesic Distance:** Over $L$ steps with valuation vector $\mathbf{v} = (v_0, \dots, v_{L-1})$ ($S = \sum_{j=0}^{L-1} v_j$, $S_j = \sum_{r=0}^{j-1} v_r$), induction on $L$ gives the exact composite matrix
   $$A_L(\mathbf{v}; q, d) = A_{q,d,v_{L-1}} \cdots A_{q,d,v_0} = (q^L 2^S)^{-1/2} \begin{pmatrix} q^L & d\,C_q(\mathbf{v}) \\ 0 & 2^S \end{pmatrix}, \qquad C_q(\mathbf{v}) := \sum_{j=0}^{L-1} q^{L-1-j} 2^{S_j}.$$
   Therefore the cone orbit point $X_L = A_L I_2 A_L^T = A_L A_L^T \in \Omega_2$ satisfies $\det_J(X_L) = (\det A_L)^2 \equiv 1$ identically, exact Jordan trace
   $$\mathrm{tr}_J(X_L) = \frac{q^L}{2^S} + \frac{2^S}{q^L} + \frac{d^2 C_q(\mathbf{v})^2}{q^L 2^S},$$
   and eigenvalues $\lambda_{1,2} = e^{\pm \theta}$ with $2\cosh\theta = \mathrm{tr}_J(X_L)$ ($\theta \ge 0$), yielding the exact $\mathrm{Aut}(\Omega_2)$-invariant Riemannian distance from $I_2$:
   $$d_{\Omega_2}(I_2, X_L) = \sqrt{(\ln\lambda_1)^2 + (\ln\lambda_2)^2} = \sqrt{2}\,\operatorname{arccosh}\!\left(\frac{\mathrm{tr}_J(X_L)}{2}\right).$$
3. **Exact $d \mapsto -d$ Evenness:** Conjugation by $J_- = \mathrm{diag}(1, -1) \in O(2)$ sends $A_L(\mathbf{v}; q, d) \mapsto J_- A_L(\mathbf{v}; q, d) J_- = A_L(\mathbf{v}; q, -d)$, hence $X_L(-d) = J_- X_L(d) J_-$ (a reflection $(t, (u_1, u_2)) \mapsto (t, (u_1, -u_2))$ in $\mathcal{L}_3$). Thus $\mathrm{tr}_J(X_L)$, both Jordan eigenvalues $\lambda_{1,2}(X_L)$, and $d_{\Omega_2}(I_2, X_L)$ depend solely on $d^2$ — **strictly even in $d$**. Combined with the $2$-adic scaling bijection $x \mapsto -x$, the entire finite-depth $2$-adic distribution of $\mathrm{Spec}_J(X_L)$ and $d_{\Omega_2}(I_2, X_L)$ is identically equal for `3x+d` and `3x-d` (in particular `3x+1 == 3x-1`). $\square$

**Theorem `[P1b]` (Exact Jordan Peirce Decomposition of $U(H_k^{(q,d)})$ and $\mathcal{S}_p^{(q,d)}(4)$):**
Let $M \in \mathrm{Sym}_N(\mathbb{R})$ and let $c \in \mathrm{Sym}_N(\mathbb{R})$ be any idempotent ($c^2 = c$). Define the Peirce projections $M_1 = P(c)M = cMc$, $M_{1/2} = 2(c \circ M - cMc) = cM(I-c) + (I-c)Mc$, and $M_0 = P(I-c)M = (I-c)M(I-c)$.
1. **Exact Peirce Pythagorean Conservation:** Since $c(I-c) = 0$ and trace is cyclic, $\mathrm{tr}(M_i M_j) = 0$ for all $i \neq j \in \{1, 1/2, 0\}$, so $M = M_1 + M_{1/2} + M_0$ satisfies $\|M\|_F^2 = \|M_1\|_F^2 + \|M_{1/2}\|_F^2 + \|M_0\|_F^2$ identically.
2. **Uniform Idempotent $c_U = \frac{1}{N}\mathbf{1}\mathbf{1}^T$ & Exact Regularity Characterization:** Writing row sums $d_i = (M\mathbf{1})_i$ and $\bar{d} = \frac{1}{N}\sum_{i=1}^N d_i$, direct expansion gives $M_1 = \bar{d}\,c_U$ ($\|M_1\|_F^2 = \bar{d}^2$) and $(c_U M (I - c_U))_{ij} = \frac{1}{N}(d_j - \bar{d})$. Because $c_U M (I-c_U)$ and $(I-c_U) M c_U$ are Frobenius-orthogonal with equal norm squared $\frac{1}{N}\sum_{i=1}^N (d_i - \bar{d})^2$,
   $$\|M_{1/2}(c_U)\|_F^2 = \frac{2}{N} \sum_{i=1}^N (d_i - \bar{d})^2 = 2\,\mathrm{Var}(d).$$
   Hence **$M_{1/2}(c_U) \equiv 0 \iff d_1 = \dots = d_N = \bar{d}$ ($M$ is regular)**.
3. **Prime Schreier Regularity & $d$-Invariance:** For any odd prime $p \nmid q$, the symmetric Schreier operator $M(\mathcal{S}_p^{(q,d)}(4)) = \sum_{v=1}^4 (P_v + P_v^T)$ on $\mathbb{Z}/p\mathbb{Z}$ (with affine bijections $f_v(x) = (qx+d)2^{-v} \bmod p$) and the Abelian Cayley operator $M(\mathrm{Ab}_q^*)$ on $(\mathbb{Z}/p\mathbb{Z})^\times$ are sums of `8` permutation matrices, so $d_i \equiv 8$, forcing $\|M_1\|_F^2 = 64$ and $\|M_{1/2}(c_U)\|_F^2 \equiv 0$ identically. Moreover, for any $p \nmid d$, multiplication $x \mapsto dx \bmod p$ conjugates $M(\mathcal{S}_p^{(q,d)}(4)) = \Pi_d M(\mathcal{S}_p^{(q,1)}(4)) \Pi_d^T$, locking all Peirce norms and the entire spectrum of $M_0$ identically across `3x+1 == 3x-1 == 3x+5` for all $p \ge 11$.
4. **$2$-Adic Syracuse Graphs $U(H_k^{(q,d)})$ ($k \ge 3$, $N = 2^{k-1}$):** By Lagarias–Bernstein $2$-adic parity conjugacy, $U(H_k^{(q,d)}) \cong U(H_k^{\mathrm{univ}}) = K_2 \vee \widetilde{H}_k$ for every odd $(q, d)$, locking all Peirce norms and spectra identically across all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`). Under $c_U$, $U(H_3) \cong K_4$ is $3$-regular ($\|M_{1/2}\|_F^2 = 0$), while for all $k \ge 4$ the two universal hubs ($d_h = N-1$) strictly exceed non-hub degrees, forcing $\|M_{1/2}(c_U)\|_F^2 > 0$. Under the rank-2 **hub idempotent** $c_{\mathrm{hub}} = \mathrm{diag}(\mathbf{1}_H)$, $U(H_k) = K_2 \vee \widetilde{H}_k$ yields exact closed-form Peirce energies:
   $$\|M_1(c_{\mathrm{hub}})\|_F^2 = 2, \qquad \|M_{1/2}(c_{\mathrm{hub}})\|_F^2 = 4(N - 2) = 2^{k+1} - 8, \qquad \|M_0(c_{\mathrm{hub}})\|_F^2 = 2|E(\widetilde{H}_k)| = 2|E(H_k)| - 4N + 6. \quad \square$$

### 1.3 Computational Verification (`[C]`, `0` Discrepancies)

- **Section 1B Lorentz-Cone Cocycle (`[P1a]`, `0` errors):**
  - Isomorphism $\Phi: \mathrm{Sym}_2(\mathbb{R}) \xrightarrow{\sim} \mathcal{L}_3$ (`200` random pairs): `mul_err = 2.220e-16`, `det_err = 2.220e-16`.
  - Exact $L = 10$ odd-Syracuse cocycle across `1,024` paired $2$-adic cylinders ($x$ vs $2^{60} - x$) and `6` maps: `max|det_J(X_L) - 1| = 7.550e-15`, `max_rel_tr_err = 3.664e-15`, `max|d_mat - d_closed| = 7.105e-15`; exact $d \mapsto -d$ evenness `max|d(+1) - d(-1)| = 0.000e+00`, `max|d(+5) - d(-5)| = 0.000e+00`.
  - Full $10$-bit Terras parity bijection across all `1,024` residues mod $2^{10}$ (sorted multisets): `max|d(+1) - d(-1)| = 0.000e+00`, `max|d(+5) - d(-5)| = 0.000e+00`.
  - High-altitude ensemble ($N = 10,000$, $L = 16$, $x_0 \in [2^{40}, 2^{41})$): `3x+1` ($\bar{d}_{\Omega_2} = 9.5084$) matches `3x-1` ($9.5673$) within sampling noise (`std = 4.32`), `3x+5` ($13.1835$) matches `3x-5` ($13.1853$), growing monotonically with $|d|$ (`3x+7`: $14.1359$, `3x+13`: $15.6570$; `5x+1`: $8.6243$, `7x+1`: $13.7275$; `max_cl_err <= 3.553e-15`).

**Table 1C-1 — Exact Peirce Decomposition of $U(H_k^{(q,d)})$ (`k = 3..6`, all `5` maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, `0` errors):**

| $k$ | $N$ | $|E|$ | $\|M\|_F^2$ | $\|M_1(c_U)\|_F^2$ | $\|M_{1/2}(c_U)\|_F^2$ | $\|M_0(c_U)\|_F^2$ | $\|M_{1/2}(c_{\mathrm{hub}})\|_F^2$ | $\|M_0(c_{\mathrm{hub}})\|_F^2$ | Max 5-Map Diff |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `4` | `6` | `12.0000` | `9.0000` | **`0.0000`** | `3.0000` | `8.0000` | `2.0000` | `0.00e+00` |
| `4` | `8` | `22` | `44.0000` | `30.2500` | **`3.5000`** | `10.2500` | `24.0000` | `18.0000` | `2.36e-15` |
| `5` | `16` | `65` | `130.0000` | `66.0156` | **`18.7188`** | `45.2656` | `56.0000` | `72.0000` | `1.13e-14` |
| `6` | `32` | `171` | `342.0000` | `114.2227` | **`73.5547`** | `154.2227` | `120.0000` | `220.0000` | `4.18e-14` |

**Table 1C-2 — Exact Peirce Decomposition & Spectral Gap $8 - \lambda_{\max}(M_0)$ on Prime Schreier $\mathcal{S}_p^{(q,d)}(4)$ & Abelian $\mathrm{Ab}_q^*$ ($p \in [11, 43]$, `0` errors):**

| $p$ | $\max\|M_{1/2}\|_F^2$ | `3x+1==3x-1==3x+5` err | Gap(`3x+1*`) | Gap(`5x+1`) | Gap(`7x+1`) | Gap(`Ab3*`) | Gap(`Ab5*`) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `11` | `4.19e-30` | `2.29e-14` | `2.9859` | `3.7646` | `2.9859` | `6.3820` | `4.3820` |
| `13` | `2.50e-29` | `4.09e-14` | `3.5999` | `2.3045` | `2.8157` | `3.2679` | `5.0000` |
| `17` | `2.17e-29` | `1.33e-13` | `2.9638` | `2.9638` | `3.1959` | `4.3045` | `4.3045` |
| `19` | `1.78e-29` | `4.93e-14` | `2.2854` | `2.4610` | `2.8010` | `5.1206` | `6.0000` |
| `23` | `6.52e-30` | `2.76e-13` | `3.2585` | `2.4695` | `1.9934` | `0.0000` | `5.3175` |
| `29` | `1.55e-28` | `2.19e-13` | `2.8689` | `2.5795` | `2.8069` | `1.4376` | `3.0012` |
| `31` | `1.18e-29` | `4.95e-13` | `2.1644` | `2.6623` | `2.4144` | `4.0000` | `0.0000` |
| `37` | `3.80e-29` | `2.23e-13` | `2.2145` | `2.4393` | `2.3581` | `1.5359` | `3.2412` |
| `41` | `7.89e-29` | `5.66e-13` | `2.2810` | `2.4414` | `2.7568` | `1.8446` | `0.0000` |
| `43` | `2.05e-28` | `5.88e-13` | `2.5072` | `2.1901` | `2.6914` | `1.9144` | `1.1491` |

*(Abelian zero gaps at $p = 23$ for `Ab3*` and $p = 31, 41$ for `Ab5*` reflect proper-subgroup disconnection $\langle 2, q \rangle \subsetneq (\mathbb{Z}/p\mathbb{Z})^\times$, whereas all non-Abelian Schreier operators stay uniformly expanding and strictly $d$-invariant.)*

---

## 2. Non-Commuting Symmetric-Cone Quadratic Walks in $\Omega_3$, Spin-Factor $\mathcal{L}_4$ / Albert $H_3(\mathbb{O})$ Associators & Sturmian Carry Quench (`Instrument 2`)

Assign three explicit non-commuting unit-determinant generators $g_1, g_2, g_3 \in \Omega_3 = \mathrm{Sym}_3^+(\mathbb{R})$ ($g_k = \exp(S_k)$ with traceless symmetric $S_k$, $\det g_k \equiv 1$, $\min_{i<j}\|[g_i, g_j]_{\mathrm{Lie}}\|_F = 0.1889$) to valuation classes $v = 1$, $v = 2$, $v \ge 3$, alongside three non-coplanar traceless unit generators $x_1, x_2, x_3 \in \mathcal{L}_4$ and three genuinely non-associative octonionic generators $A_1, A_2, A_3 \in H_3(\mathbb{O})$.

### 2.1 Proved Theorem (`[P2]`)

**Theorem `[P2]` (Exact Spin-Factor Associator Identity, $\Omega_3$ Symmetric-Cone Lyapunov Law & Sturmian Forbidden-`00` Carry Quench):**
1. **Exact Spin-Factor Associator Identity:** For any three traceless elements $x = (0, \mathbf{u})$, $y = (0, \mathbf{v})$, $z = (0, \mathbf{w})$ in $\mathcal{L}_n = \mathbb{R} \oplus \mathbb{R}^{n-1}$, direct multiplication gives $(x \circ y) \circ z = (\mathbf{u}\cdot\mathbf{v}, \mathbf{0}) \circ (0, \mathbf{w}) = (0,\, (\mathbf{u}\cdot\mathbf{v})\mathbf{w})$ and $x \circ (y \circ z) = (0, \mathbf{u}) \circ (\mathbf{v}\cdot\mathbf{w}, \mathbf{0}) = (0,\, (\mathbf{v}\cdot\mathbf{w})\mathbf{u})$, hence
   $$[x, y, z]_{\mathcal{L}_n} = \bigl(0,\; (\mathbf{u}\cdot\mathbf{v})\mathbf{w} - (\mathbf{v}\cdot\mathbf{w})\mathbf{u}\bigr).$$
   In particular, $[x, y, x] \equiv 0$ identically (flexibility), and for nonzero $\mathbf{u}, \mathbf{v}, \mathbf{w}$, $\|[x, y, z]\|_2 = 0$ if and only if $(\mathbf{u}\cdot\mathbf{v})\mathbf{w} = (\mathbf{v}\cdot\mathbf{w})\mathbf{u}$ (so $\mathbf{u}, \mathbf{w}$ are misaligned relative to $\mathbf{v}$ iff $[x, y, z] \neq 0$). For two unit vectors $\mathbf{u}_1, \mathbf{u}_2$ at angle $\theta$, every asymmetric triple $(i, j, k) \in \{(1,1,2), (2,1,1), (1,2,2), (2,2,1)\}$ has identical associator norm $\sin\theta$.
2. **Exact $\Omega_3$ Symmetric-Cone Lyapunov Law:** Under the quadratic walk $X_0 = I_3$, $X_t = P(g(v_t)) X_{t-1} = g(v_t) X_{t-1} g(v_t) \in \Omega_3$, induction gives $X_t = B_t B_t^T$ where $B_t = g(v_t)\cdots g(v_1) \in \mathrm{SL}_3(\mathbb{R})$. Thus the Jordan eigenvalues $\Lambda_i(X_t)$ are exact squares of singular values $\sigma_i(B_t)^2$, enforcing exact determinant conservation $\sum_{i=1}^3 \ln\Lambda_i(X_t) \equiv 0$ at every finite step $t$, trace-zero cone Lyapunov spectrum $\lambda_i^{\Omega_3} = 2\lim_{t\to\infty}\frac{1}{t}\ln\sigma_i(B_t)$ ($\sum_{i=1}^3 \lambda_i^{\Omega_3} \equiv 0$), and exact geodesic drift speed $v_{\Omega_3} = \lim_{t\to\infty} d_{\Omega_3}(I_3, X_t)/t = \sqrt{\sum_{i=1}^3 (\lambda_i^{\Omega_3})^2}$.
3. **Exact Sturmian Forbidden-`00`/`111` MSB Carry Quench & Bulk $d$-Blindness:** Along any high-altitude $3x+d$ trajectory ($x_t \gg |d|$), writing $x_t = 2^{b_t + m_t}$ ($b_t = \lfloor \log_2 x_t \rfloor$, $m_t \in [0, 1)$), the MSB carry $c_{t+1} = (b_{t+1} - b_t) + v_{t+1} = 1 + \mathbf{1}_{m_t \ge 1 - \alpha} \in \{1, 2\}$ is generated by the irrational rotation $m_{t+1} = (m_t + \alpha) \bmod 1 + O(|d|/x_t)$ with $\alpha = \log_2(3/2) \in (1/2, 2/3)$. Because $\alpha > 1/2$, consecutive $(1,1)$ pairs (`00`) are **strictly forbidden**; because $2\alpha - 1 < 1 - \alpha$, consecutive $(2,2,2)$ triples (`111`) are also **strictly forbidden**, leaving exactly four allowed Sturmian 3-grams of exact ergodic weights:
   $$\mathbb{P}(2,1,2) = 1 - \alpha, \qquad \mathbb{P}(1,2,1) = 2 - 3\alpha, \qquad \mathbb{P}(1,2,2) = \mathbb{P}(2,2,1) = 2\alpha - 1 = 2\log_2 3 - 3.$$
   By flexibility $[a_i, a_j, a_i] = 0$ and antisymmetry $[a_1, a_2, a_2] = -[a_2, a_2, a_1]$, EVERY 2-generator Jordan associator (in $\mathrm{Sym}_3(\mathbb{R})$, $\mathcal{L}_4$, and $H_3(\mathbb{O})$) has exact Sturmian expectation $2(2\alpha - 1)\|[a_1, a_2, a_2]\|_F$, quenching the $\mathcal{L}_4$ associator relative to i.i.d. $\mathrm{Bern}(\alpha)$ carry by the **exact universal factor**
   $$\frac{\mathbb{E}_{\mathrm{Sturm}}[\|[x(c_t), x(c_{t+1}), x(c_{t+2})]\|_2]}{\mathbb{E}_{\mathrm{iid}}[\|[x(c_t), x(c_{t+1}), x(c_{t+2})]\|_2]} = \frac{4\log_2 3 - 6}{2\alpha(1-\alpha)} = 0.69990944\ldots \qquad (-30.01\%).$$
   Crucially, this entire Sturmian carry quench depends solely on $\alpha = \log_2(3/2)$ and is **100% bulk $d$-blind** ($O(|d|/x_t)$ error across all odd $d$). $\square$

### 2.2 Computational Verification (`[C]`, `0` Discrepancies)

- **Section 2A Self-Tests (`0` errors):** `max|det(g_i) - 1| = 1.332e-15`; spin-factor associator identity (`200` trials) `max_id_err = 0.000e+00`, `max_flex_err = 0.000e+00`; direct cone evolution $X_t = P(g_t) X_{t-1}$ vs $B_t B_t^T$ (`25` steps) `max_rel_err = 3.973e-16`, `max|sum ln R_ii| = 1.554e-15`; exact i.i.d. $\mathrm{Geom}(1/2)$ associator theory: `E[A_Sym3] = 0.045430`, `E[A_Spin4] = 0.483460`, `E[A_H3(O)] = 0.508673` (`max_flex = 0.000e+00`).

**Table 2B — Bulk $\Omega_3$ Symmetric-Cone Quadratic Walks & Jordan Associators (`N = 250,000` steps/map, `5,000` segments $\times$ `50` steps):**

| Map | $\lambda_1^{\Omega_3}$ | $\lambda_2^{\Omega_3}$ | $\lambda_3^{\Omega_3}$ | $|\sum \lambda_i|$ | $v_{\Omega_3}$ | $A_{\mathrm{Sym}_3}$ | $A_{\mathcal{L}_4}$ | $A_{H_3(\mathbb{O})}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `0.49372` | `-0.08172` | `-0.41200` | `1.83e-15` | `0.64821` | `0.04556` | `0.48444` | `0.50972` |
| `3x-1` | `0.49527` | `-0.08228` | `-0.41299` | `1.22e-14` | `0.65010` | `0.04547` | `0.48377` | `0.50892` |
| `3x+5` | `0.49333` | `-0.08049` | `-0.41284` | `9.38e-15` | `0.64830` | `0.04550` | `0.48457` | `0.51008` |
| `3x-5` | `0.49532` | `-0.08122` | `-0.41410` | `2.22e-15` | `0.65071` | `0.04525` | `0.48145` | `0.50656` |
| `3x+7` | `0.49509` | `-0.08218` | `-0.41292` | `5.05e-15` | `0.64990` | `0.04555` | `0.48348` | `0.50880` |
| `3x+13` | `0.49414` | `-0.08124` | `-0.41289` | `5.83e-15` | `0.64904` | `0.04553` | `0.48442` | `0.50970` |
| `5x+1` | `0.49439` | `-0.08176` | `-0.41263` | `1.43e-14` | `0.64913` | `0.04554` | `0.48404` | `0.50914` |
| `7x+1` | `0.49618` | `-0.08189` | `-0.41428` | `2.00e-15` | `0.65156` | `0.04552` | `0.48466` | `0.50953` |
| `F2[t]` | `0.49474` | `-0.08145` | `-0.41329` | `4.66e-15` | `0.64977` | `0.04539` | `0.48268` | `0.50766` |
| `Geom(1/2)` | `0.49524` | `-0.08174` | `-0.41350` | `1.48e-14` | `0.65033` | `0.04540` | `0.48272` | `0.50761` |
| **Exact Theory** | — | — | — | `0.00e+00` | — | **`0.04543`** | **`0.48346`** | **`0.50867`** |
| `SyncVM(.25)` | **`0.52093`** | `-0.08703` | **`-0.43390`** | `2.11e-15` | **`0.68353`** | **`0.04334`** | `0.48301` | `0.51046` |

**Table 2C — MSB Carry 2-Generator Cone Walk & Forbidden-`00`/`111` Quench (`N = 250,000` steps/map, Benford 105-bit odd seeds, `6,250` $\times$ `40`):**

| Map | $\hat{\mathbb{E}}[c_t]$ | `#(1,1)` | `#(2,2,2)` | $\lambda_1^c$ | $\lambda_2^c$ | $\lambda_3^c$ | $v_{\Omega_3}^c$ | $A_{\mathrm{Sym}_3}$ | $A_{\mathcal{L}_4}$ | $A_{H_3(\mathbb{O})}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `1.58506` | **`0`** | **`0`** | `0.55073` | `0.07297` | `-0.62371` | `0.83525` | `0.03209` | `0.29444` | `0.29358` |
| `3x-1` | `1.58489` | **`0`** | **`0`** | `0.55067` | `0.07293` | `-0.62359` | `0.83512` | `0.03205` | `0.29414` | `0.29328` |
| `3x+5` | `1.58514` | **`0`** | **`0`** | `0.55076` | `0.07299` | `-0.62375` | `0.83530` | `0.03204` | `0.29402` | `0.29316` |
| `3x-5` | `1.58490` | **`0`** | **`0`** | `0.55066` | `0.07293` | `-0.62359` | `0.83511` | `0.03207` | `0.29426` | `0.29339` |
| `3x+7` | `1.58499` | **`0`** | **`0`** | `0.55069` | `0.07295` | `-0.62365` | `0.83518` | `0.03205` | `0.29416` | `0.29330` |
| `3x+13` | `1.58494` | **`0`** | **`0`** | `0.55073` | `0.07292` | `-0.62365` | `0.83520` | `0.03205` | `0.29414` | `0.29327` |
| **Sturmian Thry** | **`1.58496`** | **`0`** | **`0`** | — | — | — | — | **`0.03207`** | **`0.29432`** | **`0.29346`** |
| `IID-Carry` | `1.58562` | **`41,907`** | **`47,827`** | **`0.62026`** | `0.05082` | **`-0.67108`** | **`0.91523`** | **`0.04761`** | **`0.42003`** | **`0.41199`** |
| **IID Thry** | **`1.58496`** | `>0` | `>0` | — | — | — | — | **`0.04766`** | **`0.42051`** | **`0.41248`** |

---

## 3. Cyclic Symmetric-Cone Automorphism Holonomy, Peirce-$1/2$ Energy & Albert-Algebra Associator Atlas on Real Primitive Cycles (`Instrument 3`)

### 3.1 Proved Theorem (`[P3]`)

**Theorem `[P3]` (Exact Congruence Spectrum, Trace Identity, Cyclic NVG Peirce-$1/2$ Formula & Bit-Exact Rotation Invariance):**
Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{j=0}^{L-1} v_j$, $\bar{v} = S/L$) be a primitive valuation cycle.
1. **Exact Congruence & Symmetric-Square Spectrum Identity:** Define $B_{\mathrm{cyc}}(\mathbf{v}) := g(v_{L-1})\cdots g(v_0) \in \mathrm{SL}_3(\mathbb{R})$ and the composite Jordan quadratic automorphism $T_{\mathrm{cyc}}(\mathbf{v}) := P(g(v_{L-1}))\cdots P(g(v_0)) \in \mathrm{Aut}(\Omega_3) \subset \mathrm{GL}(\mathrm{Sym}_3(\mathbb{R}))$. Because $P(g)(X) = g X g = g X g^T$ for $g \in \mathrm{Sym}_3(\mathbb{R})$, induction gives
   $$T_{\mathrm{cyc}}(\mathbf{v})(X) = B_{\mathrm{cyc}}(\mathbf{v})\, X\, B_{\mathrm{cyc}}(\mathbf{v})^T \qquad \forall X \in \mathrm{Sym}_3(\mathbb{R}).$$
   Over $\mathbb{C}$, $T_{\mathrm{cyc}} \cong \mathrm{Sym}^2(B_{\mathrm{cyc}})$ on $\mathrm{Sym}^2(\mathbb{C}^3)$. Therefore, if $B_{\mathrm{cyc}}$ has eigenvalues $\mu_1, \mu_2, \mu_3 \in \mathbb{C}$ ($\mu_1\mu_2\mu_3 = 1$), the `6` eigenvalues of $T_{\mathrm{cyc}}$ are **exact pairwise products** $\{\mu_i \mu_j : 1 \le i \le j \le 3\}$, yielding
   $$\lambda_{\max}(T_{\mathrm{cyc}}) = \rho(B_{\mathrm{cyc}})^2, \qquad \mathrm{tr}(T_{\mathrm{cyc}}) = \sum_{1 \le i \le j \le 3} \mu_i \mu_j = \frac{1}{2}\Bigl((\mathrm{tr}\,B_{\mathrm{cyc}})^2 + \mathrm{tr}(B_{\mathrm{cyc}}^2)\Bigr).$$
   Rotating $\mathbf{v} \mapsto \mathrm{rot}_r(\mathbf{v})$ conjugates $B_{\mathrm{cyc}}$ by a similarity matrix, preserving its entire spectrum (hence `cone_lyap` $= \frac{2}{L}\ln\rho(B_{\mathrm{cyc}})$, `cone_tr_log` $= \frac{1}{L}\ln|\mathrm{tr}(T_{\mathrm{cyc}})|$, and `cone_gap` $= \frac{2}{L}(\ln|\mu_1| - \ln|\mu_2|)$), while non-commutativity of $g_1, g_2, g_3$ ensures genuine arrangement sensitivity.
2. **Exact Cyclic NVG + Valuation Peirce-$1/2$ Energy:** On the cyclic Natural Visibility Graph $G_{\mathrm{NVG}}(\mathbf{v})$ of the periodic zero-mean altitude profile $H_t = \sum_{r=0}^{t-1}(L v_r - S)$, define $M_{\mathrm{cyc}}(\mathbf{v}) := A_{\mathrm{NVG}}(\mathbf{v}) + \mathrm{diag}(v_j - \bar{v}) \in \mathrm{Sym}_L(\mathbb{R})$. Its row sums are $r_j = d_j + v_j - \bar{v}$ with mean $\bar{r} = \bar{d}$; by `[P1b]`, the Peirce decomposition under $c_U = \frac{1}{L}\mathbf{1}\mathbf{1}^T$ satisfies exact Pythagorean conservation and
   $$\|M_{1/2}\|_F^2 = \frac{2}{L}\sum_{j=0}^{L-1} (d_j + v_j - \bar{d} - \bar{v})^2.$$
   Both `peirce_half_frac` $= \|M_{1/2}\|_F^2 / \|M_{\mathrm{cyc}}\|_F^2$ and `peirce_zero_gap` $= \gamma_1(M_0|_{\mathbf{1}^\perp}) - \gamma_2(M_0|_{\mathbf{1}^\perp})$ are cyclic-rotation invariant and arrangement-sensitive.
3. **Cyclic Jordan Associators & Canonical Bit-Exact Invariance:** The cyclic triple averages `assoc_sym3`, `assoc_spin4`, and `assoc_albert` ($\frac{1}{L}\sum_{j=0}^{L-1}\|[a(v_j), a(v_{j+1}), a(v_{j+2})]\|_F$ in $\mathrm{Sym}_3(\mathbb{R})$, $\mathcal{L}_4$, and $H_3(\mathbb{O})$) are cyclic-rotation invariant and 3-gram arrangement-sensitive; evaluating all `8` observables on the unique lexicographically minimal cyclic rotation $\mathbf{v}^{\mathrm{can}}$ of primitive $\mathbf{v}$ makes every observable **bit-exact** across all $L$ rotations. $\square$

### 3.2 Self-Tests, Atlas Enumeration & Stratified Stouffer $Z$-Score Battery (`[C]`, `[R]`)

- **Section 3A Self-Tests (`0` errors):** Direct $6 \times 6$ quadratic operator $T_{\mathrm{cyc}}$ vs congruence $B_{\mathrm{cyc}} X B_{\mathrm{cyc}}^T$ and power-iterated $\lambda_{\max}(T_{\mathrm{cyc}})$ (`20` cycles): `max_rel_err = 2.765e-15`, `max_tr_rel_err = 4.728e-16`. Arrangement sensitivity on identical-multiset pair `(1,1,2,3,2)` vs `(1,2,1,3,2)`: **`8/8` observables strictly shift** (`cone_lyap`: `0.46663` vs `0.43278`; `peirce_half_frac`: `0.10000` vs `0.02857`; `assoc_albert`: `0.53648` vs `0.30475`).
- **Section 3B Cycle Atlas (`|d| <= 199`, $L \ge 5$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$):** **`413` primitive cycles** — `3x+d (d>0)`: `92` Stratum A, `41` Stratum B; `3x+d (d<0)`: **`0` Stratum A** (proved empty), `79` Stratum B; `5x+d`: `44` Stratum A, `95` Stratum B; `7x+d`: `14` Stratum A, `48` Stratum B.
  - Peirce self-test across all `413` cycles: `max_rel_pyth_err = 5.195e-14`, `max_rel_peirce_formula_err = 4.787e-15`.
  - Bit-exact cyclic-rotation invariance across **`6,017` rotations $\times$ `8` observables**: **`rot_err = 0`** (`0` ULP diffs), and un-canonicalized raw holonomy check `max_raw_hol_err = 4.829e-15`.

**Table 3C — Stouffer $Z$-Scores (`M_null = 200` each for exact permutation null $\mathcal{P}(\mathbf{v})$ and exact uniform primitive composition null $\mathcal{G}(L, S)$):**

| Observable | `3x+d` ($d>0$) Str A ($N=92$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `3x+d` ($d>0$) Str B ($N=41$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `3x+d` ($d<0$) Str B ($N=79$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | **Pooled `3x+d` Str B ($N=120$)**<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `5x+d` Str B ($N=95$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `7x+d` Str B ($N=48$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ |
|---|---|---|---|---|---|---|
| `cone_lyap` | `0.4784` / `+0.47` / `-0.70` | `0.5931` / `+0.72` / `+1.10` | `0.6079` / `-0.50` / `-0.15` | `0.6028` / **`+0.02`** / **`+0.53`** | `0.4412` / `+1.27` / `+0.48` | `0.4631` / `-1.71` / `-1.56` |
| `cone_tr_log` | `0.4986` / `+0.34` / `-0.73` | `0.6086` / `+0.72` / `+1.13` | `0.6175` / `-0.49` / `-0.13` | `0.6145` / **`+0.02`** / **`+0.55`** | `0.4714` / `+1.24` / `+0.57` | `0.5458` / `-1.59` / `-2.12` |
| `cone_gap` | `0.5276` / `+0.39` / `-0.69` | `0.7372` / `+0.82` / `+1.05` | `0.7536` / `-0.76` / `-0.41` | `0.7480` / **`-0.14`** / **`+0.28`** | `0.4271` / `+0.90` / `-0.45` | `0.4608` / `-1.68` / `+0.38` |
| `peirce_half_frac` | `0.1085` / `+2.36` / `+1.67` | `0.0994` / `-1.52` / `-0.64` | `0.1031` / `+1.36` / `+1.11` | `0.1018` / **`+0.21`** / **`+0.52`** | `0.0913` / `+1.10` / `+0.23` | `0.1243` / `+1.25` / `-0.13` |
| `peirce_zero_gap` | `1.6046` / `-2.06` / `-0.61` | `1.4682` / `+0.14` / `+1.61` | `1.1240` / `-1.48` / `-1.41` | `1.2416` / **`-1.12`** / **`-0.20`** | `1.8599` / `+0.93` / `+0.03` | `2.3757` / `+0.46` / `-0.64` |
| `assoc_sym3` | `0.0467` / `+0.48` / `+0.61` | `0.0435` / `-0.68` / `-0.50` | `0.0431` / `-0.36` / `-0.73` | `0.0432` / **`-0.69`** / **`-0.89`** | `0.0453` / `-1.64` / `-1.46` | `0.0570` / `+1.57` / `+3.55` |
| `assoc_spin4` | `0.4992` / `+0.15` / `+0.15` | `0.4572` / `+0.24` / `-0.17` | `0.4408` / `-0.60` / `-0.75` | `0.4464` / **`-0.35`** / **`-0.71`** | `0.5026` / `-1.29` / `-1.46` | `0.5674` / `+1.19` / `+1.25` |
| `assoc_albert` | `0.5290` / `+0.17` / `+0.12` | `0.4672` / `+0.23` / `-0.22` | `0.4472` / `-0.68` / `-0.80` | `0.4540` / **`-0.41`** / **`-0.78`** | `0.5419` / `-1.37` / `-1.39` | `0.6345` / `+1.28` / `+1.56` |
| **max `|Z|`** | `2.36` / `1.67` | **`1.52`** / **`1.61`** | **`1.48`** / **`1.41`** | **`1.12`** / **`0.89`** | **`1.64`** / **`1.46`** | `1.71` / `3.55` |

*(Remaining small-altitude Stratum A controls: `5x+d Str A (N=44)` has `max |Z_P| = 0.88`, `max |Z_G| = 2.30`; `7x+d Str A (N=14)` has `max |Z_P| = 2.14`, `max |Z_G| = 1.89`. The lone `Z_G = +3.55` on supercritical `7x+d Str B` `assoc_sym3` vanishes completely under fixed-multiset $\mathcal{P}(\mathbf{v})$ (`Z_P = +1.57`), reflecting marginal valuation-class compression at high $q = 7$ rather than cyclic Jordan structure; across all `120` Collatz-relevant `3x+d` Stratum B cycles, every single observable sits squarely inside `[-1.12, +0.55]`.)*

**Table 3D — Benchmark Primitive Cycle Profiles (`[C]`):**

| Map | $x_{\min}$ | $L$ | $S$ | Str | `cone_lyap` | `cone_tr_log` | `cone_gap` | `peirce_half` | `peirce_0gap` | `assoc_sym3` | `assoc_spin4` | `assoc_H3(O)` |
|---|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | `17` | `7` | `11` | B | `0.6743` | `0.6832` | `0.9137` | `0.0541` | `2.1031` | `0.0418` | `0.5168` | `0.5201` |
| `3x+5` | `187` | `17` | `27` | B | `0.6391` | `0.6391` | `0.8507` | `0.1570` | `1.8819` | `0.0321` | `0.3797` | `0.3719` |
| `3x-113` | `769` | `44` | `69` | B | `0.5737` | `0.5737` | `0.7239` | `0.1012` | `2.1628` | `0.0497` | `0.4652` | `0.4743` |
| `3x+125` | `899` | `74` | `118` | B | `0.6412` | `0.6412` | `0.9618` | `0.0921` | `1.8921` | `0.0402` | `0.4436` | `0.4540` |
| `3x+143` | `7` | `80` | `140` | A | `0.6006` | `0.6006` | `0.7964` | `0.0900` | `0.5961` | `0.0433` | `0.3910` | `0.4023` |
| `5x+67` | `17` | `167` | `393` | A | `0.4227` | `0.4227` | `0.6340` | `0.1098` | `3.8595` | `0.0520` | `0.5317` | `0.5768` |
| `5x+141` | `3197` | `124` | `288` | B | `0.4630` | `0.4630` | `0.5282` | `0.0761` | `1.7351` | `0.0416` | `0.4595` | `0.4855` |
| `7x-47` | `247` | `15` | `42` | B | `0.3324` | `0.3721` | `0.0000` | `0.1253` | `1.7287` | `0.0273` | `0.4361` | `0.4643` |

---

## 4. Fast-Kill Synthesis & Reproducibility (`Test 461`)

- **Kill-Switch Verdict (`[R]`):** Despite yielding a complete, machine-verified Jordan-algebraic structure theory — exact Lorentz-cone $\mathrm{Sym}_2(\mathbb{R}) \cong \mathcal{L}_3$ geodesic cocycle (`[P1a]`), exact Peirce regularity and universal-hub splitting on $U(H_k)$ and $\mathcal{S}_p(4)$ (`[P1b]`), exact spin-factor associator law, trace-zero $\Omega_3$ Lyapunov spectrum, and exact $-30.01\%$ Sturmian forbidden-`00` carry quench across $\mathrm{Sym}_3$, $\mathcal{L}_4$, and exceptional 27D Albert algebra $H_3(\mathbb{O})$ (`[P2]`), plus exact symmetric-square congruence holonomy $T_{\mathrm{cyc}}(X) = B_{\mathrm{cyc}} X B_{\mathrm{cyc}}^T$ (`[P3]`) — **every** local, bulk, and cyclic Jordan-algebra invariant is algebraically locked ($d \mapsto -d$ evenness, $2$-adic/prime scaling conjugacy, or bulk $d$-blindness) or completely null-indistinguishable on real Stratum B cycles (`max |Z_P| = 1.12`, `max |Z_G| = 0.89` across `N = 120` `3x+d` Stratum B cycles). **Elimination Filter Test `461` (`C434`) is closed as `KILLED` (`0` LOC Lean).**
- **Reproducibility (`[C]`):** Standalone strict-C11 suite (`inst1_jordan_cones.c`, `inst2_jordan_walks.c`, `inst3_cycle_jordan.c`, compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed under `ulimit -v 240000` and `timeout 12s` per binary via `replay.sh`) passes end-to-end in **`10.943 s`** (`exit 0`, **`0` discrepancies** across all self-tests and verifications).
