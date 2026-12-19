# Wave 198B — 460 Continents Milestone (`C459–C460`, Elimination Filter Tests `486–487`, Candidate Dossier `#196`): Combinatorial Hodge Theory & Matroid Chow Rings (`C459`) and Heegaard Splittings, Curve Complex & Mapping Class Group Pseudo-Anosov Dilatations (`C460`)

- **Wave:** `198B` — **460 CONTINENTS MILESTONE** (`C459–C460`, Tests `486–487`, Candidate Dossier `#196`, `0` LOC Lean)
- **Independent Replay Verification:** `C459` (`9.535 s`, exit `0`, `0` errors across all 3 strict-C11 instruments); `C460` (`9.199 s`, exit `0`, `0` errors across all 3 strict-C11 instruments).

---

# Wave 198B-A (`C459`, Elimination Filter Test `486`): Combinatorial Hodge Theory, Chow Rings of Matroids $A^\bullet(M)$, Kähler Package, and Brändén–Huh Lorentzian Hessians on Collatz Dynamics

## Executive Summary & Verdict

**Verdict: `[R]` (Refuted / Obstruction Killed — Exact Rigidity, Bulk $d$-Blindness, and Cycle-Null Completeness across All Three Scales).**

We construct and verify a first-principles **Combinatorial Hodge Theory** (Adiprasito–Huh–Katz 2018) and **Lorentzian Polynomial** (Brändén–Huh 2020) suite on the Collatz map $3x+1$ against mandatory affine, polynomial, stochastic, and cycle-null controls, strictly orthogonal to matroid base-polytope / Dressian geometry (`C458`) and graph $1$-cochain Hodge–Helmholtz decompositions (`C348`). Across three standalone ISO C11 instruments (`inst1_chow_kahler.c`, `inst2_bulk_hodge.c`, `inst3_cycle_hodge.c`; orchestrated by `replay.sh`, total wall time `9.537 s`, exit `0`, `0` self-test/theorem/invariance/signature errors):

1. **First-Principles Kähler Package & Kirchhoff–Schur Lorentzian Theorem (`[P1a]`, `[C]`):** We prove and verify to machine precision (`rel_err = 0.00e+00`, `mu_err = 0.00e+00`, `0` errors across `12` rank-3 and rank-4 benchmarks including non-realizable Fano $F_7$ and non-Fano $F_7^-$) the exact Feichtner–Yuzvinsky (FY) monomial basis, exact degree map $\deg: A^d(M) \xrightarrow{\sim} \mathbb{R}$, Poincaré Duality, Hard Lefschetz, Hodge–Riemann Lorentzian signature $(1, \dim A^1 - 1)$ in both FY and automorphism-invariant Euclidean quotient coordinates $I_2^\perp \subset \mathbb{R}^{\mathcal{F}}$, strict positive definiteness on $P^1(M, \ell)$, exact AHK intersection numbers $\mu^k(M) = \deg(\alpha^{d-k}\beta^k)$, Heron–Rota–Welsh log-concavity, closed-form rank-3 truncation Chow invariants $\dim A^1(T_3(M(G))) = \binom{m}{2} - 2 N_\triangle + 1$ and $\mu^2(T_3(M(G))) = \binom{m-1}{2} - N_\triangle$, and an elementary 3-line proof via the Schur Product Theorem that $\nabla^2 \ln g_{M(G)}(\mathbf{1}) = -Y^{\circ 2} \preceq 0$ and $H^{\mathrm{Lor}}(M(G)) = \mathbf{p}\mathbf{p}^T - Y^{\circ 2}$ has exact Lorentzian signature $(1, m-1)$ for every connected graph ($|V| \ge 3$), cross-checked against brute-force spanning-tree enumeration to $\le 8.88 \times 10^{-15}$.
2. **$2$-Adic & Prime-Affine Combinatorial Hodge Rigidity (`[P1b]`, `[C]`):** For $2$-adic parity quotients $U(H_k^{(q,d)})$ ($k = 3, 4, 5$), all five maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) yield isomorphic graphic matroids, Chow rings $A^\bullet(T_3(M))$, Euclidean Hodge–Riemann spectra, and Brändén–Huh Lorentzian Hessians identical to universal binary de Bruijn $U(B_k)$ (`max_diff <= 1.14e-13`, `0` errors). Across $10$ primes $p \in [11, 43]$ (`60/60` Lorentzian signatures verified), prime-affine Schreier graphic matroids $M(\mathcal{S}_p^{(q,d)}(4))$ exhibit exact $d$-invariance across `3x+1`, `3x-1`, and `3x+5` (`global_max_d_diff = 5.68e-14`), separating cleanly from `5x+1`, `7x+1`, and Abelian `3x+p` while remaining blind to the sign and magnitude of $d \not\equiv 0 \pmod p$.
3. **512-Bit Bulk Chow Rings, Exact Two-State Sturmian Collapse & $\mathbb{F}_2[t]$ Uniform Crystal (`[P2]`, `[C]`):** Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows (`0` overflows, `0` signature errors across `72,000` matrix checks), valuation-derived Chow rings $A^\bullet(T_3(\mathrm{NVG}_6(\mathbf{v})))$ and full $W = 12$ Lorentzian Hessians are completely $d$-blind across all six `3x+d` maps (`max |Z|_A = 1.29`) and indistinguishable from $\mathrm{Geom}(1/2)$ (`max |Z| = 0.47`). On MSB-carry windows ($W = 8$), we prove an **exact two-state cactus-matroid collapse**: all $9$ legal $\alpha_3$-Sturmian carry words collapse onto just two graphic matroids — Class I ($C_3^{\oplus 2} \oplus U_{1,3}$, exact probability $6\log_2 3 - 9$, $\dim A^1 = 33$, $\Delta_{\mathrm{HRW}} = 38$, $\kappa_{\mathrm{Lor}} = 2 + 2\sqrt{2}$) and Class II ($C_3^{\oplus 3} \oplus U_{1,1}$, exact probability $10 - 6\log_2 3$, $\dim A^1 = 40$, $\Delta_{\mathrm{HRW}} = 48$, $\kappa_{\mathrm{Lor}} = \frac{43 + 5\sqrt{61}}{18}$) — matching all six `3x+d` maps (`max |Z|_B = 2.41`, `max |Z vs Sturmian| = 2.30`) while separating massively from carry-free $\mathbb{F}_2[t]$ (exact $U_{3,7}$ crystal: $\dim A^1 = 22$, $\kappa_{\mathrm{HR}} = 1/7$, $\Delta_{\mathrm{HRW}} = 21$, $\kappa_{\mathrm{Lor}} = 6$; `Z = -185.50` to `+433.02`), `5x+1` (`+148.99σ`), `7x+1` (`+110.87σ`), `Geom(1/2)` (`+28.09σ`), `IID-Carry(a3)` (`+17.71σ`), and `SyncVM3(0.25)` (`+6.78σ`).
4. **All-413 Real Primitive Cycle Combinatorial Hodge Atlas (`[P3]`, `[C]`, `[R]`):** Across the complete canonical `413`-cycle census (`neg3_StratA = 0`, `6,017` non-trivial cyclic shifts, `max_L = 167`, `max_S = 393`), full-spectrum Householder verification certifies `413/413` exact Lorentzian signatures (`sig_errs = 0`), `413/413` exact transfer-current conservation (`conservation_errs = 0`), brute-force spanning-tree agreement to `2.78e-16`, Lanczos vs. full-Householder agreement across all `413/413` cycles (`max_diff = 1.88e-10`), and exact cyclic-rotation invariance across all `6,017/6,017` shifts (`rot_errs = 0`, `max_diff = 2.17e-09`). All `8/8` Combinatorial Hodge / Lorentzian observables are `99.3%–100.0%` arrangement-sensitive (`100.0%` for $L \ge 8$) and fire strongly on the sorted-multiset positive control (`max |Z_pos| = 50.24`). Yet across all `128` disjoint cells (`8` strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$), **exactly `0/128` cells exceed the Bonferroni $\alpha = 0.01$ threshold `3.574`** (`0` outliers in `3x+d StratB`, maximum `|Z| = 1.590` across all `3x+d StratB` cells and `1.52` pooled).

**Obstruction Conclusion `[R]`:** Combinatorial Hodge Theory — Chow ring Betti numbers, Poincaré duality, Hard Lefschetz, Hodge–Riemann bilinear signatures and spectral gaps, Heron–Rota–Welsh log-concavity excesses, and Brändén–Huh–Kirchhoff Lorentzian Hessians — cannot distinguish $3x+1$ from $3x+d$ ($d \neq 1$) at any local, bulk, or cycle scale, nor detect any non-trivial cycle obstruction beyond the fixed-multiset permutation null $\mathcal{P}(\mathbf{v})$ and conditioned geometric null $\mathcal{G}(L, S)$.

---

## Section 1: Exact Combinatorial Hodge Theory, Kähler Package & Kirchhoff–Schur Lorentzian Theorems (`[P1a]`, `[P1b]`)

### Theorem `[P1a]` (Exact Chow Ring, FY Basis, Kähler Package, Rank-3 Truncation Formula, and Brändén–Huh–Kirchhoff Lorentzian Signature)

Let $M$ be a loopless matroid on ground set $E$ ($|E| = n$) of rank $r = d + 1 \ge 3$, with lattice of flats $\mathcal{L}(M)$, proper nonempty flats $\mathcal{F} = \mathcal{L}(M) \setminus \{\emptyset, E\}$, and rank-$k$ flat counts $f_k = |\mathcal{L}_k(M)|$. Define the graded commutative Chow ring
$$A^\bullet(M) = \mathbb{R}[x_F : F \in \mathcal{F}] \;/\; (I_1 + I_2),$$
where $I_1 = \langle x_F x_G : F, G \text{ incomparable in } \mathcal{L}(M)\rangle$ and $I_2 = \langle \sum_{F \ni i} x_F - \sum_{F \ni j} x_F : i, j \in E\rangle$, with auxiliary element $x_E := -\sum_{F \in \mathcal{F},\, F \ni i} x_F = -\alpha$ and complementary class $\beta := \sum_{F \in \mathcal{F},\, F \not\ni i} x_F$ (both independent of $i \in E$ modulo $I_2$).

1. **Exact FY Basis & Degree-2/3 Pairing (`[P]`):**
   - By the Feichtner–Yuzvinsky monomial basis theorem, $A^1(M)$ has basis $\mathcal{B}_1 = \{x_E\} \cup \{x_F : \mathrm{rk}(F) \ge 2,\, F \neq E\}$ of dimension $1 + \sum_{k=2}^d f_k$ (matching $|\mathcal{F}| - (f_1 - 1)$ since parallel elements induce identical rows of $I_2$), with every rank-1 flat expressed uniquely by $x_H = -x_E - \sum_{K \supsetneq H,\, K \neq E} x_K$.
   - For $d = 2$ ($r = 3$), multiplying $x_E + \sum_{K \ni i} x_K = 0$ by $x_F$ ($\mathrm{rk}(F) = 2$, choosing $j \notin F$ and $i \in F$) yields $x_E x_F = 0$, $x_F^2 = -x_{\mathrm{cl}(i)} x_F$, and $\alpha^2 = x_{\mathrm{cl}(i)} x_{F_0} + x_{\mathrm{cl}(j)} x_{F_0} + x_{F_0}^2$ ($F_0 = \mathrm{cl}(\{i,j\})$ for non-parallel $i, j$). Under the exact degree map $\deg(x_H x_F) = 1$ on maximal flags $H \subsetneq F$, the degree-2 Hodge–Riemann pairing $Q(a, b) = \deg(a \cdot b)$ in $\mathcal{B}_1$ is **exact diagonal**:
     $$Q_{\mathrm{FY}} = \operatorname{diag}(+1, \underbrace{-1, -1, \dots, -1}_{f_2}).$$
     This immediately establishes exact Poincaré Duality, exact Lorentzian signature $(1, f_2)$ in both $\mathcal{B}_1$ and (by Sylvester's Law of Inertia) the automorphism-invariant Euclidean quotient basis $I_2^\perp \subset \mathbb{R}^{\mathcal{F}}$, and the exact AHK / Heron–Rota–Welsh identity: since $\beta = -(f_1 - 1)x_E - \sum_{\mathrm{rk}(F)=2} (k_F - 1) x_F$ (where $k_F = |\{H \in \mathcal{L}_1(M) : H \subset F\}|$),
     $$\mu^0 = \deg(\alpha^2) = 1, \quad \mu^1 = \deg(\alpha\beta) = f_1 - 1, \quad \mu^2 = \deg(\beta^2) = (f_1 - 1)^2 - \sum_{F \in \mathcal{L}_2(M)} (k_F - 1)^2,$$
     giving the exact positive HRW log-concavity excess $\Delta_{\mathrm{HRW}}(M) = (\mu^1)^2 - \mu^0\mu^2 = \sum_{F \in \mathcal{L}_2(M)} (k_F - 1)^2 > 0$.
   - Moreover, for the canonical Boolean-strictly-submodular ample class $\ell = \sum_{K \in \mathcal{F}} |K|(n - |K|) x_K \in \mathcal{K}(M)$, rewriting in $\mathcal{B}_1$ yields $\ell = -a_E x_E - \sum_{F \in \mathcal{L}_2(M)} b_F x_F$ with $b_F = 2 \sum_{\{H, H'\} \subset F} |H||H'| > 0$ and $a_E = \sum_{H \in \mathcal{L}_1} |H|(n - |H|) = \sum_{F \in \mathcal{L}_2} b_F$, whence $\deg(\ell^2) = a_E^2 - \sum_F b_F^2 = 2\sum_{F < F'} b_F b_{F'} > 0$, proving Hard Lefschetz and strict positive definiteness of $-Q$ on $P^1(M, \ell) = \ker(L_\ell)$ for every loopless rank-3 matroid.
   - For $d = 3$ ($r = 4$), analogous elimination in $\mathcal{B}_1 = \{x_E\} \cup \{x_F\}_{\mathrm{rk}=2} \cup \{x_G\}_{\mathrm{rk}=3}$ yields the exact non-zero triple intersection numbers:
     $$\deg(x_E^3) = -1,\quad \deg(x_E x_F^2) = +1,\quad \deg(x_F^3) = 2(d_3(F) - 1),\quad \deg(x_F^2 x_G) = -\mathbf{1}_{F \subset G},\quad \deg(x_G^3) = +1,$$
     where $d_3(F) = |\{G \in \mathcal{L}_3(M) : F \subset G\}|$, and all other triple products vanish. By Adiprasito–Huh–Katz (2018, Theorem 1.4), $Q_\ell(a, b) = \deg(a \cdot b \cdot \ell)$ has exact Lorentzian signature $(1, f_2 + f_3)$ and $-Q_\ell|_{P^1(M,\ell)} \succ 0$ for every $\ell \in \mathcal{K}(M)$, including non-realizable matroids.

2. **Exact Closed-Form Uniform & Rank-3 Truncation Chow Invariants (`[P]`):**
   - For any simple graph $G = (V, E)$ with $m = |E|$ edges and $N_\triangle$ triangles, the rank-3 truncation $T_3(M(G))$ has $f_1 = m$ singleton flats and $f_2 = N_\triangle + (\binom{m}{2} - 3 N_\triangle) = \binom{m}{2} - 2 N_\triangle$ rank-2 flats ($N_\triangle$ triangles with $k_F = 3$ and $\binom{m}{2} - 3 N_\triangle$ non-triangle pairs with $k_F = 2$). Substituting into Part 1 gives:
     $$\dim A^1(T_3(M(G))) = \binom{m}{2} - 2 N_\triangle + 1, \qquad \mu^1(T_3(M(G))) = m - 1, \qquad \mu^2(T_3(M(G))) = \binom{m-1}{2} - N_\triangle,$$
     $$\Delta_{\mathrm{HRW}}(T_3(M(G))) = \frac{(m - 1)(m + 2)}{2} + N_\triangle.$$
   - For the uniform matroid $U_{3, n}$ ($N_\triangle = 0$, $n \ge 4$), $S_n$-invariance reduces the canonical Euclidean quotient operator $G_P = P Q_{\mathrm{FY}} P^T$ on its $S_n$-invariant 2-plane $\operatorname{span}(\mathbf{1}_1/\sqrt{n}, \mathbf{1}_2/\sqrt{\binom{n}{2}})$ to the $2 \times 2$ block $\begin{pmatrix} 2 - n & \sqrt{2(n-1)} \\ \sqrt{2(n-1)} & -1 \end{pmatrix}$ with exact eigenvalues $\lambda_+ = +1$ and $\lambda_- = -n$ (and all non-trivial irreducible representations strictly non-positive in $[-n, 0]$), giving the exact Euclidean Hodge–Riemann spectral gap $\kappa_{\mathrm{HR}}^{\mathrm{Euc}}(U_{3, n}) = 1/n$.

3. **Brändén–Huh–Kirchhoff Lorentzian Hessian & Schur-Product Theorem (`[P]`):**
   Let $G = (V, E)$ be a connected simple graph ($|V| = n \ge 3$, $r = n - 1 \ge 2$, $|E| = m$) with oriented incidence matrix $B \in \mathbb{R}^{n \times m}$, Laplacian $L = B B^T$, Moore–Penrose pseudoinverse $L^+$, transfer-current orthogonal projection $Y = B^T L^+ B \in \operatorname{Sym}_m(\mathbb{R})$ ($Y^2 = Y$, $Y \succeq 0$, $\operatorname{tr}(Y) = r$), and edge-inclusion probability vector $p_e = Y_{ee}$. By Kirchhoff's Matrix-Tree Theorem, the homogeneous basis-generating polynomial $g_{M(G)}(x) = \sum_{T \in \mathcal{T}(G)} \prod_{e \in T} x_e = \det'(B \operatorname{diag}(x) B^T)$ satisfies at $x = \mathbf{1}$:
   $$\partial_e \ln g_M(\mathbf{1}) = Y_{ee} = p_e, \qquad K^{\mathrm{HR}}_{ef} := \partial_e \partial_f \ln g_M(\mathbf{1}) = -b_e^T L^+ b_f b_f^T L^+ b_e = -Y_{ef}^2 \quad (\forall\, e, f \in E),$$
   i.e., **$\nabla^2 \ln g_{M(G)}(\mathbf{1}) = -Y^{\circ 2}$** (exact negative Hadamard square), with exact transfer-current conservation $\mathbf{1}^T Y^{\circ 2} \mathbf{1} = \sum_{e,f} Y_{ef}^2 = \sum_e (Y^2)_{ee} = \operatorname{tr}(Y) = r$.
   - *3-line proof of Lorentzian signature:* Since $Y \succeq 0$, the **Schur Product Theorem** implies $Y^{\circ 2} = Y \circ Y \succeq 0$, hence $K^{\mathrm{HR}} = -Y^{\circ 2} \preceq 0$. The normalized Hessian $H^{\mathrm{Lor}}(M(G)) := g_M(\mathbf{1})^{-1} \nabla^2 g_M(\mathbf{1}) = \mathbf{p}\mathbf{p}^T - Y^{\circ 2}$ is a rank-1 positive semidefinite perturbation of $-Y^{\circ 2} \preceq 0$, so Weyl's inequality forces $\lambda_2(H^{\mathrm{Lor}}) \le \lambda_1(-Y^{\circ 2}) \le 0$. Conversely, $\mathbf{1}^T H^{\mathrm{Lor}} \mathbf{1} = (\mathbf{1}^T \mathbf{p})^2 - \mathbf{1}^T Y^{\circ 2} \mathbf{1} = r^2 - r = r(r - 1) > 0$, whence $\lambda_1(H^{\mathrm{Lor}}) \ge r(r - 1)/m > 0$. Therefore $H^{\mathrm{Lor}}(M(G))$ has **exact Lorentzian signature** with a unique positive eigenvalue $\lambda_1 > 0 \ge \lambda_2 \ge \dots \ge \lambda_m$. $\square$

### Theorem `[P1b]` ($2$-Adic & Prime-Affine Combinatorial Hodge Rigidity)

1. **$2$-Adic Parity Quotient Rigidity (`[P]`):** For every $k \ge 3$ and odd $q, d$ with $\gcd(q, 2) = 1$, the Lagarias–Bernstein parity map $\Phi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \mathbb{Z}/2^k\mathbb{Z}$ is a graph isomorphism from the undirected parity quotient $U(H_k^{(q,d)})$ to the universal undirected binary de Bruijn graph $U(B_k)$. Hence $M(U(H_k^{(q,d)})) \cong M(U(B_k))$ as graphic matroids, forcing exact $(q, d)$-equality of all Chow rings $A^\bullet(T_3(M))$, Euclidean Hodge–Riemann spectra, HRW log-concavity excesses, and Brändén–Huh Lorentzian Hessians across all odd $(q, d)$.
2. **Prime-Affine Schreier $d$-Rigidity (`[P]`):** For every prime $p \nmid 2 q d$, the scaling bijection $x \mapsto d \cdot x$ on $\mathbb{F}_p$ conjugates $x \mapsto (q x + 1) 2^{-v}$ to $x \mapsto (q x + d) 2^{-v}$, inducing a graph isomorphism $\mathcal{S}_p^{(q, 1)}(4) \cong \mathcal{S}_p^{(q, d)}(4)$ and therefore exact isomorphism of graphic matroids, Chow rings, and Lorentzian Hessians across all $d \not\equiv 0 \pmod p$. When $p \mid d$ (Abelian $3x+p$), $0$ decouples as an isolated fixed point and the affine action collapses to the multiplicative subgroup $H_p = \langle 2, 3 \rangle \le \mathbb{F}_p^\times$, breaking the isomorphism whenever $H_p \neq \mathbb{F}_p^\times$ or the affine shift alters cycle structure. $\square$

### Computational Verification (`inst1_chow_kahler.c`, `[C]`, `0` errors, `0.209 s`)

**Table 1A — Exact Chow Ring $A^\bullet(M)$ & Kähler Package on 12 Benchmark Matroids (`0` PD/HL/HR/AHK/HRW errors):**

| Matroid | $(r, d)$ | $n$ | $|\mathcal{L}|$ | $\dim A^1$ | $\mathrm{sig}(Q_{\mathrm{FY}})$ | $\mathrm{sig}(Q_{\mathrm{Euc}})$ | $\lambda_{\min}(-Q|_{P^1})$ | $\kappa_{\mathrm{HR}}^{\mathrm{Euc}}$ | $(\mu^0, \dots, \mu^d)$ | $\max|\mu_{\mathrm{Chow}} - \mu_{\mathrm{Mob}}|$ | `rel_err` |
|---|---:|---:|---:|---:|:---:|:---:|---:|---:|---|---:|---:|
| $U_{3,4}$ | $(3,2)$ | 4 | 12 | 7 | $(1, 6)$ | $(1, 6)$ | 0.7143 | 0.2500 ($1/4$) | $(1,3,3)$ | `0.00e+00` | `0.00e+00` |
| $U_{3,5}$ | $(3,2)$ | 5 | 17 | 11 | $(1, 10)$ | $(1, 10)$ | 0.8182 | 0.2000 ($1/5$) | $(1,4,6)$ | `0.00e+00` | `0.00e+00` |
| $U_{3,6}$ | $(3,2)$ | 6 | 23 | 16 | $(1, 15)$ | $(1, 15)$ | 0.8750 | 0.1667 ($1/6$) | $(1,5,10)$ | `0.00e+00` | `0.00e+00` |
| $U_{3,7}$ | $(3,2)$ | 7 | 30 | 22 | $(1, 21)$ | $(1, 21)$ | 0.9091 | 0.1429 ($1/7$) | $(1,6,15)$ | `0.00e+00` | `0.00e+00` |
| $M(K_4)$ | $(3,2)$ | 6 | 15 | 8 | $(1, 7)$ | $(1, 7)$ | 0.7045 | 0.3139 | $(1,5,6)$ | `0.00e+00` | `0.00e+00` |
| $F_7$ (Fano, non-$\mathbb{R}$) | $(3,2)$ | 7 | 16 | 8 | $(1, 7)$ | $(1, 7)$ | 0.7500 | 0.3394 | $(1,6,8)$ | `0.00e+00` | `0.00e+00` |
| $F_7^-$ (non-Fano, non-$\mathbb{F}_2$) | $(3,2)$ | 7 | 18 | 10 | $(1, 9)$ | $(1, 9)$ | 0.7711 | 0.2899 | $(1,6,9)$ | `0.00e+00` | `0.00e+00` |
| $U_{4,5}$ | $(4,3)$ | 5 | 27 | 21 | $(1, 20)$ | $(1, 20)$ | 1.8156 | 0.2276 | $(1,4,6,4)$ | `0.00e+00` | `0.00e+00` |
| $U_{4,6}$ | $(4,3)$ | 6 | 43 | 36 | $(1, 35)$ | $(1, 35)$ | 2.7132 | 0.1441 | $(1,5,10,10)$ | `0.00e+00` | `0.00e+00` |
| $M(K_{2,3})$ | $(4,3)$ | 6 | 34 | 27 | $(1, 26)$ | $(1, 26)$ | 3.0530 | 0.2082 | $(1,5,10,7)$ | `0.00e+00` | `0.00e+00` |
| $M(K_4\text{-subdiv})$ | $(4,3)$ | 7 | 38 | 30 | $(1, 29)$ | $(1, 29)$ | 4.0232 | 0.1843 | $(1,6,13,10)$ | `0.00e+00` | `0.00e+00` |
| $M(W_4)$ | $(4,3)$ | 8 | 43 | 34 | $(1, 33)$ | $(1, 33)$ | 5.0974 | 0.1902 | $(1,7,17,14)$ | `0.00e+00` | `0.00e+00` |

**Table 1B — Brute-Force Spanning-Tree Audit of $\nabla^2 \ln g_M(\mathbf{1}) = -Y^{\circ 2}$, $H^{\mathrm{Lor}} = \mathbf{p}\mathbf{p}^T - Y^{\circ 2}$, and $T_3(M(G))$ (`0` errors):**

| Graph | Spanning Trees | $\max|\text{BF} - (-Y^{\circ 2}, H^{\mathrm{Lor}})|$ | $\mathrm{sig}(H^{\mathrm{Lor}})$ | $\lambda_1(H^{\mathrm{Lor}})$ | $N_\triangle$ | $\dim A^1(T_3)$ (Chow / formula) | $\mu^2(T_3)$ (Chow / formula) |
|---|---:|---:|:---:|---:|---:|---:|---:|
| $M(K_4)$ | 16 | `8.88e-15` | $(1, 5)$ | 1.00000 | 4 | 8 / 8 | 6 / 6 |
| $M(K_{2,3})$ | 12 | `5.33e-15` | $(1, 5)$ | 2.00000 | 0 | 16 / 16 | 10 / 10 |
| $M(K_4\text{-subdiv})$ | 24 | `7.11e-15` | $(1, 6)$ | 1.73012 | 2 | 18 / 18 | 13 / 13 |
| $M(W_4)$ | 45 | `7.11e-15` | $(1, 7)$ | 1.50590 | 4 | 21 / 21 | 17 / 17 |

**Table 1C — $2$-Adic Quotient Rigidity across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` vs. $U(B_k)$ (`0` errors):**

| $k$ | $(N, m, N_\triangle)$ | $\mathrm{sig}(H^{\mathrm{Lor}})$ | $\lambda_1(H^{\mathrm{Lor}})$ | $\kappa_{\mathrm{Lor}}$ | $\lambda_{\max}(Y^{\circ 2})$ | $\dim A^1(T_3)$ | $\Delta_{\mathrm{HRW}}(T_3)$ | `5-map max_diff` |
|---:|:---:|:---:|---:|---:|---:|---:|---:|---:|
| 3 | $(8, 13, 4)$ | $(1, 12)$ | 3.276152 | 6.126549 | 0.558934 | 71 (Euc $\kappa_{\mathrm{HR}} = 0.085965$) | 82 | `5.11e-15` |
| 4 | $(16, 29, 4)$ | $(1, 28)$ | 7.322238 | 13.467952 | 0.551021 | 399 | 410 | `1.07e-14` |
| 5 | $(32, 61, 4)$ | $(1, 60)$ | 15.337816 | 28.051419 | 0.549052 | 1823 | 1834 | `1.14e-13` |

**Table 1D — Prime-Affine Schreier Graphic Matroids $M(\mathcal{S}_p^{(q,d)}(4))$ (`60/60` Lorentzian signatures verified, `global_max_d_diff = 5.68e-14`, `0` errors):**

| $p$ | $m(3x)$ | $\lambda_1(3x+1)$ | $\kappa_{\mathrm{Lor}}(3x)$ | $\lambda_{\max}(Y^{\circ 2})$ | $\Delta_{\mathrm{HRW}}(T_3)$ | `max_d_diff(3x)` | $\kappa_{\mathrm{Lor}}(5x+1)$ | $\kappa_{\mathrm{Lor}}(7x+1)$ | $\kappa_{\mathrm{Lor}}(3x+p)$ [$|H_p|$] |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 30 | 3.05508 | 10.82343 | 0.35790 | 459 | `5.33e-15` | 11.38950 | 10.82343 | 12.09162 [10] |
| 13 | 40 | 3.32428 | 13.87176 | 0.30682 | 811 | `1.78e-14` | 11.95454 | 12.17251 | 13.30048 [12] |
| 17 | 56 | 4.35644 | 15.93211 | 0.30803 | 1579 | `1.07e-14` | 15.93211 | 17.66931 | 20.71070 [16] |
| 19 | 57 | 5.43041 | 17.76788 | 0.33830 | 1631 | `7.11e-15` | 18.54343 | 17.74701 | 24.36721 [18] |
| 23 | 81 | 5.76199 | 23.68867 | 0.28020 | 3278 | `1.42e-14` | 22.52888 | 21.67766 | 12.77214 [11] |
| 29 | 103 | 7.39556 | 30.35783 | 0.28092 | 5292 | `2.13e-14` | 29.80719 | 29.68558 | 28.82186 [28] |
| 31 | 111 | 7.88791 | 32.20666 | 0.27712 | 6149 | `3.55e-14` | 31.80731 | 31.70209 | 37.06946 [30] |
| 37 | 135 | 9.42358 | 36.13687 | 0.28197 | 9094 | `5.68e-14` | 38.12940 | 37.22863 | 37.99113 [36] |
| 41 | 151 | 10.39114 | 41.95773 | 0.27333 | 11375 | `5.68e-14` | 42.49515 | 42.36039 | 43.19176 [40] |
| 43 | 159 | 10.90445 | 44.98289 | 0.27358 | 12610 | `1.42e-14` | 42.33186 | 44.79146 | 45.84957 [42] |

---

## Section 2: 512-Bit Bulk Chow Rings, Exact Two-State Sturmian Collapse & $\mathbb{F}_2[t]$ Uniform Kähler Crystal (`[P2]`)

### Theorem `[P2]` (Exact $\mathbb{F}_2[t]$ Uniform Crystal $U_{3, 7}$ and Exact Two-State Sturmian Carry-Matroid Collapse for $3x+d$)

For a length-$W = 8$ MSB-carry window $\mathbf{c} = (c_0, \dots, c_7)$ with path natural visibility graph $\mathrm{NVG}_8(\mathbf{c})$ (edges $(i, i+1)$ plus chords $(i, j)$, $j \ge i+2$, whenever $(c_k - c_i)(j - i) < (c_j - c_i)(k - i)$ for all $i < k < j$):

1. **Carry-Free $\mathbb{F}_2[t]$ Uniform Crystal (`[P]`):** Under polynomial Collatz $P \mapsto ((t+1)P + 1)/t^{v_t(\cdot)}$ over $\mathbb{F}_2[t]$, there are zero carries, so $c_j = \deg((t+1)P+1) - \deg(P) \equiv 1$ identically. Hence no chord satisfies the strict visibility inequality, $\mathrm{NVG}_8(\mathbf{1}) = P_8$ (7 bridges, $N_\triangle = 0$), and $T_3(M(\mathrm{NVG}_8(\mathbf{1}))) = U_{3, 7}$ identically. By `[P1a]`, every $\mathbb{F}_2[t]$ window has exact invariants:
   $$\dim A^1(U_{3,7}) = 22,\quad (\mu^0, \mu^1, \mu^2) = (1, 6, 15),\quad \Delta_{\mathrm{HRW}} = 21,\quad \kappa_{\mathrm{HR}}^{\mathrm{Euc}} = \frac{1}{7},\quad \mathrm{sig}(Q) = (1, 21),$$
   and on $M(P_8)$, $Y = I_7 \implies H^{\mathrm{Lor}}(M(P_8)) = \mathbf{1}\mathbf{1}^T - I_7$ with exact eigenvalues $\{+6, -1^{(6)}\}$ and Lorentzian gap $\kappa_{\mathrm{Lor}} = 6$.

2. **Exact Two-State Cactus-Matroid Collapse for High-Altitude $3x+d$ (`[P]`):** At high altitude ($x \in [2^{511}, 2^{512})$, $|d| \le 11$), $c_j(\theta) = 1 + \mathbf{1}_{\{\theta + j\alpha_3\} \ge 1 - \alpha_3} \in \{1, 2\}$ is the exact Sturmian sequence of irrational slope $\alpha_3 = \log_2 3 - 1 \approx 0.5849625007$. Because $\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$, both `11` and `222` are forbidden. Thus a chord $(i, j)$ with $j \ge i+2$ occurs **if and only if** $j = i + 2$ and $(c_i, c_{i+1}, c_{i+2}) = (2, 1, 2)$ (every `1` is isolated, so no chord can jump over a `2` of height 2, and every interior `1` is strictly flanked by two `2`s). Furthermore, because `11` is forbidden, consecutive `2-1-2` valleys share at most a vertex (never an edge!), so $\mathrm{NVG}_8(\mathbf{c})$ is always a **cactus graph** of $k \in \{2, 3\}$ edge-disjoint triangles plus $7 - 2k$ bridges, yielding graphic matroid $M(\mathrm{NVG}_8(\mathbf{c})) \cong C_3^{\oplus k} \oplus U_{1, 7-2k}$!
   - Partitioning $[0, 1)$ at the $8$ Sturmian cut points $\{(1 - (j+1)\alpha_3) \bmod 1 : j = 0, \dots, 7\}$ produces exactly $W + 1 = 9$ legal words that partition into **exactly two matroid classes**:
     - **Class I ($k = 2$, $m = 9$, $N_\triangle = 2$; $5$ words; exact probability $p_I = 6\log_2 3 - 9 \approx 0.50977500$):** $M \cong C_3^{\oplus 2} \oplus U_{1, 3}$, giving $\dim A^1(T_3) = 33$, $\Delta_{\mathrm{HRW}} = 38$, and on $M$, $Y = (I_3 - \frac{1}{3}J_3)^{\oplus 2} \oplus I_3$ so $H^{\mathrm{Lor}} = \mathbf{p}\mathbf{p}^T - Y^{\circ 2}$ has $2 \times 2$ symmetric-subspace block $\begin{pmatrix} 2 & 2\sqrt{2} \\ 2\sqrt{2} & 2 \end{pmatrix}$ with $\lambda_1 = 2 + 2\sqrt{2}$ and bridge-difference mode $\lambda_{\min} = -1$, yielding exact $\kappa_{\mathrm{Lor}} = 2 + 2\sqrt{2} \approx 4.828427$.
     - **Class II ($k = 3$, $m = 10$, $N_\triangle = 3$; $4$ words; exact probability $p_{II} = 10 - 6\log_2 3 \approx 0.49022500$):** $M \cong C_3^{\oplus 3} \oplus U_{1, 1}$, giving $\dim A^1(T_3) = 40$, $\Delta_{\mathrm{HRW}} = 48$, and $2 \times 2$ symmetric-subspace block $\begin{pmatrix} 10/3 & 2 \\ 2 & 0 \end{pmatrix}$ with eigenvalues $\frac{5 \pm \sqrt{61}}{3}$ ($\lambda_{\min} = \frac{5 - \sqrt{61}}{3} < -\frac{2}{3}$), yielding exact $\kappa_{\mathrm{Lor}} = \frac{\sqrt{61}+5}{\sqrt{61}-5} = \frac{43 + 5\sqrt{61}}{18} \approx 4.558403$.
   - Exact closed-form Sturmian expectations for all six `3x+d` maps (independent of $d$ up to $O(|d| 2^{-511})$):
     $$\mathbb{E}[\dim A^1(T_3)] = 103 - 42\log_2 3 \approx 36.431575, \qquad \mathbb{E}[\Delta_{\mathrm{HRW}}(T_3)] = 138 - 60\log_2 3 \approx 42.902250. \quad \square$$

### Computational Verification (`inst2_bulk_hodge.c`, `[C]`, `0` errors, `0.670 s`)

Across `12` ensembles $\times$ `2,000` independent 512-bit windows (`0` overflows, `0/72,000` Lorentzian/HR signature errors, `0/200` uncached audit discrepancies, `2,000/2,000` exact $\mathbb{F}_2[t]$ $U_{3,7}$ crystal matches):

**Table 2 — Channel A (Valuation-NVG $W=6$ $T_3$ Chow Ring & $W=12$ Lorentzian Gap) and Channel B (MSB-Carry $W=8$ $T_3$ Chow Ring & Lorentzian Gap):**

| Ensemble | Ch.A $\dim A^1$ | Ch.A $\kappa_{\mathrm{HR}}^{\mathrm{Euc}}$ | Ch.A $\Delta_{\mathrm{HRW}}$ | Ch.A $\kappa_{\mathrm{Lor}}(12)$ | Ch.A $\max|Z|$ | Ch.B $\dim A^1$ | Ch.B $\kappa_{\mathrm{HR}}^{\mathrm{Euc}}$ | Ch.B $\Delta_{\mathrm{HRW}}$ | Ch.B $\kappa_{\mathrm{Lor}}(8)$ | Ch.B $Z_{\dim A^1}$ | Ch.B $Z_{\mathrm{HRW}}$ | Ch.B $Z_{\mathrm{Lor}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Exact Sturmian** | — | — | — | — | — | **36.4316** | **0.120588** | **42.9022** | **4.69605** | — | — | — |
| `3x+1` | 25.3215 | 0.156552 | 36.9290 | 6.87705 | 0.00 | 36.5175 | 0.120485 | 43.0250 | 4.69274 | +0.00 | +0.00 | +0.00 |
| `3x-1` | 25.2730 | 0.156738 | 36.8415 | 6.84204 | 0.75 | 36.5035 | 0.120502 | 43.0050 | 4.69328 | -0.13 | -0.13 | +0.13 |
| `3x+5` | 24.9975 | 0.157136 | 36.3185 | 6.86905 | 1.29 | 36.4545 | 0.120560 | 42.9350 | 4.69517 | -0.57 | -0.57 | +0.57 |
| `3x-5` | 25.3855 | 0.156742 | 36.9540 | 6.87879 | 0.35 | 36.4195 | 0.120602 | 42.8850 | 4.69652 | -0.89 | -0.89 | +0.89 |
| `3x+7` | 25.1600 | 0.156772 | 36.5350 | 6.87844 | 0.81 | 36.4510 | 0.120564 | 42.9300 | 4.69531 | -0.60 | -0.60 | +0.60 |
| `3x+11` | 25.3445 | 0.156458 | 36.9010 | 6.92894 | 1.10 | 36.2515 | 0.120802 | 42.6450 | 4.70300 | -2.41 | -2.41 | +2.41 |
| `5x+1` | 25.4675 | 0.156485 | 37.1650 | 6.96180 | 1.82 | 61.4760 | 0.097756 | 82.9010 | 4.41847 | +142.80 | +148.99 | -15.52 |
| `7x+1` | 25.3465 | 0.156500 | 36.9825 | 6.79850 | 1.67 | 27.9540 | 0.132541 | 30.4310 | 5.31460 | -92.71 | -94.09 | +110.87 |
| `F_2[t]` ($U_{3,7}$) | 24.9480 | 0.157672 | 36.1550 | 6.91984 | 2.06 | 22.0000 | 0.142857 | 21.0000 | 6.00000 | -185.50 | -197.00 | +433.02 |
| `SyncVM3(0.25)` | 25.7675 | 0.155465 | 37.7275 | 6.90963 | 2.08 | 37.4625 | 0.119960 | 44.8205 | 4.74743 | +5.48 | +6.78 | +6.65 |
| `Geom(1/2)` | 25.4435 | 0.156478 | 37.1095 | 6.86688 | 0.47 | 46.2040 | 0.112064 | 58.8240 | 4.60389 | +26.40 | +28.09 | -5.87 |
| `IID-Carry(a3)` | 25.4895 | 0.156289 | 37.2185 | 6.86578 | 0.65 | 41.4990 | 0.116570 | 51.8465 | 4.66978 | +15.59 | +17.71 | -1.62 |

- **Bulk $d$-blindness certified `[C]`:** Across all six `3x+d` maps, `max |Z|_A = 1.29`, `max |Z|_B = 2.41`, and `max |Z vs exact 9-word Sturmian| = 2.30`.

---

## Section 3: All-413 Real Primitive Cycle Lorentzian & Combinatorial Hodge Atlas (`[P3]`, `[C]`, `[R]`)

### Theorem `[P3]` (Exact Cyclic-Shift Congruence & Conservation of Cycle Hodge–Lorentzian Invariants)

Let $\mathbf{v} = (v_0, \dots, v_{L-1})$ ($L \ge 5$) be the valuation tuple of a primitive cycle, and let $G(\mathbf{v}) = \mathrm{NVG}(\mathbf{v})$ be its cyclic natural visibility graph (2-connected, loopless, $m = |E|$ edges, rank $r = L - 1 \ge 4$).

1. **Exact Cyclic-Shift Congruence (`[P]`):** Any cyclic rotation $(R_s \mathbf{v})_i = v_{(i+s)\bmod L}$ induces a graph automorphism $G(\mathbf{v}) \xrightarrow{\sim} G(R_s \mathbf{v})$, which conjugates the vertex Laplacian by a vertex permutation $P_V$ and the transfer-current matrix by an edge permutation $P_E$: $Y(R_s \mathbf{v}) = P_E Y(\mathbf{v}) P_E^T$. Because Hadamard squaring and diagonal extraction commute with permutation congruence,
   $$K^{\mathrm{HR}}(R_s \mathbf{v}) = P_E K^{\mathrm{HR}}(\mathbf{v}) P_E^T, \qquad H^{\mathrm{Lor}}(R_s \mathbf{v}) = P_E H^{\mathrm{Lor}}(\mathbf{v}) P_E^T, \qquad \mathbf{p}(R_s \mathbf{v}) = P_E \mathbf{p}(\mathbf{v}).$$
   Since $\lambda_1(H^{\mathrm{Lor}}) > 0 \ge \lambda_2(H^{\mathrm{Lor}})$ is strictly simple (by `[P1a]` Part 3), its unit eigenvector $\mathbf{v}_1$ transforms equivariantly ($\mathbf{v}_1(R_s \mathbf{v}) = \pm P_E \mathbf{v}_1(\mathbf{v})$), and the triangle count $N_\triangle$ is graph-isomorphism invariant. Therefore every spectral, Frobenius, inner-product, and $T_3$-Chow invariant of $(H^{\mathrm{Lor}}, Y^{\circ 2}, \mathbf{p}, \mathbf{v}_1, N_\triangle)$ is **100% invariant under cyclic shifts**.
2. **Exact Primitive Moments Without Full Diagonalization (`[P]`):** Because $H^{\mathrm{Lor}}_{ee} = 0$ identically, $\operatorname{tr}(H^{\mathrm{Lor}}) = \sum_{k=1}^m \lambda_k = 0$ and $\sum_{k=1}^m \lambda_k^2 = \|H^{\mathrm{Lor}}\|_F^2$. Given only the unique positive eigenvalue $\lambda_1 > 0$, the exact root-mean-square and standard deviation of all $m - 1$ primitive Hodge–Riemann eigenvalues $\lambda_2, \dots, \lambda_m \le 0$ are given in closed form by
   $$\mathrm{RMS}_{\mathrm{prim}} = \sqrt{\frac{\|H^{\mathrm{Lor}}\|_F^2 - \lambda_1^2}{m - 1}}, \qquad \sigma_{\mathrm{prim}} = \sqrt{\mathrm{RMS}_{\mathrm{prim}}^2 - \left(\frac{\lambda_1}{m - 1}\right)^2}. \quad \square$$

### Observables `O1..O8`, Self-Audits & Arrangement Sensitivity (`inst3_cycle_hodge.c`, `[C]`, `0` errors, `6.628 s`)

On every cycle we evaluate `8` exact cyclic-shift-invariant Combinatorial Hodge / Lorentzian observables:
- `O1:lor_lam1` $= \lambda_1(H^{\mathrm{Lor}}) / (L - 1)$ (normalized unique positive Lorentzian eigenvalue),
- `O2:hr_rmsgap` $= \lambda_1(H^{\mathrm{Lor}}) / \mathrm{RMS}_{\mathrm{prim}}$ (exact Hodge–Riemann primitive spectral gap),
- `O3:prim_disp` $= \sigma_{\mathrm{prim}} / \lambda_1(H^{\mathrm{Lor}})$ (exact primitive Hodge–Riemann spectral dispersion),
- `O4:schur_dom` $= \sum_e Y_{ee}^4 / \|Y^{\circ 2}\|_F^2$ (exact Rayleigh–Schur diagonal dominance of the log-Hessian),
- `O5:hr_renyi2` $= -\ln\bigl(\|Y^{\circ 2}\|_F^2 / (\operatorname{tr} Y^{\circ 2})^2\bigr) / \ln m$ (log-Hessian Hodge–Riemann spectral Rényi-2 entropy),
- `O6:hr_pquad` $= (\mathbf{p}^T Y^{\circ 2} \mathbf{p}) / \|\mathbf{p}\|_2^4$ (Hodge–Riemann quadratic curvature on the Kirchhoff direction $\mathbf{p}$),
- `O7:lor_align` $= \cos^2\theta(\mathbf{v}_1, \mathbf{p}) = (\mathbf{v}_1^T \mathbf{p})^2 / \|\mathbf{p}\|_2^2$ (Lorentzian–Kirchhoff principal-axis alignment),
- `O8:t3_hrw` $= 1 - \mu^2(T_3(M)) / (\mu^1(T_3(M)))^2$ (exact rank-3 truncation Chow-ring HRW log-concavity margin).

**Exact Self-Audits (`0` total errors):**
- **Canonical census:** `413` primitive cycles (`q in {3,5,7}`, odd `|d| <= 199`, $\gcd(q,d)=1$, $x_{\min} \le 200{,}000$, $L \ge 5$), `neg3_StratA = 0`, `6,017` non-trivial cyclic shifts, `max_L = 167`, `max_S = 393`.
- **Brute-force spanning-tree audit** (`8` cycles, $m \le 15$): `errs = 0`, `max_err = 2.78e-16`.
- **Full-spectrum Householder Lorentzian & conservation audit** (`413/413` real cycles): `sig_errs = 0` (`n_pos == 1` and $\lambda_{\min}(Y^{\circ 2}) \ge 0$ on `413/413`), `conservation_errs = 0` ($|\mathbf{1}^T Y^{\circ 2} \mathbf{1} - (L-1)| < 10^{-10}$ on `413/413`).
- **Lanczos vs. full-Householder cross-check** (`413/413` cycles): `errs = 0`, `max_diff = 1.88e-10`.
- **Cyclic-rotation invariance audit** (`6,017/6,017` shifts): `rot_errs = 0`, `max_diff = 2.17e-09`.
- **Null-ensemble signature & conservation audit** (`52,864` null draws + `407` sorted controls): `null_sig_errs = 0`, `null_cons_errs = 0`.

**Table 3A — Arrangement Sensitivity (`407` non-trivial cycles; `252` with $L \ge 8$) & Sorted-Multiset Positive Control:**

| Observable | Active (all `407`) | Active ($L \ge 8$, `252`) | Sorted-Control $Z_{\mathrm{pos}}$ |
|---|---:|---:|---:|
| `O1:lor_lam1` | 407/407 (100.0%) | 252/252 (100.0%) | **-35.68** |
| `O2:hr_rmsgap` | 407/407 (100.0%) | 252/252 (100.0%) | **+34.59** |
| `O3:prim_disp` | 406/407 (99.8%) | 252/252 (100.0%) | **-8.70** |
| `O4:schur_dom` | 407/407 (100.0%) | 252/252 (100.0%) | **-50.24** |
| `O5:hr_renyi2` | 406/407 (99.8%) | 252/252 (100.0%) | **-21.63** |
| `O6:hr_pquad` | 406/407 (99.8%) | 252/252 (100.0%) | +1.59 |
| `O7:lor_align` | 407/407 (100.0%) | 252/252 (100.0%) | **-6.25** |
| `O8:t3_hrw` | 404/407 (99.3%) | 252/252 (100.0%) | **-8.93** |

All `8/8` observables are genuinely arrangement-sensitive (`99.3%–100.0%` overall, `100.0%` for $L \ge 8$) with `max |Z_pos| = 50.24`.

**Table 3B — Null 1: $\mathcal{P}(\mathbf{v})$ Fixed-Multiset Permutation Stouffer $Z$ (`N_null = 64`; Bonferroni $\alpha = 0.01$ thr = `3.574`):**

| Stratum ($n$) | `O1` | `O2` | `O3` | `O4` | `O5` | `O6` | `O7` | `O8` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d(d>0) StratA` (92) | -0.64 | +0.46 | +0.49 | -1.52 | -1.43 | +0.79 | -0.72 | +0.29 |
| `3x+d(d>0) StratB` (41) | +0.53 | -0.36 | +0.38 | +0.51 | +0.19 | +0.01 | +0.01 | -0.81 |
| `3x+d(d<0) StratB` (79) | +1.26 | -1.53 | +1.59 | +1.34 | -0.40 | +1.08 | -0.82 | +0.06 |
| `5x+d(d>0) StratA` (34) | -0.55 | +0.51 | -0.15 | -0.40 | -0.23 | +0.21 | -0.01 | +0.23 |
| `5x+d(d>0) StratB` (74) | +0.38 | -0.37 | +0.31 | +0.41 | -0.40 | +0.59 | -0.57 | -0.61 |
| `5x+d(d<0) ALL` (31) | +0.77 | -0.87 | +1.14 | -0.44 | -1.36 | +0.98 | -0.94 | -0.03 |
| `7x+d StratA` (14) | -0.01 | +0.04 | +0.53 | +0.18 | -0.46 | +0.60 | -0.51 | +0.39 |
| `7x+d StratB` (48) | -2.22 | +2.00 | -0.64 | -2.46 | -2.56 | +0.31 | -0.56 | +0.89 |
| **`3x+d ALL StratB` (120)** | **+1.34** | **-1.46** | **+1.52** | **+1.38** | **-0.22** | **+0.88** | **-0.66** | **-0.43** |

**Table 3C — Null 2: $\mathcal{G}(L, S)$ Conditioned Geometric Stouffer $Z$ (`N_null = 64`; Bonferroni $\alpha = 0.01$ thr = `3.574`):**

| Stratum ($n$) | `O1` | `O2` | `O3` | `O4` | `O5` | `O6` | `O7` | `O8` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d(d>0) StratA` (92) | -1.47 | +1.44 | +0.15 | -1.68 | -1.50 | +0.74 | -0.73 | +1.14 |
| `3x+d(d>0) StratB` (41) | +0.30 | -0.29 | +0.30 | +0.38 | +0.33 | -0.01 | +0.06 | -0.27 |
| `3x+d(d<0) StratB` (79) | +1.44 | -1.57 | +1.36 | +1.41 | +0.06 | +1.16 | -1.02 | -0.03 |
| `5x+d(d>0) StratA` (34) | -1.08 | +0.99 | -0.13 | -1.04 | -1.30 | +0.83 | -0.62 | +1.06 |
| `5x+d(d>0) StratB` (74) | +1.36 | -1.33 | +0.42 | +1.54 | +0.43 | +0.29 | -0.25 | -1.10 |
| `5x+d(d<0) ALL` (31) | -0.16 | +0.01 | +0.84 | -0.59 | -0.71 | +0.58 | -0.51 | -0.53 |
| `7x+d StratA` (14) | -0.09 | +0.11 | +0.69 | +0.13 | -0.37 | +0.97 | -0.76 | -0.03 |
| `7x+d StratB` (48) | -1.69 | +1.61 | -0.35 | -1.84 | -1.80 | +0.47 | -0.65 | +1.46 |
| **`3x+d ALL StratB` (120)** | **+1.34** | **-1.44** | **+1.28** | **+1.36** | **+0.24** | **+0.93** | **-0.79** | **-0.18** |

**Outlier Diagnosis (`[C]`):** Across all `128` disjoint cells (`8` strata $\times$ `8` observables $\times$ `2` nulls), there are **`0/128` Bonferroni outliers** (`|Z| > 3.574`). The single largest $|Z|$ in the entire `128`-cell matrix is `-2.56` (`7x+d StratB`, `O5`, Null 1, consistent with standard extreme-value noise across `128` normal draws). Across all `3x+d StratB` cells (`d > 0`, `d < 0`, and pooled `120` cycles $\times$ `8` observables $\times$ `2` nulls), the maximum $|Z|$ is **`1.590`** (`0` outliers).

---

## Section 4: Epistemic Ledger & Elimination Filter Decision

| Claim ID | Tag | Statement & Evidence |
|---|:---:|---|
| `P1a` | `[P]` / `[C]` | Exact Chow ring $A^\bullet(M)$, FY basis, Poincaré Duality, Hard Lefschetz, Hodge–Riemann signature $(1, \dim A^1 - 1)$, AHK $\mu^k = \deg(\alpha^{d-k}\beta^k)$, closed-form $T_3(M(G))$ formulas, $\kappa_{\mathrm{HR}}^{\mathrm{Euc}}(U_{3,n}) = 1/n$, and Brändén–Huh–Kirchhoff $\nabla^2 \ln g_{M(G)}(\mathbf{1}) = -Y^{\circ 2} \preceq 0$ (`0` errors on 12 benchmarks & brute-force audits). |
| `P1b` | `[P]` / `[C]` | Exact $2$-adic $5$-map $(q,d)$-rigidity ($k = 3, 4, 5$, `max_diff <= 1.14e-13`) and prime-affine Schreier $3$-map $d$-rigidity ($10$ primes $p \in [11, 43]$, `60/60` Lorentzian signatures, `global_max_d_diff = 5.68e-14`). |
| `P2` | `[P]` / `[C]` | Exact $\mathbb{F}_2[t]$ $U_{3,7}$ Kähler crystal (`2000/2000` exact) and exact two-state cactus-matroid Sturmian collapse ($C_3^{\oplus 2} \oplus U_{1,3}$ vs. $C_3^{\oplus 3} \oplus U_{1,1}$); bulk $6$-map `3x+d` $d$-blindness (`max |Z|_A = 1.29`, `max |Z|_B = 2.41`, `max |Z vs Sturmian| = 2.30`) with massive separation from `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)`, and `IID-Carry(a3)`. |
| `P3` | `[P]` / `[C]` | Exact cyclic-shift congruence & transfer-current conservation across all `413` real primitive cycles (`6,017/6,017` shifts `rot_errs = 0`, `413/413` full-spectrum Lorentzian signatures `sig_errs = 0`, `8/8` arrangement sensitivity, `max |Z_pos| = 50.24`). |
| `C459` | **`[R]`** | **Elimination Filter Test `486` KILLED:** `0/128` Bonferroni outliers across all `8` strata $\times$ `8` observables $\times$ `2` nulls (`max |Z| = 1.590` in `3x+d StratB`), exact local $(q,d)$/$d$-rigidity, and complete high-altitude bulk $d$-blindness. Combinatorial Hodge Theory on Collatz matroids carries no $3x+1$-specific obstruction. |


---

# Wave 198B-B — Continent `C460` (Elimination Filter Test `487`): Mapping Class Groups, Curve Complex, Penner Pseudo-Anosov Dilatations & Heegaard Splittings

> **Milestone:** `460` Continents (`C460`, Elimination Filter Test `487`)  
> **Domain:** Mapping Class Groups $\mathrm{Mod}(S_{g,n})$, Farey / Curve Complex $\mathcal{C}(S_{1,1})$, Nielsen–Thurston Classification, Penner Pseudo-Anosov Train Tracks ($\lambda_{\mathrm{pA}}$ vs $\lambda_{\mathrm{hom}}$ & Torelli Excess), Kontsevich–Zorich Symplectic Lyapunov Exponents, and Genus-1 / Genus-2 Heegaard Splittings ($d_{\mathcal{H}}$ & $|H_1(M_\phi; \mathbb{Z})|$)  
> **Final Verdict:** **`[R]` REFUTED / ELIMINATED** — Zero $3x+1$-specific Diophantine cycle obstruction (`0/128` Bonferroni hits, global $\max |Z| = 2.48 < 3.574$; `100%` bulk $d$-blindness across six $3x+d$ maps with $\max|Z| = 2.01$; exact `0`-error $2$-adic and prime-affine $d$-rigidity).  
> **Reproducibility:** 3 standalone strict C11 instruments (`inst1_mcg_heegaard.c`, `inst2_bulk_mcg.c`, `inst3_cycle_mcg.c`) orchestrated by `replay.sh` (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`/binary): **`0` errors**, total wall time **`9.331 s`**.

---

## 0. Executive Summary & Epistemic Ledger

We test whether the topological-dynamical invariants of **surface mapping class groups** $\mathrm{Mod}(S_{1,1}) \cong \mathrm{SL}_2(\mathbb{Z})$ and $\mathrm{Mod}(S_2)$, the **Farey curve complex** $\mathcal{C}(S_{1,1})$, **Penner pseudo-Anosov Teichmüller dilatations** $\lambda_{\mathrm{pA}}$ (including strict **Torelli / non-orientable foliation excess** $\lambda_{\mathrm{pA}} > \lambda_{\mathrm{hom}}$), **modular-surface Markov–Lagrange systoles**, **symplectic Kontsevich–Zorich Lyapunov ratios**, and **3-manifold Heegaard splitting torsion** $|H_1(H_1 \cup_\phi H_2; \mathbb{Z})|$ detect any $3x+1$-specific Diophantine obstruction separating Collatz $3x+1$ from its mandatory controls ($3x-1$, $3x+5$, $3x-5$, $3x+7$, $3x+11$, $5x+1$, $7x+1$, carry-free $\mathbb{F}_2[t]$, synchronized Markov `SyncVM3(0.25)`, `Geom(1/2)`, `IID-Carry(a3)`, and matched cycle null ensembles $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$).

| ID | Claim / Result | Status | Primary Evidence |
| :--- | :--- | :---: | :--- |
| `P1a` | Exact Farey separating-chord distance $d_{\mathcal{F}}$, $\mathrm{SL}_2(\mathbb{Z})$-isometry, lens-space classification, Humphries $\mathrm{Mod}(S_2) \to \mathrm{Sp}(4, \mathbb{Z})$ + Burau $B_5(-1)$ minimal dilatation $\lambda_2^*$, 6-curve non-orientable Penner skew-form invariance $Q J_6 Q^T = J_6$ with strict Torelli gap $\lambda_{\mathrm{pA}} > \lambda_{\mathrm{hom}}$, and exterior-square Heegaard homology $|H_1(M_\phi)| = |\det C| = |(\Lambda^2 \rho_{\mathrm{Sp}}(\phi))_{6,1}|$ | `[P]` `[C]` | Proved in Section 1; verified in `inst1_mcg_heegaard.c` (`0` errors across `39,060` Farey pairs, `200` isometries, `49` lens spaces, `200` Penner words) |
| `P1b` | Exact $2$-adic ruler-word conjugacy lock across all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, $k = 3..7$) and exact prime-affine Schreier $\mathrm{Mod}(S_2)$ / $\mathrm{Sp}(4, \mathbb{F}_p)$ $d$-invariance (`3x+1 == 3x-1 == 3x+5` on all `10` primes $p \in [11, 43]$, `10/10` separation from `5x+1`, `7x+1`, `3x+p`) | `[P]` `[C]` | Proved in Section 2; `shift_errs = 0`, `inv_errs = 0`, `max_diff = 1.78e-15` ($2$-adic), `d_inv_errs = 0`, `max_diff = 0.00e+00` (prime-affine) |
| `P2` | Exact $\mathbb{F}_2[t]$ golden-mean Teichmüller lock ($\lambda_{\mathcal{T}}^{(1)} \equiv \ln\varphi$, $\tau_{\mathcal{F}} \equiv 1/2$, closed-form genus-2 Penner $\lambda_{\mathrm{pA}}^{(2)}$ & Torelli gap $\Delta_{\mathrm{pA/hom}}$), exact `5x+1`/`7x+1` Farey lock ($\tau_{\mathcal{F}} \equiv 1$), Sturmian forbidden-word separation (`73σ` to `6448σ` vs all non-$3x+d$ controls, including `+121.36σ` Farey drift vs `IID-Carry(a3)`), and `100%` bulk $d$-blindness across all six $3x+d$ maps | `[P]` `[C]` | Proved in Section 3; verified in `inst2_bulk_mcg.c` (`12` ensembles $\times 2{,}000 \times 48$, `0` overflows, `max_f2t_err = 1.67e-16`, `max|Z|(3x+d) = 2.01`) |
| `P3` | Exact all-`413` primitive cycle census (`6,017` non-trivial cyclic shifts, `0` negative-$d$ `3x+d` StratA), `8/8` arrangement-sensitive exact cyclic-invariant MCG / Penner / Heegaard observables (`rot_errs = 0`, `max|Z_pos| = 52.40`), and `0/128` Bonferroni hits (`global max|Z| = 2.48 < 3.574`) | `[P]` `[C]` | Proved in Section 4; verified in `inst3_cycle_mcg.c` (`sp4_errs = 0`, `j6_errs = 0`, `ineq_errs = 0`, `rot_errs = 0`) |
| `E487` | Mapping Class Groups, Curve Complex, Penner Pseudo-Anosov Dilatations & Heegaard Splittings as a $3x+1$-specific cycle obstruction | **`[R]`** | Complete elimination across finite-adic (`[P1b]`), 512-bit bulk (`[P2]`), and real primitive cycle (`[P3]`) regimes |

---

## 1. `[P1a]` Exact Mapping Class Groups, Curve Complex $\mathcal{C}(S_{1,1})$, Penner Train Tracks & Heegaard Splittings

### 1.1 Exact Farey Curve Complex Distance $d_{\mathcal{F}}$ & Genus-1 Heegaard Classification (`[P]`)

Let $\mathcal{F} = \mathcal{C}(S_{1,1})$ be the Farey graph with vertex set $\mathbb{Q} \cup \{\infty\} = \{p/q : \gcd(p, q) = 1,\; q \ge 0,\; (p,q) \neq (0,0)\}$ (with $\infty = 1/0$) and edge relation $\{p/q, r/s\} \in E(\mathcal{F}) \iff |ps - qr| = 1$.

**Theorem 1.1 (`[P]` Exact Separating-Chord Recurrence & $O(\log s)$ Stern–Brocot Algorithm).**
1. The left action of $\mathrm{SL}_2(\mathbb{Z})$ on $\mathbb{Q} \cup \{\infty\}$ by fractional linear transformations is by graph isometries of $\mathcal{F}$. Given $p_1/q_1, p_2/q_2$, choosing $u, v \in \mathbb{Z}$ with $p_1 v - q_1 u = 1$ yields $g = \begin{pmatrix} v & -u \\ -q_1 & p_1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ satisfying $g(p_1/q_1) = \infty$, so $d_{\mathcal{F}}(p_1/q_1, p_2/q_2) = d_{\mathcal{F}}(\infty, r/s)$ where $(r, s)^T = g(p_2, q_2)^T$ (canonicalized with $s \ge 0$).
2. For $s = 0$, $d_{\mathcal{F}}(\infty, \infty) = 0$; for $s = 1$, $d_{\mathcal{F}}(\infty, r/1) = 1$. For $s \ge 2$, since $\begin{pmatrix} 1 & k \\ 0 & 1 \end{pmatrix}$ fixes $\infty$, $d_{\mathcal{F}}(\infty, r/s) = d_{\mathcal{F}}(\infty, (r \bmod s)/s)$. For $0 < r < s$ with $\gcd(r, s) = 1$, let $a/b < r/s < c/d$ be the unique Farey parents of $r/s$ ($bc - ad = 1$, $a+c=r$, $b+d=s$). Then:
   $$d_{\mathcal{F}}(\infty, r/s) = 1 + \min\bigl(d_{\mathcal{F}}(\infty, a/b),\; d_{\mathcal{F}}(\infty, c/d)\bigr).$$
3. Consequently, along any Stern–Brocot interval $[L, R]$ with endpoint distances $(d_L, d_R)$ (always satisfying $|d_L - d_R| \le 1$ because $L$ and $R$ are adjacent in $\mathcal{F}$), executing $k \ge 1$ consecutive left steps updates $d_R \leftarrow 1 + \min(d_L, d_R)$ if $k=1$ and $d_R \leftarrow 1 + d_L$ if $k \ge 2$ (and symmetrically for right steps). Since $(x, y) = (s - r, r)$ decodes the root-to-leaf Stern–Brocot run lengths directly via Euclidean division, $d_{\mathcal{F}}(\infty, r/s)$ is computed exactly in $O(\log s)$ operations.

*Proof.*
(1) For $g \in \mathrm{SL}_2(\mathbb{Z})$, $\det(g(u_1), g(u_2)) = \det(g)\det(u_1, u_2) = \det(u_1, u_2)$, preserving adjacency $|ps-qr|=1$.
(2) Embed $\mathcal{F}$ into $\overline{\mathbb{H}^2}$ with each edge represented by the hyperbolic geodesic connecting its endpoints; no two edges cross. The Farey edge $(a/b, c/d)$ is a separating chord in $\overline{\mathbb{H}^2}$ separating the open interval $(a/b, c/d)$ (which contains $r/s$) from $\infty \notin [0, 1]$. Any path in $\mathcal{F}$ from $r/s$ to $\infty$ must exit $(a/b, c/d)$ through one of its endpoints $a/b$ or $c/d$. Reaching $\{a/b, c/d\}$ requires at least $1$ edge, and $r/s$ is directly adjacent to both $a/b$ and $c/d$ ($|br - as| = |b(a+c) - a(b+d)| = 1$, $|dr - cs| = 1$). Hence the shortest path passes directly to $\arg\min\{d_{\mathcal{F}}(\infty, a/b), d_{\mathcal{F}}(\infty, c/d)\}$ in $1$ step.
(3) At $[L, R]$, the first mediant $M_1 = L \oplus R$ has $d(M_1) = 1 + \min(d_L, d_R)$. For $k \ge 2$, the second left mediant $M_2 = L \oplus M_1$ has $d(M_2) = 1 + \min(d_L, 1 + \min(d_L, d_R))$. If $d_L \le d_R$, $\min(d_L, 1 + d_L) = d_L$; if $d_L = d_R + 1$, $d(M_1) = d_L$, so $\min(d_L, d_L) = d_L$. In both cases $d(M_2) = 1 + d_L$, and by induction $d(M_k) = 1 + d_L$ for all $k \ge 2$. Since $\begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}^{-1} \begin{pmatrix} r \\ s \end{pmatrix} = \begin{pmatrix} s-r \\ r \end{pmatrix}$ and left/right Stern–Brocot steps multiply on the right by $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ respectively, peeling $x \leftarrow x - \lfloor(x-1)/y\rfloor y$ when $x > y$ (and symmetrically for $y > x$) reads off the exact root-to-leaf run lengths in $O(\log s)$ time. $\square$

**Corollary 1.2 (`[P]` Continued-Fraction DP, 3-State Farey Transducer & Genus-1 Lens Spaces).**
1. For any product $M = L^{a_0} R^{b_0} \cdots L^{a_{m-1}} R^{b_{m-1}} \in \mathrm{SL}_2(\mathbb{Z}_{>0})$ ($L = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, R = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, $a_j, b_j \ge 1$), $L^{a_0}$ fixes $\infty$ and $R^{b_0} L^{a_1} \cdots R^{b_{m-1}}(\infty) = [0; b_0, a_1, b_1, \dots, a_{m-1}, b_{m-1}]$ has Stern–Brocot run lengths $(b_0-1, a_1, b_1, \dots, b_{m-1}-1)$. Thus $d_{\mathcal{F}}(\infty, M(\infty))$ is computed in $O(m)$ time with zero integer arithmetic on matrix entries. Moreover, because $\Delta = d_L - d_R \in \{-1, 0, +1\}$ takes only $3$ states, the asymptotic Farey translation length $\tau_{\mathcal{F}}(M) = \lim_{n \to \infty} \frac{1}{n} d_{\mathcal{F}}(\infty, M^n(\infty))$ is the exact cycle gain of a $3$-state finite transducer, satisfying $\tau_{\mathcal{F}}(L^a R^b) = 1$ when $\min(a,b) = 1$ and $\tau_{\mathcal{F}}(L^a R^b) = 2$ when $\min(a,b) \ge 2$, whereas $\tau_{\mathcal{F}}(\phi) = 0$ for every periodic ($|\mathrm{tr}| < 2$) and reducible ($|\mathrm{tr}| = 2$) element of $\mathrm{SL}_2(\mathbb{Z})$.
2. For a genus-1 Heegaard splitting $M_A = H_1 \cup_A H_2$ with $A = \begin{pmatrix} r & s \\ p & q \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ mapping the meridian $(1, 0)$ to $(r, p)$:
   - $p = 0 \iff d_{\mathcal{F}}((1,0), (r,p)) = 0 \iff M_A \cong S^1 \times S^2$ (reducible, $b_1 = 1$),
   - $|p| = 1 \iff d_{\mathcal{F}}((1,0), (r,p)) = 1 \iff M_A \cong S^3$ (weakly reducible, $|H_1| = 1$),
   - $|p| \ge 2 \iff d_{\mathcal{F}}((1,0), (r,p)) \ge 2 \iff M_A \cong L(|p|, q)$ (lens space with $|H_1| = |p|$). $\square$

### 1.2 Genus-2 Mapping Class Group $\mathrm{Mod}(S_2)$, Non-Orientable 6-Curve Penner Construction & Exterior-Square Heegaard Homology (`[P]`)

Equip $H_1(S_2; \mathbb{Z}) \cong \mathbb{Z}^4$ with the Lagrangian meridian/longitude basis $(a_1, a_2, b_1, b_2)$ and symplectic form $J = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$, $\omega(u, v) = u^T J v$. Let the five Humphries chain curves be:
$$[c_1] = a_1,\quad [c_2] = b_1,\quad [c_3] = a_1 - a_2,\quad [c_4] = b_2,\quad [c_5] = a_2,$$
whose pairwise geometric intersection graph is the $A_5$ chain ($i(c_k, c_{k+1}) = 1$, $i(c_j, c_k) = 0$ for $|j-k| \ge 2$). Each Dehn twist acts on $H_1(S_2; \mathbb{Z})$ by the symplectic transvection $T_c(v) = v + \omega(v, c) c = (I_4 - c c^T J) v \in \mathrm{Sp}(4, \mathbb{Z})$, with inverse $T_c^{-1} = I_4 + c c^T J$. Let $s = c_6$ be the essential **separating waist curve** dividing $S_2$ into Handle 1 (containing $c_1, c_2$) and Handle 2 (containing $c_4, c_5$).

**Theorem 1.3 (`[P]` Non-Orientable 6-Curve Penner System, Skew-Form Preservation, Strict Torelli Gap & Genus-2 Heegaard Homology).**
1. **Filling Pair & Minimal Position:** The pair of multicurves $A = \{c_1, c_3, c_5\}$ and $B = \{c_2, c_4, s\}$ consists of two pants decompositions of $S_2$ in minimal position, with $6 \times 6$ geometric intersection matrix $I_{\mathrm{geom}}$ having $i(c_k, c_{k+1}) = 1$ ($k = 1..4$) and $i(c_3, s) = 2$ (all other entries $0$). Its complement $S_2 \setminus (A \cup B)$ has $V = 6$ intersection vertices, $E = 2V = 12$ edges, and Euler characteristic $\chi(S_2 \setminus (A \cup B)) = \chi(S_2) - V + E = -2 - 6 + 12 = +4$, decomposing into four open disks. Thus $(A, B)$ fills $S_2$ and satisfies Penner's Theorem (1988).
2. **Exact Penner Matrices & Non-Degenerate Skew-Form Invariance:** Set $g_1 = T_{c_1}, g_2 = T_{c_2}^{-1}, g_3 = T_{c_3}, g_4 = T_{c_4}^{-1}, g_5 = T_{c_5}, g_6 = T_s^{-1}$. Their exact $6 \times 6$ Penner train-track matrices $Q_k = I_6 + (I_{\mathrm{geom}} e_k) e_k^T \in \mathrm{SL}_6(\mathbb{Z}_{\ge 0})$ preserve the non-degenerate skew-symmetric form $J_6 = S I_{\mathrm{geom}}$ where $S = \mathrm{diag}(+1,-1,+1,-1,+1,-1)$:
   $$Q_k J_6 Q_k^T = J_6 \quad (k = 1, \dots, 6), \qquad \det(J_6) = \bigl(\det I_{AB}\bigr)^2 = (-2)^2 = 4 \neq 0.$$
   Hence every word $\phi \in \langle g_1, \dots, g_6 \rangle^+$ using all $6$ generators is pseudo-Anosov with palindromic characteristic polynomial and exact bi-Perron Teichmüller dilatation $\lambda_{\mathrm{pA}}(\phi) = \rho(Q(\phi)) > 1$.
3. **Orientable Equality vs Strict Torelli Separation:** On the $5$-curve $A_5$ sub-semigroup $\langle g_1, \dots, g_5 \rangle^+$, orienting $(v_1, v_2, v_3, v_4, v_5) = (a_1, b_1, a_1 - a_2, -b_2, -a_2)$ yields $\omega(v_a, v_b) = +i(v_a, v_b)$ for all $a \in \{1,3,5\}, b \in \{2,4\}$, so the dual coordinate map $W: H_1(S_2) \to \mathbb{Z}^5$ ($(Wx)_j = \omega(x, v_j)$) intertwines $W \rho_{\mathrm{Sp}}(\phi) = Q^{(5)}(\phi) W$. Because $\ker(W^T) = \mathrm{span}\{(1,0,-1,0,1)^T\}$ has mixed signs, no strictly positive Perron eigenvector lies in $\ker(W^T)$, forcing $\lambda_{\mathrm{pA}}(\phi) = \lambda_{\mathrm{hom}}(\phi)$ identically. Conversely, since $[s] = 0 \in H_1(S_2)$, $T_s^{-1} \in \mathcal{I}(S_2)$ lies in the **Torelli group** ($\rho_{\mathrm{Sp}}(T_s^{-1}) = I_4$), while $Q_6 = I_6 + 2 E_{3,6}$ and $(Q_3)_{6,3} = 2$ strictly increase the primitive nonnegative matrix $Q(\phi)$ over its $5 \times 5$ block $Q^{(5)}(\phi)$, forcing **strict separation** $\lambda_{\mathrm{pA}}(\phi) > \lambda_{\mathrm{hom}}(\phi)$ whenever all $6$ generators appear.
4. **Minimal Genus-2 Dilatation & Burau $B_5(-1)$:** With hyperelliptic involution $\iota = T_{c_1} T_{c_2} T_{c_3} T_{c_4} T_{c_5}^2 T_{c_4} T_{c_3} T_{c_2} T_{c_1}$ ($\rho_{\mathrm{Sp}}(\iota) = -I_4$), the mapping class $\phi^* = \iota \cdot T_{c_1} T_{c_2} T_{c_3} T_{c_4} T_{c_1}^2$ has exact symplectic invariants $\mathrm{tr} = 1$, $e_2 = -1$, characteristic polynomial $x^4 - x^3 - x^2 - x + 1$, and minimal orientable genus-2 dilatation $\lambda_2^* = \frac{1 + \sqrt{13} + \sqrt{2\sqrt{13} - 2}}{4} \approx 1.7220838057390422$, matching the $5$-strand reduced Burau representation $\mathrm{Bur}_5(-1)(\sigma_1 \sigma_2 \sigma_3 \sigma_4 \sigma_1^2)$ (whose eigenvalues are the negatives of those of $\phi^*$).
5. **Genus-2 Heegaard Splitting Homology & $\Lambda^2 \mathrm{Sp}(4)$ Exactness:** For $M_\phi = H_1 \cup_\phi H_2$ with $\rho_{\mathrm{Sp}}(\phi) = \begin{pmatrix} A & B \\ C & D \end{pmatrix} \in \mathrm{Sp}(4, \mathbb{Z})$ in the meridian/longitude basis $(a_1, a_2, b_1, b_2)$, attaching $H_2$ imposes the relations $\phi_*(a_j) = 0$ in $H_1(H_1) = \mathrm{span}\{b_1, b_2\}$, yielding $H_1(M_\phi; \mathbb{Z}) \cong \mathbb{Z}^2 / C \mathbb{Z}^2$, so $|H_1(M_\phi; \mathbb{Z})| = |\det C|$ (infinite with $b_1 \ge 1$ iff $\det C = 0$; integer homology 3-sphere $\mathbb{Z}HS^3$ iff $|\det C| = 1$). On the exterior square $\Lambda^2 \mathbb{R}^4$ in basis $(a_1 \wedge a_2, a_1 \wedge b_1, a_1 \wedge b_2, a_2 \wedge b_1, a_2 \wedge b_2, b_1 \wedge b_2)$,
   $$\det C = \bigl(\Lambda^2 \rho_{\mathrm{Sp}}(\phi)\bigr)_{6, 1}, \qquad y_1 + y_2 = \mathrm{tr}\!\bigl(\rho_{\mathrm{Sp}}(\phi)\bigr), \qquad y_1 y_2 = \mathrm{tr}\!\bigl(\Lambda^2 \rho_{\mathrm{Sp}}(\phi)\bigr) - 2,$$
   where $y_j = \lambda_j + \lambda_j^{-1}$ for the symplectic eigenvalue pairs $\{\lambda_1^{\pm 1}, \lambda_2^{\pm 1}\}$.

*Proof.*
(1) Minimal position for $c_3$ and $s$ holds because $\omega(c_3, b_1) = +1$ and $\omega(c_3, b_2) = -1$, so $c_3$ cannot be isotoped into either handle; hence $i(c_3, s) = 2$ is minimal and no bigons form. Every complementary component of $A \cup \{c_2, c_4\}$ is an octagon ($\chi = +2$, 2 disks); inserting $s$ cuts each octagon along an essential chord between its two $c_3$-edges, producing $4$ disks ($\chi = +4$).
(2) Because $I_{\mathrm{geom}}$ is bipartite between $A$ (indices $1, 3, 5$, $S = +1$) and $B$ (indices $2, 4, 6$, $S = -1$), $S I_{\mathrm{geom}} = -I_{\mathrm{geom}} S$, so $J_6 = S I_{\mathrm{geom}}$ is skew-symmetric ($J_6^T = -J_6$). For $a \in A$, $I_{\mathrm{geom}} e_a = -J_6 e_a \implies Q_a = I_6 - J_6 e_a e_a^T$; for $b \in B$, $I_{\mathrm{geom}} e_b = +J_6 e_b \implies Q_b = I_6 + J_6 e_b e_b^T$. Direct expansion gives:
$$Q_a J_6 Q_a^T = (I_6 - J_6 e_a e_a^T) J_6 (I_6 + e_a e_a^T J_6) = J_6 - J_6 e_a (e_a^T J_6 e_a) e_a^T J_6 = J_6$$
since $e_a^T J_6 e_a = 0$ by skew-symmetry, and identically for $Q_b$. Expanding $I_{AB} = \begin{pmatrix} 1 & 0 & 0 \\ 1 & 1 & 2 \\ 0 & 1 & 0 \end{pmatrix}$ along row 1 gives $\det I_{AB} = -2$, so $\det J_6 = (\det I_{AB})^2 = 4 \neq 0$.
(3) Strict inequality $\lambda_{\mathrm{pA}} > \lambda_{\mathrm{hom}}$ follows from Wielandt's strict Perron–Frobenius monotonicity: $Q(\phi)$ is irreducible nonnegative and strictly dominates the reducible block-diagonal embedding $Q^{(5)}(\phi) \oplus (1)$ at the $(3,6)$ and $(6,3)$ couplings.
(4) Direct integer matrix multiplication in $\mathrm{Sp}(4, \mathbb{Z})$ and $\mathrm{Bur}_5(-1)$ gives $\mathrm{tr}(\phi^*) = 1$, $e_2(\phi^*) = \frac{1}{2}(\mathrm{tr}^2 - \mathrm{tr}((\phi^*)^2)) = -1$, so $y^2 - y - 3 = 0 \implies y_+ = \frac{1 + \sqrt{13}}{2} \implies \lambda_2^* = \frac{1 + \sqrt{13} + \sqrt{2\sqrt{13}-2}}{4}$.
(5) Computing $\Phi(a_1) \wedge \Phi(a_2)$ extracts the coefficient of $b_1 \wedge b_2$ as $C_{11} C_{22} - C_{12} C_{21} = \det C$. The six eigenvalues of $\Lambda^2 \Phi$ are $\{\lambda_1 \lambda_2, \lambda_1 \lambda_2^{-1}, \lambda_1^{-1} \lambda_2, \lambda_1^{-1} \lambda_2^{-1}, 1, 1\}$, whose sum is $(\lambda_1 + \lambda_1^{-1})(\lambda_2 + \lambda_2^{-1}) + 2 = y_1 y_2 + 2$. $\square$

### 1.3 Computational Verification of `[P1a]` (`[C]`, `inst1_mcg_heegaard.c`, `0.012 s`)

| Audit | Scope | Result | Errors |
| :--- | :--- | :--- | :---: |
| Exact Farey BFS Cross-Check (`[1.1]`) | All `280` vertices ($q \le 30$), `39,060` pairs + all CF evaluations | `bfs_errs = 0`, `cf_errs = 0` | `0` |
| $\mathrm{SL}_2(\mathbb{Z})$-Isometry (`[1.2]`) | `200` random mapping classes on random Farey pairs | `iso_errs = 0` | `0` |
| Genus-1 Heegaard / Lens + Fibonacci + NT (`[1.3]`) | `49` lens spaces ($p \in [2,50]$), $F_{2m+1}/F_{2m}$ ($m=1..40$), periodic/reducible/pA $\tau_{\mathcal{F}}$ | `lens_errs = 0`, `fib_errs = 0`, `nt_errs = 0` | `0` |
| $\mathrm{Mod}(S_2)$ Humphries + Burau $B_5(-1)$ (`[1.4]`) | 4 braid + 6 comm + $(T_1\cdots T_5)^6=I_4$ + $\iota=-I_4$ + $\lambda_2^*$ | $\lambda_2^* = 1.72208380573904$, $|P(\lambda_2^*)| = 3.55\times 10^{-15}$ | `0` |
| Orientable $A_5$ Penner (`[1.5]`) | `100` random 5-curve words | $\max|\ln\lambda_{\mathrm{pA}} - \ln\lambda_{\mathrm{hom}}| = 4.44\times 10^{-15}$ | `0` |
| Non-Orientable 6-Curve Penner + Torelli (`[1.5]`) | `100` random 6-curve words + pure Torelli ($i(s,s')=4$) | `J6_errs = 0`, `strict = 100/100` (gap $[0.0600, 4.5563]$); Torelli $\lambda_{\mathrm{pA}} = 17.9442719100 > 1.0$ | `0` |
| Genus-2 Heegaard $|\det C| = |(\Lambda^2)_{6,1}|$ (`[1.5]`) | $I_4$, $J$, $T_{c_2}^p T_{c_4}^q$ ($25$ pairs) + `100` Penner words | `heeg_errs = 0` | `0` |

---

## 2. `[P1b]` $2$-Adic Ruler-Word & Prime-Affine Schreier MCG / Heegaard Rigidity

### 2.1 Theorem `[P1b]` (Exact $2$-Adic & Prime-Affine Conjugacy Lock) (`[P]`)

**Part A ($2$-Adic Ruler-Word Conjugacy Lock).** Fix $k \ge 3$, $N = 2^{k-1}$, and any odd integers $q, d$. Define the mod-$2^k$ odd-residue valuation word $w^{(q,d)}_j := \min\!\bigl(k,\; v_2(q(2j+1) + d)\bigr)$ for $j \in \mathbb{Z}/N\mathbb{Z}$. Let $s_{q,d} \equiv q^{-1} \frac{q+d}{2} \pmod N$. Because $\gcd(q, 2^k) = 1$,
$$q(2j + 1) + d = 2\bigl(q j + \tfrac{q+d}{2}\bigr) \equiv 2 q (j + s_{q,d}) \pmod{2^k} \implies w^{(q,d)}_j = \min\!\bigl(k,\; 1 + v_2(j + s_{q,d})\bigr),$$
which is an **exact cyclic shift** of the universal $2$-adic ruler word $\mathbf{r}_k(m) = \min(k, 1 + v_2(m))$ independent of both $q$ and $d$. Consequently, the induced mapping classes
$$\phi_1(\mathbf{w}) = \prod_{j=0}^{N-1} \bigl(L^{w_j} R\bigr) \in \mathrm{Mod}(S_{1,1}), \qquad \phi_2(\mathbf{w}) = \prod_{j=0}^{N-1} \bigl(g_1^{w_j} g_2 g_3^{w_{j+1}} g_4 g_5^{w_{j+2}} g_6\bigr) \in \mathrm{Mod}(S_2)$$
are **mutually conjugate** across ALL odd $(q, d)$, forcing exact equality of $\frac{1}{N}\ln\lambda_{\mathrm{pA}}^{(1)}$, $\tau_{\mathcal{F}}(\phi_1)/N$, $\frac{1}{N}\ln\lambda_{\mathrm{pA}}^{(2)}$, $\frac{1}{N}\ln\lambda_{\mathrm{hom}}^{(2)}$, and the cyclic-shift-averaged genus-2 Heegaard torsion growth $\overline{\mathcal{H}}_2(\mathbf{w})$.

**Part B (Prime-Affine Schreier $\mathrm{Mod}(S_2)$ & $\mathrm{Sp}(4, \mathbb{F}_p)$ $d$-Invariance).** Let $p$ be a prime with $p \nmid 2 q(q-2) d$. On the prime-affine Schreier graph $\mathcal{S}_p^{(q,d)}$ with generators $f_0(x) = 2^{-1} x$ and $f_1(x) = 2^{-1}(q x + d)$ on $\mathbb{F}_p$, the scaling map $\psi_d(x) = d x \pmod p$ satisfies $\psi_d \circ f_0^{(q,1)} = f_0^{(q,d)} \circ \psi_d$, $\psi_d \circ f_1^{(q,1)} = f_1^{(q,d)} \circ \psi_d$, $\psi_d(0) = 0$, and $\psi_d(x_*^{(q,1)}) = x_*^{(q,d)}$ (where $x_* = -d(q-2)^{-1} \bmod p$ is the unique fixed point of $f_1$). Therefore the shortest-path distance profile $\delta_j = 1 + \mathrm{dist}_{\mathcal{S}_p}(f_1^j(0), x_*)$ along the $f_1$-orbit of $0$ (length $m = \mathrm{ord}_p(2^{-1}q)$) is **identical** for every $d \not\equiv 0 \pmod p$, locking $\lambda_{\mathrm{pA}}^{(1)}$, $\lambda_{\mathrm{pA}}^{(2)}$, $\lambda_{\mathrm{hom}}^{(2)}$, $\overline{\mathcal{H}}_2$, and the modular monodromy $\bar{\phi}_2 \in \mathrm{Sp}(4, \mathbb{F}_p)$ (including $\mathrm{tr}(\bar{\phi}_2) \bmod p$) identically across all $d \not\equiv 0 \pmod p$, while cleanly separating different multipliers $q$ and collapsing to $m = 1$ on the Abelian degeneration $p \mid d$ (`3x+p`). $\square$

### 2.2 Computational Verification of `[P1b]` (`[C]`, `inst1_mcg_heegaard.c`)

**$2$-Adic Ruler-Word Lock ($k = 3..7$, 5 maps: `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):**
`shift_errs = 0`, `inv_errs = 0`, `global_max_diff = 1.78e-15`.

| $k$ | $N = 2^{k-1}$ | $\frac{1}{N}\ln\lambda_{\mathrm{pA}}^{(1)}$ | $\tau_{\mathcal{F}}/N$ | $\frac{1}{N}\ln\lambda_{\mathrm{pA}}^{(2)}$ | $\frac{1}{N}\ln\lambda_{\mathrm{hom}}^{(2)}$ | $\overline{\mathcal{H}}_2$ | $\max\Delta$ (5 maps) |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 3 | 4 | `1.2129923058` | `1.0000000000` | `2.4907482272` | `1.9017210710` | `2.3948286680` | `4.44e-16` |
| 4 | 8 | `1.2393157997` | `1.0000000000` | `2.5240470208` | `1.9329004647` | `2.8047341253` | `8.88e-16` |
| 5 | 16 | `1.2501822192` | `1.0000000000` | `2.5371812371` | `1.9453675240` | `3.0102854798` | `4.44e-16` |
| 6 | 32 | `1.2548092360` | `1.0000000000` | `2.5426050717` | `1.9505620251` | `3.1124206212` | `1.78e-15` |
| 7 | 64 | `1.2568239603` | `1.0000000000` | `2.5449151819` | `1.9527884580` | `3.1630686557` | `1.55e-15` |

**Prime-Affine Schreier $\mathrm{Mod}(S_2)$ & $\mathrm{Sp}(4, \mathbb{F}_p)$ Monodromy (10 primes $p \in [11, 43]$):**
`d_inv_errs = 0 (max_diff = 0.00e+00)`, `sp4_mod_errs = 0`, `sep(5x+1) = 10/10`, `sep(7x+1) = 10/10`, `sep(3x+p) = 10/10`.

| $p$ | $m(3)$ | $\frac{1}{m}\ln\lambda_{\mathrm{pA}}^{(2)}$ (`3x+1/3x-1/3x+5`) | $\mathrm{tr}_{\mathrm{Sp}(4,\mathbb{F}_p)}(3)$ | `5x+1` | `7x+1` | Abelian `3x+p` | $d$-inv err |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 11 | 10 | `3.27698117` | `10` | `3.29790642` | `3.61268415` | `2.11034472` | `0.00e+00` |
| 13 | 4 | `3.14224370` | `5` | `3.79221126` | `3.15487660` | `2.11034472` | `0.00e+00` |
| 17 | 16 | `3.44488873` | `16` | `3.42104513` | `3.41024839` | `2.11034472` | `0.00e+00` |
| 19 | 3 | `3.68560214` | `13` | `3.29744446` | `3.60970564` | `2.11034472` | `0.00e+00` |
| 23 | 11 | `3.55960173` | `17` | `3.50104648` | `3.50104143` | `2.11034472` | `0.00e+00` |
| 29 | 7 | `3.77184919` | `10` | `3.14224370` | `3.54584102` | `2.11034472` | `0.00e+00` |
| 31 | 30 | `3.59885153` | `4` | `3.63716153` | `3.58354656` | `2.11034472` | `0.00e+00` |
| 37 | 36 | `3.60280322` | `35` | `3.52772680` | `3.61523502` | `2.11034472` | `0.00e+00` |
| 41 | 40 | `3.65956147` | `15` | `3.50280824` | `3.67102220` | `2.11034472` | `0.00e+00` |
| 43 | 21 | `3.66238785` | `14` | `3.61375708` | `3.71207857` | `2.11034472` | `0.00e+00` |

---

## 3. `[P2]` High-Altitude 512-Bit Bulk Pseudo-Anosov Walks & Exact $\mathbb{F}_2[t]$ Golden-Mean / Sturmian Carry Lock

### 3.1 Theorem `[P2]` (Exact $\mathbb{F}_2[t]$ Closed-Form Lock, Exact `5x+1`/`7x+1` Farey Lock & Sturmian Carry Separation) (`[P]`)

For an even window length $W = 2m$ and sequence $\mathbf{s} = (s_0, \dots, s_{W-1}) \in \mathbb{Z}_{\ge 1}^W$, define the $\mathrm{Mod}(S_{1,1})$ walk $M_W(\mathbf{s}) = \prod_{j=0}^{m-1} L^{s_{2j}} R^{s_{2j+1}}$ and the $\mathrm{Mod}(S_2)$ Penner walk $\Psi_W(\mathbf{s}) = \prod_{j=0}^{m-1} P_A^{s_{2j}} P_B^{s_{2j+1}}$, where $P_A = Q_1 Q_3 Q_5$ and $P_B = Q_2 Q_4 Q_6$ (each unipotent of index $2$, so $P_A^k = I_6 + k(P_A - I_6)$). Let $c_t = B(q x_t + d) - B(x_t)$ be the MSB bit-length carry ($B(x) = \lfloor \log_2 x \rfloor + 1$).

1. **Exact $\mathbb{F}_2[t]$ Golden-Mean & Genus-2 Penner Lock:** On carry-free $\mathbb{F}_2[t]$ ($f \mapsto ((t+1)f + 1)/t^{v_t}$), $c_t \equiv 1$ identically, so $M_W(\mathbf{1}) = (LR)^m$ and $\Psi_W(\mathbf{1}) = (P_A P_B)^m$ have **zero variance** and exact closed-form invariants:
   - **Genus-1 Teichmüller rate:** Since $LR = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ has Perron eigenvalue $\varphi^2 = \frac{3+\sqrt{5}}{2}$,
     $$B_1(\mathbf{1}) = \frac{1}{W}\ln\lambda_{\mathrm{pA}}\!\bigl((LR)^{W/2}\bigr) = \ln\varphi = 0.481211825060\dots$$
   - **Exact Fibonacci Farey Drift:** $(LR)^m(1/0) = F_{2m+1}/F_{2m} \equiv F_{2m-1}/F_{2m} \pmod 1$ has continued fraction $[0; \underbrace{1, \dots, 1}_{2m-1}]$. In the Stern–Brocot DP starting from $(1,1)$, alternating single $R(1)$ and $L(1)$ steps trace $(1,1) \to (2,1) \to (2,2) \to (3,2) \to \dots \to (m, m-1)$ (after $2m-3$ steps), whose mediant has distance $1 + \min(m, m-1) = m$. Thus $d_{\mathcal{F}}(1/0, F_{2m+1}/F_{2m}) = m$ for all $m \ge 1$, giving
     $$B_2(\mathbf{1}) = \frac{d_{\mathcal{F}}(1/0, (LR)^{W/2}(1/0))}{W} = \frac{m}{2m} = \frac{1}{2} = 0.500000000000.$$
   - **Exact Genus-2 Non-Orientable Penner Dilatation & Torelli Gap:** In the $(A, B)$ block basis, $P_A P_B = \begin{pmatrix} I_3 & 0 \\ I_{AB}^T & I_3 \end{pmatrix} \begin{pmatrix} I_3 & I_{AB} \\ 0 & I_3 \end{pmatrix}$, whose eigenvalues satisfy $\lambda + \lambda^{-1} = 2 + \sigma^2$ for the eigenvalues $\sigma^2$ of
     $$I_{AB} I_{AB}^T = \begin{pmatrix} 1 & 1 & 0 \\ 1 & 6 & 1 \\ 0 & 1 & 1 \end{pmatrix}.$$
     The antisymmetric vector $(1, 0, -1)^T$ gives $\sigma^2 = 1$; on the symmetric subspace $\mathrm{span}\{(1,0,1)^T, (0,1,0)^T\}$, the characteristic polynomial is $t^2 - 7t + 4 = 0$, giving $\sigma_{\max}^2 = \frac{7 + \sqrt{33}}{2}$. Hence $y_{\max} = \frac{11 + \sqrt{33}}{2}$ and
     $$\lambda_{\mathrm{pA}}^{(2)}(P_A P_B) = \frac{11 + \sqrt{33} + \sqrt{138 + 22\sqrt{33}}}{4}, \qquad B_3(\mathbf{1}) = \frac{1}{2}\ln\lambda_{\mathrm{pA}}^{(2)}(P_A P_B) = 1.055172362109\dots$$
     Meanwhile on homology $H_1(S_2)$ ($Q_6 \mapsto I_4$), the $A_5$ submatrix $M_{AB}^T M_{AB} = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ has $\sigma_{\max}^2 = 3 \implies \lambda_{\mathrm{hom}}^{(2)} = \frac{5 + \sqrt{21}}{2}$, giving the exact closed-form **Torelli stretch gap**:
     $$B_4(\mathbf{1}) = \frac{1}{2}\ln\!\left(\frac{11 + \sqrt{33} + \sqrt{138 + 22\sqrt{33}}}{10 + 2\sqrt{21}}\right) = 0.271772743623\dots > 0.$$
2. **Exact `5x+1` & `7x+1` Farey Lock:** For $q \in \{5, 7\}$ at 512-bit altitude, $c_t \in \{2, 3\}$ satisfies $c_t \ge 2$ at every step. In the Farey DP on $[0; c_1, c_2, \dots, c_{W-1}]$, every interior run $k \ge 2$ advances $\max(d_L, d_R)$ by $+1$ alternating sides, yielding $d_{\mathcal{F}} = W$ identically, hence **$B_2 \equiv 1.000000000000$** with zero variance.
3. **Sturmian $3x+d$ Carry Lock & $d$-Blindness:** For all $3x+d$ ($|d| \le 11$, $x_t > 2^{300}$), $\theta_t = \{\log_2 x_t\}$ evolves by the irrational circle rotation $\theta_{t+1} = \{\theta_t + \alpha_3\} + O(2^{-300})$ ($\alpha_3 = \log_2 3 - 1 \approx 0.5849625$), coding $c_t = 1 + \mathbf{1}_{\theta_t \ge 1 - \alpha_3}$ as an exact Sturmian word forbidding `11` (since $\alpha_3 > 1/2$) and `222` (since $3\alpha_3 < 2$). Consequently: (i) all six $3x+d$ maps have identical 512-bit bulk distributions up to $O(2^{-300})$ (`100%` $d$-blind), while (ii) the Sturmian suppression of `222` runs cuts the Farey drift sharply below `IID-Carry(a3)` (which shares the exact marginal $\mathbb{P}(c_t = 2) = \alpha_3$ but allows unbounded `2`-runs). $\square$

### 3.2 Computational Verification of `[P2]` (`[C]`, `inst2_bulk_mcg.c`, `0.778 s`)

Config: `12` ensembles $\times N_{\mathrm{win}} = 2{,}000 \times W = 48$ (512-bit Benford stationary, 768-bit headroom).  
Audits: `overflow_errs = 0`, `sturm_errs = 0`, `f2t_errs = 0 (max_err = 1.67e-16)`, `ineq_errs = 0`.

**Channel A (Valuation-Driven) & Channel B (MSB-Carry) Means (SD):**

| Ensemble | `A1:pA1` | `A2:Farey` | `A3:pA2` | `A4:Tgap` | `B1:pA1` | `B2:Farey` | `B3:pA2` | `B4:Tgap` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `0.7922(.0564)` | `0.6713(.0396)` | `1.4998(.0757)` | `0.3168(.0064)` | `0.6983(.0024)` | `0.5935(.0104)` | `1.3964(.0034)` | `0.3158(.0003)` |
| `3x-1` | `0.7910(.0560)` | `0.6702(.0395)` | `1.4983(.0753)` | `0.3167(.0064)` | `0.6983(.0024)` | `0.5933(.0104)` | `1.3965(.0034)` | `0.3158(.0003)` |
| `3x+5` | `0.7943(.0570)` | `0.6725(.0400)` | `1.5029(.0768)` | `0.3171(.0065)` | `0.6985(.0026)` | `0.5940(.0104)` | `1.3967(.0037)` | `0.3158(.0003)` |
| `3x-5` | `0.7927(.0563)` | `0.6722(.0397)` | `1.5004(.0757)` | `0.3168(.0064)` | `0.6985(.0027)` | `0.5939(.0104)` | `1.3967(.0038)` | `0.3158(.0003)` |
| `3x+7` | `0.7922(.0565)` | `0.6717(.0399)` | `1.5001(.0759)` | `0.3170(.0064)` | `0.6984(.0025)` | `0.5939(.0104)` | `1.3965(.0035)` | `0.3158(.0003)` |
| `3x+11` | `0.7921(.0571)` | `0.6708(.0403)` | `1.4996(.0767)` | `0.3168(.0065)` | `0.6984(.0026)` | `0.5936(.0104)` | `1.3966(.0037)` | `0.3158(.0003)` |
| `5x+1` | `0.7930(.0562)` | `0.6710(.0396)` | `1.5012(.0755)` | `0.3170(.0064)` | `0.9790(.0032)` | **`1.0000(.0000)`** | `1.7791(.0040)` | `0.3463(.0002)` |
| `7x+1` | `0.7916(.0559)` | `0.6718(.0396)` | `1.4993(.0753)` | `0.3169(.0064)` | `1.1322(.0029)` | **`1.0000(.0000)`** | `1.9666(.0035)` | `0.3554(.0002)` |
| `F_2[t]` | `0.7923(.0554)` | `0.6717(.0396)` | `1.5000(.0745)` | `0.3169(.0063)` | **`0.4812(.0000)`** | **`0.5000(.0000)`** | **`1.0552(.0000)`** | **`0.2718(.0000)`** |
| `SyncVM3(0.25)` | `0.8172(.0507)` | `0.6971(.0393)` | `1.5397(.0678)` | `0.3219(.0056)` | `0.7087(.0358)` | `0.7368(.0485)` | `1.4012(.0536)` | `0.3126(.0060)` |
| `Geom(1/2)` | `0.7969(.0555)` | `0.6733(.0394)` | `1.5061(.0744)` | `0.3173(.0063)` | `0.6739(.0282)` | `0.6717(.0389)` | `1.3512(.0425)` | `0.3078(.0048)` |
| `IID-Carry(a3)` | `0.7927(.0564)` | `0.6708(.0391)` | `1.5007(.0760)` | `0.3169(.0065)` | `0.7072(.0288)` | `0.7112(.0421)` | `1.4011(.0430)` | `0.3134(.0047)` |

**Welch $Z$-Scores vs `3x+1`:**

| Ensemble | `Z(A1)` | `Z(A2)` | `Z(A3)` | `Z(A4)` | `Z(B1)` | `Z(B2)` | `Z(B3)` | `Z(B4)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x-1` | `-0.67` | `-0.86` | `-0.62` | `-0.43` | `+0.06` | `-0.60` | `+0.06` | `+0.06` |
| `3x+5` | `+1.15` | `+1.01` | `+1.28` | `+1.65` | `+1.84` | `+1.61` | `+1.84` | `+1.84` |
| `3x-5` | `+0.27` | `+0.76` | `+0.24` | `+0.13` | `+2.01` | `+1.33` | `+2.01` | `+2.01` |
| `3x+7` | `-0.04` | `+0.33` | `+0.15` | `+0.83` | `+0.59` | `+1.30` | `+0.59` | `+0.59` |
| `3x+11` | `-0.08` | `-0.40` | `-0.06` | `+0.05` | `+1.51` | `+0.16` | `+1.51` | `+1.51` |
| `5x+1` | `+0.40` | `-0.19` | `+0.59` | `+1.24` | **`+3136.45`** | **`+1745.62`** | **`+3266.44`** | **`+3651.00`** |
| `7x+1` | `-0.34` | `+0.44` | `-0.20` | `+0.29` | **`+5153.05`** | **`+1745.62`** | **`+5204.79`** | **`+5099.57`** |
| `F_2[t]` | `+0.01` | `+0.38` | `+0.11` | `+0.45` | **`-4009.21`** | **`-401.57`** | **`-4469.26`** | **`-6448.51`** |
| `SyncVM3(0.25)` | **`+14.69`** | **`+20.66`** | **`+17.58`** | **`+27.00`** | `+12.91` | **`+129.24`** | `+3.99` | `-23.65` |
| `Geom(1/2)` | `+2.63` | `+1.64` | `+2.67` | `+2.68` | **`-38.57`** | **`+86.81`** | **`-47.47`** | **`-73.12`** |
| `IID-Carry(a3)` | `+0.27` | `-0.37` | `+0.36` | `+0.67` | `+13.71` | **`+121.36`** | `+4.88` | `-22.15` |

All six $3x+d$ maps are **100% bulk $d$-blind** ($\max |Z| = 2.01$ across all 40 comparisons), while every non-$3x+d$ control is decisively separated on Channel B ($\max |Z| \in [73.12\sigma,\; 6448.51\sigma]$).

---

## 4. `[P3]` All-413 Real Primitive Cycle MCG / Penner / Heegaard Atlas & Null Verdict

### 4.1 Exact Census Structure & Observable Construction (`[P]`)

Across $q \in \{3, 5, 7\}$, odd $|d| \le 199$ with $\gcd(q, |d|) = 1$, odd $x_{\min} \le 200{,}000$, primitive ($\gcd(x_{\min}, |d|) = 1$), and minimal period $L \ge 5$, there are **exactly `413` primitive cycles** (`6,017` non-trivial cyclic shifts, $L_{\max} = 167$), partitioned into `8` disjoint strata (`StratA`: $x_{\min} < |d|$; `StratB`: $x_{\min} \ge |d|$).

**Proposition 4.1 (`[P]` Absence of Negative-$d$ `3x+d` StratA Cycles).** *For $q = 3$ and $d < 0$, no positive-integer cycle can satisfy $x_{\min} < |d|$.*  
*Proof.* If $1 \le x_{\min} < |d|$, then $3 x_{\min} + d = 3 x_{\min} - |d| < 2 x_{\min}$. Since $3 x_{\min} + d$ is even and positive, $v_2(3 x_{\min} + d) \ge 1$, so the next cycle element satisfies $x_{\text{next}} = (3 x_{\min} + d)/2^v < 2 x_{\min} / 2 = x_{\min}$, contradicting minimality of $x_{\min}$. $\square$

For each cycle valuation vector $\mathbf{v} = (v_0, \dots, v_{L-1})$, we define `8` genuinely arrangement-sensitive, **100% exact cyclic-rotation invariant** observables (conjugacy invariants for ALL even and odd $L$ without canonicalization):

- **`O1` (`pA1`):** Genus-1 Teichmüller dilatation rate $\frac{1}{L}\ln\lambda_{\mathrm{pA}}\!\bigl(\prod_{j=0}^{L-1} L^{v_j} R\bigr)$.
- **`O2` (`pA1_2`):** Genus-1 2-step coupled dilatation rate $\frac{1}{L}\ln\lambda_{\mathrm{pA}}\!\bigl(\prod_{j=0}^{L-1} L^{v_j} R^{v_{j+1}}\bigr)$.
- **`O3` (`MLsys`):** Exact modular-surface $\mathcal{M}_{1,1}$ Markov–Lagrange / Penner-shear systole height $\max_{0 \le j < L} \bigl(v_j + [0; v_{j+1}, \dots] + [0; v_{j-1}, \dots]\bigr)$.
- **`O4` (`pA2`):** Genus-2 6-curve Penner Teichmüller dilatation rate $\frac{1}{L}\ln\lambda_{\mathrm{pA}}^{(2)}(\Phi_{\mathrm{Pen}}(\mathbf{v}))$, where $\Phi_{\mathrm{Pen}}(\mathbf{v}) = \prod_{j=0}^{L-1} (g_1^{v_j} g_2 g_3^{v_{j+1}} g_4 g_5^{v_{j+2}} g_6)$.
- **`O5` (`hom2`):** Genus-2 symplectic homological stretch rate $\frac{1}{L}\ln\lambda_{\mathrm{hom}}^{(2)}(\rho_{\mathrm{Sp}}(\Phi_{\mathrm{Pen}}(\mathbf{v})))$.
- **`O6` (`Tgap`):** Genus-2 Torelli / non-orientable foliation excess $\frac{1}{L}\ln(\lambda_{\mathrm{pA}}^{(2)} / \lambda_{\mathrm{hom}}^{(2)}) > 0$.
- **`O7` (`KZrat`):** Genus-2 Kontsevich–Zorich symplectic Lyapunov ratio $\mu_2 / \mu_1 = \ln\lambda_2 / \ln\lambda_1$.
- **`O8` (`HeegH1`):** Exact $O(L)$ prefix/suffix $\Lambda^2 \mathrm{Sp}(4)$ cyclic-averaged genus-2 Heegaard splitting torsion growth rate $\frac{1}{L}\sum_{s=0}^{L-1} \frac{1}{L}\ln\max(1, |\det C(\Phi_{\mathrm{Pen}}(R_s \mathbf{v}))|)$.

**Proposition 4.2 (`[P]` Exact Cyclic-Rotation Invariance).** *Every observable `O1..O8` is strictly invariant under all cyclic shifts $R_s \mathbf{v}$ ($s \in \mathbb{Z}/L\mathbb{Z}$) for every $L \ge 5$.*  
*Proof.* Each matrix product $\prod_{j=0}^{L-1} F(v_j, v_{j+1}, v_{j+2})$ transforms under $R_s$ by conjugation $F_0 \cdots F_{s-1}$ in $\mathrm{SL}_2(\mathbb{Z})$, $\mathrm{SL}_6(\mathbb{Z})$, and $\mathrm{Sp}(4, \mathbb{Z})$, leaving all eigenvalues (hence `O1, O2, O4, O5, O6, O7`) unchanged. `O3` maximizes and `O8` averages over the entire cyclic orbit $\mathbb{Z}/L\mathbb{Z}$, making both identically shift-invariant. $\square$

### 4.2 Self-Audits & Full 128-Cell Stouffer Matrix (`[C]`, `inst3_cycle_mcg.c`, `6.994 s`)

- **Census:** `413` cycles, `6,017` non-trivial cyclic shifts, $L_{\max} = 167$, `neg3_StratA = 0`.
- **Invariance & Algebra Audits:** `sp4_errs = 0`, `j6_errs = 0`, `ineq_errs = 0` ($\lambda_{\mathrm{pA}}^{(2)} > \lambda_{\mathrm{hom}}^{(2)}$ on all `413` cycles and all `247,800` null draws), `rot_errs = 0` across all `6,017` non-trivial shifts (`max_rot_diff = 5.77e-15`).
- **Arrangement Sensitivity & Sorted-Multiset Positive Control:** **`8/8` strictly arrangement-sensitive**, **`max |Z_pos| = 52.40`**:
  - `O1: -52.20`, `O2: +50.50`, `O3: -14.29`, `O4: -50.54`, `O5: -50.97`, `O6: +51.00`, `O7: -52.40`, `O8: -51.67`.
- **Null Ensembles ($N_{\text{null}} = 300$ draws/cycle):** $\mathcal{P}(\mathbf{v})$ (exact uniform multiset permutation, excluding zero-variance single-orbit multisets from Stouffer $K_{\text{eff}}$) and $\mathcal{G}(L, S)$ (exact uniform positive composition of $S = \sum v_j$ into $L$ parts via Floyd's $O(L)$ stars-and-bars sampler).

**Table 4.1: Null $\mathcal{P}(\mathbf{v})$ (Exact Multiset Permutation) — Stouffer $Z$-Scores:**

| Stratum | $n$ | `O1:pA1` | `O2:pA1_2` | `O3:MLsys` | `O4:pA2` | `O5:hom2` | `O6:Tgap` | `O7:KZrat` | `O8:HeegH1` |
| :--- | :-: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` | 92 | `-0.70` | `+0.75` | `+0.46` | `-0.59` | `-0.61` | `+0.63` | `-0.74` | `-0.66` |
| `3x+d (d>0) StratB` | 41 | `+0.71` | `-0.74` | `+1.14` | `+0.57` | `+0.61` | `-0.64` | `+0.75` | `+0.69` |
| `3x+d (d<0) StratB` | 79 | `+0.61` | `-0.50` | `-0.03` | `+0.82` | `+0.77` | `-0.72` | `+0.53` | `+0.66` |
| `5x+d (d>0) StratA` | 34 | `-0.16` | `+0.22` | `-0.36` | `-0.19` | `-0.19` | `+0.18` | `-0.16` | `-0.17` |
| `5x+d (d>0) StratB` | 74 | `-0.91` | `+0.71` | `+0.66` | `-1.07` | `-1.01` | `+0.97` | `-0.86` | `-0.93` |
| `5x+d (d<0) A+B` | 31 | `-1.12` | `+1.14` | `-0.63` | `-0.89` | `-0.95` | `+0.99` | `-1.18` | `-1.05` |
| `7x+d (d>0) A+B` | 16 | `-0.82` | `+0.85` | `+0.11` | `-0.64` | `-0.69` | `+0.72` | `-0.87` | `-0.76` |
| `7x+d (d<0) A+B` | 46 | `-1.20` | `+1.15` | `-0.67` | `-1.18` | `-1.19` | `+1.19` | `-1.20` | `-1.21` |
| *Pooled `3x+d ALL StratB`* | *120* | *`+0.91`* | *`-0.84`* | *`+0.64`* | *`+1.00`* | *`+0.98`* | *`-0.96`* | *`+0.87`* | *`+0.94`* |

**Table 4.2: Null $\mathcal{G}(L, S)$ (Exact Uniform Composition) — Stouffer $Z$-Scores:**

| Stratum | $n$ | `O1:pA1` | `O2:pA1_2` | `O3:MLsys` | `O4:pA2` | `O5:hom2` | `O6:Tgap` | `O7:KZrat` | `O8:HeegH1` |
| :--- | :-: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` | 92 | `-0.98` | `-0.85` | `+1.66` | `-0.84` | `-0.88` | `-0.69` | `-0.90` | `-0.91` |
| `3x+d (d>0) StratB` | 41 | `-1.32` | `-1.49` | `+2.07` | `-1.25` | `-1.28` | `-1.10` | `+0.42` | `-1.31` |
| `3x+d (d<0) StratB` | 79 | `+0.19` | `+0.11` | `-0.25` | `+0.16` | `+0.17` | `+0.12` | `+0.26` | `+0.17` |
| `5x+d (d>0) StratA` | 34 | `-1.84` | `-1.86` | `+2.13` | `-1.80` | `-1.82` | `-1.71` | `+0.64` | `-1.83` |
| `5x+d (d>0) StratB` | 74 | `+1.03` | `+1.12` | `-1.20` | `+1.00` | `+1.02` | `+0.92` | `-0.32` | `+1.03` |
| `5x+d (d<0) A+B` | 31 | `-0.70` | `-0.58` | `+1.10` | `-0.59` | `-0.61` | `-0.44` | `-0.93` | `-0.65` |
| `7x+d (d>0) A+B` | 16 | `+0.13` | `+0.15` | `-0.09` | `+0.07` | `+0.09` | `-0.03` | `+0.31` | `+0.10` |
| `7x+d (d<0) A+B` | 46 | `+1.54` | `+1.74` | `-1.44` | `+1.73` | `+1.69` | `+1.94` | `-2.48` | `+1.64` |
| *Pooled `3x+d ALL StratB`* | *120* | *`-0.62`* | *`-0.79`* | *`+1.01`* | *`-0.60`* | *`-0.61`* | *`-0.55`* | *`+0.46`* | *`-0.62`* |

- **128-Cell Bonferroni Verdict:** **`0 / 128` cells exceed `3.574`** (and `0 / 128` exceed the two-sided $\alpha = 0.01/128$ threshold `3.950`). The global maximum across all 128 cells is **`|Z| = 2.48`** (at `G(L,S)`, `7x+d (d<0) A+B`, `O7:KZrat`), completely consistent with pure Gaussian noise ($\mathbb{E}[\max_{1 \le i \le 128} |Z_i|] \approx 2.66$). On the target `3x+d` strata, every single cell satisfies $|Z| \le 2.07$, and pooled `3x+d ALL StratB` satisfies $|Z| \le 1.01$ across both nulls.

---

## 5. Final Verdict: Elimination Filter Test `487` (`C460`) — `[R]` REFUTED / ELIMINATED

1. **Finite-Adic Regime (`[P1b]`):** Mapping Class Group conjugacy classes, Penner dilatations, Farey translation lengths, Heegaard torsion growth, and $\mathrm{Sp}(4, \mathbb{F}_p)$ monodromies are **provably $d$-blind** (`0` errors, $\max\Delta \le 1.78 \times 10^{-15}$ on $2$-adic ruler words across all 5 maps; `0.00e+00` on prime-affine Schreier graphs across all 10 primes $p \in [11, 43]$).
2. **High-Altitude Bulk Regime (`[P2]`):** While Sturmian MSB carries sharply separate $3x+d$ from $\mathbb{F}_2[t]$ (`-6448.51σ`), $5x+1$ (`+3651.00σ`), $7x+1$ (`+5204.79σ`), `SyncVM3(0.25)` (`+129.24σ`), `IID-Carry(a3)` (`+121.36σ` on Farey drift), and `Geom(1/2)` (`+86.81σ`), all six $3x+d$ maps remain **100% $d$-blind** ($\max|Z| = 2.01$).
3. **Real Primitive Cycle Regime (`[P3]`):** Despite `8/8` arrangement-sensitive observables firing at up to `52.40σ` on the sorted-multiset positive control, real primitive cycles across all `413` orbits are statistically indistinguishable from random multiset permutations $\mathcal{P}(\mathbf{v})$ and random compositions $\mathcal{G}(L, S)$ (`0/128` Bonferroni hits, global $\max|Z| = 2.48 < 3.574$).

**Verdict (`[R]`):** Continent `C460` (Mapping Class Groups $\mathrm{Mod}(S_{g,n})$, Farey Curve Complex $\mathcal{C}(S_{1,1})$, Penner Pseudo-Anosov Dilatations & Torelli Excess, Kontsevich–Zorich Lyapunov Ratios, and Genus-1/2 Heegaard Splittings) is **cleanly eliminated** as a $3x+1$-specific Diophantine obstruction.
