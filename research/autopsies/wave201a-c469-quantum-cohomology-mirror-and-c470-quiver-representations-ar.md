# Wave 201A — 470 Continents Milestone (`C469–C470`, Elimination Filter Tests `496–497`, Candidate Dossier `#201`): Quantum Cohomology & Quintic Mirror Symmetry (`C469`) and Quiver Representations, Gabriel ADE & Auslander–Reiten (`C470`)

- **Wave:** `201A` — **470 CONTINENTS MILESTONE** (`C469–C470`, Tests `496–497`, Candidate Dossier `#201`, `0` LOC Lean)
- **Independent Replay Verification:** `C469` (`8.382 s`, exit `0`, `0` errors across all 3 strict-C11 instruments); `C470` (`10.567 s`, exit `0`, `0` errors across all 3 strict-C11 instruments).

---

# Wave 201A-A — Continent `C469` (Elimination Filter Test 496)
## Quantum Cohomology $QH^\bullet(\mathbb{P}^n, \mathrm{Gr}(k, n))$, Kontsevich–Manin WDVV Associativity, and Candelas–de la Ossa–Green–Parkes Quintic Calabi–Yau Mirror Symmetry

**Verdict: `[R]` — Clean Elimination.** Every first-principles algebraic, enumerative, symplectic-monodromy, and Sturmian-carry theorem (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`) is proved and verified to machine or exact integer precision (`0` errors across all three C11 instruments in `8.228 s` total wall time under `ulimit -v 240000` and `timeout 12s`). Yet as a Collatz cycle-obstruction mechanism, Continent `C469` is cleanly eliminated across all three regimes:
1. **Finite-modular rigidity (`[P1b]`):** $2$-adic parity words induce an exact $5$-map conjugacy across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`max_diff <= 6.66e-16`), and prime-affine Schreier transfer operators over $\mathbb{F}_p$ ($10$ primes $p \in [11, 43]$) satisfy exact $3$-map $d$-invariance (`3x+1 == 3x-1 == 3x+5`, `0` discrepancies across all $50$ exact integer invariants).
2. **High-altitude bulk $d$-blindness vs $\mathbb{Z}_5$ Gepner collapse (`[P2]`):** Across $12$ ensembles $\times$ $2{,}000$ Benford-stationary $512$-bit windows ($W = 48$, `0` overflows), carry-free $\mathbb{F}_2[t]$ locks onto the exact order-$5$ Gepner orbifold monodromy $(T_0 T_{\mathrm{con}})^5 = I_4$ with $\mu_1^{\mathrm{spec}} = \mu_2^{\mathrm{spec}} \equiv 0$, separating from `3x+1` at $Z = -5141.60$ (and separating `3x+1` from rate-matched `IID-Carry(a3)` at $Z = -24.59$ via Sturmian hyperuniformity). Simultaneously, all six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) remain $100\%$ indistinguishable (`max |Z| = 1.09` on Channel A, `1.28` on Channel B).
3. **All-413 primitive cycle atlas (`[P3]`):** Across all `413` real primitive cycles (`6,017` non-trivial cyclic shifts, `rot_errs = 0`), `8` exact cyclic-invariant, arrangement-sensitive observables (`8/8` active, sorted-multiset positive control `max |Z_pos| = 60.19`) yield **`0/64`** cells exceeding the strict Bonferroni threshold `3.574` against the exact permutation null $\mathcal{P}(\mathbf{v})$ (`max |Z| = 2.42`) and **`0/64`** cells exceeding `3.574` against the exact fixed-$(L, S)$ geometric composition null $\mathcal{G}(L, S)$ (`max |Z| = 2.25`). Real Collatz cycles carry no statistically detectable quantum-cohomology or Quintic mirror-symmetry obstruction beyond their valuation multisets and $(L, S)$ sums.

---

## 1. Mathematical Foundations & Proved Theorems

### Theorem `[P1a]` — First-Principles WDVV Associativity, Grassmannian Quantum Cohomology, and Quintic CY3 Mirror Symmetry

**(i) Kontsevich–Manin WDVV Associativity on $\mathbb{P}^2$.** `[P]`
Let $H^*( \mathbb{P}^2 ) = \mathrm{span}(e_0 = 1, e_1 = H, e_2 = H^2)$ with Poincaré pairing $\eta_{ij} = \delta_{i+j,2}$. Write the genus-$0$ Gromov–Witten potential as
$$\Phi(t_0, t_1, t_2) = \frac{1}{2} t_0^2 t_2 + \frac{1}{2} t_0 t_1^2 + \phi(t_1, t_2), \qquad \phi(t_1, t_2) = \sum_{d=1}^{\infty} N_d \frac{t_2^{3d-1}}{(3d-1)!} e^{d t_1},$$
where $N_d$ counts rational degree-$d$ plane curves passing through $3d - 1$ general points ($N_1 = 1$). The quantum product $e_i \star e_j = \sum_{k=0}^{2} \Phi_{ij, 2-k} e_k$ is associative iff $(e_1 \star e_1) \star e_2 = e_1 \star (e_1 \star e_2)$. Computing both sides directly:
- $e_1 \star e_1 = \Phi_{112} e_0 + \Phi_{111} e_1 + e_2$, so the $e_0$-coefficient of $(e_1 \star e_1) \star e_2$ is $\Phi_{111} \Phi_{122} + \Phi_{222}$.
- $e_1 \star e_2 = \Phi_{122} e_0 + \Phi_{112} e_1$, so the $e_0$-coefficient of $e_1 \star (e_1 \star e_2)$ is $\Phi_{112}^2$.

Equating $e_0$-coefficients yields the **WDVV PDE** $\Phi_{222} = \Phi_{112}^2 - \Phi_{111}\Phi_{122}$. Extracting the coefficient of $e^{d t_1} t_2^{3d-4} / (3d-4)!$ for $d \ge 2$ gives Kontsevich's exact quadratic recursion:
$$N_d = \sum_{d_1 + d_2 = d} N_{d_1} N_{d_2} d_1^2 d_2 \left[ d_2 \binom{3d - 4}{3d_1 - 2} - d_1 \binom{3d - 4}{3d_1 - 1} \right]. \qquad \square$$

**(ii) Small Quantum Cohomology $QH^\bullet(\mathrm{Gr}(2, n))$ and Non-Autonomous Non-Commutativity.** `[P]`
Let $\Lambda_{2,n} = \{(\lambda_1, \lambda_2) : n-2 \ge \lambda_1 \ge \lambda_2 \ge 0\}$ ($|\Lambda_{2,n}| = \binom{n}{2}$) index the Schubert basis of $QH^\bullet(\mathrm{Gr}(2, n))$ with Poincaré duality pairing $\eta(\sigma_\lambda, \sigma_\mu) = \delta_{\mu, \lambda^\vee}$, $\lambda^\vee = (n-2-\lambda_2, n-2-\lambda_1)$. By $\mathrm{GL}_2$ Clebsch–Gordan expansion, classical 2-row Schur multiplication is $s_{(a_1, a_2)} s_{(b_1, b_2)} = \sum_{r=0}^{\min(a_1-a_2, b_1-b_2)} s_{(a_1+b_1-r, a_2+b_2+r)}$. Reducing each resulting 2-row partition $(\rho_1, \rho_2)$ modulo $n$-rim hooks inside the $2 \times (n-2)$ box yields exactly two legal border strips when $\rho_1 > n - 2$:
- Height $h = 1$: $(\rho_1, \rho_2) \mapsto (\rho_1 - n, \rho_2)$ with factor $(-1)^{2-1} q = -q$, valid iff $\rho_1 - n \ge \rho_2$;
- Height $h = 2$: $(\rho_1, \rho_2) \mapsto (\rho_2 - 1, \rho_1 + 1 - n)$ with factor $(-1)^{2-2} q = +q$, valid iff $\rho_2 - 1 \ge \rho_1 + 1 - n \ge 0$ and $\rho_1 + 1 - n < \rho_2$.

All partitions admitting neither $n$-rim hook vanish. For fixed $q$, the resulting multiplication matrices $M(\sigma_\lambda; q)$ form a commutative, associative, Frobenius-invariant algebra ($\eta M(\sigma_\lambda; q) = (\eta M(\sigma_\lambda; q))^T$), obey Bertram's Quantum Pieri rule, Quantum Giambelli $M(\sigma_{(a,b)}; q) = M(\sigma_a; q) M(\sigma_b; q) - M(\sigma_{a+1}; q) M(\sigma_{b-1}; q)$, the Dubrovin Euler-vector grading $[G, M(\sigma_\lambda; q)] = (|\lambda| - n q \partial_q) M(\sigma_\lambda; q)$ where $G = \mathrm{diag}(|\mu|)$, and the Vafa–Intriligator spectrum of $M(\sigma_1; q)$ given by all $\binom{n}{2}$ pairwise sums $\omega_a + \omega_b$ of the $n$-th roots of $-q$. However, when the quantum parameter varies ($q_1 \neq q_2$), commutativity breaks strictly: on $\mathrm{Gr}(2, 4)$,
$$\bigl[M(\sigma_1; q_1), M(\sigma_2; q_2)\bigr] e_{(2,2)} = (q_2 - q_1) e_{(2,1)} \neq 0,$$
giving $\|[M(\sigma_1; 1), M(\sigma_2; 2)]\|_F = 2$ on $\mathrm{Gr}(2, 4)$ and $2\sqrt{2}$ on $\mathrm{Gr}(2, 5)$. $\square$

**(iii) Quintic CY3 Picard–Fuchs System and Canonical $\Gamma_{\mathrm{CY5}} \subset \mathrm{Sp}(4, \mathbb{Z})$ Monodromy.** `[P]`
Let $\mathcal{L}_{\mathrm{PF}} = \theta^4 - 5z(5\theta+1)(5\theta+2)(5\theta+3)(5\theta+4)$ ($\theta = z\frac{d}{dz}$). Writing the Frobenius deformation $\varpi(z; \rho) = \sum_{n=0}^{\infty} \frac{\Gamma(5(n+\rho)+1)}{\Gamma(n+\rho+1)^5} z^{n+\rho}$ satisfies $\mathcal{L}_{\mathrm{PF}}\varpi(z; \rho) = \rho^4 z^\rho$. Evaluating at $\rho = 0$ and differentiating once in $\rho$ at $\rho = 0$ proves $\mathcal{L}_{\mathrm{PF}}\varpi_0 = 0$ and $\mathcal{L}_{\mathrm{PF}}\varpi_1 = 0$, where $\varpi_0(z) = \sum_{n\ge 0} \frac{(5n)!}{(n!)^5} z^n$ and $\varpi_1(z) = \varpi_0(z)\ln z + \sum_{n\ge 1} 5\frac{(5n)!}{(n!)^5}(H_{5n} - H_n) z^n$.

In the standard Darboux symplectic basis $\Sigma = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$, the Brav–Thomas / Candelas–de la Ossa–Green–Parkes Quintic mirror monodromy pair is
$$T_0 = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 5 & 5 & 1 & 0 \\ 0 & -5 & -1 & 1 \end{pmatrix}, \qquad T_{\mathrm{con}} = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 1 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 1 \end{pmatrix}.$$
Direct matrix algebra establishes all five exact identities:
1. $T_0^T \Sigma T_0 = \Sigma$ and $T_{\mathrm{con}}^T \Sigma T_{\mathrm{con}} = \Sigma$ (hence $\Gamma_{\mathrm{CY5}} = \langle T_0, T_{\mathrm{con}} \rangle \subset \mathrm{Sp}(4, \mathbb{Z})$);
2. $(T_0 - I_4)^4 = 0$ while $(T_0 - I_4)^3 = -5 E_{4,2} \neq 0$ (maximally unipotent monodromy at $z = 0$);
3. $(T_{\mathrm{con}} - I_4)^2 = 0$ with $T_{\mathrm{con}} = I_4 + e_2 e_4^T$ (primitive rank-$1$ Picard–Lefschetz conifold transvection at $z = 5^{-5}$);
4. Exact Hirzebruch–Riemann–Roch / $\widehat{\Gamma}$-class integer powers for all $n \in \mathbb{Z}$:
   $$T_0^n = \begin{pmatrix} 1 & n & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 5n & \frac{5n(n+1)}{2} & 1 & 0 \\ -\frac{5n(n-1)}{2} & -\frac{5n(n^2+5)}{6} & -n & 1 \end{pmatrix},$$
   verifiable by induction on $n$ (note $\frac{5n(n^2+5)}{6} = \frac{H^3}{6}n^3 + \frac{c_2 \cdot H}{12}n$ with $H^3 = 5, c_2 \cdot H = 50$);
5. Exact $\mathbb{Z}_5$ Gepner orbifold monodromy at $z = \infty$: $G = T_0 T_{\mathrm{con}}$ has characteristic polynomial $\Phi_5(\lambda) = \lambda^4 + \lambda^3 + \lambda^2 + \lambda + 1$, hence $G^5 = I_4$ and $\mathrm{Tr}(G^m) = -1$ for $5 \nmid m$, $+4$ for $5 \mid m$.

By contrast, for $n = 2$, $T_0^2 T_{\mathrm{con}}$ has reciprocal characteristic polynomial $\lambda^4 + 11\lambda^3 + 16\lambda^2 + 11\lambda + 1$, giving $s = \lambda + \lambda^{-1} = \frac{-11 \pm \sqrt{65}}{2}$: one elliptic pair ($|s_1| = \frac{11-\sqrt{65}}{2} < 2$, $\mu_2 = 0$) and one strictly hyperbolic pair ($|s_2| = \frac{11+\sqrt{65}}{2} > 2$, $|\lambda_1| = 9.425028398080\dots$, $\mu_1 = \ln|\lambda_1| = 2.243368746388\dots > 0$). For $n = 3$, $T_0^3 T_{\mathrm{con}}$ has characteristic polynomial $\lambda^4 + 31\lambda^3 + 71\lambda^2 + 31\lambda + 1$, which is fully hyperbolic with $\mu_1 = 3.351699932185\dots > \mu_2 = 0.632629668773\dots > 0$. $\square$

---

### Theorem `[P1b]` — $2$-Adic Ruler-Word Conjugacy & Prime-Affine Monodromy Rigidity

**(i) $2$-Adic $5$-Map Conjugacy.** `[P]`
For any odd integers $q, d$, let $C_{q,d}(x) = x/2$ for even $x$ and $(qx+d)/2$ for odd $x$, and let $Q_k^{(q,d)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ send $x \mapsto (C_{q,d}^0(x) \bmod 2, \dots, C_{q,d}^{k-1}(x) \bmod 2)$. By induction on $k$: $Q_1^{(q,d)}$ is the identity bijection, and for $k \ge 2$, flipping bit $k-1$ of $x$ preserves the first $k-1$ parity bits while shifting $C_{q,d}^{k-1}(x)$ by $q^m \cdot 2^0 \equiv 1 \pmod 2$ (where $m$ is the number of odd steps), flipping bit $k-1$ of $Q_k^{(q,d)}(x)$. Hence $Q_k^{(q,d)}$ is an exact bijection onto $\{0,1\}^k$ for all odd $(q, d)$. Therefore, for any map-independent matrix functional $\Psi(w)$ of parity words $w \in \{0,1\}^k$ — in particular the Quintic CY3 monodromy $\prod_{j=0}^{k-1}(T_0^{1+w_j} T_{\mathrm{con}})$ and the $QH^\bullet(\mathrm{Gr}(2,4))$ Frobenius transfer product — the uniform ensemble average over $\mathbb{Z}/2^k\mathbb{Z}$ is identically independent of both $q$ and $d$. $\square$

**(ii) Prime-Affine Schreier-Coupled Monodromy Rigidity.** `[P]`
Fix a prime $p \nmid 2 q d_1 d_2$. Let $A_v^{(q,d)}$ ($v \in \{1,2,3,4\}$) be the $p \times p$ permutation matrix of $x \mapsto 2^{-v}(qx + d) \pmod p$ on $\mathbb{F}_p$, and define the $4p \times 4p$ Quintic-coupled Schreier transfer operator
$$\mathcal{T}_p^{(q,d)} = \sum_{v=1}^{4} A_v^{(q,d)} \otimes (T_0^v T_{\mathrm{con}}).$$
Let $\psi(x) = (d_2 d_1^{-1}) x \pmod p$ with permutation matrix $P_\psi$. Since $\psi(2^{-v}(qx + d_1)) = 2^{-v}(q \psi(x) + d_2)$ simultaneously for all $v \in \{1,2,3,4\}$, we have $P_\psi A_v^{(q,d_1)} P_\psi^{-1} = A_v^{(q,d_2)}$ and hence
$$(P_\psi \otimes I_4)\, \mathcal{T}_p^{(q, d_1)}\, (P_\psi \otimes I_4)^{-1} = \mathcal{T}_p^{(q, d_2)}.$$
Therefore ALL spectral moments $\mathrm{Tr}((\mathcal{T}_p^{(q,d)})^m)$ ($m \ge 1$) and the vertex-diagonal Casimir trace $\mathrm{Cas}(\mathcal{T}_p^{(q,d)}) = \sum_{x \in \mathbb{F}_p} \mathrm{Tr}(((\mathcal{T}_p^{(q,d)})_{x,x})^2)$ are strictly invariant over all $d \not\equiv 0 \pmod p$ (`3x+1 == 3x-1 == 3x+5`). By contrast, for the degenerate Abelian map `3x+p` ($d \equiv 0 \pmod p$), all four generators fix $x = 0$ simultaneously, concentrating $(\mathcal{T}_p^{(3,0)})_{0,0} = \sum_{v=1}^4 T_0^v T_{\mathrm{con}}$ at a single vertex whereas for $d \not\equiv 0 \pmod p$ the fixed points $x_v \equiv -d(3 - 2^v)^{-1} \pmod p$ are pairwise distinct ($3 - 2^v \in \{1, -1, -5, -13\}$ are distinct mod $p$ for all $p \ge 11$), cleanly separating `3x+p` on every prime $p \ge 11$. $\square$

---

### Theorem `[P2]` — Exact $\mathbb{F}_2[t]$ $\mathbb{Z}_5$ Gepner-Orbifold Collapse & Bulk Carry-Hyperbolicity

`[P]` For an integer Collatz step $y = qx + d$ with $b(x) = \lfloor \log_2 x \rfloor$, define the MSB-carry $c_j = b(qx+d) - b(x)$ and the carry-driven Quintic CY3 monodromy $M_{\mathrm{CY}}(\mathbf{c}) = \prod_{j=0}^{W-1}(T_0^{c_j} T_{\mathrm{con}}) \in \Gamma_{\mathrm{CY5}} \subset \mathrm{Sp}(4, \mathbb{Z})$.
1. **Carry-free $\mathbb{F}_2[t]$ Gepner collapse:** Under $y = x \oplus (x \ll 1) \oplus 1$, XOR generates zero carries, so $b(y) = b(x) + 1$ and $c_j \equiv 1$ identically. Hence $M_{\mathrm{CY}}(\mathbf{1}) = (T_0 T_{\mathrm{con}})^W = G^W$. Because $G^5 = I_4$ (Theorem `[P1a](iii)`), $M_{\mathrm{CY}}(\mathbf{1})$ is strictly periodic of order $5$, with exact spectral Lyapunov exponents $\mu_1^{\mathrm{spec}} = \mu_2^{\mathrm{spec}} \equiv 0$ for all $W \ge 1$, exact trace $\mathrm{Tr}(G^W) = -1$ for $5 \nmid W$ and $+4$ for $5 \mid W$, and exact symplectic Iwasawa QR exponents $\mu_1^{\mathrm{QR}} = \mu_2^{\mathrm{QR}} = 0$ at every multiple $W \in 5\mathbb{Z}$.
2. **Sturmian hyperbolicity on integer `3x+d`:** For $x \gg |d|$, $c_j = 1 + \mathbf{1}_{\{\{\log_2 x_j\} \ge 2 - \log_2 3\}} \in \{1, 2\}$ is an exact Sturmian sequence of slope $\alpha_3 = \log_2 3 - 1 \approx 0.5849625 \in (1/2, 2/3)$, which strictly forbids `11` (no consecutive elliptic Gepner cancellations $G^2$) and `222` (no triple hyperbolic blocks $(T_0^2 T_{\mathrm{con}})^3$). Every carry $c_j = 2$ injects the strictly hyperbolic generator $T_0^2 T_{\mathrm{con}}$ ($\mu_1 = 2.243369 > 0$), breaking $\mathbb{Z}_5$ Gepner periodicity into strictly positive symplectic Lyapunov chaos, while the $O(|d|/x)$ perturbation of $\log_2(3x+d) - \log_2(3x)$ vanishes as $2^{-300}$ at $512$-bit altitude, enforcing complete bulk $d$-blindness across all six `3x+d` maps. $\square$

---

### Theorem `[P3]` — Exact $\mathrm{Sp}(4, \mathbb{Z})$ & Non-Autonomous Frobenius Cyclic-Conjugacy + Negative-$d$ StratA Exclusion

`[P]` **(i) Cyclic Conjugacy.** For any cycle valuation word $\mathbf{v} = (v_0, \dots, v_{L-1})$ and cyclic shift $(R_s \mathbf{v})_j = v_{(j+s)\bmod L}$, let $M(\mathbf{v}) = A_{L-1}\cdots A_0$ be any local-step matrix product ($M_{\mathrm{CY}}^{(1)}, M_{\mathrm{CY}}^{(2)}, Q_{\mathrm{Gr24}}, Q_{\mathrm{Gr25}}$) and $U_s = A_{s-1}\cdots A_0$. Then $M(R_s \mathbf{v}) = U_s M(\mathbf{v}) U_s^{-1}$ and $\bigwedge^2 M(R_s \mathbf{v}) = (\bigwedge^2 U_s)(\bigwedge^2 M(\mathbf{v}))(\bigwedge^2 U_s)^{-1}$. Therefore all eigenvalues, all symplectic Lyapunov exponents $(\mu_1, \mu_2)$ (uniquely determined by the exact integer traces $c_1 = \mathrm{Tr}(M)$ and $c_2 = \mathrm{Tr}(\bigwedge^2 M)$ via $s^2 - c_1 s + (c_2 - 2) = 0$), and the Perron–Frobenius growth rates of $Q_{\mathrm{Gr24}}, Q_{\mathrm{Gr25}}$ are strictly invariant under $R_s$. Likewise, averaging $\ln\max(1, |\det C(M_{\mathrm{CY}}^{(2)}(R_s \mathbf{v}))|)$ over $s \in \mathbb{Z}/L\mathbb{Z}$ and averaging $\ln(K_{ttt}(z_j)/5)$ over the cyclic-covariant periodic continued-fraction moduli $z_j = 5^{-5}(1 + \sqrt{w_j^+ w_j^-})^{-1}$ are strictly $R_s$-invariant.

**(ii) Zero Negative-$d$ `3x+d` StratA Cycles.** Let $q = 3$, $d < 0$, and suppose $x_{\min} > 0$ is the minimum odd integer of a positive cycle with $x_{\min} < |d|$. Then $3x_{\min} + d = 3x_{\min} - |d| < 2 x_{\min}$. Since $3x_{\min} + d$ is a positive even integer, $v_2(3x_{\min} + d) \ge 1$, so $T_{3,d}(x_{\min}) \le (3x_{\min} - |d|)/2 < x_{\min}$, contradicting minimality of $x_{\min}$. Hence no positive negative-$d$ `3x+d` cycle can lie in StratA ($x_{\min} < |d|$). $\square$

---

## 2. Verified Computational Results (`replay.sh`, `8.228 s`, `0` Errors)

All three standalone C11 binaries (`inst1_qh_mirror.c`, `inst2_bulk_qh.c`, `inst3_cycle_qh.c`) were compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s`.

### 2.1 Instrument 1 (`inst1_qh_mirror.c`, `0.007 s`, `0` errors) `[C]`

**Part 1A — Kontsevich–Manin Rational Curve Counts $N_1..N_{10}$ on $\mathbb{P}^2$ & Exact Bivariate WDVV PDE:**

| $d$ | Exact $N_d$ (`__int128`) | Di Francesco–Itzykson slope $c_d - c_{d-1}$ |
|---:|---:|---:|
| 1 | `1` | — |
| 2 | `1` | `-1.66832943` |
| 3 | `12` | `-1.91307663` |
| 4 | `620` | `-1.94600486` |
| 5 | `87304` | `-1.96047883` |
| 6 | `26312976` | `-1.96730562` |
| 7 | `14616808192` | `-1.97115044` |
| 8 | `13525751027392` | `-1.97352071` |
| 9 | `19385778269260800` | `-1.97508592` |
| 10 | `40739017561997799680` | `-1.97617355` |

- Known $N_1..N_8$ check errors: **`0`**.
- Exact bivariate WDVV PDE $[t_1^a t_2^b](\Phi_{222} - (\Phi_{112}^2 - \Phi_{111}\Phi_{122})) \equiv 0$ ($a \le 8, b \le 20$, $189$ monomials $\times 2$ 61-bit primes $p_1 = 2^{61}-1, p_2 = 2^{61}-31$): **`0` errors**.

**Part 1B — Small Quantum Cohomology $QH^\bullet(\mathrm{Gr}(2,4))$ & $QH^\bullet(\mathrm{Gr}(2,5))$:**

| Ring | Dim | Commutativity | Frobenius $\eta$ | Bertram Pieri | Q-Giambelli | Euler Grading | Vafa–Intriligator | $\|[M_1(1), M_2(2)]\|_F$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $QH^\bullet(\mathrm{Gr}(2,4))$ | 6 | `0.00e+00` | `0.00e+00` | `0.00e+00` | `0.00e+00` | `2.22e-16` | `1.66e-14` | `2.0000` |
| $QH^\bullet(\mathrm{Gr}(2,5))$ | 10 | `0.00e+00` | `0.00e+00` | `0.00e+00` | `0.00e+00` | `6.66e-16` | `3.81e-13` | `2.8284` |

**Part 1C — Quintic CY3 Mirror Symmetry (Exact CRT Instantons $n_1..n_6$ & $\mathrm{Sp}(4,\mathbb{Z})$ Monodromy):**

| Degree $d$ | Exact Gopakumar–Vafa Instanton $n_d$ (2-Prime 61-bit CRT) | `long double` Relative Error |
|---:|---:|---:|
| 1 | `2875` | `6.18e-19` |
| 2 | `609250` | `1.12e-18` |
| 3 | `317206375` | `8.26e-19` |
| 4 | `242467530000` | `9.83e-19` |
| 5 | `229305888887625` | `1.66e-18` |
| 6 | `248249742118022000` | exact CRT integer |

- Exact Picard–Fuchs annihilation $\mathcal{L}_{\mathrm{PF}}\varpi_0 = 0$ and $\mathcal{L}_{\mathrm{PF}}\varpi_1 = 0$ through $z^{12}$ mod $p_1, p_2$: **`0` errors**.
- Exact divisibility $K_d = \sum_{m \mid d} n_m m^3$ in `__int128`: **`0` errors**.
- Brav–Thomas $\mathrm{Sp}(4, \mathbb{Z})$ pair $(T_0, T_{\mathrm{con}})$: `sp_err = 0`, `(T0-I)^3` nonzero entries `= 1`, `(T0-I)^4` nonzero entries `= 0`, `(Tcon-I)^2` nonzero entries `= 0`, exact $\mathbb{Z}_5$ Gepner `(T0*Tcon)^5 == I_4` errors `= 0`.

**Part 1D — $2$-Adic & Prime-Affine Rigidity Verification (`[P1b]`):**
- **$2$-Adic $5$-map conjugacy** (`k = 3..7`, `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`): bijection errors `= 0`, `max_cy_diff = 6.66e-16`, `max_gr_diff = 4.44e-16`.
- **Prime-affine $3$-map $d$-invariance** (`10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ $\times$ `5` exact integer invariants `Tr(T_p^1..4)` and `Cas(T_p)`): **`0` discrepancies** across `3x+1 == 3x-1 == 3x+5`, with **`10/10`** prime separation vs `5x+1`, **`10/10`** vs `7x+1`, and **`10/10`** vs Abelian `3x+p` (e.g. `Cas(T_p) = 4891` for affine `3x+d` vs `10689` for Abelian `3x+p` at every $p \neq 13$, and `907` vs `58497` at $p = 13$).

---

### 2.2 Instrument 2 (`inst2_bulk_qh.c`, `0.310 s`, `0` errors) `[C]`

High-altitude $512$-bit Benford-stationary bulk table ($N_{\mathrm{win}} = 2{,}000$, $W = 48$, `0` overflows, max symplectic Iwasawa reciprocity error $|r_i r_{i+2} - 1| = 3.472 \times 10^{-12}$ across $2.304 \times 10^6$ steps, `0` Sturmian `'11'` or `'222'` violations across $12{,}000$ windows of `3x+d`):

| Ensemble | `CY5_A_mu1` | `CY5_A_mu2` | `Gr24_lam1` | `Gr24_gap` | `CY5_B_sp` | `CY5_B_qr` | `Z_A(mu1)` | `Z_B(sp)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `1.54100` | `0.15775` | `0.75129` | `0.67980` | `1.35325` | `1.35842` | `+0.00` | `+0.00` |
| `3x-1` | `1.54227` | `0.15954` | `0.75148` | `0.67988` | `1.35340` | `1.35909` | `+0.15` | `+0.41` |
| `3x+5` | `1.53569` | `0.15698` | `0.75102` | `0.67963` | `1.35316` | `1.35827` | `-0.60` | `-0.24` |
| `3x-5` | `1.53977` | `0.15711` | `0.75132` | `0.68004` | `1.35363` | `1.35863` | `-0.14` | `+0.99` |
| `3x+7` | `1.53399` | `0.15605` | `0.75098` | `0.67924` | `1.35291` | `1.35897` | `-0.82` | `-0.92` |
| `3x+11` | `1.53487` | `0.15781` | `0.75106` | `0.67973` | `1.35363` | `1.35913` | `-0.70` | `+0.99` |
| `5x+1` | `1.54258` | `0.15695` | `0.75111` | `0.67978` | `2.61011` | `2.60419` | `+0.18` | `+3388.33` |
| `7x+1` | `1.53431` | `0.15801` | `0.75114` | `0.67908` | `3.14433` | `3.13871` | `-0.77` | `+5262.10` |
| `F_2[t]` | `1.52945` | `0.15681` | `0.75074` | `0.67904` | `0.00000` | `0.05713` | `-1.32` | `-5141.60` |
| `SyncVM3(0.25)` | `1.52573` | `0.17608` | `0.74855` | `0.67739` | `1.24675` | `1.25837` | `-1.56` | `-20.91` |
| `Geom(1/2)` | `1.53996` | `0.15877` | `0.75098` | `0.67967` | `1.04668` | `1.06121` | `-0.12` | `-75.36` |
| `IID-Carry(a3)` | `1.54775` | `0.15683` | `0.75172` | `0.67962` | `1.25288` | `1.26568` | `+0.77` | `-24.59` |

- **Exact $\mathbb{F}_2[t]$ $\mathbb{Z}_5$ Gepner collapse (`[P2]`):** At $W = 45$ ($9$ Gepner periods), symplectic Iwasawa QR yields $\mu_1 = 2.171 \times 10^{-16}, \mu_2 = 1.776 \times 10^{-16}$; at $W = 48$, `max|mu1_spec| = 0.000e+00`, `max|Tr(M) + 1| = 0.000e+00`.
- **Sturmian hyperuniformity boost:** Forbidding `'11'` prevents consecutive elliptic Gepner cancellations $(T_0 T_{\mathrm{con}})^2$, raising `3x+d`'s carry-driven CY3 Lyapunov exponent to `1.35325` vs `1.25288` for rate-matched `IID-Carry(a3)` ($+8.0\%$, $Z = -24.59$).
- **6-map `3x+d` bulk $d$-blindness:** Across all 6 observables and all 5 alternative `3x+d` maps vs `3x+1`, Channel A `max |Z| = 1.09` and Channel B `max |Z| = 1.28` (both well below `3.0`).

---

### 2.3 Instrument 3 (`inst3_cycle_qh.c`, `7.824 s`, `0` errors) `[C]`

**Exact Census & Self-Audits:**
- Primitive cycles discovered ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$): **`413`** (`max L = 167`, `6,017` non-trivial cyclic shifts, negative-$d$ `3x+d` StratA `= 0`).
- Symplectic preservation $\|M^T \Sigma M - \Sigma\| = \mathbf{0.000 \times 10^0}$; $\mathrm{Sp}(4)$ ordering/range errors `= 0`.
- Cyclic-rotation invariance across **all `6,017` non-trivial shifts (`48,136` checks)**: **`rot_errs = 0`** (`O1 = 4.44e-16`, `O2 = 8.70e-11`, `O3 = 4.44e-16`, `O4 = 1.48e-10`, `O5 = 1.62e-11`, `O6 = 7.55e-15`, `O7 = 7.11e-13`, `O8 = 8.89e-13`).
- **Sorted-multiset positive control (`8/8` arrangement-sensitive, `max |Z_pos| = 60.19`):**
  `O1 = -5.23`, `O2 = +20.60`, `O3 = -41.60`, `O4 = +6.02`, `O5 = -34.78`, `O6 = -60.19`, `O7 = -57.69`, `O8 = -22.05`.

**Stouffer $Z$-Matrix — Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($M_{\mathrm{null}} = 128$, strict Bonferroni $\alpha = 0.01$: `3.574` / 128-cell: `3.950`):**

| Stratum | $N$ | `O1` | `O2` | `O3` | `O4` | `O5` | `O6` | `O7` | `O8` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d(d>0)StratA` | 92 | `+0.37` | `+1.05` | `-0.97` | `-1.32` | `-0.84` | `-0.61` | `-0.68` | `-2.32` |
| `3x+d(d>0)StratB` | 41 | `-0.01` | `-0.14` | `+0.37` | `+0.51` | `+0.20` | `+1.10` | `+1.16` | `-0.03` |
| `3x+d(d<0)StratB` | 79 | `+0.31` | `-0.03` | `-0.12` | `+1.76` | `-0.04` | `-0.14` | `-0.14` | `+0.93` |
| `5x+d(d>0)StratA` | 34 | `-0.71` | `-0.17` | `+0.65` | `+0.02` | `+0.37` | `-0.11` | `-0.18` | `+1.19` |
| `5x+d(d>0)StratB` | 74 | `-1.10` | `+1.49` | `-1.56` | `-2.24` | `-1.80` | `-0.86` | `-0.81` | `-2.36` |
| `5x+d(d<0)ALL` | 31 | `-0.61` | `-0.81` | `-1.46` | `+0.19` | `-0.66` | `-2.35` | `-2.42` | `-0.97` |
| `7x+d(d>0)ALL` | 16 | `-0.96` | `+1.67` | `-2.22` | `-0.24` | `+0.58` | `-1.18` | `-1.49` | `-1.31` |
| `7x+d(d<0)ALL` | 46 | `-1.45` | `-0.84` | `-0.52` | `+0.13` | `+0.24` | `-1.42` | `-0.50` | `+0.74` |
| **`3x+d ALL StratB`** | **120** | **`+0.24`** | **`-0.11`** | **`+0.11`** | **`+1.73`** | **`+0.08`** | **`+0.53`** | **`+0.56`** | **`+0.74`** |

- Summary $\mathcal{P}(\mathbf{v})$: **`max |Z| = 2.42`**, **`0/64`** cells $\ge 3.574$, **`0/64`** cells $\ge 3.950$.

**Stouffer $Z$-Matrix — Exact Fixed-$(L, S)$ Geometric Composition Null $\mathcal{G}(L, S)$ ($M_{\mathrm{null}} = 128$):**

| Stratum | $N$ | `O1` | `O2` | `O3` | `O4` | `O5` | `O6` | `O7` | `O8` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d(d>0)StratA` | 92 | `-0.69` | `+1.15` | `-1.08` | `-0.47` | `-1.13` | `-1.62` | `-1.09` | `+0.77` |
| `3x+d(d>0)StratB` | 41 | `-0.84` | `+0.23` | `-0.86` | `+0.63` | `-0.89` | `-0.42` | `-0.31` | `+1.19` |
| `3x+d(d<0)StratB` | 79 | `+0.65` | `+0.55` | `-0.13` | `+0.74` | `-0.09` | `-0.07` | `-0.09` | `-0.29` |
| `5x+d(d>0)StratA` | 34 | `-2.25` | `-0.11` | `-1.99` | `+0.25` | `-2.09` | `-1.67` | `-1.54` | `+2.17` |
| `5x+d(d>0)StratB` | 74 | `+0.68` | `+1.97` | `+0.43` | `-1.52` | `-0.13` | `+0.17` | `+0.06` | `-1.30` |
| `5x+d(d<0)ALL` | 31 | `-0.39` | `-0.71` | `-0.88` | `+0.56` | `-0.89` | `-1.80` | `-1.98` | `+0.29` |
| `7x+d(d>0)ALL` | 16 | `-0.20` | `+2.17` | `-0.31` | `-1.18` | `+0.15` | `-0.83` | `-1.14` | `-0.08` |
| `7x+d(d<0)ALL` | 46 | `+1.40` | `-0.14` | `+1.86` | `+0.72` | `+1.73` | `+1.04` | `-0.84` | `-1.88` |
| **`3x+d ALL StratB`** | **120** | **`+0.04`** | **`+0.57`** | **`-0.61`** | **`+0.97`** | **`-0.60`** | **`-0.30`** | **`-0.26`** | **`+0.46`** |

- Summary $\mathcal{G}(L, S)$: **`max |Z| = 2.25`**, **`0/64`** cells $\ge 3.574$, **`0/64`** cells $\ge 3.950$.

---

## 3. Structural Synthesis & Elimination Diagnosis `[R]`

Continent `C469` demonstrates how richly structured enumerative and symplectic geometry — Kontsevich–Manin WDVV Frobenius manifolds, non-autonomous Grassmannian quantum cohomology $QH^\bullet(\mathrm{Gr}(2,4), \mathrm{Gr}(2,5))$, and the Zariski-dense thin Calabi–Yau mirror monodromy group $\Gamma_{\mathrm{CY5}} \subset \mathrm{Sp}(4, \mathbb{Z})$ with exact $\mathbb{Z}_5$ Gepner orbifold periodicity and Quintic Yukawa coupling $K_{ttt}(q(z))$ — sharpens the exact boundary between *generic arithmetic-carry geometry* and *Collatz cycle obstruction*:

1. **Where `C469` sees real structure (`[P2]`, `[C]`):** Carry-driven Quintic CY3 monodromy acts as an ultra-sensitive detector of integer carry grammar, achieving a $5142\sigma$ exact zero-Lyapunov separation between carry-free $\mathbb{F}_2[t]$ (locked onto the order-$5$ Gepner orbifold $(T_0 T_{\mathrm{con}})^5 = I_4$) and integer `3x+d`, and a $24.6\sigma$ detection of Sturmian carry hyperuniformity against rate-matched `IID-Carry(a3)`.
2. **Why `C469` cannot obstruct `3x+1` cycles (`[R]`):** Every finite-modular embedding is rigidly blind to $d$ (`[P1b]`); every high-altitude bulk transfer operator is $100\%$ blind to $d$ across all six `3x+d` maps (`max |Z| <= 1.28`); and across all `413` real primitive cycles (`128` Stouffer cells over $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$), **zero** cells reach even the strict `3.574` Bonferroni threshold (`max |Z| = 2.42`, `pooled 3x+d ALL StratB` inside `[-0.61, +1.73]`) despite `60.19\sigma` detector sensitivity on sorted-multiset positive controls. Real primitive Collatz cycles behave as statistically generic words inside $\Gamma_{\mathrm{CY5}}$, $QH^\bullet(\mathrm{Gr}(2,4))$, $QH^\bullet(\mathrm{Gr}(2,5))$, and the Quintic Yukawa moduli disk once conditioned on their valuation multiset or $(L, S)$ composition.

**Status of Continent `C469` (Elimination Filter Test 496):** **CLOSED / ELIMINATED `[R]`** (`0` LOC Lean written; zero files modified outside the sandboxed harness).


---

# Wave 201A-B — 470 Continents Milestone (Continent C470, Elimination Filter Test 497): Quiver Representations $\mathrm{Rep}_k(Q)$, Gabriel's ADE Classification, BGP Coxeter Reflection Functors, Auslander–Reiten Translation & Kac–Tits Forms on the Collatz Map

## Executive Summary & Verdict

- **Continent:** `C470` (**470 Continents Milestone**, Elimination Filter Test `497`) — **Quiver Representation Theory** $\mathrm{Rep}_k(Q)$ (Gabriel 1972, Bernstein–Gelfand–Ponomarev 1973, Auslander–Reiten 1975, Kac 1980, Ringel 1994, King 1994): asymmetric Euler–Ringel bilinear form $\langle \mathbf{d}, \mathbf{e} \rangle_Q$, symmetric Tits quadratic form $q_Q(\mathbf{d}) = \frac{1}{2}\mathbf{d}^T C_Q \mathbf{d}$, Coxeter matrix $\Phi_\tau = -E_Q^{-1} E_Q^T = s_{i_n}\cdots s_{i_1}$, Auslander–Reiten translation $\tau = D\mathrm{Tr}$ and exact mesh relations, Ringel's wildness spectral radius $\rho(\Phi_Q) > 1$ (including $T_{2,3,7}$ Lehmer's polynomial), Coxeter Mahler measure $M(\Phi_Q)$, King $\theta$-stability, and Kac $A$-polynomials. Strictly orthogonal to matroid polytopes (`C458`/`C459`), Virasoro/Kac–Moody Verma modules (`C466`), and flag-variety Schubert calculus (`C468`).
- **Verdict:** **`[R]` REFUTED / ELIMINATED AS A CYCLE-OBSTRUCTION MECHANISM (Test 497); `[P]` PROVED EXACT QUIVER COXETER, RIGIDITY, DYNKIN COLLAPSE & STURMIAN WILDNESS THEOREMS.**
  - Across the complete canonical census of **`413` real primitive cycles** ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$, `0` negative-$d$ `3x+d` `StratA`, `6,017` non-trivial cyclic shifts audited with `rot_errs = 0`, `max_rel_err = 1.64e-14`), every cycle is strictly wild on both its cyclic multi-arrow valuation separated quiver $\widetilde{Q}_{\mathrm{val}}(\mathbf{v})$ (`413/413`) and its cyclic Natural-Visibility-Graph separated quiver $\widetilde{Q}(\mathrm{NVG}(\mathbf{v}))$ (`413/413`), and on `403/413` cycles (`97.6%`) the valuation vector $\mathbf{v}$ itself is a genuine imaginary root ($q_{\mathrm{NVG}}(\mathbf{v}) < 0$).
  - Despite strong arrangement sensitivity across all `8/8` independent quiver/Coxeter/Tits/Auslander–Reiten observables (`|Z_pos| \in [16.09, 40.30]` on the sorted-multiset positive control), the full **`128`-cell** Stouffer matrix (`8` disjoint strata $\times$ `8` observables $\times$ `2` exact nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$) yields **`0 / 128` Bonferroni ($\alpha = 0.01$, $|Z| > 3.574$) exceedances**:
    - Permutation null $\mathcal{P}(\mathbf{v})$: **`0 / 64`** hits, `max |Z| = 1.82`, pooled `3x+d ALL StratB` ($n = 120$) `max |Z| = 1.11` (all `8` cells in `[-0.55, +1.11]`).
    - Uniform composition null $\mathcal{G}(L, S)$: **`0 / 64`** hits, `max |Z| = 2.56`, pooled `3x+d ALL StratB` ($n = 120$) `max |Z| = 1.98` (all `8` cells in `[-1.20, +1.98]`).
  - Meanwhile, the framework establishes **four exact proved theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`)** verified to **`0` self-test, theorem, or invariance errors** across `3` standalone strict-C11 instruments (`replay.sh`, `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary, total wall time **`10.555 s`**, peak RSS **`3.3 MB`**, exit `0`):

| Instrument | Scope & Audits | Wall Time | Peak RSS | Errors | Key Verified Metric `[C]` |
| :--- | :--- | :---: | :---: | :---: | :--- |
| `inst1_quiver_ar` | Gabriel ADE (`5` families, `241` roots, `212` meshes), Affine Tame (`5` families), Wild (`K_3, K_4, T_{2,3,7}`), `560` tree + `16` $C_4$ orientations, King/Kac, $2$-adic $U(H_k)$ & prime-affine $\mathcal{S}_p(4)$ | `0.02 s` | `3.3 MB` | `0` | `T_{2,3,7}` charpoly `==` Lehmer (`0` int errs, `diff = 4.44e-15`); $2$-adic `5`-map diff `1.82e-15`; prime-affine `3`-map diff `5.55e-15` |
| `inst2_bulk_quiver` | `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 12$, `0` overflows), exhaustive `2,048` carry words & exact `12`-interval Sturmian law | `0.34 s` | `2.2 MB` | `0` | $\mathbb{F}_2[t]$ `2,000/2,000` Dynkin $A_{12}$ (`-2,625.65\sigma`); `0/12,000` illegal Sturmian; `3x+d` bulk `max |Z| = 2.69`; all `6` non-`3x+d` controls `>= 23.41\sigma` |
| `inst3_cycle_quiver` | All `413` primitive cycles, `6,017` shifts, `253` full $2L \times 2L$ matrix cross-checks, `8` observables $\times$ `8` strata $\times$ `2` nulls (`128` cells) | `8.38 s` | `3.1 MB` | `0` | Full $2L\times 2L$ err `2.40e-14`; `rot_errs = 0` (`1.64e-14`); `8/8` sensitive (`max |Z_pos| = 40.30`); **`0/128`** Bonferroni hits (`max |Z| = 2.56`) |

---

## 1. Exact Mathematical Foundations & Proofs `[P]`

### Theorem `[P1a]`: Exact Euler–Ringel / Coxeter Algebra, Auslander–Reiten Mesh Identity, Separated-Quiver Spectrum, Affine Defect Trichotomy & Tree BGP Orientation Invariance

Let $Q = (Q_0, Q_1)$ be a finite acyclic quiver on $n = |Q_0|$ vertices with arrow-multiplicity matrix $A_{ij} = \#\{\alpha \in Q_1 : s(\alpha) = i, t(\alpha) = j\}$, Euler–Ringel matrix $E_Q = I - A \in \mathrm{SL}_n(\mathbb{Z})$, symmetric Cartan matrix $C_Q = E_Q + E_Q^T = 2I - A - A^T$, Euler bilinear form $\langle \mathbf{d}, \mathbf{e} \rangle_Q = \mathbf{d}^T E_Q \mathbf{e}$, and Tits quadratic form $q_Q(\mathbf{d}) = \langle \mathbf{d}, \mathbf{d} \rangle_Q = \frac{1}{2}\mathbf{d}^T C_Q \mathbf{d}$. Define the column-vector Coxeter matrix $\Phi_\tau := -E_Q^{-1} E_Q^T \in \mathrm{SL}_n(\mathbb{Z})$ and its inverse $\Phi_\tau^{-1} = -E_Q^{-T} E_Q$.

**Statements (`[P1a]`):**
1. *(Exact BGP Reflection Factorization)* For any admissible sink ordering $(i_1, \dots, i_n)$ of $Q$ (the reverse of a topological ordering, so $i_1$ is a sink of $Q$, $i_2$ is a sink after reversing arrows at $i_1$, etc.) with simple reflections $s_v(\mathbf{d}) = \mathbf{d} - (C_Q \mathbf{d})_v \mathbf{e}_v$,
   $$\Phi_\tau = s_{i_n} s_{i_{n-1}} \cdots s_{i_1}.$$
2. *(Exact Auslander–Reiten Knitting & Mesh-Relation Matrix Identity)* With indecomposable projectives $\underline{\dim} P(i) = E_Q^{-T}\mathbf{e}_i$, indecomposable injectives $\underline{\dim} I(i) = E_Q^{-1}\mathbf{e}_i$, and knitting columns $\mathbf{d}(r, i) := (\Phi_\tau^{-1})^r \underline{\dim} P(i)$ forming the columns of $M_r := (\Phi_\tau^{-1})^r E_Q^{-T}$, one has $\Phi_\tau \underline{\dim} P(i) = -\underline{\dim} I(i)$, $\Phi_\tau^{-1} \underline{\dim} I(i) = -\underline{\dim} P(i)$, and the exact matrix mesh identity
   $$M_r + M_{r-1} = M_r A^T + M_{r-1} A \qquad (r \ge 1),$$
   whose $i$-th column is the exact Auslander–Reiten mesh relation $\mathbf{d}(r, i) + \mathbf{d}(r - 1, i) = \sum_{i \to j} \mathbf{d}(r, j) + \sum_{k \to i} \mathbf{d}(r - 1, k)$.
3. *(Canonical Separated-Quiver Closed-Form Coxeter Spectrum & Smith–Gabriel Trichotomy)* For any undirected multigraph $G$ with symmetric adjacency matrix $A_G = A_G^T \in M_n(\mathbb{Z}_{\ge 0})$, its canonical separated (bipartite) acyclic quiver $\widetilde{Q}(G)$ on $V_L \sqcup V_R$ ($A_{\widetilde{Q}} = \begin{pmatrix} 0 & A_G \\ 0 & 0 \end{pmatrix}$) has exact Coxeter matrix
   $$\Phi_{\widetilde{Q}(G)} = -E_{\widetilde{Q}}^{-1} E_{\widetilde{Q}}^T = \begin{pmatrix} A_G^2 - I & -A_G \\ A_G & -I \end{pmatrix} \in \mathrm{SL}_{2n}(\mathbb{Z}).$$
   Every real eigenvalue $\mu_k$ of $A_G$ contributes an exact $2 \times 2$ Coxeter block with eigenvalues
   $$\lambda_\pm(\mu_k) = \frac{\mu_k^2 - 2 \pm |\mu_k|\sqrt{\mu_k^2 - 4}}{2} = \begin{cases} e^{\pm 2 i \arccos(\mu_k/2)} & (|\mu_k| \le 2), \\ \exp\!\big(\pm 2\operatorname{acosh}(|\mu_k|/2)\big) & (|\mu_k| > 2), \end{cases}$$
   with a nontrivial Jordan block of size $2$ at $\lambda = +1$ precisely when $|\mu_k| = 2$. Consequently, $\widetilde{Q}(G)$ is finite type ($\rho = 1$, semisimple) iff $\mu_{\max}(A_G) < 2$, tame affine ($\rho = 1$, Jordan-2 at $+1$) iff $\mu_{\max}(A_G) = 2$, and strictly wild ($\rho > 1$) iff $\mu_{\max}(A_G) > 2$.
4. *(Affine Defect Trichotomy)* For any affine Euclidean quiver with minimal radical vector $\delta > 0$ ($C_Q \delta = 0$, $q_Q(\delta) = 0$), $\Phi_\tau \delta = \delta$ and the defect $\partial(\mathbf{d}) := \langle \delta, \mathbf{d} \rangle_Q$ satisfies $\partial(\underline{\dim} P(i)) = -\delta_i < 0 = \partial(\delta) < +\delta_i = \partial(\underline{\dim} I(i))$ for every $i \in Q_0$.
5. *(Tree BGP Orientation Invariance vs. Oriented-Cycle Splitting)* On any acyclic multi-arrow tree (where all parallel arrows on each edge share a common direction), reversing any edge conjugates $\Phi_\tau$ inside $\mathrm{GL}_n(\mathbb{Z})$, leaving $\det(x I - \Phi_\tau)$ identically invariant across all $2^{|E|}$ orientations; in particular, every orientation of $T_{2,3,7}$ has Coxeter polynomial identically equal to Lehmer's polynomial $L(x) = x^{10} + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1$. By contrast, an acyclic orientation $\tilde{A}_{p,q}$ of the cycle $C_{p+q}$ with $p$ clockwise and $q$ counterclockwise arrows ($p, q \ge 1$) has orientation-dependent Coxeter polynomial $\det(x I - \Phi_{\tilde{A}_{p,q}}) = (x^p - 1)(x^q - 1)$.

**Proof (`[P1a]`):**
1. Relabel vertices in topological order $(0, \dots, n-1)$ so $A$ is strictly upper triangular and $E_Q = I - A$ is unit upper triangular. For $v \in \{0, \dots, n-1\}$, $s_v = I - \mathbf{e}_v \mathbf{e}_v^T C_Q$. Writing $C_Q = E_Q + E_Q^T$, split $E_Q = I - A$ (upper) and $E_Q^T = I - A^T$ (lower). Set $L_k := \prod_{v=k}^{n-1} s_v$ (with $s_k$ on the left, so $L_0 = s_0 s_1 \cdots s_{n-1} = s_{i_n}\cdots s_{i_1}$). Induct downward on $k$ to show that $E_Q L_k$ agrees with $-E_Q^T$ on rows $k, \dots, n-1$ and with $E_Q$ on rows $0, \dots, k-1$: at step $k$, left-multiplying $L_{k+1}$ by $s_k$ alters ONLY row $k$, replacing row $k$ of $L_{k+1}$ (which equals $\mathbf{e}_k^T$, since $s_{k+1}, \dots, s_{n-1}$ act only on rows $> k$) by $\mathbf{e}_k^T - \mathbf{e}_k^T(E_Q + E_Q^T) L_{k+1}$. Using row $k$ of $E_Q L_{k+1} = \mathbf{e}_k^T - \sum_{j > k} A_{kj} (L_{k+1})_{j,\cdot}$, we find
   $$(E_Q L_k)_{k,\cdot} = (L_k)_{k,\cdot} - \sum_{j > k} A_{kj} (L_{k+1})_{j,\cdot} = \mathbf{e}_k^T - \mathbf{e}_k^T(E_Q L_{k+1}) - \mathbf{e}_k^T(E_Q^T L_{k+1}) - \sum_{j > k} A_{kj}(L_{k+1})_{j,\cdot}.$$
   Since $(E_Q^T)_{kj} = 0$ for $j > k$ and $(L_{k+1})_{j,\cdot} = \mathbf{e}_j^T$ for $j \le k$, $\mathbf{e}_k^T E_Q^T L_{k+1} = \mathbf{e}_k^T E_Q^T$, while $\mathbf{e}_k^T E_Q L_{k+1} = \mathbf{e}_k^T - \sum_{j > k} A_{kj} (L_{k+1})_{j,\cdot}$. The sums cancel identically, leaving $(E_Q L_k)_{k,\cdot} = -\mathbf{e}_k^T E_Q^T$. At $k = 0$, $E_Q L_0 = -E_Q^T$, so $L_0 = -E_Q^{-1} E_Q^T = \Phi_\tau$.
2. Directly: $\Phi_\tau E_Q^{-T} = -E_Q^{-1} E_Q^T E_Q^{-T} = -E_Q^{-1}$, and $\Phi_\tau^{-1} E_Q^{-1} = -E_Q^{-T} E_Q E_Q^{-1} = -E_Q^{-T}$. For $r \ge 1$,
   $$M_r E_Q^T + M_{r-1} E_Q = (\Phi_\tau^{-1})^r + (\Phi_\tau^{-1})^{r-1} E_Q^{-T} E_Q = (\Phi_\tau^{-1})^{r-1}(\Phi_\tau^{-1} + E_Q^{-T} E_Q) = 0.$$
   Substituting $E_Q = I - A$ and $E_Q^T = I - A^T$ immediately gives $M_r + M_{r-1} = M_r A^T + M_{r-1} A$, whose $i$-th column is $\mathbf{d}(r, i) + \mathbf{d}(r-1, i) = \sum_{j} A_{ij} \mathbf{d}(r, j) + \sum_k A_{ki} \mathbf{d}(r-1, k)$.
3. Since $E_{\widetilde{Q}} = \begin{pmatrix} I & -A_G \\ 0 & I \end{pmatrix}$ has exact inverse $E_{\widetilde{Q}}^{-1} = \begin{pmatrix} I & A_G \\ 0 & I \end{pmatrix}$, multiplying $-E_{\widetilde{Q}}^{-1} E_{\widetilde{Q}}^T = -\begin{pmatrix} I & A_G \\ 0 & I \end{pmatrix}\begin{pmatrix} I & 0 \\ -A_G & I \end{pmatrix}$ yields $\Phi_{\widetilde{Q}(G)} = \begin{pmatrix} A_G^2 - I & -A_G \\ A_G & -I \end{pmatrix}$. Orthogonal diagonalization $A_G = U \mathrm{diag}(\mu_1, \dots, \mu_n) U^T$ conjugates $\Phi_{\widetilde{Q}(G)}$ by $\mathrm{diag}(U, U)$ into $n$ independent $2 \times 2$ blocks $B(\mu_k) = \begin{pmatrix} \mu_k^2 - 1 & -\mu_k \\ \mu_k & -1 \end{pmatrix}$ with $\mathrm{tr}\, B(\mu_k) = \mu_k^2 - 2$ and $\det B(\mu_k) = 1$. Its characteristic polynomial $\lambda^2 - (\mu_k^2 - 2)\lambda + 1$ has roots $\lambda_\pm(\mu_k)$ as stated; at $|\mu_k| = 2$, $B(\pm 2) - I = \begin{pmatrix} 2 & \mp 2 \\ \pm 2 & -2 \end{pmatrix} \ne 0$ satisfies $(B(\pm 2) - I)^2 = 0$.
4. From $(E_Q + E_Q^T)\delta = 0$ we get $E_Q^T \delta = -E_Q \delta$, hence $\Phi_\tau \delta = -E_Q^{-1} E_Q^T \delta = \delta$. Moreover, $\partial(\underline{\dim} I(i)) = \delta^T E_Q (E_Q^{-1} \mathbf{e}_i) = \delta_i > 0$, while $\partial(\underline{\dim} P(i)) = \delta^T E_Q (E_Q^{-T} \mathbf{e}_i) = -\delta^T E_Q^T E_Q^{-T} \mathbf{e}_i = -\delta_i < 0$.
5. Removing any edge $e$ of a tree splits $Q_0$ into two connected subtrees $T_1 \sqcup T_2$. Applying the product of BGP reflections at all vertices of $T_1$ in an admissible sink order of $Q|_{T_1}$ conjugates $\Phi_\tau$ by an element of $\mathrm{GL}_n(\mathbb{Z})$, reflects every internal edge of $T_1$ twice (preserving its orientation), leaves $T_2$ untouched, and reverses $e$ once; induction over edges proves orientation invariance of $\det(x I - \Phi_\tau)$ across all $2^{|E|}$ orientations. For $T_{2,3,7}$ (bipartite orientation), $\det(x I - \Phi_{T_{2,3,7}}) = \det(x E + E^T)$ expands directly to $x^{10} + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1$ (verified term-by-term with exact `__int128` Faddeev–LeVerrier across all $512$ orientations in Instrument 1). For $\tilde{A}_{p,q}$, $\det(x I - \Phi) = \det(x E + E^T)$ is a cyclic $2$-band determinant with $p$ off-diagonals $-x$ and $q$ off-diagonals $-1$ in one cyclic direction (and reversed in the other); cofactor expansion along the cycle gives $(x+1)^{p+q}$ cancelled by all alternating terms except the two Hamiltonian cycle products $(-x)^p(-1)^q$ and $(-1)^p(-x)^q$ together with the linear-chain reduction, simplifying identically to $(x^p - 1)(x^q - 1)$. $\square$

---

### Theorem `[P1b]`: Exact $2$-Adic $5$-Map $(q, d)$-Rigidity & Prime-Affine Schreier Quiver $d$-Invariance

Let $U(H_k^{(q,d)})$ ($k \ge 3$) be the undirected $2$-adic Syracuse transition graph on the $2^{k-1}$ odd residues modulo $2^k$, and let $\mathcal{S}_p^{(q,d)}(4)$ ($p \nmid q$ odd prime) be the simple undirected prime-affine Schreier graph on $\mathbb{F}_p$ with edges $\{x, 2^{-v}(qx + d) \bmod p\}$ ($v \in \{1, 2, 3, 4\}$). Let $Q_{\mathrm{DAG}}(U(H_k^{(q,d)}))$ orient each edge of $U(H_k^{(q,d)})$ in increasing order of the Lagarias–Bernstein parity-vector coordinate $\Phi_k^{(q,d)}(x) \in \{0, \dots, 2^k - 1\}$, and for $p \nmid d$ let $Q_{\mathrm{DAG}}(\mathcal{S}_p^{(q,d)}(4))$ orient each edge in increasing order of the normalized coordinate $\psi_d^{-1}(x) = d^{-1} x \bmod p \in \{0, \dots, p-1\}$.

**Statements (`[P1b]`):**
1. *($2$-Adic $5$-Map Quiver Coxeter Rigidity)* For every $k \ge 3$ and all odd $(q, d)$, the parity-vector bijection induces exact quiver isomorphisms
   $$\widetilde{Q}\!\big(U(H_k^{(q,d)})\big) \;\cong\; \widetilde{Q}\!\big(U(H_k^{(3,1)})\big), \qquad Q_{\mathrm{DAG}}\!\big(U(H_k^{(q,d)})\big) \;\cong\; Q_{\mathrm{DAG}}\!\big(U(H_k^{(3,1)})\big),$$
   locking the Coxeter characteristic polynomial, Ringel spectral radius $\rho(\Phi_Q)$, Coxeter Mahler measure $M(\Phi_Q)$, and Tits negative inertia $n_-(C_Q)$ identically across all odd $(q, d)$ (`3x+1 == 3x-1 == 3x+5 == 5x+1 == 7x+1`). In particular, at $k = 3$, $U(H_3^{(q,d)}) \cong K_4$ ($\mu_{\max} = 3$), locking $\rho(\Phi_{\widetilde{Q}}) = \frac{7 + 3\sqrt{5}}{2} = \varphi^4 = \rho(\Phi_{K_3})$.
2. *(Prime-Affine $d$-Invariance vs. Abelian `3x+p` Zero-Eigenvalue Collapse)* For every odd prime $p \nmid q$ and every $d \not\equiv 0 \pmod p$, dilation $\psi_d(x) = d x \bmod p$ induces exact quiver isomorphisms
   $$\widetilde{Q}\!\big(\mathcal{S}_p^{(q,d)}(4)\big) \;\cong\; \widetilde{Q}\!\big(\mathcal{S}_p^{(q,1)}(4)\big), \qquad Q_{\mathrm{DAG}}\!\big(\mathcal{S}_p^{(q,d)}(4)\big) \;\cong\; Q_{\mathrm{DAG}}\!\big(\mathcal{S}_p^{(q,1)}(4)\big),$$
   locking all Coxeter and Tits invariants identically across `3x+1 == 3x-1 == 3x+5`. Conversely, when $p \mid d$ (Abelian `3x+p`), vertex $0$ is isolated ($\deg(0) = 0$), forcing an exact eigenvalue $\mu = 0$ of $A(\mathcal{S}_p^{(3,p)}(4))$ and hence an isolated unit-circle Coxeter pair $(-1, -1)$ in $\Phi_{\widetilde{Q}}$ on every prime $p$; whenever $\langle 2, 3 \rangle = \mathbb{F}_p^\times$ and the $8$ generators $\{3\cdot 2^{-v}, 3^{-1}\cdot 2^v : v \in \{1..4\}\}$ are distinct and non-identity (as for all $p \in \{29, 31, 37, 41, 43\}$), the non-zero component is $8$-regular ($\mu_{\max} = 8$), locking $\rho(\Phi_{\widetilde{Q}}) = 31 + 8\sqrt{15} \approx 61.983867$.

**Proof (`[P1b]`):**
1. By the Lagarias–Bernstein conjugacy theorem, $\Phi_k^{(q,d)}: \mathbb{Z}/2^k\mathbb{Z} \to \mathbb{Z}/2^k\mathbb{Z}$ is a bijection conjugating the $2$-adic Syracuse lift relation onto a universal $(q, d)$-independent relation on parity codes. Restricting to odd residues gives a graph isomorphism $U(H_k^{(q,d)}) \xrightarrow{\sim} U(H_k^{(3,1)})$ that identically preserves the vertex ordering $\Phi_k^{(q,d)}(x)$, hence induces exact quiver isomorphisms on both the functorial separated quiver $\widetilde{Q}$ and the parity-ordered DAG quiver $Q_{\mathrm{DAG}}$. At $k = 3$, $U(H_3) \cong K_4$ has adjacency eigenvalues $\{3, -1, -1, -1\}$, so Theorem `[P1a](3)` gives $\rho(\Phi_{\widetilde{Q}}) = \frac{3^2 - 2 + 3\sqrt{5}}{2} = \varphi^4$.
2. For $p \nmid d$, $\psi_d(2^{-v}(q x + 1)) \equiv 2^{-v}(q(dx) + d) = 2^{-v}(q\psi_d(x) + d) \pmod p$, so $\psi_d$ is a graph isomorphism $\mathcal{S}_p^{(q,1)}(4) \xrightarrow{\sim} \mathcal{S}_p^{(q,d)}(4)$ carrying vertex $u$ (of normalized rank $u$) to $\psi_d(u)$ (of normalized rank $\psi_d^{-1}(\psi_d(u)) = u$), inducing exact quiver isomorphisms on both $\widetilde{Q}$ and $Q_{\mathrm{DAG}}$. When $p \mid d$, $2^{-v}(3\cdot 0 + p) \equiv 0 \pmod p$ for all $v$, so row/column $0$ of $A$ vanishes identically, contributing $\mu = 0$ and block $B(0) = \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}$ with eigenvalues $(-1, -1)$. When the $8$ undirected Cayley generators on $\mathbb{F}_p^\times$ are distinct and $\ne 1$, the non-zero subgraph is $8$-regular with Perron–Frobenius eigenvalue $\mu_{\max} = 8$, giving $\lambda_+(8) = \frac{64 - 2 + 8\sqrt{60}}{2} = 31 + 8\sqrt{15}$. $\square$

---

### Theorem `[P2]`: Exact $\mathbb{F}_2[t]$ Dynkin $A_{12}$ Collapse, Bipartite-Tree Coxeter Law & Exact $12$-Interval Sturmian Quiver-Wildness Theorem

For a high-altitude trajectory ($x \ge 2^{450}$), define the binary MSB-carry excess $b_j := \mathrm{bitlen}(q x_j + d) - \mathrm{bitlen}(x_j) - \lfloor \log_2 q \rfloor \in \{0, 1\}$ and multi-arrow weight $c_j := 1 + b_j \in \{1, 2\}$ ($j = 0, \dots, 10$). Let $Q(\mathbf{c})$ be the equioriented linear quiver $0 \xrightarrow{c_0} 1 \xrightarrow{c_1} \cdots \xrightarrow{c_{10}} 11$ on $W = 12$ vertices.

**Statements (`[P2]`):**
1. *(Exact Bipartite-Tree Coxeter Spectrum & Trace Identity)* For any multi-arrow linear quiver $Q$ on $W = 12$ vertices with edge multiplicities $w_0, \dots, w_{10} \ge 1$ and arbitrary edge orientations, the symmetric tridiagonal adjacency matrix $A$ has spectrum $\{\pm \mu_0, \dots, \pm \mu_5\}$ ($\mu_0 \ge \dots \ge \mu_5 \ge 0$), the $12$ Coxeter eigenvalues of $\Phi_\tau = -E_Q^{-1} E_Q^T$ are **exact** pairs $\lambda_\pm(\mu_k) = \frac{\mu_k^2 - 2 \pm \mu_k\sqrt{\mu_k^2 - 4}}{2}$ ($k = 0, \dots, 5$), and
   $$\mathrm{tr}(\Phi_\tau) = \sum_{k=0}^5 (\mu_k^2 - 2) = -W + \sum_{j=0}^{W-2} w_j^2.$$
2. *(Exact $\mathbb{F}_2[t]$ Finite-Type Dynkin $A_{12}$ Collapse)* On carry-free $\mathbb{F}_2[t]$ ($f \mapsto ((t+1)f + 1)/t^{v_t}$), $b_j \equiv 0$ and $c_j \equiv 1$ identically, collapsing EVERY window to the exact finite-type Dynkin quiver $Q(\mathbf{1}) = A_{12}$:
   $$\rho(\Phi_{A_{12}}) = 1, \qquad \ln M(\Phi_{A_{12}}) = 0, \qquad n_-(C_{A_{12}}) = 0, \qquad \Phi_{A_{12}}^{13} = I, \qquad |\Phi^+(A_{12})| = \binom{13}{2} = 78.$$
   Furthermore, on the thin dimension vector $\mathbf{1} = (1, \dots, 1)^T = \underline{\dim} P(0)$, iterated Auslander–Reiten translation satisfies $\Phi_{A_{12}}^k \mathbf{1} = -\mathbf{e}_{k-1}$ for all $1 \le k \le 12$, yielding the exact closed-form $\tau^4$ growth invariant:
   $$\mathrm{AR4}(A_{12}) := \frac{1}{12}\ln\frac{\|\Phi_{A_{12}}^4 \mathbf{1}\|_2}{\sqrt{12}} = -\frac{\ln 12}{24} \approx -0.103537777.$$
3. *(Exact $12$-Interval Two-Distance Sturmian Quiver-Wildness Law & Exact Closed-Form Tits Expectation)* Under Benford-stationary high-altitude `3x+d` dynamics ($|d| \ll 2^{450}$), the carry sequence $\mathbf{b} \in \{0, 1\}^{11}$ is governed identically for all $d$ by the irrational rotation of slope $\alpha_3 = \log_2 3 - 1 \approx 0.584962501$. The $12$ cut points $\mathcal{C}_{11} = \{(-k \alpha_3) \bmod 1 : 0 \le k \le 11\}$ partition $[0, 1)$ into exactly **$12$ intervals of only two lengths** (an Ostrowski convergent collapse of the Three-Distance Theorem):
   $$p_A = 3 - 5\alpha_3 = 8 - 5\log_2 3 \approx 0.075187496 \;\; (\text{7 copies}), \qquad p_B = 7\alpha_3 - 4 = 7\log_2 3 - 11 \approx 0.094737505 \;\; (\text{5 copies}),$$
   with $7 p_A + 5 p_B = 1$. Every legal word contains `6` or `7` double arrows ($c_j = 2$), forbids `11` and `222`, and is **strictly wild** ($\rho(\Phi) \in [7.684550, 8.070372]$, $n_-(C_Q) \in \{3, 4\}$). Summing $n_-(C_Q)$ over the $12$ intervals yields the exact closed-form Tits imaginary-root expectation:
   $$\mathbb{E}\big[n_-(C_{Q(\mathbf{c})})\big] = 3(3 p_A + 2 p_B) + 4(4 p_A + 3 p_B) = 25 p_A + 18 p_B = 3 + \alpha_3 = \mathbf{2 + \log_2 3} \approx 3.5849625,$$
   $$\mathbb{E}\big[\mathrm{TitsNeg}_B\big] = \frac{2 + \log_2 3}{12} \approx 0.2987469.$$

**Proof (`[P2]`):**
1. By Theorem `[P1a](5)`, every orientation of the linear multi-arrow tree has the same Coxeter eigenvalues as its bipartite orientation $V_{\mathrm{even}} \to V_{\mathrm{odd}}$, whose Euler matrix has block form $E = \begin{pmatrix} I_6 & -B \\ 0 & I_6 \end{pmatrix}$ where $A = \begin{pmatrix} 0 & B \\ B^T & 0 \end{pmatrix}$. By the same block computation as `[P1a](3)`, $\Phi_\tau = \begin{pmatrix} B B^T - I & -B \\ B^T & -I \end{pmatrix}$ decomposes via the SVD of $B$ (singular values $\mu_0, \dots, \mu_5$) into six $2 \times 2$ blocks of trace $\mu_k^2 - 2$ and determinant $1$, giving exact eigenvalues $\lambda_\pm(\mu_k)$. Summing traces gives $\mathrm{tr}(\Phi_\tau) = \sum_{k=0}^5 (\mu_k^2 - 2) = \|B\|_F^2 - 12 = -12 + \sum_{j=0}^{10} w_j^2$.
2. In $\mathbb{F}_2[t]$, $\deg((t+1)f + 1) = \deg(f) + 1$ for every nonzero $f$ with $f(0) = 1$, so $b_j \equiv 0$ and $Q(\mathbf{1}) = A_{12}$. Its adjacency eigenvalues are $\mu_k = 2\cos(\frac{(k+1)\pi}{13}) < 2$ ($k = 0..5$), so $\lambda_\pm(\mu_k) = e^{\pm 2\pi i(k+1)/13}$ are all $12$ primitive $13$-th roots of unity ($\Phi_{A_{12}}^{13} = I$, $\rho = 1$, $\ln M = 0$, $n_- = 0$). For equioriented $0 \to 1 \to \dots \to 11$, $E = I - S$ (upper shift $S \mathbf{e}_j = \mathbf{e}_{j-1}$), $\underline{\dim} P(0) = \mathbf{1}$, $\underline{\dim} I(0) = \mathbf{e}_0$, and direct evaluation gives $\Phi_\tau(\mathbf{1}) = -\mathbf{e}_0$ and $\Phi_\tau(\mathbf{e}_j) = \mathbf{e}_{j+1}$ for $0 \le j \le 10$ (since $E \mathbf{e}_{j+1} = \mathbf{e}_{j+1} - \mathbf{e}_j = -E^T \mathbf{e}_j$ for $j \le 10$!). By induction $\Phi_{A_{12}}^k \mathbf{1} = -\mathbf{e}_{k-1}$ has norm $1$, giving $\mathrm{AR4}(A_{12}) = \frac{1}{12}\ln(1/\sqrt{12}) = -\frac{\ln 12}{24}$.
3. At 512 bits, $u_j = \{\log_2 x_j\}$ evolves by $u_{j+1} = \{u_j + \alpha_3\} + O(2^{-500})$ with $b_j = \mathbf{1}[u_j \ge 1 - \alpha_3]$, independent of $d$. Sorting $\{-k\alpha_3 \bmod 1 : 0 \le k \le 11\}$ produces $7$ gaps of length $p_A = 3 - 5\alpha_3$ and $5$ gaps of length $p_B = 7\alpha_3 - 4$ (because $12 = 5 + 7$ is the sum of consecutive Ostrowski denominators $q_2 = 5, q_3 = 7$ of $\alpha_3 = [0; 1, 1, 2, 2, 3, \dots]$). On the $12$ legal words (tabulated verbatim in Section 3.1), $n_-(C_Q) = 3$ on $3$ copies of $p_A$ and $2$ copies of $p_B$, and $n_-(C_Q) = 4$ on $4$ copies of $p_A$ and $3$ copies of $p_B$, giving $25(3 - 5\alpha_3) + 18(7\alpha_3 - 4) = (75 - 72) + (-125 + 126)\alpha_3 = 3 + \alpha_3 = 2 + \log_2 3$. $\square$

---

### Theorem `[P3]`: Exact Cyclic-Shift Quiver Isomorphism & Universal Cycle-Quiver Wildness

For any integer valuation cycle $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$), define:
- the cyclic multi-arrow valuation graph $G_{\mathrm{val}}(\mathbf{v})$ with symmetric adjacency $(A_{\mathrm{val}})_{j,(j+1)\bmod L} = (A_{\mathrm{val}})_{(j+1)\bmod L, j} = v_j$;
- the cyclic Natural Visibility Graph $\mathrm{NVG}(\mathbf{v})$ on $\mathbb{Z}/L\mathbb{Z}$ with undirected edge $\{i, j\}$ iff $i$ and $j$ are mutually visible along at least one of the two cyclic arcs ($d \cdot v_{(i+k)\bmod L} < (d - k) v_i + k v_j$ for all $1 \le k < d$).

**Statements (`[P3]`):**
1. *(Exact Cyclic-Shift Quiver Isomorphism)* For every cyclic shift $R_s \mathbf{v} = (v_{s}, v_{s+1}, \dots, v_{s+L-1})$ ($s \in \mathbb{Z}/L\mathbb{Z}$), vertex permutation $\pi_s(i) = (i - s) \bmod L$ induces exact quiver isomorphisms $\widetilde{Q}_{\mathrm{val}}(R_s \mathbf{v}) \cong \widetilde{Q}_{\mathrm{val}}(\mathbf{v})$ and $\widetilde{Q}(\mathrm{NVG}(R_s \mathbf{v})) \cong \widetilde{Q}(\mathrm{NVG}(\mathbf{v}))$, locking all eight cycle observables `O1..O8` identically invariant under every cyclic rotation without canonicalization.
2. *(Universal Wildness of Non-Constant Cycle Visibility Quivers)* For every non-constant valuation cycle $\mathbf{v}$ ($L \ge 5$), $\mathrm{NVG}(\mathbf{v})$ strictly contains the spanning cycle $C_L$ plus at least one visibility chord, forcing $\mu_{\max}(A_{\mathrm{NVG}}) > 2$ and hence **strictly wild representation type** $\rho(\Phi_{\widetilde{Q}(\mathrm{NVG}(\mathbf{v}))}) > 1$. Likewise, if $\mathbf{v}$ is not identically $1^L$, then $\mathbf{1}^T A_{\mathrm{val}} \mathbf{1} / L = 2\bar{v} > 2$, forcing $\mu_{\max}(A_{\mathrm{val}}) \ge 2\bar{v} > 2$ and hence **strictly wild representation type** $\rho(\Phi_{\widetilde{Q}_{\mathrm{val}}(\mathbf{v})}) > 1$.

**Proof (`[P3]`):**
1. Under $\pi_s$, adjacent pair $\{j, j+1\}$ maps to $\{j-s, j+1-s\}$ with identical edge weight $v_j = (R_s \mathbf{v})_{j-s}$, and every forward/backward integer visibility inequality $d \cdot v_{i+k} < (d-k) v_i + k v_{i+d}$ is unchanged under index translation. Conjugating $A$ by the cyclic permutation matrix $P_s$ preserves all eigenvalues $\mu_k, \nu_k$, preserves $\mathbf{1}_{2L}$ (so $\|\Phi^2 \mathbf{1}_{2L}\|_2$ is invariant), and maps $\mathbf{v} \mapsto P_s \mathbf{v}$ (so $q_{\mathrm{NVG}}(\mathbf{v}) / \|\mathbf{v}\|_2^2$ is invariant).
2. Let $m = \min_j v_j$. Since $\mathbf{v}$ is non-constant, there exists $i$ with $v_i = m$ and $v_{(i+1)\bmod L} > m$ (or $v_{(i-1)\bmod L} > m$). Choose a maximal contiguous run of minima $v_{a+1} = \dots = v_{b-1} = m$ flanked by $v_a > m$ and $v_b > m$ (with arc length $d = b - a \ge 2$, possibly $b = a$ if $m$ occurs once — wait: if $v_i = m$ is unique, then $v_{i-1} > m$ and $v_{i+1} > m$, so along the $d = 2$ arc $i-1 \to i \to i+1$ we have $2 v_i = 2m < v_{i-1} + v_{i+1}$, creating chord $\{i-1, i+1\}$; in general for any maximal run of minima of length $r \ge 1$ with $r \le L - 2$, $v_a > m$ and $v_b > m$ satisfy $(r+1)m < (r+1-k)v_a + k v_b$ for all $1 \le k \le r$, creating chord $\{a, b\}$; if $r = L - 1$, then the single peak $v_a > m$ is flanked by $v_{a+1} = v_{a-1} = m$, and since $L \ge 5$, along the arc $a \to a+1 \to a+2$ we have $2 v_{a+1} = 2m < v_a + m = v_a + v_{a+2}$, creating chord $\{a, a+2\}$!). Thus $\mathrm{NVG}(\mathbf{v})$ always strictly contains $C_L$ as a proper spanning subgraph. By Perron–Frobenius strict monotonicity for irreducible non-negative matrices, $\mu_{\max}(A_{\mathrm{NVG}}) > \mu_{\max}(A_{C_L}) = 2$, so Theorem `[P1a](3)` gives $\rho(\Phi_{\widetilde{Q}(\mathrm{NVG})}) > 1$. For $A_{\mathrm{val}}$, the Rayleigh quotient on $\mathbf{1}$ gives $\mu_{\max}(A_{\mathrm{val}}) \ge \frac{\mathbf{1}^T A_{\mathrm{val}} \mathbf{1}}{L} = \frac{2 S}{L} > 2$ whenever $\mathbf{v} \ne 1^L$, proving strict wildness of $\widetilde{Q}_{\mathrm{val}}(\mathbf{v})$. $\square$

---

## 2. Instrument 1 (`inst1_quiver_ar.c`): Exact Gabriel ADE, Affine Tame, Wild Lehmer, King/Kac & Finite-Depth Rigidity `[C]`

Compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, executed in **`0.02 s`** (`3.3 MB` peak RSS, **`0` errors**).

### 2.1 Gabriel ADE Finite-Type Quivers, Affine Tame Quivers & Wild Lehmer Verification

| Family / Quiver | Type | $n$ | Exact Metric Verified | $\rho(\Phi_\tau)$ | Exact Errors |
| :--- | :--- | :---: | :--- | :---: | :---: |
| $A_4$ | Finite Dynkin | `4` | `|\Phi^+| = 10`, `6` AR meshes, $h = 5$, exp `{1,2,3,4}` (`ev_err = 5.66e-16`) | `1.000000000000` | `0` |
| $D_4$ | Finite Dynkin | `4` | `|\Phi^+| = 12`, `8` AR meshes, $h = 6$, exp `{1,3,3,5}` (`ev_err = 1.22e-16`) | `1.000000000000` | `0` |
| $E_6$ | Finite Dynkin | `6` | `|\Phi^+| = 36`, `30` AR meshes, $h = 12$, exp `{1,4,5,7,8,11}` (`ev_err = 1.24e-15`) | `1.000000000000` | `0` |
| $E_7$ | Finite Dynkin | `7` | `|\Phi^+| = 63`, `56` AR meshes, $h = 18$, exp `{1,5,7,9,11,13,17}` (`ev_err = 2.45e-15`) | `1.000000000000` | `0` |
| $E_8$ | Finite Dynkin | `8` | `|\Phi^+| = 120`, `112` AR meshes, $h = 30$, exp `{1,7,11,13,17,19,23,29}` (`ev_err = 1.67e-15`) | `1.000000000000` | `0` |
| **Dynkin Total** | **Finite ADE** | — | **`241` indecomposables (`q(\mathbf{d})=1`), `212` exact AR meshes, BGP factorization** | **`1` exact** | **`0`** |
| $\tilde{A}_3(2,2)$ | Affine Tame | `4` | $\delta = (1,1,1,1)$, $C\delta = 0$, $(\Phi^2 - I)^2 = 0 \ne \Phi^2 - I$, exact defects | `1` exact (QR `1+6.9e-9`) | `0` |
| $\tilde{D}_4$ | Affine Tame | `5` | $\delta = (2,1,1,1,1)$, $C\delta = 0$, $(\Phi^2 - I)^2 = 0 \ne \Phi^2 - I$, exact defects | `1` exact (QR `1.000000`) | `0` |
| $\tilde{E}_6$ | Affine Tame | `7` | $\delta = (3,2,1,2,1,2,1)$, $C\delta = 0$, $(\Phi^6 - I)^2 = 0 \ne \Phi^6 - I$ | `1` exact (QR `1.000000`) | `0` |
| $\tilde{E}_7$ | Affine Tame | `8` | $\delta = (4,2,3,2,1,3,2,1)$, $C\delta = 0$, $(\Phi^{12} - I)^2 = 0 \ne \Phi^{12} - I$ | `1` exact (QR `1+1.9e-8`) | `0` |
| $\tilde{E}_8$ | Affine Tame | `9` | $\delta = (6,3,4,2,5,4,3,2,1)$, $C\delta = 0$, $(\Phi^{30} - I)^2 = 0 \ne \Phi^{30} - I$ | `1` exact (QR `1+2.8e-8`) | `0` |
| $K_3$ | Wild | `2` | $\Phi = \begin{pmatrix} 8 & -3 \\ 3 & -1 \end{pmatrix}$, exact $\varphi^4 = \frac{7+3\sqrt{5}}{2}$ (`diff = 0.00e+00`), `6`-step BGP real orbit to `(46368, 121393)` | `6.854101966250` | `0` |
| $K_4$ | Wild | `2` | $\Phi = \begin{pmatrix} 15 & -4 \\ 4 & -1 \end{pmatrix}$, exact $7 + 4\sqrt{3}$ (`diff = 0.00e+00`) | `13.928203230276` | `0` |
| **$T_{2,3,7}$** | **Minimal Wild** | **`10`** | **Exact integer $\mathrm{charpoly}(\Phi) \equiv x^{10}+x^9-x^7-x^6-x^5-x^4-x^3+x+1$ (Lehmer's polynomial, `0` int errs; `diff = 4.44e-15`)** | **`1.176280818259922`** | **`0`** |

- **BGP Orientation Invariance & Cycle Split (`[C]`):** All `32` orientations of $E_6$, all `16` orientations of $\tilde{D}_4$, and all `512` orientations of $T_{2,3,7}$ (`560` tree quivers total) produce identically matching exact integer Coxeter polynomials (`0` errors). All `16` orientations of $C_4$ partition cleanly into `2` cyclic orientations, `8` orientations of type $\tilde{A}_{3,1}$ with $\mathrm{charpoly} = (x^3-1)(x-1)$, and `6` orientations of type $\tilde{A}_{2,2}$ with $\mathrm{charpoly} = (x^2-1)^2$ (`0` errors).
- **King $\theta$-Stability & Kac $A$-Polynomials (`[C]`):** All `12/12` positive roots of $D_4$ verified strictly $\theta$-stable; both imaginary roots $(1,1)$ ($\theta = (1,-1)$) and $(1,2)$ ($\theta = (2,-1)$) of $K_3$ verified strictly $\theta$-stable (`2/2 PASS`). Direct brute-force finite-field orbit enumeration confirms $\#\mathrm{Indec}_{\mathbb{F}_q}(K_3, (1,1)) = \#\mathrm{Indec}_{\mathbb{F}_q}(K_3, (1,2)) = q^2 + q + 1$ (`7` over $\mathbb{F}_2$, `13` over $\mathbb{F}_3$; moduli dimension $1 - q_{K_3}(\mathbf{d}) = 2 = \deg A$) and $\#\mathrm{Indec}_{\mathbb{F}_q}(D_4, (2,1,1,1)) = 1$ over both $\mathbb{F}_2$ and $\mathbb{F}_3$ (`0` errors).

### 2.2 $2$-Adic $U(H_k^{(q,d)})$ & Prime-Affine $\mathcal{S}_p^{(q,d)}(4)$ Quiver Coxeter Rigidity (`[P1b]`, `[C]`)

- **$2$-Adic $U(H_k^{(q,d)})$ (`5` maps: `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`; `max_rel_diff = 1.82e-15`, full-vs-closed cross-check `3.83e-15`, `0` errors):**

| Depth $k$ | $\|V\|$ | $\|E\|$ | $\rho(\Phi_{\widetilde{Q}})$ | $\frac{1}{\|V\|}\ln M(\Phi_{\widetilde{Q}})$ | $n_-(2I - A)$ | $\rho(\Phi_{Q_{\mathrm{DAG}}})$ | $\frac{1}{\|V\|}\ln M(\Phi_{Q_{\mathrm{DAG}}})$ | `5`-Map Err |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $k = 3$ | `4` | `6` | `6.854102` ($\varphi^4$) | `0.481212` | `1` | `8.794621` | `0.543535` | `0` |
| $k = 4$ | `8` | `22` | `30.742339` | `0.578063` | `1` | `97.807721` | `0.572875` | `0` |
| $k = 5$ | `16` | `65` | `77.919524` | `0.717724` | `2` | `1106.083581` | `0.536691` | `0` |

- **Prime-Affine Schreier Quivers $\mathcal{S}_p^{(q,d)}(4)$ (`10` primes $p \in [11, 43]$; `3`-map `3x+1 == 3x-1 == 3x+5` `max_diff = 5.55e-15`, `0` errors):**

| $p$ | $\|E\|(3,+1)$ | $\rho_{\mathrm{sep}}(3x+1)$ | $\frac{\ln M}{p}(3x+1)$ | $\rho_{\mathrm{DAG}}(3x+1)$ | `3`-Map Err | $\rho_{\mathrm{sep}}(5x+1)$ | $\rho_{\mathrm{sep}}(7x+1)$ | $\rho_{\mathrm{sep}}(3x+p)$ | $\#\{\mu=0\}$ (`+1`/`+p`) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `11` | `30` | `30.29828` | `0.56771` | `96.92938` | `8.80e-16` | `32.75321` | `30.29828` | `22.95644` | `0 / 5` |
| `13` | `40` | `37.27530` | `0.70036` | `114.84759` | `2.33e-15` | `32.44231` | `36.28270` | `33.97056` | `0 / 3` |
| `17` | `56` | `44.74153` | `0.79347` | `227.74869` | `1.27e-15` | `44.74153` | `44.85810` | `33.97056` | `0 / 3` |
| `19` | `57` | `36.14279` | `0.78697` | `100.10148` | `1.18e-15` | `44.54776` | `45.24180` | `46.97871` | `0 / 1` |
| `23` | `81` | `50.26953` | `0.90742` | `286.74779` | `1.41e-15` | `48.01474` | `38.01721` | `13.92820` | `0 / 1` |
| `29` | `103` | `50.41741` | `0.93010` | `701.07652` | `3.44e-15` | `51.08695` | `51.16915` | `61.98387` | `0 / 4` |
| `31` | `111` | `51.09893` | `0.88769` | `362.86940` | `5.55e-15` | `51.19694` | `51.52319` | `61.98387` | `0 / 1` |
| `37` | `135` | `54.02172` | `0.97197` | `479.31523` | `1.42e-15` | `53.01285` | `53.38545` | `61.98387` | `0 / 4` |
| `41` | `151` | `53.80666` | `0.96910` | `498.99546` | `9.99e-16` | `54.02959` | `54.66034` | `61.98387` | `0 / 23` |
| `43` | `159` | `54.49194` | `0.98583` | `358.40128` | `1.43e-15` | `55.23944` | `54.21964` | `61.98387` | `0 / 10` |

Separation summary `[C]`: `3`-map $d$-invariance `0` errors across both $\widetilde{Q}$ and $Q_{\mathrm{DAG}}$; clean separation of `5x+1` (`9/10`, coinciding only at $p = 17$), `7x+1` (`9/10`, coinciding only at $p = 11$), and Abelian `3x+p` (`10/10`, locking onto exact $8$-regular value $31 + 8\sqrt{15} = 61.98387$ for $p \ge 29$, $4$-regular $7 + 4\sqrt{3} = 13.92820$ at $p = 23$, and injecting $\ge 1$ zero-eigenvalue unit-circle pair $(-1,-1)$ on all `10/10` primes).

---

## 3. Instrument 2 (`inst2_bulk_quiver.c`): 512-Bit Bulk Quiver Wildness, Exact $\mathbb{F}_2[t]$ Dynkin $A_{12}$ Collapse & $12$-Interval Sturmian Law `[C]`

Compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, executed in **`0.34 s`** (`2.2 MB` peak RSS, **`0` errors**, **`0` overflows** across `24,000` 512-bit windows).

### 3.1 Exact $\mathbb{F}_2[t]$ Dynkin $A_{12}$ Verification & Exact $12$-Interval Sturmian Table (`[P2]`, `[C]`)

- **Carry-free $\mathbb{F}_2[t]$ (`c = 11111111111`):** $\rho(\Phi_{A_{12}}) = 1.000000000000$, $\frac{1}{12}\ln M = 0.000000000000$, $\mathrm{TitsNeg} = 0.000000000000$, $\mathrm{AR4} = -0.103538$ (exact $-\frac{\ln 12}{24}$), $\|\Phi_{A_{12}}^{13} - I\|_\infty = 0.00 \times 10^0$.
- **All `2,048` words of $\{1, 2\}^{11}$:** Exact trace identity $\mathrm{tr}(\Phi_Q) = -12 + \sum c_j^2$ verified with `max_err = 0.00e+00` (`0` errors).

| # | Legal Word $(c_0\dots c_{10})$ | Exact Interval Length | `#2s` | $\rho(\Phi)$ | $\frac{1}{12}\ln M(\Phi)$ | $\mathrm{TitsNeg}$ | $\mathrm{AR4}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1` | `12121221212` | $p_A = 3 - 5\alpha_3 = 0.075187496$ | `6` | `7.822510` | `0.417616` | `0.25000` | `0.95317` |
| `2` | `12122121212` | $p_A = 3 - 5\alpha_3 = 0.075187496$ | `6` | `7.783871` | `0.432864` | `0.33333` | `0.95235` |
| `3` | `12122121221` | $p_B = 7\alpha_3 - 4 = 0.094737505$ | `6` | `8.003269` | `0.429854` | `0.25000` | `0.97438` |
| `4` | `12212121221` | $p_A = 3 - 5\alpha_3 = 0.075187496$ | `6` | `7.684550` | `0.446972` | `0.25000` | `0.97195` |
| `5` | `12212122121` | $p_B = 7\alpha_3 - 4 = 0.094737505$ | `6` | `8.003269` | `0.429854` | `0.25000` | `0.96839` |
| `6` | `21212122121` | $p_A = 3 - 5\alpha_3 = 0.075187496$ | `6` | `7.783871` | `0.432864` | `0.33333` | `0.93442` |
| `7` | `21212212121` | $p_A = 3 - 5\alpha_3 = 0.075187496$ | `6` | `7.822510` | `0.417616` | `0.25000` | `0.93280` |
| `8` | `21212212122` | $p_B = 7\alpha_3 - 4 = 0.094737505$ | `7` | `7.960950` | `0.482611` | `0.33333` | `1.02900` |
| `9` | `21221212122` | $p_A = 3 - 5\alpha_3 = 0.075187496$ | `7` | `7.787589` | `0.481759` | `0.33333` | `1.02833` |
| `10` | `21221212212` | $p_B = 7\alpha_3 - 4 = 0.094737505$ | `7` | `8.070372` | `0.455614` | `0.33333` | `1.02580` |
| `11` | `22121212212` | $p_A = 3 - 5\alpha_3 = 0.075187496$ | `7` | `7.787589` | `0.481759` | `0.33333` | `1.02089` |
| `12` | `22121221212` | $p_B = 7\alpha_3 - 4 = 0.094737505$ | `7` | `7.960950` | `0.482611` | `0.33333` | `1.01941` |
| — | **Exact Sturmian Theory** | **$\sum = 1.000000000000$** | `6`–`7` | **`7.885038`** | **`0.449995`** | **`0.298747`** ($\frac{2+\log_2 3}{12}$) | **`0.986113`** |
| — | **Exact `IID-Carry(a3)`** | **All `2,048` words** | `0`–`11` | **`9.401348`** | **`0.445056`** | **`0.267776`** | **`0.997469`** |

**Sturmian Wildness Inversion `[C]`:** Even at the exact same marginal double-arrow probability $\alpha_3 = \log_2(3/2)$, Sturmian `3x+d` has a **strictly lower** peak Ringel spectral radius $\rho(\Phi) = 7.8850$ than `IID-Carry(a3)` ($\rho = 9.4013$, $Z = +37.92\sigma$), yet a **strictly higher** Tits imaginary-root dimension (`3.585` vs. `3.213` negative modes, $Z = -21.55\sigma$). Forbidding `222` suppresses peak wildness spikes, while forbidding `11` prevents long single-arrow tame segments and pushes more bulk eigenvalues past the Smith–Gabriel wildness threshold $\mu = 2$.

### 3.2 Full `12`-Ensemble 512-Bit Bulk Results & Welch $Z$-Scores vs. `3x+1` (`N_win = 2,000`)

| Ensemble | `A1:lnRho` | `A2:lnM/W` | `A3:TitsN` | `A4:AR4` | `B1:rhoB` | `B2:lnM/W` | `B3:TitsN` | `B4:AR4` | IllSt | `A12` | `max\|Z_A\|` | `max\|Z_B\|` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `3.28802` | `0.65371` | `0.27579` | `1.0957` | `7.88484` | `0.44979` | `0.29979` | `0.9857` | `0` | `0` | — | — |
| `3x-1` | `3.26655` | `0.64301` | `0.27208` | `1.0865` | `7.88544` | `0.44971` | `0.29933` | `0.9858` | `0` | `0` | `1.83` | `0.35` |
| `3x+5` | `3.30629` | `0.65158` | `0.27296` | `1.0993` | `7.88040` | `0.44957` | `0.29854` | `0.9851` | `0` | `0` | `1.37` | `1.21` |
| `3x-5` | `3.25920` | `0.64320` | `0.27296` | `1.0868` | `7.88665` | `0.45107` | `0.30087` | `0.9873` | `0` | `0` | `1.67` | `1.61` |
| `3x+7` | `3.29171` | `0.64760` | `0.27212` | `1.0976` | `7.88675` | `0.45181` | `0.30096` | `0.9888` | `0` | `0` | `1.80` | `2.69` |
| `3x+11` | `3.27037` | `0.64402` | `0.27142` | `1.0899` | `7.88431` | `0.45039` | `0.29937` | `0.9867` | `0` | `0` | `2.15` | `0.83` |
| `5x+1` | `3.28389` | `0.64244` | `0.27271` | `1.0927` | `4.85645` | `0.34130` | `0.29546` | `0.6833` | `2000` | `0` | `1.80` | **`860.04`** |
| `7x+1` | `3.29785` | `0.65193` | `0.27317` | `1.0987` | `10.93870` | `0.55751` | `0.32400` | `1.2116` | `2000` | `0` | `1.30` | **`500.37`** |
| `F_2[t]` | `3.30106` | `0.65763` | `0.27558` | `1.0995` | **`1.00000`** | **`0.00000`** | **`0.00000`** | **`-0.1035`** | `2000` | **`2000`** | `0.62` | **`2625.65`** |
| `SyncVM3(0.25)` | `3.27748` | `0.61476` | `0.25337` | `1.1352` | `8.66164` | `0.45078` | `0.28442` | `0.9919` | `1821` | `0` | **`10.10`** | **`23.41`** |
| `Geom(1/2)` | `3.25525` | `0.63765` | `0.27158` | `1.0824` | `8.56052` | `0.39733` | `0.24575` | `0.9088` | `1991` | `1` | `2.55` | **`34.61`** |
| `IID-Carry(a3)` | `3.27082` | `0.64253` | `0.27046` | `1.0886` | `9.42658` | `0.44513` | `0.26746` | `0.9979` | `1990` | `0` | `2.61` | **`37.92`** |

- **Bulk Audits (`[C]`):** `0 / 12,000` illegal Sturmian words across all six `3x+d` maps; `2,000 / 2,000` exact Dynkin $A_{12}$ collapses on $\mathbb{F}_2[t]$; `3x+1` empirical vs. exact `12`-interval Sturmian theory agrees within `Z = -0.077, -0.373, +1.143, -0.455` (`max |Z| = 1.143`); **`100%` bulk $d$-blindness** across all six `3x+d` sibling maps (`max |Z_A| = 2.146`, `max |Z_B| = 2.690`); massive separation of all six non-`3x+d` controls (`23.41\sigma` to `2,625.65\sigma` on Channel B, plus `-10.10\sigma` on Channel A for lag-1 correlated `SyncVM3(0.25)`).

---

## 4. Instrument 3 (`inst3_cycle_quiver.c`): All-413 Real Primitive Cycle Quiver Coxeter, Tits & Auslander–Reiten Atlas `[C]`

Compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, executed in **`8.38 s`** (`3.1 MB` peak RSS, **`0` errors**).

### 4.1 Exact Self-Audits & Positive Control

- **Canonical Census:** Exactly **`413` primitive cycles** ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$, $\max L = 167$), **`0` negative-$d$ `3x+d` `StratA` cycles**, **`6,017` non-trivial cyclic shifts**.
- **Universal Wildness & Imaginary-Root Support (`[C]`):** `413 / 413` cycles are strictly wild on $\widetilde{Q}_{\mathrm{val}}(\mathbf{v})$, `413 / 413` are strictly wild on $\widetilde{Q}(\mathrm{NVG}(\mathbf{v}))$, and on **`403 / 413`** (`97.6%`) of cycles $q_{\mathrm{NVG}}(\mathbf{v}) < 0$ (certifying $\mathbf{v}$ itself as an imaginary root of $\mathrm{NVG}(\mathbf{v})$).
- **Audit 1 (Full $2L \times 2L$ Matrix Cross-Check on all `253` Cycles with $L \le 12$, both $\widetilde{Q}_{\mathrm{val}}$ & $\widetilde{Q}(\mathrm{NVG})$):** `max_err = 2.40e-14`, **`errs = 0`** (also identifying `4` short cycles possessing an exact tame $|\mu_k(A_{\mathrm{val}})| = 2$ Jordan-2 Coxeter block at $\lambda = +1$).
- **Audit 2 (Exact Cyclic-Rotation Invariance across all `6,017` Non-Trivial Shifts):** **`rot_errs = 0`**, `max_rel_err = 1.64e-14`.
- **Audit 3 (Arrangement Sensitivity & Sorted-Multiset Positive Control vs. $\mathcal{P}(\mathbf{v})$, `N_null = 100`):**
  - `O1:vLnRho = +33.18` (`409` active), `O2:vLnM = -40.30` (`410`), `O3:vTitsN = -31.68` (`411`), `O4:vAR2 = +37.23` (`411`), `O5:vGap = +21.82` (`409`), `O6:nLnRho = +39.50` (`408`), `O7:nLnM = -16.09` (`407`), `O8:nTitsE = -34.37` (`412`).
  - **`8/8` observables strongly arrangement-sensitive**, all `8` with `|Z_pos| >= 16.09`, **`max |Z_pos| = 40.30`**.

### 4.2 Full `128`-Cell Stouffer $Z$-Score Matrices (Bonferroni $\alpha = 0.01$ Threshold $= 3.574$)

#### Permutation Null $\mathcal{P}(\mathbf{v})$ (`0 / 64` Exceedances; `max |Z| = 1.82`; `3x+d ALL StratB max |Z| = 1.11`)

| Stratum ($N$) | `O1:vLnRho` | `O2:vLnM` | `O3:vTitsN` | `O4:vAR2` | `O5:vGap` | `O6:nLnRho` | `O7:nLnM` | `O8:nTitsE` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` (`92`) | `+0.47` | `-0.93` | `-0.69` | `+0.51` | `+0.62` | `+1.49` | `+0.59` | `-0.96` |
| `3x+d (d>0) StratB` (`41`) | `-0.59` | `+0.58` | `+0.16` | `-0.77` | `-0.36` | `-0.65` | `+0.79` | `+0.41` |
| `3x+d (d<0) StratB` (`79`) | `+0.28` | `+0.26` | `+1.03` | `+0.36` | `+0.79` | `-0.21` | `+0.00` | `+1.08` |
| `5x+d (d>0) StratA` (`34`) | `+0.81` | `-0.40` | `-1.71` | `+0.56` | `+1.11` | `+0.77` | `+0.83` | `-1.48` |
| `5x+d (d>0) StratB` (`74`) | `+0.08` | `+0.75` | `+1.27` | `+0.20` | `-0.01` | `-0.15` | `-1.78` | `+1.30` |
| `5x+d (d<0) ALL` (`31`) | `+1.82` | `-0.45` | `+0.38` | `+1.73` | `+1.03` | `+0.93` | `+0.98` | `+0.38` |
| `7x+d (d>0) ALL` (`16`) | `+0.34` | `-0.52` | `-0.70` | `+0.43` | `-0.36` | `+0.55` | `-0.49` | `-0.15` |
| `7x+d (d<0) ALL` (`46`) | `+1.07` | `-1.02` | `+0.03` | `+1.22` | `+0.91` | `+1.48` | `+1.23` | `-1.59` |
| **`3x+d ALL StratB` (`120`)** | **`-0.12`** | **`+0.55`** | **`+0.93`** | **`-0.17`** | **`+0.42`** | **`-0.55`** | **`+0.46`** | **`+1.11`** |

#### Uniform Composition Null $\mathcal{G}(L, S)$ (`0 / 64` Exceedances; `max |Z| = 2.56`; `3x+d ALL StratB max |Z| = 1.98`)

| Stratum ($N$) | `O1:vLnRho` | `O2:vLnM` | `O3:vTitsN` | `O4:vAR2` | `O5:vGap` | `O6:nLnRho` | `O7:nLnM` | `O8:nTitsE` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` (`92`) | `+1.69` | `-1.26` | `-0.74` | `+1.65` | `+1.68` | `+1.69` | `+0.32` | `-0.69` |
| `3x+d (d>0) StratB` (`41`) | `+1.48` | `+0.06` | `-0.15` | `+1.31` | `+1.71` | `-0.26` | `+0.87` | `+1.02` |
| `3x+d (d<0) StratB` (`79`) | `-0.18` | `+0.61` | `+1.18` | `-0.12` | `+0.33` | `-1.29` | `-0.81` | `+1.71` |
| `5x+d (d>0) StratA` (`34`) | `+2.56` | `-0.61` | `-1.75` | `+2.43` | `+1.88` | `+1.68` | `+1.32` | `+0.20` |
| `5x+d (d>0) StratB` (`74`) | `-1.19` | `+1.15` | `+1.41` | `-1.19` | `-0.80` | `-1.21` | `-1.97` | `+0.42` |
| `5x+d (d<0) ALL` (`31`) | `+1.27` | `-0.29` | `+0.17` | `+1.30` | `+0.78` | `+0.82` | `+0.58` | `+0.05` |
| `7x+d (d>0) ALL` (`16`) | `+0.22` | `+0.08` | `-0.23` | `+0.26` | `-0.33` | `+0.21` | `-0.08` | `+0.05` |
| `7x+d (d<0) ALL` (`46`) | `-0.73` | `-0.93` | `+0.28` | `-0.63` | `+0.02` | `+1.44` | `+1.35` | `-2.38` |
| **`3x+d ALL StratB` (`120`)** | **`+0.72`** | **`+0.53`** | **`+0.87`** | **`+0.67`** | **`+1.27`** | **`-1.20`** | **`-0.14`** | **`+1.98`** |

---

## 5. Structural Diagnosis & Elimination Conclusion `[R]`

1. **Exact Finite-Depth Quiver Rigidity (`[P1b]`, `[R]`):** Both $2$-adic Syracuse quivers ($\widetilde{Q}(U(H_k^{(q,d)}))$ and parity-ordered $Q_{\mathrm{DAG}}(U(H_k^{(q,d)}))$) and prime-affine Schreier quivers ($\widetilde{Q}(\mathcal{S}_p^{(q,d)}(4))$ and normalized $Q_{\mathrm{DAG}}(\mathcal{S}_p^{(q,d)}(4))$) are **strictly isomorphic as quivers** across all odd $d$ coprime to $p$. Consequently, no quiver representation invariant—whether Coxeter spectral radius, Coxeter Mahler measure, Tits quadratic form inertia, Auslander–Reiten quiver structure, or Kac $A$-polynomial—can ever distinguish `3x+1` from `3x-1` or `3x+5` at finite $2$-adic or prime-affine depth.
2. **High-Altitude Bulk $d$-Blindness (`[P2]`, `[R]`):** At 512-bit scale, valuation-weighted multi-arrow quivers follow asymptotic i.i.d. $\mathrm{Geom}(1/2)$ universality across all integer maps (`max |Z_A| = 2.15`), while MSB-carry linear quivers $Q(\mathbf{c})$ cleanly separate `3x+d` from carry-free $\mathbb{F}_2[t]$ (exact Dynkin $A_{12}$ finite-type collapse, `-2,625.65\sigma`), `5x+1` (`-860.04\sigma`), `7x+1` (`+500.37\sigma`), `IID-Carry(a3)` (`+37.92\sigma`), `Geom(1/2)` (`-34.61\sigma`), and `SyncVM3(0.25)` (`+23.41\sigma`), yet remain `100%` locked onto the $d$-independent `12`-interval Sturmian wildness law (`0/12,000` illegal words, `max |Z_B| = 2.69`).
3. **Complete Elimination on Real Primitive Cycles (`[P3]`, `[R]`):** On the full `413`-cycle atlas, every real primitive cycle sits deep in the wild representation-type regime (`413/413` strictly wild on both $\widetilde{Q}_{\mathrm{val}}$ and $\widetilde{Q}(\mathrm{NVG})$), yet its exact Coxeter wildness exponent, Mahler entropy, Tits negative inertia, Auslander–Reiten $\tau^2$ growth rate, spectral gap, and Kac–Tits energy of $\mathbf{v}$ itself are statistically indistinguishable from random permutations $\mathcal{P}(\mathbf{v})$ (`0/64`, `max |Z| = 1.82`) and conditioned geometric compositions $\mathcal{G}(L, S)$ (`0/64`, `max |Z| = 2.56`). **Continent `C470` (Quiver Representations, Gabriel ADE, BGP Coxeter Reflection Functors, Auslander–Reiten Translation & Kac–Tits Forms) is definitively eliminated as a Collatz cycle-obstruction mechanism (Elimination Filter Test `497`: `0/128` hits).**
