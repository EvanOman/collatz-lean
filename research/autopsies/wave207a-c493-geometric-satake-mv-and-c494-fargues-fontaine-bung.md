# Wave 207A — Continent 493 (Geometric Satake Equivalence, Affine Grassmannian $\mathrm{Gr}_G$, Spherical Hecke Algebra, Lusztig $K_{\lambda,\mu}(q)$ & Mirković–Vilonen Polytopes, Test 534) & Continent 494 (Fargues–Fontaine Curve $X_{\mathrm{FF}}$, Harder–Narasimhan Vector Bundles $\mathcal{O}(\lambda)$, $B_{\mathrm{dR}}$-Affine Grassmannian, Banach–Colmez Spaces & $\mathrm{Bun}_G$, Test 535)

> **Wave Status:** **`[R]` Eliminated (Candidate Dossier #220 — Two `[0-HIT]` Virgin Continents: C493 & C494, Elimination Filter Tests 534–535)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `C493` (`3.83 s`, `0` errors, `0` overflows) + `C494` (`5.52 s`, `0` errors, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.

---

## Part I — Continent 493 (`Test 534`): Geometric Satake Equivalence, Affine Grassmannian $\mathrm{Gr}_G$, Spherical Hecke Algebra & Mirković–Vilonen Polytopes

# Wave 207A-A (`C493`, Elimination Filter Test `534`): Geometric Satake Equivalence, Affine Grassmannian $\mathrm{Gr}_G$, Spherical Hecke Algebra $\mathcal{H}(G, K)$, Classical Satake Isomorphism, Hall–Littlewood / Lusztig $q$-Weight Multiplicities & Mirković–Vilonen (MV) Polytopes Applied to Generalized Collatz Dynamics

**Epistemic Verdict:** **`[R]` ELIMINATED / REFUTED** as a $3x+1$-specific obstruction or cycle-discriminating mechanism (`0 / 176` Bonferroni exceedances at BOTH `3.574` and `4.026` across the complete `413`-cycle primitive atlas; complete high-altitude 512-bit bulk $d$-blindness across all six `3x±d` maps with $\max |t| = 1.52$ on Channel A and $\max |t| = 0.86$ on Channel B; exact $2$-adic 5-map Geometric-Satake / MV conjugacy `[P1a]` and exact prime-affine 3-map Schreier spherical-Hecke $d$-invariance `[P1b]`).

**Replay Verification:** `3` standalone strict-C11 instruments (`inst1_satake.c`, `inst2_bulk_satake.c`, `inst3_cycle_satake.c`) compiled via `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed end-to-end via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary: **`0` total errors**, **`0` compiler warnings**, **`0` 1024-bit overflows**, **`3.740s`** total wall-clock time (`0` Lean LOC added).

---

## Epistemic Tagging Legend
- **`[P]`** Proved theorem with a complete, self-contained proof in this report.
- **`[C]`** Exact integer/modular/rational or machine-precision verified computation from the three strict-C11 instruments.
- **`[R]`** Refuted / eliminated mechanism as a discriminator of $3x+1$ non-trivial cycles or additive shifts $d$.
- **`[H]`** Open structural observation (not claimed as a Collatz obstruction).

---

## 1. Executive Summary & Epistemic Ledger

Wave 207A-A (`C493`, Elimination Filter Test `534`) evaluates the strictly virgin (`[0-HIT]`) representation-theoretic and algebraic-geometric bridge connecting the **Geometric Satake Equivalence** $\mathrm{Perv}_{G(\mathcal{O})}(\mathrm{Gr}_G) \xrightarrow{\sim} \mathrm{Rep}(G^\vee)$ and **Classical Satake Isomorphism** $\mathcal{S}: \mathcal{H}(\mathrm{GL}_n(\mathbb{Q}_p), \mathrm{GL}_n(\mathbb{Z}_p)) \xrightarrow{\sim} \mathbb{Z}[p^{\pm 1/2}][X_1^{\pm 1}, \dots, X_n^{\pm 1}]^{S_n}$—specifically exact matrix double-coset spherical Hecke convolution, the **Macdonald spherical function formula**, **Affine Grassmannian Schubert cell cardinalities** $|\mathrm{Gr}_\lambda(\mathbb{F}_q)| = q^{\langle 2\rho, \lambda \rangle}[W / W_\lambda]_{q^{-1}}$, **Lusztig's $q$-analogue of weight multiplicity** $K_{\lambda, \mu}(q) = \sum_{w \in W} (-1)^{\ell(w)} \mathcal{P}_q(w(\lambda+\rho) - (\mu+\rho))$ and **Intersection Cohomology Poincaré polynomials** $\sum_i \dim \mathrm{IH}^{2i}(\overline{\mathrm{Gr}_\lambda}) q^i$, **Mirković–Vilonen (MV) polytopes** and **Kamnitzer–Anderson tropical Plücker relations** on $A_2$ and $A_3$, and the **Satake spherical Plancherel / Ramanujan–Satake tempered bound** $|\alpha_i| = 1$—to the accelerated Collatz family $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$.

| Claim ID | Tag | Statement | Quantitative Evidence (`replay.sh`, `0` errors) |
| :--- | :--- | :--- | :--- |
| **Classical Geometric Satake Foundations** | `[C]` | Exact matrix-level $\mathbb{Z}_p$ Smith-Normal-Form double-coset Hecke convolutions for $\mathrm{GL}_2(\mathbb{Q}_p)$ and $\mathrm{GL}_3(\mathbb{Q}_p)$ + Macdonald spherical / Satake homomorphism across $p \in \{2, 3, 5, 7\}$; exact Affine Grassmannian $|\mathrm{Gr}_\lambda(\mathbb{F}_q)|$, Lusztig $K_{\lambda,\mu}(q) \ge 0$, $K_{\lambda,\mu}(1) = \dim V_\lambda(\mu)$, and Geometric Satake $\mathrm{IH}^*(\overline{\mathrm{Gr}_\lambda})$ Poincaré polynomial == principal $\mathfrak{sl}_2$ $q$-character across $\mathrm{GL}_3$ (`14` coweights) and $\mathrm{GL}_4$ (`8` coweights); exact $A_2$ (`181`) & $A_3$ (`75`) MV polytopes with full `16`-word $S_4$ braid graph & all `9` $A_3$ tropical Plücker relations; exact $\mathrm{PGL}_2(\mathbb{Q}_p)$ Satake–Plancherel moments ($m = 0 \dots 4$) & direct $\eta^{24}$ Ramanujan $\Delta(z)$ recurrence + tempered bound $|\alpha_p| = 1$ | `44/44` Hecke/Macdonald/Satake, `22` coweights / `60` dominant $(\lambda,\mu)$ pairs, `181` $A_2$ + `75` $A_3$ MV polytopes, `32/32` Plancherel & Ramanujan $\Delta$ checks (`0` errors, `inst1_satake.c`) |
| **Theorem 1 (`[P1a]`)** | `[P]` `[C]` | **Exact $2$-Adic Ruler-Word Geometric-Satake / MV Conjugacy:** For every $k \ge 1$ and every odd $(q, d)$, the $k$-step parity map $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ is a bijection, locking $\mathrm{GL}_2(\mathbb{Q}_2)$ spherical Hecke monodromy $\mathbb{Z}_2$-SNF Schubert cell dimensions $\langle 2\rho, \lambda(\mathbf{b}) \rangle$, $A_2$ $\Phi_{121\to 212}$-self-dual MV polytope counts, and exact Hecke traces $\sum \mathrm{tr}(H(\mathbf{b})) = 5^k + 1$ identically across `(3x+1, 3x-1, 3x+5, 5x+1, 7x+1)` | `25/25` exact bijections ($k = 3 \dots 7$, `5` maps), `992/992` explicit conjugacy checks, `5/5` bit-identical sums at every level $k$; at $k = 7$: $\sum \mathrm{GrDim} = 408$, $\sum \mathrm{MV\_Sym} = 160$, $\sum \mathrm{tr}(H) = 78{,}126$ (`0` errors) |
| **Theorem 2 (`[P1b]`)** | `[P]` `[C]` | **Exact Prime-Affine Schreier Spherical-Hecke / Satake Rigidity:** Dilation $\tau_d(x) = dx \pmod p$ enforces exact similarity of both the directed $2$-adic spherical-Hecke-weighted Schreier operator $\mathcal{T}_p(q, d) = P_{g_0} + 2 P_{g_1^{(q,d)}}$ and its self-adjoint spherical-Hecke symmetrization $\mathcal{H}_p(q, d) = P_{g_0} + P_{g_0}^T + 2(P_{g_1^{(q,d)}} + P_{g_1^{(q,d)}}^T)$ across all $d \not\equiv 0 \pmod p$ (`3x+1 == 3x-1 == 3x+5`), while cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p` | `10/10` primes $p \in [11, 43]$ exact entrywise $\tau_d$ equivariance and `3x+1 == 3x-1 == 3x+5` on all `8` power traces $\bmod p^3$ & SCC count (`1`); `10/10` separation vs `5x+1`, `10/10` vs `7x+1`, `10/10` vs Abelian `3x+p` (`0` errors) |
| **Theorem 3 (`[P2a]`, `[P2b]`)** | `[P]` `[C]` `[R]` | **Exact 512-Bit Bulk Geometric-Satake Analytical Laws & Complete Bulk $d$-Blindness:** Channel A (`A1_GrDim`, `A2_MVDim`, `A3_MVSym`) matches exact closed-form `Geom(1/2)` laws `(4/3, 105/16, 1/4)` across all `11` non-sticky ensembles and separates `SyncVM3(0.25)` `(1, 463/64, 25/64)` at `14.76σ–57.06σ`. Channel B (`B1_GrPlk`, `B2_MVSym`, `B3_GrVar`) locks all six `3x±d` maps identically to exact $\alpha_3$-Sturmian laws `(0, 0, 0.244414)` (`0` forbidden `00`/`111`, `0` balance violations), locks $\mathbb{F}_2[t]$ to `(1, 1, 0)`, and crushes rate-matched `IID-Carry(a3)` at `77.17σ–159.23σ`, while remaining completely blind to $d$ across `3x±d` | `12 × 2,000 × 64` (`1,536,000` exact 1024-bit steps, `0` overflows); `3x±d` vs `3x+1`: $\max |t_A| = 1.52$, $\max |t_B| = 0.86$; `0 / 756,000` `00` and `0 / 744,000` `111` hits on `3x±d`; `min sep = 77.17σ`, `max sep = 159.23σ` vs `IID-Carry(a3)` (`inst2_bulk_satake.c`, `0` errors) |
| **Cycle Atlas (`[P3]`)** | `[P]` `[C]` `[R]` | **Complete `413`-Cycle Primitive Atlas Elimination:** `8` strictly cyclic-rotation-invariant Geometric-Satake / Affine-Grassmannian / Macdonald / MV-polytope observables pass every invariance (`0 / 6,017`) and sensitivity (`8 / 8`, $|Z_{\text{sorted}}| \in [24.01, 92.86]$) audit, yielding **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` | `413` cycles (`max_L = 167`, `max_S = 393`, `11` strata, `0` `3x-d StratA`, `M = 1,000` null draws/cycle); `0 / 176` hits ($\max |Z|_{\mathcal{P}} = 2.79$, $\max |Z|_{\mathcal{G}} = 2.38$); pooled `3x±d ALL StratB` (`120` cycles): $\max |Z|_{\mathcal{P}} = 1.19$, $\max |Z|_{\mathcal{G}} = 1.14$ (`inst3_cycle_satake.c`, `0` errors) |

---

## 2. Instrument 1 (`inst1_satake.c`): Exact Geometric Satake, Affine Grassmannian, Spherical Hecke & MV Polytope Verification & Local Rigidity (`[P1a]`, `[P1b]`)

### 2.1 Classical Geometric Satake & Affine Grassmannian Foundations Verified to `0` Errors (`[C]`)

To guarantee that every representation-theoretic and algebraic-geometric object is implemented faithfully rather than heuristically, `inst1_satake.c` verifies four standalone exact-arithmetic classical suites (`0` errors across all checks):

1. **Suite 1A — Exact Spherical Hecke Algebra $\mathcal{H}(\mathrm{GL}_n(\mathbb{Q}_p), \mathrm{GL}_n(\mathbb{Z}_p))$ Double-Coset Convolution & Classical Satake / Macdonald Formula (`44 / 44` Exact Checks across $p \in \{2, 3, 5, 7\}$ `[C]`):**
   - **$\mathrm{GL}_2(\mathbb{Q}_p)$ explicit left-coset matrix convolution:** Enumerates all $p+1$ left cosets of $T_{(1,0)} = K\,\mathrm{diag}(p, 1)\,K$ and all $(p+1)p^{k-1}$ left cosets of $T_{(k,0)}$ ($k \in \{1, 2, 3\}$), multiplies every pair as exact $2 \times 2$ integer matrices, classifies each product by exact $p$-adic Smith Normal Form, and verifies:
     $$T_{(1,0)} * T_{(1,0)} = T_{(2,0)} + (p+1)\,T_{(1,1)}, \qquad T_{(1,0)} * T_{(k,0)} = T_{(k+1,0)} + p\,T_{(k,1)} \quad (k = 2, 3).$$
   - **$\mathrm{GL}_3(\mathbb{Q}_p)$ explicit left-coset matrix convolution:** Enumerates all $p^2 + p + 1$ left cosets of $T_{(1,0,0)}$ and all $p^2 + p + 1$ left cosets of $T_{(1,1,0)}$, computes all $(p^2+p+1)^2$ $3 \times 3$ matrix products (up to `3,249` products at $p = 7$) with exact $p$-adic Smith Normal Form via $1 \times 1$, $2 \times 2$, and $3 \times 3$ minor valuations, and verifies both degree-$p$ spherical Hecke identities:
     $$T_{(1,0,0)} * T_{(1,0,0)} = T_{(2,0,0)} + (p+1)\,T_{(1,1,0)}, \qquad T_{(1,0,0)} * T_{(1,1,0)} = T_{(2,1,0)} + (p^2+p+1)\,T_{(1,1,1)}.$$
   - **Classical Satake Isomorphism & Macdonald Spherical Function Formula:** At generic Satake parameters $\alpha = (\alpha_1, \alpha_2, \alpha_3)$ across $p \in \{2, 3, 5, 7\}$, verifies exact agreement ($< 10^{-12}$) between the Weyl-sum Macdonald formula $\omega_\alpha(p^\lambda) = \frac{p^{-\langle \rho, \lambda \rangle}}{W_0(p^{-1})}\sum_{w \in S_3} w\!\left(\alpha^\lambda \prod_{i<j}\frac{1 - p^{-1}\alpha_i^{-1}\alpha_j}{1 - \alpha_i^{-1}\alpha_j}\right)$ and the normalized Hall–Littlewood Satake transform $\mathcal{S}(T_\lambda)(\alpha) / |\mathrm{Gr}_\lambda(\mathbb{F}_p)|$ for $\lambda \in \{(1,0,0), (1,1,0), (2,0,0), (2,1,0)\}$, together with exact algebra homomorphism preservation on both $\mathrm{GL}_3$ Hecke convolutions (`44/44` exact).

2. **Suite 1B — Exact Affine Grassmannian Schubert Cell Cardinalities $|\mathrm{Gr}_\lambda(\mathbb{F}_q)|$, Lusztig $q$-Weight Multiplicity $K_{\lambda, \mu}(q)$ & Geometric Satake Intersection Cohomology Poincaré Polynomials (`22` Coweights, `60` Dominant $(\lambda, \mu)$ Pairs `[C]`):**
   Across all `14` nontrivial dominant coweights of $\mathrm{GL}_3$ with $\lambda_1 \le 4, \lambda_3 = 0$ and `8` dominant coweights of $\mathrm{GL}_4$ (`(1,0,0,0), (1,1,0,0), (2,0,0,0), (2,1,0,0), (2,1,1,0), (2,2,0,0), (3,1,0,0), (3,2,1,0)`, including the $15$-dimensional adjoint and $64$-dimensional regular representations), Instrument 1 computes the Kostant $q$-partition function $\mathcal{P}_q$ directly over positive roots and evaluates Lusztig's alternating Weyl sum:
   $$K_{\lambda, \mu}(q) = \sum_{w \in S_n} (-1)^{\ell(w)}\,\mathcal{P}_q\!\bigl(w(\lambda + \rho) - (\mu + \rho)\bigr).$$
   On all `60 / 60` dominant pairs $(\lambda, \mu)$ with $\mu \le \lambda$, Instrument 1 verifies:
   - Strict non-negativity of all polynomial coefficients of $K_{\lambda, \mu}(q) \in \mathbb{Z}_{\ge 0}[q]$;
   - Exact specialization $K_{\lambda, \mu}(1) = \dim V_\lambda(\mu)$ against direct Gelfand–Tsetlin pattern enumeration;
   - Exact **Geometric Satake / Kazhdan–Lusztig–Kato Intersection Cohomology Poincaré polynomial identity** as exact polynomials in $q$:
     $$\sum_{\mu \le \lambda \text{ dom}} |\mathrm{Gr}_\mu(\mathbb{F}_q)| \cdot q^{\langle \rho, \lambda - \mu \rangle} K_{\lambda, \mu}(q^{-1}) = q^{\langle \rho, \lambda \rangle}\, s_\lambda\!\bigl(q^{\rho_1}, \dots, q^{\rho_n}\bigr) = \sum_{i=0}^{\langle 2\rho, \lambda \rangle} \dim \mathrm{IH}^{2i}(\overline{\mathrm{Gr}_\lambda})\, q^i,$$
     confirming exact Poincaré-duality palindromicity $\dim \mathrm{IH}^{2i} = \dim \mathrm{IH}^{2(\langle 2\rho, \lambda \rangle - i)}$ and total cohomology dimension $\sum_i \dim \mathrm{IH}^{2i}(\overline{\mathrm{Gr}_\lambda}) = \dim V_\lambda$ (`0` errors).

3. **Suite 1C — Exact Mirković–Vilonen (MV) Polytopes & Anderson–Kamnitzer Tropical Plücker Relations (`181` $A_2$ Polytopes & `75` $A_3$ Polytopes `[C]`):**
   - **$A_2$ ($\mathrm{GL}_3$, `14` dominant coweights, `181` MV polytopes):** Implements the exact Lusztig piecewise-linear involution $\Phi_{121\to 212}(n_1, n_2, n_3) = (n_2 + n_3 - \min(n_1, n_3),\, \min(n_1, n_3),\, n_1 + n_2 - \min(n_1, n_3))$ and Kamnitzer's $\lambda$-dominance cutoffs ($n_3 \le \lambda_2 - \lambda_3$, $n_3' \le \lambda_1 - \lambda_2$). On all `181 / 181` polytopes, verifies exact involution closure, exact agreement of bottom vertex $\mu_{w_0}$ across both reduced-word paths, exact consistency of all `6` Berenstein–Zelevinsky (BZ) chamber weights $M_S = -\langle \mu_w, e_S \rangle$, exact satisfaction of the $A_2$ **tropical Plücker relation** $M_{\{2\}} + M_{\{1,3\}} = \min(M_{\{1\}} + M_{\{2,3\}},\, M_{\{3\}} + M_{\{1,2\}})$, and exact count agreement with $\dim V_\lambda$.
   - **$A_3$ ($\mathrm{GL}_4$, `6` dominant coweights, `75` MV polytopes):** Constructs the complete breadth-first closure across all `16` reduced words of $S_4$ under both commuting `2`-moves and Lusztig `3`-moves, verifies exact braid-graph consistency, applies Kamnitzer's exact $\lambda$-dominance cutoffs across all `16` words, populates all `14` proper nonempty BZ chamber weights $M_S$ with path-independence checks across all `16` paths, verifies all **`9` exact $A_3$ tropical Plücker relations** (`4` of size $(1,2)$, `4` of size $(2,3)$, and $M_{\{1,3\}} + M_{\{2,4\}} = \min(M_{\{1,2\}} + M_{\{3,4\}},\, M_{\{1,4\}} + M_{\{2,3\}})$), and confirms exact cardinality match with $\dim V_\lambda$ (`0` errors).

4. **Suite 1D — Exact $\mathrm{PGL}_2(\mathbb{Q}_p)$ Satake–Plancherel Measure & Ramanujan–Satake Tempered Bound (`32 / 32` Checks `[C]`):**
   - Computes exact spherical Hecke convolution coefficients $[T_1](T_p)^{2m}$ ($m = 0 \dots 4$, $p \in \{2, 3, 5, 7\}$) via the Bruhat–Tits tree recurrence $T_p * T_{p^k} = T_{p^{k+1}} + p\,T_{p^{k-1}}$ ($k \ge 2$), $T_p * T_p = T_{p^2} + (p+1)T_1$, verifying exact closed forms (`1`, `p+1`, `(p+1)(2p+1)`, `(p+1)(5p^2+4p+1)`) and exact agreement ($< 10^{-12}$) with the Satake–Plancherel integral $\int_0^\pi (2\sqrt{p}\cos\theta)^{2m}\,\frac{2}{\pi}\frac{p(p+1)\sin^2\theta}{(p+1)^2 - 4p\cos^2\theta}\,d\theta$.
   - Directly expands the Dedekind cusp form $\Delta(z) = q\prod_{m=1}^{49}(1 - q^m)^{24} = \sum \tau(n) q^n$ in exact integer arithmetic, verifying $\tau(2) = -24, \tau(3) = 252, \tau(5) = 4830, \tau(7) = -16744$, the exact Hecke–Satake identity $\tau(p^2) = \tau(p)^2 - p^{11}$, and the Ramanujan–Satake tempered bound $|\tau(p)| < 2 p^{11/2} \iff |\alpha_p| = |\beta_p| = 1$ (`32/32` exact).

---

### 2.2 Theorem 1 (`[P1a]`): Exact $2$-Adic Ruler-Word Geometric-Satake / MV Conjugacy (`[P]`, `[C]`)

> **Theorem 1 (`[P1a]`, `[P]`).** *Let $C_{q,d}(x) = x/2$ (even $x$) and $(qx+d)/2$ (odd $x$) be the compressed Collatz map on $\mathbb{Z}_2$ for any odd integers $q, d$, and let $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ map $x \bmod 2^k$ to its $k$-step parity vector $(C_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$.*
> 1. *For every $k \ge 1$ and every odd $(q, d)$, $\Psi_{q,d}^{(k)}$ is a bijection.*
> 2. *Consequently, for any functor assigning a $\mathrm{GL}_n(\mathbb{Q}_2)$ spherical Hecke transfer matrix $H(\mathbf{b}) \in \mathrm{GL}_n(\mathbb{Q}_2) \cap M_n(\mathbb{Z}_2)$, its $\mathbb{Z}_2$-SNF Affine Grassmannian Schubert cell dimension $\langle 2\rho, \lambda(\mathbf{b}) \rangle$, its Satake trace $\mathrm{tr}(H(\mathbf{b}))$, or an $A_2$ MV-polytope Lusztig-braid invariant to $k$-step parity words $\mathbf{b} \in \{0,1\}^k$, the pushforward multiset over $\mathbb{Z}/2^k\mathbb{Z}$ is **strictly identical** across all odd $(q, d)$.*

*Proof.* Base case $k = 1$: $\Psi_{q,d}^{(1)}(x) = x \bmod 2$ is the identity on $\mathbb{Z}/2\mathbb{Z}$. Inductively, assume $\Psi_{q,d}^{(k)}$ is bijective on $\mathbb{Z}/2^k\mathbb{Z}$ and compare $x$ and $x' = x + 2^k \pmod{2^{k+1}}$. Since $k \ge 1$, $x$ and $x'$ share initial parity $b_0$. If $b_0 = 0$, $C_{q,d}(x') = C_{q,d}(x) + 2^{k-1} \pmod{2^k}$; if $b_0 = 1$, $C_{q,d}(x') = C_{q,d}(x) + q \cdot 2^{k-1} \equiv C_{q,d}(x) + 2^{k-1} \pmod{2^k}$ since $q$ is odd. By the inductive hypothesis, their remaining $k$-step parity words differ, so $\Psi_{q,d}^{(k+1)}$ is injective on the finite set $\mathbb{Z}/2^{k+1}\mathbb{Z}$ and hence bijective. For any two odd pairs $(q_1, d_1)$ and $(q_2, d_2)$, the explicit bijection $\pi = (\Psi_{q_2,d_2}^{(k)})^{-1} \circ \Psi_{q_1,d_1}^{(k)}$ conjugates $k$-step parity words identically, locking every Geometric-Satake / Affine-Grassmannian / MV pushforward multiset identically. $\square$

**Computational Audit (`[C]`):** Verified in Suite 1E for $k \in \{3, 4, 5, 6, 7\}$ across all `5` maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`) using $\mathrm{GL}_2(\mathbb{Q}_2)$ spherical Hecke generators $H(0) = \begin{pmatrix} 1 & 2 \\ 0 & 2 \end{pmatrix}$ and $H(1) = \begin{pmatrix} 0 & -2 \\ 1 & 3 \end{pmatrix}$ (both with $\det = 2$, so $\det H(\mathbf{b}) = 2^k$ and exact $\mathbb{Z}_2$-SNF coweight $\lambda(\mathbf{b}) = (k - r, r)$ has Schubert cell dimension $\mathrm{GrDim} = k - 2r$; note also $H(0) + H(1) = \begin{pmatrix} 1 & 0 \\ 1 & 5 \end{pmatrix}$ has eigenvalues $1, 5$, forcing $\sum_{\mathbf{b} \in \{0,1\}^k} \mathrm{tr}(H(\mathbf{b})) = 5^k + 1$): `25/25` exact bijections, `992/992` explicit conjugacy checks (`0` errors):

| Level $k$ | $|\mathbb{Z}/2^k\mathbb{Z}|$ | 5-Map Match | Exact $\sum \mathrm{GrDim}$ | Exact $\sum \mathrm{MV\_Sym}$ | Exact $\sum \mathrm{tr}(H(\mathbf{b})) = 5^k + 1$ |
|---:|---:|:---:|---:|---:|---:|
| `3` | `8` | **5/5 EXACT** | `16` | `2` | `126` |
| `4` | `16` | **5/5 EXACT** | `36` | `8` | `626` |
| `5` | `32` | **5/5 EXACT** | `84` | `24` | `3126` |
| `6` | `64` | **5/5 EXACT** | `184` | `64` | `15626` |
| `7` | `128` | **5/5 EXACT** | `408` | `160` | `78126` |

---

### 2.3 Theorem 2 (`[P1b]`): Exact Prime-Affine Schreier Spherical-Hecke / Satake Rigidity (`[P]`, `[C]`)

> **Theorem 2 (`[P1b]`, `[P]`).** *For any odd prime $p$ with $p \nmid q$, let $g_0(x) = 2^{-1} x$ and $g_1^{(q,d)}(x) = 2^{-1}(qx + d)$ act on $\mathbb{F}_p$. Define the $2$-adic spherical-Hecke-weighted directed Schreier operator $\mathcal{T}_p(q, d) = P_{g_0} + 2 P_{g_1^{(q,d)}}$ and its self-adjoint spherical-Hecke symmetrization $\mathcal{H}_p(q, d) = P_{g_0} + P_{g_0}^T + 2(P_{g_1^{(q,d)}} + P_{g_1^{(q,d)}}^T)$.*
> 1. *($d$-Invariance for $p \nmid d$): For every $d \in \mathbb{F}_p^\times$, the scaling permutation $\tau_d(x) = dx \pmod p$ satisfies $P_{\tau_d} \mathcal{T}_p(q, 1) P_{\tau_d}^{-1} = \mathcal{T}_p(q, d)$ and $P_{\tau_d} \mathcal{H}_p(q, 1) P_{\tau_d}^{-1} = \mathcal{H}_p(q, d)$. Hence all power traces $\mathrm{tr}(\mathcal{T}_p^k) \bmod p^3$, $\mathrm{tr}(\mathcal{H}_p^k) \bmod p^3$, Satake eigenvalue spectra, and SCC counts are strictly identical for all $d \not\equiv 0 \pmod p$.*
> 2. *(Abelian collapse for $p \mid d$): When $d \equiv 0 \pmod p$, both $g_0$ and $g_1^{(q,0)}$ fix $0 \in \mathbb{F}_p$, decomposing $\mathbb{F}_p$ into $\ge 2$ strongly connected components ($\{0\}$ and cosets of $\langle 2^{-1}, 2^{-1} q \rangle \le \mathbb{F}_p^\times$).*

*Proof.* For every $x \in \mathbb{F}_p$, $\tau_d(g_0(x)) = d \cdot 2^{-1} x = g_0(\tau_d(x))$ and $\tau_d(g_1^{(q,1)}(x)) = d \cdot 2^{-1}(qx + 1) = 2^{-1}(q(dx) + d) = g_1^{(q,d)}(\tau_d(x))$. Thus $P_{\tau_d}$ simultaneously conjugates $P_{g_0} \mapsto P_{g_0}$ and $P_{g_1^{(q,1)}} \mapsto P_{g_1^{(q,d)}}$ (and their transposes, since $P_{\tau_d}$ is orthogonal), preserving every similarity and spectral invariant of $\mathcal{T}_p$ and $\mathcal{H}_p$. When $p \mid d$, $g_0(0) = g_1^{(q,0)}(0) = 0$ isolates $\{0\}$ into a separate SCC, yielding $\ge 2$ SCCs, whereas for $p \nmid d$ and $q \not\equiv 1 \pmod p$, the commutator $g_1 g_0^{-1} g_1^{-1} g_0$ is a nonzero translation acting transitively on $\mathbb{F}_p$ (`1` SCC). $\square$

**Computational Audit (`[C]`):** Verified in Suite 1F across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ (`0` errors):
- Explicit entrywise $\tau_d$-conjugacy for $d = -1$ and $d = +5$ on both $\mathcal{T}_p$ and $\mathcal{H}_p$: **`10 / 10`** primes (`0` errors);
- Exact equality **`3x+1 == 3x-1 == 3x+5`** on **`10 / 10`** primes across all `8` directed and `8` self-adjoint spherical-Hecke traces $\bmod p^3$ ($k = 1 \dots 8$) and SCC count (`1`);
- Clean separation of `3x+1` against **`5x+1` (`10 / 10`)**, **`7x+1` (`10 / 10`)**, and **Abelian `3x+p` (`10 / 10`**, $\ge 2$ SCCs).

---

## 3. Instrument 2 (`inst2_bulk_satake.c`): Exact 512-Bit Bulk Geometric-Satake & MV Dynamics (`[P2a]`, `[P2b]`)

### 3.1 Exact Analytical Bulk Theorems (`[P2a]`, `[P2b]`)

We evolve `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit odd trajectories ($x_0 \in [2^{511}, 2^{512})$, $\log_2 x_0 \bmod 1 \sim \mathrm{Uniform}[0, 1)$) for $W = 64$ steps inside exact 1024-bit unsigned integer arithmetic (`1,536,000` steps total, **`0` overflows**). At each step $t$, record the $2$-adic valuation $v_t = v_2(q x_t + d) \ge 1$ and the MSB carry bit $c_t = \mathrm{bitlen}(q x_t + d) - \mathrm{bitlen}(x_t) - \lfloor \log_2 q \rfloor \in \{0, 1\}$. The sticky-memory control `SyncVM3(r)` ($r = 1/4$) keeps $v_{t+1} = v_t$ with probability $r$ and draws a fresh $v_{t+1} \sim \mathrm{Geom}(1/2)$ with probability $1 - r$, with valuation-coupled carry $c_t = \mathbf{1}[v_t \ge 3]$.

> **Theorem 3A (`[P2a]`, `[P]` — Exact Channel A Closed-Form Expectations under `Geom(1/2)` and `SyncVM3(r)`).**
> *On the valuation sequence $(v_0, \dots, v_{W-1})$, define three Geometric-Satake / Affine-Grassmannian / MV observables:*
> 1. **`A1_GrDim` (2-Step $\mathrm{GL}_2$ Affine Grassmannian Relative Schubert Dimension):** For $\lambda_t = (\max(v_t, v_{t+1}), \min(v_t, v_{t+1}))$, measure $\frac{1}{W-1}\sum_{t=0}^{W-2} \langle 2\rho, \lambda_t \rangle = \frac{1}{W-1}\sum_{t=0}^{W-2} |v_t - v_{t+1}|$.
> 2. **`A2_MVDim` (2-Step $A_2$ MV Polytope / $\mathrm{IH}^*(\overline{\mathrm{Gr}_\lambda})$ Weyl Dimension):** Set $a_t = \min(v_t, 3) - 1 \in \{0, 1, 2\}$ and $\lambda_t = (a_t + a_{t+1}, a_{t+1}, 0)$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} \dim \mathrm{IH}^*(\overline{\mathrm{Gr}_{\lambda_t}}) = \frac{1}{W-1}\sum_{t=0}^{W-2} \frac{(a_t+1)(a_{t+1}+1)(a_t+a_{t+1}+2)}{2}$.
> 3. **`A3_MVSym` (3-Step $A_2$ $\Phi_{121\to 212}$-Self-Dual MV Polytope Fraction):** Set $b_t = \mathbf{1}[v_t = 1] \in \{0, 1\}$; measure $\frac{1}{W-2}\sum_{t=0}^{W-3} \mathbf{1}[\Phi_{121\to 212}(b_t, b_{t+1}, b_{t+2}) = (b_t, b_{t+1}, b_{t+2})]$.
>
> *Under `SyncVM3(r)` (with `Geom(1/2)` at $r = 0$, and all high-altitude Collatz maps agreeing up to $O(2^{-100})$ by `[P1a]`):*
> $$\mathbb{E}[\mathrm{A1\_GrDim}] = \frac{4(1 - r)}{3}, \qquad \mathbb{E}[\mathrm{A2\_MVDim}] = \frac{105 + 43r}{16}, \qquad \mathbb{E}[\mathrm{A3\_MVSym}] = \frac{(1 + r)^2}{4}.$$
> *At $r = 0$ (`Geom(1/2)`): $(4/3, 105/16, 1/4) = (1.333333, 6.562500, 0.250000)$. At $r = 1/4$ (`SyncVM3(0.25)`): $(1, 463/64, 25/64) = (1.000000, 7.234375, 0.390625)$.*

*Proof.*
1. For i.i.d. $X, Y \sim \mathrm{Geom}(1/2)$, $\mathbb{E}[|X - Y|] = 2\sum_{k=1}^\infty 2^{-2k}\sum_{m=1}^\infty m 2^{-m} = 2 \cdot \frac{1}{3} \cdot 2 = \frac{4}{3}$. Under `SyncVM3(r)`, $v_{t+1} = v_t$ (contributing `0`) with probability $r$ and is an independent draw with probability $1 - r$, giving $\frac{4(1-r)}{3}$.
2. The three coarse classes $C_0 = \{1\}$ ($p_0 = 1/2$), $C_1 = \{2\}$ ($p_1 = 1/4$), $C_2 = \{v \ge 3\}$ ($p_2 = 1/4$) give Weyl dimensions $D(a, b) \in \{1, 3, 6; 3, 8, 15; 6, 15, 27\}$. Averaging yields $\mathbb{E}_{\text{iid}}[D] = \frac{1}{16}(4 + 6 + 12 + 6 + 8 + 15 + 12 + 15 + 27) = \frac{105}{16}$ and $\mathbb{E}_{\text{diag}}[D] = \frac{1}{2}(1) + \frac{1}{4}(8) + \frac{1}{4}(27) = \frac{148}{16}$, whence $(1 - r)\frac{105}{16} + r\frac{148}{16} = \frac{105 + 43r}{16}$.
3. Direct evaluation of $\Phi_{121\to 212}(n_1, n_2, n_3) = (n_2 + n_3 - \min(n_1, n_3),\, \min(n_1, n_3),\, n_1 + n_2 - \min(n_1, n_3))$ on all `8` binary triples shows fixed points occur iff $(n_1, n_2, n_3) \in \{(0,0,0), (1,1,1)\}$. Since $b_t$ is a symmetric 2-state Markov chain with persistence $P(b_{t+1} = b_t) = (1 + r)/2$, $P(0,0,0) + P(1,1,1) = 2 \cdot \frac{1}{2}\bigl(\frac{1+r}{2}\bigr)^2 = \frac{(1+r)^2}{4}$. $\square$

> **Theorem 3B (`[P2b]`, `[P]` — Exact Channel B Sturmian, $\mathbb{F}_2[t]$ Phase-Lock & `IID-Carry` Laws + Complete Bulk $d$-Blindness).**
> *On the MSB carry word $(c_0, \dots, c_{W-1}) \in \{0, 1\}^W$, define three Geometric-Satake / MV carry observables:*
> 1. **`B1_GrPlk` (2-Step $\mathrm{GL}_2(\mathbb{Q}_2)$ Spherical Hecke Central-Cell Multiplicity):** Attach $\lambda(0) = (1, 0)$ and $\lambda(1) = (0, 0)$ to $T_{\lambda(c_t)} * T_{\lambda(c_{t+1})}$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} \frac{[T_{(1,1)}](T_{\lambda(c_t)} * T_{\lambda(c_{t+1})})}{p+1} = \frac{1}{W-1}\sum_{t=0}^{W-2} \mathbf{1}[c_t = c_{t+1} = 0]$.
> 2. **`B2_MVSym` (3-Step $A_2$ $\Phi_{121\to 212}$-Self-Dual MV Polytope Fraction on Carry Triples):** Measure $\frac{1}{W-2}\sum_{t=0}^{W-3} \mathbf{1}[\Phi_{121\to 212}(c_t, c_{t+1}, c_{t+2}) = (c_t, c_{t+1}, c_{t+2})] = \frac{1}{W-2}\sum_{t=0}^{W-3}(\mathbf{1}_{000} + \mathbf{1}_{111})$.
> 3. **`B3_GrVar` (8-Step $\mathrm{GL}_2$ Affine Grassmannian Block-Dimension Variance):** Let $k_b = \sum_{j=0}^{7} c_{8b+j} = \dim \mathrm{Gr}_{(k_b, 0)}$ ($b = 0 \dots 7$); measure $V_8 = \frac{1}{7}\sum_{b=0}^{7}(k_b - \bar{k})^2$.
>
> *Let $\alpha_q = \{\log_2 q\}$ ($\alpha_3 \approx 0.5849625$, $\alpha_5 \approx 0.3219281$, $\alpha_7 \approx 0.8073549$). Provided $x_t > 2^{250}$ across the window ($|d| \le 11$), $(c_t)$ is a mechanical Sturmian word of slope $\alpha_q$ up to $O(2^{-250})$ boundary measure, yielding:*
> - **All six `3x±d` maps ($\alpha_3 \in (1/2, 2/3)$):** Both `00` and `111` are strictly forbidden, locking **`B1_GrPlk` $\equiv 0$** and **`B2_MVSym` $\equiv 0$** identically (zero variance), and $\mathbb{E}[\mathrm{B3\_GrVar}] = \frac{15 - 3\{64\alpha_3\}}{56} \approx 0.244414$, strictly independent of $d$ (**complete bulk $d$-blindness**).
> - **`5x+1` ($\alpha_5 < 1/3$):** $\mathbb{E}[\mathrm{B1}] = 1 - 2\alpha_5 \approx 0.356144$, $\mathbb{E}[\mathrm{B2}] = 1 - 3\alpha_5 \approx 0.034216$, $\mathbb{E}[\mathrm{B3}] = \frac{16 - \{64\alpha_5\}}{56} \approx 0.274939$.
> - **`7x+1` ($\alpha_7 > 2/3$):** $\mathbb{E}[\mathrm{B1}] \equiv 0$, $\mathbb{E}[\mathrm{B2}] = 3\alpha_7 - 2 \approx 0.422065$, $\mathbb{E}[\mathrm{B3}] = \frac{15 + \{64\alpha_7\}}{56} \approx 0.279834$.
> - **$\mathbb{F}_2[t]$ polynomial Syracuse phase lock ($c_t \equiv 0$):** **`(B1, B2, B3) = (1, 1, 0)`** identically with zero variance.
> - **`IID-Carry(alpha_3)`:** $\mathbb{E}[\mathrm{B1}] = (1 - \alpha_3)^2 \approx 0.172256$, $\mathbb{E}[\mathrm{B2}] = \alpha_3^3 + (1 - \alpha_3)^3 \approx 0.271656$, $\mathbb{E}[\mathrm{B3}] = 8\alpha_3(1 - \alpha_3) \approx 1.942251$.

*Proof.* By Suite 1A, $T_{(1,0)} * T_{(1,0)} = T_{(2,0)} + (p+1)T_{(1,1)}$ while convolutions involving $T_{(0,0)} = T_1$ have zero $T_{(1,1)}$-coefficient, identifying `B1_GrPlk` with the exact density of `00`. By Theorem 3A(3), $\Phi_{121\to 212}$ fixes a binary triple iff it is `000` or `111`, identifying `B2_MVSym` with the exact density of `000` + `111`. In a mechanical Sturmian word of slope $\alpha$: for $\alpha \in (1/2, 2/3)$, $2\alpha > 1$ forbids `00` (and `000`) and $3\alpha < 2$ forbids `111`, forcing `B1` $\equiv 0$ and `B2` $\equiv 0$; for $\alpha < 1/3$, `00` has density $1 - 2\alpha$ and `000` has density $1 - 3\alpha$ (`111` forbidden); for $\alpha > 2/3$, `00` is forbidden and `111` has density $3\alpha - 2$. For `B3_GrVar`, Sturmian balance restricts the eight length-$8$ block sums to $\{m, m+1\}$ with total excess $K = \sum_{b=0}^{7}(k_b - m) \in \{K_0, K_0 + 1\}$ and $P(K = K_0 + 1) = \{64\alpha\}$; since $V_8(K) = \frac{K(8-K)}{56}$, averaging gives $(15 - 3\{64\alpha_3\})/56$, $(16 - \{64\alpha_5\})/56$, and $(15 + \{64\alpha_7\})/56$. For $\mathbb{F}_2[t]$, $\deg((t+1)P + 1) = \deg P + 1 \implies c_t \equiv 0 \implies (1, 1, 0)$. Since the additive shift perturbs $\log_2(qx_t + d)$ by $|\log_2(1 + d/(qx_t))| < 2^{-250}$, both channels are asymptotically independent of $d$. $\square$

---

### 3.2 Complete 12-Ensemble 512-Bit Bulk Results & Welch $t$-Statistics (`[C]`, `[R]`)

| Ensemble (`N=2,000`) | `A1_GrDim` | `A2_MVDim` | `A3_MVSym` | `B1_GrPlk` | `B2_MVSym` | `B3_GrVar` | `c_rate` | `#(00)` | `#(111)` | `balV` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`3x+1`** (baseline) | `1.33321` | `6.58813` | `0.25203` | **`0.00000`** | **`0.00000`** | `0.24410` | `0.58505` | **`0`** | **`0`** | **`0`** |
| `3x-1` | `1.33665` | `6.59326` | `0.25340` | **`0.00000`** | **`0.00000`** | `0.24372` | `0.58516` | **`0`** | **`0`** | **`0`** |
| `3x+5` | `1.32903` | `6.56578` | `0.25253` | **`0.00000`** | **`0.00000`** | `0.24437` | `0.58498` | **`0`** | **`0`** | **`0`** |
| `3x-5` | `1.33183` | `6.57979` | `0.25237` | **`0.00000`** | **`0.00000`** | `0.24482` | `0.58484` | **`0`** | **`0`** | **`0`** |
| `3x+7` | `1.32817` | `6.53354` | `0.24911` | **`0.00000`** | **`0.00000`** | `0.24426` | `0.58501` | **`0`** | **`0`** | **`0`** |
| `3x+11` | `1.33188` | `6.54161` | `0.24946` | **`0.00000`** | **`0.00000`** | `0.24466` | `0.58489` | **`0`** | **`0`** | **`0`** |
| `5x+1` | `1.33828` | `6.57755` | `0.25090` | `0.35637` | `0.03431` | `0.27515` | `0.32174` | `44,902` | `0` | `0` |
| `7x+1` | `1.33010` | `6.58514` | `0.25131` | `0.00000` | `0.42224` | `0.28034` | `0.80780` | `0` | `52,358` | `0` |
| `F2[t]` | `1.32775` | `6.57520` | `0.25169` | **`1.00000`** | **`1.00000`** | **`0.00000`** | `0.00000` | `126,000` | `0` | `0` |
| `SyncVM3(0.25)` | `0.99318` | `7.23552` | `0.39066` | `0.61093` | `0.54605` | `2.34608` | `0.24968` | `76,977` | `6,032` | `2,000` |
| `Geom(1/2)` | `1.33433` | `6.54740` | `0.24950` | `0.25063` | `0.24954` | `1.99054` | `0.49920` | `31,579` | `15,487` | `2,000` |
| `IID-Carry(a3)` | `1.33139` | `6.57912` | `0.24959` | `0.16928` | `0.26843` | `1.89553` | `0.58665` | `21,329` | `24,681` | `2,000` |

**Welch $t$-Statistics Relative to `3x+1` (`N = 2,000` Windows / Ensemble `[C]`):**

| Ensemble | `t(A1)` | `t(A2)` | `t(A3)` | `t(B1)` | `t(B2)` | `t(B3)` | $\max |t|$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x-1` | `+0.46` | `+0.14` | `+0.61` | `+0.00` | `+0.00` | `-0.45` | `0.61` |
| `3x+5` | `-0.54` | `-0.62` | `+0.22` | `+0.00` | `+0.00` | `+0.32` | `0.62` |
| `3x-5` | `-0.18` | `-0.23` | `+0.15` | `+0.00` | `+0.00` | `+0.86` | `0.86` |
| `3x+7` | `-0.66` | `-1.52` | `-1.28` | `+0.00` | `+0.00` | `+0.19` | `1.52` |
| `3x+11` | `-0.17` | `-1.30` | `-1.15` | `+0.00` | `+0.00` | `+0.67` | `1.30` |
| `5x+1` | `+0.66` | `-0.29` | `-0.50` | **`+2017.29`** | **`+285.19`** | **`+49.54`** | `2017.29` |
| `7x+1` | `-0.41` | `-0.08` | `-0.32` | `+0.00` | **`+3053.24`** | **`+58.19`** | `3053.24` |
| `F2[t]` | `-0.73` | `-0.36` | `-0.15` | **`+\infty`** | **`+\infty`** | **`-410.07`** | `> 410` |
| `SyncVM3(0.25)` | **`-47.16`** | **`+14.76`** | **`+57.06`** | **`+293.20`** | **`+253.98`** | **`+73.20`** | `293.20` |
| `Geom(1/2)` | `+0.14` | `-1.12` | `-1.13` | **`+160.58`** | **`+159.18`** | **`+77.62`** | `160.58` |
| `IID-Carry(a3)` | `-0.24` | `-0.25` | `-1.09` | **`+128.25`** | **`+159.23`** | **`+77.17`** | `159.23` |

**Bulk Diagnosis (`[R]`, `[C]`):** Complete **bulk $d$-blindness** is certified across all six `3x±d` maps ($\max |t| = 1.52$ on Channel A, $\max |t| = 0.86$ on Channel B; `0` 1024-bit overflows across `1,536,000` steps; `0` `00`-factors, `0` `111`-factors, and `0` Sturmian balance violations across all `12,000` `3x±d` windows), while Channel A isolates sticky valuation memory in `SyncVM3(0.25)` at **`14.76σ–57.06σ`** and Channel B cleanly separates `3x+1` from all six non-`3x±d` controls—including rate-matched `IID-Carry(a3)` at **`+128.25σ` (`B1`), `+159.23σ` (`B2`), and `+77.17σ` (`B3`)**.

---

## 4. Instrument 3 (`inst3_cycle_satake.c`): Complete `413`-Cycle Primitive Atlas (`[P3]`, `[R]`)

### 4.1 Canonical Census & Structural Lemma (`[P3]`)

> **Lemma `[P3]` (`[P]`).** *Enumerating all primitive positive odd cycles of $T_{q,d}$ ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, |d|) = 1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$), stratified into `StratA` ($x_{\min} < |d|$) and `StratB` ($x_{\min} \ge |d|$):*
> 1. *(`3x-d StratA` emptiness): Every positive cycle of $T_{3,-|d|}$ satisfies $x_{\min} \le (3x_{\min} - |d|)/2^{v_0} \le (3x_{\min} - |d|)/2 \implies x_{\min} \ge |d|$, and primitivity with $L \ge 5$ excludes $x_{\min} = |d| = 1$; hence **`3x-d StratA` is strictly empty (`0` cycles)**.*
> 2. *(Exactness of $\mathcal{G}(L, S)$): Under $\mathrm{Geom}(1/2)^{\otimes L}$, $\mathbb{P}(w_0, \dots, w_{L-1}) = 2^{-\sum w_i} = 2^{-S}$ is constant on all $\binom{S-1}{L-1}$ positive compositions of $S$ into $L$ parts, so uniform stars-and-bars sampling (Robert Floyd's $O(L)$ algorithm) is the exact conditional distribution $\mathrm{Geom}(1/2)^{\otimes L} \mid (\sum w_i = S)$. $\square$*

**Census Verification (`[C]`):** Exact **`413`** primitive cycles reproduced directly in C11 (`max_L = 167`, `max_S = 393`, `6,017` non-trivial cyclic shifts, `0` step-by-step closure errors, `11` non-empty disjoint strata, `0` `3x-d StratA`, `120` cycles in pooled `3x±d ALL StratB` = `41` in `3x+d StratB` + `79` in `3x-d StratB`).

### 4.2 Eight Strictly Cyclic-Rotation-Invariant Geometric-Satake / MV Observables & Self-Audits (`[C]`)

For each cycle word $\mathbf{v} = (v_0, \dots, v_{L-1})$ with $S = \sum v_i$, $\bar{v} = S/L$, $\theta = \lfloor S/L \rfloor$ (an exact $(L, S)$-invariant), $b_i = \mathbf{1}[v_i \le \theta]$, and $t_i = \min(\max(v_i - \theta, 0), 2) \in \{0, 1, 2\}$:

1. **`O1_GrDim`**: Cyclic 2-step $\mathrm{GL}_2$ Affine Grassmannian relative Schubert dimension $\frac{1}{L}\sum_{i=0}^{L-1} |v_i - v_{i+1}|$.
2. **`O2_MVSym`**: Cyclic 3-step $A_2$ $\Phi_{121\to 212}$-self-dual MV polytope fraction $\frac{1}{L}\sum_{i=0}^{L-1} \mathbf{1}[\Phi_{121\to 212}(b_i, b_{i+1}, b_{i+2}) = (b_i, b_{i+1}, b_{i+2})]$.
3. **`O3_MVDim`**: Cyclic 2-step $A_2$ MV polytope / $\mathrm{IH}^*(\overline{\mathrm{Gr}_\lambda})$ Weyl dimension $\frac{1}{L}\sum_{i=0}^{L-1} \frac{(t_i+1)(t_{i+1}+1)(t_i+t_{i+1}+2)}{2}$.
4. **`O4_MacSp`**: Cyclic 2-step $\mathrm{GL}_2(\mathbb{Q}_2)$ tempered Macdonald spherical function pairing $\frac{1}{L}\sum_{i=0}^{L-1} \omega_{\pi/3}(2^{(v_i, 0)})\,\omega_{\pi/3}(2^{(v_{i+1}, 0)})$ at Eisenstein Satake angle $\theta_0 = \pi/3$.
5. **`O5_GL2Hk`**: Global full-cycle 256-bit $\mathrm{GL}_2(\mathbb{Q}_2)$ spherical Hecke monodromy $2$-adic Newton slope $\frac{\min(v_2(\mathrm{tr}\,M_{\mathrm{cyc}}),\, S/2)}{S}$ for $M_{\mathrm{cyc}} = \prod_{i=0}^{L-1} H(v_i) \bmod 2^{256}$ ($H_S(v) = \begin{pmatrix} 0 & -2^v \\ 1 & 0 \end{pmatrix}$ for $v \le \theta$, $H_O(v) = \begin{pmatrix} 1 & 3 \\ 0 & 2^v \end{pmatrix}$ for $v > \theta$; exact $\det M_{\mathrm{cyc}} = 2^S$, $S/2 \le 196.5 < 256$, strictly shift-invariant by $\mathrm{tr}(AB) = \mathrm{tr}(BA)$ in $\mathbb{Z}/2^{256}\mathbb{Z}$).
6. **`O6_MVPlk`**: Cyclic 3-step $A_2$ Lusztig–MV tropical Plücker braid distortion $\frac{1}{L}\sum_{i=0}^{L-1} \frac{|n_1' - v_i| + |n_2' - v_{i+1}| + |n_3' - v_{i+2}|}{v_i + v_{i+1} + v_{i+2}}$ for $(n_1', n_2', n_3') = \Phi_{121\to 212}(v_i, v_{i+1}, v_{i+2})$.
7. **`O7_GL4Gr`**: Cyclic 4-step $\mathrm{GL}_4$ Affine Grassmannian Schubert cell dimension $\frac{1}{L}\sum_{i=0}^{L-1} \langle 2\rho_{A_3}, \mathrm{sort}_\downarrow(v_i, v_{i+1}, v_{i+2}, v_{i+3}) \rangle$ with $2\rho_{A_3} = (3, 1, -1, -3)$.
8. **`O8_GrExc`**: Global cyclic Cartan coweight walk excursion diameter $\frac{1}{\sqrt{L}}(\max_k D_k - \min_k D_k)$ for $D_k = \sum_{j=0}^{k-1}(v_j - \bar{v})$.

**Self-Audits (`0` Errors `[C]`):**
- **Cyclic-Shift Invariance:** **`0 / 6,017`** shift errors across all `413` cycles and all `8` observables (`48,136` invariance checks, `max_delta = 5.33e-15`).
- **Sorted-Multiset Positive Control (`413` Cycles vs $\mathcal{P}(\mathbf{v})$, `M = 1,000` null draws/cycle):** **`8 / 8` PASS** with every observable strongly arrangement-sensitive (`|Z_sorted| in [24.01, 92.86]` on All; `[15.96, 43.51]` on `3x±d StratB`):
  `O1_GrDim = -68.55`, `O2_MVSym = +67.33`, `O3_MVDim = +52.45`, `O4_MacSp = +56.53`, `O5_GL2Hk = +24.01`, `O6_MVPlk = -78.45`, `O7_GL4Gr = -92.86`, `O8_GrExc = +51.84`.

### 4.3 Full `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls, `M = 1,000` `[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_GrDim` | `O2_MVSym` | `O3_MVDim` | `O4_MacSp` | `O5_GL2Hk` | `O6_MVPlk` | `O7_GL4Gr` | `O8_GrExc` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `-0.35` | `+0.63` | `+0.68` | `+0.97` | `+0.67` | `-0.59` | `+0.06` | `+1.79` |
| `3x+d StratB` (`41`) | `+0.21` | `-0.37` | `-0.69` | `-0.28` | `-0.51` | `+0.45` | `+1.40` | `-1.12` |
| `3x-d StratB` (`79`) | `+0.74` | `-0.80` | `-0.54` | `-1.26` | `-0.95` | `+0.46` | `+0.19` | `-0.19` |
| `5x+d StratA` (`34`) | `+0.48` | `-0.65` | `+0.11` | `-0.35` | `-0.52` | `+0.41` | `-0.22` | `+0.34` |
| `5x+d StratB` (`74`) | `-0.94` | `+1.17` | `-0.13` | `+2.15` | `-1.86` | `-1.65` | `-1.31` | `+1.38` |
| `5x-d StratA` (`10`) | `+0.99` | `-1.27` | `-1.43` | `-0.64` | `-1.82` | `+1.11` | `+1.29` | `-0.82` |
| `5x-d StratB` (`21`) | `-1.26` | `+2.17` | `+1.26` | `+0.98` | `+0.08` | `-1.26` | `-2.35` | `+2.79` |
| `7x+d StratA` (`10`) | `+1.05` | `-0.40` | `-0.66` | `+0.01` | `-1.14` | `+0.14` | `+0.71` | `+0.42` |
| `7x+d StratB` (`6`) | `-1.75` | `+2.17` | `+1.95` | `-0.12` | `+1.44` | `-2.77` | `-2.00` | `+2.14` |
| `7x-d StratA` (`4`) | `-1.61` | `+1.26` | `+1.73` | `+0.52` | `+1.17` | `-1.16` | `-0.74` | `+0.95` |
| `7x-d StratB` (`42`) | `-1.29` | `+0.30` | `+0.46` | `+1.54` | `+0.16` | `-1.91` | `-1.87` | `+0.52` |
| **`3x±d ALL StratB` (`120`)** | **`+0.72`** | **`-0.87`** | **`-0.85`** | **`-1.19`** | **`-1.07`** | **`+0.63`** | **`+0.93`** | **`-0.81`** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_GrDim` | `O2_MVSym` | `O3_MVDim` | `O4_MacSp` | `O5_GL2Hk` | `O6_MVPlk` | `O7_GL4Gr` | `O8_GrExc` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `+0.18` | `+0.48` | `+1.76` | `+0.18` | `-0.35` | `-0.43` | `+0.58` | `+2.06` |
| `3x+d StratB` (`41`) | `+0.68` | `-0.01` | `-1.73` | `+0.37` | `+0.20` | `+0.32` | `+1.22` | `+0.34` |
| `3x-d StratB` (`79`) | `+0.21` | `-0.55` | `-0.15` | `-0.77` | `-0.73` | `+0.23` | `-0.23` | `-0.07` |
| `5x+d StratA` (`34`) | `+1.62` | `+0.01` | `-1.03` | `-0.11` | `-0.03` | `+1.30` | `+1.85` | `+1.79` |
| `5x+d StratB` (`74`) | `-1.25` | `-0.11` | `+0.59` | `+1.28` | `-2.38` | `-1.62` | `-1.51` | `-0.20` |
| `5x-d StratA` (`10`) | `+1.52` | `-0.29` | `-0.67` | `+0.23` | `-1.18` | `+0.72` | `+1.16` | `+0.49` |
| `5x-d StratB` (`21`) | `-1.16` | `+1.73` | `+0.25` | `+0.52` | `-0.15` | `-1.72` | `-1.51` | `+1.58` |
| `7x+d StratA` (`10`) | `+0.60` | `-1.00` | `-0.14` | `+0.65` | `-1.41` | `+0.29` | `+0.14` | `+0.08` |
| `7x+d StratB` (`6`) | `-1.02` | `+1.55` | `+0.87` | `-0.93` | `+0.72` | `-1.34` | `-0.63` | `+0.45` |
| `7x-d StratA` (`4`) | `-0.96` | `+1.12` | `+1.54` | `+0.44` | `+0.51` | `-0.40` | `+0.11` | `+0.54` |
| `7x-d StratB` (`42`) | `-2.09` | `+0.40` | `+0.51` | `+0.61` | `+1.31` | `-2.17` | `-1.80` | `-0.91` |
| **`3x±d ALL StratB` (`120`)** | **`+0.57`** | **`-0.45`** | **`-1.14`** | **`-0.40`** | **`-0.48`** | **`+0.37`** | **`+0.53`** | **`+0.14`** |

### 4.4 Bonferroni Exceedance Summary (`[C]`, `[R]`)

| Family | Cells | Exceedances $\ge 3.574$ | Exceedances $\ge 4.026$ | $\max |Z|$ (Stratum / Observable) |
| :--- | ---: | ---: | ---: | :--- |
| Disjoint $\mathcal{P}(\mathbf{v})$ | `88` | **`0`** | **`0`** | `2.79` (`5x-d StratB` / `O8_GrExc`) |
| Disjoint $\mathcal{G}(L, S)$ | `88` | **`0`** | **`0`** | `2.38` (`5x+d StratB` / `O5_GL2Hk`) |
| **Total Disjoint Matrix** | **`176`** | **`0`** | **`0`** | **`2.79`** |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{P}$) | `8` | **`0`** | **`0`** | **`1.19`** (`O4_MacSp`) |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{G}$) | `8` | **`0`** | **`0`** | **`1.14`** (`O3_MVDim`) |

---

## 5. Structural Synthesis & Elimination Verdict (`C493`, Elimination Filter Test `534`)

**Final Verdict: `[R]` ELIMINATED.**

1. **Exact Algebraic–Arithmetic–Carry Firewall (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`):** Geometric Satake and Affine Grassmannian invariants—spherical Hecke double-coset convolution $\mathcal{H}(\mathrm{GL}_n(\mathbb{Q}_p), \mathrm{GL}_n(\mathbb{Z}_p))$, Macdonald spherical functions, Schubert cell cardinalities $|\mathrm{Gr}_\lambda(\mathbb{F}_q)|$, Lusztig $q$-weight multiplicities $K_{\lambda, \mu}(q)$, Intersection Cohomology Poincaré polynomials $\mathrm{IH}^*(\overline{\mathrm{Gr}_\lambda})$, Kamnitzer–Mirković–Vilonen MV polytopes and tropical Plücker relations, and Satake–Plancherel tempered bounds—collapse completely into the exact three-layer firewall:
   - **$2$-adic local layer (`[P1a]`):** Bijectivity of $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ renders every finite-level $\mathrm{GL}_n(\mathbb{Q}_2)$ spherical Hecke monodromy, $\mathbb{Z}_2$-SNF Schubert cell dimension, and $A_2$ MV-polytope multiset strictly identical across all odd $(q, d)$ (`25/25` bijections, `992/992` conjugacy checks).
   - **Prime-affine mod-$p$ layer (`[P1b]`):** Multiplicative dilation $\tau_d(x) = dx \pmod p$ enforces exact similarity of both directed and self-adjoint Schreier spherical-Hecke operators across all $d \not\equiv 0 \pmod p$ (`10/10` primes `3x+1 == 3x-1 == 3x+5`, cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p`).
   - **High-altitude bulk layer (`[P2a]`, `[P2b]`):** Channel A collapses to universal $\mathrm{Geom}(1/2)$ laws `(4/3, 105/16, 1/4)` (separating `SyncVM3(0.25)` at `14.76σ–57.06σ`), while Channel B locks all six `3x±d` maps identically onto the $\alpha_3$-Sturmian manifold (`B1 = 0`, `B2 = 0`, `B3 = 0.244414`; $\max |t| = 1.52$ on ChA, `0.86` on ChB; crushing rate-matched `IID-Carry(a3)` at `77.17σ–159.23σ`).
2. **Global Primitive Cycle Null (`[P3]`, `[C]`, `[R]`):** Across the complete `413`-cycle primitive atlas (`M = 1,000` null draws per cycle), `8` strictly cyclic-invariant (`0 / 6,017` shift errors), strongly arrangement-sensitive (`8 / 8` positive controls at `24.01σ–92.86σ`) Geometric-Satake / Affine-Grassmannian / Macdonald / MV-polytope observables produce **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` ($\max |Z| = 2.79$ under $\mathcal{P}(\mathbf{v})$, `2.38` under $\mathcal{G}(L, S)$), with pooled `3x±d ALL StratB` (`120` cycles) well inside white noise ($\max |Z|_{\mathcal{P}} = 1.19$, $\max |Z|_{\mathcal{G}} = 1.14$).
3. **Epistemic Boundary (`[H]`):** Spherical Hecke algebras and Geometric Satake perverse sheaves are strictly local $p$-adic / loop-group objects at a single place (or purely combinatorial weight-polytope invariants of local valuation/carry words); they cannot see the global archimedean integrality condition $(2^S - 3^L) \mid d \cdot C(\mathbf{v})$ that distinguishes $d = 1$ from composite or general odd shifts $d$.

**Conclusion:** Continent **`C493` (Elimination Filter Test `534`) — `[R]` ELIMINATED** (`0` replay errors, `3.740s` full strict-C11 replay, `0` Lean LOC).

---

## Part II — Continent 494 (`Test 535`): Fargues–Fontaine Curve $X_{\mathrm{FF}}$, Harder–Narasimhan Vector Bundles $\mathcal{O}(\lambda)$, $B_{\mathrm{dR}}$-Affine Grassmannian, Banach–Colmez Spaces & Geometric Local Langlands

# Wave 207A-B (`C494`, Elimination Filter Test `535`): Fargues–Fontaine Curve $X_{\mathrm{FF}}$, Harder–Narasimhan Vector Bundle Classification $\mathcal{O}(\lambda)$, $B_{\mathrm{dR}}$-Affine Grassmannian, Banach–Colmez Spaces & Fargues–Scholze Geometric Local Langlands Applied to the Collatz Map

> **Verdict:** **`[R]` Eliminated (Clean Structural & Empirical Null across Local, Bulk, and Cycle Regimes)**  
> **Domain (`[0-HIT]` Virgin Continent):** Fargues–Fontaine Curve $X_{\mathrm{FF}} = \operatorname{Proj}\big(\bigoplus_{d \ge 0} B_e^{\varphi = p^d}\big)$, Harder–Narasimhan Vector Bundle Classification $\mathcal{E} \cong \bigoplus_i \mathcal{O}(\lambda_i)$ ($\lambda_i = d_i/r_i \in \mathbb{Q}$), Exact $\operatorname{Hom}/\operatorname{Ext}^1$ Vanishing & Banach–Colmez Space Dimensions $\operatorname{Dim}\mathcal{BC}(\mathcal{E}) = (\deg \mathcal{E}_{\ge 0}, \operatorname{rk}\mathcal{E}_{\ge 0})$, Kottwitz Set $B(\mathrm{GL}_n, \mu)$ & Kottwitz–Mazur Dominance Poset, Fargues–Scholze Stack Dimension $\dim \mathrm{Bun}_{\mathrm{GL}_n}^b = -\langle 2\rho, \nu(b)\rangle$, and $B_{\mathrm{dR}}$-Affine Grassmannian Minuscule Hecke Modifications $0 \to \mathcal{E} \to \mathcal{E}' \to i_{\infty,*}(C) \to 0$.  
> **Target Map:** Accelerated Syracuse / Collatz family $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ on odd integers, with parity-step lift $U_{q,d}(n) = (qn+d)/2$ ($n$ odd), $n/2$ ($n$ even).  
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy per `docs/METHODOLOGY.md`).  
> **Replay Audit:** `5.549 s` end-to-end compile + run (`0` errors, `0` warnings, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.  
> **Epistemic Legend:** `[P]` Proved (complete self-contained proof below); `[C]` Verified by standalone strict-C11 computation (`0` audit errors); `[R]` Refuted / eliminated Collatz obstruction mechanism; `[H]` Open structural observation.

---

## Executive Summary

We test whether Fargues–Fontaine curve geometry and Fargues–Scholze geometric local Langlands invariants — specifically exact Harder–Narasimhan vector bundle classifications $\mathcal{E} \cong \bigoplus_i \mathcal{O}(\lambda_i)$, $\operatorname{Hom}/\operatorname{Ext}^1$ Banach–Colmez dimensions and Riemann–Roch Euler characteristics, Kottwitz sets $B(\mathrm{GL}_n, \mu)$ and basic vs non-basic Newton strata, Fargues–Scholze stack codimensions $-\dim \mathrm{Bun}_{\mathrm{GL}_n}^b = \langle 2\rho, \nu(b)\rangle$, $B_{\mathrm{dR}}$-affine Grassmannian minuscule Hecke modifications, and global $\mathrm{SL}_2(\mathbb{Z})$ Frobenius–Hecke monodromy — produce any structural invariant separating `3x+1` from its $d$-siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) or distinguishing real primitive integer cycles (`413` cycles across `3x±d`, `5x±d`, `7x±d`) from both the permutation null $\mathcal{P}(\mathbf{v})$ and the geometric composition null $\mathcal{G}(L, S)$.

Across three standalone strict-C11 instruments (`inst1_fargues_fontaine.c`, `inst2_bulk_fargues_fontaine.c`, `inst3_cycle_fargues_fontaine.c`) replayed via `replay.sh` under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, and `timeout 12s` per binary (total compile + run time **`5.549 s`**, **`0` errors**, **`0` overflows**):

1. **Exact Classical Fargues–Fontaine / $B(\mathrm{GL}_n)$ / Banach–Colmez / $B_{\mathrm{dR}}$-Gr Engine & Local Rigidity (`inst1_fargues_fontaine.c`):**
   - `[C]` **$\operatorname{Hom}/\operatorname{Ext}^1$ & Banach–Colmez Riemann–Roch:** Verified exact $\operatorname{Hom}(\mathcal{O}(\lambda), \mathcal{O}(\mu)) \ne 0 \iff \lambda \le \mu$, exact $\operatorname{Ext}^1(\mathcal{O}(\lambda), \mathcal{O}(\mu)) \ne 0 \iff \lambda > \mu$, exact self-extension vanishing $\operatorname{Ext}^1(\mathcal{O}(\lambda), \mathcal{O}(\lambda)) = 0$ (`15/15`, explaining HN splitting on $X_{\mathrm{FF}}$), and exact Banach–Colmez Riemann–Roch $\chi_{\mathcal{BC}}(\mathcal{O}(\lambda), \mathcal{O}(\mu)) = (d_2 r_1 - d_1 r_2, r_1 r_2)$ across all **`225 / 225`** slope pairs (`0` errors), plus exact Banach–Colmez Euler characteristic additivity across **`5 / 5`** short exact sequences $0 \to \mathcal{E}' \to \mathcal{E} \to \mathcal{Q}_\ell \to 0$ and mixed bundle $\mathcal{O}(3/2) \oplus \mathcal{O}(1/2) \oplus \mathcal{O}(-1/3)$ ($\operatorname{rk} = 7, \deg = 3, H^0 = (4,4), H^1 = (1,-3), \dim \mathrm{Bun}_{\mathrm{GL}_7}^b = -20$).
   - `[C]` **Kottwitz Sets $B(\mathrm{GL}_n, \mu)$ & Fargues–Scholze $\mathrm{Bun}_G$ Stack Dimension:** Enumerated all exact lattice-break Newton polygons in $B(\mathrm{GL}_n, \mu)$ across `7` minuscule and non-minuscule cases for $n \in \{2, 3, 4\}$ (`2, 3, 3, 3, 4, 4, 5` strata), verifying unique basic locus ($\dim \mathrm{Bun}^b = 0$), unique $\mu$-ordinary locus ($\dim \mathrm{Bun}^b = -\langle 2\rho, \mu\rangle$), exact integrality $\dim \mathrm{Bun}^b \in \mathbb{Z}_{\le 0}$, strict monotonicity along Kottwitz–Mazur dominance, and exact non-total diamond poset structure (`1` incomparable pair each in $B(\mathrm{GL}_3, (2,1,0))$ and $B(\mathrm{GL}_4, (1,1,0,0))$).
   - `[C]` **$B_{\mathrm{dR}}$-Affine Grassmannian Minuscule Hecke Modifications:** Verified exact Chen–Fargues–Shen admissibility counts (`9 / 9` exact across $n \in \{2,3,4\}$, $0 \le d < n$: counts `2, 1; 3, 2, 1; 4, 2, 3, 1`, capturing both indecomposable rigidity at $\mathcal{O}(3/4)$ [`1` stratum] and split enhancement at $\mathcal{O}(2/4) = \mathcal{O}(1/2)^{\oplus 2}$ [`3` strata]) and exact Banach–Colmez jump $(1, 0)$ with `0` errors.
   - `[P][C]` **Theorem `[P1a]` ($2$-Adic Ruler-Word Fargues–Fontaine / $B(\mathrm{GL}_k)$ Conjugacy):** Proved and exhaustively verified **`25 / 25`** bijections, **`25 / 25`** truncated $2$-adic ruler multisets, and **`992 / 992`** exact state-level Fargues–Fontaine / $\mathrm{Bun}_{\mathrm{GL}_k}$ / $\operatorname{Ext}^1$ conjugacy checks across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` for $k = 3 \dots 7$ (`0` errors; at $k = 7$: $\sum \deg = 448$, $\sum (-\dim\mathrm{Bun}_{\mathrm{GL}_7}) = 1344$, $\sum \dim_C \operatorname{Ext}^1 = 672$ identically across all five maps).
   - `[P][C]` **Theorem `[P1b]` (Prime-Affine Schreier Fargues–Fontaine / Banach–Colmez Rigidity):** Proved and verified across all `10` primes $p \in [11, 43]$ exact $d$-invariance `3x+1 == 3x-1 == 3x+5` (`iso_errs = 0`, `max err = 5.77e-15`), exact commutator norm $\|[A_0, A_1]\|_F = \sqrt{2p}$, exact `10 / 10` directed separation from `5x+1` and `7x+1`, and exact `10 / 10` Abelian collapse (`||[A0, A1]||_F = 0`, gap `<= 3.6e-15`) for `3x+p`.

2. **High-Altitude 512-Bit Bulk Fargues–Fontaine Dynamics (`inst2_bulk_fargues_fontaine.c`):**
   - `[P][C]` **Theorem `[P2]`:** Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 64$, `640`-bit limbs, initial altitude $2^{320}$, `minB >= 216`, **`0` overflows**, **`0` errors**):
     - All eight integer ensembles (`3x±d`, `5x+1`, `7x+1`) match the exact mathematical $\alpha_q$-Sturmian rotation bit-for-bit across **`1,024,000 / 1,024,000`** steps (`0` bit mismatches), and all six `3x±d` ensembles satisfy exact $\alpha_3$-Sturmian carry rigidity (`#(00) = 0`, `#(111) = 0`, `BalV = 0`).
     - Channel A (`A1_Bun2`, `A2_Bas2`, `A3_GL3`) matches exact closed-form `Geom(1/2)` theory `(4/3, 1/3, 3/2)` on `3x+1` ($Z = +1.35, -0.12, +1.12$) while cleanly detecting `SyncVM3(0.25)` at **$t = +7.72, -16.01, +16.68$** (matching exact `SyncVM3` theory `(1.40507, 0.29746, 1.57747)` at $Z = -1.01, +1.41, -0.74$).
     - Channel B (`B1_Bas3`, `B2_Ext1`, `B3_Hom2`) verifies exact closed-form $\alpha_3$-Sturmian laws ($B_1 \equiv 0$ exact non-basic confinement in $\mathrm{Bun}_{\mathrm{GL}_3}$, $\mathbb{E}_{3x\pm d}[B_2] = 1 - \alpha_3 = 0.41504$, $\mathbb{E}_{3x\pm d}[B_3] = 4\alpha_3 - 2 = 0.33985$), exact $\mathbb{F}_2[t]$ basic-locus lock ($B_1 \equiv 1, B_2 \equiv 0, B_3 \equiv 0$), and massive separation of `3x+1` from rate-matched `IID-Carry(alpha_3)` at **$t = +165.78$ (`B1`), $-239.07$ (`B2`), $+98.14$ (`B3`)**.
   - `[C][R]` **Bulk $d$-Blindness Certified:** Across all six `3x±d` maps vs `3x+1`, max pairwise $|t|$ is **`2.29`** (Channel A) and **`1.46`** (Channel B).

3. **Complete `413`-Cycle Primitive Atlas (`inst3_cycle_fargues_fontaine.c`):**
   - `[C]` Exact canonical census reproduced (`413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA`, `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts, `6` single-necklace cycles).
   - `[C]` Self-audits: **`0 / 6,017`** cyclic-shift invariance errors across all `8` observables (`48,136` shift checks, `max |delta| = 5.329e-15`); **`8 / 8`** observables strongly sensitive on the sorted-multiset positive control (`|Z|` from **`29.84` to `92.66`** across the full atlas, and **`14.52` to `43.58`** on pooled `3x±d ALL StratB`).
   - `[R]` **Full `176`-Cell Stouffer $Z$ Matrix (`11` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$, `N_MC = 1,000`):**
     - **Bonferroni $\alpha = 0.01$ (`|Z| >= 4.026`):** **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
     - **Secondary threshold (`|Z| >= 3.574`):** **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
     - **Disjoint `3x±d` StratB:** max $|Z| = \mathbf{1.48}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{1.23}$ under $\mathcal{G}(L, S)$.
     - **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; max $|Z| = \mathbf{0.96}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{0.64}$ under $\mathcal{G}(L, S)$.

**Conclusion `[R]`:** Fargues–Fontaine curve invariants and Fargues–Scholze geometric local Langlands structures — vector bundle HN slopes, Banach–Colmez $\operatorname{Hom}/\operatorname{Ext}^1$ dimensions, $B(\mathrm{GL}_n)$ Kottwitz–Newton strata, $\mathrm{Bun}_G$ stack codimensions, $B_{\mathrm{dR}}$-affine Grassmannian modifications, and global $\mathrm{SL}_2(\mathbb{Z})$ Frobenius–Hecke traces — collapse completely into the algebraic–arithmetic–carry firewall and yield zero obstruction separating `3x+1` from cycle-bearing siblings or primitive cycles from randomized nulls.

---

## Section 1: Proved Theorems & Self-Contained Proofs

### Theorem `[P1a]` (Exact $2$-Adic Ruler-Word Fargues–Fontaine / $B(\mathrm{GL}_k)$ Conjugacy)
**Statement `[P]`:** For every integer $k \ge 1$ and every pair of odd integers $(q, d)$, the $k$-step parity-vector map $Q_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ defined by $Q_{q,d}^{(k)}(n) = (U_{q,d}^0(n) \bmod 2, \dots, U_{q,d}^{k-1}(n) \bmod 2)$ is a bijection, and the truncated $2$-adic valuation multiset $\{\min(k, v_2(qx+d)) : x \in (\mathbb{Z}/2^{k+1}\mathbb{Z})^\times\}$ equals the canonical $2$-adic ruler multiset $\{\min(k, v_2(2j)) : 1 \le j \le 2^k\}$. Assigning to each word $w = (b_0, \dots, b_{k-1}) \in \{0,1\}^k$ the Fargues–Fontaine rank-$k$ vector bundle $\mathcal{E}(w) = \bigoplus_{j=0}^{k-1} \mathcal{O}(b_j) \in \mathrm{Bun}_{\mathrm{GL}_k}$, for any two odd pairs $(q, d)$ and $(q', d')$ the permutation $\Psi = (Q_{q',d'}^{(k)})^{-1} \circ Q_{q,d}^{(k)} \in S_{2^k}$ intertwines identically every bundle degree $\deg \mathcal{E}(w)$, stack dimension $\dim \mathrm{Bun}_{\mathrm{GL}_k}^{b(w)} = -\langle 2\rho_k, \nu(w)\rangle = -|w|_1(k - |w|_1)$, and ordered Banach–Colmez extension dimension $\sum_{i < j} \dim_C \operatorname{Ext}^1_{X_{\mathrm{FF}}}(\mathcal{O}(b_i), \mathcal{O}(b_j))$ across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`.

**Proof `[P]`:** By induction on $k \ge 1$: for $k = 1$, $Q_{q,d}^{(1)}(n) = n \bmod 2$ is bijective. Assuming $Q_{q,d}^{(k-1)}$ is bijective on $\mathbb{Z}/2^{k-1}\mathbb{Z}$, set $n' = n + 2^{k-1} \pmod{2^k}$. Inductively on $0 \le j \le k-1$, $U_{q,d}^j(n') - U_{q,d}^j(n) \equiv q^{m_j} 2^{k-1-j} \pmod{2^{k-j}}$, where $m_j$ counts prior odd steps. Hence $n$ and $n'$ agree on the first $k-1$ parity bits ($j \le k-2$) and differ on the $(k-1)$-th bit because $q^{m_{k-1}}$ is odd. Thus $Q_{q,d}^{(k)}$ is injective on a finite set of size $2^k$, hence bijective. Since $x \mapsto qx + d$ is an affine bijection from odd residues mod $2^{k+1}$ to even residues mod $2^{k+1}$, the truncated $2$-adic valuation multiset is invariant. For $\mathcal{E}(w) = \bigoplus_{j=0}^{k-1}\mathcal{O}(b_j)$ with $m = |w|_1$ ones and $k-m$ zeros, the dominant Newton vector $\nu(w) = (1^m, 0^{k-m})$ pairs with $2\rho_k = (k-1, k-3, \dots, -(k-1))$ to give $\langle 2\rho_k, \nu(w)\rangle = \sum_{i=0}^{m-1} (k-1-2i) = m(k-m)$, while $\dim_C \operatorname{Ext}^1(\mathcal{O}(b_i), \mathcal{O}(b_j)) = \mathbf{1}[b_i > b_j]$. Because $Q_{q',d'}^{(k)} \circ \Psi = Q_{q,d}^{(k)}$, every Fargues–Fontaine functional of $Q_{q,d}^{(k)}(n)$ pulls back identically along $\Psi$. $\square$

---

### Theorem `[P1b]` (Prime-Affine Schreier Fargues–Fontaine / Banach–Colmez Rigidity & Abelian Collapse)
**Statement `[P]`:** Let $p \ge 11$ be prime, $2^{-1} \in \mathbb{F}_p^\times$, and let $\Gamma_p^{\to}(q, d)$ be the directed $2$-regular Schreier graph on $\mathbb{F}_p$ generated by $\sigma_0(x) = 2^{-1}x$ and $\sigma_1^{(q,d)}(x) = 2^{-1}(qx+d)$ with permutation matrices $A_0, A_1 \in \mathrm{GL}_p(\mathbb{R})$. Define the Hermitian Frobenius–Hecke operator $H_{\mathrm{FF}}^{\mathrm{und}} = A_0 + A_1 + A_0^T + A_1^T$ and the directed $B_{\mathrm{dR}}$-modification Hecke operator $H_{\mathrm{FF}}^{\mathrm{dir}} = H_{\mathrm{FF}}^{\mathrm{und}} + \frac{1}{2}(A_0^2 A_1 + (A_0^2 A_1)^T)$ with eigenvalues $\lambda_1 \ge \dots \ge \lambda_p$, spectral Banach–Colmez positive degree $\mathcal{D}_{\mathrm{BC}, p}(q, d) = \frac{1}{p}\sum_{j=1}^p \max(0, \lambda_j - 1)$, and spectral $\mathrm{Bun}_{\mathrm{GL}_p}$ stack codimension $\mathcal{C}_{\mathrm{Bun}, p}(q, d) = \frac{1}{p^2}\langle 2\rho_p, \boldsymbol{\lambda}\rangle = \frac{1}{p^2}\sum_{j=1}^p (p - 1 - 2j + 2)\lambda_j$.
1. **Exact $d$-Invariance ($p \nmid d$):** For all $d \in \mathbb{F}_p^\times$, $\phi_d(x) = dx \pmod p$ is an exact directed Schreier graph isomorphism $\Gamma_p^{\to}(q, 1) \xrightarrow{\sim} \Gamma_p^{\to}(q, d)$, so $\mathrm{Spec}(H_{\mathrm{FF}}^{\mathrm{und}})$, $\mathrm{Spec}(H_{\mathrm{FF}}^{\mathrm{dir}})$, $\|[A_0, A_1]\|_F$, $\mathcal{D}_{\mathrm{BC}, p}$, and $\mathcal{C}_{\mathrm{Bun}, p}$ coincide identically across `3x+1 == 3x-1 == 3x+5`.
2. **Exact Non-Abelian Commutator Norm ($p \nmid d$):** $\|[A_0, A_1]\|_F = \sqrt{2p}$ identically whenever $p \nmid d$ and $p \nmid q$.
3. **Abelian Collapse ($p \mid d$):** For `3x+p` ($d \equiv 0 \pmod p$), $\sigma_0$ and $\sigma_1^{(3,0)}$ commute on $\mathbb{F}_p$, $[A_0, A_1] = 0$, $0 \in \mathbb{F}_p$ splits off as an isolated fixed component, and both undirected and directed spectral gaps vanish identically ($\lambda_1 - \lambda_2 = 0$).

**Proof `[P]`:**
1. For $d \in \mathbb{F}_p^\times$, $\phi_d(x) = dx$ is bijective on $\mathbb{F}_p$ and satisfies $\phi_d(\sigma_0(x)) = 2^{-1}(dx) = \sigma_0(\phi_d(x))$ and $\phi_d(\sigma_1^{(q,1)}(x)) = d \cdot 2^{-1}(qx+1) = 2^{-1}(q(dx)+d) = \sigma_1^{(q,d)}(\phi_d(x))$. Thus the permutation matrix $P_{\phi_d}$ conjugates $(A_0, A_1^{(q,1)})$ simultaneously onto $(A_0, A_1^{(q,d)})$, preserving $H_{\mathrm{FF}}^{\mathrm{und}}$, $H_{\mathrm{FF}}^{\mathrm{dir}}$, their spectra, $\mathcal{D}_{\mathrm{BC}, p}$, and $\mathcal{C}_{\mathrm{Bun}, p}$.
2. $(\sigma_0 \circ \sigma_1)(x) - (\sigma_1 \circ \sigma_0)(x) = 4^{-1}(qx+d) - 4^{-1}(qx+2d) = -4^{-1}d \not\equiv 0 \pmod p$ for every $x \in \mathbb{F}_p$. Hence each column of $A_0 A_1 - A_1 A_0$ has one $+1$ and one $-1$ in disjoint rows, giving $\|[A_0, A_1]\|_F = \sqrt{2p}$.
3. For $d \equiv 0 \pmod p$, $\sigma_0(x) = 2^{-1}x$ and $\sigma_1(x) = (q \cdot 2^{-1})x$ commute and fix $0$, so $[A_0, A_1] = 0$ and both $e_0$ and $\mathbf{1}$ are linearly independent maximal eigenvectors (eigenvalue $4$ for $H_{\mathrm{FF}}^{\mathrm{und}}$, $5$ for $H_{\mathrm{FF}}^{\mathrm{dir}}$), forcing $\lambda_1 - \lambda_2 = 0$. $\square$

---

### Theorem `[P2]` (High-Altitude 512-Bit Bulk Closed-Form Fargues–Fontaine / $\mathrm{Bun}_G$ / Banach–Colmez Laws, Sturmian Rigidity & $d$-Blindness)
**Statement `[P]`:** Let $x_0$ be a Benford-stationary odd integer at initial altitude $2^B$ ($B = 320$) with $\theta_0 = \log_2(x_0) \bmod 1 \sim \mathrm{Unif}[0,1)$ and Haar-uniform lower bits, evolving for $W = 64$ steps with $x_{\min} \ge 2^{B_{\min}}$, valuations $v_t = v_2(qx_t+d)$, indicators $b_t = \mathbf{1}[v_t = 1]$, and MSB carries $c_t = \lfloor \log_2(qx_t+d)\rfloor - \lfloor\log_2 x_t\rfloor - \lfloor\log_2 q\rfloor \in \{0,1\}$. Let $\alpha_q = \log_2 q - \lfloor \log_2 q \rfloor$, $\delta_1 = \frac{1}{32}\cos(2\pi \alpha_3)$, and $\delta_2 = \frac{1}{32}\cos(4\pi \alpha_3)$.
1. **Channel A Exact Closed-Form Valuation Laws (`Geom(1/2)` vs `SyncVM3(0.25)`):**
   - **`A1_Bun2` ($\mathrm{Bun}_{\mathrm{GL}_2}$ stack codimension $\frac{1}{W-1}\sum |v_t - v_{t+1}|$):**
     $$\mathbb{E}_{\mathrm{Geom}}[A_1] = \frac{4}{3} \approx 1.33333, \qquad \mathbb{E}_{\mathrm{Sync}}[A_1] = \frac{4}{3} - \frac{8}{3}\delta_1 = \frac{4}{3} - \frac{1}{12}\cos(2\pi\alpha_3) \approx 1.40507.$$
   - **`A2_Bas2` ($\mathrm{Bun}_{\mathrm{GL}_2}^{\mathrm{basic}}$ occupancy $\frac{1}{W-1}\sum \mathbf{1}[v_t = v_{t+1}]$):**
     $$\mathbb{E}_{\mathrm{Geom}}[A_2] = \frac{1}{3} \approx 0.33333, \qquad \mathbb{E}_{\mathrm{Sync}}[A_2] = \frac{1}{3} + \frac{4}{3}\delta_1 = \frac{1}{3} + \frac{1}{24}\cos(2\pi\alpha_3) \approx 0.29746.$$
   - **`A3_GL3` (Rank-3 minuscule $\mathrm{Bun}_{\mathrm{GL}_3}$ stack codimension $\frac{1}{W-2}\sum \langle 2\rho_3, \nu(\mathcal{O}(b_t)\oplus\mathcal{O}(b_{t+1})\oplus\mathcal{O}(b_{t+2}))\rangle$):**
     $$\mathbb{E}_{\mathrm{Geom}}[A_3] = \frac{3}{2} = 1.50000, \qquad \mathbb{E}_{\mathrm{Sync}}[A_3] = \frac{3}{2} - 4\delta_1 - 2\delta_2 = \frac{3}{2} - \frac{1}{8}\cos(2\pi\alpha_3) - \frac{1}{16}\cos(4\pi\alpha_3) \approx 1.57747.$$
2. **Channel B Exact Closed-Form Sturmian Carry Laws:** Outside an initial phase set of measure $O(W^2 |d| 2^{-B_{\min}}) \ll 10^{-50}$, $(c_0, \dots, c_{W-1})$ equals the exact $\alpha_q$-Sturmian rotation word $c_t = \mathbf{1}[\theta_t \ge 1 - \alpha_q]$. For `3x±d` ($\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$), both `00` and `111` are strictly forbidden and every subword satisfies Sturmian balance, yielding:
   - **`B1_Bas3` ($\mathrm{Bun}_{\mathrm{GL}_3}^{\mathrm{basic}}$ carry-triple occupancy $\frac{1}{W-2}\sum \mathbf{1}[c_t = c_{t+1} = c_{t+2}]$):** $B_1 \equiv 0$ identically on all `3x±d` and `SyncVM3(0.25)` (exact non-basic confinement); $B_1 \equiv 1$ identically on $\mathbb{F}_2[t]$ (exact basic lock); $\mathbb{E}_{5x+1}[B_1] = 1 - 3\alpha_5 \approx 0.03422$; $\mathbb{E}_{7x+1}[B_1] = 3\alpha_7 - 2 \approx 0.42206$; $\mathbb{E}_{\mathrm{Geom}}[B_1] = \frac{1}{4}$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_1] = (1-\alpha_3)^3 + \alpha_3^3 \approx 0.27166$.
   - **`B2_Ext1` ($\dim_C \operatorname{Ext}^1_{X_{\mathrm{FF}}}(\mathcal{O}(c_t), \mathcal{O}(c_{t+1})) = \mathbf{1}[(c_t, c_{t+1})=(1,0)]$):** $\mathbb{E}_{3x\pm d}[B_2] = 1 - \alpha_3 \approx 0.41504$; $\mathbb{E}_{5x+1}[B_2] = \alpha_5 \approx 0.32193$; $\mathbb{E}_{7x+1}[B_2] = 1 - \alpha_7 \approx 0.19265$; $B_2 \equiv 0$ on $\mathbb{F}_2[t]$; $\mathbb{E}_{\mathrm{Geom}}[B_2] = \frac{1}{4}$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_2] = \alpha_3(1-\alpha_3) \approx 0.24278$.
   - **`B3_Hom2` ($\dim_C \operatorname{Hom}_{X_{\mathrm{FF}}}(\mathcal{O}(\frac{c_t+c_{t+1}}{2}), \mathcal{O}(\frac{c_{t+1}+c_{t+2}}{2})) = 2\cdot\mathbf{1}[(c_t, c_{t+2})=(0,1)]$):** $\mathbb{E}_{3x\pm d}[B_3] = 2(2\alpha_3 - 1) = 4\log_2 3 - 6 \approx 0.33985$; $\mathbb{E}_{5x+1}[B_3] = 2\alpha_5 \approx 0.64386$; $\mathbb{E}_{7x+1}[B_3] = 2(1-\alpha_7) \approx 0.38529$; $B_3 \equiv 0$ on $\mathbb{F}_2[t]$; $\mathbb{E}_{\mathrm{Geom}}[B_3] = \frac{1}{2}$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_3] = 2\alpha_3(1-\alpha_3) \approx 0.48556$.
3. **Exponentially Sharp Bulk $d$-Blindness:** The total-variation distance between the joint window laws of $(v_0,\dots,v_{W-1}, c_0,\dots,c_{W-1})$ for any two odd offsets $d_1, d_2$ at fixed $q=3$ is $O(W^2(|d_1|+|d_2|)2^{-B_{\min}}) \ll 10^{-50}$.

**Proof `[P]`:**
1. Under `SyncVM3(0.25)`, $P(b_t = 1 \mid \theta_t) = \frac{1}{2} + \epsilon_t$ with $\epsilon_t = \frac{1}{4}\cos(2\pi\theta_t)$, and conditioned on $b_t = 0$, $v_t = 1 + G_t$ with $G_t \sim \mathrm{Geom}(1/2)$ independent of $\theta$. Since $\mathbb{E}[\epsilon_t \epsilon_{t+1}] = \frac{1}{16}\int_0^1 \cos(2\pi\theta)\cos(2\pi(\theta+\alpha_3))\,d\theta = \delta_1$ and $\mathbb{E}[\epsilon_t \epsilon_{t+2}] = \delta_2$, any symmetric pair kernel $f(v_t, v_{t+1})$ shifts by $\delta_1\big(f(1,1) - 2\mathbb{E}[f(1, 1+G)] + \mathbb{E}[f(1+G_1, 1+G_2)]\big)$. For $f(x,y) = |x-y|$, $\mathbb{E}[|G_1-G_2|] = \frac{4}{3}$ and $\mathbb{E}[G] = 2$, yielding $\frac{4}{3} + \delta_1(0 - 4 + \frac{4}{3}) = \frac{4}{3} - \frac{8}{3}\delta_1$. For $f(x,y) = \mathbf{1}[x=y]$, $\mathbb{P}(G_1=G_2) = \frac{1}{3}$, yielding $\frac{1}{3} + \delta_1(1 - 0 + \frac{1}{3}) = \frac{1}{3} + \frac{4}{3}\delta_1$. For $A_3$, writing $b_t = \frac{1}{2} + \eta_t$ gives $b_t b_{t+1} b_{t+2} + (1-b_t)(1-b_{t+1})(1-b_{t+2}) = \frac{1}{4} + \eta_t\eta_{t+1} + \eta_{t+1}\eta_{t+2} + \eta_t\eta_{t+2}$ (all odd terms cancel identically); taking expectations yields $\mathbb{P}(b_t=b_{t+1}=b_{t+2}) = \frac{1}{4} + 2\delta_1 + \delta_2$, hence $\mathbb{E}_{\mathrm{Sync}}[A_3] = 2(\frac{3}{4} - 2\delta_1 - \delta_2) = \frac{3}{2} - 4\delta_1 - 2\delta_2$.
2. For $\theta_{t+1} \equiv \theta_t + \alpha_q + O(|d|2^{-B_{\min}}) \pmod 1$, the length-3 Sturmian partition of $[0,1)$ yields: for $\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$, $P(00)=P(111)=0$, $P(10)=1-\alpha_3$, $P(011)=2\alpha_3-1$; for $\alpha_5 \in (0, \frac{1}{3})$, $P(000)=1-3\alpha_5$, $P(10)=P(001)=\alpha_5$, $P(011)=0$; for $\alpha_7 \in (\frac{2}{3}, 1)$, $P(111)=3\alpha_7-2$, $P(10)=P(011)=1-\alpha_7$, $P(001)=0$. For overlapping rank-2 basic bundles $\mathcal{F}_t = \mathcal{O}((c_t+c_{t+1})/2)$ (rank $2$, degree $d_t = c_t+c_{t+1}$) and $\mathcal{F}_{t+1}$ (rank $2$, degree $d_{t+1} = c_{t+1}+c_{t+2}$), $\mathcal{H}om(\mathcal{F}_t, \mathcal{F}_{t+1})$ is semistable of rank $4$ and degree $2(d_{t+1}-d_t) = 2(c_{t+2}-c_t)$, so $\dim_C \operatorname{Hom}(\mathcal{F}_t, \mathcal{F}_{t+1}) = 2\cdot\mathbf{1}[(c_t, c_{t+2})=(0,1)]$. Substituting factor probabilities gives every closed form. Over $\mathbb{F}_2[t]$, $\deg((t+1)P(t)+1) = \deg(P)+1$ forces $c_t \equiv 0$, locking $B_1 \equiv 1, B_2 \equiv 0, B_3 \equiv 0$.
3. By Theorem `[P1a]`, $(v_0, \dots, v_{W-1})$ is exact i.i.d. $\mathrm{Geom}(1/2)$ independent of odd $d$ while $\sum v_t < 268$, and coupling $\theta_0$ couples $(c_t)$ outside boundary strips of total measure $O(W^2(|d_1|+|d_2|)2^{-B_{\min}})$. $\square$

---

### Theorem `[P3]` (Cycle Atlas Stratum Rigidity, Cyclic-Shift Invariance & Exact Conditional Null $\mathcal{G}(L, S)$)
**Statement `[P]`:**
1. **Strict Emptiness of `3x-d StratA` ($L \ge 2$):** No primitive positive odd cycle of $T_{3,-|d|}$ ($|d| \ge 1$ odd, $3 \nmid d$) of length $L \ge 2$ satisfies $x_{\min} < |d|$ (or $x_{\min} \le |d|$).
2. **Exact Cyclic-Rotation Invariance & Single-Necklace Degeneracy:** All `8` Fargues–Fontaine / $\mathrm{Bun}_G$ / Banach–Colmez / Fargues–Scholze cycle observables $O_1, \dots, O_8$ are strictly invariant under $\mathbb{Z}/L\mathbb{Z}$. Any cyclic-invariant functional has zero variance under $\mathcal{P}(\mathbf{v})$ whenever $\mathbf{v}$ has mode multiplicity $\ge L - 1$ (single necklace, `6 / 413` cycles).
3. **Exactness of $\mathcal{G}(L, S)$:** Under $\mathrm{Geom}(1/2)^{\otimes L}$, $\mathbb{P}(w_0,\dots,w_{L-1}) = 2^{-S}$ is strictly uniform over all $\binom{S-1}{L-1}$ positive compositions of $S$ into $L$ parts, realized exactly by Bentley–Floyd's uniform $(L-1)$-subset sampler on $\{1, \dots, S-1\}$.

**Proof `[P]`:**
1. If $x_0 = x_{\min} \le |d|$ in a positive odd cycle of $T_{3,-|d|}$, then $x_1 = (3x_0 - |d|)/2^{v_0} \le (3x_0 - x_0)/2 = x_0 = x_{\min}$, forcing $x_1 = x_0$, $v_0 = 1$, $x_0 = |d|$, contradicting $L \ge 2$.
2. $O_1, \dots, O_6$ are uniform cyclic averages over $\mathbb{Z}/L\mathbb{Z}$ of shift-equivariant local jets (using shift-invariant $\theta = \lfloor S/L \rfloor$). $O_7 = \frac{1}{L}\log\operatorname{tr}\prod_{i=0}^{L-1} M(v_i)$ is shift-invariant by cyclicity of trace $\operatorname{tr}(AB) = \operatorname{tr}(BA)$, preserved identically under positive scalar rescaling $M_i = s_i \widetilde{M}_i$. For $O_8$, shifting $\mathbf{v}$ by $r$ shifts every cumulative centered Newton height $D_k = \sum_{j=0}^{k-1}(v_j - \bar{v})$ by the constant $-D_r$ (since $D_L = 0$), leaving $\max_k D_k - \min_k D_k$ strictly invariant. On a single-necklace multiset, every permutation is a cyclic shift, forcing $\sigma_{\mathcal{P}} = 0$.
3. Every positive composition $(w_0,\dots,w_{L-1})$ with $\sum w_i = S$ carries identical probability $\prod_{i=0}^{L-1} 2^{-w_i} = 2^{-S}$ under $\mathrm{Geom}(1/2)^{\otimes L}$, so conditioning on $\sum w_i = S$ yields the exact uniform law over the $\binom{S-1}{L-1}$ cut sets in $\{1,\dots,S-1\}$. $\square$

---

## Section 2: Instrument 1 — Exact Fargues–Fontaine / $B(\mathrm{GL}_n)$ / Banach–Colmez Engine & Local Rigidity (`inst1_fargues_fontaine.c`)

### 2.1 Exact Classical Fargues–Fontaine & Fargues–Scholze Verification Table (`[C]`, `0` audit errors)

| Structure / Classical Theorem | Exact Invariants Verified | Residual / Counts | Audit Verdict |
| :--- | :--- | :--- | :---: |
| **$\operatorname{Hom}/\operatorname{Ext}^1$ & BC Riemann–Roch** | `15 × 15` rational slope grid $\lambda \in [-2, \frac{5}{2}]$: $\operatorname{Hom} \ne 0 \Leftrightarrow \lambda \le \mu$, $\operatorname{Ext}^1 \ne 0 \Leftrightarrow \lambda > \mu$, $\operatorname{Ext}^1(\mathcal{O}(\lambda), \mathcal{O}(\lambda)) = 0$ (`15/15`) | `225/225` pairs exact, `225/225` RR exact (`0` errs) | `[PASS]` |
| **Banach–Colmez SES Additivity** | $0 \to \mathcal{E}' \to \mathcal{E} \to \mathcal{Q}_\ell \to 0$ on `5` exact sequences (incl. $\mathcal{O}^2 \to \mathcal{O}(\frac{1}{2})$, $\mathcal{O}(\frac{1}{3}) \to \mathcal{O}(1)\oplus\mathcal{O}(\frac{1}{2})$, $\mathcal{O}(-\frac{1}{2}) \to \mathcal{O}(1)\oplus\mathcal{O}$) | `5/5` exact $\chi_{\mathcal{BC}}(\mathcal{E}) - \chi_{\mathcal{BC}}(\mathcal{E}') = (\ell, 0)$ | `[PASS]` |
| **Mixed HN Bundle Decomposition** | $\mathcal{E} = \mathcal{O}(\frac{3}{2}) \oplus \mathcal{O}(\frac{1}{2}) \oplus \mathcal{O}(-\frac{1}{3})$: $\operatorname{rk}=7, \deg=3$, $H^0 = (4,4)$, $H^1 = (1,-3)$, $\chi_{\mathcal{BC}} = (3,7)$ | $\dim \mathrm{Bun}_{\mathrm{GL}_7}^b = -\langle 2\rho_7, \nu\rangle = -20$ exact | `[PASS]` |
| **Kottwitz Sets $B(\mathrm{GL}_2, \mu)$** | $\mu = (1,0)$ (`2` strata, `ord_dim = -1`); $\mu = (3,0)$ (`3` strata, `ord_dim = -3`) | `1` basic ($\dim=0$), strict monotonicity OK | `[PASS]` |
| **Kottwitz Sets $B(\mathrm{GL}_3, \mu)$** | $\mu = (1,0,0)$ (`3`, `-2`); $\mu = (1,1,0)$ (`3`, `-2`); $\mu = (2,1,0)$ (`4`, `-4`, `1` incomparable diamond pair) | `1` basic ($\dim=0$), strict monotonicity OK | `[PASS]` |
| **Kottwitz Sets $B(\mathrm{GL}_4, \mu)$** | $\mu = (1,0,0,0)$ (`4`, `-3`); $\mu = (1,1,0,0)$ (`5`, `-4`, `1` incomparable diamond pair: $(\frac{2}{3}^3, 0)$ vs $(1, \frac{1}{3}^3)$) | `1` basic ($\dim=0$), strict monotonicity OK | `[PASS]` |
| **$B_{\mathrm{dR}}$-Gr Minuscule Hecke Mods** | $0 \to \mathcal{O}(d/n) \to \mathcal{E}' \to i_{\infty,*}(C) \to 0$ across $n \in \{2,3,4\}$, $0 \le d < n$: exact strata counts `2, 1` ($n=2$); `3, 2, 1` ($n=3$); `4, 2, 3, 1` ($n=4$) | `9/9` Chen–Fargues–Shen strata counts exact (`0` errs) | `[PASS]` |

### 2.2 Local Collatz Rigidity Audits (`[C]`, `0` errors)
- **$2$-Adic Ruler-Word Fargues–Fontaine / $B(\mathrm{GL}_k)$ Conjugacy (`[P1a]`):** Across $k \in \{3,4,5,6,7\}$ ($N \in \{8,16,32,64,128\}$) and all five maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`: **`25 / 25`** exact bijections, **`25 / 25`** identical truncated $2$-adic ruler multisets, and **`992 / 992`** exact state-by-state conjugacy checks (`0` errors). At $k = 7$, all five maps share identical sums $\sum \deg \mathcal{E} = 448$, $\sum (-\dim \mathrm{Bun}_{\mathrm{GL}_7}) = 1344$, and $\sum \dim_C \operatorname{Ext}^1 = 672$.
- **Prime-Affine Schreier Fargues–Fontaine / Banach–Colmez Rigidity (`[P1b]`, `10` primes $p \in [11, 43]$):**

| $p$ | `3x+1==3x-1==3x+5` Max Err | $\|[A_0,A_1]\|_F = \sqrt{2p}$ | Dir Gap (`3x+1`) | Dir Gap (`5x+1`) | Dir Gap (`7x+1`) | $\mathcal{D}_{\mathrm{BC},p}$ (`3x+1`) | $\mathcal{C}_{\mathrm{Bun},p}$ (`3x+1`) | Abelian `3x+p` ($\|[A_0,A_1]\|_F$, Dir Gap) |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 11 | `4.44e-15` | 4.690 | 1.6530 | 1.8520 | 1.5203 | 0.8326 | 1.4675 | `0.0e+00`, `8.9e-16` |
| 13 | `1.33e-15` | 5.099 | 1.6295 | 1.0804 | 1.4412 | 0.7366 | 1.3722 | `0.0e+00`, `0.0e+00` |
| 17 | `2.66e-15` | 5.831 | 1.4077 | 1.6619 | 1.3841 | 0.7038 | 1.3541 | `0.0e+00`, `0.0e+00` |
| 19 | `3.11e-15` | 6.164 | 1.2613 | 1.3641 | 1.2685 | 0.7005 | 1.3391 | `0.0e+00`, `1.8e-15` |
| 23 | `2.66e-15` | 6.782 | 1.5479 | 1.4124 | 1.2098 | 0.6341 | 1.3202 | `0.0e+00`, `0.0e+00` |
| 29 | `4.44e-15` | 7.616 | 1.3621 | 1.1595 | 1.3298 | 0.6000 | 1.3040 | `0.0e+00`, `1.8e-15` |
| 31 | `4.00e-15` | 7.874 | 1.1495 | 1.3158 | 1.2931 | 0.5747 | 1.2983 | `0.0e+00`, `1.8e-15` |
| 37 | `4.88e-15` | 8.602 | 1.2660 | 1.2682 | 1.1986 | 0.5748 | 1.2881 | `0.0e+00`, `1.8e-15` |
| 41 | `5.77e-15` | 9.055 | 1.1786 | 1.1511 | 1.3813 | 0.5626 | 1.2822 | `0.0e+00`, `8.9e-16` |
| 43 | `4.88e-15` | 9.274 | 1.1636 | 1.0968 | 1.2833 | 0.5603 | 1.2796 | `0.0e+00`, `3.6e-15` |

Summary: `iso_errs = 0` (`max = 5.77e-15`), `directed_q_sep = 10/10`, `abelian_collapse_errs = 0`.

---

## Section 3: Instrument 2 — 512-Bit Bulk Fargues–Fontaine / $\mathrm{Bun}_G$ / Banach–Colmez Dynamics (`inst2_bulk_fargues_fontaine.c`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, `640`-bit exact limbs, initial altitude $2^{320}$, **`0` overflows**, **`0 / 1,024,000`** bit mismatches against exact $\alpha_q$-Sturmian rotations across all `8` integer maps, **`0` audit errors**):

### 3.1 Ensemble Means & Sturmian Carry Audits (`[C]`)

| Ensemble | $\mathbb{E}[v]$ | $\mathbb{E}[c]$ | `#(00)` | `#(111)` | `BalV` | `minB` | `A1_Bun2` | `A2_Bas2` | `A3_GL3` | `B1_Bas3` | `B2_Ext1` | `B3_Hom2` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x+1`** | 2.0027 | 0.5847 | `0` | `0` | `0` | 250 | 1.34047 | 0.33315 | 1.50344 | `0.00000` | 0.41507 | 0.34008 |
| **`3x-1`** | 2.0012 | 0.5849 | `0` | `0` | `0` | 245 | 1.33670 | 0.33332 | 1.50123 | `0.00000` | 0.41520 | 0.33937 |
| **`3x+5`** | 1.9957 | 0.5851 | `0` | `0` | `0` | 252 | 1.32322 | 0.33614 | 1.49797 | `0.00000` | 0.41493 | 0.34015 |
| **`3x-5`** | 1.9994 | 0.5851 | `0` | `0` | `0` | 244 | 1.32770 | 0.33606 | 1.49566 | `0.00000` | 0.41494 | 0.33934 |
| **`3x+7`** | 1.9999 | 0.5847 | `0` | `0` | `0` | 251 | 1.32963 | 0.33193 | 1.50305 | `0.00000` | 0.41521 | 0.33950 |
| **`3x+11`** | 1.9981 | 0.5850 | `0` | `0` | `0` | 246 | 1.32519 | 0.33379 | 1.49973 | `0.00000` | 0.41495 | 0.33992 |
| **`5x+1`** | 1.9971 | 0.3220 | 44866 | `0` | `0` | 287 | 1.32590 | 0.33272 | 1.50119 | 0.03429 | 0.32205 | 0.64369 |
| **`7x+1`** | 1.9985 | 0.8074 | `0` | 52305 | `0` | 301 | 1.33233 | 0.33233 | 1.50208 | 0.42181 | 0.19280 | 0.38560 |
| **`F2[t]`** | 1.9962 | `0.0000` | 126000 | `0` | `0` | 216 | 1.33044 | 0.33591 | 1.49816 | `1.00000` | `0.00000` | `0.00000` |
| **`SyncVM3(0.25)`** | 1.9960 | 0.5850 | `0` | `0` | `0` | 320 | **1.39950** | **0.29956** | **1.57523** | `0.00000` | 0.41510 | 0.33968 |
| **`Geom(1/2)`** | 1.9967 | 0.5003 | 31505 | 15621 | 2000 | 320 | 1.33182 | 0.33346 | 1.50234 | 0.25109 | 0.24972 | 0.49826 |
| **`IID-Carry(a3)`** | 2.0031 | 0.5845 | 21871 | 24808 | 2000 | 320 | 1.33552 | 0.33363 | 1.49960 | 0.27251 | 0.24197 | 0.48726 |

### 3.2 Welch $t$-Statistics vs `3x+1` (`[C]`)

| Ensemble | `t(A1_Bun2)` | `t(A2_Bas2)` | `t(A3_GL3)` | `t(B1_Bas3)` | `t(B2_Ext1)` | `t(B3_Hom2)` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x-1`** | -0.49 | +0.08 | -0.49 | +0.00 | +0.70 | -1.39 |
| **`3x+5`** | -2.29 | +1.41 | -1.25 | +0.00 | -0.81 | +0.13 |
| **`3x-5`** | -1.68 | +1.36 | -1.79 | +0.00 | -0.76 | -1.46 |
| **`3x+7`** | -1.46 | -0.57 | -0.09 | +0.00 | +0.75 | -1.14 |
| **`3x+11`** | -2.02 | +0.30 | -0.83 | +0.00 | -0.67 | -0.32 |
| **`5x+1`** | -1.95 | -0.20 | -0.51 | **+286.44** | **-454.32** | **+779.25** |
| **`7x+1`** | -1.07 | -0.39 | -0.31 | **+3252.48** | **-1246.71** | **+116.64** |
| **`F2[t]`** | -1.33 | +1.32 | -1.20 | **$+\infty$ (lock)** | **-3278.78** | **-946.14** |
| **`SyncVM3(0.25)`** | **+7.72** | **-16.01** | **+16.68** | +0.00 | +0.13 | -0.79 |
| **`Geom(1/2)`** | -1.15 | +0.15 | -0.25 | **+157.67** | **-226.24** | **+102.95** |
| **`IID-Carry(a3)`** | -0.66 | +0.23 | -0.87 | **+165.78** | **-239.07** | **+98.14** |

### 3.3 Key Bulk Audit Metrics (`[C][R]`)
- **Closed-Form Analytical Agreement:**
  - `Geom(1/2)` theory vs `3x+1`: `A1` `1.33333` vs `1.34047` ($Z = +1.35$), `A2` `0.33333` vs `0.33315` ($Z = -0.12$), `A3` `1.50000` vs `1.50344` ($Z = +1.12$).
  - `SyncVM3(0.25)` theory vs observed: `A1` `1.40507` vs `1.39950` ($Z = -1.01$), `A2` `0.29746` vs `0.29956` ($Z = +1.41$), `A3` `1.57747` vs `1.57523` ($Z = -0.74$).
  - Sturmian `3x+1` theory vs observed: `B1` `0.00000` vs `0.00000` (exact lock), `B2` `0.41504` vs `0.41507` ($Z = +0.27$), `B3` `0.33985` vs `0.34008` ($Z = +0.64$).
  - `IID-Carry(alpha_3)` theory vs observed: `B1` `0.27166` vs `0.27251` ($Z = +0.52$), `B2` `0.24278` vs `0.24197` ($Z = -1.14$), `B3` `0.48556` vs `0.48726` ($Z = +1.16$).
- **Exact Bit-by-Bit Sturmian Coupling:** **`0 / 1,024,000`** carry-bit mismatches across all eight integer maps (`3x±d, 5x+1, 7x+1`).
- **Bulk $d$-Blindness (`[R]`):** Across all six `3x±d` maps vs `3x+1`, max pairwise $|t| = \mathbf{2.29}$ (Channel A) and $\mathbf{1.46}$ (Channel B).
- **Positive Controls (`[C]`):** All 3 Channel A observables detect `SyncVM3(0.25)` (`t = +7.72, -16.01, +16.68`), and all 3 Channel B observables cleanly separate `3x+1` from rate-matched `IID-Carry(alpha_3)` (`t = +165.78, -239.07, +98.14`).

---

## Section 4: Instrument 3 — Complete `413`-Cycle Primitive Atlas (`inst3_cycle_fargues_fontaine.c`)

### 4.1 Census & Self-Audits (`[C]`, `0` errors)
- **Canonical Primitive Census (`q in {3,5,7}`, odd `|d| <= 199`, `gcd(q,|d|) = 1`, `x_min <= 200000`, `L >= 5`, `gcd(|d|, x_0..x_{L-1}) = 1`):** `413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA` (Theorem `[P3]`), `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts, `6` single-necklace cycles, `0` step-by-step closure errors.
- **Self-Audit 1 (Cyclic-Shift Invariance):** **`0 / 6,017`** errors across all `8` observables (`48,136` shift evaluations, `max |delta| = 5.329e-15`).
- **Self-Audit 2 (Arrangement Sensitivity & Sorted-Multiset Positive Control, `N_MC = 1,000` draws/cycle, exact Welford variance):** **`8 / 8`** observables pass with massive positive-control detections:

| Observable | Mathematical Definition (on cycle word $\mathbf{v}$, $\theta = \lfloor S/L\rfloor$, $b_i = \mathbf{1}[v_i \le \theta]$) | Changed Under Sort | Sorted-Multiset Stouffer $Z$ (All $N_{\text{eff}}$) | Sorted-Multiset Stouffer $Z$ (Pooled `3x±d StratB`) |
| :--- | :--- | :-: | :-: | :-: |
| `O1_Bun2_Cod` | Rank-2 $\mathrm{Bun}_{\mathrm{GL}_2}$ stack codimension $\frac{1}{L}\sum |v_i - v_{i+1}|$ | `349 / 413` | `-68.42` ($N=401$) | `-32.91` ($N=114$) |
| `O2_Bas2_Loc` | $\mathrm{Bun}_{\mathrm{GL}_2}^{\mathrm{basic}}$ occupancy $\frac{1}{L}\sum \mathbf{1}[v_i = v_{i+1}]$ | `346 / 413` | `+72.54` ($N=407$) | `+34.16` ($N=114$) |
| `O3_Bun3_Cod` | Rank-3 $\mathrm{Bun}_{\mathrm{GL}_3}$ stack codimension $\frac{2}{L}\sum (\max - \min)(v_i,v_{i+1},v_{i+2})$ | `349 / 413` | `-81.93` ($N=401$) | `-39.43` ($N=114$) |
| `O4_Bun4_Cod` | Rank-4 $\mathrm{Bun}_{\mathrm{GL}_4}$ stack codimension $\frac{1}{L}\sum \langle 2\rho_4, \nu(v_i,\dots,v_{i+3})\rangle$ | `326 / 413` | `-92.66` ($N=350$) | `-43.58` ($N=106$) |
| `O5_Ext1_BC` | Lag-2 $\operatorname{Ext}^1_{X_{\mathrm{FF}}}$ Banach–Colmez dimension $\frac{2}{L}\sum \max(0, v_i - v_{i+2})$ | `291 / 413` | `-29.84` ($N=401$) | `-14.52` ($N=114$) |
| `O6_BdR_Bas3` | $B_{\mathrm{dR}}$-minuscule $\mathrm{Bun}_{\mathrm{GL}_3}^{\mathrm{basic}}$ fraction $\frac{1}{L}\sum \mathbf{1}[b_i = b_{i+1} = b_{i+2}]$ | `325 / 413` | `+67.32` ($N=385$) | `+36.19` ($N=114$) |
| `O7_FS_Hecke` | Global Fargues–Scholze $\mathrm{SL}_2(\mathbb{Z})$ Frobenius–Hecke $\frac{1}{L}\log\operatorname{tr}\prod M(v_i)$ | `368 / 413` | `-52.34` ($N=407$) | `-28.65` ($N=114$) |
| `O8_HN_Excur` | Global cyclic HN Newton-polygon excursion $\frac{1}{\sqrt{L}}(\max_k D_k - \min_k D_k)$ | `324 / 413` | `+51.68` ($N=385$) | `+29.54` ($N=114$) |

### 4.2 Full `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls, `N_MC = 1,000` `[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_Bun2_Cod` | `O2_Bas2_Loc` | `O3_Bun3_Cod` | `O4_Bun4_Cod` | `O5_Ext1_BC` | `O6_BdR_Bas3` | `O7_FS_Hecke` | `O8_HN_Excur` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | -0.37 | +0.03 | -0.35 | +0.06 | +0.27 | +0.72 | -0.66 | +1.78 |
| `3x+d StratB` (41) | +0.29 | +0.33 | +0.48 | +1.48 | +0.39 | -0.47 | +0.74 | -1.23 |
| `3x-d StratB` (79) | +0.72 | -0.98 | +0.37 | +0.16 | -0.73 | -0.82 | +0.61 | -0.18 |
| `5x+d StratA` (34) | +0.42 | -0.76 | +0.37 | -0.20 | -0.04 | -0.63 | -0.02 | +0.31 |
| `5x+d StratB` (74) | -0.94 | +1.29 | -1.78 | -1.29 | -1.30 | +1.16 | -0.91 | +1.36 |
| `5x-d StratA` (10) | +0.98 | -1.30 | +0.63 | +1.31 | -0.75 | -1.25 | +0.50 | -0.82 |
| `5x-d StratB` (21) | -1.18 | +0.39 | -1.78 | -2.28 | -1.39 | +2.06 | -1.69 | +2.73 |
| `7x+d StratA` (10) | +1.08 | -1.63 | +0.60 | +0.68 | -1.47 | -0.37 | +0.28 | +0.43 |
| `7x+d StratB` (6) | -1.75 | +0.86 | -2.46 | -1.97 | -1.10 | +2.20 | -1.70 | +2.15 |
| `7x-d StratA` (4) | -1.62 | +1.20 | -0.90 | -0.68 | +1.52 | +1.22 | -1.47 | +0.94 |
| `7x-d StratB` (42) | -1.32 | +3.31 | -1.54 | -1.93 | +0.58 | +0.28 | -0.89 | +0.54 |
| **Pooled `3x±d ALL StratB` (120)** | **+0.75** | **-0.60** | **+0.58** | **+0.96** | **-0.37** | **-0.93** | **+0.93** | **-0.86** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_Bun2_Cod` | `O2_Bas2_Loc` | `O3_Bun3_Cod` | `O4_Bun4_Cod` | `O5_Ext1_BC` | `O6_BdR_Bas3` | `O7_FS_Hecke` | `O8_HN_Excur` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | +0.18 | -0.36 | +0.45 | +0.63 | +0.89 | +0.49 | -0.97 | +2.06 |
| `3x+d StratB` (41) | +0.73 | +0.94 | +0.89 | +1.20 | +0.65 | +0.09 | -1.23 | +0.30 |
| `3x-d StratB` (79) | +0.26 | -0.77 | -0.00 | -0.18 | -0.57 | -0.68 | +0.22 | -0.13 |
| `5x+d StratA` (34) | +1.68 | -0.90 | +1.91 | +1.91 | +1.60 | +0.08 | -1.90 | +1.82 |
| `5x+d StratB` (74) | -1.29 | +0.96 | -1.85 | -1.54 | -2.15 | -0.04 | +1.17 | -0.24 |
| `5x-d StratA` (10) | +1.57 | +0.57 | +1.25 | +1.29 | +0.03 | -0.23 | -1.46 | +0.61 |
| `5x-d StratB` (21) | -1.05 | +0.58 | -1.30 | -1.39 | -1.18 | +1.67 | +0.01 | +1.60 |
| `7x+d StratA` (10) | +0.57 | -0.73 | +0.15 | +0.11 | -0.71 | -1.02 | -0.06 | +0.06 |
| `7x+d StratB` (6) | -1.05 | +0.01 | -1.03 | -0.65 | -0.58 | +1.56 | +0.40 | +0.46 |
| `7x-d StratA` (4) | -0.91 | +0.69 | -0.13 | +0.15 | +1.43 | +1.14 | -0.17 | +0.52 |
| `7x-d StratB` (42) | -1.99 | +1.62 | -1.93 | -1.74 | -1.02 | +0.29 | +1.63 | -0.92 |
| **Pooled `3x±d ALL StratB` (120)** | **+0.64** | **-0.07** | **+0.52** | **+0.56** | **-0.08** | **-0.50** | **-0.54** | **+0.08** |

### 4.3 Bonferroni Exceedance Summary (`[C]`, `[R]`)

| Family | Cells | Exceedances $\ge 3.574$ | Exceedances $\ge 4.026$ | $\max |Z|$ (Stratum / Observable) |
| :--- | :-: | :-: | :-: | :--- |
| Disjoint $\mathcal{P}(\mathbf{v})$ | `88` | **`0`** | **`0`** | `3.31` (`7x-d StratB` / `O2_Bas2_Loc`) |
| Disjoint $\mathcal{G}(L, S)$ | `88` | **`0`** | **`0`** | `2.15` (`5x+d StratB` / `O5_Ext1_BC`) |
| **Total Disjoint Matrix** | **`176`** | **`0`** | **`0`** | **`3.31`** |
| Disjoint `3x±d StratB` ($\mathcal{P}$ / $\mathcal{G}$) | `16` / `16` | **`0`** / **`0`** | **`0`** / **`0`** | **`1.48`** / **`1.23`** |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{P}$) | `8` | **`0`** | **`0`** | **`0.96`** (`O4_Bun4_Cod`) |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{G}$) | `8` | **`0`** | **`0`** | **`0.64`** (`O1_Bun2_Cod`) |

---

## Section 5: Structural Diagnosis & Final Disposition (`C494`, Elimination Filter Test `535`)

1. **Why Fargues–Fontaine Curve & Geometric Local Langlands Invariants Collapse into the Firewall (`[P][R]`):**
   - **Local $2$-adic & prime-affine blindness (`[P1a]`, `[P1b]`):** Every finite-level $2$-adic parity-word Fargues–Fontaine bundle degree, $\mathrm{Bun}_{\mathrm{GL}_k}$ stack dimension, and $\operatorname{Ext}^1$ Banach–Colmez dimension is strictly conjugate across all five maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`992/992`), and every prime-affine Schreier Frobenius–Hecke and $B_{\mathrm{dR}}$-modification operator at $p \nmid d$ is strictly isomorphic across `3x+1 == 3x-1 == 3x+5` via $\phi_d(x) = dx \pmod p$ (`10/10` primes, `max err = 5.77e-15`).
   - **High-altitude bulk blindness (`[P2]`):** In the 512-bit bulk, valuation-driven $\mathrm{Bun}_{\mathrm{GL}_2}$ and $\mathrm{Bun}_{\mathrm{GL}_3}$ codimensions and basic-locus occupancies match exact i.i.d. $\mathrm{Geom}(1/2)$ closed forms `(4/3, 1/3, 3/2)` across all `3x±d` maps (`max |t| = 2.29`), while carry-driven $\mathrm{Bun}_{\mathrm{GL}_3}^{\mathrm{basic}}$, $\operatorname{Ext}^1$, and $\operatorname{Hom}$ Banach–Colmez dimensions lock bit-for-bit onto the exact $d$-independent $\alpha_3$-Sturmian rotation (`0 / 1,024,000` carry-bit mismatches, `max |t| = 1.46`, TV distance $< 10^{-50}$).
   - **Primitive cycle valuation words (`[P3]`):** Across all `413` primitive cycles, `8` strictly cyclic-shift-invariant (`0 / 6,017` shift errors, `max |delta| = 5.329e-15`), strongly arrangement-sensitive (`8 / 8` positive controls at `29.84σ–92.66σ`) Fargues–Fontaine / $\mathrm{Bun}_G$ / Banach–Colmez / $B_{\mathrm{dR}}$-modification / Fargues–Scholze observables produce **`0 / 176` hits** at both `|Z| >= 4.026` and `|Z| >= 3.574`, with pooled `3x±d ALL StratB` (`120` cycles) well inside noise ($\max |Z|_{\mathcal{P}} = 0.96$, $\max |Z|_{\mathcal{G}} = 0.64$).
2. **Epistemic Boundary (`[H]`):** The Fargues–Fontaine curve $X_{\mathrm{FF}}$, $\mathrm{Bun}_G$, Banach–Colmez spaces, and $B_{\mathrm{dR}}$-affine Grassmannian geometry classify $p$-adic local Galois / Hodge–Tate / isocrystal data over a single prime $p$ (and finite-level local cocycles); they remain blind to the global archimedean integer divisibility constraint $x_{\min} = d \cdot C(\mathbf{v}) / (2^S - 3^L) \in \mathbb{Z}_{>0}$ that distinguishes unit numerator $d = 1$ from $d \in \{-1, \pm 5, \pm 7, \dots\}$.
3. **Reproducibility (`[C]`):** Running `replay.sh` compiles and executes `inst1_fargues_fontaine.c`, `inst2_bulk_fargues_fontaine.c`, and `inst3_cycle_fargues_fontaine.c` under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, and `timeout 12s` per binary, completing in **`5.549 s`** (`< 15 s`) with **`0` errors**, **`0` warnings**, and **`0` overflows**.

**Final Epistemic Status:** **`[R]` Eliminated (`C494`, Elimination Filter Test `535`).**
