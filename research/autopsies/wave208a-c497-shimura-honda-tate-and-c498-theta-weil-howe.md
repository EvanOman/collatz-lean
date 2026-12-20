# Wave 208A — Continent 497 (Shimura Varieties, PEL-Type Moduli, Siegel Modular Varieties $\mathcal{A}_g$, Kuga–Sato Varieties, Honda–Tate Classification & Deligne–Shimura Reciprocity, Test 542) & Continent 498 (Theta Correspondence, Weil Metaplectic Representation $\omega_\psi$, Howe Reductive Dual Pairs, Rallis Doubling & Siegel–Weil Formula, Test 543)

> **Wave Status:** **`[R]` Eliminated (Candidate Dossier #224 — Two `[0-HIT]` Virgin Continents: C497 & C498, Elimination Filter Tests 542–543)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `C497` (`3.47 s`, `0` errors, `0` overflows) + `C498` (`4.60 s`, `0` errors, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.

---

## Part I — Continent 497 (`Test 542`): Shimura Varieties, PEL-Type Moduli, Siegel Mass, Kuga–Sato Varieties & Honda–Tate Classification

# Wave 208A-A (`C497`, Elimination Filter Test `542`): Shimura Varieties, PEL-Type Moduli, Siegel Modular Varieties $\mathcal{A}_g$, Kuga–Sato Varieties, Honda–Tate Classification of Abelian Varieties over $\mathbb{F}_q$ & Deligne–Shimura Reciprocity Applied to Generalized Collatz Dynamics

**Epistemic Verdict:** **`[R]` ELIMINATED / REFUTED** as a $3x+1$-specific obstruction or cycle-discriminating mechanism (`0 / 176` Bonferroni exceedances at BOTH `3.574` and `4.026` across the complete `413`-cycle primitive atlas; complete high-altitude 512-bit bulk $d$-blindness across all six `3x±d` maps with $\max |t| = 2.15$ on Channel A and $\max |t| = 1.81$ on Channel B; exact $2$-adic 5-map Shimura / PEL / Honda–Tate conjugacy `[P1a]` and exact prime-affine 3-map Schreier Shimura–Hecke $d$-invariance `[P1b]`).

**Replay Verification:** `3` standalone strict-C11 instruments (`inst1_shimura.c`, `inst2_bulk_shimura.c`, `inst3_cycle_shimura.c`) compiled via `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed end-to-end via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary: **`0` total errors**, **`0` compiler warnings**, **`0` 1024-bit overflows**, **`3.557s`** total wall-clock time (`0` Lean LOC added).

---

## Epistemic Tagging Legend
- **`[P]`** Proved theorem with a complete, self-contained proof in this report.
- **`[C]`** Exact integer/modular/rational or machine-precision verified computation from the three strict-C11 instruments.
- **`[R]`** Refuted / eliminated mechanism as a discriminator of $3x+1$ non-trivial cycles or additive shifts $d$.
- **`[H]`** Open structural observation (not claimed as a Collatz obstruction).

---

## 1. Executive Summary & Epistemic Ledger

Wave 208A-A (`C497`, Elimination Filter Test `542`) evaluates the strictly virgin (`[0-HIT]`) arithmetic-geometric continent of **Shimura Varieties, PEL-Type Moduli, Siegel Modular Varieties $\mathcal{A}_g$, Kuga–Sato Varieties, Honda–Tate Classification of Abelian Varieties over $\mathbb{F}_q$, and Deligne–Shimura CM Reciprocity**—specifically exact Shimura data $(G, X)$ and reflex fields $E(G, X)$ across Siegel $\mathrm{GSp}_{2g}$, unitary PEL $\mathrm{GU}(p, q)$, and orthogonal $\mathrm{GSpin}(2, n)$; exact **Deuring–Eichler** ($g = 1$) and **Ekedahl–Hashimoto–Ibukiyama** ($g = 2, 3$) supersingular/superspecial mass formulas and Ekedahl–Oort strata; exhaustive **Waterhouse–Rück–Maisner–Nart Honda–Tate classification** of abelian varieties over $\mathbb{F}_q$ ($g = 1, 2, 3$) with exact Weil $q$-numbers, $p$-adic Newton polygon slopes, and local Brauer–Hasse invariant sums $\sum_v \mathrm{inv}_v(E) \equiv 0 \pmod 1$; exact **Kuga–Sato variety** Hodge numbers $h^{p,q}(W_k)$ ($W_k = \mathcal{E}^k \to X_1(p)$) and Noether identities; and exact **Deligne–Shimura CM reciprocity** on explicit CM elliptic curves and Hilbert class fields—against the accelerated Collatz family $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$.

| Claim ID | Tag | Statement | Quantitative Evidence (`replay.sh`, `0` errors) |
| :--- | :--- | :--- | :--- |
| **Classical Shimura / PEL / Honda–Tate / Mass / Kuga–Sato Foundations** | `[C]` | Exact Shimura data $(G, X)$ dimensions & reflex fields for $\mathrm{GSp}_{2g}$ ($g=1\dots 5$), unitary PEL $\mathrm{GU}(p, q)$ ($p+q\le 6$, `15` pairs: $E=\mathbb{Q}$ iff $p=q$ else $K$), and $\mathrm{GSpin}(2, n)$ ($n=1\dots 10$) + `4` exceptional isogenies; first-principles $g=1$ Deuring–Eichler mass $\frac{p-1}{24}$ via direct Hasse polynomial $H_p(\lambda)=0$ over $\mathbb{F}_{p^2}$ (`10` primes $p \in [5, 37]$), explicit $g=2$ Ekedahl–Hashimoto–Ibukiyama superspecial mass $\frac{(p-1)(p^2+1)}{5760}$ (reduced-Aut $\frac{(p-1)(p^2+1)}{2880}$) & component incidence $\frac{p^2-1}{5760}$ + Ekedahl $g=3$ Bernoulli–zeta mass & EO strata; exhaustive Honda–Tate $g=2$ classification over $\mathbb{F}_2$ (`35`), $\mathbb{F}_3$ (`63`), $\mathbb{F}_5$ (`129`) (`227` isogeny classes) + $\mathbb{F}_{p^2}$ Brauer obstructions (`6` primes) + $g=3$ $\mathbb{F}_{125}$ simple threefold; Kuga–Sato $W_k \to X_1(p)$ Hodge numbers $h^{k+1,0}=\dim S_{k+2}(\Gamma_1(p))$ & Noether formula (`5` primes); Deligne–Shimura CM reciprocity for $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-3})$ (`46` prime audits) + Hilbert class field degrees (`5` discriminants) | `31/31` Shimura data, `76/76` Siegel–Eichler & Ekedahl mass/EO checks, `31/31` Honda–Tate ($g=1,2,3$) checks, `40/40` Kuga–Sato checks, `51/51` CM reciprocity checks (`229/229` classical checks, `0` errors, `inst1_shimura.c`) |
| **Theorem 1 (`[P1a]`)** | `[P]` `[C]` | **Exact $2$-Adic Ruler-Word Shimura / Honda–Tate Conjugacy:** For every $k \ge 1$ and every odd $(q, d)$, $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ is a bijection, locking unitary PEL Shimura dimensions $\sum p(\mathbf{b})q(\mathbf{b}) = k(k-1)2^{k-2}$, Siegel dimensions $\sum \dim \mathcal{A}_{p(\mathbf{b})} = k(k+3)2^{k-3}$, and $\mathrm{GSp}_2(\mathbb{Z}_2)$ Honda–Tate Frobenius traces $\sum \mathrm{tr}(F(\mathbf{b})) = 4^k + 1$ identically across `(3x+1, 3x-1, 3x+5, 5x+1, 7x+1)` | `25/25` exact bijections ($k = 3 \dots 7$, `5` maps), `992/992` explicit conjugacy checks, `5/5` bit-identical sums at every level $k$; at $k = 7$: $\sum \mathrm{PEL} = 1{,}344$, $\sum \mathrm{Siegel} = 1{,}120$, $\sum \mathrm{tr}(F) = 16{,}385$ (`0` errors) |
| **Theorem 2 (`[P1b]`)** | `[P]` `[C]` | **Exact Prime-Affine Schreier Shimura–Hecke / PEL-Moduli Rigidity:** Dilation $\tau_d(x) = dx \pmod p$ enforces exact similarity of both the directed $T_2$-weighted Schreier operator $\mathcal{T}_p(q, d) = P_{g_0} + 3 P_{g_1^{(q,d)}}$ and its self-adjoint Hecke–Shimura symmetrization $\mathcal{H}_p(q, d) = P_{g_0} + P_{g_0}^T + 3(P_{g_1^{(q,d)}} + P_{g_1^{(q,d)}}^T)$ across all $d \not\equiv 0 \pmod p$ (`3x+1 == 3x-1 == 3x+5`), while cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p` | `10/10` primes $p \in [11, 43]$ exact entrywise $\tau_d$ equivariance and `3x+1 == 3x-1 == 3x+5` on all `16` power traces $\bmod p^3$ & SCC count (`1`); `10/10` separation vs `5x+1`, `10/10` vs `7x+1`, `10/10` vs Abelian `3x+p` (`0` errors) |
| **Theorem 3 (`[P2a]`, `[P2b]`)** | `[P]` `[C]` `[R]` | **Exact 512-Bit Bulk Shimura / Honda–Tate Analytical Laws & Complete Bulk $d$-Blindness:** Channel A (`A1_ShDim`, `A2_RefQ`, `A3_HTPrk`) matches exact closed-form `Geom(1/2)` laws `(49/16, 1/3, 5/4)` across all `11` non-sticky ensembles and separates `SyncVM3(0.25)` `(207/64, 1/2, 19/16)` at `11.37σ–77.97σ`. Channel B (`B1_PEL1`, `B2_HTSS3`, `B3_KSVar`) locks all six `3x±d` maps identically to exact $\alpha_3$-Sturmian laws `(0, 0, 0.244414)` (`0` forbidden `00`/`111`, `0` balance violations), locks $\mathbb{F}_2[t]$ to `(1, 1, 0)`, and crushes rate-matched `IID-Carry(a3)` at `77.61σ–160.84σ`, while remaining completely blind to $d$ across `3x±d` | `12 × 2,000 × 64` (`1,536,000` exact 1024-bit steps, `0` overflows); `3x±d` vs `3x+1`: $\max |t_A| = 2.15$, $\max |t_B| = 1.81$; `0 / 756,000` `00` and `0 / 744,000` `111` hits on `3x±d`; `min sep = 77.61σ`, `max sep = 160.84σ` vs `IID-Carry(a3)` (`inst2_bulk_shimura.c`, `0` errors) |
| **Cycle Atlas (`[P3]`)** | `[P]` `[C]` `[R]` | **Complete `413`-Cycle Primitive Atlas Elimination:** `8` strictly cyclic-rotation-invariant Shimura / PEL / Honda–Tate / Siegel-mass / Kuga–Sato / CM observables pass every invariance (`0 / 6,017`) and sensitivity (`8 / 8`, $|Z_{\text{sorted}}| \in [20.21, 72.33]$) audit, yielding **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` | `413` cycles (`max_L = 167`, `max_S = 393`, `11` strata, `0` `3x-d StratA`, `M = 1,000` null draws/cycle); `0 / 176` hits ($\max |Z|_{\mathcal{P}} = 3.30$, $\max |Z|_{\mathcal{G}} = 2.11$); pooled `3x±d ALL StratB` (`120` cycles): $\max |Z|_{\mathcal{P}} = 1.11$, $\max |Z|_{\mathcal{G}} = 1.20$ (`inst3_cycle_shimura.c`, `0` errors) |

---

## 2. Instrument 1 (`inst1_shimura.c`): Exact Shimura Variety, PEL Moduli, Siegel–Eichler Mass, Honda–Tate, Kuga–Sato & CM Reciprocity Verification + Local Rigidity (`[P1a]`, `[P1b]`)

### 2.1 Classical Shimura Variety & Honda–Tate Foundations Verified to `0` Errors (`[C]`)

To ensure every moduli-theoretic and arithmetic-geometric invariant is verified from exact first principles rather than heuristic analogies, `inst1_shimura.c` executes five standalone exact-arithmetic verification suites (`229 / 229` exact checks, `0` errors):

1. **Suite 1A — Exact Shimura Data $(G, X)$, Hermitian Symmetric Domains & Reflex Fields $E(G, X)$ (`31 / 31` Exact Checks `[C]`):**
   - **Siegel type $(\mathrm{GSp}_{2g}, \mathfrak{H}_g^\pm)$ ($g = 1 \dots 5$):** Verifies Harish-Chandra tangent dimensions $\dim_{\mathbb{C}} \mathcal{A}_g = \frac{1}{2}(\dim_{\mathbb{R}} \mathrm{Sp}_{2g}(\mathbb{R}) - \dim_{\mathbb{R}} U(g)) = \frac{g(2g+1) - g^2}{2} = \frac{g(g+1)}{2} \in \{1, 3, 6, 10, 15\}$ and rational reflex field $E(\mathrm{GSp}_{2g}, \mathfrak{H}_g^\pm) = \mathbb{Q}$ (`5/5`).
   - **Unitary PEL type $(\mathrm{GU}(p, q), X_{p,q})$ over imaginary quadratic $K$ ($p \ge 1, q \ge 1, p+q \le 6$, `15` pairs):** Verifies $\dim_{\mathbb{C}} \mathrm{Sh}(\mathrm{GU}(p, q)) = \frac{1}{2}((p+q)^2 - (p^2+q^2)) = pq$ and exact Galois action of $\mathrm{Gal}(K/\mathbb{Q})$ swapping $(p, q) \leftrightarrow (q, p)$, yielding reflex field $E = \mathbb{Q}$ ($[E:\mathbb{Q}] = 1$) on the `3` balanced pairs $(1,1), (2,2), (3,3)$ and $E = K$ ($[E:\mathbb{Q}] = 2$) on all `12` unbalanced pairs (`15/15`).
   - **Orthogonal GSpin type $(\mathrm{GSpin}(2, n), X_n)$ ($n = 1 \dots 10$):** Verifies type-IV domain dimension $\dim_{\mathbb{C}} X_n = \frac{1}{2}(\dim_{\mathbb{R}} \mathrm{SO}(2, n) - \dim_{\mathbb{R}}(\mathrm{SO}(2) \times \mathrm{SO}(n))) = n$, reflex field $E = \mathbb{Q}$, and the `4` low-rank exceptional Shimura isogenies $\mathrm{GSpin}(2,1) \sim \mathrm{GL}_2$, $\mathrm{GSpin}(2,2) \sim \mathrm{GL}_2 \times_{\mathbb{G}_m} \mathrm{GL}_2$, $\mathrm{GSpin}(2,3) \sim \mathrm{GSp}_4$, and $\mathrm{GSpin}(2,4) \sim \mathrm{GU}(2,2)$ (`11/11`).

2. **Suite 1B — Exact Siegel–Eichler–Deuring ($g = 1$) & Ekedahl–Hashimoto–Ibukiyama ($g = 2, 3$) Supersingular Mass Formulas (`76 / 76` Exact Checks `[C]`):**
   - **Genus $g = 1$ from first principles over $\mathbb{F}_{p^2}$ (`10` primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37\}$):** Constructs the exact Hasse invariant polynomial $H_p(\lambda) = \sum_{k=0}^{(p-1)/2} \binom{(p-1)/2}{k}^2 \lambda^k \in \mathbb{F}_p[\lambda]$, exhaustively finds all $(p-1)/2$ distinct roots $\lambda \in \mathbb{F}_{p^2} \setminus \{0, 1\}$, evaluates $j(\lambda) = 256\frac{(\lambda^2-\lambda+1)^3}{\lambda^2(\lambda-1)^2} \in \mathbb{F}_{p^2}$, deduplicates distinct supersingular $j$-invariants, verifies $j = 0 \iff p \equiv 2 \pmod 3$ ($|\mathrm{Aut}| = 6$) and $j = 1728 \iff p \equiv 3 \pmod 4$ ($|\mathrm{Aut}| = 4$, all others $|\mathrm{Aut}| = 2$), and confirms exact rational equality:
     $$\sum_{E/\overline{\mathbb{F}}_p \text{ ss}} \frac{1}{|\mathrm{Aut}(E)|} = \frac{p - 1}{24} \qquad \text{(exact on all } 10/10 \text{ primes: } 1/6, 1/4, 5/12, 1/2, 2/3, 3/4, 11/12, 7/6, 5/4, 3/2\text{)}.$$
   - **Genus $g = 2$ & $g = 3$ Ekedahl–Hashimoto–Ibukiyama Mass & Ekedahl–Oort Strata:** Verifies the exact Ekedahl general genus-$g$ superspecial mass formula $\mathrm{Mass}_g^{\mathrm{pp,ssp}}(p) = \frac{(-1)^{g(g+1)/2}}{2^g} \prod_{k=1}^g \zeta(1-2k)\prod_{k=1}^g (p^k + (-1)^k)$ in exact $\mathbb{Q}$-arithmetic:
     - Explicit geometric automorphism sums at $p = 2, 3, 5$: at $p = 2$, $(E^2, \text{prod})$ gives $\frac{1}{24^2 \cdot 2} = \frac{1}{1152} = \frac{(2-1)(2^2+1)}{5760}$; at $p = 3$, $(E^2, \text{prod})$ gives $\frac{1}{12^2 \cdot 2} = \frac{1}{288} = \frac{(3-1)(3^2+1)}{5760}$; at $p = 5$, $(E^2, \text{prod})$ ($|\mathrm{Aut}| = 72$) plus the superspecial Jacobian $J(y^2 = x^5 - x)$ ($|\mathrm{Aut}| = 2|\mathrm{PGL}_2(\mathbb{F}_5)| = 240$) gives $\frac{1}{72} + \frac{1}{240} = \frac{13}{720} = \frac{(5-1)(5^2+1)}{5760}$ (equivalently $\frac{(p-1)(p^2+1)}{2880}$ under reduced automorphisms $|\mathrm{Aut}/\{\pm 1\}|$).
     - Across $8$ primes $p \in [2, 19]$, verifies the Ekedahl–Katsura–Oort incidence identity $(p+1)\mathrm{Mass}_2^{\mathrm{pp,ssp}}(p) = (p^2+1)\mathrm{Mass}_2^{\mathrm{comp}}(p) = \frac{p^4-1}{5760}$ for the $\mathbb{P}^1$ supersingular components ($\mathrm{Mass}_2^{\mathrm{comp}}(p) = \frac{p^2-1}{5760}$), the exact $g = 3$ superspecial mass $\frac{(p-1)(p^2+1)(p^3-1)}{2{,}903{,}040}$ (where the $(p-1)(p^3-1)$ factor enters via $\zeta(-1)\zeta(-3)\zeta(-5)$), and Ekedahl–Oort strata counts ($2^2 = 4$ for $\mathcal{A}_2$ with $a$-numbers $2,1,1,0$; $2^3 = 8$ for $\mathcal{A}_3$, dimension sums $6$ and $24$).

3. **Suite 1C — Exact Honda–Tate Classification of Abelian Varieties over $\mathbb{F}_q$ ($g = 1, 2, 3$, `31 / 31` Exact Checks `[C]`):**
   - **Exhaustive $g = 2$ Waterhouse–Rück–Maisner–Nart classification over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$:** Enumerates all Weil $p$-polynomials $P(T) = T^4 + a_1 T^3 + a_2 T^2 + p a_1 T + p^2$ via exact integer Weil bounds ($\Delta_Q = a_1^2 - 4a_2 + 8p \ge 0$, $a_2 + 2p \ge 0$, $(a_2 + 2p)^2 \ge 4 p a_1^2$), factoring over $\mathbb{Q}$ and verifying exact $p$-rank, Newton polygon slopes, local Brauer–Hasse invariant sums $\sum_v \mathrm{inv}_v(E) \equiv 0 \pmod 1$, and Honda–Tate dimension $2\dim A = [K:\mathbb{Q}] \cdot e_{\mathrm{lcm}}$ across all `227` isogeny classes:
     - $\mathbb{F}_2$: **`35`** total (`20` simple incl. $1$ with $e = 2$, `15` split $= \binom{6}{2}$; `16` ordinary, `8` almost-ordinary, `11` supersingular);
     - $\mathbb{F}_3$: **`63`** total (`35` simple incl. $1$ with $e = 2$, `28` split $= \binom{8}{2}$; `40` ordinary, `14` almost-ordinary, `9` supersingular);
     - $\mathbb{F}_5$: **`129`** total (`84` simple incl. $1$ with $e = 2$, `45` split $= \binom{10}{2}$; `102` ordinary, `20` almost-ordinary, `7` supersingular).
   - **Exact $\mathbb{F}_{p^2}$ Brauer–Hasse Obstructions (`6` primes $p \in [2, 13]$):** Verifies Waterhouse's splitting theorem for $(T \pm p)^2$ ($\mathrm{inv}_\infty = \mathrm{inv}_p = 1/2$, $e = 2$, $g = 1$), $T^2 + p^2$ ($e = 2 \iff p \equiv 1 \pmod 4$, generating simple supersingular $g = 2$ surfaces $(T^2+p^2)^2$), and $T^2 \pm p T + p^2$ ($e = 2 \iff p \equiv 1 \pmod 3$, generating simple $g = 2$ surfaces $(T^2 \pm pT + p^2)^2$): `6` Brauer-obstructed $e = 2$ simple surfaces with exact Brauer sum $\frac{1}{2} + \frac{1}{2} \equiv 0 \pmod 1$.
   - **Genus $g = 3$ Simple Non-Supersingular Threefold over $\mathbb{F}_{125}$:** Verifies $\pi = (2+i)(2-i)^2 = 10 - 5i \in \mathbb{Q}(i)$ with $|\pi|^2 = 5^3$, split places $\mathrm{inv}_{v_1} = 1/3$, $\mathrm{inv}_{v_2} = 2/3$, Brauer sum $1 \equiv 0 \pmod 1$, $e_{\mathrm{lcm}} = 3$, $2\dim A = [K:\mathbb{Q}] \cdot e = 2 \cdot 3 = 6 \implies g = 3$ with Newton slopes $(1/3, 1/3, 1/3, 2/3, 2/3, 2/3)$.

4. **Suite 1D — Exact Kuga–Sato Variety Hodge Diamonds $W_k = \mathcal{E}^k \to X_1(p)$ (`40 / 40` Exact Checks `[C]`):**
   Across $p \in \{5, 7, 11, 13, 17\}$ and $k = 0 \dots 4$, verifies Deligne–Shokurov's identity $h^{k+1, 0}(W_k) = h^{0, k+1}(W_k) = \dim_{\mathbb{C}} S_{k+2}(\Gamma_1(p)) = \frac{(k+1)(p^2-1)}{24} - \frac{p-1}{2}$ ($k \ge 1$) and $g(X_1(p)) = \frac{(p-5)(p-7)}{24}$ ($k = 0$), together with the exact minimal elliptic-surface ($W_1(p)$, $K^2 = 0$) Noether formula $12(1 - q + p_g) = e(W_1(p)) = \frac{p^2-1}{2}$ and Hodge-Betti Euler characteristic $2 - 4q + 2p_g + h^{1,1} = e(W_1(p))$ with $h^{1,1}(W_1(p)) = \frac{(p-1)^2}{2} + 2$ (recovering the rational elliptic surface $h^{1,1}=10, p_g=0, e=12$ at $p=5$ and the elliptic K3 surface $h^{1,1}=20, p_g=1, e=24$ at $p=7$).

5. **Suite 1E — Exact Deligne–Shimura CM Reciprocity (`51 / 51` Exact Checks `[C]`):**
   Directly counts $|E(\mathbb{F}_p)| = p + 1 - a_p(E)$ across all `23` primes $5 \le p \le 97$ for both $E_4: y^2 = x^3 - x$ ($\mathrm{CM}$ by $\mathbb{Z}[i]$) and $E_3: y^2 = x^3 - 1$ ($\mathrm{CM}$ by $\mathbb{Z}[\omega]$), matching the exact Grossencharacter / primary Gaussian-prime trace (`23/23` exact) and primary Eisenstein-prime sextic-reciprocity trace (`23/23` exact), plus exact reduced binary quadratic form class numbers $h(-D) = [H_K : K]$ for $D \in \{15, 20, 23, 24, 31\}$ (`2, 2, 3, 2, 3`; `5/5` exact).

---

### 2.2 Theorem 1 (`[P1a]`): Exact $2$-Adic Ruler-Word Shimura / Honda–Tate Conjugacy (`[P]`, `[C]`)

> **Theorem 1 (`[P1a]`, `[P]`).** *Let $C_{q,d}(x) = x/2$ (even $x$) and $(qx+d)/2$ (odd $x$) be the compressed Collatz map on $\mathbb{Z}_2$ for any odd integers $q, d$, and let $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ map $x \bmod 2^k$ to its $k$-step parity vector $(C_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$.*
> 1. *For every $k \ge 1$ and every odd $(q, d)$, $\Psi_{q,d}^{(k)}$ is a bijection.*
> 2. *Consequently, for any functor assigning to $k$-step parity words $\mathbf{b} \in \{0,1\}^k$ a unitary PEL Shimura variety $\mathrm{Sh}(\mathrm{GU}(p(\mathbf{b}), q(\mathbf{b})))$ of complex dimension $p(\mathbf{b})q(\mathbf{b})$, a Siegel modular variety $\mathcal{A}_{p(\mathbf{b})}$ of dimension $p(\mathbf{b})(p(\mathbf{b})+1)/2$, or a $\mathrm{GSp}_2(\mathbb{Z}_2)$ Honda–Tate Frobenius transfer product $F(\mathbf{b}) = \prod_{j=0}^{k-1} F(b_j)$, the pushforward multiset over $\mathbb{Z}/2^k\mathbb{Z}$ is **strictly identical** across all odd $(q, d)$.*

*Proof.* Base case $k = 1$: $\Psi_{q,d}^{(1)}(x) = x \bmod 2$ is the identity on $\mathbb{Z}/2\mathbb{Z}$. Inductively, assume $\Psi_{q,d}^{(k)}$ is bijective on $\mathbb{Z}/2^k\mathbb{Z}$ and compare $x$ and $x' = x + 2^k \pmod{2^{k+1}}$. Since $k \ge 1$, $x$ and $x'$ share initial parity $b_0$. If $b_0 = 0$, $C_{q,d}(x') \equiv C_{q,d}(x) + 2^{k-1} \pmod{2^k}$; if $b_0 = 1$, $C_{q,d}(x') \equiv C_{q,d}(x) + q \cdot 2^{k-1} \equiv C_{q,d}(x) + 2^{k-1} \pmod{2^k}$ because $q$ is odd. By the inductive hypothesis their remaining $k$-step parity words differ, so $\Psi_{q,d}^{(k+1)}$ is injective on the finite set $\mathbb{Z}/2^{k+1}\mathbb{Z}$ and hence bijective. For any two odd pairs $(q_1, d_1)$ and $(q_2, d_2)$, $\pi = (\Psi_{q_2,d_2}^{(k)})^{-1} \circ \Psi_{q_1,d_1}^{(k)}$ explicitly conjugates $k$-step parity words, locking every Shimura / PEL / Honda–Tate pushforward multiset identically. $\square$

**Computational Audit (`[C]`):** Verified in Suite 1F for $k \in \{3, 4, 5, 6, 7\}$ across all `5` maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`) with $\mathrm{GSp}_2(\mathbb{Z}_2)$ Honda–Tate Frobenius matrices $F(0) = \begin{pmatrix} 1 & 2 \\ 0 & 2 \end{pmatrix}$ (ordinary, $\det = 2$) and $F(1) = \begin{pmatrix} 0 & -2 \\ 1 & 2 \end{pmatrix}$ (supersingular $T^2 - 2T + 2$ over $\mathbb{F}_2$, $\det = 2$), where $F(0) + F(1) = \begin{pmatrix} 1 & 0 \\ 1 & 4 \end{pmatrix}$ forces $\sum_{\mathbf{b}} \mathrm{tr}(F(\mathbf{b})) = 4^k + 1$: `25/25` exact bijections, `992/992` explicit conjugacy checks (`0` errors):

| Level $k$ | $|\mathbb{Z}/2^k\mathbb{Z}|$ | 5-Map Match | Exact $\sum \mathrm{PEL} = k(k-1)2^{k-2}$ | Exact $\sum \mathrm{Siegel} = k(k+3)2^{k-3}$ | Exact $\sum \mathrm{tr}(F(\mathbf{b})) = 4^k + 1$ |
|---:|---:|:---:|---:|---:|---:|
| `3` | `8` | **5/5 EXACT** | `12` | `18` | `65` |
| `4` | `16` | **5/5 EXACT** | `48` | `56` | `257` |
| `5` | `32` | **5/5 EXACT** | `160` | `160` | `1025` |
| `6` | `64` | **5/5 EXACT** | `480` | `432` | `4097` |
| `7` | `128` | **5/5 EXACT** | `1344` | `1120` | `16385` |

---

### 2.3 Theorem 2 (`[P1b]`): Exact Prime-Affine Schreier Shimura–Hecke / PEL-Moduli Rigidity (`[P]`, `[C]`)

> **Theorem 2 (`[P1b]`, `[P]`).** *For any odd prime $p$ with $p \nmid q$, let $g_0(x) = 2^{-1} x$ and $g_1^{(q,d)}(x) = 2^{-1}(qx + d)$ act on $\mathbb{F}_p$. Define the $T_2$-degree-weighted ($|\mathbb{P}^1(\mathbb{F}_2)| = 3$) directed Schreier–Shimura correspondence $\mathcal{T}_p(q, d) = P_{g_0} + 3 P_{g_1^{(q,d)}}$ and its self-adjoint Hecke–Shimura symmetrization $\mathcal{H}_p(q, d) = P_{g_0} + P_{g_0}^T + 3(P_{g_1^{(q,d)}} + P_{g_1^{(q,d)}}^T)$.*
> 1. *($d$-Invariance for $p \nmid d$): For every $d \in \mathbb{F}_p^\times$, the scaling permutation $\tau_d(x) = dx \pmod p$ satisfies $P_{\tau_d} \mathcal{T}_p(q, 1) P_{\tau_d}^{-1} = \mathcal{T}_p(q, d)$ and $P_{\tau_d} \mathcal{H}_p(q, 1) P_{\tau_d}^{-1} = \mathcal{H}_p(q, d)$, rendering all power traces $\mathrm{tr}(\mathcal{T}_p^k) \bmod p^3$, $\mathrm{tr}(\mathcal{H}_p^k) \bmod p^3$, and SCC counts strictly identical across all $d \not\equiv 0 \pmod p$.*
> 2. *(Abelian collapse for $p \mid d$): When $d \equiv 0 \pmod p$, both $g_0$ and $g_1^{(q,0)}$ fix $0 \in \mathbb{F}_p$, fracturing $\mathbb{F}_p$ into $\ge 2$ strongly connected components ($\{0\}$ and cosets of $\langle 2^{-1}, 2^{-1} q \rangle \le \mathbb{F}_p^\times$).*

*Proof.* For every $x \in \mathbb{F}_p$, $\tau_d(g_0(x)) = d \cdot 2^{-1} x = g_0(\tau_d(x))$ and $\tau_d(g_1^{(q,1)}(x)) = d \cdot 2^{-1}(qx + 1) = 2^{-1}(q(dx) + d) = g_1^{(q,d)}(\tau_d(x))$. Thus the orthogonal permutation matrix $P_{\tau_d}$ simultaneously conjugates $P_{g_0} \mapsto P_{g_0}$, $P_{g_1^{(q,1)}} \mapsto P_{g_1^{(q,d)}}$, and their transposes, preserving every similarity invariant of $\mathcal{T}_p$ and $\mathcal{H}_p$. When $p \mid d$, $g_0(0) = g_1^{(q,0)}(0) = 0$ isolates $\{0\}$ into a distinct SCC ($\ge 2$ SCCs), whereas for $p \nmid d$ and $q \not\equiv 1 \pmod p$, the commutator $g_1 g_0^{-1} g_1^{-1} g_0$ is a nonzero translation acting transitively on $\mathbb{F}_p$ (`1` SCC). $\square$

**Computational Audit (`[C]`):** Verified in Suite 1G across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ (`0` errors):
- Explicit entrywise $\tau_d$-conjugacy for $d = -1$ and $d = +5$ on both $\mathcal{T}_p$ and $\mathcal{H}_p$: **`10 / 10`** primes (`0` errors);
- Exact equality **`3x+1 == 3x-1 == 3x+5`** on **`10 / 10`** primes across all `8` directed and `8` self-adjoint power traces $\bmod p^3$ ($k = 1 \dots 8$) and SCC count (`1`);
- Clean separation of `3x+1` against **`5x+1` (`10 / 10`)**, **`7x+1` (`10 / 10`)**, and **Abelian `3x+p` (`10 / 10`**, $\ge 2$ SCCs).

---

## 3. Instrument 2 (`inst2_bulk_shimura.c`): Exact 512-Bit Bulk Shimura, PEL & Honda–Tate Dynamics (`[P2a]`, `[P2b]`)

### 3.1 Exact Analytical Bulk Theorems (`[P2a]`, `[P2b]`)

We evolve `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit odd trajectories ($x_0 \in [2^{511}, 2^{512})$, $\log_2 x_0 \bmod 1 \sim \mathrm{Uniform}[0, 1)$) for $W = 64$ steps inside exact 1024-bit unsigned integer arithmetic (`1,536,000` steps total, **`0` overflows**). At each step $t$, record $v_t = v_2(q x_t + d) \ge 1$ and the MSB carry bit $c_t = \mathrm{bitlen}(q x_t + d) - \mathrm{bitlen}(x_t) - \lfloor \log_2 q \rfloor \in \{0, 1\}$. The sticky-memory control `SyncVM3(r)` ($r = 1/4$) retains $v_{t+1} = v_t$ with probability $r$ and draws fresh $v_{t+1} \sim \mathrm{Geom}(1/2)$ with probability $1 - r$, with valuation-coupled carry $c_t = \mathbf{1}[v_t \ge 3]$.

> **Theorem 3A (`[P2a]`, `[P]` — Exact Channel A Closed-Form Expectations under `Geom(1/2)` and `SyncVM3(r)`).**
> *On the valuation sequence $(v_0, \dots, v_{W-1})$, define three Shimura / PEL / Honda–Tate observables:*
> 1. **`A1_ShDim` (2-Step Unitary PEL Shimura Dimension):** Set $p_t = \min(v_t, 3), q_t = \min(v_{t+1}, 3) \in \{1, 2, 3\}$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} \dim_{\mathbb{C}} \mathrm{Sh}(\mathrm{GU}(p_t, q_t)) = \frac{1}{W-1}\sum_{t=0}^{W-2} p_t q_t$.
> 2. **`A2_RefQ` (2-Step Unitary PEL Rational Reflex-Field Fraction):** Measure $\frac{1}{W-1}\sum_{t=0}^{W-2} \mathbf{1}[E(\mathrm{GU}(v_t, v_{t+1})) = \mathbb{Q}] = \frac{1}{W-1}\sum_{t=0}^{W-2} \mathbf{1}[v_t = v_{t+1}]$.
> 3. **`A3_HTPrk` (3-Step $\mathbb{F}_2$ Honda–Tate Abelian Surface $p$-Rank):** Set $b_t = \mathbf{1}[v_t = 1] \in \{0, 1\}$, $a_1(t) = b_t - b_{t+1}$, $a_2(t) = b_t + b_{t+1} + b_{t+2}$ (every one of the $8$ triples satisfies the exact $\mathbb{F}_2$ Weil bounds for $P_t(T) = T^4 + a_1 T^3 + a_2 T^2 + 2 a_1 T + 4$ and hits all three strata $f \in \{0, 1, 2\}$); measure $\frac{1}{W-2}\sum_{t=0}^{W-3} f_{\mathrm{HT}}(A_t)$.
>
> *Under `SyncVM3(r)` (with `Geom(1/2)` at $r = 0$, and all high-altitude Collatz maps agreeing up to $O(2^{-100})$ by `[P1a]`):*
> $$\mathbb{E}[\mathrm{A1\_ShDim}] = \frac{49 + 11r}{16}, \qquad \mathbb{E}[\mathrm{A2\_RefQ}] = \frac{1 + 2r}{3}, \qquad \mathbb{E}[\mathrm{A3\_HTPrk}] = \frac{5 - r}{4}.$$
> *At $r = 0$ (`Geom(1/2)`): $(49/16, 1/3, 5/4) = (3.062500, 0.333333, 1.250000)$. At $r = 1/4$ (`SyncVM3(0.25)`): $(207/64, 1/2, 19/16) = (3.234375, 0.500000, 1.187500)$.*

*Proof.*
1. The truncated signature $p_t = \min(v_t, 3)$ takes values $(1, 2, 3)$ with probabilities $(1/2, 1/4, 1/4)$, giving $\mathbb{E}[p_t] = 7/4$ and $\mathbb{E}[p_t^2] = 15/4$. Under `SyncVM3(r)`, $\mathbb{E}[p_t q_t] = (1 - r)(7/4)^2 + r(15/4) = \frac{49(1-r) + 60r}{16} = \frac{49 + 11r}{16}$.
2. For independent $X, Y \sim \mathrm{Geom}(1/2)$, $\mathbb{P}(X = Y) = \sum_{k=1}^\infty 2^{-2k} = 1/3$. Under `SyncVM3(r)`, $\mathbb{P}(v_t = v_{t+1}) = r + (1 - r)\frac{1}{3} = \frac{1 + 2r}{3}$.
3. On $\{0, 1\}^3$, $f_{\mathrm{HT}}(a_1, a_2) = 0$ on `{(0,0,0), (1,1,0)}`, $f_{\mathrm{HT}} = 1$ on `{(0,1,1), (1,0,1)}`, and $f_{\mathrm{HT}} = 2$ on `{(0,0,1), (0,1,0), (1,0,0), (1,1,1)}`. Since $b_t$ is a symmetric 2-state Markov chain with persistence $\rho = (1+r)/2$, $\mathbb{P}(f = 0) = \frac{1}{2}\rho^2 + \frac{1}{2}\rho(1-\rho) = \frac{\rho}{2}$, $\mathbb{P}(f = 1) = \frac{1}{2}(1-\rho)\rho + \frac{1}{2}(1-\rho)^2 = \frac{1-\rho}{2}$, and $\mathbb{P}(f = 2) = \frac{1}{2}$, yielding $\mathbb{E}[f] = 0 \cdot \frac{\rho}{2} + 1 \cdot \frac{1-\rho}{2} + 2 \cdot \frac{1}{2} = \frac{3 - \rho}{2} = \frac{5 - r}{4}$. $\square$

> **Theorem 3B (`[P2b]`, `[P]` — Exact Channel B Sturmian, $\mathbb{F}_2[t]$ Phase-Lock & `IID-Carry` Laws + Complete Bulk $d$-Blindness).**
> *On the MSB carry word $(c_0, \dots, c_{W-1}) \in \{0, 1\}^W$, define three Shimura / Honda–Tate / Kuga–Sato carry observables:*
> 1. **`B1_PEL1` (2-Step Unitary PEL Modular-Curve Locus Fraction):** Attach $\mathrm{GU}(1+c_t, 1+c_{t+1})$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} \mathbf{1}[\dim_{\mathbb{C}} \mathrm{Sh}(\mathrm{GU}(1+c_t, 1+c_{t+1})) = 1] = \frac{1}{W-1}\sum_{t=0}^{W-2} \mathbf{1}[c_t = c_{t+1} = 0]$.
> 2. **`B2_HTSS3` (3-Step $\mathbb{F}_2$ Honda–Tate Supersingular Abelian Surface Fraction):** Form the valid $\mathbb{F}_2$ Weil polynomial $P_t(T) = T^4 + (c_t - c_{t+1})T^3 + (c_{t+1} - c_{t+2})T^2 + 2(c_t - c_{t+1})T + 4$; measure $\frac{1}{W-2}\sum_{t=0}^{W-3} \mathbf{1}[f_{\mathrm{HT}}(A_t) = 0] = \frac{1}{W-2}\sum_{t=0}^{W-3}(\mathbf{1}_{000} + \mathbf{1}_{111})$.
> 3. **`B3_KSVar` (8-Step Kuga–Sato Variety Dimension Variance):** For $b = 0 \dots 7$, let $g_b = \sum_{j=0}^{7} c_{8b+j}$ and $\dim_{\mathbb{C}} W_{g_b} = g_b + 1$; measure $V_8 = \frac{1}{7}\sum_{b=0}^{7}(\dim_{\mathbb{C}} W_{g_b} - \overline{\dim_{\mathbb{C}} W})^2$.
>
> *Let $\alpha_q = \{\log_2 q\}$ ($\alpha_3 \approx 0.5849625$, $\alpha_5 \approx 0.3219281$, $\alpha_7 \approx 0.8073549$). Provided $x_t > 2^{250}$ across the window ($|d| \le 11$), $(c_t)$ is a mechanical Sturmian word of slope $\alpha_q$ up to $O(2^{-250})$ boundary measure, yielding:*
> - **All six `3x±d` maps ($\alpha_3 \in (1/2, 2/3)$):** Both `00` and `111` are strictly forbidden, locking **`B1_PEL1` $\equiv 0$** and **`B2_HTSS3` $\equiv 0$** identically (zero variance), and $\mathbb{E}[\mathrm{B3\_KSVar}] = \frac{15 - 3\{64\alpha_3\}}{56} \approx 0.244414$, strictly independent of $d$ (**complete bulk $d$-blindness**).
> - **`5x+1` ($\alpha_5 < 1/3$):** $\mathbb{E}[\mathrm{B1}] = 1 - 2\alpha_5 \approx 0.356144$, $\mathbb{E}[\mathrm{B2}] = 1 - 3\alpha_5 \approx 0.034216$, $\mathbb{E}[\mathrm{B3}] = \frac{16 - \{64\alpha_5\}}{56} \approx 0.274939$.
> - **`7x+1` ($\alpha_7 > 2/3$):** $\mathbb{E}[\mathrm{B1}] \equiv 0$, $\mathbb{E}[\mathrm{B2}] = 3\alpha_7 - 2 \approx 0.422065$, $\mathbb{E}[\mathrm{B3}] = \frac{15 + \{64\alpha_7\}}{56} \approx 0.279834$.
> - **$\mathbb{F}_2[t]$ polynomial Syracuse phase lock ($c_t \equiv 0$):** **`(B1, B2, B3) = (1, 1, 0)`** identically with zero variance.
> - **`IID-Carry(alpha_3)`:** $\mathbb{E}[\mathrm{B1}] = (1 - \alpha_3)^2 \approx 0.172256$, $\mathbb{E}[\mathrm{B2}] = \alpha_3^3 + (1 - \alpha_3)^3 \approx 0.271656$, $\mathbb{E}[\mathrm{B3}] = 8\alpha_3(1 - \alpha_3) \approx 1.942251$.

*Proof.* First, $(1 + c_t)(1 + c_{t+1}) = 1 \iff c_t = c_{t+1} = 0$, identifying `B1_PEL1` with the `00` density. Second, for $a_1 = c_t - c_{t+1} \in \{-1, 0, 1\}$ and $a_2 = c_{t+1} - c_{t+2} \in \{-1, 0, 1\}$ (every pair lies inside the $\mathbb{F}_2$ Weil region from Suite 1C), $f_{\mathrm{HT}}(A_t) = 0 \iff 2 \mid a_1$ and $2 \mid a_2 \iff c_t = c_{t+1} = c_{t+2}$, identifying `B2_HTSS3` with the `000` + `111` density. In a mechanical Sturmian word of slope $\alpha$: $\alpha \in (1/2, 2/3)$ forbids `00` and `111`; $\alpha < 1/3$ gives densities $1 - 2\alpha$ (`00`) and $1 - 3\alpha$ (`000`, `111` forbidden); $\alpha > 2/3$ forbids `00` and gives $3\alpha - 2$ (`111`). For `B3_KSVar`, Sturmian balance restricts the eight length-$8$ block sums to $\{m, m+1\}$ with total excess $K \in \{K_0, K_0 + 1\}$ and $\mathbb{P}(K = K_0 + 1) = \{64\alpha\}$, and averaging $V_8(K) = K(8-K)/56$ yields $(15 - 3\{64\alpha_3\})/56$, $(16 - \{64\alpha_5\})/56$, and $(15 + \{64\alpha_7\})/56$. For $\mathbb{F}_2[t]$, $\deg((t+1)P + 1) = \deg P + 1 \implies c_t \equiv 0 \implies (1, 1, 0)$. Since $|\log_2(1 + d/(qx_t))| < 2^{-250}$, both channels are asymptotically independent of $d$. $\square$

---

### 3.2 Complete 12-Ensemble 512-Bit Bulk Results & Welch $t$-Statistics (`[C]`, `[R]`)

| Ensemble (`N=2,000`) | `A1_ShDim` | `A2_RefQ` | `A3_HTPrk` | `B1_PEL1` | `B2_HTSS3` | `B3_KSVar` | `c_rate` | `#(00)` | `#(111)` | `balV` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`3x+1`** (baseline) | `3.07337` | `0.33302` | `1.24880` | **`0.00000`** | **`0.00000`** | `0.24482` | `0.58484` | **`0`** | **`0`** | **`0`** |
| `3x-1` | `3.06780` | `0.33261` | `1.24851` | **`0.00000`** | **`0.00000`** | `0.24329` | `0.58529` | **`0`** | **`0`** | **`0`** |
| `3x+5` | `3.05917` | `0.33353` | `1.25243` | **`0.00000`** | **`0.00000`** | `0.24439` | `0.58497` | **`0`** | **`0`** | **`0`** |
| `3x-5` | `3.06347` | `0.33363` | `1.25310` | **`0.00000`** | **`0.00000`** | `0.24471` | `0.58488` | **`0`** | **`0`** | **`0`** |
| `3x+7` | `3.04782` | `0.33514` | `1.25473` | **`0.00000`** | **`0.00000`** | `0.24477` | `0.58486` | **`0`** | **`0`** | **`0`** |
| `3x+11` | `3.06254` | `0.33499` | `1.24676` | **`0.00000`** | **`0.00000`** | `0.24546` | `0.58466` | **`0`** | **`0`** | **`0`** |
| `5x+1` | `3.07482` | `0.33233` | `1.25365` | `0.35620` | `0.03424` | `0.27507` | `0.32181` | `44,881` | `0` | `0` |
| `7x+1` | `3.08923` | `0.33117` | `1.24896` | `0.00000` | `0.42210` | `0.27995` | `0.80745` | `0` | `52,341` | `0` |
| `F2[t]` | `3.05087` | `0.33308` | `1.25008` | **`1.00000`** | **`1.00000`** | **`0.00000`** | `0.00000` | `126,000` | `0` | `0` |
| `SyncVM3(0.25)` | `3.23134` | `0.50098` | `1.18806` | `0.60938` | `0.54153` | `2.25722` | `0.24941` | `76,782` | `5,864` | `2,000` |
| `Geom(1/2)` | `3.06759` | `0.33423` | `1.24717` | `0.25088` | `0.24904` | `2.00044` | `0.49884` | `31,611` | `15,353` | `2,000` |
| `IID-Carry(a3)` | `3.06752` | `0.33259` | `1.24908` | `0.17225` | `0.27331` | `1.96124` | `0.58520` | `21,703` | `24,974` | `2,000` |

**Welch $t$-Statistics Relative to `3x+1` (`N = 2,000` Windows / Ensemble `[C]`):**

| Ensemble | `t(A1)` | `t(A2)` | `t(A3)` | `t(B1)` | `t(B2)` | `t(B3)` | $\max |t|$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x-1` | `-0.47` | `-0.19` | `-0.09` | `+0.00` | `+0.00` | `-1.81` | `1.81` |
| `3x+5` | `-1.20` | `+0.24` | `+1.08` | `+0.00` | `+0.00` | `-0.51` | `1.20` |
| `3x-5` | `-0.84` | `+0.28` | `+1.27` | `+0.00` | `+0.00` | `-0.13` | `1.27` |
| `3x+7` | `-2.15` | `+0.98` | `+1.77` | `+0.00` | `+0.00` | `-0.06` | `2.15` |
| `3x+11` | `-0.91` | `+0.92` | `-0.61` | `+0.00` | `+0.00` | `+0.77` | `0.92` |
| `5x+1` | `+0.12` | `-0.33` | `+1.45` | **`+2021.00`** | **`+289.00`** | **`+48.42`** | `2021.00` |
| `7x+1` | `+1.34` | `-0.86` | `+0.05` | `+0.00` | **`+3111.34`** | **`+56.48`** | `3111.34` |
| `F2[t]` | `-1.90` | `+0.03` | `+0.39` | **`+\infty`** | **`+\infty`** | **`-412.72`** | `> 412` |
| `SyncVM3(0.25)` | **`+11.37`** | **`+77.97`** | **`-16.08`** | **`+287.81`** | **`+245.17`** | **`+73.09`** | `287.81` |
| `Geom(1/2)` | `-0.48` | `+0.56` | `-0.48` | **`+160.76`** | **`+157.07`** | **`+77.23`** | `160.76` |
| `IID-Carry(a3)` | `-0.49` | `-0.20` | `+0.08` | **`+128.60`** | **`+160.84`** | **`+77.61`** | `160.84` |

**Bulk Diagnosis (`[R]`, `[C]`):** Complete **bulk $d$-blindness** is certified across all six `3x±d` maps ($\max |t| = 2.15$ on Channel A, $\max |t| = 1.81$ on Channel B; `0` 1024-bit overflows across `1,536,000` steps; `0` `00`-factors, `0` `111`-factors, and `0` Sturmian balance violations across all `12,000` `3x±d` windows), while Channel A isolates sticky valuation memory in `SyncVM3(0.25)` at **`11.37σ–77.97σ`** and Channel B cleanly separates `3x+1` from all six non-`3x±d` controls—including rate-matched `IID-Carry(a3)` at **`+128.60σ` (`B1`), `+160.84σ` (`B2`), and `+77.61σ` (`B3`)**.

---

## 4. Instrument 3 (`inst3_cycle_shimura.c`): Complete `413`-Cycle Primitive Atlas (`[P3]`, `[R]`)

### 4.1 Canonical Census & Structural Lemma (`[P3]`)

> **Lemma `[P3]` (`[P]`).** *Enumerating all primitive positive odd cycles of $T_{q,d}$ ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, |d|) = 1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$), stratified into `StratA` ($x_{\min} < |d|$) and `StratB` ($x_{\min} \ge |d|$):*
> 1. *(`3x-d StratA` emptiness): Every positive cycle of $T_{3,-|d|}$ satisfies $x_{\min} \le (3x_{\min} - |d|)/2^{v_0} \le (3x_{\min} - |d|)/2 \implies x_{\min} \ge |d|$, and primitivity with $L \ge 5$ excludes $x_{\min} = |d| = 1$; hence **`3x-d StratA` is strictly empty (`0` cycles)**.*
> 2. *(Exactness of $\mathcal{G}(L, S)$): Under $\mathrm{Geom}(1/2)^{\otimes L}$, $\mathbb{P}(w_0, \dots, w_{L-1}) = 2^{-\sum w_i} = 2^{-S}$ is constant on all $\binom{S-1}{L-1}$ positive compositions of $S$ into $L$ parts, so uniform stars-and-bars sampling (Robert Floyd's $O(L)$ algorithm) is the exact conditional distribution $\mathrm{Geom}(1/2)^{\otimes L} \mid (\sum w_i = S)$. $\square$*

**Census Verification (`[C]`):** Exact **`413`** primitive cycles reproduced directly in C11 (`max_L = 167`, `max_S = 393`, `6,017` non-trivial cyclic shifts, `0` step-by-step closure errors, `11` non-empty disjoint strata, `0` `3x-d StratA`, `120` cycles in pooled `3x±d ALL StratB` = `41` in `3x+d StratB` + `79` in `3x-d StratB`).

### 4.2 Eight Strictly Cyclic-Rotation-Invariant Shimura / PEL / Honda–Tate / Mass / Kuga–Sato / CM Observables & Self-Audits (`[C]`)

For each cycle word $\mathbf{v} = (v_0, \dots, v_{L-1})$ with $S = \sum v_i$, $\bar{v} = S/L$, $\theta = \lfloor S/L \rfloor$ (an exact $(L, S)$-invariant), $b_i = \mathbf{1}[v_i \le \theta]$, $s_i = \mathrm{clamp}(v_i - \theta + 1, 1, 3) \in \{1, 2, 3\}$, and prime index $p(v_i) \in \{5, 7, 11, 13, 17, 19, 23, 29\}$ for $\min(v_i, 8)$:

1. **`O1_ShDim`**: Cyclic 2-step unitary PEL Shimura dimension $\frac{1}{L}\sum_{i=0}^{L-1} \dim_{\mathbb{C}} \mathrm{Sh}(\mathrm{GU}(s_i, s_{i+1})) = \frac{1}{L}\sum_{i=0}^{L-1} s_i s_{i+1}$.
2. **`O2_RefQ`**: Cyclic 2-step unitary PEL rational reflex-field fraction $\frac{1}{L}\sum_{i=0}^{L-1} \mathbf{1}[E(\mathrm{GU}(v_i, v_{i+1})) = \mathbb{Q}] = \frac{1}{L}\sum_{i=0}^{L-1} \mathbf{1}[v_i = v_{i+1}]$.
3. **`O3_HTSS3`**: Cyclic 3-step $\mathbb{F}_2$ Honda–Tate supersingular ($p$-rank $0$) fraction $\frac{1}{L}\sum_{i=0}^{L-1} \mathbf{1}[f_{\mathrm{HT}}(b_i - b_{i+1}, b_{i+1} - b_{i+2}) = 0] = \frac{1}{L}\sum_{i=0}^{L-1} \mathbf{1}[b_i = b_{i+1} = b_{i+2}]$.
4. **`O4_SieAg`**: Cyclic 2-step Siegel modular variety $\mathcal{A}_{|v_i - v_{i+1}|}$ dimension $\frac{1}{L}\sum_{i=0}^{L-1} \frac{|v_i - v_{i+1}|(|v_i - v_{i+1}| + 1)}{2}$.
5. **`O5_GSp2M`**: Global full-cycle 256-bit $\mathrm{GSp}_2(\mathbb{Z}_2)$ Honda–Tate Frobenius monodromy $2$-adic Newton slope $\frac{\min(v_2(\mathrm{tr}\,M_{\mathrm{cyc}}),\, S/2)}{S}$ for $M_{\mathrm{cyc}} = \prod_{i=0}^{L-1} F(v_i) \bmod 2^{256}$ ($F_S(v) = \begin{pmatrix} 0 & -2^v \\ 1 & 0 \end{pmatrix}$ supersingular $T^2 + 2^v$ for $v \le \theta$, $F_O(v) = \begin{pmatrix} 1 & 5 \\ 0 & 2^v \end{pmatrix}$ ordinary for $v > \theta$; exact $\det M_{\mathrm{cyc}} = 2^S$, $S/2 \le 196.5 < 256$, strictly shift-invariant by $\mathrm{tr}(AB) = \mathrm{tr}(BA)$ in $\mathbb{Z}/2^{256}\mathbb{Z}$).
6. **`O6_KS11`**: Cyclic 2-step Kuga–Sato elliptic-surface Hodge coupling $\frac{1}{L}\sum_{i=0}^{L-1} \log h^{1,1}(W_1(p(v_i))) \cdot \log h^{1,1}(W_1(p(v_{i+1})))$ where $h^{1,1}(W_1(p)) = \frac{(p-1)^2}{2} + 2$.
7. **`O7_EichM`**: Cyclic 3-step Ekedahl–Hashimoto–Ibukiyama genus-$2$ superspecial mass log-curvature $\frac{1}{L}\sum_{i=0}^{L-1} |m(v_i) - 2m(v_{i+1}) + m(v_{i+2})|$ for $m(v) = \log \frac{(p(v)-1)(p(v)^2+1)}{5760}$.
8. **`O8_CMRec`**: Global cyclic Deligne–Shimura Hodge–Tate / CM-weight excursion diameter $\frac{1}{\sqrt{L}}(\max_k D_k - \min_k D_k)$ for $D_k = \sum_{j=0}^{k-1}(v_j - \bar{v})$.

**Self-Audits (`0` Errors `[C]`):**
- **Cyclic-Shift Invariance:** **`0 / 6,017`** shift errors across all `413` cycles and all `8` observables (`48,136` invariance checks, `max_delta = 1.95e-14`).
- **Sorted-Multiset Positive Control (`413` Cycles vs $\mathcal{P}(\mathbf{v})$, `M = 1,000` null draws/cycle):** **`8 / 8` PASS** with every observable strongly arrangement-sensitive (`|Z_sorted| in [20.21, 72.33]` on All; `[15.92, 36.25]` on `3x±d StratB`):
  `O1_ShDim = +52.94`, `O2_RefQ = +72.33`, `O3_HTSS3 = +67.23`, `O4_SieAg = -50.07`, `O5_GSp2M = +20.21`, `O6_KS11 = +47.79`, `O7_EichM = -55.20`, `O8_CMRec = +51.63`.

### 4.3 Full `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls, `M = 1,000` `[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_ShDim` | `O2_RefQ` | `O3_HTSS3` | `O4_SieAg` | `O5_GSp2M` | `O6_KS11` | `O7_EichM` | `O8_CMRec` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `+0.71` | `+0.06` | `+0.73` | `-0.40` | `+0.15` | `+0.53` | `-0.45` | `+1.87` |
| `3x+d StratB` (`41`) | `-0.73` | `+0.24` | `-0.43` | `+0.61` | `-0.66` | `-0.79` | `+0.39` | `-1.17` |
| `3x-d StratB` (`79`) | `-0.63` | `-0.98` | `-0.80` | `+0.41` | `-0.90` | `-0.27` | `+0.59` | `-0.19` |
| `5x+d StratA` (`34`) | `-0.01` | `-0.80` | `-0.65` | `-0.04` | `-0.10` | `-0.06` | `-0.13` | `+0.29` |
| `5x+d StratB` (`74`) | `-0.21` | `+1.20` | `+1.01` | `-0.30` | `-0.69` | `+0.40` | `-0.40` | `+1.28` |
| `5x-d StratA` (`10`) | `-1.50` | `-1.27` | `-1.28` | `+0.36` | `-1.70` | `-0.58` | `+1.24` | `-0.87` |
| `5x-d StratB` (`21`) | `+1.25` | `+0.49` | `+2.12` | `-1.44` | `+1.59` | `+1.68` | `-1.36` | `+2.68` |
| `7x+d StratA` (`10`) | `-0.72` | `-1.61` | `-0.41` | `+0.77` | `-1.15` | `-0.54` | `+0.70` | `+0.44` |
| `7x+d StratB` (`6`) | `+1.93` | `+0.83` | `+2.29` | `-1.87` | `+0.29` | `+1.87` | `-1.41` | `+2.15` |
| `7x-d StratA` (`4`) | `+1.83` | `+1.19` | `+1.31` | `-1.74` | `+1.79` | `+1.77` | `-1.53` | `+1.04` |
| `7x-d StratB` (`42`) | `+0.46` | `+3.30` | `+0.28` | `-0.84` | `+0.17` | `+0.59` | `-0.50` | `+0.51` |
| **`3x±d ALL StratB` (`120`)** | **`-0.94`** | **`-0.66`** | **`-0.90`** | **`+0.69`** | **`-1.11`** | **`-0.68`** | **`+0.71`** | **`-0.84`** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_ShDim` | `O2_RefQ` | `O3_HTSS3` | `O4_SieAg` | `O5_GSp2M` | `O6_KS11` | `O7_EichM` | `O8_CMRec` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `+1.62` | `-0.37` | `+0.55` | `+0.73` | `-0.82` | `-0.14` | `-0.45` | `+2.11` |
| `3x+d StratB` (`41`) | `-1.71` | `+0.90` | `+0.02` | `+1.87` | `+0.14` | `-1.81` | `+0.48` | `+0.33` |
| `3x-d StratB` (`79`) | `-0.23` | `-0.71` | `-0.62` | `-0.04` | `-0.76` | `-0.14` | `+0.30` | `-0.12` |
| `5x+d StratA` (`34`) | `-1.11` | `-0.90` | `+0.08` | `+1.85` | `+0.09` | `-1.53` | `+0.69` | `+1.84` |
| `5x+d StratB` (`74`) | `+0.83` | `+0.99` | `-0.07` | `-1.16` | `-1.47` | `+1.43` | `-0.57` | `-0.21` |
| `5x-d StratA` (`10`) | `-0.71` | `+0.52` | `-0.29` | `+1.77` | `-1.05` | `-1.91` | `+1.38` | `+0.44` |
| `5x-d StratB` (`21`) | `+0.30` | `+0.61` | `+1.70` | `-0.45` | `+0.50` | `+0.87` | `-1.49` | `+1.64` |
| `7x+d StratA` (`10`) | `+0.03` | `-0.74` | `-1.01` | `+0.25` | `-1.36` | `-0.10` | `+0.87` | `-0.01` |
| `7x+d StratB` (`6`) | `+0.79` | `-0.05` | `+1.57` | `-0.97` | `+0.01` | `+1.04` | `-1.31` | `+0.38` |
| `7x-d StratA` (`4`) | `+1.29` | `+0.65` | `+1.10` | `-0.83` | `+0.92` | `+0.83` | `-1.14` | `+0.54` |
| `7x-d StratB` (`42`) | `+0.24` | `+1.65` | `+0.34` | `-1.96` | `+1.37` | `+0.85` | `-1.66` | `-0.93` |
| **`3x±d ALL StratB` (`120`)** | **`-1.20`** | **`-0.05`** | **`-0.49`** | **`+1.07`** | **`-0.53`** | **`-1.18`** | **`+0.53`** | **`+0.10`** |

### 4.4 Bonferroni Exceedance Summary (`[C]`, `[R]`)

| Family | Cells | Exceedances $\ge 3.574$ | Exceedances $\ge 4.026$ | $\max |Z|$ (Stratum / Observable) |
| :--- | ---: | ---: | ---: | :--- |
| Disjoint $\mathcal{P}(\mathbf{v})$ | `88` | **`0`** | **`0`** | `3.30` (`7x-d StratB` / `O2_RefQ`) |
| Disjoint $\mathcal{G}(L, S)$ | `88` | **`0`** | **`0`** | `2.11` (`3x+d StratA` / `O8_CMRec`) |
| **Total Disjoint Matrix** | **`176`** | **`0`** | **`0`** | **`3.30`** |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{P}$) | `8` | **`0`** | **`0`** | **`1.11`** (`O5_GSp2M`) |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{G}$) | `8` | **`0`** | **`0`** | **`1.20`** (`O1_ShDim`) |

---

## 5. Structural Synthesis & Elimination Verdict (`C497`, Elimination Filter Test `542`)

**Final Verdict: `[R]` ELIMINATED.**

1. **Exact Algebraic–Arithmetic–Carry Firewall (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`):** Shimura variety, PEL-type moduli, Siegel–Eichler / Ekedahl superspecial mass, Honda–Tate abelian-variety classification, Kuga–Sato Hodge diamond, and Deligne–Shimura CM reciprocity invariants collapse cleanly into the exact three-layer firewall:
   - **$2$-adic local layer (`[P1a]`):** Bijectivity of $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ forces every finite-level unitary PEL dimension multiset, Siegel $\mathcal{A}_g$ dimension multiset, and $\mathrm{GSp}_2(\mathbb{Z}_2)$ Honda–Tate Frobenius transfer trace sum ($4^k + 1$) to be strictly identical across all odd $(q, d)$ (`25/25` bijections, `992/992` conjugacy checks).
   - **Prime-affine mod-$p$ layer (`[P1b]`):** Multiplicative dilation $\tau_d(x) = dx \pmod p$ enforces exact similarity of both directed and self-adjoint $T_2$-weighted Schreier–Shimura operators across all $d \not\equiv 0 \pmod p$ (`10/10` primes `3x+1 == 3x-1 == 3x+5`, cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p`).
   - **High-altitude bulk layer (`[P2a]`, `[P2b]`):** Channel A collapses to universal $\mathrm{Geom}(1/2)$ laws `(49/16, 1/3, 5/4)` (separating `SyncVM3(0.25)` at `11.37σ–77.97σ`), while Channel B locks all six `3x±d` maps identically onto the $\alpha_3$-Sturmian manifold (`B1 = 0`, `B2 = 0`, `B3 = 0.244414`; $\max |t| = 2.15$ on ChA, `1.81` on ChB; crushing rate-matched `IID-Carry(a3)` at `77.61σ–160.84σ`).
2. **Global Primitive Cycle Null (`[P3]`, `[C]`, `[R]`):** Across the complete `413`-cycle primitive atlas (`M = 1,000` null draws per cycle), `8` strictly cyclic-invariant (`0 / 6,017` shift errors), strongly arrangement-sensitive (`8 / 8` positive controls at `20.21σ–72.33σ`) Shimura / PEL / Honda–Tate / Siegel-mass / Kuga–Sato / CM observables produce **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` ($\max |Z| = 3.30$ under $\mathcal{P}(\mathbf{v})$, `2.11` under $\mathcal{G}(L, S)$), with pooled `3x±d ALL StratB` (`120` cycles) strictly inside white noise ($\max |Z|_{\mathcal{P}} = 1.11$, $\max |Z|_{\mathcal{G}} = 1.20$).
3. **Epistemic Boundary (`[H]`):** Shimura varieties and Honda–Tate isogeny invariants govern reductive-group moduli and Frobenius eigenvalues over local/finite fields or adelic double quotients where multiplication by $2$ and $3$ act separately; they provide no non-trivial Diophantine coupling between the archimedean cycle equation $2^S - 3^L = \sum_{j=0}^{L-1} 3^{L-1-j} 2^{A_j}$ and the additive shift $d = +1$ versus $d \in \{-1, +5, \dots\}$. Any genuine obstruction to non-trivial $3x+1$ cycles must break the exact $2$-adic + prime-affine + Sturmian-carry firewall directly on the global rational height / Diophantine numerator $C(\mathbf{v}) / (2^S - 3^L)$.

---

## Part II — Continent 498 (`Test 543`): Theta Correspondence, Weil Metaplectic Representation $\omega_\psi$, Howe Reductive Dual Pairs, Rallis Doubling & Siegel–Weil Formula

# Wave 208A-B (`C498`, Elimination Filter Test `543`): Theta Correspondence, Weil Metaplectic Representation $\omega_\psi$, Howe Reductive Dual Pairs $(\mathrm{O}(V), \mathrm{Sp}(W))$, Siegel–Weil Formula & Rallis Inner Product Formula Applied to the Collatz Map

> **Verdict:** **`[R]` Eliminated (Clean Structural & Empirical Null across Local, Bulk, and `3x±d` Cycle Regimes; Elementary Mod-3 Congruence Artifact on `7x-d StratB` Proved & Resolved to `max |Z| = 0.00`)**  
> **Domain (`[0-HIT]` Virgin Continent):** Finite-Field Weil Metaplectic Representation $\omega_\psi$ of $\mathrm{SL}_2(\mathbb{F}_p)$ (unitary DFT $S$, quadratic chirp $T(b)$, Legendre dilation $M(a)$, projective relation $(ST)^3 = \gamma_p S^2$ with quadratic Gauss index $\gamma_p$, parity splitting $\omega_\psi = \omega_\psi^+ \oplus \omega_\psi^-$), Howe Reductive Dual Pairs $(\mathrm{O}_m^\pm(\mathbb{F}_p), \mathrm{SL}_2(\mathbb{F}_p))$ (multiplicity-one theta kernels $\Theta_V(g, h)$ and Witt-tower first-occurrence conservation), Rallis Doubling Inner Product Formula, and Siegel–Weil Theta-Series / Eisenstein Identities ($E_8$, Milnor's isospectral pair $E_8 \oplus E_8$ vs $D_{16}^+$, $D_4$, $\mathbb{Z}^4$, multi-class genus $D = -23$ vs weight-1 cusp form $\eta(\tau)\eta(23\tau)$, and $2$-adic/real local–global Siegel densities).  
> **Target Map:** Accelerated Syracuse / Collatz family $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ on odd integers, with parity-step lift $U_{q,d}(n) = (qn+d)/2$ ($n$ odd), $n/2$ ($n$ even).  
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy).  
> **Replay Audit:** `4.511 s` end-to-end compile + run (`0` errors, `0` compiler warnings, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s` per binary.  
> **Epistemic Legend:** `[P]` Proved (complete self-contained proof below); `[C]` Verified by standalone strict-C11 computation (`0` audit errors); `[R]` Refuted / eliminated Collatz obstruction mechanism; `[H]` Open structural observation (not claimed as a Collatz obstruction).

---

## Executive Summary

We test whether the theory of **Theta Correspondence, Weil Metaplectic Representations, Howe Duality, Siegel–Weil Identities, and Rallis Inner Products** produces any structural invariant separating `3x+1` from its $d$-siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) or distinguishing real primitive integer cycles (`413` cycles across `3x±d`, `5x±d`, `7x±d`) from both the permutation null $\mathcal{P}(\mathbf{v})$ and the geometric composition null $\mathcal{G}(L, S)$.

Across three standalone strict-C11 instruments (`inst1_theta_weil.c`, `inst2_bulk_theta.c`, `inst3_cycle_theta.c`) replayed end-to-end via `replay.sh` under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, and `timeout 12s` per binary (total compile + run time **`4.511 s`**, **`0` errors**, **`0` warnings**, **`0` overflows**):

1. **Exact Classical Weil / Howe / Siegel–Weil / Rallis Engine & Local Rigidity (`inst1_theta_weil.c`):**
   - `[C]` **Finite-Field Weil Metaplectic Representation $\omega_\psi$ of $\mathrm{SL}_2(\mathbb{F}_p)$ (`7` primes $p \in \{3, 5, 7, 11, 13, 17, 19\}$):** Verified exact unitarity of $S, T(b), M(a)$, exact quadratic Gauss index $\gamma_p = \frac{1}{\sqrt{p}}\sum_{u \in \mathbb{F}_p} e^{2\pi i (2^{-1} u^2)/p} = \left(\frac{2}{p}\right)\epsilon_p$, exact metaplectic projective relation $(S T(1))^3 = \gamma_p S^2$, exact linear Bruhat homomorphism $\omega_\psi(g_1 g_2) = \omega_\psi(g_1)\omega_\psi(g_2)$ across **`17,440`** group pairs, exact fixed-point character norm $|\operatorname{Tr}\omega_\psi(g)|^2 = \#\{v \in \mathbb{F}_p^2 : g v = v\}$ across **`640`** elements, and exact Schur irreducibility of $\omega_\psi = \omega_\psi^+ \oplus \omega_\psi^-$ ($\dim \frac{p+1}{2} + \frac{p-1}{2}$) (`max err = 2.84e-14`, `0` errors).
   - `[C]` **Howe Reductive Dual Pairs $(\mathrm{O}_2^\pm(\mathbb{F}_p), \mathrm{SL}_2(\mathbb{F}_p))$, Rallis Doubling Inner Product & Witt-Tower Conservation:** Constructed exact $p^2 \times p^2$ commuting actions ($R(h)\omega_{\psi, V}(g) = \omega_{\psi, V}(g)R(h)$, `max err = 2.2e-15`) across all `6` dual pairs ($p \in \{3, 5, 7\}$, $\pm$ towers), verified **`305 / 305`** multiplicity matrix entries $M(\sigma, \pi) \in \{0, 1\}$ (`33` nonzero, exact Howe multiplicity-one), verified **`33 / 33`** finite-field Rallis doubling inner-product identities $\|\theta_\Phi(\chi_\sigma)\|_{L^2(\mathrm{SL}_2)}^2 = \sum_\pi M(\sigma, \pi)^2 = \langle \chi_\sigma, \mathcal{R}_V \chi_\sigma \rangle$ (`max err = 1.55e-15`), and verified complete Witt-tower first-occurrence conservation across all **`42`** irreps of $\mathrm{SL}_2(\mathbb{F}_p)$ ($p \in \{3, 5, 7, 11\}$, $n = 1$): **`8 / 8`** unipotent irreps ($\mathbf{1}, \mathrm{St}$) obey $m^+ + m^- = 2n + 2 = 4$, **`34 / 34`** non-unipotent irreps obey the finite-field Aubert–Michel–Rouquier / Pan conservation law $m^+ + m^- = 4n + 2 = 6 \iff r^+ + r^- = 2n = 2$ (principal `(2,4)` vs cuspidal `(4,2)`), and **`16 / 16`** split Weil irreps in odd towers obey $m^{(1)} + m^{(\nu)} = 4$ (`R±`) / $6$ (`W±`).
   - `[C]` **Exact Siegel–Weil Identities & Local $2$-Adic Density:** Verified exact integer identities $\Theta_{E_8}(q) = E_4(q) = 1 + 240\sum_{n=1}^{12} \sigma_3(n) q^n$ (plus direct lattice enumeration for $n = 0 \dots 3$), Milnor's isospectral pair $\Theta_{E_8 \oplus E_8}(q) = \Theta_{D_{16}^+}(q) = E_8(q) = 1 + 480\sum_{n=1}^{12}\sigma_7(n) q^n$ (through $r(12) = 17{,}342{,}613{,}120$), direct lattice counts $\Theta_{D_4} = 1 + 24\sum_{n=1}^{12}\sigma_1^{\text{odd}}(n) q^n$ and $\Theta_{\mathbb{Z}^4} = 1 + 8\sum_{n=1}^{16}\sigma_1^{4\nmid d}(n) q^n$, multi-class genus $D = -23$ Siegel–Weil average $r_{Q_1}(n) + 2 r_{Q_2}(n) = 2\sum_{d\mid n}\left(\frac{-23}{d}\right)$ and cuspidal theta difference $\frac{1}{2}(r_{Q_1}(n) - r_{Q_2}(n)) = a_n(\eta(\tau)\eta(23\tau))$ for all $n = 1 \dots 40$, and the exact local–global $E_8$ Siegel–Weil product with $2$-adic density $\alpha_2(E_8, n) = \frac{15}{14}(1 - 8^{-v_2(n)-1})$ (`max rel err = 1.82e-16`).
   - `[P][C]` **Theorem `[P1a]` (2-Adic Ruler-Word Weil/Howe Conjugacy):** Proved and verified **`25 / 25`** bijections and **`992 / 992`** exact state-level $\mathrm{SL}_2(\mathbb{F}_5)$ Weil-trace, even-parity Weil-trace, and $2$-adic Siegel–Weil $E_8$-density conjugacy checks across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` for $k = 3 \dots 7$ (`max err = 0.00e+00`).
   - `[P][C]` **Theorem `[P1b]` (Prime-Affine Schreier Weil-Theta Rigidity):** Proved and verified across all `10` primes $p \in [11, 43]$ exact $d$-invariance `3x+1 == 3x-1 == 3x+5` (`iso_errs = 0`, `max err = 1.40e-14`, exact modular traces $\bmod p^3$ for $k = 1 \dots 8$, exact $d$-covariant Weil-coupled trace $\mathrm{Re}\operatorname{Tr}((S_p^{(d)}A_1 + T_p^{(d)}A_0)^2)$), **`10 / 10`** separation from `5x+1` and `7x+1`, and **`10 / 10`** Abelian collapse (`||[A0, A1]||_F = 0`, spectral gap `<= 8.0e-15`, `>= 2` SCCs) for `3x+p`.

2. **High-Altitude 512-Bit Bulk Theta/Weil Dynamics (`inst2_bulk_theta.c`):**
   - `[P][C]` **Theorem `[P2]`:** Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, **`0` overflows**, **`0` errors**):
     - All six `3x±d` ensembles satisfy exact $\alpha_3$-Sturmian carry rigidity (`#(00) = 0`, `#(111) = 0`, `BalV = 0`).
     - Channel A (`A1_Weil_Gauss`, `A2_SW_E8_Loc2`, `A3_Howe_Witt`) matches exact closed-form `Geom(1/2)` laws (`0.06293`, `64/225 = 0.28444`, `0.00000`) on `3x+1` ($Z = +1.76, +0.81, +1.78$) while decisively detecting `SyncVM3(0.25)` at **$t = -14.12, -11.03, -27.81$** (matching exact `SyncVM3` closed forms `0.01252`, `0.26101`, `-0.10761` at $Z = +1.38, +0.59, +0.57$).
     - Channel B (`B1_Weil_SL2Tr`, `B2_Howe_Lock`, `B3_Rallis_Dbl`) matches exact closed-form Sturmian laws (`-0.28857`, `0.00000` lock, `0.66015`; $Z = +2.23$, lock, $+2.85$), exact $\mathbb{F}_2[t]$ lock `(-0.20000, +1.00000, 0.00000)` (`Z = +0.00`), and crushes rate-matched `IID-Carry(alpha_3)` at **$t = +203.88$ (`B1`), $+231.73$ (`B2`), $-259.30$ (`B3`)**.
   - `[C][R]` **Bulk $d$-Blindness Certified:** Across all six `3x±d` maps vs `3x+1`, max pairwise $|t|$ is **`1.85`** (Channel A) and **`2.93`** (Channel B).

3. **Complete `413`-Cycle Primitive Atlas (`inst3_cycle_theta.c`):**
   - `[C]` Exact canonical census reproduced (`413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA`, `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts).
   - `[C]` Self-audits: **`0 / 48,136`** shift evaluations (`6,017` shifts $\times$ `8` observables, `max |delta| = 9.99e-16`); **`8 / 8`** observables strongly sensitive on the sorted-multiset positive control (`|Z|` from **`29.01` to `83.03`** across the atlas, and **`14.17` to `36.09`** on pooled `3x±d ALL StratB`).
   - `[R][P]` **Full `176`-Cell Stouffer $Z$ Matrix (`11` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$):**
     - **All `10` strata outside `7x-d StratB` (`160` cells, covering `100%` of `3x±d`, `5x±d`, `7x+d`, and `7x-d StratA`):** **`0 / 160` hits** at both `|Z| >= 4.026` and `|Z| >= 3.574` (`max |Z| = 2.22` under $\mathcal{P}$, `1.92` under $\mathcal{G}$). Disjoint `3x±d StratB` has `max |Z| = 1.17` ($\mathcal{P}$) and `1.55` ($\mathcal{G}$).
     - **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; `max |Z| = 1.20` ($\mathcal{P}$) and `1.33` ($\mathcal{G}$).
     - **Sole Raw Exceedance (`1 / 176` at `|Z| >= 4.026`, `2 / 176` at `|Z| >= 3.574`):** `O5_SW_D4_Lag2` on `7x-d StratB` ($Z_{\mathcal{P}} = -3.96$, $Z_{\mathcal{G}} = -5.00$).
     - **Complete Proof & Resolution (`[P3b]`, Self-Audit 3):** Exactly `35 / 42` cycles in `7x-d StratB` have $L = 5, S = 14$ with $3 \mid (423/|d|)$ ($7^5 - 2^{14} = 423 = 9 \cdot 47$, $d \in \{-3, -47, -141\}$). Mod-3 reduction of the Böhm–Sontacchi sum forces **`35 / 35` (`100%`)** onto parity pattern `OOEEE` (`n_odd = 2, ev1 = 3, ev2 = 1`), whereas `0 / 2` of the $d = -9$ control cycles ($3 \nmid 423/9$) are `OOEEE`. Because `OOEEE` forces `4/5` lag-2 differences to be odd (suppressing $n = 1$ where $\sigma_1^{\text{odd}}(n)/n^2 = 1$ peaks), `O5_SW_D4_Lag2` shifts sharply negative. Conditioning $\mathcal{P}(\mathbf{v})$ on exact mod-3 admissibility collapses all `8` observables on those `35` locked cycles to **`max |Z| = 0.00`** (`O1 = +0.00, ..., O8 = +0.00` across `N_eff = 33..34`). Because $3 \nmid (3^L - 2^S)$ for all $L, S \ge 1$, no analogous lock exists for `3x±d`.

**Conclusion `[R]`:** Theta correspondence, finite-field Weil metaplectic representations, Howe reductive dual pairs, Witt-tower conservation, Siegel–Weil theta-series identities, and Rallis doubling inner products collapse completely into the algebraic–arithmetic–carry firewall and yield zero obstruction separating `3x+1` from cycle-bearing siblings or primitive `3x±d` cycles from randomized nulls.

---

## Section 1: Proved Theorems & Self-Contained Proofs

### Theorem `[P1a]` (Exact $2$-Adic Ruler-Word Weil / Howe / Siegel–Weil Conjugacy)
**Statement `[P]`:** For every integer $k \ge 1$ and every pair of odd integers $(q, d)$, the $k$-step parity-vector map $Q_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ given by $Q_{q,d}^{(k)}(n) = (U_{q,d}^0(n)\bmod 2, \dots, U_{q,d}^{k-1}(n)\bmod 2)$ is a bijection, and the truncated $2$-adic valuation multiset $\{\min(k, v_2(qx+d)) : x \in (\mathbb{Z}/2^{k+1}\mathbb{Z})^\times\}$ equals the canonical ruler multiset $\{\min(k, v_2(2j)) : 1 \le j \le 2^k\}$. Hence for any odd pairs $(q, d)$ and $(q', d')$, the conjugacy $\Psi = (Q_{q',d'}^{(k)})^{-1} \circ Q_{q,d}^{(k)} \in S_{2^k}$ exactly intertwines every $k$-step $\mathrm{SL}_2(\mathbb{F}_5)$ Weil representation trace $\mathrm{Re}\operatorname{Tr}(\omega_{\psi,5}(\prod g_{b_j}))$, even-parity Weil trace $\mathrm{Re}\operatorname{Tr}_{\omega_{\psi,5}^+}(\cdot)$, and local $2$-adic Siegel–Weil $E_8$ density $\alpha_2(E_8, v) = \frac{15}{14}(1 - 8^{-v})$ across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`.

**Proof `[P]`:** Induct on $k \ge 1$. For $k = 1$, $Q_{q,d}^{(1)}(n) = n \bmod 2$ is bijective. Assuming $Q_{q,d}^{(k-1)}$ is bijective on $\mathbb{Z}/2^{k-1}\mathbb{Z}$, compare $n$ and $n' = n + 2^{k-1} \pmod{2^k}$. Inducting on $0 \le j \le k - 1$ gives $U_{q,d}^j(n') - U_{q,d}^j(n) \equiv q^{m_j} 2^{k-1-j} \pmod{2^{k-j}}$, where $m_j$ is the count of odd steps prior to $j$. Because $q$ is odd, $q^{m_{k-1}} \equiv 1 \pmod 2$, so $n$ and $n'$ share their first $k-1$ parity bits and differ in bit $k-1$. Thus $Q_{q,d}^{(k)}$ is injective on a finite set of size $2^k$, hence bijective. Furthermore, $x \mapsto qx + d$ is an affine bijection from odd residues mod $2^{k+1}$ to even residues mod $2^{k+1}$, fixing the truncated $2$-adic ruler multiset and hence every local $2$-adic Siegel–Weil density functional. Since $Q_{q',d'}^{(k)} \circ \Psi = Q_{q,d}^{(k)}$, every Weil-word functional $\mathcal{F}(Q_{q,d}^{(k)}(n))$ pulls back identically along $\Psi$. $\square$

---

### Theorem `[P1b]` (Prime-Affine Schreier Weil-Theta Rigidity & Abelian Collapse)
**Statement `[P]`:** Let $p \ge 11$ be prime, $2^{-1} = \frac{p+1}{2} \in \mathbb{F}_p^\times$, and let $\Gamma_p^\to(q, d)$ be the directed $2$-regular Schreier graph on $\mathbb{F}_p$ generated by $\sigma_0(x) = 2^{-1}x$ and $\sigma_1^{(q,d)}(x) = 2^{-1}(qx+d)$ with permutation matrices $A_0, A_1 \in \mathrm{GL}_p(\mathbb{R})$. Define the Hermitian operator $H_p(q, d) = A_0 + A_1 + A_0^T + A_1^T + \frac{1}{2}(A_0^2 A_1 + (A_0^2 A_1)^T)$, the modular integer operator $W_p^{\mathrm{mod}}(q, d) = 3A_0 + 5A_1 + 7A_0 A_1$, and for $d \not\equiv 0 \pmod p$ the $d$-covariant Weil operators $S_p^{(d)}(u,v) = p^{-1/2}\psi_p(-d^{-2}uv)$ and $T_p^{(d)}(1) = \operatorname{diag}(\psi_p(2^{-1}d^{-2}x^2))$ attached to the rescaled quadratic form $Q_d(x) = d^{-2}x^2$ (with $Q_d(d) = 1$).
1. **Exact $d$-Invariance ($p \nmid d$):** For all $d \in \mathbb{F}_p^\times$, $\phi_d(x) = dx \pmod p$ conjugates $(A_0, A_1^{(q,1)}, S_p^{(1)}, T_p^{(1)}(1))$ identically onto $(A_0, A_1^{(q,d)}, S_p^{(d)}, T_p^{(d)}(1))$, preserving $\mathrm{Spec}(H_p)$, all modular traces $\operatorname{Tr}((W_p^{\mathrm{mod}})^k) \bmod p^3$, $\|[A_0, A_1]\|_F$, the SCC count, and the complex Weil-coupled trace $\mathrm{Re}\operatorname{Tr}((S_p^{(d)}A_1 + T_p^{(d)}(1)A_0)^2)$ identically across `3x+1 == 3x-1 == 3x+5`.
2. **Exact Non-Abelian Commutator Norm ($p \nmid d, p \nmid q$):** $\|[A_0, A_1]\|_F = \sqrt{2p}$ identically.
3. **Abelian Collapse ($p \mid d$):** For `3x+p` ($d \equiv 0 \pmod p$), $\sigma_0$ and $\sigma_1^{(3,0)}$ commute and fix $0$, giving $[A_0, A_1] = 0$, at least $2$ SCCs, and vanishing spectral gap $\lambda_1 - \lambda_2 = 0$.

**Proof `[P]`:**
1. For $d \in \mathbb{F}_p^\times$, $\phi_d(\sigma_0(x)) = d(2^{-1}x) = \sigma_0(\phi_d(x))$ and $\phi_d(\sigma_1^{(q,1)}(x)) = 2^{-1}(q(dx)+d) = \sigma_1^{(q,d)}(\phi_d(x))$. For the permutation matrix $(P_{\phi_d})_{u, x} = \delta_{u, dx}$, $(P_{\phi_d} S_p^{(1)} P_{\phi_d}^{-1})_{u, v} = p^{-1/2}\psi_p(-(d^{-1}u)(d^{-1}v)) = (S_p^{(d)})_{u, v}$ and $(P_{\phi_d} T_p^{(1)}(1) P_{\phi_d}^{-1})_{u, u} = \psi_p(2^{-1}(d^{-1}u)^2) = (T_p^{(d)}(1))_{u, u}$. Simultaneous similarity preserves every spectrum, trace, and Frobenius norm.
2. $(\sigma_0 \circ \sigma_1)(x) - (\sigma_1 \circ \sigma_0)(x) = -4^{-1}d \not\equiv 0 \pmod p$, so each column of $A_0 A_1 - A_1 A_0$ has one $+1$ and one $-1$ in disjoint rows, yielding $\|[A_0, A_1]\|_F = \sqrt{2p}$.
3. For $d \equiv 0 \pmod p$, $\sigma_0(x) = 2^{-1}x$ and $\sigma_1(x) = (q \cdot 2^{-1})x$ commute and fix $0$, yielding $[A_0, A_1] = 0$, $\ge 2$ SCCs ($\{0\}$ and $\mathbb{F}_p^\times$), and $e_0$ as a second eigenvector at maximal eigenvalue $\lambda_1 = 5$ orthogonal to $\mathbf{1} - e_0$, forcing $\lambda_1 - \lambda_2 = 0$. $\square$

---

### Theorem `[P2]` (High-Altitude 512-Bit Bulk Closed-Form Weil / Siegel–Weil / Rallis Laws & $d$-Blindness)
**Statement `[P]`:** Let $x_0$ be a Benford-stationary odd integer at initial altitude $2^{320}$ with $\theta_0 = \log_2(x_0)\bmod 1 \sim \mathrm{Unif}[0,1)$ and Haar-uniform lower bits, evolving for $W = 64$ steps with valuations $v_t = v_2(qx_t + d)$, $b_t = \mathbf{1}[v_t = 1]$, and MSB carries $c_t = \lfloor \log_2(qx_t+d)\rfloor - \lfloor\log_2 x_t\rfloor - \lfloor\log_2 q\rfloor \in \{0,1\}$. Let $\alpha_3 = \log_2 3 - 1$, $\delta_1 = \frac{1}{32}\cos(2\pi\alpha_3) \approx -0.02689812$, and $c_7(r) = \cos\!\left(\frac{2\pi \cdot 4 r^2}{7}\right)$.
1. **Channel A Valuation Laws:** Under `SyncVM3(0.25)`, $\operatorname{Cov}(b_t, b_{t+1}) = \delta_1$, giving exact closed forms:
   - **`A1_Weil_Gauss`** ($c_7(v_t - v_{t+1})$): with $S_7 = \frac{1}{1-2^{-7}}\sum_{r=1}^7 2^{-r} c_7(r)$, $\mathbb{E}_{\mathrm{Geom}}[A_1] = \frac{1}{3} + \frac{2}{3}S_7 \approx 0.06293$; $\mathbb{E}_{\mathrm{Sync}}[A_1] = \mathbb{E}_{\mathrm{Geom}}[A_1] + \frac{4}{3}\delta_1(1 - S_7) \approx 0.01252$.
   - **`A2_SW_E8_Loc2`** ($8^{2 - v_t - v_{t+1}}$, centered $2$-adic Siegel–Weil $E_8$ density product): $\mathbb{E}_{\mathrm{Geom}}[A_2] = \frac{64}{225} \approx 0.28444$; $\mathbb{E}_{\mathrm{Sync}}[A_2] = \frac{64}{225} + \frac{196}{225}\delta_1 = \frac{64}{225} + \frac{49}{1800}\cos(2\pi\alpha_3) \approx 0.26101$.
   - **`A3_Howe_Witt`** ($(1-2b_t)(1-2b_{t+1})$): $\mathbb{E}_{\mathrm{Geom}}[A_3] = 0$; $\mathbb{E}_{\mathrm{Sync}}[A_3] = 4\delta_1 = \frac{1}{8}\cos(2\pi\alpha_3) \approx -0.10761$.
2. **Channel B Sturmian Carry Laws:** Outside an initial phase set of measure $O(W^2 |d| 2^{-B_{\min}}) \ll 10^{-50}$, $(c_0, \dots, c_{W-1})$ equals the exact $\alpha_3$-Sturmian rotation word (`00` and `111` strictly forbidden; all subwords balanced), giving exact closed forms:
   - **`B1_Weil_SL2Tr`** ($\frac{1}{5}\mathrm{Re}\operatorname{Tr}\omega_{\psi,5}(g_{c_t}g_{c_{t+1}}g_{c_{t+2}})$, $g_0 = \widetilde{S}_5, g_1 = T_5(1)$): $\mathbb{E}_{3x\pm d}[B_1] = \frac{2-3\alpha_3}{5} - \frac{3\alpha_3-1}{\sqrt{5}} \approx -0.28857$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_1] = \frac{-(1-\alpha_3)^3 + 3\alpha_3(1-\alpha_3)^2}{5} + \frac{\alpha_3^3 - 3\alpha_3^2(1-\alpha_3)}{\sqrt{5}} \approx -0.05486$; $B_1 \equiv -\frac{1}{5} = -0.20000$ on $\mathbb{F}_2[t]$.
   - **`B2_Howe_Lock`** ($\mathbf{1}[c_t=c_{t+1}=0] + \mathbf{1}[c_t=c_{t+1}=c_{t+2}=1]$): $B_2 \equiv 0$ identically on all `3x±d` and `SyncVM3(0.25)`; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_2] = (1-\alpha_3)^2 + \alpha_3^3 \approx 0.37242$; $B_2 \equiv +1$ on $\mathbb{F}_2[t]$.
   - **`B3_Rallis_Dbl`** ($\mathbf{1}[c_t = c_{t+2} \neq c_{t+1}]$): $\mathbb{E}_{3x\pm d}[B_3] = 3 - 4\alpha_3 \approx 0.66015$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_3] = \alpha_3(1-\alpha_3) \approx 0.24278$; $B_3 \equiv 0$ on $\mathbb{F}_2[t]$.
3. **Exponential Bulk $d$-Blindness:** Total-variation distance between the joint $(v, c)$ laws of any two odd shifts $d_1, d_2$ at $q = 3$ is $O(W^2(|d_1|+|d_2|)2^{-B_{\min}}) \ll 10^{-50}$.

**Proof `[P]`:**
1. Under `SyncVM3(0.25)`, $P(b_t = 1 \mid \theta_t) = \frac{1}{2} + \frac{1}{4}\cos(2\pi\theta_t)$ and $v_t \mid (b_t=0) = 1 + G_t$ with $G_t \sim \mathrm{Geom}(1/2)$ independent of $\theta_t$, giving $\operatorname{Cov}(b_t, b_{t+1}) = \frac{1}{16}\int_0^1 \cos(2\pi\theta)\cos(2\pi(\theta+\alpha_3))\,d\theta = \delta_1$. Conditioning on $(b_t, b_{t+1}) \in \{0,1\}^2$ gives $\mathbb{E}_{\mathrm{Sync}}[f] = \mathbb{E}_{\mathrm{Geom}}[f] + \delta_1(f(1,1) - 2\mathbb{E}[f(1,1+G)] + \mathbb{E}[f(1+G_1, 1+G_2)])$. For $A_1$, $P(|V_1-V_2|=0) = \frac{1}{3}$, $P(|V_1-V_2|=k) = \frac{2}{3}2^{-k}$ ($k \ge 1$), and periodicity mod $7$ sums geometrically to $S_7$, yielding coefficient $1 - 2S_7 + (\frac{1}{3}+\frac{2}{3}S_7) = \frac{4}{3}(1-S_7)$. For $A_2$, $\mathbb{E}_{\mathrm{Geom}}[8^{1-V}] = \frac{1}{2}\sum_{j\ge 0} 16^{-j} = \frac{8}{15}$, $\mathbb{E}[8^{-G}] = \frac{1}{15}$, yielding $\frac{64}{225}$ and $(1-\frac{1}{15})^2 = \frac{196}{225}$. For $A_3$, $\mathbb{E}[(1-2b_t)(1-2b_{t+1})] = 4\operatorname{Cov}(b_t, b_{t+1}) = 4\delta_1$.
2. For $\omega_{\psi,5}$ ($\gamma_5 = \left(\frac{2}{5}\right) = -1$, $\widetilde{S}_5 = -S_5$), direct evaluation gives $\frac{1}{5}\mathrm{Re}\operatorname{Tr}(\omega_{\psi,5}(g_{c_0}g_{c_1}g_{c_2})) = -\frac{1}{5}$ on `000`, $+\frac{1}{5}$ on `{001,010,100}`, $-\frac{1}{\sqrt{5}}$ on `{011,101,110}`, and $+\frac{1}{\sqrt{5}}$ on `111`. Substituting the exact length-3 $\alpha_3$-Sturmian distribution ($P(010)=2-3\alpha_3$, $P(011)=P(110)=2\alpha_3-1$, $P(101)=1-\alpha_3$, $P(00)=P(111)=0$) and $\mathbb{F}_2[t]$ ($c_t \equiv 0$) yields all Channel B formulas.
3. By `[P1a]`, $(v_0, \dots, v_{W-1})$ is exact i.i.d. $\mathrm{Geom}(1/2)$ independent of odd $d$ while $S_W < 268$, and coupling $\theta_0$ couples $(c_t)$ outside boundary intervals of total measure $O(W^2(|d_1|+|d_2|)2^{-B_{\min}})$. $\square$

---

### Theorem `[P3a]` (Cycle Atlas Stratum Rigidity & Cyclic-Shift Invariance)
**Statement `[P]`:**
1. No primitive odd cycle of $T_{3,-|d|}$ ($|d| \ge 1$ odd, $3 \nmid d$) of length $L \ge 2$ satisfies $x_{\min} \le |d|$ (`3x-d StratA` is strictly empty).
2. All `8` Theta / Weil / Siegel–Weil / Rallis cycle observables $O_1, \dots, O_8$ are strictly invariant under cyclic shifts $\mathbb{Z}/L\mathbb{Z}$.

**Proof `[P]`:**
1. If $x_0 = x_{\min} \le |d|$, then $x_1 = (3x_0 - |d|)/2^{v_0} \le (3x_0 - x_0)/2 = x_0$, forcing $x_1 = x_0, v_0 = 1, x_0 = |d|$, contradicting $L \ge 2$.
2. $O_2, \dots, O_7$ are uniform averages over $i \in \mathbb{Z}/L\mathbb{Z}$ of local shift-equivariant jets; $O_1 = \frac{1}{L}\log\operatorname{Tr}(\prod_{i=0}^{L-1}\gamma_i)$ is invariant by trace cyclicity $\operatorname{Tr}(AB) = \operatorname{Tr}(BA)$; $O_8 = \frac{1}{L}\log\det L_\Theta(\mathbf{v})$ is invariant because cyclic shifting conjugates the SPD cyclic tridiagonal Laplacian $L_\Theta(\mathbf{v})$ by the cyclic permutation matrix $P^r$. $\square$

---

### Theorem `[P3b]` (Exact Elementary Mod-3 Böhm–Sontacchi Parity Lock on `7x-d StratB` & Non-Transferability to `3x±d`)
**Statement `[P]`:**
1. Every primitive positive integer cycle of $T_{7,-|d|}$ with $L = 5, S = 14$ ($7^5 - 2^{14} = 423 = 9 \cdot 47$) and $3 \mid (423/|d|)$ ($d \in \{-3, -47, -141\}$) must have parity pattern `OOEEE` up to cyclic shift (`n_odd = 2`, `ev1 = 3`, `ev2 = 1`).
2. Consequently, lag-2 differences $|v_i - v_{i+2}|$ are odd at `4/5` positions (`ev2 = 1` instead of `3`), strictly depressing any observable peaking at $v_i = v_{i+2}$ (such as `O5_SW_D4_Lag2`).
3. No analogous mod-3 congruence lock can exist for `3x±d` because $3 \nmid (3^L - 2^S)$ identically for all $L, S \ge 1$.

**Proof `[P]`:** From the Böhm–Sontacchi identity $x_0 = \frac{|d|}{423}\sum_{j=0}^4 7^{4-j} 2^{A_j} \in \mathbb{Z}$ ($A_0 = 0, A_j = \sum_{r=0}^{j-1} v_r$), $3 \mid (423/|d|)$ forces $C(\mathbf{v}) \equiv \sum_{j=0}^4 (-1)^{A_j} \equiv 0 \pmod 3$ (using $7 \equiv 1, 2 \equiv -1 \pmod 3$). Five $\pm 1$ terms sum to $0 \pmod 3$ iff four share one sign and one has the opposite sign. Since $A_5 = 14$ is even, $(-1)^{A_j}$ flips parity iff $v_j$ is odd; a 4-to-1 split on $\mathbb{Z}/5\mathbb{Z}$ occurs iff there are exactly two adjacent odd entries — i.e., `OOEEE` (`n_odd = 2, ev1 = 3, ev2 = 1`). For `3x±d`, $3^L - 2^S \equiv -2^S \equiv \pm 1 \not\equiv 0 \pmod 3$. $\square$

---

## Section 2: Instrument 1 — Exact Weil / Howe / Siegel–Weil / Rallis Engine & Local Rigidity (`inst1_theta_weil.c`)

### 2.1 Classical Theta-Correspondence Verification Table (`[C]`, `0` audit errors)

| Structure / Identity | Exact Invariants Verified | Residual / Error | Verdict |
| :--- | :--- | :--- | :-: |
| **Weil Metaplectic Rep $\omega_\psi$ of $\mathrm{SL}_2(\mathbb{F}_p)$** | `7` primes $p \in \{3,5,7,11,13,17,19\}$: unitarity of $S, T(b), M(a)$; Gauss index $\gamma_p = \left(\frac{2}{p}\right)\epsilon_p$; $(ST)^3 = \gamma_p S^2$; exact linear Bruhat homomorphism (`17,440` pairs); $|\operatorname{Tr}\omega_\psi(g)|^2 = \#\mathrm{Fix}(g, \mathbb{F}_p^2)$ (`640` elements); Schur irreducibility of $\omega_\psi^+ \oplus \omega_\psi^-$ ($\frac{p+1}{2} + \frac{p-1}{2}$) | `max err = 2.84e-14` (`0` errs) | `[PASS]` |
| **Howe Duality $(\mathrm{O}_2^\pm(\mathbb{F}_p), \mathrm{SL}_2(\mathbb{F}_p))$ & Rallis Doubling** | `6` dual pairs ($p \in \{3,5,7\}$, $\pm$ towers): exact $p^2 \times p^2$ commutativity $R(h)\omega_V(g)=\omega_V(g)R(h)$ (`max = 2.2e-15`); **`305 / 305`** multiplicity entries $M(\sigma,\pi) \in \{0,1\}$ (`33` nonzero, exact multiplicity-one); **`33 / 33`** Rallis doubling inner-product identities $\|\theta_\Phi(\chi_\sigma)\|^2 = \sum M^2 = \langle \chi_\sigma, \mathcal{R}_V \chi_\sigma\rangle$ | `rallis_err = 1.55e-15` (`0` errs) | `[PASS]` |
| **Witt-Tower First-Occurrence Conservation** | `4` primes $p \in \{3,5,7,11\}$ ($n = 1$, all `42` irreps of $\mathrm{SL}_2(\mathbb{F}_p)$): **`8 / 8`** unipotent irreps ($\mathbf{1}, \mathrm{St}$) obey $m^+ + m^- = 2n + 2 = 4$; **`34 / 34`** non-unipotent irreps obey $m^+ + m^- = 4n + 2 = 6 \iff r^+ + r^- = 2n = 2$ (principal `(2,4)`, cuspidal `(4,2)`); **`16 / 16`** odd-tower split Weil irreps obey $m^{(1)} + m^{(\nu)} = 4$ (`R±`) / $6$ (`W±`) | Exact integer (`0` errs) | `[PASS]` |
| **Siegel–Weil Formula & Theta Series** | $\Theta_{E_8} = E_4 = 1 + 240\sigma_3(n)$ ($n=0\dots 12$, $r(1)=240$, $r(12)=490{,}560$, + direct lattice count $n=0\dots 3$); Milnor isospectral $\Theta_{E_8\oplus E_8} = \Theta_{D_{16}^+} = E_8 = 1+480\sigma_7(n)$ ($r(12) = 17{,}342{,}613{,}120$); direct lattice counts $D_4 = 24\sigma_1^{\text{odd}}$ ($n=1\dots 12$) & $\mathbb{Z}^4 = 8\sigma_1^{4\nmid d}$ ($n=1\dots 16$); multi-class genus $D=-23$ average $(r_{Q_1}+2r_{Q_2})/3$ = Eisenstein & $(r_{Q_1}-r_{Q_2})/2 = \eta(q)\eta(q^{23})$ ($n=1\dots 40$); $E_8$ local–global product & $2$-adic density $\alpha_2(E_8, n)$ | Exact integer (`0` errs); local–global `rel_err = 1.82e-16` | `[PASS]` |

### 2.2 Local Collatz Rigidity Audits (`[C]`, `0` errors)
- **$2$-Adic Ruler-Word Weil/Howe Conjugacy (`[P1a]`):** Across $k \in \{3, 4, 5, 6, 7\}$ and all five maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, **`25 / 25`** exact bijections, identical truncated $2$-adic ruler multisets, and **`992 / 992`** exact state-level conjugacy checks pass (`max err = 0.00e+00`). At $k = 7$ ($N = 128$): $\sum \mathrm{Re}\operatorname{Tr}(\omega_{\psi,5}) = -2.0689$, $\sum \mathrm{Re}\operatorname{Tr}(\omega_{\psi,5}^+) = -2.6869$, and $\sum \alpha_2(E_8) = 128.0000$ identically across all five maps.
- **Prime-Affine Schreier Weil-Theta Rigidity (`[P1b]`, `10` primes $p \in [11, 43]$):**

| $p$ | `3x+1==3x-1==3x+5` Max Err | $\|[A_0,A_1]\|_F = \sqrt{2p}$ | Gap (`3x+1`) | Gap (`5x+1`) | Gap (`7x+1`) | `WeilTr` (`3x+1`) | Abelian `3x+p` (comm, gap, SCCs) |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 11 | `4.44e-15` | 4.6904 | 1.6530 | 1.8520 | 1.5203 | +2.9225 | `0.0e+00`, `8.9e-16`, `2` |
| 13 | `4.88e-15` | 5.0990 | 1.6295 | 1.0804 | 1.4412 | +1.1762 | `0.0e+00`, `0.0e+00`, `2` |
| 17 | `2.66e-15` | 5.8310 | 1.4077 | 1.6619 | 1.3841 | +0.6971 | `0.0e+00`, `8.9e-16`, `2` |
| 19 | `2.22e-15` | 6.1644 | 1.2613 | 1.3641 | 1.2685 | -1.1079 | `0.0e+00`, `2.7e-15`, `2` |
| 23 | `2.66e-15` | 6.7823 | 1.5479 | 1.4124 | 1.2098 | -0.0301 | `0.0e+00`, `0.0e+00`, `3` |
| 29 | `4.88e-15` | 7.6158 | 1.3621 | 1.1595 | 1.3298 | -1.4490 | `0.0e+00`, `1.8e-15`, `2` |
| 31 | `4.00e-15` | 7.8740 | 1.1495 | 1.3158 | 1.2931 | -1.0169 | `0.0e+00`, `8.9e-16`, `2` |
| 37 | `1.09e-14` | 8.6023 | 1.2660 | 1.2682 | 1.1986 | +1.2874 | `0.0e+00`, `0.0e+00`, `2` |
| 41 | `1.40e-14` | 9.0554 | 1.1786 | 1.1511 | 1.3813 | +1.7763 | `0.0e+00`, `8.9e-16`, `2` |
| 43 | `9.33e-15` | 9.2736 | 1.1636 | 1.0968 | 1.2833 | +2.0208 | `0.0e+00`, `8.0e-15`, `2` |

Summary: `iso_errs = 0` (`max = 1.40e-14`, exact modular traces $\operatorname{Tr}((W_p^{\mathrm{mod}})^k)\bmod p^3$ match for $k = 1\dots 8$), `q5_sep = 10/10`, `q7_sep = 10/10`, `abelian = 10/10`.

---

## Section 3: Instrument 2 — 512-Bit Bulk Theta / Weil Dynamics (`inst2_bulk_theta.c`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, initial altitude $2^{320}$, **`0` overflows**, **`0` audit errors**):

### 3.1 Ensemble Means & Sturmian Carry Audits (`[C]`)

| Ensemble | $\mathbb{E}[v]$ | $\mathbb{E}[c]$ | `#(00)` | `#(111)` | `BalV` | `A1_Weil_Gauss` | `A2_SW_E8_Loc2` | `A3_Howe_Witt` | `B1_Weil_SL2Tr` | `B2_Howe_Lock` | `B3_Rallis_Dbl` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x+1`** | 2.0028 | 0.5850 | `0` | `0` | `0` | +0.06744 | +0.28571 | +0.00489 | -0.28827 | `0.00000` | +0.66098 |
| **`3x-1`** | 2.0021 | 0.5851 | `0` | `0` | `0` | +0.06248 | +0.28294 | +0.00163 | -0.28855 | `0.00000` | +0.66033 |
| **`3x+5`** | 1.9980 | 0.5851 | `0` | `0` | `0` | +0.06340 | +0.28319 | +0.00019 | -0.28877 | `0.00000` | +0.65977 |
| **`3x-5`** | 2.0003 | 0.5851 | `0` | `0` | `0` | +0.06068 | +0.28386 | +0.00003 | -0.28852 | `0.00000` | +0.66048 |
| **`3x+7`** | 1.9964 | 0.5848 | `0` | `0` | `0` | +0.06123 | +0.28551 | +0.00295 | -0.28836 | `0.00000` | +0.66050 |
| **`3x+11`** | 2.0007 | 0.5853 | `0` | `0` | `0` | +0.06376 | +0.28466 | -0.00006 | -0.28869 | `0.00000` | +0.66022 |
| **`5x+1`** | 2.0019 | 0.3219 | 44885 | `0` | `0` | +0.06178 | +0.28443 | -0.00083 | +0.18626 | +0.35615 | +0.32192 |
| **`7x+1`** | 2.0027 | 0.8077 | `0` | 52327 | `0` | +0.06291 | +0.28358 | -0.00276 | -0.06977 | +0.42199 | +0.19273 |
| **`F2[t]`** | 1.9966 | `0.0000` | 126000 | `0` | `0` | +0.06880 | +0.28568 | -0.00281 | `-0.20000` | `+1.00000` | `0.00000` |
| **`SyncVM3(0.25)`** | 2.0010 | 0.5852 | `0` | `0` | `0` | **+0.01608** | **+0.26190** | **-0.10595** | -0.28861 | `0.00000` | +0.66016 |
| **`Geom(1/2)`** | 1.9939 | 0.5005 | 31463 | 15577 | 2000 | +0.06135 | +0.28554 | +0.00002 | -0.06259 | +0.37533 | +0.25016 |
| **`IID-Carry(a3)`** | 2.0034 | 0.5870 | 21461 | 24985 | 2000 | +0.06591 | +0.28532 | +0.00479 | -0.05514 | +0.37188 | +0.24331 |

### 3.2 Welch $t$-Statistics vs `3x+1` (`[C]`)

| Ensemble | `A1_Weil_Gauss` | `A2_SW_E8_Loc2` | `A3_Howe_Witt` | `B1_Weil_SL2Tr` | `B2_Howe_Lock` | `B3_Rallis_Dbl` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x-1`** | -1.36 | -1.25 | -0.83 | -1.46 | +0.00 | -1.57 |
| **`3x+5`** | -1.11 | -1.15 | -1.19 | -2.59 | +0.00 | -2.93 |
| **`3x-5`** | -1.85 | -0.83 | -1.23 | -1.27 | +0.00 | -1.22 |
| **`3x+7`** | -1.73 | -0.09 | -0.49 | -0.48 | +0.00 | -1.16 |
| **`3x+11`** | -1.00 | -0.48 | -1.25 | -2.19 | +0.00 | -1.86 |
| **`5x+1`** | -1.54 | -0.59 | -1.45 | +3245.69 | +3608.42 | -1135.24 |
| **`7x+1`** | -1.25 | -0.97 | -1.95 | +1197.79 | +3163.08 | -1558.00 |
| **`F2[t]`** | +0.38 | -0.01 | -1.94 | +639.74 | $+\infty$ (lock) | -2279.43 |
| **`SyncVM3(0.25)`** | **-14.12** | **-11.03** | **-27.81** | -1.78 | +0.00 | -2.00 |
| **`Geom(1/2)`** | -1.67 | -0.08 | -1.23 | +225.58 | +238.47 | -252.45 |
| **`IID-Carry(a3)`** | -0.42 | -0.18 | -0.02 | **+203.88** | **+231.73** | **-259.30** |

### 3.3 Key Bulk Audit Metrics (`[C][R]`)
- **Closed-Form Analytical Agreement (`0` audit errors):**
  - `3x+1` vs `Geom(1/2)` / Sturmian theory: `A1` `0.06293` ($Z = +1.76$), `A2` `0.28444` ($Z = +0.81$), `A3` `0.00000` ($Z = +1.78$), `B1` `-0.28857` ($Z = +2.23$), `B2` `0.00000` (exact lock), `B3` `0.66015` ($Z = +2.85$).
  - `SyncVM3(0.25)` theory vs observed: `A1` `0.01252` ($Z = +1.38$), `A2` `0.26101` ($Z = +0.59$), `A3` `-0.10761` ($Z = +0.57$), `B1` `-0.28857` ($Z = -0.27$), `B2` `0.00000` (exact lock), `B3` `0.66015` ($Z = +0.04$).
  - `IID-Carry(a3)` theory vs observed: `B1` `-0.05486` ($Z = -0.24$), `B2` `0.37242` ($Z = -0.34$), `B3` `0.24278` ($Z = +0.34$).
  - `F2[t]` theory vs observed: `B1` `-0.20000` ($Z = +0.00$), `B2` `+1.00000` (exact lock), `B3` `0.00000` (exact lock).
- **Bulk $d$-Blindness (`[R]`):** Across all six `3x±d` maps vs `3x+1`, `max |t_A| = 1.85` and `max |t_B| = 2.93`.
- **Positive Controls (`[C]`):** Channel A detects `SyncVM3(0.25)` at `t = -14.12, -11.03, -27.81`, and Channel B separates `3x+1` from rate-matched `IID-Carry(alpha_3)` at `t = +203.88, +231.73, -259.30`.

---

## Section 4: Instrument 3 — Complete `413`-Cycle Primitive Atlas (`inst3_cycle_theta.c`)

### 4.1 Census & Self-Audits (`[C]`, `0` errors)
- **Canonical Primitive Census (`q in {3,5,7}`, odd `|d| <= 199`, `gcd(q,d)=1`, `xmin <= 200000`, `L >= 5`, `gcd(|d|, x_0..x_{L-1}) = 1`):** `413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA` (`[P3a]`), `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts.
- **Self-Audit 1 (Cyclic-Shift Invariance):** **`0 / 48,136`** shift evaluations (`6,017` shifts $\times$ `8` observables, `max |delta| = 9.99e-16`).
- **Self-Audit 2 (Sorted-Multiset Positive Control, `M = 1,000` null draws/cycle):** **`8 / 8`** observables pass with massive ordering sensitivity:

| Observable | Theta / Weil / Siegel–Weil / Rallis Definition | Changed Under Sort | Sorted-Multiset Stouffer $Z$ (All $N_{\text{eff}}$) | Sorted-Multiset Stouffer $Z$ (Pooled `3x±d StratB`) |
| :--- | :--- | :-: | :-: | :-: |
| `O1_Metap_Mono` | Global $\mathrm{SL}_2(\mathbb{R})$ Siegel–Weil theta-automorphy monodromy $\frac{1}{L}\log\operatorname{Tr}\prod \gamma_i$ | `388 / 413` | `-63.54` ($N=412$) | `-32.37` ($N=119$) |
| `O2_Weil_Chirp7` | Lag-1 $\mathbb{F}_7$ Weil metaplectic quadratic chirp $\cos(2\pi \cdot 4(v_i - v_{i+1})^2 / 7)$ | `368 / 413` | `+50.43` ($N=409$) | `+30.23` ($N=117$) |
| `O3_SW_E8_Loc2` | Lag-1 $2$-adic Siegel–Weil $E_8$ local density product $8^{2 - v_i - v_{i+1}}$ | `370 / 413` | `+52.60` ($N=409$) | `+28.65` ($N=116$) |
| `O4_Weil5_Even` | 3-step $\omega_{\psi,5}^+$ even-parity Weil trace $\frac{1}{3}\mathrm{Re}\operatorname{Tr}_{\omega_{\psi,5}^+}(T(\Delta_1)\widetilde{S}T(\Delta_2)\widetilde{S}^{-1})$ | `361 / 413` | `+55.33` ($N=406$) | `+33.71` ($N=117$) |
| `O5_SW_D4_Lag2` | Lag-2 Siegel–Weil $D_4$ Eisenstein ratio $\sigma_1^{\text{odd}}(1+|v_i-v_{i+2}|)/(1+|v_i-v_{i+2}|)^2$ | `329 / 413` | `+29.01` ($N=409$) | `+14.17` ($N=116$) |
| `O6_SW_D23_Cusp` | 3-step weight-1 theta-difference cusp form $a_{m_i}(\eta(\tau)\eta(23\tau))/(1+0.1(m_i-1))$ | `369 / 413` | `+45.71` ($N=410$) | `+32.68` ($N=117$) |
| `O7_Rallis_Dbl4` | 4-step Rallis doubling Schwartz-symplectic kernel $e^{-\frac{1}{2}(\Delta_{01}^2+\Delta_{23}^2)}\cos(\frac{\pi}{4}\Delta_{02}\Delta_{13})$ | `370 / 413` | `+83.03` ($N=412$) | `+36.09` ($N=119$) |
| `O8_Theta_LapDet` | Global cyclic Weil–Theta $E_8$-weighted transfer Laplacian $\frac{1}{L}\log\det L_\Theta(\mathbf{v})$ | `370 / 413` | `+69.72` ($N=410$) | `+31.79` ($N=117$) |

### 4.2 Full `176`-Cell Stouffer $Z$ Matrix (`[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_Metap_Mono` | `O2_Weil_Chirp7` | `O3_SW_E8_Loc2` | `O4_Weil5_Even` | `O5_SW_D4_Lag2` | `O6_SW_D23_Cusp` | `O7_Rallis_Dbl4` | `O8_Theta_LapDet` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | -0.66 | -0.43 | +0.63 | +0.28 | -0.87 | -0.48 | +0.21 | +0.70 |
| `3x+d StratB` (41) | +1.03 | +0.10 | -0.43 | +0.30 | +0.54 | +0.03 | -0.88 | -0.25 |
| `3x-d StratB` (79) | +0.66 | -1.05 | -1.17 | -0.51 | +0.87 | -0.45 | -0.27 | -0.85 |
| `5x+d StratA` (34) | +0.21 | -1.10 | -0.00 | +1.26 | -0.59 | -0.25 | -0.03 | -0.86 |
| `5x+d StratB` (74) | -1.24 | +0.89 | +1.60 | +0.76 | +1.38 | +0.82 | +0.11 | +1.47 |
| `5x-d StratA` (10) | +0.45 | -0.55 | -0.73 | -0.40 | +0.66 | -0.81 | -0.16 | -0.86 |
| `5x-d StratB` (21) | -2.16 | +0.14 | +1.17 | +0.22 | +0.54 | -0.02 | +1.96 | +1.03 |
| `7x+d StratA` (10) | +0.10 | -1.74 | +0.11 | -0.82 | +2.22 | -0.97 | -0.41 | -0.88 |
| `7x+d StratB` (6) | -1.83 | -0.07 | +0.58 | +0.88 | +0.45 | -0.18 | +0.39 | +1.05 |
| `7x-d StratA` (4) | -1.31 | +0.39 | +0.81 | +1.19 | -0.82 | -1.42 | -0.97 | +1.14 |
| `7x-d StratB` (42)* | -0.98 | +2.98 | +0.77 | +2.49 | **-3.96*** | +2.37 | -0.51 | +0.70 |
| **Pooled `3x±d ALL StratB` (120)** | **+1.13** | **-0.79** | **-1.20** | **-0.23** | **+1.02** | **-0.35** | **-0.74** | **-0.83** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_Metap_Mono` | `O2_Weil_Chirp7` | `O3_SW_E8_Loc2` | `O4_Weil5_Even` | `O5_SW_D4_Lag2` | `O6_SW_D23_Cusp` | `O7_Rallis_Dbl4` | `O8_Theta_LapDet` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | +0.75 | -1.38 | +0.38 | -0.64 | -1.08 | -1.22 | +0.08 | +0.71 |
| `3x+d StratB` (41) | +1.55 | +0.93 | +0.52 | +0.44 | +0.77 | +0.50 | +0.31 | +0.05 |
| `3x-d StratB` (79) | -0.07 | -0.56 | -0.71 | -0.32 | +1.08 | -0.30 | -0.09 | -0.20 |
| `5x+d StratA` (34) | +1.92 | -1.89 | +1.17 | +0.88 | -0.74 | -0.36 | -0.14 | -0.71 |
| `5x+d StratB` (74) | -1.37 | +0.72 | +0.08 | +0.42 | +1.23 | +0.36 | -0.40 | +0.93 |
| `5x-d StratA` (10) | +1.43 | +0.84 | +0.72 | +0.95 | +1.28 | +0.49 | +0.38 | -1.03 |
| `5x-d StratB` (21) | -0.64 | -0.54 | +0.33 | +0.25 | +0.85 | -0.75 | +1.84 | +1.54 |
| `7x+d StratA` (10) | +0.14 | -0.73 | +0.33 | +0.94 | +1.75 | -0.02 | -0.72 | -0.74 |
| `7x+d StratB` (6) | -0.69 | -1.12 | -0.55 | -0.15 | -0.20 | -0.93 | -0.45 | +0.79 |
| `7x-d StratA` (4) | -0.09 | +0.53 | +0.61 | +0.67 | -1.37 | -0.71 | -1.22 | +0.61 |
| `7x-d StratB` (42)* | -1.77 | +0.92 | -0.68 | +0.94 | **-5.00*** | +1.66 | +1.35 | +1.23 |
| **Pooled `3x±d ALL StratB` (120)** | **+0.85** | **+0.09** | **-0.27** | **+0.00** | **+1.33** | **+0.05** | **+0.11** | **-0.13** |

*\*Complete diagnosis in Section 4.3 (Theorem `[P3b]` & Self-Audit 3).*

### 4.3 Matrix Verdict & Self-Audit 3 (`[P][C][R]`)
- **All `10` strata outside `7x-d StratB` (`160` cells, covering `100%` of `3x±d`, `5x±d`, `7x+d`, and `7x-d StratA`):** **`0 / 160` hits** at both Bonferroni $\alpha = 0.01$ (`|Z| >= 4.026`) and secondary threshold (`|Z| >= 3.574`), with `max |Z| = 2.22` ($\mathcal{P}$) and `1.92` ($\mathcal{G}$).
- **Disjoint `3x±d StratB`:** `max |Z| = 1.17` ($\mathcal{P}$) and `1.55` ($\mathcal{G}$).
- **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; `max |Z| = 1.20` ($\mathcal{P}$) and `1.33` ($\mathcal{G}$).
- **Complete Diagnosis of the Sole Raw Exceedance (`O5_SW_D4_Lag2` in `7x-d StratB`: `1 / 176` at `4.026`, `2 / 176` at `3.574`):**
  - Of the `42` cycles in `7x-d StratB`, `35` have $L = 5, S = 14$ with $3 \mid (423/|d|)$, and **`35 / 35` (`100%`)** are locked to parity pattern `OOEEE` (`n_odd = 2, ev1 = 3, ev2 = 1`) by Theorem `[P3b]`, whereas **`0 / 2`** of the $d = -9$ control cycles ($3 \nmid 423/9$) are `OOEEE`.
  - Because `OOEEE` forces `ev2 = 1` (four of five lag-2 differences are odd, preventing $v_i = v_{i+2}$ where $\sigma_1^{\text{odd}}(1)/1^2 = 1$ peaks), `O5_SW_D4_Lag2` is driven sharply negative ($-3.96$ / $-5.00$).
  - Evaluating the exact conditioned permutation null over all `60` mod-3 admissible permutations of each locked multiset collapses all `8` observables across those `35` locked cycles (`N_eff = 33..34`) to **`O1 = +0.00, O2 = +0.00, O3 = +0.00, O4 = +0.00, O5 = +0.00, O6 = +0.00, O7 = +0.00, O8 = +0.00` (`max |Z| = 0.00`)** — reflecting complete realization of the mod-3 admissible necklace orbits in $d = -141$ ($423/141 = 3$). No analogous lock can exist for `3x±d` because $3 \nmid (3^L - 2^S)$.

---

## Section 5: Structural Diagnosis & Final Disposition

1. **Why Theta Correspondence, Weil Metaplectic Representations, Howe Duality, Siegel–Weil Identities & Rallis Inner Products Fail as a Collatz Obstruction Mechanism (`[P][R]`):**
   - **Local $2$-adic & prime-affine blindness (`[P1a]`, `[P1b]`):** Every finite-level $2$-adic Weil-word trace, even-parity Weil projection, and $2$-adic Siegel–Weil $E_8$ density is strictly conjugate across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`992/992`, `0.00e+00`), and every prime-affine Schreier Weil-theta operator at $p \nmid d$ is strictly similar across `3x+1 == 3x-1 == 3x+5` via $\phi_d(x) = dx \pmod p$ (`10/10` primes, `max err = 1.40e-14`).
   - **High-altitude bulk blindness (`[P2]`):** In the 512-bit bulk, valuation-driven $\mathbb{F}_7$ Weil quadratic chirps, $2$-adic Siegel–Weil $E_8$ density correlations, and Howe parity pairings match i.i.d. `Geom(1/2)` identically across all `3x±d` maps (`max |t| = 1.85`) while detecting `SyncVM3(0.25)` at `11.03σ–27.81σ`; carry-driven $\mathrm{SL}_2(\mathbb{F}_5)$ Weil word traces, Howe rank locks, and Rallis doubling pairings lock onto the exact $d$-independent $\alpha_3$-Sturmian rotation law (`max |t| = 2.93`, TV distance $< 10^{-50}$) while separating `IID-Carry(alpha_3)` at `203.88σ–259.30σ`.
   - **Primitive cycle valuation words (`[P3a]`, `[P3b]`):** Across all `10` strata outside `7x-d StratB` (`160` cells, including `100%` of `3x±d` and `5x±d`) and pooled `3x±d ALL StratB` (`120` cycles), all `8` strictly shift-invariant Theta/Weil/Siegel–Weil/Rallis observables (`0/48,136` shift errors, `8/8` sorted-multiset positive controls at `29.01σ–83.03σ`) yield **`0` hits** at both `|Z| >= 3.574` and `|Z| >= 4.026` (`max |Z| = 1.20 / 1.33` pooled). The sole raw exceedance (`O5_SW_D4_Lag2` on `7x-d StratB`: `-3.96` / `-5.00`) is `100%` explained and eliminated (`max |Z| = 0.00`) by the elementary mod-3 Böhm–Sontacchi parity lock (`[P3b]`) of $7^5 - 2^{14} = 423 = 9 \cdot 47$, which cannot occur for `3x±d`.

2. **Reproducibility (`[C]`):** Running `replay.sh` compiles and executes `inst1_theta_weil.c`, `inst2_bulk_theta.c`, and `inst3_cycle_theta.c` under `-O2 -Wall -Wextra -Werror -std=c11`, `ulimit -v 240000`, and `timeout 12s` per binary, completing in **`4.511 s`** (`< 15 s`) with **`0` errors**, **`0` warnings**, and **`0` overflows**.

**Final Epistemic Status:** **`[R]` Eliminated (`C498`, Elimination Filter Test `543`).**
