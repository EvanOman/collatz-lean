# Wave 206A — 490 CONTINENTS MILESTONE: Continent 489 (Crystalline Cohomology, Dieudonné Crystals, Mazur–Ogus Newton-above-Hodge & Fontaine–Laffaille Modules, Test 528) & Continent 490 (Minimal Model Program, Mori Dream Spaces, Birational Flips/Flops, Fujita–Li $\delta$-Invariant & K-Stability of Fano Varieties, Test 529)

> **Wave Status:** **`[R]` Eliminated (Candidate Dossier #217 — 490 Continents Milestone: Two `[0-HIT]` Virgin Continents C489 & C490, Elimination Filter Tests 528–529)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `C489` (`3.75 s`, `0` errors, `0` overflows) + `C490` (`5.55 s`, `0` errors, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.

---

## Part I — Continent 489 (`Test 528`): Crystalline Cohomology, Dieudonné Crystals, Mazur–Ogus Newton-above-Hodge, Ekedahl–Oort Strata & Fontaine–Laffaille Modules

# Wave 206A-A (`C489`, Elimination Filter Test `528`): Crystalline Cohomology, Dieudonné Crystals, Mazur–Ogus Newton-above-Hodge Theorem, Ekedahl–Oort Strata, Cartier–Manin Operators & Fontaine–Laffaille Modules Applied to Generalized Collatz Dynamics

**Epistemic Verdict:** **`[R]` ELIMINATED / REFUTED** as a $3x+1$-specific obstruction or cycle-discriminating mechanism (`0 / 176` Bonferroni exceedances at BOTH `3.574` and `4.026` across the complete `413`-cycle primitive atlas; complete high-altitude 512-bit bulk $d$-blindness across all six `3x±d` maps with $\max |t| = 1.50$ on Channel A and $\max |t| = 1.02$ on Channel B; exact $2$-adic 5-map Dieudonné conjugacy `[P1a]` and exact prime-affine 3-map Schreier $F$-crystal $d$-invariance `[P1b]`).

**Replay Verification:** `3` standalone strict-C11 instruments (`inst1_crystalline.c`, `inst2_bulk_crystalline.c`, `inst3_cycle_crystalline.c`) compiled via `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed end-to-end via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary: **`0` total errors**, **`0` compiler warnings**, **`0` overflows**, **`3.771s`** total wall-clock time (`0` Lean LOC touched).

---

## Epistemic Tagging Legend
- **`[P]`** Proved theorem with a complete, self-contained proof in this report.
- **`[C]`** Exact integer/modular/rational or machine-precision verified computation from the three strict-C11 instruments.
- **`[R]`** Refuted / eliminated mechanism as a discriminator of $3x+1$ non-trivial cycles or additive shifts $d$.
- **`[H]`** Open structural observation (not claimed as a Collatz obstruction).

---

## 1. Executive Summary & Epistemic Ledger

Wave 206A-A (`C489`, Elimination Filter Test `528`) evaluates the strictly virgin (`[0-HIT]`) arithmetic-geometric bridge connecting **Crystalline Cohomology** $H^i_{\mathrm{cris}}(X/W(k))$ and **$F$-crystal / Dieudonné module theory**—specifically **Dieudonné–Manin $F$-isocrystal slope classification** ($G_{r,s}$, $M_\lambda = K_0[\sigma]/(\sigma^s - p^r)$), the **Mazur–Ogus Newton-above-Hodge theorem** ($\operatorname{NP}(F) \ge \operatorname{HP}(X)$ with ordinary-to-supersingular defect $h_{\mathrm{NO}} = \sum (y_{\mathrm{NP}} - y_{\mathrm{HP}})$), **Ekedahl–Oort $BT_1$ strata** and Oort canonical filtrations on $\mathcal{A}_g$, **Cartier–Manin / Hasse–Witt matrices** and **Katz $p$-curvature** on curves and connections over $\mathbb{F}_p$, **Fontaine–Laffaille strongly divisible lattices** ($0 \le i \le p-2$, $\sum p^{-i}\varphi(\mathrm{Fil}^i M) = M$), and **Grothendieck–Messing crystalline deformation** ($p$-divisible group Grassmannian dimension $d(h-d)$)—to the accelerated Collatz family $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$.

| Claim ID | Tag | Statement | Quantitative Evidence (`replay.sh`, `0` errors) |
| :--- | :--- | :--- | :--- |
| **Classical Crystalline Foundations** | `[C]` | Exact Dieudonné–Manin / Mazur–Ogus verification across elliptic curves, genus-$2$ abelian surfaces, all `5` genus-$3$ symmetric Newton polygons, K3 surfaces of heights $1 \le h \le 10$ ($h_{\mathrm{NO}} = h - 1$) + supersingular K3 ($h_{\mathrm{NO}} = 21$, Artin $\sigma_0 \in \{1..10\}$), asymmetric $G_{r,s}$ ($h_{\mathrm{NO}} = rs/2$); all `14/14` Ekedahl–Oort $BT_1$ strata ($g=1,2,3$); `137` Legendre & `36` genus-$2$ Cartier–Manin curves + Igusa simple-root & Katz $p$-curvature tests; `21/21` Fontaine–Laffaille strongly divisible lattices mod $p^4$ ($p \in \{5,7,11\}$) | `27` isocrystal cases, `14/14` EO strata, `137` Legendre (`27` ss), `36` genus-2 (`25` ord, `6` ao, `5` $p$-rank $0$), `6` Katz tests, `21/21` FL mod $p^4$ (`0` errors, `inst1_crystalline.c`) |
| **Theorem 1 (`[P1a]`)** | `[P]` `[C]` | **Exact $2$-Adic Ruler-Word Dieudonné $F$-Crystal Conjugacy:** For every $k \ge 1$ and every odd $(q, d)$, the $k$-step parity map $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ is a bijection, locking composite Dieudonné crystals $F(\mathbf{b})V(\mathbf{b}) = 2^k I_2$, Mazur–Ogus defects $h_{\mathrm{NO}}$, mod-$2$ $BT_1$ $a$-numbers, and traces identically across `(3x+1, 3x-1, 3x+5, 5x+1, 7x+1)` | `25/25` exact bijections ($k = 3 \dots 7$, `5` maps), `5/5` bit-identical sums at every level $k$; at $k = 7$: $\sum 2h_{\mathrm{NO}} = 448$, $\sum a_{BT_1} = 222$, $\sum \mathrm{tr}(F) = 8125$ (`0` errors) |
| **Theorem 2 (`[P1b]`)** | `[P]` `[C]` | **Exact Prime-Affine Schreier $F$-Crystal & Cartier-Operator Rigidity:** Dilation $\tau_d(x) = dx \pmod p$ enforces exact similarity of $\mathcal{F}_p(q, d) = P_{g_0} + 2 P_{g_1^{(q,d)}}$ across all $d \not\equiv 0 \pmod p$ (`3x+1 == 3x-1 == 3x+5` on Lefschetz traces $\bmod p^3$, Hasse–Witt $p$-rank, Cartier $a$-number, and SCC count), while cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p` | `10/10` primes $p \in [11, 43]$ exact $\tau_d$ equivariance and `3x+1 == 3x-1 == 3x+5`; `10/10` separation vs `5x+1`, `7x+1`, and `3x+p`; unweighted Cartier $P_{g_0}+P_{g_1}$ recovers exact $p=11$ $3\cdot 5 \equiv 4$ duality (`9/10`) broken by slope weighting (`0` errors) |
| **Theorem 3 (`[P2a]`, `[P2b]`)** | `[P]` `[C]` `[R]` | **Exact 512-Bit Bulk Crystalline Analytical Laws & Complete Bulk $d$-Blindness:** Channel A (`A1_MO`, `A2_EOpr`, `A3_K3Or`) matches exact closed-form `Geom(1/2)` laws `(1/4, 7/8, 1/8)` across all `11` non-sticky ensembles and separates `SyncVM3(0.25)` `(5/16, 25/32, 25/128)` at `23.97σ–29.18σ`. Channel B (`B1_DMMO`, `B2_K3MO`, `B3_GMVr`) locks all six `3x±d` maps identically to exact Sturmian laws `(0, 3, 0.24441)` (`0` forbidden `00`/`111`, `0` balance violations), locks $\mathbb{F}_2[t]$ to `(1, 3/2, 0)`, and crushes `IID-Carry(a3)` at `77.96σ–160.81σ`, while remaining completely blind to $d$ across `3x±d` | `12 × 2,000 × 64` (`1,536,000` steps, `0` 1024-bit overflows); `3x±d` vs `3x+1`: $\max |t_A| = 1.50$, $\max |t_B| = 1.02$; `0 / 756,000` `00` and `0 / 744,000` `111` hits on `3x±d`; `min sep = 160.81σ` vs rate-matched `IID-Carry(a3)` (`inst2_bulk_crystalline.c`, `0` errors) |
| **Cycle Atlas (`[P3]`)** | `[P]` `[C]` `[R]` | **Complete `413`-Cycle Primitive Atlas Elimination:** `8` strictly cyclic-rotation-invariant crystalline / Dieudonné / Mazur–Ogus / Ekedahl–Oort / Cartier–Manin / Fontaine–Laffaille / Grothendieck–Messing observables pass every invariance (`0 / 6,017`) and sensitivity (`8 / 8`, $|Z_{\text{sorted}}| \in [24.1, 66.3]$) audit, yielding **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` | `413` cycles (`max_L = 167`, `max_S = 393`, `11` strata, `0` `3x-d StratA`); `0 / 176` hits ($\max |Z|_{\mathcal{P}} = 2.88$, $\max |Z|_{\mathcal{G}} = 2.35$); pooled `3x±d ALL StratB` (`120` cycles): $\max |Z|_{\mathcal{P}} = 1.15$, $\max |Z|_{\mathcal{G}} = 0.76$ (`inst3_cycle_crystalline.c`, `0` errors) |

---

## 2. Instrument 1 (`inst1_crystalline.c`): Exact Crystalline / Dieudonné / Mazur–Ogus / Ekedahl–Oort / Cartier–Manin / Fontaine–Laffaille Verification & Local Rigidity (`[P1a]`, `[P1b]`)

### 2.1 Classical Crystalline & Dieudonné Theorems Verified to `0` Errors (`[C]`)

To ensure that every algebraic-geometric structure is implemented faithfully rather than heuristically, `inst1_crystalline.c` verifies four standalone exact-arithmetic classical suites (`0` errors across all checks):

1. **Suite 1A — Dieudonné–Manin $F$-Isocrystal Classification, Mazur–Ogus Newton-above-Hodge Theorem & Grothendieck–Messing Deformations (`27` Exact Rational Cases `[C]`):**
   Every $p$-divisible group over $\overline{\mathbb{F}}_p$ decomposes up to isogeny into simple Barsotti–Tate factors $G_{r,s}$ ($\gcd(r, s) = 1$, height $h = r + s$, dimension $d = r$, slope $\lambda = r/(r+s)$, Dieudonné module $M_{r,s} = W(k)[F, V]/(F^s - V^r, FV - p)$), with Grothendieck–Messing universal deformation ring $R_{\mathrm{def}} \cong W(k)[[t_1, \dots, t_{d(h-d)}]]$ smooth of dimension $\dim \mathrm{Gr}(d, h) = d(h-d)$. Using exact rational arithmetic, Instrument 1 verifies $\operatorname{NP}(F) \ge \operatorname{HP}(X)$, exact endpoint coincidence, Manin slope symmetry $\lambda_k + \lambda_{h-1-k} = \text{const}$ on polarized varieties, and exact closed-form Mazur–Ogus defect $h_{\mathrm{NO}} = \sum_{k=1}^{h-1}(y_{\mathrm{NP}}(k) - y_{\mathrm{HP}}(k))$ across:
   - **Elliptic curves ($h=2, d=1$):** Ordinary $G_{0,1}\oplus G_{1,0}$ ($h_{\mathrm{NO}} = 0$) and supersingular $G_{1,1}$ ($h_{\mathrm{NO}} = 1/2$).
   - **Genus-$2$ abelian surfaces ($h=4, d=2$):** Ordinary $(0,0,1,1)$ ($h_{\mathrm{NO}} = 0$), almost ordinary $(0,1/2,1/2,1)$ ($h_{\mathrm{NO}} = 1/2$), and supersingular $(1/2,1/2,1/2,1/2)$ ($h_{\mathrm{NO}} = 2$).
   - **Genus-$3$ abelian threefolds ($h=6, d=3$, all `5` symmetric Newton polygons):** $(0^3,1^3)$ ($h_{\mathrm{NO}} = 0$), $(0^2, (1/2)^2, 1^2)$ ($h_{\mathrm{NO}} = 1/2$), $(0, (1/2)^4, 1)$ ($h_{\mathrm{NO}} = 2$), non-supersingular $p$-rank-$0$ $G_{1,2}\oplus G_{2,1}$ with slopes $((1/3)^3, (2/3)^3)$ ($h_{\mathrm{NO}} = 3$), and supersingular $G_{1,1}^3$ ($h_{\mathrm{NO}} = 9/2$), strictly ordered along the specialization poset.
   - **K3 surfaces $H^2_{\mathrm{cris}}(X/W)$ ($b_2 = 22$, Hodge numbers $h^{2,0} = 1, h^{1,1} = 20, h^{0,2} = 1$):** All `10` finite formal-Brauer heights $h \in \{1, \dots, 10\}$ (slopes $(1 - 1/h)^h, 1^{22-2h}, (1 + 1/h)^h$), verifying the exact closed-form Mazur–Ogus defect $h_{\mathrm{NO}}(\mathrm{K3}, h) = h - 1$, plus the supersingular K3 ($h = \infty$, pure slopes $1^{22}$, $h_{\mathrm{NO}} = 21$) and Artin invariant $\sigma_0 \in \{1, \dots, 10\}$ (discriminant valuation $2\sigma_0$, Ogus crystalline Torelli moduli dimension $\sigma_0 - 1$).
   - **Asymmetric simple Barsotti–Tate groups $G_{r,s}$ (`6` coprime pairs $(1,2)$ through $(2,5)$):** Verifying exact Mazur–Ogus defect $h_{\mathrm{NO}}(G_{r,s}) = rs/2$ and deformation dimension $rs$.

2. **Suite 1B — Ekedahl–Oort Strata & Oort Canonical Filtration on Symmetric $BT_1$ Dieudonné Modules (`14 / 14` Exact Strata for $g = 1, 2, 3$ `[C]`):**
   For each $g \in \{1, 2, 3\}$ and every one of the $2^g$ final Weyl elements $w \in {}^I W(C_g)$ ($2 + 4 + 8 = 14$ strata), Instrument 1 explicitly constructs the $2g \times 2g$ matrices $(F, V)$ over $\mathbb{F}_5$ and verifies:
   - Exact $BT_1$ identities $\mathrm{rank}(F) = \mathrm{rank}(V) = g$, $FV = VF = 0$, and symplectic compatibility $F^T J = J V$;
   - Exact closure of Oort's canonical filtration (smallest subspace set containing $\{0, M\}$ closed under $V(-)$ and $F^{-1}(-)$), verifying total ordering by inclusion and extracting the exact elementary sequence $\varphi(i) = \dim V(M_i)$ ($0 \le i \le g$);
   - Exact agreement across all `14 / 14` strata of $p$-rank $f = \mathrm{rank}(F^{2g}) = \max\{i : \varphi(i) = i\}$, $a$-number $a = \dim(\ker F \cap \ker V) = g - \varphi(g)$, and Moonen's stratum dimension identity $\sum_{i=1}^g \varphi(i) = \binom{g+1}{2} - \ell(w)$ (including the $g=2$ non-superspecial supersingular stratum $f=0, a=1, \dim=1$ and the $g=3$ $p$-rank-$0$ strata of dimensions $3, 2, 1, 0$).

3. **Suite 1C — Cartier–Manin / Hasse–Witt Matrices & Katz $p$-Curvature (`[C]`):**
   - **Legendre elliptic curves $E_\lambda: y^2 = x(x-1)(x-\lambda)$ over $\mathbb{F}_p$:** Exhaustively tested across all `137` curves over $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31\}$ (`27` supersingular): verified exact polynomial identity $[x^{p-1}] f(x)^{(p-1)/2} \equiv (-1)^{(p-1)/2} H_p(\lambda) \pmod p$ for the Deuring polynomial $H_p(\lambda) = \sum_{j=0}^{(p-1)/2} \binom{(p-1)/2}{j}^2 \lambda^j$, exact Cartier–Manin congruence $a_p(E_\lambda) \equiv [x^{p-1}] f^{(p-1)/2} \pmod p$ against direct point counting on `137/137` curves, exact supersingular equivalence $H_p(\lambda) \equiv 0 \iff p \mid a_p$, and Igusa's theorem that $H_p(\lambda)$ has zero repeated roots over $\mathbb{F}_p$ (`0` errors).
   - **Genus-$2$ hyperelliptic curves $C: y^2 = x^5 + a x^3 + b x + 1$ over $\mathbb{F}_p$ ($p \in \{5, 7, 11, 13\}$, `36` curves):** Verified exact $2 \times 2$ Cartier–Manin Hasse–Witt matrix $M_{\mathrm{HW}} = (c_{ip - j})_{1 \le i,j \le 2}$ trace congruence $\mathrm{tr}(M_{\mathrm{HW}}) \equiv p + 1 - \#C(\mathbb{F}_p) \pmod p$ (`36/36` exact) and $p$-rank classification $\mathrm{rank}_{\mathbb{F}_p}(M_{\mathrm{HW}}^2)$ realizing all three strata (`25` ordinary, `6` almost ordinary, `5` $p$-rank $0$).
   - **Katz $p$-curvature (`6` matrix tests over $p \in \{5, 7, 11\}$):** Verified on truncated connections $D = \frac{d}{dt} + g(t)$ over $\mathbb{F}_p[t]/(t^{p+2})$ that the integrable logarithmic connection $g(t) = (1-t)^{-1}$ has identically vanishing $p$-curvature $\psi_p(D) = D^p = 0$, whereas the non-integrable connection $g(t) = t^{p-1}$ realizes Wilson's theorem inside Katz $p$-curvature: $D^p(1) \equiv (p-1)! \equiv -1 \pmod p$ (`0` errors).

4. **Suite 1D — Fontaine–Laffaille Strongly Divisible Lattices Mod $p^4$ (`21 / 21` Cases across $p \in \{5, 7, 11\}$ `[C]`):**
   Within the Fontaine–Laffaille bound $0 \le i \le p - 2$ (supporting Hodge–Tate weights $\{0, 1\}$ and $\{0, 1, 2\}$ for $p \ge 5$), strong divisibility $\sum_{i=0}^{p-2} p^{-i}\varphi(\mathrm{Fil}^i M) = M$ is equivalent in an adapted basis to $\Phi_{\mathrm{FL}} = [p^{-w_j}\varphi(e_j)] \in GL_n(\mathbb{Z}_p)$. Across all `3` primes $p \in \{5, 7, 11\}$, Instrument 1 verifies:
   - `2×2` lattices (ordinary, supersingular, and non-strongly-divisible counterexample with $v_p(\det \Phi_{\mathrm{FL}}) = 1$), constructing exact inverses $\Phi_{\mathrm{FL}}^{-1} \bmod p^4$ and verifying $\Phi_{\mathrm{FL}}\Phi_{\mathrm{FL}}^{-1} \equiv I_2 \pmod{p^4}$ and $\operatorname{NP} \ge \operatorname{HP}$;
   - `3×3` K3 lattices (ordinary slopes $(0,1,2)$ with $h_{\mathrm{NO}} = 0$; height-$2$ slopes $(1/2,1/2,2)$ with $h_{\mathrm{NO}} = 1/2$; pure supersingular slopes $(1,1,1)$ with $h_{\mathrm{NO}} = 2$; and non-strongly-divisible counterexample), verifying exact Mazur–Ogus defects (`21/21` exact, `0` errors).

---

### 2.2 Theorem 1 (`[P1a]`): Exact $2$-Adic Ruler-Word Dieudonné $F$-Crystal Rigidity (`[P]`, `[C]`)

> **Theorem 1 (`[P1a]`, `[P]`).** *Let $C_{q,d}(x) = x/2$ (even $x$) and $(qx+d)/2$ (odd $x$) be the compressed Collatz map on $\mathbb{Z}_2$ for any odd integers $q, d$, and let $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ map $x \bmod 2^k$ to its $k$-step parity vector $(C_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$.*
> 1. *For every $k \ge 1$ and every odd $(q, d)$, $\Psi_{q,d}^{(k)}$ is a bijection.*
> 2. *Consequently, for any functor $\mathbf{b} \mapsto (M(\mathbf{b}), F(\mathbf{b}), V(\mathbf{b}))$ assigning a $2$-adic Dieudonné crystal ($FV = VF = 2^k I$), Mazur–Ogus defect $h_{\mathrm{NO}}$, or mod-$2$ $BT_1$ Ekedahl–Oort invariant to $k$-step parity words, the pushforward multiset over $\mathbb{Z}/2^k\mathbb{Z}$ is **strictly identical** across all odd $(q, d)$.*

*Proof.* Base case $k = 1$: $\Psi_{q,d}^{(1)}(x) = x \bmod 2$ is the identity on $\mathbb{Z}/2\mathbb{Z}$. For the inductive step, assume $\Psi_{q,d}^{(k)}$ is bijective on $\mathbb{Z}/2^k\mathbb{Z}$ and compare $x$ and $x' = x + 2^k \pmod{2^{k+1}}$. Since $k \ge 1$, $x$ and $x'$ share the same initial parity $b_0$. If $b_0 = 0$, $C_{q,d}(x') = C_{q,d}(x) + 2^{k-1} \pmod{2^k}$; if $b_0 = 1$, $C_{q,d}(x') = C_{q,d}(x) + q \cdot 2^{k-1} \equiv C_{q,d}(x) + 2^{k-1} \pmod{2^k}$ because $q$ is odd. Thus $C_{q,d}(x)$ and $C_{q,d}(x')$ are distinct modulo $2^k$, so by the induction hypothesis their remaining $k$-step parity vectors differ. Hence $\Psi_{q,d}^{(k+1)}$ is injective on the finite set $\mathbb{Z}/2^{k+1}\mathbb{Z}$ and therefore bijective. For any two odd pairs $(q_1, d_1)$ and $(q_2, d_2)$, $\pi = (\Psi_{q_2,d_2}^{(k)})^{-1} \circ \Psi_{q_1,d_1}^{(k)}$ is an explicit bijection on $\mathbb{Z}/2^k\mathbb{Z}$ conjugating parity words identically, forcing all Dieudonné / Mazur–Ogus / $BT_1$ multisets to match identically. $\square$

**Computational Audit (`[C]`):** Tested in Suite 1E for $k \in \{3, 4, 5, 6, 7\}$ across all `5` maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`) with Dieudonné crystal generators $F(0) = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$ (ordinary), $F(1) = \begin{pmatrix} 0 & -2 \\ 1 & 2 \end{pmatrix}$ (Eisenstein supersingular), and dual Verschiebung $V(b) = 2 F(b)^{-1}$ (`FV = VF = 2^k I_2` verified on every word, `25/25` bijections, `0` errors):

| Level $k$ | $|\mathbb{Z}/2^k\mathbb{Z}|$ | 5-Map Match | Exact $\sum 2 h_{\mathrm{NO}}$ | Exact $\sum a_{BT_1}$ | Exact $\sum \mathrm{tr}(F(\mathbf{b}))$ |
|---:|---:|:---:|---:|---:|---:|
| `3` | `8` | **5/5 EXACT** | `12` | `11` | `50` |
| `4` | `16` | **5/5 EXACT** | `28` | `24` | `175` |
| `5` | `32` | **5/5 EXACT** | `75` | `51` | `625` |
| `6` | `64` | **5/5 EXACT** | `192` | `107` | `2250` |
| `7` | `128` | **5/5 EXACT** | `448` | `222` | `8125` |

---

### 2.3 Theorem 2 (`[P1b]`): Exact Prime-Affine Schreier $F$-Crystal & Cartier-Operator Rigidity (`[P]`, `[C]`)

> **Theorem 2 (`[P1b]`, `[P]`).** *For any odd prime $p$ with $p \nmid q$, let $g_0(x) = 2^{-1} x$ and $g_1^{(q,d)}(x) = 2^{-1}(qx + d)$ act on $\mathbb{F}_p$, and define the slope-weighted Schreier $F$-crystal Frobenius $\mathcal{F}_p(q, d) = P_{g_0} + w P_{g_1^{(q,d)}} \in M_p(\mathbb{Z}/p^3\mathbb{Z})$ (with mod-$p$ Cartier / Hasse–Witt reduction $\overline{\mathcal{F}}_p \in M_p(\mathbb{F}_p)$).*
> 1. *($d$-Invariance for $p \nmid d$): For every $d \in \mathbb{F}_p^\times$, the scaling permutation $\tau_d(x) = dx \pmod p$ satisfies $P_{\tau_d} \mathcal{F}_p(q, 1) P_{\tau_d}^{-1} = \mathcal{F}_p(q, d)$. Consequently, all crystalline Lefschetz traces $\mathrm{tr}(\mathcal{F}_p^k) \bmod p^3$, mod-$p$ Hasse–Witt stable $p$-rank $\mathrm{rank}_{\mathbb{F}_p}(\overline{\mathcal{F}}_p^p)$, Cartier $a$-number $p - \mathrm{rank}_{\mathbb{F}_p}(\overline{\mathcal{F}}_p)$, and SCC counts are strictly identical for all $d \not\equiv 0 \pmod p$.*
> 2. *(Abelian collapse for $p \mid d$): When $d \equiv 0 \pmod p$, both $g_0$ and $g_1^{(q,0)}$ are scalar multiplications fixing $0 \in \mathbb{F}_p$, decomposing $\mathbb{F}_p$ into $\ge 2$ strongly connected components ($\{0\}$ and cosets of $\langle 2^{-1}, 2^{-1} q \rangle \le \mathbb{F}_p^\times$).*

*Proof.* For $x \in \mathbb{F}_p$, $\tau_d(g_0(x)) = d \cdot 2^{-1} x = g_0(\tau_d(x))$ and $\tau_d(g_1^{(q,1)}(x)) = d \cdot 2^{-1}(qx + 1) = 2^{-1}(q(dx) + d) = g_1^{(q,d)}(\tau_d(x))$. Thus $P_{\tau_d}$ conjugates $P_{g_0}$ to $P_{g_0}$ and $P_{g_1^{(q,1)}}$ to $P_{g_1^{(q,d)}}$, preserving every similarity invariant of $\mathcal{F}_p$ over $\mathbb{Z}/p^3\mathbb{Z}$ and $\mathbb{F}_p$. For $p \mid d$, $g_0(0) = g_1^{(q,0)}(0) = 0$ isolates $\{0\}$ from $\mathbb{F}_p^\times$, forcing $\ge 2$ SCCs, whereas for $p \nmid d$ and $q \not\equiv 1 \pmod p$, the commutator $g_1 g_0^{-1} g_1^{-1} g_0$ is a nonzero translation generating transitive action on $\mathbb{F}_p$ (`1` SCC). $\square$

**Computational Audit (`[C]`):** Verified in Suite 1F across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ (`0` errors):
- Explicit entry-by-entry $\tau_d$-equivariance for `d = -1` and `d = +5` on `10 / 10` primes (`0` errors);
- Exact equality **`3x+1 == 3x-1 == 3x+5`** on **`10 / 10`** primes across all `8` crystalline power traces $\mathrm{tr}(\mathcal{F}_p^k) \bmod p^3$ ($k = 1 \dots 8$), Hasse–Witt $p$-rank, Cartier $a$-number, and SCC count (`1` SCC);
- Slope-weighted $F$-crystal $\mathcal{F}_p = P_{g_0} + 2 P_{g_1}$ cleanly separates `3x+1` from `5x+1` (**`10 / 10`**), `7x+1` (**`10 / 10`**), and Abelian `3x+p` (**`10 / 10`**, $\ge 2$ SCCs);
- Unweighted Cartier sum $P_{g_0} + P_{g_1}$ separates `5x+1` on `9 / 10` primes and `7x+1` on `10 / 10`, revealing the exact $p = 11$ inverse-slope duality $3 \cdot 5 = 15 \equiv 2^2 \pmod{11}$ (where $(g_1^{(3,1)})^{-1}$ is dilation-conjugate to $g_1^{(5,1)}$), immediately broken once the crystalline slope weight $w = 2$ distinguishes the odd branch from the even branch (`[H]`).

---

## 3. Instrument 2 (`inst2_bulk_crystalline.c`): Exact 512-Bit Bulk Crystalline / Dieudonné Dynamics (`[P2a]`, `[P2b]`)

### 3.1 Exact Analytical Bulk Theorems (`[P2a]`, `[P2b]`)

We evolve `12` ensembles $\times$ `2,000` Benford-stationary 512-bit odd trajectories ($x_0 \in [2^{511}, 2^{512})$, $\log_2 x_0 \bmod 1 \sim \mathrm{Uniform}[0, 1)$) for $W = 64$ steps inside exact 1024-bit unsigned integer arithmetic (`1,536,000` steps total, **`0` overflows**). At each step $t$, record the $2$-adic valuation $v_t = v_2(q x_t + d) \ge 1$ and the MSB carry bit $c_t = \mathrm{bitlen}(q x_t + d) - \mathrm{bitlen}(x_t) - \lfloor \log_2 q \rfloor \in \{0, 1\}$. The synthetic sticky-memory control `SyncVM3(r)` ($r = 1/4$) keeps $v_{t+1} = v_t$ with probability $r$ and draws a fresh $v_{t+1} \sim \mathrm{Geom}(1/2)$ with probability $1 - r$ (preserving the exact stationary marginal $\mathrm{Geom}(1/2)$), with valuation-coupled carry $c_t = \mathbf{1}[v_t \ge 3]$.

> **Theorem 3A (`[P2a]`, `[P]` — Exact Channel A Closed-Form Expectations under `Geom(1/2)` and `SyncVM3(r)`).**
> *On the valuation sequence $(v_0, \dots, v_{W-1})$, define three crystalline observables:*
> 1. **`A1_MO` (2-Step Dieudonné–Manin Mazur–Ogus Defect):** Attach $F_S = \begin{pmatrix} 0 & -2 \\ 1 & 0 \end{pmatrix}$ if $v_t = 1$ and $F_O = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$ if $v_t \ge 2$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} h_{\mathrm{NO}}(F(v_{t+1}) F(v_t))$.
> 2. **`A2_EOpr` (2-Step Genus-2 Ekedahl–Oort $BT_1$ Hasse–Witt $p$-Rank):** Form $H_t = \begin{pmatrix} \mathbf{1}[v_t \ge 2] & \mathbf{1}[v_t = 2] \\ \mathbf{1}[v_{t+1} = 2] & \mathbf{1}[v_{t+1} \ge 2] \end{pmatrix} \in M_2(\mathbb{F}_2)$ (realizing all four Ekedahl–Oort strata of $\mathcal{A}_2$, including non-superspecial supersingular $(f=0, a=1)$ at $(v_t, v_{t+1}) = (2, 2)$ where $H_t \neq 0, H_t^2 = 0$); measure $\frac{1}{W-1}\sum_{t=0}^{W-2} \mathrm{rank}_{\mathbb{F}_2}(H_t^2)$.
> 3. **`A3_K3Or` (3-Step $p=5$ Fontaine–Laffaille K3 Ordinary Fraction):** Attach $F_{\mathrm{K3}}(0) = \mathrm{diag}(1,5,25)$ ($v_t \ge 2$) and $F_{\mathrm{K3}}(1) = \begin{pmatrix} 0 & 0 & 25 \\ 1 & 0 & 0 \\ 0 & 5 & 0 \end{pmatrix}$ ($v_t = 1$) to $K_t = F_{\mathrm{K3}}(b_{t+2}) F_{\mathrm{K3}}(b_{t+1}) F_{\mathrm{K3}}(b_t)$; measure $\frac{1}{W-2}\sum_{t=0}^{W-3} \mathbf{1}[h_{\mathrm{NO}}(K_t) = 0]$.
>
> *Under `SyncVM3(r)` (with `Geom(1/2)` corresponding to $r = 0$, and all high-altitude Collatz maps agreeing up to $O(2^{-100})$ by `[P1a]`):*
> $$\mathbb{E}[\mathrm{A1\_MO}] = \frac{1+r}{4}, \qquad \mathbb{E}[\mathrm{A2\_EOpr}] = \frac{7 - 3r}{8}, \qquad \mathbb{E}[\mathrm{A3\_K3Or}] = \frac{(1+r)^2}{8}.$$
> *At $r = 0$ (`Geom(1/2)`): $(1/4, 7/8, 1/8) = (0.250000, 0.875000, 0.125000)$. At $r = 1/4$ (`SyncVM3(0.25)`): $(5/16, 25/32, 25/128) = (0.312500, 0.781250, 0.1953125)$.*

*Proof.* Any coarse partition $C_1, \dots, C_m$ of $\mathbb{Z}_{\ge 1}$ with $\mathrm{Geom}(1/2)$-masses $p_i$ yields an exact Markov chain under `SyncVM3(r)` with joint pair probabilities $P(i, j) = r p_i \delta_{ij} + (1 - r) p_i p_j$.
1. Direct matrix multiplication yields $F_S^2 = -2 I_2$ ($\mathrm{tr} = -4, h_{\mathrm{NO}} = 1$) while $F_O^2, F_O F_S, F_S F_O$ all have odd trace ($h_{\mathrm{NO}} = 0$). Hence $\mathbb{E}[\mathrm{A1\_MO}] = P(v_t = 1, v_{t+1} = 1) = \frac{r}{2} + \frac{1-r}{4} = \frac{1+r}{4}$.
2. Partitioning into $C_1 = \{1\}, C_2 = \{2\}, C_3 = \{v \ge 3\}$ ($p_1 = 1/2, p_2 = p_3 = 1/4$), direct evaluation of $H_t^2 \bmod 2$ gives $p$-rank $2$ on $\{(2,3),(3,2),(3,3)\}$ (total mass $(3+r)/16$), $p$-rank $1$ on $\{(1,2),(2,1),(1,3),(3,1)\}$ (mass $(8-8r)/16$), and $p$-rank $0$ on $\{(1,1),(2,2)\}$ (mass $(5+7r)/16$), yielding $\mathbb{E}[\mathrm{A2\_EOpr}] = \frac{2(3+r) + (8-8r)}{16} = \frac{7-3r}{8}$.
3. Since $F_{\mathrm{K3}}(0) = \mathrm{diag}(1,5,25)$ and $F_{\mathrm{K3}}(1) = C_3 \mathrm{diag}(1,5,25)$, $K_t$ has slopes $(0,3,6)$ ($h_{\mathrm{NO}} = 0$) iff $(b_t, b_{t+1}, b_{t+2}) = (0,0,0)$ and pure supersingular slopes $(3,3,3)$ ($h_{\mathrm{NO}} = 6$) on all other `7` triples. By the 2-state Markov property $P(0 \mid 0) = (1+r)/2$, $\mathbb{E}[\mathrm{A3\_K3Or}] = \frac{1}{2}\bigl(\frac{1+r}{2}\bigr)^2 = \frac{(1+r)^2}{8}$. $\square$

> **Theorem 3B (`[P2b]`, `[P]` — Exact Channel B Sturmian, $\mathbb{F}_2[t]$ Phase-Lock & `IID-Carry` Laws + Bulk $d$-Blindness).**
> *On the MSB carry word $(c_0, \dots, c_{W-1}) \in \{0, 1\}^W$, define three crystalline observables:*
> 1. **`B1_DMMO` (2-Step Carry Dieudonné–Manin Mazur–Ogus Defect):** Attach $F_S$ to $c_t = 0$ and $F_O$ to $c_t = 1$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} h_{\mathrm{NO}}(F(c_{t+1}) F(c_t)) = \frac{1}{W-1}\#\{t : c_t = c_{t+1} = 0\}$.
> 2. **`B2_K3MO` (3-Step Fontaine–Laffaille K3 Mazur–Ogus Defect):** Attach the strongly divisible height-$2$ K3 crystals $F_B(0) = \begin{pmatrix} 0 & 5 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 25 \end{pmatrix}$ and $F_B(1) = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 0 & 25 \\ 0 & 5 & 0 \end{pmatrix}$ to $K_t^{(B)} = F_B(c_{t+2}) F_B(c_{t+1}) F_B(c_t)$; measure $\frac{1}{W-2}\sum_{t=0}^{W-3} h_{\mathrm{NO}}(K_t^{(B)})$.
> 3. **`B3_GMVr` (Grothendieck–Messing 8-Step $p$-Divisible Group Dimension Variance):** Let $d_b = \sum_{j=0}^{7} c_{8b+j}$ ($b = 0, \dots, 7$) be the dimension of $\bigoplus_{j=0}^{7} G_{c_{8b+j},\, 1 - c_{8b+j}}$; measure the unbiased variance $V_8 = \frac{1}{7}\sum_{b=0}^{7}(d_b - \bar{d})^2$.
>
> *Let $\alpha_q = \{\log_2 q\}$ ($\alpha_3 = \log_2 3 - 1 \approx 0.5849625$, $\alpha_5 = \log_2(5/4) \approx 0.3219281$, $\alpha_7 = \log_2(7/4) \approx 0.8073549$). Provided $x_t > 2^{300}$ across the window ($|d| \le 11$), $(c_t)$ is a mechanical Sturmian word of slope $\alpha_q$ up to $O(2^{-300})$ boundary measure, yielding:*
> - **All six `3x±d` maps ($\alpha_3 \in (1/2, 2/3)$):** Both `00` and `111` are strictly forbidden, locking **`B1_DMMO` $\equiv 0$** and **`B2_K3MO` $\equiv 3$** identically (zero variance), and $\mathbb{E}[\mathrm{B3\_GMVr}] = \frac{15 - 3\{64\alpha_3\}}{56} \approx 0.244414$, strictly independent of $d$ (**complete bulk $d$-blindness**).
> - **`5x+1` ($\alpha_5 < 1/3$):** $\mathbb{E}[\mathrm{B1}] = 1 - 2\alpha_5 \approx 0.356144$, $\mathbb{E}[\mathrm{B2}] = \frac{3}{2} + \frac{9}{2}\alpha_5 \approx 2.948676$, $\mathbb{E}[\mathrm{B3}] = \frac{16 - \{64\alpha_5\}}{56} \approx 0.274939$.
> - **`7x+1` ($\alpha_7 > 2/3$):** $\mathbb{E}[\mathrm{B1}] \equiv 0$, $\mathbb{E}[\mathrm{B2}] = 6 - \frac{9}{2}\alpha_7 \approx 2.366903$, $\mathbb{E}[\mathrm{B3}] = \frac{15 + \{64\alpha_7\}}{56} \approx 0.279834$.
> - **$\mathbb{F}_2[t]$ polynomial Syracuse phase lock ($c_t \equiv 0$):** **`(B1, B2, B3) = (1, 3/2, 0)`** identically with zero variance.
> - **`IID-Carry(alpha_3)`:** $\mathbb{E}[\mathrm{B1}] = (1 - \alpha_3)^2 \approx 0.172256$, $\mathbb{E}[\mathrm{B2}] = \frac{3}{2} + \frac{9}{2}\alpha_3(1-\alpha_3) \approx 2.592516$, $\mathbb{E}[\mathrm{B3}] = 8\alpha_3(1-\alpha_3) \approx 1.942251$.

*Proof.* Evaluating $K_t^{(B)}$ on all `8` triples $(c_0, c_1, c_2) \in \{0, 1\}^3$ gives exact Newton slopes $(3/2, 3/2, 6)$ on `000` and $(0, 9/2, 9/2)$ on `111` ($h_{\mathrm{NO}} = 3/2$ in both cases), while all `6` non-constant triples yield slopes $(1, 4, 4)$ or $(2, 2, 5)$ ($h_{\mathrm{NO}} = 3$). Thus $h_{\mathrm{NO}}(K_t^{(B)}) = 3 - \frac{3}{2}(\mathbf{1}_{000} + \mathbf{1}_{111})$. For a Sturmian word of slope $\alpha \in (1/2, 2/3)$, $2\alpha > 1$ forbids `00` (hence `000`) and $3\alpha < 2$ forbids `111`, locking `B1` $\equiv 0$ and `B2` $\equiv 3$. For `B3`, Sturmian balance forces each 8-step block sum $d_b \in \{4, 5\}$ on `3x±d`, with $K = \sum_{b=0}^{7}(d_b - 4) \in \{5, 6\}$ and $P(K = 6) = \{64\alpha_3\}$; since $V_8(K) = \frac{K(8-K)}{56}$ gives $15/56$ ($K=5$) and $12/56$ ($K=6$), averaging gives $\frac{15 - 3\{64\alpha_3\}}{56}$. The `5x+1`, `7x+1`, `F2[t]` ($\deg((t+1)f + 1) = \deg f + 1 \implies c_t \equiv 0$), and `IID-Carry` formulas follow identically from their respective factor densities and $\mathrm{Binomial}(8, \alpha_3)$ variance. Because the additive perturbation $\varepsilon_t = \log_2(1 + d/(q x_t))$ satisfies $|\varepsilon_t| < 2^{-300}$, both Channel A and Channel B are asymptotically invariant under $d$. $\square$

---

### 3.2 Complete 12-Ensemble 512-Bit Bulk Results & Welch $t$-Statistics (`[C]`, `[R]`)

| Ensemble (`N=2,000`) | `A1_MO` | `A2_EOpr` | `A3_K3Or` | `B1_DMMO` | `B2_K3MO` | `B3_GMVr` | `c_rate` | `#(00)` | `#(111)` | `balV` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`3x+1`** (baseline) | `0.24998` | `0.87592` | `0.12565` | **`0.00000`** | **`3.00000`** | `0.24410` | `0.58505` | **`0`** | **`0`** | **`0`** |
| `3x-1` | `0.25106` | `0.87506` | `0.12511` | **`0.00000`** | **`3.00000`** | `0.24351` | `0.58523` | **`0`** | **`0`** | **`0`** |
| `3x+5` | `0.25096` | `0.87569` | `0.12529` | **`0.00000`** | **`3.00000`** | `0.24471` | `0.58488` | **`0`** | **`0`** | **`0`** |
| `3x-5` | `0.25125` | `0.87175` | `0.12407` | **`0.00000`** | **`3.00000`** | `0.24338` | `0.58527` | **`0`** | **`0`** | **`0`** |
| `3x+7` | `0.25313` | `0.87178` | `0.12332` | **`0.00000`** | **`3.00000`** | `0.24324` | `0.58530` | **`0`** | **`0`** | **`0`** |
| `3x+11` | `0.25060` | `0.87499` | `0.12860` | **`0.00000`** | **`3.00000`** | `0.24455` | `0.58492` | **`0`** | **`0`** | **`0`** |
| `5x+1` | `0.25006` | `0.87529` | `0.12660` | `0.35594` | `2.94894` | `0.27473` | `0.32211` | `44,849` | `0` | `0` |
| `7x+1` | `0.25046` | `0.87459` | `0.12714` | `0.00000` | `2.36684` | `0.27995` | `0.80745` | `0` | `52,341` | `0` |
| `F2[t]` | `0.25103` | `0.87348` | `0.12490` | **`1.00000`** | **`1.50000`** | **`0.00000`** | `0.00000` | `126,000` | `0` | `0` |
| `SyncVM3(0.25)` | `0.31529` | `0.77762` | `0.19489` | `0.61010` | `2.18340` | `2.33507` | `0.24953` | `76,873` | `5,995` | `1,999` |
| `Geom(1/2)` | `0.24944` | `0.87528` | `0.12479` | `0.24999` | `2.62351` | `2.00884` | `0.50016` | `31,499` | `15,545` | `2,000` |
| `IID-Carry(a3)` | `0.24875` | `0.87618` | `0.12648` | `0.17022` | `2.59340` | `1.91335` | `0.58677` | `21,448` | `25,008` | `2,000` |

**Welch $t$-Statistics Relative to `3x+1` (`N = 2,000` Windows / Ensemble `[C]`):**

| Ensemble | `t(A1)` | `t(A2)` | `t(A3)` | `t(B1)` | `t(B2)` | `t(B3)` | $\max |t|$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x-1` | `+0.50` | `-0.24` | `-0.28` | `+0.00` | `+0.00` | `-0.70` | `0.70` |
| `3x+5` | `+0.45` | `-0.06` | `-0.18` | `+0.00` | `+0.00` | `+0.73` | `0.73` |
| `3x-5` | `+0.58` | `-1.16` | `-0.81` | `+0.00` | `+0.00` | `-0.86` | `1.16` |
| `3x+7` | `+1.44` | `-1.15` | `-1.18` | `+0.00` | `+0.00` | `-1.02` | `1.44` |
| `3x+11` | `+0.29` | `-0.25` | `+1.50` | `+0.00` | `+0.00` | `+0.54` | `1.50` |
| `5x+1` | `+0.04` | `-0.18` | `+0.49` | **`+2028.47`** | **`-300.98`** | **`+48.92`** | `2028.47` |
| `7x+1` | `+0.22` | `-0.37` | `+0.76` | `+0.00` | **`-3111.34`** | **`+57.46`** | `3111.34` |
| `F2[t]` | `+0.49` | `-0.68` | `-0.38` | **`+\infty`** | **`-\infty`** | **`-410.07`** | `> 410` |
| `SyncVM3(0.25)` | **`+26.41`** | **`-23.97`** | **`+29.18`** | **`+285.53`** | **`-247.61`** | **`+74.78`** | `285.53` |
| `Geom(1/2)` | `-0.25` | `-0.18` | `-0.44` | **`+158.78`** | **`-157.28`** | **`+76.34`** | `158.78` |
| `IID-Carry(a3)` | `-0.56` | `+0.07` | `+0.42` | **`+130.36`** | **`-160.81`** | **`+77.96`** | `160.81` |

**Bulk Diagnosis (`[R]`, `[C]`):** Complete **bulk $d$-blindness** is certified across all six `3x±d` maps (`max |t| = 1.50` on Channel A, `max |t| = 1.02` on Channel B; `0` overflows; `0` `00`-factors, `0` `111`-factors, and `0` Sturmian balance violations across all `12,000` windows), while Channel A isolates sticky valuation memory in `SyncVM3(0.25)` at `23.97σ–29.18σ` and Channel B cleanly separates `3x+1` from all six non-`3x±d` controls—including rate-matched `IID-Carry(a3)` at **`+130.36σ` (`B1`), `-160.81σ` (`B2`), and `+77.96σ` (`B3`)**.

---

## 4. Instrument 3 (`inst3_cycle_crystalline.c`): Complete `413`-Cycle Primitive Atlas (`[P3]`, `[R]`)

### 4.1 Canonical Census & Structural Lemma (`[P3]`)

> **Lemma `[P3]` (`[P]`).** *Enumerating all primitive positive odd cycles of $T_{q,d}$ ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, |d|) = 1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$), stratified into `StratA` ($x_{\min} < |d|$) and `StratB` ($x_{\min} \ge |d|$):*
> 1. *(`3x-d StratA` emptiness): Every positive cycle of $T_{3, -|d|}$ satisfies $x_{\min} \le (3 x_{\min} - |d|)/2^{v_0} \le (3 x_{\min} - |d|)/2 \implies x_{\min} \ge |d|$, and primitivity with $L \ge 5$ excludes $x_{\min} = |d| = 1$; hence **`3x-d StratA` is strictly empty (`0` cycles)**.*
> 2. *(Exactness of $\mathcal{G}(L, S)$): Under $\mathrm{Geom}(1/2)^{\otimes L}$, $\mathbb{P}(w_0, \dots, w_{L-1}) = 2^{-\sum w_i} = 2^{-S}$ is constant on all $\binom{S-1}{L-1}$ positive compositions of $S$ into $L$ parts, so uniform stars-and-bars sampling (Robert Floyd's $O(L)$ algorithm) is the exact conditional distribution $\mathrm{Geom}(1/2)^{\otimes L} \mid (\sum w_i = S)$. $\square$*

**Census Verification (`[C]`):** Exact **`413`** primitive cycles reproduced directly in C11 (`max_L = 167`, `max_S = 393`, `6,017` non-trivial cyclic shifts, `0` step-by-step closure errors, `11` non-empty disjoint strata, `0` `3x-d StratA`, `120` cycles in pooled `3x±d ALL StratB` = `41` in `3x+d StratB` + `79` in `3x-d StratB`).

### 4.2 Eight Strictly Cyclic-Rotation-Invariant Crystalline Observables & Self-Audits (`[C]`)

For each cycle word $\mathbf{v} = (v_0, \dots, v_{L-1})$ with $S = \sum v_i$, $\bar{v} = S/L$, $\theta = \lfloor S/L \rfloor$ (an exact $(L, S)$-invariant non-trivially partitioning every primitive $L \ge 5$ cycle), and binary indicator $b_i = \mathbf{1}[v_i \le \theta]$:

1. **`O1_DM_MO`**: Cyclic 2-step $2$-adic Dieudonné–Manin Mazur–Ogus defect $\frac{1}{L}\sum_{i=0}^{L-1} h_{\mathrm{NO}}(F(b_{i+1}) F(b_i))$.
2. **`O2_K3_MO`**: Cyclic 3-step $p = 5$ Fontaine–Laffaille K3 Mazur–Ogus defect $\frac{1}{L}\sum_{i=0}^{L-1} h_{\mathrm{NO}}(F_B(b_{i+2}) F_B(b_{i+1}) F_B(b_i))$.
3. **`O3_EO_pr`**: Cyclic 2-step genus-$2$ Ekedahl–Oort $BT_1$ Hasse–Witt $p$-rank $\frac{1}{L}\sum_{i=0}^{L-1} \mathrm{rank}_{\mathbb{F}_2}(H_i^2)$ with $H_i = \begin{pmatrix} \mathbf{1}[v_i > \theta] & \mathbf{1}[v_i = \theta + 1] \\ \mathbf{1}[v_{i+1} = \theta + 1] & \mathbf{1}[v_{i+1} > \theta] \end{pmatrix}$.
4. **`O4_CM_Hw`**: Cyclic Legendre mod-$11$ Cartier–Manin Hasse–Witt adjacent coupling $\frac{1}{L}\sum_{i=0}^{L-1} \frac{\tilde{a}_{11}(\lambda_i)\tilde{a}_{11}(\lambda_{i+1})}{25}$, where $\lambda_i = 2 + ((v_i - 1) \bmod 9) \in \mathbb{F}_{11}\setminus\{0,1\}$ and $\tilde{a}_{11}(\lambda) \in [-5, 5]$ is the exact centered Deuring–Cartier–Manin invariant cross-checked by point counting (`0` errors).
5. **`O5_GlbF`**: Full-cycle global 256-bit $2$-adic $F$-crystal monodromy Dieudonné–Manin lower-slope ratio $\frac{\min(v_2(\mathrm{tr}\,M_{\mathrm{cyc}}),\, S/2)}{S}$ for $M_{\mathrm{cyc}} = \prod_{i=0}^{L-1} F_{\mathrm{cyc}}(v_i) \bmod 2^{256}$ ($F_S(v) = \begin{pmatrix} 0 & -2^v \\ 1 & 0 \end{pmatrix}$ for $v \le \theta$, $F_O(v) = \begin{pmatrix} 1 & 3 \\ 0 & 2^v \end{pmatrix}$ for $v > \theta$; $\det M_{\mathrm{cyc}} = 2^S$, $S/2 \le 196.5 < 256$, strictly shift-invariant via $\mathrm{tr}(AB) = \mathrm{tr}(BA)$ in $\mathbb{Z}/2^{256}\mathbb{Z}$).
6. **`O6_FL_SD`**: Cyclic 2-step $p = 5$ Fontaine–Laffaille weight-$\{0, 2\}$ strong-divisibility survival rate $\frac{1}{L}\sum_{i=0}^{L-1} \mathbf{1}[25 \mid \Phi(c_{i+1})\Phi(c_i) e_2]$ ($\Phi_0 = \mathrm{diag}(1,5)$, $\Phi_1 = \mathrm{diag}(5,1)$, $\Phi_2 = \begin{pmatrix} 1 & 0 \\ 1 & 5 \end{pmatrix}$ for $v \le \theta$, $v = \theta+1$, $v \ge \theta+2$).
7. **`O7_GM_Df`**: Cyclic Grothendieck–Messing $p$-divisible group Grassmannian deformation ratio $\frac{1}{L}\sum_{i=0}^{L-1} \frac{v_i v_{i+1}}{(v_i + v_{i+1})^2} \in (0, 1/4]$.
8. **`O8_MO_Ex`**: Global cyclic Mazur–Ogus polygon excursion diameter $\frac{1}{\sqrt{L}}(\max_k D_k - \min_k D_k)$ for $D_k = \sum_{j=0}^{k-1}(v_j - \bar{v})$.

**Self-Audits (`0` Errors `[C]`):**
- **Cyclic-Shift Invariance:** **`0 / 6,017`** shift errors across all `413` cycles and all `8` observables (`48,136` invariance checks, `max_diff = 5.329e-15`).
- **Sorted-Multiset Positive Control (`413` Cycles vs $\mathcal{P}(\mathbf{v})$, `N_MC = 500`):** **`8 / 8` PASS** with every observable strongly arrangement-sensitive (`|Z_sorted| in [24.1, 66.3]`):
  `O1_DM_MO = +53.2`, `O2_K3_MO = -66.3`, `O3_EO_pr = -44.7`, `O4_CM_Hw = +39.5`, `O5_GlbF = +24.1`, `O6_FL_SD = +44.4`, `O7_GM_Df = +55.0`, `O8_MO_Ex = +51.1`.

### 4.3 Full `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls, `N_MC = 500` `[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_DM_MO` | `O2_K3_MO` | `O3_EO_pr` | `O4_CM_Hw` | `O5_GlbF` | `O6_FL_SD` | `O7_GM_Df` | `O8_MO_Ex` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `+0.69` | `-0.76` | `-0.54` | `+0.40` | `+0.81` | `+0.56` | `+0.69` | `+1.84` |
| `3x+d StratB` (`41`) | `-0.22` | `+0.40` | `-1.53` | `+0.37` | `-0.42` | `+1.51` | `-0.53` | `-1.15` |
| `3x-d StratB` (`79`) | `-1.27` | `+0.90` | `+0.75` | `-1.22` | `-0.95` | `-0.74` | `-0.76` | `-0.20` |
| `5x+d StratA` (`34`) | `-0.66` | `+0.58` | `+2.17` | `-1.13` | `-0.47` | `-2.21` | `-0.07` | `+0.31` |
| `5x+d StratB` (`74`) | `+0.34` | `-1.11` | `-0.99` | `+1.50` | `-1.84` | `+1.02` | `+0.86` | `+1.35` |
| `5x-d StratA` (`10`) | `-1.29` | `+1.13` | `+0.23` | `-0.08` | `-1.84` | `-0.24` | `-0.65` | `-0.65` |
| `5x-d StratB` (`21`) | `+1.42` | `-2.23` | `-0.22` | `-0.14` | `+0.08` | `+0.21` | `+1.66` | `+2.88` |
| `7x+d StratA` (`10`) | `-0.98` | `+0.37` | `+0.28` | `-1.75` | `-1.26` | `-0.28` | `-0.53` | `+0.42` |
| `7x+d StratB` (`6`) | `+1.79` | `-2.33` | `-0.77` | `-0.91` | `+1.46` | `+0.69` | `+1.62` | `+2.22` |
| `7x-d StratA` (`4`) | `+1.63` | `-1.22` | `-1.07` | `+0.26` | `+1.13` | `+0.87` | `+1.44` | `+1.00` |
| `7x-d StratB` (`42`) | `+0.17` | `-0.25` | `-0.32` | `-0.27` | `+0.14` | `+0.25` | `+0.79` | `+0.53` |
| **`3x±d ALL StratB` (`120`)** | **`-1.15`** | **`+0.96`** | **`-0.30`** | **`-0.77`** | **`-1.02`** | **`+0.29`** | **`-0.93`** | **`-0.83`** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_DM_MO` | `O2_K3_MO` | `O3_EO_pr` | `O4_CM_Hw` | `O5_GlbF` | `O6_FL_SD` | `O7_GM_Df` | `O8_MO_Ex` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `+0.02` | `-0.52` | `+0.58` | `-0.29` | `-0.31` | `+0.44` | `+0.31` | `+2.15` |
| `3x+d StratB` (`41`) | `+0.43` | `-0.03` | `-1.83` | `-0.27` | `+0.13` | `+0.42` | `-0.71` | `+0.34` |
| `3x-d StratB` (`79`) | `-0.73` | `+0.59` | `+0.43` | `-0.27` | `-0.69` | `-0.27` | `-0.43` | `-0.09` |
| `5x+d StratA` (`34`) | `+0.69` | `-0.04` | `+0.03` | `-1.66` | `-0.02` | `+0.07` | `-1.00` | `+1.85` |
| `5x+d StratB` (`74`) | `-1.23` | `+0.06` | `+0.69` | `+1.02` | `-2.35` | `-1.19` | `+0.84` | `-0.18` |
| `5x-d StratA` (`10`) | `-0.40` | `+0.33` | `+0.11` | `-0.42` | `-1.23` | `+0.06` | `-1.48` | `+0.53` |
| `5x-d StratB` (`21`) | `+0.40` | `-1.77` | `+0.18` | `-0.16` | `-0.22` | `-1.00` | `+1.46` | `+1.61` |
| `7x+d StratA` (`10`) | `-1.35` | `+0.99` | `+0.96` | `-2.15` | `-1.45` | `-1.07` | `-0.75` | `+0.10` |
| `7x+d StratB` (`6`) | `+0.54` | `-1.47` | `-0.03` | `-1.16` | `+0.77` | `-0.40` | `+1.07` | `+0.47` |
| `7x-d StratA` (`4`) | `+0.84` | `-1.22` | `-0.28` | `-0.71` | `+0.49` | `+0.77` | `+0.96` | `+0.52` |
| `7x-d StratB` (`42`) | `+0.71` | `-0.35` | `-0.38` | `+0.16` | `+1.27` | `+1.41` | `+2.25` | `-0.89` |
| **`3x±d ALL StratB` (`120`)** | **`-0.34`** | **`+0.46`** | **`-0.73`** | **`-0.38`** | **`-0.48`** | **`+0.03`** | **`-0.76`** | **`+0.13`** |

### 4.4 Bonferroni Exceedance Summary (`[C]`, `[R]`)

| Family | Cells | Exceedances $\ge 3.574$ | Exceedances $\ge 4.026$ | $\max |Z|$ (Stratum / Observable) |
| :--- | ---: | ---: | ---: | :--- |
| Disjoint $\mathcal{P}(\mathbf{v})$ | `88` | **`0`** | **`0`** | `2.88` (`5x-d StratB` / `O8_MO_Ex`) |
| Disjoint $\mathcal{G}(L, S)$ | `88` | **`0`** | **`0`** | `2.35` (`5x+d StratB` / `O5_GlbF`) |
| **Total Disjoint Matrix** | **`176`** | **`0`** | **`0`** | **`2.88`** |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{P}$) | `8` | **`0`** | **`0`** | **`1.15`** (`O1_DM_MO`) |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{G}$) | `8` | **`0`** | **`0`** | **`0.76`** (`O7_GM_Df`) |

---

## 5. Structural Synthesis & Elimination Verdict (`C489`, Elimination Filter Test `528`)

**Final Verdict: `[R]` ELIMINATED.**

1. **Exact Algebraic-Arithmetic-Carry Firewall (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`):** Crystalline cohomology and Dieudonné crystal invariants—Dieudonné–Manin slopes, Mazur–Ogus Newton-above-Hodge defects $h_{\mathrm{NO}}$, Ekedahl–Oort $BT_1$ $p$-ranks and $a$-numbers, Cartier–Manin Hasse–Witt matrices, Katz $p$-curvature, Fontaine–Laffaille strongly divisible lattices, and Grothendieck–Messing deformation dimensions—collapse cleanly into the exact three-layer firewall:
   - **$2$-adic local layer (`[P1a]`):** Bijectivity of $\Psi_{q,d}^{(k)}$ makes every finite-precision Dieudonné crystal monodromy strictly identical across all odd $(q, d)$.
   - **Prime-affine mod-$p$ layer (`[P1b]`):** Multiplicative dilation $\tau_d(x) = dx \pmod p$ enforces exact similarity of Schreier $F$-crystals and Cartier operators across all $d \not\equiv 0 \pmod p$.
   - **High-altitude bulk layer (`[P2a]`, `[P2b]`):** Channel A collapses to universal $\mathrm{Geom}(1/2)$ laws `(1/4, 7/8, 1/8)`, while Channel B locks all six `3x±d` maps identically onto the $\alpha_3$-Sturmian manifold (`B1 = 0`, `B2 = 3`, `B3 = 0.24441`; $\max |t| = 1.50$ on ChA, `1.02` on ChB).
2. **Global Primitive Cycle Null (`[P3]`, `[C]`, `[R]`):** Across the complete `413`-cycle primitive atlas, `8` strictly cyclic-invariant (`0 / 6,017` shift errors), strongly arrangement-sensitive (`8 / 8` positive controls at `24.1σ–66.3σ`) crystalline / Dieudonné / Mazur–Ogus / Ekedahl–Oort / Cartier–Manin / Fontaine–Laffaille / Grothendieck–Messing observables produce **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` ($\max |Z| = 2.88$ under $\mathcal{P}(\mathbf{v})$, `2.35` under $\mathcal{G}(L, S)$), with pooled `3x±d ALL StratB` (`120` cycles) sitting well inside noise ($\max |Z|_{\mathcal{P}} = 1.15$, $\max |Z|_{\mathcal{G}} = 0.76$).
3. **Epistemic Boundary (`[H]`):** Because crystalline and Dieudonné invariants probe one residue characteristic $p$ at a time (or archimedean Benford carry balance alone), they cannot couple the global archimedean integrality denominator $2^S - 3^L$ to the specific unit numerator $d = 1$ in $x_{\min} = d \cdot C(\mathbf{v}) / (2^S - 3^L) \in \mathbb{Z}_{>0}$.

**Conclusion:** Continent **`C489` (Elimination Filter Test `528`) — `[R]` ELIMINATED** (`0` replay errors, `3.771s` full strict-C11 replay, `0` Lean LOC).

---

## Part II — Continent 490 (`Test 529` — 490 Continents Milestone): Minimal Model Program (MMP), Mori Dream Spaces, Cox Rings, Birational Flips/Flops, Fujita–Li $\delta$-Invariant & K-Stability of Fano Varieties

# Wave 206A-B — Continent 490 (Elimination Filter Test 529, 490 Continents Milestone): Minimal Model Program (MMP), Mori Dream Spaces, Cox Rings, Birational Flips/Flops, Fujita–Li $\delta$-Invariant & K-Stability of Fano Varieties on the Collatz Map

> **Wave Status:** **`[R]` Eliminated (`C490`, Elimination Filter Test `529` — 490 Continents Milestone, strictly `[0-HIT]` virgin continent)**  
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy)  
> **Independent Replay Audit:** `5.572 s` total compile + execution time across `3` standalone strict-C11 instruments (`inst1_mmp_kstability.c`, `inst2_bulk_mmp_kstability.c`, `inst3_cycle_mmp_kstability.c`) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s` per binary (**`0` errors**, **`0` overflows**).  
> **Target Map:** Accelerated Syracuse / Collatz family $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ on odd integers, with parity-step lift $U_{q,d}(n) = (qn+d)/2$ ($n$ odd), $n/2$ ($n$ even).  
> **Epistemic Legend:** `[P]` Proved (complete self-contained proof below); `[C]` Verified by standalone strict-C11 computation (`0` audit errors); `[R]` Refuted / eliminated Collatz obstruction mechanism; `[H]` Open structural observation.

---

## Executive Summary

Continent `C490` (Test `529`, marking the 490-continent milestone) tests whether the birational geometry and stability theory of the **Minimal Model Program (MMP)** — specifically Mori Dream Spaces, Mori/Nef/Effective cone wall-and-chamber decompositions of del Pezzo surfaces $dP_r$, Cox ring generators, toric 3-fold birational flops (Atiyah) and flips (Francia) with strict discrepancy monotonicity $a(E, X^+) > a(E, X^-)$, Sarkisov link factorizations, reflexive lattice polytopes with barycentric Donaldson–Futaki invariants, Varchenko–Howald log-canonical thresholds $\mathrm{lct}$, and the **Fujita–Li valuative criterion $\beta(E) = A_X(E) - S_X(E)$ and $\delta$-invariant $\delta(X) = \inf_E A_X(E)/S_X(E)$** — yields any structural invariant separating `3x+1` from its cycle-bearing siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) or distinguishing real primitive integer cycles (`413` cycles across `3x±d, 5x±d, 7x±d`) from both permutation null $\mathcal{P}(\mathbf{v})$ and geometric composition null $\mathcal{G}(L, S)$.

Across three standalone strict-C11 instruments replayed end-to-end in **`5.572 s`** with **`0` errors** and **`0` overflows**:

1. **Exact Classical MMP, Mori Dream Space, & K-Stability Engine + Local Collatz Rigidity (`inst1_mmp_kstability.c`):**
   - `[C]` **Del Pezzo Mori/Nef Cones, Cox Rings, & Exact Rational Fujita–Li Integrals ($dP_0 \dots dP_8$):** Exhaustive exact lattice enumeration verifies all $(-1)$-curve counts (`0, 1, 3, 6, 10, 16, 27, 56, 240`), anticanonical degrees $(-K_{dP_r})^2 = 9 - r$, Cox ring generator counts (`3, 4, 5, 6, 10, 16, 27, 56, 242`), and exact Mori chamber counts of $\mathrm{Eff}(dP_r)$ (`1, 2, 5, 18, 76, 393, 2764` for $r = 0 \dots 6$). Our exact 128-bit rational Zariski-decomposition integrator computes $S_X(E) = \frac{1}{(-K_X)^2}\int_0^{\tau(E)}\mathrm{vol}(-K_X - tE)\,dt$ verbatim, separating **K-unstable** $dP_1$ ($\tau=2, S(E_1) = 7/6, \beta = -1/6, \delta = 6/7 < 1$) and $dP_2$ ($\tau=3, S(L_{12}) = 25/21, \beta = -4/21, \delta = 21/25 < 1$; $S(E_1) = 23/21$) from **K-polystable** $\mathbb{P}^2, \mathbb{P}^1\times\mathbb{P}^1, dP_3$ ($\delta = 1, \beta = 0$) and **K-stable** $dP_4, dP_5, dP_6$ ($A/S(E_1) = 15/13, 24/17, 9/5 > 1$), plus exact $\mathbb{Q}$-arithmetic Varchenko–Howald log-canonical thresholds (`Node=1, Cusp=5/6, Tacnode=3/4, E6=7/12, E8=8/15`).
   - `[C]` **Toric 3-Fold Atiyah Flop, Francia Flip, & Sarkisov Links:** Exact rational cone-discrepancy checks certify crepant invariance $a(E_w, X^+) = a(E_w, X^-)$ on **`270 / 270`** lattice rays for the Atiyah flop ($w_0=(1,1,0): 1 \to 1$), strict discrepancy monotonicity $a(E_w, X^+) > a(E_w, X^-)$ on **`234 / 234`** interior rays (`89 / 89` boundary rays equal) for the Francia flip ($X^-$ has $\frac{1}{2}(1,1,1)$ terminal quotient singularity, $X^+$ smooth; terminal ray $u=(1,1,-1): 1/2 \to 1$, flipping-curve ray $w_0=(1,1,0): 1 \to 2$), exact Cremona Sarkisov involution $\sigma_{\mathrm{Cr}} \in O(\mathrm{Pic}(dP_3))$ ($\sigma_{\mathrm{Cr}}^2 = I$, $\sigma_{\mathrm{Cr}}^T Q \sigma_{\mathrm{Cr}} = Q$, $\sigma_{\mathrm{Cr}}(-K) = -K$), and Hirzebruch elementary links $\mathbb{F}_a \dashrightarrow \mathbb{F}_{a+1}$ ($K^2 = 8$).
   - `[C]` **Exhaustive Discovery of All `16` Reflexive Lattice Polygons:** Discovered from first principles with `0` hardcoding, certifying Noether's 12-point theorem ($b + b^* = 12$ on **`16 / 16`**), exactly **`5`** smooth toric del Pezzo surfaces, exact Wang–Zhu / Blum–Jonsson equivalence $\mathrm{bar}(\Delta) = (0,0) \iff \delta(X_\Delta) = 1$ (**`5`** K-polystable vs **`11`** K-unstable), and exact rational identity with the Zariski-integral $\delta$ values on $dP_1$ ($6/7$) and $dP_2$ ($21/25$).
   - `[P][C]` **Theorems `[P1a]` & `[P1b]`:** Exact $2$-adic ruler-word MMP/Cox-ring conjugacy verified on **`992 / 992`** checks across `{3x+1, 3x-1, 3x+5, 5x+1, 7x+1}` ($k = 3 \dots 7$, `0` errors); exact prime-affine Schreier Mori-chamber / Futaki rigidity verified on all **`10`** primes $p \in [11, 43]$ (`3x+1 == 3x-1 == 3x+5` to `1.91e-14`, `||[A0,A1]||_F = sqrt(2p)`, `10/10` directed separation from `5x+1` and `7x+1`, `10/10` Abelian collapse for `3x+p`).

2. **High-Altitude 512-Bit Bulk MMP & K-Stability Dynamics (`inst2_bulk_mmp_kstability.c`):**
   - `[P][C]` **Theorem `[P2]`:** Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 64$, **`0` overflows**), all six `3x±d` maps match exact closed-form i.i.d. $\mathrm{Geom}(1/2)$ expectations on Channel A (`A1_DelV = 0.02206` vs `0.022124`, `A2_CoxW = 2.45170` vs `157/64 = 2.453125`, `A3_FlpC = -0.00273` vs `0.00000`) and exact $\alpha_3$-Sturmian expectations on Channel B (`B1_DFP = -0.65975` vs `4 log2(3) - 7 = -0.660150`, `B2_Mori = 0.91058` vs `(181 - 37 alpha_3)/175 = 0.910608`, `B3_DFL2 = +0.31960` vs `13 - 8 log2(3) = +0.320300`), with **`0` `00`-collisions, `0` `111`-collisions, and `0` balance violations** across all `768,000` `3x±d` steps.
   - `[C][R]` **Bulk $d$-Blindness Certified:** Across all `30` `3x±d` vs `3x+1` comparisons, max $|t| = \mathbf{2.03}$ (Channel A) and **`1.68`** (Channel B). Meanwhile, `SyncVM3(0.25)` is cleanly caught on Channel A at **`-32.85σ`, `-33.44σ`, `+61.38σ`**, rate-matched `IID-Carry(alpha_3)` is separated on Channel B at **`+241.32σ`, `+263.95σ`, `-99.64σ`**, and `F2[t]` locks identically (`0 / 128,000` carries; `B1 = +1`, `B2 = 9/5`, `B3 = +1`).

3. **Complete `413`-Cycle Primitive Atlas (`inst3_cycle_mmp_kstability.c`):**
   - `[C]` Exact canonical census reproduced (`413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA`, `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts).
   - `[C]` Self-audits: **`0 / 6,017`** cyclic-shift invariance errors across `48,136` shift evaluations (`max abs diff = 3.109e-15`); exact $O(L)$ periodic Jacobi transfer-matrix $\log\det$ identity verified against Gaussian elimination (`< 1e-12`); **`8 / 8`** observables strongly arrangement-sensitive on sorted-multiset positive controls (`|Z|` from **`8.0`** to **`65.2`** across the atlas).
   - `[R]` **Full `176`-Cell Stouffer $Z$ Matrix (`11` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$):**
     - Bonferroni $\alpha = 0.01$ (`|Z| >= 4.026`): **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
     - Secondary threshold (`|Z| >= 3.574`): **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
     - Disjoint max $|Z|$: **`2.08`** under $\mathcal{P}(\mathbf{v})$ and **`2.81`** under $\mathcal{G}(L, S)$.
     - **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits**; max $|Z| = \mathbf{1.17}$ under $\mathcal{P}(\mathbf{v})$ and **`1.46`** under $\mathcal{G}(L, S)$.

**Conclusion `[R]`:** Minimal Model Program invariants, Mori Dream Space chamber decompositions, Cox-ring transitions, toric flip/flop discrepancy jumps, Sarkisov link holonomies, barycentric Donaldson–Futaki defects, Mabuchi–K-stability Hessian determinants, and Fujita–Li $\delta$/$\beta$-invariants collapse completely into the algebraic–arithmetic–carry firewall, remaining strictly blind to the distinction between `3x+1` and its $d$-siblings and detecting zero significant structure in primitive cycle valuation words.

---

## Section 1: Proved Theorems & Self-Contained Proofs

### Theorem `[P1a]` (Exact $2$-Adic Ruler-Word MMP / Cox-Ring Conjugacy)
**Statement `[P]`:** For every integer $k \ge 1$ and every odd integer pair $(q, d)$, the $k$-step Terras parity-word map $Q_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ given by $Q_{q,d}^{(k)}(n) = \big(U_{q,d}^0(n)\bmod 2, \dots, U_{q,d}^{k-1}(n)\bmod 2\big)$ is a bijection, and the truncated $2$-adic valuation multiset $\{\min(k, v_2(qx+d)) : x \in (\mathbb{Z}/2^k\mathbb{Z})^\times\}$ equals the universal ruler multiset $\{\min(k, v_2(2j)) : 1 \le j \le 2^{k-1}\}$. Consequently, for any two odd pairs $(q, d)$ and $(q', d')$, the conjugacy $\Psi = (Q_{q',d'}^{(k)})^{-1} \circ Q_{q,d}^{(k)} \in S_{2^k}$ identically intertwines any Mori-chamber, Cox-ring, or Fujita–Li $\delta$-functional $\mathcal{F}: \{0,1\}^k \to \mathbb{R}$ pulled back along $Q_{q,d}^{(k)}$.

**Proof `[P]`:** We prove bijectivity of $Q_{q,d}^{(k)}$ by induction on $k \ge 1$. For $k = 1$, $Q_{q,d}^{(1)}(n) = n \bmod 2$ is bijective on $\mathbb{Z}/2\mathbb{Z}$. Assume $Q_{q,d}^{(k-1)}$ is bijective on $\mathbb{Z}/2^{k-1}\mathbb{Z}$. Comparing $n$ and $n' = n + 2^{k-1} \pmod{2^k}$, induction on $0 \le j \le k - 1$ gives
$$U_{q,d}^j(n + 2^{k-1}) = U_{q,d}^j(n) + q^{m_j} 2^{k-1-j},$$
where $m_j = \sum_{r=0}^{j-1} (U_{q,d}^r(n)\bmod 2)$. Hence $U_{q,d}^j(n') \equiv U_{q,d}^j(n) \pmod 2$ for all $0 \le j \le k-2$, while at $j = k-1$ the difference is $q^{m_{k-1}} \equiv 1 \pmod 2$ (as $q$ is odd), so $n$ and $n + 2^{k-1}$ split on the final parity bit. Thus $Q_{q,d}^{(k)}$ is injective on a finite set of cardinality $2^k$, hence bijective. Since $x \mapsto qx + d$ is an affine bijection from odd residues $\bmod 2^{k+1}$ onto even residues $\bmod 2^{k+1}$, the truncated valuation multisets coincide identically across all odd $(q, d)$. Finally, $Q_{q',d'}^{(k)} \circ \Psi = Q_{q,d}^{(k)}$ implies $(\mathcal{F}\circ Q_{q',d'}^{(k)})\circ \Psi = \mathcal{F}\circ Q_{q,d}^{(k)}$ identically across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`. $\square$

---

### Theorem `[P1b]` (Prime-Affine Schreier Mori-Chamber / Futaki Rigidity & Abelian Collapse)
**Statement `[P]`:** Let $p$ be an odd prime, $2^{-1} \in \mathbb{F}_p^\times$, and let $\Gamma_p^{\to}(q, d)$ be the directed prime-affine Schreier graph on $\mathbb{F}_p$ with generators $\sigma_0(x) = 2^{-1} x$ and $\sigma_1^{(q,d)}(x) = 2^{-1}(qx+d)$ and permutation matrices $A_0, A_1 \in GL_p(\mathbb{R})$.
1. **Exact $d$-Invariance ($p \nmid d$):** For every $d \in \mathbb{F}_p^\times$, $\phi_d(x) = dx \pmod p$ is an exact directed Schreier graph isomorphism $\Gamma_p^{\to}(q, 1) \xrightarrow{\sim} \Gamma_p^{\to}(q, d)$, so all conjugation-invariant Mori-chamber transfer operators, directed Futaki–Laplacian spectra, and commutators coincide identically across `3x+1`, `3x-1`, and `3x+5` for every prime $p \ge 11$.
2. **Exact Commutator Norm ($p \nmid qd$):** $\|[A_0, A_1]\|_F = \sqrt{2p}$ identically.
3. **Directed vs. Undirected $q$-Separation:** While undirected operators $H = A_0 + A_1 + A_0^T + A_1^T$ undergo exact involution collisions whenever $q_1 q_2 \equiv 4 \pmod p$ (namely $(3,5)$ at $p=11$, $(3,7)$ at $p=17$, $(5,7)$ at $p=31$), the symmetric directed operator $M_{\text{dir}} = H + \frac{1}{2}(A_0^2 A_1 + (A_0^2 A_1)^T)$ breaks $\sigma_1 \leftrightarrow \sigma_1^{-1}$ and separates `3x+1` from `5x+1` and `7x+1` on all $10$ primes $p \in [11, 43]$.
4. **Abelian Collapse ($p \mid d$):** For `3x+p` ($d \equiv 0 \pmod p$), $[A_0, A_1] = 0$, $0 \in \mathbb{F}_p$ decouples as an isolated fixed vertex, and both undirected and directed spectral gaps vanish identically.

**Proof `[P]`:**
1. Since $d \in \mathbb{F}_p^\times$, $\phi_d(x) = dx$ is bijective on $\mathbb{F}_p$, commutes with $\sigma_0$, and satisfies $\phi_d(\sigma_1^{(q,1)}(x)) = d\cdot 2^{-1}(qx+1) = 2^{-1}(q(dx)+d) = \sigma_1^{(q,d)}(\phi_d(x))$. Thus $P_{\phi_d} A_0 P_{\phi_d}^{-1} = A_0$ and $P_{\phi_d} A_1^{(q,1)} P_{\phi_d}^{-1} = A_1^{(q,d)}$.
2. For every $x \in \mathbb{F}_p$, $(\sigma_0 \circ \sigma_1)(x) - (\sigma_1 \circ \sigma_0)(x) = 4^{-1}(qx+d) - 4^{-1}(qx+2d) = -4^{-1}d \not\equiv 0 \pmod p$. Hence $A_0 A_1$ and $A_1 A_0$ have disjoint supports in all $p$ columns, giving $\|[A_0, A_1]\|_F^2 = 2p$.
3. Under $q_1 q_2 \equiv 4 \pmod p$, $(\sigma_1^{(q_1, 1)})^{-1}(x) = (q_2/2)x - q_2/4$ has the same linear slope as $\sigma_1^{(q_2, 1)}$ with non-zero translation, so scaling by $d' = -q_2/2 \in \mathbb{F}_p^\times$ conjugates $H(q_1, 1)$ onto $H(q_2, 1)$; adding the asymmetric word $A_0^2 A_1$ (slope $q/8$) breaks inversion symmetry unless $q_1 \equiv q_2 \pmod p$.
4. When $d \equiv 0 \pmod p$, $\sigma_0$ and $\sigma_1^{(q,0)}$ both act as multiplications in the Abelian group $\mathbb{F}_p^\times$ while fixing $0$, so $[A_0, A_1] = 0$ and both $e_0$ and $\mathbf{1}$ lie in the top eigenspace ($\lambda_1 = \lambda_2$), forcing spectral gap $0$. $\square$

---

### Theorem `[P2]` (High-Altitude Bulk MMP/K-Stability Laws, Sturmian Carry Rigidity & $d$-Blindness)
**Statement `[P]`:** Let $x_0$ be a Benford-stationary 512-bit odd integer ($\theta_0 = \log_2(x_0)\bmod 1 \sim \mathrm{Unif}[0,1)$, Haar-uniform low bits) evolved for $W = 64$ steps under $T_{q,d}$ with $x_{\min} = \min_{0 \le t < W} x_t \ge 2^{B_{\min}}$, valuations $v_t = v_2(q x_t + d)$, and MSB carries $c_t = \lfloor\log_2(qx_t+d)\rfloor - \lfloor\log_2 x_t\rfloor - \lfloor\log_2 q\rfloor \in \{0,1\}$. Let $\alpha_q = \log_2 q - \lfloor\log_2 q\rfloor$.
1. **Channel A Exact Closed-Form Valuation Laws:** On Haar-uniform low bits (as long as $\sum_{t=0}^{W-1} v_t < 459$, failing with probability $< 2^{-150}$), $(v_0, \dots, v_{W-1})$ is exact i.i.d. $\mathrm{Geom}(1/2)$ independent of odd $d$:
   - $\mathbb{E}[\mathcal{A}_1] = 2\,\mathrm{Var}(\delta(v)) \approx 0.0221242$, with $\mathbb{E}_{\mathrm{SyncVM3}(0.25)}[\mathcal{A}_1] = \frac{3}{4}\mathbb{E}_{\mathrm{Geom}}[\mathcal{A}_1] \approx 0.0165931$.
   - $\mathbb{E}[\mathcal{A}_2] = \frac{157}{64} = 2.453125$, with $\mathbb{E}_{\mathrm{SyncVM3}(0.25)}[\mathcal{A}_2] = \frac{471}{256} = 1.83984375$.
   - $\mathbb{E}[\mathcal{A}_3] = 0$, with $\mathbb{E}_{\mathrm{SyncVM3}(0.25)}[\mathcal{A}_3] = +\frac{1}{4}$.
2. **Channel B Exact Sturmian & $\mathbb{F}_2[t]$ Carry Laws:** Outside an initial phase set of measure $O(W^2 |d| 2^{-B_{\min}}) \ll 10^{-100}$, $(c_0, \dots, c_{W-1})$ equals the exact Sturmian rotation sequence $c_t = \mathbf{1}[(\theta_0 + t\alpha_q)\bmod 1 \ge 1 - \alpha_q]$. Consequently:
   - On all `3x±d` ($\alpha_3 = \log_2 3 - 1 \in (\frac{1}{2}, \frac{2}{3})$): `00` and `111` are strictly forbidden, balance violation is identically $0$, and
     $$\mathbb{E}[\mathcal{B}_1] = 4\alpha_3 - 3 = 4\log_2 3 - 7 \approx -0.660150, \quad \mathbb{E}[\mathcal{B}_2] = \frac{181 - 37\alpha_3}{175} \approx 0.910608, \quad \mathbb{E}[\mathcal{B}_3] = 5 - 8\alpha_3 = 13 - 8\log_2 3 \approx +0.320300.$$
   - On `5x+1` ($\alpha_5 < \frac{1}{3}$): $\mathbb{E}[\mathcal{B}_1] = \mathbb{E}[\mathcal{B}_3] = 1 - 4\alpha_5 \approx -0.287712$, $\mathbb{E}[\mathcal{B}_2] = \frac{9}{5} - \frac{33}{35}\alpha_5 \approx 1.496468$.
   - On `7x+1` ($\alpha_7 > \frac{2}{3}$): $\mathbb{E}[\mathcal{B}_1] = \mathbb{E}[\mathcal{B}_3] = 4\alpha_7 - 3 \approx +0.229420$, $\mathbb{E}[\mathcal{B}_2] = \frac{68\alpha_7 - 23}{25} \approx 1.276005$.
   - On carry-free $\mathbb{F}_2[t]$: $c_t \equiv 0$, locking $\mathcal{B}_1 \equiv 1$, $\mathcal{B}_2 \equiv \frac{9}{5}$, $\mathcal{B}_3 \equiv 1$ identically.
3. **Exponentially Sharp Bulk $d$-Blindness:** The total-variation distance between the joint $(v_0,\dots,v_{W-1}, c_0,\dots,c_{W-1})$ laws of `3x+d1` and `3x+d2` is bounded by $O(W^2(|d_1|+|d_2|)2^{-B_{\min}}) \ll 10^{-100}$.

**Proof `[P]`:**
1. By Theorem `[P1a]`, Haar-uniform low bits yield exact i.i.d. $\mathrm{Geom}(1/2)$ valuations $(v_0, \dots, v_{W-1})$ for any odd $d$. For i.i.d. $X, Y$, $\mathbb{E}[(X-Y)^2] = 2\mathrm{Var}(X)$; for $g(v) \in \{4,5,6,10,16\}$ with weights $(1/2, 1/4, 1/8, 1/16, 1/16)$, direct rational summation gives $\sum_{i,j} p_i p_j |g_i - g_j| = 2\cdot\frac{157}{128} = \frac{157}{64}$; for $\psi(v) = +1$ ($v=1$) and $-1$ ($v\ge 2$), $\mathbb{E}[\psi(v)] = 0$ gives $\mathbb{E}[\psi(v_t)\psi(v_{t+1})] = 0$. Under `SyncVM3(0.25)`, $v_{t+1} = v_t$ with probability $1/4$ (contributing $0$ to $\mathcal{A}_1, \mathcal{A}_2$ and $+1$ to $\mathcal{A}_3$) and is independent $\mathrm{Geom}(1/2)$ with probability $3/4$, multiplying $\mathbb{E}[\mathcal{A}_1], \mathbb{E}[\mathcal{A}_2]$ by $3/4$ and shifting $\mathbb{E}[\mathcal{A}_3]$ to $+1/4$.
2. Writing $\log_2(qx_t+d) = \log_2 x_t + \log_2 q + \log_2(1 + d/(qx_t))$, division by $2^{v_t}$ preserves fractional parts $\bmod 1$, so $|\theta_t - (\theta_0 + t\alpha_q)\bmod 1| \le t|d|/(\ln 2 \cdot q 2^{B_{\min}})$. Thus outside boundary strips of total measure $O(W^2|d|2^{-B_{\min}})$, $c_t$ is the exact Sturmian rotation word of slope $\alpha_q$. For $\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$, the four allowed length-3 Sturmian factors have exact measures $P(010) = 2 - 3\alpha_3$, $P(011) = P(110) = 2\alpha_3 - 1$, $P(101) = 1 - \alpha_3$, and the four forbidden factors `000, 001, 100, 111` have measure $0$. Summing $(1-2c_0)(1-2c_1)$, $w(c_0,c_1,c_2)$, and $(1-2c_0)(1-2c_2)$ against these exact factor measures yields $4\alpha_3 - 3$, $\frac{181 - 37\alpha_3}{175}$, and $5 - 8\alpha_3$ verbatim (and analogously for $\alpha_5 < \frac{1}{3}$ and $\alpha_7 > \frac{2}{3}$). Over $\mathbb{F}_2[t]$, $\deg((t+1)P(t)+1) = \deg(P)+1$ for $\deg(P)\ge 1$, forcing $c_t \equiv 0$.
3. Coupling identical low-bit valuation streams and identical mantissa $\theta_0$ between `3x+d1` and `3x+d2` proves the TV bound $O(W^2(|d_1|+|d_2|)2^{-B_{\min}})$. $\square$

---

### Theorem `[P3]` (Cycle Atlas Stratum Rigidity, Exact Cyclic Invariance & Periodic Jacobi Transfer Identity)
**Statement `[P]`:**
1. **Strict Emptiness of `3x-d StratA` ($L \ge 2$):** No primitive odd cycle of $T_{3, -|d|}$ ($|d|$ odd, $3 \nmid d$) with length $L \ge 2$ satisfies $x_{\min} \le |d|$.
2. **Exact Cyclic-Shift Invariance of $O_1, \dots, O_8$:** All `8` MMP/K-stability observables $O_1, \dots, O_8$ are strictly invariant under $\mathbb{Z}/L\mathbb{Z}$. In particular, for the $L\times L$ periodic Jacobi Mabuchi–K-stability Hessian $H_{\mathrm{Mab}}(\mathbf{v})$ with diagonal $d_i = 1 + e_{i-1} + e_i$ and off-diagonals $-e_i$,
   $$\det H_{\mathrm{Mab}}(\mathbf{v}) = \mathrm{tr}\!\left(T_{L-1} T_{L-2} \cdots T_0\right) - 2 \prod_{i=0}^{L-1} e_i, \qquad T_i = \begin{pmatrix} d_i & -e_{i-1}^2 \\ 1 & 0 \end{pmatrix},$$
   which is manifestly cyclic-shift-invariant by $\mathrm{tr}(AB) = \mathrm{tr}(BA)$ and computes $\log\det H_{\mathrm{Mab}}$ in exact $O(L)$ time.
3. **Single-Necklace Null Degeneracy:** Whenever the valuation multiset $\mathbf{v}$ has mode multiplicity $\ge L-1$, $\mathrm{Var}_{\mathcal{P}(\mathbf{v})}(O_m) = 0$; whenever $S \le L+1$, $\mathrm{Var}_{\mathcal{G}(L,S)}(O_m) = 0$.

**Proof `[P]`:**
1. If $x_0 = x_{\min} \le |d|$ on a positive odd cycle of $T_{3,-|d|}$, then $x_1 = (3x_0 - |d|)/2^{v_0} \le (3x_0 - x_0)/2 = x_0 = x_{\min}$, forcing equality $x_1 = x_0$, $v_0 = 1$, $x_0 = |d|$ and $L = 1$, contradicting $L \ge 2$.
2. Observables $O_1, O_2, O_3, O_4, O_6, O_8$ are uniform cyclic averages over $i \in \mathbb{Z}/L\mathbb{Z}$ of local shift-equivariant jets (with shift-invariant mean $\bar{b}$ in $O_8$). Observable $O_5 = 3 - \mathrm{tr}(\prod_{i=0}^{L-1} R(v_i))$ is shift-invariant by cyclicity of the trace. For $O_7$, expanding $\det H_{\mathrm{Mab}}$ along the corner $(0, L-1)$ entries yields $\det H_{\mathrm{Mab}} = p_L - e_{L-1}^2 q_{L-1} - 2 \prod_{i=0}^{L-1} e_i$, where $p_k$ and $q_k$ satisfy the exact second-order recurrence $(u_{k}, u_{k-1})^T = T_{k-1} (u_{k-1}, u_{k-2})^T$, whose fundamental matrix product $M = T_{L-1} \cdots T_0$ has diagonal entries $M_{00} = p_L$ and $M_{11} = -e_{L-1}^2 q_{L-1}$, giving $\mathrm{tr}(M) - 2\prod e_i = \det H_{\mathrm{Mab}}$.
3. If $L-1$ entries are equal (or $S = L+1$), every permutation (resp. composition) is a cyclic shift of a single necklace, so every $\mathbb{Z}/L\mathbb{Z}$-invariant observable is constant on the null support. $\square$

---

## Section 2: Instrument 1 — Classical MMP, Mori Dream Spaces, K-Stability & Local Rigidity (`inst1_mmp_kstability.c`)

### 2.1 Del Pezzo Mori/Nef Cones, Cox Rings, & Exact Rational Fujita–Li Integrals (`[C]`, `0` errors)

| Surface $X$ | $(-K_X)^2$ | `#(-1)`-Curves | $\mathrm{Cox}(X)$ Gen. | Mori Chambers of $\mathrm{Eff}(X)$ | Test Divisor $E$ | $\tau(E)$ | $S_X(E)$ | $\beta(E) = A - S$ | $A_X(E)/S_X(E)$ | K-Stability Status |
| :--- | :-: | :-: | :-: | :-: | :--- | :-: | :-: | :-: | :-: | :--- |
| **$\mathbb{P}^2$** | 9 | 0 | 3 | 1 | $H$ (line) | `3` | `1` | `0` | **`1`** | **K-Polystable** ($\delta=1$) |
| **$\mathbb{P}^1\times\mathbb{P}^1$** | 8 | 0 | 4 | 1 | $F_1$ (ruling) | `2` | `1` | `0` | **`1`** | **K-Polystable** ($\delta=1$) |
| **$dP_1 = \mathrm{Bl}_p\mathbb{P}^2$** | 8 | 1 | 4 | 2 | $E_1$ | `2` | `7/6` | **`-1/6`** | **`6/7`** | **K-Unstable** ($\delta=6/7$) |
| **$dP_2 = \mathrm{Bl}_{p,q}\mathbb{P}^2$** | 7 | 3 | 5 | 5 | $L_{12}$ | `3` | `25/21` | **`-4/21`** | **`21/25`** | **K-Unstable** ($\delta=21/25$) |
| **$dP_3$** | 6 | 6 | 6 | 18 | $E_1$ | `2` | `1` | `0` | **`1`** | **K-Polystable** ($\delta=1$) |
| **$dP_4$** | 5 | 10 | 10 | 76 | $E_1$ | `2` | `13/15` | `+2/15` | **`15/13`** | **K-Stable** ($\delta > 1$) |
| **$dP_5$** | 4 | 16 | 16 | 393 | $E_1$ | `3/2` | `17/24` | `+7/24` | **`24/17`** | **K-Stable** ($\delta > 1$) |
| **$dP_6$** | 3 | 27 | 27 | 2,764 | $E_1$ | `1` | `5/9` | `+4/9` | **`9/5`** | **K-Stable** ($\delta > 1$) |
| **$dP_7$** | 2 | 56 | 56 | ($E_7$ roots) | — | — | — | — | — | K-Stable |
| **$dP_8$** | 1 | 240 | 242 | ($E_8$ roots) | — | — | — | — | — | K-Stable |

Additional exact $\mathbb{Q}$-verified benchmarks: $S_{dP_1}(H - E_1) = 13/12$ ($A/S = 12/13 > 6/7$), $S_{dP_2}(E_1) = 23/21$ ($A/S = 21/23 > 21/25$), and Varchenko–Howald Newton-polygon log-canonical thresholds: $\mathrm{lct}_0(x^2+y^2) = 1$, $\mathrm{lct}_0(x^3+y^2) = 5/6$, $\mathrm{lct}_0(x^4+y^2) = 3/4$, $\mathrm{lct}_0(x^4+y^3) = 7/12$, $\mathrm{lct}_0(x^5+y^3) = 8/15$.

### 2.2 Toric 3-Fold Atiyah Flop, Francia Flip & Sarkisov Links (`[C]`, `0` errors)
- **Atiyah 3-Fold Flop** ($v_1=(1,0,0), v_2=(0,1,0), v_3=(0,0,1), v_4=(1,1,-1)$; $v_1+v_2=v_3+v_4$, $K\cdot C = 0$): All 4 cones smooth ($|\det|=1$); exact crepant equality $a(E_w, X^+) = a(E_w, X^-)$ certified on **`270 / 270`** lattice rays (central blowup $w_0=(1,1,0)$: $a^- = 1 \to a^+ = 1$).
- **Francia 3-Fold Flip** ($v_1=(1,0,0), v_2=(0,1,0), v_3=(0,0,1), v_4=(1,1,-2)$; $v_1+v_2=2v_3+v_4$, $K_{X^-}\cdot C^- < 0 < K_{X^+}\cdot C^+$): $X^-$ has one $\frac{1}{2}(1,1,1)$ terminal quotient singularity ($|\det|=2$), $X^+$ is smooth ($|\det|=1$); exact **strict discrepancy monotonicity** $a(E_w, X^+) > a(E_w, X^-)$ certified on **`234 / 234`** interior lattice rays (`89 / 89` boundary rays equal), including terminal ray $u=(1,1,-1)$: **`1/2 -> 1`** and flipping-curve ray $w_0=(1,1,0)$: **`1 -> 2`**.
- **Sarkisov Links:** Exact Cremona involution $\sigma_{\mathrm{Cr}} \in O(\mathrm{Pic}(dP_3))$ verified ($\sigma_{\mathrm{Cr}}^2 = I_4$, $\sigma_{\mathrm{Cr}}^T Q \sigma_{\mathrm{Cr}} = Q$, $\sigma_{\mathrm{Cr}}(-K_{dP_3}) = -K_{dP_3}$); Hirzebruch elementary link chain $\mathbb{F}_a \dashrightarrow \mathbb{F}_{a+1}$ preserves $K^2 = 8$ for all $a = 0 \dots 10$.

### 2.3 Exhaustive Classification of All `16` Reflexive Lattice Polygons (`[C]`, `0` errors)

Discovered exhaustively from first principles (`0` hardcoding), certifying Noether's 12-point theorem ($b + b^* = 12$ on **`16 / 16`**), exact Wang–Zhu / Blum–Jonsson equivalence $\mathrm{bar}(\Delta) = (0,0) \iff \delta(X_\Delta) = 1$, and exact agreement with the Zariski-integral $\delta$ values:

| # | $(-K)^2$ | Verts | $b + b^*$ | Smooth? | Exact $\mathrm{bar}(\Delta)$ | $\max_i |\mathrm{DF}_i|$ | Exact $\delta(X_\Delta)$ | K-Stability Status |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :--- |
| 1 | 9 | 3 | `9 + 3` | **YES** ($\mathbb{P}^2$) | `(0, 0)` | `0` | **`1`** | **K-Polystable** |
| 2 | 8 | 4 | `8 + 4` | **YES** ($dP_1$) | `(-1/6, 1/12)` | `1/6` | **`6/7`** | K-Unstable |
| 3 | 8 | 4 | `8 + 4` | **YES** ($\mathbb{P}^1\times\mathbb{P}^1$) | `(0, 0)` | `0` | **`1`** | **K-Polystable** |
| 4 | 8 | 3 | `8 + 4` | sing ($\mathbb{P}(1,1,2)$) | `(1/3, -1/3)` | `1/3` | `3/4` | K-Unstable |
| 5 | 7 | 5 | `7 + 5` | **YES** ($dP_2$) | `(-2/21, -2/21)` | `4/21` | **`21/25`** | K-Unstable |
| 6 | 7 | 4 | `7 + 5` | sing | `(-2/7, 4/21)` | `10/21` | `21/31` | K-Unstable |
| 7 | 6 | 6 | `6 + 6` | **YES** ($dP_3$) | `(0, 0)` | `0` | **`1`** | **K-Polystable** |
| 8 | 6 | 3 | `6 + 6` | sing | `(1/3, -1/3)` | `1` | `1/2` | K-Unstable |
| 9 | 6 | 4 | `6 + 6` | sing | `(-1/9, -2/9)` | `5/9` | `9/14` | K-Unstable |
| 10 | 6 | 5 | `6 + 6` | sing | `(-2/9, 0)` | `2/9` | `9/11` | K-Unstable |
| 11 | 5 | 4 | `5 + 7` | sing | `(2/15, -4/15)` | `8/15` | `15/23` | K-Unstable |
| 12 | 5 | 5 | `5 + 7` | sing | `(2/15, 0)` | `4/15` | `15/19` | K-Unstable |
| 13 | 4 | 3 | `4 + 8` | sing | `(0, -1/3)` | `1/3` | `3/4` | K-Unstable |
| 14 | 4 | 4 | `4 + 8` | sing | `(0, -1/6)` | `1/6` | `6/7` | K-Unstable |
| 15 | 4 | 4 | `4 + 8` | sing ($\mathbb{P}^1\times\mathbb{P}^1/\mathbb{Z}_2$) | `(0, 0)` | `0` | **`1`** | **K-Polystable** |
| 16 | 3 | 3 | `3 + 9` | sing ($\mathbb{P}^2/\mathbb{Z}_3$) | `(0, 0)` | `0` | **`1`** | **K-Polystable** |

Totals: **`16 / 16`** reflexive, **`16 / 16`** Noether $b+b^*=12$, **`5 / 16`** smooth, **`5 / 16`** K-polystable ($\delta = 1$), **`11 / 16`** K-unstable ($\delta < 1$).

### 2.4 Exact Local Collatz Rigidity Audits (`[P1a]` & `[P1b]`, `0` errors)
- **`[P1a]` ($2$-Adic Ruler-Word MMP/Cox-Ring Conjugacy):** For $k \in \{3,4,5,6,7\}$ ($N \in \{8,16,32,64,128\}$), all `5` maps `{3x+1, 3x-1, 3x+5, 5x+1, 7x+1}` are exact parity-word bijections with identical truncated ruler multisets and **`992 / 992`** exact Mori-chamber pullback checks (`0` errors).
- **`[P1b]` (Prime-Affine Schreier Mori-Chamber / Futaki Rigidity across `10` primes $p \in [11, 43]$):**

| $p$ | `3x+1==3x-1==3x+5` Max Err | $\|[A_0,A_1]\|_F = \sqrt{2p}$ | Dir Gap (`3x+1`) | Dir Gap (`5x+1`) | Dir Gap (`7x+1`) | Abelian `3x+p` (Comm, Gap) |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 11 | `1.33e-15` | 4.6904 | 1.65295 | 1.85202 | 1.52029 | `0.00e+00`, `0.00e+00` |
| 13 | `7.11e-15` | 5.0990 | 1.62949 | 1.08039 | 1.44116 | `0.00e+00`, `1.78e-15` |
| 17 | `4.44e-15` | 5.8310 | 1.40771 | 1.66188 | 1.38414 | `0.00e+00`, `0.00e+00` |
| 19 | `3.11e-15` | 6.1644 | 1.26132 | 1.36407 | 1.26847 | `0.00e+00`, `0.00e+00` |
| 23 | `2.22e-15` | 6.7823 | 1.54787 | 1.41235 | 1.20978 | `0.00e+00`, `0.00e+00` |
| 29 | `9.77e-15` | 7.6158 | 1.36211 | 1.15952 | 1.32980 | `0.00e+00`, `8.88e-16` |
| 31 | `8.88e-15` | 7.8740 | 1.14946 | 1.31584 | 1.29305 | `0.00e+00`, `1.78e-15` |
| 37 | `5.33e-15` | 8.6023 | 1.26603 | 1.26815 | 1.19859 | `0.00e+00`, `8.88e-16` |
| 41 | `8.88e-16` | 9.0554 | 1.17856 | 1.15113 | 1.38128 | `0.00e+00`, `2.66e-15` |
| 43 | `1.91e-14` | 9.2736 | 1.16361 | 1.09682 | 1.28328 | `0.00e+00`, `2.66e-15` |

Summary: `iso_errs = 0` (`max_err = 1.91e-14`), `abelian_collapse_errs = 0`, `directed_q_sep = 10 / 10`.

---

## Section 3: Instrument 2 — 512-Bit Bulk MMP & K-Stability Dynamics (`inst2_bulk_mmp_kstability.c`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, **`0` overflows**, **`0` audit errors**):

### 3.1 Ensemble Means & Sturmian Carry Audits (`[C]`)

| Ensemble | `A1_DelV` | `A2_CoxW` | `A3_FlpC` | `B1_DFP` | `B2_Mori` | `B3_DFL2` | Carry Rate | `#(00)` | `#(111)` | `balV` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x+1`** | 0.02206 | 2.45170 | -0.00273 | -0.65975 | 0.91058 | +0.31960 | 0.58504 | **`0`** | **`0`** | **`0`** |
| **`3x-1`** | 0.02222 | 2.45394 | -0.00200 | -0.66002 | 0.91062 | +0.32032 | 0.58512 | **`0`** | **`0`** | **`0`** |
| **`3x+5`** | 0.02205 | 2.44701 | +0.00298 | -0.66040 | 0.91059 | +0.32034 | 0.58473 | **`0`** | **`0`** | **`0`** |
| **`3x-5`** | 0.02222 | 2.47271 | -0.00676 | -0.66010 | 0.91062 | +0.32039 | 0.58507 | **`0`** | **`0`** | **`0`** |
| **`3x+7`** | 0.02241 | 2.47880 | +0.00043 | -0.66016 | 0.91062 | +0.32056 | 0.58500 | **`0`** | **`0`** | **`0`** |
| **`3x+11`** | 0.02225 | 2.46735 | -0.00037 | -0.65987 | 0.91065 | +0.32044 | 0.58535 | **`0`** | **`0`** | **`0`** |
| **`5x+1`** | 0.02217 | 2.46490 | -0.00141 | -0.28787 | 1.49651 | -0.28773 | 0.32205 | 44,864 | 0 | 0 |
| **`7x+1`** | 0.02215 | 2.45844 | +0.00325 | +0.22914 | 1.27597 | +0.22942 | 0.80726 | 0 | 52,331 | 0 |
| **`F2[t]`** | 0.02225 | 2.47097 | -0.00024 | **`+1.00000`** | **`1.80000`** | **`+1.00000`** | **`0.00000`** | 126,000 | 0 | 0 |
| **`SyncVM3(0.25)`** | **0.01662** | **1.84498** | **+0.24216** | +0.43546 | 1.58538 | +0.29865 | 0.25020 | 76,698 | 5,912 | 29,960 |
| **`Geom(1/2)`** | 0.02218 | 2.45575 | +0.00086 | -0.00163 | 1.34125 | -0.00163 | 0.50070 | 31,361 | 15,501 | 30,000 |
| **`IID-Carry(a3)`** | 0.02220 | 2.46114 | +0.00206 | **+0.02876** | **1.31823** | **+0.02468** | 0.58555 | 21,633 | 24,788 | 29,999 |

### 3.2 Welch $t$-Statistics vs. `3x+1` (`[C]`)

| Ensemble | $t(\text{A1\_DelV})$ | $t(\text{A2\_CoxW})$ | $t(\text{A3\_FlpC})$ | $t(\text{B1\_DFP})$ | $t(\text{B2\_Mori})$ | $t(\text{B3\_DFL2})$ |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x-1`** | +0.93 | +0.12 | +0.18 | -0.59 | +0.99 | +0.88 |
| **`3x+5`** | -0.08 | -0.25 | +1.40 | -1.43 | +0.23 | +0.90 |
| **`3x-5`** | +0.89 | +1.09 | -1.00 | -0.77 | +0.98 | +0.96 |
| **`3x+7`** | +2.03 | +1.44 | +0.78 | -0.91 | +0.86 | +1.18 |
| **`3x+11`** | +1.07 | +0.82 | +0.57 | -0.28 | +1.68 | +1.03 |
| **`5x+1`** | +0.62 | +0.70 | +0.33 | **+782.61** | **+7918.59** | **-990.67** |
| **`7x+1`** | +0.52 | +0.36 | +1.48 | **+1967.26** | **+2919.63** | **-144.57** |
| **`F2[t]`** | +1.09 | +1.02 | +0.61 | **+5194.84** | **+33279.61** | **+1171.56** |
| **`SyncVM3(0.25)`** | **-32.85** | **-33.44** | **+61.38** | +367.82 | +504.51 | -5.70 |
| **`Geom(1/2)`** | +0.64 | +0.21 | +0.87 | +230.33 | +284.28 | -111.71 |
| **`IID-Carry(a3)`** | +0.78 | +0.50 | +1.18 | **+241.32** | **+263.95** | **-99.64** |

Key bulk findings: **`0` overflows**; all `3x+1` observables match closed-form Theorem `[P2]` expectations within statistical noise; bulk $d$-blindness certified (`max |t| = 2.03` on Channel A, `1.68` on Channel B across all `30` `3x±d` comparisons); `SyncVM3(0.25)` caught at `32.9σ–61.4σ` on Channel A and `IID-Carry(a3)` separated at `99.6σ–264.0σ` on Channel B.

---

## Section 4: Instrument 3 — Complete `413`-Cycle Primitive Atlas (`inst3_cycle_mmp_kstability.c`)

### 4.1 Census, Observable Definitions & Self-Audits (`[C]`, `0` errors)
- **Canonical Primitive Census (`q in {3,5,7}`, odd `|d| <= 199`, `gcd(q,|d|)=1`, `gcd(xmin,|d|)=1`, `xmin <= 200000`, `L >= 5`):** `413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA` (proved in `[P3]`), `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts.
- **8 Cyclic-Shift-Invariant MMP / K-Stability Observables:**
  1. `O1_DelV`: Cyclic Fujita–Li $\delta$-invariant pair variance $\frac{1}{L}\sum (\delta(v_{i+1})-\delta(v_i))^2$ ($\delta(1..4+) = (6/7, 21/25, 1, 15/13)$).
  2. `O2_CoxW`: Cyclic Cox-ring generator wall-crossing energy $\frac{1}{L}\sum |g(v_{i+1})-g(v_i)|$ ($g(1..6+) = (4,5,6,10,16,27)$).
  3. `O3_FlpC`: Cyclic Francia-flip ($v=1$) vs. Atiyah-flop ($v\ge 2$) signed correlation $\frac{1}{L}\sum \psi(v_i)\psi(v_{i+1})$.
  4. `O4_Srk7`: Cyclic 4-step non-abelian toric Hirzebruch Sarkisov-link $SL_2(\mathbb{F}_7)$ holonomy cosine trace.
  5. `O5_SO3H`: Global full-cycle non-abelian $SO(3)$ Mori-chamber parallel-transport holonomy $3 - \mathrm{tr}(\prod_{i=0}^{L-1} R(v_i))$ with Fujita–Li rotation angles $0.22\cdot(6/7, 21/25, 15/13, 24/17)$.
  6. `O6_ZarV`: Cyclic 3-step exact $dP_2$ Zariski-decomposition Mori-chamber volume $\frac{1}{L}\sum \mathrm{vol}_{dP_2}(D(v_i) + 2D(v_{i+1}) + 3D(v_{i+2}))$ across all `5` Mori chambers of $\mathrm{Eff}(dP_2)$.
  7. `O7_MabD`: Global full-cycle Mabuchi–K-stability Hessian spectral log-determinant $\frac{1}{L}\log\det H_{\mathrm{Mab}}(\mathbf{v})$ (exact $O(L)$ periodic Jacobi transfer matrix, self-tested against Gaussian elimination to `< 1e-12`).
  8. `O8_Lag2`: Cyclic lag-2 Fujita–Li $\beta$-invariant autocovariance ($\beta(1..6+) = (-1/6, -4/21, 0, 2/15, 7/24, 4/9)$).
- **Audit 1 (Cyclic-Shift Invariance):** **`0 / 6,017`** shift errors across `48,136` shift evaluations (`max abs diff = 3.109e-15`).
- **Audit 2 (Sorted-Multiset Positive Control under $\mathcal{P}(\mathbf{v})$, `M = 1,000` null draws/cycle):** **`8 / 8`** strongly arrangement-sensitive:

| Scope | `O1_DelV` | `O2_CoxW` | `O3_FlpC` | `O4_Srk7` | `O5_SO3H` | `O6_ZarV` | `O7_MabD` | `O8_Lag2` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| **All `413` Cycles** | `-45.7` | `-65.2` | `+52.7` | `-8.0` | `+18.9` | `+28.9` | `-61.4` | `+15.8` |
| **Pooled `3x±d StratB`** | `-16.5` | `-32.7` | `+28.7` | `-2.0` | `+8.9` | `+3.4` | `-30.2` | `+3.9` |

### 4.2 Full `176`-Cell Stouffer $Z$ Matrix (`[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($n$) | `O1_DelV` | `O2_CoxW` | `O3_FlpC` | `O4_Srk7` | `O5_SO3H` | `O6_ZarV` | `O7_MabD` | `O8_Lag2` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | -0.19 | -0.18 | +0.25 | -0.91 | +0.84 | +0.20 | -0.36 | +0.36 |
| `3x+d StratB` (41) | -0.83 | +0.25 | -0.33 | -0.06 | +0.49 | -0.27 | -0.17 | -0.84 |
| `3x-d StratB` (79) | -0.81 | +0.61 | -1.20 | -1.39 | +0.43 | +0.30 | -0.26 | -0.52 |
| `5x+d StratA` (34) | +0.28 | +0.19 | +0.02 | +1.88 | -0.11 | +0.56 | +0.84 | +0.74 |
| `5x+d StratB` (74) | +0.29 | -0.48 | +1.37 | +0.58 | -0.82 | -0.18 | -0.37 | +1.57 |
| `5x-d StratA` (10) | +1.87 | +0.67 | -1.00 | +0.04 | -1.15 | -1.48 | +1.78 | +1.22 |
| `5x-d StratB` (21) | -0.88 | -0.86 | +0.97 | +1.25 | -0.32 | +0.30 | -0.78 | +1.59 |
| `7x+d StratA` (10) | +0.77 | +1.38 | -0.60 | +1.17 | +0.85 | -0.73 | +0.85 | +1.43 |
| `7x+d StratB` (6) | -1.89 | -1.80 | +0.32 | -0.49 | +0.50 | +0.93 | -2.08 | +0.07 |
| `7x-d StratA` (4) | -1.74 | -1.46 | +0.66 | +0.02 | +0.42 | +0.54 | -1.89 | -1.65 |
| `7x-d StratB` (42) | -0.53 | -1.38 | +1.90 | -1.27 | -0.83 | -0.08 | -1.01 | +0.22 |
| **Pooled `3x±d ALL StratB` (120)** | **-1.14** | **+0.64** | **-1.16** | **-1.17** | **+0.64** | **+0.07** | **-0.31** | **-0.91** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($n$) | `O1_DelV` | `O2_CoxW` | `O3_FlpC` | `O4_Srk7` | `O5_SO3H` | `O6_ZarV` | `O7_MabD` | `O8_Lag2` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | -0.91 | -0.59 | -0.21 | -0.67 | +0.91 | -0.30 | -0.65 | +0.34 |
| `3x+d StratB` (41) | +0.20 | +1.25 | +0.02 | -0.62 | +1.00 | +0.42 | -0.29 | -0.83 |
| `3x-d StratB` (79) | -0.57 | -0.03 | -1.15 | -0.64 | -0.05 | +0.06 | -0.53 | -1.21 |
| `5x+d StratA` (34) | -0.23 | +1.21 | -0.58 | +1.29 | -1.04 | -0.82 | -0.46 | +0.24 |
| `5x+d StratB` (74) | +0.08 | -0.84 | +1.60 | +0.86 | -0.13 | -0.16 | +0.77 | +2.17 |
| `5x-d StratA` (10) | +0.78 | +0.52 | -0.67 | -0.34 | +1.30 | -0.16 | +0.48 | +1.29 |
| `5x-d StratB` (21) | -1.56 | -1.17 | +1.12 | +1.31 | +0.57 | -0.78 | -0.95 | +1.49 |
| `7x+d StratA` (10) | +0.53 | +1.13 | -0.74 | +1.65 | +1.28 | +0.56 | +1.25 | +1.40 |
| `7x+d StratB` (6) | -1.45 | -1.03 | +0.03 | -0.35 | -1.05 | +0.07 | -0.82 | +0.06 |
| `7x-d StratA` (4) | -0.99 | -0.27 | +0.38 | -0.12 | +0.92 | +1.06 | -0.56 | -1.93 |
| `7x-d StratB` (42) | +0.72 | -0.66 | +2.81 | -1.77 | -0.15 | +1.46 | -0.13 | +0.57 |
| **Pooled `3x±d ALL StratB` (120)** | **-0.34** | **+0.71** | **-0.92** | **-0.88** | **+0.54** | **+0.30** | **-0.60** | **-1.46** |

### 4.3 Matrix Verdict (`[R]`)
- **Bonferroni $\alpha = 0.01$ (`176` tests, $|Z| \ge 4.026$):** **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
- **Secondary threshold ($|Z| \ge 3.574$):** **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
- **Disjoint extrema:** $\max |Z| = \mathbf{2.08}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{2.81}$ under $\mathcal{G}(L, S)$.
- **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; $\max |Z| = \mathbf{1.17}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{1.46}$ under $\mathcal{G}(L, S)$.

---

## Section 5: Structural Diagnosis & Final Disposition

1. **Collapse into the Algebraic–Arithmetic–Carry Firewall (`[P][R]`):**
   - **Local $2$-adic & prime-affine blindness (`[P1a]`, `[P1b]`):** Every finite-level $2$-adic parity-word Mori-chamber or Cox-ring functional is strictly conjugate across all odd $(q, d)$, and every prime-affine Schreier Futaki/Mori representation at $p \nmid d$ is strictly isomorphic across `3x+1 == 3x-1 == 3x+5` via $\phi_d(x) = dx \pmod p$.
   - **High-altitude 512-bit bulk blindness (`[P2]`):** Valuation-driven Fujita–Li $\delta$, Cox-ring wall-crossing, and Francia-flip/Atiyah-flop observables follow exact i.i.d. $\mathrm{Geom}(1/2)$ laws, while carry-driven Donaldson–Futaki and $dP_r$ Mori-chamber observables lock onto the exact $d$-independent $\alpha_3$-Sturmian rotation law, leaving `3x+1` indistinguishable from all `3x±d` siblings to $O(2^{-B_{\min}})$.
   - **Primitive cycle valuation words (`[P3]`):** Across all `413` primitive cycles, all `8` strictly cyclic-invariant, arrangement-sensitive MMP/K-stability observables (including exact $dP_2$ Zariski-decomposition volumes, global $SO(3)$ Mori holonomy, $SL_2(\mathbb{F}_7)$ Sarkisov traces, and $O(L)$ Mabuchi–K-stability Hessian spectral determinants) yield **`0 / 176`** hits at both `3.574` and `4.026`.

2. **Reproducibility (`[C]`):** Executing `replay.sh` compiles and runs `inst1_mmp_kstability.c`, `inst2_bulk_mmp_kstability.c`, and `inst3_cycle_mmp_kstability.c` under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, and `timeout 12s` per binary, completing in **`5.572 s`** with **`0` errors** and **`0` overflows**.

**Final Epistemic Verdict:** **`[R]` Eliminated (`C490`, Elimination Filter Test `529` — 490 Continents Milestone).**
