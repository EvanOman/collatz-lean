# Wave 209A — Continent 501 (Motivic Integration, Arc Spaces $\mathcal{L}(X)$, Jet Schemes $\mathcal{L}_m(X)$, Denef–Loeser Motivic Igusa Zeta Functions & Kontsevich Change-of-Variables, Test 548) & Continent 502 (Kuznetsov Trace Formula, Whittaker Models, Kloosterman Spectral Sums, Petersson Orthogonality & Rankin–Selberg $L$-Functions, Test 549)

> **Wave Status:** **`[R]` Eliminated (Candidate Dossier #227 — Two `[0-HIT]` Virgin Continents: C501 & C502, Elimination Filter Tests 548–549)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `C501` (`2.79 s`, `0` errors, `0` overflows) + `C502` (`6.14 s`, `0` errors, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.

---

## Part I — Continent 501 (`Test 548`): Motivic Integration, Arc Spaces $\mathcal{L}(X)$, Jet Schemes $\mathcal{L}_m(X)$, Denef–Loeser Motivic Igusa Zeta Functions & Stringy $E$-Functions

# Wave 209A-A (`C501`, Elimination Filter Test `548`): Motivic Integration, Arc Spaces $\mathcal{L}(X)$, Jet Schemes $\mathcal{L}_m(X)$, Denef–Loeser Motivic Igusa Zeta Functions, Kontsevich Change-of-Variables Formula & Stringy $E$-Functions Applied to Generalized Collatz Dynamics

> **Wave Status:** **`[R]` Eliminated (`[0-HIT]` Virgin Continent `C501`, Elimination Filter Test `548`)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `3` standalone strict-C11 instruments (`inst1_motivic.c`, `inst2_bulk_motivic.c`, `inst3_cycle_motivic.c`) compiled via `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed end-to-end via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary: **`0` total errors**, **`0` compiler warnings**, **`0` 1024-bit overflows**, **`2.841s`** total wall-clock time.

**Epistemic Verdict:** **`[R]` ELIMINATED / REFUTED** as a $3x+1$-specific obstruction or cycle-discriminating mechanism (`0 / 176` Bonferroni exceedances at BOTH `3.574` and `4.026` across the complete `413`-cycle primitive atlas; complete high-altitude 512-bit bulk $d$-blindness across all six `3x±d` maps with $\max |t_A| = 1.86$ on Channel A and $\max |t_B| = 2.17$ on Channel B; exact $2$-adic 5-map jet-scheme / motivic-Igusa conjugacy `[P1a]` and exact prime-affine 3-map Schreier arc-space / motivic-measure $d$-invariance `[P1b]`).

---

## Epistemic Tagging Legend
- **`[P]`** Proved theorem with a complete, self-contained proof in this report.
- **`[C]`** Exact integer/modular/rational or machine-precision verified computation from the three strict-C11 instruments.
- **`[R]`** Refuted / eliminated mechanism as a discriminator of $3x+1$ non-trivial cycles or additive shifts $d$.
- **`[H]`** Open structural observation (not claimed as a Collatz obstruction).

---

## 1. Executive Summary & Epistemic Ledger

Wave 209A-A (`C501`, Elimination Filter Test `548`) evaluates the strictly virgin (`[0-HIT]`) algebraic-geometric continent of **Motivic Integration, Arc Spaces $\mathcal{L}(X)$, Jet Schemes $\mathcal{L}_m(X)$, Denef–Loeser Motivic Igusa Zeta Functions, the Kontsevich Change-of-Variables Formula, Batyrev Stringy $E$-Functions, and the Nash Problem on Arc Components**—specifically exact finite-field jet-scheme point counts $|\mathcal{L}_m(X)(\mathbb{F}_q)|$ over $\mathbb{F}_q[t]/(t^{m+1})$ for smooth varieties, nodes, cusps $y^2 = x^3$, and $A_k$ Kleinian surface singularities $xy = z^{k+1}$; exact motivic Poincaré series $P_{\mathrm{geom}, X}(T)$ and **Mustață's log-canonical threshold formula** $\operatorname{lct}(\mathbb{A}^n, D) = n - \sup_m \frac{\dim \mathcal{L}_m(D)}{m+1}$; exact **Denef–Loeser Motivic Igusa Zeta Functions** $Z_{\mathrm{mot}, f}(T)$ verified directly against brute-force $p$-adic integral counting $N_m(f, p)$ and **Igusa's Monodromy Conjecture** (poles matching roots of Bernstein–Sato polynomials $b_f(s)$); exact **Kontsevich–Denef–Loeser Motivic Change-of-Variables** on $\mathrm{Bl}_0(\mathbb{A}^d) \to \mathbb{A}^d$ and **Batyrev's crepant-resolution stringy $E$-function invariance** across $A_1 \dots A_6$ singularities and the 3-fold conifold Atiyah flop; and direct enumeration of the **Nash arc components** of $A_k$ versus the Ishii–Kollár 4-fold counterexample—against the accelerated Collatz family $T_{q,d}(x) = (qx + d)/2^{v_2(qx + d)}$.

| Claim ID | Tag | Statement | Quantitative Evidence (`replay.sh`, `0` errors) |
| :--- | :--- | :--- | :--- |
| **Classical Motivic Integration / Jet Scheme / Igusa / Kontsevich / Nash Foundations** | `[C]` | Exact brute-force jet counts $|\mathcal{L}_m(X)(\mathbb{F}_q)|$ over $\mathbb{F}_q[t]/(t^{m+1})$ ($q \in \{2,3,5\}$, $m = 0 \dots 4$) for smooth $\mathbb{A}^2$, node $xy=0$, cusp $y^2=x^3$, and $A_1, A_2, A_3$ surfaces (`90/90`), closed-form rational motivic Poincaré series up to $m=12$ (`78/78`), and Mustață $\operatorname{lct}$ formula (`1`, `5/6`, `1`; `3/3`); exact Denef–Loeser $Z_{\mathrm{mot},f}(T)$ at $\mathbb{L}=p \in \{2,3,5,7\}$ vs brute-force $N_m(f,p)$ for $xy, x^2y, y^2-x^3, x^2+y^2$ + Bernstein–Sato Monodromy poles (`93/93`); exact Kontsevich CoV on $\mathrm{Bl}_0(\mathbb{A}^d)$ (`27/27`), Batyrev stringy $E$-function invariance across crepant & non-crepant blowups ($a=0,1,2$) on $A_1 \dots A_6$ (`115/115`) and 3-fold conifold Atiyah flop (`10/10`); exact brute-force Nash arc components on $A_1 \dots A_3$ (`9/9`) and Ishii–Kollár 4-fold discrepancy gap (`2/2`) | `171/171` Suite 1A, `93/93` Suite 1B, `152/152` Suite 1C, `11/11` Suite 1D (`427/427` classical checks, `0` errors, `inst1_motivic.c`) |
| **Theorem 1 (`[P1a]`)** | `[P]` `[C]` | **Exact $2$-Adic Ruler-Word Jet-Scheme / Motivic-Igusa Conjugacy:** For every $k \ge 1$ and every odd $(q, d)$, $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ is a bijection, locking $\mathbb{F}_2$-node jet counts $\sum |\mathcal{L}_{w(\mathbf{b})}(xy=0)(\mathbb{F}_2)| = (2k+9)3^{k-1}$, cusp jet counts $\sum |\mathcal{L}_{w(\mathbf{b})}(y^2-x^3)(\mathbb{F}_2)|$, and non-commuting Kontsevich–Igusa transfer traces $\sum \operatorname{tr}(M(\mathbf{b})) = 3^k + 5^k$ identically across `(3x+1, 3x-1, 3x+5, 5x+1, 7x+1)` | `25/25` exact bijections ($k = 3 \dots 7$, `5` maps), `992/992` explicit conjugacy checks, `5/5` bit-identical sums at every level $k$; at $k = 7$: $\sum \mathrm{NodeJet} = 16{,}767$, $\sum \mathrm{CuspJet} = 9{,}312$, $\sum \operatorname{tr}(M) = 80{,}312$ (`0` errors) |
| **Theorem 2 (`[P1b]`)** | `[P]` `[C]` | **Exact Prime-Affine Schreier Arc-Space / Motivic-Measure Rigidity:** Scaling $\tau_d(x) = dx \pmod p$ enforces exact similarity of both the directed node-fiber-weighted Schreier operator $\mathcal{M}_p(q, d) = P_{g_0} + 3 P_{g_1^{(q,d)}}$ and its self-adjoint symmetrization $\mathcal{S}_p(q, d) = P_{g_0} + P_{g_0}^T + 3(P_{g_1^{(q,d)}} + P_{g_1^{(q,d)}}^T)$ across all $d \not\equiv 0 \pmod p$ (`3x+1 == 3x-1 == 3x+5`), cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p` | `10/10` primes $p \in [11, 43]$ exact entrywise $\tau_d$-conjugacy and `3x+1 == 3x-1 == 3x+5` on all `16` power traces $\bmod p^3$ & SCC count (`1`); `10/10` separation vs `5x+1`, `10/10` vs `7x+1`, `10/10` vs Abelian `3x+p` (`0` errors) |
| **Theorem 3 (`[P2a]`, `[P2b]`)** | `[P]` `[C]` `[R]` | **Exact 512-Bit Bulk Motivic Analytical Laws & Complete Bulk $d$-Blindness:** Channel A (`A1_NodeJet`, `A2_MonLct`, `A3_BrieLct`) matches exact closed-form `Geom(1/2)` laws `(225/16, 3\ln 3 - 4\ln 2, 11/12)` across all `11` non-sticky ensembles and separates `SyncVM3(0.25)` `(911/64, \frac{9}{4}\ln 3 - \frac{11}{4}\ln 2, 43/48)` at `6.69σ–65.49σ`. Channel B (`B1_CuspJet00`, `B2_Nash3Iso`, `B3_StrEVar`) locks all six `3x±d` maps identically to exact $\alpha_3$-Sturmian laws `(0, 0, 0.977657)` (`0` forbidden `00`/`111`, `0` balance violations), locks $\mathbb{F}_2[t]$ to `(1, 1, 0)`, and crushes rate-matched `IID-Carry(a3)` at `75.68σ–157.16σ`, while remaining completely blind to $d$ across `3x±d` | `12 × 2,000 × 64` (`1,536,000` exact 1024-bit steps, `0` overflows); `3x±d` vs `3x+1`: $\max |t_A| = 1.86$, $\max |t_B| = 2.17$; `0 / 756,000` `00` and `0 / 744,000` `111` hits on `3x±d`; `min sep = 75.68σ`, `max sep = 157.16σ` vs `IID-Carry(a3)` (`inst2_bulk_motivic.c`, `0` errors) |
| **Cycle Atlas (`[P3]`)** | `[P]` `[C]` `[R]` | **Complete `413`-Cycle Primitive Atlas Elimination:** `8` strictly cyclic-rotation-invariant jet-scheme / Motivic-Igusa / Kontsevich-Jacobian / Brieskorn-lct / stringy-$E$ / Nash-excursion observables pass every invariance (`0 / 6,017`) and sensitivity (`8 / 8`, $|Z_{\text{sorted}}| \in [19.99, 68.06]$) audit, yielding **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` | `413` cycles (`max_L = 167`, `max_S = 393`, `11` strata, `0` `3x-d StratA`, `M = 1,000` null draws/cycle); `0 / 176` hits ($\max |Z|_{\mathcal{P}} = 2.80$, $\max |Z|_{\mathcal{G}} = 2.29$); pooled `3x±d ALL StratB` (`120` cycles): $\max |Z|_{\mathcal{P}} = 1.16$, $\max |Z|_{\mathcal{G}} = 1.38$ (`inst3_cycle_motivic.c`, `0` errors) |

---

## 2. Instrument 1 (`inst1_motivic.c`): Exact Motivic Integration, Jet Schemes, Motivic Igusa Zeta, Kontsevich Change-of-Variables & Local Rigidity (`[P1a]`, `[P1b]`)

### 2.1 Classical Motivic Integration & Arc-Space Foundations Verified to `0` Errors (`[C]`)

To ensure every arc-space and motivic-integration invariant is grounded in exact arithmetic from first principles rather than heuristic analogy, `inst1_motivic.c` runs four standalone exact verification suites (`427 / 427` exact checks, `0` errors):

1. **Suite 1A — Exact Jet Schemes $\mathcal{L}_m(X)(\mathbb{F}_q)$, Motivic Poincaré Series $P_{\mathrm{geom}}(T)$ & Mustață $\operatorname{lct}$ Formula (`171 / 171` Exact Checks `[C]`):**
   Over the Artinian ring $R_{q,m} = \mathbb{F}_q[t]/(t^{m+1})$ ($|R_{q,m}| = q^{m+1}$) for all $q \in \{2, 3, 5\}$ and $m \in \{0, 1, 2, 3, 4\}$, `inst1_motivic.c` performs exact brute-force enumeration of $X(R_{q,m}) = \mathcal{L}_m(X)(\mathbb{F}_q)$ and confirms exact equality against the closed-form motivic formulas (`90/90`):
   - **Smooth affine plane $\mathbb{A}^2$ ($d = 2$):** $|\mathcal{L}_m(\mathbb{A}^2)(\mathbb{F}_q)| = q^{2(m+1)}$.
   - **Plane node $X: xy = 0 \subset \mathbb{A}^2$ ($d = 1$):**
     $$|\mathcal{L}_m(xy = 0)(\mathbb{F}_q)| = q^m\big((m+2)q - (m+1)\big), \qquad P_{\mathrm{geom}, xy=0}(T) = \sum_{m \ge 0} [\mathcal{L}_m]\,\mathbb{L}^{-m} T^m = \frac{2\mathbb{L} - 1 - \mathbb{L} T}{(1 - T)^2}.$$
     At $q = 2$, $m = 0 \dots 4$: `(3, 8, 20, 48, 112)`.
   - **Plane cusp $X: y^2 - x^3 = 0 \subset \mathbb{A}^2$ ($d = 1$, valid in all characteristics including $q = 2, 3$):** Because $(u, v) \in (R_{q,s}^\times)^2$ satisfies $v^2 = u^3 \iff w = v u^{-1} \in R_{q,s}^\times$ with $(u, v) = (w^2, w^3)$ bijectively in every characteristic, partitioning by $\operatorname{ord}_t(x) = 2k, \operatorname{ord}_t(y) = 3k$ ($6k \le m$) plus the trivial vanishing locus $a \ge \lceil(m+1)/3\rceil, b \ge \lceil(m+1)/2\rceil$ yields:
     $$|\mathcal{L}_m(y^2 - x^3)(\mathbb{F}_q)| = q^{(m+1)-\lceil(m+1)/3\rceil + (m+1)-\lceil(m+1)/2\rceil} + \sum_{k=0}^{\lfloor m/6 \rfloor} (q - 1) q^{m+k},$$
     $$P_{\mathrm{geom}, y^2 - x^3}(T) = \frac{\mathbb{L} + (\mathbb{L}-1)T + (\mathbb{L}^2 - \mathbb{L})T^5 - \mathbb{L}^2 T^6}{(1 - T)(1 - \mathbb{L} T^6)}.$$
     At $q = 2$, $m = 0 \dots 4$: `(2, 6, 12, 24, 48)`.
   - **$A_k$ Kleinian surface singularities $X_k: xy - z^{k+1} = 0 \subset \mathbb{A}^3$ ($d = 2$, $k = 1, 2, 3$):** Using $N(m, c) = (c+1)(q-1)q^m$ pairs $(x,y) \in R_{q,m}^2$ solving $xy = u$ when $\operatorname{ord}_t(u) = c \le m$:
     $$|\mathcal{L}_m(A_k)(\mathbb{F}_q)| = q^{2m}\left[\sum_{r=0}^{\lfloor m/(k+1) \rfloor} \big((k+1)r + 1\big)(q-1)^2 q^{-r} + q^{-\lfloor m/(k+1) \rfloor}\big((m+1)(q-1) + q\big)\right].$$
     At $q = 2$, $A_1$ ($m = 0 \dots 4$): `(4, 20, 80, 352, 1408)`.
   - **Exact Poincaré series & Mustață's $\operatorname{lct}$ Theorem:** Verifies the exact rational Taylor recurrences for node and cusp up to $m = 12$ across $q \in \{2, 3, 5\}$ (`78/78`) and verifies Mustață's formula $\operatorname{lct}(\mathbb{A}^n, D) = n - \sup_{m \ge 0} \frac{\dim \mathcal{L}_m(D)}{m+1}$ in exact $\mathbb{Q}$-arithmetic (`3/3`):
     $$\operatorname{lct}(\mathbb{A}^2, xy = 0) = 2 - 1 = 1, \qquad \operatorname{lct}(\mathbb{A}^2, y^2 - x^3 = 0) = 2 - \frac{7}{6} = \frac{5}{6}, \qquad \operatorname{lct}(\mathbb{A}^3, A_k) = 3 - 2 = 1.$$

2. **Suite 1B — Exact Denef–Loeser Motivic Igusa Zeta Function $Z_{\mathrm{mot}, f}(T)$ vs Brute-Force $p$-Adic Integral & Monodromy Conjecture (`93 / 93` Exact Checks `[C]`):**
   For $p \in \{2, 3, 5, 7\}$ (up to $p^m \le 5{,}000$, i.e. $m \le 9, 7, 5, 4$), directly computes $N_m(f, p) = \#\{(x, y) \in (\mathbb{Z}/p^m\mathbb{Z})^2 : f(x, y) \equiv 0 \pmod{p^m}\}$ and exact $p$-adic measure shells $\mu(\{v_p(f) = m\}) = N_m p^{-2m} - N_{m+1} p^{-2m-2}$, verifying exact rational coefficient identity against the $\mathbb{L} \mapsto p$ specialization of the Denef–Loeser Motivic Igusa Zeta Function $Z_{\mathrm{mot}, f}(T)$ ($T = p^{-s}$):
   - **Node $f = xy$:** $Z_{\mathrm{mot}, xy}(T) = \frac{(1 - \mathbb{L}^{-1})^2}{(1 - \mathbb{L}^{-1} T)^2}$ (double pole $s = -1$, matching $b_{xy}(s) = (s+1)^2$).
   - **Monomial $f = x^2 y$:** $Z_{\mathrm{mot}, x^2 y}(T) = \frac{(1 - \mathbb{L}^{-1})^2}{(1 - \mathbb{L}^{-1} T^2)(1 - \mathbb{L}^{-1} T)}$ (poles $s = -1, -1/2$, matching $b_{x^2 y}(s) = (s+1)^2(s + 1/2)$).
   - **Plane cusp $f = y^2 - x^3$:**
     $$Z_{\mathrm{mot}, y^2 - x^3}(T) = \frac{(1 - \mathbb{L}^{-1})(1 - \mathbb{L}^{-2} T + \mathbb{L}^{-2} T^2 - \mathbb{L}^{-5} T^5)}{(1 - \mathbb{L}^{-1} T)(1 - \mathbb{L}^{-5} T^6)},$$
     matching exact brute-force $p$-adic integrals at **all four primes** $p \in \{2, 3, 5, 7\}$ (including $p = 2, 3$ since $\nabla(y^2 - x^3) = (-3x^2, 2y)$ never vanishes on $(\mathbb{F}_p^\times)^2$), with exact Monodromy-Conjecture poles $s \in \{-1, -5/6\}$ verified as exact roots of the Bernstein–Sato polynomial $b_{y^2 - x^3}(s) = (s + 1)(s + 5/6)(s + 7/6)$.
   - **Quadratic cone $f = x^2 + y^2$ ($p \in \{3, 5, 7\}$):** Captures the exact Galois splitting of $\operatorname{Spec}\mathbb{Q}(i)$ in $\mathcal{M}_{\mathbb{Q}}$, specializing to $\frac{(1 - p^{-1})^2}{(1 - p^{-1} T)^2}$ when $p \equiv 1 \pmod 4$ ($p = 5$) and $\frac{1 - p^{-2}}{1 - p^{-2} T^2}$ when $p \equiv 3 \pmod 4$ ($p = 3, 7$), both with real pole $s = -1$ matching $b_{x^2+y^2}(s) = (s+1)^2$.

3. **Suite 1C — Exact Kontsevich–Denef–Loeser Change-of-Variables Formula & Batyrev Stringy $E$-Function Crepant Resolution Invariance (`152 / 152` Exact Checks `[C]`):**
   - **Kontsevich Change-of-Variables on $\pi: \mathrm{Bl}_0(\mathbb{A}^d) \to \mathbb{A}^d$ (`27/27`):** Across $d \in \{2, 3, 4\}$, $s \in \{1, 2, 3\}$, and $\mathbb{L} \in \{2, 3, 5\}$, verifies exact rational equality of $\int_{\mathcal{L}(\mathbb{A}^d)} \mathbb{L}^{-s\,\operatorname{ord}\mathfrak{m}_0}\, d\mu$ against $\int_{\mathcal{L}(\mathrm{Bl}_0(\mathbb{A}^d))} \mathbb{L}^{-(s + d - 1)\operatorname{ord}_E}\, d\mu$ with exact Jacobian shift $\mathrm{Jac}_\pi = \mathcal{O}_Y(-(d-1)E)$ (evaluating to $\frac{1 - \mathbb{L}^{-d}}{1 - \mathbb{L}^{-(d+s)}}$).
   - **Batyrev Stringy $E$-Function Invariance on $A_1 \dots A_6$ Kleinian Singularities (`115/115`):** Across $k \in \{1, \dots, 6\}$ and $L = uv \in \{2, 3, 5, 7, 11\}$, evaluates Batyrev's formula $E_{\mathrm{st}}(X; u, v) = \sum_{I} E(D_I^\circ; u, v) \prod_{i \in I} \frac{uv - 1}{(uv)^{a_i + 1} - 1}$ in exact $\mathbb{Q}$-arithmetic on FOUR distinct resolutions: (i) the minimal crepant resolution $Y_{\min}$ ($k$ rational curves $E_i \cong \mathbb{P}^1$, $a_i = 0$), (ii) a non-crepant smooth-point blowup $Y_1$ ($a_F = 1$), (iii) a nested intersection blowup $Y_2$ at $\tilde{E}_1 \cap F$ ($a_F = 1, a_G = 2$), and (iv) a node-intersection blowup at $E_1 \cap E_2$ ($k \ge 2$, $a_F = 1$), proving exact resolution-independence:
     $$E_{\mathrm{st}}(\mathbb{C}^2 / \mathbb{Z}_{k+1}; L) = L^2 + k L, \qquad E_{\mathrm{st}}(\pi^{-1}(0); L) = k L + 1 \quad (\text{McKay Euler char } e_{\mathrm{st}} = k + 1).$$
   - **3-Fold Conifold Atiyah Flop $xy - zw = 0 \subset \mathbb{A}^4$ (`10/10`):** Verifies that both crepant small resolutions $Y_+ \leftrightarrow Y_-$ (exceptional $\mathbb{P}^1$, $a = 0$) AND the non-crepant big blowup $\tilde{Y} = \mathrm{Bl}_0(X_{\mathrm{con}})$ (exceptional quadric $Q \cong \mathbb{P}^1 \times \mathbb{P}^1$, $a_Q = 1$) share the exact stringy $E$-polynomial $E_{\mathrm{st}}(X_{\mathrm{con}}; L) = (L^3 + L^2 - L - 1) + (L+1)^2 \frac{L-1}{L^2-1} = L^3 + L^2$.

4. **Suite 1D — Exact Nash Problem on Arc Components (`11 / 11` Exact Checks `[C]`):**
   - **Nash Bijection for $A_k$ Surface Singularities (`9/9`):** Directly enumerates $\mathcal{L}_{k+1}(A_k, 0)(\mathbb{F}_q)$ on the generic stratum $\operatorname{ord}_t(z) = 1$ for $(q, k) \in \{(2,1), (2,2), (2,3), (3,1), (3,2)\}$, verifying exact partitioning into $k$ disjoint Nash arc components $C_j = \{\operatorname{ord}_t(x, y, z) = (j, k+1-j, 1)\}$ ($j = 1, \dots, k$), each having exact $\mathbb{F}_q$-jet count $(q - 1)^2 q^{2k+1}$, in 1-to-1 correspondence with the $k$ exceptional divisors of $Y_{\min}$.
   - **Ishii–Kollár 4-Fold Counterexample (`2/2`):** Verifies the exact valuation discrepancies of $X_{\mathrm{IK}}: x_1^3 + x_2^3 + x_3^3 + x_4^3 + x_5^6 = 0 \subset \mathbb{A}^5$ ($v_1 = (2,2,2,2,1)$ with $a(v_1) = 2$ and $v_2 = (1,1,1,1,1)$ with $a(v_2) = 1$: `2` essential divisors vs `1` Nash component).

---

### 2.2 Theorem 1 (`[P1a]`): Exact $2$-Adic Ruler-Word Jet-Scheme / Motivic-Igusa Conjugacy (`[P]`, `[C]`)

> **Theorem 1 (`[P1a]`, `[P]`).** *Let $C_{q,d}(x) = x/2$ (even $x$) and $(qx+d)/2$ (odd $x$) be the compressed Collatz map on $\mathbb{Z}_2$ for any odd integers $q, d$, and let $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ map $x \bmod 2^k$ to its $k$-step parity vector $(C_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$.*
> 1. *For every $k \ge 1$ and every odd $(q, d)$, $\Psi_{q,d}^{(k)}$ is a bijection.*
> 2. *Consequently, for any motivic functor assigning to each parity word $\mathbf{b} \in \{0,1\}^k$ of Hamming weight $w(\mathbf{b})$ the $\mathbb{F}_2$-node jet count $|\mathcal{L}_{w(\mathbf{b})}(xy=0)(\mathbb{F}_2)| = 2^{w(\mathbf{b})}(w(\mathbf{b})+3)$, the $\mathbb{F}_2$-cusp jet count $|\mathcal{L}_{w(\mathbf{b})}(y^2-x^3)(\mathbb{F}_2)|$, or the non-commuting Kontsevich–Igusa transfer product $M(\mathbf{b}) = \prod_{j=0}^{k-1} M(b_j)$ with $M(0) = \begin{pmatrix} 2 & 1 \\ 0 & 1 \end{pmatrix}$ and $M(1) = \begin{pmatrix} 1 & -1 \\ 2 & 4 \end{pmatrix}$, the pushforward multiset over $\mathbb{Z}/2^k\mathbb{Z}$ is **strictly identical** across all odd $(q, d)$, forcing exact universal sums $\sum |\mathcal{L}_{w}(xy=0)(\mathbb{F}_2)| = (2k+9)3^{k-1}$ and $\sum \operatorname{tr}(M(\mathbf{b})) = 3^k + 5^k$.*

*Proof.* Base case $k = 1$: $\Psi_{q,d}^{(1)}(x) = x \bmod 2$ is bijective on $\mathbb{Z}/2\mathbb{Z}$. Inductively, assume $\Psi_{q,d}^{(k)}$ is bijective on $\mathbb{Z}/2^k\mathbb{Z}$ and compare $x$ and $x' = x + 2^k \pmod{2^{k+1}}$. Both share initial parity $b_0$. If $b_0 = 0$, $C_{q,d}(x') \equiv C_{q,d}(x) + 2^{k-1} \pmod{2^k}$; if $b_0 = 1$, $C_{q,d}(x') \equiv C_{q,d}(x) + q \cdot 2^{k-1} \equiv C_{q,d}(x) + 2^{k-1} \pmod{2^k}$ since $q$ is odd. By induction their subsequent $k$-step parity words differ, so $\Psi_{q,d}^{(k+1)}$ is injective and hence bijective on $\mathbb{Z}/2^{k+1}\mathbb{Z}$. Thus $\pi = (\Psi_{q_2,d_2}^{(k)})^{-1} \circ \Psi_{q_1,d_1}^{(k)}$ explicitly conjugates all finite-level parity words across odd $(q, d)$. Summing over $\{0,1\}^k$ gives $\sum_{w=0}^k \binom{k}{w} 2^w(w+3) = 2k \cdot 3^{k-1} + 3 \cdot 3^k = (2k+9)3^{k-1}$, and since $M(0) + M(1) = \begin{pmatrix} 3 & 0 \\ 2 & 5 \end{pmatrix}$ is lower triangular with eigenvalues $3, 5$, $\sum_{\mathbf{b}} \operatorname{tr}(M(\mathbf{b})) = \operatorname{tr}((M(0)+M(1))^k) = 3^k + 5^k$. $\square$

**Computational Audit (`[C]`):** Verified in Suite 1E for $k \in \{3, 4, 5, 6, 7\}$ across all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`): **`25 / 25` exact bijections**, **`992 / 992` explicit conjugacy checks**, **`0` errors**:

| Level $k$ | $|\mathbb{Z}/2^k\mathbb{Z}|$ | 5-Map Match | Exact $\sum \mathrm{NodeJet} = (2k+9)3^{k-1}$ | Exact $\sum \mathrm{CuspJet}$ | Exact $\sum \operatorname{tr}(M(\mathbf{b})) = 3^k + 5^k$ |
|---:|---:|:---:|---:|---:|---:|
| `3` | `8` | **5/5 EXACT** | `135` | `80` | `152` |
| `4` | `16` | **5/5 EXACT** | `459` | `242` | `706` |
| `5` | `32` | **5/5 EXACT** | `1539` | `792` | `3368` |
| `6` | `64` | **5/5 EXACT** | `5103` | `2698` | `16354` |
| `7` | `128` | **5/5 EXACT** | `16767` | `9312` | `80312` |

---

### 2.3 Theorem 2 (`[P1b]`): Exact Prime-Affine Schreier Arc-Space / Motivic-Measure Rigidity (`[P]`, `[C]`)

> **Theorem 2 (`[P1b]`, `[P]`).** *For any odd prime $p$ with $p \nmid q$, let $g_0(x) = 2^{-1} x$ and $g_1^{(q,d)}(x) = 2^{-1}(qx + d)$ act on $\mathbb{F}_p$. Weight $g_0$ by smooth fiber mass $1$ and $g_1^{(q,d)}$ by node-origin fiber mass $|\mathcal{L}_0(xy=0)(\mathbb{F}_2)| = 3$, forming the directed Schreier motivic operator $\mathcal{M}_p(q, d) = P_{g_0} + 3 P_{g_1^{(q,d)}}$ and its self-adjoint symmetrization $\mathcal{S}_p(q, d) = P_{g_0} + P_{g_0}^T + 3(P_{g_1^{(q,d)}} + P_{g_1^{(q,d)}}^T)$.*
> 1. *($d$-Invariance for $p \nmid d$): For every $d \in \mathbb{F}_p^\times$, dilation $\tau_d(x) = dx \pmod p$ satisfies $P_{\tau_d} \mathcal{M}_p(q, 1) P_{\tau_d}^{-1} = \mathcal{M}_p(q, d)$ and $P_{\tau_d} \mathcal{S}_p(q, 1) P_{\tau_d}^{-1} = \mathcal{S}_p(q, d)$, locking all power traces $\operatorname{tr}(\mathcal{M}_p^k), \operatorname{tr}(\mathcal{S}_p^k) \bmod p^3$ and SCC counts identically across all $d \not\equiv 0 \pmod p$.*
> 2. *(Abelian collapse for $p \mid d$): When $d \equiv 0 \pmod p$, both $g_0$ and $g_1^{(q,0)}$ fix $0 \in \mathbb{F}_p$, disconnecting $\mathbb{F}_p$ into $\ge 2$ strongly connected components.*

*Proof.* For all $x \in \mathbb{F}_p$, $\tau_d(g_0(x)) = d \cdot 2^{-1} x = g_0(\tau_d(x))$ and $\tau_d(g_1^{(q,1)}(x)) = d \cdot 2^{-1}(qx + 1) = 2^{-1}(q(dx) + d) = g_1^{(q,d)}(\tau_d(x))$, so the orthogonal permutation matrix $P_{\tau_d}$ conjugates $P_{g_0} \mapsto P_{g_0}$, $P_{g_1^{(q,1)}} \mapsto P_{g_1^{(q,d)}}$, and their transposes simultaneously. When $p \mid d$, $\{0\}$ is fixed by both generators ($\ge 2$ SCCs), whereas for $p \nmid d$ and $q \not\equiv 1 \pmod p$, the commutator $g_1 g_0^{-1} g_1^{-1} g_0$ is a non-zero translation on $\mathbb{F}_p$ (`1` SCC). $\square$

**Computational Audit (`[C]`):** Verified in Suite 1F across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ (`0` errors):
- Explicit entrywise $\tau_d$-conjugacy for $d = -1$ and $d = +5$ on both $\mathcal{M}_p$ and $\mathcal{S}_p$: **`10 / 10`** primes;
- Exact equality **`3x+1 == 3x-1 == 3x+5`** on **`10 / 10`** primes across all `8` directed and `8` self-adjoint power traces $\bmod p^3$ ($k = 1 \dots 8$) and SCC count (`1`);
- Clean separation of `3x+1` against **`5x+1` (`10 / 10`)**, **`7x+1` (`10 / 10`)**, and **Abelian `3x+p` (`10 / 10`**, $\ge 2$ SCCs).

---

## 3. Instrument 2 (`inst2_bulk_motivic.c`): Exact 512-Bit Bulk Motivic Dynamics (`[P2a]`, `[P2b]`)

### 3.1 Exact Analytical Bulk Theorems (`[P2a]`, `[P2b]`)

We evolve `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit odd trajectories ($x_0 \in [2^{511}, 2^{512})$, $\log_2 x_0 \bmod 1 \sim \mathrm{Uniform}[0, 1)$) for $W = 64$ steps inside exact 1024-bit unsigned integer arithmetic (`1,536,000` steps total, **`0` overflows**). At each step $t$, record $v_t = v_2(q x_t + d) \ge 1$ and the MSB carry bit $c_t = \mathrm{bitlen}(q x_t + d) - \mathrm{bitlen}(x_t) - \lfloor \log_2 q \rfloor \in \{0, 1\}$. The sticky-memory control `SyncVM3(r)` ($r = 1/4$) retains $v_{t+1} = v_t$ with probability $r$ and draws fresh $v_{t+1} \sim \mathrm{Geom}(1/2)$ with probability $1 - r$, with valuation-coupled carry $c_t = \mathbf{1}[v_t \ge 3]$.

> **Theorem 3A (`[P2a]`, `[P]` — Exact Channel A Closed-Form Motivic Laws under `Geom(1/2)` and `SyncVM3(r)`).**
> *On the valuation sequence $(v_0, \dots, v_{W-1})$, define three motivic-integration / jet-scheme / Igusa-lct observables:*
> 1. **`A1_NodeJet` (2-Step Node Jet-Scheme Normalized Multiplicity Coupling):** With $m_t = \min(v_t, 3) - 1 \in \{0, 1, 2\}$ and $j_{\mathrm{node}}(m) = |\mathcal{L}_m(xy=0)(\mathbb{F}_2)|\,2^{-m} = m + 3 \in \{3, 4, 5\}$, measure $\frac{1}{W-1}\sum_{t=0}^{W-2} j_{\mathrm{node}}(m_t)\,j_{\mathrm{node}}(m_{t+1})$.
> 2. **`A2_MonLct` (2-Step Monomial Motivic Igusa Log-Canonical Threshold):** Attach $f_t(x, y) = x^{v_t} y^{v_{t+1}}$ with exact Motivic Igusa largest pole $-\operatorname{lct}(x^{v_t} y^{v_{t+1}}) = -\frac{1}{\max(v_t, v_{t+1})}$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} \frac{1}{\max(v_t, v_{t+1})}$.
> 3. **`A3_BrieLct` (3-Step Brieskorn / Cusp Log-Canonical Threshold):** Set $b_t = \mathbf{1}[v_t = 1] \in \{0, 1\}$ and assign $\operatorname{lct}_3(b_t, b_{t+1}, b_{t+2}) = 5/6$ (cusp $y^2 - x^3$, pure `000`/`111`), $1$ (node $xy=0$, alternating `010`/`101`), or $11/12$ (3-fold Brieskorn $x^3 + y^4 + z^3$, mixed); measure $\frac{1}{W-2}\sum_{t=0}^{W-3} \operatorname{lct}_3(b_t, b_{t+1}, b_{t+2})$.
>
> *Under `SyncVM3(r)` (with `Geom(1/2)` at $r = 0$, and all high-altitude Collatz maps agreeing up to $O(2^{-100})$ by `[P1a]`):*
> $$\mathbb{E}[\mathrm{A1\_NodeJet}] = \frac{225 + 11r}{16}, \qquad \mathbb{E}[\mathrm{A2\_MonLct}] = 3(1 - r)\ln 3 + (5r - 4)\ln 2, \qquad \mathbb{E}[\mathrm{A3\_BrieLct}] = \frac{11 - r}{12}.$$
> *At $r = 0$ (`Geom(1/2)`): $(225/16,\; 3\ln 3 - 4\ln 2,\; 11/12) \approx (14.062500,\; 0.523248,\; 0.916667)$. At $r = 1/4$ (`SyncVM3(0.25)`): $(911/64,\; \frac{9}{4}\ln 3 - \frac{11}{4}\ln 2,\; 43/48) \approx (14.234375,\; 0.565723,\; 0.895833)$.*

*Proof.*
1. Under $\mathrm{Geom}(1/2)$, $j_t \in \{3, 4, 5\}$ with probabilities $(1/2, 1/4, 1/4)$, giving $\mathbb{E}[j_t] = 15/4$ and $\mathbb{E}[j_t^2] = 59/4$. Hence $\mathbb{E}[j_t j_{t+1}] = (1-r)(15/4)^2 + r(59/4) = \frac{225(1-r) + 236r}{16} = \frac{225 + 11r}{16}$.
2. For $X \sim \mathrm{Geom}(1/2)$, $\mathbb{E}[1/X] = \sum_{k=1}^\infty 2^{-k}/k = \ln 2$. For independent $X, Y \sim \mathrm{Geom}(1/2)$, $\mathbb{P}(\max(X, Y) = k) = (1 - 2^{-k})^2 - (1 - 2^{-(k-1)})^2 = 2\cdot 2^{-k} - 3\cdot 4^{-k}$, so $\mathbb{E}[1/\max(X, Y)] = 2\ln 2 - 3\ln(4/3) = 3\ln 3 - 4\ln 2$. Mixing with persistence $r$ yields $(1 - r)(3\ln 3 - 4\ln 2) + r\ln 2 = 3(1-r)\ln 3 + (5r - 4)\ln 2$.
3. The binary indicator $b_t = \mathbf{1}[v_t = 1]$ is a symmetric 2-state Markov chain with persistence $\rho = (1+r)/2$. Thus $\mathbb{P}(\text{pure}) = \rho^2$, $\mathbb{P}(\text{alt}) = (1-\rho)^2$, and $\mathbb{P}(\text{mixed}) = 2\rho(1-\rho)$, yielding $\mathbb{E}[\operatorname{lct}_3] = \frac{5}{6}\rho^2 + \frac{11}{12}\cdot 2\rho(1-\rho) + (1-\rho)^2 = 1 - \frac{\rho}{6} = \frac{11 - r}{12}$. $\square$

> **Theorem 3B (`[P2b]`, `[P]` — Exact Channel B Sturmian, $\mathbb{F}_2[t]$ Phase-Lock & `IID-Carry` Laws + Complete Bulk $d$-Blindness).**
> *On the MSB carry word $(c_0, \dots, c_{W-1}) \in \{0, 1\}^W$, define three motivic carry observables:*
> 1. **`B1_CuspJet00` (2-Step Singular-Origin Jet-Lift Locus Fraction):** $\frac{1}{W-1}\sum_{t=0}^{W-2} \mathbf{1}[c_t = c_{t+1} = 0]$ (both coordinates land in the singular-origin fiber $\mathcal{L}(X, 0)$ of $xy = 0$).
> 2. **`B2_Nash3Iso` (3-Step Pure-Cusp $\operatorname{lct} = 5/6$ Stratum Fraction):** $\frac{1}{W-2}\sum_{t=0}^{W-3} \mathbf{1}[\operatorname{lct}_3(c_t, c_{t+1}, c_{t+2}) = 5/6] = \frac{1}{W-2}\sum_{t=0}^{W-3}(\mathbf{1}_{000} + \mathbf{1}_{111})$.
> 3. **`B3_StrEVar` (8-Block $A_k$ Crepant Stringy $E$-Function Dispersion):** For $b = 0 \dots 7$, let $k_b = \sum_{j=0}^7 c_{8b+j}$ and evaluate $e_b = E_{\mathrm{st}}(\pi^{-1}(0)_{A_{k_b}}; \mathbb{L} = 2) = 2k_b + 1$; measure $\frac{1}{7}\sum_{b=0}^7 (e_b - \bar{e})^2$.
>
> *Let $\alpha_q = \{\log_2 q\}$ ($\alpha_3 \approx 0.5849625$, $\alpha_5 \approx 0.3219281$, $\alpha_7 \approx 0.8073549$). Provided $x_t > 2^{250}$ across the window ($|d| \le 11$), $(c_t)$ is a mechanical Sturmian word of slope $\alpha_q$ up to $O(2^{-250})$ boundary measure, yielding:*
> - **All six `3x±d` maps ($\alpha_3 \in (1/2, 2/3)$):** Both `00` and `111` are strictly forbidden, locking **`B1_CuspJet00` $\equiv 0$** and **`B2_Nash3Iso` $\equiv 0$** identically (zero variance), and $\mathbb{E}[\mathrm{B3\_StrEVar}] = \frac{15 - 3\{64\alpha_3\}}{14} \approx 0.977657$, strictly independent of $d$ (**complete bulk $d$-blindness**).
> - **`5x+1` ($\alpha_5 < 1/3$):** $\mathbb{E}[\mathrm{B1}] = 1 - 2\alpha_5 \approx 0.356144$, $\mathbb{E}[\mathrm{B2}] = 1 - 3\alpha_5 \approx 0.034216$, $\mathbb{E}[\mathrm{B3}] = \frac{16 - \{64\alpha_5\}}{14} \approx 1.099757$.
> - **`7x+1` ($\alpha_7 > 2/3$):** $\mathbb{E}[\mathrm{B1}] \equiv 0$, $\mathbb{E}[\mathrm{B2}] = 3\alpha_7 - 2 \approx 0.422065$, $\mathbb{E}[\mathrm{B3}] = \frac{15 + \{64\alpha_7\}}{14} \approx 1.119337$.
> - **$\mathbb{F}_2[t]$ polynomial Syracuse phase lock ($c_t \equiv 0$):** **`(B1, B2, B3) = (1, 1, 0)`** identically with zero variance.
> - **`IID-Carry(alpha_3)`:** $\mathbb{E}[\mathrm{B1}] = (1 - \alpha_3)^2 \approx 0.172256$, $\mathbb{E}[\mathrm{B2}] = \alpha_3^3 + (1 - \alpha_3)^3 \approx 0.271656$, $\mathbb{E}[\mathrm{B3}] = 32\alpha_3(1 - \alpha_3) \approx 7.769004$.

*Proof.* Mechanical Sturmian factor densities for slope $\alpha$ give `00` density $\max(0, 1 - 2\alpha)$ and `000`+`111` density $\max(0, 1 - 3\alpha) + \max(0, 3\alpha - 2)$, vanishing identically for $\alpha_3 \in (1/2, 2/3)$. By Sturmian balance, the eight length-$8$ block sums $k_b$ lie in $\{m, m+1\}$ with total excess $K \in \{K_0, K_0 + 1\}$ ($\mathbb{P}(K = K_0 + 1) = \{64\alpha\}$), so the variance of $e_b = 2k_b + 1$ equals $4 \cdot K(8 - K)/56 = K(8 - K)/14$, averaging to $(15 - 3\{64\alpha_3\})/14$, $(16 - \{64\alpha_5\})/14$, and $(15 + \{64\alpha_7\})/14$. For $\mathbb{F}_2[t]$, $\deg((t+1)P + 1) = \deg P + 1 \implies c_t \equiv 0 \implies (1, 1, 0)$. For `IID-Carry(alpha_3)`, $k_b \sim \mathrm{Bin}(8, \alpha_3)$ gives $\mathrm{Var}(2k_b + 1) = 4 \cdot 8\alpha_3(1 - \alpha_3) = 32\alpha_3(1 - \alpha_3)$. Because $|\log_2(1 + d/(qx_t))| < 2^{-250}$, both channels are asymptotically independent of $d$. $\square$

---

### 3.2 Complete 12-Ensemble 512-Bit Bulk Results & Welch $t$-Statistics (`[C]`, `[R]`)

| Ensemble (`N=2,000`) | `A1_NodeJet` | `A2_MonLct` | `A3_BrieLct` | `B1_CuspJet00` | `B2_Nash3Iso` | `B3_StrEVar` | `c_rate` | `#(00)` | `#(111)` | `balV` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`3x+1`** (baseline) | `14.05119` | `0.52354` | `0.91689` | **`0.00000`** | **`0.00000`** | `0.98111` | `0.58471` | **`0`** | **`0`** | **`0`** |
| `3x-1` | `14.06875` | `0.52238` | `0.91672` | **`0.00000`** | **`0.00000`** | `0.97382` | `0.58524` | **`0`** | **`0`** | **`0`** |
| `3x+5` | `14.05094` | `0.52367` | `0.91680` | **`0.00000`** | **`0.00000`** | `0.97779` | `0.58495` | **`0`** | **`0`** | **`0`** |
| `3x-5` | `14.06101` | `0.52322` | `0.91680` | **`0.00000`** | **`0.00000`** | `0.98121` | `0.58470` | **`0`** | **`0`** | **`0`** |
| `3x+7` | `14.06536` | `0.52214` | `0.91700` | **`0.00000`** | **`0.00000`** | `0.97425` | `0.58521` | **`0`** | **`0`** | **`0`** |
| `3x+11` | `14.06199` | `0.52450` | `0.91628` | **`0.00000`** | **`0.00000`** | `0.97607` | `0.58508` | **`0`** | **`0`** | **`0`** |
| `5x+1` | `14.06558` | `0.52322` | `0.91664` | `0.35624` | `0.03419` | `1.10004` | `0.32187` | `44,886` | `0` | `0` |
| `7x+1` | `14.06552` | `0.52355` | `0.91644` | `0.00000` | `0.42196` | `1.11882` | `0.80724` | `0` | `52,323` | `0` |
| `F2[t]` | `14.06675` | `0.52315` | `0.91665` | **`1.00000`** | **`1.00000`** | **`0.00000`** | `0.00000` | `126,000` | `0` | `0` |
| `SyncVM3(0.25)` | `14.24338` | `0.56574` | `0.89567` | `0.60773` | `0.53981` | `9.07771` | `0.25106` | `76,574` | `5,875` | `2,000` |
| `Geom(1/2)` | `14.04283` | `0.52526` | `0.91624` | `0.24987` | `0.24838` | `7.90975` | `0.49916` | `31,484` | `15,303` | `2,000` |
| `IID-Carry(a3)` | `14.07844` | `0.52210` | `0.91678` | `0.17159` | `0.27351` | `7.81189` | `0.58663` | `21,620` | `25,118` | `2,000` |

**Welch $t$-Statistics Relative to `3x+1` (`N = 2,000` Windows / Ensemble `[C]`):**

| Ensemble | `t(A1)` | `t(A2)` | `t(A3)` | `t(B1)` | `t(B2)` | `t(B3)` | $\max |t|$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x-1` | `+0.72` | `-0.76` | `-0.52` | `+0.00` | `+0.00` | `-2.17` | `2.17` |
| `3x+5` | `-0.01` | `+0.08` | `-0.28` | `+0.00` | `+0.00` | `-0.99` | `0.99` |
| `3x-5` | `+0.40` | `-0.21` | `-0.27` | `+0.00` | `+0.00` | `+0.03` | `0.40` |
| `3x+7` | `+0.58` | `-0.91` | `+0.32` | `+0.00` | `+0.00` | `-2.04` | `2.04` |
| `3x+11` | `+0.44` | `+0.63` | `-1.86` | `+0.00` | `+0.00` | `-1.50` | `1.86` |
| `5x+1` | `+0.58` | `-0.21` | `-0.76` | **`+2020.03`** | **`+291.68`** | **`+47.71`** | `2020.03` |
| `7x+1` | `+0.58` | `+0.01` | `-1.39` | `+0.00` | **`+3178.57`** | **`+55.44`** | `3178.57` |
| `F2[t]` | `+0.64` | `-0.26` | `-0.74` | **`+\infty`** | **`+\infty`** | **`-414.55`** | `> 414.55` |
| `SyncVM3(0.25)` | **`+6.69`** | **`+24.50`** | **`-65.49`** | **`+288.95`** | **`+246.70`** | **`+74.91`** | `288.95` |
| `Geom(1/2)` | `-0.34` | `+1.12` | `-1.98` | **`+157.27`** | **`+152.41`** | **`+77.99`** | `157.27` |
| `IID-Carry(a3)` | `+1.11` | `-0.94` | `-0.34` | **`+129.84`** | **`+157.16`** | **`+75.68`** | `157.16` |

**Bulk Diagnosis (`[R]`, `[C]`):** Complete **bulk $d$-blindness** is certified across all six `3x±d` maps ($\max |t_A| = 1.86$, $\max |t_B| = 2.17$; `0` 1024-bit overflows across `1,536,000` steps; `0` `00`-factors, `0` `111`-factors, and `0` Sturmian balance violations across all `12,000` `3x±d` windows), while Channel A isolates sticky valuation memory in `SyncVM3(0.25)` at **`6.69σ–65.49σ`** and Channel B cleanly separates `3x+1` from all six non-`3x±d` controls—including rate-matched `IID-Carry(a3)` at **`+129.84σ` (`B1`), `+157.16σ` (`B2`), and `+75.68σ` (`B3`)**.

---

## 4. Instrument 3 (`inst3_cycle_motivic.c`): Complete `413`-Cycle Primitive Atlas (`[P3]`, `[R]`)

### 4.1 Canonical Census & Structural Lemma (`[P3]`)

> **Lemma `[P3]` (`[P]`).** *Enumerating all primitive positive odd cycles of $T_{q,d}$ ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, |d|) = 1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$), stratified into `StratA` ($x_{\min} < |d|$) and `StratB` ($x_{\min} \ge |d|$):*
> 1. *(`3x-d StratA` emptiness): Every positive cycle of $T_{3,-|d|}$ satisfies $x_{\min} \le (3x_{\min} - |d|)/2^{v_0} \le (3x_{\min} - |d|)/2 \implies x_{\min} \ge |d|$, and primitivity with $L \ge 5$ excludes $x_{\min} = |d| = 1$; hence **`3x-d StratA` is strictly empty (`0` cycles)**.*
> 2. *(Exactness of $\mathcal{G}(L, S)$): Under $\mathrm{Geom}(1/2)^{\otimes L}$, $\mathbb{P}(w_0, \dots, w_{L-1}) = 2^{-\sum w_i} = 2^{-S}$ is uniform across all $\binom{S-1}{L-1}$ positive compositions of $S$ into $L$ parts, so Robert Floyd's $O(L)$ stars-and-bars sampler draws from the exact conditional law $\mathrm{Geom}(1/2)^{\otimes L} \mid (\sum w_i = S)$. $\square$*

**Census Verification (`[C]`):** Exact **`413`** primitive cycles reproduced directly in C11 (`max_L = 167`, `max_S = 393`, `6,017` non-trivial cyclic shifts, `0` step-by-step closure errors, `11` non-empty disjoint strata, `0` `3x-d StratA`, `120` cycles in pooled `3x±d ALL StratB` = `41` in `3x+d StratB` + `79` in `3x-d StratB`).

### 4.2 Eight Strictly Cyclic-Rotation-Invariant Motivic Observables & Self-Audits (`[C]`)

For each cycle word $\mathbf{v} = (v_0, \dots, v_{L-1})$ with $S = \sum v_i$, $\bar{v} = S/L$, $\theta = \lfloor S/L \rfloor$ (an exact $(L, S)$-invariant), $b_i = \mathbf{1}[v_i \le \theta]$, and $m_i = \mathrm{clamp}(v_i - \theta + 1, 0, 4) \in \{0, 1, 2, 3, 4\}$:

1. **`O1_NodeJet`**: Cyclic 2-step $\mathbb{F}_2$-node jet-scheme normalized multiplicity coupling $\frac{1}{L}\sum_{i=0}^{L-1} (m_i + 3)(m_{i+1} + 3)$.
2. **`O2_MonLct`**: Cyclic 2-step monomial Motivic Igusa log-canonical threshold $\frac{1}{L}\sum_{i=0}^{L-1} \operatorname{lct}(\mathbb{A}^2, x^{v_i} y^{v_{i+1}}) = \frac{1}{L}\sum_{i=0}^{L-1} \frac{1}{\max(v_i, v_{i+1})}$.
3. **`O3_BrieLct`**: Cyclic 3-step Brieskorn / cusp log-canonical threshold $\frac{1}{L}\sum_{i=0}^{L-1} \operatorname{lct}_3(b_i, b_{i+1}, b_{i+2}) \in [5/6, 1]$.
4. **`O4_CuspLog`**: Cyclic 2-step cusp jet-scheme $\log_2 |\mathcal{L}_{\min(v_i, 8)}(y^2 - x^3)(\mathbb{F}_2)|$ step gap $\frac{1}{L}\sum_{i=0}^{L-1} |c(v_i) - c(v_{i+1})|$.
5. **`O5_KontJac`**: Global full-cycle 256-bit Kontsevich–Jacobian monodromy $2$-adic order $\frac{\min(v_2(\operatorname{tr}\, M_{\mathrm{cyc}}),\, S/2)}{S}$ for $M_{\mathrm{cyc}} = \prod_{i=0}^{L-1} J(v_i) \bmod 2^{256}$ ($J_{\mathrm{cusp}}(v) = \begin{pmatrix} 0 & 2^v \\ -1 & 0 \end{pmatrix}$ for $v \le \theta$, $J_{\mathrm{blow}}(v) = \begin{pmatrix} 1 & 3 \\ 0 & 2^v \end{pmatrix}$ for $v > \theta$; exact $\det M_{\mathrm{cyc}} = 2^S$, $S/2 \le 196.5 < 256$, strictly shift-invariant by $\operatorname{tr}(AB) = \operatorname{tr}(BA)$ in $\mathbb{Z}/2^{256}\mathbb{Z}$).
6. **`O6_AkStrE`**: Cyclic 2-step $A_k$ crepant stringy $E$-function log-coupling $\frac{1}{L}\sum_{i=0}^{L-1} \log E_{\mathrm{st}}(A_{v_i}; 2) \cdot \log E_{\mathrm{st}}(A_{v_{i+1}}; 2)$ where $E_{\mathrm{st}}(A_v; 2) = 4 + 2v$.
7. **`O7_IgPole`**: Cyclic 3-step Motivic Igusa specialization curvature $\frac{1}{L}\sum_{i=0}^{L-1} |z_{\mathrm{ig}}(v_i) - 2z_{\mathrm{ig}}(v_{i+1}) + z_{\mathrm{ig}}(v_{i+2})|$ for $z_{\mathrm{ig}}(v) = Z_{\mathrm{mot}, x^v y^v}(\mathbb{L}=2, T=1/2) = (2 - 2^{-v})^{-2}$.
8. **`O8_NashExc`**: Global cyclic Nash-fiber discrepancy excursion diameter $\frac{1}{\sqrt{L}}(\max_k D_k - \min_k D_k)$ for $D_k = \sum_{j=0}^{k-1}(v_j - \bar{v})$.

**Self-Audits (`0` Errors `[C]`):**
- **Cyclic-Shift Invariance:** **`0 / 6,017`** shift failures across all `413` cycles and all `8` observables (`48,136` invariance checks, `max_delta = 6.22e-15`).
- **Sorted-Multiset Positive Control (`413` Cycles vs $\mathcal{P}(\mathbf{v})$, `M = 1,000` null draws/cycle):** **`8 / 8` PASS** with every observable strongly arrangement-sensitive (`|Z_sorted| in [19.99, 68.06]` on All 413; `[15.46, 32.53]` on `3x±d ALL StratB`):
  `O1_NodeJet = +48.50`, `O2_MonLct = +61.92`, `O3_BrieLct = -53.91`, `O4_CuspLog = -68.06`, `O5_KontJac = +19.99`, `O6_AkStrE = +46.77`, `O7_IgPole = -55.42`, `O8_NashExc = +51.02`.

### 4.3 Full `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls, `M = 1,000` `[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_NodeJet` | `O2_MonLct` | `O3_BrieLct` | `O4_CuspLog` | `O5_KontJac` | `O6_AkStrE` | `O7_IgPole` | `O8_NashExc` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `+0.41` | `+0.39` | `-0.52` | `-0.25` | `+0.24` | `+0.34` | `-0.38` | `+1.72` |
| `3x+d StratB` (`41`) | `-0.64` | `-0.29` | `+0.29` | `+0.27` | `-0.50` | `-0.67` | `+0.32` | `-1.17` |
| `3x-d StratB` (`79`) | `-0.43` | `-1.04` | `+1.22` | `+0.72` | `-0.89` | `-0.49` | `+0.99` | `-0.17` |
| `5x+d StratA` (`34`) | `+0.46` | `-0.36` | `+0.61` | `+0.42` | `-0.15` | `+0.09` | `-0.13` | `+0.36` |
| `5x+d StratB` (`74`) | `+0.37` | `+1.45` | `-0.35` | `-0.95` | `-0.72` | `+0.54` | `-1.05` | `+1.32` |
| `5x-d StratA` (`10`) | `-0.61` | `-1.09` | `+1.52` | `+0.92` | `-1.63` | `-0.47` | `+1.17` | `-0.65` |
| `5x-d StratB` (`21`) | `+1.53` | `+1.19` | `-1.34` | `-1.30` | `+1.56` | `+1.55` | `-1.35` | `+2.80` |
| `7x+d StratA` (`10`) | `-0.79` | `-0.95` | `+0.97` | `+1.08` | `-1.13` | `-0.54` | `+0.32` | `+0.38` |
| `7x+d StratB` (`6`) | `+1.79` | `+1.10` | `-1.69` | `-1.70` | `+0.37` | `+1.70` | `-0.86` | `+2.16` |
| `7x-d StratA` (`4`) | `+1.72` | `+1.15` | `-1.63` | `-1.64` | `+1.75` | `+1.64` | `-1.03` | `+0.95` |
| `7x-d StratB` (`42`) | `+0.74` | `+1.36` | `-0.21` | `-1.34` | `+0.12` | `+0.77` | `-0.60` | `+0.53` |
| **`3x±d ALL StratB` (`120`)** | **`-0.73`** | **`-1.02`** | **`+1.16`** | **`+0.75`** | **`-1.01`** | **`-0.79`** | **`+1.00`** | **`-0.83`** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_NodeJet` | `O2_MonLct` | `O3_BrieLct` | `O4_CuspLog` | `O5_KontJac` | `O6_AkStrE` | `O7_IgPole` | `O8_NashExc` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `-0.87` | `+0.48` | `-0.64` | `-0.01` | `-0.78` | `-0.63` | `-0.19` | `+2.06` |
| `3x+d StratB` (`41`) | `-2.18` | `+0.56` | `+0.04` | `+0.92` | `+0.10` | `-1.52` | `+0.12` | `+0.29` |
| `3x-d StratB` (`79`) | `-0.12` | `-0.72` | `+1.09` | `+0.23` | `-0.72` | `+0.08` | `+0.92` | `-0.11` |
| `5x+d StratA` (`34`) | `-1.93` | `+1.03` | `+0.10` | `+1.76` | `+0.22` | `-1.85` | `+0.28` | `+1.77` |
| `5x+d StratB` (`74`) | `+1.00` | `+0.12` | `+0.37` | `-1.26` | `-1.55` | `+1.22` | `-0.92` | `-0.22` |
| `5x-d StratA` (`10`) | `-1.92` | `+0.53` | `+0.99` | `+0.84` | `-1.04` | `-1.77` | `+0.96` | `+0.53` |
| `5x-d StratB` (`21`) | `-0.11` | `+0.65` | `-1.26` | `-1.26` | `+0.53` | `+0.55` | `-1.43` | `+1.61` |
| `7x+d StratA` (`10`) | `+0.56` | `-0.17` | `+1.38` | `+0.79` | `-1.36` | `-0.37` | `+0.79` | `+0.12` |
| `7x+d StratB` (`6`) | `+0.73` | `-0.10` | `-1.39` | `-1.07` | `+0.00` | `+0.79` | `-0.54` | `+0.51` |
| `7x-d StratA` (`4`) | `+0.87` | `+0.77` | `-1.56` | `-0.61` | `+0.89` | `+0.43` | `-0.70` | `+0.49` |
| `7x-d StratB` (`42`) | `+1.32` | `+0.01` | `-0.22` | `-2.03` | `+1.45` | `+1.95` | `-2.29` | `-0.89` |
| **`3x±d ALL StratB` (`120`)** | **`-1.38`** | **`-0.26`** | **`+0.91`** | **`+0.73`** | **`-0.52`** | **`-0.82`** | **`+0.81`** | **`+0.08`** |

### 4.4 Bonferroni Exceedance Summary (`[C]`, `[R]`)

| Family | Cells | Exceedances $\ge 3.574$ | Exceedances $\ge 4.026$ | $\max |Z|$ (Stratum / Observable) |
| :--- | ---: | ---: | ---: | :--- |
| Disjoint $\mathcal{P}(\mathbf{v})$ | `88` | **`0`** | **`0`** | `2.80` (`5x-d StratB` / `O8_NashExc`) |
| Disjoint $\mathcal{G}(L, S)$ | `88` | **`0`** | **`0`** | `2.29` (`7x-d StratB` / `O7_IgPole`) |
| **Total Disjoint Matrix** | **`176`** | **`0`** | **`0`** | **`2.80`** |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{P}$) | `8` | **`0`** | **`0`** | **`1.16`** (`O3_BrieLct`) |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{G}$) | `8` | **`0`** | **`0`** | **`1.38`** (`O1_NodeJet`) |

---

## 5. Structural Synthesis & Elimination Verdict (`C501`, Elimination Filter Test `548`)

**Final Verdict: `[R]` ELIMINATED.**

1. **Exact Algebraic–Arithmetic–Carry Firewall (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`):** Motivic Integration, Arc Spaces $\mathcal{L}(X)$, Jet Schemes $\mathcal{L}_m(X)$, Denef–Loeser Motivic Igusa Zeta Functions, Kontsevich Change-of-Variables, Batyrev Stringy $E$-Functions, and Nash arc-component invariants collapse cleanly into the exact three-layer firewall:
   - **$2$-adic local layer (`[P1a]`):** Bijectivity of $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ forces every finite-level node/cusp jet-scheme pushforward multiset and non-commuting Kontsevich–Igusa transfer trace sum ($3^k + 5^k$) to be strictly identical across all odd $(q, d)$ (`25/25` bijections, `992/992` conjugacy checks).
   - **Prime-affine mod-$p$ layer (`[P1b]`):** Multiplicative scaling $\tau_d(x) = dx \pmod p$ enforces exact similarity of both directed and self-adjoint node-fiber-weighted Schreier motivic operators across all $d \not\equiv 0 \pmod p$ (`10/10` primes `3x+1 == 3x-1 == 3x+5`, cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p`).
   - **High-altitude bulk layer (`[P2a]`, `[P2b]`):** Channel A collapses to exact universal $\mathrm{Geom}(1/2)$ laws `(225/16, 3\ln 3 - 4\ln 2, 11/12)` (isolating `SyncVM3(0.25)` at `6.69σ–65.49σ`), while Channel B locks all six `3x±d` maps identically onto the $\alpha_3$-Sturmian manifold (`B1 = 0`, `B2 = 0`, `B3 = 0.977657`; $\max |t_A| = 1.86$, $\max |t_B| = 2.17$; crushing rate-matched `IID-Carry(a3)` at `75.68σ–157.16σ`).
2. **Complete Cycle-Atlas Elimination (`[P3]`, `[R]`):** Across all `413` primitive cycles, `8` genuinely distinct, strictly shift-invariant (`0 / 6,017` failures) and arrangement-sensitive (`8 / 8`, $|Z_{\text{sorted}}| \in [19.99, 68.06]$) motivic-integration observables produce **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` ($\max |Z|_{\mathcal{P}} = 2.80$, $\max |Z|_{\mathcal{G}} = 2.29$; pooled `3x±d ALL StratB`: $\max |Z|_{\mathcal{P}} = 1.16$, $\max |Z|_{\mathcal{G}} = 1.38$).
3. **Why Motivic Integration Cannot Break the Collatz Obstruction (`[H]`):** Motivic integration and arc-space invariants measure local $t$-adic / $p$-adic singularity geometry (jet-scheme growth rates, log-canonical thresholds, motivic Igusa poles, crepant discrepancies, and Nash valuations) at a single non-Archimedean place. On any odd Collatz map $T_{q,d}$, the $2$-adic cylinder measure is universally Haar-uniform (`[P1a]`), the odd prime-affine actions are universally $d$-conjugate (`[P1b]`), and real cycle valuation words carry no finite-word arrangement signature beyond $(L, S)$ (`0 / 176`), leaving the global Archimedean–$2$-adic Diophantine coupling $2^S - 3^L$ completely untouched.

---

## Part II — Continent 502 (`Test 549`): Kuznetsov Trace Formula, Whittaker Models, Kloosterman Spectral Sums, Petersson Orthogonality & Rankin–Selberg $L$-Functions

# Wave 209A-B (`C502`, Elimination Filter Test `549`): Kuznetsov Trace Formula, Whittaker Models, Kloosterman Spectral Sums, Petersson Orthogonality & Rankin–Selberg $L$-Functions Applied to the Collatz Map

> **Verdict:** **`[R]` Eliminated (Clean Structural & Empirical Null across Local, Bulk, and `3x±d` Cycle Regimes; Elementary Mod-3 Congruence Artifact on `7x-d StratB` Proved & Exactly Resolved to `max |Z| = 1.41e-13`)**  
> **Domain (`[0-HIT]` Virgin Continent):** Classical Kloosterman sums $S(m, n; c)$ (Weil bound, Ramanujan reduction, Kloosterman orthogonality, 4th-moment identity, Selberg identity, twisted multiplicativity) and quadratic-character Kloosterman–Salié sums $T(a, b; p)$; the Petersson trace formula across zero-dimensional ($k = 10$) and all five one-dimensional cusp spaces $S_k(\mathrm{SL}_2(\mathbb{Z}))$ ($k \in \{12, 16, 18, 20, 22\}$); the opposite-sign Kuznetsov trace formula on $\mathrm{SL}_2(\mathbb{Z})\backslash\mathbb{H}$ (Eisenstein continuous spectrum vs $K$-Bessel Kloosterman sum) and Kontorovich–Lebedev / Basset transform inversion; the Casselman–Shalika local Whittaker formula for $\mathrm{GL}_2(\mathbb{Q}_p)$ and $\mathrm{GL}_3(\mathbb{Q}_p)$ (Schur polynomials, dominant-cone support, and $\mathrm{GL}_3 \times \mathrm{GL}_3$ Shintani–Cauchy integral); and Rankin–Selberg convolution $L(s, f_k \times f_k)$ (degree-4 Euler product, self-dual functional equation, and exact Petersson norm residue $\operatorname{Res}_{s=1} L(s, f_k \times f_k) = \frac{2^{2k-1}\pi^{k+1}}{(k-1)!}\langle f_k, f_k \rangle$).  
> **Target Map:** Accelerated Syracuse / Collatz family $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ on odd integers, with compressed parity-step lift $U_{q,d}(n) = (qn+d)/2$ ($n$ odd), $n/2$ ($n$ even).  
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy).  
> **Replay Audit:** `6.09 s` end-to-end compile + run (`0` errors, `0` compiler warnings, `0` 512-bit overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.  
> **Epistemic Legend:** `[P]` Proved (complete self-contained proof below); `[C]` Verified by standalone strict-C11 computation (`0` audit errors); `[R]` Refuted / eliminated Collatz obstruction mechanism; `[H]` Open structural observation (not claimed as a Collatz obstruction).

---

## Executive Summary

We test whether the spectral theory of automorphic forms — specifically **Kloosterman & Salié exponential sums, the Petersson trace formula, the Kuznetsov trace formula, the Casselman–Shalika local Whittaker formula for $\mathrm{GL}_2$ and $\mathrm{GL}_3$, and Rankin–Selberg convolution $L$-functions** — produces any structural invariant separating `3x+1` from its cycle-bearing $d$-siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) or distinguishing real primitive integer cycles (`413` cycles across `3x±d`, `5x±d`, `7x±d`) from both the permutation null $\mathcal{P}(\mathbf{v})$ and the geometric composition null $\mathcal{G}(L, S)$.

Across three standalone strict-C11 instruments (`inst1_kuznetsov.c`, `inst2_bulk_kuznetsov.c`, `inst3_cycle_kuznetsov.c`) replayed end-to-end via `replay.sh` under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, and `timeout 12s` per binary (total compile + run time **`6.09 s`**, **`0` errors**, **`0` warnings**, **`0` overflows**):

1. **Exact Kloosterman / Petersson / Kuznetsov / Casselman–Shalika / Rankin–Selberg Engine + Local Rigidity (`inst1_kuznetsov.c`):**
   - `[C]` **Kloosterman & Salié Sums:** Verified the exact Weil bound $|S(m, n; p)| \le 2\sqrt{p}$ across `14` primes $p \in [3, 47]$ (`1,676` checks, $\max |S|/(2\sqrt{p}) = 0.9661$, $\max |\operatorname{Im} S| = 6.55\times 10^{-15}$), full Kloosterman orthogonality (`825` checks, `err = 4.55e-13`), exact 4th moment $\sum_{a \bmod p} S(a,1;p)^4 = 2p^3 - 3p^2 - 3p$ (`14` primes, `err = 5.82e-11`), exact Selberg identity across $c \le 60$ (`8,496` checks, `err = 1.78e-14`), twisted multiplicativity (`1,000` checks, `err = 1.24e-14`), Ramanujan reduction $S(m, 0; c)$ (`767` checks, `err = 7.11e-15`), and exact Kloosterman–Salié evaluation (`588` checks, `err = 8.72e-15`).
   - `[C]` **Petersson Trace Formula:** Verified exact vanishing on $\dim S_{10}(\mathrm{SL}_2(\mathbb{Z})) = 0$ (`residual = 1.11e-15`) and exact Hecke-eigenvalue product recovery $a_k(m) a_k(n)$ across **all five** one-dimensional cusp spaces $k \in \{12, 16, 18, 20, 22\}$ ($\Delta, \Delta E_4, \Delta E_6, \Delta E_4^2, \Delta E_4 E_6$ computed in bit-exact 128-bit integer arithmetic via Jacobi's cube identity) over `50` $(m, n)$ pairs (`max rel err = 4.35e-14`), recovering $\langle \Delta, \Delta \rangle = 1.035362056804 \times 10^{-6}$.
   - `[C]` **Kuznetsov Trace Formula & Kontorovich–Lebedev Transform:** Verified exact Kontorovich–Lebedev / Basset $K_{2ir}$ cosine transform (`9` $(x, \alpha)$ checks, `rel = 1.64e-15`) and directly matched the **opposite-sign Kuznetsov trace formula** on $\mathrm{SL}_2(\mathbb{Z})\backslash\mathbb{H}$ — Eisenstein continuous spectrum vs $K$-Bessel Kloosterman sum using an analytic pole-cancelling Gaussian kernel that suppresses the smallest Maass cusp form ($r_1 \approx 9.5337$) below $10^{-27}$ — across `5` $(m, n)$ pairs `{(1,1),(1,2),(2,2),(1,3),(2,3)}` (`max rel err = 2.91e-09`, `2.00e-10` on `(1,3)`).
   - `[C]` **Casselman–Shalika Local Whittaker Formula ($\mathrm{GL}_2$ & $\mathrm{GL}_3$):** Verified $\mathrm{GL}_2(\mathbb{Q}_p)$ prime-power Hecke identities $s_{(k)}(\alpha_p, \beta_p) = \tau(p^k)/p^{11k/2}$ (`20` checks, `err = 2.08e-16`), local Whittaker $L$-factor Mellin transforms (`err = 4.44e-16`), $\mathrm{GL}_3(\mathbb{Q}_p)$ Weyl character vs Jacobi–Trudi Schur identities (`45` partitions, `err = 7.94e-15`), and the exact $\mathrm{GL}_3 \times \mathrm{GL}_3$ Shintani–Cauchy Rankin–Selberg Whittaker integral (`rel err = 2.60e-16`).
   - `[C]` **Rankin–Selberg Convolution $L(s, f_k \times f_k)$ & Petersson Norm Residue:** Verified local degree-4 Euler factors at $p \in \{2,3,5,7,11\}$ (`rel err = 2.22e-16`), global degree-4 Euler product vs $\zeta(2s)\sum \lambda_\Delta(n)^2 n^{-s}$ at $s = 4, 5$ (`rel err = 5.51e-08` at $N = 140$), self-dual functional equation $y$-invariance across all `5` 1D cusp spaces (`max rel err = 1.64e-12`), and exact agreement between the Rankin–Selberg residue norm $\langle f_k, f_k \rangle_{\mathrm{RS}}$ and the independent Petersson–Kloosterman trace norm $\langle f_k, f_k \rangle_{\mathrm{Pet}}$ across all `5` spaces (`max rel err = 4.05e-15`).
   - `[P][C]` **Theorem `[P1a]` (2-Adic Ruler-Word Kuznetsov / Whittaker Conjugacy):** Proved and exhaustively verified **`25 / 25`** bijections and **`992 / 992`** exact state-level $\mathrm{GL}_2(\mathbb{Q}_2)$ Casselman–Shalika Whittaker, Rankin–Selberg squared Whittaker, and prime-modulus Kloosterman conjugacy checks across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` for $k = 3 \dots 7$ (`max err = 2.84e-14`, `0` errors).
   - `[P][C]` **Theorem `[P1b]` (Prime-Affine Schreier Kloosterman / Petersson Rigidity):** Proved and verified across all `10` primes $p \in [11, 43]$ exact $d$-invariance `3x+1 == 3x-1 == 3x+5` on the Hermitian Petersson–Schreier operator $H_p$, the $d$-covariant Kloosterman–Schreier operator $K_p$, the Bessel spectral trace $\operatorname{Tr}(J_0(H_p))$, and exact modular power traces $\operatorname{Tr}(S_p^k) \bmod p^3$ (`iso_errs = 0`, `max err = 1.78e-14`), exact `10 / 10` separation from `5x+1` and `7x+1`, exact non-Abelian commutator norm $\|[A_0, A_1]\|_F = \sqrt{2p}$, and exact `10 / 10` Abelian collapse (`||[A_0, A_1]||_F = 0`, spectral gap $\le 2.7 \times 10^{-15}$, $\ge 2$ SCCs) for `3x+p`.

2. **High-Altitude 512-Bit Bulk Kuznetsov / Whittaker / Rankin–Selberg Dynamics (`inst2_bulk_kuznetsov.c`):**
   - `[P][C]` **Theorem `[P2]`:** Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 64$, **`0` overflows**, **`0` errors**):
     - All six `3x±d` ensembles obey exact $\alpha_3$-Sturmian carry rigidity (`#(00) = 0`, `#(111) = 0`, `BalV = 0`).
     - Channel A (`A1_Whit_CS`, `A2_RS_Local`, `A3_Kloos_Mod5`) matches exact closed-form `Geom(1/2)` laws — the exact rational numbers $\frac{11}{63} \approx 0.17460$ (from $L_2(3/2, \Delta) = \frac{16}{21}$) and $\frac{707}{1719} \approx 0.41129$ (from $L_2(2, \Delta\times\Delta)/\zeta_2(4) = \frac{640}{573}$), plus $\frac{1223 - 101\sqrt{5}}{7688} \approx 0.12970$ — on `3x+1` ($Z = +0.31, -0.22, -0.11$), while cleanly detecting the phase-modulated positive control `SyncVM3(0.25)` at **$t = -17.30, -17.33, -13.28$** (matching exact `SyncVM3` analytical laws `0.13019, 0.37961, 0.09318` at $Z = -1.18, -0.79, -0.30$).
     - Channel B (`B1_Kloos_Mod3`, `B2_Salie_Mod5`, `B3_Whit_GL3`) verifies exact closed-form Sturmian laws ($B_1 \equiv 0.00000$ exact lock, $\mathbb{E}_{3x\pm d}[B_2] = -\frac{1+\sqrt{5}}{4}(3-4\alpha_3) \approx -0.53407$, $\mathbb{E}_{3x\pm d}[B_3] = -\frac{23}{32}(2\alpha_3-1) + \frac{1265}{4096}(1-\alpha_3) \approx +0.00605$; exact lock, $Z = -0.75, +0.73$), exact $\mathbb{F}_2[t]$ phase lock $(1, 0, 1)$, and decisive separation of `3x+1` from rate-matched `IID-Carry(alpha_3)` at **$t = +160.03$ (`B1`), $+237.49$ (`B2`), $-74.43$ (`B3`)**.
   - `[C][R]` **Bulk $d$-Blindness Certified:** Across all six `3x±d` maps vs `3x+1`, max pairwise $|t|$ is **`1.22`** (Channel A) and **`1.46`** (Channel B).

3. **Complete `413`-Cycle Primitive Atlas (`inst3_cycle_kuznetsov.c`):**
   - `[C]` Exact canonical census reproduced (`413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA`, `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts).
   - `[C]` Self-audits: **`0 / 6,017`** cyclic-shift invariance errors across all `8` observables (`48,136` shift evaluations, `max |delta| = 3.77e-15`); **`8 / 8`** observables massively sensitive on the sorted-multiset positive control (`|Z|` from **`26.58` to `72.64`** across the atlas, and **`14.07` to `37.46`** on pooled `3x±d ALL StratB`).
   - `[R][P]` **Full `176`-Cell Stouffer $Z$ Matrix (`11` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$):**
     - **Target `3x±d`, `5x±d`, `7x+d`, and `7x-d StratA` (`10` strata = `160` cells):** **`0 / 160` hits** at both `|Z| >= 4.026` and `|Z| >= 3.574`. Disjoint `3x±d StratB` has max $|Z| = \mathbf{1.69}$ ($\mathcal{P}$) and $\mathbf{1.97}$ ($\mathcal{G}$).
     - **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; max $|Z| = \mathbf{1.52}$ ($\mathcal{P}$) and $\mathbf{1.08}$ ($\mathcal{G}$).
     - **Permutation Null $\mathcal{P}(\mathbf{v})$ across all `11` strata (`88` cells):** **`0 / 88` hits** at both `|Z| >= 4.026` and `|Z| >= 3.574` (`max |Z| = 3.52`).
     - **Raw `7x-d StratB` (`42` cycles) Exceedances under $\mathcal{G}(L, S)$ (`1 / 176` at `|Z| >= 4.026`; `2 / 176` at `|Z| >= 3.574`):** `O7_RS_GL3` ($Z_{\mathcal{G}} = -4.17$) and `O3_Whit_CS2` ($Z_{\mathcal{G}} = -3.87$).
     - **Complete Proof & Exact Resolution (`[P3b]`, Self-Audit 3):** Exactly `35 / 42` cycles in `7x-d StratB` have $L = 5, S = 14$ with $3 \mid (7^5 - 2^{14})/|d|$ ($423 = 9 \cdot 47$, $d \in \{-3, -47, -141\}$). Reducing the Böhm–Sontacchi cycle sum mod $3$ forces `35 / 35` (`100%`) of these cycles into the unique parity pattern `OOEEE` (versus `0 / 2` for the $d = -9$ control), and these `35` real primitive cycles form an **exact bijection** with all `35` mod-3 admissible necklaces of $(L = 5, S = 14)$. Conditioning $\mathcal{P}(\mathbf{v})$ on exact mod-3 admissibility collapses all `8` observables identically to **`max |Z| = 1.41e-13`** (`0.00`). Because $3 \nmid (3^L - 2^S)$ identically for all $L, S \ge 1$, no analogous lock can occur for `3x±d`.

**Conclusion `[R]`:** Kuznetsov trace-formula, Kloosterman/Salié, Petersson orthogonality, Casselman–Shalika Whittaker, and Rankin–Selberg convolution invariants collapse completely into the algebraic–arithmetic–carry firewall (Channel A $2$-adic valuation uniformity + Channel B Sturmian $\alpha_3$-carry rigidity + finite-word cycle permutation/composition null) and yield zero obstruction separating `3x+1` from cycle-bearing siblings or primitive `3x±d` cycles from randomized nulls.

---

## Section 1: Proved Theorems & Self-Contained Proofs

### Theorem `[P1a]` (Exact $2$-Adic Ruler-Word Kuznetsov / Whittaker Conjugacy)
**Statement `[P]`:** For every integer $k \ge 1$ and every pair of odd integers $(q, d)$, the $k$-step parity-vector map $Q_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ given by $Q_{q,d}^{(k)}(n) = (U_{q,d}^0(n)\bmod 2, \dots, U_{q,d}^{k-1}(n)\bmod 2)$ is a bijection, and the truncated $2$-adic valuation multiset $\{\min(k, v_2(qx+d)) : x \in (\mathbb{Z}/2^{k+1}\mathbb{Z})^\times\}$ equals the canonical ruler multiset $\{\min(k, v_2(2j)) : 1 \le j \le 2^k\}$. Hence for any odd pairs $(q, d)$ and $(q', d')$, the permutation $\Psi = (Q_{q',d'}^{(k)})^{-1} \circ Q_{q,d}^{(k)} \in S_{2^k}$ exactly intertwines every $k$-step $\mathrm{GL}_2(\mathbb{Q}_2)$ Casselman–Shalika Whittaker value $W_2^\Delta(\operatorname{diag}(2^{w(\mathbf{b})}, 1))$, Rankin–Selberg squared Whittaker weight $(W_2^\Delta)^2$, and prime-modulus Kloosterman functional $S(1 + w(\mathbf{b}), 1 + r_1(\mathbf{b}); 23)$ across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`.

**Proof `[P]`:** Induct on $k \ge 1$. For $k = 1$, $Q_{q,d}^{(1)}(n) = n \bmod 2$ is bijective on $\mathbb{Z}/2\mathbb{Z}$. Assuming $Q_{q,d}^{(k-1)}$ is bijective on $\mathbb{Z}/2^{k-1}\mathbb{Z}$, let $n' = n + 2^{k-1} \pmod{2^k}$. By induction on $0 \le j \le k-1$, $U_{q,d}^j(n') - U_{q,d}^j(n) \equiv q^{m_j} 2^{k-1-j} \pmod{2^{k-j}}$, where $m_j$ is the number of odd steps before index $j$. Since $q$ is odd, $q^{m_{k-1}} \equiv 1 \pmod 2$, so $n$ and $n'$ agree on parity bits $0, \dots, k-2$ and differ on bit $k-1$. Thus $Q_{q,d}^{(k)}$ is injective on a set of cardinality $2^k$, hence bijective. Moreover, $x \mapsto qx + d$ is an affine bijection from odd residues mod $2^{k+1}$ to even residues mod $2^{k+1}$, preserving the truncated $2$-adic ruler multiset. Because $Q_{q',d'}^{(k)} \circ \Psi = Q_{q,d}^{(k)}$, every Whittaker, Rankin–Selberg, or Kloosterman functional of the $k$-step parity word pulls back identically along $\Psi$. $\square$

---

### Theorem `[P1b]` (Prime-Affine Schreier Kloosterman / Petersson Rigidity & Abelian Collapse)
**Statement `[P]`:** Let $p \ge 11$ be prime, $2^{-1} \in \mathbb{F}_p^\times$, and let $\Gamma_p^\to(q, d)$ be the directed $2$-regular Schreier graph on $\mathbb{F}_p$ generated by $\sigma_0(x) = 2^{-1}x$ and $\sigma_1^{(q,d)}(x) = 2^{-1}(qx+d)$ with permutation matrices $A_0, A_1 \in \mathrm{GL}_p(\mathbb{R})$. Define the weighted modular operator $S_p(q, d) = (p+1)A_0 + (p-1)A_1$, the Hermitian Petersson–Schreier operator $H_p(q, d) = A_0 + A_1 + A_0^T + A_1^T + \frac{1}{2}(A_0^2 A_1 + (A_0^2 A_1)^T)$ with Bessel spectral trace $\operatorname{Tr}(J_0(H_p)) = \sum_{j=1}^p J_0(\lambda_j)$, and the $d$-covariant Hermitian Kloosterman–Schreier operator $K_p(q, d) = D_K^{(d)}(A_0 + A_1) + (A_0^T + A_1^T) D_K^{(d)}$ where $D_K^{(d)} = \operatorname{diag}(S(x d^{-1}, 1; p)/\sqrt{p})$ for $p \nmid d$.
1. **Exact $d$-Invariance ($p \nmid d$):** For every $d \in \mathbb{F}_p^\times$, dilation $\phi_d(x) = dx \pmod p$ is an exact directed Schreier isomorphism $\Gamma_p^\to(q, 1) \xrightarrow{\sim} \Gamma_p^\to(q, d)$ satisfying $P_{\phi_d} D_K^{(1)} P_{\phi_d}^{-1} = D_K^{(d)}$. Consequently, $\mathrm{Spec}(H_p)$, $\mathrm{Spec}(K_p)$, $\operatorname{Tr}(J_0(H_p))$, $\|[A_0, A_1]\|_F$, and all modular traces $\operatorname{Tr}(S_p^k) \bmod p^3$ coincide identically across `3x+1 == 3x-1 == 3x+5`.
2. **Exact Non-Abelian Commutator Norm ($p \nmid d, p \nmid q$):** $\|[A_0, A_1]\|_F = \sqrt{2p}$ identically.
3. **Abelian Collapse ($p \mid d$):** For `3x+p` ($d \equiv 0 \pmod p$), $\sigma_0$ and $\sigma_1^{(3,0)}$ commute on $\mathbb{F}_p$, $[A_0, A_1] = 0$, $0 \in \mathbb{F}_p$ decouples as an isolated fixed SCC ($\ge 2$ SCCs), and the spectral gap $\lambda_1(H_p) - \lambda_2(H_p)$ vanishes identically.

**Proof `[P]`:**
1. For $d \in \mathbb{F}_p^\times$, $\phi_d(\sigma_0(x)) = d(2^{-1}x) = \sigma_0(\phi_d(x))$, $\phi_d(\sigma_1^{(q,1)}(x)) = 2^{-1}(q(dx) + d) = \sigma_1^{(q,d)}(\phi_d(x))$, and $(D_K^{(d)})_{\phi_d(x), \phi_d(x)} = S((dx)d^{-1}, 1; p)/\sqrt{p} = S(x, 1; p)/\sqrt{p} = (D_K^{(1)})_{x, x}$. Hence $P_{\phi_d}$ simultaneously conjugates $A_0, A_1^{(q,1)}, D_K^{(1)}$ onto $A_0, A_1^{(q,d)}, D_K^{(d)}$, preserving $S_p, H_p, K_p$, their full spectra, and all traces.
2. $(\sigma_0 \circ \sigma_1)(x) - (\sigma_1 \circ \sigma_0)(x) = 4^{-1}(qx+d) - 4^{-1}(qx+2d) = -4^{-1}d \not\equiv 0 \pmod p$, so every column of $A_0 A_1 - A_1 A_0$ has one $+1$ and one $-1$ in distinct rows, giving $\|[A_0, A_1]\|_F = \sqrt{2p}$.
3. When $d \equiv 0 \pmod p$, $\sigma_0(x) = 2^{-1}x$ and $\sigma_1(x) = (q\cdot 2^{-1})x$ commute and fix $0$, yielding $[A_0, A_1] = 0$, at least two SCCs ($\{0\}$ and $\mathbb{F}_p^\times$), and $e_0$ as a second linearly independent eigenvector of $H_p$ at maximal eigenvalue $\lambda = 5$ alongside $\mathbf{1}$, forcing $\lambda_1 - \lambda_2 = 0$. $\square$

---

### Theorem `[P2]` (High-Altitude 512-Bit Bulk Closed-Form Whittaker, Rankin–Selberg & Kloosterman–Salié Laws and $d$-Blindness)
**Statement `[P]`:** Let $x_0$ be a Benford-stationary odd integer at initial altitude $2^B$ ($B = 320$) with $\theta_0 = \log_2(x_0) \bmod 1 \sim \mathrm{Unif}[0,1)$ and Haar-uniform lower bits, evolving for $W = 64$ steps with $x_{\min} \ge 2^{B_{\min}}$, valuations $v_t = v_2(qx_t+d)$, $b_t = \mathbf{1}[v_t = 1]$, and MSB carries $c_t = \lfloor \log_2(qx_t+d)\rfloor - \lfloor\log_2 x_t\rfloor - \lfloor\log_2 q\rfloor \in \{0,1\}$. Let $\alpha_q = \log_2 q - \lfloor\log_2 q\rfloor$, $\delta_1 = \frac{1}{32}\cos(2\pi\alpha_3) \approx -0.02689812$, and $\lambda_\Delta(2) = \tau(2)/2^{11/2} = -\frac{3}{4\sqrt{2}}$.
1. **Channel A Exact Closed-Form Valuation Laws:** For any adjacent-pair kernel $f(v_t, v_{t+1})$, $\mathbb{E}_{\mathrm{SyncVM3}(0.25)}[f] = \mathbb{E}_{\mathrm{Geom}(1/2)}[f] + \delta_1\big(f(1,1) - \mathbb{E}[f(1,1+G)] - \mathbb{E}[f(1+G,1)] + \mathbb{E}[f(1+G_1, 1+G_2)]\big)$ with $G, G_1, G_2 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$. Specifically:
   - **`A1_Whit_CS`** ($f = W_2^\Delta(\operatorname{diag}(2^{|v_t - v_{t+1}|}, 1)) = 2^{-|v_t - v_{t+1}|/2} s_{(|v_t - v_{t+1}|)}(\alpha_2, \beta_2)$): via the local Casselman–Shalika $L$-factor $L_2(\frac{3}{2}, \Delta) = \frac{1}{1 - \lambda_\Delta(2)2^{-3/2} + 2^{-3}} = \frac{16}{21}$,
     $$\mathbb{E}_{\mathrm{Geom}}[A_1] = \frac{11}{63} \approx 0.17460, \qquad \mathbb{E}_{\mathrm{Sync}}[A_1] = \frac{11}{63} + \frac{104}{63}\delta_1 \approx 0.13019.$$
   - **`A2_RS_Local`** ($f = (W_2^\Delta(\operatorname{diag}(2^{|v_t - v_{t+1}|}, 1)))^2$): via the local degree-4 Rankin–Selberg Euler factor $L_2(2, \Delta \times \Delta)/\zeta_2(4) = \frac{1 + 1/4}{(1-1/4)(1 - (\lambda_\Delta(2)^2 - 2)/4 + 1/16)} = \frac{640}{573}$,
     $$\mathbb{E}_{\mathrm{Geom}}[A_2] = \frac{707}{1719} \approx 0.41129, \qquad \mathbb{E}_{\mathrm{Sync}}[A_2] = \frac{707}{1719} + \frac{2024}{1719}\delta_1 \approx 0.37961.$$
   - **`A3_Kloos_Mod5`** ($f = \frac{1}{4} S(v_t - 1, v_{t+1} - 1; 5)$): via exact geometric-series evaluation over $(\mathbb{Z}/5\mathbb{Z})^\times$,
     $$\mathbb{E}_{\mathrm{Geom}}[A_3] = \frac{1223 - 101\sqrt{5}}{7688} \approx 0.12970, \qquad \mathbb{E}_{\mathrm{Sync}}[A_3] = \mathbb{E}_{\mathrm{Geom}}[A_3] + \delta_1\!\left(\frac{44}{31} + \frac{107 - 101\sqrt{5}}{1922}\right) \approx 0.09318.$$
2. **Channel B Exact Sturmian Carry Laws:** Outside an initial phase set of measure $O(W^2 |d| 2^{-B_{\min}}) \ll 10^{-50}$, $(c_0, \dots, c_{W-1})$ equals the exact $\alpha_q$-Sturmian rotation word $c_t = \mathbf{1}[\theta_t \ge 1 - \alpha_q]$. For `3x±d` ($\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$), `00` and `111` are strictly forbidden and every subword obeys Sturmian balance, yielding exact closed forms:
   - **`B1_Kloos_Mod3`** ($\frac{1}{3}(S(c_t + c_{t+1}, c_{t+2}; 3) + 1) = \mathbf{1}[c_t+c_{t+1}+c_{t+2}\equiv 0 \pmod 3]$): $B_1 \equiv 0.00000$ exact lock on all `3x±d` and `SyncVM3(0.25)`; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_1] = (1-\alpha_3)^3 + \alpha_3^3 \approx 0.27166$; $B_1 \equiv 1.00000$ exact lock on $\mathbb{F}_2[t]$.
   - **`B2_Salie_Mod5`** ($\frac{1}{2\sqrt{5}} T(c_t+c_{t+1}, c_{t+1}+c_{t+2}; 5)$): $\mathbb{E}_{3x\pm d}[B_2] = -\frac{1+\sqrt{5}}{4}(3 - 4\alpha_3) \approx -0.53407$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_2] = \alpha_3(1-\alpha_3)^2 - \frac{1+\sqrt{5}}{4}\alpha_3(1-\alpha_3) - \frac{\sqrt{5}-1}{4}\alpha_3^3 \approx -0.15750$; $B_2 \equiv 0.00000$ exact lock on $\mathbb{F}_2[t]$.
   - **`B3_Whit_GL3`** ($W_2^{\operatorname{Sym}^2\Delta}(\operatorname{diag}(2^{c_t+c_{t+2}}, 2^{c_{t+1}}, 1))$, supported on the dominant cone $c_t + c_{t+2} \ge c_{t+1}$): $\mathbb{E}_{3x\pm d}[B_3] = -\frac{23}{32}(2\alpha_3 - 1) + \frac{1265}{4096}(1 - \alpha_3) \approx +0.00605$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_3] = (1-\alpha_3)^3 - \frac{23}{32}\alpha_3(1-\alpha_3) + \frac{1265}{4096}\alpha_3^2(1-\alpha_3) - \frac{495}{4096}\alpha_3^3 \approx -0.08334$; $B_3 \equiv +1.00000$ exact lock on $\mathbb{F}_2[t]$.
3. **Exponentially Sharp Bulk $d$-Blindness:** The total-variation distance between the joint laws of $(v_0, \dots, v_{W-1}, c_0, \dots, c_{W-1})$ for any two odd offsets $d_1, d_2$ at fixed $q = 3$ is $O(W^2(|d_1|+|d_2|)2^{-B_{\min}}) \ll 10^{-50}$.

**Proof `[P]`:**
1. Under `SyncVM3(0.25)`, $P(b_t = 1 \mid \theta_t) = \frac{1}{2} + \frac{1}{4}\cos(2\pi\theta_t)$ and $v_t \mid (b_t = 0) = 1 + G_t$ independently of $\theta_t$, yielding $\mathbb{E}[b_t] = \frac{1}{2}$ and $\operatorname{Cov}(b_t, b_{t+1}) = \frac{1}{16}\int_0^1 \cos(2\pi\theta)\cos(2\pi(\theta+\alpha_3))\,d\theta = \frac{1}{32}\cos(2\pi\alpha_3) = \delta_1$. Conditioning on $(b_t, b_{t+1}) \in \{0,1\}^2$ gives the general identity. For $A_1$, since $|V_1 - V_2|$ has $P(0) = \frac{1}{3}$ and $P(k) = \frac{2}{3}2^{-k}$ ($k \ge 1$), $\sum_{k=0}^\infty 2^{-k} W_2^\Delta(\operatorname{diag}(2^k, 1)) = \sum_{k=0}^\infty s_{(k)}(\alpha_2, \beta_2) 2^{-3k/2} = (1 - \lambda_\Delta(2)2^{-3/2} + 2^{-3})^{-1} = (1 + \frac{3}{16} + \frac{1}{8})^{-1} = \frac{16}{21}$. Thus $\mathbb{E}[W_2^\Delta(\operatorname{diag}(2^G, 1))] = \frac{16}{21} - 1 = -\frac{5}{21}$, giving $\mathbb{E}_{\mathrm{Geom}}[A_1] = \frac{1}{3} + \frac{2}{3}(-\frac{5}{21}) = \frac{11}{63}$ and $\Delta_{A_1} = 1 - 2(-\frac{5}{21}) + \frac{11}{63} = \frac{104}{63}$. For $A_2$, by the local Rankin–Selberg Cauchy identity $\sum_{k=0}^\infty s_{(k)}(\alpha_2, \beta_2)^2 t^k = \frac{1+t}{(1-t)(1 - (\lambda_\Delta(2)^2-2)t + t^2)}$ evaluated at $t = \frac{1}{4}$ with $\lambda_\Delta(2)^2 = \frac{9}{32}$, we get $\frac{5/3}{1 + 55/128 + 8/128} = \frac{640}{573}$, hence $\mathbb{E}[(W_2^\Delta)^2(G)] = \frac{67}{573}$, $\mathbb{E}_{\mathrm{Geom}}[A_2] = \frac{1}{3} + \frac{2}{3}\cdot\frac{67}{573} = \frac{707}{1719}$, and $\Delta_{A_2} = 2(1 - \frac{707}{1719}) = \frac{2024}{1719}$. For $A_3$, letting $\omega = e^{2\pi i/5}$, $\sum_{k=0}^\infty 2^{-k-1}\omega^{kx} = (2-\omega^x)^{-1}$ and $\sum_{k=1}^\infty 2^{-k}\omega^{kx} = \omega^x(2-\omega^x)^{-1}$ with $|2-\omega|^2 = 6-\sqrt{5}$, $|2-\omega^2|^2 = 6+\sqrt{5}$, $(6-\sqrt{5})(6+\sqrt{5}) = 31$ yields $\mathbb{E}_{\mathrm{Geom}}[A_3] = \frac{1}{4}\sum_{x=1}^4 (2-\omega^x)^{-1}(2-\omega^{\bar x})^{-1} = \frac{1223 - 101\sqrt{5}}{7688}$, $\mathbb{E}[f_3(1,1+G)] = -\frac{13}{62}$, and $\mathbb{E}[f_3(1+G_1,1+G_2)] = \frac{107 - 101\sqrt{5}}{1922}$.
2. For $\theta_{t+1} \equiv \theta_t + \alpha_3 + O(|d|2^{-B_{\min}}) \pmod 1$, the length-3 Sturmian partition for $\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$ has $P(010) = 2-3\alpha_3$, $P(011) = P(110) = 2\alpha_3-1$, $P(101) = 1-\alpha_3$, and $P(000) = P(001) = P(100) = P(111) = 0$. Substituting the exact table values of $S(\cdot; 3)$, $T(\cdot; 5)/(2\sqrt{5})$, and $W_2^{\operatorname{Sym}^2\Delta}$ (where $e_1 = e_2 = \lambda_\Delta(2)^2 - 1 = -\frac{23}{32}$, $e_3 = 1$, giving $W_2(0,0,0) = 1$, $W_2(1,0,0) = W_2(1,1,0) = -\frac{23}{64}$, $W_2(0,1,0) = 0$, $W_2(2,0,0) = \frac{1265}{4096}$, $W_2(2,1,0) = -\frac{495}{4096}$) gives all three closed forms. Over $\mathbb{F}_2[t]$, $\deg((t+1)P(t)+1) = \deg(P)+1$ forces $c_t \equiv 0$, locking $(B_1, B_2, B_3) \equiv (1, 0, 1)$.
3. By `[P1a]`, $(v_0, \dots, v_{W-1})$ is exact i.i.d. $\mathrm{Geom}(1/2)$ independent of odd $d$ whenever $\sum v_t < 268$, and coupling $\theta_0$ couples $(c_t)$ outside boundary strips of total measure $O(W^2(|d_1|+|d_2|)2^{-B_{\min}})$. $\square$

---

### Theorem `[P3a]` (Cycle Atlas Stratum Rigidity, Cyclic-Shift Invariance & Single-Necklace Degeneracy)
**Statement `[P]`:**
1. **Strict Emptiness of `3x-d StratA` ($L \ge 2$):** No primitive odd cycle of $T_{3,-|d|}$ ($|d| \ge 1$ odd, $3 \nmid d$) of length $L \ge 2$ satisfies $x_{\min} \le |d|$.
2. **Exact Cyclic-Rotation Invariance & Single-Necklace Degeneracy:** All `8` Kuznetsov / Kloosterman / Salié / Petersson / Whittaker cycle observables $O_1, \dots, O_8$ are strictly invariant under $\mathbb{Z}/L\mathbb{Z}$. Any cyclic-invariant functional has zero variance under $\mathcal{P}(\mathbf{v})$ whenever $\mathbf{v}$ has mode multiplicity $\ge L-1$, and zero variance under $\mathcal{G}(L, S)$ whenever $S \le L + 1$.

**Proof `[P]`:**
1. If $x_0 = x_{\min} \le |d|$ in a positive odd cycle of $T_{3,-|d|}$, then $x_1 = (3x_0 - |d|)/2^{v_0} \le (3x_0 - x_0)/2 = x_0 = x_{\min}$, forcing $x_1 = x_0$, $v_0 = 1$, $x_0 = |d|$, contradicting $L \ge 2$.
2. $O_2, \dots, O_7$ are uniform cyclic averages over $\mathbb{Z}/L\mathbb{Z}$ of shift-equivariant local jets. $O_1 = \log(2 + (\operatorname{tr}\prod_{i=0}^{L-1} M_i)^2)$ is invariant by trace cyclicity $\operatorname{tr}(AB) = \operatorname{tr}(BA)$. For $O_8$, cyclically shifting $\mathbf{v}$ conjugates the cyclic tridiagonal SPD Kuznetsov–Whittaker Laplacian $L_{\mathrm{Kuz}}(\mathbf{v})$ by the shift permutation matrix $P^r$, leaving $\frac{1}{L}\log\det L_{\mathrm{Kuz}}(\mathbf{v})$ strictly invariant. Single-necklace multisets and $S = L+1$ compositions yield only cyclic shifts, forcing zero null variance. $\square$

---

### Theorem `[P3b]` (Exact Elementary Mod-3 Böhm–Sontacchi Bijection on `7x-d StratB` and Non-Transferability to `3x±d`)
**Statement `[P]`:**
1. Let $\mathbf{v} = (v_0, v_1, v_2, v_3, v_4) \in \mathbb{Z}_{\ge 1}^5$ be the valuation word of any primitive positive integer cycle of $T_{7,-|d|}$ with $L = 5$, $S = 14$ ($7^5 - 2^{14} = 423 = 3^2 \cdot 47$), and $3 \mid (423 / |d|)$ (i.e., $d \in \{-3, -47, -141\}$). Then $\mathbf{v}$ MUST have parity pattern `OOEEE` up to cyclic shift (`35 / 35` cycles). Moreover, the union of these `35` real primitive cycles across $d \in \{-3, -47, -141\}$ is in **exact bijection** with all `35` mod-3 admissible cyclic necklaces of $(L = 5, S = 14)$ (partitioned by $|d| = 423 / \gcd(423, C(\mathbf{v}))$). Consequently, for **every** cyclic-shift-invariant observable $O$, the exact mod-3 conditioned Stouffer $Z$ over these `35` cycles vanishes identically ($Z \equiv 0$).
2. No analogous mod-3 congruence lock can exist for any `3x±d` cycle of any length $L \ge 1$ and sum $S \ge 1$.

**Proof `[P]`:**
1. By the exact Böhm–Sontacchi cycle identity, $x_0 = \frac{|d|}{423} C(\mathbf{v})$ where $C(\mathbf{v}) = \sum_{j=0}^4 7^{4-j} 2^{A_j}$ ($A_0 = 0, A_j = \sum_{r<j} v_r$). Since $x_0 \in \mathbb{Z}$ and $3 \mid (423/|d|)$, we must have $C(\mathbf{v}) \equiv 0 \pmod 3$. Reducing mod $3$ ($7 \equiv 1, 2 \equiv -1 \pmod 3$) gives $C(\mathbf{v}) \equiv \sum_{j=0}^4 (-1)^{A_j} \equiv 0 \pmod 3$, which holds iff four signs match and one opposes — uniquely forcing two adjacent odd entries (`OOEEE` up to cyclic shift). Conversely, every mod-3 admissible primitive necklace of $(5, 14)$ has $3 \mid C(\mathbf{v})$ and $423/\gcd(423, C(\mathbf{v})) \in \{3, 47, 141\}$, realizing a unique primitive cycle in `7x-d StratB` with $d \in \{-3, -47, -141\}$. Because each multiset's entire mod-3 admissible necklace orbit appears once with equal weight, $\sum_{\mathbf{v} \in \text{orbit}}(O(\mathbf{v}) - \mu_{\mathrm{mod}\,3})/\sigma_{\mathrm{mod}\,3} \equiv 0$ identically.
2. For any `3x±d` cycle, $3^L - 2^S \equiv -2^S \equiv \pm 1 \not\equiv 0 \pmod 3$ for all $L, S \ge 1$, so $3 \nmid (3^L - 2^S)$ identically. $\square$

---

## Section 2: Instrument 1 — Exact Kloosterman, Petersson, Kuznetsov, Casselman–Shalika & Rankin–Selberg Engine (`inst1_kuznetsov.c`)

### 2.1 Classical Automorphic Spectral & Trace-Formula Verification Table (`[C]`, `0` audit errors)

| Structure / Theorem Verified | Exact Invariants Checked | Residual / Error | Audit Verdict |
| :--- | :--- | :--- | :--- |
| **Kloosterman & Kloosterman–Salié Sums** | Weil bound $|S(m,n;p)| \le 2\sqrt{p}$ (`14` primes $p \in [3, 47]$, `1,676` checks, $\max |S|/(2\sqrt{p}) = 0.9661$); orthogonality (`825` checks); exact 4th moment $2p^3-3p^2-3p$ (`14` primes); Selberg identity ($c \le 60$, `8,496` checks); twisted multiplicativity (`1,000` checks); Ramanujan reduction (`767` checks); exact Salié evaluation $T(a,b;p) = 2\varepsilon_p\sqrt{p}(\frac{a}{p})\cos(\frac{4\pi c}{p})$ (`588` checks) | $\max |\operatorname{Im}| = 6.55\text{e-}15$; Ortho `4.55e-13`; Mom4 `5.82e-11`; Selberg `1.78e-14`; Mult `1.24e-14`; Ram `7.11e-15`; Salié `8.72e-15` | `[PASS]` |
| **Petersson Trace Formula** | Exact vanishing for $\dim S_{10}(\mathrm{SL}_2(\mathbb{Z})) = 0$; exact Hecke product recovery $a_k(m)a_k(n)$ across all `5` one-dimensional cusp spaces $k \in \{12, 16, 18, 20, 22\}$ (`50` $(m,n)$ pairs) from $\delta_{m,n} + 2\pi(-1)^{k/2}\sum \frac{S(m,n;c)}{c} J_{k-1}(4\pi\sqrt{mn}/c)$; recovers $\langle \Delta, \Delta \rangle = 1.035362056804 \times 10^{-6}$ | $\dim S_{10} = 0$: `1.11e-15`; 5$\times$1D Hecke max rel err `4.35e-14` | `[PASS]` |
| **Kuznetsov Trace Formula & Kontorovich–Lebedev** | Kontorovich–Lebedev / Basset exact $K_{2ir}$ cosine transform (`9` $(x, \alpha)$ checks); exact opposite-sign Kuznetsov trace formula on $\mathrm{SL}_2(\mathbb{Z})\backslash\mathbb{H}$ matching Eisenstein continuous spectrum directly against $K$-Bessel Kloosterman sum across `5` $(m,n)$ pairs `{(1,1),(1,2),(2,2),(1,3),(2,3)}` | KL–Basset rel `1.64e-15`; Opp-sign Kuznetsov max rel `2.91e-09` (`2.00e-10` on `(1,3)`) | `[PASS]` |
| **Casselman–Shalika Local Whittaker ($\mathrm{GL}_2$ & $\mathrm{GL}_3$)** | $\mathrm{GL}_2(\mathbb{Q}_p)$ exact prime-power Hecke match $s_{(k)}(\alpha_p,\beta_p) = \tau(p^k)/p^{11k/2}$ (`20` checks, $p \in \{2,3,5,7,11\}$) & local $L$-factor Mellin transform; $\mathrm{GL}_3(\mathbb{Q}_p)$ Weyl character vs Jacobi–Trudi (`45` partitions) & exact $\mathrm{GL}_3 \times \mathrm{GL}_3$ Shintani–Cauchy Rankin–Selberg Whittaker integral | $\mathrm{GL}_2$ Hecke `2.08e-16`; $L$-fac `4.44e-16`; $\mathrm{GL}_3$ Weyl `7.94e-15`; $\mathrm{GL}_3\times\mathrm{GL}_3$ RS `2.60e-16` | `[PASS]` |
| **Rankin–Selberg Convolution $L(s, f_k \times f_k)$** | Local degree-4 Euler factors ($p \in \{2,3,5,7,11\}$); global degree-4 Euler product vs $\zeta(2s)\sum \lambda_\Delta(n)^2 n^{-s}$ ($s = 4, 5$, $N = 140$); exact self-dual functional equation $y$-invariance ($y = 1.5$ vs $2.0$) & exact Petersson norm residue match $\langle f_k, f_k \rangle_{\mathrm{RS}} = \langle f_k, f_k \rangle_{\mathrm{Pet}}$ across all `5` 1D spaces $k \in \{12,16,18,20,22\}$ | Local deg-4 `2.22e-16`; Global `5.51e-08`; FE $y$-inv `1.64e-12`; Petersson residue match `4.05e-15` | `[PASS]` |

### 2.2 Direct Opposite-Sign Kuznetsov Trace Formula Verification (`[C]`)

With the analytic pole-cancelling test function $h(r) = (r^2 + \frac{1}{4})(r^2 + \frac{9}{4})(r^2 + \frac{25}{4})(r^2 + \frac{49}{4}) e^{-r^2 / 1.65^2}$ (which suppresses the smallest $\mathrm{SL}_2(\mathbb{Z})$ Maass cusp eigenvalue $r_1 \approx 9.5337$ below $10^{-27}$ and ensures $O(c^{-9.5})$ Kloosterman convergence):

| $(m, n)$ | Spectral Side (Eisenstein Continuous Spectrum) | Geometric Side ($K$-Bessel Kloosterman Sum) | Ratio $\mathrm{Spec}/\mathrm{Geom}$ | Relative Error |
| :-: | :-: | :-: | :-: | :-: |
| `(1, 1)` | `+2.9408405988e+03` | `+2.9408405981e+03` | `1.0000000003` | `2.50e-10` |
| `(1, 2)` | `-3.2347381892e+02` | `-3.2347381798e+02` | `1.0000000029` | `2.91e-09` |
| `(2, 2)` | `+2.7957070651e+03` | `+2.7957070640e+03` | `1.0000000004` | `3.92e-10` |
| `(1, 3)` | `-3.2599295996e+03` | `-3.2599295990e+03` | `1.0000000002` | `2.00e-10` |
| `(2, 3)` | `+1.8848078526e+03` | `+1.8848078514e+03` | `1.0000000006` | `6.31e-10` |

### 2.3 Local Collatz Rigidity Audits (`[C]`, `0` errors)
- **$2$-Adic Ruler-Word Kuznetsov / Whittaker Conjugacy (`[P1a]`):** Across $k \in \{3, 4, 5, 6, 7\}$ and all five maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, **`25 / 25`** bijections, identical truncated $2$-adic ruler multisets, and **`992 / 992`** exact state-level conjugacy checks pass with `max err = 2.84e-14` (`0` errors; at $k = 7$: $\sum W_2^\Delta = 0.671439$, $\sum (W_2^\Delta)^2 = 9.174123$, $\sum S(1+w, 1+r_1; 23) = -43.171609$ identically across all five maps).
- **Prime-Affine Schreier Kloosterman / Petersson Rigidity (`[P1b]`, `10` primes $p \in [11, 43]$):**

| $p$ | `3x+1==3x-1==3x+5` Max Err | $\|[A_0,A_1]\|_F = \sqrt{2p}$ | Gap (`3x+1`) | Gap (`5x+1`) | Gap (`7x+1`) | $\operatorname{Tr}(J_0(H_p))$ (`3x+1`) | Abelian `3x+p` ($\|[A_0,A_1]\|_F$, Gap, SCCs) |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 11 | `2.22e-15` | 4.6904 | 1.6530 | 1.8520 | 1.5203 | +2.7357 | `0.0e+00`, `0.0e+00`, `2` |
| 13 | `7.99e-15` | 5.0990 | 1.6295 | 1.0804 | 1.4412 | +4.0340 | `0.0e+00`, `1.8e-15`, `2` |
| 17 | `4.44e-15` | 5.8310 | 1.4077 | 1.6619 | 1.3841 | +5.1304 | `0.0e+00`, `0.0e+00`, `2` |
| 19 | `3.55e-15` | 6.1644 | 1.2613 | 1.3641 | 1.2685 | +5.9914 | `0.0e+00`, `0.0e+00`, `2` |
| 23 | `3.55e-15` | 6.7823 | 1.5479 | 1.4124 | 1.2098 | +7.1206 | `0.0e+00`, `0.0e+00`, `3` |
| 29 | `7.11e-15` | 7.6158 | 1.3621 | 1.1595 | 1.3298 | +9.3741 | `0.0e+00`, `8.9e-16`, `2` |
| 31 | `7.11e-15` | 7.8740 | 1.1495 | 1.3158 | 1.2931 | +10.0555 | `0.0e+00`, `1.8e-15`, `2` |
| 37 | `7.11e-15` | 8.6023 | 1.2660 | 1.2682 | 1.1986 | +11.8473 | `0.0e+00`, `8.9e-16`, `2` |
| 41 | `5.77e-15` | 9.0554 | 1.1786 | 1.1511 | 1.3813 | +13.4701 | `0.0e+00`, `2.7e-15`, `2` |
| 43 | `1.78e-14` | 9.2736 | 1.1636 | 1.0968 | 1.2833 | +14.2075 | `0.0e+00`, `2.7e-15`, `2` |

Summary: `iso_errs = 0` (`max = 1.78e-14`, exact modular traces $\operatorname{Tr}(S_p^k) \bmod p^3$ match for $k = 1\dots 8$ on both $H_p$ and $d$-covariant $K_p$), `q_sep = 10/10`, `abelian_collapse = 10/10`.

---

## Section 3: Instrument 2 — 512-Bit Bulk Kuznetsov / Whittaker / Rankin–Selberg Dynamics (`inst2_bulk_kuznetsov.c`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, initial altitude $2^{320}$, **`0` overflows**, **`0` audit errors**):

### 3.1 Ensemble Means & Sturmian Carry Audits (`[C]`)

| Ensemble | $\mathbb{E}[v]$ | $\mathbb{E}[c]$ | `#(00)` | `#(111)` | `BalV` | `A1_Whit_CS` | `A2_RS_Local` | `A3_Kloos_Mod5` | `B1_Kloos_Mod3` | `B2_Salie_Mod5` | `B3_Whit_GL3` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x+1`** | 1.9986 | 0.5849 | `0` | `0` | `0` | +0.17519 | +0.41099 | +0.12949 | `0.00000` | -0.53425 | +0.00615 |
| **`3x-1`** | 2.0053 | 0.5850 | `0` | `0` | `0` | +0.17485 | +0.41011 | +0.12991 | `0.00000` | -0.53376 | +0.00588 |
| **`3x+5`** | 2.0027 | 0.5849 | `0` | `0` | `0` | +0.17567 | +0.41119 | +0.12993 | `0.00000` | -0.53403 | +0.00605 |
| **`3x-5`** | 2.0039 | 0.5852 | `0` | `0` | `0` | +0.17607 | +0.41142 | +0.12975 | `0.00000` | -0.53387 | +0.00596 |
| **`3x+7`** | 2.0024 | 0.5848 | `0` | `0` | `0` | +0.17376 | +0.41037 | +0.12704 | `0.00000` | -0.53427 | +0.00611 |
| **`3x+11`** | 1.9927 | 0.5848 | `0` | `0` | `0` | +0.17593 | +0.41328 | +0.13214 | `0.00000` | -0.53390 | +0.00586 |
| **`5x+1`** | 1.9972 | 0.3218 | 44892 | `0` | `0` | +0.17432 | +0.41151 | +0.13015 | +0.03421 | +0.06152 | -0.19719 |
| **`7x+1`** | 2.0028 | 0.8073 | `0` | 52329 | `0` | +0.17550 | +0.41192 | +0.13069 | +0.42201 | -0.28632 | -0.12994 |
| **`F2[t]`** | 1.9969 | `0.0000` | 126000 | `0` | `0` | +0.17305 | +0.41122 | +0.12791 | `+1.00000` | `0.00000` | `+1.00000` |
| **`SyncVM3(0.25)`** | 1.9995 | 0.5849 | `0` | `0` | `0` | **+0.12788** | **+0.37856** | **+0.09260** | `0.00000` | -0.53423 | +0.00612 |
| **`Geom(1/2)`** | 2.0084 | 0.4977 | 31758 | 15346 | 2000 | +0.17148 | +0.40906 | +0.12656 | +0.25078 | -0.11630 | -0.02840 |
| **`IID-Carry(a3)`** | 1.9952 | 0.5854 | 21420 | 24647 | 2000 | +0.17676 | +0.41252 | +0.12947 | +0.26854 | -0.16111 | -0.08368 |

### 3.2 Welch $t$-Statistics vs `3x+1` (`[C]`)

| Ensemble | `A1_Whit_CS` | `A2_RS_Local` | `A3_Kloos_Mod5` | `B1_Kloos_Mod3` | `B2_Salie_Mod5` | `B3_Whit_GL3` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x-1`** | -0.13 | -0.47 | +0.15 | +0.00 | +1.46 | -1.33 |
| **`3x+5`** | +0.18 | +0.10 | +0.16 | +0.00 | +0.66 | -0.50 |
| **`3x-5`** | +0.32 | +0.23 | +0.10 | +0.00 | +1.14 | -0.95 |
| **`3x+7`** | -0.53 | -0.34 | -0.88 | +0.00 | -0.06 | -0.18 |
| **`3x+11`** | +0.27 | +1.22 | +0.95 | +0.00 | +1.06 | -1.44 |
| **`5x+1`** | -0.32 | +0.27 | +0.24 | +290.78 | +2381.28 | -989.22 |
| **`7x+1`** | +0.11 | +0.50 | +0.43 | +3155.46 | +1016.25 | -901.99 |
| **`F2[t]`** | -0.80 | +0.12 | -0.57 | $+\infty$ (lock) | +2248.59 | +6908.92 |
| **`SyncVM3(0.25)`** | **-17.30** | **-17.33** | **-13.28** | +0.00 | +0.08 | -0.14 |
| **`Geom(1/2)`** | -1.36 | -1.03 | -1.05 | +158.05 | +259.11 | -22.19 |
| **`IID-Carry(a3)`** | +0.57 | +0.82 | -0.01 | **+160.03** | **+237.49** | **-74.43** |

### 3.3 Key Bulk Audit Metrics (`[C][R]`)
- **Closed-Form Analytical Agreement (`15 / 15` theory vs observed checks, all $|Z| \le 2.32$):**
  - `Geom(1/2)` theory vs `3x+1`: `A1` `0.17460` ($\frac{11}{63}$) vs `0.17519` ($Z = +0.31$), `A2` `0.41129` ($\frac{707}{1719}$) vs `0.41099` ($Z = -0.22$), `A3` `0.12970` vs `0.12949` ($Z = -0.11$).
  - `SyncVM3(0.25)` theory vs observed: `A1` `0.13019` vs `0.12788` ($Z = -1.18$), `A2` `0.37961` vs `0.37856` ($Z = -0.79$), `A3` `0.09318` vs `0.09260` ($Z = -0.30$).
  - Sturmian `3x+1` theory vs observed: `B1` `0.00000` vs `0.00000` (exact lock), `B2` `-0.53407` vs `-0.53425` ($Z = -0.75$), `B3` `+0.00605` vs `+0.00615` ($Z = +0.73$).
  - `IID-Carry(a3)` theory vs observed: `B1` `0.27166` vs `0.26854` ($Z = -1.86$), `B2` `-0.15750` vs `-0.16111` ($Z = -2.32$), `B3` `-0.08334` vs `-0.08368` ($Z = -0.29$).
  - `F2[t]` phase lock: `B1 = +1.00000`, `B2 = 0.00000`, `B3 = +1.00000` (`err = 0.0e+00`).
- **Bulk $d$-Blindness (`[R]`):** Across all six `3x±d` maps vs `3x+1`, max pairwise $|t| = \mathbf{1.22}$ (Channel A) and $\mathbf{1.46}$ (Channel B).
- **Positive Controls (`[C]`):** Channel A detects `SyncVM3(0.25)` at `t = -17.30, -17.33, -13.28`, and Channel B separates `3x+1` from rate-matched `IID-Carry(alpha_3)` at `t = +160.03, +237.49, -74.43`.

---

## Section 4: Instrument 3 — Complete `413`-Cycle Primitive Atlas (`inst3_cycle_kuznetsov.c`)

### 4.1 Census & Self-Audits (`[C]`, `0` errors)
- **Canonical Primitive Census (`q in {3,5,7}`, odd `|d| <= 199`, `gcd(q,d)=1`, `xmin <= 200000`, `L >= 5`, `gcd(|d|, x_0..x_{L-1}) = 1`):** `413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA` (`[P3a]`), `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts.
- **Self-Audit 1 (Cyclic-Shift Invariance):** **`0 / 6,017`** shift errors across all `8` observables (`48,136` shift evaluations, `max |delta| = 3.77e-15`).
- **Self-Audit 2 (Sorted-Multiset Positive Control, `M = 1,000` null draws/cycle):** **`8 / 8`** observables pass with massive arrangement sensitivity:

| Observable | Kuznetsov / Kloosterman / Petersson / Whittaker Definition | Changed Under Sort | Sorted-Multiset Stouffer $Z$ (All $N_{\text{eff}}$) | Sorted-Multiset Stouffer $Z$ (Pooled `3x±d StratB`) |
| :--- | :--- | :-: | :-: | :-: |
| `O1_Kloos_Mono` | $\mathrm{SL}_2(\mathbb{R})$ Bruhat–Weyl Kloosterman monodromy $\log(2 + (\operatorname{tr}\prod N(u_i)K(\theta_i)A(u_i))^2)$ | `388 / 413` | `-51.20` ($N=409$) | `-19.78` ($N=116$) |
| `O2_Whit_CS1` | Lag-1 $\mathrm{GL}_2(\mathbb{Q}_2)$ Casselman–Shalika Whittaker $W_2^\Delta(\operatorname{diag}(2^{|v_i - v_{i+1}|}, 1))$ | `370 / 413` | `+65.05` ($N=409$) | `+33.14` ($N=116$) |
| `O3_Whit_CS2` | Lag-2 $\mathrm{GL}_2(\mathbb{Q}_3)$ Casselman–Shalika Whittaker $W_3^{f_{16}}(\operatorname{diag}(3^{|v_{i+1}-v_{i-1}|}, 1))$ | `329 / 413` | `+26.58` ($N=409$) | `+14.07` ($N=116$) |
| `O4_Kloos_S11` | Lag-1 prime-modulus Kloosterman sum $S(v_i, v_{i+1}; 11) / (2\sqrt{11})$ | `370 / 413` | `-30.26` ($N=410$) | `-25.70` ($N=117$) |
| `O5_Salie_3Stp` | 3-step Kloosterman–Salié sum $T(1+|v_i-v_{i+1}|, 1+|v_{i+1}-v_{i+2}|; 5)/(2\sqrt{5})$ | `361 / 413` | `-53.73` ($N=412$) | `-28.62` ($N=119$) |
| `O6_Pet_Bessel` | 3-step weight-12 Petersson–Kloosterman kernel $\frac{S(m_i,n_i;c_i)}{c_i} J_{11}(4\pi\sqrt{m_i n_i}/c_i)$ | `388 / 413` | `+31.22` ($N=412$) | `+22.21` ($N=119$) |
| `O7_RS_GL3` | 4-step $\mathrm{GL}_3(\mathbb{Q}_2)$ Casselman–Shalika $\operatorname{Sym}^2\Delta$ cone-supported Whittaker | `386 / 413` | `+72.64` ($N=412$) | `+37.46` ($N=119$) |
| `O8_Kuz_SpecDet` | Cyclic Kuznetsov–Whittaker Rankin–Selberg SPD Laplacian $\frac{1}{L}\log\det L_{\mathrm{Kuz}}(\mathbf{v})$ | `370 / 413` | `+70.79` ($N=411$) | `+32.88` ($N=118$) |

### 4.2 Full `176`-Cell Stouffer $Z$ Matrix (`[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_Kloos_Mono` | `O2_Whit_CS1` | `O3_Whit_CS2` | `O4_Kloos_S11` | `O5_Salie_3Stp` | `O6_Pet_Bessel` | `O7_RS_GL3` | `O8_Kuz_SpecDet` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | -1.24 | -0.03 | -1.17 | +0.57 | +0.51 | +1.03 | -0.01 | +0.15 |
| `3x+d StratB` (41) | -0.03 | +0.35 | +0.45 | +0.25 | -0.69 | -0.40 | -0.84 | +0.34 |
| `3x-d StratB` (79) | +0.03 | -0.92 | +0.84 | +1.69 | -0.40 | -0.14 | -0.21 | -0.98 |
| `5x+d StratA` (34) | +0.16 | -1.03 | -0.87 | +0.23 | +0.57 | +0.51 | +0.77 | -0.74 |
| `5x+d StratB` (74) | -0.10 | +1.06 | +1.61 | -0.92 | -1.58 | +0.02 | +1.86 | +1.12 |
| `5x-d StratA` (10) | +1.63 | -1.32 | +0.94 | +0.40 | +0.51 | +0.97 | -0.31 | -1.31 |
| `5x-d StratB` (21) | +0.11 | +0.50 | +0.46 | -0.13 | -2.02 | +0.93 | -0.66 | +0.49 |
| `7x+d StratA` (10) | +0.56 | -1.26 | +1.48 | +0.07 | -0.60 | -0.50 | +0.28 | -1.69 |
| `7x+d StratB` (6) | -0.19 | +0.36 | +1.38 | +1.04 | +0.15 | +1.80 | -0.80 | +1.03 |
| `7x-d StratA` (4) | -0.14 | +0.54 | -1.53 | +0.97 | +0.37 | +0.97 | -0.88 | +1.42 |
| `7x-d StratB` (42)* | -0.15 | +2.29 | -3.52 | -0.53 | +1.62 | +1.14 | -2.76 | +3.14 |
| **Pooled `3x±d ALL StratB` (120)** | **+0.01** | **-0.55** | **+0.94** | **+1.52** | **-0.73** | **-0.34** | **-0.66** | **-0.59** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_Kloos_Mono` | `O2_Whit_CS1` | `O3_Whit_CS2` | `O4_Kloos_S11` | `O5_Salie_3Stp` | `O6_Pet_Bessel` | `O7_RS_GL3` | `O8_Kuz_SpecDet` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | -0.25 | -0.54 | -1.55 | +1.02 | +1.27 | +0.53 | -0.14 | +0.13 |
| `3x+d StratB` (41) | +1.97 | +0.92 | +0.66 | -0.16 | -1.21 | +0.46 | -0.13 | +1.00 |
| `3x-d StratB` (79) | -0.10 | -0.69 | +0.83 | +1.33 | -0.41 | -0.16 | -0.23 | -0.70 |
| `5x+d StratA` (34) | +0.72 | -1.09 | -0.77 | +1.44 | +0.64 | +0.83 | +0.75 | +1.00 |
| `5x+d StratB` (74) | -0.18 | +0.83 | +1.21 | -1.68 | -0.82 | -0.28 | +1.33 | -0.34 |
| `5x-d StratA` (10) | +2.39 | +0.51 | +1.43 | -0.72 | -1.24 | +1.91 | +0.94 | +1.05 |
| `5x-d StratB` (21) | +0.27 | +0.28 | +0.37 | -0.54 | -1.54 | +0.25 | -0.34 | -0.02 |
| `7x+d StratA` (10) | +0.29 | -0.68 | +1.62 | -1.13 | -1.20 | +0.04 | +0.80 | -0.23 |
| `7x+d StratB` (6) | -0.97 | -0.69 | +0.00 | +1.15 | +1.06 | +0.64 | -0.75 | -0.46 |
| `7x-d StratA` (4) | -0.74 | +0.41 | -1.52 | +0.92 | +0.64 | +0.59 | -0.72 | +0.53 |
| `7x-d StratB` (42)* | -0.58 | +0.90 | **-3.87*** | -1.67 | +2.93 | -0.20 | **-4.17*** | -0.64 |
| **Pooled `3x±d ALL StratB` (120)** | **+1.08** | **-0.02** | **+1.06** | **+0.99** | **-1.04** | **+0.14** | **-0.26** | **+0.01** |

*\*Complete diagnosis in Section 4.3 (Theorem `[P3b]` & Self-Audit 3).*

### 4.3 Matrix Verdict & Self-Audit 3 (`[P][C][R]`)
- **All `10` non-`7x-d-StratB` strata (`160` cells, covering `100%` of `3x±d`, `5x±d`, `7x+d`, and `7x-d StratA`):** **`0 / 160` hits** at both Bonferroni $\alpha = 0.01$ (`|Z| >= 4.026`) and secondary threshold (`|Z| >= 3.574`).
- **Permutation Null $\mathcal{P}(\mathbf{v})$ across all `11` strata (`88` cells):** **`0 / 88` hits** at both thresholds (`max |Z| = 3.52`).
- **Disjoint `3x±d` StratB:** max $|Z| = \mathbf{1.69}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{1.97}$ under $\mathcal{G}(L, S)$.
- **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; max $|Z| = \mathbf{1.52}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{1.08}$ under $\mathcal{G}(L, S)$.
- **Complete Diagnosis of the Raw `7x-d StratB` Exceedances under $\mathcal{G}(L, S)$ (`1 / 176` at `|Z| >= 4.026`, `2 / 176` at `|Z| >= 3.574`; Self-Audit 3, `[P3b]`):**
  - Of the `42` cycles in `7x-d StratB`, `35` have $L = 5, S = 14$ with $d \in \{-3, -47, -141\}$ ($3 \mid 423/|d|$), and **`35 / 35` (`100%`)** are arithmetically locked to the unique parity pattern `OOEEE` by Theorem `[P3b]`, whereas **`0 / 2`** of the $d = -9$ control cycles ($3 \nmid 423/9 = 47$) are `OOEEE`.
  - In `OOEEE`, `4` of the `5` lag-2 pairs cross parity (`O-E`), forbidding $|v_{i+1}-v_{i-1}| = 0$ and forcing odd differences where $W_3^{f_{16}}(\operatorname{diag}(3^1, 1)) = \lambda_{16}(3)/\sqrt{3} \approx -0.510 < 0$ (depressing `O3_Whit_CS2` to $Z_{\mathcal{G}} = -3.87$); similarly, the forced parity adjacency pushes $(a_i, b_i) = (|v_i-v_{i+1}|+|v_{i+1}-v_{i+2}|, |v_i-v_{i+3}|)$ off $(0,0)$ onto negative $\mathrm{GL}_3$ Whittaker values $W_2^{\operatorname{Sym}^2\Delta} = -\frac{23}{64}$ (depressing `O7_RS_GL3` to $Z_{\mathcal{G}} = -4.17$).
  - Conditioning $\mathcal{P}(\mathbf{v})$ on exact mod-3 admissibility across all `5! = 120` permutations collapses all `8` observables across those `35` locked cycles identically to zero:
    `O1 = +0.00`, `O2 = +0.00`, `O3 = -0.00`, `O4 = +0.00`, `O5 = +0.00`, `O6 = -0.00`, `O7 = -0.00`, `O8 = -0.00` (**`max |Z| = 1.41e-13`**), confirming the exact bijection proved in `[P3b]`. Because $3 \nmid (3^L - 2^S)$ identically, no analogous lock can occur for `3x±d`.

---

## Section 5: Structural Diagnosis & Final Disposition

1. **Why Kuznetsov Trace Formula, Whittaker Models, Kloosterman Spectral Sums, Petersson Orthogonality & Rankin–Selberg $L$-Functions Fail as a Collatz Obstruction Mechanism (`[P][R]`):**
   - **Local $2$-adic & prime-affine blindness (`[P1a]`, `[P1b]`):** Every finite-level $2$-adic parity-word Casselman–Shalika Whittaker value, Rankin–Selberg squared Whittaker weight, and prime-modulus Kloosterman functional is strictly conjugate across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`992/992`, `max err = 2.84e-14`), and every prime-affine Schreier Petersson / $d$-covariant Kloosterman operator at $p \nmid d$ is strictly isomorphic across `3x+1 == 3x-1 == 3x+5` via $\phi_d(x) = dx \pmod p$ (`10/10` primes, `max err = 1.78e-14`).
   - **High-altitude bulk blindness (`[P2]`):** In the 512-bit bulk, valuation-driven Casselman–Shalika Whittaker values, local Rankin–Selberg squared Whittaker kernels, and prime-modulus Kloosterman pairings lock onto exact closed-form i.i.d. $\mathrm{Geom}(1/2)$ laws across all six `3x±d` maps (`max |t| = 1.22`) while detecting `SyncVM3(0.25)` at `13.28σ–17.33σ`; carry-driven mod-3 Kloosterman indicators, mod-5 Salié sums, and $\mathrm{GL}_3(\mathbb{Q}_2)$ dominant-cone Whittaker values lock onto exact $d$-independent $\alpha_3$-Sturmian rotation laws (`max |t| = 1.46`, TV distance $< 10^{-50}$) while separating `3x+1` from rate-matched `IID-Carry(alpha_3)` at `74.43σ–237.49σ`.
   - **Primitive cycle valuation words (`[P3a]`, `[P3b]`):** Across all `10` strata outside `7x-d StratB` (`160` cells, covering `100%` of `3x±d`, `5x±d`, `7x+d`, and `7x-d StratA`), across the entire `88`-cell $\mathcal{P}(\mathbf{v})$ matrix, and across pooled `3x±d ALL StratB` (`120` cycles), all `8` strictly shift-invariant Kuznetsov / Whittaker / Kloosterman / Petersson / Rankin–Selberg observables (`0/6,017` shift errors, `max |delta| = 3.77e-15`, `8/8` sorted-multiset positive controls at `26.58σ–72.64σ`) yield **`0` hits** at both `|Z| >= 3.574` and `|Z| >= 4.026` (pooled `3x±d ALL StratB`: `max |Z| = 1.52 / 1.08`). The sole raw exceedances (`1 / 176` at `4.026`, `2 / 176` at `3.574`) occur exclusively in `7x-d StratB` under $\mathcal{G}(L, S)$ and collapse identically to **`max |Z| = 1.41e-13`** under exact mod-3 conditioning (`[P3b]`), an elementary divisibility lock of $7^5 - 2^{14} = 423 = 9 \cdot 47$ that cannot occur for `3x±d`.

2. **Reproducibility (`[C]`):** Running `replay.sh` compiles and executes `inst1_kuznetsov.c`, `inst2_bulk_kuznetsov.c`, and `inst3_cycle_kuznetsov.c` under `-O2 -Wall -Wextra -Werror -std=c11`, `ulimit -v 240000`, and `timeout 12s` per binary, completing in **`6.09 s`** (`< 15 s`) with **`0` errors**, **`0` compiler warnings**, and **`0` overflows**.

**Final Epistemic Status:** **`[R]` Eliminated (`C502`, Elimination Filter Test `549`).**
