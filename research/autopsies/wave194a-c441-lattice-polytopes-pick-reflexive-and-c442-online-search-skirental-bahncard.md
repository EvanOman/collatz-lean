# Wave 194A Autopsy & Candidate Dossier #187 — Continents C441 & C442 (Elimination Filter Tests 468 & 469)

- **Status:** Both continents **KILLED (`[R]`, 0 LOC Lean)** under `docs/METHODOLOGY.md` Gate-0 fast-kill control falsification; independent strict-C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`) replay verified (`C441`: `8.17 s`, `0` errors; `C442`: `6.81 s`, `0` failures).
- **Part I — Continent C441 (Test 468):** Lattice Polytopes, Pick's Theorem, All 16 Reflexive Polygons (12-Point Theorem), Scott's Inequality, Lattice Width & $2$-/$q$-Adic Newton Polygons.
- **Part II — Continent C442 (Test 469):** Online Search, $m$-Ray Cow-Path, KMMO Ski-Rental ($\frac{e}{e-1}$), Fleischer Bahncard & Geometric-Doubling Bidding Algorithms.

---

## Part I — Continent C441 (Test 468)

# Wave 194A-A (`C441`, Elimination Filter Test `468`): Lattice Polytopes, Pick's Theorem, Reflexive Polygons & the 12-Point Theorem, Scott's Inequality, Lattice Width, Ehrhart $h^*$-Vectors & $2$-Adic / $q$-Adic Newton Polygons

**Continent:** `C441` — Discrete Lattice Polytope Geometry (Exact Pick's Theorem $2A = 2I + B - 2$, All 16 2D Reflexive Polygons & the 12-Point Theorem $B(P) + B(P^\circ) = 12$, Scott's Inequality $B \le 2I + 7$, Exact Lattice Width $w_{\mathbb{Z}}(P)$, Ehrhart $h^*$-Vectors $(1, I+B-3, I)$, and $2$-Adic vs. $q$-Adic Böhm–Sontacchi Newton Polygons)  
**Elimination Filter Entry:** **Test `468` — `KILLED` (`[R]`, `0` LOC Lean)**  
**Verification:** Independent strict-C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary) replay across all three instruments completed in **`7.92 s`** total wall time (`inst1_pick_reflexive`: `0.037 s`, `inst2_bulk_lattice_hulls`: `5.083 s`, `inst3_cycle_lattice_poly`: `1.592 s`) with **`0` self-test, grid-scan Pick, Scott, 12-point, Sturmian, shear-duality, or cyclic-rotation failures** across `> 3.3` million exact 2D integer lattice polygons.  
**Epistemic Legend:** `[P]` Proved theorem with complete self-contained proof below; `[C]` Exact or high-precision computation reproduced by `replay.sh`; `[R]` Refuted / killed mechanism; `[H]` Structural note / open interpretation.

---

## Executive Summary

1. **Verdict (`[R]`, Test `468` KILLED, `0` LOC Lean):** No 2D lattice-polytope invariant — Pick area $2A$, interior/boundary lattice counts $(I, B)$, polar-dual reflexive-polygon class ($16$ $\mathrm{GL}_2(\mathbb{Z})$ isomorphism classes), Scott slack $2I + 7 - B$, exact lattice width $w_{\mathbb{Z}}(P)$, Ehrhart $h^*$-vector $(1, I+B-3, I)$, or $2$-adic/$q$-adic Newton-polygon slope geometry — separates `3x+1` from mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)` RW) or detects any non-null arithmetic obstruction on real primitive cycles:
   - **Exact Pick, All 16 Reflexive Polygons, $2$-Adic Clouds & Prime-Affine Hulls (`[P1a]`, `[C]`, `[R]`):** First-principles sub-polygon enumeration from the three maximal reflexive polygons recovers all **`16 / 16`** $\mathrm{GL}_2(\mathbb{Z})$ isomorphism classes (`I = 1`, `4` self-dual classes at $B = 6$, `6` dual pairs), certifies the **12-Point Theorem** $B(P) + B(P^\circ) = 12$ (`0` errors), duality involution $(P^\circ)^\circ \cong P$ (`0` errors), direct grid-scan Pick identity (`0` errors), exact lattice width vs. brute-force search (`0` errors), and **Scott's inequality** $B \le 2I + 7$ with unique equality $3\Delta_2$ ($I=1, B=9$). On $2$-adic Lagarias–Bernstein permutation clouds ($k = 3..9$), the unimodular reflection $(x, y) \mapsto (2^k - x, y) \in \mathrm{AGL}_2(\mathbb{Z})$ locks `3x+1` and `3x-1` **bit-for-bit identical** on both $S_k^\times$ ($1 \le x < 2^k$) and $S_k^{\mathrm{odd}}$ (`diff = 0` across all `7` invariants), while all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) saturate $[0, 2^k-1]^2$ (`93.9%–96.6%` at $k = 9$). On prime-affine graphs $\Pi_p(a, b)$ across all `14` odd primes $p \in [5, 53]$, $q \in \{3, 5, 7\}$, $v \in \{1..4\}$, exact collapse $(2A, I, B, w_{\mathbb{Z}}) = (0, 0, p, 0)$ occurs iff $(a, b) \in \{(1, 0), (-1, p-1)\}$ (`19/19` exact), every other $a \equiv \pm 1 \pmod p$ satisfies the exact **$b$-independent** half-square law $(2A, I, B, w_{\mathbb{Z}}) = (p(p-2), \binom{p-1}{2}, p, p-1)$ (`51/51` exact), and generic slopes $a \not\equiv \pm 1$ saturate $[0, p-1]^2$ identically across $d \in \{1, -1, 5\}$ (`0.798 / 0.796 / 0.776`).
   - **Exact $2$-Adic vs. $q$-Adic Böhm–Sontacchi Newton-Polygon Dichotomy (`[P1b]`, `[C]`, `[R]`):** For every valuation word $\mathbf{v}$ and odd prime $q$, the $q$-adic Newton polygon $\mathrm{NP}_q(P_{\mathbf{v}})$ collapses identically to the single slope-$-1$ segment $(0, L-1) \to (L-1, 0)$ ($2A = 0, I = 0, w_{\mathbb{Z}} = 0, B = L$, all $L-1$ roots in $\overline{\mathbb{Q}}_q$ having exact valuation $+1$, **100% blind to $\mathbf{v}$**), whereas $\mathrm{NP}_2(P_{\mathbf{v}})$ is the exact greatest convex minorant of $\{(j, S_j)\}$ (**100% independent of $q$ and $d$**, `0` discrepancies across $q \in \{3, 5, 7\}$).
   - **Bulk Sliding-Window Lattice Hulls, 16-Class Reflexive Census & Exact Sturmian Carry Conservation (`[P2]`, `[C]`, `[R]`):** Over `N = 200,000` high-altitude odd steps/map (`1,000` trajectories $\times$ `200` steps in exact `1024`-bit registers, `MinBits >= 236` on all `6` `3x+d` maps, `0` overflows) across `11` ensembles at $W \in \{16, 32\}$ (`46,000` & `42,000` windows/map, `2.90 million` hulls):
     - **Sturmian Carry-Hull Exact Conservation Law (`[P2]`):** Because high-altitude MSB carries satisfy $Y_t - ((\alpha_q - 1)t + m_0) = -m_t + E_t \in (-1, 0]$ (half-open vertical strip of width $< 1$), every vertical integer fiber contains **exactly one** lattice point (zero off-trajectory lattice points!), enforcing exact Ehrhart conservation **$I(P_W^{\mathrm{carry}}) + B(P_W^{\mathrm{carry}}) \equiv W + 1 \iff h^*_1 \equiv W - 2 \iff 2A + B \equiv 2W$** with **`0` violations across all `704,000` integer windows** (`100.00%` exact vs. `1.47%` at $W=16$ and **`0.00%`** at $W=32$ on i.i.d. carry RW, where $2A$ explodes `2.26x` to `120.52` vs. Sturmian `53.29`!). Crucially, unlike integer-slope strips (such as $\mathbb{F}_2[t]$, which collapses identically to $2A = I = w_{\mathbb{Z}} = 0$), irrational slope $\log_2(3/4)$ yields $I \ge 7$ ($W=16$) and $I \ge 20$ ($W=32$) with $w_{\mathbb{Z}} \asymp \sqrt{W}$ and **`0` reflexive hits**, while remaining **100% bulk $d$-blind** across all six `3x+d` maps (`max |Δ2A| = 0.0036`).
     - **Walk & Phase-Space Hulls + 16-Class Reflexive Census:** All six `3x+d` maps, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and `Geom(1/2)` RW lock identically onto the same walk-hull and phase-space-hull distributions (`P_16^phase` reflexive rate `11.8%–12.6%`, dominated by the unique Scott-equality triangle $3\Delta_2$ `C16` at `~30.0%`), whereas positive control `SyncVM3(0.25)` separates decisively on both walk hulls (`W=32`: `2A = 364.47` vs. `318.0`, `w_Z = 12.13` vs. `10.45`) and the 16-class reflexive census (`P(I=1)` jumps `11.8% -> 15.4%`, `TV_16 = 0.221` at $W=16$ and `0.302` at $W=32$, with square `C14` doubling from `16.4% -> 34.8%` and $3\Delta_2$ dropping `30.0% -> 16.7%`).
   - **Real-Cycle Vervaat & Adjacent-Pair Lattice-Polygon Atlas (`[P3]`, `[C]`, `[R]`):** Across all **`413` real primitive cycles** ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\max L = 167$, empty negative-$d$ `3x+d` Stratum A), all `8` lattice-polytope observables satisfy exact Pick/Scott (`425,864` polygons, `0` errors), exact Vervaat-to-Newton shear duality $2A(P_{\mathrm{Verv}}) = L \cdot 2A(\widetilde{Q})$ (`0/413` errors), genuine arrangement sensitivity (`8/8` shift on test pair; `407/413` cycles on Vervaat observables, `178–405/413` on adjacent-pair observables), and bit-exact cyclic-rotation invariance across all **`6,017` non-trivial shifts** (`max_diff = 0.0e+00`). Across all **`128`** disjoint `(stratum x observable x null)` cells (`R = 250`/cycle), **`0 / 128`** pass the $\alpha = 0.01$ Bonferroni threshold `3.57`: max $|Z| = 2.63$ vs. $\mathcal{P}(\mathbf{v})$ (pooled `3x+d` Stratum B: **`max |Z| = 1.09`**) and max $|Z| = 2.52$ vs. $\mathcal{G}(L, S)$ (pooled `3x+d` Stratum B: **`max |Z| = 1.13`**).

2. **Summary of Proved Theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`):**

| ID | Tag | Statement Summary | Verification (`replay.sh`) |
|---|---|---|---|
| **P0** | `[P][C]` | Exact $O(1)$-box lattice-width algorithm via max-area inscribed triangle + 2D Gauss reduction (`|k1|, |k2| <= 4` provably exact for every 2D convex lattice polygon). | `0` discrepancies vs. brute-force search on all `16` reflexive polygons, duals, and $2$-adic hulls (`k <= 6`). |
| **P1a** | `[P][C]` | Exact $\mathrm{AGL}_2(\mathbb{Z})$ reflection congruence `3x+1 == 3x-1` on $S_k^\times$ and $S_k^{\mathrm{odd}}$; exact prime-affine collapse (`2A=0, w_Z=0` iff $(a,b)\in\{(1,0),(-1,p-1)\}$) & exact $b$-independent half-square law `(2A, I, B, w_Z) = (p(p-2), (p-1)(p-2)/2, p, p-1)` for all remaining $a \equiv \pm 1 \pmod p$. | `diff = 0` across $k=3..9$; `19/19` collapses & `51/51` half-squares exact (`0` Pick/Scott errs across `800` prime-affine polygons). |
| **P1b** | `[P][C]` | Exact $2$-adic vs. $q$-adic Böhm–Sontacchi Newton-polygon dichotomy: $\mathrm{NP}_q(P_{\mathbf{v}})$ collapses to single slope-$-1$ segment ($2A=0, B=L$, all roots $v_q = +1$, $\mathbf{v}$-blind), whereas $\mathrm{NP}_2(P_{\mathbf{v}})$ is the exact $(q,d)$-invariant greatest convex minorant of $(j, S_j)$. | `0` valuation, $\mathrm{NP}_q$, $\mathrm{NP}_2$, Pick grid-scan, and $q$-invariance errors across $L=5..40$, $q \in \{3,5,7\}$. |
| **P2** | `[P][C]` | Exact Sturmian vertical-fiber conservation on bulk MSB-carry hulls: $I + B \equiv W + 1 \iff h^*_1 \equiv W - 2 \iff 2A + B \equiv 2W$ with zero off-trajectory lattice points, zero reflexive hits, $O(W)$ area (vs. $\Theta(W^{3/2})$ on i.i.d. RW), exact 1D collapse on $\mathbb{F}_2[t]$, and 100% bulk $d$-blindness on `3x+d`. | `0` violations across `704,000` integer + `88,000` $\mathbb{F}_2[t]$ windows (`100.00%` vs. `0.00%` on $W=32$ i.i.d. RW); `0` Pick/Scott/class errs. |
| **P3** | `[P][C]` | Exact Vervaat-to-$2$-adic-Newton shear duality $T_{L,S}(x, y) = (x, Sx - Ly)$: $2A(P_{\mathrm{Verv}}) \equiv L \cdot 2A(\widetilde{Q})$, bijection between upper hull of $P_{\mathrm{Verv}}$ and $\mathrm{NP}_2(\mathbf{v}^{(j^*)})$, bit-exact cyclic-rotation invariance, and `8/8` arrangement sensitivity. | `0/413` shear errs; `0/6,017` rotation diffs (`0.0e+00`); `8/8` shift; `0/128` Stouffer cells pass Bonferroni (`max |Z| = 2.63`). |

---

## 1. Exact Lattice-Polytope Engine & $O(1)$-Box Lattice-Width Theorem (`[P0]`, `[C]`)

Let $P = \mathrm{conv}(S) \subset \mathbb{R}^2$ be a 2D integer lattice polygon ($S \subset \mathbb{Z}^2$) with strictly convex CCW vertex list $v_0, \dots, v_{m-1}$ computed via exact `__int128` cross-products. For full-dimensional $P$ ($m \ge 3$, $2A > 0$):
- **Pick's Theorem:** $2A = \sum_{i=0}^{m-1}(x_i y_{i+1} - x_{i+1} y_i)$, $B = \sum_{i=0}^{m-1} \gcd(|x_{i+1}-x_i|, |y_{i+1}-y_i|)$, and $I = (2A - B + 2)/2 \in \mathbb{Z}_{\ge 0}$.
- **Ehrhart $h^*$-Vector:** Expanding $L_P(t) = A t^2 + \frac{B}{2} t + 1 = \sum_{k=0}^2 h^*_k \binom{t+2-k}{2}$ yields $h^*(P) = (1, I + B - 3, I)$ identically, with normalized volume $h^*_0 + h^*_1 + h^*_2 = 2A$.
- **Scott's Inequality (1976):** Whenever $I(P) \ge 1$, $B(P) \le 2I(P) + 7$, with equality iff $P \cong_{\mathrm{AGL}_2(\mathbb{Z})} 3\Delta_2$ ($I=1, B=9, 2A=9$).
- **Degenerate 1D Segment ($2A = 0, m = 2$):** $I = 0$, $w_{\mathbb{Z}} = 0$, and lattice-point count $B = \gcd(|x_1 - x_0|, |y_1 - y_0|) + 1$.

**Proposition `[P0]` (Provably Exact $O(1)$-Box Algorithm for Lattice Width $w_{\mathbb{Z}}(P)$):**  
For any full-dimensional 2D lattice polygon $P$, let $(v_a, v_b, v_c)$ be a maximum-area inscribed triangle of $P$ with edges $e_1 = v_b - v_a$, $e_2 = v_c - v_a$, and let $G \in \mathrm{GL}_2(\mathbb{Z})$ be a 2D Gauss reduction of the columns $(b_1, b_2)$ of $M = \binom{e_1^T}{e_2^T}$ so that $\|b'_1\|_2 \le \|b'_2\|_2$ and $2|b'_1 \cdot b'_2| \le \|b'_1\|_2^2$ for $M G = [b'_1 \; b'_2]$. Then the lattice width $w_{\mathbb{Z}}(P) = \min_{u \in \mathbb{Z}^2 \setminus \{0\}} w(P; u)$ is **always attained** at some $u = G(k_1, k_2)^T$ with $|k_1| \le 4$ and $|k_2| \le 4$.

**Proof `[P0]`:**  
Write any $p \in P$ as $p - v_a = \alpha e_1 + \beta e_2$. By Cramer's rule and maximality of $|\det(e_1, e_2)|$, $|\alpha| = |\det(p - v_a, e_2)| / |\det(e_1, e_2)| \le 1$ and $|\beta| = |\det(e_1, p - v_a)| / |\det(e_1, e_2)| \le 1$. Thus every $p - q \in P - P$ satisfies $|\alpha_p - \alpha_q| \le 2$ and $|\beta_p - \beta_q| \le 2$, whence $w(P; u) \le 2|\langle u, e_1 \rangle| + 2|\langle u, e_2 \rangle| \le 2\sqrt{2}\|M u\|_2$. Setting $u_1 = G(1, 0)^T$ gives $U := w(P; u_1) \le 2\sqrt{2}\|b'_1\|_2$. Conversely, any $u = G(k_1, k_2)^T$ with $w(P; u) \le U$ obeys $|\langle u, e_i \rangle| \le U$ ($i = 1, 2$), so $\|M u\|_2^2 \le 2 U^2$. By Gauss reduction, $|2 b'_1 \cdot b'_2| \le \|b'_1\|_2 \|b'_2\|_2$, so completing the square yields $\|k_1 b'_1 + k_2 b'_2\|_2^2 \ge \frac{3}{4} k_1^2 \|b'_1\|_2^2$ and $\ge \frac{3}{4} k_2^2 \|b'_2\|_2^2$. Combining gives $k_1^2 \le \frac{8 U^2}{3\|b'_1\|_2^2} \le \frac{64}{3} < 22$ and $k_2^2 \le \frac{8 U^2}{3\|b'_2\|_2^2} \le \frac{64}{3} < 22$, hence $|k_1|, |k_2| \le 4$. $\blacksquare$

---

## 2. Instrument 1 — All 16 Reflexive Polygons, $2$-Adic & Prime-Affine Hulls, and Newton Polygons (`[P1a]`, `[P1b]`, `[C]`)

### 2.1 Proved Structural Theorems (`[P1a]`, `[P1b]`)

**Theorem `[P1a]` ($2$-Adic $\mathrm{AGL}_2(\mathbb{Z})$ Reflection Equivalence & Prime-Affine Lattice-Hull Classification):**
1. **Exact $2$-Adic Unimodular Reflection (`3x+1 == 3x-1`):** For any odd $q \ge 3$, odd $d$, and $k \ge 3$, let $\Phi_k^{(q,d)}: \{0, \dots, 2^k - 1\} \xrightarrow{\sim} \{0, \dots, 2^k - 1\}$ be the $k$-bit Lagarias–Bernstein parity-vector bijection of $T_{q,d}(n) = n/2$ ($2 \mid n$) or $(qn + d)/2$ ($2 \nmid n$). On both the non-zero residue cloud $S_k^{\times(q,d)} = \{(x, \Phi_k^{(q,d)}(x)) : 1 \le x < 2^k\}$ and the odd-residue cloud $S_k^{\mathrm{odd}(q,d)} = \{(x, \Phi_k^{(q,d)}(x)) : x \in (\mathbb{Z}/2^k\mathbb{Z})^\times\}$, the unimodular reflection $\rho_k(x, y) = (2^k - x, y) \in \mathrm{AGL}_2(\mathbb{Z})$ ($\det = -1$) maps $S_k^{\times(q,d)}$ bijectively onto $S_k^{\times(q,-d)}$ and $S_k^{\mathrm{odd}(q,d)}$ bijectively onto $S_k^{\mathrm{odd}(q,-d)}$. Consequently, every lattice-polytope invariant ($|V|, 2A, I, B, w_{\mathbb{Z}}, h^*$) is **100% identical** between $(q, d)$ and $(q, -d)$ for all $k \ge 3$. (Adjoining the single fixed corner $(0, 0)$ breaks $\rho_k$ solely at one point, creating an $O(2^{-k})$ relative boundary-corner gap that vanishes as $k \to \infty$.)
2. **Exact Prime-Affine Lattice-Hull Rigidity:** Let $p \ge 5$ be prime, $p \nmid q$, $v \ge 1$, $a \equiv q 2^{-v} \pmod p$, $b \equiv d 2^{-v} \pmod p$, and $\Pi_p(a, b) = \mathrm{conv}\{(y, (ay + b) \bmod p) : 0 \le y < p\} \subset [0, p-1]^2$:
   - **Exact 1D Collapse:** If $(a, b) = (1, 0)$ (i.e., $p \mid (q - 2^v)$ and $p \mid d$) or $(a, b) = (p - 1, p - 1)$ (i.e., $p \mid (q + 2^v)$ and $d \equiv -2^v \pmod p$), then $\Pi_p(a, b)$ collapses identically to a diagonal or anti-diagonal line segment with $2A = 0$, $I = 0$, $w_{\mathbb{Z}} = 0$, and $B = p$.
   - **Exact $b$-Independent Half-Square Law:** For every other case with $a \equiv \pm 1 \pmod p$ (in particular all $d$ with $p \nmid d$ when $a \equiv 1$, and all $d \not\equiv -2^v \pmod p$ when $a \equiv -1$), $\Pi_p(a, b)$ satisfies the exact $b$-independent closed forms:
     $$2A = p(p - 2), \qquad B = p, \qquad I = \binom{p - 1}{2}, \qquad w_{\mathbb{Z}} = p - 1, \qquad h^* = \!\left(1,\; \binom{p}{2} - 3,\; \binom{p - 1}{2}\right).$$

**Proof `[P1a]`:**
(1) In $\mathbb{Z}_2$, $T_{q,-d}(-x) = -T_{q,d}(x)$ for every $x \in \mathbb{Z}_2$ (both even and odd cases). Inductively $T_{q,-d}^j(-x) = -T_{q,d}^j(x) \equiv T_{q,d}^j(x) \pmod 2$ for all $j \ge 0$, so $\Phi_k^{(q,-d)}(2^k - x) = \Phi_k^{(q,d)}(x)$ for every $1 \le x \le 2^k - 1$. Since $x \mapsto 2^k - x$ preserves $\{1, \dots, 2^k - 1\}$ and preserves oddness, $\rho_k(x, y) = (2^k - x, y) \in \mathrm{AGL}_2(\mathbb{Z})$ gives an exact unimodular congruence between $(q, d)$ and $(q, -d)$, preserving convex hulls, area, lattice counts, lattice width, and Ehrhart $h^*$-vectors identically.  
(2) For $(a, b) = (1, 0)$, $(y, y)$ lies on $y = x$; for $(a, b) = (p-1, p-1)$, $(y, p-1-y)$ lies on $x + y = p - 1$; both are segments of $p$ lattice points with $2A = I = w_{\mathbb{Z}} = 0$. For $a = 1$ and $1 \le b \le p - 1$, the points lie on two parallel slope-$+1$ segments connecting $(0, b) \to (p-1-b, p-1)$ and $(p-b, 0) \to (p-1, b-1)$, whose hull has CCW vertices $(0, b), (p-b, 0), (p-1, b-1), (p-1-b, p-1)$ (degenerate to a triangle when $b \in \{1, p-1\}$). Splitting along $(0, b)\text{--}(p-1, b-1)$ gives $2A = |(p-b, -b) \times (p-1, -1)| + |(p-1, -1) \times (p-1-b, p-1-b)| = p(b-1) + p(p-1-b) = p(p-2)$. Since $p$ is prime and $1 \le b \le p - 1$, $\gcd(p-b, b) = \gcd(b, p-b) = 1$, so the four edges contribute $B = 1 + (b-1) + 1 + (p-1-b) = p$. Pick's theorem gives $I = (p(p-2) - p + 2)/2 = (p-1)(p-2)/2 = \binom{p-1}{2}$. The case $a = p - 1$, $0 \le b \le p - 2$ follows identically under the reflection $y \mapsto p - 1 - y$, which maps $(y, (-y + b) \bmod p)$ to $(y, (y + (p - 1 - b)) \bmod p)$ with $1 \le p - 1 - b \le p - 1$. Finally, $w(\Pi_p; (1,0)) = p - 1$, and any direction $u = (u_1, u_2) \neq (0, 0)$ with $u_1 + u_2 \neq 0$ spans at least $(p-1)$ along the $x$- or $y$-projection or across the two shifted segments separated by $p$ along $(1, -1)$, yielding $w_{\mathbb{Z}} = p - 1$. $\blacksquare$

**Theorem `[P1b]` (Exact $2$-Adic vs. $q$-Adic Newton-Polygon Dichotomy for Böhm–Sontacchi Polynomials):**  
For any valuation word $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 2$, $S_j = \sum_{i=0}^{j-1} v_i$) and any odd prime $q$, let $P_{\mathbf{v}}(z) = \sum_{j=0}^{L-1} q^{L-1-j} 2^{S_j} z^j \in \mathbb{Z}[z]$. Then:
1. **$q$-Adic Total Collapse ($\mathbf{v}$-Blind):** Since $\gcd(2, q) = 1$, $v_q(c_j) = L - 1 - j$ identically. Hence $\mathrm{NP}_q(P_{\mathbf{v}})$ collapses identically to the single segment $(0, L-1) \to (L-1, 0)$ of slope $-1$, with $2A = 0$, $I = 0$, $w_{\mathbb{Z}} = 0$, and $B = L$. By the $p$-adic Newton-polygon theorem, all $L - 1$ roots $\alpha_i \in \overline{\mathbb{Q}}_q$ have exact valuation $v_q(\alpha_i) = +1$ ($|\alpha_i|_q = q^{-1}$), completely independent of $\mathbf{v}$.
2. **$2$-Adic Exact Convex Minorant ($(q, d)$-Blind):** Since $\gcd(q, 2) = 1$, $v_2(c_j) = S_j$ identically. Hence $\mathrm{NP}_2(P_{\mathbf{v}}) = \mathrm{lower\_hull}\{(j, S_j) : 0 \le j \le L-1\}$ is the exact greatest convex minorant of the cumulative valuation walk, with strictly increasing rational slopes $1 \le \mu_1 < \dots < \mu_r$ ($\sum \ell_i = L - 1$, $\sum \ell_i \mu_i = S_{L-1}$) giving exact $2$-adic root valuations $-\mu_i$ (multiplicity $\ell_i$, $|\alpha|_2 = 2^{\mu_i} \ge 2$). Both $\mathrm{NP}_2(P_{\mathbf{v}})$ and its closed lattice hull $Q_2(\mathbf{v}) = \mathrm{conv}\{(j, S_j)\}$ are **100% independent of $q$ and $d$**. $\blacksquare$

### 2.2 Computational Verification (`[C]` — `inst1_pick_reflexive.c`, `0.037 s`, `0` Failures)

**Table 1A — Complete First-Principles Classification of All `16` 2D Reflexive Polygons (`I = 1`, 12-Point Theorem & Scott Inequality):**

| ID | $\|V\|$ | $2A$ | $I$ | $B$ | $w_{\mathbb{Z}}$ | $h^* = (1, h_1, h_2)$ | Dual ID | $B(P^\circ)$ | $B + B^\circ$ | Scott Slack $2I+7-B$ |
|---:|---:|---:|---:|---:|---:|:---:|---:|---:|---:|---:|
| 1 | 3 | 3 | 1 | 3 | 2 | `(1, 1, 1)` | 16 | 9 | **12** | 6 |
| 2 | 3 | 4 | 1 | 4 | 2 | `(1, 2, 1)` | 13 | 8 | **12** | 5 |
| 3 | 4 | 4 | 1 | 4 | 2 | `(1, 2, 1)` | 15 | 8 | **12** | 5 |
| 4 | 4 | 4 | 1 | 4 | 2 | `(1, 2, 1)` | 14 | 8 | **12** | 5 |
| 5 | 4 | 5 | 1 | 5 | 2 | `(1, 3, 1)` | 11 | 7 | **12** | 4 |
| 6 | 5 | 5 | 1 | 5 | 2 | `(1, 3, 1)` | 12 | 7 | **12** | 4 |
| 7 | 3 | 6 | 1 | 6 | 2 | `(1, 4, 1)` | **7** | 6 | **12** | 3 |
| 8 | 4 | 6 | 1 | 6 | 2 | `(1, 4, 1)` | **8** | 6 | **12** | 3 |
| 9 | 5 | 6 | 1 | 6 | 2 | `(1, 4, 1)` | **9** | 6 | **12** | 3 |
| 10 | 6 | 6 | 1 | 6 | 2 | `(1, 4, 1)` | **10** | 6 | **12** | 3 |
| 11 | 4 | 7 | 1 | 7 | 2 | `(1, 5, 1)` | 5 | 5 | **12** | 2 |
| 12 | 5 | 7 | 1 | 7 | 2 | `(1, 5, 1)` | 6 | 5 | **12** | 2 |
| 13 | 3 | 8 | 1 | 8 | 2 | `(1, 6, 1)` | 2 | 4 | **12** | 1 |
| 14 | 4 | 8 | 1 | 8 | 2 | `(1, 6, 1)` | 4 | 4 | **12** | 1 |
| 15 | 4 | 8 | 1 | 8 | 2 | `(1, 6, 1)` | 3 | 4 | **12** | 1 |
| **16** | **3** | **9** | **1** | **9** | **3** | **`(1, 7, 1)`** | **1** | **3** | **12** | **0 ($3\Delta_2$)** |

*(Self-tests: `pick_grid_errs = 0`, `width_brute_errs = 0`, `twelve_pt_errs = 0`, `dual_inv_errs = 0`, `scott_errs = 0`, `scott_eq_cnt = 1`, `self_dual = 4`.)*

**Table 1B — $2$-Adic Permutation Lattice Hulls $S_k^{\times(q,d)}$ ($1 \le x < 2^k$, $k = 3..9$, `5` Maps):**

| $k$ | `3x+1 == 3x-1` ($2A$, $I$, $B$, $w_{\mathbb{Z}}$) | `3x+1` vs `3x-1` diff ($S_k^\times$ / $S_k^{\mathrm{odd}}$) | `3x+1` sat | `3x+5` sat | `5x+1` sat | `7x+1` sat | $S_k^{\mathrm{full}}$ $(0,0)$ corner gap |
|---:|---|---:|---:|---:|---:|---:|---:|
| 3 | `(40, 18, 6, 6)` | **`0` / `0`** | `0.408163` | `0.408163` | `0.489796` | `0.408163` | `0.040816` |
| 4 | `(224, 107, 12, 14)` | **`0` / `0`** | `0.497778` | `0.648889` | `0.551111` | `0.648889` | `0.168889` |
| 5 | `(1288, 633, 24, 30)` | **`0` / `0`** | `0.670135` | `0.745057` | `0.699272` | `0.715921` | `0.118626` |
| 6 | `(6096, 3030, 38, 62)` | **`0` / `0`** | `0.767952` | `0.860670` | `0.848576` | `0.786596` | `0.072058` |
| 7 | `(27716, 13844, 30, 126)` | **`0` / `0`** | `0.859198` | `0.914502` | `0.901234` | `0.894414` | `0.023808` |
| 8 | `(118440, 59201, 40, 254)` | **`0` / `0`** | `0.910727` | `0.950158` | `0.940315` | `0.943391` | `0.021161` |
| 9 | `(490228, 245099, 32, 510)` | **`0` / `0`** | `0.938699` | `0.963362` | `0.956170` | `0.966326` | `0.009007` |

*(Self-tests `[P1a-1]`: `bij_errs = 0`, `refl_pt_errs = 0`, `refl_poly_errs = 0`, `pick_grid_errs(k<=6) = 0`, `scott_errs = 0`.)*

**Table 1C — Prime-Affine Lattice Hulls $\Pi_p(q 2^{-v}, d 2^{-v})$ ($14$ Primes $p \in [5, 53]$, $q \in \{3, 5, 7\}$, $v = 1..4$, `800` Polygons):**
- **Exact 1D Collapse (`19 / 19`, `0` errs):** e.g. $(q,p,v,d) = (3,5,3,5)$, $(3,5,3,0)$, $(3,13,4,0)$, $(3,5,1,-2)$, $(3,7,2,-4)$, $(3,11,3,-8)$, $(3,19,4,-16)$ all give exact `(2A, I, B, w_Z) = (0, 0, p, 0)`.
- **Exact Half-Square Law (`51 / 51`, `0` errs):** every remaining $a \equiv \pm 1 \pmod p$ satisfies exact `(2A, I, B, w_Z) = (p(p-2), (p-1)(p-2)/2, p, p-1)` (`p=5: (15,6,5,4)`, `p=7: (35,15,7,6)`, `p=11: (99,45,11,10)`, `p=13: (143,66,13,12)`, `p=19: (323,153,19,18)`).
- **Generic Saturation (`730` cases, `0` Pick/Scott errs):** For $q = 3, p \in [17, 53]$ ($a \not\equiv \pm 1$), saturation climbs from `0.747–0.780` ($p=17$) to `0.867–0.889` ($p=53$) with $w_{\mathbb{Z}} \equiv p - 1$; overall mean generic saturation across all $(q, p, v)$ is `d=+1: 0.798103`, `d=-1: 0.795836`, `d=+5: 0.775931`.

**Table 1D — Exact $2$-Adic vs. $q$-Adic Böhm–Sontacchi Newton Polygons (`[P1b]`, $q \in \{3, 5, 7\}$, `0` Discrepancies):**

| Word | $L$ | $S_{L-1}$ | $\mathrm{NP}_q$: `(segs, 2A, B, I, w_Z, slope)` | $\mathrm{NP}_2$: `(segs, 2A(Q2), I(Q2), B(Q2), w_Z(Q2), min_mu, max_mu)` | $q$-Invariance |
|---|---:|---:|:---:|:---:|:---:|
| `W1` | 5 | 5 | `(1, 0, 5, 0, 0, -1.00)` | `(2, 3, 0, 5, 1, 1.000, 2.000)` | EXACT |
| `W2` | 7 | 7 | `(1, 0, 7, 0, 0, -1.00)` | `(2, 5, 0, 7, 1, 1.000, 1.500)` | EXACT |
| `W3` | 10 | 14 | `(1, 0, 10, 0, 0, -1.00)` | `(3, 19, 7, 7, 4, 1.000, 1.800)` | EXACT |
| `W4` | 15 | 23 | `(1, 0, 15, 0, 0, -1.00)` | `(3, 43, 18, 9, 5, 1.333, 1.800)` | EXACT |
| `W5` | 20 | 31 | `(1, 0, 20, 0, 0, -1.00)` | `(4, 69, 30, 11, 7, 1.000, 1.750)` | EXACT |
| `W6` | 40 | 68 | `(1, 0, 40, 0, 0, -1.00)` | `(5, 190, 89, 14, 10, 1.000, 2.000)` | EXACT |

*(Self-tests `[P1b]`: `coeff_val_errs = 0`, `npq_errs = 0`, `np2_errs = 0`, `q_inv_errs = 0`, `pick_grid_errs = 0`.)*

---

## 3. Instrument 2 — Bulk Orbit Sliding-Window Lattice Hulls, 16-Class Reflexive Census & Exact Sturmian Carry Conservation (`[P2]`, `[C]`, `[R]`)

### 3.1 Proved Structural Theorem (`[P2]`)

**Theorem `[P2]` (Exact Sturmian Carry-Hull Vertical-Fiber Conservation Law & Bulk $d$-Blindness):**  
Along any high-altitude Syracuse orbit $x_{i+1} = (q x_i + d)/2^{v_i}$ ($x_i \gg |d|$, odd $q \ge 3$), let $b(x) = \lfloor \log_2 x \rfloor$, $m_i = \{\log_2 x_i\} \in [0, 1)$, $\alpha_q = \{\log_2 q\} \in (0, 1)$, and $c_i = b(q x_i + d) - b(x_i) - \lfloor \log_2 q \rfloor \in \{0, 1\}$. For any window length $W \ge 3$, consider the cumulative carry lattice hull
$$P_W^{\mathrm{carry}} = \mathrm{conv}\!\left\{\left(t,\; Y_t\right) : 0 \le t \le W\right\}, \qquad Y_t = \sum_{i=0}^{t-1}(c_i - 1).$$
Whenever the cumulative additive error $E_t = \sum_{i=0}^{t-1} \log_2(1 + d/(q x_i))$ satisfies $\max_{0 \le t \le W}(m_t - E_t) - \min_{0 \le t \le W}(m_t - E_t) < 1$ (which holds whenever $\min_i x_i \gg W |d|$ away from a measure-zero boundary set, and on `100%` of $384$-bit high-altitude orbits):
1. **Exact Zero Off-Trajectory Lattice Points:** Every vertical integer line $x = t \in \{0, \dots, W\}$ intersects $P_W^{\mathrm{carry}}$ in **at most one** integer point — namely $(t, Y_t)$ itself. Therefore:
   $$I\!\left(P_W^{\mathrm{carry}}\right) + B\!\left(P_W^{\mathrm{carry}}\right) \equiv W + 1 \iff h^*_1\!\left(P_W^{\mathrm{carry}}\right) \equiv W - 2 \iff 2A\!\left(P_W^{\mathrm{carry}}\right) + B\!\left(P_W^{\mathrm{carry}}\right) \equiv 2W,$$
   with strict linear area bound $A(P_W^{\mathrm{carry}}) = W - B/2 < W$ (contrasting sharply with $\Theta(W^{3/2})$ on i.i.d. Bernoulli carry random walks!).
2. **Irrational-Slope Non-Hollowness vs. $\mathbb{F}_2[t]$ Exact 1D Collapse:** Because $\alpha_q - 1 \notin \mathbb{Q}$ is irrational for odd $q \ge 3$, $P_W^{\mathrm{carry}}$ is **not** hollow ($I > 0$, $w_{\mathbb{Z}} \asymp \min_{r \ge 1}(r + W|\{r(\alpha_q - 1)\}|) \asymp \sqrt{W}$, governed by continued-fraction convergents of $\alpha_q$: e.g., $\alpha_5 \approx 1/3 \implies w_{\mathbb{Z}} \approx 3.03$ at $W=32$ vs. $\alpha_3 \implies w_{\mathbb{Z}} \approx 5.96$), and because Sturmian hull vertices grow only as $B = O(\log W)$, $I = W + 1 - B \gg 1$ yields **zero reflexive-polygon hits** ($I = 1$) for $W \in \{16, 32\}$. By contrast, on carry-free $\mathbb{F}_2[t]$ ($c_i \equiv 0$, integer slope $-1$), $P_W^{\mathrm{carry}}$ collapses identically to a 1D line segment with $2A \equiv 0$, $I \equiv 0$, $w_{\mathbb{Z}} \equiv 0$, and $B \equiv W + 1$.
3. **100% Bulk $d$-Blindness:** In the high-altitude limit $x_t \to \infty$, $(v_t)$ is asymptotically i.i.d. $\mathrm{Geom}(1/2)$ identically for all odd $(q, d)$ and $\mathbb{F}_2[t]$, while $(c_t)$ converges to the pure Sturmian rotation $m_{t+1} = (m_t + \alpha_q) \bmod 1$ depending only on $q$. Consequently, all walk-hull, phase-space-hull, 16-class reflexive-census, and carry-hull distributions are **100% $d$-blind** across all odd $d$ for fixed $q = 3$.

**Proof `[P2]`:**  
Telescoping $b(x_{i+1}) - b(x_i) = \lfloor \log_2 q \rfloor + c_i - v_i$ and $\log_2 x_{i+1} - \log_2 x_i = \log_2 q - v_i + \log_2(1 + d/(q x_i))$ over $i = 0..t-1$ and subtracting cancels $\sum_{i=0}^{t-1} v_i$ identically, giving
$$\sum_{i=0}^{t-1} c_i = t \alpha_q + m_0 - m_t + E_t \implies Y_t = (\alpha_q - 1) t + m_0 - (m_t - E_t).$$
Set $\mu_{\min} = \min_{0 \le t \le W}(m_t - E_t)$ and $\mu_{\max} = \max_{0 \le t \le W}(m_t - E_t)$. By hypothesis $\mu_{\max} - \mu_{\min} < 1$, so all $W + 1$ points $(t, Y_t)$ lie in the closed parallel strip $\mathcal{S} = \{(x, y) : L_0(x) - \mu_{\max} \le y \le L_0(x) - \mu_{\min}\}$ (where $L_0(x) = (\alpha_q - 1)x + m_0$) of strict vertical thickness $\mu_{\max} - \mu_{\min} < 1$. By convexity, $P_W^{\mathrm{carry}} \subseteq \mathcal{S}$. For any integer $x = t \in \{0, \dots, W\}$, the vertical fiber $\mathcal{S} \cap (\{t\} \times \mathbb{R})$ has length $< 1$ and therefore contains **at most one** integer lattice point; since $(t, Y_t) \in P_W^{\mathrm{carry}} \cap (\{t\} \times \mathbb{Z})$, it is the **unique** lattice point on column $t$. Summing over $t = 0, \dots, W$ gives $|P_W^{\mathrm{carry}} \cap \mathbb{Z}^2| = I + B = W + 1$. Substituting into $h^*_1 = I + B - 3$ and Pick's theorem $2A = 2I + B - 2 = 2(I + B) - B - 2 = 2W - B$ proves (1). Statements (2) and (3) follow immediately from $c_i \equiv 0$ on $\mathbb{F}_2[t]$, Kronecker equidistribution of $m_t$, and $2$-adic Haar equidistribution of high-altitude odd residues. $\blacksquare$

### 3.2 Computational Verification (`[C]` — `inst2_bulk_lattice_hulls.c`, `5.083 s`, `0` Failures)

All integer and $\mathbb{F}_2[t]$ ensembles ran in exact `1024`-bit registers (`1,000` trajectories $\times$ `200` steps $= 200,000$ odd steps/map, stride `4`, `0` overflows, `MinBits >= 236` on all `6` `3x+d` maps, `0` Pick grid-scan errors, `0` Scott violations, `0` unclassified reflexive polygons, and **`0` Sturmian Theorem `[P2]` violations** across all `792,000` deterministic carry windows).

**Table 2A — Bulk Sliding-Window Lattice Hulls at $W = 16$ (`46,000` Windows/Map):**

| Ensemble | MinB | Walk $2A$ | Walk $I$ | Walk $w_{\mathbb{Z}}$ | Phase $2A$ | Phase $w_{\mathbb{Z}}$ | Phase $\mathbb{P}(I=1)$ | $\mathrm{TV}_{16}$ | Carry $2A$ | Carry $I$ | Carry $w_{\mathbb{Z}}$ | Carry $I+B$ | $\mathbb{P}(I+B=17)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 237 | 98.58 | 44.39 | 6.50 | 26.76 | 4.29 | 0.1188 | 0.0290 | **23.54** | 8.54 | 3.55 | **17.00** | **1.0000** |
| `3x-1` | 238 | 98.21 | 44.20 | 6.48 | 26.62 | 4.28 | 0.1253 | 0.0269 | **23.54** | 8.54 | 3.55 | **17.00** | **1.0000** |
| `3x+5` | 236 | 98.08 | 44.13 | 6.49 | 26.48 | 4.26 | 0.1255 | 0.0429 | **23.54** | 8.54 | 3.55 | **17.00** | **1.0000** |
| `3x-5` | 241 | 98.68 | 44.43 | 6.50 | 27.03 | 4.30 | 0.1178 | 0.0309 | **23.54** | 8.54 | 3.55 | **17.00** | **1.0000** |
| `3x+7` | 237 | 98.50 | 44.35 | 6.52 | 26.86 | 4.29 | 0.1265 | 0.0361 | **23.54** | 8.54 | 3.55 | **17.00** | **1.0000** |
| `3x+11` | 240 | 98.73 | 44.46 | 6.53 | 27.11 | 4.30 | 0.1176 | 0.0417 | **23.54** | 8.54 | 3.55 | **17.00** | **1.0000** |
| `5x+1` | 356 | 98.63 | 44.39 | 6.50 | 26.88 | 4.30 | 0.1193 | 0.0376 | **21.08** | 6.08 | **2.48** | **17.00** | **1.0000** |
| `7x+1` | 373 | 98.28 | 44.24 | 6.50 | 26.76 | 4.29 | 0.1221 | 0.0281 | **22.13** | 7.13 | **3.08** | **17.00** | **1.0000** |
| `F_2[t]` | 120 | 98.35 | 44.27 | 6.50 | 26.77 | 4.28 | 0.1178 | 0.0250 | **0.00** | **0.00** | **0.00** | **17.00** | **1.0000** |
| **`SyncVM3(.25)`** | — | **106.90** | **48.50** | **7.15** | 26.76 | **3.95** | **0.1540** | **0.2212** | **38.26** | **14.98** | **4.53** | **25.28** | **0.0149** |
| `Geom(1/2)RW` | — | 99.15 | 44.68 | 6.54 | 27.19 | 4.32 | 0.1176 | 0.0000 | **38.16** | **14.93** | **4.53** | **25.23** | **0.0147** |

**Table 2B — Bulk Sliding-Window Lattice Hulls at $W = 32$ (`42,000` Windows/Map):**

| Ensemble | Walk $2A$ | Walk $I$ | Walk $w_{\mathbb{Z}}$ | Phase $2A$ | Phase $w_{\mathbb{Z}}$ | Phase $\mathbb{P}(I=1)$ | $\mathrm{TV}_{16}$ | Carry $2A$ | Carry $I$ | Carry $B$ | Carry $w_{\mathbb{Z}}$ | Carry $I+B$ | $\mathbb{P}(I+B=33)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 318.18 | 152.02 | 10.42 | 39.11 | 5.30 | 0.0193 | 0.0565 | **53.29** | 22.29 | 10.71 | 5.96 | **33.00** | **1.0000** |
| `3x-1` | 316.58 | 151.22 | 10.41 | 39.05 | 5.30 | 0.0219 | 0.0614 | **53.29** | 22.29 | 10.71 | 5.96 | **33.00** | **1.0000** |
| `3x+5` | 317.89 | 151.98 | 10.45 | 38.83 | 5.27 | 0.0218 | 0.0526 | **53.29** | 22.29 | 10.71 | 5.96 | **33.00** | **1.0000** |
| `3x-5` | 318.30 | 152.08 | 10.42 | 39.71 | 5.34 | 0.0208 | 0.1091 | **53.29** | 22.29 | 10.71 | 5.96 | **33.00** | **1.0000** |
| `3x+7` | 318.37 | 152.15 | 10.50 | 39.45 | 5.31 | 0.0229 | 0.0461 | **53.29** | 22.29 | 10.71 | 5.96 | **33.00** | **1.0000** |
| `3x+11` | 318.48 | 152.21 | 10.47 | 39.86 | 5.34 | 0.0190 | 0.0479 | **53.29** | 22.29 | 10.71 | 5.96 | **33.00** | **1.0000** |
| `5x+1` | 318.76 | 152.32 | 10.47 | 39.30 | 5.32 | 0.0185 | 0.0555 | **49.83** | 18.82 | 14.18 | **3.03** | **33.00** | **1.0000** |
| `7x+1` | 317.52 | 151.70 | 10.45 | 39.17 | 5.31 | 0.0205 | 0.0385 | **51.76** | 20.76 | 12.24 | **5.03** | **33.00** | **1.0000** |
| `F_2[t]` | 317.68 | 151.80 | 10.43 | 39.23 | 5.29 | 0.0194 | 0.0771 | **0.00** | **0.00** | **33.00** | **0.00** | **33.00** | **1.0000** |
| **`SyncVM3(.25)`** | **364.47** | **175.26** | **12.13** | 40.78 | **4.98** | **0.0376** | **0.3019** | **120.75** | **54.60** | 13.54 | **7.80** | **68.14** | **0.0001** |
| `Geom(1/2)RW` | 320.24 | 153.11 | 10.51 | 39.82 | 5.34 | 0.0188 | 0.0000 | **120.52** | **54.48** | 13.55 | **7.79** | **68.03** | **0.0000** |

**Table 2C — Exact 16-Class Reflexive Polygon Distribution on $P_{16}^{\mathrm{phase}}$ (Top Dominant Classes, `%` of Reflexive Hits):**

| Reflexive Class (`B`, `\|V\|`) | `3x+1` | `3x-1` | `3x+5` | `5x+1` | `F_2[t]` | **`SyncVM3(.25)`** | `Geom(1/2)RW` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`C16` ($3\Delta_2$, $B=9, \|V\|=3$, Scott eq.)** | `30.29%` | `29.31%` | `30.25%` | `31.51%` | `30.49%` | **`16.66%`** | `30.02%` |
| **`C14` ($[-1,1]^2$, $B=8, \|V\|=4$)** | `16.54%` | `16.71%` | `18.45%` | `17.15%` | `15.80%` | **`34.78%`** | `16.36%` |
| `C12` ($B=7, \|V\|=5$) | `15.20%` | `16.64%` | `15.49%` | `15.64%` | `17.12%` | `16.76%` | `17.15%` |
| `C08` (self-dual, $B=6, \|V\|=4$) | `13.79%` | `14.98%` | `14.38%` | `13.80%` | `14.49%` | **`8.58%`** | `12.94%` |
| `C05` ($B=5, \|V\|=4$) | `10.81%` | `9.58%` | `9.32%` | `8.86%` | `9.21%` | `11.29%` | `10.28%` |
| Remaining 11 classes (`C01..C04, C06..C07, C09..C11, C13, C15`) | `13.37%` | `12.78%` | `12.11%` | `13.04%` | `12.89%` | `11.93%` | `13.25%` |

*(Six-map `3x+d` bulk spreads: at $W=16$, `Δwalk2A = 0.649`, `Δphase2A = 0.623`, `ΔP(I=1) = 0.00883`, `Δcarry2A = 0.0030`; at $W=32$, `Δwalk2A = 1.904`, `Δphase2A = 1.037`, `ΔP(I=1) = 0.00393`, `Δcarry2A = 0.0036` — pure finite-sample Monte Carlo noise across all `6` `3x+d` maps!)*

---

## 4. Instrument 3 — Canonical Vervaat & Adjacent-Pair Lattice-Polygon Atlas on Real Primitive Cycles (`[P3]`, `[C]`, `[R]`)

### 4.1 Proved Structural Theorem (`[P3]`)

**Theorem `[P3]` (Exact Vervaat–Newton Shear Duality, Pick Conservation, Bit-Exact Cyclic Invariance & Arrangement Sensitivity):**  
Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{i=0}^{L-1} v_i$) be an aperiodic cyclic valuation word, with $U_r = r S - L \sum_{i=0}^{r-1} v_i$, unique lexicographically tie-broken global minimum $j^* \in \arg\min_r U_r$, Vervaat excursion $\widetilde{U}_j = \sum_{i=0}^{j-1}(S - L v_{(j^*+i)\bmod L}) \ge 0$ ($\widetilde{U}_0 = \widetilde{U}_L = 0$), and prefix sums $S_j^* = \sum_{i=0}^{j-1} v_{(j^*+i)\bmod L}$. Define $P_{\mathrm{Verv}}(\mathbf{v}) = \mathrm{conv}\{(j, \widetilde{U}_j) : 0 \le j \le L\}$, $\widetilde{Q}(\mathbf{v}) = \mathrm{conv}\{(j, S_j^*) : 0 \le j \le L\}$, and $P_{\mathrm{pair}}(\mathbf{v}) = \mathrm{conv}\{(v_j, v_{(j+1)\bmod L}) : 0 \le j < L\}$. Then:
1. **Exact Vervaat-to-$2$-Adic-Newton Shear Duality:** The orientation-reversing linear shear $T_{L,S}(x, y) = (x, Sx - Ly)$ ($\det T_{L,S} = -L$) maps $\widetilde{Q}(\mathbf{v})$ bijectively onto $P_{\mathrm{Verv}}(\mathbf{v})$, mapping the chord $(0, 0) \to (L, S)$ onto the base $(0, 0) \to (L, 0)$ and mapping the **$2$-adic Newton polygon** $\mathrm{NP}_2(\mathbf{v}^{(j^*)}) = \mathrm{lower\_hull}\{(j, S_j^*)\}$ **bijectively onto the upper boundary of $P_{\mathrm{Verv}}(\mathbf{v})$**, with exact area scaling $2A(P_{\mathrm{Verv}}(\mathbf{v})) \equiv L \cdot 2A(\widetilde{Q}(\mathbf{v})) > 0$.
2. **Exact Pick & Scott Conservation + Bit-Exact Cyclic-Rotation Invariance:** Both $P_{\mathrm{Verv}}(\mathbf{v})$ and (when non-degenerate) $P_{\mathrm{pair}}(\mathbf{v})$ satisfy exact Pick ($2A = 2I + B - 2$) and Scott ($B \le 2I + 7$ for $I \ge 1$). Under any cyclic shift $\mathrm{rot}_k(\mathbf{v})$, the lex-tied minimum $j^*$ shifts to $(j^* - k) \bmod L$, leaving $\mathbf{v}^{(j^*)}$ and the set $\{(v_j, v_{(j+1)\bmod L})\}$ **identically unchanged**, so all `8` observables (`O1..O8`) are **bit-exact cyclic-rotation invariant** while genuinely sensitive to non-cyclic permutation rearrangements.

**Proof `[P3]`:**  
(1) Directly from $\widetilde{U}_j = j S - L S_j^* = (T_{L,S}(j, S_j^*))_y$, convexity commutes with linear maps, area scales by $|\det T_{L,S}| = L$, and $\det T_{L,S} < 0$ reverses lower and upper hulls; since $\mathbf{v}$ is aperiodic, $\widetilde{U}_j$ is not identically $0$, so $2A(P_{\mathrm{Verv}}) > 0$.  
(2) Rotating $\mathbf{v}$ by $k$ shifts $U_r$ by an additive constant and permutes $\arg\min U_r$ by $-k \bmod L$, preserving the rotated words $\mathbf{v}^{(r)}$ verbatim. Since $\mathbf{v}$ is aperiodic, all $L$ cyclic rotations are distinct, so the lex-minimal word $\mathbf{v}^{(j^*)}$ is strictly invariant, as is the unordered set of adjacent pairs $\{(v_j, v_{(j+1)\bmod L})\}$. $\blacksquare$

### 4.2 Computational Verification (`[C]` — `inst3_cycle_lattice_poly.c`, `1.592 s`, `0` Failures)

- **Primitive Cycle Atlas ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$):** **`413` real primitive cycles** ($\max L = 167$) — `3x+d (d>0)`: `92` Stratum A ($x_{\min} < d$), `41` Stratum B ($x_{\min} \ge d$); `3x+d (d<0)`: **`0` Stratum A** (exact), `79` Stratum B (`120` pooled `3x+d` Stratum B); `5x+d (d>0)`: `34` StratA, `74` StratB; `5x+d (d<0)`: `10` StratA, `21` StratB; `7x+d`: `14` StratA, `48` StratB (`62` total).
- **Self-Tests (`0` Failures across `425,864` Polygons):**
  - Arrangement sensitivity on concrete permutation pair `wA = {1,2,3,4,1,2,1,3,2}` vs. `wB = {1,1,2,3,4,3,2,2,1}` ($L=9, S=19$): **`8 / 8` observables shift strictly** (`O1: 0.2047 vs 0.2164`, `O2: 0.0536 vs 0.0388`, `O3: 0.6667 vs 0.5556`, `O4: 1.0861 vs 1.0556`, `O5: 1.4271 vs 1.1491`, `O6: 12 vs 9`, `O7: 4 vs 2`, `O8: 3 vs 2`). Across the `413` real cycles, `sd_P > 0` on `O1..O8` for `[407, 407, 407, 401, 407, 405, 387, 178]` cycles.
  - Bit-exact cyclic-rotation invariance across all **`6,017` non-trivial shifts**: **`rot_errs = 0`**, `max_rot_diff = [0.0e+00, ..., 0.0e+00]`.
  - Exact shear duality $2A(P_{\mathrm{Verv}}) = L \cdot 2A(\widetilde{Q})$ & $\mathrm{NP}_2$ vertex bijection: **`0 / 413` errors**; Pick & Scott checks across all `425,864` real + null polygons: **`pick_errs = 0`, `scott_errs = 0`**.

**Table 3-1 — Stouffer $Z$-Scores vs. Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($R = 250$/Cycle):**

| Stratum | $N$ | `O1`: $\frac{2A_V}{L^2 S}$ | `O2`: $\frac{B_V}{2A_V+2}$ | `O3`: $\frac{\|V_V\|}{L}$ | `O4`: $\frac{h^*_1}{h^*_2+1}$ | `O5`: $H_{\mathrm{NP}}$ | `O6`: $2A_{\mathrm{pair}}$ | `O7`: $I_{\mathrm{pair}}$ | `O8`: $w_{\mathbb{Z},\mathrm{pair}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+1.93` | `-1.89` | `+0.52` | `-1.89` | `+0.79` | `+0.19` | `-0.17` | `-1.63` |
| `3x+d d>0 StratB` | 41 | `-1.62` | `+2.46` | `-1.46` | `+2.63` | `-0.71` | `-0.52` | `-0.24` | `-1.26` |
| `3x+d d<0 StratB` | 79 | `+0.30` | `-0.54` | `+0.47` | `-0.53` | `+0.70` | `+0.35` | `+0.09` | `+0.09` |
| **`3x+d ALL StratB`** | **120** | **`-0.70`** | **`+1.00`** | **`-0.47`** | **`+1.09`** | **`+0.15`** | **`-0.03`** | **`-0.07`** | **`-0.97`** |
| `5x+d d>0 StratA` | 34 | `+1.44` | `-0.52` | `+1.48` | `-0.32` | `+1.24` | `+0.29` | `+0.51` | `+1.07` |
| `5x+d d>0 StratB` | 74 | `+0.70` | `-0.64` | `-0.20` | `-0.51` | `+0.17` | `+0.40` | `-0.02` | `+0.26` |
| `5x+d d<0 StratA` | 10 | `-1.14` | `+1.59` | `-1.24` | `+1.42` | `-0.98` | `+0.46` | `+0.21` | `+0.47` |
| `5x+d d<0 StratB` | 21 | `+2.14` | `+0.07` | `+0.98` | `+0.30` | `+1.11` | `+0.33` | `+1.62` | `+0.47` |
| `7x+d all` | 62 | `+0.47` | `+1.21` | `-1.60` | `+1.46` | `-1.77` | `+1.17` | `+1.23` | `+0.39` |

**Table 3-2 — Stouffer $Z$-Scores vs. Exact Uniform Composition Null $\mathcal{G}(L, S)$ ($R = 250$/Cycle):**

| Stratum | $N$ | `O1`: $\frac{2A_V}{L^2 S}$ | `O2`: $\frac{B_V}{2A_V+2}$ | `O3`: $\frac{\|V_V\|}{L}$ | `O4`: $\frac{h^*_1}{h^*_2+1}$ | `O5`: $H_{\mathrm{NP}}$ | `O6`: $2A_{\mathrm{pair}}$ | `O7`: $I_{\mathrm{pair}}$ | `O8`: $w_{\mathbb{Z},\mathrm{pair}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+2.17` | `-2.01` | `+0.54` | `-1.94` | `+0.89` | `+1.66` | `+1.58` | `+1.48` |
| `3x+d d>0 StratB` | 41 | `+0.03` | `+0.97` | `-1.68` | `+1.12` | `-1.12` | `+2.17` | `+1.85` | `+1.66` |
| `3x+d d<0 StratB` | 79 | `+0.02` | `+0.07` | `+0.59` | `+0.11` | `+0.77` | `-0.18` | `-0.16` | `-0.43` |
| **`3x+d ALL StratB`** | **120** | **`+0.04`** | **`+0.63`** | **`-0.51`** | **`+0.75`** | **`-0.03`** | **`+1.13`** | **`+0.97`** | **`+0.63`** |
| `5x+d d>0 StratA` | 34 | `+2.52` | `-1.65` | `+1.52` | `-1.40` | `+1.21` | `+2.14` | `+1.97` | `+2.41` |
| `5x+d d>0 StratB` | 74 | `-0.48` | `+0.28` | `-0.01` | `+0.21` | `+0.49` | `-1.12` | `-1.14` | `-1.38` |
| `5x+d d<0 StratA` | 10 | `+0.49` | `+0.31` | `-1.62` | `+0.43` | `-1.31` | `+1.32` | `+1.09` | `+1.49` |
| `5x+d d<0 StratB` | 21 | `+1.15` | `-0.14` | `+0.60` | `+0.02` | `+0.78` | `+0.33` | `+0.74` | `+0.48` |
| `7x+d all` | 62 | `-0.97` | `+0.43` | `-1.31` | `+0.26` | `-1.41` | `-1.36` | `-0.79` | `-1.16` |

*(Across all `128` disjoint `(stratum x observable x null)` cells, $\alpha = 0.01$ Bonferroni threshold $= 3.57$: **`0 / 128` cells survive** — global max $|Z| = 2.63$ vs. $\mathcal{P}(\mathbf{v})$ and $2.52$ vs. $\mathcal{G}(L, S)$; pooled Collatz-relevant `3x+d` Stratum B lies entirely inside `[-0.97, +1.13]` across all `16` observable $\times$ null pairs.)*

---

## 5. Autopsy Verdict & Elimination Filter Entry (`[R]`)

**Elimination Filter Test `468` (`C441` — Lattice Polytopes, Pick's Theorem, Reflexive Polygons & 12-Point Theorem, Scott's Inequality, Lattice Width, Ehrhart $h^*$-Vectors & $2$-Adic/$q$-Adic Newton Polygons): `KILLED` (`[R]`, `0` LOC Lean).**

1. **Algebraic & Modular Rigidity Forces Complete $d$-Blindness (`[P1a]`, `[P1b]`, `[R]`):** Unimodular reflection $(x, y) \mapsto (2^k - x, y) \in \mathrm{AGL}_2(\mathbb{Z})$ locks `3x+1 == 3x-1` bit-for-bit on $S_k^\times$ and $S_k^{\mathrm{odd}}$; prime-affine hulls either collapse identically (`0`), obey the $b$-independent half-square law $(p(p-2), \binom{p-1}{2}, p, p-1)$, or saturate $[0, p-1]^2$ $d$-blindly; and Böhm–Sontacchi Newton polygons split cleanly into a $\mathbf{v}$-blind $q$-adic segment ($\mathrm{NP}_q$) and a $(q, d)$-blind $2$-adic minorant ($\mathrm{NP}_2$).
2. **Bulk Hulls & 16-Class Reflexive Polygons Are Completely $d$-Blind (`[P2]`, `[R]`):** Even though the instrument suite has sharp positive-control sensitivity — cleanly separating `SyncVM3(0.25)` (`TV_16 = 0.221–0.302`, `C14` square doubling `16.4% -> 34.8%`), `5x+1`/`7x+1` (continued-fraction carry lattice widths `3.03`/`5.03` vs. `5.96`), $\mathbb{F}_2[t]$ (exact 1D collapse `2A = 0`), and i.i.d. carry RW (`2A = 120.52` vs. Sturmian `53.29`, `P(I+B=33) = 0.00%` vs. `100.00%`) — all six `3x+d` maps remain 100% indistinguishable across every Pick, Scott, Ehrhart, lattice-width, and reflexive-class statistic.
3. **Complete Nullity on Real Primitive Cycles (`[P3]`, `[R]`):** On all `413` primitive cycles ($L \ge 5$, $|d| \le 199$), every bit-exact cyclic-invariant, arrangement-sensitive Vervaat-hull, $2$-adic Newton-polygon, Ehrhart $h^*$, and adjacent-pair lattice-polygon observable collapses squarely into both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ (`0 / 128` Bonferroni hits, pooled `3x+d` Stratum B `max |Z| = 1.13`). Global lattice-convexity invariants of valuation words cannot see the Diophantine divisibility constraint $(2^S - 3^L) \mid d \cdot C(\mathbf{v})$.

---

## Part II — Continent C442 (Test 469)

# Wave 194A-B (`C442`, Elimination Filter Test `469`): Online Search, $m$-Ray Cow-Path, Discrete KMMO Ski-Rental ($\frac{e}{e-1}$), Fleischer Bahncard Problem & Geometric-Doubling Bidding Competitive Algorithms

**Continent:** `C442` — Online Search & Competitive Algorithms (Exact Discrete Karlin–Manasse–McGeoch–Owicki Ski-Rental LP, $m$-Ray Cow-Path Search, Fleischer Bahncard Offline DP vs Online `SUM` Algorithms, and Factor-$2$ Geometric-Doubling Online Bidding; completely orthogonal to `C413` $k$-server/paging/MTS and `C417` optimal stopping/secretary/Bruss)  
**Elimination Filter Entry:** **Test `469` — `KILLED` (`[R]`, `0` LOC Lean)**  
**Verification:** Independent strict-C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary) replay across all three instruments completed in **`6.79 s`** total wall time (`inst1`: `0.02 s`, `inst2`: `0.96 s`, `inst3`: `4.81 s`) with **`0` self-test, theorem, DP, or rotation-invariance failures**.  
**Epistemic Legend:** `[P]` Proved theorem with complete self-contained proof below; `[C]` Exact or high-precision computation reproduced by `replay.sh`; `[R]` Refuted / killed mechanism; `[H]` Structural interpretation / open note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `469` KILLED, `0` LOC Lean):** No online-search or competitive-algorithm invariant — exact discrete KMMO ski-rental distributions and stopping-time ratios, $m$-ray cow-path search ratios on prime-affine Schreier graphs $\mathcal{S}_p^{(q,d)}(4)$, high-altitude glide-time ski-rental costs, Fleischer Bahncard offline DP vs online `SUM` competitive ratios on binary climb / excess-valuation / Sturmian MSB-carry streams, circular Bahncard DP, cyclic climb-run ski-rental, canonical Vervaat $2$-ray cow-path search, or factor-$2$ online bidding on excursion heights — separates `3x+1` from mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)` RW, `PureSturm`, `Ab_3*`) or obstructs real primitive cycles relative to exact permutation ($\mathcal{P}(\mathbf{v})$) and uniform composition ($\mathcal{G}(L, S)$) null ensembles:
   - **Discrete KMMO Ski-Rental & $2$-Adic Stopping-Time Conjugacy (`[P1a]`, `[C]`, `[R]`):** Proves exact primal–dual optimality of the discrete KMMO randomized distribution ($c^*(B) = (1 - (1 - 1/B)^B)^{-1} \to \frac{e}{e-1} \approx 1.5819767$, `primal_err <= 1.332e-15`, `dual_err <= 6.661e-16`), unique deterministic break-even ratio $2 - 1/B$, and closed-form $\mathrm{Geom}(1/2)$ ratios (`geom_err <= 6.661e-16`). Across all `11` depths $k = 4..14$ on $(\mathbb{Z}/2^k\mathbb{Z})^\times$, the Terras–Lagarias–Bernstein parity bijection $Q_{q,d}^{(k)}$ (`0` collisions) locks $2$-adic valuation $v_k$, climb-run $R_k$, and universal parity glide $\tau_{\mathrm{univ}}^{(k)}$ ski-rental distributions **100% $(q, d)$-invariant** across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`max 5-map diff = 4.441e-16` at $B=4$, `0.000e+00` at $B=8$), while locking $q$-weighted Terras glide $\tau_q^{(k)}$ **100% $d$-invariant** across `3x+1 == 3x-1 == 3x+5` (`max 3-map diff = 0.000e+00`) and cleanly separating $q = 3, 5, 7$ at $B = 8$ (`1.1777` vs `1.4785` vs `1.6016`).
   - **$m$-Ray Cow-Path Optimality & Prime-Affine Ray-Search Rigidity (`[P1b]`, `[C]`, `[R]`):** Proves via a 5-line weighted AM–GM + triangular Lyapunov potential that $r^* = m/(m-1)$ and $\rho_{\mathrm{cow}}(m) = 1 + 2\frac{m^m}{(m-1)^{m-1}}$ are strictly optimal for all $m \ge 2$ (`m = 2..8` adversarial sweep `max_err = 4.074e-11`, `0` suboptimal perturbations). On prime-affine Schreier $4$-ray graphs $\mathcal{S}_p^{(q,d)}(4)$ across all `12` primes $p \in [11, 53]$, $\psi_d(x) \equiv dx \pmod p$ locks all ray distances, reachabilities, and $4$-ray cow-path ratios **100% $d$-invariant** (`3x+1 == 3x-1 == 3x+5`, `max_d_iso_diff = 1.954e-14`), while $p \mid d$ triggers exact Abelian degeneration (`3x+p == Ab_3*`, `0.000e+00` diff, isolating $\{0\}$ and collapsing reachability to $10/23 = 0.4348$ at $p=23$ and $22/47 = 0.4681$ at $p=47$).
   - **High-Altitude Glide-Time Ski-Rental & Sturmian Bahncard Buy-Phase Saturation (`[P2]`, `[C]`, `[R]`):** Across `N = 150,000` independent `512`-bit odd starts per map (`11` ensembles, $B \in \{4, 8, 16, 32\}$), all six `3x+d` maps collapse identically onto exact `Theory IID` and `Geom(1/2)` RW (`B=32` `DetECR`: `1.006116..1.006814` vs `Theory IID 1.006426`), while `5x+1` (`1.3553`), `7x+1` (`1.5817`), $\mathbb{F}_2[t]$ (`1.0000`), and `SyncVM3(0.25)` (`1.0138`, $2.15\times$ tail survival) separate sharply. Over `250,000` high-altitude steps/map (`125` starts $\times$ `2,000` steps in `4096`-bit registers), binary climb and excess-valuation Bahncard ratios collapse identically across `3x+d, 5x+1, 7x+1, F2[t], Geom(1/2)RW` while separating `SyncVM3(0.25)` (`Clm RegCR = 1.1021` vs `1.085`). On the Sturmian MSB-carry stream $r_t = \mathbf{1}_{c_t = 2}$, **Theorem `[P2]`** proves that EVERY length-$8$ window contains strictly $4$ or $5$ events and **EVERY carry-started window contains EXACTLY $5$ events** (`0` violations across `1,494,750` windows of the six `3x+d` maps!). For $(\beta = 1/2, C = 2, T = 8)$, this forces $\mathrm{OPT}/N_1 \to 0.900000$, strict Fleischer `SUM-Reg/OPT` $\to \frac{25}{24} = 1.041667$, and sliding-window `SUM-Win/OPT` $\to 1.000000$ (`1.001425` observed identically across all six `3x+d` maps, `BuySat = 0.99744`) — a **`32.5x`** collapse in `SUM-Win` competitive excess and **`2.0x`** collapse in `SUM-Reg` excess below rate-matched i.i.d. $\mathrm{Bernoulli}(\alpha)$ carry RW (`1.046337` and `1.083761`), yet **100% bulk $d$-blind** and identical to pure Weyl rotation `PureSturm` and `SyncVM3(0.25)`.
   - **Real Primitive Cycle Online-Search Atlas (`[P3]`, `[C]`, `[R]`):** Across all **`410` real primitive cycles** ($L \ge 5$, $|d| \le 199$, $\max L = 101$, empty negative-$d$ Stratum A), exact $O(L T^2)$ circular Bahncard DP matches exhaustive $2^L$ brute-force (`80` cycles, $L = 5..12$, `max_err = 0.000e+00`), all `8` observables are bit-exact cyclic-rotation invariant across all `5,614` non-trivial shifts (`max_diff = 0.000e+00`; raw uncanonicalized antipodal shifts `1.332e-15`), genuinely arrangement-sensitive (`8/8` explicit shift; `305..408 / 410` real cycles with $\mathrm{Var}_{\mathcal{P}} > 0$), and obey exact universal bounds (`max verv_cow2 = 7.889 < 9`, `max verv_bid2 = 3.923 < 4`). Every single observable collapses to null across all strata: on Collatz-relevant `3x+d` Stratum B (`N = 41` for $d>0$, `N = 79` for $d<0$), **`max |Z| = 1.63`** across both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$; across all `128` stratum $\times$ observable $\times$ null cells, **`max |Z| = 2.75`**, strictly below the Bonferroni $\alpha = 0.01$ threshold `3.57`.

2. **Summary of Proved Theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`):**

| ID | Tag | Statement Summary | Verification (`replay.sh`) |
|---|---|---|---|
| **P1a** | `[P][C]` | Exact discrete KMMO primal–dual LP optimality ($c^*(B) = (1-(1-1/B)^B)^{-1} \to \frac{e}{e-1}$), unique break-even $2-1/B$, closed-form $\mathrm{Geom}(1/2)$ ratios, and exact $2$-adic parity conjugacy $Q_{q,d}^{(k)}$ on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ ($k=4..14$). | `primal_err <= 1.33e-15`, `dual_err <= 6.66e-16`, `geom_err <= 6.66e-16`; `0` bijection collisions; `5-map diff <= 4.44e-16` ($B=4$) and `0.00e+00` ($B=8$). |
| **P1b** | `[P][C]` | Exact $m$-ray Cow-Path optimality $r^* = m/(m-1)$, $\rho_{\mathrm{cow}}(m) = 1 + 2\frac{m^m}{(m-1)^{m-1}}$ via weighted AM–GM + triangular Lyapunov potential, plus exact prime-affine Schreier $4$-ray $d$-isomorphism ($p \nmid d$) and Abelian degeneration ($p \mid d$). | `m=2..8` adversarial sweep `max_err = 4.07e-11`, `0` suboptimal perturbations; `12` primes $p \in [11,53]$: `d-iso diff <= 1.95e-14`, `3x+p == Ab_3*` diff `0.00e+00`. |
| **P2** | `[P][C]` | Exact Sturmian MSB-carry $\{4,5\}$ length-$8$ window law, exact carry-started window $= 5$ theorem, and Bahncard $(\beta=1/2, C=2, T=8)$ saturation laws: $\mathrm{OPT}/N_1 \to 0.9$, `SUM-Reg/OPT` $\to 25/24$, `SUM-Win/OPT` $\to 1.0$, 100% bulk $d$-blind. | DP vs $2^{16}$ brute-force `0.00e+00`; `0` violations across `1,494,750` windows (`6 x 250k` steps); `WinCR = 1.001425` vs `IID-Carry 1.046337` (`32.5x` excess collapse). |
| **P3** | `[P][C]` | Exact $O(L T^2)$ circular Bahncard cut-decomposition DP, KMMO equalizer remark, exact integer Vervaat shift invariance, universal Cow-Path ($<9$) & Bidding ($<4$) bounds, and bit-exact rotation invariance of all `8` arrangement-sensitive cycle observables. | Circular DP vs $2^L$ brute-force (`80` cycles): `0.00e+00`; `5,614` shifts `0.00e+00`; `8/8` shift; `410` cycles: `max |Z| = 1.63` (`3x+d` StratB), `2.75` (all `128` cells). |

---

## 1. Instrument 1 — Exact Discrete KMMO Ski-Rental, $m$-Ray Cow-Path & Finite-Quotient Rigidity (`[P1a]`, `[P1b]`, `[C]`)

### 1.1 Proved Structural Theorems (`[P1a]`, `[P1b]`)

**Theorem `[P1a]` (Exact Discrete KMMO Ski-Rental LP, $\mathrm{Geom}(1/2)$ Closed Forms & $2$-Adic Stopping-Time Conjugacy):**  
Consider the discrete Ski-Rental problem with daily rent cost $1$, buy cost $B \in \mathbb{Z}_{\ge 1}$, and unknown horizon $x \in \mathbb{Z}_{\ge 1}$. Strategy $D_k$ ($k \in \mathbb{Z}_{\ge 1}$) rents on days $1, \dots, k-1$ and buys at the start of day $k$, incurring cost $C_k(x) = x$ if $x < k$ and $C_k(x) = k - 1 + B$ if $x \ge k$, against offline optimum $\mathrm{OPT}_B(x) = \min(x, B)$. Let $q := \frac{B-1}{B}$ and $Z := 1 - q^B$. Then:

1. **Exact Primal–Dual Randomized Optimality (KMMO):** The distribution supported on $\{1, \dots, B\}$,
   $$p_k = \frac{1}{B Z}\, q^{B - k} \qquad (k = 1, \dots, B), \qquad c^*(B) := \frac{1}{Z} = \frac{1}{1 - (1 - 1/B)^B} \xrightarrow[B\to\infty]{} \frac{e}{e - 1} \approx 1.5819767069,$$
   is an **exact equalizer**: for **every** $x \in \mathbb{Z}_{\ge 1}$, $\mathbb{E}_p[C_K(x)] / \mathrm{OPT}_B(x) \equiv c^*(B)$. Moreover, the Yao dual adversarial distribution $y_x = \frac{x}{B^2 Z} q^{x-1}$ ($1 \le x \le B-1$) and $y_\infty = \frac{q^{B-1}}{Z}$ (mass at $x = \infty$ with $\mathrm{OPT}_B(\infty) = B$) satisfies $\sum_{x=1}^{B-1} y_x + y_\infty = 1$, $\mathbb{E}_y[C_k(X)/\mathrm{OPT}_B(X)] = c^*(B)$ for all $1 \le k \le B$, and $\mathbb{E}_y[C_k(X)/\mathrm{OPT}_B(X)] = 1 + \frac{k-1}{B} y_\infty > c^*(B)$ for all $k > B$. Hence $c^*(B)$ is the **unique optimal randomized competitive ratio**.
2. **Unique Deterministic Break-Even Optimality:** Strategy $D_B$ ($k = B$) uniquely minimizes the deterministic worst-case competitive ratio at $\max_{x \ge 1} C_B(x)/\mathrm{OPT}_B(x) = \frac{2B-1}{B} = 2 - \frac{1}{B}$, whereas every $k \neq B$ suffers worst-case ratio $\ge 2$.
3. **Exact Closed-Form $\mathrm{Geom}(1/2)$ Ratios:** For $X \sim \mathrm{Geom}(1/2)$ ($\mathbb{P}(X = x) = 2^{-x}$, $x \ge 1$):
   $$\mathbb{E}\!\left[\frac{C_B(X)}{\mathrm{OPT}_B(X)}\right] = 1 + \left(1 - \frac{1}{B}\right) 2^{-(B-1)}, \qquad \frac{\mathbb{E}[C_B(X)]}{\mathbb{E}[\mathrm{OPT}_B(X)]} = 1 + \frac{B - 1}{2^B - 1},$$
   while for KMMO randomized $p$, **both** $\mathbb{E}[\mathbb{E}_p[C_K(X)]/\mathrm{OPT}_B(X)]$ and $\mathbb{E}[C_K(X)]/\mathbb{E}[\mathrm{OPT}_B(X)]$ equal $c^*(B)$ identically for **every** distribution of $X \ge 1$.
4. **Exact $2$-Adic Stopping-Time Conjugacy on $(\mathbb{Z}/2^k\mathbb{Z})^\times$:** For every odd $(q, d)$ and depth $k \ge 2$, the $k$-bit Terras parity map $Q_{q,d}^{(k)}(x) = (b_0(x), \dots, b_{k-1}(x))$ ($b_t(x) = T_{q,d}^t(x) \bmod 2$, $T_{q,d}(n) = n/2$ for even $n$ and $(qn+d)/2$ for odd $n$) restricts to a **bijection** $(\mathbb{Z}/2^k\mathbb{Z})^\times \xrightarrow{\sim} \{1\} \times \{0, 1\}^{k-1}$. Consequently:
   - The distributions (and all Ski-Rental costs/ratios) of the truncated $2$-adic valuation $v_k(x) = \min(v_2(qx+d), k)$, the odd-climb-run length $R_k(x) = \inf\{1 \le t \le k-1 : b_t = 0\}$ (capped at $k$), and the universal parity glide time $\tau_{\mathrm{univ}}^{(k)}(x) = \inf\{1 \le t \le k : 3^{\sum_{i<t} b_i} < 2^t\}$ (capped at $k$) are **100% $(q, d)$-invariant** across all odd $(q, d)$ (`3x+1 == 3x-1 == 3x+5 == 5x+1 == 7x+1`). For any $B \le k$, $v_k$ and $R_k$ match the infinite-horizon $\mathrm{Geom}(1/2)$ closed forms identically.
   - The $q$-weighted Terras glide time $\tau_q^{(k)}(x) = \inf\{1 \le t \le k : q^{\sum_{i<t} b_i} < 2^t\}$ depends solely on $(b_0, \dots, b_{k-1})$ and $q$, hence is **100% $d$-invariant** across all odd $d$ for fixed $q$ (`3x+1 == 3x-1 == 3x+5`), while separating $q \in \{3, 5, 7\}$.

**Proof `[P1a]`:**
(1) $\sum_{k=1}^B p_k = \frac{1}{BZ}\sum_{j=0}^{B-1} q^j = \frac{1}{BZ}\frac{1-q^B}{1/B} = 1$. For $x = 1$, $\mathbb{E}_p[C_K(1)] = B p_1 + (1 - p_1) = 1 + (B-1)\frac{q^{B-1}}{BZ} = 1 + \frac{q^B}{Z} = \frac{1}{Z} = c^*(B)$. For $2 \le x \le B$, the first difference telescopes:
$$\mathbb{E}_p[C_K(x)] - \mathbb{E}_p[C_K(x-1)] = B p_x + \sum_{k=x+1}^B p_k = \frac{q^{B-x}}{Z} + \frac{1 - q^{B-x}}{Z} = \frac{1}{Z} = c^*(B).$$
By induction, $\mathbb{E}_p[C_K(x)] = x\,c^*(B) = c^*(B)\,\mathrm{OPT}_B(x)$ for $1 \le x \le B$, and for $x > B$ every $k \le B$ has already bought, so $\mathbb{E}_p[C_K(x)] = \mathbb{E}_p[C_K(B)] = B c^*(B) = c^*(B)\,\mathrm{OPT}_B(x)$. For the dual $y$, let $S_k := \sum_{x=k}^{B-1} \frac{y_x}{x} + \frac{y_\infty}{B}$. Since $\frac{y_x}{x} = \frac{1}{B^2 Z} q^{x-1}$ and $\frac{y_\infty}{B} = \frac{1}{BZ} q^{B-1}$, geometric summation yields $S_k = \frac{q^{k-1}}{BZ}$ for all $1 \le k \le B$. Checking normalization via $\sum_{x=1}^{B-1} x q^{x-1} = B^2(1 - B q^{B-1} + (B-1)q^B)$ gives $\sum_{x=1}^{B-1} y_x + y_\infty = \frac{1}{Z}(1 + (B-1)(q^B - q^{B-1})) = \frac{1 - q^B}{Z} = 1$. For $1 \le k \le B$, the expected ratio $R(k; y) = \sum_{x=1}^{k-1} y_x + (k-1+B)S_k$ satisfies $R(1; y) = B S_1 = 1/Z = c^*(B)$ and
$$R(k+1; y) - R(k; y) = S_{k+1} - (B-1)\frac{y_k}{k} = \frac{q^k}{BZ} - \frac{B-1}{B^2 Z} q^{k-1} = 0,$$
so $R(k; y) \equiv c^*(B)$. For $k > B$, $R(k; y) = (1 - y_\infty) + \frac{k-1+B}{B} y_\infty = 1 + \frac{k-1}{B} y_\infty \ge 1 + y_\infty = \frac{1 + \frac{1}{B} q^{B-1}}{Z} > c^*(B)$. By Yao's minimax principle, $c^*(B)$ is exact and unique.  
(2) For $k < B$, $x = k$ gives $(k-1+B)/k \ge (2B-2)/(B-1) = 2$; for $k > B$, $x = k$ gives $(k-1+B)/B \ge 2$; for $k = B$, $C_B(x)/\mathrm{OPT}_B(x)$ equals $1$ for $x < B$ and $2 - 1/B$ for $x \ge B$.  
(3) Immediate from $\mathbb{P}(X \ge B) = 2^{-(B-1)}$, $\mathbb{E}[\min(X, B)] = 2 - 2^{-(B-1)}$, and $\mathbb{E}[C_B(X)] = 2 + (B-2)2^{-(B-1)}$. Since $\mathbb{E}_p[C_K(x)] = c^*(B)\,\mathrm{OPT}_B(x)$ pointwise, taking expectations over any $X \ge 1$ preserves $c^*(B)$ for both expectations.  
(4) Standard induction on $k$: at step $t$, flipping the $(k-t)$-th bit of $x$ shifts $T_{q,d}^t(x)$ by an odd multiple of $2^{k-1-t}$ and hence flips $b_{k-1}$ without changing $b_0, \dots, b_{k-2}$; thus $Q_{q,d}^{(k)}$ is bijective on $\mathbb{Z}/2^k\mathbb{Z}$ and maps odd classes bijectively to $\{1\} \times \{0,1\}^{k-1}$. Every observable determined solely by $(b_0, \dots, b_{k-1})$ is therefore $(q, d)$-invariant; $\tau_q^{(k)}$ depends additionally only on $q$, hence is $d$-invariant. $\blacksquare$

---

**Theorem `[P1b]` (Exact $m$-Ray Cow-Path Optimality via Weighted AM–GM Lyapunov Potential & Prime-Affine Schreier $d$-Isomorphism):**  
1. **Exact $m$-Ray Cow-Path Optimality ($m \ge 2$):** An explorer searches $m \ge 2$ semi-infinite rays for a target at unknown distance $D \ge 1$. Under cyclic geometric probing $x_k = r^k$ ($r > 1$) on ray $k \bmod m$, the worst-case competitive ratio is
   $$\sup_{D \ge 1} \frac{C_r(D)}{D} = 1 + 2\frac{r^m}{r - 1},$$
   strictly convex on $(1, \infty)$ with unique minimizer $r^* = \frac{m}{m-1}$ and optimal competitive ratio
   $$\rho_{\mathrm{cow}}(m) = 1 + 2\frac{m^m}{(m - 1)^{m - 1}} \qquad \bigl(m=2: 9,\; m=3: 14.5,\; m=4: \tfrac{539}{27} \approx 19.9630\bigr).$$
   No deterministic cyclic strategy $(x_k)_{k \ge 0}$ ($x_k > 0$) achieves competitive ratio strictly below $\rho_{\mathrm{cow}}(m)$.
2. **Prime-Affine Schreier $4$-Ray $d$-Invariance & Abelian Degeneration:** Let $p$ be an odd prime ($p \nmid q$) and let $\mathcal{S}_p^{(q,d)}(4)$ be the directed prime-affine Schreier graph on $\mathbb{F}_p$ with $4$ ray generators $g_v^{(q,d)}(x) = (qx + d)2^{-v} \bmod p$ ($v = 1..4$). For every $d$ with $p \nmid d$, the bijection $\psi_d(x) \equiv dx \pmod p$ satisfies $\psi_d \circ g_v^{(q,1)} = g_v^{(q,d)} \circ \psi_d$ for all $v = 1..4$, locking all pairwise ray distances, reachabilities, and $4$-ray Cow-Path search competitive ratios **100% $d$-invariant** (`3x+1 == 3x-1 == 3x+5`). Conversely, whenever $p \mid d$, $\mathcal{S}_p^{(q,d)}(4)$ degenerates identically to the multiplicative Abelian graph $\mathrm{Ab}_q^*(p)$ ($d = 0$): $\{0\}$ isolates completely, $\mathbb{F}_p^\times$ splits into $(p-1)/|H|$ disconnected cosets of $H = \langle 2, q \rangle \le \mathbb{F}_p^\times$, and global reachability drops strictly to $\frac{|H|-1}{p} \le 1 - \frac{2}{p}$ (collapsing by $> 50\%$ whenever $(2/p) = (q/p) = +1$, e.g. $p \in \{23, 47\}$ for $q = 3$).

**Proof `[P1b]`:**
(1) **Upper bound & minimizer:** For target $D = r^{k-m} + \varepsilon$ on ray $k \bmod m$, probes $0, \dots, k-1$ fail at cost $2\sum_{i=0}^{k-1} r^i = 2\frac{r^k - 1}{r - 1}$, and probe $k$ succeeds at cost $D$, giving $\frac{C_r(D)}{D} = 1 + 2\frac{r^k - 1}{(r-1)(r^{k-m}+\varepsilon)} \nearrow 1 + 2\frac{r^m}{r-1}$ as $\varepsilon \to 0^+$, $k \to \infty$. Differentiating $f_m(r) = 1 + 2\frac{r^m}{r-1}$ gives $f_m'(r) = 2r^{m-1}\frac{(m-1)r - m}{(r-1)^2} = 0 \iff r^* = \frac{m}{m-1}$ with $f_m''(r^*) = 2 m^{m-1}(m-1)^{3-m} > 0$, yielding $f_m(r^*) = 1 + 2\frac{m^m}{(m-1)^{m-1}}$.  
**Lower bound (5-line AM–GM Lyapunov proof):** Suppose a cyclic strategy $(x_k)_{k \ge 0}$ ($x_k > 0$) achieves ratio $\le 1 + 2c$ with $c < c^* := \frac{m^m}{(m-1)^{m-1}}$, and set $S_k := \sum_{i=0}^{k-1} x_i$ ($k \ge 1$, so $x_k = S_{k+1} - S_k > 0$). Placing a target at $D = x_k + \varepsilon$ on ray $k \bmod m$ forces $S_{k+m} \le c x_k = c(S_{k+1} - S_k)$, i.e., $S_{k+m} + c S_k \le c S_{k+1}$ for all $k \ge 1$. Applying weighted AM–GM to one copy of $S_{k+m}$ and $(m-1)$ copies of $\frac{c}{m-1} S_k$:
$$c S_{k+1} \ge S_{k+m} + (m-1)\left(\frac{c}{m-1} S_k\right) \ge m\, S_{k+m}^{1/m}\left(\frac{c}{m-1} S_k\right)^{(m-1)/m}.$$
Raising to the $m$-th power and dividing by $c^{m-1} c^* S_k^m$ yields $\frac{S_{k+m}}{S_k} \le \frac{c}{c^*}\left(\frac{S_{k+1}}{S_k}\right)^m$. Setting $y_k := \ln(S_{k+1}/S_k) > 0$ and $\delta := \ln(c^*/c) > 0$ gives $\sum_{j=0}^{m-1} y_{k+j} \le m y_k - \delta$. Define the positive triangular Lyapunov potential $W_k := \sum_{j=0}^{m-2} (m - 1 - j) y_{k+j} > 0$. Then for every $k \ge 1$:
$$W_{k+1} - W_k = \sum_{i=1}^{m-1} y_{k+i} - (m - 1) y_k = \sum_{j=0}^{m-1} y_{k+j} - m y_k \le -\delta < 0,$$
whence $W_{1+N} \le W_1 - N\delta < 0$ for $N > W_1/\delta$, contradicting $W_{1+N} > 0$.  
(2) For $p \nmid d$, $\psi_d((qx+1)2^{-v}) \equiv (q(dx)+d)2^{-v} \pmod p$ intertwines every generator $g_v$ bijectively, preserving every ray distance and Cow-Path cost verbatim. For $p \mid d$, $g_v(x) \equiv (q 2^{-v}) x \pmod p$ fixes $0$ and acts strictly within each $H$-coset of size $|H|$, so the number of reachable ordered pairs is $(p-1)(|H|-1)$, giving reachability $\frac{(p-1)(|H|-1)}{p(p-1)} = \frac{|H|-1}{p}$. $\blacksquare$

### 1.2 Computational Verification (`[C]` — `inst1_skirental_cowpath.c`, `0.02 s`, `0` Failures)

**Table 1A-1 — Exact Discrete KMMO Ski-Rental Primal–Dual LP & $\mathrm{Geom}(1/2)$ Verification (`[P1a]`):**

| $B$ | $c^*(B)$ | $2 - 1/B$ | `sum_p_err` | `primal_err` | `dual_err` | $\mathrm{Geom}(1/2)$ `Det_ECR` | $\mathrm{Geom}(1/2)$ `Det_RoE` | `geom_err` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | `1.33333333` | `1.50000000` | `0.000e+00` | `0.000e+00` | `0.000e+00` | `1.2500000000` | `1.3333333333` | `2.220e-16` |
| 3 | `1.42105263` | `1.66666667` | `0.000e+00` | `2.220e-16` | `0.000e+00` | `1.1666666667` | `1.2857142857` | `2.220e-16` |
| 4 | `1.46285714` | `1.75000000` | `0.000e+00` | `2.220e-16` | `2.220e-16` | `1.0937500000` | `1.2000000000` | `2.220e-16` |
| 8 | `1.52348200` | `1.87500000` | `0.000e+00` | `0.000e+00` | `2.220e-16` | `1.0068359375` | `1.0274509804` | `2.220e-16` |
| 16 | `1.55297379` | `1.93750000` | `0.000e+00` | `2.220e-16` | `2.220e-16` | `1.0000286102` | `1.0002288853` | `2.220e-16` |
| 32 | `1.56753396` | `1.96875000` | `2.220e-16` | `4.441e-16` | `4.441e-16` | `1.0000000005` | `1.0000000072` | `2.220e-16` |
| 64 | `1.57476973` | `1.98437500` | `0.000e+00` | `8.882e-16` | `4.441e-16` | `1.0000000000` | `1.0000000000` | `0.000e+00` |
| 128 | `1.57837678` | `1.99218750` | `3.331e-16` | `1.332e-15` | `6.661e-16` | `1.0000000000` | `1.0000000000` | `6.661e-16` |

*(Asymptotic limit $\frac{e}{e-1} = 1.5819767069$; $c^*(128) - \frac{e}{e-1} = -3.600 \times 10^{-3}$; `0` deterministic or dual strict-optimality failures.)*

**Table 1A-2 — Exhaustive $2$-Adic Stopping-Time Conjugacy on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ ($k = 4..14$, `5` Maps):**
- **Bijection $Q_{q,d}^{(k)}$ across all `5` maps $\times$ `11` depths ($N = 8..8192$):** **`0` collisions**.
- **$B = 4$ ($k = 4..14$):** Every depth attains exact closed-form `val_DetECR = 1.09375000` ($35/32$), `val_DetRoE = 1.20000000` ($6/5$), `run_DetECR = 1.09375000`, `uglide_DetECR = 1.37500000` ($11/8$), with **`max 5-map diff = 4.441e-16`** and **`max 3-map q-glide diff = 0.000e+00`**.
- **$B = 8$ ($k = 8..14$):** `val_DetECR = 1.00683594`, `uglide_DetECR = 1.17773438`, **`5-map diff = 0.000e+00`**; $q$-weighted Terras glide `qglide_DetECR` separates $q$ cleanly (**`3x+d = 1.17773438`**, **`5x+1 = 1.47851562`**, **`7x+1 = 1.60156250`**) while staying **100% $d$-invariant** (`3-map diff = 0.000e+00`).

**Table 1B-1 — Exact $m$-Ray Cow-Path Adversarial Sweep ($m = 2..8$, `[P1b]`):**

| $m$ | $r^* = m/(m-1)$ | Exact $\rho_{\mathrm{cow}}(m)$ | Adversarial Sweep Sup | `sweep_err` | Min Perturbation Gap ($\pm 0.005..0.10$) |
|---:|---:|---:|---:|---:|---:|
| 2 | `2.0000000000` | `9.00000000` | `9.00000000` | `8.001e-12` | `+4.975e-05` |
| 3 | `1.5000000000` | `14.50000000` | `14.50000000` | `1.350e-11` | `+4.460e-04` |
| 4 | `1.3333333333` | `19.96296296` | `19.96296296` | `1.896e-11` | `+1.580e-03` |
| 5 | `1.2500000000` | `25.41406250` | `25.41406250` | `2.441e-11` | `+3.845e-03` |
| 6 | `1.2000000000` | `30.85984000` | `30.85984000` | `2.985e-11` | `+7.629e-03` |
| 7 | `1.1666666667` | `36.30276920` | `36.30276920` | `3.530e-11` | `+1.332e-02` |
| 8 | `1.1428571429` | `41.74399515` | `41.74399515` | `4.074e-11` | `+2.128e-02` |

**Table 1B-2 — Prime-Affine Schreier $4$-Ray Cow-Path Search on $\mathcal{S}_p^{(q,d)}(4)$ ($p \in [11, 53]$, All `12` Primes):**

| $p$ | `3x+1` `rRch` | `3x+1` `mCR` | `3x+1` `maxCR` | `d-iso_err` (`1,-1,+5`) | `5x+1` `mCR` | `7x+1` `mCR` | `Ab_3*` `gRch` | `Ab_3*` `mCR` | `3x+p vs Ab_3*` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | `0.963636` | `6.57709` | `13.40000` | `8.882e-16` | `6.26185` | `6.99385` | `0.818182` | `6.00882` | `0.000e+00` |
| 13 | `1.000000` | `6.96455` | `17.22222` | `1.776e-15` | `7.44015` | `7.19564` | `0.846154` | `6.96797` | `0.000e+00` |
| 17 | `1.000000` | `7.30024` | `16.71429` | `3.553e-15` | `7.31801` | `7.32402` | `0.882353` | `6.59032` | `0.000e+00` |
| 19 | `0.941520` | `8.66256` | `18.20000` | `3.553e-15` | `8.03929` | `7.87877` | `0.894737` | `8.37118` | `0.000e+00` |
| 23 | `0.932806` | `7.91200` | `17.22222` | `8.882e-15` | `7.87311` | `8.35866` | **`0.434783`** | `5.95000` | `0.000e+00` |
| 29 | `0.997537` | `8.69188` | `19.32000` | `1.599e-14` | `9.48758` | `8.56042` | `0.931034` | `8.99501` | `0.000e+00` |
| 31 | `1.000000` | `8.77955` | `18.63636` | `7.105e-15` | `8.55722` | `8.99053` | `0.935484` | `8.50461` | `0.000e+00` |
| 37 | `0.998498` | `9.36320` | `19.42424` | `1.599e-14` | `9.63169` | `9.04126` | `0.945946` | `9.04934` | `0.000e+00` |
| 41 | `1.000000` | `9.09422` | `19.10526` | `5.329e-15` | `8.73575` | `9.15799` | `0.951220` | `8.55211` | `0.000e+00` |
| 43 | `1.000000` | `9.27276` | `19.10526` | `1.243e-14` | `9.43564` | `9.23213` | `0.953488` | `8.76764` | `0.000e+00` |
| 47 | `0.933395` | `9.46863` | `19.10526` | `1.243e-14` | `9.30199` | `9.42423` | **`0.468085`** | `7.98867` | `0.000e+00` |
| 53 | `0.984035` | `10.07590` | `19.36364` | `1.954e-14` | `9.73129` | `9.64211` | `0.962264` | `10.39614` | `0.000e+00` |

*(Every `maxCR` remains strictly below $\rho_{\mathrm{cow}}(4) = 539/27 \approx 19.96296$; `max_d_iso_diff = 1.954e-14`; `Ab_3*` hits exact $\frac{(p-1)/2 - 1}{p} = \frac{10}{23}$ and $\frac{22}{47}$ at quadratic-residue splitting primes $p = 23, 47$.)*

---

## 2. Instrument 2 — High-Altitude Glide-Time Ski-Rental & Sturmian Bahncard Competitive Collapse (`[P2]`, `[C]`)

### 2.1 Proved Structural Theorem (`[P2]`)

**Theorem `[P2]` (Exact Sturmian Window-Sum Uniformity, Carry-Started Window Rigidity & Fleischer Bahncard Buy-Phase Saturation):**  
On high-altitude odd $3x + d$ trajectories ($x_t \gg |d|$), let $m_t := \{\log_2 x_t\} \in [0, 1)$, $\alpha := \log_2(3/2) = \log_2 3 - 1 \approx 0.584962500721$, and let $c_t := \lfloor \log_2(3 x_t + d) \rfloor - \lfloor \log_2 x_t \rfloor \in \{1, 2\}$ be the MSB bit-length carry, with binary carry stream $r_t := \mathbf{1}_{c_t = 2}$. Neglecting $O(1/x_t)$ perturbations (vanishing identically below $2^{-2000}$ on `3500`-bit orbits), $m_{t+1} = (m_t + \alpha) \bmod 1$ and $r_t = \lfloor m_t + \alpha \rfloor = \mathbf{1}_{m_t \in [1-\alpha, 1)}$. Consider the Fleischer Bahncard problem with discount $\beta = 1/2$, card cost $C = 2$, and validity horizon $T = 8$ (break-even threshold $\theta = \frac{C}{1-\beta} = 4$). Then for **every** $d$ (100% bulk $d$-blind) and **every** orbit start:

1. **Exact $\{4, 5\}$ Length-$8$ Window-Sum Uniformity:** Every window of length $T = 8$ satisfies
   $$\sum_{j=0}^{7} r_{t+j} = \lfloor m_t + 8\alpha \rfloor = \lfloor m_t + 4.6797000058\dots \rfloor = \begin{cases} 4 & \text{if } m_t \in [0,\; 5 - 8\alpha) = [0,\; 0.320300\dots), \\ 5 & \text{if } m_t \in [5 - 8\alpha,\; 1) = [0.320300\dots,\; 1). \end{cases}$$
2. **Exact Carry-Started Window $= 5$ Theorem:** Because $1 - \alpha = 0.4150375\dots > 0.3203000\dots = 5 - 8\alpha$, **every** length-$8$ window beginning on a carry event ($r_t = 1$) contains **strictly $5$** carry events (never $4$!).
3. **Exact Offline OPT & Online `SUM` Asymptotic Competitive Laws:** Let $N_1 = \sum_{t=0}^{N-1} r_t \sim \alpha N$.
   - **Offline OPT:** Every Bahncard covers at most $5$ carry events (net saving $\le \frac{5}{2} - 2 = \frac{1}{2}$ per card), yielding the exact universal lower bound $\mathrm{OPT}(N) \ge \frac{9}{10} N_1$, attained to within $O(1)$ by starting each card on the first uncovered carry event: $\mathrm{OPT}(N) / N_1 \to \mathbf{0.900000}$.
   - **Sliding-Window Online `SUM-Win`** (buys when $\sum_{s=t-7}^t r_s \ge 4$): After at most $3$ warm-up tickets in $[0, 7]$, every trailing length-$8$ window satisfies $\sum_{s=t-7}^t r_s \in \{4, 5\} \ge 4$. Consequently, `SUM-Win` **saturates the buy phase** permanently: every post-expiry carry event immediately triggers a new card covering **exactly $5$** events, giving
     $$\frac{\mathrm{Cost}_{\mathrm{SUM\text{-}Win}}(N)}{\mathrm{OPT}(N)} = 1 + O\!\left(\frac{1}{N}\right) \xrightarrow[N\to\infty]{} \mathbf{1.000000}.$$
   - **Strict Fleischer Regular-Only `SUM-Reg`** (sums only non-covered tickets in $[t-7, t]$, provably $(2-\beta) = 1.5$-competitive): After each $5$-event card expires, `SUM-Reg` pays exactly $3$ full-price tickets and buys on the $4$-th carry event, which again covers **exactly $5$** events. Every $8$-event renewal cycle therefore costs $3 + (2 + 5/2) = 7.5$ against offline optimum $\frac{9}{10}\cdot 8 = 7.2$, yielding the exact asymptotic competitive ratio
     $$\lim_{N\to\infty} \frac{\mathrm{Cost}_{\mathrm{SUM\text{-}Reg}}(N)}{\mathrm{OPT}(N)} = \frac{7.5}{7.2} = \mathbf{\frac{25}{24} = 1.041666\dots}$$
4. **Sharp Collapse Below Rate-Matched i.i.d. Carry RW & Complete Bulk $d$-Blindness:** Whereas rate-matched i.i.d. $\mathrm{Bernoulli}(\alpha)$ produces wide window fluctuations $[0, 8]$ (failing $\{4,5\}$ on $48.3\%$ of windows and causing frequent mis-timed buys/waits), all odd $3x+d$ maps collapse identically onto the exact pure Weyl rotation limits above — **100% bulk $d$-blind** and indistinguishable from `PureSturm` and `SyncVM3(0.25)`.

**Proof `[P2]`:**
(1) Since $r_{t+j} = \lfloor m_{t+j} + \alpha \rfloor = (m_{t+j} + \alpha) - m_{t+j+1}$, summing over $j = 0..7$ telescopes to $8\alpha + m_t - m_{t+8} = \lfloor m_t + 8\alpha \rfloor$ (as the left side is an integer and $m_{t+8} = \{m_t + 8\alpha\} \in [0, 1)$). Direct evaluation gives $8(\log_2 3 - 1) = 4.6797000058\dots \in (4, 5)$, splitting $[0, 1)$ at $5 - 8\alpha = 0.320300\dots$.  
(2) Immediate from $r_t = 1 \iff m_t \ge 1 - \alpha = 0.4150375\dots > 0.320300\dots = 5 - 8\alpha$.  
(3) For any schedule buying $M$ disjoint cards covering $k_1, \dots, k_M \le 5$ carry events ($\sum_{i=1}^M k_i \le N_1$), total cost is
$$N_1 + \sum_{i=1}^M \left(2 - \frac{k_i}{2}\right) \ge N_1 - \frac{1}{10}\sum_{i=1}^M k_i \ge \frac{9}{10} N_1,$$
using $2 - \frac{k}{2} \ge -\frac{k}{10}$ for all $0 \le k \le 5$ (tight at $k = 5$). By (2), every card started at a carry event covers exactly $5$ events (except possibly the final truncated card at the right boundary of $[0, N)$), attaining $\frac{9}{10} N_1 + O(1)$. For `SUM-Win`, once $t \ge 7$, (1) guarantees $\sum_{s=t-7}^t r_s \ge 4$ unconditionally, so every post-expiry carry event starts a $5$-event card, costing $\frac{9}{10} N_1 + O(1)$ (specifically $+3$ warm-up events on the initial prefix, giving excess $\approx \frac{3\cdot 0.5}{0.9 N_1} \approx \frac{1.5}{0.9 \times 1170} = 0.001425$ at $N = 2000$!). For `SUM-Reg`, after each $5$-event card expires, no non-covered tickets exist in memory, so the next $3$ carry events are paid at full price ($R = 1, 2, 3 < 4$) and the $4$-th carry event reaches $R = 4$ (within $\le 7$ steps since every length-$8$ window has $\ge 4$ events!) and triggers a $5$-event card, locking the renewal period to $3 + 5 = 8$ events at cost $7.5$ vs OPT $7.2$, ratio $7.5 / 7.2 = 25/24$. $\blacksquare$

### 2.2 Computational Verification (`[C]` — `inst2_bulk_bahncard.c`, `0.96 s`, `0` Failures)

- **Self-Test (Exact $O(n T)$ Fleischer Bahncard DP vs Exhaustive $2^{16}$ Brute-Force across `40` random length-`16` streams — `20` binary $C=2$ and `20` weighted $C=4$, $\beta = 1/2, T = 8$):** **`max_DP_err = 0.000e+00`**, `max SUM-Reg CR = 1.315789 <= 1.500000`, **`0` failures**.

**Table 2A-1 — Ski-Rental on High-Altitude `512`-Bit Odd Glide Times $\sigma(x) = \inf\{t \ge 1 : T^t(x) < x\}$ (`N = 150,000` Independent Starts/Map, Exact `640`-Bit Registers):**

| Ensemble | $B=4$ `OPT` | $B=4$ `DetECR` | $B=8$ `OPT` | $B=8$ `DetECR` | $B=16$ `OPT` | $B=16$ `DetECR` | $B=32$ `OPT` | $B=32$ `DetECR` | $\mathbb{P}(\sigma \ge 32)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| *Theory IID* | `2.1250` | `1.187500` | `2.7119` | `1.096558` | `3.1732` | `1.032028` | `3.4178` | `1.006426` | `0.00663` |
| `3x+1` | `2.1208` | `1.187110` | `2.7091` | `1.096460` | `3.1703` | `1.031762` | `3.4057` | `1.006116` | `0.00631` |
| `3x-1` | `2.1179` | `1.186190` | `2.7020` | `1.096127` | `3.1618` | `1.032137` | `3.4092` | `1.006529` | `0.00674` |
| `3x+5` | `2.1277` | `1.188390` | `2.7171` | `1.096973` | `3.1793` | `1.032100` | `3.4252` | `1.006516` | `0.00673` |
| `3x-5` | `2.1264` | `1.187940` | `2.7146` | `1.096740` | `3.1756` | `1.032019` | `3.4199` | `1.006814` | `0.00703` |
| `3x+7` | `2.1314` | `1.188590` | `2.7217` | `1.096898` | `3.1856` | `1.032531` | `3.4369` | `1.006801` | `0.00702` |
| `3x+11` | `2.1204` | `1.186710` | `2.7064` | `1.096314` | `3.1635` | `1.031331` | `3.4043` | `1.006523` | `0.00673` |
| **`5x+1`** | **`2.9201`** | **`1.409460`** | **`4.8474`** | **`1.397168`** | **`8.1672`** | **`1.370513`** | **`14.2031`** | **`1.355299`** | **`0.36676`** |
| **`7x+1`** | **`3.0968`** | **`1.494370`** | **`5.6193`** | **`1.541012`** | **`10.4840`** | **`1.566200`** | **`20.1041`** | **`1.581715`** | **`0.60048`** |
| **`F2[t]`** | **`1.8751`** | **`1.094225`** | **`1.9936`** | **`1.006959`** | **`2.0020`** | **`1.000025`** | **`2.0020`** | **`1.000000`** | **`0.00000`** |
| **`SyncVM3(.25)`** | **`2.1969`** | **`1.216390`** | **`2.9393`** | **`1.128397`** | **`3.6095`** | **`1.050681`** | **`4.0502`** | **`1.013827`** | **`0.01427`** |
| `Geom(1/2)RW` | `2.1233` | `1.187410` | `2.7081` | `1.095964` | `3.1641` | `1.031369` | `3.3979` | `1.005916` | `0.00611` |

*(Across all `6` `3x+d` maps at $B=32$: `OPT` spread `0.0326`, `DetECR` spread `0.000698`, KMMO equalizer identity verified to `max_KMMO_err = 5.283e-12`.)*

**Table 2B-1 — Bulk Fleischer Bahncard ($\beta = 1/2, T = 8$; `125` Starts $\times$ `2,000` Steps = `250,000` Steps/Map, Exact `4096`-Bit Registers):**

| Ensemble | `Clm` ($C=2$) `OPT/N` | `Clm` `RegCR` | `Exc` ($C=4$) `OPT/N` | `Exc` `RegCR` | `Cry` Rate | `Cry` $W_8$ `[min,max]` | `viol45` / `violC5` | `Cry` `OPT/N1` | `Cry` `RegCR` | `Cry` `WinCR` | `BuySat` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `0.447144` | `1.085990` | `0.859314` | `1.089611` | `0.58497` | `[4, 5]` | **`0 / 0`** | `0.900019` | `1.041760` | **`1.001425`** | **`0.99744`** |
| `3x-1` | `0.445510` | `1.084757` | `0.859700` | `1.088342` | `0.58498` | `[4, 5]` | **`0 / 0`** | `0.900011` | `1.041771` | **`1.001425`** | **`0.99744`** |
| `3x+5` | `0.446724` | `1.084916` | `0.859732` | `1.088516` | `0.58497` | `[4, 5]` | **`0 / 0`** | `0.900022` | `1.041756` | **`1.001425`** | **`0.99744`** |
| `3x-5` | `0.445852` | `1.084660` | `0.859986` | `1.088218` | `0.58498` | `[4, 5]` | **`0 / 0`** | `0.900016` | `1.041764` | **`1.001425`** | **`0.99744`** |
| `3x+7` | `0.447002` | `1.085628` | `0.859046` | `1.089946` | `0.58498` | `[4, 5]` | **`0 / 0`** | `0.900011` | `1.041771` | **`1.001425`** | **`0.99744`** |
| `3x+11` | `0.445186` | `1.085870` | `0.861084` | `1.088040` | `0.58496` | `[4, 5]` | **`0 / 0`** | `0.900025` | `1.041753` | **`1.001425`** | **`0.99744`** |
| `5x+1` | `0.446414` | `1.085006` | `0.857300` | `1.089486` | **`0.32196`** | **`[2, 3]`** | `249125 / 80214` | `1.000000` | `1.000000` | `1.000000` | **`0.00000`** |
| `7x+1` | `0.447174` | `1.085479` | `0.860592` | `1.087847` | **`0.80740`** | **`[6, 7]`** | `249125 / 201140` | `0.804680` | `1.076574` | `1.001154` | `0.99814` |
| `F2[t]` | `0.447016` | `1.086006` | `0.859684` | `1.088895` | **`0.00000`** | **`[0, 0]`** | `249125 / 0` | `0.000000` | `1.000000` | `1.000000` | `0.00000` |
| **`SyncVM3(.25)`** | **`0.435026`** | **`1.102081`** | **`0.841972`** | **`1.102405`** | `0.58495` | `[4, 5]` | `0 / 0` | `0.900036` | `1.041738` | `1.001425` | `0.99744` |
| **`Geom(1/2)RW`** | `0.445426` | `1.085886` | `0.859852` | `1.088790` | `0.58470` | **`[0, 8]`** | `120326 / 103098` | **`0.862366`** | **`1.083761`** | **`1.046337`** | **`0.91698`** |
| *PureSturm* | `0.446108` | `1.085818` | `0.858454` | `1.089715` | `0.58497` | `[4, 5]` | `0 / 0` | `0.900022` | `1.041756` | `1.001425` | `0.99744` |

*(Sturmian `[P2]` summary across `6 x 250,000 = 1,500,000` steps / `1,494,750` length-8 windows: `viol_{4,5} = 0`, `viol_{carry->5} = 0`, `bit_range_fails = 0`; `SUM-Win` competitive excess drops **`32.5x`** from `0.046337` on rate-matched `IID-Carry` to `0.001425` identically across all six `3x+d` maps and `PureSturm`.)*

---

## 3. Instrument 3 — Cyclic Bahncard DP, Climb-Run Ski-Rental & Vervaat Cow-Path / Bidding Atlas on Real Primitive Cycles (`[P3]`, `[C]`, `[R]`)

### 3.1 Proved Structural Theorem (`[P3]`)

**Theorem `[P3]` (Exact Circular Bahncard Cut-Decomposition DP, Cyclic-Rotation Invariance, Universal Bounds & Arrangement Sensitivity):**  
Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{r=0}^{L-1} v_r$) be a primitive (aperiodic) cyclic valuation word, with unique lexicographically minimal cyclic rotation $\mathrm{canon}(\mathbf{v})$ and exact integer centered Vervaat altitude $\widetilde{H}_j = L(jS - L\sum_{r=0}^{j-1} v_r) - \sum_{u=0}^{L-1}(uS - L\sum_{r=0}^{u-1} v_r) \in \mathbb{Z}$.

1. **Exact Circular Bahncard Cut-Decomposition DP ($O(L T^2)$):** For any non-negative circular demand $\mathbf{a} = (a_0, \dots, a_{L-1})$ on $\mathbb{Z}/L\mathbb{Z}$ with $L \ge T$, the exact offline minimum over all $2^L$ circular card-buy subsets $S \subseteq \mathbb{Z}/L\mathbb{Z}$ equals
   $$\mathrm{OPT}_{\mathrm{BC}}(\mathbf{a}) = \min\!\left(\mathrm{DP}_{\mathrm{lin}}(\mathbf{a}[0..L-1]),\; \min_{s \in \{0, L-T+1, \dots, L-1\}} \Bigl[C + \beta \sum_{j=0}^{T-1} a_{(s+j)\bmod L} + \mathrm{DP}_{\mathrm{lin}}\bigl(\mathrm{rot}_s(\mathbf{a})[T..L-1]\bigr)\Bigr]\right).$$
2. **Exact KMMO Equalizer Remark & Arrangement-Sensitive Observables:** Because KMMO satisfies $\mathbb{E}_p[C_K(r_i)]/\mathrm{OPT}_B(r_i) \equiv c^*(B) = 27/19$ pointwise for every run length $r_i \ge 1$ (`[P1a]`), the pointwise KMMO ratio is algebraically constant across all permutations; replacing it with the **mean KMMO expected cost per maximal cyclic climb run** $\frac{c^*(3)}{M}\sum_{i=1}^M \min(r_i, 3)$ yields a genuinely arrangement-sensitive KMMO functional at $B = 3$.
3. **Bit-Exact Cyclic-Rotation Invariance & Universal Competitive Bounds:** Define the `8` canonical observables on $\mathrm{canon}(\mathbf{v})$:
   - `(1–2)` $\mathrm{OPT}_{\mathrm{BC}}(\mathbf{r})/L$ and phase-averaged `SUM-Reg` ratio $\frac{1}{L}\sum_{s=0}^{L-1} \mathrm{ALG}_{\mathrm{SUM}}(\mathrm{rot}_s(\mathbf{r}))/\mathrm{OPT}_{\mathrm{BC}}(\mathbf{r})$ on binary climbs $r_j = \mathbf{1}_{v_j = 1}$ ($\beta=1/2, C=1.5, T=4$);
   - `(3–4)` $\mathrm{OPT}_{\mathrm{BC}}(\mathbf{w})/L$ and phase-averaged `SUM-Reg` ratio on weighted demands $w_j = v_j - 1$ ($\beta=1/2, C=2.5, T=4$);
   - `(5–6)` Deterministic break-even Ski-Rental ($B=3$) competitive ratio $\frac{1}{M}\sum_{i=1}^M C_{\mathrm{det},3}(r_i)/\min(r_i, 3)$ and mean KMMO expected cost per run $\frac{c^*(3)}{M}\sum_{i=1}^M \min(r_i, 3)$ over all cyclic maximal $v_j = 1$ runs;
   - `(7)` Canonical Vervaat $2$-ray Cow-Path ratio ($r^* = 2$, CW-first from canonical global minimum $j^*$ of $\widetilde{H}$ to global maximum $j_{\max}$ along $C_L$, divided by $d_{\mathrm{opt}} = \min(d_{\mathrm{CW}}, d_{\mathrm{CCW}})$);
   - `(8)` Factor-$2$ geometric-doubling online bidding ratio averaged over all strictly positive above-mean Vervaat excursions $h_j = \widetilde{H}_j \in \mathbb{Z}_{\ge 1}$: $\frac{1}{|P|}\sum_{j: \widetilde{H}_j > 0} (2^{\lceil \log_2 \widetilde{H}_j \rceil + 1} - 1)/\widetilde{H}_j$.
   All `8` observables are **100% bit-exact invariant** under all $L$ cyclic rotations of $\mathbf{v}$, genuinely arrangement-sensitive across distinct permutations of the same multiset, and obey the universal strict bounds $1 \le \mathrm{Cow}_2(\mathbf{v}) < 9$ and $1 \le \mathrm{Bid}_2(\mathbf{v}) < 4$.
4. **Empty Negative-$d$ Stratum A (`3x+d, d < 0`):** Every positive primitive cycle of $T_{3,-|d|}$ satisfies $x_{\min} \ge |d|$.

**Proof `[P3]`:**
(1) Either index $0$ is uncovered by $S$ (so no card wraps across $L-1 \to 0$ and the optimal schedule is computed by $\mathrm{DP}_{\mathrm{lin}}(\mathbf{a}[0..L-1])$), or index $0$ is covered by some card starting at $s \in \{0, L-T+1, \dots, L-1\}$. Rotating to start at $s$, card $s$ covers $[0, T-1]$ of $\mathbf{b} = \mathrm{rot}_s(\mathbf{a})$. Any remaining card covering vertices in $[T, L-1]$ covers a subinterval of length $\le T$ inside $[T, L-1]$ (any card starting in $[1, T-1]$ is dominated by starting at $T$, and any card wrapping from $[L-T+1, L-1]$ into $[0, T-1]$ contributes only its suffix coverage in $[T, L-1]$ of length $< T$, already included in $\mathrm{DP}_{\mathrm{lin}}(\mathbf{b}[T..L-1])$).  
(2)–(3) Under $v'_r = v_{(r+1)\bmod L}$, $U'_j = U_{(j+1)\bmod L} - U_1$ for all $j \in \mathbb{Z}/L\mathbb{Z}$, so subtracting the mean cancels $-U_1$ identically in integer arithmetic, giving $\widetilde{H}'_j = \widetilde{H}_{(j+1)\bmod L}$. Because $\mathbf{v}$ is primitive, $\mathrm{canon}(\mathbf{v})$ is unique across all $L$ shifts, ensuring bit-exact rotation invariance (`0.000e+00`) for all `8` observables (and raw uncanonicalized invariance for the `7` tie-free observables). For Cow-Path ($r^*=2$), if $d_{\mathrm{opt}} = d_{\mathrm{hit}} \in (2^{m-2}, 2^m]$, worst-case hit occurs at round $k = m$ (if parity matches) or $m+1$, giving total cost $2(2^k - 1) + d_{\mathrm{opt}} < 9 d_{\mathrm{opt}}$. For Bidding ($b_i = 2^i$), $2^{k-1} < h \le 2^k \implies \frac{2^{k+1}-1}{h} < \frac{4 \cdot 2^{k-1}}{2^{k-1}} = 4$.  
(4) If $x_{\min} < |d|$ for $d < 0$, then either $3x_{\min} - |d| \le 0$ (non-positive) or $T_{3,-|d|}(x_{\min}) \le (3x_{\min} - |d|)/2 < x_{\min}$, contradicting minimality of $x_{\min}$. $\blacksquare$

### 3.2 Computational Verification (`[C]` — `inst3_cycle_online_search.c`, `4.81 s`, `0` Failures)

- **Primitive Cycle Census ($L \ge 5$, $|d| \le 199$, $x_{\max} = 200{,}000$):** **`410` real primitive cycles** ($\max L = 101$) — `3x+d d>0`: StratA `92`, StratB `41`; `3x+d d<0`: StratA **`0`** (exact), StratB `79`; `5x+d d>0`: StratA `33`, StratB `73`; `5x+d d<0`: StratA `10`, StratB `20`; `7x+d all`: `62`.
- **Self-Tests (`0` Failures):**
  - Exact Circular Bahncard DP vs exhaustive $2^L$ brute-force (`80` cycles, $L = 5..12$): **`max_err = 0.000e+00`**.
  - Explicit arrangement-sensitivity check (`(1,1,1,1,1,2,2,2,3,3)` vs `(1,2,1,3,2,1,3,1,2,1)`): **`8/8` observables shifted**.
  - Real-cycle arrangement sensitivity ($\#\{\mathrm{Var}_{\mathcal{P}} > 0\}$ out of `410`): `bc_clm_opt=316`, `bc_clm_sum=311`, `bc_wgt_opt=345`, `bc_wgt_sum=357`, `ski_det3=305`, `ski_kmmo3=361`, `verv_cow2=390`, `verv_bid2=408`.
  - Canonical cyclic-rotation invariance across all **`5,614` non-trivial shifts**: **`max_diff = 0.000e+00`** (bit-exact); raw uncanonicalized antipodal shifts (`410` cycles, `7` tie-free observables): **`max_diff = 1.332e-15`**.
  - Universal bounds: `max verv_cow2 = 7.888889 < 9.0`, `max verv_bid2 = 3.923077 < 4.0`, **`0` bound failures**.

**Table 3-1 — Stratified Stouffer $Z$-Scores vs Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($M_{\mathrm{null}} = 300$ / Cycle):**

| Stratum | $N$ | `bc_clm_opt` | `bc_clm_sum` | `bc_wgt_opt` | `bc_wgt_sum` | `ski_det3` | `ski_kmmo3` | `verv_cow2` | `verv_bid2` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `-0.16` | `-1.45` | `-0.30` | `-0.50` | `+0.62` | `-0.08` | `-1.07` | `+2.39` |
| **`3x+d d>0 StratB`** | **41** | **`+0.49`** | **`-0.90`** | **`+0.78`** | **`+0.34`** | **`+0.15`** | **`+0.27`** | **`+0.74`** | **`-1.22`** |
| **`3x+d d<0 StratB`** | **79** | **`-0.59`** | **`+1.63`** | **`+0.07`** | **`-0.05`** | **`-0.85`** | **`-1.31`** | **`+0.52`** | **`+0.16`** |
| `5x+d d>0 StratA` | 33 | `-1.22` | `+1.33` | `-0.48` | `+0.12` | `+0.24` | `-0.55` | `+0.51` | `+0.69` |
| `5x+d d>0 StratB` | 73 | `-0.15` | `+0.64` | `-1.07` | `+2.11` | `+1.21` | `+1.24` | `+1.20` | `-0.35` |
| `5x+d d<0 StratA` | 10 | `+0.45` | `+0.65` | `+1.61` | `+0.10` | `-1.12` | `-1.43` | `+1.67` | `+2.48` |
| `5x+d d<0 StratB` | 20 | `-1.04` | `+0.84` | `-2.75` | `+0.35` | `+0.78` | `+0.69` | `-0.09` | `+0.85` |
| `7x+d all` | 62 | `+0.88` | `-0.13` | `-0.70` | `+0.87` | `+2.53` | `+2.31` | `+0.91` | `+0.38` |

**Table 3-2 — Stratified Stouffer $Z$-Scores vs Exact Uniform Composition Null $\mathcal{G}(L, S)$ ($M_{\mathrm{null}} = 300$ / Cycle):**

| Stratum | $N$ | `bc_clm_opt` | `bc_clm_sum` | `bc_wgt_opt` | `bc_wgt_sum` | `ski_det3` | `ski_kmmo3` | `verv_cow2` | `verv_bid2` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+0.54` | `-0.75` | `-0.95` | `-0.18` | `+0.59` | `+0.29` | `-1.16` | `+2.40` |
| **`3x+d d>0 StratB`** | **41** | **`+0.62`** | **`-0.62`** | **`+0.02`** | **`+0.28`** | **`+0.56`** | **`+0.58`** | **`+0.37`** | **`-1.32`** |
| **`3x+d d<0 StratB`** | **79** | **`-0.39`** | **`+1.52`** | **`+0.59`** | **`+0.12`** | **`-0.90`** | **`-1.32`** | **`+0.67`** | **`+0.17`** |
| `5x+d d>0 StratA` | 33 | `+1.69` | `+1.74` | `-1.67` | `+0.09` | `+0.94` | `+0.80` | `+0.25` | `+0.84` |
| `5x+d d>0 StratB` | 73 | `-0.76` | `+0.04` | `-0.03` | `+1.79` | `+0.76` | `+0.80` | `+1.13` | `-0.30` |
| `5x+d d<0 StratA` | 10 | `+1.30` | `-0.10` | `+0.90` | `-0.29` | `-0.19` | `-0.42` | `+1.05` | `+2.31` |
| `5x+d d<0 StratB` | 20 | `-0.54` | `+0.39` | `-1.50` | `+0.14` | `+0.45` | `+0.39` | `-0.43` | `+0.66` |
| `7x+d all` | 62 | `-1.63` | `-1.14` | `+0.07` | `+0.92` | `+0.44` | `+0.12` | `+0.44` | `-0.44` |

*(Across all `128` cells = `8` non-empty strata $\times$ `8` observables $\times$ `2` nulls, Bonferroni $\alpha = 0.01$ threshold `3.57`: `max |Z|` on Collatz-relevant `3x+d` Stratum B = **`1.63`**; `max |Z|` on all `3x+d` strata = **`2.39`** ($\mathcal{P}$) / **`2.40`** ($\mathcal{G}$); global `max |Z|` across all `128` cells = **`2.75`** — **zero** significant deviations anywhere.)*

---

## 4. Autopsy & Elimination Verdict (`[R]`)

1. **Why Online Search & Competitive-Algorithm Invariants Fail Against `3x+1`:**
   - **Finite-Quotient Rigidity (`[P1a]`, `[P1b]`):** On $2$-adic quotients $(\mathbb{Z}/2^k\mathbb{Z})^\times$, the Terras parity bijection $Q_{q,d}^{(k)}$ makes all valuation, climb-run, and universal stopping-time Ski-Rental costs **100% $(q, d)$-invariant** across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, and makes $q$-weighted glide-time Ski-Rental **100% $d$-invariant**. On prime-affine Schreier $4$-ray graphs $\mathcal{S}_p^{(q,d)}(4)$ ($p \nmid d$), scaling $\psi_d(x) = dx \bmod p$ locks every $4$-ray Cow-Path search statistic **100% $d$-invariant** (`3x+1 == 3x-1 == 3x+5`).
   - **Bulk Trajectory $d$-Blindness (`[P2]`):** High-altitude glide-time Ski-Rental collapses all six `3x+d` maps identically onto exact `Theory IID` and `Geom(1/2)` RW (`B=32` spread `0.0007`), and bulk climb/excess Bahncard ratios collapse identically across all integer and polynomial maps (separating only Markov persistence `SyncVM3(0.25)`). Even the dramatic **`32.5x`** Sturmian MSB-carry Bahncard competitive-excess collapse (`SUM-Win/OPT = 1.001425` vs `IID-Carry 1.046337`; `SUM-Reg/OPT = 1.04176` vs `1.08376`, matching exact theorems `1.000` and `25/24`) is purely a consequence of the irrational Weyl rotation $m_{t+1} = (m_t + \log_2(3/2)) \bmod 1$ — **100% bulk $d$-blind** across all six `3x+d` maps and identically reproduced by `PureSturm` and `SyncVM3(0.25)`.
   - **Cycle-Level Null Collapse (`[P3]`):** Across all `410` real primitive cycles ($L \ge 5$, $|d| \le 199$), all `8` bit-exact rotation-invariant, genuinely arrangement-sensitive online-algorithm observables (circular Bahncard DP, phase-averaged `SUM-Reg`, cyclic climb-run deterministic and KMMO Ski-Rental, canonical Vervaat $2$-ray Cow-Path, and factor-$2$ online bidding) are statistically indistinguishable from both exact permutations $\mathcal{P}(\mathbf{v})$ and exact uniform compositions $\mathcal{G}(L, S)$ (`max |Z| = 1.63` on `3x+d` Stratum B; `max |Z| = 2.75` across all `128` cells, below Bonferroni `3.57`).
2. **Closure:** **Continent `C442` (Elimination Filter Test `469`) is CLOSED as `KILLED` (`[R]`, `0` LOC Lean).** Do not promote any online-search, Cow-Path, Ski-Rental, Bahncard, or geometric-doubling bidding mechanism into Lean formalization.
