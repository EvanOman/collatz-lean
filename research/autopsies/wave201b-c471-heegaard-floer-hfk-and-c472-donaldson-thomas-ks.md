# Wave 201B (`C471–C472`, Elimination Filter Tests `498–499`, Candidate Dossier `#202`): Combinatorial Heegaard Floer Knot Homology ($\widehat{HFK}$) & Donaldson–Thomas / Kontsevich–Soibelman Quantum Dilogarithm Wall-Crossing

**Combined Wave Verdict: `[R]` — Both Continents (`C471` & `C472`) Eliminated as `3x+1`-Specific Cycle Obstructions (`0 / 128` and `0 / 176` Bonferroni Exceedances Across All `413` Real Primitive Cycles; Exact $2$-Adic, Prime-Affine, and High-Altitude Bulk $d$-Blindness Proved & Certified at `0` Replay Errors).**

- **Part I — Continent `C471` (Test `498`):** Combinatorial Heegaard Floer Knot Homology ($\widehat{HFK}$ / $\widehat{HFL}$ via Manolescu–Ozsváth–Sarkar toroidal grid diagrams over $\mathbb{F}_2$), Ozsváth–Szabó $\tau$-invariant, Seifert genus, fiberedness, and exact Bigelow–MOS winding-number determinants (`9.798 s` independent C11 replay, `0` errors).
- **Part II — Continent `C472` (Test `499`):** Donaldson–Thomas (DT) invariants, Kontsevich–Soibelman (KS) quantum dilogarithm wall-crossing, Reineke framed-quiver Betti polynomials, birational KS cluster-Poisson automorphisms, Zamolodchikov Y-systems, and MacMahon 3D plane-partition $M(q)$ generating series (`8.756 s` independent C11 replay, `0` errors).
- **Lean Budget:** `0` LOC Lean per `docs/METHODOLOGY.md` (fast-kill negative-barrier discipline).

---

## Part I: Continent `C471` (Test `498`) — Combinatorial Heegaard Floer Homology ($\widehat{HFK}$)

# Wave 201B-A (`C471`, Elimination Filter Test `498`): Combinatorial Heegaard Floer Knot Homology ($\widehat{HFK}$), Ozsváth–Szabó $\tau$-Invariant, and Toroidal Grid Winding Determinants on the Collatz Map

**Verdict: `[R]` — Refuted / Eliminated as a `3x+1`-Specific Cycle Obstruction (`0 / 128` Bonferroni Exceedances Across All `413` Real Primitive Cycles; Exact Structural $d$-Blindness Proved Across $2$-Adic, Prime-Affine, and Bulk Regimes).**

**Epistemic Tag Key:** `[P]` Proved mathematical theorem with complete self-contained proof below; `[C]` Exact or high-precision verified computation from the three standalone C11 instruments (`0` self-test, invariance, or theorem-audit errors); `[R]` Refuted obstruction mechanism; `[H]` Open structural observation.

---

## 1. Executive Summary & Scientific Scope

Continent `C471` tests **Combinatorial Heegaard Floer Knot Homology** ($\widehat{HFK}$ and $\widehat{HFL}$ via Manolescu–Ozsváth–Sarkar toroidal grid diagrams $G = (\mathbb{X}, \mathbb{O})$ over $\mathbb{F}_2$) as a strictly orthogonal topological-homological lens on the Collatz map $T_{q, d}(x) = (qx + d)/2^{v_2(qx + d)}$ versus mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, carry-free $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)`, and rate-matched `IID-Carry(a3)`). Unlike Jones/Khovanov categorification (`C443`), Legendrian contact DGA (`C462`), or mapping class groups (`C460`), grid homology categorifies the **Alexander–Conway polynomial $\Delta_K(t)$**, detects **exact Seifert genus** $g(K) = \max\{s : \widehat{HFK}(K, s) \neq 0\}$ and **fiberedness** ($\dim \widehat{HFK}(K, g(K)) = 1$), captures **4-ball smooth concordance chirality** via the $\mathbb{X}$-filtered **Ozsváth–Szabó $\tau(K)$ invariant** ($|\tau(K)| \le g_4(K)$), and admits an exact $O(n^3)$ **Bigelow–Manolescu–Ozsváth–Sarkar winding-number determinant** $\chi(\widetilde{GC}(G))(t) = \varepsilon_G t^{C_G} \det(t^{-a(i, j)})$ extending to arbitrary cycle lengths $L \le 167$.

Across three standalone C11 instruments (`inst1_hfk_grid`, `inst2_bulk_hfk`, `inst3_cycle_hfk`; total replay time **`9.798 s`**, `0` errors across all audits):

1. **Exact Engine & Classical Axioms (`[P1a]`, `[C]`):** Verified $\partial^2 = 0$, $\partial_{\mathrm{filt}}^2 = 0$, exact grading drop $(\Delta M, \Delta A) = (-1, -n_{\mathbb{X}})$, exact $V^{\otimes(n-\ell)}$ factorization, exact winding-number Alexander categorification, exact Seifert genus, fiberedness, and $\tau(K)$ across $0_1$ ($n=2,3,4,5$ stabilization invariance), $3_1^+$ ($\tau = +1$), $3_1^-$ ($\tau = -1$, exact mirror duality), $4_1$ ($\tau = 0$, exact amphicheirality), $5_1^+$ ($\tau = +2$, all `5,040` generators), $5_1^-$ ($\tau = -2$), and all `61` toroidal cyclic shifts of $3_1^+$ and $4_1$ (`0` errors).
2. **Algebraic Rigidity on $2$-Adic & Prime-Affine Grids (`[P1b]`, `[C]`):** Proved and verified exact **`5`-map $(q, d)$-invariance** on $2$-adic cyclic ruler-word toroidal grids ($k \in \{3, 4, 5\}$ across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, `0` errors) and exact **`4`-map $d$-invariance** (`3x+1, 3x-1, 3x+5, 3x+p`) across all `12` primes $p \in \{5, 7\} \cup [11, 43]$ (`0` errors) because changing $d \in \mathbb{F}_p$ acts as a simultaneous row-and-column toroidal translation on $\mathbb{T}^2_{p-1}$, while $q \in \{3, 5, 7\}$ separates cleanly via multiplicative order $\mathrm{ord}_p(q)$ and link topology.
3. **512-Bit Bulk Sturmian Lock & $\mathbb{F}_2[t]$ Unknot Collapse (`[P2]`, `[C]`):** On `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows (`0` overflows):
   - Channel A ($5 \times 5$ valuation-driven chiral knot $\widehat{HFK}$): all six `3x+d` maps match `Geom(1/2)` and `IID-Carry(a3)` (`max |Z| = 2.457`), while `SyncVM3(0.25)` separates at **`+15.58\sigma`**.
   - Channel B ($6 \times 6$ MSB-carry exact $\widehat{HFL}$): carry-free $\mathbb{F}_2[t]$ collapses identically to the standard $6 \times 6$ unknot ($\mathrm{rk}=1, g=0, \tau=0, \text{thick}=0$ on `2,000/2,000` windows), whereas all six `3x+d` maps lock `12,000/12,000` (`100.0000%`) onto the exact `7` Three-Distance Sturmian words with closed-form Floer expectations $\mathbb{E}[\mathrm{rk}] = 48\log_2 3 - 70 \approx 6.0782$, $\mathbb{E}[g] = 10\log_2 3 - 15 \approx 0.8496$, $\mathbb{E}[\tau] = 3 - 2\log_2 3 \approx -0.1699$, and **exact integer $\delta$-thickness $\mathbb{E}[\mathrm{thick}] = 1$**, separating at **`-52.97\sigma`** from $\mathbb{F}_2[t]$, **`-30.33\sigma`** from `5x+1`, **`-35.12\sigma`** from `7x+1`, **`-25.28\sigma`** from `SyncVM3(0.25)`, and **`-20.66\sigma`** from rate-matched `IID-Carry(a3)`, while remaining `100%` $d$-blind across all six `3x+d` maps (`max |Z| = 1.881`).
4. **All-`413` Real Primitive Cycle Atlas (`[P3]`, `[C]`, `[R]`):** Across all `413` primitive cycles ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = \gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$, `max L = 167`, `0` negative-$d$ `3x+d` StratA cycles), all `8` exact-cyclic-invariant Heegaard Floer observables `O1..O8` pass:
   - **`0` rotation errors** across all **`6,017`** non-trivial cyclic shifts (`48,136` evaluations),
   - **`8 / 8` arrangement sensitivity** with sorted-multiset positive control **`max |Z_pos| = 148.04`** (every observable $|Z_{\mathrm{pos}}| \in [8.7, 148.0]$),
   - **`0 / 128` Bonferroni exceedances** ($\alpha = 0.01$, threshold `3.574`): **`0 / 64`** under exact multiset permutations $\mathcal{P}(\mathbf{v})$ (`max |Z| = 2.67`) and **`0 / 64`** under uniform compositions $\mathcal{G}(L, S)$ (`max |Z| = 2.61`), with pooled `3x+d ALL StratB` ($N = 120$) bounded by **`max |Z| = 0.95`** under $\mathcal{P}(\mathbf{v})$ and **`max |Z| = 0.74`** under $\mathcal{G}(L, S)$.

**Bottom Line (`[R]`):** Combinatorial Heegaard Floer grid homology cleanly separates bulk Collatz carry dynamics from carry-free $\mathbb{F}_2[t]$, different multipliers $q \in \{3, 5, 7\}$, and stochastic controls (`[P2]`), but is structurally $d$-blind (`[P1b]`, `[P2]`) and detects **zero arrangement anomaly** in any stratum of the `413`-cycle census (`[P3]`). Continent `C471` is closed as a negative elimination test (`[R]`).

---

## 2. Mathematical Foundations & Self-Contained Proofs

### Theorem `[P1a]` (MOS Grid Chain Complex, Filtered $\tau$-Extraction, and Exact Winding-Number Determinant Formula)

Let $G = (\mathbb{X}, \mathbb{O})$ be an $n \times n$ toroidal grid diagram on $\mathbb{T}^2 = \mathbb{R}^2 / n\mathbb{Z}^2$ defined by two permutations $X, O \in S_n$ with $X_i \neq O_i$ for all $i \in \{0, \dots, n-1\}$, representing an oriented link $L(G)$ with $\ell = c(X^{-1} \circ O)$ components (cycles of $X^{-1} \circ O$). Place grid generators $\mathbf{x} \in S_n$ at integer lattice tuples $\{(i, x_i)\}_{i=0}^{n-1}$ and markings at $\mathbb{X} = \{(i + \tfrac{1}{2}, X_i + \tfrac{1}{2})\}$, $\mathbb{O} = \{(i + \tfrac{1}{2}, O_i + \tfrac{1}{2})\}$. Define
$$\mathcal{I}(P, Q) = \#\{(p, q) \in P \times Q : p_1 < q_1 \text{ and } p_2 < q_2\}, \qquad \mathcal{J}(P, Q) = \tfrac{1}{2}\bigl(\mathcal{I}(P, Q) + \mathcal{I}(Q, P)\bigr),$$
and extend $\mathcal{J}$ bilinearly. Set $M_{\mathbb{O}}(\mathbf{x}) = \mathcal{J}(\mathbf{x} - \mathbb{O}, \mathbf{x} - \mathbb{O}) + 1$, $M_{\mathbb{X}}(\mathbf{x}) = \mathcal{J}(\mathbf{x} - \mathbb{X}, \mathbf{x} - \mathbb{X}) + 1$, and
$$M(\mathbf{x}) = M_{\mathbb{O}}(\mathbf{x}), \qquad A(\mathbf{x}) = \tfrac{1}{2}\bigl(M_{\mathbb{O}}(\mathbf{x}) - M_{\mathbb{X}}(\mathbf{x})\bigr) - \tfrac{n - \ell}{2}.$$
Let $a(i, j) := N_{\mathrm{SW}}(O; i, j) - N_{\mathrm{SW}}(X; i, j) = \#\{k < i : O_k < j\} - \#\{k < i : X_k < j\}$ be the exact planar winding number of $L(G)$ around $(i, j)$. Then:

1. **Exact Additive Alexander Decomposition & Sign Formula:**
   For every $\mathbf{x} \in S_n$,
   $$A(\mathbf{x}) = C_G - \sum_{i=0}^{n-1} a(i, x_i), \qquad C_G := \tfrac{1}{2}\bigl(\mathcal{I}(\mathbb{O}, \mathbb{O}) - \mathcal{I}(\mathbb{X}, \mathbb{X})\bigr) - \tfrac{n - \ell}{2},$$
   and
   $$(-1)^{M(\mathbf{x})} = \varepsilon_G \cdot \mathrm{sgn}(\mathbf{x}), \qquad \varepsilon_G := (-1)^{\binom{n}{2} - n + \mathcal{I}(\mathbb{O}, \mathbb{O}) + 1}.$$
2. **Exact Bigelow–MOS Winding-Number Determinant Identity:**
   The bigraded Euler characteristic of the $n!$-generator complex $\widetilde{GC}(G)$ equals
   $$\chi\bigl(\widetilde{GC}(G)\bigr)(t) := \sum_{\mathbf{x} \in S_n} (-1)^{M(\mathbf{x})} t^{A(\mathbf{x})} = \varepsilon_G \, t^{C_G} \det\bigl(t^{-a(i, j)}\bigr)_{0 \le i, j < n}.$$
   In particular, for every knot ($\ell = 1$), $\widetilde{GH}(G) \cong \widehat{HFK}(K) \otimes V^{\otimes(n-1)}$ with $V = \mathbb{F}_{2,(0,0)} \oplus \mathbb{F}_{2,(-1,-1)}$, and dividing by $(1 - t^{-1})^{n-1}$ recovers $\Delta_K(t)$; moreover, for any $t \in \mathbb{C} \setminus \{0, 1\}$,
   $$|\Delta_G(t)| = |1 - t^{-1}|^{-(n-1)} \bigl|\det\bigl(t^{-a(i, j)}\bigr)\bigr|,$$
   and at $t = e^{i\pi/3}$ (where $|1 - e^{-i\pi/3}| = |e^{i\pi/3}| = 1$), $|\Delta_G(e^{i\pi/3})| = \bigl|\det\bigl(e^{-i\frac{\pi}{3}a(i, j)}\bigr)\bigr|$.
3. **Exact Filtered $\tau$-Extraction at Top Maslov Grading $M = 0$:**
   On $(\widetilde{GC}(G), \partial_{\mathrm{filt}})$ (counting toroidal rectangles $r \in \mathrm{Rect}(\mathbf{x}, \mathbf{y})$ empty of $\mathbf{x}$ and $\mathbb{O}$, allowing $n_{\mathbb{X}} = |r \cap \mathbb{X}| \ge 0$), every valid rectangle satisfies $\Delta M = -1$ and $\Delta A = -n_{\mathbb{X}} \le 0$. Because $\partial_{\mathrm{filt}}$ ignores $\mathbb{X}$, $H_*(\widetilde{GC}(G), \partial_{\mathrm{filt}}) \cong \widehat{HF}(S^3) \otimes V^{\otimes(n-1)}$ has $\dim H_0 = \dim H_{-(n-1)} = 1$, and ordering the basis of $C_0$ in non-decreasing $A$-order yields the exact Ozsváth–Szabó concordance invariant
   $$\tau(K) = \min\bigl\{s \in \mathbb{Z} : \bigl(\ker(\partial_{\mathrm{filt}}|_{C_0}) \cap \mathcal{F}_s C_0\bigr) \not\subseteq \operatorname{im}(\partial_{\mathrm{filt}}|_{C_1})\bigr\},$$
   together with the bottom-grading consistency audit $\tau_{\mathrm{bot}}(K) = \tau(K) - (n - 1)$ for every knot.
4. **Exact Gauge-Invariant Toroidal Winding Field $w^\circ$:**
   Under any horizontal cyclic shift $X'_i = X_{(i+1)\bmod n}, O'_i = O_{(i+1)\bmod n}$, the planar winding matrix transforms by $a'(i, j) = a((i+1)\bmod n, j) - a(1, j)$ (and analogously by subtracting a column constant under a vertical cyclic shift). Hence the doubly-centered Hodge projection
   $$w^\circ(i, j) := a(i, j) - \frac{1}{n}\sum_{u=0}^{n-1} a(u, j) - \frac{1}{n}\sum_{v=0}^{n-1} a(i, v) + \frac{1}{n^2}\sum_{u, v=0}^{n-1} a(u, v)$$
   transforms covariantly under all $n^2$ toroidal translations $(i, j) \mapsto (i + s_x, j + s_y) \pmod n$, making $E(w^\circ) := \frac{1}{n^2}\sum_{i,j} (w^\circ(i,j))^2$ and $|\Delta_G(t)|$ exact toroidal-shift invariants.

**Proof.**
(1) Expand $\mathcal{J}(\mathbf{x} - \mathbb{O}, \mathbf{x} - \mathbb{O}) - \mathcal{J}(\mathbf{x} - \mathbb{X}, \mathbf{x} - \mathbb{X}) = -2\mathcal{J}(\mathbf{x}, \mathbb{O} - \mathbb{X}) + \mathcal{I}(\mathbb{O}, \mathbb{O}) - \mathcal{I}(\mathbb{X}, \mathbb{X})$ (using $\mathcal{J}(P, P) = \mathcal{I}(P, P)$). For any single point $(i, j)$ and any permutation $P \in S_n$ placed at $\{(k+\tfrac{1}{2}, P_k+\tfrac{1}{2})\}$, partitioning the $n$ points of $P$ into quadrants around $(i, j)$ gives $N_{\mathrm{SW}} + N_{\mathrm{NW}} = i$, $N_{\mathrm{SW}} + N_{\mathrm{SE}} = j$, and $N_{\mathrm{SW}} + N_{\mathrm{NW}} + N_{\mathrm{SE}} + N_{\mathrm{NE}} = n$, hence $N_{\mathrm{NE}} = n - i - j + N_{\mathrm{SW}}$ and
$$2\mathcal{J}\bigl(\{(i, j)\}, P\bigr) = N_{\mathrm{NE}}(P; i, j) + N_{\mathrm{SW}}(P; i, j) = 2 N_{\mathrm{SW}}(P; i, j) + n - i - j.$$
Subtracting $P = \mathbb{X}$ from $P = \mathbb{O}$ cancels $n - i - j$ identically, giving $\mathcal{J}(\{(i, j)\}, \mathbb{O} - \mathbb{X}) = a(i, j)$ and therefore $A(\mathbf{x}) = C_G - \sum_{i=0}^{n-1} a(i, x_i)$. For the Maslov parity, $\mathcal{I}(\mathbf{x}, \mathbf{x}) = \binom{n}{2} - \mathrm{inv}(\mathbf{x})$, while summing $2\mathcal{J}(\{(i, x_i)\}, \mathbb{O})$ over $i = 0, \dots, n-1$ gives $2\sum_i N_{\mathrm{SW}}(O; i, x_i) + \sum_i (n - i - x_i) \equiv n^2 - n(n-1) = n \pmod 2$ independently of $\mathbf{x}$. Hence $M(\mathbf{x}) \equiv \binom{n}{2} - n + \mathcal{I}(\mathbb{O}, \mathbb{O}) + 1 + \mathrm{inv}(\mathbf{x}) \pmod 2$, yielding $(-1)^{M(\mathbf{x})} = \varepsilon_G \mathrm{sgn}(\mathbf{x})$.

(2) Substituting (1) into $\chi(\widetilde{GC}(G))(t)$ yields the Leibniz expansion $\varepsilon_G t^{C_G} \sum_{\mathbf{x} \in S_n} \mathrm{sgn}(\mathbf{x}) \prod_{i=0}^{n-1} t^{-a(i, x_i)} = \varepsilon_G t^{C_G} \det(t^{-a(i, j)})$. For any knot, MOS (2009) establishes $\widetilde{GH}(G) \cong \widehat{HFK}(K) \otimes V^{\otimes(n-1)}$ and $\chi(\widehat{HFK}(K)) = \Delta_K(t)$, so $\chi(\widetilde{GC}(G))(t) = (1 - t^{-1})^{n-1}\Delta_K(t)$; evaluating at $t = e^{i\pi/3}$ uses $|1 - e^{-i\pi/3}| = |\tfrac{1}{2} + i\tfrac{\sqrt{3}}{2}| = 1$.

(3) Every rectangle $r \in \mathrm{Rect}(\mathbf{x}, \mathbf{y})$ with $n_{\mathbf{x}} = n_{\mathbb{O}} = 0$ changes $M_{\mathbb{O}}$ by $-1$ and $M_{\mathbb{X}}$ by $2 n_{\mathbb{X}} - 1$, giving $\Delta M = -1$ and $\Delta A = -n_{\mathbb{X}} \le 0$. In the filtered tensor factorization $\widehat{CF}(S^3, K) \otimes V^{\otimes(n-1)}$, the unique homology class in $M = 0$ is the product of the $\widehat{HF}(S^3)$ generator (at $M=0$, filtration $\tau(K)$) with the top generator $(0,0)^{\otimes(n-1)}$ of $V^{\otimes(n-1)}$, so its minimal filtration level in $H_0(\widetilde{GC}, \partial_{\mathrm{filt}}) = Z_0 / B_0 \cong \mathbb{F}_2$ equals $\tau(K)$ (and in $M = -(n-1)$ the product with $(-1,-1)^{\otimes(n-1)}$ has minimal filtration level $\tau(K) - (n-1)$).

(4) For $i \ge 1$, $N_{\mathrm{SW}}(O'; i, j) = \#\{0 \le k < i : O_{(k+1)\bmod n} < j\} = N_{\mathrm{SW}}(O; i+1, j) - \mathbf{1}[O_0 < j]$, and at $i = 0$ both sides give $0$ since $N_{\mathrm{SW}}(O; n, j) = j$ cancels between $O$ and $X$ ($a(n, j) = 0$). Thus $a'(i, j) = a((i+1)\bmod n, j) - a(1, j)$. Because subtracting a pure function of $j$ (or of $i$ under vertical shift) lies in the exact kernel of double-centering, $w^\circ$ is strictly covariant under all $n^2$ toroidal translations, and multiplying rows of $t^{-a(i, j)}$ by $t^{a(1, j)}$ changes $\det(t^{-a(i, j)})$ only by a monomial $t^{\sum_j a(1, j)}$, leaving $|\Delta_G(t)|$ invariant. $\square$

---

### Theorem `[P1b]` ($2$-Adic Ruler-Word $5$-Map Invariance and Prime-Affine $d$-Conjugacy / Mirror-Chirality Rigidity)

1. **$2$-Adic Cyclic Ruler-Word $(q, d)$-Invariance:** For any $k \ge 2$ and any odd integers $(q, d)$, let $R_k^{(q, d)}(j) := \min(v_2(q(2j+1) + d), k)$ for $j \in \mathbb{Z}/2^{k-1}\mathbb{Z}$. Then there exists a unique shift $u_0(q, d) \in \mathbb{Z}/2^{k-1}\mathbb{Z}$ such that
   $$R_k^{(q, d)}(j) = R_k^{(1, 0)}\bigl((j - u_0(q, d)) \bmod 2^{k-1}\bigr) \qquad \forall j \in \mathbb{Z}/2^{k-1}\mathbb{Z}.$$
   Consequently, any toroidal grid diagram $G_k^{(q, d)}$ built cyclically-covariantly from $R_k^{(q, d)}$ transforms by a pure horizontal toroidal translation across all odd $(q, d)$, so $\widetilde{GH}$, $\widehat{HFL}$, $g$, $\tau$, $\Delta_G(t)$, and $E(w^\circ)$ are **identically invariant across all odd $(q, d)$** (in particular `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`).
2. **Prime-Affine Toroidal Grid $d$-Invariance & Mirror Duality:** For any odd prime $p \ge 5$, $q \in \mathbb{F}_p^\times \setminus \{1\}$, and $d \in \mathbb{F}_p$, the affine map $\phi_{q,d}(x) = (qx + d) \bmod p$ has unique fixed point $x_* = -d(q-1)^{-1} \bmod p$. Deleting $(x_*, x_*)$ and compressing $\mathbb{F}_p \setminus \{x_*\}$ in native order $\{0, \dots, p-1\} \setminus \{x_*\} \cong \{0, \dots, p-2\}$ yields a fixed-point-free $(p-1)\times(p-1)$ toroidal grid $G_p(q, d) = (\mathrm{id}, \bar{\phi}_{q,d})$ with link-component count $\ell = (p-1)/\mathrm{ord}_p(q)$. Changing $d \mapsto d'$ translates $x_* \mapsto x'_* = (x_* + c) \bmod p$ and conjugates $\bar{\phi}_{q,d}$ by a simultaneous cyclic shift of rows and columns on $\mathbb{T}^2_{p-1}$. Hence **all Heegaard Floer and winding-determinant invariants of $G_p(q, d)$ are identically independent of $d \in \mathbb{F}_p$** (locking `3x+1, 3x-1, 3x+5, 3x+p` together), whereas vertical grid reflection $G \mapsto G^{\mathrm{mir}}$ ($X_i \mapsto n-1-X_i$, $O_i \mapsto n-1-O_i$) implements topological mirroring $\widehat{HFK}_m(\overline{K}, s) = \widehat{HFK}_{-m}(K, -s)$ and $\tau(\overline{K}) = -\tau(K)$.

**Proof.**
(1) Since $q$ is odd and $q + d$ is even, $2q u_0 \equiv -(q + d) \pmod{2^k}$ has a unique solution $u_0 \in \mathbb{Z}/2^{k-1}\mathbb{Z}$. Then $q(2j + 1) + d \equiv 2q(j - u_0) \pmod{2^k}$. Because $v_2(q) = 0$, $\min(v_2(2q(j - u_0)), k) = \min(v_2(2(j - u_0)), k) = R_k^{(1,0)}((j - u_0)\bmod 2^{k-1})$. Cyclic-lexicographic ranking $\rho$ is strictly equivariant under cyclic shifts, so changing $(q, d)$ induces a pure horizontal translation on $\mathbb{T}^2$, which is an exact grid isotopy by `[P1a]`.

(2) Let $c := x'_* - x_* \pmod p$, so $d' \equiv d - (q-1)c \pmod p$ and $\phi_{q, d'}(x + c) = (q(x+c) + d - (q-1)c) \bmod p = (\phi_{q, d}(x) + c) \bmod p$. Adding $c \bmod p$ is an order-preserving cyclic shift on the cyclic set $\mathbb{Z}/p\mathbb{Z}$; removing $x_*$ and $x'_* = x_* + c$ maps the cyclic order of $\mathbb{F}_p \setminus \{x_*\}$ to a cyclic shift of the cyclic order of $\mathbb{F}_p \setminus \{x'_*\}$ in $\{0, \dots, p-2\}$. Therefore $G_p(q, d')$ is obtained from $G_p(q, d)$ by a simultaneous cyclic shift of rows and columns on $\mathbb{T}^2_{p-1}$ — an exact toroidal grid isotopy preserving $\widetilde{GH}$, $\widehat{HFL}$, $\tau$, $\Delta_G(t)$, and $E(w^\circ)$. Vertical reflection reverses crossing orientation (keeping vertical arcs over horizontal arcs while flipping slope), taking $L(G)$ to its mirror $\overline{L(G)}$, which acts by $(m, s) \mapsto (-m, -s)$ on $\widehat{HFK}$ and $\tau \mapsto -\tau$. $\square$

---

### Theorem `[P2]` (Exact $\mathbb{F}_2[t]$ Unknot Collapse & Closed-Form $7$-Word Sturmian $\widehat{HFL}$ Distribution on $6 \times 6$ Carry Grids)

Define the carry-word-to-grid map $G_6 : \{1, 2, 3\}^6 \to \{\text{fixed-point-free } 6 \times 6 \text{ grids}\}$ starting from the standard $6 \times 6$ unknot $X = (0,1,2,3,4,5)$, $O = (1,2,3,4,5,0)$, and sequentially applying for $i = 0, \dots, 5$: if $c_i \ge 2$, swap $O_i \leftrightarrow O_{(i+2)\bmod 6}$ when fixed-point-free, else $O_i \leftrightarrow O_{(i+3)\bmod 6}$ when fixed-point-free; if $c_i \ge 3$, additionally swap $O_{(i+1)\bmod 6} \leftrightarrow O_{(i+3)\bmod 6}$ (or $(i+4)\bmod 6$) when fixed-point-free. For an odd integer $x$ with $\mathrm{bitlen}(x) = b \gg \log_2|d|$, let $c_j = \mathrm{bitlen}(qx_j + d) - \mathrm{bitlen}(x_j)$ be the MSB-carry sequence. Then:

1. **Carry-Free $\mathbb{F}_2[t]$ Exact Unknot Collapse:** Over $\mathbb{F}_2[t]$, $\deg((t+1)P + 1) = \deg(P) + 1$ identically, so $c_j \equiv 1$, zero swaps execute, and $G_6(\mathbf{c}) = ((0,1,2,3,4,5), (1,2,3,4,5,0))$ is the standard $6 \times 6$ unknot with $\widehat{HFK} = \mathbb{F}_{2,(0,0)}$, $\mathrm{rk} = 1$, $g = 0$, $\tau = 0$, $\mathrm{thick} = 0$ on `100%` of windows.
2. **Exact $7$-Word Sturmian `3x+d` Lock & Exact Unit $\delta$-Thickness:** For any odd $d$ and $x \gg |d|$, $\{\log_2 x_{j+1}\} = \{\log_2 x_j + \alpha_3\} + O(|d|/x)$ with irrational slope $\alpha_3 = \log_2 3 - 1 \approx 0.58496250$, and $c_j = 1 + \lfloor (j+1)\alpha_3 + \beta \rfloor - \lfloor j\alpha_3 + \beta \rfloor \in \{1, 2\}$. By the Three-Distance Theorem for $W = 6$, the unit circle partitions into **exactly `7` legal Sturmian words**: `2` words (`212121`, `121212`) of exact Lebesgue measure $p_S = 8 - 5\log_2 3 = \log_2(256/243) \approx 0.07518750$, and `5` words (`122121`, `121221`, `221212`, `212212`, `212122`) of exact measure $p_L = 2\log_2 3 - 3 = \log_2(9/8) \approx 0.16992500$ ($2 p_S + 5 p_L = 1$). Exact MOS homology on these `7` grids gives:
   - `212121`, `121212`: $(\ell, \mathrm{rk}, g, \tau, \mathrm{thick}) = (2, 2, 0, 0, 1)$,
   - `122121`, `121221`: $(2, 4, 1, 0, 0)$,
   - `221212`, `212122`: $(3, 4, 0, 0, 2)$,
   - `212212`: $O = (3,4,5,0,1,2)$ (3-component torus link $T(3,6)$), $(3, 18, 3, -1, 1)$.
   Summing with exact weights yields the closed-form Benford-stationary expectations for **every** `3x+d` map (independently of $d$ up to $O(|d|/x)$):
   $$\mathbb{E}[\mathrm{rk}] = 48\log_2 3 - 70 \approx 6.078200, \qquad \mathbb{E}[g] = 10\log_2 3 - 15 \approx 0.849625,$$
   $$\mathbb{E}[\tau] = 3 - 2\log_2 3 \approx -0.169925, \qquad \mathbb{E}[\mathrm{thick}] = 2 p_S(1) + p_L(0+0+2+1+2) = 2 p_S + 5 p_L = \mathbf{1} \text{ (exact!)},$$
   with nontrivial-link probability $P(\mathrm{rk} > 1) = 1$, strictly separating `3x+d` from rate-matched `IID-Carry(a3)` ($\mathbb{E}[\mathrm{rk}] = 3.715660$, $\mathbb{E}[\mathrm{thick}] = 0.477444$, $P(\mathrm{rk} > 1) = 0.6615$).

**Proof.**
Since each swap executes only when $O_a \neq b$ and $O_b \neq a$, $O$ remains a derangement of $\{0..5\}$ at every step. On $\mathbb{F}_2[t]$, $c_i \equiv 1$ triggers zero swaps. On `3x+d` with $x \sim 2^{350}$, $|d|/x < 2^{-340}$, so the Benford-stationary orbit $\beta_j = \{\log_2 x_j\}$ follows the irrational rotation $R_{\alpha_3}(\beta) = \{\beta + \alpha_3\}$ with probability $1 - O(2^{-340})$. Partitioning $[0, 1)$ by the cutpoints $\{-j\alpha_3 \bmod 1 : j = 0, \dots, 6\}$ produces two intervals of length $p_S = 1 - \{5\alpha_3\} = 8 - 5\log_2 3$ and five intervals of length $p_L = \{2\alpha_3\} = 2\log_2 3 - 3$, corresponding to the `7` Sturmian factors above. Substituting the exact integer MOS grid homologies (verified with `0` $\partial^2$ errors in Instrument 2) yields $4p_S + 34p_L = 48\log_2 3 - 70$, $5p_L = 10\log_2 3 - 15$, $-p_L = 3 - 2\log_2 3$, and $2p_S + 5p_L = 1$. $\square$

---

### Theorem `[P3]` (Exact Toroidal Grid-Shift Invariance of the `8` Cycle Heegaard Floer Observables `O1..O8`)

Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{>0}^L$ ($L \ge 5$) be any **primitive** cycle valuation word (all $L$ cyclic rotations $R_s \mathbf{v}$ are pairwise distinct). Define:
- Local $5 \times 5$ observables `O1..O3`: average over all $s \in \mathbb{Z}/L\mathbb{Z}$ of exact $(\mathrm{rk}\,\widehat{HFL}, \tau, g)$ on $G_s^{(5)}(\mathbf{v})$, where $X = \pi_s \in S_5$ is the stable ordinal rank of $(v_s, \dots, v_{s+4})$ and $O = (\pi_s + 2)\bmod 5$ if $\sum_{j=0}^4 v_{s+j}$ is even, else $O = \sigma_5(\pi_s)$ with $\sigma_5 = (2,3,0,4,1)$.
- Local $6 \times 6$ observables `O4, O5`: average over all $s \in \mathbb{Z}/L\mathbb{Z}$ of exact $\ln \mathrm{rk}\,\widehat{HFL}$ and $\mathrm{thick} + |\tau|$ on $G_s^{(6)}(\mathbf{v})$, where $X = \pi_s \in S_6$ is the stable ordinal rank of $(v_s, \dots, v_{s+5})$ and $O = \sigma_6^{\mathrm{knot}}(\pi_s)$ ($\sigma_6^{\mathrm{knot}} = (2,5,4,0,1,3)$) if $\sum_{j=0}^5 v_{s+j}$ is even, else $O = (\pi_s + 2)\bmod 6$.
- Global $L \times L$ toroidal grid $G_L(\mathbf{v})$: let $\rho_{\mathbf{v}} \in S_L$ be the unique cyclic-lexicographic rank $\rho_{\mathbf{v}}(j) = \#\{k : R_k \mathbf{v} <_{\mathrm{lex}} R_j \mathbf{v}\}$, set $X_j = \rho_{\mathbf{v}}(j)$, $O_j = (\rho_{\mathbf{v}}(j) + h_L) \bmod L$ ($h_L = 2$ for $L \in \{5, 6\}$, else $h_L = \max\{2 \le h \le \lfloor L/3 \rfloor + 1 : \gcd(h, L) = 1\}$), and define
  $$\mathrm{O6} = \frac{1}{L}\ln\bigl(1 + |\Delta_{G_L}(-1)|\bigr), \qquad \mathrm{O7} = \frac{1}{L}\ln\bigl(1 + |\Delta_{G_L}(e^{i\pi/3})|\bigr), \qquad \mathrm{O8} = \frac{1}{L^2}\sum_{i,j=0}^{L-1} \bigl(w^\circ_{G_L}(i, j)\bigr)^2.$$

Then **all `8` observables `O1..O8` are identically invariant under every cyclic rotation $\mathbf{v} \mapsto R_s \mathbf{v}$ without any canonicalization**.

**Proof.**
For `O1..O5`, shifting $\mathbf{v} \mapsto R_s \mathbf{v}$ cyclically permutes the multiset of length-$5$ and length-$6$ windows $\{w_j^{(5)}\}, \{w_j^{(6)}\}$, leaving their arithmetic averages invariant. For `O6..O8`, primitivity ensures all $L$ rotations $R_k \mathbf{v}$ are strictly distinct, so $\rho_{\mathbf{v}} \in S_L$ is uniquely defined with zero tie-breaking ambiguity and satisfies $\rho_{R_s \mathbf{v}}(j) = \rho_{\mathbf{v}}((j+s)\bmod L)$. Hence $X'_j = X_{(j+s)\bmod L}$ and $O'_j = O_{(j+s)\bmod L}$: $G_L(R_s \mathbf{v})$ is an exact horizontal toroidal translation of $G_L(\mathbf{v})$ on $\mathbb{T}^2_L$. By `[P1a]`(4), $|\Delta_{G_L}(-1)|$, $|\Delta_{G_L}(e^{i\pi/3})|$, and $E(w^\circ_{G_L})$ are identically preserved. $\square$

---

## 3. Verified Computational Evidence (`[C]`)

All computations were executed via `replay.sh` (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s` per binary; total wall time **`9.798 s`**: compile `2.240 s`, Inst 1 `0.073 s`, Inst 2 `0.065 s`, Inst 3 `7.420 s`, exit `0`, **`0` total errors**).

### 3.1 Instrument 1 (`inst1_hfk_grid`): Classical Knots (`[P1a]`) & Algebraic Rigidity (`[P1b]`)

**Classical Knot Benchmark & Axiom Verification (`0` errors across $\partial^2 = 0$, $\partial_{\mathrm{filt}}^2 = 0$, grading drop, integrality, $V^{\otimes(n-1)}$ division, winding-determinant categorification, $\dim H_0 = \dim H_{-(n-1)} = 1$, and $\tau_{\mathrm{bot}} = \tau - (n-1)$):**

| Knot | $n$ | $n!$ | $\ell$ | $\mathrm{rk}\,\widehat{HFK}$ | $g(K)$ | Fibered | $\tau(K)$ | $\widehat{HFK}(K)$ Poincaré Polynomial | $\Delta_K(t)$ | Errors |
| :--- | --: | ---: | --: | --: | --: | --: | --: | :--- | :--- | --: |
| $0_1$ | 2 | 2 | 1 | 1 | 0 | 1 | `0` | $q^0 t^0$ | $1$ | 0 |
| $0_1$ | 3 | 6 | 1 | 1 | 0 | 1 | `0` | $q^0 t^0$ | $1$ | 0 |
| $0_1$ | 4 | 24 | 1 | 1 | 0 | 1 | `0` | $q^0 t^0$ | $1$ | 0 |
| $0_1$ | 5 | 120 | 1 | 1 | 0 | 1 | `0` | $q^0 t^0$ | $1$ | 0 |
| $3_1^+$ | 5 | 120 | 1 | 3 | 1 | 1 | `+1` | $q^0 t^1 + q^{-1} t^0 + q^{-2} t^{-1}$ | $t - 1 + t^{-1}$ | 0 |
| $3_1^-$ | 5 | 120 | 1 | 3 | 1 | 1 | `-1` | $q^2 t^1 + q^1 t^0 + q^0 t^{-1}$ | $t - 1 + t^{-1}$ | 0 |
| $4_1$ | 6 | 720 | 1 | 5 | 1 | 1 | `0` | $q^1 t^1 + 3 q^0 t^0 + q^{-1} t^{-1}$ | $-t + 3 - t^{-1}$ | 0 |
| $5_1^+$ | 7 | 5,040 | 1 | 5 | 2 | 1 | `+2` | $q^0 t^2 + q^{-1} t^1 + q^{-2} t^0 + q^{-3} t^{-1} + q^{-4} t^{-2}$ | $t^2 - t + 1 - t^{-1} + t^{-2}$ | 0 |
| $5_1^-$ | 7 | 5,040 | 1 | 5 | 2 | 1 | `-2` | $q^4 t^2 + q^3 t^1 + q^2 t^0 + q^1 t^{-1} + q^0 t^{-2}$ | $t^2 - t + 1 - t^{-1} + t^{-2}$ | 0 |

- **Grid Stabilization Audit ($0_1$, $n = 2 \to 3 \to 4 \to 5$):** `0` errors.
- **Mirror-Chirality & Amphicheirality Audit:** $3_1^+/3_1^-$ `0` errors; $5_1^+/5_1^-$ `0` errors; $4_1$ self-mirror `0` errors.
- **Toroidal Cyclic-Shift Invariance Audit:** All `25` row/column shifts of $3_1^+$ plus all `36` row/column shifts of $4_1$ (`61` grids total, full $\partial^2 = 0$, $\widehat{HFK}$, $\tau$, $\Delta(-1)$, $\Delta(e^{i\pi/3})$, $E(w^\circ)$): **`0` errors**.
- **$2$-Adic Cyclic Ruler-Word $5$-Map Invariance (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):** Identical across all `5` maps with **`0` errors** at $k=3$ ($n=4$: $\ell=2, \mathrm{rk}=2, g=0, \tau=0$), $k=4$ ($n=8$: $\ln(1+|\Delta(-1)|) = 1.791759$, $\ln(1+|\Delta(e^{i\pi/3})|) = 1.098612$, $E(w^\circ) = 0.128906$), and $k=5$ ($n=16$: $\ln(1+|\Delta(-1)|) = 5.111988$, $E(w^\circ) = 0.163086$).

**Prime-Affine Toroidal Grids $G_p(q, d)$ Across $p \in [11, 43]$ (`0` errors across all `4` $q=3$ maps `3x+1, 3x-1, 3x+5, 3x+p`; plus exact full MOS grid homology on $p = 5, 7$ with `0` errors):**

| $p$ | $n$ | `3x+1 / 3x-1 / 3x+5 / 3x+p`: $(\ell, \ln(1+|\Delta(-1)|), \ln(1+|\Delta(\zeta_6)|), E(w^\circ))$ | `5x+1` | `7x+1` | 4-Map Err |
| --: | --: | :--- | :--- | :--- | --: |
| 11 | 10 | `(2, 1.946, 0.000, 0.2516)` | `(2, 1.099, 0.693, 0.2400)` | `(1, 1.386, 0.000, 0.2281)` | 0 |
| 13 | 12 | `(4, 0.000, 1.386, 0.3196)` | `(3, 0.000, 0.000, 0.3033)` | `(1, 1.792, 1.099, 0.3588)` | 0 |
| 17 | 16 | `(1, 2.485, 1.609, 0.5166)` | `(1, 3.584, 1.099, 0.4840)` | `(1, 3.584, 1.099, 0.4840)` | 0 |
| 19 | 18 | `(1, 3.091, 0.000, 0.6218)` | `(2, 2.565, 1.386, 0.6122)` | `(6, 0.000, 0.000, 0.5792)` | 0 |
| 23 | 22 | `(2, 0.000, 0.000, 0.8929)` | `(1, 6.131, 0.000, 0.8302)` | `(1, 3.091, 0.000, 0.8230)` | 0 |
| 29 | 28 | `(1, 5.537, 0.693, 1.3804)` | `(2, 5.153, 1.609, 1.3121)` | `(4, 3.219, 0.000, 1.2924)` | 0 |
| 31 | 30 | `(1, 5.247, 2.303, 1.5597)` | `(10, 0.000, 3.611, 1.4669)` | `(2, 6.188, 0.000, 1.4435)` | 0 |
| 37 | 36 | `(2, 8.666, 2.833, 2.1953)` | `(1, 9.092, 2.197, 2.0558)` | `(4, 8.525, 2.303, 2.0195)` | 0 |
| 41 | 40 | `(5, 0.000, 0.000, 2.6888)` | `(2, 6.293, 3.611, 2.5125)` | `(1, 6.985, 2.833, 2.5177)` | 0 |
| 43 | 42 | `(1, 9.985, 2.079, 2.9421)` | `(1, 8.438, 2.944, 2.7488)` | `(7, 0.000, 0.000, 2.7265)` | 0 |

*(Note: at $p = 17$, $5 \cdot 7 \equiv 1 \pmod{17}$, so $G_{17}(7, 1)$ is the exact diagonal transpose / mirror of $G_{17}(5, 1)$, providing an independent algebraic cross-check of the identical invariants `(1, 3.584, 1.099, 0.4840)`.)*

---

### 3.2 Instrument 2 (`inst2_bulk_hfk`): 512-Bit Bulk Exact $\widehat{HFK}$ / $\widehat{HFL}$ Ensembles (`[P2]`)

Precomputation audit across all `120` $S_5$ knots ($5 \times 5$) and all `729` carry words mapping into $D_6$ ($6 \times 6$): **`0` errors**. All `24,000` 512-bit windows ran with **`0` overflows**. On all six `3x+d` maps, **`12,000 / 12,000` (`100.0000%`)** of MSB-carry windows landed on the exact `7` legal Sturmian words.

| Ensemble | ChA $\mathbb{E}[\mathrm{rk}_5]$ | ChA $\mathbb{E}[\tau_5]$ | ChA $Z_{\mathrm{rk}}$ vs `3x+1` | ChB $\mathbb{E}[\mathrm{rk}_6]$ | ChB $\mathbb{E}[g_6]$ | ChB $\mathbb{E}[\tau_6]$ | ChB $\mathbb{E}[\mathrm{thk}_6]$ | ChB $P(\mathrm{nt})$ | ChB $Z_{\mathrm{rk}}$ vs `3x+1` | ChB $Z_{\mathrm{thk}}$ vs `3x+1` |
| :--- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| **Theory `3x+d`** | — | — | — | **6.0782** | **0.8496** | **-0.1699** | **1.0000** | **1.0000** | — | — |
| `3x+1` | 1.3970 | -0.1965 | `+0.00` | 6.1630 | 0.8770 | -0.1750 | 0.9775 | 1.0000 | `+0.00` | `+0.00` |
| `3x-1` | 1.4400 | -0.2160 | `+1.67` | 6.0210 | 0.8440 | -0.1660 | 0.9905 | 1.0000 | `-0.82` | `+0.50` |
| `3x+5` | 1.4050 | -0.1975 | `+0.32` | 6.1790 | 0.8550 | -0.1765 | 1.0265 | 1.0000 | `+0.09` | `+1.88` |
| `3x-5` | 1.4050 | -0.1945 | `+0.32` | 5.9560 | 0.8230 | -0.1605 | 1.0110 | 1.0000 | `-1.21` | `+1.28` |
| `3x+7` | 1.3790 | -0.1845 | `-0.72` | 5.9620 | 0.8285 | -0.1625 | 0.9990 | 1.0000 | `-1.17` | `+0.82` |
| `3x+11` | 1.4100 | -0.1990 | `+0.51` | 6.0750 | 0.8495 | -0.1690 | 1.0005 | 1.0000 | `-0.51` | `+0.88` |
| `5x+1` | 1.4030 | -0.1955 | `+0.24` | 6.1755 | 0.9235 | -0.2960 | 0.3330 | 0.3685 | `+0.06` | **`-30.33`** |
| `7x+1` | 1.4460 | -0.2180 | `+1.90` | 1.8375 | 0.0000 | +0.0000 | 0.8375 | 0.8375 | **`-35.12`** | **`-6.93`** |
| `F_2[t]` | 1.4110 | -0.2005 | `+0.55` | **1.0000** | **0.0000** | **+0.0000** | **0.0000** | **0.0000** | **`-42.02`** | **`-52.97`** |
| `SyncVM3(0.25)` | 1.8390 | -0.4175 | **`+15.58`** | 3.7960 | 0.5655 | -0.0915 | 0.4025 | 0.6370 | **`-14.66`** | **`-25.28`** |
| `Geom(1/2)` | 1.4220 | -0.2040 | `+0.98` | 3.5280 | 0.4595 | -0.0730 | 0.5310 | 0.6640 | **`-16.96`** | **`-18.66`** |
| `IID-Carry(a3)` | 1.3970 | -0.1905 | `+0.00` | 3.6605 | 0.5085 | -0.0785 | 0.4870 | 0.6615 | **`-15.93`** | **`-20.66`** |

- **Bulk 6-Map $d$-Blindness Certification (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`):** Channel A `max |Z| = 2.457`, Channel B `max |Z| = 1.881` (all `< 3`).

---

### 3.3 Instrument 3 (`inst3_cycle_hfk`): All-`413` Real Primitive Cycle Atlas (`[P3]`)

- **Precomputation Audit:** `240 / 240` $5 \times 5$ grids and `1,440 / 1,440` $6 \times 6$ grids verified with full $\partial^2 = 0$, $\partial_{\mathrm{filt}}^2 = 0$, exact grading drop, exact $V^{\otimes(n-\ell)}$ division, exact Alexander determinant, and exact $\tau$: **`0` errors**.
- **Census Audit:** Exact **`413`** primitive cycles ($\gcd(x_{\min}, |d|) = 1$, $L \ge 5$, $x_{\min} \le 200{,}000$, `max L = 167`, **`6,017`** non-trivial cyclic shifts, **`0`** negative-$d$ `3x+d` StratA cycles).
- **Audit 1 (Toroidal Shift Invariance):** **`rot_errs = 0`** across all **`6,017`** non-trivial shifts (`48,136` observable evaluations).
- **Audit 2 (Arrangement Sensitivity & Sorted-Multiset Positive Control):** **`8 / 8`** sensitive observables, **`max |Z_pos| = 148.04`**:
  - `O1_rk5`: `n=407, Z_pos = +76.4` | `O2_tau5`: `n=398, Z_pos = -63.6` | `O3_g5`: `n=409, Z_pos = +83.6` | `O4_lrk6`: `n=412, Z_pos = +64.0`
  - `O5_thk6`: `n=405, Z_pos = +72.8` | `O6_D(-1)`: `n=405, Z_pos = -10.4` | `O7_D(z6)`: `n=402, Z_pos = -8.7` | `O8_Ew`: `n=408, Z_pos = +148.0`

**Stouffer $Z$-Matrix — Null $\mathcal{P}(\mathbf{v})$ (Exact Primitive Multiset Permutations, $M = 200$, Bonferroni $\alpha = 0.01$ threshold `3.574`):**

| Stratum | $N$ | `O1_rk5` | `O2_tau5` | `O3_g5` | `O4_lrk6` | `O5_thk6` | `O6_D(-1)` | `O7_D(z6)` | `O8_Ew` |
| :--- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| `3x+d_pos_A` | 92 | +0.14 | -1.24 | +0.49 | -0.21 | -0.13 | -1.78 | -0.84 | +0.52 |
| `3x+d_pos_B` | 41 | +0.44 | -0.84 | +0.31 | -0.62 | +0.74 | -0.33 | -0.68 | -1.63 |
| `3x+d_neg_B` | 79 | -0.46 | +0.01 | -0.61 | -0.28 | -0.28 | +0.45 | -0.68 | +0.09 |
| `5x+d_pos_A` | 34 | -0.42 | -0.15 | -0.78 | -0.37 | +0.70 | +1.01 | +1.13 | +0.26 |
| `5x+d_pos_B` | 74 | +2.67 | -0.84 | +2.50 | -0.14 | +0.17 | +0.10 | +1.63 | +1.47 |
| `5x+d_neg_A` | 10 | -0.88 | +0.46 | -1.04 | -1.33 | -0.80 | -1.30 | -0.29 | -1.54 |
| `5x+d_neg_B` | 21 | +0.18 | +1.56 | +0.12 | -0.24 | -1.84 | +1.11 | +0.41 | +0.56 |
| `7x+d_ALL` | 62 | +0.71 | -0.66 | +0.98 | +0.09 | -1.11 | +1.10 | +0.51 | +1.54 |
| **`3x+d_ALL_B`** | **120** | **-0.11** | **-0.49** | **-0.32** | **-0.59** | **+0.21** | **+0.17** | **-0.95** | **-0.88** |

**Stouffer $Z$-Matrix — Null $\mathcal{G}(L, S)$ (Uniform Primitive Compositions, $M = 200$, Bonferroni $\alpha = 0.01$ threshold `3.574`):**

| Stratum | $N$ | `O1_rk5` | `O2_tau5` | `O3_g5` | `O4_lrk6` | `O5_thk6` | `O6_D(-1)` | `O7_D(z6)` | `O8_Ew` |
| :--- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| `3x+d_pos_A` | 92 | -0.36 | -0.95 | +0.04 | -0.26 | -0.01 | -2.13 | -0.68 | +0.08 |
| `3x+d_pos_B` | 41 | +0.99 | -0.99 | +0.96 | +0.12 | +1.11 | -0.09 | -0.73 | -1.30 |
| `3x+d_neg_B` | 79 | -0.61 | -0.04 | -0.56 | +0.25 | -0.16 | +0.52 | -0.38 | +0.25 |
| `5x+d_pos_A` | 34 | -0.21 | -0.36 | -0.70 | -0.63 | +0.15 | +1.10 | +1.13 | +0.22 |
| `5x+d_pos_B` | 74 | +2.48 | -0.60 | +2.34 | -0.09 | +0.41 | +0.07 | +1.58 | +1.43 |
| `5x+d_neg_A` | 10 | -0.33 | -0.06 | -0.33 | -0.24 | -0.60 | -1.05 | -0.00 | -0.79 |
| `5x+d_neg_B` | 21 | +0.25 | +1.44 | +0.19 | +0.12 | -1.82 | +1.24 | +0.30 | +0.71 |
| `7x+d_ALL` | 62 | +0.61 | -0.36 | +0.82 | -2.61 | -2.36 | +1.02 | +0.34 | +1.27 |
| **`3x+d_ALL_B`** | **120** | **+0.09** | **-0.62** | **+0.11** | **+0.27** | **+0.52** | **+0.37** | **-0.74** | **-0.56** |

- **Bonferroni Summary (`128` disjoint cells, $\alpha = 0.01$ threshold `3.574`):**
  - Null $\mathcal{P}(\mathbf{v})$: **`0 / 64` exceedances**, `max |Z| = 2.67` (`5x+d_pos_B / O1_rk5`).
  - Null $\mathcal{G}(L, S)$: **`0 / 64` exceedances**, `max |Z| = 2.61` (`7x+d_ALL / O4_lrk6`).
  - Pooled `3x+d_ALL_B` ($N = 120$): **`max |Z| = 0.95`** under $\mathcal{P}(\mathbf{v})$ and **`max |Z| = 0.74`** under $\mathcal{G}(L, S)$.

---

## 4. Synthesis & Elimination Verdict (`[R]`)

1. **Why Continent `C471` Fails as a Collatz-Specific Obstruction (`[R]`):**
   Every topological-homological invariant in the combinatorial Heegaard Floer hierarchy ($\widehat{HFK}$, Seifert genus $g$, fiberedness, Ozsváth–Szabó $\tau$, Floer $\delta$-thickness, global $L \times L$ Alexander determinant $|\Delta(-1)|$, unit-circle evaluation $|\Delta(e^{i\pi/3})|$, and gauge-invariant toroidal winding energy $E(w^\circ)$) is blind to the exact Diophantine distinction between `3x+1` (no nontrivial positive cycles) and `3x-1` / `3x+5` / `3x+d` (abundant nontrivial cycles). In finite modular arithmetic, $2$-adic ruler shifts (`[P1b]`(1)) and prime-affine fixed-point shifts (`[P1b]`(2)) act strictly by toroidal grid translations, which are exact grid isotopies. In the 512-bit bulk, MSB carries depend solely on the slope $\alpha_3 = \log_2 3 - 1$ up to $O(|d|/x)$ (`[P2]`), locking all six `3x+d` maps onto the same exact `7`-word Sturmian Floer distribution while cleanly rejecting $\mathbb{F}_2[t]$, `5x+1`, `7x+1`, `SyncVM3(0.25)`, `Geom(1/2)`, and rate-matched `IID-Carry(a3)`. Finally, on the exact `413`-cycle primitive atlas (`[P3]`), despite massive arrangement sensitivity (`8/8` observables, `max |Z_pos| = 148.04`) and zero cyclic-shift error (`rot_errs = 0` over `6,017` shifts), **zero** of `128` Stouffer cells exceed Bonferroni significance (`0/64` under $\mathcal{P}(\mathbf{v})$, `0/64` under $\mathcal{G}(L, S)$).
2. **Disposition:** Record **Elimination Filter Test `498` (`C471`, Combinatorial Heegaard Floer Knot Homology)** as **`[R]` (Closed / Eliminated)** with proved theorems `[P1a]`, `[P1b]`, `[P2]`, `[P3]`, exact `0`-error C11 replay (`9.798 s`), and `0` LOC Lean written.

---

## Part II: Continent `C472` (Test `499`) — Donaldson–Thomas Invariants & Kontsevich–Soibelman Wall-Crossing

# Wave 201B-B (`C472`, Elimination Filter Test `499`): Donaldson–Thomas Invariants, Kontsevich–Soibelman Quantum Dilogarithm Wall-Crossing, Cluster-Poisson Automorphisms & 3D Plane-Partition Generating Series on Collatz Dynamics

## Executive Verdict

- **Continent:** `C472` — Donaldson–Thomas (DT) invariants, Kontsevich–Soibelman (KS) quantum dilogarithm wall-crossing, Reineke framed-quiver Betti polynomials, classical birational KS symplectic cluster automorphisms, Zamolodchikov Y-system periodicity, and MacMahon 3D plane-partition ($M(q)$) generating series.
- **Overall Elimination Filter Verdict:** **`[R]` REFUTED as a `3x+1`-specific Collatz obstruction mechanism**, paired with four proved exact structural theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`) and zero-error C11 numerical verification (`[C]`, total wall time `8.444 s`, `0` self-test / invariance / theorem errors across all three standalone instruments).
- **Why `C472` is Eliminated (`[R]`):**
  1. **Exact $2$-Adic Collapse (`[P1b]`):** Every odd affine map $T_{q,d}$ shares the exact same $2$-adic ruler word up to cyclic shift because $q \in \mathbb{Z}_2^\times$, collapsing all five maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) onto identical KS cluster-Poisson monodromy, nonlinear growth, and periodic dilogarithm action (`max_diff <= 8.88e-16` for $k = 3\dots 7$).
  2. **Exact Prime-Affine $d$-Invariance (`[P1b]`):** Over $\mathbb{F}_p$ ($p \in [11, 43]$), the scaling bijection $u \mapsto d u$ conjugates the affine Schreier quiver $Q_p(q, d)$ to $Q_p(q, 1)$ for all $p \nmid d$, giving exact `3`-map $d$-invariance (`3x+1 == 3x-1 == 3x+5`, `max_diff = 1.78e-15`) while separating only $q$ (`5x+1`, `7x+1`: `10/10` primes) and the Abelian degeneracy $p \mid d$ (`3x+p`: `10/10` primes, commutator count `0` vs `p`).
  3. **High-Altitude Bulk $d$-Blindness Despite Giant Phase Separation (`[P2]`):** Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows (`0` overflows), MSB-carry KS cluster wall-crossing cleanly locks `3x+d` into a **sub-wild Sturmian finite/tame phase** (`11` and `222` strictly forbidden; `0` violations across `12,000` windows), separating `3x+1` from carry-free $\mathbb{F}_2[t]$ (`-135.27\sigma`, exact $A_2$ period-5 collapse), `Geom(1/2)` (`+56.31\sigma`), rate-matched `IID-Carry(a3)` (`+73.29\sigma`), `SyncVM3(0.25)` (`+92.91\sigma`), wild `5x+1` (`+2,020.55\sigma`), and wild `7x+1` (`+3,233.95\sigma`). Yet all six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) remain **100% bulk $d$-blind** (`max |Z| = 1.290` across all `8` observables).
  4. **Complete Primitive Cycle Null Consistency (`[P3]`):** Across all **`413`** real primitive cycles ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$, verified `0` negative-$d$ `3x+d` `StratA` cycles), `8` strictly cyclic-rotation-invariant KS/DT observables (`0 / 6,017` shift errors, `max_rel = 7.67e-16`; Newton residual `<= 9.99e-15`; Hill's determinant identity `<= 6.19e-15`; `8/8` sensitive with sorted-multiset positive control `max|Z_pos| = 68.07`) yield **`0 / 176` cells** exceeding the Bonferroni $\alpha = 0.01$ threshold `3.574` across all `11` non-empty disjoint strata $\times$ `8` observables $\times$ `2` nulls ($\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$), with global `max |Z| = 2.489` and pooled `3x+d ALL StratB` (`120` cycles) `max |Z| = 1.31`.

---

## Epistemic Tagging Legend

- `[P]`: Proved mathematical theorem with a complete, self-contained proof in this report.
- `[C]`: Exact or machine-precision verified computation produced by `replay.sh`.
- `[R]`: Refuted / eliminated Collatz obstruction mechanism.
- `[H]`: Open structural observation (none left unproved as claims).

---

## 1. Theorem `[P1a]`: Exact Quantum Dilogarithm Wall-Crossing, Reineke Framed-Quiver Betti Numbers, Birational KS Symplectic Automorphisms & 3D Plane Partitions

### Statement `[P1a]`

Let $t = q^{1/2}$, and let $\mathbb{T}_m$ be the noncommutative quantum torus of the $m$-Kronecker quiver $K_m$ ($1 \xrightarrow{m} 2$) with skew-symmetric Euler pairing $\langle (a_1, b_1), (a_2, b_2) \rangle_{\mathrm{skew}} = m(a_1 b_2 - b_1 a_2)$ and basis multiplication
$$x_{\gamma_1} x_{\gamma_2} = t^{\langle \gamma_1, \gamma_2 \rangle_{\mathrm{skew}}} x_{\gamma_1 + \gamma_2} \qquad \bigl(x_1 x_2 = q^m x_2 x_1,\;\; x_{(1,1)} = q^{-m/2} x_1 x_2\bigr).$$
Define the Kontsevich–Soibelman / Faddeev–Kashaev quantum dilogarithm
$$E_q(x) := \prod_{k=0}^\infty \bigl(1 + q^{k + 1/2} x\bigr)^{-1} = \sum_{n=0}^\infty \frac{t^n}{(t^2 - 1)(t^4 - 1)\cdots(t^{2n} - 1)} x^n,$$
with inverse $E_q(x)^{-1} = \prod_{k=0}^\infty (1 + q^{k+1/2} x) = \sum_{n=0}^\infty \frac{t^{n^2}}{(1 - t^2)\cdots(1 - t^{2n})} x^n$. Then:

1. **Exact $A_2$ Noncommutative Pentagon Identity ($m = 1$):**
   $$E_q(x_1) E_q(x_2) = E_q(x_2) E_q(x_{(1,1)}) E_q(x_1) \qquad \text{identically in } \widehat{\mathbb{T}}_1.$$
2. **Exact Slope-Ordered Wall-Crossing Factorization & Motivic DT Spectrum ($K_m$):**
   In $\widehat{\mathbb{T}}_m$, the product $E_q(x_1) E_q(x_2)$ factors uniquely in increasing slope order $\mu(a, b) = a / b \in [0, \infty]$ as
   $$E_q(x_1) E_q(x_2) = \prod_{\mu(\gamma) \uparrow}^{\longrightarrow} \Phi_\gamma\bigl(\Omega_m(\gamma; t)\bigr), \qquad \Phi_\gamma(\Omega) := \prod_{j \in \mathbb{Z}} E_q\bigl((-t)^j x_\gamma\bigr)^{\omega_j},$$
   where $\Omega_m(\gamma; t) = \sum_j c_j t^j = \sum_j \omega_j (-t)^j \in \mathbb{Z}[t, t^{-1}]$ with $\omega_j = (-1)^j c_j$. For coprime $\gamma = (d_1, d_2)$, $\Omega_m(\gamma; t) = t^{-d} P_{t^2}(M_\gamma^{\mathrm{st}}(K_m))$ equals the shifted palindromic Poincaré polynomial of the smooth quiver moduli space of dimension $d = 1 - (d_1^2 + d_2^2 - m d_1 d_2)$, with Behrend-signed classical DT invariant $\Omega_{\mathrm{DT}}(\gamma) = \sum_j \omega_j = (-1)^d \chi(M_\gamma^{\mathrm{st}}(K_m))$, agreeing identically with Reineke's Harder–Narasimhan formula. In particular:
   - For affine $K_2$ ($\mathbb{P}^1$), $\Omega_2(k, k+1) = \Omega_2(k+1, k) = 1$, $\Omega_2(1, 1; t) = t + t^{-1}$ ($\Omega_{\mathrm{DT}}(1,1) = -2 = -\chi(\mathbb{P}^1)$), and $\Omega_2(r, r; t) = 0$ for all $r \ge 2$.
   - For wild $K_3$, the coprime moduli spaces yield palindromic integer Poincaré polynomials including $\Omega_3(1,1) = \Omega_3(1,2) = t^{-2} + 1 + t^2$ ($\chi = 3$), $\Omega_3(1,3) = 1$ ($\chi = 1$), $\Omega_3(2,3) = t^{-6} + t^{-4} + 3t^{-2} + 3 + 3t^2 + t^4 + t^6$ ($\dim = 6$, $\chi = 13$), and $\Omega_3(3,4) = t^{-12} + t^{-10} + 3t^{-8} + 5t^{-6} + 8t^{-4} + 10t^{-2} + 12 + 10t^2 + 8t^4 + 5t^6 + 3t^8 + t^{10} + t^{12}$ ($\dim = 12$, $\chi = 68$), while non-coprime rays yield $\Omega_3(2,2) = t^{-5} + t^{-3} + t^{-1} + t + t^3 + t^5$ ($\Omega_{\mathrm{DT}} = -6$) and $\Omega_3(3,3)$ with $\Omega_{\mathrm{DT}} = +18$.
3. **Classical Birational KS Symplectic Cluster Automorphisms & $K_2$ Markov Integrability:**
   As $q \to 1$, $\mathrm{Ad}_{E_q(x_\gamma)}$ induces the birational automorphism $\mathcal{K}_\gamma(y_\delta) = y_\delta (1 + y_\gamma)^{\langle \gamma, \delta \rangle_{\mathrm{skew}}}$, which satisfies the exact pentagon $\mathcal{K}_{e_1} \circ \mathcal{K}_{e_2} = \mathcal{K}_{e_2} \circ \mathcal{K}_{e_1+e_2} \circ \mathcal{K}_{e_1}$ on $\mathbb{Q}(y_1, y_2)$ and preserves the log-canonical symplectic 2-form $du_1 \wedge du_2$ ($\det(D\mathcal{K}_\gamma) \equiv 1$ in $u_i = \ln y_i$). Furthermore, the 1D $K_m$ cluster-mutation recurrence $y_{n+1} y_{n-1} = (1 + y_n)^m$:
   - has exact period $5$ for $m = 1$ ($A_2$),
   - has exact period $6$ for alternating $(m_n) = (1, 2, 1, 2, \dots)$ ($B_2$),
   - preserves the exact conserved Markov invariant $I_{K_2}(y_{n-1}, y_n) := \frac{y_{n-1} + y_n + 1}{\sqrt{y_{n-1} y_n}}$ for $m = 2$, yielding $y_n = F_{2n-1}^2$ from $(y_0, y_1) = (1, 1)$ ($I_{K_2} \equiv 3$) and exact linear log-growth $\ln y_n = (4\ln\varphi) n + O(1)$.
4. **Zamolodchikov Y-System Periodicity & MacMahon 3D Box-Counting:**
   For every simply-laced Dynkin diagram $\Delta$ with Coxeter number $h$ and opposition involution $\omega = -w_0$, the bipartite Y-system $Y_i(t+1) Y_i(t-1) = \prod_{j \sim i} (1 + Y_j(t))$ satisfies $Y_i(t + h + 2) = Y_{\omega(i)}(t)$ ($A_2$: $P=5$; $A_3$: $P=6$; $A_4$: $P=7$; $D_4$: $P=8$, $\omega = \mathrm{id}$). For $\mathbb{C}^3$, the 0D Behrend-weighted DT partition function equals $Z_{\mathrm{DT}}(\mathbb{C}^3; q) = M(-q)$ where $M(q) = \prod_{n \ge 1} (1 - q^n)^{-n} = \sum_{N \ge 0} p_3(N) q^N$ enumerates 3D plane partitions.

### Proof `[P1a]`

1. **Noncommutative Pentagon:** From $x_1 x_2 = q x_2 x_1$ we have $x_1^n x_2 = x_2 (q x_1)^n$, hence $E_q(x_1) x_2 E_q(x_1)^{-1} = x_2 E_q(q x_1) E_q(x_1)^{-1}$. Since $E_q(q x) / E_q(x) = \prod_{k \ge 1}(1 + q^{k+1/2} x)^{-1} / \prod_{k \ge 0}(1 + q^{k+1/2} x)^{-1} = 1 + q^{1/2} x$, it follows that
   $$E_q(x_1) x_2 E_q(x_1)^{-1} = x_2 (1 + q^{1/2} x_1) = x_2 + q^{1/2} x_2 x_1 = x_2 + q^{-1/2} x_1 x_2 = x_2 + x_{(1,1)}.$$
   Applying $E_q(\cdot)$ to both sides gives $E_q(x_1) E_q(x_2) E_q(x_1)^{-1} = E_q(x_2 + x_{(1,1)})$. Since $x_{(1,1)} x_2 = q^{-1/2} x_1 x_2^2 = q x_2 x_{(1,1)}$, the noncommutative $q$-binomial identity for $B A = q A B$ yields $(A + B)^n = \sum_{k=0}^n \binom{n}{k}_q A^{n-k} B^k$. Because $c_n = (-t)^n / (q; q)_n$ satisfies $c_n \binom{n}{k}_q = c_{n-k} c_k$, we obtain $E_q(A + B) = E_q(A) E_q(B)$ with $A = x_2$, $B = x_{(1,1)}$. Multiplying on the right by $E_q(x_1)$ proves $E_q(x_1) E_q(x_2) = E_q(x_2) E_q(x_{(1,1)}) E_q(x_1)$.
2. **Uniqueness of Slope-Ordered Factorization:** In $\widehat{\mathbb{T}}_m$, $\ln E_q(x) = \sum_{r \ge 1} \frac{(-1)^{r-1}}{r (t^r - t^{-r})} x^r$. Proceeding in strictly increasing slope $\mu = a/b$, after peeling off all factors of slope $< \mu$ on the left from $R$, the lowest-degree remaining term along ray $\gamma = (a, b)$ receives zero contribution from higher slopes, so $\Omega_m(\gamma; t) = (t - t^{-1}) R_\gamma(t)$ is uniquely determined; dividing on the left by $\Phi_\gamma(\Omega_m(\gamma; t))$ cancels $x_\gamma$ identically, and commuting powers $x_{r\gamma}$ along the same ray inductively determine every $\Omega_m(r\gamma; t)$.
3. **Birational Pentagon, Symplectic Invariance, and $K_2$ Markov Conservation:**
   - Direct algebraic substitution for $\mathcal{K}_\gamma(y_\delta) = y_\delta (1 + y_\gamma)^{\langle \gamma, \delta \rangle}$ with $\langle e_1, e_2 \rangle = 1$ gives $(\mathcal{K}_{e_1} \circ \mathcal{K}_{e_2})(y_1, y_2) = \bigl(\frac{y_1}{1 + y_2 + y_1 y_2},\, y_2(1 + y_1)\bigr) = (\mathcal{K}_{e_2} \circ \mathcal{K}_{e_1+e_2} \circ \mathcal{K}_{e_1})(y_1, y_2)$ identically.
   - In log coordinates $u_i = \ln y_i$, $\mathcal{K}_{(a,b)}(u_1, u_2) = (u_1 - b m \ln(1+e^{a u_1 + b u_2}),\, u_2 + a m \ln(1+e^{a u_1 + b u_2}))$, whose Jacobian is $D\mathcal{K}_{(a,b)} = I_2 + m \sigma(a u_1 + b u_2) \binom{-b}{a} \begin{pmatrix} a & b \end{pmatrix}$. Since $\begin{pmatrix} a & b \end{pmatrix} \binom{-b}{a} = 0$, the perturbation is nilpotent of trace $0$ and determinant $0$, so $\det(D\mathcal{K}_{(a,b)}) \equiv 1$.
   - For $y_{n+1} y_{n-1} = (1 + y_n)^2$ with $y_n > 0$, set $a_n := \sqrt{y_n} > 0$, so $a_{n+1} a_{n-1} = 1 + a_n^2$. Then
     $$\frac{a_{n+1} + a_{n-1}}{a_n} = \frac{a_{n+1} a_{n-1} + a_{n-1}^2}{a_n a_{n-1}} = \frac{1 + a_n^2 + a_{n-1}^2}{a_n a_{n-1}} = I_{K_2}(y_{n-1}, y_n).$$
     By symmetry in $(n-1, n+1)$, the same expression equals $\frac{1 + a_{n+1}^2 + a_n^2}{a_{n+1} a_n} = I_{K_2}(y_n, y_{n+1})$. Thus $C := I_{K_2}(y_0, y_1)$ is an exact invariant, and $a_n$ satisfies the exact linear recurrence $a_{n+1} - C a_n + a_{n-1} = 0$. At $(y_0, y_1) = (1, 1)$, $C = 3$, giving characteristic roots $\frac{3 \pm \sqrt{5}}{2} = \varphi^{\pm 2}$, $a_n = F_{2n-1}$, $y_n = F_{2n-1}^2$, and $\ln y_n = 2\ln F_{2n-1} = (4\ln\varphi) n - 2\ln\varphi - \ln 5 + o(1)$.
   - For $m = 1$ ($A_2$) and alternating $(1, 2)$ ($B_2$), direct rational iteration yields $y_{n+5} = y_n$ and $y_{n+6} = y_n$ identically for all $(y_0, y_1) \in \mathbb{R}_{>0}^2$.
4. **Zamolodchikov Periodicity & MacMahon Formula:** Periodicity $Y_i(t + h + 2) = Y_{\omega(i)}(t)$ follows from the finite-type cluster category periodicity theorem (Fomin–Zelevinsky 2003 / Keller 2013), and $Z_{\mathrm{DT}}(\mathbb{C}^3; q) = M(-q)$ follows from torus-fixed ideal sheaves in $\mathbb{C}[x, y, z]$ (3D plane partitions) weighted by Behrend's parity sign $(-1)^N$ (Behrend–Fantechi 2008). $\square$

### Computational Verification `[C]` (`inst1_dt_ks.c`, `0.015 s`, `0` errors)

| Test | Verification Scope | Result | Errors |
| :--- | :--- | :--- | :---: |
| `[P1a.1]` $A_2$ Quantum Pentagon | $D = 8$ ($45$ monomials $\times 29$ points in $\mathbb{F}_{10^9+7}$) | Exact identity | `0` |
| `[P1a.2]` Affine $K_2$ ($\mathbb{P}^1$) | $D = 8$ slope factorization | `9` rays: Schur $= 1$, $\Omega_2(1,1) = t + t^{-1}$ ($\Omega_{\mathrm{DT}} = -2$), $\Omega_2(r,r)=0$ ($r=2,3,4$) | `0` |
| `[P1a.3]` Wild $K_3$ Motivic DT | $D = 7$ factorization vs Reineke HN | `17` palindromic rays; `11/11` exact Reineke HN Betti matches (`d=(2,3)` $\chi=13$; `d=(3,4)` $\chi=68$; `d=(2,2)` $\Omega_{\mathrm{DT}}=-6$; `d=(3,3)` $\Omega_{\mathrm{DT}}=+18$) | `0` |
| `[P1a.4]` Classical Birational KS | `50` random positive seeds | Pentagon `max_err = 3.05e-16`; `max|det(DK)-1| = 0.00e+00` | `0` |
| `[P1a.5]` $K_2$ Squared-Fibonacci | $n \le 10$ ($y_n = F_{2n-1}^2$) | `max_rel = 0.00e+00`; `max|I_K2 - 3| = 0.00e+00` | `0` |
| `[P1a.6]` Zamolodchikov Y-System | `50` seeds each on $A_2, A_3, A_4, D_4$ | $A_2(5): 2.19\text{e-}16$, $A_3(6): 3.77\text{e-}16$, $A_4(7): 3.33\text{e-}16$, $D_4(8): 3.66\text{e-}16$ | `0` |
| `[P1a.7]` MacMahon 3D Box-Stacking | $N = 0\dots 10$ exact enumeration | `1, 1, 3, 6, 13, 24, 48, 86, 160, 282, 500` exact match | `0` |

---

## 2. Theorem `[P1b]`: $2$-Adic Ruler-Word Five-Map Conjugacy & Prime-Affine Schreier Quiver $d$-Rigidity

### Statement `[P1b]`

1. **Exact $2$-Adic Ruler-Word Conjugacy Across All Odd $(q, d)$:**
   For any odd integers $q, d$ and depth $k \ge 3$, let $N = 2^{k-1}$ and define the $2$-adic valuation ruler word $r_k^{(q, d)}(j) := \min\bigl(k,\, v_2(q(2j + 1) + d)\bigr)$ for $j \in \mathbb{Z}/N\mathbb{Z}$. Then $r_k^{(q, d)}$ is an **exact cyclic shift** of the universal ruler word $r_k^{(1, 1)}$:
   $$r_k^{(q, d)}(j) = r_k^{(1, 1)}\!\left(j + \frac{(q^{-1} d \bmod 2^k) - 1}{2} \bmod N\right).$$
   Consequently, EVERY cyclic-rotation-invariant KS cluster-Poisson functional (wild $\mathrm{SL}_2$ monodromy Lyapunov exponent $\lambda_{\mathrm{DT}}^{(k)}$, cyclic-averaged nonlinear log-KS growth $\bar{\Lambda}_{\mathrm{KS}}^{(k)}$, and periodic dilogarithm variational action density $\frac{1}{N}\mathcal{F}(\mathbf{u}^*)$) is **identically equal** across all odd $(q, d)$, including `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`.
2. **Exact Prime-Affine Schreier Quiver $d$-Invariance ($p \nmid d$) vs Abelian Degeneracy ($p \mid d$):**
   For any odd prime $p \nmid q$, let $Q_p(q, d)$ be the $p$-vertex affine Schreier quiver on $\mathbb{F}_p$ with directed permutation arrows $A(x) = q x + d \pmod p$ and $B(x) = 2^{-1} x \pmod p$, skew-symmetric KS exchange matrix $B_{Q_p} = (P_A - P_A^T) + 2(P_B - P_B^T)$, Casimir $\mathcal{C}_p(q, d) = \frac{1}{p}\ln\det(I_p + \frac{1}{4} B_{Q_p}^T B_{Q_p})$, and commutator defect $\kappa_p(q, d) = \#\{x \in \mathbb{F}_p : A(B(x)) \neq B(A(x))\}$. Then:
   - For every $d \not\equiv 0 \pmod p$, the scaling bijection $S_d(u) = d u \pmod p$ induces an exact quiver isomorphism $Q_p(q, 1) \xrightarrow{\sim} Q_p(q, d)$ ($P_A(q, d) = S_d P_A(q, 1) S_d^{-1}$, $P_B = S_d P_B S_d^{-1}$), forcing exact $d$-invariance of $\mathcal{C}_p$, $\kappa_p = p$, and every $S_d$-equivariant KS cluster-Poisson flow (`3x+1 == 3x-1 == 3x+5` for all $p \ge 11$).
   - When $d \equiv 0 \pmod p$ (`3x+p`), $A$ and $B$ commute ($\kappa_p(q, p) = 0$) and share the fixed point $0$, breaking the isomorphism on every prime $p$.

### Proof `[P1b]`

1. Since $q$ is odd, $q \in (\mathbb{Z}/2^k\mathbb{Z})^\times$ is a $2$-adic unit, so $v_2(q z) = v_2(z)$ for every $z \in \mathbb{Z}$. Let $c := q^{-1} d \bmod 2^k$ (odd). Then $q(2j + 1) + d \equiv q(2j + 1 + c) \pmod{2^k}$, so
   $$\min\bigl(k,\, v_2(q(2j + 1) + d)\bigr) = \min\bigl(k,\, v_2(2j + 1 + c)\bigr) = \min\bigl(k,\, v_2\bigl(2(j + s) + 2\bigr)\bigr) = r_k^{(1, 1)}(j + s \bmod N),$$
   where $s = \frac{c - 1}{2} \in \mathbb{Z}/N\mathbb{Z}$. Any functional invariant under cyclic shifts $j \mapsto j + s \bmod N$ is therefore independent of $(q, d)$.
2. For $d \in \mathbb{F}_p^\times$, $S_d^{-1}(A(S_d(u))) = d^{-1}(q d u + d) = q u + 1$ and $S_d^{-1}(B(S_d(u))) = d^{-1}(2^{-1} d u) = 2^{-1} u$. Thus $B_{Q_p(q, d)} = P_{S_d} B_{Q_p(q, 1)} P_{S_d}^T$ is orthogonally conjugate, preserving $\det(I_p + \frac{1}{4} B^T B)$ and all $P_{S_d}$-equivariant dynamics. Moreover, $A(B(x)) - B(A(x)) \equiv (q 2^{-1} x + d) - 2^{-1}(q x + d) \equiv 2^{-1} d \pmod p$, which is nonzero for all $x \in \mathbb{F}_p$ iff $p \nmid d$ ($\kappa_p = p$) and identically zero iff $p \mid d$ ($\kappa_p = 0$). $\square$

### Computational Verification `[C]` (`inst1_dt_ks.c`, `0` errors)

- **$2$-Adic Ruler-Word KS Monodromy ($k = 3\dots 7$, 5 maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):**

| Depth $k$ ($N = 2^{k-1}$) | $\lambda_{\mathrm{DT}}^{(k)}$ | $\bar{\Lambda}_{\mathrm{KS}}^{(k)}$ | $\frac{1}{N}\mathcal{F}(\mathbf{u}^*)$ | `5`-Map `max_diff` |
| :---: | :---: | :---: | :---: | :---: |
| `3` (`4`) | `1.212992306` | `0.123255872` | `1.386200986` | `2.220e-16` |
| `4` (`8`) | `1.239315800` | `0.138264011` | `1.452931723` | `0.000e+00` |
| `5` (`16`) | `1.250182219` | `0.151344877` | `1.481267314` | `4.441e-16` |
| `6` (`32`) | `1.254809236` | `0.156904570` | `1.493642676` | `2.220e-16` |
| `7` (`64`) | `1.256823960` | `0.159304013` | `1.499154718` | `8.882e-16` |

- **Prime-Affine Schreier Quiver KS Rigidity (`10` primes $p \in [11, 43]$):**
  - Exact `3`-map $d$-invariance (`3x+1 == 3x-1 == 3x+5`): `max_diff = 1.776e-15` across all `10` primes (`0` discrepancies).
  - Exact separation from Abelian `3x+p`: `10 / 10` primes (`comm = p` vs `0`, distinct Casimir on every prime).
  - Exact separation from `5x+1` (`10 / 10`) and `7x+1` (`10 / 10`).

---

## 3. Theorem `[P2]`: High-Altitude 512-Bit Bulk KS Wall-Crossing Phase Transition & Sturmian Sub-Wild Locking

### Statement `[P2]`

Consider the exact overflow-free log-KS cluster mutation $u_{n+1} = -u_{n-1} + c_n \operatorname{softplus}(u_n)$ ($u_0 = u_1 = 0$, $\operatorname{softplus}(u) = \ln(1 + e^u)$) driven by the high-altitude MSB bit-length increment $c_n = \lfloor \log_2(q x_n + d) \rfloor - \lfloor \log_2 x_n \rfloor$ ($x_n \sim 2^{511} \gg |d|$), with growth rate $\Lambda_{\mathrm{KS}}(W) = \frac{1}{W}\ln(1 + \max(|u_W|, |u_{W-1}|))$ and symplectic Jacobian Lyapunov rate $\lambda_{\mathrm{jac}}(W) = \frac{1}{W}\ln(\|J_W\|_F / \sqrt{2})$. Then:

1. **Phase I — Finite $A_2$ Exact Period-5 Collapse ($\mathbb{F}_2[t]$):** On carry-free polynomial Collatz over $\mathbb{F}_2[t]$, $c_n \equiv 1$ identically, so the orbit has exact period $5$, $u_{5k} = u_{5k+1} = 0$, $J_{5k} = I_2$, and $\Lambda_{\mathrm{KS}}(45) = \lambda_{\mathrm{jac}}(45) = 0$ identically.
2. **Phase II — Sub-Wild Sturmian Finite/Tame Locking & Exact Bulk $d$-Blindness (`3x+d`):** For any fixed $d$ and $x_n \gg |d|$, writing $\theta_n = \{\log_2 x_n\} \in [0, 1)$ and $\alpha_3 = \log_2(3/2) \in (1/2, 2/3)$, we have $c_n = 1 + \mathbf{1}[\theta_n + \alpha_3 \ge 1] \in \{1, 2\}$ up to $O(|d|/x_n) = O(2^{-500})$, obeying the irrational rotation $\theta_{n+1} = \{\theta_n + \alpha_3\} + O(2^{-500})$. Hence:
   - The patterns `11` and `222` are strictly forbidden: every carry word is a concatenation solely of the finite-$B_2$ block `12` (exact period $6$) and `122`, never invoking any wild $K_m$ ($m \ge 3$) wall-crossing step.
   - Because $\alpha_3$ is independent of $d$, the high-altitude carry distribution and all KS functionals are **asymptotically $d$-blind** across all `3x+d` maps up to $O(2^{-500})$.
3. **Phase III — Wild $K_3$ Positivity & Double-Exponential Explosion (`5x+1`, `7x+1`):** Whenever $c_n \ge 2$ for all $n \ge 1$ and $u_0 = u_1 = 0$, the orbit is strictly increasing and positive ($u_{n+1} > u_n > 0$ for all $n \ge 1$), and every wild $K_3$ step ($c_n = 3$) at least doubles $u_n$ ($u_{n+1} > 3 u_n - u_{n-1} > 2 u_n$). Letting $N_3(W) = \#\{1 \le n \le W : c_n = 3\}$,
   $$u_{W+1} > (2\ln 2)\cdot 2^{N_3(W)} \implies \liminf_{W \to \infty} \Lambda_{\mathrm{KS}}(W) \ge (\ln 2)\, \alpha_q > 0,$$
   yielding strict wild positive lower bounds $\Lambda_{\mathrm{KS}} \ge \ln(5/4) = 0.22314$ for `5x+1` ($\alpha_5 = \log_2(5/4)$) and $\Lambda_{\mathrm{KS}} \ge \ln(7/4) = 0.55962$ for `7x+1` ($\alpha_7 = \log_2(7/4)$).

### Proof `[P2]`

1. **Phase I:** In $\mathbb{F}_2[t]$, $\deg((t+1)f(t) + 1) = \deg f(t) + 1$ for every polynomial of degree $\ge 1$, so $c_n \equiv 1$. By `[P1a]`, $y_{n+1} y_{n-1} = 1 + y_n$ has exact period $5$ for all $(y_0, y_1) \in \mathbb{R}_{>0}^2$, so the 5-step return map is the identity map on $\mathbb{R}^2$, forcing $u_{45} = u_{46} = 0$ and $J_{45} = I_2$ ($\|I_2\|_F = \sqrt{2}$, hence $\lambda_{\mathrm{jac}}(45) = 0$).
2. **Phase II:** Since $\log_2(3 x_n + d) = \log_2 x_n + 1 + \alpha_3 + O(|d|/x_n)$, $c_n = \lfloor \theta_n + 1 + \alpha_3 \rfloor \in \{1, 2\}$. Because $\alpha_3 > 1/2$, $\theta_n \in [0, 1-\alpha_3)$ implies $\theta_{n+1} = \theta_n + \alpha_3 \in [\alpha_3, 1) \subset [1-\alpha_3, 1)$, forbidding `11`. Because $\alpha_3 < 2/3$, two consecutive $2$'s force $\theta_n \in [2 - 2\alpha_3, 1)$, so $\theta_{n+2} = \theta_n + 2\alpha_3 - 2 \in [0, 2\alpha_3 - 1) \subset [0, 1-\alpha_3)$, forbidding `222`. The $O(|d|/x_n)$ error is $< 2^{-500}$ at 512 bits, proving bulk $d$-blindness.
3. **Phase III:** For `5x+1` and `7x+1`, $\log_2 q \in (2, 3)$, so $c_n \in \{2, 3\}$ for all $n$. We prove $u_{n+1} > u_n \ge 0$ by induction on $n \ge 1$. Base: $u_0 = u_1 = 0$, $u_2 = c_1 \ln 2 \ge 2\ln 2 > 0 = u_1$. Inductive step: assume $u_n > u_{n-1} \ge 0$. Since $\operatorname{softplus}(u) = u + \ln(1 + e^{-u}) > u$ for all $u \in \mathbb{R}$ and $c_n \ge 2$,
   $$u_{n+1} = c_n \operatorname{softplus}(u_n) - u_{n-1} > c_n u_n - u_{n-1} = (c_n - 1) u_n + (u_n - u_{n-1}) > (c_n - 1) u_n.$$
   Hence $u_{n+1} > u_n$ whenever $c_n = 2$, and $u_{n+1} > 2 u_n$ whenever $c_n = 3$. By induction, $u_{W+1} > u_2 \cdot 2^{N_3(W) - \mathbf{1}[c_1=3]} \ge (\ln 2) \cdot 2^{N_3(W)}$. Since $\theta_n$ evolves by irrational rotation by $\alpha_q = \log_2(q/4)$, Weyl equidistribution gives $\lim_{W\to\infty} N_3(W)/W = \alpha_q$, yielding $\liminf_{W\to\infty} \Lambda_{\mathrm{KS}}(W) \ge (\ln 2)\alpha_q$. $\square$

### Computational Verification `[C]` (`inst2_bulk_dt.c`, `0.186 s`, `0` errors)

- **Exact Phase Benchmarks (`[P2.0]`):** $A_2(W=45)$: $\Lambda = 0.00\text{e+}00$, $\lambda_{\mathrm{jac}} = 0.00\text{e+}00$; $B_2(W=48)$: $\Lambda = 4.63\text{e-}18$, $\lambda_{\mathrm{jac}} = 1.16\text{e-}18$; $K_2$: $D_{K_2} = 3.13\text{e-}16$; $K_3(W=24)$: $\Lambda = 0.962029$ vs exact $2\ln\varphi = 0.962424$.
- **Integrity Audits (`[P2.1]`):** `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows: `overflows = 0`, `sturmian_viol = 0`, `f2t_carry_errs = 0`, `max|det(J) - 1| = 1.402e-15`.

| Ensemble | Ch.A $\Lambda_{\mathrm{KS}}$ (`Z`) | Ch.A $\lambda_{\mathrm{jac}}$ (`Z`) | Ch.A $D_{K_2}$ | Ch.B $\Lambda_{\mathrm{KS}}$ (`Z` vs `3x+1`) | Ch.B $\lambda_{\mathrm{jac}}$ (`Z` vs `3x+1`) | Ch.B $\Delta_{\mathrm{trop}}$ | Ch.B $D_{K_2}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `0.214306` (`+0.00`) | `0.176964` (`+0.00`) | `1.2280` | `0.035069` (`+0.00`) | `0.013520` (`+0.00`) | `0.021495` | `0.1381` |
| `3x-1` | `0.211454` (`-0.88`) | `0.175020` (`-0.60`) | `1.2255` | `0.035093` (`+0.07`) | `0.013550` (`+0.10`) | `0.021369` | `0.1382` |
| `3x+5` | `0.210820` (`-1.08`) | `0.173772` (`-0.98`) | `1.2204` | `0.035133` (`+0.17`) | `0.013585` (`+0.21`) | `0.021602` | `0.1385` |
| `3x-5` | `0.213052` (`-0.39`) | `0.176498` (`-0.14`) | `1.2245` | `0.035218` (`+0.41`) | `0.013472` (`-0.15`) | `0.021315` | `0.1383` |
| `3x+7` | `0.211045` (`-1.03`) | `0.174242` (`-0.86`) | `1.2133` | `0.035306` (`+0.65`) | `0.013549` (`+0.10`) | `0.021313` | `0.1383` |
| `3x+11` | `0.210480` (`-1.20`) | `0.172815` (`-1.29`) | `1.2089` | `0.035079` (`+0.03`) | `0.013469` (`-0.16`) | `0.021276` | `0.1389` |
| `5x+1` | `0.214456` (`+0.05`) | `0.176981` (`+0.01`) | `1.2472` | `0.523744` (`+1754.91`) | `0.500638` (`+2020.55`) | `0.480327` | `3.6142` |
| `7x+1` | `0.211384` (`-0.91`) | `0.173950` (`-0.93`) | `1.2188` | `0.850298` (`+2907.65`) | `0.830851` (`+3233.95`) | `0.793162` | `14.9000` |
| `F_2[t]` | `0.213115` (`-0.37`) | `0.176079` (`-0.27`) | `1.2395` | `0.000000` (`-135.27`) | `0.000000` (`-61.04`) | `0.000000` | `0.0771` |
| `SyncVM3(0.25)` | `0.256808` (`+11.53`) | `0.219699` (`+11.51`) | `1.5345` | `0.107493` (`+92.13`) | `0.085114` (`+92.91`) | `0.078114` | `0.4900` |
| `Geom(1/2)` | `0.211714` (`-0.81`) | `0.174484` (`-0.77`) | `1.2301` | `0.071247` (`+50.92`) | `0.051474` (`+56.31`) | `0.047903` | `0.3645` |
| `IID-Carry(a3)` | `0.213676` (`-0.20`) | `0.177039` (`+0.02`) | `1.2352` | `0.087588` (`+69.48`) | `0.067398` (`+73.29`) | `0.059550` | `0.3994` |

- **Bulk Certification (`[P2.2]`):** `max |Z|` across all five other `3x+d` maps vs `3x+1` over all `8` observables $= \mathbf{1.290}$ (**100% bulk $d$-blind**); minimum best `|Z|` across all `6` non-`3x+d` controls on Channel B $= \mathbf{56.31\sigma}$ (`Geom(1/2)`), with rate-matched `IID-Carry(a3)` at **`+73.29\sigma`**, `F_2[t]` at **`-135.27\sigma`**, `5x+1` at **`+2,020.55\sigma`**, and `7x+1` at **`+3,233.95\sigma`**.

---

## 4. Theorem `[P3]`: Dilogarithm Variational Strict Convexity, Hill's Determinant Identity, Exact Cyclic-Rotation Invariance & All-413 Primitive Cycle Atlas

### Statement `[P3]`

Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 3$) be the valuation profile of any primitive cycle, and let $\psi_{\mathrm{KS}}(u) := -\mathrm{Li}_2(-e^u) = \int_{-\infty}^u \ln(1 + e^t)\, dt$. Define the periodic Rogers–dilogarithm action functional (with tilt $c_0 = 1$, $u_L \equiv u_0$):
$$\mathcal{F}(\mathbf{u}) := \sum_{n=0}^{L-1} \left[\frac{1}{2}(u_{n+1} - u_n)^2 + v_n \psi_{\mathrm{KS}}(u_n) - u_n\right].$$
Then:

1. **Existence, Uniqueness & Hyperbolic Symplectic Monodromy:** $\mathcal{F}$ is smooth, strictly convex, and coercive on $\mathbb{R}^L$, hence admits a unique global minimizer $\mathbf{u}^*(\mathbf{v})$ satisfying the periodic dilogarithm Euler–Lagrange equation $u_{n+1}^* - 2 u_n^* + u_{n-1}^* = v_n \ln(1 + e^{u_n^*}) - 1$. Its Hessian $H_{\mathcal{F}}(\mathbf{u}^*) = \mathcal{L}_L + \operatorname{diag}(v_n \sigma(u_n^*)) \succ 0$ obeys the **exact Hill's determinant identity**
   $$\det H_{\mathcal{F}}(\mathbf{u}^*) = \mathrm{tr}\!\left(M_{\mathrm{Li}_2}(\mathbf{v})\right) - 2 > 0, \qquad M_{\mathrm{Li}_2}(\mathbf{v}) := \prod_{n=0}^{L-1} \begin{pmatrix} 0 & 1 \\ -1 & 2 + v_n \sigma(u_n^*) \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R}),$$
   guaranteeing that $M_{\mathrm{Li}_2}(\mathbf{v})$ is strictly hyperbolic ($\mathrm{tr}(M_{\mathrm{Li}_2}) > 2$) for every $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$.
2. **Exact Cyclic-Rotation Invariance Without Canonicalization:** All eight KS/DT cycle observables `O1`–`O8` are strictly invariant under every cyclic shift $R_s \mathbf{v} = (v_{s}, v_{s+1}, \dots, v_{s-1})$:
   - `O1`: $\frac{1}{L}\ln\rho\!\left(\prod \begin{pmatrix} 0 & 1 \\ -1 & v_j \end{pmatrix}\right)$ (computed in exact 384-bit signed integer arithmetic),
   - `O2`: $\frac{1}{L}\ln\rho\!\left(\prod \begin{pmatrix} 0 & 1 \\ -1 & v_j + 2 \end{pmatrix}\right)$,
   - `O3`: $\frac{1}{L}\ln\rho\!\left(\prod \begin{pmatrix} 0 & 1 \\ -1 & v_j + 2 \end{pmatrix}\begin{pmatrix} 0 & 1 \\ -1 & v_{j+1} + 1 \end{pmatrix}\right)$,
   - `O4`: $\frac{1}{L}\mathcal{F}(\mathbf{u}^*(\mathbf{v}))$,
   - `O5`: $\frac{1}{2L}\sum_{n=0}^{L-1} (u_{n+1}^* - u_n^*)^2$,
   - `O6`: $\frac{1}{L}\operatorname{arccosh}\!\left(\mathrm{tr}(M_{\mathrm{Li}_2}(\mathbf{v})) / 2\right)$,
   - `O7`: $\frac{1}{L}\sum_{s=0}^{L-1} \frac{1}{8}\ln(1 + \max(|u_8(R_s\mathbf{v})|, |u_7(R_s\mathbf{v})|))$ (nonlinear log-KS growth),
   - `O8`: $\frac{1}{L}\sum_{s=0}^{L-1} \frac{1}{8}\ln(1 + |u_8^{\mathrm{exact}}(R_s\mathbf{v}) - u_8^{\mathrm{trop}}(R_s\mathbf{v})|)$ (tropical-vs-exact quantum dilogarithm gap).
3. **Absence of Negative-$d$ `3x+d` `StratA` Cycles:** For $q = 3$ and $d = -D < 0$, no positive cycle can satisfy $x_{\min} < D$.

### Proof `[P3]`

1. **Strict Convexity & Coercivity:** Since $\psi_{\mathrm{KS}}'(u) = \ln(1 + e^u)$ and $\psi_{\mathrm{KS}}''(u) = \sigma(u) = \frac{e^u}{1 + e^u} \in (0, 1)$, for any $\mathbf{w} \in \mathbb{R}^L \setminus \{\mathbf{0}\}$,
   $$\mathbf{w}^T H_{\mathcal{F}}(\mathbf{u}) \mathbf{w} = \sum_{n=0}^{L-1} (w_{n+1} - w_n)^2 + \sum_{n=0}^{L-1} v_n \sigma(u_n) w_n^2 > 0,$$
   so $H_{\mathcal{F}}(\mathbf{u}) \succ 0$ globally. For each coordinate $n$, $g_n(u) := v_n \psi_{\mathrm{KS}}(u) - u$ satisfies $g_n(u) \ge -u = |u|$ as $u \to -\infty$ (since $\psi_{\mathrm{KS}} > 0$) and $g_n(u) = \frac{v_n}{2} u^2 - u + \frac{v_n \pi^2}{6} + o(1) \to +\infty$ as $u \to +\infty$ (since $v_n \ge 1$). Thus $\mathcal{F}(\mathbf{u}) \ge \sum_n g_n(u_n) \to +\infty$ as $\|\mathbf{u}\| \to \infty$, proving existence and uniqueness of $\mathbf{u}^*$.
2. **Hill's Determinant Identity:** Write the cyclic tridiagonal matrix $H = H_{\mathcal{F}}(\mathbf{u}^*)$ with diagonal $d_n = 2 + v_n \sigma(u_n^*) > 2$ and off-diagonals $-1$. A periodic recurrence $-w_{n-1} + d_n w_n - w_{n+1} = 0$ is equivalent to $\binom{w_n}{w_{n+1}} = T_n \binom{w_{n-1}}{w_n}$ with $T_n = \begin{pmatrix} 0 & 1 \\ -1 & d_n \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. Evaluating the characteristic polynomial of the periodic monodromy $M = T_{L-1} \cdots T_0$ at Floquet multiplier $z = 1$ yields the classical Hill identity $\det(H) = \det(M - I_2) = 1 - \mathrm{tr}(M) + \det(M)$ with the sign $(-1)^L (-1)^L = +1$ (for the positive-definite convention $H = -\Delta + V$), giving $\det(H) = \mathrm{tr}(M) - 2$. Explicitly, let $P_k$ and $Q_k$ be the determinants of the leading $k \times k$ tridiagonal submatrices of $H$ starting at indices $0$ and $1$ respectively; by induction $T_{k-1} \cdots T_0 = \begin{pmatrix} -Q_{k-2} & P_{k-1} \\ -Q_{k-1} & P_k \end{pmatrix}$, and cofactor expansion of cyclic $H$ along the last row and column gives $\det(H) = P_L - Q_{L-2} - 2 = \mathrm{tr}(M) - 2$. Since $H \succ 0$, $\det(H) > 0$, so $\mathrm{tr}(M) > 2$.
3. **Cyclic-Rotation Invariance:** Cyclic shift $R_s$ conjugates every cyclic matrix product $M(R_s \mathbf{v}) = U M(\mathbf{v}) U^{-1}$ (preserving trace and spectral radius, hence `O1`, `O2`, `O3`), acts by coordinate permutation on the unique minimizer $\mathbf{u}^*(R_s \mathbf{v}) = R_s \mathbf{u}^*(\mathbf{v})$ (preserving `O4`, `O5`, `O6`), and leaves the uniform shift averages `O7`, `O8` invariant identically.
4. **Zero Negative-$d$ `3x+d` `StratA` Cycles:** If $x_{\min} > 0$ is the minimum odd integer of a cycle of $T_{3, -D}$ ($D > 0$) and $x_{\min} < D$, then $3 x_{\min} - D < 2 x_{\min}$. Since $v_2(3 x_{\min} - D) \ge 1$, the next odd iterate satisfies $T_{3, -D}(x_{\min}) \le (3 x_{\min} - D)/2 < x_{\min}$, contradicting minimality of $x_{\min}$. $\square$

### Computational Verification `[C]` (`inst3_cycle_dt.c`, `6.954 s`, `0` errors)

- **Primitive Cycle Census (`[P3.0]`–`[P3.1]`):** Exactly **`413`** primitive cycles across $q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$ (`max_L = 167`, `max_S = 393`, `max_peak = 437,979,700,763` on `q=5, d=-39, xmin=2029, L=115`, `3x-d StratA = 0` exact), partitioning into **`11`** non-empty disjoint `(q, sign(d), StratA/StratB)` strata.
- **Self-Audits (`[P3.2]`–`[P3.4]`):**
  - Exact cyclic-rotation invariance across ALL **`6,017`** non-trivial shifts of all `413` cycles: **`rot_errs = 0`**, `max_rel = 7.671e-16` (`O1 = 0.00e+00`, `O2 = 8.85e-17`, `O3 = 7.62e-17`, `O4 = 7.67e-16`, `O5 = 8.60e-17`, `O6 = 6.15e-17`, `O7 = 2.08e-16`, `O8 = 1.62e-16`).
  - Exact variational & symplectic audits (real cycles + null draws): `max_newton_res = 9.992e-15`, `max_det_err = 2.168e-19`, `max_hill_rel = 6.185e-15`.
  - Arrangement sensitivity & sorted-multiset positive control (`N_null = 200` draws per cycle): **`8 / 8` sensitive**, **`max |Z_pos| = 68.07`** (`O1 = +15.9`, `O2 = -52.4`, `O3 = -50.3`, `O4 = -61.9`, `O5 = -15.5`, `O6 = -68.1`, `O7 = +45.1`, `O8 = +46.1`).

#### Stouffer $Z$-Score Matrix vs Permutation Null $\mathcal{P}(\mathbf{v})$ (Bonferroni $\alpha = 0.01$ Threshold $= 3.574$)

| Stratum (`N`) | `O1` | `O2` | `O3` | `O4` | `O5` | `O6` | `O7` | `O8` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d(d>0) StratA` (`92`) | `+0.13` | `-0.70` | `-0.57` | `-1.16` | `-1.28` | `-0.71` | `+0.79` | `+0.81` |
| `3x+d(d>0) StratB` (`41`) | `+0.32` | `+0.71` | `+0.63` | `+1.10` | `+0.77` | `+1.19` | `-0.66` | `-0.70` |
| `3x+d(d<0) StratB` (`79`) | `-1.28` | `+0.55` | `+0.73` | `+0.23` | `-0.86` | `+0.46` | `-1.13` | `-0.95` |
| `5x+d(d>0) StratA` (`34`) | `-1.76` | `+0.06` | `+0.07` | `+0.04` | `+0.12` | `+0.27` | `-0.73` | `-0.39` |
| `5x+d(d>0) StratB` (`74`) | `+2.48` | `-0.85` | `-1.06` | `-0.91` | `+1.03` | `-1.00` | `+1.51` | `+1.10` |
| `5x+d(d<0) StratA` (`10`) | `-1.05` | `+0.50` | `+0.49` | `+0.44` | `+0.08` | `+0.65` | `-0.35` | `-0.70` |
| `5x+d(d<0) StratB` (`21`) | `-0.82` | `-1.65` | `-1.52` | `-2.34` | `-1.11` | `-2.09` | `+2.17` | `+2.12` |
| `7x+d(d>0) StratA` (`10`) | `-0.11` | `+0.27` | `+0.08` | `+0.31` | `-0.55` | `-0.24` | `+0.48` | `+0.60` |
| `7x+d(d>0) StratB` (`6`) | `+0.88` | `-1.69` | `-1.27` | `-2.27` | `+1.01` | `-0.74` | `-0.63` | `-0.20` |
| `7x+d(d<0) StratA` (`4`) | `+0.97` | `-1.55` | `-1.39` | `-1.18` | `+1.79` | `-1.18` | `+0.72` | `+0.70` |
| `7x+d(d<0) StratB` (`42`) | `+0.72` | `-0.85` | `-0.86` | `-1.00` | `+0.48` | `-0.67` | `+0.98` | `+1.09` |
| **`3x+d ALL StratB` (`120`)** | **`-0.85`** | **`+0.87`** | **`+0.96`** | **`+0.83`** | **`-0.25`** | **`+1.07`** | **`-1.31`** | **`-1.18`** |

#### Stouffer $Z$-Score Matrix vs Conditioned-Geometric Null $\mathcal{G}(L, S)$ (Bonferroni $\alpha = 0.01$ Threshold $= 3.574$)

| Stratum (`N`) | `O1` | `O2` | `O3` | `O4` | `O5` | `O6` | `O7` | `O8` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d(d>0) StratA` (`92`) | `-0.61` | `-0.98` | `-0.87` | `-1.39` | `+0.20` | `-0.92` | `+0.49` | `+0.73` |
| `3x+d(d>0) StratB` (`41`) | `-0.04` | `-1.24` | `-1.13` | `-0.61` | `+1.30` | `-0.95` | `-0.56` | `-0.66` |
| `3x+d(d<0) StratB` (`79`) | `-1.27` | `+0.23` | `+0.26` | `+0.25` | `-0.43` | `+0.26` | `-1.14` | `-1.01` |
| `5x+d(d>0) StratA` (`34`) | `-1.75` | `-2.01` | `-1.97` | `-1.64` | `+1.88` | `-1.88` | `-1.46` | `-1.00` |
| `5x+d(d>0) StratB` (`74`) | `+2.49` | `+1.09` | `+1.02` | `+0.71` | `-0.76` | `+0.99` | `+1.97` | `+1.39` |
| `5x+d(d<0) StratA` (`10`) | `-0.41` | `-1.32` | `-1.32` | `-0.77` | `+1.14` | `-1.25` | `-0.26` | `-0.61` |
| `5x+d(d<0) StratB` (`21`) | `-0.79` | `+0.15` | `+0.23` | `-0.91` | `-0.90` | `+0.08` | `+2.06` | `+2.13` |
| `7x+d(d>0) StratA` (`10`) | `+0.51` | `-0.12` | `-0.22` | `+0.17` | `+0.04` | `-0.23` | `+0.09` | `+0.22` |
| `7x+d(d>0) StratB` (`6`) | `+0.28` | `+0.51` | `+0.59` | `-0.33` | `-0.52` | `+0.64` | `-0.35` | `+0.01` |
| `7x+d(d<0) StratA` (`4`) | `+1.03` | `-0.15` | `-0.19` | `-0.38` | `+0.81` | `-0.19` | `+0.53` | `+0.42` |
| `7x+d(d<0) StratB` (`42`) | `+0.56` | `+1.67` | `+1.76` | `+1.04` | `-1.48` | `+1.71` | `+2.02` | `+2.21` |
| **`3x+d ALL StratB` (`120`)** | **`-1.04`** | **`-0.54`** | **`-0.44`** | **`-0.15`** | **`+0.41`** | **`-0.35`** | **`-1.25`** | **`-1.20`** |

- **Global Matrix Summary (`[P3.5]`):** **`0 / 176` cells** exceed `3.574`; global maximum `|Z| = 2.489` (`5x+d(d>0) StratB`, $\mathcal{G}(L, S)$, `O1`), completely consistent with random Gaussian fluctuations across `176` tests. No outlier exists.

---

## 5. Reproducibility & Resource Profile (`[C]`)

All three standalone C11 instruments (`inst1_dt_ks.c`, `inst2_bulk_dt.c`, `inst3_cycle_dt.c`) compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and execute under `ulimit -v 240000` and `timeout 12s` via `replay.sh`:

| Binary | Wall Time (`replay.sh`) | Peak RSS | Errors | Exit |
| :--- | :---: | :---: | :---: | :---: |
| `inst1_dt_ks` | `0.015 s` | `2.4 MB` | `0` | `0` |
| `inst2_bulk_dt` | `0.186 s` | `2.2 MB` | `0` | `0` |
| `inst3_cycle_dt` | `6.954 s` | `2.9 MB` | `0` | `0` |
| **Total (`replay.sh` incl. compile)** | **`8.444 s`** | **`< 3.0 MB`** | **`0`** | **`0`** |

## 6. Final Conclusion (`[R]`)

Continent `C472` (Donaldson–Thomas invariants, Kontsevich–Soibelman quantum dilogarithm wall-crossing, cluster-Poisson automorphisms, and 3D plane-partition generating series) is **cleanly eliminated (`[R]`) as a `3x+1`-specific Collatz obstruction**. While KS wall-crossing exposes a sharp, provable three-phase dynamical dichotomy separating carry-free $\mathbb{F}_2[t]$ (exact $A_2$ period-5 collapse), Sturmian `3x+d` (sub-wild finite/tame locking), and wild `5x+1`/`7x+1` (provably double-exponential $K_3$ explosion), every local ($2$-adic, prime-affine) and high-altitude bulk invariant is structurally $d$-blind across `3x+d`, and the complete `413`-cycle primitive atlas shows zero statistically significant departure (`0/176` cells above `3.574`, `max|Z| = 2.489`) from permutation and conditioned-geometric null ensembles despite `68.1\sigma` arrangement sensitivity.
