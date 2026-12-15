# Wave 132B Autopsy: Continent 193 (Quantum / Metric Graphs) & Continent 194 (Berkovich Analytic Geometry & Potential Theory)

> **Target:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **Outcome (`Tests 220–221`):** **FAST-KILLED AT GATE 0** as global proof engines for `Collatz.Conjecture` (`0` LOC Lean). **Stage-1 Permanent-Theory Candidate Dossier #63 banked** with full executable verification (`PASS`, `5.03 s`, `28,288 KiB` peak RAM under `ulimit -v 240000 && timeout 12s`).

---

## 1. Gate 0 Kill (Both Proposed Global Engines)

Both proposed engines fail Gate 0 against the standard control suite (`3+`, `3-`, `3d5`, `5+`, `CF1`, `CF13/31/35`, finite two-edit cycles, high swap above `2^{71}`, and `O(1 + \log X)` sparse escape):

- **Quantum-Graph (`QG`) Engine (`Continent 193`, `Test 220`, `[P][C]`):**
  - Over `\mathbb{F}_p` (`p \nmid 2qd`), scaling by `d'/d` conjugates both branch permutations with colors intact, so `3+`, `3-`, `3d5` share identical modular metric graphs `S_p`.
  - Removing direction and parity labels admits illegal branch switches in the undirected metric-graph walk expansion.
  - On any bounded-degree exhaustion, modifying `r` edges changes only `O_j(r)` walks of fixed step count `j`, shifts eigenvalue counts below `K^2` by `O_K(r)` via Dirichlet–Neumann bracketing, and changes the zeta-regularized log-determinant by `O(r \log N)` for fixed positive shortcut lengths. Thus no single cycle or sparse escape can force a linear `\Omega(N)` spectral excess.
- **Berkovich-Potential (`BR`) Engine (`Continent 194`, `Test 221`, `[P][C]`):**
  - Every odd multiplier and odd offset (`3+`, `3-`, `3d5`, `5+`, and carry-free `CF1/CF13/CF31/CF35`) produces the exact same full binary inverse-disk cylinder tree over `\mathbb{Z}_2` (or `\mathbb{F}_2[[z]]`).
  - Individual points are polar (zero capacity), and countable edits carry zero Haar mass and can destroy `2`-adic continuity altogether.
  - The polynomial parity lifts `R, Q` use the Legendre character `\chi(x)` which sends `1 \mapsto 1/2` (already contradicting `3+` at every prime `p \ge 5`), and their good-reduction equilibrium measure is the single Gauss atom `\delta_G`, which forgets the residue graph completely.

---

## 2. Stage-1 Banked Permanent Theory (Candidate Dossier #63)

### Continent 193 — Quantum / Metric Graphs `\mathcal{M}(D_N^+), \mathcal{M}(G_N^+), \mathcal{M}(S_p), \mathcal{M}(\mathcal{T}_1)` (`Test 220`, `[P][C][R]`)

1. **Exact Dirichlet-Multiplicity & Zeta-Determinant Corrections (`§§193.1–193.2`):**
   - For any compact connected Kirchhoff metric graph (`v` vertices, `e` edges, degrees `d_v`, total length `L`), exact vertex-data + signed-incidence rank analysis proves for every `m \ge 1`:
     $$\operatorname{mult}(m^2\pi^2) = e - v + 2t,$$
     where `t = 1` if `m` is even or the graph is bipartite, and `t = 0` otherwise. This **corrects** the `e - v + 1` claim at odd `m\pi` on nonbipartite graphs (an odd triangle has zero multiplicity at `\pi`; every `G_N^+` for `N \ge 4` contains the triangle `\{2,3,4\}` and every `S_p` has a loop at `0`).
   - A self-contained resolvent derivation from `M_t` proves the exact **Friedlander–Desbois spectral determinant**
     $$\det{}'\Delta = \frac{2^e L}{\prod_v d_v}\sum_{\text{spanning trees }T}\prod_{i\notin T}\ell_i,$$
     **correcting** the prefactor `2^{e-v+2}` (which fails on a subdivided interval; `r^{e-v+2}` is the dilation scaling exponent, not the constant).

2. **Thermodynamic Log-Determinant Densities & `CF1` Non-Convergence (`§193.3`):**
   - Derives a convergent periodic-walk expansion for the thermodynamic log-determinant density on `D_N^+`, `G_N^+`, and `S_p` with fixed positive lengths, and derives a distinct closed formula for shrinking logarithmic successor edges `s_x = \log(1 + 1/x)` with a strict quantitative shortening gap.
   - Proves via a Hilbert–Schmidt dipole-interaction lower bound (`\Omega(P)`) that **no fixed positive `(a, b, \alpha)` makes the `CF1` fusion log-determinant density converge**.

3. **Modular Spectral Gap, Persistent Triple Degeneracies, & Certified Spacing Ratios (`§193.4`):**
   - Proves the exact two-sided modular spectral gap
     $$\lambda_1(\mathcal{M}(S_p)) \asymp_q (\log p)^{-2}$$
     via `O(\log p)` binary Horner commutator words for the lower bound and an `s \times s` `(2^i q^j)` frequency tent test function for the upper bound.
   - Certifies **28 complete positive spectra** (`11 \le p \le 31`, unit and logarithmic lengths `(\log 2, \log(q/2))`) by exact integer directed-rounding Sylvester inertia at width `\le 2^{-62}` (zero uncertified roots).
   - Proves **exact persistent triple degeneracies** at `k = 2\pi j / (a + b)` for `(q, p) = (3, 23)` and `(5, 31)` even under irrational logarithmic edge lengths (arising from two cable lengths plus `M_A - M_B` nullity `3`).
   - Pooled distinct-level consecutive spacing ratios `\langle \min(g, h)/\max(g, h) \rangle`: `3`-unit `[0.497619269686, 0.497619269687]`, `3`-logs `[0.521389837693, 0.521389837694]`, `5`-unit `[0.586638340922, 0.586638340923]`, `5`-logs `[0.535768163690, 0.535768163691]` (vs. large-matrix GOE `0.5307`, without claiming a GOE limit).

4. **Infinite First-Hit Metric Trees `\mathcal{M}(\mathcal{T}_1)` (`§193.5`):**
   - Proves `\sigma = \sigma_{\mathrm{ess}} = \sigma_{\mathrm{ac}} = [0, \infty)` with **countably infinite AC multiplicity a.e.** (dead-lead wave operators) and zero finite-subtree eigenfunctions.
   - **Resonant Fork Theorem:** At the fork lattice `k(q-1)a \in \pi\mathbb{Z}` (`k > 0`), there is **no eigenfrequency** whenever `b/a` is irrational, whereas for unit lengths `a = b = 1` every such frequency is an embedded eigenvalue of **infinite multiplicity** supported on descendant cones (square-summable divergence-free currents to infinity).
   - Proves purely AC punctured neighborhoods around every unit-edge `m\pi` and arbitrarily high recurring two-color AC windows, gives an exact **complete spectral decomposition of `CF1`** (purely AC for irrational two-length `CF1`; exact simultaneous-resonance point spectrum `ka, kb \in \pi\mathbb{Z}` otherwise), and derives an exact two-variable quadratic-form multiplicity test `(11)` for all off-lattice frequencies on integer trees.

---

### Continent 194 — Non-Archimedean Berkovich Analytic Geometry & Potential Theory (`Test 221`, `[P][C][R]`)

1. **Partial Analytic System at `2` (`Theorem 194.1`, `§194.1`):**
   - On `D_0 \sqcup D_1 \subset D_{\mathbb{C}_2}`, `T` acts by analytic isomorphisms onto `D` with `T(\zeta_{a,r}) = \zeta_{T(a), 2r}`, `(T^n)^*\delta_G = \sum_{a=0}^{2^n-1}\delta_{\zeta_{a, 2^{-n}}} \Rightarrow \mu_{\mathrm{Haar}}`, exact intrinsic Laplacian identities, exact exit index `\lfloor -\log_2 \rho(\xi) \rfloor` (no Type IV survivors), filled/Julia set `K = J = \mathbb{Z}_2`, and Fatou set `D \setminus \mathbb{Z}_2`.

2. **Baker–Rumely Tree Energy & Exact All-Prefix Half-Density Equilibrium in Radicals (`§194.2`):**
   - Computes exact `p`-adic capacities `\gamma_p(\mathbb{Z}_p) = p^{-1/(p-1)}` and `\gamma_p(\mathbb{Z}_p^\times) = p^{-p/(p-1)^2}`, sharply distinguishes the `q`-adic inverse-label closure `\mathbb{Z}_q` (`\gamma_3 = 3^{-1/2}`) from the live support `\mathbb{Z}_q^\times` (`\gamma_3 = 3^{-3/4}`) and the stationary IFS law (strict energy excess at level 1), and computes exact algebraic capacities (`\gamma_2 = 2^{-\sqrt 2}` for no-`11`, `q^{-1/(m-1)}` for `q`-adic gaps).
   - Separates three density conventions for `K_{2,\theta}` (proving the asymptotic-density set has inner capacity `1/2` even at `\theta = 0`), and solves the **all-prefix half-density equilibrium flow in closed radicals** via a conserved biquadratic invariant `I(x, y)`:
     $$V = R_0 = \sqrt{\frac{32}{3}} - 1, \qquad \gamma_2 = 2^{1 - \sqrt{32/3}}$$
     (at full Hausdorff dimension `1`! Exact closed `X_j` recursion with ratio `2 - \sqrt 3`, verified to `10^{-30}` against depth-400 outward resistance bounds).

3. **Good-Reduction Polynomial Parity Lifts `R, Q` on `\mathbb{P}^{1, \mathrm{an}}_{\mathbb{C}_p}` (`§194.3`):**
   - Proves both `R` (`\deg p`) and `Q` (`\deg (p+1)/2`) have good reduction for `q \in \{3, 5\}, p \ge 5` (`J_{\mathrm{Berk}} = \{G\}`, `\mu_{\mathrm{eq}} = \delta_G`), derives the exact before-reduction derivative-twist table (`R', Q' \bmod p` on squares, nonsquares, and `0`), classifies all Fatou components (superattracting / attracting / indifferent Rivera disks), and removes the `p`-power factor from unramified `p \ge 5` period bounds (`m` or `mr`, with exact cubic criterion when `v_p(H'(u)^r - 1) \ge r`).
   - Exhaustive prime-field & `\mathbb{Q}_p`-lift census across **`5 \le p \le 199`** (`1,006` cycles including `p = 5` supplements, independently cross-checked by C11 Horner evaluation): **`0` superattracting** lifts, **`11` admissible `\lambda = 1` cycles** (all quadratic conjugate pairs, **zero** same-period `\mathbb{Q}_p` lifts), and **exactly ONE extra higher-period `\mathbb{Q}_p` cycle across the entire census** — period `16` at `(R, 5+, p = 17, a = 1, m = 8)`.

4. **Global Canonical Heights & Arakelov–Zhang Pairing (`§194.4`):**
   - Proves exact global canonical height decomposition `\widehat h_Q(x) = \log b_{\mathrm{odd}} + G_2(x) + G_\infty(x)` with explicit escape thresholds (`|x|_2 > 2^e`, `|x|_\infty \ge 6`).
   - **Exhaustive rational preperiodic census across all `16` polynomials `Q`** (`p \in \{5, 7, 11, 13\} \times \{3+, 3-, 3d5, 5+\}`): **only TWO finite entries total** (`\{-1\}` for `3+` at `p = 7, 11`; all other `14` cells empty), exact rational heights `\widehat h_{Q_{p,3,1}}(1) = \frac{h^2+h+1}{h(h+1)^2}\log 2` (`7/18, 13/48, 31/180, 43/294` certified via 128-interval real invariance), and exact single-real-integral **Arakelov–Zhang pairing**
     $$\langle Q, z^2 \rangle = \frac{2 + (2-e)/h}{D}\log 2 + \int_0^{2\pi} G_\infty(e^{it})\,\frac{dt}{2\pi} > 0.$$

---

## 3. Audit & Epistemic Summary

- **Verification:** Independent C11 (`-O3 -Wall -Wextra -Wpedantic -Werror`) Horner checker + exact-integer/Fraction Python suite verified byte-for-byte in `5.03 s` (`28,288 KiB` peak RSS) under `(ulimit -v 240000 && timeout 12s ...)`.
- **Lean Budget:** `0` LOC Lean (strict adherence to [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)).
- **Next Target:** Candidate Dossier #63 queued for cross-model Stage-2 refereeing; both QG and BR proof engines permanently retired (`Tests 220–221`).
