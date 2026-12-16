# Wave 122A Autopsy: Algorithmic Information Theory & Descriptive Set Theory (`Continent 155`) and Statistical Mechanics on `\mathcal{T}_1`, `G_N`, & `G_N^+` (`Continent 156`)

**Date:** 2026-12-15  
**Target:** `Collatz.Conjecture` (`Collatz/Statement.lean`, frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`)  
**Scope:** Two completely untouched mathematical continents — **Continent 155** (pointwise algorithmic information theory, Martin-Löf / Schnorr / Kurtz randomness under `\Phi` and the ternary Syracuse coordinate `A_\infty`, chronological rank codes covering late dips on escaping orbits, Borel equivalence `E_T \sim_B E_0` vs. non-isomorphism, exact Wadge degrees `\mathbf{\Sigma}^0_2` / `\mathbf{\Pi}^0_3` / `\mathbf{\Pi}^0_1`, real-floor orbit relations, and a one-exceptional-residue arithmetic completeness theorem) and **Continent 156** (exact Ising `\beta_c` and broadcast reconstruction `\beta_{\mathrm{rec}}` thresholds on `\mathcal{T}_1`, critical Haar-Kurtz-random uniqueness/nonreconstruction bridge, certified infinite-volume plus magnetization `m_1`, all-fugacity hard-core uniqueness `\lambda_c = +\infty` on all four integer trees vs. carry-free coexistence, sharp computable Scott–Sokal / Lee–Yang zero-free radii on `\mathcal{T}_1, G_N, G_N^+`, and exact certified complex-root isolations).  
**Lean Formalization:** `0 LOC` (Stage-1 manuscript & exact-arithmetic verification; Stage-2 **CERTIFIED WITH ERRATA** in Wave 140 as [`research/theorems/algorithmic-info-and-stat-mech.md`](../theorems/algorithmic-info-and-stat-mech.md), `E1–E6` absorbed).

---

## Executive Summary

| Continent / Test | Core Questions | Verdict | Epistemic Status |
| :--- | :--- | :--- | :--- |
| **Continent 155** (`Test 182`) | Pointwise Kolmogorov / Martin-Löf randomness, orbit compressibility, Borel / Wadge complexity of `E_T` and escape sets, & arithmetic completeness of periodic affine perturbations | **Exact Rank-Code Exponent + `E_0`-Bireducible / Non-Isomorphic `E_T` + Closed `> 0.9`-Dim Real Escape + One-Residue Completeness:** Proves `\Phi, \Phi^{-1}` preserve `K, C`, constructive Hausdorff/packing dimensions, and Martin-Löf / Schnorr / Kurtz randomness; proves the ternary past coordinate `A_\infty` maps fair randomness onto **exact Haar randomness on `\mathbb{Z}_3^\times`** (`[R: Tao Prop. 1.14]`). Proves via a chronological rank code that every escaping integer orbit satisfies `N_b \ll 2^{hb}`, `\liminf D(x_t)/\log x_t = 0`, and **exact `\limsup_t D(x_t)/\log x_t = \limsup_b b^{-1}\log N_b \le H_2(\log_3 2)`** (covering late dips). Proves `E_T \sim_B E_0` (hyperfinite, nonsmooth, **not Borel isomorphic to `E_0`**), proves exact Wadge degrees (`\mathbf{\Sigma}^0_2` eventual periodicity; `\mathbf{\Pi}^0_3` half-density & multiplicative escape), certifies real `3x-1` non-escape on `[1, 8193)` (`18,421` cells), proves the Dossier 20 register `program(10,6,12,53)` has a **closed, nowhere dense, `\mathbf{\Pi}^0_1`-complete real escape set of Hausdorff dimension `> 9/10`**, and proves **One-Exceptional-Residue Completeness** (`\Pi^0_1`/`\Pi^0_2`/`\Sigma^0_2`/`\Sigma^0_1` completeness by changing a single congruence class mod `2N \cdot 3^{2E_*+2}` in a globally terminating fixed table `F_*`). | **`[P]` / `[R: Tao Prop. 1.14, Dossier 20]` / `[C]`** |
| **Continent 156** (`Test 183`) | Ising order `\beta_c`, broadcast reconstruction `\beta_{\mathrm{rec}}`, hard-core `\lambda_c`, and Scott–Sokal / Lee–Yang zero-free disks on `\mathcal{T}_1`, `G_N`, & `G_N^+` | **Exact Spin Thresholds + Kurtz-Random Critical Bridge + All-`\lambda` Integer Hard-Core Uniqueness vs. Carry-Free Coexistence + Sharp Common Disks:** Proves exact `\beta_c = \frac12\ln(2q+1)` (`\frac12\ln 7` for `q=3`, `\frac12\ln 11` for `q=5`) and `\beta_{\mathrm{rec}} = \ln(\sqrt{q+1}+\sqrt q)` (`\ln(2+\sqrt 3)` for `q=3`), with exact flow criteria `(A)` separating critical endpoints; proves **critical Ising uniqueness & nonreconstruction at EVERY Haar-Kurtz-random formal unit root** (with plain complexity drops `\gamma = 1/2, 1` on exceptional units); certifies `m_1(\beta)` at `\beta = 1.0, 1.2, 1.5, 2.0`; **repairs Wave 121A's sparse-escape branching lower bound** via a paired-branch `y, 4y \mapsto u, 4u+1` proof; proves **exact `\lambda_c = +\infty`** (hard-core uniqueness at EVERY finite `\lambda > 0`!) on `3x+1, 3x-1, 3x+5, 5x+1` vs. **carry-free coexistence** `266/25 \le \lambda_c^{\mathrm{cf}} \le 90`; proves computable **common sharp zero-free radii** `R_q = \lim_k r(\mathcal{T}_1^{(k)}) = \lim_N r(G_N)` (`R_3 \in [0.181837070, 0.181837553]`, `R_5 \in [0.186872782, 0.186872785]`, `R_{\mathrm{cf}} \in [0.164048, 0.164238]`, surviving hypothetical cycles in `G_N`!) + fusion bound `r(G_N^+) \ge 0.088567402 > 256/3125` + exact complex-root isolations through depth `16` & `N = 16`. | **`[P]` / `[R: Dossier 19 Thm 19.A]` / `[C]`** |

---

## 1. Continent 155 (`Test 182`): Algorithmic Information Theory & Descriptive Set Theory

### 1.1 Pointwise Algorithmic Information & Exact Rank-Code Exponent `[P][R: Tao Prop. 1.14][C]`
- **Parity Isometry Invariance:** Because `\Phi, \Phi^{-1}` are uniform computable prefix-length-preserving bijections on `\{0, 1\}^\mathbb{N}`, plain (`C`) and prefix-free (`K`) Kolmogorov complexities match within `O(1)` at every prefix `n`, preserving constructive Hausdorff & packing dimensions and all three randomness classes (Martin-Löf, Schnorr, Kurtz) pointwise across `3x+1, 3x-1, 3x+5, 5x+1`, and carry-free `\mathbb{F}_2[z]`.
- **Ternary Pushforward Randomness Equivalence:** For the backward Syracuse coordinate `A_\infty(w) = \sum_{i\ge 1} 3^{i-1} 2^{-S_i}` with pushforward `\nu = (A_\infty)_* \mu_2`, combining Tao's `L^1` martingale bound `\|W_n - W_j\|_{L^1(\mu_3)} \le C j^{-2}` with an effective clopen pullback on the positive-measure set `F = \{x : \forall j, W_j(x) \ge \eta\}` and transitive `2^i`-shifts proves that **`\nu`-Martin-Löf randomness coincides identically with Haar Martin-Löf randomness on `\mathbb{Z}_3^\times`** (global classes separate only on `3\mathbb{Z}_3`).
- **Chronological Rank Code Covering Late Dips:** For any escaping integer orbit `x_t = T^t(n)` with visited-set count `N_b = \#\{t : x_t < 2^b\}` and `h = H_2(\log_3 2) = 0.94995552718\ldots`:
  - Proves `N_b \ll 2^{hb}` and encodes ANY state `x_t` (including arbitrarily late dips!) by `(b, \text{chronological rank among visits } < 2^b)`, giving `D(x_t) = D(t) + O_n(1) \le h\log_2 x_t + O_n(\log\log 4x_t)` for `D \in \{K, C\}`.
  - Establishes exact orbit limits:
    $$\liminf_{t\to\infty} \frac{D(x_t)}{\log_2 x_t} = 0, \qquad \limsup_{t\to\infty} \frac{D(x_t)}{\log_2 x_t} = \delta := \limsup_{b\to\infty} \frac{\log_2 N_b}{b} \le h < 1,$$
    showing vanishing upper information ratio on an escaping orbit is **exact-equivalent** to subpower visited-set growth `N_b = 2^{o(b)}`.
  - Controlled finite diagnostics (`27, 703, 837799, 2^{60}-1`, `3x-1`, `3x+5`, `5x+1`, carry-free `CF(1/13/31/35)`, sparse ray `7`, and 2-edit cycle `5 \leftrightarrow 11`) confirm high finite 4-block entropy rates on long glides even when full streams have effective dimension `0`.

### 1.2 Descriptive Complexity, Real-Floor Escape, & One-Residue Completeness `[P][R: Dossier 20][C]`
- **Lagged Orbit Equivalence `E_T`:** Proves `E_T` is countable, hyperfinite, nonsmooth, and **Borel bireducible with `E_0`, yet NOT Borel isomorphic to `E_0`** (no invariant Borel probability measure exists, since `x \mapsto 0x` and `x \mapsto 1x` embed disjoint full-measure copies).
- **Exact Wadge Degrees on `\{0,1\}^\mathbb{N} \cong \mathbb{Z}_2`:** Eventually periodic points are `\mathbf{\Sigma}^0_2`-complete; both odd-frequency `K_t/t \to 1/2` and multiplicative escape `3^{K_t}/2^t \to \infty` are `\mathbf{\Pi}^0_3`-complete (matching Wadge degree despite opposite drift behavior).
- **Real-Floor Dynamics & Closed `> 0.9`-Dim Escape Set:**
  - For real-floor `3x-1`, proves `E_F \sim_B E_0` via a contracting `{5, 6}`-expansion return subsystem on `(1, 6/5)` and certifies exhaustively that **no real start in `[1, 8193)` escapes** (`18,421` closed cells, `13,386` splits, max intermediate floor `115,822,410,943,684,587,303,994,732`).
  - For real-floor `3x+1`, proves bounded orbits form a smooth Borel piece and establishes an exact **diamond-chain dichotomy** on unbounded orbits (an infinite chain of edge diamonds embeds `E_0`; absence of one forces smoothness).
  - For the Dossier 20 register `program(10, 6, 12, 53)` (all integers reach `1`; hull `44,097` floors `\le 61,058`), certifies via `32 \times 14` exact left-germ dyadic traces (max `3,108` odd steps) that every integer has bounded germs on both sides, proving the real escape set `E` is **closed, nonempty, nowhere dense, `\mathbf{\Pi}^0_1`-complete, and of Hausdorff dimension `> 9/10`** (certified lower pressure sum `1.170802 > 1` at `s = 9/10`).
- **One-Exceptional-Residue Completeness Theorem `[P]`:** Constructs a single fixed globally terminating periodic affine table `F_*` (slopes in `\{2, 3/2, 1/3\}`, bounded offsets) such that altering **ONE single congruence class** `x \equiv NQ + g \pmod{2NQ}` (`Q = 3^{2E_*+2}`) makes:
  - No nontrivial cycles `\Pi^0_1`-complete;
  - All starts bounded, no divergence, and all starts reaching `1` each `\Pi^0_2`-complete (existence of divergence `\Sigma^0_2`-complete);
  - Single-start reach-`1` / boundedness `\Sigma^0_1`-complete and single-start escape `\Pi^0_1`-complete.

---

## 2. Continent 156 (`Test 183`): Statistical Mechanics on `\mathcal{T}_1`, `G_N`, & `G_N^+`

### 2.1 Ising Order, Broadcast Reconstruction, & Kurtz-Random Critical Bridge `[P][R: Dossier 19 Thm 19.A][C]`
- **Exact Flow Criteria & Thresholds:** Proves self-contained flow characterizations `(A)` on arbitrary degree-`\le 3` trees for Ising non-uniqueness (`(r, p) = (\theta, 2)`) and free-state non-extremality / reconstruction (`(r, p) = (\theta^2, 1)` = finite wired resistance with edge resistances `\theta^{-2|v|}`). Using uniform unit-tree growth `c = 1 + 1/q` (`[R: Dossier 19 Thm 19.A]`, where the lower half `\mathrm{br} \ge c` carries Dossier #19 Lemma 19.1's external-review recommendation per Stage-2 `E1`), identifies `\mathrm{br}(\mathcal{T}_1) = c` and exact thresholds:
  $$\beta_c = \operatorname{artanh}(1/c) = \tfrac12\ln(2q+1), \qquad \beta_{\mathrm{rec}} = \operatorname{artanh}(1/\sqrt{c}) = \ln(\sqrt{q+1} + \sqrt{q}),$$
  giving `\beta_c = \frac12\ln 7`, `\beta_{\mathrm{rec}} = \ln(2+\sqrt 3)` for `q = 3` (`\theta_c = 3/4, \theta_{\mathrm{rec}} = \sqrt 3/2`) and `\frac12\ln 11`, `\ln(\sqrt 6+\sqrt 5)` for `q = 5`, plus carry-free `\mathrm{br}_{\mathrm{cf}} \in [1.499869224, 1.500164037]`.
- **Cross-Continent Kurtz-Random Critical Bridge `[P]`:** Proves that at **EVERY Haar-Kurtz-random formal unit root `x \in \mathbb{Z}_q^\times`**, the critical Ising Gibbs state at `\beta_c` is unique AND the critical broadcast at `\beta_{\mathrm{rec}}` is non-reconstructible; any exceptional formal unit suffers a quantitative plain Kolmogorov complexity drop `C(x \upharpoonright m) \le m\log_2 q - \gamma\log_2 m + O_x(1)` (`\gamma = 1/2` for critical order, `\gamma = 1` for critical reconstruction).
- **Repair of Wave 121A's Sparse-Escape Branching Proof (`§152.1`):** Catches a gap in Wave 121A's even-parent protection step (`u \equiv 1 \pmod 4` IS edited on the ray `7, 11, 17, \dots`, where `17` loses ordinary parent `26`) and repairs it completely via a paired-branch `y, 4y \mapsto u, 4u+1` argument, confirming that BOTH `\beta_c` and `\beta_{\mathrm{rec}}` survive even `O(\log X)` genuine escape!
- **Certified Infinite-Volume Plus Magnetization `m_1` `[P][C]`:** Using residue-compressed fork intervals with proved log-derivative contraction `\kappa < 1`, certifies:
  - `\beta = 1.0`: `m_1 \in [0.13475006, 0.13479046]` (`r = 16`, `9,565,938` rows),
  - `\beta = 1.2`: `m_1 \in [0.441053887677, 0.441053887687]` (`r = 12`),
  - `\beta = 1.5`: `m_1 \in [0.6927907935217150, 0.6927907935217156]` (`r = 9`),
  - `\beta = 2.0`: `m_1 \in [0.8884089126226079, 0.8884089126226085]` (`r = 8`).

### 2.2 All-Fugacity Integer Hard-Core Uniqueness vs. Carry-Free Coexistence `[P][C]`
- **Theorem (`\lambda_c = +\infty` on All Four Integer Trees):** Proves that on the root-`1` first-hit trees of `3x+1`, `3x-1`, `3x+5`, AND `5x+1`, the hard-core lattice gas has a **unique Gibbs measure at EVERY finite `\lambda > 0`**! The mechanism is structural: infinite unary rays (`q \mid y`) inject exact fixed-point messages `a = (\sqrt{1+4\lambda}-1)/2` every `q` steps along the doubling spine, yielding explicit residue-weighted logarithmic contractions (`(4/3, 1, 2/3)` mod `9` for `q = 3`; `(1, 6/5, 1, 3/5, 1)` mod `25` for `q = 5`) strictly `< 1` at every finite `\lambda`.
- **Carry-Free Separation:** On the carry-free `\mathbb{F}_2[z]` tree (`1+z`, offset `1`), proves uniqueness for `\lambda \le 266/25` (`230` intervals, `r = 10`) AND **coexistence at `\lambda = 90`** (`r = 14`, `16,384`-class inner separation certificate with scaled gap `54,703,960,627`), establishing `266/25 \le \lambda_c^{\mathrm{cf}} \le 90`.
- Certifies 11-digit root occupation densities `\rho_1(\lambda)` for `\lambda \in \{1, 2, 5, 10\}` across all five trees.

### 2.3 Sharp Computable Scott–Sokal / Lee–Yang Zero-Free Disks & Root Isolations `[P][C]`
- **Exact Common Independence Radius:** Proves for all five constant rules that the tree-depth limit and clip-size limit coincide and are computable (independent of `d` for integer `q \in \{3, 5\}`, and **unaffected by hypothetical cycles inside `G_N`** via independent-edge Shearer / probabilistic thinning):
  $$R_q = \lim_{k\to\infty} r(\mathcal{T}_1^{(k)}) = \lim_{N\to\infty} r(G_N),$$
  with certified two-sided enclosures:
  - `q = 3` (`3x+1, 3x-1, 3x+5`): `R_3 \in [0.181837070, 0.181837553]` (beating the degree-`3` bound `4/27 \approx 0.148148`),
  - `q = 5` (`5x+1`): `R_5 \in [0.186872782, 0.186872785]`,
  - Carry-free (`1+z`): `R_{\mathrm{cf}} \in [0.164048, 0.164238]`.
- **Fusion Graphs `G_N^+`:** Proves a uniform zero-free disk `r(G_N^+) \ge 0.088567402 > 256/3125 = 0.08192` for integer maps (`H = 0.230, L = 0.194`) and proves that `\inf_N r(G_N^+)` is a computable real via finite-walk affine/transducer motif enumeration.
- **Lee–Yang Circle Theorem & Certified Root Census:** Gives a self-contained proof of the Lee–Yang circle theorem and exact monotonic phase equation `\psi_{\mathrm{root}}(\phi) = (2j+1)\pi` on trees, plus exact integer-arithmetic root-isolation certificates (`n|P(c)| < \delta|P'(c)|` with verified exact factor divisions for multiple roots — zero floating-point root finding!) for all independence and zero-field Ising polynomials through tree depth `k = 16` (`V = 274` for `3x+1`, `1982` for carry-free) and clips `N = 8, 12, 16` (both `G_N` and `G_N^+`).

---

## 3. Gate-0 & `Theorem M` Audit

- **Gate-0 Kills:** Both global contradiction proposals stop cleanly at Gate 0 — computable sparse steering achieves exponential escape with a single parity letter (killing pure Kolmogorov-rate contradictions), and the spin thresholds `\beta_c, \beta_{\mathrm{rec}}` survive sparse escape (conditionally on Lemma 19.1 per Stage-2 `E1, E5`) while `R_q` survives hypothetical added cycles in `G_N` (killing thermodynamic component-detection bridges; hard-core uniqueness and `R_3` under the sparse ray are not claimed).
- **Full `Theorem M` Sweep (`F0–F12`, `F-REC`, `F-LOC`):** Explicitly audited across all `16` classes with `5` controls (`3x-1, 3x+5, 5x+1`, carry-free `\mathbb{F}_2[z]`, sparse ray `7` + 2-edit cycle `5 \leftrightarrow 11`).

---

## 4. Verification Summary

- Bounded deterministic replay (`ulimit -v 240000`, `timeout 12s`) completed cleanly with exit code `0`:
  - `OK` on `Collatz/Statement.lean` SHA-256, all `13` regenerated outputs/data manifests (`audit.out`, `constants.out`, `hc.out`, `info.out`, `mag.out`, `real.out`, `zeros.out`, `zerospoly.out`, `zerosradius.out`, `zerosrows.out`, `info.data`, `treeZ.data`, `zeroscenters.dat`), and byte-for-byte manuscript table agreement.
- **Queued for Stage-2 Cross-Model Hostile Refereeing:** Candidate Dossier #44 (highest-priority items: the ternary Haar-randomness converse, the closed `> 9/10`-dim real escape set, the one-residue completeness compiler, the Kurtz-random critical spin bridge, the `\lambda_c = +\infty` integer hard-core uniqueness theorem, and the common zero-free radius `R_3` surviving hypothetical cycles).
